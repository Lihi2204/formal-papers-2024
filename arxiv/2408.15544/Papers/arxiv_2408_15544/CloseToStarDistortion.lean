module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Rajesh Hossain, "Sharp
   radius of concavity for certain classes of analytic functions", arXiv:2408.15544,
   https://arxiv.org/abs/2408.15544v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15544.MissingCoeffs
public import PaperLib.Analysis.UnivalentFunctions.Starlike

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Complex.Herglotz

/-!
# Distortion Bounds and Radius of Convexity for Close-to-Star Functions

This module formalizes the close-to-star function classes, extremal maps, Lemma A, the
Herglotz–Robertson pre-Schwarzian disk distortion bound, and Theorem A (sharp radius of convexity)
from Section 6 of Molla Basir Ahamed and Rajesh Hossain, *Sharp radius of concavity for certain
classes of analytic functions* (`arXiv:2408.15544v1`, lines 430–482), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_15544.IsCloseToStar`, `Papers.arxiv_2408_15544.IsCloseToStarId`:
  Reade's class of close-to-star functions and its subclass satisfying $\mathrm{Re}(f(z)/z) > 0$
  on `Metric.ball (0 : ℂ) 1`, together with API lemmas, rotation invariance, and benchmark
  examples (`isCloseToStar_of_isStarlikeOfOrder_zero`, `isCloseToStar_id`, `isCloseToStarId_id`,
  `not_isCloseToStarId_const`).
- `Papers.arxiv_2408_15544.closeToStarExtremalPlus`,
  `Papers.arxiv_2408_15544.closeToStarExtremalMinus`: the extremal maps
  $z(1 + z)/(1 - z)$ and $z(1 - z)/(1 + z)$ in `IsCloseToStarId`, with exact first and second
  derivatives and pre-Schwarzian formulas.
- `Papers.arxiv_2408_15544.re_logDerivNormalized_ge_of_isCloseToStarId`,
  `Papers.arxiv_2408_15544.norm_mul_deriv_div_ge_of_isCloseToStarId`,
  `Papers.arxiv_2408_15544.deriv_ne_zero_of_isCloseToStarId`: MacGregor's starlikeness bound,
  Lemma A (Eq. 6.3), and nonvanishing derivative on $B(0, \sqrt{2} - 1)$.
- `Papers.arxiv_2408_15544.norm_mul_deriv_deriv_div_add_le_of_isCloseToStarId`,
  `Papers.arxiv_2408_15544.re_one_add_mul_deriv_deriv_div_ge_of_isCloseToStarId`: the
  Herglotz–Robertson pre-Schwarzian disk bound and its real-part lower bound on
  $B(0, \sqrt{2} - 1)$.
- `Papers.arxiv_2408_15544.closeToStarConvexityPoly`,
  `Papers.arxiv_2408_15544.closeToStarConvexityRadius`,
  `Papers.arxiv_2408_15544.closeToStarConvexityRadius_bounds`,
  `Papers.arxiv_2408_15544.radiusOfConvexityOfOrder_zero_closeToStarId`: Theorem A (sharp
  radius of convexity $r_0 \approx 0.179\ldots$, root of $1 - 5r - 3r^2 - r^3 = 0$).

## Source correspondence

In `main.tex` (Section 6, lines 430–482):

- `\label{Eq-6.1}`, `\label{Eq-6.2}` (lines 431–443): `IsCloseToStar`, `IsCloseToStarId`,
  `IsCloseToStarId.isCloseToStar`, `isCloseToStar_of_isStarlikeOfOrder_zero`, `isCloseToStar_id`,
  `IsCloseToStarId.isCaratheodoryMissing_dslope`, `IsCloseToStarId.re_div_pos`.
- Lemma A, `\label{Eq-6.3}` (lines 466–472): `re_logDerivNormalized_ge_of_isCloseToStarId`,
  `norm_mul_deriv_div_ge_of_isCloseToStarId`, `deriv_ne_zero_of_isCloseToStarId`.
- Herglotz–Robertson distortion inequality (lines 474–482):
  `norm_mul_deriv_deriv_div_add_le_of_isCloseToStarId`,
  `re_one_add_mul_deriv_deriv_div_ge_of_isCloseToStarId`.
- Theorem A, `\label{Eq-6.4}` (lines 445–455): `closeToStarConvexityPoly`,
  `closeToStarConvexityRadius`, `closeToStarConvexityRadius_def`,
  `closeToStarConvexityRadius_spec`, `closeToStarConvexityPoly_closeToStarConvexityRadius`,
  `closeToStarConvexityRadius_bounds`, `radiusOfConvexityOfOrder_zero_closeToStarId`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2408_15544

/-! ### Close-to-star function classes and extremal maps -/

section ClassesAndExtremals

/-- Reade's class of close-to-star functions on the unit disc (`\label{Eq-6.1}`, lines 431–437):
normalized analytic functions `f` for which there exists a starlike function `s` of order `0` with
$\mathrm{Re}(f(z) / s(z)) > 0$ on `Metric.ball (0 : ℂ) 1` (expressed continuously at $0$ via
`dslope`). -/
def IsCloseToStar (f : ℂ → ℂ) : Prop :=
  Complex.IsNormalizedAnalytic f ∧
    ∃ s : ℂ → ℂ, Complex.IsStarlikeOfOrder 0 s ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (dslope f 0 z / dslope s 0 z).re

/-- Definitional unfolding of `IsCloseToStar`. -/
theorem isCloseToStar_def (f : ℂ → ℂ) :
    IsCloseToStar f ↔ Complex.IsNormalizedAnalytic f ∧
      ∃ s : ℂ → ℂ, Complex.IsStarlikeOfOrder 0 s ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (dslope f 0 z / dslope s 0 z).re := Iff.rfl

/-- Simp characterization of `IsCloseToStar`. -/
@[simp, grind =]
theorem isCloseToStar_iff {f : ℂ → ℂ} :
    IsCloseToStar f ↔ Complex.IsNormalizedAnalytic f ∧
      ∃ s : ℂ → ℂ, Complex.IsStarlikeOfOrder 0 s ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (dslope f 0 z / dslope s 0 z).re := Iff.rfl

/-- Congruence of `IsCloseToStar` under agreement on the unit disc. -/
theorem IsCloseToStar.congr {f₁ f₂ : ℂ → ℂ} (hf : IsCloseToStar f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsCloseToStar f₂ := by
  rcases isCloseToStar_iff.mp hf with ⟨hA, s, hs, hre⟩
  have hA₂ : Complex.IsNormalizedAnalytic f₂ := hA.congr heq
  refine isCloseToStar_iff.mpr ⟨hA₂, s, hs, fun z hz ↦ ?_⟩
  have hd : dslope f₁ 0 z = dslope f₂ 0 z := by
    by_cases hz0 : z = 0
    · subst hz0
      rw [dslope_same, dslope_same, hA.deriv_zero, hA₂.deriv_zero]
    · rw [hA.dslope_eq_div hz0, hA₂.dslope_eq_div hz0, heq hz]
  rw [← hd]
  exact hre z hz

/-- Every starlike function of order `0` is close-to-star (with witness `s = f`). -/
theorem isCloseToStar_of_isStarlikeOfOrder_zero {f : ℂ → ℂ}
    (hf : Complex.IsStarlikeOfOrder 0 f) : IsCloseToStar f := by
  refine isCloseToStar_iff.mpr
    ⟨Complex.isNormalizedHolomorphicOn_ball_iff.mp hf.1, f, hf, fun z hz ↦ ?_⟩
  rw [div_self (hf.2.1 z hz), Complex.one_re]
  exact zero_lt_one

/-- The subclass of close-to-star functions with respect to the identity starlike map
$s(z) = z$ (`\label{Eq-6.2}`, lines 439–443): normalized analytic functions `f` satisfying
$\mathrm{Re}(f(z) / z) > 0$ on the unit disc (expressed continuously at $0$ via `dslope f 0`). -/
def IsCloseToStarId (f : ℂ → ℂ) : Prop :=
  Complex.IsNormalizedAnalytic f ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (dslope f 0 z).re

/-- Definitional unfolding of `IsCloseToStarId`. -/
theorem isCloseToStarId_def (f : ℂ → ℂ) :
    IsCloseToStarId f ↔
      Complex.IsNormalizedAnalytic f ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (dslope f 0 z).re :=
  Iff.rfl

/-- Simp characterization of `IsCloseToStarId`. -/
@[simp, grind =]
theorem isCloseToStarId_iff {f : ℂ → ℂ} :
    IsCloseToStarId f ↔
      Complex.IsNormalizedAnalytic f ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (dslope f 0 z).re :=
  Iff.rfl

/-- Congruence of `IsCloseToStarId` under agreement on the unit disc. -/
theorem IsCloseToStarId.congr {f₁ f₂ : ℂ → ℂ} (hf : IsCloseToStarId f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsCloseToStarId f₂ := by
  rcases isCloseToStarId_iff.mp hf with ⟨hA, hre⟩
  have hA₂ : Complex.IsNormalizedAnalytic f₂ := hA.congr heq
  refine isCloseToStarId_iff.mpr ⟨hA₂, fun z hz ↦ ?_⟩
  have hd : dslope f₁ 0 z = dslope f₂ 0 z := by
    by_cases hz0 : z = 0
    · subst hz0
      rw [dslope_same, dslope_same, hA.deriv_zero, hA₂.deriv_zero]
    · rw [hA.dslope_eq_div hz0, hA₂.dslope_eq_div hz0, heq hz]
  rw [← hd]
  exact hre z hz

/-- Every function in `IsCloseToStarId` is close-to-star (with witness $s = \mathrm{id}$). -/
theorem IsCloseToStarId.isCloseToStar {f : ℂ → ℂ} (hf : IsCloseToStarId f) :
    IsCloseToStar f := by
  rcases isCloseToStarId_iff.mp hf with ⟨hA, hre⟩
  have hid_star : Complex.IsStarlikeOfOrder 0 id :=
    (isStarlikeMissing_iff.mp (isStarlikeMissing_id (by omega : 1 ≤ 1))).2.1
  refine isCloseToStar_iff.mpr ⟨hA, id, hid_star, fun z hz ↦ ?_⟩
  have hd_id : dslope (id : ℂ → ℂ) 0 z = 1 := by
    by_cases hz0 : z = 0
    · subst hz0
      simp [dslope_same]
    · simp [dslope_of_ne _ hz0, slope_def_field, hz0]
  rw [hd_id, div_one]
  exact hre z hz

/-- For `f` in `IsCloseToStarId`, `dslope f 0` belongs to the Carathéodory class $P_1$. -/
theorem IsCloseToStarId.isCaratheodoryMissing_dslope {f : ℂ → ℂ} (hf : IsCloseToStarId f) :
    IsCaratheodoryMissing 1 (dslope f 0) := by
  rcases isCloseToStarId_iff.mp hf with ⟨hA, hre⟩
  refine isCaratheodoryMissing_iff.mpr ⟨le_rfl, isMissingCoeffsFromOne_iff.mpr ⟨?_, ?_, ?_⟩, hre⟩
  · exact (Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hA.differentiableOn
  · rw [dslope_same, hA.deriv_zero]
  · intro k hk1 hk2
    omega

/-- Pointwise positivity $\mathrm{Re}(f(z) / z) > 0$ for nonzero $z \in B(0, 1)$. -/
theorem IsCloseToStarId.re_div_pos {f : ℂ → ℂ} (hf : IsCloseToStarId f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) : 0 < (f z / z).re := by
  rcases isCloseToStarId_iff.mp hf with ⟨hA, hre⟩
  rw [← hA.dslope_eq_div hz0]
  exact hre z hz

/-- Nonvanishing of `dslope f 0` on the unit disc for `f` in `IsCloseToStarId`. -/
theorem IsCloseToStarId.dslope_ne_zero {f : ℂ → ℂ} (hf : IsCloseToStarId f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : dslope f 0 z ≠ 0 := by
  intro h0
  have hpos := (isCloseToStarId_iff.mp hf).2 z hz
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- Nonvanishing of `f z` for nonzero $z \in B(0, 1)$ when `f` is in `IsCloseToStarId`. -/
theorem IsCloseToStarId.ne_zero {f : ℂ → ℂ} (hf : IsCloseToStarId f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) : f z ≠ 0 := by
  have hA := (isCloseToStarId_iff.mp hf).1
  intro h0
  have hd := hf.dslope_ne_zero hz
  rw [hA.dslope_eq_div hz0, h0, zero_div] at hd
  exact hd rfl

/-- The identity map belongs to `IsCloseToStarId`. -/
theorem isCloseToStarId_id : IsCloseToStarId id := by
  refine isCloseToStarId_iff.mpr ⟨Complex.isNormalizedAnalytic_id, fun z _ ↦ ?_⟩
  by_cases hz0 : z = 0
  · subst hz0
    simp [dslope_same]
  · simp [dslope_of_ne _ hz0, slope_def_field, hz0]

/-- The identity map belongs to `IsCloseToStar`. -/
theorem isCloseToStar_id : IsCloseToStar id :=
  isCloseToStarId_id.isCloseToStar

/-- No constant function belongs to `IsCloseToStarId`. -/
theorem not_isCloseToStarId_const (c : ℂ) : ¬ IsCloseToStarId (fun _ ↦ c) := by
  intro hf
  have h1 := (isCloseToStarId_iff.mp hf).1.deriv_zero
  rw [deriv_const] at h1
  exact zero_ne_one h1

/-- Rotation invariance of `IsCloseToStarId`: if $\|u\| = 1$ and `f` is in `IsCloseToStarId`, then
$w \mapsto u^{-1} f(u w)$ is also in `IsCloseToStarId`. -/
theorem IsCloseToStarId.rotate {f : ℂ → ℂ} (hf : IsCloseToStarId f) {u : ℂ} (hu : ‖u‖ = 1) :
    IsCloseToStarId (fun w ↦ u⁻¹ * f (u * w)) := by
  rcases isCloseToStarId_iff.mp hf with ⟨hA, hre⟩
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu
    norm_num at hu
  have hmap : Set.MapsTo (fun w : ℂ ↦ u * w) (Metric.ball 0 1) (Metric.ball 0 1) := fun w hw ↦ by
    rw [mem_ball_zero_iff, norm_mul, hu, one_mul]
    exact mem_ball_zero_iff.mp hw
  have hdiff : DifferentiableOn ℂ (fun w ↦ u⁻¹ * f (u * w)) (Metric.ball 0 1) :=
    (hA.differentiableOn.comp ((differentiableOn_const u).mul differentiableOn_id) hmap).const_mul _
  have hderiv0 : HasDerivAt (fun w ↦ u⁻¹ * f (u * w)) 1 0 := by
    have hf0 : HasDerivAt f 1 (u * 0) := by
      rw [mul_zero, ← hA.deriv_zero]
      exact (hA.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos)))
        |>.hasDerivAt
    have hmul : HasDerivAt (fun w : ℂ ↦ u * w) u 0 := by
      simpa using (hasDerivAt_id' (0 : ℂ)).const_mul u
    have hcomp := (hf0.comp (0 : ℂ) hmul).const_mul u⁻¹
    simpa [inv_mul_cancel₀ hu0] using hcomp
  have hA_rot : Complex.IsNormalizedAnalytic (fun w ↦ u⁻¹ * f (u * w)) :=
    Complex.isNormalizedAnalytic_iff.mpr
      ⟨hdiff, by simp [hA.map_zero], hderiv0.deriv⟩
  refine isCloseToStarId_iff.mpr ⟨hA_rot, fun w hw ↦ ?_⟩
  by_cases hw0 : w = 0
  · subst hw0
    rw [dslope_same, hA_rot.deriv_zero]
    norm_num
  · rw [hA_rot.dslope_eq_div hw0]
    have huw : u * w ∈ Metric.ball (0 : ℂ) 1 := hmap hw
    have huw0 : u * w ≠ 0 := mul_ne_zero hu0 hw0
    have heq : u⁻¹ * f (u * w) / w = dslope f 0 (u * w) := by
      rw [hA.dslope_eq_div huw0]
      field_simp [hu0, hw0]
    rw [heq]
    exact hre (u * w) huw

/-- The extremal map $f_+(z) = z (1 + z) / (1 - z)$ in `IsCloseToStarId`, achieving sharpness for
the radius of convexity (Theorem A) at $z = -r$. -/
noncomputable def closeToStarExtremalPlus (z : ℂ) : ℂ :=
  z * (1 + z) / (1 - z)

/-- Definitional unfolding of `closeToStarExtremalPlus`. -/
theorem closeToStarExtremalPlus_def :
    closeToStarExtremalPlus = fun z ↦ z * (1 + z) / (1 - z) := by rfl

/-- Evaluation of `closeToStarExtremalPlus` at `z`. -/
@[simp, grind =]
theorem closeToStarExtremalPlus_apply (z : ℂ) :
    closeToStarExtremalPlus z = z * (1 + z) / (1 - z) := by rfl

/-- The rotated extremal map $f_-(z) = z (1 - z) / (1 + z)$ in `IsCloseToStarId`, achieving
sharpness for the radius of concavity at $z = -r$. -/
noncomputable def closeToStarExtremalMinus (z : ℂ) : ℂ :=
  z * (1 - z) / (1 + z)

/-- Definitional unfolding of `closeToStarExtremalMinus`. -/
theorem closeToStarExtremalMinus_def :
    closeToStarExtremalMinus = fun z ↦ z * (1 - z) / (1 + z) := by rfl

/-- Evaluation of `closeToStarExtremalMinus` at `z`. -/
@[simp, grind =]
theorem closeToStarExtremalMinus_apply (z : ℂ) :
    closeToStarExtremalMinus z = z * (1 - z) / (1 + z) := by rfl

/-- First derivative of `closeToStarExtremalPlus` away from $z = 1$. -/
theorem hasDerivAt_closeToStarExtremalPlus {z : ℂ} (hz : z ≠ 1) :
    HasDerivAt closeToStarExtremalPlus ((1 + 2 * z - z ^ 2) / (1 - z) ^ 2) z := by
  have h1 : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  have hnum : HasDerivAt (fun w : ℂ ↦ w * (1 + w)) (1 + 2 * z) z := by
    have h := (hasDerivAt_id' z).mul ((hasDerivAt_id' z).const_add (1 : ℂ))
    exact h.congr_deriv (by ring)
  have hden : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
    simpa using (hasDerivAt_id' z).const_sub (1 : ℂ)
  rw [closeToStarExtremalPlus_def]
  refine (hnum.div hden h1).congr_deriv ?_
  field_simp [h1]
  ring

/-- Derivative formula for `closeToStarExtremalPlus` away from $z = 1$. -/
theorem deriv_closeToStarExtremalPlus {z : ℂ} (hz : z ≠ 1) :
    deriv closeToStarExtremalPlus z = (1 + 2 * z - z ^ 2) / (1 - z) ^ 2 :=
  (hasDerivAt_closeToStarExtremalPlus hz).deriv

/-- Second derivative of `closeToStarExtremalPlus` away from $z = 1$. -/
theorem deriv_deriv_closeToStarExtremalPlus {z : ℂ} (hz : z ≠ 1) :
    deriv (deriv closeToStarExtremalPlus) z = 4 / (1 - z) ^ 3 := by
  have h1 : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  have hev : deriv closeToStarExtremalPlus =ᶠ[𝓝 z]
      fun w ↦ (1 + 2 * w - w ^ 2) / (1 - w) ^ 2 := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    exact deriv_closeToStarExtremalPlus hw
  rw [hev.deriv_eq]
  have hnum : HasDerivAt (fun w : ℂ ↦ 1 + 2 * w - w ^ 2) (2 - 2 * z) z := by
    have h := (((hasDerivAt_id' z).const_mul (2 : ℂ)).const_add (1 : ℂ)).sub (hasDerivAt_pow 2 z)
    exact h.congr_deriv (by ring)
  have hden : HasDerivAt (fun w : ℂ ↦ (1 - w) ^ 2) (-2 * (1 - z)) z := by
    have h := ((hasDerivAt_id' z).const_sub (1 : ℂ)).pow 2
    exact h.congr_deriv (by ring)
  have hquot : HasDerivAt (fun w : ℂ ↦ (1 + 2 * w - w ^ 2) / (1 - w) ^ 2)
      (4 / (1 - z) ^ 3) z := by
    refine (hnum.div hden (pow_ne_zero 2 h1)).congr_deriv ?_
    field_simp [h1]
    ring
  exact hquot.deriv

/-- Pre-Schwarzian formula for `closeToStarExtremalPlus` away from $z = 1$. -/
theorem mul_deriv_deriv_div_closeToStarExtremalPlus {z : ℂ} (hz : z ≠ 1) :
    z * deriv (deriv closeToStarExtremalPlus) z / deriv closeToStarExtremalPlus z =
      4 * z / ((1 - z) * (1 + 2 * z - z ^ 2)) := by
  have h1 : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  rw [deriv_deriv_closeToStarExtremalPlus hz, deriv_closeToStarExtremalPlus hz]
  field_simp [h1]

/-- The extremal map `closeToStarExtremalPlus` belongs to `IsCloseToStarId`. -/
theorem isCloseToStarId_closeToStarExtremalPlus : IsCloseToStarId closeToStarExtremalPlus := by
  have hne1 : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 1 := fun z hz h ↦ by
    rw [h, mem_ball_zero_iff, norm_one] at hz
    exact lt_irrefl 1 hz
  have hd0 : deriv closeToStarExtremalPlus 0 = 1 := by
    rw [deriv_closeToStarExtremalPlus (by norm_num)]
    norm_num
  have hA : Complex.IsNormalizedAnalytic closeToStarExtremalPlus :=
    Complex.isNormalizedAnalytic_iff.mpr
      ⟨fun z hz ↦ (hasDerivAt_closeToStarExtremalPlus (hne1 z hz)).differentiableAt
          |>.differentiableWithinAt,
        by simp [closeToStarExtremalPlus_apply], hd0⟩
  refine isCloseToStarId_iff.mpr ⟨hA, fun z hz ↦ ?_⟩
  have hd : dslope closeToStarExtremalPlus 0 z = Complex.cayleyCaratheodoryKernel z := by
    by_cases hz0 : z = 0
    · subst hz0
      rw [dslope_same, hA.deriv_zero, Complex.cayleyCaratheodoryKernel_apply]
      norm_num
    · rw [hA.dslope_eq_div hz0, closeToStarExtremalPlus_apply,
        Complex.cayleyCaratheodoryKernel_apply]
      have h1 : 1 - z ≠ 0 := sub_ne_zero.mpr (hne1 z hz).symm
      field_simp [hz0, h1]
  rw [hd]
  exact Complex.isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos hz

/-- The extremal map `closeToStarExtremalMinus` belongs to `IsCloseToStarId`. -/
theorem isCloseToStarId_closeToStarExtremalMinus : IsCloseToStarId closeToStarExtremalMinus := by
  have hrot := isCloseToStarId_closeToStarExtremalPlus.rotate (u := (-1 : ℂ)) (by simp)
  refine hrot.congr fun z _ ↦ ?_
  simp only [closeToStarExtremalPlus_apply, closeToStarExtremalMinus_apply]
  ring

/-- First derivative of `closeToStarExtremalMinus` away from $z = -1$. -/
theorem hasDerivAt_closeToStarExtremalMinus {z : ℂ} (hz : z ≠ -1) :
    HasDerivAt closeToStarExtremalMinus ((1 - 2 * z - z ^ 2) / (1 + z) ^ 2) z := by
  have h1 : 1 + z ≠ 0 := by
    intro h
    apply hz
    linear_combination h
  have hnum : HasDerivAt (fun w : ℂ ↦ w * (1 - w)) (1 - 2 * z) z := by
    have h := (hasDerivAt_id' z).mul ((hasDerivAt_id' z).const_sub (1 : ℂ))
    exact h.congr_deriv (by ring)
  have hden : HasDerivAt (fun w : ℂ ↦ 1 + w) 1 z := by
    simpa using (hasDerivAt_id' z).const_add (1 : ℂ)
  rw [closeToStarExtremalMinus_def]
  refine (hnum.div hden h1).congr_deriv ?_
  field_simp [h1]
  ring

/-- Derivative formula for `closeToStarExtremalMinus` away from $z = -1$. -/
theorem deriv_closeToStarExtremalMinus {z : ℂ} (hz : z ≠ -1) :
    deriv closeToStarExtremalMinus z = (1 - 2 * z - z ^ 2) / (1 + z) ^ 2 :=
  (hasDerivAt_closeToStarExtremalMinus hz).deriv

/-- Second derivative of `closeToStarExtremalMinus` away from $z = -1$. -/
theorem deriv_deriv_closeToStarExtremalMinus {z : ℂ} (hz : z ≠ -1) :
    deriv (deriv closeToStarExtremalMinus) z = -4 / (1 + z) ^ 3 := by
  have h1 : 1 + z ≠ 0 := by
    intro h
    apply hz
    linear_combination h
  have hev : deriv closeToStarExtremalMinus =ᶠ[𝓝 z]
      fun w ↦ (1 - 2 * w - w ^ 2) / (1 + w) ^ 2 := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    exact deriv_closeToStarExtremalMinus hw
  rw [hev.deriv_eq]
  have hnum : HasDerivAt (fun w : ℂ ↦ 1 - 2 * w - w ^ 2) (-2 - 2 * z) z := by
    have h := (((hasDerivAt_id' z).const_mul (2 : ℂ)).const_sub (1 : ℂ)).sub (hasDerivAt_pow 2 z)
    exact h.congr_deriv (by ring)
  have hden : HasDerivAt (fun w : ℂ ↦ (1 + w) ^ 2) (2 * (1 + z)) z := by
    have h := ((hasDerivAt_id' z).const_add (1 : ℂ)).pow 2
    exact h.congr_deriv (by ring)
  have hquot : HasDerivAt (fun w : ℂ ↦ (1 - 2 * w - w ^ 2) / (1 + w) ^ 2)
      (-4 / (1 + z) ^ 3) z := by
    refine (hnum.div hden (pow_ne_zero 2 h1)).congr_deriv ?_
    field_simp [h1]
    ring
  exact hquot.deriv

/-- Pre-Schwarzian formula for `closeToStarExtremalMinus` away from $z = -1$. -/
theorem mul_deriv_deriv_div_closeToStarExtremalMinus {z : ℂ} (hz : z ≠ -1) :
    z * deriv (deriv closeToStarExtremalMinus) z / deriv closeToStarExtremalMinus z =
      -4 * z / ((1 + z) * (1 - 2 * z - z ^ 2)) := by
  have h1 : 1 + z ≠ 0 := by
    intro h
    apply hz
    linear_combination h
  rw [deriv_deriv_closeToStarExtremalMinus hz, deriv_closeToStarExtremalMinus hz]
  field_simp [h1]

end ClassesAndExtremals

/-! ### Lemma A (Reade–Ogawa–Sakaguchi) and MacGregor's starlikeness bound -/

section LemmaA

private lemma one_sub_two_mul_sub_sq_pos {r : ℝ} (hr0 : 0 ≤ r) (hr : r < Real.sqrt 2 - 1) :
    0 < 1 - 2 * r - r ^ 2 := by
  have h1 : r + 1 < Real.sqrt 2 := by linarith
  have hsq : (r + 1) ^ 2 < (Real.sqrt 2) ^ 2 :=
    sq_lt_sq' (by linarith [Real.sqrt_nonneg 2]) h1
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
  nlinarith

private lemma sqrt_two_sub_one_lt_one : Real.sqrt 2 - 1 < 1 := by
  have h : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-- MacGregor's starlikeness real-part lower bound on `IsCloseToStarId`: for `‖z‖ = r < 1`,
$(1 - 2r - r^2) / (1 - r^2) \le \mathrm{Re}(z f'(z) / f(z))$ (continuously extended at $z = 0$ via
`Complex.logDerivNormalized`). -/
theorem re_logDerivNormalized_ge_of_isCloseToStarId {f : ℂ → ℂ} (hf : IsCloseToStarId f)
    {z : ℂ} {r : ℝ} (hr : r < 1) (hz : ‖z‖ = r) :
    (1 - 2 * r - r ^ 2) / (1 - r ^ 2) ≤ (Complex.logDerivNormalized f z).re := by
  have hz_mem : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hz]
    exact hr
  have hp : IsCaratheodoryMissing 1 (dslope f 0) := hf.isCaratheodoryMissing_dslope
  have hbd := norm_mul_deriv_div_le_of_isCaratheodoryMissing hp hr hz
  simp only [Nat.cast_one, mul_one, pow_one] at hbd
  have h1r : 0 < 1 - r ^ 2 := by
    have hr0 : 0 ≤ r := hz ▸ norm_nonneg z
    nlinarith
  have hre_ge : -‖z * deriv (dslope f 0) z / dslope f 0 z‖ ≤
      (z * deriv (dslope f 0) z / dslope f 0 z).re :=
    neg_le_of_neg_le (by
      simpa using Complex.re_le_norm (-(z * deriv (dslope f 0) z / dslope f 0 z)))
  rw [Complex.logDerivNormalized_def, Complex.add_re, Complex.one_re]
  have hcal : (1 - 2 * r - r ^ 2) / (1 - r ^ 2) = 1 - 2 * r / (1 - r ^ 2) := by
    field_simp [h1r.ne']
    ring
  linarith

/-- Lemma A (Reade–Ogawa–Sakaguchi, lines 466–472): for `f` in `IsCloseToStarId`
and nonzero $z \in B(0, 1)$ with $\|z\| = r$,
$(1 - 2r - r^2) / (1 - r^2) \le \|z f'(z) / f(z)\|$. -/
theorem norm_mul_deriv_div_ge_of_isCloseToStarId {f : ℂ → ℂ} (hf : IsCloseToStarId f)
    {z : ℂ} {r : ℝ} (hr : r < 1) (hz : ‖z‖ = r) (hz0 : z ≠ 0) :
    (1 - 2 * r - r ^ 2) / (1 - r ^ 2) ≤ ‖z * deriv f z / f z‖ := by
  have hz_mem : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hz]
    exact hr
  have hA := (isCloseToStarId_iff.mp hf).1
  have hlog : Complex.logDerivNormalized f z = z * deriv f z / f z := by
    rw [hA.logDerivNormalized_eq_deriv_div_dslope hz_mem (hf.dslope_ne_zero hz_mem),
      hA.dslope_eq_div hz0]
    field_simp [hz0, hf.ne_zero hz_mem hz0]
  calc (1 - 2 * r - r ^ 2) / (1 - r ^ 2)
      ≤ (Complex.logDerivNormalized f z).re := re_logDerivNormalized_ge_of_isCloseToStarId hf hr hz
    _ ≤ ‖Complex.logDerivNormalized f z‖ := Complex.re_le_norm _
    _ = ‖z * deriv f z / f z‖ := by rw [hlog]

/-- Nonvanishing of `deriv f` on the disc $B(0, \sqrt{2} - 1)$ for `f` in `IsCloseToStarId`. -/
theorem deriv_ne_zero_of_isCloseToStarId {f : ℂ → ℂ} (hf : IsCloseToStarId f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (Real.sqrt 2 - 1)) : deriv f z ≠ 0 := by
  have hz_lt : ‖z‖ < Real.sqrt 2 - 1 := mem_ball_zero_iff.mp hz
  have hz1 : ‖z‖ < 1 := hz_lt.trans sqrt_two_sub_one_lt_one
  have hz_mem : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz1
  have hA := (isCloseToStarId_iff.mp hf).1
  have hpos : 0 < (1 - 2 * ‖z‖ - ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2) :=
    div_pos (one_sub_two_mul_sub_sq_pos (norm_nonneg z) hz_lt)
      (by nlinarith [norm_nonneg z])
  have hre : 0 < (Complex.logDerivNormalized f z).re :=
    hpos.trans_le (re_logDerivNormalized_ge_of_isCloseToStarId hf hz1 rfl)
  intro hd0
  rw [hA.logDerivNormalized_eq_deriv_div_dslope hz_mem (hf.dslope_ne_zero hz_mem), hd0, zero_div,
    Complex.zero_re] at hre
  exact lt_irrefl 0 hre

end LemmaA

/-! ### Herglotz–Robertson pre-Schwarzian disk distortion bound -/

section HerglotzRobertson

private lemma circle_sub_ne_zero {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) (ζ : Circle) :
    (ζ : ℂ) - w ≠ 0 := by
  rw [sub_ne_zero]
  rintro rfl
  simp at hw

private lemma hasDerivAt_herglotzTransform_zero (μ : Measure Circle) [IsFiniteMeasure μ] :
    HasDerivAt μ.herglotzTransform
      (2 * ∫ ζ : Circle, starRingEnd ℂ (ζ : ℂ) ∂μ) 0 ∧
    HasDerivAt (deriv μ.herglotzTransform)
      (4 * ∫ ζ : Circle, (starRingEnd ℂ (ζ : ℂ)) ^ 2 ∂μ) 0 := by
  have hε : (0 : ℝ) < 1 / 2 := by norm_num
  have hball : Metric.ball (0 : ℂ) (1 / 2) ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.ball_subset_ball (by norm_num)
  have hdist : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 2), ∀ ζ : Circle, (1 / 2 : ℝ) ≤ ‖(ζ : ℂ) - w‖ := by
    intro w hw ζ
    have hw' : ‖w‖ < 1 / 2 := mem_ball_zero_iff.mp hw
    have h2 := norm_sub_norm_le (ζ : ℂ) w
    rw [Circle.norm_coe] at h2
    linarith
  have hcont₀ : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 2),
      Continuous fun ζ : Circle ↦ ((ζ : ℂ) + w) / ((ζ : ℂ) - w) := fun w hw ↦
    (continuous_subtype_val.add continuous_const).div
      (continuous_subtype_val.sub continuous_const) (circle_sub_ne_zero (hball hw))
  have hcont₁ : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 2),
      Continuous fun ζ : Circle ↦ 2 * (ζ : ℂ) / ((ζ : ℂ) - w) ^ 2 := fun w hw ↦
    (continuous_const.mul continuous_subtype_val).div
      ((continuous_subtype_val.sub continuous_const).pow 2)
      (fun ζ ↦ pow_ne_zero 2 (circle_sub_ne_zero (hball hw) ζ))
  have hcont₂ : Continuous fun ζ : Circle ↦ 4 * (ζ : ℂ) / ((ζ : ℂ) - 0) ^ 3 :=
    (continuous_const.mul continuous_subtype_val).div
      ((continuous_subtype_val.sub continuous_const).pow 3)
      (fun ζ ↦ pow_ne_zero 3 (circle_sub_ne_zero (mem_ball_self one_pos) ζ))
  have hderiv₁ : ∀ w₀ ∈ Metric.ball (0 : ℂ) (1 / 2),
      HasDerivAt μ.herglotzTransform
        (∫ ζ : Circle, 2 * (ζ : ℂ) / ((ζ : ℂ) - w₀) ^ 2 ∂μ) w₀ := by
    intro w₀ hw₀
    rw [funext μ.herglotzTransform_def]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F' := fun w (ζ : Circle) ↦ 2 * (ζ : ℂ) / ((ζ : ℂ) - w) ^ 2)
      (bound := fun _ ↦ 2 / (1 / 2) ^ 2)
      (isOpen_ball.mem_nhds hw₀) ?_
      ((hcont₀ w₀ hw₀).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hcont₁ w₀ hw₀).aestronglyMeasurable ?_ (integrable_const _)
      (ae_of_all _ fun ζ w hw ↦ ?_)).2
    · filter_upwards [isOpen_ball.mem_nhds hw₀] with w hw
      exact (hcont₀ w hw).aestronglyMeasurable
    · refine ae_of_all _ fun ζ w hw ↦ ?_
      rw [norm_div, norm_mul, norm_pow, Circle.norm_coe, Complex.norm_ofNat, mul_one]
      gcongr
      exact hdist w hw ζ
    · have hne := circle_sub_ne_zero (hball hw) ζ
      exact (((hasDerivAt_id' w).const_add (ζ : ℂ)).div
        ((hasDerivAt_id' w).const_sub (ζ : ℂ)) hne).congr_deriv (by ring)
  have hderiv₂ : HasDerivAt (fun w : ℂ ↦ ∫ ζ : Circle, 2 * (ζ : ℂ) / ((ζ : ℂ) - w) ^ 2 ∂μ)
      (∫ ζ : Circle, 4 * (ζ : ℂ) / ((ζ : ℂ) - 0) ^ 3 ∂μ) (0 : ℂ) := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F' := fun w (ζ : Circle) ↦ 4 * (ζ : ℂ) / ((ζ : ℂ) - w) ^ 3)
      (bound := fun _ ↦ (4 : ℝ) / (1 / 2) ^ 3)
      (ball_mem_nhds (0 : ℂ) hε) ?_
      ((hcont₁ 0 (mem_ball_self hε)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      hcont₂.aestronglyMeasurable ?_ (integrable_const _)
      (ae_of_all _ fun ζ w hw ↦ ?_)).2
    · filter_upwards [ball_mem_nhds (0 : ℂ) hε] with w hw
      exact (hcont₁ w hw).aestronglyMeasurable
    · refine ae_of_all _ fun ζ w hw ↦ ?_
      rw [norm_div, norm_mul, norm_pow, Circle.norm_coe, Complex.norm_ofNat, mul_one]
      gcongr
      exact hdist w hw ζ
    · have hne := circle_sub_ne_zero (hball hw) ζ
      have hpow : HasDerivAt (fun t : ℂ ↦ ((ζ : ℂ) - t) ^ 2) (-2 * ((ζ : ℂ) - w)) w := by
        have h := ((hasDerivAt_id' w).const_sub (ζ : ℂ)).pow 2
        exact h.congr_deriv (by ring)
      refine ((hasDerivAt_const w (2 * (ζ : ℂ))).div hpow (pow_ne_zero 2 hne)).congr_deriv ?_
      field_simp [hne]
      ring
  have h1_eq : (∫ ζ : Circle, 2 * (ζ : ℂ) / ((ζ : ℂ) - 0) ^ 2 ∂μ) =
      2 * ∫ ζ : Circle, starRingEnd ℂ (ζ : ℂ) ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
    dsimp only
    have hζ0 : (ζ : ℂ) ≠ 0 := Circle.coe_ne_zero ζ
    have hmul : (ζ : ℂ) * starRingEnd ℂ (ζ : ℂ) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
      norm_num
    rw [sub_zero, div_eq_iff (pow_ne_zero 2 hζ0)]
    linear_combination -2 * (ζ : ℂ) * hmul
  have h2_eq : (∫ ζ : Circle, 4 * (ζ : ℂ) / ((ζ : ℂ) - 0) ^ 3 ∂μ) =
      4 * ∫ ζ : Circle, (starRingEnd ℂ (ζ : ℂ)) ^ 2 ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
    dsimp only
    have hζ0 : (ζ : ℂ) ≠ 0 := Circle.coe_ne_zero ζ
    have hmul : (ζ : ℂ) * starRingEnd ℂ (ζ : ℂ) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
      norm_num
    have hmul2 : (ζ : ℂ) ^ 2 * (starRingEnd ℂ (ζ : ℂ)) ^ 2 = 1 := by
      rw [← mul_pow, hmul, one_pow]
    rw [sub_zero, div_eq_iff (pow_ne_zero 3 hζ0)]
    linear_combination -4 * (ζ : ℂ) * hmul2
  refine ⟨h1_eq ▸ hderiv₁ 0 (mem_ball_self hε), ?_⟩
  have hev : deriv μ.herglotzTransform =ᶠ[𝓝 0]
      fun w ↦ ∫ ζ : Circle, 2 * (ζ : ℂ) / ((ζ : ℂ) - w) ^ 2 ∂μ := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hε] with w hw
    exact (hderiv₁ w hw).deriv
  exact (h2_eq ▸ hderiv₂).congr_of_eventuallyEq hev

private lemma mobius_mapsTo_ball {α : ℂ} (hα : ‖α‖ < 1) :
    Set.MapsTo (fun w : ℂ ↦ (w + α) / (1 + starRingEnd ℂ α * w))
      (Metric.ball 0 1) (Metric.ball 0 1) := by
  intro w hw
  have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hden : 1 + starRingEnd ℂ α * w ≠ 0 := by
    have hlt : ‖-(starRingEnd ℂ α * w)‖ < 1 := by
      rw [norm_neg, norm_mul, RCLike.norm_conj]
      nlinarith [norm_nonneg α, norm_nonneg w]
    simpa [sub_eq_add_neg] using (isUnit_one_sub_of_norm_lt_one hlt).ne_zero
  rw [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.mpr hden)]
  have hdiff : ‖1 + starRingEnd ℂ α * w‖ ^ 2 - ‖w + α‖ ^ 2 =
      (1 - ‖α‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im]
    ring
  have hpos : 0 < (1 - ‖α‖ ^ 2) * (1 - ‖w‖ ^ 2) :=
    mul_pos (by nlinarith [norm_nonneg α]) (by nlinarith [norm_nonneg w])
  have hsq : ‖w + α‖ ^ 2 < ‖1 + starRingEnd ℂ α * w‖ ^ 2 := by linarith
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Herglotz–Robertson pre-Schwarzian disk distortion bound on `IsCloseToStarId`: for
`z ∈ B(0, √2 - 1)` with `‖z‖ = r`,
$$\left|\frac{z f''(z)}{f'(z)} + \frac{2 r^2}{1 - r^2}\right| \le
  \frac{4 r - 6 r^2 + 4 r^3 + 2 r^4}{(1 - r^2)(1 - 2r - r^2)}.$$ -/
theorem norm_mul_deriv_deriv_div_add_le_of_isCloseToStarId {f : ℂ → ℂ} (hf : IsCloseToStarId f)
    {z : ℂ} {r : ℝ} (hr : r < Real.sqrt 2 - 1) (hz : ‖z‖ = r) :
    ‖z * deriv (deriv f) z / deriv f z + 2 * (r : ℂ) ^ 2 / (1 - (r : ℂ) ^ 2)‖ ≤
      (4 * r - 6 * r ^ 2 + 4 * r ^ 3 + 2 * r ^ 4) / ((1 - r ^ 2) * (1 - 2 * r - r ^ 2)) := by
  by_cases hz0 : z = 0
  · subst hz0
    have hr0 : r = 0 := by simpa using hz.symm
    subst hr0
    simp
  have hr_pos : 0 < r := hz ▸ norm_pos_iff.mpr hz0
  have hr1 : r < 1 := hr.trans sqrt_two_sub_one_lt_one
  have hs_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hd_pos : 0 < 1 - 2 * r - r ^ 2 := one_sub_two_mul_sub_sq_pos hr_pos.le hr
  have hz_mem : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hz]
    exact hr1
  have hz_mem' : z ∈ Metric.ball (0 : ℂ) (Real.sqrt 2 - 1) := by
    rw [mem_ball_zero_iff, hz]
    exact hr
  have hf'_ne : deriv f z ≠ 0 := deriv_ne_zero_of_isCloseToStarId hf hz_mem'
  have hA := (isCloseToStarId_iff.mp hf).1
  let p : ℂ → ℂ := dslope f 0
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    (Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hA.differentiableOn
  let φ : ℂ → ℂ := fun w ↦ (w + z) / (1 + starRingEnd ℂ z * w)
  have hφ_maps : Set.MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1) := mobius_mapsTo_ball (hz ▸ hr1)
  have hφ_den : ∀ w ∈ Metric.ball (0 : ℂ) 1, 1 + starRingEnd ℂ z * w ≠ 0 := fun w hw ↦ by
    have hlt : ‖-(starRingEnd ℂ z * w)‖ < 1 := by
      rw [norm_neg, norm_mul, RCLike.norm_conj, hz]
      nlinarith [mem_ball_zero_iff.mp hw, norm_nonneg w]
    simpa [sub_eq_add_neg] using (isUnit_one_sub_of_norm_lt_one hlt).ne_zero
  have hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1) :=
    (differentiableOn_id.add (differentiableOn_const z)).div
      ((differentiableOn_const 1).add ((differentiableOn_const _).mul differentiableOn_id)) hφ_den
  let q : ℂ → ℂ := fun w ↦ p (φ w)
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) := hp_diff.comp hφ_diff hφ_maps
  have hq_re : ∀ w ∈ Metric.ball (0 : ℂ) 1, 0 ≤ (q w).re := fun w hw ↦
    ((isCloseToStarId_iff.mp hf).2 (φ w) (hφ_maps hw)).le
  obtain ⟨μ, hμ_fin, hq_eq⟩ := TauCeti.exists_isFiniteMeasure_eq_herglotzTransform_add hq_diff hq_re
  have : IsFiniteMeasure μ := hμ_fin
  obtain ⟨hh1, hh2⟩ := hasDerivAt_herglotzTransform_zero μ
  have hq_ev : q =ᶠ[𝓝 0] fun w ↦ μ.herglotzTransform w + (q 0).im * Complex.I := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with w hw
    exact hq_eq w hw
  have hq_d1 : deriv q 0 = 2 * ∫ ζ : Circle, starRingEnd ℂ (ζ : ℂ) ∂μ := by
    rw [hq_ev.deriv_eq]
    exact (hh1.add_const ((q 0).im * Complex.I)).deriv
  have hq_d2 : deriv (deriv q) 0 = 4 * ∫ ζ : Circle, (starRingEnd ℂ (ζ : ℂ)) ^ 2 ∂μ := by
    have hev1 : deriv q =ᶠ[𝓝 0] deriv μ.herglotzTransform := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with w hw
      have hw_ev : q =ᶠ[𝓝 w] fun t ↦ μ.herglotzTransform t + (q 0).im * Complex.I := by
        filter_upwards [isOpen_ball.mem_nhds hw] with t ht
        exact hq_eq t ht
      rw [hw_ev.deriv_eq, deriv_add_const]
    rw [hev1.deriv_eq, hh2.deriv]
  -- Derivatives of φ at 0 and chain-rule formulas for q = p ∘ φ
  let s : ℝ := 1 - r ^ 2
  have hzz : z * starRingEnd ℂ z = ((r ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  have hzz' : starRingEnd ℂ z * z = ((r ^ 2 : ℝ) : ℂ) := by rw [mul_comm, hzz]
  have hφ_hasDeriv : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt φ ((s : ℂ) / (1 + starRingEnd ℂ z * w) ^ 2) w := fun w hw ↦ by
    have hnum : HasDerivAt (fun t : ℂ ↦ t + z) 1 w := by
      simpa using (hasDerivAt_id' w).add_const z
    have hden : HasDerivAt (fun t : ℂ ↦ 1 + starRingEnd ℂ z * t) (starRingEnd ℂ z) w := by
      simpa using ((hasDerivAt_id' w).const_mul (starRingEnd ℂ z)).const_add (1 : ℂ)
    refine (hnum.div hden (hφ_den w hw)).congr_deriv ?_
    have hzz_pow : z * starRingEnd ℂ z = (r : ℂ) ^ 2 := by simpa using hzz
    have h1 := hφ_den w hw
    dsimp [s]
    push_cast
    field_simp [h1]
    linear_combination -hzz_pow
  have hφ0 : φ 0 = z := by simp [φ]
  have hφ'0 : HasDerivAt φ (s : ℂ) 0 := by
    simpa using hφ_hasDeriv 0 (mem_ball_self one_pos)
  have hφ''0 : HasDerivAt (deriv φ) (-2 * (s : ℂ) * starRingEnd ℂ z) 0 := by
    have hev : deriv φ =ᶠ[𝓝 0] fun w ↦ (s : ℂ) / (1 + starRingEnd ℂ z * w) ^ 2 := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with w hw
      exact (hφ_hasDeriv w hw).deriv
    have hden2 : HasDerivAt (fun w : ℂ ↦ (1 + starRingEnd ℂ z * w) ^ 2)
        (2 * starRingEnd ℂ z) 0 := by
      have h := (((hasDerivAt_id' (0 : ℂ)).const_mul (starRingEnd ℂ z)).const_add (1 : ℂ)).pow 2
      exact h.congr_deriv (by ring)
    exact (((hasDerivAt_const (0 : ℂ) (s : ℂ)).div hden2 (by norm_num)).congr_deriv
      (by ring)).congr_of_eventuallyEq hev
  have hp_at : HasDerivAt p (deriv p z) z :=
    (hp_diff.differentiableAt (isOpen_ball.mem_nhds hz_mem)).hasDerivAt
  have hp'_diff : DifferentiableOn ℂ (deriv p) (Metric.ball 0 1) := hp_diff.deriv isOpen_ball
  have hp'_at : HasDerivAt (deriv p) (deriv (deriv p) z) z :=
    (hp'_diff.differentiableAt (isOpen_ball.mem_nhds hz_mem)).hasDerivAt
  have hq'_ev : deriv q =ᶠ[𝓝 0] fun w ↦ deriv p (φ w) * deriv φ w := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with w hw
    have hpw : DifferentiableAt ℂ p (φ w) :=
      hp_diff.differentiableAt (isOpen_ball.mem_nhds (hφ_maps hw))
    have hφw : DifferentiableAt ℂ φ w :=
      hφ_diff.differentiableAt (isOpen_ball.mem_nhds hw)
    exact (hpw.hasDerivAt.comp w hφw.hasDerivAt).deriv
  have hq'_0 : deriv q 0 = (s : ℂ) * deriv p z := by
    rw [hq'_ev.eq_of_nhds, hφ0, hφ'0.deriv, mul_comm]
  have hq''_0 : deriv (deriv q) 0 =
      (s : ℂ) ^ 2 * deriv (deriv p) z - 2 * (s : ℂ) * starRingEnd ℂ z * deriv p z := by
    rw [hq'_ev.deriv_eq]
    have hcomp : HasDerivAt (fun w ↦ deriv p (φ w)) (deriv (deriv p) z * (s : ℂ)) 0 := by
      have hp'_at' : HasDerivAt (deriv p) (deriv (deriv p) z) (φ 0) := by rwa [hφ0]
      exact hp'_at'.comp (0 : ℂ) hφ'0
    have hprod := hcomp.fun_mul hφ''0
    rw [hφ0, hφ'0.deriv] at hprod
    rw [hprod.deriv]
    ring
  -- Relate f, f', f'' at z to p, p', p'' at z
  have hf_eq_mul : f =ᶠ[𝓝 z] fun w ↦ w * p w := by
    filter_upwards [isOpen_ball.mem_nhds hz_mem] with w hw
    by_cases hw0 : w = 0
    · subst hw0
      simp [hA.map_zero]
    · rw [show p w = f w / w from hA.dslope_eq_div hw0, mul_div_cancel₀ _ hw0]
  have hf_val : f z = z * p z := hf_eq_mul.eq_of_nhds
  have hf'_ev : deriv f =ᶠ[𝓝 z] fun w ↦ p w + w * deriv p w := by
    filter_upwards [isOpen_ball.mem_nhds hz_mem] with w hw
    have hpw : HasDerivAt p (deriv p w) w :=
      (hp_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have hevw : f =ᶠ[𝓝 w] fun t ↦ t * p t := by
      filter_upwards [isOpen_ball.mem_nhds hw] with t ht
      by_cases ht0 : t = 0
      · subst ht0
        simp [hA.map_zero]
      · rw [show p t = f t / t from hA.dslope_eq_div ht0, mul_div_cancel₀ _ ht0]
    rw [hevw.deriv_eq]
    simpa [one_mul] using ((hasDerivAt_id' w).fun_mul hpw).deriv
  have hf'_val : deriv f z = p z + z * deriv p z := hf'_ev.eq_of_nhds
  have hf''_val : deriv (deriv f) z = 2 * deriv p z + z * deriv (deriv p) z := by
    rw [hf'_ev.deriv_eq]
    have h := hp_at.fun_add ((hasDerivAt_id' z).fun_mul hp'_at)
    rw [h.deriv]
    ring
  -- Express b_{-1}, b_0, b_1 in terms of c_0, c_1, c_2
  let c₀ : ℂ := q 0
  let c₁ : ℂ := deriv q 0
  let c₂ : ℂ := deriv (deriv q) 0 / 2
  have hc₀_eq : c₀ = p z := by
    dsimp [c₀, q]
    rw [hφ0]
  have hb_m1 : z * c₀ = f z := by rw [hc₀_eq, hf_val]
  have hzz'_pow : starRingEnd ℂ z * z = (r : ℂ) ^ 2 := by simpa using hzz'
  have hb0_eq : z * c₁ + (1 + ((r ^ 2 : ℝ) : ℂ)) * c₀ =
      (s : ℂ) * deriv f z + 2 * starRingEnd ℂ z * f z := by
    dsimp [c₁]
    rw [hq'_0, hc₀_eq, hf'_val, hf_val]
    dsimp [s]
    push_cast
    linear_combination -2 * p z * hzz'_pow
  have hb1_eq : z * c₂ + (1 + ((r ^ 2 : ℝ) : ℂ)) * c₁ + starRingEnd ℂ z * c₀ =
      ((s : ℂ) ^ 2 / 2) * deriv (deriv f) z + starRingEnd ℂ z * (s : ℂ) * deriv f z +
        (starRingEnd ℂ z) ^ 2 * f z := by
    dsimp [c₁, c₂]
    rw [hq'_0, hq''_0, hc₀_eq, hf''_val, hf'_val, hf_val]
    dsimp [s]
    push_cast
    linear_combination (-2 * (1 - (r : ℂ) ^ 2) * deriv p z - starRingEnd ℂ z * p z) * hzz'_pow
  -- Exact integral identities for Re(b_0) and b_1 + conj(b_{-1})
  have hc₀_herg : c₀ = ((μ.real univ : ℝ) : ℂ) + (q 0).im * Complex.I := by
    have h0 := hq_eq 0 (mem_ball_self one_pos)
    rw [Measure.herglotzTransform_zero] at h0
    exact h0
  have hcont_c : Continuous fun ζ : Circle ↦ starRingEnd ℂ (ζ : ℂ) :=
    Complex.conjCLE.continuous.comp continuous_subtype_val
  have hint_c : Integrable (fun ζ : Circle ↦ starRingEnd ℂ (ζ : ℂ)) μ :=
    hcont_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_c2 : Integrable (fun ζ : Circle ↦ (starRingEnd ℂ (ζ : ℂ)) ^ 2) μ :=
    (hcont_c.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnorm_sq : ∀ ζ : Circle,
      ‖(ζ : ℂ) + z‖ ^ 2 = 2 * (z * starRingEnd ℂ (ζ : ℂ)).re + (1 + r ^ 2) := fun ζ ↦ by
    have hζ1 : Complex.normSq (ζ : ℂ) = 1 := by
      rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
    have hz_sq : Complex.normSq z = r ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, hz]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    rw [Complex.normSq_apply] at hζ1 hz_sq
    linarith
  have hb0_re_eq : (z * c₁ + (1 + ((r ^ 2 : ℝ) : ℂ)) * c₀).re =
      ∫ ζ : Circle, ‖(ζ : ℂ) + z‖ ^ 2 ∂μ := by
    have h1 : (z * c₁).re = ∫ ζ : Circle, 2 * (z * starRingEnd ℂ (ζ : ℂ)).re ∂μ := by
      dsimp [c₁]
      rw [hq_d1, show z * (2 * ∫ ζ : Circle, starRingEnd ℂ (ζ : ℂ) ∂μ) =
        ∫ ζ : Circle, 2 * (z * starRingEnd ℂ (ζ : ℂ)) ∂μ by
        rw [← integral_const_mul, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun ζ ↦ by ring)]
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm
        ((hint_c.const_mul z).const_mul 2)]
      refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
      simp [Complex.reCLM_apply]
    have h2 : ((1 + ((r ^ 2 : ℝ) : ℂ)) * c₀).re = ∫ _ : Circle, (1 + r ^ 2) ∂μ := by
      rw [hc₀_herg, integral_const, smul_eq_mul]
      simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [Complex.add_re, h1, h2, ← integral_add]
    · exact integral_congr_ae (ae_of_all _ fun ζ ↦ (hnorm_sq ζ).symm)
    · have hcont_re : Continuous fun ζ : Circle ↦ 2 * (z * starRingEnd ℂ (ζ : ℂ)).re :=
        continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul hcont_c))
      exact hcont_re.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · exact integrable_const _
  have hb1_add_eq : (z * c₂ + (1 + ((r ^ 2 : ℝ) : ℂ)) * c₁ + starRingEnd ℂ z * c₀) +
      starRingEnd ℂ (z * c₀) =
      2 * ∫ ζ : Circle, starRingEnd ℂ (ζ : ℂ) * ((‖(ζ : ℂ) + z‖ ^ 2 : ℝ) : ℂ) ∂μ := by
    have hconj_c₀ : starRingEnd ℂ c₀ = ((μ.real univ : ℝ) : ℂ) - (q 0).im * Complex.I := by
      rw [hc₀_herg]
      simp [sub_eq_add_neg]
    have hpair : starRingEnd ℂ z * c₀ + starRingEnd ℂ (z * c₀) =
        ∫ _ : Circle, 2 * starRingEnd ℂ z ∂μ := by
      rw [map_mul, hconj_c₀, hc₀_herg, integral_const, Complex.real_smul]
      ring
    have hterm1 : z * c₂ = ∫ ζ : Circle, 2 * z * (starRingEnd ℂ (ζ : ℂ)) ^ 2 ∂μ := by
      dsimp [c₂]
      rw [hq_d2, show z * (4 * (∫ ζ : Circle, (starRingEnd ℂ (ζ : ℂ)) ^ 2 ∂μ) / 2) =
        (2 * z) * ∫ ζ : Circle, (starRingEnd ℂ (ζ : ℂ)) ^ 2 ∂μ by ring, ← integral_const_mul]
    have hterm2 : (1 + ((r ^ 2 : ℝ) : ℂ)) * c₁ =
        ∫ ζ : Circle, 2 * (1 + ((r ^ 2 : ℝ) : ℂ)) * starRingEnd ℂ (ζ : ℂ) ∂μ := by
      dsimp [c₁]
      rw [hq_d1, show (1 + ((r ^ 2 : ℝ) : ℂ)) * (2 * ∫ ζ : Circle, starRingEnd ℂ (ζ : ℂ) ∂μ) =
        (2 * (1 + ((r ^ 2 : ℝ) : ℂ))) * ∫ ζ : Circle, starRingEnd ℂ (ζ : ℂ) ∂μ by ring,
        ← integral_const_mul]
    have hint1 : Integrable (fun ζ : Circle ↦ 2 * z * (starRingEnd ℂ (ζ : ℂ)) ^ 2) μ :=
      hint_c2.const_mul _
    have hint2 : Integrable
        (fun ζ : Circle ↦ 2 * (1 + ((r ^ 2 : ℝ) : ℂ)) * starRingEnd ℂ (ζ : ℂ)) μ :=
      hint_c.const_mul _
    have hint12 : Integrable (fun ζ : Circle ↦
        2 * z * (starRingEnd ℂ (ζ : ℂ)) ^ 2 +
          2 * (1 + ((r ^ 2 : ℝ) : ℂ)) * starRingEnd ℂ (ζ : ℂ)) μ :=
      hint1.add hint2
    rw [show (z * c₂ + (1 + ((r ^ 2 : ℝ) : ℂ)) * c₁ + starRingEnd ℂ z * c₀) +
        starRingEnd ℂ (z * c₀) =
        (z * c₂ + (1 + ((r ^ 2 : ℝ) : ℂ)) * c₁) +
          (starRingEnd ℂ z * c₀ + starRingEnd ℂ (z * c₀)) by ring,
      hterm1, hterm2, hpair, ← integral_add hint1 hint2,
      ← integral_add hint12 (integrable_const _), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
    dsimp only
    have hζ_mul : (ζ : ℂ) * starRingEnd ℂ (ζ : ℂ) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
      norm_num
    have hnormC : ((‖(ζ : ℂ) + z‖ ^ 2 : ℝ) : ℂ) =
        ((ζ : ℂ) + z) * starRingEnd ℂ ((ζ : ℂ) + z) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hnormC, map_add]
    have hmul_expand : ((ζ : ℂ) + z) * (starRingEnd ℂ (ζ : ℂ) + starRingEnd ℂ z) =
        (1 + ((r ^ 2 : ℝ) : ℂ)) + z * starRingEnd ℂ (ζ : ℂ) + (ζ : ℂ) * starRingEnd ℂ z := by
      linear_combination hζ_mul + hzz
    rw [hmul_expand]
    linear_combination -2 * starRingEnd ℂ z * hζ_mul
  -- Norm bound ‖b_1 + conj(b_{-1})‖ ≤ 2 Re(b_0)
  have hrobertson : ‖(z * c₂ + (1 + ((r ^ 2 : ℝ) : ℂ)) * c₁ + starRingEnd ℂ z * c₀) +
      starRingEnd ℂ (z * c₀)‖ ≤ 2 * (z * c₁ + (1 + ((r ^ 2 : ℝ) : ℂ)) * c₀).re := by
    rw [hb1_add_eq, hb0_re_eq, norm_mul, Complex.norm_ofNat]
    gcongr
    calc ‖∫ ζ : Circle, starRingEnd ℂ (ζ : ℂ) * ((‖(ζ : ℂ) + z‖ ^ 2 : ℝ) : ℂ) ∂μ‖
        ≤ ∫ ζ : Circle, ‖starRingEnd ℂ (ζ : ℂ) * ((‖(ζ : ℂ) + z‖ ^ 2 : ℝ) : ℂ)‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ = ∫ ζ : Circle, ‖(ζ : ℂ) + z‖ ^ 2 ∂μ := by
          refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
          dsimp only
          rw [norm_mul, RCLike.norm_conj, Circle.norm_coe, one_mul, Complex.norm_real,
            Real.norm_of_nonneg (sq_nonneg _)]
  -- Triangle inequality + Lemma A
  rw [hb1_eq, hb_m1, hb0_eq] at hrobertson
  have htri : ‖((s : ℂ) ^ 2 / 2) * deriv (deriv f) z + starRingEnd ℂ z * (s : ℂ) * deriv f z‖ ≤
      2 * s * ‖deriv f z‖ + (1 + 4 * r + r ^ 2) * ‖f z‖ := by
    have hsplit : ((s : ℂ) ^ 2 / 2) * deriv (deriv f) z + starRingEnd ℂ z * (s : ℂ) * deriv f z =
        (((s : ℂ) ^ 2 / 2) * deriv (deriv f) z + starRingEnd ℂ z * (s : ℂ) * deriv f z +
          (starRingEnd ℂ z) ^ 2 * f z + starRingEnd ℂ (f z)) -
        (starRingEnd ℂ (f z) + (starRingEnd ℂ z) ^ 2 * f z) := by ring
    have hb0_le : ((s : ℂ) * deriv f z + 2 * starRingEnd ℂ z * f z).re ≤
        s * ‖deriv f z‖ + 2 * r * ‖f z‖ := by
      calc ((s : ℂ) * deriv f z + 2 * starRingEnd ℂ z * f z).re
          ≤ ‖(s : ℂ) * deriv f z + 2 * starRingEnd ℂ z * f z‖ := Complex.re_le_norm _
        _ ≤ ‖(s : ℂ) * deriv f z‖ + ‖2 * starRingEnd ℂ z * f z‖ := norm_add_le _ _
        _ = s * ‖deriv f z‖ + 2 * r * ‖f z‖ := by
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le,
              Complex.norm_ofNat, RCLike.norm_conj, hz]
    have hrem : ‖starRingEnd ℂ (f z) + (starRingEnd ℂ z) ^ 2 * f z‖ ≤
        (1 + r ^ 2) * ‖f z‖ := by
      calc ‖starRingEnd ℂ (f z) + (starRingEnd ℂ z) ^ 2 * f z‖
          ≤ ‖starRingEnd ℂ (f z)‖ + ‖(starRingEnd ℂ z) ^ 2 * f z‖ := norm_add_le _ _
        _ = (1 + r ^ 2) * ‖f z‖ := by
            rw [RCLike.norm_conj, norm_mul, norm_pow, RCLike.norm_conj, hz]
            ring
    calc ‖((s : ℂ) ^ 2 / 2) * deriv (deriv f) z + starRingEnd ℂ z * (s : ℂ) * deriv f z‖
        ≤ ‖((s : ℂ) ^ 2 / 2) * deriv (deriv f) z + starRingEnd ℂ z * (s : ℂ) * deriv f z +
            (starRingEnd ℂ z) ^ 2 * f z + starRingEnd ℂ (f z)‖ +
          ‖starRingEnd ℂ (f z) + (starRingEnd ℂ z) ^ 2 * f z‖ := by
            conv_lhs => rw [hsplit]
            exact norm_sub_le _ _
      _ ≤ 2 * (s * ‖deriv f z‖ + 2 * r * ‖f z‖) + (1 + r ^ 2) * ‖f z‖ := by linarith
      _ = 2 * s * ‖deriv f z‖ + (1 + 4 * r + r ^ 2) * ‖f z‖ := by ring
  -- Convert via multiplication by 2 z / (s^2 f'(z)) and Lemma A
  have hfz_ne : f z ≠ 0 := hf.ne_zero hz_mem hz0
  have hlemA := norm_mul_deriv_div_ge_of_isCloseToStarId hf hr1 hz hz0
  rw [norm_div, norm_mul, hz] at hlemA
  have hratio : ‖f z‖ / ‖deriv f z‖ ≤ r * s / (1 - 2 * r - r ^ 2) := by
    have hf'_pos : 0 < ‖deriv f z‖ := norm_pos_iff.mpr hf'_ne
    have hfz_pos : 0 < ‖f z‖ := norm_pos_iff.mpr hfz_ne
    rw [div_le_div_iff₀ hf'_pos hd_pos]
    rw [div_le_div_iff₀ hs_pos hfz_pos] at hlemA
    dsimp [s]
    linarith
  have hlhs_eq : z * deriv (deriv f) z / deriv f z + 2 * (r : ℂ) ^ 2 / (1 - (r : ℂ) ^ 2) =
      (2 * z / ((s : ℂ) ^ 2 * deriv f z)) *
        (((s : ℂ) ^ 2 / 2) * deriv (deriv f) z + starRingEnd ℂ z * (s : ℂ) * deriv f z) := by
    have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    have h1rC : 1 - (r : ℂ) ^ 2 ≠ 0 := by simpa [s] using hsC
    have hzz_pow : z * starRingEnd ℂ z = (r : ℂ) ^ 2 := by simpa using hzz
    dsimp [s] at hsC ⊢
    push_cast
    field_simp [hf'_ne, h1rC]
    linear_combination -2 * deriv f z * hzz_pow
  have hf'_pos : 0 < ‖deriv f z‖ := norm_pos_iff.mpr hf'_ne
  have hfac_pos : 0 ≤ 2 * r / (s ^ 2 * ‖deriv f z‖) := by positivity
  calc ‖z * deriv (deriv f) z / deriv f z + 2 * (r : ℂ) ^ 2 / (1 - (r : ℂ) ^ 2)‖
      = (2 * r / (s ^ 2 * ‖deriv f z‖)) *
          ‖((s : ℂ) ^ 2 / 2) * deriv (deriv f) z + starRingEnd ℂ z * (s : ℂ) * deriv f z‖ := by
        rw [hlhs_eq, norm_mul, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, hz,
          Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
    _ ≤ (2 * r / (s ^ 2 * ‖deriv f z‖)) *
          (2 * s * ‖deriv f z‖ + (1 + 4 * r + r ^ 2) * ‖f z‖) :=
        mul_le_mul_of_nonneg_left htri hfac_pos
    _ = 4 * r / s + (2 * r * (1 + 4 * r + r ^ 2) / s ^ 2) * (‖f z‖ / ‖deriv f z‖) := by
        field_simp [hs_pos.ne', hf'_pos.ne']
        ring
    _ ≤ 4 * r / s + (2 * r * (1 + 4 * r + r ^ 2) / s ^ 2) * (r * s / (1 - 2 * r - r ^ 2)) := by
        gcongr
    _ = (4 * r - 6 * r ^ 2 + 4 * r ^ 3 + 2 * r ^ 4) / ((1 - r ^ 2) * (1 - 2 * r - r ^ 2)) := by
        dsimp [s]
        have hs2 : (1 - r ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hs_pos.ne'
        have hmul : (1 - r ^ 2) * (1 - 2 * r - r ^ 2) ≠ 0 := mul_ne_zero hs_pos.ne' hd_pos.ne'
        rw [div_mul_div_comm, div_add_div _ _ hs_pos.ne' (mul_ne_zero hs2 hd_pos.ne'),
          div_eq_div_iff (mul_ne_zero hs_pos.ne' (mul_ne_zero hs2 hd_pos.ne')) hmul]
        ring

/-- Real-part lower bound on $1 + z f''(z) / f'(z)$ for `f` in `IsCloseToStarId` on
$B(0, \sqrt{2} - 1)$:
$$\frac{(1 - r)(1 - 5r - 3r^2 - r^3)}{(1 - r^2)(1 - 2r - r^2)} \le
  \mathrm{Re}\left(1 + \frac{z f''(z)}{f'(z)}\right).$$ -/
theorem re_one_add_mul_deriv_deriv_div_ge_of_isCloseToStarId {f : ℂ → ℂ} (hf : IsCloseToStarId f)
    {z : ℂ} {r : ℝ} (hr : r < Real.sqrt 2 - 1) (hz : ‖z‖ = r) :
    (1 - r) * (1 - 5 * r - 3 * r ^ 2 - r ^ 3) / ((1 - r ^ 2) * (1 - 2 * r - r ^ 2)) ≤
      (1 + z * deriv (deriv f) z / deriv f z).re := by
  have hr0 : 0 ≤ r := hz ▸ norm_nonneg z
  have hr1 : r < 1 := hr.trans sqrt_two_sub_one_lt_one
  have hs_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hd_pos : 0 < 1 - 2 * r - r ^ 2 := one_sub_two_mul_sub_sq_pos hr0 hr
  have hdisk := norm_mul_deriv_deriv_div_add_le_of_isCloseToStarId hf hr hz
  set w : ℂ := z * deriv (deriv f) z / deriv f z + 2 * (r : ℂ) ^ 2 / (1 - (r : ℂ) ^ 2)
  have hre_neg : -w.re ≤ ‖w‖ := by
    simpa [Complex.neg_re, norm_neg] using Complex.re_le_norm (-w)
  have hw_re : w.re = (z * deriv (deriv f) z / deriv f z).re + 2 * r ^ 2 / (1 - r ^ 2) := by
    dsimp [w]
    congr 1
    have hcast : (2 * (r : ℂ) ^ 2 / (1 - (r : ℂ) ^ 2)) =
        (((2 * r ^ 2 / (1 - r ^ 2) : ℝ) : ℂ)) := by
      push_cast
      ring
    rw [hcast, Complex.ofReal_re]
  rw [Complex.add_re, Complex.one_re]
  have halg : (1 - r) * (1 - 5 * r - 3 * r ^ 2 - r ^ 3) / ((1 - r ^ 2) * (1 - 2 * r - r ^ 2)) =
      1 - 2 * r ^ 2 / (1 - r ^ 2) -
        (4 * r - 6 * r ^ 2 + 4 * r ^ 3 + 2 * r ^ 4) / ((1 - r ^ 2) * (1 - 2 * r - r ^ 2)) := by
    have hmul : (1 - r ^ 2) * (1 - 2 * r - r ^ 2) ≠ 0 := mul_ne_zero hs_pos.ne' hd_pos.ne'
    have h1 : 1 - 2 * r ^ 2 / (1 - r ^ 2) = (1 - 3 * r ^ 2) / (1 - r ^ 2) := by
      rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff hs_pos.ne']
      ring
    rw [h1, div_sub_div _ _ hs_pos.ne' hmul, div_eq_div_iff hmul (mul_ne_zero hs_pos.ne' hmul)]
    ring
  linarith

end HerglotzRobertson

/-! ### Theorem A (Reade–Ogawa–Sakaguchi): sharp radius of convexity -/

section TheoremA

/-- The cubic polynomial $1 - 5r - 3r^2 - r^3$ governing the sharp radius of convexity of
`IsCloseToStarId` (Theorem A). -/
def closeToStarConvexityPoly (r : ℝ) : ℝ :=
  1 - 5 * r - 3 * r ^ 2 - r ^ 3

/-- Definitional unfolding of `closeToStarConvexityPoly`. -/
theorem closeToStarConvexityPoly_def :
    closeToStarConvexityPoly = fun r ↦ 1 - 5 * r - 3 * r ^ 2 - r ^ 3 := by rfl

/-- Evaluation of `closeToStarConvexityPoly` at `r`. -/
@[simp, grind =]
theorem closeToStarConvexityPoly_apply (r : ℝ) :
    closeToStarConvexityPoly r = 1 - 5 * r - 3 * r ^ 2 - r ^ 3 := by rfl

private lemma strictAntiOn_closeToStarConvexityPoly :
    StrictAntiOn closeToStarConvexityPoly (Set.Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  simp only [Set.mem_Ici] at hr₁ hr₂
  simp only [closeToStarConvexityPoly_apply]
  have h2 : r₁ ^ 2 < r₂ ^ 2 := sq_lt_sq' (by linarith) hlt
  have h3 : r₁ ^ 3 < r₂ ^ 3 := pow_lt_pow_left₀ hlt hr₁ (by norm_num)
  linarith

private lemma closeToStarConvexityRadius_exists :
    ∃ r₀ ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 - 1),
      IsLeast {r ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 - 1) | closeToStarConvexityPoly r = 0} r₀ ∧
        (∀ r ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 - 1), closeToStarConvexityPoly r = 0 ↔ r = r₀) ∧
        (∀ r ∈ Set.Ico 0 r₀, 0 < closeToStarConvexityPoly r) ∧
        (∀ r ∈ Set.Ioo r₀ (Real.sqrt 2 - 1), closeToStarConvexityPoly r < 0) := by
  have h18 : (180 / 1000 : ℝ) < Real.sqrt 2 - 1 := by
    have h : (1180 / 1000 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  have hcont : ContinuousOn closeToStarConvexityPoly (Set.Ico 0 (Real.sqrt 2 - 1)) := by
    rw [closeToStarConvexityPoly_def]
    fun_prop
  have hanti : StrictAntiOn closeToStarConvexityPoly (Set.Ico 0 (Real.sqrt 2 - 1)) :=
    strictAntiOn_closeToStarConvexityPoly.mono fun _ h ↦ h.1
  exact exists_unique_isLeast_root_Ioo_of_strictAntiOn hcont hanti
    (by norm_num [closeToStarConvexityPoly_apply])
    ⟨180 / 1000, ⟨by norm_num, h18⟩, by norm_num [closeToStarConvexityPoly_apply]⟩

/-- The sharp radius of convexity $r_0 \approx 0.179\ldots$ for `IsCloseToStarId`, defined as the
unique root of `closeToStarConvexityPoly` in $(0, \sqrt{2} - 1)$ (Theorem A). -/
noncomputable def closeToStarConvexityRadius : ℝ :=
  sInf {r ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 - 1) | closeToStarConvexityPoly r = 0}

/-- Definitional unfolding of `closeToStarConvexityRadius`. -/
theorem closeToStarConvexityRadius_def :
    closeToStarConvexityRadius =
      sInf {r ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 - 1) | closeToStarConvexityPoly r = 0} := rfl

/-- Characterization of `closeToStarConvexityRadius` as the unique root of
$1 - 5r - 3r^2 - r^3 = 0$ in $(0, \sqrt{2} - 1)$ with strict sign separation. -/
theorem closeToStarConvexityRadius_spec :
    closeToStarConvexityRadius ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 - 1) ∧
      IsLeast {r ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 - 1) | closeToStarConvexityPoly r = 0}
        closeToStarConvexityRadius ∧
      (∀ r ∈ Set.Ioo (0 : ℝ) (Real.sqrt 2 - 1),
        closeToStarConvexityPoly r = 0 ↔ r = closeToStarConvexityRadius) ∧
      (∀ r ∈ Set.Ico 0 closeToStarConvexityRadius, 0 < closeToStarConvexityPoly r) ∧
      (∀ r ∈ Set.Ioo closeToStarConvexityRadius (Real.sqrt 2 - 1),
        closeToStarConvexityPoly r < 0) := by
  obtain ⟨r₀, hr₀, hleast, huniq, hpos, hneg⟩ := closeToStarConvexityRadius_exists
  rw [closeToStarConvexityRadius_def, hleast.csInf_eq]
  exact ⟨hr₀, hleast, huniq, hpos, hneg⟩

/-- Evaluation at the convexity radius:
`closeToStarConvexityPoly closeToStarConvexityRadius = 0`. -/
theorem closeToStarConvexityPoly_closeToStarConvexityRadius :
    closeToStarConvexityPoly closeToStarConvexityRadius = 0 :=
  closeToStarConvexityRadius_spec.2.1.1.2

/-- Numerical enclosure $0.179 < r_0 < 0.180$ for `closeToStarConvexityRadius`. -/
theorem closeToStarConvexityRadius_bounds :
    (179 / 1000 : ℝ) < closeToStarConvexityRadius ∧
      closeToStarConvexityRadius < 180 / 1000 := by
  obtain ⟨hr₀_mem, hr₀_least, _, _, _⟩ := closeToStarConvexityRadius_spec
  have hzero : closeToStarConvexityPoly closeToStarConvexityRadius = 0 := hr₀_least.1.2
  have h179 : 0 < closeToStarConvexityPoly (179 / 1000) := by
    norm_num [closeToStarConvexityPoly_apply]
  have h180 : closeToStarConvexityPoly (180 / 1000) < 0 := by
    norm_num [closeToStarConvexityPoly_apply]
  constructor
  · by_contra hle
    push Not at hle
    have hge := strictAntiOn_closeToStarConvexityPoly.antitoneOn hr₀_mem.1.le (by norm_num) hle
    linarith
  · by_contra hle
    push Not at hle
    have hge := strictAntiOn_closeToStarConvexityPoly.antitoneOn (by norm_num) hr₀_mem.1.le hle
    linarith

/-- Theorem A (Reade–Ogawa–Sakaguchi, lines 445–455): the sharp radius of
convexity of order `0` for `IsCloseToStarId` is `closeToStarConvexityRadius`
($r_0 \approx 0.179\ldots$). -/
theorem radiusOfConvexityOfOrder_zero_closeToStarId :
    radiusOfConvexityOfOrder 0 {f | IsCloseToStarId f} = closeToStarConvexityRadius ∧
      (∀ f, IsCloseToStarId f → IsConvexOfOrderAtRadius 0 f closeToStarConvexityRadius) ∧
      ∀ r ∈ Set.Ioc closeToStarConvexityRadius 1,
        ¬ ∀ f, IsCloseToStarId f → IsConvexOfOrderAtRadius 0 f r := by
  obtain ⟨hr₀_mem, _, _, hpos_lt, hneg_gt⟩ := closeToStarConvexityRadius_spec
  have hr₀_lt1 : closeToStarConvexityRadius < 1 := hr₀_mem.2.trans sqrt_two_sub_one_lt_one
  have hconv : ∀ f, IsCloseToStarId f → IsConvexOfOrderAtRadius 0 f closeToStarConvexityRadius := by
    intro f hf
    refine isConvexOfOrderAtRadius_iff.mpr fun z hz ↦ ?_
    have hz_lt : ‖z‖ < closeToStarConvexityRadius := mem_ball_zero_iff.mp hz
    have hz_sq : ‖z‖ < Real.sqrt 2 - 1 := hz_lt.trans hr₀_mem.2
    have hz_lt1 : ‖z‖ < 1 := hz_sq.trans sqrt_two_sub_one_lt_one
    refine ⟨deriv_ne_zero_of_isCloseToStarId hf (mem_ball_zero_iff.mpr hz_sq), ?_⟩
    have hlb := re_one_add_mul_deriv_deriv_div_ge_of_isCloseToStarId hf hz_sq rfl
    have hnum_pos : 0 < (1 - ‖z‖) * (1 - 5 * ‖z‖ - 3 * ‖z‖ ^ 2 - ‖z‖ ^ 3) :=
      mul_pos (by linarith) (hpos_lt ‖z‖ ⟨norm_nonneg z, hz_lt⟩)
    have hden_pos : 0 < (1 - ‖z‖ ^ 2) * (1 - 2 * ‖z‖ - ‖z‖ ^ 2) :=
      mul_pos (by nlinarith [norm_nonneg z]) (one_sub_two_mul_sub_sq_pos (norm_nonneg z) hz_sq)
    exact (div_pos hnum_pos hden_pos).trans_le hlb
  have hnot : ∀ r ∈ Set.Ioc closeToStarConvexityRadius 1,
      ¬ ∀ f, IsCloseToStarId f → IsConvexOfOrderAtRadius 0 f r := by
    intro r hr hall
    have hmin_gt : closeToStarConvexityRadius < min r (Real.sqrt 2 - 1) :=
      lt_min hr.1 hr₀_mem.2
    let s : ℝ := (closeToStarConvexityRadius + min r (Real.sqrt 2 - 1)) / 2
    have hs_gt : closeToStarConvexityRadius < s := by
      dsimp [s]
      linarith
    have hs_lt_r : s < r := by
      dsimp [s]
      linarith [min_le_left r (Real.sqrt 2 - 1)]
    have hs_lt_sq : s < Real.sqrt 2 - 1 := by
      dsimp [s]
      linarith [min_le_right r (Real.sqrt 2 - 1)]
    have hs_pos : 0 < s := hr₀_mem.1.trans hs_gt
    have hs_mem : -(s : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
      exact hs_lt_r
    have hpos_val :=
      (isConvexOfOrderAtRadius_iff.mp (hall closeToStarExtremalPlus
        isCloseToStarId_closeToStarExtremalPlus) (-(s : ℂ)) hs_mem).2
    have hden_pos : 0 < 1 - 2 * s - s ^ 2 := one_sub_two_mul_sub_sq_pos hs_pos.le hs_lt_sq
    have hne1 : -(s : ℂ) ≠ 1 := by
      intro h
      have hre := congr_arg Complex.re h
      simp at hre
      linarith
    have hval := mul_deriv_deriv_div_closeToStarExtremalPlus hne1
    rw [hval] at hpos_val
    have hcast : 1 + 4 * -(s : ℂ) / ((1 - -(s : ℂ)) * (1 + 2 * -(s : ℂ) - (-(s : ℂ)) ^ 2)) =
        (((closeToStarConvexityPoly s / ((1 + s) * (1 - 2 * s - s ^ 2)) : ℝ)) : ℂ) := by
      have h1s : (1 : ℂ) + (s : ℂ) ≠ 0 := by
        have hcast_1s : (1 : ℂ) + (s : ℂ) = (((1 + s : ℝ) : ℂ)) := by
          push_cast
          ring
        rw [hcast_1s]
        exact Complex.ofReal_ne_zero.mpr (by linarith)
      have hdC : (1 : ℂ) - 2 * (s : ℂ) - (s : ℂ) ^ 2 ≠ 0 := by
        have hcast_d : (1 : ℂ) - 2 * (s : ℂ) - (s : ℂ) ^ 2 =
            (((1 - 2 * s - s ^ 2 : ℝ) : ℂ)) := by
          push_cast
          ring
        rw [hcast_d]
        exact Complex.ofReal_ne_zero.mpr hden_pos.ne'
      have hprodC : ((1 : ℂ) + (s : ℂ)) * ((1 : ℂ) - 2 * (s : ℂ) - (s : ℂ) ^ 2) ≠ 0 :=
        mul_ne_zero h1s hdC
      simp only [closeToStarConvexityPoly_apply]
      push_cast
      rw [show (1 : ℂ) - -(s : ℂ) = 1 + (s : ℂ) by ring,
        show (1 : ℂ) + 2 * -(s : ℂ) - (-(s : ℂ)) ^ 2 = 1 - 2 * (s : ℂ) - (s : ℂ) ^ 2 by ring,
        one_add_div hprodC, div_eq_div_iff hprodC hprodC]
      ring
    rw [hcast, Complex.ofReal_re] at hpos_val
    have hneg : closeToStarConvexityPoly s < 0 := hneg_gt s ⟨hs_gt, hs_lt_sq⟩
    have hdiv_neg : closeToStarConvexityPoly s / ((1 + s) * (1 - 2 * s - s ^ 2)) < 0 :=
      div_neg_of_neg_of_pos hneg (mul_pos (by linarith) hden_pos)
    linarith
  refine ⟨?_, hconv, hnot⟩
  rw [radiusOfConvexityOfOrder_def]
  have hmem : closeToStarConvexityRadius ∈
      {r : ℝ | r ∈ Set.Ioc 0 1 ∧ ∀ f ∈ {g | IsCloseToStarId g}, IsConvexOfOrderAtRadius 0 f r} :=
    ⟨⟨hr₀_mem.1, hr₀_lt1.le⟩, hconv⟩
  have hbdd : BddAbove
      {r : ℝ | r ∈ Set.Ioc 0 1 ∧ ∀ f ∈ {g | IsCloseToStarId g}, IsConvexOfOrderAtRadius 0 f r} :=
    ⟨1, fun _ hr ↦ hr.1.2⟩
  refine le_antisymm ?_ (le_csSup hbdd hmem)
  refine csSup_le ⟨closeToStarConvexityRadius, hmem⟩ fun r hr ↦ ?_
  by_contra hgt
  push Not at hgt
  exact hnot r ⟨hgt, hr.1.2⟩ hr.2

end TheoremA

end Papers.arxiv_2408_15544
