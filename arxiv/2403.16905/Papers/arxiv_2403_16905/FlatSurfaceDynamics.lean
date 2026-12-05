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

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecificLimits.Basic
public import Papers.arxiv_2403_16905.ReducedMappings

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Flat-Surface Region Dynamics of the Two-Collision Mapping

This module formalizes the restriction of the leading-order two-collision mapping to the
Zhou–Kadanoff flat-surface invariant line $\varphi_2 = 0$ and the classification of its
one-dimensional hyperbolic dynamics (Proposition 4) from Section 3.3 of Théophile Dolmaire and
Juan J. L. Velázquez, *Properties of some dynamical systems for three collapsing inelastic
particles* (`arXiv:2403.16905v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_16905.flatSurfaceMap`, `Papers.arxiv_2403_16905.flatFixedMinus`,
  `Papers.arxiv_2403_16905.flatFixedPlus`: 1D double-iteration map $f(x)$ on $\varphi_2 = 0$ and
  fixed points $\varphi_1^\pm = (\alpha \pm \sqrt{\alpha^2 - 4r}) / 2$.
* `Papers.arxiv_2403_16905.twoCollisionMap_snd_zero_eq_flatSurfaceMap`,
  `Papers.arxiv_2403_16905.Icc_flatFixedPlus_prod_zero_subset_twoCollisionDomain`: reduction of
  `twoCollisionMap` on $\varphi_2 = 0$ and global well-posedness on $[0, \varphi_1^+] \times \{0\}$.
* `Papers.arxiv_2403_16905.hasDerivAt_flatSurfaceMap`,
  `Papers.arxiv_2403_16905.abs_deriv_flatSurfaceMap_flatFixedMinus_lt_one`,
  `Papers.arxiv_2403_16905.one_lt_abs_deriv_flatSurfaceMap_flatFixedPlus`: derivative and
  hyperbolic stability/instability bounds at $\varphi_1^\pm$.
* `Papers.arxiv_2403_16905.flatSurfaceMap_dynamics_subcritical`,
  `Papers.arxiv_2403_16905.flatSurfaceMap_dynamics_critical`,
  `Papers.arxiv_2403_16905.flatSurfaceMap_dynamics_supercritical`: Proposition 4 trichotomy in
  terms of the sharp discriminant $\alpha^2 - 4r$.

## Source correspondence

* Section 3.3 (`Article_formel.tex:757-811`),
  `\label{EQUATSS4.1DoublIteraPhi20}`: `flatSurfaceMap`, `flatSurfaceMap_eq_div`,
  `twoCollisionMap_snd_zero_eq_flatSurfaceMap`, `flatFixedMinus`, `flatFixedPlus`,
  `hasDerivAt_flatSurfaceMap`, `deriv_flatSurfaceMap_eq_one_iff`, `flatSurfaceMap_pos_on_Ico`.
* Section 3.3 (`Article_formel.tex:812-834`), Proposition 4:
  `erratum_prop4_interval_invariance_counterexample`, `erratum_prop4_discriminant_counterexample`,
  `flatSurfaceMap_dynamics_subcritical`, `flatSurfaceMap_critical_moebius_conj`,
  `flatSurfaceMap_dynamics_critical`, `flatSurfaceMap_dynamics_supercritical`.

## Formalization Notes

* In Section 3.3 of `arXiv:2403.16905v1` (`Article_formel.tex:810-813`), Proposition 4 calls
  $[0, \alpha - r / \alpha) \times \{0\}$ forward-invariant. Since $f(x) \to +\infty$ as
  $x \to (\alpha - r / \alpha)^-$, points near $\alpha - r / \alpha$ map above $\alpha$ in one step
  (`erratum_prop4_interval_invariance_counterexample`); $[0, \alpha - r / \alpha)$ is the one-step
  positivity locus (`flatSurfaceMap_pos_on_Ico`), whereas $[0, \varphi_1^+]$ and $[0, \varphi_1^+)$
  are forward-invariant when $\alpha^2 \ge 4r$ (`flatSurfaceMap_mapsTo_Icc_flatFixedPlus`).
* In Proposition 4 (`Article_formel.tex:819-833`), after deriving
  $\varphi_1(\alpha - \varphi_1) = r$ with discriminant $\alpha^2 - 4r$ on line 789, lines 819–827
  misprint the discriminant as $\alpha^2 - r$ and repeat $\alpha^2 - r < 0$ in the third bullet
  (`erratum_prop4_discriminant_counterexample`). The sharp trichotomy in $\alpha^2 - 4r$ is proved
  in `flatSurfaceMap_dynamics_subcritical`, `flatSurfaceMap_dynamics_critical`, and
  `flatSurfaceMap_dynamics_supercritical`.
-/

public section

namespace Papers.arxiv_2403_16905

/-! ### One-dimensional flat-surface map and reduction of `twoCollisionMap` -/

/-- One-dimensional double-iteration mapping $f(x) = r / \alpha + (r^2 / \alpha) /
(\alpha(\alpha - x) - r)$ on the invariant line $\varphi_2 = 0$. -/
noncomputable def flatSurfaceMap (r α x : ℝ) : ℝ :=
  r / α + (r ^ 2 / α) / (α * (α - x) - r)

theorem flatSurfaceMap_def :
    flatSurfaceMap = fun r α x ↦ r / α + (r ^ 2 / α) / (α * (α - x) - r) := by rfl

theorem flatSurfaceMap_eq (r α x : ℝ) :
    flatSurfaceMap r α x = r / α + (r ^ 2 / α) / (α * (α - x) - r) := by rfl

/-- Single-fraction form $r(\alpha - x) / (\alpha(\alpha - x) - r)$ away from the asymptote. -/
theorem flatSurfaceMap_eq_div {r α x : ℝ} (hα : α ≠ 0) (hden : α * (α - x) - r ≠ 0) :
    flatSurfaceMap r α x = r * (α - x) / (α * (α - x) - r) := by
  rw [flatSurfaceMap_eq]; field_simp [hα, hden]; ring

@[simp, grind =]
theorem flatSurfaceMap_self {r α : ℝ} (hr : r ≠ 0) (hα : α ≠ 0) :
    flatSurfaceMap r α α = 0 := by
  rw [flatSurfaceMap_eq_div hα (by simp [hr])]; simp

/-- Displacement identity $f(x) - x = (x^2 - \alpha x + r) / ((\alpha - r / \alpha) - x)$. -/
theorem flatSurfaceMap_sub_self {r α x : ℝ} (hα : α ≠ 0) (hx : x ≠ α - r / α) :
    flatSurfaceMap r α x - x = (x ^ 2 - α * x + r) / ((α - r / α) - x) := by
  set d := (α - r / α) - x
  have hd : d ≠ 0 := sub_ne_zero.mpr hx.symm
  have hden_eq : α * (α - x) - r = α * d := by dsimp only [d]; field_simp [hα]; ring
  rw [flatSurfaceMap_eq_div hα (hden_eq ▸ mul_ne_zero hα hd), hden_eq]
  field_simp [hα, hd]; linear_combination x * hden_eq

/-- Forward invariance of $\{\varphi_2 = 0\}$ under `oneCollisionMap` and `twoCollisionMap`. -/
theorem oneCollisionMap_mapsTo_flat (r a b θ : ℝ) :
    Set.MapsTo (oneCollisionMap r a b θ) {p : ℝ × ℝ | p.2 = 0} {p : ℝ × ℝ | p.2 = 0} := by
  rintro ⟨x, y⟩ (rfl : y = 0); simp

/-- Forward invariance of $\{\varphi_2 = 0\}$ under `twoCollisionMap`. -/
theorem twoCollisionMap_mapsTo_flat (r a b θ : ℝ) :
    Set.MapsTo (twoCollisionMap r a b θ) {p : ℝ × ℝ | p.2 = 0} {p : ℝ × ℝ | p.2 = 0} := by
  rintro ⟨x, y⟩ (rfl : y = 0); simp

/-- Well-definedness of `twoCollisionMap` at $(x, 0)$. -/
theorem isTwoCollisionWellDefined_snd_zero_iff (r a b θ x : ℝ) :
    IsTwoCollisionWellDefined r a b θ (x, 0) ↔
      x ≠ reducedAlpha r θ ∧ reducedAlpha r θ * (reducedAlpha r θ - x) - r ≠ 0 := by
  rw [isTwoCollisionWellDefined_iff, isOneCollisionWellDefined_iff,
    isOneCollisionWellDefined_iff, oneCollisionMap_snd_zero, oneCollisionDenom_snd_zero,
    oneCollisionDenom_snd_zero]
  set α := reducedAlpha r θ
  constructor
  · rintro ⟨⟨-, h1⟩, ⟨-, h2⟩⟩
    exact ⟨fun h ↦ h1 (by simp [h]), fun hden ↦ h2 (by field_simp [h1]; linarith)⟩
  · rintro ⟨hx, hden⟩
    have h1 : α - x ≠ 0 := sub_ne_zero.mpr hx.symm
    refine ⟨⟨by norm_num, h1⟩, ⟨by norm_num, fun h2 ↦ hden ?_⟩⟩
    have := congr_arg (· * (α - x)) h2
    rwa [sub_mul, div_mul_cancel₀ _ h1, zero_mul] at this

/-- Reduction of `twoCollisionMap` on $\varphi_2 = 0$ to `flatSurfaceMap`. -/
theorem twoCollisionMap_snd_zero_eq_flatSurfaceMap (r a b θ x : ℝ)
    (hα : reducedAlpha r θ ≠ 0) (hx : x ≠ reducedAlpha r θ)
    (hden : reducedAlpha r θ * (reducedAlpha r θ - x) - r ≠ 0) :
    twoCollisionMap r a b θ (x, 0) = (flatSurfaceMap r (reducedAlpha r θ) x, 0) := by
  ext
  · rw [twoCollisionMap_snd_zero_fst_eq_div r a b θ x (sub_ne_zero.mpr hx.symm),
      flatSurfaceMap_eq_div hα hden]
  · exact twoCollisionMap_snd_zero_snd r a b θ x

/-- Well-definedness and flat-surface reduction of `twoCollisionMap` on
$[0, \alpha - r / \alpha)$. -/
theorem twoCollisionMap_snd_zero_eq_flatSurfaceMap_of_mem_Ico {r α : ℝ} (a b θ : ℝ)
    (hr : 0 < r) (hα_eq : α = reducedAlpha r θ) (hα : 0 < α)
    {x : ℝ} (hx : x ∈ Set.Ico 0 (α - r / α)) :
    IsTwoCollisionWellDefined r a b θ (x, 0) ∧
      twoCollisionMap r a b θ (x, 0) = (flatSurfaceMap r α x, 0) := by
  subst hα_eq
  set α₀ := reducedAlpha r θ
  have hx_lt_α : x < α₀ := by linarith [hx.2, div_pos hr hα]
  have hden_pos : 0 < α₀ * (α₀ - x) - r := by
    linarith [(div_lt_iff₀ hα).mp (show r / α₀ < α₀ - x by linarith [hx.2])]
  rw [isTwoCollisionWellDefined_snd_zero_iff]
  exact ⟨⟨hx_lt_α.ne, hden_pos.ne'⟩,
    twoCollisionMap_snd_zero_eq_flatSurfaceMap r a b θ x hα.ne' hx_lt_α.ne hden_pos.ne'⟩

/-- Positivity of `flatSurfaceMap` and its denominator on $[0, \alpha - r / \alpha)$. -/
theorem flatSurfaceMap_pos_on_Ico {r α x : ℝ} (hr : 0 < r) (hα : 0 < α)
    (hx : x ∈ Set.Ico 0 (α - r / α)) :
    0 < α * (α - x) - r ∧ 0 < flatSurfaceMap r α x := by
  have hx_lt_α : x < α := by linarith [hx.2, div_pos hr hα]
  have hden_pos : 0 < α * (α - x) - r := by
    linarith [(div_lt_iff₀ hα).mp (show r / α < α - x by linarith [hx.2])]
  rw [flatSurfaceMap_eq_div hα.ne' hden_pos.ne']
  exact ⟨hden_pos, div_pos (mul_pos hr (sub_pos.mpr hx_lt_α)) hden_pos⟩

/-- Negativity of `flatSurfaceMap` and its denominator on $(\alpha - r / \alpha, \alpha)$. -/
theorem flatSurfaceMap_neg_on_Ioo {r α x : ℝ} (hr : 0 < r) (hα : 0 < α)
    (hx : x ∈ Set.Ioo (α - r / α) α) :
    α * (α - x) - r < 0 ∧ flatSurfaceMap r α x < 0 := by
  have hden_neg : α * (α - x) - r < 0 := by
    linarith [(lt_div_iff₀ hα).mp (show α - x < r / α by linarith [hx.1])]
  rw [flatSurfaceMap_eq_div hα.ne' hden_neg.ne]
  exact ⟨hden_neg, div_neg_of_pos_of_neg (mul_pos hr (sub_pos.mpr hx.2)) hden_neg⟩

/-! ### Fixed points, derivative, and monotonicity -/

/-- Smaller fixed point $\varphi_1^- = (\alpha - \sqrt{\alpha^2 - 4r}) / 2$ of `flatSurfaceMap`. -/
noncomputable def flatFixedMinus (r α : ℝ) : ℝ :=
  (α - Real.sqrt (α ^ 2 - 4 * r)) / 2

theorem flatFixedMinus_def :
    flatFixedMinus = fun r α ↦ (α - Real.sqrt (α ^ 2 - 4 * r)) / 2 := by rfl

theorem flatFixedMinus_eq (r α : ℝ) :
    flatFixedMinus r α = (α - Real.sqrt (α ^ 2 - 4 * r)) / 2 := by rfl

/-- Larger fixed point $\varphi_1^+ = (\alpha + \sqrt{\alpha^2 - 4r}) / 2$ of `flatSurfaceMap`. -/
noncomputable def flatFixedPlus (r α : ℝ) : ℝ :=
  (α + Real.sqrt (α ^ 2 - 4 * r)) / 2

theorem flatFixedPlus_def :
    flatFixedPlus = fun r α ↦ (α + Real.sqrt (α ^ 2 - 4 * r)) / 2 := by rfl

theorem flatFixedPlus_eq (r α : ℝ) :
    flatFixedPlus r α = (α + Real.sqrt (α ^ 2 - 4 * r)) / 2 := by rfl

@[simp, grind =]
theorem flatFixedMinus_add_flatFixedPlus (r α : ℝ) :
    flatFixedMinus r α + flatFixedPlus r α = α := by
  rw [flatFixedMinus_eq, flatFixedPlus_eq]; ring

/-- Vieta product identity $\varphi_1^- \varphi_1^+ = r$ when $4r \le \alpha^2$. -/
theorem flatFixedMinus_mul_flatFixedPlus {r α : ℝ} (hΔ : 4 * r ≤ α ^ 2) :
    flatFixedMinus r α * flatFixedPlus r α = r := by
  rw [flatFixedMinus_eq, flatFixedPlus_eq]
  linear_combination -(Real.sq_sqrt (sub_nonneg.mpr hΔ)) / 4

/-- Flat-surface denominator at $\varphi_1^-$ equals $(\varphi_1^+)^2$. -/
theorem flatSurface_denom_flatFixedMinus {r α : ℝ} (hΔ : 4 * r ≤ α ^ 2) :
    α * (α - flatFixedMinus r α) - r = flatFixedPlus r α ^ 2 := by
  have hsum := flatFixedMinus_add_flatFixedPlus r α
  have hmul := flatFixedMinus_mul_flatFixedPlus hΔ
  generalize flatFixedMinus r α = xm, flatFixedPlus r α = xp at hsum hmul ⊢
  subst hsum; subst hmul; ring

/-- Flat-surface denominator at $\varphi_1^+$ equals $(\varphi_1^-)^2$. -/
theorem flatSurface_denom_flatFixedPlus {r α : ℝ} (hΔ : 4 * r ≤ α ^ 2) :
    α * (α - flatFixedPlus r α) - r = flatFixedMinus r α ^ 2 := by
  have hsum := flatFixedMinus_add_flatFixedPlus r α
  have hmul := flatFixedMinus_mul_flatFixedPlus hΔ
  generalize flatFixedMinus r α = xm, flatFixedPlus r α = xp at hsum hmul ⊢
  subst hsum; subst hmul; ring

/-- Positivity of $\varphi_1^-$ when $r, \alpha > 0$. -/
theorem flatFixedMinus_pos {r α : ℝ} (hr : 0 < r) (hα : 0 < α) :
    0 < flatFixedMinus r α := by
  rw [flatFixedMinus_eq]
  have hlt : Real.sqrt (α ^ 2 - 4 * r) < α := by
    by_cases h : 0 ≤ α ^ 2 - 4 * r
    · exact (Real.sqrt_lt_sqrt h (by linarith)).trans_eq (Real.sqrt_sq hα.le)
    · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h)]; exact hα
  linarith

/-- Weak ordering $\varphi_1^- \le \varphi_1^+$. -/
theorem flatFixedMinus_le_flatFixedPlus (r α : ℝ) :
    flatFixedMinus r α ≤ flatFixedPlus r α := by
  rw [flatFixedMinus_eq, flatFixedPlus_eq]; linarith [Real.sqrt_nonneg (α ^ 2 - 4 * r)]

/-- Strict ordering $\varphi_1^- < \varphi_1^+$ when $4r < \alpha^2$. -/
theorem flatFixedMinus_lt_flatFixedPlus {r α : ℝ} (hΔ : 4 * r < α ^ 2) :
    flatFixedMinus r α < flatFixedPlus r α := by
  rw [flatFixedMinus_eq, flatFixedPlus_eq]; linarith [Real.sqrt_pos.mpr (sub_pos.mpr hΔ)]

/-- $\varphi_1^+$ lies strictly left of the asymptote $\alpha - r / \alpha$ for $r, \alpha > 0$. -/
theorem flatFixedPlus_lt_asymptote {r α : ℝ} (hr : 0 < r) (hα : 0 < α) (hΔ : 4 * r ≤ α ^ 2) :
    flatFixedPlus r α < α - r / α := by
  have hm_pos : 0 < flatFixedMinus r α := flatFixedMinus_pos hr hα
  have hpos : 0 < α * (α - flatFixedPlus r α) - r := by
    rw [flatSurface_denom_flatFixedPlus hΔ]; positivity
  linarith [(div_lt_iff₀ hα).mpr (show r < (α - flatFixedPlus r α) * α by linarith)]

/-- $\varphi_1^-$ is a fixed point of `flatSurfaceMap r α` when $4r \le \alpha^2$. -/
theorem isFixedPt_flatSurfaceMap_flatFixedMinus {r α : ℝ} (hr : 0 < r) (hα : 0 < α)
    (hΔ : 4 * r ≤ α ^ 2) :
    Function.IsFixedPt (flatSurfaceMap r α) (flatFixedMinus r α) := by
  have hm_lt : flatFixedMinus r α < α - r / α :=
    lt_of_le_of_lt (flatFixedMinus_le_flatFixedPlus r α) (flatFixedPlus_lt_asymptote hr hα hΔ)
  have hsub := flatSurfaceMap_sub_self hα.ne' hm_lt.ne
  have hquad : flatFixedMinus r α ^ 2 - α * flatFixedMinus r α + r = 0 := by
    have hsum := flatFixedMinus_add_flatFixedPlus r α
    have hmul := flatFixedMinus_mul_flatFixedPlus hΔ
    generalize flatFixedMinus r α = xm, flatFixedPlus r α = xp at hsum hmul ⊢
    subst hsum; subst hmul; ring
  rw [Function.IsFixedPt]
  linarith [show flatSurfaceMap r α (flatFixedMinus r α) - flatFixedMinus r α = 0 by
    rw [hsub, hquad, zero_div]]

/-- $\varphi_1^+$ is a fixed point of `flatSurfaceMap r α` when $4r \le \alpha^2$. -/
theorem isFixedPt_flatSurfaceMap_flatFixedPlus {r α : ℝ} (hr : 0 < r) (hα : 0 < α)
    (hΔ : 4 * r ≤ α ^ 2) :
    Function.IsFixedPt (flatSurfaceMap r α) (flatFixedPlus r α) := by
  have hp_lt : flatFixedPlus r α < α - r / α := flatFixedPlus_lt_asymptote hr hα hΔ
  have hsub := flatSurfaceMap_sub_self hα.ne' hp_lt.ne
  have hquad : flatFixedPlus r α ^ 2 - α * flatFixedPlus r α + r = 0 := by
    have hsum := flatFixedMinus_add_flatFixedPlus r α
    have hmul := flatFixedMinus_mul_flatFixedPlus hΔ
    generalize flatFixedMinus r α = xm, flatFixedPlus r α = xp at hsum hmul ⊢
    subst hsum; subst hmul; ring
  rw [Function.IsFixedPt]
  linarith [show flatSurfaceMap r α (flatFixedPlus r α) - flatFixedPlus r α = 0 by
    rw [hsub, hquad, zero_div]]

/-- Derivative $f'(x) = r^2 / (\alpha(\alpha - x) - r)^2$ away from the vertical asymptote. -/
theorem hasDerivAt_flatSurfaceMap {r α x : ℝ} (hα : α ≠ 0) (hden : α * (α - x) - r ≠ 0) :
    HasDerivAt (flatSurfaceMap r α) (r ^ 2 / (α * (α - x) - r) ^ 2) x := by
  have h1 : HasDerivAt (fun y ↦ α - y) (0 - 1) x := (hasDerivAt_const x α).sub (hasDerivAt_id' x)
  have h2 : HasDerivAt (fun y ↦ α * (α - y) - r) (α * (0 - 1) - 0) x :=
    (h1.const_mul α).sub (hasDerivAt_const x r)
  have h3 := (((hasDerivAt_const x (r ^ 2 / α)).div h2 hden).const_add
    (r / α)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [show (0 * (α * (α - x) - r) - r ^ 2 / α * (α * (0 - 1) - 0)) / (α * (α - x) - r) ^ 2 =
    r ^ 2 / (α * (α - x) - r) ^ 2 by field_simp [hα, hden]; ring] at h3
  exact h3

/-- Points where $f'(x) = 1$: $x = \alpha - 2r / \alpha$ and $x = \alpha$. -/
theorem deriv_flatSurfaceMap_eq_one_iff {r α x : ℝ} (hα : 0 < α) (hden : α * (α - x) - r ≠ 0) :
    deriv (flatSurfaceMap r α) x = 1 ↔ x = α - 2 * r / α ∨ x = α := by
  rw [(hasDerivAt_flatSurfaceMap hα.ne' hden).deriv,
    div_eq_iff (pow_ne_zero 2 hden), one_mul, sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro (h | h)
    · left; linarith [show α - x = 2 * r / α by field_simp [hα.ne']; linarith]
    · right; linarith [(mul_eq_zero.mp (show α * (α - x) = 0 by linarith)).resolve_left hα.ne']
  · rintro (rfl | rfl)
    · left; field_simp [hα.ne']; ring
    · right; ring

/-- Strict monotonicity of `flatSurfaceMap` on the left branch $(-\infty, \alpha - r / \alpha)$. -/
theorem strictMonoOn_flatSurfaceMap_Iio {r α : ℝ} (hr : 0 < r) (hα : 0 < α) :
    StrictMonoOn (flatSurfaceMap r α) (Set.Iio (α - r / α)) := by
  intro x (hx : x < α - r / α) y (hy : y < α - r / α) hxy
  rw [flatSurfaceMap_eq, flatSurfaceMap_eq]
  have hden_y : 0 < α * (α - y) - r := by
    linarith [(div_lt_iff₀ hα).mp (show r / α < α - y by linarith)]
  linarith [div_lt_div_of_pos_left (show 0 < r ^ 2 / α by positivity) hden_y (by nlinarith :
    α * (α - y) - r < α * (α - x) - r)]

/-- Strict monotonicity of `flatSurfaceMap` on the right branch $(\alpha - r / \alpha, +\infty)$. -/
theorem strictMonoOn_flatSurfaceMap_Ioi {r α : ℝ} (hr : 0 < r) (hα : 0 < α) :
    StrictMonoOn (flatSurfaceMap r α) (Set.Ioi (α - r / α)) := by
  intro x (hx : α - r / α < x) y (hy : α - r / α < y) hxy
  rw [flatSurfaceMap_eq, flatSurfaceMap_eq]
  have hden_x : α * (α - x) - r < 0 := by
    linarith [(lt_div_iff₀ hα).mp (show α - x < r / α by linarith)]
  have hdiv := div_lt_div_of_pos_left (show 0 < r ^ 2 / α by positivity)
    (neg_pos.mpr hden_x) (show -(α * (α - x) - r) < -(α * (α - y) - r) by nlinarith)
  have h1 : (r ^ 2 / α) / -(α * (α - x) - r) = -((r ^ 2 / α) / (α * (α - x) - r)) := div_neg _
  have h2 : (r ^ 2 / α) / -(α * (α - y) - r) = -((r ^ 2 / α) / (α * (α - y) - r)) := div_neg _
  linarith

/-- Derivative of `flatSurfaceMap` at $\varphi_1^-$ equals $(\varphi_1^- / \varphi_1^+)^2$. -/
theorem deriv_flatSurfaceMap_flatFixedMinus {r α : ℝ} (hr : 0 < r) (hα : 0 < α)
    (hΔ : 4 * r ≤ α ^ 2) :
    deriv (flatSurfaceMap r α) (flatFixedMinus r α) =
      (flatFixedMinus r α / flatFixedPlus r α) ^ 2 := by
  have hp_pos : 0 < flatFixedPlus r α :=
    lt_of_lt_of_le (flatFixedMinus_pos hr hα) (flatFixedMinus_le_flatFixedPlus r α)
  have hden_eq := flatSurface_denom_flatFixedMinus hΔ
  rw [(hasDerivAt_flatSurfaceMap hα.ne' (hden_eq ▸ pow_ne_zero 2 hp_pos.ne')).deriv, hden_eq]
  nth_rw 1 [← flatFixedMinus_mul_flatFixedPlus hΔ]
  field_simp [hp_pos.ne']

/-- Derivative of `flatSurfaceMap` at $\varphi_1^+$ equals $(\varphi_1^+ / \varphi_1^-)^2$. -/
theorem deriv_flatSurfaceMap_flatFixedPlus {r α : ℝ} (hr : 0 < r) (hα : 0 < α)
    (hΔ : 4 * r ≤ α ^ 2) :
    deriv (flatSurfaceMap r α) (flatFixedPlus r α) =
      (flatFixedPlus r α / flatFixedMinus r α) ^ 2 := by
  have hm_pos : 0 < flatFixedMinus r α := flatFixedMinus_pos hr hα
  have hden_eq := flatSurface_denom_flatFixedPlus hΔ
  rw [(hasDerivAt_flatSurfaceMap hα.ne' (hden_eq ▸ pow_ne_zero 2 hm_pos.ne')).deriv, hden_eq]
  nth_rw 1 [← flatFixedMinus_mul_flatFixedPlus hΔ]
  field_simp [hm_pos.ne']

/-- Contractive multiplier bound $|f'(\varphi_1^-)| < 1$ when $4r < \alpha^2$. -/
theorem abs_deriv_flatSurfaceMap_flatFixedMinus_lt_one {r α : ℝ} (hr : 0 < r) (hα : 0 < α)
    (hΔ : 4 * r < α ^ 2) :
    |deriv (flatSurfaceMap r α) (flatFixedMinus r α)| < 1 := by
  rw [deriv_flatSurfaceMap_flatFixedMinus hr hα hΔ.le, abs_of_nonneg (sq_nonneg _)]
  have hm_pos : 0 < flatFixedMinus r α := flatFixedMinus_pos hr hα
  have hlt : flatFixedMinus r α < flatFixedPlus r α := flatFixedMinus_lt_flatFixedPlus hΔ
  nlinarith [(div_lt_one (lt_trans hm_pos hlt)).mpr hlt, div_pos hm_pos (lt_trans hm_pos hlt)]

/-- Expansive multiplier bound $1 < |f'(\varphi_1^+)|$ when $4r < \alpha^2$. -/
theorem one_lt_abs_deriv_flatSurfaceMap_flatFixedPlus {r α : ℝ} (hr : 0 < r) (hα : 0 < α)
    (hΔ : 4 * r < α ^ 2) :
    1 < |deriv (flatSurfaceMap r α) (flatFixedPlus r α)| := by
  rw [deriv_flatSurfaceMap_flatFixedPlus hr hα hΔ.le, abs_of_nonneg (sq_nonneg _)]
  nlinarith [(one_lt_div (flatFixedMinus_pos hr hα)).mpr (flatFixedMinus_lt_flatFixedPlus hΔ)]

/-- Forward invariance of $[0, \varphi_1^+]$ under `flatSurfaceMap r α` when $4r \le \alpha^2$. -/
theorem flatSurfaceMap_mapsTo_Icc_flatFixedPlus {r α : ℝ} (hr : 0 < r) (hα : 0 < α)
    (hΔ : 4 * r ≤ α ^ 2) :
    Set.MapsTo (flatSurfaceMap r α) (Set.Icc 0 (flatFixedPlus r α))
      (Set.Icc 0 (flatFixedPlus r α)) := by
  intro x hx
  have hp_lt : flatFixedPlus r α < α - r / α := flatFixedPlus_lt_asymptote hr hα hΔ
  have hx_lt : x < α - r / α := lt_of_le_of_lt hx.2 hp_lt
  refine ⟨(flatSurfaceMap_pos_on_Ico hr hα ⟨hx.1, hx_lt⟩).2.le, ?_⟩
  rw [← isFixedPt_flatSurfaceMap_flatFixedPlus hr hα hΔ]
  exact (strictMonoOn_flatSurfaceMap_Iio hr hα).monotoneOn hx_lt hp_lt hx.2

/-- Forward invariance of $[0, \varphi_1^+)$ under `flatSurfaceMap r α` when $4r \le \alpha^2$. -/
theorem flatSurfaceMap_mapsTo_Ico_flatFixedPlus {r α : ℝ} (hr : 0 < r) (hα : 0 < α)
    (hΔ : 4 * r ≤ α ^ 2) :
    Set.MapsTo (flatSurfaceMap r α) (Set.Ico 0 (flatFixedPlus r α))
      (Set.Ico 0 (flatFixedPlus r α)) := by
  intro x hx
  have hp_lt : flatFixedPlus r α < α - r / α := flatFixedPlus_lt_asymptote hr hα hΔ
  have hx_lt : x < α - r / α := lt_trans hx.2 hp_lt
  refine ⟨(flatSurfaceMap_pos_on_Ico hr hα ⟨hx.1, hx_lt⟩).2.le, ?_⟩
  rw [← isFixedPt_flatSurfaceMap_flatFixedPlus hr hα hΔ]
  exact strictMonoOn_flatSurfaceMap_Iio hr hα hx_lt hp_lt hx.2

/-- Global domain containment $[0, \varphi_1^+] \times \{0\} \subseteq \mathcal{D}$ when
$4r \le \alpha^2$. -/
theorem Icc_flatFixedPlus_prod_zero_subset_twoCollisionDomain {r a b θ : ℝ}
    (hr : 0 < r) (hα : 0 < reducedAlpha r θ) (hΔ : 4 * r ≤ reducedAlpha r θ ^ 2) :
    Set.Icc 0 (flatFixedPlus r (reducedAlpha r θ)) ×ˢ ({0} : Set ℝ) ⊆
      twoCollisionDomain r a b θ := by
  set α := reducedAlpha r θ
  have hp_lt : flatFixedPlus r α < α - r / α := flatFixedPlus_lt_asymptote hr hα hΔ
  apply subset_twoCollisionDomain_of_mapsTo
  · rintro ⟨x, y⟩ ⟨hx, rfl : y = 0⟩
    have hx_Ico : x ∈ Set.Ico 0 (α - r / α) := ⟨hx.1, lt_of_le_of_lt hx.2 hp_lt⟩
    have hw := (twoCollisionMap_snd_zero_eq_flatSurfaceMap_of_mem_Ico a b θ hr rfl hα hx_Ico).1
    have hx_lt_α : x < α := by linarith [hx_Ico.2, div_pos hr hα]
    rw [oneCollisionMap_snd_zero]
    exact ⟨hx.1, le_rfl, div_nonneg hr.le (sub_nonneg.mpr hx_lt_α.le), le_rfl, hw⟩
  · rintro ⟨x, y⟩ ⟨hx, rfl : y = 0⟩
    have hx_Ico : x ∈ Set.Ico 0 (α - r / α) := ⟨hx.1, lt_of_le_of_lt hx.2 hp_lt⟩
    rw [(twoCollisionMap_snd_zero_eq_flatSurfaceMap_of_mem_Ico a b θ hr rfl hα hx_Ico).2]
    exact ⟨flatSurfaceMap_mapsTo_Icc_flatFixedPlus hr hα hΔ hx, rfl⟩

/-! ### Proposition 4 erratum counterexamples and sharp dynamical trichotomy -/

/-- Counterexample (`r = 1 / 25`, `a = b = 1`, `θ = arccos (-4 / 5)`) showing that
$[0, \alpha - r / \alpha) \times \{0\}$ is not forward-invariant under `twoCollisionMap`. -/
theorem erratum_prop4_interval_invariance_counterexample :
    let r : ℝ := 1 / 25
    let a : ℝ := 1
    let b : ℝ := 1
    let θ : ℝ := Real.arccos (-4 / 5)
    let α := reducedAlpha r θ
    let x₀ : ℝ := 319 / 1000
    r ∈ Set.Ioo 0 1 ∧ 0 < a ∧ 0 < b ∧ θ ∈ Set.Ico (Real.pi / 2) Real.pi ∧
      4 * r < α ^ 2 ∧ x₀ ∈ Set.Ico 0 (α - r / α) ∧
      IsTwoCollisionWellDefined r a b θ (x₀, 0) ∧
      α < (twoCollisionMap r a b θ (x₀, 0)).1 ∧
      (twoCollisionMap r a b θ (x₀, 0)) ∉ Set.Ico 0 (α - r / α) ×ˢ ({0} : Set ℝ) := by
  dsimp only
  set r : ℝ := 1 / 25
  set θ : ℝ := Real.arccos (-4 / 5)
  have hα : reducedAlpha r θ = 52 / 125 := by
    rw [reducedAlpha_eq, Real.cos_arccos (by norm_num) (by norm_num)]; norm_num [r]
  have hθ : θ ∈ Set.Ico (Real.pi / 2) Real.pi :=
    ⟨Real.pi_div_two_le_arccos.mpr (by norm_num), Real.arccos_lt_pi.mpr (by norm_num)⟩
  have hx₀ : (319 / 1000 : ℝ) ∈ Set.Ico 0 (reducedAlpha r θ - r / reducedAlpha r θ) := by
    rw [hα]; norm_num [r]
  have hred := twoCollisionMap_snd_zero_eq_flatSurfaceMap_of_mem_Ico 1 1 θ (by norm_num [r])
    rfl (by rw [hα]; norm_num) hx₀
  have hval : reducedAlpha r θ < (twoCollisionMap r 1 1 θ (319 / 1000, 0)).1 := by
    rw [hred.2, flatSurfaceMap_eq, hα]; norm_num [r]
  refine ⟨by norm_num [r], zero_lt_one, zero_lt_one, hθ, by rw [hα]; norm_num [r],
    hx₀, hred.1, hval, fun hmem ↦ ?_⟩
  have hle := hmem.1.2
  rw [hα] at hval hle; norm_num [r] at hval hle; linarith

/-- Counterexamples on genuine collapse parameters for the unscaled $\alpha^2 - r$
discriminant: (a) $\alpha^2 - r = 0$ with no fixed point; (b) $\alpha^2 - r > 0$ with two distinct
fixed points. -/
theorem erratum_prop4_discriminant_counterexample :
    (let r : ℝ := 1 / 9
     let θ : ℝ := Real.arccos (-3 / 5)
     let α := reducedAlpha r θ
     r ∈ Set.Ioo 0 1 ∧ θ ∈ Set.Ico (Real.pi / 2) Real.pi ∧
       α ^ 2 - r = 0 ∧ ∀ x : ℝ, ¬ Function.IsFixedPt (flatSurfaceMap r α) x) ∧
    (let r : ℝ := 1 / 25
     let θ : ℝ := Real.arccos (-4 / 5)
     let α := reducedAlpha r θ
     r ∈ Set.Ioo 0 1 ∧ θ ∈ Set.Ico (Real.pi / 2) Real.pi ∧
       0 < α ^ 2 - r ∧ flatFixedMinus r α < flatFixedPlus r α ∧
       Function.IsFixedPt (flatSurfaceMap r α) (flatFixedMinus r α) ∧
       Function.IsFixedPt (flatSurfaceMap r α) (flatFixedPlus r α)) := by
  constructor
  · dsimp only
    set r : ℝ := 1 / 9
    set θ : ℝ := Real.arccos (-3 / 5)
    have hα : reducedAlpha r θ = 1 / 3 := by
      rw [reducedAlpha_eq, Real.cos_arccos (by norm_num) (by norm_num)]; norm_num [r]
    refine ⟨by norm_num [r], ⟨Real.pi_div_two_le_arccos.mpr (by norm_num),
      Real.arccos_lt_pi.mpr (by norm_num)⟩, by rw [hα]; norm_num [r], fun x hfix ↦ ?_⟩
    rw [Function.IsFixedPt, flatSurfaceMap_eq, hα] at hfix
    by_cases hx : x = 0
    · subst hx; norm_num [r] at hfix
    · have hden : (1 / 3 : ℝ) * (1 / 3 - x) - r = -(x / 3) := by norm_num [r]; ring
      rw [hden] at hfix
      have hquad : 3 * x ^ 2 - x + 1 / 3 = 0 := by
        have := congr_arg (· * (-(x / 3))) hfix
        field_simp [hx] at this; dsimp only [r] at this; linarith
      nlinarith [sq_nonneg (x - 1 / 6)]
  · dsimp only
    set r : ℝ := 1 / 25
    set θ : ℝ := Real.arccos (-4 / 5)
    have hα : reducedAlpha r θ = 52 / 125 := by
      rw [reducedAlpha_eq, Real.cos_arccos (by norm_num) (by norm_num)]; norm_num [r]
    have hΔ : 4 * r < reducedAlpha r θ ^ 2 := by rw [hα]; norm_num [r]
    have hα_pos : 0 < reducedAlpha r θ := by rw [hα]; norm_num
    refine ⟨by norm_num [r], ⟨Real.pi_div_two_le_arccos.mpr (by norm_num),
      Real.arccos_lt_pi.mpr (by norm_num)⟩, by rw [hα]; norm_num [r],
      flatFixedMinus_lt_flatFixedPlus hΔ,
      isFixedPt_flatSurfaceMap_flatFixedMinus (by norm_num [r]) hα_pos hΔ.le,
      isFixedPt_flatSurfaceMap_flatFixedPlus (by norm_num [r]) hα_pos hΔ.le⟩

private theorem false_of_pos_sub_div_self {y : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hy : ∀ k, 0 < y k) (hdec : ∀ k, y (k + 1) ≤ y k - δ / y k) : False := by
  set s := δ / y 0
  have hs : 0 < s := div_pos hδ (hy 0)
  have hind : ∀ k : ℕ, y k ≤ y 0 - k * s := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hle0 : y k ≤ y 0 := by linarith [show 0 ≤ (k : ℝ) * s by positivity]
      have hdiv : s ≤ δ / y k := div_le_div_of_nonneg_left hδ.le (hy k) hle0
      push_cast; linarith [hdec k]
  obtain ⟨K, hK⟩ := exists_nat_gt (y 0 / s)
  linarith [hind K, hy K, (div_lt_iff₀ hs).mp hK]

/-- Subcritical flat-surface dynamics ($\alpha^2 - 4r < 0$): no non-singular fixed
point, and every non-singular orbit alternates infinitely often between increasing steps in
$(-\infty, \alpha - r/\alpha)$ and decreasing steps in $(\alpha - r/\alpha, +\infty)$. -/
theorem flatSurfaceMap_dynamics_subcritical {r α : ℝ} (hα : 0 < α) (hΔ : α ^ 2 - 4 * r < 0) :
    (∀ x : ℝ, α * (α - x) - r ≠ 0 → ¬ Function.IsFixedPt (flatSurfaceMap r α) x) ∧
      ∀ x₀ : ℝ,
        (∃ n : ℕ, (flatSurfaceMap r α)^[n] x₀ = α - r / α) ∨
          ((∀ n : ℕ, (flatSurfaceMap r α)^[n] x₀ ≠ α - r / α) ∧
            (∀ n : ℕ, (flatSurfaceMap r α)^[n] x₀ < α - r / α →
              (flatSurfaceMap r α)^[n] x₀ < (flatSurfaceMap r α)^[n + 1] x₀) ∧
            (∀ n : ℕ, α - r / α < (flatSurfaceMap r α)^[n] x₀ →
              (flatSurfaceMap r α)^[n + 1] x₀ < (flatSurfaceMap r α)^[n] x₀) ∧
            Set.Infinite {n : ℕ | (flatSurfaceMap r α)^[n] x₀ < α - r / α} ∧
            Set.Infinite {n : ℕ | α - r / α < (flatSurfaceMap r α)^[n] x₀}) := by
  set x_s := α - r / α
  set δ := (4 * r - α ^ 2) / 4
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hQ : ∀ x : ℝ, δ ≤ x ^ 2 - α * x + r := fun x ↦ by
    dsimp only [δ]; nlinarith [sq_nonneg (x - α / 2)]
  constructor
  · intro x hden hfix
    have hx : x ≠ x_s := fun h ↦ hden (by rw [h]; dsimp only [x_s]; field_simp [hα.ne']; ring)
    have hsub := flatSurfaceMap_sub_self hα.ne' hx
    rw [Function.IsFixedPt] at hfix; rw [hfix, sub_self] at hsub
    exact div_ne_zero (lt_of_lt_of_le hδ (hQ x)).ne' (sub_ne_zero.mpr hx.symm) hsub.symm
  · intro x₀
    by_cases hhit : ∃ n : ℕ, (flatSurfaceMap r α)^[n] x₀ = x_s
    · exact Or.inl hhit
    · push Not at hhit; right
      set x := fun n : ℕ ↦ (flatSurfaceMap r α)^[n] x₀
      have hstep : ∀ n : ℕ, x (n + 1) - x n = ((x n) ^ 2 - α * x n + r) / (x_s - x n) := fun n ↦ by
        dsimp only [x]; rw [Function.iterate_succ_apply']
        exact flatSurfaceMap_sub_self hα.ne' (hhit n)
      have hinc : ∀ n : ℕ, x n < x_s → x n < x (n + 1) := fun n hn ↦ by
        linarith [hstep n, div_pos (lt_of_lt_of_le hδ (hQ (x n))) (sub_pos.mpr hn)]
      have hdec : ∀ n : ℕ, x_s < x n → x (n + 1) < x n := fun n hn ↦ by
        linarith [hstep n, div_neg_of_pos_of_neg (lt_of_lt_of_le hδ (hQ (x n))) (sub_neg.mpr hn)]
      refine ⟨hhit, hinc, hdec, ?_, ?_⟩
      · rw [Set.infinite_iff_exists_gt]; intro N; by_contra! hnone
        have hall : ∀ k, 0 < x (N + 1 + k) - x_s := fun k ↦ sub_pos.mpr <|
          lt_of_le_of_ne (not_lt.mp fun h ↦
            absurd (by omega : N < N + 1 + k) (not_lt.mpr (hnone _ h))) (hhit _).symm
        exact false_of_pos_sub_div_self hδ hall fun k ↦ by
          have hd := hstep (N + 1 + k)
          rw [show x_s - x (N + 1 + k) = -(x (N + 1 + k) - x_s) by ring, div_neg] at hd
          have hq := div_le_div_of_nonneg_right (hQ (x (N + 1 + k))) (hall k).le
          rw [← add_assoc]; linarith
      · rw [Set.infinite_iff_exists_gt]; intro N; by_contra! hnone
        have hall : ∀ k, 0 < x_s - x (N + 1 + k) := fun k ↦ sub_pos.mpr <|
          lt_of_le_of_ne (not_lt.mp fun h ↦
            absurd (by omega : N < N + 1 + k) (not_lt.mpr (hnone _ h))) (hhit _)
        exact false_of_pos_sub_div_self hδ hall fun k ↦ by
          have hd := hstep (N + 1 + k)
          have hq := div_le_div_of_nonneg_right (hQ (x (N + 1 + k))) (hall k).le
          rw [← add_assoc]; linarith

/-- Parabolic Möbius conjugacy $1 / (f(x) - \alpha / 2) = 1 / (x - \alpha / 2) - 4 / \alpha$ at
$\alpha^2 - 4r = 0$. -/
theorem flatSurfaceMap_critical_moebius_conj {r α x : ℝ} (hα : α ≠ 0) (hΔ : α ^ 2 - 4 * r = 0)
    (hx_half : x ≠ α / 2) (hx_sing : x ≠ α - r / α) :
    flatSurfaceMap r α x ≠ α / 2 ∧
      1 / (flatSurfaceMap r α x - α / 2) = 1 / (x - α / 2) - 4 / α := by
  have hr_eq : r = α ^ 2 / 4 := by linarith
  have hsing_eq : α - r / α = 3 * α / 4 := by rw [hr_eq]; field_simp [hα]; ring
  set d₁ := x - α / 2; set d₂ := 3 * α / 4 - x
  have hd₁ : d₁ ≠ 0 := sub_ne_zero.mpr hx_half
  have hd₂ : d₂ ≠ 0 := by dsimp only [d₂]; rw [← hsing_eq]; exact sub_ne_zero.mpr hx_sing.symm
  have hdiff : flatSurfaceMap r α x - α / 2 = d₁ * (α / 4) / d₂ := by
    calc
      flatSurfaceMap r α x - α / 2 = (flatSurfaceMap r α x - x) + d₁ := by dsimp only [d₁]; ring
      _ = (x ^ 2 - α * x + r) / d₂ + d₁ := by rw [flatSurfaceMap_sub_self hα hx_sing, hsing_eq]
      _ = d₁ * (α / 4) / d₂ := by
        rw [eq_div_iff hd₂, add_mul, div_mul_cancel₀ _ hd₂]; dsimp only [d₁, d₂]; rw [hr_eq]; ring
  have hfx_ne : flatSurfaceMap r α x - α / 2 ≠ 0 :=
    hdiff ▸ div_ne_zero (mul_ne_zero hd₁ (div_ne_zero hα (by norm_num))) hd₂
  refine ⟨fun h ↦ hfx_ne (sub_eq_zero.mpr h), ?_⟩
  have hd_rel : d₂ = α / 4 - d₁ := by dsimp only [d₁, d₂]; ring
  rw [hdiff]; field_simp [hα, hd₁, hd₂]; linear_combination 4 * hd_rel

/-- Critical flat-surface dynamics ($\alpha^2 - 4r = 0$): unique fixed point
$\alpha / 2$ and global convergence of every non-singular orbit to $\alpha / 2$. -/
theorem flatSurfaceMap_dynamics_critical {r α : ℝ} (hα : 0 < α) (hΔ : α ^ 2 - 4 * r = 0) :
    (∀ x : ℝ, Function.IsFixedPt (flatSurfaceMap r α) x ↔ x = α / 2) ∧
      ∀ x₀ : ℝ,
        (∃ n : ℕ, (flatSurfaceMap r α)^[n] x₀ = α - r / α) ∨
          ((∀ n : ℕ, (flatSurfaceMap r α)^[n] x₀ ≠ α - r / α) ∧
            Filter.Tendsto (fun n : ℕ ↦ (flatSurfaceMap r α)^[n] x₀)
              Filter.atTop (nhds (α / 2))) := by
  have hr_eq : r = α ^ 2 / 4 := by linarith
  have hr_pos : 0 < r := by rw [hr_eq]; positivity
  have hhalf_fix : Function.IsFixedPt (flatSurfaceMap r α) (α / 2) := by
    have h := isFixedPt_flatSurfaceMap_flatFixedMinus hr_pos hα (by linarith)
    rwa [flatFixedMinus_eq, hΔ, Real.sqrt_zero, sub_zero] at h
  constructor
  · intro x; refine ⟨fun hfix ↦ ?_, fun h ↦ h ▸ hhalf_fix⟩
    by_cases hx_s : x = α - r / α
    · rw [Function.IsFixedPt, hx_s, flatSurfaceMap_eq, hr_eq] at hfix
      have hden0 : α * (α - (α - α ^ 2 / 4 / α)) - α ^ 2 / 4 = 0 := by field_simp [hα.ne']; ring
      rw [hden0, div_zero, add_zero] at hfix
      exact absurd (by field_simp [hα.ne'] at hfix; linarith : α = 0) hα.ne'
    · have hsub := flatSurfaceMap_sub_self hα.ne' hx_s
      rw [Function.IsFixedPt] at hfix; rw [hfix, sub_self] at hsub
      have hsq : x ^ 2 - α * x + r = (x - α / 2) ^ 2 := by rw [hr_eq]; ring
      rw [hsq] at hsub
      rcases div_eq_zero_iff.mp hsub.symm with h0 | h0
      · linarith [sq_eq_zero_iff.mp h0]
      · exact absurd (sub_eq_zero.mp h0).symm hx_s
  · intro x₀
    by_cases hhit : ∃ n : ℕ, (flatSurfaceMap r α)^[n] x₀ = α - r / α
    · exact Or.inl hhit
    · push Not at hhit; right; refine ⟨hhit, ?_⟩
      by_cases hx₀ : x₀ = α / 2
      · subst hx₀
        have hall : ∀ n : ℕ, (flatSurfaceMap r α)^[n] (α / 2) = α / 2 := hhalf_fix.iterate
        simp_rw [hall]; exact tendsto_const_nhds
      · have hind : ∀ n : ℕ, (flatSurfaceMap r α)^[n] x₀ ≠ α / 2 ∧
            1 / ((flatSurfaceMap r α)^[n] x₀ - α / 2) = 1 / (x₀ - α / 2) - n * (4 / α) := by
          intro n; induction n with
          | zero => simp [hx₀]
          | succ n ih =>
            rw [Function.iterate_succ_apply']
            obtain ⟨hne1, hrec⟩ := flatSurfaceMap_critical_moebius_conj hα.ne' hΔ ih.1 (hhit n)
            exact ⟨hne1, by rw [hrec, ih.2]; push_cast; ring⟩
        have hform : ∀ n : ℕ, (flatSurfaceMap r α)^[n] x₀ =
            α / 2 - ((n : ℝ) * (4 / α) + (-(1 / (x₀ - α / 2))))⁻¹ := fun n ↦ by
          have hinv := congr_arg Inv.inv (hind n).2
          rw [one_div, inv_inv] at hinv
          have hneg : (1 / (x₀ - α / 2) - (n : ℝ) * (4 / α))⁻¹ =
              -(((n : ℝ) * (4 / α) + -(1 / (x₀ - α / 2)))⁻¹) := by rw [← inv_neg]; congr 1; ring
          linarith
        simp_rw [hform]
        have hatTop : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * (4 / α) + -(1 / (x₀ - α / 2)))
            Filter.atTop Filter.atTop :=
          (Filter.Tendsto.atTop_mul_const (by positivity) tendsto_natCast_atTop_atTop).atTop_add
            tendsto_const_nhds
        simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hatTop)

/-- Supercritical flat-surface dynamics ($0 < \alpha^2 - 4r$): two non-singular fixed
points $\varphi_1^- < \varphi_1^+$, with $\varphi_1^-$ Lyapunov stable, $\varphi_1^+$ unstable, and
exponential convergence on $[0, \varphi_1^+)$ at rate $(\varphi_1^- / \varphi_1^+)^2$. -/
theorem flatSurfaceMap_dynamics_supercritical {r α : ℝ} (hr : 0 < r) (hα : 0 < α)
    (hΔ : 0 < α ^ 2 - 4 * r) :
    let x_m := flatFixedMinus r α
    let x_p := flatFixedPlus r α
    let κ := (x_m / x_p) ^ 2
    (∀ x : ℝ, α * (α - x) - r ≠ 0 ∧ Function.IsFixedPt (flatSurfaceMap r α) x ↔
      x = x_m ∨ x = x_p) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x₀ : ℝ, |x₀ - x_m| < δ →
      ∀ n : ℕ, |(flatSurfaceMap r α)^[n] x₀ - x_m| < ε) ∧
    (∃ ε₀ > 0, ∀ δ > 0, ∃ x₀ ∈ Set.Ico 0 (α - r / α),
      |x₀ - x_p| < δ ∧ ∃ n : ℕ, ε₀ ≤ |(flatSurfaceMap r α)^[n] x₀ - x_p|) ∧
    (κ ∈ Set.Ioo 0 1 ∧
      ∀ x₀ ∈ Set.Ico 0 x_p,
        (∀ n : ℕ, (flatSurfaceMap r α)^[n] x₀ ∈ Set.Ico 0 x_p) ∧
        (∃ M > 0, ∀ n : ℕ, |(flatSurfaceMap r α)^[n] x₀ - x_m| ≤ M * κ ^ n) ∧
        Filter.Tendsto (fun n : ℕ ↦ (flatSurfaceMap r α)^[n] x₀)
          Filter.atTop (nhds x_m)) := by
  intro x_m x_p κ
  have hΔ' : 4 * r < α ^ 2 := by linarith
  have hm_pos : 0 < x_m := flatFixedMinus_pos hr hα
  have hmp_lt : x_m < x_p := flatFixedMinus_lt_flatFixedPlus hΔ'
  have hp_pos : 0 < x_p := lt_trans hm_pos hmp_lt
  have hp_lt_s : x_p < α - r / α := flatFixedPlus_lt_asymptote hr hα hΔ'.le
  have hm_lt_s : x_m < α - r / α := lt_trans hmp_lt hp_lt_s
  have hsum : x_m + x_p = α := flatFixedMinus_add_flatFixedPlus r α
  have hmul : x_m * x_p = r := flatFixedMinus_mul_flatFixedPlus hΔ'.le
  have hκ_pos : 0 < κ := by dsimp only [κ]; positivity
  have hκ_lt : κ < 1 := by
    dsimp only [κ]; nlinarith [(div_lt_one hp_pos).mpr hmp_lt, div_pos hm_pos hp_pos]
  have hstep_m : ∀ x : ℝ, α * (α - x) - r ≠ 0 →
      flatSurfaceMap r α x - x_m = x_m ^ 2 * (x - x_m) / (α * (α - x) - r) := fun x hden ↦ by
    rw [flatSurfaceMap_eq_div hα.ne' hden]; field_simp [hden]
    generalize x_m = u, x_p = v at hsum hmul ⊢; subst hsum; subst hmul; ring
  have hstep_p : ∀ x : ℝ, α * (α - x) - r ≠ 0 →
      flatSurfaceMap r α x - x_p = x_p ^ 2 * (x - x_p) / (α * (α - x) - r) := fun x hden ↦ by
    rw [flatSurfaceMap_eq_div hα.ne' hden]; field_simp [hden]
    generalize x_m = u, x_p = v at hsum hmul ⊢; subst hsum; subst hmul; ring
  have hbasin : ∀ x₀ ∈ Set.Ico 0 x_p,
      (∀ n : ℕ, (flatSurfaceMap r α)^[n] x₀ ∈ Set.Ico 0 x_p) ∧
      (∀ n : ℕ, |(flatSurfaceMap r α)^[n] x₀ - x_m| ≤ |x₀ - x_m|) ∧
      (∃ M > 0, ∀ n : ℕ, |(flatSurfaceMap r α)^[n] x₀ - x_m| ≤ M * κ ^ n) ∧
      Filter.Tendsto (fun n : ℕ ↦ (flatSurfaceMap r α)^[n] x₀) Filter.atTop (nhds x_m) := by
    intro x₀ hx₀
    have hmem : ∀ n : ℕ, (flatSurfaceMap r α)^[n] x₀ ∈ Set.Ico 0 x_p := fun n ↦
      (flatSurfaceMap_mapsTo_Ico_flatFixedPlus hr hα hΔ'.le).iterate n hx₀
    have hden_pos : ∀ y ∈ Set.Ico 0 x_p, 0 < α * (α - y) - r := fun y hy ↦
      (flatSurfaceMap_pos_on_Ico hr hα ⟨hy.1, lt_trans hy.2 hp_lt_s⟩).1
    have hratio : ∀ n : ℕ,
        ((flatSurfaceMap r α)^[n] x₀ - x_m) / (x_p - (flatSurfaceMap r α)^[n] x₀) =
          κ ^ n * ((x₀ - x_m) / (x_p - x₀)) := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        set y := (flatSurfaceMap r α)^[n] x₀
        have hy := hmem n; have hdy : α * (α - y) - r ≠ 0 := (hden_pos y hy).ne'
        have hyp_ne : x_p - y ≠ 0 := sub_ne_zero.mpr hy.2.ne'
        rw [Function.iterate_succ_apply', hstep_m y hdy,
          show x_p - flatSurfaceMap r α y = x_p ^ 2 * (x_p - y) / (α * (α - y) - r) by
            linarith [hstep_p y hdy, show -(x_p ^ 2 * (y - x_p) / (α * (α - y) - r)) =
              x_p ^ 2 * (x_p - y) / (α * (α - y) - r) by ring]]
        have hdiv : (x_m ^ 2 * (y - x_m) / (α * (α - y) - r)) /
            (x_p ^ 2 * (x_p - y) / (α * (α - y) - r)) = κ * ((y - x_m) / (x_p - y)) := by
          dsimp only [κ]; field_simp [hdy, hp_pos.ne', hyp_ne]
        rw [hdiv, ih, pow_succ]; ring
    have hnoninc : ∀ n : ℕ, |(flatSurfaceMap r α)^[n] x₀ - x_m| ≤ |x₀ - x_m| := by
      intro n; induction n with
      | zero => exact le_rfl
      | succ n ih =>
        set y := (flatSurfaceMap r α)^[n] x₀
        have hy := hmem n; have hdy_pos := hden_pos y hy
        rw [Function.iterate_succ_apply']
        by_cases hle : y ≤ x_m
        · have hdy_ge : x_p ^ 2 ≤ α * (α - y) - r := by
            dsimp only [x_p]; rw [← flatSurface_denom_flatFixedMinus hΔ'.le]; nlinarith
          rw [hstep_m y hdy_pos.ne', abs_div, abs_mul, abs_of_nonneg (sq_nonneg _),
            abs_of_pos hdy_pos]
          have h1 := div_le_div_of_nonneg_left (show 0 ≤ x_m ^ 2 * |y - x_m| by positivity)
            (sq_pos_of_pos hp_pos) hdy_ge
          have h2 : x_m ^ 2 * |y - x_m| / x_p ^ 2 = κ * |y - x_m| := by dsimp only [κ]; ring
          linarith [mul_le_mul_of_nonneg_right hκ_lt.le (abs_nonneg (y - x_m))]
        · push Not at hle
          have hfy_gt : x_m < flatSurfaceMap r α y := by
            have h := strictMonoOn_flatSurfaceMap_Iio hr hα hm_lt_s (lt_trans hy.2 hp_lt_s) hle
            dsimp only [x_m] at h ⊢; rwa [isFixedPt_flatSurfaceMap_flatFixedMinus hr hα hΔ'.le] at h
          have hq_neg : y ^ 2 - α * y + r < 0 := by
            have hfac : y ^ 2 - α * y + r = (y - x_m) * (y - x_p) := by
              generalize x_m = u, x_p = v at hsum hmul ⊢; subst hsum; subst hmul; ring
            rw [hfac]; exact mul_neg_of_pos_of_neg (sub_pos.mpr hle) (sub_neg.mpr hy.2)
          have hfy_lt_y : flatSurfaceMap r α y < y := by
            have hsub := flatSurfaceMap_sub_self hα.ne' (lt_trans hy.2 hp_lt_s).ne
            linarith [div_neg_of_neg_of_pos hq_neg (sub_pos.mpr (lt_trans hy.2 hp_lt_s))]
          rw [abs_of_pos (sub_pos.mpr hfy_gt)]; linarith [abs_of_pos (sub_pos.mpr hle)]
    set M := x_p * |x₀ - x_m| / (x_p - x₀) + 1
    have hM_pos : 0 < M := add_pos_of_nonneg_of_pos
      (div_nonneg (by positivity) (sub_nonneg.mpr hx₀.2.le)) zero_lt_one
    have hexp : ∀ n : ℕ, |(flatSurfaceMap r α)^[n] x₀ - x_m| ≤ M * κ ^ n := fun n ↦ by
      set y := (flatSurfaceMap r α)^[n] x₀
      have hy := hmem n; have hyp_pos : 0 < x_p - y := sub_pos.mpr hy.2
      have hxp0_pos : 0 < x_p - x₀ := sub_pos.mpr hx₀.2
      have hid : y - x_m = κ ^ n * ((x₀ - x_m) / (x_p - x₀)) * (x_p - y) :=
        (div_eq_iff hyp_pos.ne').mp (hratio n)
      have habs : |y - x_m| = (x_p - y) * (|x₀ - x_m| / (x_p - x₀)) * κ ^ n := by
        rw [hid, abs_mul, abs_mul, abs_div, abs_of_pos hyp_pos,
          abs_of_pos (pow_pos hκ_pos n), abs_of_pos hxp0_pos]; ring
      rw [habs]; apply mul_le_mul_of_nonneg_right _ (pow_nonneg hκ_pos.le n); dsimp only [M]
      have hle1 : (x_p - y) * (|x₀ - x_m| / (x_p - x₀)) ≤ x_p * (|x₀ - x_m| / (x_p - x₀)) :=
        mul_le_mul_of_nonneg_right (by linarith [hy.1]) (by positivity)
      linarith [show x_p * (|x₀ - x_m| / (x_p - x₀)) = x_p * |x₀ - x_m| / (x_p - x₀) by ring]
    have htend : Filter.Tendsto (fun n : ℕ ↦ (flatSurfaceMap r α)^[n] x₀)
        Filter.atTop (nhds x_m) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hexp
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hκ_pos.le hκ_lt).const_mul M)
    exact ⟨hmem, hnoninc, ⟨M, hM_pos, hexp⟩, htend⟩
  refine ⟨?_, ?_, ?_, ⟨⟨hκ_pos, hκ_lt⟩, fun x₀ hx₀ ↦
    ⟨(hbasin x₀ hx₀).1, (hbasin x₀ hx₀).2.2.1, (hbasin x₀ hx₀).2.2.2⟩⟩⟩
  · intro x; constructor
    · rintro ⟨hden, hfix⟩
      have hx_s : x ≠ α - r / α := fun h ↦ hden (by rw [h]; field_simp [hα.ne']; ring)
      have hsub := flatSurfaceMap_sub_self hα.ne' hx_s
      rw [Function.IsFixedPt] at hfix; rw [hfix, sub_self] at hsub
      have hq0 : x ^ 2 - α * x + r = 0 :=
        (div_eq_zero_iff.mp hsub.symm).resolve_right (sub_ne_zero.mpr hx_s.symm)
      have hfac : (x - x_m) * (x - x_p) = 0 := by
        have : (x - x_m) * (x - x_p) = x ^ 2 - α * x + r := by
          generalize x_m = u, x_p = v at hsum hmul ⊢; subst hsum; subst hmul; ring
        rw [this, hq0]
      exact (mul_eq_zero.mp hfac).imp sub_eq_zero.mp sub_eq_zero.mp
    · rintro (rfl | rfl)
      · exact ⟨flatSurface_denom_flatFixedMinus hΔ'.le ▸ pow_ne_zero 2 hp_pos.ne',
          isFixedPt_flatSurfaceMap_flatFixedMinus hr hα hΔ'.le⟩
      · exact ⟨flatSurface_denom_flatFixedPlus hΔ'.le ▸ pow_ne_zero 2 hm_pos.ne',
          isFixedPt_flatSurfaceMap_flatFixedPlus hr hα hΔ'.le⟩
  · intro ε hε
    refine ⟨min ε (min x_m (x_p - x_m)), by positivity, fun x₀ hx₀ n ↦ ?_⟩
    have hx₀_Ico : x₀ ∈ Set.Ico 0 x_p := by
      rw [abs_lt] at hx₀
      have h1 := lt_of_lt_of_le hx₀.2 (le_trans (min_le_right _ _) (min_le_right _ _))
      have h2 := lt_of_le_of_lt (neg_le_neg (le_trans (min_le_right _ _) (min_le_left _ _))) hx₀.1
      exact ⟨by linarith, by linarith⟩
    exact lt_of_le_of_lt ((hbasin x₀ hx₀_Ico).2.1 n) (lt_of_lt_of_le hx₀ (min_le_left _ _))
  · refine ⟨(x_p - x_m) / 2, by linarith, fun δ hδ ↦ ?_⟩
    set η := min (δ / 2) ((x_p - x_m) / 2)
    have hη_pos : 0 < η := by positivity
    have hx₀_Ico : x_p - η ∈ Set.Ico 0 x_p :=
      ⟨by linarith [min_le_right (δ / 2) ((x_p - x_m) / 2)], by linarith⟩
    refine ⟨x_p - η, ⟨hx₀_Ico.1, lt_trans hx₀_Ico.2 hp_lt_s⟩, ?_, ?_⟩
    · rw [show x_p - η - x_p = -η by ring, abs_neg, abs_of_pos hη_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    · obtain ⟨n, hn⟩ := ((tendsto_iff_norm_sub_tendsto_zero.mp
        (hbasin (x_p - η) hx₀_Ico).2.2.2).eventually
        (gt_mem_nhds (show 0 < (x_p - x_m) / 2 by linarith))).exists
      dsimp only [Real.norm_eq_abs] at hn; rw [abs_lt] at hn
      refine ⟨n, ?_⟩
      rw [abs_of_neg (show (flatSurfaceMap r α)^[n] (x_p - η) - x_p < 0 by linarith)]
      linarith

end Papers.arxiv_2403_16905
