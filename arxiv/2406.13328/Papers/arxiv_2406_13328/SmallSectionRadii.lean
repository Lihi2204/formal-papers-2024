module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prachi Prajna Dash, Jugal Kishore Prajapat,
   Naveen Kumari, "Radii for sections of functions convex in one direction", arXiv:2406.13328,
   https://arxiv.org/abs/2406.13328. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_13328.Defs

import Papers.arxiv_2406_13328.CoeffBounds
import PaperLib.Analysis.Complex.PositiveRealPart

/-!
# Explicit Section Radii for $n = 2$ and $n = 3$

Explicit convexity, starlikeness, and close-to-convexity radii of order $\beta < 1$ for the
second and third Taylor sections `sectionPoly 2 f` and `sectionPoly 3 f` of functions
`f ∈ InClassGAlpha α` (`α ≤ 2`), together with unit-disk criteria for small $\alpha$ and
counterexamples documenting errata in `maing.tex`. All results
are proved under standard Lean axioms.

## Main declarations

- Taylor section evaluation helpers: `sectionPoly_two_eq`, `deriv_sectionPoly_two_eq`,
  `deriv_deriv_sectionPoly_two_eq`, `sectionPoly_three_eq`, `deriv_sectionPoly_three_eq`,
  `deriv_deriv_sectionPoly_three_eq`.
- Convexity of order $\beta$ (`n = 2, 3`): `psi1`, `rho1`, `isConvexOfOrderOn_sectionPoly_two`,
  `isConvexOn_sectionPoly_two_ball_one`, `isConvexOn_sectionPoly_two_rho1`, `psi2True`,
  `psi2Paper`, `rho2True`, `isConvexOfOrderOn_sectionPoly_three`,
  `isConvexOn_sectionPoly_three_ball_one`, `isConvexOn_sectionPoly_three_rho2True`.
- Starlikeness of order $\beta$ (`n = 2, 3`): `psi5`, `rho5`,
  `isStarlikeOfOrderOn_sectionPoly_two`, `isStarlikeOn_sectionPoly_two_ball_one`, `psi6`, `rho6`,
  `isStarlikeOfOrderOn_sectionPoly_three`, `isStarlikeOn_sectionPoly_three_ball_one`.
- Close-to-convexity of order $\beta$ (`n = 2, 3`): `psi9`, `rho9`,
  `isCloseToConvexOfOrderOn_sectionPoly_two`, `isCloseToConvexOn_sectionPoly_two_ball_one`,
  `psi10`, `rho10`, `isCloseToConvexOfOrderOn_sectionPoly_three`,
  `isCloseToConvexOn_sectionPoly_three_ball_one`.
- Erratum counterexamples: `not_isConvexOn_sectionPoly_three_ball_one_extremalTwo_half`,
  `not_isConvexOfOrderOn_sectionPoly_two_ball_one`,
  `not_isStarlikeOfOrderOn_sectionPoly_two_ball_one`,
  `not_isStarlikeOfOrderOn_sectionPoly_three_ball_one`,
  `not_isCloseToConvexOfOrderOn_sectionPoly_two_ball_one`,
  `not_isCloseToConvexOfOrderOn_sectionPoly_three_ball_one`.

## Source correspondence

In `maing.tex`:
- Section 3.1, proof of Theorem `\label{Th2.0}` (`maing.tex:178-208`):
  `psi1`, `rho1`, `isConvexOfOrderOn_sectionPoly_two`, `isConvexOn_sectionPoly_two_ball_one`,
  `isConvexOn_sectionPoly_two_rho1`, `psi2True`, `rho2True`,
  `isConvexOfOrderOn_sectionPoly_three`, `isConvexOn_sectionPoly_three_ball_one`,
  `isConvexOn_sectionPoly_three_rho2True`.
- Section 3.1, proof of Theorem `\label{Th2.1}` (`maing.tex:270-300`):
  `psi5`, `rho5`, `isStarlikeOfOrderOn_sectionPoly_two`, `isStarlikeOn_sectionPoly_two_ball_one`,
  `psi6`, `rho6`, `isStarlikeOfOrderOn_sectionPoly_three`,
  `isStarlikeOn_sectionPoly_three_ball_one`.
- Section 3.1, proof of Theorem `\label{Th2.2}` (`maing.tex:381-398`):
  `psi9`, `rho9`, `isCloseToConvexOfOrderOn_sectionPoly_two`,
  `isCloseToConvexOn_sectionPoly_two_ball_one`, `psi10`, `rho10`,
  `isCloseToConvexOfOrderOn_sectionPoly_three`, `isCloseToConvexOn_sectionPoly_three_ball_one`.

## Formalization Notes

In `maing.tex` (`arXiv:2406.13328v2`):
1. At `maing.tex:195`, the formula for $\psi_2(\alpha,\beta)$ omits the factor $\alpha^2$ in the
   first term under the radical, writing `(2 - \beta)^2` instead of `\alpha^2 (2 - \beta)^2`
   (`psi2Paper` vs. `psi2True`). This leads to the erroneous threshold $\alpha \le 0.5376$ at
   `maing.tex:205, 207` instead of the sharp threshold $\alpha \le 2/7$ (`rho2True_lt_one_iff`).
   At $\alpha = 1/2$, `extremalTwo (1 / 2) ∈ InClassGAlpha (1 / 2)` satisfies
   `1 < psi2Paper (1 / 2) 0`, yet `psi2True (1 / 2) 0 = 2 / 3 < 1` and `sectionPoly 3` fails to
   be convex on `Metric.ball 0 1` at `z = 9 / 10`
   (`not_isConvexOn_sectionPoly_three_ball_one_extremalTwo_half`).
2. At `maing.tex:188`, `s_2(z; f)` is claimed to be convex of order $\beta$ on all of
   $\mathbb{D}$ whenever $\alpha \in (0, 1/2]$; this holds for $\beta = 0$
   (`isConvexOn_sectionPoly_two_ball_one`), but fails for $\beta > 0$ such as $\beta = 1/2$,
   where `sectionPoly 2 (extremalTwo (1 / 2))` fails `IsConvexOfOrderOn ... (1 / 2) 1` at
   `z = 9 / 10` (`not_isConvexOfOrderOn_sectionPoly_two_ball_one`).
3. At `maing.tex:280` and `maing.tex:299`, `s_2(z; f)` (for $\alpha \in (0, 1]$) and
   `s_3(z; f)` (for $\alpha \in (0, 2/3]$) are claimed to be starlike of order $\beta$ on all of
   $\mathbb{D}$; both hold for $\beta = 0$ (`isStarlikeOn_sectionPoly_two_ball_one`,
   `isStarlikeOn_sectionPoly_three_ball_one`), but fail for $\beta = 1/2$ at $\alpha = 1$,
   `z = 9 / 10` (`not_isStarlikeOfOrderOn_sectionPoly_two_ball_one`) and at $\alpha = 2 / 3$,
   `z = 19 / 20` (`not_isStarlikeOfOrderOn_sectionPoly_three_ball_one`), respectively.
4. At `maing.tex:389` and `maing.tex:397`, `s_2(z; f)` (for $\alpha \in (0, 1]$) and
   `s_3(z; f)` (for $\alpha \in (0, 2/3]$) are claimed to be close-to-convex of order $\beta$ on
   all of $\mathbb{D}$; both hold for $\beta = 0$ (`isCloseToConvexOn_sectionPoly_two_ball_one`,
   `isCloseToConvexOn_sectionPoly_three_ball_one`), but fail for $\beta = 1 / 2$ at $\alpha = 1$,
   `z = 9 / 10` (`not_isCloseToConvexOfOrderOn_sectionPoly_two_ball_one`) and for
   $\beta = 19 / 20$ at $\alpha = 2 / 3$, `z = 99 / 100`
   (`not_isCloseToConvexOfOrderOn_sectionPoly_three_ball_one`), respectively.
-/

public section

open Filter Metric Set Topology
open scoped Real

namespace Papers.arxiv_2406_13328

/-! ### 1. Radius monotonicity and Taylor section evaluation helpers -/

section SectionHelpers

private lemma IsConvexOfOrderOn.mono_radius {f : ℂ → ℂ} {β r R : ℝ}
    (h : IsConvexOfOrderOn f β R) (hr0 : 0 < r) (hr : r ≤ R) : IsConvexOfOrderOn f β r := by
  rcases isConvexOfOrderOn_iff.mp h with ⟨_, hdiff, hf0, hdf0, hne, hre⟩
  exact isConvexOfOrderOn_iff.mpr ⟨hr0, hdiff.mono (Metric.ball_subset_ball hr), hf0, hdf0,
    fun z hz ↦ hne z (Metric.ball_subset_ball hr hz),
    fun z hz ↦ hre z (Metric.ball_subset_ball hr hz)⟩

private lemma IsStarlikeOfOrderOn.mono_radius {f : ℂ → ℂ} {β r R : ℝ}
    (h : IsStarlikeOfOrderOn f β R) (hr0 : 0 < r) (hr : r ≤ R) : IsStarlikeOfOrderOn f β r := by
  rcases isStarlikeOfOrderOn_iff.mp h with ⟨_, hdiff, hf0, hdf0, hdslope, hre⟩
  exact isStarlikeOfOrderOn_iff.mpr ⟨hr0, hdiff.mono (Metric.ball_subset_ball hr), hf0, hdf0,
    fun z hz ↦ hdslope z (Metric.ball_subset_ball hr hz),
    fun z hz ↦ hre z (Metric.ball_subset_ball hr hz)⟩

private lemma IsCloseToConvexOfOrderOn.mono_radius {f : ℂ → ℂ} {β r R : ℝ}
    (h : IsCloseToConvexOfOrderOn f β R) (hr0 : 0 < r) (hr : r ≤ R) :
    IsCloseToConvexOfOrderOn f β r := by
  rcases isCloseToConvexOfOrderOn_iff.mp h with ⟨_, hdiff, hf0, hdf0, ψ, θ, hψ, hre⟩
  exact isCloseToConvexOfOrderOn_iff.mpr ⟨hr0, hdiff.mono (Metric.ball_subset_ball hr), hf0, hdf0,
    ψ, θ, hψ.mono_radius hr0 hr, fun z hz ↦ hre z (Metric.ball_subset_ball hr hz)⟩

private lemma icc_one_two : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
private lemma icc_one_three : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
private lemma icc_two_two : Finset.Icc 2 2 = ({2} : Finset ℕ) := by decide
private lemma icc_two_three : Finset.Icc 2 3 = ({2, 3} : Finset ℕ) := by decide

/-- Explicit evaluation of `sectionPoly 2 f z` when `deriv f 0 = 1`. -/
theorem sectionPoly_two_eq {f : ℂ → ℂ} (hf1 : deriv f 0 = 1) (z : ℂ) :
    sectionPoly 2 f z = z + Complex.taylorCoeffZero f 2 * z ^ 2 := by
  rw [sectionPoly_apply, icc_one_two, Finset.sum_pair (by decide)]
  rw [Complex.taylorCoeffZero_one, hf1]
  ring

/-- Explicit evaluation of `deriv (sectionPoly 2 f) z` when `deriv f 0 = 1`. -/
theorem deriv_sectionPoly_two_eq {f : ℂ → ℂ} (hf1 : deriv f 0 = 1) (z : ℂ) :
    deriv (sectionPoly 2 f) z = 1 + 2 * Complex.taylorCoeffZero f 2 * z := by
  rw [deriv_sectionPoly, icc_one_two, Finset.sum_pair (by decide)]
  rw [Complex.taylorCoeffZero_one, hf1]
  norm_num

/-- Explicit evaluation of `deriv (deriv (sectionPoly 2 f)) z`. -/
theorem deriv_deriv_sectionPoly_two_eq (f : ℂ → ℂ) (z : ℂ) :
    deriv (deriv (sectionPoly 2 f)) z = 2 * Complex.taylorCoeffZero f 2 := by
  rw [deriv_deriv_sectionPoly, icc_two_two, Finset.sum_singleton]
  norm_num

/-- Explicit evaluation of `sectionPoly 3 f z` when `deriv f 0 = 1`. -/
theorem sectionPoly_three_eq {f : ℂ → ℂ} (hf1 : deriv f 0 = 1) (z : ℂ) :
    sectionPoly 3 f z =
      z + Complex.taylorCoeffZero f 2 * z ^ 2 + Complex.taylorCoeffZero f 3 * z ^ 3 := by
  rw [sectionPoly_apply, icc_one_three, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide), Complex.taylorCoeffZero_one, hf1]
  ring

/-- Explicit evaluation of `deriv (sectionPoly 3 f) z` when `deriv f 0 = 1`. -/
theorem deriv_sectionPoly_three_eq {f : ℂ → ℂ} (hf1 : deriv f 0 = 1) (z : ℂ) :
    deriv (sectionPoly 3 f) z =
      1 + 2 * Complex.taylorCoeffZero f 2 * z + 3 * Complex.taylorCoeffZero f 3 * z ^ 2 := by
  rw [deriv_sectionPoly, icc_one_three, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide), Complex.taylorCoeffZero_one, hf1]
  norm_num
  ring

/-- Explicit evaluation of `deriv (deriv (sectionPoly 3 f)) z`. -/
theorem deriv_deriv_sectionPoly_three_eq (f : ℂ → ℂ) (z : ℂ) :
    deriv (deriv (sectionPoly 3 f)) z =
      2 * Complex.taylorCoeffZero f 2 + 6 * Complex.taylorCoeffZero f 3 * z := by
  rw [deriv_deriv_sectionPoly, icc_two_three, Finset.sum_pair (by decide)]
  norm_num

private lemma norm_taylorCoeffZero_two_mul_two {α : ℝ} {f : ℂ → ℂ} (hf : InClassGAlpha α f)
    (hα : α ≤ 2) : 2 * ‖Complex.taylorCoeffZero f 2‖ ≤ α := by
  have h2 := norm_taylorCoeffZero_le hf hα (by decide : 2 ≤ 2)
  norm_num at h2
  linarith

private lemma norm_taylorCoeffZero_three_mul_three {α : ℝ} {f : ℂ → ℂ} (hf : InClassGAlpha α f)
    (hα : α ≤ 2) : 3 * ‖Complex.taylorCoeffZero f 3‖ ≤ α / 2 := by
  have h3 := norm_taylorCoeffZero_le hf hα (by decide : 2 ≤ 3)
  norm_num at h3
  linarith

private lemma norm_one_add_ge_sub {w : ℂ} : 1 - ‖w‖ ≤ ‖1 + w‖ := by
  have h := norm_sub_le (1 + w) w
  simp only [add_sub_cancel_right, norm_one] at h
  linarith

private lemma re_one_add_ge {w : ℂ} : 1 - ‖w‖ ≤ (1 + w).re := by
  have h := Complex.re_le_norm (-w)
  rw [norm_neg] at h
  simp only [Complex.neg_re, Complex.add_re, Complex.one_re] at h ⊢
  linarith

private lemma re_two_sub_ge {w : ℂ} : 2 - ‖w‖ ≤ (2 - w).re := by
  have h := Complex.re_le_norm w
  simp only [Complex.sub_re, Complex.re_ofNat]
  linarith

end SectionHelpers

/-! ### 2. Convexity of order $\beta$ for $n = 2, 3$ and erratum counterexamples -/

section SectionConvexity

/-- Convexity radius $\psi_1(\alpha, \beta) = (1 - \beta) / (\alpha (2 - \beta))$ for the second
section `sectionPoly 2 f`. -/
noncomputable def psi1 (α β : ℝ) : ℝ := (1 - β) / (α * (2 - β))

/-- Convexity radius $\rho_1(\alpha) = 1 / (2\alpha)$ (`\beta = 0`) for `sectionPoly 2 f`. -/
noncomputable def rho1 (α : ℝ) : ℝ := 1 / (2 * α)

theorem psi1_def (α β : ℝ) : psi1 α β = (1 - β) / (α * (2 - β)) := by rfl

theorem rho1_def (α : ℝ) : rho1 α = 1 / (2 * α) := by rfl

theorem psi1_zero_eq_rho1 (α : ℝ) : psi1 α 0 = rho1 α := by
  rw [psi1_def, rho1_def]
  ring

theorem psi1_pos {α β : ℝ} (hα : 0 < α) (hβ : β < 1) : 0 < psi1 α β := by
  rw [psi1_def]
  exact div_pos (by linarith) (mul_pos hα (by linarith))

theorem psi1_le_rho1 {α β : ℝ} (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    psi1 α β ≤ rho1 α := by
  rw [psi1_def, rho1_def, div_le_div_iff₀ (mul_pos hα (by linarith)) (mul_pos two_pos hα)]
  nlinarith

/-- Second-section convexity of order `β` on `Metric.ball 0 (psi1 α β)` for `f ∈ InClassGAlpha α`
(`α ≤ 2`, `β < 1`). -/
theorem isConvexOfOrderOn_sectionPoly_two {α : ℝ} {f : ℂ → ℂ} (hf : InClassGAlpha α f)
    (hα : α ≤ 2) {β : ℝ} (hβ : β < 1) :
    IsConvexOfOrderOn (sectionPoly 2 f) β (psi1 α β) := by
  have hα0 : 0 < α := hf.alpha_pos
  have h2a := norm_taylorCoeffZero_two_mul_two hf hα
  have hf1 : deriv f 0 = 1 := hf.isNormalizedAnalytic.deriv_zero
  have hsub : ∀ z ∈ Metric.ball (0 : ℂ) (psi1 α β),
      0 < 1 - α * ‖z‖ ∧ α * (2 - β) * ‖z‖ < 1 - β := by
    intro z hz
    have hρ0 : 0 ≤ ‖z‖ := norm_nonneg z
    have hρ_lt : ‖z‖ < (1 - β) / (α * (2 - β)) := by
      simpa [psi1_def, mem_ball_zero_iff] using hz
    have h2β : 0 < 2 - β := by linarith
    have hquad : α * (2 - β) * ‖z‖ < 1 - β := by
      linarith [(lt_div_iff₀ (mul_pos hα0 h2β)).mp hρ_lt]
    have har : α * ‖z‖ < 1 := by
      have hmul : α * ‖z‖ * (2 - β) < 1 * (2 - β) := by linarith
      exact (mul_lt_mul_iff_left₀ h2β).mp hmul
    exact ⟨by linarith, hquad⟩
  refine isConvexOfOrderOn_iff.mpr
    ⟨psi1_pos hα0 hβ, (differentiable_sectionPoly 2 f).differentiableOn, sectionPoly_zero 2 f,
      deriv_sectionPoly_zero (by decide) hf1, ?_, ?_⟩
  · intro z hz
    have hden_pos := (hsub z hz).1
    rw [deriv_sectionPoly_two_eq hf1]
    have hbound : ‖2 * Complex.taylorCoeffZero f 2 * z‖ ≤ α * ‖z‖ := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
      exact mul_le_mul_of_nonneg_right h2a (norm_nonneg z)
    have hnorm : 0 < ‖1 + 2 * Complex.taylorCoeffZero f 2 * z‖ := by
      linarith [norm_one_add_ge_sub (w := 2 * Complex.taylorCoeffZero f 2 * z)]
    exact norm_pos_iff.mp hnorm
  · intro z hz
    obtain ⟨hden_pos, hquad⟩ := hsub z hz
    set a₂ := Complex.taylorCoeffZero f 2
    rw [deriv_sectionPoly_two_eq hf1, deriv_deriv_sectionPoly_two_eq]
    have halg : (1 : ℂ) + z * (2 * a₂) / (1 + 2 * a₂ * z) =
        1 + (2 * a₂ * z) / (1 + 2 * a₂ * z) := by ring
    rw [halg]
    have hw : ‖2 * a₂ * z‖ ≤ α * ‖z‖ := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
      exact mul_le_mul_of_nonneg_right h2a (norm_nonneg z)
    have hnorm_den : 1 - α * ‖z‖ ≤ ‖1 + 2 * a₂ * z‖ := by
      linarith [norm_one_add_ge_sub (w := 2 * a₂ * z)]
    have hdiv_le : ‖(2 * a₂ * z) / (1 + 2 * a₂ * z)‖ ≤ (α * ‖z‖) / (1 - α * ‖z‖) := by
      rw [norm_div]
      exact div_le_div₀ (by positivity) hw hden_pos hnorm_den
    have hre : (1 - 2 * α * ‖z‖) / (1 - α * ‖z‖) ≤
        (1 + (2 * a₂ * z) / (1 + 2 * a₂ * z)).re := by
      have heq : 1 - (α * ‖z‖) / (1 - α * ‖z‖) = (1 - 2 * α * ‖z‖) / (1 - α * ‖z‖) := by
        field_simp [hden_pos.ne']
        ring
      linarith [re_one_add_ge (w := (2 * a₂ * z) / (1 + 2 * a₂ * z))]
    have hlt : β < (1 - 2 * α * ‖z‖) / (1 - α * ‖z‖) := by
      rw [lt_div_iff₀ hden_pos]
      have hid : (1 - 2 * α * ‖z‖) - β * (1 - α * ‖z‖) = (1 - β) - α * (2 - β) * ‖z‖ := by
        ring
      linarith
    exact lt_of_lt_of_le hlt hre

/-- Unit-disk convexity of `sectionPoly 2 f` when `f ∈ InClassGAlpha α` and `α ≤ 1 / 2`. -/
theorem isConvexOn_sectionPoly_two_ball_one {α : ℝ} {f : ℂ → ℂ} (hf : InClassGAlpha α f)
    (hα : α ≤ 1 / 2) : IsConvexOn (sectionPoly 2 f) 1 := by
  have hα0 : 0 < α := hf.alpha_pos
  have h0 := isConvexOfOrderOn_sectionPoly_two hf (by linarith) zero_lt_one
  rw [psi1_zero_eq_rho1] at h0
  have h1 : 1 ≤ rho1 α := by
    rw [rho1_def, le_div_iff₀ (mul_pos two_pos hα0)]
    linarith
  exact h0.mono_radius one_pos h1

/-- Second-section convexity on `Metric.ball 0 (rho1 α)` when `f ∈ InClassGAlpha α` and
`α ≤ 2`. -/
theorem isConvexOn_sectionPoly_two_rho1 {α : ℝ} {f : ℂ → ℂ} (hf : InClassGAlpha α f)
    (hα : α ≤ 2) : IsConvexOn (sectionPoly 2 f) (rho1 α) := by
  rw [← psi1_zero_eq_rho1]
  exact isConvexOfOrderOn_sectionPoly_two hf hα zero_lt_one

/-- Corrected third-section convexity radius $\psi_2(\alpha, \beta)$ of order $\beta$ for
`sectionPoly 3 f`. -/
noncomputable def psi2True (α β : ℝ) : ℝ :=
  (Real.sqrt (α ^ 2 * (2 - β) ^ 2 + 2 * α * (1 - β) * (3 - β)) - α * (2 - β)) /
    (α * (3 - β))

/-- Literal formula for $\psi_2(\alpha, \beta)$ printed at `maing.tex:195` (missing the factor
$\alpha^2$ in the first term under the square root). -/
noncomputable def psi2Paper (α β : ℝ) : ℝ :=
  (Real.sqrt ((2 - β) ^ 2 + 2 * α * (1 - β) * (3 - β)) - α * (2 - β)) /
    (α * (3 - β))

/-- Corrected third-section convexity radius $\rho_2(\alpha)$ (`\beta = 0`) for
`sectionPoly 3 f`. -/
noncomputable def rho2True (α : ℝ) : ℝ :=
  (Real.sqrt (4 * α ^ 2 + 6 * α) - 2 * α) / (3 * α)

theorem psi2True_def (α β : ℝ) :
    psi2True α β =
      (Real.sqrt (α ^ 2 * (2 - β) ^ 2 + 2 * α * (1 - β) * (3 - β)) - α * (2 - β)) /
        (α * (3 - β)) := by rfl

theorem psi2Paper_def (α β : ℝ) :
    psi2Paper α β =
      (Real.sqrt ((2 - β) ^ 2 + 2 * α * (1 - β) * (3 - β)) - α * (2 - β)) /
        (α * (3 - β)) := by rfl

theorem rho2True_def (α : ℝ) :
    rho2True α = (Real.sqrt (4 * α ^ 2 + 6 * α) - 2 * α) / (3 * α) := by rfl

theorem psi2True_zero_eq_rho2True (α : ℝ) : psi2True α 0 = rho2True α := by
  simp only [psi2True_def, rho2True_def, sub_zero]
  ring_nf

theorem psi2True_pos {α β : ℝ} (hα : 0 < α) (hβ : β < 1) : 0 < psi2True α β := by
  rw [psi2True_def]
  have h1β : 0 < 1 - β := by linarith
  have h2β : 0 < 2 - β := by linarith
  have h3β : 0 < 3 - β := by linarith
  have hden : 0 < α * (3 - β) := mul_pos hα h3β
  have hsub : 0 < 2 * α * (1 - β) * (3 - β) := by positivity
  have hlt : (α * (2 - β)) ^ 2 < α ^ 2 * (2 - β) ^ 2 + 2 * α * (1 - β) * (3 - β) := by
    nlinarith
  have hsqrt : α * (2 - β) <
      Real.sqrt (α ^ 2 * (2 - β) ^ 2 + 2 * α * (1 - β) * (3 - β)) :=
    (Real.lt_sqrt (mul_nonneg hα.le h2β.le)).mpr hlt
  exact div_pos (sub_pos.mpr hsqrt) hden

private lemma psi2True_quad_eq {α β : ℝ} (hα : 0 < α) (hβ : β < 1) :
    α * (3 - β) * (psi2True α β) ^ 2 + 2 * α * (2 - β) * psi2True α β - 2 * (1 - β) = 0 := by
  have h1β : 0 < 1 - β := by linarith
  have h3β : 0 < 3 - β := by linarith
  have hden : α * (3 - β) ≠ 0 := (mul_pos hα h3β).ne'
  have hD : 0 ≤ α ^ 2 * (2 - β) ^ 2 + 2 * α * (1 - β) * (3 - β) := by positivity
  have hmul : α * (3 - β) * psi2True α β + α * (2 - β) =
      Real.sqrt (α ^ 2 * (2 - β) ^ 2 + 2 * α * (1 - β) * (3 - β)) := by
    rw [psi2True_def]
    field_simp [hα.ne', h3β.ne']
    ring
  have hsq : (α * (3 - β) * psi2True α β + α * (2 - β)) ^ 2 =
      α ^ 2 * (2 - β) ^ 2 + 2 * α * (1 - β) * (3 - β) := by
    rw [hmul, Real.sq_sqrt hD]
  have hdiff : α * (3 - β) * (α * (3 - β) * (psi2True α β) ^ 2 +
      2 * α * (2 - β) * psi2True α β - 2 * (1 - β)) = 0 := by
    linear_combination hsq
  exact (mul_eq_zero.mp hdiff).resolve_left hden

private lemma psi2True_quad_le {α β ρ : ℝ} (hα : 0 < α) (hβ : β < 1)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ psi2True α β) :
    α * (3 - β) * ρ ^ 2 + 2 * α * (2 - β) * ρ - 2 * (1 - β) ≤ 0 ∧
      0 < 2 - 2 * α * ρ - α * ρ ^ 2 := by
  have hq := psi2True_quad_eq hα hβ
  have ha : 0 < α * (3 - β) := mul_pos hα (by linarith)
  have hb : 0 < 2 * α * (2 - β) := mul_pos (mul_pos two_pos hα) (by linarith)
  have hsq : ρ ^ 2 ≤ (psi2True α β) ^ 2 := by nlinarith
  have hle : α * (3 - β) * ρ ^ 2 + 2 * α * (2 - β) * ρ - 2 * (1 - β) ≤ 0 := by nlinarith
  have hid : (2 - β) * (α * ρ ^ 2 + 2 * α * ρ) + α * ρ ^ 2 =
      α * (3 - β) * ρ ^ 2 + 2 * α * (2 - β) * ρ := by ring
  have har2 : 0 ≤ α * ρ ^ 2 := mul_nonneg hα.le (sq_nonneg ρ)
  have h2β : 0 < 2 - β := by linarith
  have hmul : (2 - β) * (α * ρ ^ 2 + 2 * α * ρ) < (2 - β) * 2 := by linarith
  have hlt : α * ρ ^ 2 + 2 * α * ρ < 2 := lt_of_mul_lt_mul_left hmul h2β.le
  exact ⟨hle, by linarith⟩

theorem psi2True_antitoneOn {α : ℝ} (hα : 0 < α) :
    AntitoneOn (psi2True α) (Set.Ico 0 1) := by
  intro β₁ hβ₁ β₂ hβ₂ hle
  set r₁ := psi2True α β₁
  set r₂ := psi2True α β₂
  have hr₁_pos : 0 < r₁ := psi2True_pos hα hβ₁.2
  have hden_pos : 0 < 2 - 2 * α * r₁ - α * r₁ ^ 2 :=
    (psi2True_quad_le hα hβ₁.2 hr₁_pos.le le_rfl).2
  have hq₁ := psi2True_quad_eq hα hβ₁.2
  have hq₂ := psi2True_quad_eq hα hβ₂.2
  have hid : (α * (3 - β₂) * r₁ ^ 2 + 2 * α * (2 - β₂) * r₁ - 2 * (1 - β₂)) -
      (α * (3 - β₁) * r₁ ^ 2 + 2 * α * (2 - β₁) * r₁ - 2 * (1 - β₁)) =
      (β₂ - β₁) * (2 - 2 * α * r₁ - α * r₁ ^ 2) := by ring
  have hnonneg : 0 ≤ α * (3 - β₂) * r₁ ^ 2 + 2 * α * (2 - β₂) * r₁ - 2 * (1 - β₂) := by
    have hmul : 0 ≤ (β₂ - β₁) * (2 - 2 * α * r₁ - α * r₁ ^ 2) :=
      mul_nonneg (sub_nonneg.mpr hle) hden_pos.le
    linarith
  by_contra hr
  have hr_lt : r₁ < r₂ := lt_of_not_ge hr
  have ha : 0 < α * (3 - β₂) := mul_pos hα (by linarith [hβ₂.2])
  have hb : 0 < 2 * α * (2 - β₂) := mul_pos (mul_pos two_pos hα) (by linarith [hβ₂.2])
  have hsq : r₁ ^ 2 < r₂ ^ 2 := by nlinarith
  nlinarith

theorem rho2True_lt_one_iff {α : ℝ} (hα : 0 < α) : rho2True α < 1 ↔ 2 / 7 < α := by
  rw [rho2True_def, div_lt_one (mul_pos (by norm_num) hα)]
  have h1 : Real.sqrt (4 * α ^ 2 + 6 * α) - 2 * α < 3 * α ↔
      Real.sqrt (4 * α ^ 2 + 6 * α) < 5 * α := by constructor <;> intro h <;> linarith
  rw [h1, Real.sqrt_lt' (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- Third-section convexity of order `β` on `Metric.ball 0 (psi2True α β)` for
`f ∈ InClassGAlpha α` (`α ≤ 2`, `β < 1`). -/
theorem isConvexOfOrderOn_sectionPoly_three {α : ℝ} {f : ℂ → ℂ} (hf : InClassGAlpha α f)
    (hα : α ≤ 2) {β : ℝ} (hβ : β < 1) :
    IsConvexOfOrderOn (sectionPoly 3 f) β (psi2True α β) := by
  have hα0 : 0 < α := hf.alpha_pos
  have h2a := norm_taylorCoeffZero_two_mul_two hf hα
  have h3a := norm_taylorCoeffZero_three_mul_three hf hα
  have hf1 : deriv f 0 = 1 := hf.isNormalizedAnalytic.deriv_zero
  have hsub : ∀ z ∈ Metric.ball (0 : ℂ) (psi2True α β),
      0 < 2 - 2 * α * ‖z‖ - α * ‖z‖ ^ 2 ∧
      α * (3 - β) * ‖z‖ ^ 2 + 2 * α * (2 - β) * ‖z‖ - 2 * (1 - β) < 0 := by
    intro z hz
    have hρ0 : 0 ≤ ‖z‖ := norm_nonneg z
    have hρ_lt : ‖z‖ < psi2True α β := by simpa [mem_ball_zero_iff] using hz
    have hden := (psi2True_quad_le hα0 hβ hρ0 hρ_lt.le).2
    have ha : 0 < α * (3 - β) := mul_pos hα0 (by linarith)
    have hb : 0 < 2 * α * (2 - β) := mul_pos (mul_pos two_pos hα0) (by linarith)
    have hq := psi2True_quad_eq hα0 hβ
    have hsq : ‖z‖ ^ 2 < (psi2True α β) ^ 2 := by nlinarith
    exact ⟨hden, by nlinarith⟩
  refine isConvexOfOrderOn_iff.mpr
    ⟨psi2True_pos hα0 hβ, (differentiable_sectionPoly 3 f).differentiableOn, sectionPoly_zero 3 f,
      deriv_sectionPoly_zero (by decide) hf1, ?_, ?_⟩
  · intro z hz
    have hden_pos := (hsub z hz).1
    rw [deriv_sectionPoly_three_eq hf1]
    set a₂ := Complex.taylorCoeffZero f 2
    set a₃ := Complex.taylorCoeffZero f 3
    have hpert : ‖2 * a₂ * z + 3 * a₃ * z ^ 2‖ ≤ α * ‖z‖ + α / 2 * ‖z‖ ^ 2 := by
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖2 * a₂ * z‖ ≤ α * ‖z‖ := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat]
        exact mul_le_mul_of_nonneg_right h2a (norm_nonneg z)
      have h2 : ‖3 * a₃ * z ^ 2‖ ≤ α / 2 * ‖z‖ ^ 2 := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_pow]
        exact mul_le_mul_of_nonneg_right h3a (sq_nonneg _)
      linarith
    have hnorm : 0 < ‖1 + (2 * a₂ * z + 3 * a₃ * z ^ 2)‖ := by
      linarith [norm_one_add_ge_sub (w := 2 * a₂ * z + 3 * a₃ * z ^ 2)]
    rw [add_assoc]
    exact norm_pos_iff.mp hnorm
  · intro z hz
    obtain ⟨hden_pos, hquad⟩ := hsub z hz
    set a₂ := Complex.taylorCoeffZero f 2
    set a₃ := Complex.taylorCoeffZero f 3
    rw [deriv_sectionPoly_three_eq hf1, deriv_deriv_sectionPoly_three_eq]
    have hden_ne : 1 + 2 * a₂ * z + 3 * a₃ * z ^ 2 ≠ 0 := by
      have hpert : ‖2 * a₂ * z + 3 * a₃ * z ^ 2‖ ≤ α * ‖z‖ + α / 2 * ‖z‖ ^ 2 := by
        refine (norm_add_le _ _).trans ?_
        have h1 : ‖2 * a₂ * z‖ ≤ α * ‖z‖ := by
          rw [norm_mul, norm_mul, Complex.norm_ofNat]
          exact mul_le_mul_of_nonneg_right h2a (norm_nonneg z)
        have h2 : ‖3 * a₃ * z ^ 2‖ ≤ α / 2 * ‖z‖ ^ 2 := by
          rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_pow]
          exact mul_le_mul_of_nonneg_right h3a (sq_nonneg _)
        linarith
      have hnorm : 0 < ‖1 + (2 * a₂ * z + 3 * a₃ * z ^ 2)‖ := by
        linarith [norm_one_add_ge_sub (w := 2 * a₂ * z + 3 * a₃ * z ^ 2)]
      rw [add_assoc]
      exact norm_pos_iff.mp hnorm
    have halg : (1 : ℂ) + z * (2 * a₂ + 6 * a₃ * z) / (1 + 2 * a₂ * z + 3 * a₃ * z ^ 2) =
        2 - (1 - 3 * a₃ * z ^ 2) / (1 + 2 * a₂ * z + 3 * a₃ * z ^ 2) := by
      rw [eq_sub_iff_add_eq, add_assoc, ← add_div, one_add_div hden_ne, div_eq_iff hden_ne]
      ring
    rw [halg]
    have hnum_le : ‖1 - 3 * a₃ * z ^ 2‖ ≤ (2 + α * ‖z‖ ^ 2) / 2 := by
      refine (norm_sub_le _ _).trans ?_
      have h2 : ‖3 * a₃ * z ^ 2‖ ≤ α / 2 * ‖z‖ ^ 2 := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_pow]
        exact mul_le_mul_of_nonneg_right h3a (sq_nonneg _)
      rw [norm_one]
      linarith
    have hden_ge : (2 - 2 * α * ‖z‖ - α * ‖z‖ ^ 2) / 2 ≤ ‖1 + 2 * a₂ * z + 3 * a₃ * z ^ 2‖ := by
      have hpert : ‖2 * a₂ * z + 3 * a₃ * z ^ 2‖ ≤ α * ‖z‖ + α / 2 * ‖z‖ ^ 2 := by
        refine (norm_add_le _ _).trans ?_
        have h1 : ‖2 * a₂ * z‖ ≤ α * ‖z‖ := by
          rw [norm_mul, norm_mul, Complex.norm_ofNat]
          exact mul_le_mul_of_nonneg_right h2a (norm_nonneg z)
        have h2 : ‖3 * a₃ * z ^ 2‖ ≤ α / 2 * ‖z‖ ^ 2 := by
          rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_pow]
          exact mul_le_mul_of_nonneg_right h3a (sq_nonneg _)
        linarith
      have hnorm := norm_one_add_ge_sub (w := 2 * a₂ * z + 3 * a₃ * z ^ 2)
      rw [← add_assoc] at hnorm
      linarith
    have hdiv_le : ‖(1 - 3 * a₃ * z ^ 2) / (1 + 2 * a₂ * z + 3 * a₃ * z ^ 2)‖ ≤
        (2 + α * ‖z‖ ^ 2) / (2 - 2 * α * ‖z‖ - α * ‖z‖ ^ 2) := by
      have hhalf : ((2 + α * ‖z‖ ^ 2) / 2) / ((2 - 2 * α * ‖z‖ - α * ‖z‖ ^ 2) / 2) =
          (2 + α * ‖z‖ ^ 2) / (2 - 2 * α * ‖z‖ - α * ‖z‖ ^ 2) :=
        div_div_div_cancel_right₀ (by norm_num) _ _
      rw [norm_div, ← hhalf]
      exact div_le_div₀ (by positivity) hnum_le (by linarith) hden_ge
    have hre : (2 - 4 * α * ‖z‖ - 3 * α * ‖z‖ ^ 2) / (2 - 2 * α * ‖z‖ - α * ‖z‖ ^ 2) ≤
        (2 - (1 - 3 * a₃ * z ^ 2) / (1 + 2 * a₂ * z + 3 * a₃ * z ^ 2)).re := by
      have heq : 2 - (2 + α * ‖z‖ ^ 2) / (2 - 2 * α * ‖z‖ - α * ‖z‖ ^ 2) =
          (2 - 4 * α * ‖z‖ - 3 * α * ‖z‖ ^ 2) / (2 - 2 * α * ‖z‖ - α * ‖z‖ ^ 2) := by
        calc 2 - (2 + α * ‖z‖ ^ 2) / (2 - 2 * α * ‖z‖ - α * ‖z‖ ^ 2)
            = 2 * (2 - 2 * α * ‖z‖ - α * ‖z‖ ^ 2) / (2 - 2 * α * ‖z‖ - α * ‖z‖ ^ 2) -
                (2 + α * ‖z‖ ^ 2) / (2 - 2 * α * ‖z‖ - α * ‖z‖ ^ 2) := by
              rw [mul_div_cancel_right₀ _ hden_pos.ne']
          _ = (2 - 4 * α * ‖z‖ - 3 * α * ‖z‖ ^ 2) / (2 - 2 * α * ‖z‖ - α * ‖z‖ ^ 2) := by
              rw [← sub_div]
              congr 1
              ring
      linarith [re_two_sub_ge (w := (1 - 3 * a₃ * z ^ 2) / (1 + 2 * a₂ * z + 3 * a₃ * z ^ 2))]
    have hlt : β < (2 - 4 * α * ‖z‖ - 3 * α * ‖z‖ ^ 2) / (2 - 2 * α * ‖z‖ - α * ‖z‖ ^ 2) := by
      rw [lt_div_iff₀ hden_pos]
      have hid : (2 - 4 * α * ‖z‖ - 3 * α * ‖z‖ ^ 2) - β * (2 - 2 * α * ‖z‖ - α * ‖z‖ ^ 2) =
          -(α * (3 - β) * ‖z‖ ^ 2 + 2 * α * (2 - β) * ‖z‖ - 2 * (1 - β)) := by ring
      linarith
    exact lt_of_lt_of_le hlt hre

/-- Unit-disk convexity of `sectionPoly 3 f` when `f ∈ InClassGAlpha α` and `α ≤ 2 / 7`. -/
theorem isConvexOn_sectionPoly_three_ball_one {α : ℝ} {f : ℂ → ℂ} (hf : InClassGAlpha α f)
    (hα : α ≤ 2 / 7) : IsConvexOn (sectionPoly 3 f) 1 := by
  have hα0 : 0 < α := hf.alpha_pos
  have h0 := isConvexOfOrderOn_sectionPoly_three hf (by linarith) zero_lt_one
  rw [psi2True_zero_eq_rho2True] at h0
  have h1 : 1 ≤ rho2True α := by
    by_contra hlt
    have hgt := (rho2True_lt_one_iff hα0).mp (lt_of_not_ge hlt)
    linarith
  exact h0.mono_radius one_pos h1

/-- Third-section convexity on `Metric.ball 0 (rho2True α)` when `f ∈ InClassGAlpha α` and
`α ≤ 2`. -/
theorem isConvexOn_sectionPoly_three_rho2True {α : ℝ} {f : ℂ → ℂ} (hf : InClassGAlpha α f)
    (hα : α ≤ 2) : IsConvexOn (sectionPoly 3 f) (rho2True α) := by
  rw [← psi2True_zero_eq_rho2True]
  exact isConvexOfOrderOn_sectionPoly_three hf hα zero_lt_one

private lemma taylorCoeffZero_extremalTwo_two_aux {α : ℝ} (hα : α ≠ -1) :
    Complex.taylorCoeffZero (extremalTwo α) 2 = -(α : ℂ) / 2 := by
  rw [Complex.taylorCoeffZero_def, iteratedDeriv_succ, iteratedDeriv_one]
  rw [deriv_deriv_extremalTwo hα (mem_ball_self one_pos)]
  norm_num

private lemma taylorCoeffZero_extremalTwo_three_aux {α : ℝ} (hα : α ≠ -1) :
    Complex.taylorCoeffZero (extremalTwo α) 3 = (α : ℂ) * ((α : ℂ) - 1) / 6 := by
  rw [Complex.taylorCoeffZero_def, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
  have hev : deriv (deriv (extremalTwo α)) =ᶠ[𝓝 (0 : ℂ)]
      fun w ↦ -(α : ℂ) * (1 - w) ^ ((α : ℂ) - 1) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with w hw
    exact deriv_deriv_extremalTwo hα hw
  rw [hev.deriv_eq]
  have hslit : (1 : ℂ) - 0 ∈ Complex.slitPlane := by simp
  have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) 0 := by
    simpa using (hasDerivAt_id' (0 : ℂ)).const_sub (1 : ℂ)
  have hd : HasDerivAt (fun w : ℂ ↦ -(α : ℂ) * (1 - w) ^ ((α : ℂ) - 1))
      ((α : ℂ) * ((α : ℂ) - 1)) 0 := by
    have hp := (hsub.cpow_const hslit (c := (α : ℂ) - 1)).const_mul (-(α : ℂ))
    refine hp.congr_deriv ?_
    simp only [sub_zero, Complex.one_cpow]
    ring
  rw [hd.deriv]
  norm_num

/-- Erratum counterexample (`maing.tex:195, 205, 207`): `extremalTwo (1 / 2)` belongs to
`InClassGAlpha (1 / 2)` with `1 < psi2Paper (1 / 2) 0`, yet `psi2True (1 / 2) 0 < 1` and
`sectionPoly 3 (extremalTwo (1 / 2))` fails to be convex on `Metric.ball 0 1` at `z = 9 / 10`. -/
theorem not_isConvexOn_sectionPoly_three_ball_one_extremalTwo_half :
    InClassGAlpha (1 / 2) (extremalTwo (1 / 2)) ∧
      1 < psi2Paper (1 / 2) 0 ∧ psi2True (1 / 2) 0 < 1 ∧
      ¬ IsConvexOn (sectionPoly 3 (extremalTwo (1 / 2))) 1 := by
  have hg : InClassGAlpha (1 / 2) (extremalTwo (1 / 2)) :=
    inClassGAlpha_extremalTwo (by norm_num)
  have hpaper : 1 < psi2Paper (1 / 2) 0 := by
    rw [psi2Paper_def]
    have h7 : (5 / 2 : ℝ) ^ 2 < (2 - 0) ^ 2 + 2 * (1 / 2) * (1 - 0) * (3 - 0) := by norm_num
    have hsq : (5 / 2 : ℝ) < Real.sqrt ((2 - 0) ^ 2 + 2 * (1 / 2) * (1 - 0) * (3 - 0)) :=
      (Real.lt_sqrt (by norm_num)).mpr h7
    rw [lt_div_iff₀ (by norm_num)]
    linarith
  have htrue : psi2True (1 / 2) 0 < 1 := by
    rw [psi2True_zero_eq_rho2True, rho2True_lt_one_iff (by norm_num)]
    norm_num
  refine ⟨hg, hpaper, htrue, ?_⟩
  intro hconv
  have hz : ((9 / 10 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    norm_num
  have hre := (isConvexOfOrderOn_iff.mp hconv).2.2.2.2.2 _ hz
  have hf1 : deriv (extremalTwo (1 / 2)) 0 = 1 := hg.isNormalizedAnalytic.deriv_zero
  have ha2 : Complex.taylorCoeffZero (extremalTwo (1 / 2)) 2 = -(1 / 4 : ℂ) := by
    rw [taylorCoeffZero_extremalTwo_two_aux (by norm_num)]
    norm_num
  have ha3 : Complex.taylorCoeffZero (extremalTwo (1 / 2)) 3 = -(1 / 24 : ℂ) := by
    rw [taylorCoeffZero_extremalTwo_three_aux (by norm_num)]
    norm_num
  rw [deriv_sectionPoly_three_eq hf1, deriv_deriv_sectionPoly_three_eq, ha2, ha3] at hre
  have hval : (1 : ℂ) + ((9 / 10 : ℝ) : ℂ) * (2 * -(1 / 4 : ℂ) + 6 * -(1 / 24 : ℂ) *
      ((9 / 10 : ℝ) : ℂ)) / (1 + 2 * -(1 / 4 : ℂ) * ((9 / 10 : ℝ) : ℂ) +
      3 * -(1 / 24 : ℂ) * ((9 / 10 : ℝ) : ℂ) ^ 2) = -(163 / 359 : ℝ) := by
    norm_num
  rw [hval] at hre
  simp only [Complex.neg_re, Complex.ofReal_re] at hre
  norm_num at hre

/-- Erratum counterexample (`maing.tex:188`): `extremalTwo (1 / 2)` belongs to
`InClassGAlpha (1 / 2)`, yet `sectionPoly 2 (extremalTwo (1 / 2))` fails to be convex of order
`1 / 2` on `Metric.ball 0 1` (witnessed at `z = 9 / 10`). -/
theorem not_isConvexOfOrderOn_sectionPoly_two_ball_one :
    InClassGAlpha (1 / 2) (extremalTwo (1 / 2)) ∧
      ¬ IsConvexOfOrderOn (sectionPoly 2 (extremalTwo (1 / 2))) (1 / 2) 1 := by
  have hg : InClassGAlpha (1 / 2) (extremalTwo (1 / 2)) :=
    inClassGAlpha_extremalTwo (by norm_num)
  refine ⟨hg, ?_⟩
  intro hconv
  have hz : ((9 / 10 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    norm_num
  have hre := (isConvexOfOrderOn_iff.mp hconv).2.2.2.2.2 _ hz
  have hf1 : deriv (extremalTwo (1 / 2)) 0 = 1 := hg.isNormalizedAnalytic.deriv_zero
  have ha2 : Complex.taylorCoeffZero (extremalTwo (1 / 2)) 2 = -(1 / 4 : ℂ) := by
    rw [taylorCoeffZero_extremalTwo_two_aux (by norm_num)]
    norm_num
  rw [deriv_sectionPoly_two_eq hf1, deriv_deriv_sectionPoly_two_eq, ha2] at hre
  have hval : (1 : ℂ) + ((9 / 10 : ℝ) : ℂ) * (2 * -(1 / 4 : ℂ)) /
      (1 + 2 * -(1 / 4 : ℂ) * ((9 / 10 : ℝ) : ℂ)) = (2 / 11 : ℝ) := by
    norm_num
  rw [hval] at hre
  simp only [Complex.ofReal_re] at hre
  norm_num at hre

end SectionConvexity

/-! ### 3. Starlikeness of order $\beta$ for $n = 2, 3$ -/

section SectionStarlikeness

/-- Starlikeness radius $\psi_5(\alpha, \beta) = 2(1 - \beta)/(\alpha(2 - \beta))$ for
`sectionPoly 2 f`. -/
noncomputable def psi5 (α β : ℝ) : ℝ := 2 * (1 - β) / (α * (2 - β))

/-- Starlikeness radius $\rho_5(\alpha) = 1 / \alpha$ (`\beta = 0`) for `sectionPoly 2 f`. -/
noncomputable def rho5 (α : ℝ) : ℝ := 1 / α

theorem psi5_def (α β : ℝ) : psi5 α β = 2 * (1 - β) / (α * (2 - β)) := by rfl

theorem rho5_def (α : ℝ) : rho5 α = 1 / α := by rfl

theorem psi5_zero_eq_rho5 (α : ℝ) : psi5 α 0 = rho5 α := by
  simp only [psi5_def, rho5_def, sub_zero]
  by_cases hα : α = 0
  · simp [hα]
  · field_simp [hα]

theorem psi5_pos {α β : ℝ} (hα : 0 < α) (hβ : β < 1) : 0 < psi5 α β := by
  rw [psi5_def]
  exact div_pos (by linarith) (mul_pos hα (by linarith))

theorem psi5_le_rho5 {α β : ℝ} (hα : 0 < α) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    psi5 α β ≤ rho5 α := by
  rw [psi5_def, rho5_def, div_le_div_iff₀ (mul_pos hα (by linarith)) hα]
  nlinarith

/-- Second-section starlikeness of order `β` on `Metric.ball 0 (psi5 α β)` for
`f ∈ InClassGAlpha α` (`α ≤ 2`, `β < 1`). -/
theorem isStarlikeOfOrderOn_sectionPoly_two {α : ℝ} {f : ℂ → ℂ} (hf : InClassGAlpha α f)
    (hα : α ≤ 2) {β : ℝ} (hβ : β < 1) :
    IsStarlikeOfOrderOn (sectionPoly 2 f) β (psi5 α β) := by
  have hα0 : 0 < α := hf.alpha_pos
  have h2a := norm_taylorCoeffZero_two_mul_two hf hα
  have hf1 : deriv f 0 = 1 := hf.isNormalizedAnalytic.deriv_zero
  have hsub : ∀ z ∈ Metric.ball (0 : ℂ) (psi5 α β),
      0 < 2 - α * ‖z‖ ∧ α * (2 - β) * ‖z‖ < 2 * (1 - β) := by
    intro z hz
    have hρ_lt : ‖z‖ < 2 * (1 - β) / (α * (2 - β)) := by
      simpa [psi5_def, mem_ball_zero_iff] using hz
    have h2β : 0 < 2 - β := by linarith
    have hquad : α * (2 - β) * ‖z‖ < 2 * (1 - β) := by
      linarith [(lt_div_iff₀ (mul_pos hα0 h2β)).mp hρ_lt]
    have har : α * ‖z‖ < 2 := by
      have hmul : α * ‖z‖ * (2 - β) < 2 * (2 - β) := by linarith
      exact (mul_lt_mul_iff_left₀ h2β).mp hmul
    exact ⟨by linarith, hquad⟩
  refine isStarlikeOfOrderOn_of_ne_zero (psi5_pos hα0 hβ) hβ
    (differentiable_sectionPoly 2 f).differentiableOn
    (sectionPoly_zero 2 f) (deriv_sectionPoly_zero (by decide) hf1) ?_ ?_
  · intro z hz hz0
    have hden_pos := (hsub z hz).1
    rw [sectionPoly_two_eq hf1]
    set a₂ := Complex.taylorCoeffZero f 2
    have hfac : z + a₂ * z ^ 2 = z * (1 + a₂ * z) := by ring
    rw [hfac]
    have ha2z : ‖a₂ * z‖ ≤ α / 2 * ‖z‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z)
    have hnorm : 0 < ‖1 + a₂ * z‖ := by
      linarith [norm_one_add_ge_sub (w := a₂ * z)]
    exact mul_ne_zero hz0 (norm_pos_iff.mp hnorm)
  · intro z hz hz0
    obtain ⟨hden_pos, hquad⟩ := hsub z hz
    set a₂ := Complex.taylorCoeffZero f 2
    rw [sectionPoly_two_eq hf1, deriv_sectionPoly_two_eq hf1]
    have ha2z : ‖a₂ * z‖ ≤ α / 2 * ‖z‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z)
    have hden_ge : (2 - α * ‖z‖) / 2 ≤ ‖1 + a₂ * z‖ := by
      linarith [norm_one_add_ge_sub (w := a₂ * z)]
    have hden_ne : 1 + a₂ * z ≠ 0 := norm_pos_iff.mp (by linarith)
    have halg : z * (1 + 2 * a₂ * z) / (z + a₂ * z ^ 2) = 1 + (a₂ * z) / (1 + a₂ * z) := by
      rw [show z + a₂ * z ^ 2 = z * (1 + a₂ * z) by ring,
        show z * (1 + 2 * a₂ * z) = z * ((1 + a₂ * z) + a₂ * z) by ring,
        mul_div_mul_left _ _ hz0, add_div, div_self hden_ne]
    rw [halg]
    have hdiv_le : ‖(a₂ * z) / (1 + a₂ * z)‖ ≤ (α * ‖z‖) / (2 - α * ‖z‖) := by
      have hhalf : (α / 2 * ‖z‖) / ((2 - α * ‖z‖) / 2) = (α * ‖z‖) / (2 - α * ‖z‖) := by
        field_simp [hden_pos.ne']
      rw [norm_div, ← hhalf]
      exact div_le_div₀ (by positivity) ha2z (by linarith) hden_ge
    have hre : (2 - 2 * α * ‖z‖) / (2 - α * ‖z‖) ≤
        (1 + (a₂ * z) / (1 + a₂ * z)).re := by
      have heq : 1 - (α * ‖z‖) / (2 - α * ‖z‖) = (2 - 2 * α * ‖z‖) / (2 - α * ‖z‖) := by
        field_simp [hden_pos.ne']
        ring
      linarith [re_one_add_ge (w := (a₂ * z) / (1 + a₂ * z))]
    have hlt : β < (2 - 2 * α * ‖z‖) / (2 - α * ‖z‖) := by
      rw [lt_div_iff₀ hden_pos]
      have hid : (2 - 2 * α * ‖z‖) - β * (2 - α * ‖z‖) =
          2 * (1 - β) - α * (2 - β) * ‖z‖ := by ring
      linarith
    exact lt_of_lt_of_le hlt hre

/-- Unit-disk starlikeness of `sectionPoly 2 f` when `f ∈ InClassGAlpha α` and `α ≤ 1`. -/
theorem isStarlikeOn_sectionPoly_two_ball_one {α : ℝ} {f : ℂ → ℂ} (hf : InClassGAlpha α f)
    (hα : α ≤ 1) : IsStarlikeOn (sectionPoly 2 f) 1 := by
  have hα0 : 0 < α := hf.alpha_pos
  have h0 := isStarlikeOfOrderOn_sectionPoly_two hf (by linarith) zero_lt_one
  rw [psi5_zero_eq_rho5] at h0
  have h1 : 1 ≤ rho5 α := by
    rw [rho5_def, le_div_iff₀ hα0]
    linarith
  exact h0.mono_radius one_pos h1

/-- Erratum counterexample (`maing.tex:280`): `extremalTwo 1` belongs to `InClassGAlpha 1`, yet
`sectionPoly 2 (extremalTwo 1)` fails to be starlike of order `1 / 2` on `Metric.ball 0 1`
(witnessed at `z = 9 / 10`). -/
theorem not_isStarlikeOfOrderOn_sectionPoly_two_ball_one :
    InClassGAlpha 1 (extremalTwo 1) ∧
      ¬ IsStarlikeOfOrderOn (sectionPoly 2 (extremalTwo 1)) (1 / 2) 1 := by
  have hg : InClassGAlpha 1 (extremalTwo 1) := inClassGAlpha_extremalTwo one_pos
  refine ⟨hg, ?_⟩
  intro hstar
  set z : ℂ := ((9 / 10 : ℝ) : ℂ)
  have hz : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    norm_num
  have hz0 : z ≠ 0 := by norm_num [z]
  have hre := (isStarlikeOfOrderOn_iff.mp hstar).2.2.2.2.2 z hz
  have hf1 : deriv (extremalTwo 1) 0 = 1 := hg.isNormalizedAnalytic.deriv_zero
  have ha2 : Complex.taylorCoeffZero (extremalTwo 1) 2 = -(1 / 2 : ℂ) := by
    rw [taylorCoeffZero_extremalTwo_two_aux (by norm_num)]
    norm_num
  have hs2 : sectionPoly 2 (extremalTwo 1) z = ((99 / 200 : ℝ) : ℂ) := by
    rw [sectionPoly_two_eq hf1, ha2]
    norm_num [z]
  have hs2_ne : sectionPoly 2 (extremalTwo 1) z ≠ 0 := by
    rw [hs2]
    norm_num
  have hds2 : deriv (sectionPoly 2 (extremalTwo 1)) z = ((1 / 10 : ℝ) : ℂ) := by
    rw [deriv_sectionPoly_two_eq hf1, ha2]
    norm_num [z]
  rw [Complex.logDerivNormalized_eq_mul_deriv_div
      ((differentiable_sectionPoly 2 (extremalTwo 1)) z) (sectionPoly_zero 2 _) hz0 hs2_ne,
    hs2, hds2] at hre
  have hval : z * ((1 / 10 : ℝ) : ℂ) / ((99 / 200 : ℝ) : ℂ) = ((2 / 11 : ℝ) : ℂ) := by
    norm_num [z]
  rw [hval, Complex.ofReal_re] at hre
  norm_num at hre

/-- Starlikeness radius $\psi_6(\alpha, \beta)$ of order $\beta$ for `sectionPoly 3 f`. -/
noncomputable def psi6 (α β : ℝ) : ℝ :=
  (Real.sqrt (9 * (2 - β) ^ 2 * α ^ 2 + 24 * α * (1 - β) * (3 - β)) - 3 * (2 - β) * α) /
    (2 * α * (3 - β))

/-- Starlikeness radius $\rho_6(\alpha) = \sqrt{1 + 2/\alpha} - 1$ (`\beta = 0`) for
`sectionPoly 3 f`. -/
noncomputable def rho6 (α : ℝ) : ℝ := Real.sqrt (1 + 2 / α) - 1

theorem psi6_def (α β : ℝ) :
    psi6 α β =
      (Real.sqrt (9 * (2 - β) ^ 2 * α ^ 2 + 24 * α * (1 - β) * (3 - β)) - 3 * (2 - β) * α) /
        (2 * α * (3 - β)) := by rfl

theorem rho6_def (α : ℝ) : rho6 α = Real.sqrt (1 + 2 / α) - 1 := by rfl

theorem psi6_zero_eq_rho6 {α : ℝ} (hα : 0 < α) : psi6 α 0 = rho6 α := by
  rw [psi6_def, rho6_def]
  have hr : 9 * (2 - 0) ^ 2 * α ^ 2 + 24 * α * (1 - 0) * (3 - 0) =
      (6 * α) ^ 2 * (1 + 2 / α) := by
    field_simp [hα.ne']
    ring
  rw [hr, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  field_simp [hα.ne']
  ring

theorem psi6_pos {α β : ℝ} (hα : 0 < α) (hβ : β < 1) : 0 < psi6 α β := by
  rw [psi6_def]
  have h1β : 0 < 1 - β := by linarith
  have h2β : 0 < 2 - β := by linarith
  have h3β : 0 < 3 - β := by linarith
  have hden : 0 < 2 * α * (3 - β) := mul_pos (mul_pos two_pos hα) h3β
  have hsub : 0 < 24 * α * (1 - β) * (3 - β) := by positivity
  have hlt : (3 * (2 - β) * α) ^ 2 <
      9 * (2 - β) ^ 2 * α ^ 2 + 24 * α * (1 - β) * (3 - β) := by nlinarith
  have hsqrt : 3 * (2 - β) * α <
      Real.sqrt (9 * (2 - β) ^ 2 * α ^ 2 + 24 * α * (1 - β) * (3 - β)) :=
    (Real.lt_sqrt (by positivity)).mpr hlt
  exact div_pos (sub_pos.mpr hsqrt) hden

private lemma psi6_quad_eq {α β : ℝ} (hα : 0 < α) (hβ : β < 1) :
    α * (3 - β) * (psi6 α β) ^ 2 + 3 * α * (2 - β) * psi6 α β - 6 * (1 - β) = 0 := by
  have h1β : 0 < 1 - β := by linarith
  have h3β : 0 < 3 - β := by linarith
  have hden : 2 * α * (3 - β) ≠ 0 := (mul_pos (mul_pos two_pos hα) h3β).ne'
  have hD : 0 ≤ 9 * (2 - β) ^ 2 * α ^ 2 + 24 * α * (1 - β) * (3 - β) := by positivity
  have hmul : 2 * α * (3 - β) * psi6 α β + 3 * (2 - β) * α =
      Real.sqrt (9 * (2 - β) ^ 2 * α ^ 2 + 24 * α * (1 - β) * (3 - β)) := by
    rw [psi6_def]
    field_simp [hα.ne', h3β.ne']
    ring
  have hsq : (2 * α * (3 - β) * psi6 α β + 3 * (2 - β) * α) ^ 2 =
      9 * (2 - β) ^ 2 * α ^ 2 + 24 * α * (1 - β) * (3 - β) := by
    rw [hmul, Real.sq_sqrt hD]
  have hdiff : 4 * α * (3 - β) * (α * (3 - β) * (psi6 α β) ^ 2 +
      3 * α * (2 - β) * psi6 α β - 6 * (1 - β)) = 0 := by
    linear_combination hsq
  have hne : 4 * α * (3 - β) ≠ 0 := (mul_pos (mul_pos (by norm_num) hα) h3β).ne'
  exact (mul_eq_zero.mp hdiff).resolve_left hne

private lemma psi6_quad_le {α β ρ : ℝ} (hα : 0 < α) (hβ : β < 1)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ psi6 α β) :
    α * (3 - β) * ρ ^ 2 + 3 * α * (2 - β) * ρ - 6 * (1 - β) ≤ 0 ∧
      0 < 6 - 3 * α * ρ - α * ρ ^ 2 := by
  have hq := psi6_quad_eq hα hβ
  have ha : 0 < α * (3 - β) := mul_pos hα (by linarith)
  have hb : 0 < 3 * α * (2 - β) := mul_pos (mul_pos (by norm_num) hα) (by linarith)
  have hsq : ρ ^ 2 ≤ (psi6 α β) ^ 2 := by nlinarith
  have hle : α * (3 - β) * ρ ^ 2 + 3 * α * (2 - β) * ρ - 6 * (1 - β) ≤ 0 := by nlinarith
  have hid : (2 - β) * (α * ρ ^ 2 + 3 * α * ρ) + α * ρ ^ 2 =
      α * (3 - β) * ρ ^ 2 + 3 * α * (2 - β) * ρ := by ring
  have har2 : 0 ≤ α * ρ ^ 2 := mul_nonneg hα.le (sq_nonneg ρ)
  have h2β : 0 < 2 - β := by linarith
  have hmul : (2 - β) * (α * ρ ^ 2 + 3 * α * ρ) < (2 - β) * 6 := by linarith
  have hlt : α * ρ ^ 2 + 3 * α * ρ < 6 := lt_of_mul_lt_mul_left hmul h2β.le
  exact ⟨hle, by linarith⟩

theorem psi6_antitoneOn {α : ℝ} (hα : 0 < α) : AntitoneOn (psi6 α) (Set.Ico 0 1) := by
  intro β₁ hβ₁ β₂ hβ₂ hle
  set r₁ := psi6 α β₁
  set r₂ := psi6 α β₂
  have hr₁_pos : 0 < r₁ := psi6_pos hα hβ₁.2
  have hden_pos : 0 < 6 - 3 * α * r₁ - α * r₁ ^ 2 :=
    (psi6_quad_le hα hβ₁.2 hr₁_pos.le le_rfl).2
  have hq₁ := psi6_quad_eq hα hβ₁.2
  have hq₂ := psi6_quad_eq hα hβ₂.2
  have hid : (α * (3 - β₂) * r₁ ^ 2 + 3 * α * (2 - β₂) * r₁ - 6 * (1 - β₂)) -
      (α * (3 - β₁) * r₁ ^ 2 + 3 * α * (2 - β₁) * r₁ - 6 * (1 - β₁)) =
      (β₂ - β₁) * (6 - 3 * α * r₁ - α * r₁ ^ 2) := by ring
  have hnonneg : 0 ≤ α * (3 - β₂) * r₁ ^ 2 + 3 * α * (2 - β₂) * r₁ - 6 * (1 - β₂) := by
    have hmul : 0 ≤ (β₂ - β₁) * (6 - 3 * α * r₁ - α * r₁ ^ 2) :=
      mul_nonneg (sub_nonneg.mpr hle) hden_pos.le
    linarith
  by_contra hr
  have hr_lt : r₁ < r₂ := lt_of_not_ge hr
  have ha : 0 < α * (3 - β₂) := mul_pos hα (by linarith [hβ₂.2])
  have hb : 0 < 3 * α * (2 - β₂) := mul_pos (mul_pos (by norm_num) hα) (by linarith [hβ₂.2])
  have hsq : r₁ ^ 2 < r₂ ^ 2 := by nlinarith
  nlinarith

theorem rho6_lt_one_iff {α : ℝ} (hα : 0 < α) : rho6 α < 1 ↔ 2 / 3 < α := by
  rw [rho6_def]
  have h1 : Real.sqrt (1 + 2 / α) - 1 < 1 ↔ Real.sqrt (1 + 2 / α) < 2 := by
    constructor <;> intro h <;> linarith
  rw [h1, Real.sqrt_lt' (by norm_num)]
  constructor <;> intro h
  · have hdiv : 2 / α < 3 := by linarith
    rw [div_lt_iff₀ hα] at hdiv
    linarith
  · have hmul : 2 < 3 * α := by linarith
    have hdiv : 2 / α < 3 := (div_lt_iff₀ hα).mpr hmul
    linarith

/-- Third-section starlikeness of order `β` on `Metric.ball 0 (psi6 α β)` for
`f ∈ InClassGAlpha α` (`α ≤ 2`, `β < 1`). -/
theorem isStarlikeOfOrderOn_sectionPoly_three {α : ℝ} {f : ℂ → ℂ} (hf : InClassGAlpha α f)
    (hα : α ≤ 2) {β : ℝ} (hβ : β < 1) :
    IsStarlikeOfOrderOn (sectionPoly 3 f) β (psi6 α β) := by
  have hα0 : 0 < α := hf.alpha_pos
  have h2a := norm_taylorCoeffZero_two_mul_two hf hα
  have h3a := norm_taylorCoeffZero_three_mul_three hf hα
  have hf1 : deriv f 0 = 1 := hf.isNormalizedAnalytic.deriv_zero
  have hsub : ∀ z ∈ Metric.ball (0 : ℂ) (psi6 α β),
      0 < 6 - 3 * α * ‖z‖ - α * ‖z‖ ^ 2 ∧
      α * (3 - β) * ‖z‖ ^ 2 + 3 * α * (2 - β) * ‖z‖ - 6 * (1 - β) < 0 := by
    intro z hz
    have hρ0 : 0 ≤ ‖z‖ := norm_nonneg z
    have hρ_lt : ‖z‖ < psi6 α β := by simpa [mem_ball_zero_iff] using hz
    have hden := (psi6_quad_le hα0 hβ hρ0 hρ_lt.le).2
    have ha : 0 < α * (3 - β) := mul_pos hα0 (by linarith)
    have hb : 0 < 3 * α * (2 - β) := mul_pos (mul_pos (by norm_num) hα0) (by linarith)
    have hq := psi6_quad_eq hα0 hβ
    have hsq : ‖z‖ ^ 2 < (psi6 α β) ^ 2 := by nlinarith
    exact ⟨hden, by nlinarith⟩
  refine isStarlikeOfOrderOn_of_ne_zero (psi6_pos hα0 hβ) hβ
    (differentiable_sectionPoly 3 f).differentiableOn
    (sectionPoly_zero 3 f) (deriv_sectionPoly_zero (by decide) hf1) ?_ ?_
  · intro z hz hz0
    have hden_pos := (hsub z hz).1
    rw [sectionPoly_three_eq hf1]
    set a₂ := Complex.taylorCoeffZero f 2
    set a₃ := Complex.taylorCoeffZero f 3
    have hfac : z + a₂ * z ^ 2 + a₃ * z ^ 3 = z * (1 + (a₂ * z + a₃ * z ^ 2)) := by ring
    rw [hfac]
    have hpert : ‖a₂ * z + a₃ * z ^ 2‖ ≤ α / 2 * ‖z‖ + α / 6 * ‖z‖ ^ 2 := by
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖a₂ * z‖ ≤ α / 2 * ‖z‖ := by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z)
      have h2 : ‖a₃ * z ^ 2‖ ≤ α / 6 * ‖z‖ ^ 2 := by
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      linarith
    have hnorm : 0 < ‖1 + (a₂ * z + a₃ * z ^ 2)‖ := by
      linarith [norm_one_add_ge_sub (w := a₂ * z + a₃ * z ^ 2)]
    exact mul_ne_zero hz0 (norm_pos_iff.mp hnorm)
  · intro z hz hz0
    obtain ⟨hden_pos, hquad⟩ := hsub z hz
    set a₂ := Complex.taylorCoeffZero f 2
    set a₃ := Complex.taylorCoeffZero f 3
    rw [sectionPoly_three_eq hf1, deriv_sectionPoly_three_eq hf1]
    have hden_ge : (6 - 3 * α * ‖z‖ - α * ‖z‖ ^ 2) / 6 ≤ ‖1 + a₂ * z + a₃ * z ^ 2‖ := by
      have hpert : ‖a₂ * z + a₃ * z ^ 2‖ ≤ α / 2 * ‖z‖ + α / 6 * ‖z‖ ^ 2 := by
        refine (norm_add_le _ _).trans ?_
        have h1 : ‖a₂ * z‖ ≤ α / 2 * ‖z‖ := by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z)
        have h2 : ‖a₃ * z ^ 2‖ ≤ α / 6 * ‖z‖ ^ 2 := by
          rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        linarith
      have hnorm := norm_one_add_ge_sub (w := a₂ * z + a₃ * z ^ 2)
      rw [← add_assoc] at hnorm
      linarith
    have hden_ne : 1 + a₂ * z + a₃ * z ^ 2 ≠ 0 := norm_pos_iff.mp (by linarith)
    have halg : z * (1 + 2 * a₂ * z + 3 * a₃ * z ^ 2) / (z + a₂ * z ^ 2 + a₃ * z ^ 3) =
        1 + (a₂ * z + 2 * a₃ * z ^ 2) / (1 + a₂ * z + a₃ * z ^ 2) := by
      rw [show z + a₂ * z ^ 2 + a₃ * z ^ 3 = z * (1 + a₂ * z + a₃ * z ^ 2) by ring,
        show z * (1 + 2 * a₂ * z + 3 * a₃ * z ^ 2) =
          z * ((1 + a₂ * z + a₃ * z ^ 2) + (a₂ * z + 2 * a₃ * z ^ 2)) by ring,
        mul_div_mul_left _ _ hz0, add_div, div_self hden_ne]
    rw [halg]
    have hnum_le : ‖a₂ * z + 2 * a₃ * z ^ 2‖ ≤ (3 * α * ‖z‖ + 2 * α * ‖z‖ ^ 2) / 6 := by
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖a₂ * z‖ ≤ α / 2 * ‖z‖ := by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z)
      have h2 : ‖2 * a₃ * z ^ 2‖ ≤ α / 3 * ‖z‖ ^ 2 := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_pow]
        have : 2 * ‖a₃‖ ≤ α / 3 := by linarith
        exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
      linarith
    have hdiv_le : ‖(a₂ * z + 2 * a₃ * z ^ 2) / (1 + a₂ * z + a₃ * z ^ 2)‖ ≤
        (3 * α * ‖z‖ + 2 * α * ‖z‖ ^ 2) / (6 - 3 * α * ‖z‖ - α * ‖z‖ ^ 2) := by
      have hsix : ((3 * α * ‖z‖ + 2 * α * ‖z‖ ^ 2) / 6) /
          ((6 - 3 * α * ‖z‖ - α * ‖z‖ ^ 2) / 6) =
          (3 * α * ‖z‖ + 2 * α * ‖z‖ ^ 2) / (6 - 3 * α * ‖z‖ - α * ‖z‖ ^ 2) := by
        field_simp [hden_pos.ne']
      rw [norm_div, ← hsix]
      exact div_le_div₀ (by positivity) hnum_le (by linarith) hden_ge
    have hre : (6 - 6 * α * ‖z‖ - 3 * α * ‖z‖ ^ 2) / (6 - 3 * α * ‖z‖ - α * ‖z‖ ^ 2) ≤
        (1 + (a₂ * z + 2 * a₃ * z ^ 2) / (1 + a₂ * z + a₃ * z ^ 2)).re := by
      have heq : 1 - (3 * α * ‖z‖ + 2 * α * ‖z‖ ^ 2) / (6 - 3 * α * ‖z‖ - α * ‖z‖ ^ 2) =
          (6 - 6 * α * ‖z‖ - 3 * α * ‖z‖ ^ 2) / (6 - 3 * α * ‖z‖ - α * ‖z‖ ^ 2) := by
        rw [one_sub_div hden_pos.ne']
        congr 1
        ring
      linarith [re_one_add_ge (w := (a₂ * z + 2 * a₃ * z ^ 2) / (1 + a₂ * z + a₃ * z ^ 2))]
    have hlt : β < (6 - 6 * α * ‖z‖ - 3 * α * ‖z‖ ^ 2) / (6 - 3 * α * ‖z‖ - α * ‖z‖ ^ 2) := by
      rw [lt_div_iff₀ hden_pos]
      have hid : (6 - 6 * α * ‖z‖ - 3 * α * ‖z‖ ^ 2) - β * (6 - 3 * α * ‖z‖ - α * ‖z‖ ^ 2) =
          -(α * (3 - β) * ‖z‖ ^ 2 + 3 * α * (2 - β) * ‖z‖ - 6 * (1 - β)) := by ring
      linarith
    exact lt_of_lt_of_le hlt hre

/-- Unit-disk starlikeness of `sectionPoly 3 f` when `f ∈ InClassGAlpha α` and `α ≤ 2 / 3`. -/
theorem isStarlikeOn_sectionPoly_three_ball_one {α : ℝ} {f : ℂ → ℂ} (hf : InClassGAlpha α f)
    (hα : α ≤ 2 / 3) : IsStarlikeOn (sectionPoly 3 f) 1 := by
  have hα0 : 0 < α := hf.alpha_pos
  have h0 := isStarlikeOfOrderOn_sectionPoly_three hf (by linarith) zero_lt_one
  rw [psi6_zero_eq_rho6 hα0] at h0
  have h1 : 1 ≤ rho6 α := by
    by_contra hlt
    have hgt := (rho6_lt_one_iff hα0).mp (lt_of_not_ge hlt)
    linarith
  exact h0.mono_radius one_pos h1

/-- Erratum counterexample (`maing.tex:299`): `extremalTwo (2 / 3)` belongs to
`InClassGAlpha (2 / 3)`, yet `sectionPoly 3 (extremalTwo (2 / 3))` fails to be starlike of order
`1 / 2` on `Metric.ball 0 1` (witnessed at `z = 19 / 20`). -/
theorem not_isStarlikeOfOrderOn_sectionPoly_three_ball_one :
    InClassGAlpha (2 / 3) (extremalTwo (2 / 3)) ∧
      ¬ IsStarlikeOfOrderOn (sectionPoly 3 (extremalTwo (2 / 3))) (1 / 2) 1 := by
  have hg : InClassGAlpha (2 / 3) (extremalTwo (2 / 3)) :=
    inClassGAlpha_extremalTwo (by norm_num)
  refine ⟨hg, ?_⟩
  intro hstar
  set z : ℂ := ((19 / 20 : ℝ) : ℂ)
  have hz : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    norm_num
  have hz0 : z ≠ 0 := by norm_num [z]
  have hre := (isStarlikeOfOrderOn_iff.mp hstar).2.2.2.2.2 z hz
  have hf1 : deriv (extremalTwo (2 / 3)) 0 = 1 := hg.isNormalizedAnalytic.deriv_zero
  have ha2 : Complex.taylorCoeffZero (extremalTwo (2 / 3)) 2 = -(1 / 3 : ℂ) := by
    rw [taylorCoeffZero_extremalTwo_two_aux (by norm_num)]
    norm_num
  have ha3 : Complex.taylorCoeffZero (extremalTwo (2 / 3)) 3 = -(1 / 27 : ℂ) := by
    rw [taylorCoeffZero_extremalTwo_three_aux (by norm_num)]
    norm_num
  have hs3 : sectionPoly 3 (extremalTwo (2 / 3)) z = ((133361 / 216000 : ℝ) : ℂ) := by
    rw [sectionPoly_three_eq hf1, ha2, ha3]
    norm_num [z]
  have hs3_ne : sectionPoly 3 (extremalTwo (2 / 3)) z ≠ 0 := by
    rw [hs3]
    norm_num
  have hds3 : deriv (sectionPoly 3 (extremalTwo (2 / 3))) z = ((959 / 3600 : ℝ) : ℂ) := by
    rw [deriv_sectionPoly_three_eq hf1, ha2, ha3]
    norm_num [z]
  rw [Complex.logDerivNormalized_eq_mul_deriv_div
      ((differentiable_sectionPoly 3 (extremalTwo (2 / 3))) z) (sectionPoly_zero 3 _) hz0 hs3_ne,
    hs3, hds3] at hre
  have hval : z * ((959 / 3600 : ℝ) : ℂ) / ((133361 / 216000 : ℝ) : ℂ) =
      ((2877 / 7019 : ℝ) : ℂ) := by
    norm_num [z]
  rw [hval, Complex.ofReal_re] at hre
  norm_num at hre

end SectionStarlikeness

/-! ### 4. Close-to-convexity of order $\beta$ for $n = 2, 3$ -/

section SectionCloseToConvex

/-- Close-to-convexity radius $\psi_9(\alpha, \beta) = (1 - \beta) / \alpha$ for
`sectionPoly 2 f`. -/
noncomputable def psi9 (α β : ℝ) : ℝ := (1 - β) / α

/-- Close-to-convexity radius $\rho_9(\alpha) = 1 / \alpha$ (`\beta = 0`) for
`sectionPoly 2 f`. -/
noncomputable def rho9 (α : ℝ) : ℝ := 1 / α

theorem psi9_def (α β : ℝ) : psi9 α β = (1 - β) / α := by rfl

theorem rho9_def (α : ℝ) : rho9 α = 1 / α := by rfl

theorem psi9_zero_eq_rho9 (α : ℝ) : psi9 α 0 = rho9 α := by
  simp [psi9_def, rho9_def]

theorem psi9_pos {α β : ℝ} (hα : 0 < α) (hβ : β < 1) : 0 < psi9 α β := by
  rw [psi9_def]
  exact div_pos (by linarith) hα

theorem psi9_le_rho9 {α β : ℝ} (hα : 0 < α) (hβ0 : 0 ≤ β) : psi9 α β ≤ rho9 α := by
  rw [psi9_def, rho9_def]
  exact div_le_div_of_nonneg_right (by linarith) hα.le

/-- Second-section close-to-convexity of order `β` on `Metric.ball 0 (psi9 α β)` for
`f ∈ InClassGAlpha α` (`α ≤ 2`, `β < 1`). -/
theorem isCloseToConvexOfOrderOn_sectionPoly_two {α : ℝ} {f : ℂ → ℂ} (hf : InClassGAlpha α f)
    (hα : α ≤ 2) {β : ℝ} (hβ : β < 1) :
    IsCloseToConvexOfOrderOn (sectionPoly 2 f) β (psi9 α β) := by
  have hα0 : 0 < α := hf.alpha_pos
  have h2a := norm_taylorCoeffZero_two_mul_two hf hα
  have hf1 : deriv f 0 = 1 := hf.isNormalizedAnalytic.deriv_zero
  refine isCloseToConvexOfOrderOn_of_re_deriv_gt (psi9_pos hα0 hβ)
    (differentiable_sectionPoly 2 f).differentiableOn
    (sectionPoly_zero 2 f) (deriv_sectionPoly_zero (by decide) hf1) ?_
  intro z hz
  have hρ_lt : ‖z‖ < (1 - β) / α := by simpa [psi9_def, mem_ball_zero_iff] using hz
  have har : α * ‖z‖ < 1 - β := by linarith [(lt_div_iff₀ hα0).mp hρ_lt]
  rw [deriv_sectionPoly_two_eq hf1]
  have hw : ‖2 * Complex.taylorCoeffZero f 2 * z‖ ≤ α * ‖z‖ := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_right h2a (norm_nonneg z)
  linarith [re_one_add_ge (w := 2 * Complex.taylorCoeffZero f 2 * z)]

/-- Unit-disk close-to-convexity of `sectionPoly 2 f` when `f ∈ InClassGAlpha α` and
`α ≤ 1`. -/
theorem isCloseToConvexOn_sectionPoly_two_ball_one {α : ℝ} {f : ℂ → ℂ} (hf : InClassGAlpha α f)
    (hα : α ≤ 1) : IsCloseToConvexOn (sectionPoly 2 f) 1 := by
  have hα0 : 0 < α := hf.alpha_pos
  have h0 := isCloseToConvexOfOrderOn_sectionPoly_two hf (by linarith) zero_lt_one
  rw [psi9_zero_eq_rho9] at h0
  have h1 : 1 ≤ rho9 α := by
    rw [rho9_def, le_div_iff₀ hα0]
    linarith
  exact h0.mono_radius one_pos h1

/-- Close-to-convexity radius $\psi_{10}(\alpha, \beta) = \sqrt{1 + 2(1 - \beta)/\alpha} - 1$ for
`sectionPoly 3 f`. -/
noncomputable def psi10 (α β : ℝ) : ℝ := Real.sqrt (1 + 2 * (1 - β) / α) - 1

/-- Close-to-convexity radius $\rho_{10}(\alpha) = \sqrt{1 + 2/\alpha} - 1$ (`\beta = 0`) for
`sectionPoly 3 f`. -/
noncomputable def rho10 (α : ℝ) : ℝ := Real.sqrt (1 + 2 / α) - 1

theorem psi10_def (α β : ℝ) : psi10 α β = Real.sqrt (1 + 2 * (1 - β) / α) - 1 := by rfl

theorem rho10_def (α : ℝ) : rho10 α = Real.sqrt (1 + 2 / α) - 1 := by rfl

theorem psi10_zero_eq_rho10 (α : ℝ) : psi10 α 0 = rho10 α := by
  simp [psi10_def, rho10_def]

theorem psi10_pos {α β : ℝ} (hα : 0 < α) (hβ : β < 1) : 0 < psi10 α β := by
  rw [psi10_def]
  have hrad : 1 < 1 + 2 * (1 - β) / α := by
    linarith [div_pos (mul_pos two_pos (sub_pos.mpr hβ)) hα]
  have hsqrt : 1 < Real.sqrt (1 + 2 * (1 - β) / α) :=
    (Real.lt_sqrt zero_le_one).mpr (by linarith)
  linarith

theorem psi10_antitoneOn {α : ℝ} (hα : 0 < α) : AntitoneOn (psi10 α) (Set.Ico 0 1) := by
  intro β₁ _ β₂ _ hle
  rw [psi10_def, psi10_def]
  have hrad : 1 + 2 * (1 - β₂) / α ≤ 1 + 2 * (1 - β₁) / α := by
    linarith [div_le_div_of_nonneg_right (by linarith : 2 * (1 - β₂) ≤ 2 * (1 - β₁)) hα.le]
  linarith [Real.sqrt_le_sqrt hrad]

theorem psi10_le_rho10 {α β : ℝ} (hα : 0 < α) (hβ0 : 0 ≤ β) : psi10 α β ≤ rho10 α := by
  rw [psi10_def, rho10_def]
  have hrad : 1 + 2 * (1 - β) / α ≤ 1 + 2 / α := by
    linarith [div_le_div_of_nonneg_right (by linarith : 2 * (1 - β) ≤ 2) hα.le]
  linarith [Real.sqrt_le_sqrt hrad]

theorem rho10_lt_one_iff {α : ℝ} (hα : 0 < α) : rho10 α < 1 ↔ 2 / 3 < α := by
  rw [rho10_def]
  have h1 : Real.sqrt (1 + 2 / α) - 1 < 1 ↔ Real.sqrt (1 + 2 / α) < 2 := by
    constructor <;> intro h <;> linarith
  rw [h1, Real.sqrt_lt' (by norm_num)]
  constructor <;> intro h
  · have hdiv : 2 / α < 3 := by linarith
    rw [div_lt_iff₀ hα] at hdiv
    linarith
  · have hmul : 2 < 3 * α := by linarith
    have hdiv : 2 / α < 3 := (div_lt_iff₀ hα).mpr hmul
    linarith

/-- Third-section close-to-convexity of order `β` on `Metric.ball 0 (psi10 α β)` for
`f ∈ InClassGAlpha α` (`α ≤ 2`, `β < 1`). -/
theorem isCloseToConvexOfOrderOn_sectionPoly_three {α : ℝ} {f : ℂ → ℂ} (hf : InClassGAlpha α f)
    (hα : α ≤ 2) {β : ℝ} (hβ : β < 1) :
    IsCloseToConvexOfOrderOn (sectionPoly 3 f) β (psi10 α β) := by
  have hα0 : 0 < α := hf.alpha_pos
  have h2a := norm_taylorCoeffZero_two_mul_two hf hα
  have h3a := norm_taylorCoeffZero_three_mul_three hf hα
  have hf1 : deriv f 0 = 1 := hf.isNormalizedAnalytic.deriv_zero
  refine isCloseToConvexOfOrderOn_of_re_deriv_gt (psi10_pos hα0 hβ)
    (differentiable_sectionPoly 3 f).differentiableOn
    (sectionPoly_zero 3 f) (deriv_sectionPoly_zero (by decide) hf1) ?_
  intro z hz
  have hρ_lt : ‖z‖ < Real.sqrt (1 + 2 * (1 - β) / α) - 1 := by
    simpa [psi10_def, mem_ball_zero_iff] using hz
  have hρ0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hsqrt_gt : ‖z‖ + 1 < Real.sqrt (1 + 2 * (1 - β) / α) := by linarith
  have hrad_nonneg : 0 ≤ 1 + 2 * (1 - β) / α := by
    by_contra hneg
    have h0 : Real.sqrt (1 + 2 * (1 - β) / α) = 0 :=
      Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hneg)
    linarith
  have hsq : (‖z‖ + 1) ^ 2 < 1 + 2 * (1 - β) / α := by
    have hlt := pow_lt_pow_left₀ hsqrt_gt (by linarith) (by decide : 2 ≠ 0)
    rwa [Real.sq_sqrt hrad_nonneg] at hlt
  have hquad_div : ‖z‖ ^ 2 + 2 * ‖z‖ < 2 * (1 - β) / α := by linarith
  have hquad : α * (‖z‖ ^ 2 + 2 * ‖z‖) < 2 * (1 - β) := by
    linarith [(lt_div_iff₀ hα0).mp hquad_div]
  rw [deriv_sectionPoly_three_eq hf1, add_assoc]
  set a₂ := Complex.taylorCoeffZero f 2
  set a₃ := Complex.taylorCoeffZero f 3
  have hpert : ‖2 * a₂ * z + 3 * a₃ * z ^ 2‖ ≤ α * ‖z‖ + α / 2 * ‖z‖ ^ 2 := by
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖2 * a₂ * z‖ ≤ α * ‖z‖ := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
      exact mul_le_mul_of_nonneg_right h2a (norm_nonneg z)
    have h2 : ‖3 * a₃ * z ^ 2‖ ≤ α / 2 * ‖z‖ ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_pow]
      exact mul_le_mul_of_nonneg_right h3a (sq_nonneg _)
    linarith
  linarith [re_one_add_ge (w := 2 * a₂ * z + 3 * a₃ * z ^ 2)]

/-- Unit-disk close-to-convexity of `sectionPoly 3 f` when `f ∈ InClassGAlpha α` and
`α ≤ 2 / 3`. -/
theorem isCloseToConvexOn_sectionPoly_three_ball_one {α : ℝ} {f : ℂ → ℂ}
    (hf : InClassGAlpha α f) (hα : α ≤ 2 / 3) : IsCloseToConvexOn (sectionPoly 3 f) 1 := by
  have hα0 : 0 < α := hf.alpha_pos
  have h0 := isCloseToConvexOfOrderOn_sectionPoly_three hf (by linarith) zero_lt_one
  rw [psi10_zero_eq_rho10] at h0
  have h1 : 1 ≤ rho10 α := by
    by_contra hlt
    have hgt := (rho10_lt_one_iff hα0).mp (lt_of_not_ge hlt)
    linarith
  exact h0.mono_radius one_pos h1

private lemma convex_one_add_sq_inv_le_norm_deriv {ψ : ℂ → ℂ} (hψ : IsConvexOn ψ 1) {r : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) : 1 / (1 + r) ^ 2 ≤ ‖deriv ψ (r : ℂ)‖ := by
  rcases isConvexOfOrderOn_iff.mp hψ with ⟨_, hdiff, _, hdψ0, hne, hre⟩
  have hd1 : DifferentiableOn ℂ (deriv ψ) (Metric.ball 0 1) := hdiff.deriv isOpen_ball
  have hd2 : DifferentiableOn ℂ (deriv (deriv ψ)) (Metric.ball 0 1) := hd1.deriv isOpen_ball
  let P : ℂ → ℂ := fun z ↦ 1 + z * deriv (deriv ψ) z / deriv ψ z
  have hP : Complex.IsCaratheodoryOnDisc P := by
    rw [Complex.isCaratheodoryOnDisc_iff]
    refine ⟨(differentiableOn_const 1).add ((differentiableOn_id.mul hd2).div hd1 hne), ?_⟩
    exact fun z hz ↦ (hre z hz).le
  have hP0 : (P 0).re = 1 := by simp [P]
  let g : ℝ → ℝ := fun t ↦
    (1 + t) ^ 4 * ((deriv ψ (t : ℂ)).re ^ 2 + (deriv ψ (t : ℂ)).im ^ 2)
  have ht_ball : ∀ t ∈ Set.Icc (0 : ℝ) r, (t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    intro t ht
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact ht.2.trans_lt hr.2
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) r,
      HasDerivAt g (4 * (1 + t) ^ 3 * ((deriv ψ (t : ℂ)).re ^ 2 + (deriv ψ (t : ℂ)).im ^ 2) +
        (1 + t) ^ 4 * (2 * (deriv ψ (t : ℂ)).re * (deriv (deriv ψ) (t : ℂ)).re +
          2 * (deriv ψ (t : ℂ)).im * (deriv (deriv ψ) (t : ℂ)).im)) t := by
    intro t ht
    have hdu : HasDerivAt (fun s : ℝ ↦ deriv ψ (s : ℂ)) (deriv (deriv ψ) (t : ℂ)) t :=
      (hd1.differentiableAt (isOpen_ball.mem_nhds (ht_ball t ht))).hasDerivAt.comp_ofReal
    have hure : HasDerivAt (fun s : ℝ ↦ (deriv ψ (s : ℂ)).re) (deriv (deriv ψ) (t : ℂ)).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hdu
    have huim : HasDerivAt (fun s : ℝ ↦ (deriv ψ (s : ℂ)).im) (deriv (deriv ψ) (t : ℂ)).im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hdu
    have hsqnorm :
        HasDerivAt (fun s : ℝ ↦ (deriv ψ (s : ℂ)).re ^ 2 + (deriv ψ (s : ℂ)).im ^ 2)
          (2 * (deriv ψ (t : ℂ)).re * (deriv (deriv ψ) (t : ℂ)).re +
            2 * (deriv ψ (t : ℂ)).im * (deriv (deriv ψ) (t : ℂ)).im) t := by
      convert (hure.pow 2).add (huim.pow 2) using 1
      ring
    have hp4 : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ 4) (4 * (1 + t) ^ 3) t := by
      have h1s : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
      convert h1s.pow 4 using 1
      ring
    convert hp4.mul hsqnorm using 1
  have hg_cont : ContinuousOn g (Set.Icc 0 r) :=
    fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt
  have hg_diff : DifferentiableOn ℝ g (interior (Set.Icc 0 r)) :=
    fun t ht ↦ (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hg_nonneg : ∀ t ∈ interior (Set.Icc 0 r), 0 ≤ deriv g t := by
    intro t ht
    rw [interior_Icc] at ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) r := ⟨ht.1.le, ht.2.le⟩
    rw [(hg_deriv t ht_icc).deriv]
    set u := deriv ψ (t : ℂ)
    set v := deriv (deriv ψ) (t : ℂ)
    have hu_ne : u ≠ 0 := hne (t : ℂ) (ht_ball t ht_icc)
    have hnsq_pos : 0 < Complex.normSq u := Complex.normSq_pos.mpr hu_ne
    have hnsq_eq : u.re ^ 2 + u.im ^ 2 = Complex.normSq u := by
      rw [Complex.normSq_apply]
      ring
    have hdiv_re : u.re * v.re + u.im * v.im = Complex.normSq u * (v / u).re := by
      rw [Complex.div_re]
      field_simp [hnsq_pos.ne']
    have hP_re := hP.re_zero_mul_one_sub_div_one_add_le_re (ht_ball t ht_icc)
    have hnorm_t : ‖(t : ℂ)‖ = t := by
      rw [Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    rw [hP0, one_mul, hnorm_t] at hP_re
    have hP_eval : (P (t : ℂ)).re = 1 + t * (v / u).re := by
      simp only [P, Complex.add_re, Complex.one_re, mul_div_assoc, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rfl
    rw [hP_eval] at hP_re
    have h1t : 0 < 1 + t := by linarith [ht.1]
    have hmul_le := (div_le_iff₀ h1t).mp hP_re
    have hid' : (1 + t * (v / u).re) * (1 + t) - (1 - t) = t * (2 + (1 + t) * (v / u).re) := by
      ring
    have ht_mul : 0 ≤ t * (2 + (1 + t) * (v / u).re) := by linarith
    have hfactor : 0 ≤ 2 + (1 + t) * (v / u).re :=
      nonneg_of_mul_nonneg_right ht_mul ht.1
    have hid : 4 * (1 + t) ^ 3 * (u.re ^ 2 + u.im ^ 2) +
        (1 + t) ^ 4 * (2 * u.re * v.re + 2 * u.im * v.im) =
        2 * (1 + t) ^ 3 * Complex.normSq u * (2 + (1 + t) * (v / u).re) := by
      calc 4 * (1 + t) ^ 3 * (u.re ^ 2 + u.im ^ 2) +
            (1 + t) ^ 4 * (2 * u.re * v.re + 2 * u.im * v.im)
          = 4 * (1 + t) ^ 3 * Complex.normSq u +
              2 * (1 + t) ^ 4 * (u.re * v.re + u.im * v.im) := by rw [hnsq_eq]; ring
        _ = 4 * (1 + t) ^ 3 * Complex.normSq u +
              2 * (1 + t) ^ 4 * (Complex.normSq u * (v / u).re) := by rw [hdiv_re]
        _ = 2 * (1 + t) ^ 3 * Complex.normSq u * (2 + (1 + t) * (v / u).re) := by ring
    rw [hid]
    exact mul_nonneg (mul_nonneg (by positivity) hnsq_pos.le) hfactor
  have hmono : MonotoneOn g (Set.Icc 0 r) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 r) hg_cont hg_diff hg_nonneg
  have hg0_le : g 0 ≤ g r := hmono ⟨le_rfl, hr.1⟩ ⟨hr.1, le_rfl⟩ hr.1
  have hg0 : g 0 = 1 := by simp [g, hdψ0]
  have hgr : g r = ((1 + r) ^ 2 * ‖deriv ψ (r : ℂ)‖) ^ 2 := by
    have hsq : (deriv ψ (r : ℂ)).re ^ 2 + (deriv ψ (r : ℂ)).im ^ 2 = ‖deriv ψ (r : ℂ)‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    simp only [g, hsq]
    ring
  rw [hg0, hgr] at hg0_le
  have h1r_norm : 1 ≤ (1 + r) ^ 2 * ‖deriv ψ (r : ℂ)‖ := by
    by_contra hlt
    have hneg : ((1 + r) ^ 2 * ‖deriv ψ (r : ℂ)‖) ^ 2 < 1 := by
      have h0 : 0 ≤ (1 + r) ^ 2 * ‖deriv ψ (r : ℂ)‖ := by positivity
      nlinarith
    linarith
  have h1r2 : 0 < (1 + r) ^ 2 := sq_pos_of_pos (by linarith [hr.1])
  rw [div_le_iff₀ h1r2]
  linarith

/-- Erratum counterexample (`maing.tex:389`): `extremalTwo 1` belongs to `InClassGAlpha 1`, yet
`sectionPoly 2 (extremalTwo 1)` fails to be close-to-convex of order `1 / 2` on `Metric.ball 0 1`
(witnessed at `z = 9 / 10`). -/
theorem not_isCloseToConvexOfOrderOn_sectionPoly_two_ball_one :
    InClassGAlpha 1 (extremalTwo 1) ∧
      ¬ IsCloseToConvexOfOrderOn (sectionPoly 2 (extremalTwo 1)) (1 / 2) 1 := by
  have hg : InClassGAlpha 1 (extremalTwo 1) := inClassGAlpha_extremalTwo one_pos
  refine ⟨hg, ?_⟩
  intro hcc
  rcases isCloseToConvexOfOrderOn_iff.mp hcc with ⟨_, _, _, _, ψ, θ, hψ, hre⟩
  set r : ℝ := 9 / 10
  have hr : r ∈ Set.Ico (0 : ℝ) 1 := by norm_num [r]
  have hz : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr.1]
    exact hr.2
  have hre_r := hre (r : ℂ) hz
  have hψ_deriv := convex_one_add_sq_inv_le_norm_deriv hψ hr
  have hf1 : deriv (extremalTwo 1) 0 = 1 := hg.isNormalizedAnalytic.deriv_zero
  have ha2 : Complex.taylorCoeffZero (extremalTwo 1) 2 = -(1 / 2 : ℂ) := by
    rw [taylorCoeffZero_extremalTwo_two_aux (by norm_num)]
    norm_num
  have hds2 : deriv (sectionPoly 2 (extremalTwo 1)) (r : ℂ) = ((1 / 10 : ℝ) : ℂ) := by
    rw [deriv_sectionPoly_two_eq hf1, ha2]
    norm_num [r]
  have hnorm_ds2 : ‖deriv (sectionPoly 2 (extremalTwo 1)) (r : ℂ)‖ = 1 / 10 := by
    rw [hds2, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hup :
      (Complex.exp (Complex.I * θ) * deriv (sectionPoly 2 (extremalTwo 1)) (r : ℂ) /
        deriv ψ (r : ℂ)).re ≤ (1 / 10) / ‖deriv ψ (r : ℂ)‖ := by
    refine (Complex.re_le_norm _).trans_eq ?_
    rw [norm_div, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, hnorm_ds2]
  have hbound : (1 / 10 : ℝ) / ‖deriv ψ (r : ℂ)‖ ≤ (1 / 10) / (1 / (1 + r) ^ 2) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num [r]) hψ_deriv
  have hbound2 : (1 / 10 : ℝ) / (1 / (1 + r) ^ 2) = 361 / 1000 := by norm_num [r]
  linarith

/-- Erratum counterexample (`maing.tex:397`): `extremalTwo (2 / 3)` belongs to
`InClassGAlpha (2 / 3)`, yet `sectionPoly 3 (extremalTwo (2 / 3))` fails to be close-to-convex
of order `19 / 20` on `Metric.ball 0 1` (witnessed at `z = 99 / 100`). -/
theorem not_isCloseToConvexOfOrderOn_sectionPoly_three_ball_one :
    InClassGAlpha (2 / 3) (extremalTwo (2 / 3)) ∧
      ¬ IsCloseToConvexOfOrderOn (sectionPoly 3 (extremalTwo (2 / 3))) (19 / 20) 1 := by
  have hg : InClassGAlpha (2 / 3) (extremalTwo (2 / 3)) :=
    inClassGAlpha_extremalTwo (by norm_num)
  refine ⟨hg, ?_⟩
  intro hcc
  rcases isCloseToConvexOfOrderOn_iff.mp hcc with ⟨_, _, _, _, ψ, θ, hψ, hre⟩
  set r : ℝ := 99 / 100
  have hr : r ∈ Set.Ico (0 : ℝ) 1 := by norm_num [r]
  have hz : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr.1]
    exact hr.2
  have hre_r := hre (r : ℂ) hz
  have hψ_deriv := convex_one_add_sq_inv_le_norm_deriv hψ hr
  have hf1 : deriv (extremalTwo (2 / 3)) 0 = 1 := hg.isNormalizedAnalytic.deriv_zero
  have ha2 : Complex.taylorCoeffZero (extremalTwo (2 / 3)) 2 = -(1 / 3 : ℂ) := by
    rw [taylorCoeffZero_extremalTwo_two_aux (by norm_num)]
    norm_num
  have ha3 : Complex.taylorCoeffZero (extremalTwo (2 / 3)) 3 = -(1 / 27 : ℂ) := by
    rw [taylorCoeffZero_extremalTwo_three_aux (by norm_num)]
    norm_num
  have hds3 : deriv (sectionPoly 3 (extremalTwo (2 / 3))) (r : ℂ) =
      ((2311 / 10000 : ℝ) : ℂ) := by
    rw [deriv_sectionPoly_three_eq hf1, ha2, ha3]
    norm_num [r]
  have hnorm_ds3 : ‖deriv (sectionPoly 3 (extremalTwo (2 / 3))) (r : ℂ)‖ = 2311 / 10000 := by
    rw [hds3, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hup :
      (Complex.exp (Complex.I * θ) * deriv (sectionPoly 3 (extremalTwo (2 / 3))) (r : ℂ) /
        deriv ψ (r : ℂ)).re ≤ (2311 / 10000) / ‖deriv ψ (r : ℂ)‖ := by
    refine (Complex.re_le_norm _).trans_eq ?_
    rw [norm_div, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, hnorm_ds3]
  have hbound : (2311 / 10000 : ℝ) / ‖deriv ψ (r : ℂ)‖ ≤
      (2311 / 10000) / (1 / (1 + r) ^ 2) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num [r]) hψ_deriv
  have hbound2 : (2311 / 10000 : ℝ) / (1 / (1 + r) ^ 2) = 91517911 / 100000000 := by
    norm_num [r]
  linarith

end SectionCloseToConvex

end Papers.arxiv_2406_13328
