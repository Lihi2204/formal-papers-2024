module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Rajesh Hossain,
   "Pre-Schwarzian and Schwarzian norm Estimates for class of Ozaki Close-to-Convex functions",
   arXiv:2412.18284, https://arxiv.org/abs/2412.18284v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_18284.OzakiDistortion

import PaperLib.Analysis.UnivalentFunctions.Dieudonne
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# Schwarzian Norm Estimates for Ozaki Close-to-Convex Functions

Formalizes Lindelöf's inequality and the Carrasco–Hernández Schwarz–Pick ratio bound for analytic
self-maps of the open unit disc, the Schwarzian derivative representation in terms of the reduced
Ozaki function $\phi$, the sharp Schwarzian norm estimate $\|S_f\| \le 1 + 2\lambda$ on
$\mathcal{F}_0(\lambda)$ ($\frac{1}{2} \le \lambda \le 1$) under $f''(0) = 0$ via Dieudonné's
lemma together with sharpness on $f_\lambda$, the unrestricted Nehari–Robertson bound
$\|S_f\| \le 2$ on the convex class $\mathcal{C}$, the general Schwarzian norm bounds in terms of
$\gamma = |f''(0)| / (1 + 2\lambda)$, and explicit counterexamples refuting the literal misprints
in the source statements, all under standard Lean axioms.

## Main declarations

- **Lindelöf and Carrasco–Hernández disc self-map inequalities**:
  `Papers.arxiv_2412_18284.norm_le_add_div_one_add_mul_of_mapsTo_ball`,
  `Papers.arxiv_2412_18284.norm_sq_div_one_sub_norm_sq_le`,
  `Papers.arxiv_2412_18284.norm_sq_div_one_sub_norm_sq_le_sq_one_sub`,
  `Papers.arxiv_2412_18284.norm_sq_div_one_sub_norm_sq_le_of_map_zero`, and
  `Papers.arxiv_2412_18284.not_lemmaA_literal_real_const`.
- **Schwarzian representation and Möbius defect estimate**:
  `Papers.arxiv_2412_18284.IsOzakiClass.schwarzian_eq_ozakiReducedFunction`,
  `Papers.arxiv_2412_18284.one_sub_norm_conj_sub_div_one_sub_mul_sq`, and
  `Papers.arxiv_2412_18284.IsOzakiCloseToConvex.one_sub_norm_sq_sq_mul_norm_schwarzian_le_defect`.
- **Sharp Schwarzian norm estimate under $f''(0) = 0$ and boundary counterexamples**:
  `Papers.arxiv_2412_18284.schwarzian_ozakiExtremal`,
  `Papers.arxiv_2412_18284.ozakiBoundaryMap`,
  `Papers.arxiv_2412_18284.IsOzakiCloseToConvex.isSchwarzianBoundedBy_of_deriv_deriv_zero`,
  `Papers.arxiv_2412_18284.IsOzakiCloseToConvex.schwarzianNorm_le_of_deriv_deriv_zero`, and
  `Papers.arxiv_2412_18284.schwarzianNorm_ozakiExtremal`.
- **Unrestricted convex Schwarzian bound ($\lambda = 1/2$)**:
  `Papers.arxiv_2412_18284.isSchwarzianBoundedBy_two_of_isConvexAnalytic`,
  `Papers.arxiv_2412_18284.schwarzianNorm_le_two_of_isConvexAnalytic`, and
  `Papers.arxiv_2412_18284.schwarzianNorm_ozakiExtremal_half`.
- **General Schwarzian norm estimates in terms of $|f''(0)|$**:
  `Papers.arxiv_2412_18284.ozakiSecondDerivRatio`,
  `Papers.arxiv_2412_18284.IsOzakiCloseToConvex.schwarzianNorm_le_of_secondDerivRatio_lt_one`,
  and `Papers.arxiv_2412_18284.IsOzakiCloseToConvex.schwarzianNorm_le_of_secondDerivRatio_eq_one`.

## Source correspondence

In `main.tex` (`arXiv:2412.18284v1`):
- Lemma A (eq. (2.17), lines 334–339), eq. (2.26) (`\label{Eq-4.26}`, line 433), and eq. (2.31)
  (`\label{Eq-4.27}`, line 487): `norm_le_add_div_one_add_mul_of_mapsTo_ball`,
  `norm_sq_div_one_sub_norm_sq_le`, `norm_sq_div_one_sub_norm_sq_le_sq_one_sub`,
  `norm_sq_div_one_sub_norm_sq_le_of_map_zero`.
- Proof of Theorem 2.4, eqs. (2.19)–(2.25) (lines 397–430):
  `IsOzakiClass.schwarzian_eq_ozakiReducedFunction`,
  `one_sub_norm_conj_sub_div_one_sub_mul_sq`,
  `IsOzakiCloseToConvex.one_sub_norm_sq_sq_mul_norm_schwarzian_le_defect`.
- Theorem 2.4 (`\label{Th-4.4}`, lines 389–468):
  `IsOzakiCloseToConvex.one_sub_norm_sq_sq_mul_norm_schwarzian_le_of_deriv_deriv_zero`,
  `IsOzakiCloseToConvex.isSchwarzianBoundedBy_of_deriv_deriv_zero`,
  `IsOzakiCloseToConvex.schwarzianNorm_le_of_deriv_deriv_zero`,
  `schwarzian_ozakiExtremal`, `schwarzianNorm_ozakiExtremal`.
- Corollary 2.4 (lines 470–476):
  `isSchwarzianBoundedBy_two_of_isConvexAnalytic`,
  `schwarzianNorm_le_two_of_isConvexAnalytic`,
  `schwarzianNorm_ozakiExtremal_half`.
- Theorem 2.5 (`\label{Th-4.5}`, lines 477–498):
  `ozakiSecondDerivRatio`,
  `IsOzakiCloseToConvex.one_sub_norm_sq_sq_mul_norm_schwarzian_le_of_secondDerivRatio_lt_one`,
  `IsOzakiCloseToConvex.isSchwarzianBoundedBy_of_secondDerivRatio_lt_one`,
  `IsOzakiCloseToConvex.schwarzianNorm_le_of_secondDerivRatio_lt_one`,
  `IsOzakiCloseToConvex.isSchwarzianBoundedBy_of_secondDerivRatio_eq_one`,
  `IsOzakiCloseToConvex.schwarzianNorm_le_of_secondDerivRatio_eq_one`.

## Formalization Notes

In `arXiv:2412.18284v1`:
1. **Lemma A (eq. (2.17), line 337)**: The numerator $(\phi(0) + |z|)^2$ omits absolute-value bars
   around $\phi(0)$ (compare eq. (2.31), at line 487, which uses
   $\gamma = |\phi(0)|$). Even for the real-valued constant self-map $\phi(z) \equiv -1/2$ at
   $z = 1/2$, the left-hand side equals $1/3$ while the literal right-hand side vanishes
   (`not_lemmaA_literal_real_const`).
2. **Theorem 2.4 (`\label{Th-4.4}`, lines 389–468)**: For $\frac{1}{2} < \lambda \le 1$,
   $\frac{1 - 2\lambda}{2} < 0$; at eq. (2.20) (`\label{Eq-4.20}`, line 407) the triangle
   inequality drops the absolute value around $\frac{1 - 2\lambda}{2}$, and eq. (2.30)
   (`\label{Eq-4.32}`, line 457) writes $|z|^2$ in place of $z^2$ in $S_{f_\lambda}(z)$.
   Consequently, the extremal function $f_\lambda$ (which satisfies
   $f_\lambda \in \mathcal{F}_0(\lambda)$ and $f_\lambda''(0) = 0$) already gives
   $(1 - |0|^2)^2 |S_{f_\lambda}(0)| = 1 + 2\lambda > (1 + 2\lambda)(3 - 2\lambda)/2$ for every
   $\lambda \in (1/2, 1]$. Moreover, the theorem statement omits the standing hypothesis
   $f''(0) = 0$ used at line 431; without $f''(0) = 0$, the boundary function
   $g_\lambda(z) = ((1 - z)^{-2\lambda} - 1) / (2\lambda) \in \mathcal{F}_0(\lambda)$ has
   $\|S_{g_\lambda}\| = 2(1 + 2\lambda)(2\lambda - 1)$, which exceeds $1 + 2\lambda$ for all
   $\lambda \in (3/4, 1]$ (equaling $6 > 3$ at $\lambda = 1$). Under $f''(0) = 0$, Dieudonné's
   lemma yields the sharp bound $\|S_f\| \le 1 + 2\lambda$, attained by $f_\lambda$.
3. **Theorem 2.5 (`\label{Th-4.5}`, lines 477–498)**: Propagating eq. (2.25) (`\label{Eq-4.21}`,
   line 429) without absolute values around $\frac{1 - 2\lambda}{2}$ makes the stated bound smaller
   than $1 + 2\lambda$ for all $\lambda \in (1/2, 1]$ and strictly negative for $\lambda = 1$,
   $\gamma = 4/5$; in addition, $\gamma = 1$ (attained on $g_\lambda$) makes $1 - \gamma = 0$.
   Replacing $\frac{1 - 2\lambda}{2}$ by
   $\left|\frac{1 - 2\lambda}{2}\right| = \frac{2\lambda - 1}{2}$ for $\gamma < 1$, and treating
   the constant-$\phi$ boundary case $\gamma = 1$ separately with sharp bound
   $2(1 + 2\lambda)(2\lambda - 1)$, repairs the theorem.
-/

public section

namespace Papers.arxiv_2412_18284

open Complex Filter Metric Set Topology
open scoped ComplexConjugate

/-! ### Section 1: Lindelöf inequality and Carrasco–Hernández Schwarz–Pick ratio bound -/

section CarrascoHernandezRatio

/-- Counterexample to the literal un-normed numerator `(phi(0) + ‖z‖) ^ 2` for analytic self-maps
of `Metric.ball (0 : ℂ) 1`: the real constant map `phi = fun _ ↦ (-1 / 2 : ℂ)` is holomorphic and
maps `Metric.ball 0 1` into `Metric.ball 0 1`, yet at `z = 1 / 2` the ratio
`‖phi z‖ ^ 2 / (1 - ‖phi z‖ ^ 2)` equals `1 / 3` whereas
`((phi 0).re + ‖z‖) ^ 2 / ((1 - ‖phi 0‖) ^ 2 * (1 - ‖z‖ ^ 2))` equals `0`. -/
theorem not_lemmaA_literal_real_const :
    ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (Metric.ball 0 1) ∧
      MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1) ∧ (φ 0).im = 0 ∧
      ∃ z ∈ Metric.ball (0 : ℂ) 1,
        ((φ 0).re + ‖z‖) ^ 2 / ((1 - ‖φ 0‖) ^ 2 * (1 - ‖z‖ ^ 2)) <
          ‖φ z‖ ^ 2 / (1 - ‖φ z‖ ^ 2) := by
  refine ⟨fun _ ↦ (-1 / 2 : ℂ), differentiableOn_const _, fun _ _ ↦ ?_, by norm_num,
    (1 / 2 : ℂ), ?_, ?_⟩
  · rw [mem_ball_zero_iff]
    norm_num
  · rw [mem_ball_zero_iff]
    norm_num
  · norm_num

/-- **Lindelöf's inequality** for holomorphic self-maps of `Metric.ball (0 : ℂ) 1`:
if `DifferentiableOn ℂ φ (Metric.ball 0 1)` and `MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1)`,
then for every `z ∈ Metric.ball (0 : ℂ) 1`,
`‖φ z‖ ≤ (‖φ 0‖ + ‖z‖) / (1 + ‖φ 0‖ * ‖z‖)`. -/
theorem norm_le_add_div_one_add_mul_of_mapsTo_ball {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hmaps : MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1)) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖φ z‖ ≤ (‖φ 0‖ + ‖z‖) / (1 + ‖φ 0‖ * ‖z‖) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have ha1 : ‖φ 0‖ < 1 := mem_ball_zero_iff.mp (hmaps h0)
  have hw1 : ‖φ z‖ < 1 := mem_ball_zero_iff.mp (hmaps hz)
  have hsp : TauCeti.pseudoHyperbolicExpr (φ z) (φ 0) ≤ ‖z‖ := by
    simpa using TauCeti.pseudoHyperbolicExpr_map_le hφ hmaps hz h0
  set a : ℂ := φ 0
  set w : ℂ := φ z
  let ζ : ℂ := (w - a) / (1 - starRingEnd ℂ a * w)
  have hζ_norm : ‖ζ‖ ≤ ‖z‖ := by
    rwa [← TauCeti.pseudoHyperbolicExpr_def]
  have hζ_lt1 : ‖ζ‖ < 1 := hζ_norm.trans_lt hz1
  have hden_ne : 1 + starRingEnd ℂ a * ζ ≠ 0 := by
    simpa [map_neg, neg_mul, sub_neg_eq_add] using
      TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hζ_lt1.le
        (show ‖-a‖ < 1 by simpa using ha1)
  have hw_rec : w = (ζ + a) / (1 + starRingEnd ℂ a * ζ) := by
    have h1aw : 1 - starRingEnd ℂ a * w ≠ 0 :=
      TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hw1.le ha1
    rw [eq_div_iff hden_ne]
    dsimp [ζ]
    rw [← mul_div_assoc, one_add_div h1aw, div_add' _ _ _ h1aw, ← mul_div_assoc,
      div_eq_div_iff h1aw h1aw]
    ring
  have hden_pos : 0 < ‖1 + starRingEnd ℂ a * ζ‖ := norm_pos_iff.mpr hden_ne
  have hden_le : ‖1 + starRingEnd ℂ a * ζ‖ ≤ 1 + ‖a‖ * ‖ζ‖ := by
    calc ‖(1 : ℂ) + starRingEnd ℂ a * ζ‖
        ≤ ‖(1 : ℂ)‖ + ‖starRingEnd ℂ a * ζ‖ := norm_add_le _ _
      _ = 1 + ‖a‖ * ‖ζ‖ := by rw [norm_one, norm_mul, norm_conj]
  have hdef := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub ζ (-a)
  simp only [map_neg, neg_mul, sub_neg_eq_add, norm_neg] at hdef
  have h1mw_sq :
      1 - ‖w‖ ^ 2 = (1 - ‖ζ‖ ^ 2) * (1 - ‖a‖ ^ 2) / ‖1 + starRingEnd ℂ a * ζ‖ ^ 2 := by
    have hsq_ne : ‖1 + starRingEnd ℂ a * ζ‖ ^ 2 ≠ 0 := pow_ne_zero 2 hden_pos.ne'
    rw [hw_rec, norm_div, div_pow, sub_div' hsq_ne, one_mul, hdef]
  have h1aζ_pos : 0 < 1 + ‖a‖ * ‖ζ‖ := by positivity
  have h1az_pos : 0 < 1 + ‖a‖ * ‖z‖ := by positivity
  have h1mw_ge :
      (1 - ‖ζ‖ ^ 2) * (1 - ‖a‖ ^ 2) / (1 + ‖a‖ * ‖ζ‖) ^ 2 ≤ 1 - ‖w‖ ^ 2 := by
    rw [h1mw_sq]
    have hnum_nn : 0 ≤ (1 - ‖ζ‖ ^ 2) * (1 - ‖a‖ ^ 2) :=
      mul_nonneg (by nlinarith [norm_nonneg ζ]) (by nlinarith [norm_nonneg a])
    exact div_le_div_of_nonneg_left hnum_nn (sq_pos_of_pos hden_pos)
      (pow_le_pow_left₀ hden_pos.le hden_le 2)
  have hw_sq_le : ‖w‖ ^ 2 ≤ ((‖a‖ + ‖ζ‖) / (1 + ‖a‖ * ‖ζ‖)) ^ 2 := by
    have hid : 1 - (1 - ‖ζ‖ ^ 2) * (1 - ‖a‖ ^ 2) / (1 + ‖a‖ * ‖ζ‖) ^ 2 =
        ((‖a‖ + ‖ζ‖) / (1 + ‖a‖ * ‖ζ‖)) ^ 2 := by
      field_simp [h1aζ_pos.ne']
      ring
    linarith
  have hw_le_ζ : ‖w‖ ≤ (‖a‖ + ‖ζ‖) / (1 + ‖a‖ * ‖ζ‖) :=
    (sq_le_sq₀ (norm_nonneg w) (by positivity)).mp hw_sq_le
  refine hw_le_ζ.trans ?_
  rw [div_le_div_iff₀ h1aζ_pos h1az_pos]
  have h1a2 : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  nlinarith [mul_nonneg h1a2 (sub_nonneg.mpr hζ_norm)]

/-- **Sharp Carrasco–Hernández Schwarz–Pick ratio inequality** for holomorphic self-maps of
`Metric.ball (0 : ℂ) 1`:
`‖φ z‖ ^ 2 / (1 - ‖φ z‖ ^ 2) ≤ (‖φ 0‖ + ‖z‖) ^ 2 / ((1 - ‖φ 0‖ ^ 2) * (1 - ‖z‖ ^ 2))`. -/
theorem norm_sq_div_one_sub_norm_sq_le {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hmaps : MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1)) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖φ z‖ ^ 2 / (1 - ‖φ z‖ ^ 2) ≤
      (‖φ 0‖ + ‖z‖) ^ 2 / ((1 - ‖φ 0‖ ^ 2) * (1 - ‖z‖ ^ 2)) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have ha1 : ‖φ 0‖ < 1 := mem_ball_zero_iff.mp (hmaps h0)
  have hw1 : ‖φ z‖ < 1 := mem_ball_zero_iff.mp (hmaps hz)
  have hlin := norm_le_add_div_one_add_mul_of_mapsTo_ball hφ hmaps hz
  set a : ℝ := ‖φ 0‖
  set r : ℝ := ‖z‖
  set ρ : ℝ := ‖φ z‖
  set B : ℝ := (a + r) / (1 + a * r)
  have h1ar : 0 < 1 + a * r := by positivity
  have h1a2 : 0 < 1 - a ^ 2 := by nlinarith [norm_nonneg (φ 0)]
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith [norm_nonneg z]
  have h1ρ2 : 0 < 1 - ρ ^ 2 := by nlinarith [norm_nonneg (φ z)]
  have h1B2_eq : 1 - B ^ 2 = (1 - a ^ 2) * (1 - r ^ 2) / (1 + a * r) ^ 2 := by
    dsimp [B]
    field_simp [h1ar.ne']
    ring
  have h1B2_pos : 0 < 1 - B ^ 2 := by
    rw [h1B2_eq]
    positivity
  have hρB_sq : ρ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg (φ z)) hlin 2
  have hstep1 : ρ ^ 2 / (1 - ρ ^ 2) ≤ B ^ 2 / (1 - B ^ 2) := by
    rw [div_le_div_iff₀ h1ρ2 h1B2_pos]
    nlinarith
  refine hstep1.trans_eq ?_
  rw [h1B2_eq]
  dsimp [B]
  field_simp [h1ar.ne', h1a2.ne', h1r2.ne']

/-- Weakened denominator corollary with `(1 - ‖φ 0‖) ^ 2` in place of `1 - ‖φ 0‖ ^ 2`:
`‖φ z‖ ^ 2 / (1 - ‖φ z‖ ^ 2) ≤ (‖φ 0‖ + ‖z‖) ^ 2 / ((1 - ‖φ 0‖) ^ 2 * (1 - ‖z‖ ^ 2))`. -/
theorem norm_sq_div_one_sub_norm_sq_le_sq_one_sub {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hmaps : MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1)) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖φ z‖ ^ 2 / (1 - ‖φ z‖ ^ 2) ≤
      (‖φ 0‖ + ‖z‖) ^ 2 / ((1 - ‖φ 0‖) ^ 2 * (1 - ‖z‖ ^ 2)) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have ha1 : ‖φ 0‖ < 1 := mem_ball_zero_iff.mp (hmaps (mem_ball_self one_pos))
  have h1a : 0 < 1 - ‖φ 0‖ := sub_pos.mpr ha1
  have h1r2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  refine (norm_sq_div_one_sub_norm_sq_le hφ hmaps hz).trans ?_
  refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
  refine mul_le_mul_of_nonneg_right ?_ h1r2.le
  nlinarith [norm_nonneg (φ 0)]

/-- Origin-fixing specialization: if `φ 0 = 0`, then
`‖φ z‖ ^ 2 / (1 - ‖φ z‖ ^ 2) ≤ ‖z‖ ^ 2 / (1 - ‖z‖ ^ 2)` on `Metric.ball (0 : ℂ) 1`. -/
theorem norm_sq_div_one_sub_norm_sq_le_of_map_zero {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hmaps : MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1)) (h0 : φ 0 = 0) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖φ z‖ ^ 2 / (1 - ‖φ z‖ ^ 2) ≤ ‖z‖ ^ 2 / (1 - ‖z‖ ^ 2) := by
  simpa [h0] using norm_sq_div_one_sub_norm_sq_le hφ hmaps hz

end CarrascoHernandezRatio

/-! ### Section 2: Schwarzian representation via reduced function and Möbius defect estimate -/

section SchwarzianRepresentation

/-- Representation of the Schwarzian derivative of `f ∈ IsOzakiClass lam` in terms of
`φ = ozakiReducedFunction lam f`: for every `z ∈ Metric.ball (0 : ℂ) 1`,
`TauCeti.schwarzian f z = (1 + 2 * (lam : ℂ)) * (deriv φ z + ((1 - 2 * lam) / 2 : ℂ) * φ z ^ 2) /
(1 - z * φ z) ^ 2`. -/
theorem IsOzakiClass.schwarzian_eq_ozakiReducedFunction {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsOzakiClass lam f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    TauCeti.schwarzian f z =
      (1 + 2 * (lam : ℂ)) *
        (deriv (ozakiReducedFunction lam f) z +
          ((1 - 2 * (lam : ℂ)) / 2) * ozakiReducedFunction lam f z ^ 2) /
        (1 - z * ozakiReducedFunction lam f z) ^ 2 := by
  let φ : ℂ → ℂ := ozakiReducedFunction lam f
  have hsch := schwarzian_eq_deriv_preSchwarzian_sub_half_sq hf.isLocallyUnivalent hz
  have hev : Complex.preSchwarzian f =ᶠ[𝓝 z]
      fun w ↦ (1 + 2 * (lam : ℂ)) * φ w / (1 - w * φ w) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact hf.preSchwarzian_eq_ozakiReducedFunction hw
  have hφ_at : HasDerivAt φ (deriv φ z) z :=
    (hf.differentiableOn_ozakiReducedFunction.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hnum_at : HasDerivAt (fun w ↦ (1 + 2 * (lam : ℂ)) * φ w)
      ((1 + 2 * (lam : ℂ)) * deriv φ z) z :=
    hφ_at.const_mul (1 + 2 * (lam : ℂ))
  have hden_at : HasDerivAt (fun w ↦ 1 - w * φ w) (-(1 * φ z + z * deriv φ z)) z :=
    ((hasDerivAt_id' z).mul hφ_at).const_sub 1
  have h1zφ : 1 - z * φ z ≠ 0 := hf.one_sub_mul_ozakiReducedFunction_ne_zero hz
  have hquot : HasDerivAt (fun w ↦ (1 + 2 * (lam : ℂ)) * φ w / (1 - w * φ w))
      (((1 + 2 * (lam : ℂ)) * deriv φ z * (1 - z * φ z) -
          (1 + 2 * (lam : ℂ)) * φ z * -(1 * φ z + z * deriv φ z)) /
        (1 - z * φ z) ^ 2) z :=
    hnum_at.div hden_at h1zφ
  rw [hsch, hev.deriv_eq, hquot.deriv, hf.preSchwarzian_eq_ozakiReducedFunction hz]
  change (((1 + 2 * (lam : ℂ)) * deriv φ z * (1 - z * φ z) -
        (1 + 2 * (lam : ℂ)) * φ z * -(1 * φ z + z * deriv φ z)) /
      (1 - z * φ z) ^ 2) -
    ((1 + 2 * (lam : ℂ)) * φ z / (1 - z * φ z)) ^ 2 / 2 =
    (1 + 2 * (lam : ℂ)) * (deriv φ z + ((1 - 2 * (lam : ℂ)) / 2) * φ z ^ 2) / (1 - z * φ z) ^ 2
  have hsq : (1 - z * φ z) ^ 2 ≠ 0 := pow_ne_zero 2 h1zφ
  rw [div_pow, div_div, sub_eq_iff_eq_add, div_add_div _ _ hsq (mul_ne_zero hsq two_ne_zero),
    div_eq_div_iff hsq (mul_ne_zero hsq (mul_ne_zero hsq two_ne_zero))]
  ring

/-- Algebraic Möbius defect identity: whenever `1 - z * w ≠ 0`,
`1 - ‖(conj z - w) / (1 - z * w)‖ ^ 2 = (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - z * w‖ ^ 2`. -/
theorem one_sub_norm_conj_sub_div_one_sub_mul_sq {z w : ℂ} (hne : 1 - z * w ≠ 0) :
    1 - ‖(starRingEnd ℂ z - w) / (1 - z * w)‖ ^ 2 =
      (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - z * w‖ ^ 2 := by
  have hdef := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub (starRingEnd ℂ z) w
  have hden_eq : (1 : ℂ) - starRingEnd ℂ w * starRingEnd ℂ z = starRingEnd ℂ (1 - z * w) := by
    simp [mul_comm]
  rw [hden_eq, norm_conj, norm_conj] at hdef
  have hpos : 0 < ‖1 - z * w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  rw [norm_div, div_pow, sub_div' hpos.ne', one_mul, hdef, mul_comm (1 - ‖z‖ ^ 2)]

/-- Whenever `z, w ∈ Metric.ball (0 : ℂ) 1`, the auxiliary Möbius quotient
`(conj z - w) / (1 - z * w)` has norm strictly less than `1`. -/
theorem norm_conj_sub_div_one_sub_mul_lt_one {z w : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ‖(starRingEnd ℂ z - w) / (1 - z * w)‖ < 1 := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hzw_lt : ‖z * w‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg z) hw1.le).trans_lt hz1
  have hne : 1 - z * w ≠ 0 := by
    intro h0
    have h1 : z * w = 1 := (sub_eq_zero.mp h0).symm
    rw [h1, norm_one] at hzw_lt
    exact lt_irrefl 1 hzw_lt
  have hdef := one_sub_norm_conj_sub_div_one_sub_mul_sq hne
  have hpos : 0 < (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - z * w‖ ^ 2 := by
    have h1w : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have hden : 0 < ‖1 - z * w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    positivity
  have hsq_lt : ‖(starRingEnd ℂ z - w) / (1 - z * w)‖ ^ 2 < 1 ^ 2 := by linarith
  exact (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp hsq_lt

/-- Repaired Schwarz–Pick and Möbius-defect upper bound for `IsOzakiCloseToConvex lam f` when
`φ = ozakiReducedFunction lam f` maps `Metric.ball 0 1` into `Metric.ball 0 1`:
`(1 - ‖z‖ ^ 2) ^ 2 * ‖S_f(z)‖ ≤ (1 + 2 * lam) * (1 - ‖(conj z - φ z) / (1 - z * φ z)‖ ^ 2) *
(1 + (2 * lam - 1) / 2 * (‖φ z‖ ^ 2 * (1 - ‖z‖ ^ 2) / (1 - ‖φ z‖ ^ 2)))`. -/
theorem IsOzakiCloseToConvex.one_sub_norm_sq_sq_mul_norm_schwarzian_le_defect {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsOzakiCloseToConvex lam f)
    (hmaps : MapsTo (ozakiReducedFunction lam f) (Metric.ball 0 1) (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖ ≤
      (1 + 2 * lam) *
        (1 - ‖(starRingEnd ℂ z - ozakiReducedFunction lam f z) /
          (1 - z * ozakiReducedFunction lam f z)‖ ^ 2) *
        (1 + (2 * lam - 1) / 2 *
          (‖ozakiReducedFunction lam f z‖ ^ 2 * (1 - ‖z‖ ^ 2) /
            (1 - ‖ozakiReducedFunction lam f z‖ ^ 2))) := by
  set φ : ℂ → ℂ := ozakiReducedFunction lam f
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hφz_lt : ‖φ z‖ < 1 := mem_ball_zero_iff.mp (hmaps hz)
  have h1lam : 0 < 1 + 2 * lam := hf.isOzakiClass.one_add_two_mul_lam_pos
  have h2lam1 : 0 ≤ (2 * lam - 1) / 2 := by linarith [hf.half_le_lam]
  have h1z2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h1φ2 : 0 < 1 - ‖φ z‖ ^ 2 := by nlinarith [norm_nonneg (φ z)]
  have h1zφ : 1 - z * φ z ≠ 0 := hf.isOzakiClass.one_sub_mul_ozakiReducedFunction_ne_zero hz
  have hden_pos : 0 < ‖1 - z * φ z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1zφ)
  have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le
    hf.isOzakiClass.differentiableOn_ozakiReducedFunction hmaps hz
  have hd_le : ‖deriv φ z‖ ≤ (1 - ‖φ z‖ ^ 2) / (1 - ‖z‖ ^ 2) := by
    rw [div_le_div_iff₀ h1φ2 h1z2, one_mul] at hsp
    exact (le_div_iff₀ h1z2).mpr hsp
  have hsch := hf.isOzakiClass.schwarzian_eq_ozakiReducedFunction hz
  have hnorm_coeff : ‖(1 - 2 * (lam : ℂ)) / 2‖ = (2 * lam - 1) / 2 := by
    have : (1 - 2 * (lam : ℂ)) / 2 = -(((2 * lam - 1) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, norm_neg, Complex.norm_real, Real.norm_of_nonneg h2lam1]
  have htri :
      ‖deriv φ z + ((1 - 2 * (lam : ℂ)) / 2) * φ z ^ 2‖ ≤
        (1 - ‖φ z‖ ^ 2) / (1 - ‖z‖ ^ 2) + (2 * lam - 1) / 2 * ‖φ z‖ ^ 2 := by
    calc ‖deriv φ z + ((1 - 2 * (lam : ℂ)) / 2) * φ z ^ 2‖
        ≤ ‖deriv φ z‖ + ‖((1 - 2 * (lam : ℂ)) / 2) * φ z ^ 2‖ := norm_add_le _ _
      _ = ‖deriv φ z‖ + (2 * lam - 1) / 2 * ‖φ z‖ ^ 2 := by
          rw [norm_mul, hnorm_coeff, norm_pow]
      _ ≤ (1 - ‖φ z‖ ^ 2) / (1 - ‖z‖ ^ 2) + (2 * lam - 1) / 2 * ‖φ z‖ ^ 2 := by linarith
  have hnorm_lam : ‖(1 + 2 * (lam : ℂ))‖ = 1 + 2 * lam := by
    have : (1 + 2 * (lam : ℂ)) = ((1 + 2 * lam : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg h1lam.le]
  rw [hsch, norm_div, norm_mul, norm_pow, hnorm_lam,
    one_sub_norm_conj_sub_div_one_sub_mul_sq h1zφ]
  calc (1 - ‖z‖ ^ 2) ^ 2 *
          ((1 + 2 * lam) * ‖deriv φ z + ((1 - 2 * (lam : ℂ)) / 2) * φ z ^ 2‖ /
            ‖1 - z * φ z‖ ^ 2)
      ≤ (1 - ‖z‖ ^ 2) ^ 2 *
          ((1 + 2 * lam) *
            ((1 - ‖φ z‖ ^ 2) / (1 - ‖z‖ ^ 2) + (2 * lam - 1) / 2 * ‖φ z‖ ^ 2) /
            ‖1 - z * φ z‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htri h1lam.le) hden_pos.le
    _ = (1 + 2 * lam) * ((1 - ‖φ z‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - z * φ z‖ ^ 2) *
          (1 + (2 * lam - 1) / 2 * (‖φ z‖ ^ 2 * (1 - ‖z‖ ^ 2) / (1 - ‖φ z‖ ^ 2))) := by
        field_simp [h1z2.ne', h1φ2.ne', hden_pos.ne']

end SchwarzianRepresentation

/-! ### Section 3: Sharp Schwarzian norm estimate under $f''(0) = 0$, extremal function, and
counterexamples -/

section SharpSchwarzianUnderZeroSecondDeriv

private lemma one_sub_mem_slitPlane_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hre : z.re ≤ ‖z‖ := Complex.re_le_norm z
  rw [sub_re, one_re]
  linarith

private lemma one_sub_sq_ne_zero_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - z ^ 2 ≠ 0 := by
  intro h0
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hz2 : z ^ 2 = 1 := (sub_eq_zero.mp h0).symm
  have hnorm : ‖z ^ 2‖ = 1 := by rw [hz2, norm_one]
  rw [norm_pow] at hnorm
  nlinarith [norm_nonneg z]

/-- Exact formula for the Schwarzian derivative of `ozakiExtremal lam` on `Metric.ball (0 : ℂ) 1`:
`TauCeti.schwarzian (ozakiExtremal lam) z =
(1 + 2 * (lam : ℂ)) * (1 + ((1 - 2 * (lam : ℂ)) / 2) * z ^ 2) / (1 - z ^ 2) ^ 2`. -/
theorem schwarzian_ozakiExtremal (lam : ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    TauCeti.schwarzian (ozakiExtremal lam) z =
      (1 + 2 * (lam : ℂ)) * (1 + ((1 - 2 * (lam : ℂ)) / 2) * z ^ 2) / (1 - z ^ 2) ^ 2 := by
  have hlu : Complex.IsLocallyUnivalent (ozakiExtremal lam) := by
    rw [Complex.isLocallyUnivalent_iff]
    refine ⟨fun w hw ↦ (hasDerivAt_ozakiExtremal lam hw).differentiableAt.differentiableWithinAt,
      fun w hw ↦ ?_⟩
    rw [deriv_ozakiExtremal lam hw]
    exact Complex.cpow_ne_zero_iff.mpr (Or.inl (one_sub_sq_ne_zero_of_mem_ball hw))
  rw [schwarzian_eq_deriv_preSchwarzian_sub_half_sq hlu hz]
  have hev : Complex.preSchwarzian (ozakiExtremal lam) =ᶠ[𝓝 z]
      fun w : ℂ ↦ (1 + 2 * (lam : ℂ)) * w / (1 - w ^ 2) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw using preSchwarzian_ozakiExtremal lam hw
  have h1z2 : 1 - z ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_mem_ball hz
  have hnum : HasDerivAt (fun w : ℂ ↦ (1 + 2 * (lam : ℂ)) * w) (1 + 2 * (lam : ℂ)) z := by
    simpa using (hasDerivAt_id' z).const_mul (1 + 2 * (lam : ℂ))
  have hden : HasDerivAt (fun w : ℂ ↦ 1 - w ^ 2) (-(2 * z ^ 1)) z :=
    (hasDerivAt_pow 2 z).const_sub 1
  have hquot : HasDerivAt (fun w : ℂ ↦ (1 + 2 * (lam : ℂ)) * w / (1 - w ^ 2))
      (((1 + 2 * (lam : ℂ)) * (1 - z ^ 2) - (1 + 2 * (lam : ℂ)) * z * -(2 * z ^ 1)) /
        (1 - z ^ 2) ^ 2) z :=
    hnum.div hden h1z2
  rw [hev.deriv_eq, hquot.deriv, preSchwarzian_ozakiExtremal lam hz]
  field_simp [h1z2]
  ring

/-- At `z = 0`, `TauCeti.schwarzian (ozakiExtremal lam) 0 = 1 + 2 * (lam : ℂ)`. -/
theorem schwarzian_ozakiExtremal_zero (lam : ℝ) :
    TauCeti.schwarzian (ozakiExtremal lam) 0 = 1 + 2 * (lam : ℂ) := by
  rw [schwarzian_ozakiExtremal lam (mem_ball_self one_pos)]
  simp

/-- Counterexample refuting the literal bound `(1 + 2 * lam) * (3 - 2 * lam) / 2` even under
`deriv (deriv f) 0 = 0`: for every `1 / 2 < lam ≤ 1`, `ozakiExtremal lam` belongs to
`IsOzakiCloseToConvex lam` and satisfies `deriv (deriv (ozakiExtremal lam)) 0 = 0`, yet at `z = 0`
`(1 - ‖0‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian (ozakiExtremal lam) 0‖ = 1 + 2 * lam >
(1 + 2 * lam) * (3 - 2 * lam) / 2`. -/
theorem ozakiExtremal_zero_violates_literal_schwarzian_bound {lam : ℝ} (hgt : (1 / 2 : ℝ) < lam) :
    (1 + 2 * lam) * (3 - 2 * lam) / 2 <
      (1 - ‖(0 : ℂ)‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian (ozakiExtremal lam) 0‖ := by
  have h1lam : 0 < 1 + 2 * lam := by linarith
  rw [schwarzian_ozakiExtremal_zero,
    show (1 + 2 * (lam : ℂ)) = ((1 + 2 * lam : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg h1lam.le]
  norm_num
  nlinarith

/-- For every `1 / 2 < lam`, `ozakiExtremal lam` is not Schwarzian-bounded by
`(1 + 2 * lam) * (3 - 2 * lam) / 2`. -/
theorem not_isSchwarzianBoundedBy_literal_ozakiExtremal {lam : ℝ} (hgt : (1 / 2 : ℝ) < lam) :
    ¬ IsSchwarzianBoundedBy (ozakiExtremal lam) ((1 + 2 * lam) * (3 - 2 * lam) / 2) :=
  not_isSchwarzianBoundedBy_of_gt (mem_ball_self one_pos)
    (ozakiExtremal_zero_violates_literal_schwarzian_bound hgt)

/-- **Sharp pointwise hyperbolic Schwarzian bound under `f''(0) = 0`**:
for every `f` with `IsOzakiCloseToConvex lam f` and `deriv (deriv f) 0 = 0`, and every
`z ∈ Metric.ball (0 : ℂ) 1`, `(1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖ ≤ 1 + 2 * lam`. -/
theorem IsOzakiCloseToConvex.one_sub_norm_sq_sq_mul_norm_schwarzian_le_of_deriv_deriv_zero
    {lam : ℝ} {f : ℂ → ℂ} (hf : IsOzakiCloseToConvex lam f) (hd2 : deriv (deriv f) 0 = 0)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖ ≤ 1 + 2 * lam := by
  set φ : ℂ → ℂ := ozakiReducedFunction lam f
  have hφ : Complex.IsSchwarzMap φ :=
    hf.isOzakiClass.isSchwarzMap_ozakiReducedFunction_of_deriv_deriv_zero hd2
  have h1lam : 0 < 1 + 2 * lam := hf.isOzakiClass.one_add_two_mul_lam_pos
  have hlam_norm : ‖(1 + 2 * (lam : ℂ))‖ = 1 + 2 * lam := by
    have : (1 + 2 * (lam : ℂ)) = ((1 + 2 * lam : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg h1lam.le]
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [hf.isOzakiClass.schwarzian_eq_ozakiReducedFunction hz]
    change (1 - ‖(0 : ℂ)‖ ^ 2) ^ 2 *
      ‖(1 + 2 * (lam : ℂ)) * (deriv φ 0 + ((1 - 2 * (lam : ℂ)) / 2) * φ 0 ^ 2) /
        (1 - 0 * φ 0) ^ 2‖ ≤ 1 + 2 * lam
    rw [hφ.map_zero]
    simp only [norm_zero, sq, mul_zero, sub_zero, one_mul, add_zero, div_one, norm_mul, hlam_norm]
    have hd0 : ‖deriv φ 0‖ ≤ 1 := by
      rw [← dslope_same]
      exact hφ.norm_dslope_le_one (mem_ball_self one_pos)
    exact mul_le_of_le_one_right h1lam.le hd0
  · set r : ℝ := ‖z‖
    set w : ℂ := φ z
    set ρ : ℝ := ‖w‖
    set α : ℝ := (2 * lam - 1) / 2
    set s : ℝ := ‖1 - z * w‖
    set s₀ : ℝ := 1 - r * ρ
    have hr_pos : 0 < r := norm_pos_iff.mpr hz0
    have hr_lt : r < 1 := mem_ball_zero_iff.mp hz
    have hρ_nn : 0 ≤ ρ := norm_nonneg w
    have hρ_le_r : ρ ≤ r := hφ.norm_le_norm hz
    have hα_nn : 0 ≤ α := by dsimp [α]; linarith [hf.half_le_lam]
    have hα_le : α ≤ 1 / 2 := by dsimp [α]; linarith [hf.lam_le_one]
    have h1mα_nn : 0 ≤ 1 - α := by linarith
    have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
    have hs₀_ge : 1 - r ^ 2 ≤ s₀ := by dsimp [s₀]; nlinarith
    have hs₀_pos : 0 < s₀ := h1r2_pos.trans_le hs₀_ge
    have hs₀_le_s : s₀ ≤ s := by
      have htri : ‖(1 : ℂ)‖ - ‖z * w‖ ≤ ‖1 - z * w‖ := norm_sub_norm_le 1 (z * w)
      simpa [s₀, s, r, ρ, norm_mul] using htri
    have hs_pos : 0 < s := hs₀_pos.trans_le hs₀_le_s
    have hdieud : ‖z * deriv φ z - w‖ ≤ (r ^ 2 - ρ ^ 2) / (1 - r ^ 2) :=
      hφ.norm_mul_deriv_sub_le hz
    have hdecomp :
        z * (deriv φ z + ((1 - 2 * (lam : ℂ)) / 2) * w ^ 2) =
          (z * deriv φ z - w) + w * (((1 - α : ℝ) : ℂ) + (α : ℂ) * (1 - z * w)) := by
      have hcoeff : ((1 - 2 * (lam : ℂ)) / 2) = -(α : ℂ) := by
        dsimp [α]; push_cast; ring
      rw [hcoeff]
      push_cast
      ring
    have h1mzw_bound : ‖((1 - α : ℝ) : ℂ) + (α : ℂ) * (1 - z * w)‖ ≤ (1 - α) + α * s := by
      calc ‖((1 - α : ℝ) : ℂ) + (α : ℂ) * (1 - z * w)‖
          ≤ ‖((1 - α : ℝ) : ℂ)‖ + ‖(α : ℂ) * (1 - z * w)‖ := norm_add_le _ _
        _ = (1 - α) + α * s := by
            rw [Complex.norm_real, Real.norm_of_nonneg h1mα_nn, norm_mul,
              Complex.norm_real, Real.norm_of_nonneg hα_nn]
    have hnum_norm :
        r * ‖deriv φ z + ((1 - 2 * (lam : ℂ)) / 2) * w ^ 2‖ ≤
          (r ^ 2 - ρ ^ 2) / (1 - r ^ 2) + ρ * ((1 - α) + α * s) := by
      calc r * ‖deriv φ z + ((1 - 2 * (lam : ℂ)) / 2) * w ^ 2‖
          = ‖z * (deriv φ z + ((1 - 2 * (lam : ℂ)) / 2) * w ^ 2)‖ := (norm_mul z _).symm
        _ = ‖(z * deriv φ z - w) + w * (((1 - α : ℝ) : ℂ) + (α : ℂ) * (1 - z * w))‖ := by
            rw [hdecomp]
        _ ≤ ‖z * deriv φ z - w‖ + ‖w * (((1 - α : ℝ) : ℂ) + (α : ℂ) * (1 - z * w))‖ :=
            norm_add_le _ _
        _ = ‖z * deriv φ z - w‖ + ρ * ‖((1 - α : ℝ) : ℂ) + (α : ℂ) * (1 - z * w)‖ := by
            rw [norm_mul]
        _ ≤ (r ^ 2 - ρ ^ 2) / (1 - r ^ 2) + ρ * ((1 - α) + α * s) :=
            add_le_add hdieud (mul_le_mul_of_nonneg_left h1mzw_bound hρ_nn)
    have hscaled :
        (1 - r ^ 2) ^ 2 * (r * ‖deriv φ z + ((1 - 2 * (lam : ℂ)) / 2) * w ^ 2‖) ≤
          (1 - r ^ 2) * (r ^ 2 - ρ ^ 2) + ρ * (1 - r ^ 2) ^ 2 * ((1 - α) + α * s) := by
      have hm := mul_le_mul_of_nonneg_left hnum_norm (sq_nonneg (1 - r ^ 2))
      have hrhs : (1 - r ^ 2) ^ 2 * ((r ^ 2 - ρ ^ 2) / (1 - r ^ 2) + ρ * ((1 - α) + α * s)) =
          (1 - r ^ 2) * (r ^ 2 - ρ ^ 2) + ρ * (1 - r ^ 2) ^ 2 * ((1 - α) + α * s) := by
        field_simp [h1r2_pos.ne']
      exact hm.trans_eq hrhs
    have hs_mono :
        r * s₀ ^ 2 - α * ρ * (1 - r ^ 2) ^ 2 * s₀ ≤
          r * s ^ 2 - α * ρ * (1 - r ^ 2) ^ 2 * s := by
      have hdiff :
          (r * s ^ 2 - α * ρ * (1 - r ^ 2) ^ 2 * s) -
              (r * s₀ ^ 2 - α * ρ * (1 - r ^ 2) ^ 2 * s₀) =
            (s - s₀) * (r * (s + s₀) - α * ρ * (1 - r ^ 2) ^ 2) := by ring
      have h1r2_sq_le : (1 - r ^ 2) ^ 2 ≤ s₀ := by
        have hsq1 : (1 - r ^ 2) ^ 2 ≤ 1 - r ^ 2 := by nlinarith [sq_nonneg r]
        linarith
      have hslope_nn : 0 ≤ r * (s + s₀) - α * ρ * (1 - r ^ 2) ^ 2 := by
        have h1 : α * ρ ≤ 1 * r := mul_le_mul (by linarith) hρ_le_r hρ_nn zero_le_one
        have h2 : (α * ρ) * (1 - r ^ 2) ^ 2 ≤ r * s₀ :=
          mul_le_mul (by linarith) h1r2_sq_le (sq_nonneg _) hr_pos.le
        nlinarith [mul_nonneg hr_pos.le hs_pos.le]
      nlinarith [mul_nonneg (sub_nonneg.mpr hs₀_le_s) hslope_nn]
    have hs₀_nonneg :
        (1 - r ^ 2) * (r ^ 2 - ρ ^ 2) + ρ * (1 - r ^ 2) ^ 2 * ((1 - α) + α * s₀) ≤
          r * s₀ ^ 2 := by
      have hpoly :
          r * (r * s₀ ^ 2 - (1 - r ^ 2) * (r ^ 2 - ρ ^ 2) -
              ρ * (1 - r ^ 2) ^ 2 * ((1 - α) + α * s₀)) =
            (r - ρ) ^ 2 * ((1 - r) + r ^ 3) +
              (r - ρ) * ρ * (1 - r) ^ 3 * (1 + r) +
              α * r ^ 2 * ρ ^ 2 * (1 - r ^ 2) ^ 2 := by
        dsimp [s₀]
        ring
      have hr_diff : 0 ≤ r - ρ := sub_nonneg.mpr hρ_le_r
      have h1mr : 0 < 1 - r := sub_pos.mpr hr_lt
      have hrhs_nn :
          0 ≤ (r - ρ) ^ 2 * ((1 - r) + r ^ 3) +
            (r - ρ) * ρ * (1 - r) ^ 3 * (1 + r) +
            α * r ^ 2 * ρ ^ 2 * (1 - r ^ 2) ^ 2 := by positivity
      rw [← hpoly] at hrhs_nn
      have hinner_nn :
          0 ≤ r * s₀ ^ 2 - (1 - r ^ 2) * (r ^ 2 - ρ ^ 2) -
            ρ * (1 - r ^ 2) ^ 2 * ((1 - α) + α * s₀) :=
        nonneg_of_mul_nonneg_right hrhs_nn hr_pos
      linarith
    have hmain_ineq :
        (1 - r ^ 2) ^ 2 * (r * ‖deriv φ z + ((1 - 2 * (lam : ℂ)) / 2) * w ^ 2‖) ≤
          r * s ^ 2 := by
      linarith [hscaled, hs_mono, hs₀_nonneg]
    have hdiv_le_one :
        (1 - r ^ 2) ^ 2 * ‖deriv φ z + ((1 - 2 * (lam : ℂ)) / 2) * w ^ 2‖ / s ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos hs_pos)]
      refine le_of_mul_le_mul_left ?_ hr_pos
      linarith
    rw [hf.isOzakiClass.schwarzian_eq_ozakiReducedFunction hz, norm_div, norm_mul, norm_pow,
      hlam_norm]
    change (1 - r ^ 2) ^ 2 *
      ((1 + 2 * lam) * ‖deriv φ z + ((1 - 2 * (lam : ℂ)) / 2) * w ^ 2‖ / s ^ 2) ≤ 1 + 2 * lam
    calc (1 - r ^ 2) ^ 2 *
            ((1 + 2 * lam) * ‖deriv φ z + ((1 - 2 * (lam : ℂ)) / 2) * w ^ 2‖ / s ^ 2)
        = (1 + 2 * lam) *
            ((1 - r ^ 2) ^ 2 * ‖deriv φ z + ((1 - 2 * (lam : ℂ)) / 2) * w ^ 2‖ / s ^ 2) := by ring
      _ ≤ (1 + 2 * lam) * 1 := mul_le_mul_of_nonneg_left hdiv_le_one h1lam.le
      _ = 1 + 2 * lam := mul_one _

/-- **Sharp Schwarzian boundedness theorem under `f''(0) = 0`**:
if `IsOzakiCloseToConvex lam f` and `deriv (deriv f) 0 = 0`, then
`IsSchwarzianBoundedBy f (1 + 2 * lam)`. -/
theorem IsOzakiCloseToConvex.isSchwarzianBoundedBy_of_deriv_deriv_zero {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsOzakiCloseToConvex lam f) (hd2 : deriv (deriv f) 0 = 0) :
    IsSchwarzianBoundedBy f (1 + 2 * lam) :=
  fun _ hz ↦ hf.one_sub_norm_sq_sq_mul_norm_schwarzian_le_of_deriv_deriv_zero hd2 hz

/-- **Sharp Schwarzian norm estimate under `f''(0) = 0`**:
if `IsOzakiCloseToConvex lam f` and `deriv (deriv f) 0 = 0`, then
`schwarzianNorm f ≤ 1 + 2 * lam`. -/
theorem IsOzakiCloseToConvex.schwarzianNorm_le_of_deriv_deriv_zero {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsOzakiCloseToConvex lam f) (hd2 : deriv (deriv f) 0 = 0) :
    schwarzianNorm f ≤ 1 + 2 * lam :=
  (hf.isSchwarzianBoundedBy_of_deriv_deriv_zero hd2).schwarzianNorm_le

/-- **Sharpness on `ozakiExtremal lam`**: for `1 / 2 ≤ lam ≤ 1`,
`schwarzianNorm (ozakiExtremal lam) = 1 + 2 * lam`. -/
theorem schwarzianNorm_ozakiExtremal {lam : ℝ} (hlo : (1 / 2 : ℝ) ≤ lam) (hhi : lam ≤ 1) :
    schwarzianNorm (ozakiExtremal lam) = 1 + 2 * lam := by
  have hf := isOzakiCloseToConvex_ozakiExtremal hlo hhi
  have hbd := hf.isSchwarzianBoundedBy_of_deriv_deriv_zero (deriv_deriv_ozakiExtremal_zero lam)
  refine le_antisymm hbd.schwarzianNorm_le ?_
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hle : (1 - ‖(0 : ℂ)‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian (ozakiExtremal lam) 0‖ ≤
      schwarzianNorm (ozakiExtremal lam) := by
    rw [schwarzianNorm_def]
    exact le_csSup hbd.hasFiniteSchwarzianNorm ⟨0, h0, rfl⟩
  have h1lam : 0 < 1 + 2 * lam := by linarith
  rw [schwarzian_ozakiExtremal_zero,
    show (1 + 2 * (lam : ℂ)) = ((1 + 2 * lam : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg h1lam.le] at hle
  norm_num at hle
  exact hle

/-- For every `1 / 2 < lam ≤ 1`, the Schwarzian norm of `ozakiExtremal lam` strictly exceeds the
literal expression `(1 + 2 * lam) * (3 - 2 * lam) / 2`. -/
theorem lt_schwarzianNorm_ozakiExtremal_of_half_lt {lam : ℝ} (hgt : (1 / 2 : ℝ) < lam)
    (hhi : lam ≤ 1) :
    (1 + 2 * lam) * (3 - 2 * lam) / 2 < schwarzianNorm (ozakiExtremal lam) := by
  rw [schwarzianNorm_ozakiExtremal hgt.le hhi]
  nlinarith

/-- The boundary Ozaki close-to-convex map
`g_lam(z) = ((1 - z) ^ (-(2 * lam : ℂ)) - 1) / (2 * (lam : ℂ))` realizing the constant reduced
function `φ(z) = 1` on `Metric.ball (0 : ℂ) 1`. -/
@[expose] noncomputable def ozakiBoundaryMap (lam : ℝ) (z : ℂ) : ℂ :=
  ((1 - z) ^ (-(2 * (lam : ℂ))) - 1) / (2 * (lam : ℂ))

/-- Definitional formula for `ozakiBoundaryMap`. -/
theorem ozakiBoundaryMap_def (lam : ℝ) :
    ozakiBoundaryMap lam = fun z ↦ ((1 - z) ^ (-(2 * (lam : ℂ))) - 1) / (2 * (lam : ℂ)) :=
  rfl

/-- Pointwise evaluation formula for `ozakiBoundaryMap`. -/
@[simp, grind =]
theorem ozakiBoundaryMap_apply (lam : ℝ) (z : ℂ) :
    ozakiBoundaryMap lam z = ((1 - z) ^ (-(2 * (lam : ℂ))) - 1) / (2 * (lam : ℂ)) :=
  rfl

/-- At `z = 0`, `ozakiBoundaryMap lam 0 = 0`. -/
theorem ozakiBoundaryMap_zero (lam : ℝ) : ozakiBoundaryMap lam 0 = 0 := by
  simp [ozakiBoundaryMap_apply]

/-- Derivative of `ozakiBoundaryMap lam` on `Metric.ball (0 : ℂ) 1` when `lam ≠ 0`:
`HasDerivAt (ozakiBoundaryMap lam) ((1 - z) ^ (-((1 + 2 * lam : ℝ) : ℂ))) z`. -/
theorem hasDerivAt_ozakiBoundaryMap {lam : ℝ} (hlam : lam ≠ 0) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (ozakiBoundaryMap lam) ((1 - z) ^ (-((1 + 2 * lam : ℝ) : ℂ))) z := by
  have h1mz_slit : 1 - z ∈ Complex.slitPlane := one_sub_mem_slitPlane_of_mem_ball hz
  have hd_sub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
    simpa using (hasDerivAt_id' z).const_sub 1
  have hcp := (hd_sub.cpow_const h1mz_slit (c := -(2 * (lam : ℂ)))).sub_const 1
  have hlamc : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  have h2lam_ne : (2 * (lam : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hlamc
  refine (hcp.div_const (2 * (lam : ℂ))).congr_deriv ?_
  have hexp : -(2 * (lam : ℂ)) - 1 = -((1 + 2 * lam : ℝ) : ℂ) := by push_cast; ring
  rw [hexp, div_eq_iff h2lam_ne]
  ring

/-- Pointwise first derivative of `ozakiBoundaryMap lam` on `Metric.ball (0 : ℂ) 1` when
`lam ≠ 0`. -/
theorem deriv_ozakiBoundaryMap {lam : ℝ} (hlam : lam ≠ 0) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (ozakiBoundaryMap lam) z = (1 - z) ^ (-((1 + 2 * lam : ℝ) : ℂ)) :=
  (hasDerivAt_ozakiBoundaryMap hlam hz).deriv

/-- Pre-Schwarzian derivative of `ozakiBoundaryMap lam` on `Metric.ball (0 : ℂ) 1` when `lam ≠ 0`:
`Complex.preSchwarzian (ozakiBoundaryMap lam) z = (1 + 2 * (lam : ℂ)) / (1 - z)`. -/
theorem preSchwarzian_ozakiBoundaryMap {lam : ℝ} (hlam : lam ≠ 0) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Complex.preSchwarzian (ozakiBoundaryMap lam) z = (1 + 2 * (lam : ℂ)) / (1 - z) := by
  have hev : deriv (ozakiBoundaryMap lam) =ᶠ[𝓝 z]
      fun w : ℂ ↦ (1 - w) ^ (-((1 + 2 * lam : ℝ) : ℂ)) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw using deriv_ozakiBoundaryMap hlam hw
  have hslit : 1 - z ∈ Complex.slitPlane := one_sub_mem_slitPlane_of_mem_ball hz
  have h1mz : 1 - z ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hd_sub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
    simpa using (hasDerivAt_id' z).const_sub 1
  have hcp := hd_sub.cpow_const hslit (c := -((1 + 2 * lam : ℝ) : ℂ))
  have hne : (1 - z) ^ (-((1 + 2 * lam : ℝ) : ℂ)) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl h1mz)
  rw [Complex.preSchwarzian_apply, hev.deriv_eq, hcp.deriv, deriv_ozakiBoundaryMap hlam hz,
    Complex.cpow_sub _ _ h1mz, Complex.cpow_one]
  push_cast
  field_simp [hne, h1mz]

/-- Second derivative of `ozakiBoundaryMap lam` at `0` when `lam ≠ 0`:
`deriv (deriv (ozakiBoundaryMap lam)) 0 = 1 + 2 * (lam : ℂ)`. -/
theorem deriv_deriv_ozakiBoundaryMap_zero {lam : ℝ} (hlam : lam ≠ 0) :
    deriv (deriv (ozakiBoundaryMap lam)) 0 = 1 + 2 * (lam : ℂ) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hp := preSchwarzian_ozakiBoundaryMap hlam h0
  rw [Complex.preSchwarzian_apply, deriv_ozakiBoundaryMap hlam h0] at hp
  simpa using hp

/-- For `1 / 2 ≤ lam ≤ 1`, `ozakiBoundaryMap lam` belongs to `IsOzakiCloseToConvex lam`. -/
theorem isOzakiCloseToConvex_ozakiBoundaryMap {lam : ℝ} (hlo : (1 / 2 : ℝ) ≤ lam) (hhi : lam ≤ 1) :
    IsOzakiCloseToConvex lam (ozakiBoundaryMap lam) := by
  have hlam : lam ≠ 0 := by linarith
  refine ⟨hlo, hhi, by linarith, hhi, ?_, ?_, fun z hz ↦ ?_⟩
  · rw [Complex.isNormalizedAnalytic_iff]
    refine ⟨fun z hz ↦
        (hasDerivAt_ozakiBoundaryMap hlam hz).differentiableAt.differentiableWithinAt,
      ozakiBoundaryMap_zero lam, ?_⟩
    rw [deriv_ozakiBoundaryMap hlam (mem_ball_self one_pos)]
    simp
  · rw [Complex.isLocallyUnivalent_iff]
    refine ⟨fun z hz ↦
        (hasDerivAt_ozakiBoundaryMap hlam hz).differentiableAt.differentiableWithinAt,
      fun z hz ↦ ?_⟩
    rw [deriv_ozakiBoundaryMap hlam hz]
    exact Complex.cpow_ne_zero_iff.mpr
      (Or.inl (Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_mem_ball hz)))
  · rw [preSchwarzian_ozakiBoundaryMap hlam hz]
    have h1mz : 1 - z ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_mem_ball hz)
    have hid : 1 + z * ((1 + 2 * (lam : ℂ)) / (1 - z)) = ozakiDominant lam z := by
      rw [ozakiDominant_apply]
      field_simp [h1mz]
      ring
    rw [hid, ozakiDominant_re_eq hz]
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hpos : 0 < (1 / 2 + lam) * (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2 :=
      div_pos (mul_pos (by linarith) (by nlinarith [norm_nonneg z]))
        (sq_pos_of_pos (norm_pos_iff.mpr h1mz))
    linarith

/-- Reduced function of `ozakiBoundaryMap lam`: for `-1 / 2 < lam` and `lam ≠ 0`,
`ozakiReducedFunction lam (ozakiBoundaryMap lam) z = 1` throughout `Metric.ball (0 : ℂ) 1`. -/
theorem ozakiReducedFunction_ozakiBoundaryMap {lam : ℝ} (hlo : (-1 / 2 : ℝ) < lam) (hlam : lam ≠ 0)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ozakiReducedFunction lam (ozakiBoundaryMap lam) z = 1 := by
  have h1mz : 1 - z ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_mem_ball hz)
  have h1lam : (1 + 2 * (lam : ℂ)) ≠ 0 := by
    intro h0
    have hre : (1 + 2 * (lam : ℂ)).re = 1 + 2 * lam := by norm_cast
    rw [h0, zero_re] at hre
    linarith
  rw [ozakiReducedFunction_apply, preSchwarzian_ozakiBoundaryMap hlam hz]
  field_simp [h1mz, h1lam]
  ring

/-- Schwarzian derivative of `ozakiBoundaryMap lam` on `Metric.ball (0 : ℂ) 1` when `lam ≠ 0`:
`TauCeti.schwarzian (ozakiBoundaryMap lam) z =
((1 + 2 * (lam : ℂ)) * (1 - 2 * (lam : ℂ)) / 2) / (1 - z) ^ 2`. -/
theorem schwarzian_ozakiBoundaryMap {lam : ℝ} (hlam : lam ≠ 0) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    TauCeti.schwarzian (ozakiBoundaryMap lam) z =
      ((1 + 2 * (lam : ℂ)) * (1 - 2 * (lam : ℂ)) / 2) / (1 - z) ^ 2 := by
  have hlu : Complex.IsLocallyUnivalent (ozakiBoundaryMap lam) := by
    rw [Complex.isLocallyUnivalent_iff]
    refine ⟨fun w hw ↦
        (hasDerivAt_ozakiBoundaryMap hlam hw).differentiableAt.differentiableWithinAt,
      fun w hw ↦ ?_⟩
    rw [deriv_ozakiBoundaryMap hlam hw]
    exact Complex.cpow_ne_zero_iff.mpr
      (Or.inl (Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_mem_ball hw)))
  rw [schwarzian_eq_deriv_preSchwarzian_sub_half_sq hlu hz]
  have hev : Complex.preSchwarzian (ozakiBoundaryMap lam) =ᶠ[𝓝 z]
      fun w : ℂ ↦ (1 + 2 * (lam : ℂ)) / (1 - w) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw using preSchwarzian_ozakiBoundaryMap hlam hw
  have h1mz : 1 - z ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_mem_ball hz)
  have hd_den : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
    simpa using (hasDerivAt_id' z).const_sub 1
  have hquot : HasDerivAt (fun w : ℂ ↦ (1 + 2 * (lam : ℂ)) / (1 - w))
      ((0 * (1 - z) - (1 + 2 * (lam : ℂ)) * -1) / (1 - z) ^ 2) z :=
    (hasDerivAt_const z (1 + 2 * (lam : ℂ))).div hd_den h1mz
  rw [hev.deriv_eq, hquot.deriv, preSchwarzian_ozakiBoundaryMap hlam hz]
  field_simp [h1mz]
  ring

/-- Hyperbolic Schwarzian norm of `ozakiBoundaryMap lam` for `1 / 2 ≤ lam ≤ 1`:
`schwarzianNorm (ozakiBoundaryMap lam) = 2 * (1 + 2 * lam) * (2 * lam - 1)`. -/
theorem schwarzianNorm_ozakiBoundaryMap {lam : ℝ} (hlo : (1 / 2 : ℝ) ≤ lam) :
    schwarzianNorm (ozakiBoundaryMap lam) = 2 * (1 + 2 * lam) * (2 * lam - 1) := by
  have hlam : lam ≠ 0 := by linarith
  have h1lam : 0 < 1 + 2 * lam := by linarith
  have h2lam1 : 0 ≤ 2 * lam - 1 := by linarith
  have hcoeff_norm :
      ‖(1 + 2 * (lam : ℂ)) * (1 - 2 * (lam : ℂ)) / 2‖ =
        (1 + 2 * lam) * (2 * lam - 1) / 2 := by
    have : (1 + 2 * (lam : ℂ)) * (1 - 2 * (lam : ℂ)) / 2 =
        -(((1 + 2 * lam) * (2 * lam - 1) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hbd : IsSchwarzianBoundedBy (ozakiBoundaryMap lam) (2 * (1 + 2 * lam) * (2 * lam - 1)) := by
    intro z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1mz_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hz1
    have hrev : 1 - ‖z‖ ≤ ‖1 - z‖ := by simpa using norm_sub_norm_le (1 : ℂ) z
    rw [schwarzian_ozakiBoundaryMap hlam hz, norm_div, norm_pow, hcoeff_norm]
    calc (1 - ‖z‖ ^ 2) ^ 2 * (((1 + 2 * lam) * (2 * lam - 1) / 2) / ‖1 - z‖ ^ 2)
        ≤ (1 - ‖z‖ ^ 2) ^ 2 * (((1 + 2 * lam) * (2 * lam - 1) / 2) / (1 - ‖z‖) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos h1mz_pos)
            (pow_le_pow_left₀ h1mz_pos.le hrev 2)
      _ = (1 + 2 * lam) * (2 * lam - 1) / 2 * (1 + ‖z‖) ^ 2 := by
          have hid : (1 - ‖z‖ ^ 2) ^ 2 = (1 - ‖z‖) ^ 2 * (1 + ‖z‖) ^ 2 := by ring
          rw [hid]
          field_simp [h1mz_pos.ne']
      _ ≤ (1 + 2 * lam) * (2 * lam - 1) / 2 * 4 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith [norm_nonneg z]
      _ = 2 * (1 + 2 * lam) * (2 * lam - 1) := by ring
  refine le_antisymm hbd.schwarzianNorm_le ?_
  rcases eq_or_lt_of_le h2lam1 with h0 | hpos
  · rw [← h0, mul_zero]
    exact schwarzianNorm_nonneg _
  · set K : ℝ := (1 + 2 * lam) * (2 * lam - 1) / 2
    have hK_pos : 0 < K := by dsimp [K]; positivity
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set δ : ℝ := min (ε / (4 * K)) 1
    have hδ_pos : 0 < δ := lt_min (div_pos hε (by positivity)) one_pos
    have hδ_le1 : δ ≤ 1 := min_le_right _ _
    have hδ_leε : δ ≤ ε / (4 * K) := min_le_left _ _
    set r : ℝ := 1 - δ
    have hr_nn : 0 ≤ r := by linarith
    have hr_lt1 : r < 1 := by linarith
    have hz : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr_nn]
      exact hr_lt1
    have hmem :
        (1 - ‖(r : ℂ)‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian (ozakiBoundaryMap lam) (r : ℂ)‖ ≤
          schwarzianNorm (ozakiBoundaryMap lam) := by
      rw [schwarzianNorm_def]
      exact le_csSup hbd.hasFiniteSchwarzianNorm ⟨(r : ℂ), hz, rfl⟩
    have heval :
        (1 - ‖(r : ℂ)‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian (ozakiBoundaryMap lam) (r : ℂ)‖ =
          K * (1 + r) ^ 2 := by
      rw [schwarzian_ozakiBoundaryMap hlam hz, norm_div, norm_pow, hcoeff_norm]
      have hnormr : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr_nn]
      have h1mr : 0 < 1 - r := sub_pos.mpr hr_lt1
      have hden : ‖1 - (r : ℂ)‖ = 1 - r := by
        have : (1 : ℂ) - (r : ℂ) = ((1 - r : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_of_nonneg h1mr.le]
      rw [hnormr, hden]
      have hid : (1 - r ^ 2) ^ 2 = (1 - r) ^ 2 * (1 + r) ^ 2 := by ring
      rw [hid]
      dsimp [K]
      field_simp [h1mr.ne']
    rw [heval] at hmem
    have h4Kδ : 4 * K * δ ≤ ε := by
      have := mul_le_mul_of_nonneg_left hδ_leε (by positivity : 0 ≤ 4 * K)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    have hgoal : 2 * (1 + 2 * lam) * (2 * lam - 1) ≤ K * (1 + r) ^ 2 + ε := by
      have hK4 : 2 * (1 + 2 * lam) * (2 * lam - 1) = 4 * K := by dsimp [K]; ring
      rw [hK4]
      have hexp : 4 * K - K * (1 + r) ^ 2 = K * δ * (4 - δ) := by dsimp [r]; ring
      have hKδ_pos : 0 < K * δ := mul_pos hK_pos hδ_pos
      have hle4 : K * δ * (4 - δ) ≤ 4 * K * δ := by nlinarith
      linarith
    exact hgoal.trans (by linarith)

/-- Explicit interior counterexample showing `deriv (deriv f) 0 = 0` cannot be omitted from
`schwarzianNorm f ≤ 1 + 2 * lam`: at `lam = 1` and `z = 1 / 2`, `ozakiBoundaryMap 1` belongs to
`IsOzakiCloseToConvex 1`, yet `(1 - ‖(1 / 2 : ℂ)‖ ^ 2) ^ 2 *
‖TauCeti.schwarzian (ozakiBoundaryMap 1) (1 / 2)‖ = 27 / 8 > 3 = 1 + 2 * 1`. -/
theorem ozakiBoundaryMap_one_violates_zero_secondDeriv_schwarzian_bound :
    1 + 2 * (1 : ℝ) <
      (1 - ‖(1 / 2 : ℂ)‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian (ozakiBoundaryMap 1) (1 / 2 : ℂ)‖ := by
  have hz : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num
  rw [schwarzian_ozakiBoundaryMap one_ne_zero hz]
  norm_num

/-- Whenever `3 / 4 < lam ≤ 1`, `ozakiBoundaryMap lam` belongs to `IsOzakiCloseToConvex lam` and
satisfies `1 + 2 * lam < schwarzianNorm (ozakiBoundaryMap lam)`. -/
theorem lt_schwarzianNorm_ozakiBoundaryMap {lam : ℝ} (hgt : (3 / 4 : ℝ) < lam) :
    1 + 2 * lam < schwarzianNorm (ozakiBoundaryMap lam) := by
  rw [schwarzianNorm_ozakiBoundaryMap (by linarith)]
  nlinarith

end SharpSchwarzianUnderZeroSecondDeriv

/-! ### Section 4: Unrestricted Nehari–Robertson Schwarzian bound for the convex class
($\lambda = 1/2$) -/

section ConvexSchwarzianBound

/-- **Unrestricted pointwise Nehari–Robertson Schwarzian bound on $\mathcal{C}$**:
for every `f` with `Complex.IsConvexAnalytic f` (without assuming `deriv (deriv f) 0 = 0`) and
every `z ∈ Metric.ball (0 : ℂ) 1`, `(1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖ ≤ 2`. -/
theorem one_sub_norm_sq_sq_mul_norm_schwarzian_le_two_of_isConvexAnalytic {f : ℂ → ℂ}
    (hf : Complex.IsConvexAnalytic f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖ ≤ 2 := by
  have hf_oz : IsOzakiCloseToConvex (1 / 2) f :=
    isOzakiCloseToConvex_half_iff_isConvexAnalytic.mpr hf
  let φ : ℂ → ℂ := ozakiReducedFunction (1 / 2) f
  by_cases hmax : ∃ z₀ ∈ Metric.ball (0 : ℂ) 1, ‖φ z₀‖ = 1
  · obtain ⟨z₀, hz₀, hnorm1⟩ := hmax
    have hismax : IsMaxOn (norm ∘ φ) (Metric.ball 0 1) z₀ := fun w hw ↦ by
      change ‖φ w‖ ≤ ‖φ z₀‖
      rw [hnorm1]
      exact hf_oz.isOzakiClass.norm_ozakiReducedFunction_le_one hw
    have hconst : Set.EqOn φ (Function.const ℂ (φ z₀)) (Metric.ball 0 1) :=
      Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
        (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball
        hf_oz.isOzakiClass.differentiableOn_ozakiReducedFunction hz₀ hismax
    have hd_zero : deriv φ z = 0 := by
      rw [(hconst.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]
      exact deriv_const z (φ z₀)
    have hsch : TauCeti.schwarzian f z = 0 := by
      rw [hf_oz.isOzakiClass.schwarzian_eq_ozakiReducedFunction hz]
      change (1 + 2 * ((1 / 2 : ℝ) : ℂ)) *
        (deriv φ z + ((1 - 2 * ((1 / 2 : ℝ) : ℂ)) / 2) * φ z ^ 2) / (1 - z * φ z) ^ 2 = 0
      rw [hd_zero]
      norm_num
    rw [hsch, norm_zero, mul_zero]
    norm_num
  · push Not at hmax
    have hmaps : MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1) := fun w hw ↦
      mem_ball_zero_iff.mpr
        (lt_of_le_of_ne (hf_oz.isOzakiClass.norm_ozakiReducedFunction_le_one hw) (hmax w hw))
    have hdef := hf_oz.one_sub_norm_sq_sq_mul_norm_schwarzian_le_defect hmaps hz
    have hsimp :
        (1 + 2 * (1 / 2 : ℝ)) *
            (1 - ‖(starRingEnd ℂ z - φ z) / (1 - z * φ z)‖ ^ 2) *
            (1 + (2 * (1 / 2 : ℝ) - 1) / 2 *
              (‖φ z‖ ^ 2 * (1 - ‖z‖ ^ 2) / (1 - ‖φ z‖ ^ 2))) =
          2 * (1 - ‖(starRingEnd ℂ z - φ z) / (1 - z * φ z)‖ ^ 2) := by ring
    change (1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖ ≤ _ at hdef
    rw [hsimp] at hdef
    have hle : 2 * (1 - ‖(starRingEnd ℂ z - φ z) / (1 - z * φ z)‖ ^ 2) ≤ 2 := by
      nlinarith [sq_nonneg ‖(starRingEnd ℂ z - φ z) / (1 - z * φ z)‖]
    exact hdef.trans hle

/-- **Nehari–Robertson Schwarzian boundedness theorem**: every `f` in `Complex.IsConvexAnalytic`
satisfies `IsSchwarzianBoundedBy f 2` without any vanishing hypothesis on `f''(0)`. -/
theorem isSchwarzianBoundedBy_two_of_isConvexAnalytic {f : ℂ → ℂ}
    (hf : Complex.IsConvexAnalytic f) : IsSchwarzianBoundedBy f 2 :=
  fun _ hz ↦ one_sub_norm_sq_sq_mul_norm_schwarzian_le_two_of_isConvexAnalytic hf hz

/-- **Nehari–Robertson Schwarzian norm theorem**: every `f` in `Complex.IsConvexAnalytic` satisfies
`schwarzianNorm f ≤ 2` without any vanishing hypothesis on `f''(0)`. -/
theorem schwarzianNorm_le_two_of_isConvexAnalytic {f : ℂ → ℂ}
    (hf : Complex.IsConvexAnalytic f) : schwarzianNorm f ≤ 2 :=
  (isSchwarzianBoundedBy_two_of_isConvexAnalytic hf).schwarzianNorm_le

/-- `ozakiExtremal (1 / 2)` (`z ↦ (1 / 2) * log ((1 + z) / (1 - z))`) belongs to
`Complex.IsConvexAnalytic`. -/
theorem isConvexAnalytic_ozakiExtremal_half :
    Complex.IsConvexAnalytic (ozakiExtremal (1 / 2)) :=
  isOzakiCloseToConvex_half_iff_isConvexAnalytic.mp
    (isOzakiCloseToConvex_ozakiExtremal le_rfl (by norm_num))

/-- **Sharpness of the convex Schwarzian norm bound**:
`schwarzianNorm (ozakiExtremal (1 / 2)) = 2`. -/
theorem schwarzianNorm_ozakiExtremal_half :
    schwarzianNorm (ozakiExtremal (1 / 2)) = 2 := by
  have h := schwarzianNorm_ozakiExtremal (lam := 1 / 2) le_rfl (by norm_num)
  norm_num at h
  exact h

end ConvexSchwarzianBound

/-! ### Section 5: General Schwarzian norm estimates in terms of $|f''(0)|$ and errata
counterexamples -/

section GeneralSecondDerivRatioBounds

/-- Normalized initial second-derivative ratio
`γ = ‖deriv (deriv f) 0‖ / (1 + 2 * lam)` governing the value `‖φ(0)‖` of the reduced Ozaki
function at the origin. -/
@[expose] noncomputable def ozakiSecondDerivRatio (lam : ℝ) (f : ℂ → ℂ) : ℝ :=
  ‖deriv (deriv f) 0‖ / (1 + 2 * lam)

/-- Definitional formula for `ozakiSecondDerivRatio`. -/
theorem ozakiSecondDerivRatio_def (lam : ℝ) (f : ℂ → ℂ) :
    ozakiSecondDerivRatio lam f = ‖deriv (deriv f) 0‖ / (1 + 2 * lam) :=
  rfl

/-- Pointwise evaluation formula for `ozakiSecondDerivRatio`. -/
@[simp, grind =]
theorem ozakiSecondDerivRatio_apply (lam : ℝ) (f : ℂ → ℂ) :
    ozakiSecondDerivRatio lam f = ‖deriv (deriv f) 0‖ / (1 + 2 * lam) :=
  rfl

/-- For `IsOzakiClass lam f`, `‖ozakiReducedFunction lam f 0‖ = ozakiSecondDerivRatio lam f`. -/
theorem IsOzakiClass.norm_ozakiReducedFunction_zero_eq {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsOzakiClass lam f) :
    ‖ozakiReducedFunction lam f 0‖ = ozakiSecondDerivRatio lam f := by
  have h1lam : 0 < 1 + 2 * lam := hf.one_add_two_mul_lam_pos
  rw [ozakiReducedFunction_zero, Complex.preSchwarzian_apply, hf.isNormalizedAnalytic.deriv_zero,
    div_one, norm_div, ozakiSecondDerivRatio_apply,
    show (1 + 2 * (lam : ℂ)) = ((1 + 2 * lam : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg h1lam.le]

/-- For `IsOzakiClass lam f`, `0 ≤ ozakiSecondDerivRatio lam f`. -/
theorem IsOzakiClass.ozakiSecondDerivRatio_nonneg {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsOzakiClass lam f) : 0 ≤ ozakiSecondDerivRatio lam f := by
  rw [← hf.norm_ozakiReducedFunction_zero_eq]
  exact norm_nonneg _

/-- For `IsOzakiClass lam f`, `ozakiSecondDerivRatio lam f ≤ 1`. -/
theorem IsOzakiClass.ozakiSecondDerivRatio_le_one {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsOzakiClass lam f) : ozakiSecondDerivRatio lam f ≤ 1 := by
  rw [← hf.norm_ozakiReducedFunction_zero_eq]
  exact hf.norm_ozakiReducedFunction_le_one (mem_ball_self one_pos)

/-- For `IsOzakiClass lam f`, `ozakiSecondDerivRatio lam f = 0` if and only if
`deriv (deriv f) 0 = 0`. -/
theorem IsOzakiClass.ozakiSecondDerivRatio_eq_zero_iff {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsOzakiClass lam f) :
    ozakiSecondDerivRatio lam f = 0 ↔ deriv (deriv f) 0 = 0 := by
  rw [ozakiSecondDerivRatio_apply, div_eq_zero_iff, norm_eq_zero]
  exact or_iff_left hf.one_add_two_mul_lam_pos.ne'

/-- For `-1 / 2 < lam` and `lam ≠ 0`, `ozakiBoundaryMap lam` attains the boundary value
`ozakiSecondDerivRatio lam (ozakiBoundaryMap lam) = 1`. -/
theorem ozakiSecondDerivRatio_ozakiBoundaryMap {lam : ℝ} (hlo : (-1 / 2 : ℝ) < lam)
    (hlam : lam ≠ 0) :
    ozakiSecondDerivRatio lam (ozakiBoundaryMap lam) = 1 := by
  have h1lam : 0 < 1 + 2 * lam := by linarith
  rw [ozakiSecondDerivRatio_apply, deriv_deriv_ozakiBoundaryMap_zero hlam,
    show (1 + 2 * (lam : ℂ)) = ((1 + 2 * lam : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg h1lam.le, div_self h1lam.ne']

/-- Counterexample refuting the literal un-repaired sign in the general `|f''(0)|` bound at
`γ = 0`: for every `1 / 2 < lam ≤ 1`, `ozakiExtremal lam` satisfies `IsOzakiCloseToConvex lam` and
`γ = ozakiSecondDerivRatio lam (ozakiExtremal lam) = 0`, yet at `z = 0`
`(1 + 2 * lam) * (1 + (1 - 2 * lam) / 2 * ((1 + γ) / (1 - γ))) <
(1 - ‖0‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian (ozakiExtremal lam) 0‖`. -/
theorem ozakiExtremal_violates_literal_secondDerivRatio_bound {lam : ℝ}
    (hgt : (1 / 2 : ℝ) < lam) :
    (1 + 2 * lam) *
        (1 + (1 - 2 * lam) / 2 *
          ((1 + ozakiSecondDerivRatio lam (ozakiExtremal lam)) /
            (1 - ozakiSecondDerivRatio lam (ozakiExtremal lam)))) <
      (1 - ‖(0 : ℂ)‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian (ozakiExtremal lam) 0‖ := by
  have hγ : ozakiSecondDerivRatio lam (ozakiExtremal lam) = 0 := by
    rw [ozakiSecondDerivRatio_apply, deriv_deriv_ozakiExtremal_zero, norm_zero, zero_div]
  rw [hγ]
  have hid : (1 + 2 * lam) * (1 + (1 - 2 * lam) / 2 * ((1 + 0) / (1 - 0))) =
      (1 + 2 * lam) * (3 - 2 * lam) / 2 := by ring
  rw [hid]
  exact ozakiExtremal_zero_violates_literal_schwarzian_bound hgt

/-- Interior `γ < 1` counterexample where the literal un-repaired bound is strictly negative:
at `lam = 1`, the radially scaled Ozaki close-to-convex map
`f(z) = (5 / 4 : ℂ) * ozakiBoundaryMap 1 ((4 / 5 : ℂ) * z)` belongs to `IsOzakiCloseToConvex 1`
with `γ = ozakiSecondDerivRatio 1 f = 4 / 5 < 1`, whereas the literal right-hand side equals
`-21 / 2 < 0` and therefore fails at every point `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem exists_isOzakiCloseToConvex_literal_secondDerivRatio_rhs_neg :
    ∃ f : ℂ → ℂ, IsOzakiCloseToConvex 1 f ∧ ozakiSecondDerivRatio 1 f = 4 / 5 ∧
      (1 + 2 * (1 : ℝ)) *
          (1 + (1 - 2 * (1 : ℝ)) / 2 *
            ((1 + ozakiSecondDerivRatio 1 f) / (1 - ozakiSecondDerivRatio 1 f))) =
        -21 / 2 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        (1 + 2 * (1 : ℝ)) *
            (1 + (1 - 2 * (1 : ℝ)) / 2 *
              ((1 + ozakiSecondDerivRatio 1 f) / (1 - ozakiSecondDerivRatio 1 f))) <
          (1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖ := by
  let f : ℂ → ℂ := fun z ↦ (5 / 4 : ℂ) * ozakiBoundaryMap 1 ((4 / 5 : ℂ) * z)
  have hmem45 : ∀ {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 →
      (4 / 5 : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
    intro z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    rw [mem_ball_zero_iff, norm_mul]
    have h45 : ‖(4 / 5 : ℂ)‖ = 4 / 5 := by norm_num
    rw [h45]
    linarith [norm_nonneg z]
  have hf_derivAt : ∀ {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 →
      HasDerivAt f ((1 - (4 / 5 : ℂ) * z) ^ (-(3 : ℂ))) z := by
    intro z hz
    have hlin : HasDerivAt (fun w : ℂ ↦ (4 / 5 : ℂ) * w) (4 / 5 : ℂ) z := by
      simpa using (hasDerivAt_id' z).const_mul (4 / 5 : ℂ)
    have hg := (hasDerivAt_ozakiBoundaryMap one_ne_zero (hmem45 hz)).comp z hlin
    have hexp3 : (-((1 + 2 * (1 : ℝ) : ℝ) : ℂ)) = -(3 : ℂ) := by norm_num
    refine (hg.const_mul (5 / 4 : ℂ)).congr_deriv ?_
    rw [hexp3]
    ring
  have hf_pre : ∀ {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 →
      Complex.preSchwarzian f z = (12 / 5 : ℂ) / (1 - (4 / 5 : ℂ) * z) := by
    intro z hz
    have hev : deriv f =ᶠ[𝓝 z] fun w : ℂ ↦ (1 - (4 / 5 : ℂ) * w) ^ (-(3 : ℂ)) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw using (hf_derivAt hw).deriv
    have hslit : 1 - (4 / 5 : ℂ) * z ∈ Complex.slitPlane :=
      one_sub_mem_slitPlane_of_mem_ball (hmem45 hz)
    have h1mz : 1 - (4 / 5 : ℂ) * z ≠ 0 := Complex.slitPlane_ne_zero hslit
    have hd_sub : HasDerivAt (fun w : ℂ ↦ 1 - (4 / 5 : ℂ) * w) (-(4 / 5 : ℂ)) z := by
      simpa using ((hasDerivAt_id' z).const_mul (4 / 5 : ℂ)).const_sub 1
    have hcp := hd_sub.cpow_const hslit (c := -(3 : ℂ))
    have hne : (1 - (4 / 5 : ℂ) * z) ^ (-(3 : ℂ)) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl h1mz)
    rw [Complex.preSchwarzian_apply, hev.deriv_eq, hcp.deriv, (hf_derivAt hz).deriv,
      Complex.cpow_sub _ _ h1mz, Complex.cpow_one, div_eq_iff hne]
    ring
  have hf_oz : IsOzakiCloseToConvex 1 f := by
    refine ⟨by norm_num, le_rfl, by norm_num, le_rfl, ?_, ?_, fun z hz ↦ ?_⟩
    · rw [Complex.isNormalizedAnalytic_iff]
      refine ⟨fun z hz ↦ (hf_derivAt hz).differentiableAt.differentiableWithinAt,
        by simp [f], ?_⟩
      simpa using (hf_derivAt (mem_ball_self one_pos)).deriv
    · rw [Complex.isLocallyUnivalent_iff]
      refine ⟨fun z hz ↦ (hf_derivAt hz).differentiableAt.differentiableWithinAt, fun z hz ↦ ?_⟩
      rw [(hf_derivAt hz).deriv]
      exact Complex.cpow_ne_zero_iff.mpr
        (Or.inl (Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_mem_ball (hmem45 hz))))
    · rw [hf_pre hz]
      have h1mz : 1 - (4 / 5 : ℂ) * z ≠ 0 :=
        Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_mem_ball (hmem45 hz))
      have hid : 1 + z * ((12 / 5 : ℂ) / (1 - (4 / 5 : ℂ) * z)) =
          ozakiDominant 1 ((4 / 5 : ℂ) * z) := by
        rw [ozakiDominant_apply, ← mul_div_assoc, one_add_div h1mz]
        push_cast
        congr 1
        ring
      rw [hid, ozakiDominant_re_eq (hmem45 hz)]
      have hw1 : ‖(4 / 5 : ℂ) * z‖ < 1 := mem_ball_zero_iff.mp (hmem45 hz)
      have hpos : 0 < (1 / 2 + (1 : ℝ)) * (1 - ‖(4 / 5 : ℂ) * z‖ ^ 2) /
          ‖1 - (4 / 5 : ℂ) * z‖ ^ 2 :=
        div_pos (mul_pos (by norm_num) (by nlinarith [norm_nonneg ((4 / 5 : ℂ) * z)]))
          (sq_pos_of_pos (norm_pos_iff.mpr h1mz))
      linarith
  have hγ : ozakiSecondDerivRatio 1 f = 4 / 5 := by
    have hp0 := hf_pre (mem_ball_self one_pos)
    rw [Complex.preSchwarzian_apply, hf_oz.isNormalizedAnalytic.deriv_zero, div_one] at hp0
    have hd0 : deriv (deriv f) 0 = (12 / 5 : ℂ) := by simpa using hp0
    rw [ozakiSecondDerivRatio_apply, hd0]
    norm_num
  have hrhs :
      (1 + 2 * (1 : ℝ)) *
          (1 + (1 - 2 * (1 : ℝ)) / 2 *
            ((1 + ozakiSecondDerivRatio 1 f) / (1 - ozakiSecondDerivRatio 1 f))) =
        -21 / 2 := by
    rw [hγ]
    norm_num
  refine ⟨f, hf_oz, hγ, hrhs, fun z _ ↦ ?_⟩
  rw [hrhs]
  have hnn : 0 ≤ (1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖ :=
    mul_nonneg (sq_nonneg _) (norm_nonneg _)
  linarith

/-- When `ozakiSecondDerivRatio lam f < 1`, the reduced function `ozakiReducedFunction lam f` maps
`Metric.ball (0 : ℂ) 1` strictly into `Metric.ball (0 : ℂ) 1`. -/
theorem IsOzakiClass.mapsTo_ozakiReducedFunction_of_secondDerivRatio_lt_one {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsOzakiClass lam f) (hγ : ozakiSecondDerivRatio lam f < 1) :
    MapsTo (ozakiReducedFunction lam f) (Metric.ball 0 1) (Metric.ball 0 1) := by
  intro z hz
  rw [mem_ball_zero_iff]
  by_contra hnot
  have hnorm1 : ‖ozakiReducedFunction lam f z‖ = 1 :=
    le_antisymm (hf.norm_ozakiReducedFunction_le_one hz) (not_lt.mp hnot)
  have hismax : IsMaxOn (norm ∘ ozakiReducedFunction lam f) (Metric.ball 0 1) z := fun w hw ↦ by
    change ‖ozakiReducedFunction lam f w‖ ≤ ‖ozakiReducedFunction lam f z‖
    rw [hnorm1]
    exact hf.norm_ozakiReducedFunction_le_one hw
  have hconst : Set.EqOn (ozakiReducedFunction lam f)
      (Function.const ℂ (ozakiReducedFunction lam f z)) (Metric.ball 0 1) :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball
      hf.differentiableOn_ozakiReducedFunction hz hismax
  have h0 : ozakiReducedFunction lam f 0 = ozakiReducedFunction lam f z :=
    hconst (mem_ball_self one_pos)
  have hγ1 : ozakiSecondDerivRatio lam f = 1 := by
    rw [← hf.norm_ozakiReducedFunction_zero_eq, h0, hnorm1]
  linarith

/-- **Repaired radial Carrasco–Hernández defect bound** for `IsOzakiCloseToConvex lam f` when
`γ = ozakiSecondDerivRatio lam f < 1`:
`(1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖ ≤
(1 + 2 * lam) * (1 - ‖(conj z - φ z) / (1 - z * φ z)‖ ^ 2) *
(1 + (2 * lam - 1) / 2 * ((γ + ‖z‖) ^ 2 / (1 - γ ^ 2)))`. -/
theorem
    IsOzakiCloseToConvex.one_sub_norm_sq_sq_mul_norm_schwarzian_le_defect_of_secondDerivRatio_lt_one
    {lam : ℝ} {f : ℂ → ℂ} (hf : IsOzakiCloseToConvex lam f)
    (hγ : ozakiSecondDerivRatio lam f < 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖ ≤
      (1 + 2 * lam) *
        (1 - ‖(starRingEnd ℂ z - ozakiReducedFunction lam f z) /
          (1 - z * ozakiReducedFunction lam f z)‖ ^ 2) *
        (1 + (2 * lam - 1) / 2 *
          ((ozakiSecondDerivRatio lam f + ‖z‖) ^ 2 / (1 - ozakiSecondDerivRatio lam f ^ 2))) := by
  set φ : ℂ → ℂ := ozakiReducedFunction lam f
  set γ : ℝ := ozakiSecondDerivRatio lam f
  have hmaps := hf.isOzakiClass.mapsTo_ozakiReducedFunction_of_secondDerivRatio_lt_one hγ
  have hdef := hf.one_sub_norm_sq_sq_mul_norm_schwarzian_le_defect hmaps hz
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hγ_nn : 0 ≤ γ := hf.isOzakiClass.ozakiSecondDerivRatio_nonneg
  have h1γ2 : 0 < 1 - γ ^ 2 := by nlinarith
  have hratio := norm_sq_div_one_sub_norm_sq_le
    hf.isOzakiClass.differentiableOn_ozakiReducedFunction hmaps hz
  rw [hf.isOzakiClass.norm_ozakiReducedFunction_zero_eq] at hratio
  have hterm_le :
      ‖φ z‖ ^ 2 * (1 - ‖z‖ ^ 2) / (1 - ‖φ z‖ ^ 2) ≤ (γ + ‖z‖) ^ 2 / (1 - γ ^ 2) := by
    calc ‖φ z‖ ^ 2 * (1 - ‖z‖ ^ 2) / (1 - ‖φ z‖ ^ 2)
        = (‖φ z‖ ^ 2 / (1 - ‖φ z‖ ^ 2)) * (1 - ‖z‖ ^ 2) := by ring
      _ ≤ ((γ + ‖z‖) ^ 2 / ((1 - γ ^ 2) * (1 - ‖z‖ ^ 2))) * (1 - ‖z‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hratio h1z2.le
      _ = (γ + ‖z‖) ^ 2 / (1 - γ ^ 2) := by field_simp [h1z2.ne', h1γ2.ne']
  have hΦ_lt : ‖(starRingEnd ℂ z - φ z) / (1 - z * φ z)‖ < 1 :=
    norm_conj_sub_div_one_sub_mul_lt_one hz (hmaps hz)
  have h1mΦ2_nn : 0 ≤ 1 - ‖(starRingEnd ℂ z - φ z) / (1 - z * φ z)‖ ^ 2 := by
    nlinarith [norm_nonneg ((starRingEnd ℂ z - φ z) / (1 - z * φ z))]
  have h1lam_nn : 0 ≤ 1 + 2 * lam := hf.isOzakiClass.one_add_two_mul_lam_pos.le
  have h2lam1_nn : 0 ≤ (2 * lam - 1) / 2 := by linarith [hf.half_le_lam]
  refine hdef.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg h1lam_nn h1mΦ2_nn)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hterm_le h2lam1_nn)

/-- **Repaired radial Schwarzian estimate** for `IsOzakiCloseToConvex lam f` when
`γ = ozakiSecondDerivRatio lam f < 1`:
`(1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖ ≤
(1 + 2 * lam) * (1 + (2 * lam - 1) / 2 * ((γ + ‖z‖) ^ 2 / (1 - γ ^ 2)))`. -/
theorem IsOzakiCloseToConvex.one_sub_norm_sq_sq_mul_norm_schwarzian_le_of_secondDerivRatio_lt_one
    {lam : ℝ} {f : ℂ → ℂ} (hf : IsOzakiCloseToConvex lam f)
    (hγ : ozakiSecondDerivRatio lam f < 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖ ≤
      (1 + 2 * lam) *
        (1 + (2 * lam - 1) / 2 *
          ((ozakiSecondDerivRatio lam f + ‖z‖) ^ 2 / (1 - ozakiSecondDerivRatio lam f ^ 2))) := by
  refine (hf.one_sub_norm_sq_sq_mul_norm_schwarzian_le_defect_of_secondDerivRatio_lt_one hγ
    hz).trans ?_
  set γ : ℝ := ozakiSecondDerivRatio lam f
  have h1lam_nn : 0 ≤ 1 + 2 * lam := hf.isOzakiClass.one_add_two_mul_lam_pos.le
  have h2lam1_nn : 0 ≤ (2 * lam - 1) / 2 := by linarith [hf.half_le_lam]
  have hγ_nn : 0 ≤ γ := hf.isOzakiClass.ozakiSecondDerivRatio_nonneg
  have h1γ2 : 0 < 1 - γ ^ 2 := by nlinarith
  have hfac_nn : 0 ≤ 1 + (2 * lam - 1) / 2 * ((γ + ‖z‖) ^ 2 / (1 - γ ^ 2)) := by positivity
  have hdef_le :
      1 - ‖(starRingEnd ℂ z - ozakiReducedFunction lam f z) /
        (1 - z * ozakiReducedFunction lam f z)‖ ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg ‖(starRingEnd ℂ z - ozakiReducedFunction lam f z) /
      (1 - z * ozakiReducedFunction lam f z)‖]
  calc (1 + 2 * lam) *
          (1 - ‖(starRingEnd ℂ z - ozakiReducedFunction lam f z) /
            (1 - z * ozakiReducedFunction lam f z)‖ ^ 2) *
          (1 + (2 * lam - 1) / 2 * ((γ + ‖z‖) ^ 2 / (1 - γ ^ 2)))
      ≤ (1 + 2 * lam) * 1 * (1 + (2 * lam - 1) / 2 * ((γ + ‖z‖) ^ 2 / (1 - γ ^ 2))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdef_le h1lam_nn) hfac_nn
    _ = (1 + 2 * lam) * (1 + (2 * lam - 1) / 2 * ((γ + ‖z‖) ^ 2 / (1 - γ ^ 2))) := by ring

/-- **Repaired uniform Schwarzian boundedness theorem** for `IsOzakiCloseToConvex lam f` when
`γ = ozakiSecondDerivRatio lam f < 1`:
`IsSchwarzianBoundedBy f ((1 + 2 * lam) * (1 + (2 * lam - 1) / 2 * ((1 + γ) / (1 - γ))))`. -/
theorem IsOzakiCloseToConvex.isSchwarzianBoundedBy_of_secondDerivRatio_lt_one {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsOzakiCloseToConvex lam f) (hγ : ozakiSecondDerivRatio lam f < 1) :
    IsSchwarzianBoundedBy f
      ((1 + 2 * lam) *
        (1 + (2 * lam - 1) / 2 *
          ((1 + ozakiSecondDerivRatio lam f) / (1 - ozakiSecondDerivRatio lam f)))) := by
  intro z hz
  set γ : ℝ := ozakiSecondDerivRatio lam f
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hγ_nn : 0 ≤ γ := hf.isOzakiClass.ozakiSecondDerivRatio_nonneg
  have h1mγ : 0 < 1 - γ := sub_pos.mpr hγ
  have h1pγ : 0 < 1 + γ := by linarith
  have h1γ2 : 0 < 1 - γ ^ 2 := by nlinarith
  have h1lam_nn : 0 ≤ 1 + 2 * lam := hf.isOzakiClass.one_add_two_mul_lam_pos.le
  have h2lam1_nn : 0 ≤ (2 * lam - 1) / 2 := by linarith [hf.half_le_lam]
  refine (hf.one_sub_norm_sq_sq_mul_norm_schwarzian_le_of_secondDerivRatio_lt_one hγ hz).trans ?_
  have hquot_le : (γ + ‖z‖) ^ 2 / (1 - γ ^ 2) ≤ (1 + γ) / (1 - γ) := by
    calc (γ + ‖z‖) ^ 2 / (1 - γ ^ 2)
        ≤ (1 + γ) ^ 2 / (1 - γ ^ 2) := by
          refine div_le_div_of_nonneg_right ?_ h1γ2.le
          nlinarith [norm_nonneg z]
      _ = (1 + γ) / (1 - γ) := by
          have hid : 1 - γ ^ 2 = (1 - γ) * (1 + γ) := by ring
          rw [hid]
          field_simp [h1mγ.ne', h1pγ.ne']
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hquot_le h2lam1_nn)) h1lam_nn

/-- **Repaired Schwarzian norm estimate** for `IsOzakiCloseToConvex lam f` when
`γ = ozakiSecondDerivRatio lam f < 1`:
`schwarzianNorm f ≤ (1 + 2 * lam) * (1 + (2 * lam - 1) / 2 * ((1 + γ) / (1 - γ)))`. -/
theorem IsOzakiCloseToConvex.schwarzianNorm_le_of_secondDerivRatio_lt_one {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsOzakiCloseToConvex lam f) (hγ : ozakiSecondDerivRatio lam f < 1) :
    schwarzianNorm f ≤
      (1 + 2 * lam) *
        (1 + (2 * lam - 1) / 2 *
          ((1 + ozakiSecondDerivRatio lam f) / (1 - ozakiSecondDerivRatio lam f))) :=
  (hf.isSchwarzianBoundedBy_of_secondDerivRatio_lt_one hγ).schwarzianNorm_le

/-- In the boundary case `ozakiSecondDerivRatio lam f = 1`, `ozakiReducedFunction lam f` is
constant on `Metric.ball (0 : ℂ) 1` with constant value `ozakiReducedFunction lam f 0` of norm
`1`. -/
theorem IsOzakiClass.eqOn_ozakiReducedFunction_zero_of_secondDerivRatio_eq_one {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsOzakiClass lam f) (hγ : ozakiSecondDerivRatio lam f = 1) :
    Set.EqOn (ozakiReducedFunction lam f) (Function.const ℂ (ozakiReducedFunction lam f 0))
      (Metric.ball 0 1) := by
  have hnorm0 : ‖ozakiReducedFunction lam f 0‖ = 1 :=
    hf.norm_ozakiReducedFunction_zero_eq.trans hγ
  have hismax : IsMaxOn (norm ∘ ozakiReducedFunction lam f) (Metric.ball 0 1) 0 := fun w hw ↦ by
    change ‖ozakiReducedFunction lam f w‖ ≤ ‖ozakiReducedFunction lam f 0‖
    rw [hnorm0]
    exact hf.norm_ozakiReducedFunction_le_one hw
  exact Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball
    hf.differentiableOn_ozakiReducedFunction (mem_ball_self one_pos) hismax

/-- In the boundary case `ozakiSecondDerivRatio lam f = 1`, `deriv (ozakiReducedFunction lam f)`
vanishes identically on `Metric.ball (0 : ℂ) 1`. -/
theorem IsOzakiClass.deriv_ozakiReducedFunction_eq_zero_of_secondDerivRatio_eq_one {lam : ℝ}
    {f : ℂ → ℂ} (hf : IsOzakiClass lam f) (hγ : ozakiSecondDerivRatio lam f = 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (ozakiReducedFunction lam f) z = 0 := by
  have hconst := hf.eqOn_ozakiReducedFunction_zero_of_secondDerivRatio_eq_one hγ
  rw [(hconst.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]
  exact deriv_const z (ozakiReducedFunction lam f 0)

/-- **Boundary-case Schwarzian boundedness (`γ = 1`)**: when `IsOzakiCloseToConvex lam f` and
`ozakiSecondDerivRatio lam f = 1`, `IsSchwarzianBoundedBy f (2 * (1 + 2 * lam) * (2 * lam - 1))`.
-/
theorem IsOzakiCloseToConvex.isSchwarzianBoundedBy_of_secondDerivRatio_eq_one {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsOzakiCloseToConvex lam f) (hγ : ozakiSecondDerivRatio lam f = 1) :
    IsSchwarzianBoundedBy f (2 * (1 + 2 * lam) * (2 * lam - 1)) := by
  intro z hz
  let φ : ℂ → ℂ := ozakiReducedFunction lam f
  let u : ℂ := φ 0
  have hu_norm : ‖u‖ = 1 := hf.isOzakiClass.norm_ozakiReducedFunction_zero_eq.trans hγ
  have hφz : φ z = u :=
    hf.isOzakiClass.eqOn_ozakiReducedFunction_zero_of_secondDerivRatio_eq_one hγ hz
  have hd_zero : deriv φ z = 0 :=
    hf.isOzakiClass.deriv_ozakiReducedFunction_eq_zero_of_secondDerivRatio_eq_one hγ hz
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1mz_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hz1
  have h1lam : 0 < 1 + 2 * lam := hf.isOzakiClass.one_add_two_mul_lam_pos
  have h2lam1 : 0 ≤ 2 * lam - 1 := by linarith [hf.half_le_lam]
  have hrev : 1 - ‖z‖ ≤ ‖1 - z * u‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (z * u)
    simpa [norm_mul, hu_norm] using htri
  have hsch := hf.isOzakiClass.schwarzian_eq_ozakiReducedFunction hz
  change TauCeti.schwarzian f z =
    (1 + 2 * (lam : ℂ)) * (deriv φ z + ((1 - 2 * (lam : ℂ)) / 2) * φ z ^ 2) / (1 - z * φ z) ^ 2
    at hsch
  rw [hd_zero, zero_add, hφz] at hsch
  have hnum_norm :
      ‖(1 + 2 * (lam : ℂ)) * (((1 - 2 * (lam : ℂ)) / 2) * u ^ 2)‖ =
        (1 + 2 * lam) * (2 * lam - 1) / 2 := by
    rw [← mul_assoc, norm_mul, norm_pow, hu_norm, one_pow, mul_one]
    have : (1 + 2 * (lam : ℂ)) * ((1 - 2 * (lam : ℂ)) / 2) =
        -(((1 + 2 * lam) * (2 * lam - 1) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hsch, norm_div, norm_pow, hnum_norm]
  calc (1 - ‖z‖ ^ 2) ^ 2 * (((1 + 2 * lam) * (2 * lam - 1) / 2) / ‖1 - z * u‖ ^ 2)
      ≤ (1 - ‖z‖ ^ 2) ^ 2 * (((1 + 2 * lam) * (2 * lam - 1) / 2) / (1 - ‖z‖) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos h1mz_pos)
          (pow_le_pow_left₀ h1mz_pos.le hrev 2)
    _ = (1 + 2 * lam) * (2 * lam - 1) / 2 * (1 + ‖z‖) ^ 2 := by
        have hid : (1 - ‖z‖ ^ 2) ^ 2 = (1 - ‖z‖) ^ 2 * (1 + ‖z‖) ^ 2 := by ring
        rw [hid]
        field_simp [h1mz_pos.ne']
    _ ≤ (1 + 2 * lam) * (2 * lam - 1) / 2 * 4 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith [norm_nonneg z]
    _ = 2 * (1 + 2 * lam) * (2 * lam - 1) := by ring

/-- **Boundary-case Schwarzian norm estimate (`γ = 1`, sharp on `ozakiBoundaryMap lam`)**:
when `IsOzakiCloseToConvex lam f` and `ozakiSecondDerivRatio lam f = 1`,
`schwarzianNorm f ≤ 2 * (1 + 2 * lam) * (2 * lam - 1)`. -/
theorem IsOzakiCloseToConvex.schwarzianNorm_le_of_secondDerivRatio_eq_one {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsOzakiCloseToConvex lam f) (hγ : ozakiSecondDerivRatio lam f = 1) :
    schwarzianNorm f ≤ 2 * (1 + 2 * lam) * (2 * lam - 1) :=
  (hf.isSchwarzianBoundedBy_of_secondDerivRatio_eq_one hγ).schwarzianNorm_le

end GeneralSecondDerivRatioBounds

end Papers.arxiv_2412_18284
