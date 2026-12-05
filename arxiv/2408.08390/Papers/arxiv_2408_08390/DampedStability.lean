module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Chikmagalur, Bassam Bamieh, "An
   Implicit Function Method for Computing the Stability Boundaries of Hill's Equation",
   arXiv:2408.08390, https://arxiv.org/abs/2408.08390v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Karthik Chikmagalur and Bassam Bamieh,
"An Implicit Function Method for Computing the Stability Boundaries of Hill's Equation",
arXiv:2408.08390 (v1), https://arxiv.org/abs/2408.08390v1. Original paper copyright (c) 2024
Karthik Chikmagalur and Bassam Bamieh, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2408_08390/README.md.
-/

public import Papers.arxiv_2408_08390.DampedHill
public import Papers.arxiv_2408_08390.HillSpectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo

/-!
# Damped Stability Thresholds, Tongue Detachment, and Repaired Table A.1 Criterion

This module formalizes the $2\cosh(2\pi\kappa)$ threshold identities, detachment of damped Arnold
tongues from the positive $a$-axis when $\kappa \ne 0$, Theorem 3.1 instability above
$2\cosh(2\pi\kappa)$, the exact spectral-radius characterization and repaired damped-trace bound
$|\mathrm{Tr}[\Theta(2\pi, 0)]| \le 1 + e^{-4\pi\kappa}$ for $\kappa \ge 0$, and forward-time
trajectory boundedness below $2\cosh(2\pi\kappa)$.

## Main declarations

* `exp_add_exp_neg_eq_two_mul_cosh`, `two_le_two_mul_cosh`, `two_mul_cosh_eq_two_iff`,
  `trace_transformedHillMonodromy_zero_zero`,
  `abs_trace_transformedHillMonodromy_eps_zero_lt_of_pos`: hyperbolic cosine threshold identities
  and detachment of damped Arnold tongues from $a > 0, \epsilon = 0$ when $\kappa \ne 0$.
* `one_lt_spectralRadius_dampedHillMonodromy_of_two_mul_cosh_lt`,
  `exists_dampedHill_exp_growth_of_two_mul_cosh_lt`,
  `spectralRadius_dampedHillMonodromy_le_one_iff`,
  `one_lt_spectralRadius_dampedHillMonodromy_iff`,
  `abs_trace_transformedHillMonodromy_le_iff_damped`,
  `spectralRadius_dampedHillMonodromy_le_one_iff_damped_trace`,
  `exists_pos_forall_dampedHill_norm_le_of_lt_two_mul_cosh`: Theorem 3.1 instability above
  $2\cosh(2\pi\kappa)$, exact spectral-radius characterization, repaired Table A.1 damped-trace
  criterion, and forward-time boundedness.

## Source correspondence

* Source file: `stability_plot_method.tex`.
* `\label{sec:hill-equation-damped-stability-details}`,
  `\label{eq:hill-stability-criterion-damped}` (Section 3.3, Theorem 3.1, lines 266–282):
  `two_le_two_mul_cosh`, `two_mul_cosh_eq_two_iff`,
  `abs_trace_transformedHillMonodromy_eps_zero_lt_of_pos`,
  `one_lt_spectralRadius_dampedHillMonodromy_of_two_mul_cosh_lt`,
  `exists_dampedHill_exp_growth_of_two_mul_cosh_lt`.
* `\label{sec:damping-derivation}`, `\label{tab:damping-transformation-comparison-table}`
  (Appendix A, eq. (A.6), Table A.1, lines 366–383):
  `exp_add_exp_neg_eq_two_mul_cosh`, `spectralRadius_dampedHillMonodromy_le_one_iff`,
  `abs_trace_transformedHillMonodromy_le_iff_damped`,
  `spectralRadius_dampedHillMonodromy_le_one_iff_damped_trace`.

## Formalization Notes

* Appendix A, Table A.1, line 380 lists $|\mathrm{Tr}[\Theta(2\pi, 0)]| \le 2$ as equivalent to
  $|\mathrm{Tr}[\Phi(2\pi, 0)]| \le 2\cosh(2\pi\kappa)$. Because $\mathrm{Tr}[\Phi(2\pi, 0)] =
  e^{2\pi\kappa}\mathrm{Tr}[\Theta(2\pi, 0)]$, the exact equivalent bound is
  $|\mathrm{Tr}[\Theta(2\pi, 0)]| \le 1 + e^{-4\pi\kappa}$
  (`abs_trace_transformedHillMonodromy_le_iff_damped`,
  `spectralRadius_dampedHillMonodromy_le_one_iff_damped_trace`).
-/

public section

namespace Papers.arxiv_2408_08390

open Set Filter intervalIntegral
open scoped Matrix Matrix.Norms.Operator Topology ENNReal NNReal

/-! ### 1. Hyperbolic Cosine Threshold and Unforced ($\epsilon = 0$) Tongue Detachment -/

/-- Sum of reciprocal exponentials $e^{2\pi\kappa} + e^{-2\pi\kappa} = 2\cosh(2\pi\kappa)$. -/
theorem exp_add_exp_neg_eq_two_mul_cosh (κ : ℝ) :
    Real.exp (2 * Real.pi * κ) + Real.exp (-2 * Real.pi * κ) =
      2 * Real.cosh (2 * Real.pi * κ) := by
  rw [Real.cosh_eq, show -2 * Real.pi * κ = -(2 * Real.pi * κ) by ring]; ring

/-- The damped trace threshold $2\cosh(2\pi\kappa)$ is always at least $2$. -/
theorem two_le_two_mul_cosh (κ : ℝ) : 2 ≤ 2 * Real.cosh (2 * Real.pi * κ) := by
  linarith [Real.one_le_cosh (2 * Real.pi * κ)]

/-- The damped trace threshold $2\cosh(2\pi\kappa)$ equals $2$ if and only if $\kappa = 0$. -/
theorem two_mul_cosh_eq_two_iff (κ : ℝ) :
    2 * Real.cosh (2 * Real.pi * κ) = 2 ↔ κ = 0 := by
  constructor
  · intro h
    by_contra hκ
    linarith [Real.one_lt_cosh.2 (mul_ne_zero Real.two_pi_pos.ne' hκ)]
  · rintro rfl; simp

private lemma cosh_lt_cosh_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    Real.cosh x < Real.cosh y := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have hprod : 0 < (Real.exp y - Real.exp x) * (1 - Real.exp (-(x + y))) :=
    mul_pos (sub_pos.2 (Real.exp_lt_exp.2 hxy)) (sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith)))
  have hyx : Real.exp y * Real.exp (-(x + y)) = Real.exp (-x) := by
    rw [← Real.exp_add]; exact congrArg Real.exp (by ring)
  have hxx : Real.exp x * Real.exp (-(x + y)) = Real.exp (-y) := by
    rw [← Real.exp_add]; exact congrArg Real.exp (by ring)
  linarith [show (Real.exp y - Real.exp x) * (1 - Real.exp (-(x + y))) =
      (Real.exp y + Real.exp (-y)) - (Real.exp x + Real.exp (-x)) by linear_combination -hyx + hxx]

private lemma cosh_abs_eq (u : ℝ) : Real.cosh |u| = Real.cosh u := by
  rcases le_or_gt 0 u with hu | hu; · rw [abs_of_nonneg hu]
  · rw [abs_of_neg hu, Real.cosh_neg]

/-- At $a = 0$ and $\epsilon = 0$, the transformed monodromy trace equals $2\cosh(2\pi\kappa)$. -/
theorem trace_transformedHillMonodromy_zero_zero (p : ℝ → ℝ) (κ : ℝ) :
    (transformedHillMonodromy p 0 0 κ).trace = 2 * Real.cosh (2 * Real.pi * κ) := by
  rw [transformedHillMonodromy_def]
  by_cases hκ : κ = 0
  · subst hκ
    rw [pow_two, mul_zero, sub_zero, trace_hillMonodromy_eps_zero_of_nonneg p le_rfl]; simp
  · have hneg : (0 : ℝ) - κ ^ 2 < 0 := by rw [zero_sub, neg_lt_zero]; exact sq_pos_of_ne_zero hκ
    rw [trace_hillMonodromy_eps_zero_of_neg p hneg, zero_sub, neg_neg, Real.sqrt_sq_eq_abs,
      ← abs_of_pos Real.two_pi_pos, ← abs_mul, cosh_abs_eq, abs_of_pos Real.two_pi_pos]

/-- Strict detachment of damped Arnold tongues from the positive unforced $a$-axis: for every
$a > 0$ and $\kappa \ne 0$, $|\mathrm{Tr}[\Phi(2\pi, 0; a, 0, \kappa)]| < 2\cosh(2\pi\kappa)$. -/
theorem abs_trace_transformedHillMonodromy_eps_zero_lt_of_pos (p : ℝ → ℝ) {a κ : ℝ}
    (ha : 0 < a) (hκ : κ ≠ 0) :
    |(transformedHillMonodromy p a 0 κ).trace| < 2 * Real.cosh (2 * Real.pi * κ) := by
  rw [transformedHillMonodromy_def]
  set b := a - κ ^ 2
  rcases le_or_gt 0 b with hb | hb
  · rw [trace_hillMonodromy_eps_zero_of_nonneg p hb, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [Real.abs_cos_le_one (2 * Real.pi * Real.sqrt b),
      Real.one_lt_cosh.2 (mul_ne_zero Real.two_pi_pos.ne' hκ)]
  · rw [trace_hillMonodromy_eps_zero_of_neg p hb, abs_of_pos (by positivity)]
    have hsq_lt : Real.sqrt (-b) < |κ| := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (neg_pos.2 hb).le (by dsimp [b]; linarith)
    have hlt := cosh_lt_cosh_of_nonneg (by positivity)
      (show 2 * Real.pi * Real.sqrt (-b) < |2 * Real.pi * κ| by
        rw [abs_mul, abs_of_pos Real.two_pi_pos]
        exact mul_lt_mul_of_pos_left hsq_lt Real.two_pi_pos)
    rw [cosh_abs_eq] at hlt; linarith

/-! ### 2. Spectral Radius, Trajectory Stability/Instability, and Repaired Table A.1 Criterion -/

private lemma mem_spectrum_dampedHillMonodromy_iff {p : ℝ → ℝ} (hp : Continuous p)
    (a ε κ : ℝ) (z : ℂ) :
    z ∈ spectrum ℂ ((dampedHillMonodromy p a ε κ).map (algebraMap ℝ ℂ)) ↔
      ((Real.exp (2 * Real.pi * κ) : ℂ) * z) ^ 2 -
        ((transformedHillMonodromy p a ε κ).trace : ℂ) *
          ((Real.exp (2 * Real.pi * κ) : ℂ) * z) + 1 = 0 := by
  have hchar : z ∈ spectrum ℂ ((dampedHillMonodromy p a ε κ).map (algebraMap ℝ ℂ)) ↔
      z ^ 2 - ((dampedHillMonodromy p a ε κ).trace : ℂ) * z +
        ((dampedHillMonodromy p a ε κ).det : ℂ) = 0 := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, Matrix.charpoly_fin_two]
    simp [Polynomial.IsRoot]
  rw [hchar]
  have htr : ((dampedHillMonodromy p a ε κ).trace : ℂ) =
      (Real.exp (-2 * Real.pi * κ) : ℂ) * ((transformedHillMonodromy p a ε κ).trace : ℂ) := by
    have h := trace_transformedHillMonodromy_eq hp a ε κ
    exact_mod_cast (show (dampedHillMonodromy p a ε κ).trace =
        Real.exp (-2 * Real.pi * κ) * (transformedHillMonodromy p a ε κ).trace by
      rw [h, ← mul_assoc, ← Real.exp_add, show -2 * Real.pi * κ + 2 * Real.pi * κ = 0 by ring,
        Real.exp_zero, one_mul])
  have hdet : ((dampedHillMonodromy p a ε κ).det : ℂ) = (Real.exp (-2 * Real.pi * κ) : ℂ) ^ 2 := by
    rw [det_dampedHillMonodromy hp]
    exact_mod_cast (show Real.exp (-4 * Real.pi * κ) = Real.exp (-2 * Real.pi * κ) ^ 2 by
      rw [sq, ← Real.exp_add]; exact congrArg Real.exp (by ring))
  have huv : (Real.exp (-2 * Real.pi * κ) : ℂ) * (Real.exp (2 * Real.pi * κ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, show -2 * Real.pi * κ + 2 * Real.pi * κ = 0 by ring,
      Real.exp_zero, Complex.ofReal_one]
  have hu_ne : (Real.exp (-2 * Real.pi * κ) : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _))
  have hfac : z ^ 2 - (Real.exp (-2 * Real.pi * κ) : ℂ) *
        ((transformedHillMonodromy p a ε κ).trace : ℂ) * z +
        (Real.exp (-2 * Real.pi * κ) : ℂ) ^ 2 =
      (Real.exp (-2 * Real.pi * κ) : ℂ) ^ 2 *
        (((Real.exp (2 * Real.pi * κ) : ℂ) * z) ^ 2 -
          ((transformedHillMonodromy p a ε κ).trace : ℂ) *
            ((Real.exp (2 * Real.pi * κ) : ℂ) * z) + 1) := by
    calc z ^ 2 - (Real.exp (-2 * Real.pi * κ) : ℂ) *
            ((transformedHillMonodromy p a ε κ).trace : ℂ) * z +
            (Real.exp (-2 * Real.pi * κ) : ℂ) ^ 2
        = ((Real.exp (-2 * Real.pi * κ) : ℂ) * (Real.exp (2 * Real.pi * κ) : ℂ)) ^ 2 * z ^ 2 -
            ((Real.exp (-2 * Real.pi * κ) : ℂ) * (Real.exp (2 * Real.pi * κ) : ℂ)) *
              (Real.exp (-2 * Real.pi * κ) : ℂ) *
              ((transformedHillMonodromy p a ε κ).trace : ℂ) * z +
            (Real.exp (-2 * Real.pi * κ) : ℂ) ^ 2 := by rw [huv, one_pow, one_mul, one_mul]
      _ = _ := by ring
  rw [htr, hdet, hfac, mul_eq_zero, or_iff_right hu_ne]

private noncomputable def hypRoot (Δ : ℝ) : ℝ :=
  (|Δ| + Real.sqrt (Δ ^ 2 - 4)) / 2

private lemma hypRoot_spec {Δ : ℝ} (hgt2 : 2 < |Δ|) :
    let u := Real.sqrt (Δ ^ 2 - 4)
    let r := hypRoot Δ
    0 < u ∧ u ^ 2 = Δ ^ 2 - 4 ∧ 1 < r ∧ r ^ 2 - |Δ| * r + 1 = 0 ∧
      |(Δ + u) / 2| ≤ r ∧ |(Δ - u) / 2| ≤ r ∧
      (∃ w : ℝ, |w| = r ∧ w ^ 2 - Δ * w + 1 = 0) ∧
      ∀ κ : ℝ, (r - Real.exp (2 * Real.pi * κ)) * (r * Real.exp (2 * Real.pi * κ) - 1) =
        r * Real.exp (2 * Real.pi * κ) * (|Δ| - 2 * Real.cosh (2 * Real.pi * κ)) := by
  intro u r
  have hdisc : 0 < Δ ^ 2 - 4 := by
    have hsq : (2 : ℝ) ^ 2 < |Δ| ^ 2 := sq_lt_sq.2 (by simpa using hgt2)
    rw [sq_abs] at hsq; linarith
  have hu_pos : 0 < u := Real.sqrt_pos.2 hdisc
  have hu_sq : u ^ 2 = Δ ^ 2 - 4 := Real.sq_sqrt hdisc.le
  have hr_gt1 : 1 < r := by dsimp [r, hypRoot]; linarith
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt1
  have hr_quad : r ^ 2 - |Δ| * r + 1 = 0 := by
    have hsq_abs : |Δ| ^ 2 = Δ ^ 2 := sq_abs Δ
    dsimp [r, hypRoot]; nlinarith [hu_sq, hsq_abs]
  have hw1 : |(Δ + u) / 2| ≤ r := by
    dsimp [r, hypRoot]; rcases le_or_gt 0 Δ with hΔ | hΔ
    · rw [abs_of_nonneg hΔ, abs_of_pos (by linarith)]
    · rw [abs_of_neg hΔ, abs_le]; constructor <;> linarith
  have hw2 : |(Δ - u) / 2| ≤ r := by
    dsimp [r, hypRoot]; rcases le_or_gt 0 Δ with hΔ | hΔ
    · rw [abs_of_nonneg hΔ, abs_le]; constructor <;> linarith
    · rw [abs_of_neg hΔ, abs_of_neg (by linarith)]; linarith
  have hw_root : ∃ w : ℝ, |w| = r ∧ w ^ 2 - Δ * w + 1 = 0 := by
    rcases le_or_gt 0 Δ with hΔ | hΔ
    · exact ⟨r, abs_of_pos hr_pos, by rwa [abs_of_nonneg hΔ] at hr_quad⟩
    · exact ⟨-r, by rw [abs_neg, abs_of_pos hr_pos],
        by have habs := abs_of_neg hΔ; nlinarith [hr_quad, habs]⟩
  refine ⟨hu_pos, hu_sq, hr_gt1, hr_quad, hw1, hw2, hw_root, fun κ ↦ ?_⟩
  rw [← exp_add_exp_neg_eq_two_mul_cosh]
  have hss : Real.exp (2 * Real.pi * κ) * Real.exp (-2 * Real.pi * κ) = 1 := by
    rw [← Real.exp_add, show 2 * Real.pi * κ + -2 * Real.pi * κ = 0 by ring, Real.exp_zero]
  linear_combination Real.exp (2 * Real.pi * κ) * hr_quad + r * hss

private lemma exists_real_eigenvector_damped_of_two_mul_cosh_lt {p : ℝ → ℝ} (hp : Continuous p)
    {a ε κ : ℝ}
    (htr : 2 * Real.cosh (2 * Real.pi * κ) < |(transformedHillMonodromy p a ε κ).trace|) :
    ∃ lam : ℝ, 1 < |lam| ∧ (lam : ℂ) ∈ spectrum ℂ
        ((dampedHillMonodromy p a ε κ).map (algebraMap ℝ ℂ)) ∧
      ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ dampedHillMonodromy p a ε κ *ᵥ v = lam • v := by
  set Δ := (transformedHillMonodromy p a ε κ).trace
  obtain ⟨-, -, hr_gt1, -, -, -, ⟨w, hw_abs, hw_quad⟩, hfac_fn⟩ :=
    hypRoot_spec ((two_le_two_mul_cosh κ).trans_lt htr)
  set r := hypRoot Δ
  set s := Real.exp (2 * Real.pi * κ)
  have hs_pos : 0 < s := Real.exp_pos _
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt1
  have hs_lt_r : s < r := by
    by_contra hle; push Not at hle
    have hnonpos : (r - s) * (r * s - 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by nlinarith)
    linarith [hfac_fn κ, mul_pos (mul_pos hr_pos hs_pos) (sub_pos.2 htr)]
  set lam := s⁻¹ * w
  have hlam_abs : 1 < |lam| := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hs_pos), hw_abs]
    exact (lt_inv_mul_iff₀ hs_pos).2 (by simpa using hs_lt_r)
  have hlam_spec : (lam : ℂ) ∈ spectrum ℂ ((dampedHillMonodromy p a ε κ).map (algebraMap ℝ ℂ)) := by
    rw [mem_spectrum_dampedHillMonodromy_iff hp]
    have hsw : (s : ℂ) * (lam : ℂ) = (w : ℂ) := by exact_mod_cast mul_inv_cancel_left₀ hs_pos.ne' w
    change ((s : ℂ) * (lam : ℂ)) ^ 2 - (Δ : ℂ) * ((s : ℂ) * (lam : ℂ)) + 1 = 0
    rw [hsw]; exact_mod_cast hw_quad
  have hdet0 : (dampedHillMonodromy p a ε κ - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by
    have hpencil := TauCeti.Matrix.det_smul_sub_smul_one_fin_two
      (dampedHillMonodromy p a ε κ) 1 lam
    simp only [one_smul, one_pow, mul_one, one_mul] at hpencil
    rw [hpencil, det_dampedHillMonodromy hp]
    have htr_d : (dampedHillMonodromy p a ε κ).trace = s⁻¹ * Δ := by
      have h := trace_transformedHillMonodromy_eq hp a ε κ
      change Δ = s * (dampedHillMonodromy p a ε κ).trace at h
      rw [h, inv_mul_cancel_left₀ hs_pos.ne']
    have hdet_d : Real.exp (-4 * Real.pi * κ) = (s⁻¹) ^ 2 := by
      dsimp [s]; rw [← Real.exp_neg, sq, ← Real.exp_add]; exact congrArg Real.exp (by ring)
    rw [htr_d, hdet_d]; dsimp [lam]; nlinarith [hw_quad]
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet0
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv0
  exact ⟨lam, hlam_abs, hlam_spec, v, hv_ne, hv0⟩

/-- Spectral instability criterion for the damped Hill equation: for continuous forcing `p` and any
$a, \epsilon, \kappa \in \mathbb{R}$, if $|\mathrm{Tr}[\Phi(2\pi, 0; a, \epsilon, \kappa)]| >
2\cosh(2\pi\kappa)$, then $1 < \bar{\sigma}(\Theta(2\pi, 0; a, \epsilon, \kappa))$. -/
theorem one_lt_spectralRadius_dampedHillMonodromy_of_two_mul_cosh_lt {p : ℝ → ℝ} (hp : Continuous p)
    {a ε κ : ℝ}
    (htr : 2 * Real.cosh (2 * Real.pi * κ) < |(transformedHillMonodromy p a ε κ).trace|) :
    1 < spectralRadius ℂ ((dampedHillMonodromy p a ε κ).map (algebraMap ℝ ℂ)) := by
  obtain ⟨lam, hlam_gt, hlam_mem, -⟩ := exists_real_eigenvector_damped_of_two_mul_cosh_lt hp htr
  rw [spectralRadius_eq_of_unital]
  have h1 : (1 : ℝ≥0∞) < (‖(lam : ℂ)‖₊ : ℝ≥0∞) := by
    exact_mod_cast (show (1 : ℝ) < ‖(lam : ℂ)‖ by simpa [Complex.norm_real] using hlam_gt)
  exact h1.trans_le (le_iSup₂ (f := fun k _ ↦ (‖k‖₊ : ℝ≥0∞)) (lam : ℂ) hlam_mem)

private lemma dysonSeriesLeft_add_natCast_mul_of_periodic {B : Type*} [NormedRing B]
    [NormedAlgebra ℝ B] [CompleteSpace B] {A : ℝ → B} (hA : Continuous A) {T : ℝ}
    (hper : Function.Periodic A T) (r : ℝ) (k : ℕ) :
    TauCeti.dysonSeriesLeft A (r + k * T) =
      TauCeti.dysonSeriesLeft A r * TauCeti.dysonSeriesLeft A T ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_one_mul, ← add_assoc,
      TauCeti.dysonSeriesLeft_add_of_periodic hA hper, ih, mul_assoc, ← pow_succ]

/-- Exponential trajectory instability of the damped Hill equation: for continuous $2\pi$-periodic
forcing `p` and any $a, \epsilon, \kappa \in \mathbb{R}$, whenever
$|\mathrm{Tr}[\Phi(2\pi, 0; a, \epsilon, \kappa)]| > 2\cosh(2\pi\kappa)$, there exists a global
damped Hill solution $\theta$ whose companion state grows exponentially at period multiples $2\pi k$
and whose scalar amplitude $|\theta(t)|$ is unbounded on $[0, \infty)$. -/
theorem exists_dampedHill_exp_growth_of_two_mul_cosh_lt {p : ℝ → ℝ} (hp : Continuous p)
    (hper : Function.Periodic p (2 * Real.pi)) {a ε κ : ℝ}
    (htr : 2 * Real.cosh (2 * Real.pi * κ) < |(transformedHillMonodromy p a ε κ).trace|) :
    ∃ θ θ' : ℝ → ℝ,
      (∀ t, HasDerivAt θ (θ' t) t ∧ HasDerivAt θ' (-2 * κ * θ' t - (a + ε * p t) * θ t) t) ∧
      IsDampedHillSolution p a ε κ θ ∧
      (∃ μ > 0, ∃ c > 0, ∀ k : ℕ,
        c * Real.exp (μ * (k * (2 * Real.pi))) ≤ ‖hillStateVec θ θ' (k * (2 * Real.pi))‖) ∧
      ∀ B : ℝ, ∃ t ≥ 0, B < |θ t| := by
  obtain ⟨lam, hlam_gt, -, v, hv_ne, hv_eig⟩ :=
    exists_real_eigenvector_damped_of_two_mul_cosh_lt hp htr
  set A := dampedHillGenerator p a ε κ
  have hA : Continuous A := continuous_dampedHillGenerator hp a ε κ
  have hAper : Function.Periodic A (2 * Real.pi) := periodic_dampedHillGenerator hper a ε κ
  have hv_eig' : TauCeti.dysonSeriesLeft A (2 * Real.pi) *ᵥ v = lam • v := by
    rwa [← dampedHillSTM_zero_right, ← dampedHillMonodromy_def]
  let x : ℝ → Fin 2 → ℝ := fun t ↦ TauCeti.dysonSeriesLeft A t *ᵥ v
  let θ : ℝ → ℝ := fun t ↦ x t 0
  let θ' : ℝ → ℝ := fun t ↦ x t 1
  have hstate : hillStateVec θ θ' = x := by ext t i; fin_cases i <;> simp [θ, θ']
  have hθ_sys : ∀ t, HasDerivAt θ (θ' t) t ∧
      HasDerivAt θ' (-2 * κ * θ' t - (a + ε * p t) * θ t) t := by
    rw [hasDerivAt_dampedHill_stateVec_iff, hstate]
    exact TauCeti.hasDerivAt_dysonSeriesLeft_mulVec hA v
  have hv_pow (k : ℕ) : (TauCeti.dysonSeriesLeft A (2 * Real.pi) ^ k) *ᵥ v = (lam ^ k) • v := by
    induction k with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv_eig', smul_smul, pow_succ]
  set μ := Real.log |lam| / (2 * Real.pi)
  have hμ_pos : 0 < μ := div_pos (Real.log_pos hlam_gt) Real.two_pi_pos
  have hc_pos : 0 < ‖v‖ := norm_pos_iff.2 hv_ne
  have hexp_k (k : ℕ) : Real.exp (μ * (k * (2 * Real.pi))) = |lam| ^ k := by
    rw [show μ * (k * (2 * Real.pi)) = Real.log |lam| * k by
        dsimp [μ]; field_simp [Real.two_pi_pos.ne'],
      Real.exp_mul, Real.exp_log (zero_lt_one.trans hlam_gt), Real.rpow_natCast]
  have hnorm_k (k : ℕ) : ‖v‖ * Real.exp (μ * (k * (2 * Real.pi))) =
      ‖hillStateVec θ θ' (k * (2 * Real.pi))‖ := by
    rw [hstate]; dsimp only [x]
    rw [TauCeti.dysonSeriesLeft_natCast_mul_of_periodic hA hAper k, hv_pow k, norm_smul,
      Real.norm_eq_abs, abs_pow, hexp_k, mul_comm]
  have hexists_t0 : ∃ t₀ ≥ 0, θ t₀ ≠ 0 := by
    by_contra hzero; push Not at hzero
    have h0_nhds : ∀ᶠ t in 𝓝 Real.pi, θ t = 0 := by
      filter_upwards [Ioo_mem_nhds Real.pi_pos (by linarith [Real.pi_pos] : Real.pi < 2 * Real.pi)]
        with t ht using hzero t ht.1.le
    have hθ'0 : θ' Real.pi = 0 :=
      (hθ_sys Real.pi).1.unique ((hasDerivAt_const Real.pi (0 : ℝ)).congr_of_eventuallyEq h0_nhds)
    have hx_pi : x Real.pi = 0 := by
      ext i; fin_cases i; · exact hzero Real.pi Real.pi_pos.le
      · exact hθ'0
    have hswap := TauCeti.linearPropagator_mul_swap hA 0 Real.pi
    rw [TauCeti.linearPropagator_zero_right] at hswap
    exact hv_ne <| calc
      v = (TauCeti.linearPropagator A 0 Real.pi * TauCeti.dysonSeriesLeft A Real.pi) *ᵥ v := by
          rw [hswap]; simp
      _ = TauCeti.linearPropagator A 0 Real.pi *ᵥ x Real.pi := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hx_pi, Matrix.mulVec_zero]
  obtain ⟨t₀, ht₀_nonneg, hθt₀⟩ := hexists_t0
  refine ⟨θ, θ', hθ_sys,
    isDampedHillSolution_iff.2 ⟨θ', fun t ↦ (hθ_sys t).1, fun t ↦ (hθ_sys t).2⟩,
    ⟨μ, hμ_pos, ‖v‖, hc_pos, fun k ↦ (hnorm_k k).le⟩, fun B ↦ ?_⟩
  have habs_pos : 0 < |θ t₀| := abs_pos.2 hθt₀
  obtain ⟨k, hk⟩ := exists_nat_gt ((max B 0 / |θ t₀| + 1) / (μ * (2 * Real.pi)))
  refine ⟨t₀ + k * (2 * Real.pi), by positivity, ?_⟩
  have hshift : θ (t₀ + k * (2 * Real.pi)) = lam ^ k * θ t₀ := by
    change (TauCeti.dysonSeriesLeft A (t₀ + k * (2 * Real.pi)) *ᵥ v) 0 = lam ^ k * θ t₀
    rw [dysonSeriesLeft_add_natCast_mul_of_periodic hA hAper t₀ k, ← Matrix.mulVec_mulVec,
      hv_pow k, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  rw [hshift, abs_mul, abs_pow, ← hexp_k k, mul_comm]
  have hk' : max B 0 / |θ t₀| + 1 < Real.exp (μ * (k * (2 * Real.pi))) := by
    have hm := (div_lt_iff₀ (mul_pos hμ_pos Real.two_pi_pos)).1 hk
    linarith [Real.add_one_le_exp (μ * (k * (2 * Real.pi))),
      show (k : ℝ) * (μ * (2 * Real.pi)) = μ * ((k : ℝ) * (2 * Real.pi)) by ring]
  have hmax : max B 0 < |θ t₀| * (max B 0 / |θ t₀| + 1) := by
    rw [mul_add, mul_div_cancel₀ _ habs_pos.ne', mul_one]; linarith
  exact (le_max_left B 0).trans_lt (hmax.trans (mul_lt_mul_of_pos_left hk' habs_pos))

/-- Sharp spectral stability criterion for nonnegative damping ($\kappa \ge 0$): for continuous `p`,
$\bar{\sigma}(\Theta(2\pi, 0; a, \epsilon, \kappa)) \le 1$ if and only if
$|\mathrm{Tr}[\Phi(2\pi, 0; a, \epsilon, \kappa)]| \le 2\cosh(2\pi\kappa)$. -/
theorem spectralRadius_dampedHillMonodromy_le_one_iff {p : ℝ → ℝ} (hp : Continuous p) {κ : ℝ}
    (hκ : 0 ≤ κ) (a ε : ℝ) :
    spectralRadius ℂ ((dampedHillMonodromy p a ε κ).map (algebraMap ℝ ℂ)) ≤ 1 ↔
      |(transformedHillMonodromy p a ε κ).trace| ≤ 2 * Real.cosh (2 * Real.pi * κ) := by
  constructor
  · intro hsr
    by_contra hnot; push Not at hnot
    exact absurd (one_lt_spectralRadius_dampedHillMonodromy_of_two_mul_cosh_lt hp hnot)
      (not_lt.2 hsr)
  · intro htr
    rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun z hz ↦ ?_
    rw [mem_spectrum_dampedHillMonodromy_iff hp] at hz
    set s := Real.exp (2 * Real.pi * κ)
    have hs_pos : 0 < s := Real.exp_pos _
    have hs_ge1 : 1 ≤ s := Real.one_le_exp (by positivity)
    set w : ℂ := (s : ℂ) * z
    have hz_eq : z = ((s⁻¹ : ℝ) : ℂ) * w := by
      dsimp [w]; rw [← mul_assoc,
        show ((s⁻¹ : ℝ) : ℂ) * (s : ℂ) = 1 from by exact_mod_cast inv_mul_cancel₀ hs_pos.ne',
        one_mul]
    set Δ := (transformedHillMonodromy p a ε κ).trace
    rcases le_or_gt |Δ| 2 with hle2 | hgt2
    · have hΔ_sq : Δ ^ 2 ≤ 4 := by
        have hsq : |Δ| ^ 2 ≤ (2 : ℝ) ^ 2 := sq_le_sq.2 (by simpa using hle2)
        rw [sq_abs] at hsq; linarith
      set u := Real.sqrt (4 - Δ ^ 2)
      have hu_sq : u ^ 2 = 4 - Δ ^ 2 := Real.sq_sqrt (sub_nonneg.2 hΔ_sq)
      set ζ₁ : ℂ := ((Δ / 2 : ℝ) : ℂ) + ((u / 2 : ℝ) : ℂ) * Complex.I
      set ζ₂ : ℂ := ((Δ / 2 : ℝ) : ℂ) - ((u / 2 : ℝ) : ℂ) * Complex.I
      have hfac : (w - ζ₁) * (w - ζ₂) = 0 := by
        calc (w - ζ₁) * (w - ζ₂)
            = w ^ 2 - (Δ : ℂ) * w + ((((Δ / 2) ^ 2 + (u / 2) ^ 2 : ℝ) : ℂ)) := by
                dsimp [ζ₁, ζ₂]; push_cast; ring_nf; rw [Complex.I_sq]; ring
          _ = w ^ 2 - (Δ : ℂ) * w + 1 := by
                congr 1; exact_mod_cast (show (Δ / 2) ^ 2 + (u / 2) ^ 2 = 1 by nlinarith [hu_sq])
          _ = 0 := hz
      have hw_norm : ‖w‖ = 1 := by
        rcases mul_eq_zero.1 hfac with hw1 | hw2
        · rw [sub_eq_zero.1 hw1, Complex.norm_def, show Complex.normSq ζ₁ = 1 by
            rw [Complex.normSq_apply, show ζ₁.re = Δ / 2 by simp [ζ₁],
              show ζ₁.im = u / 2 by simp [ζ₁]]; nlinarith [hu_sq], Real.sqrt_one]
        · rw [sub_eq_zero.1 hw2, Complex.norm_def, show Complex.normSq ζ₂ = 1 by
            rw [Complex.normSq_apply, show ζ₂.re = Δ / 2 by simp [ζ₂],
              show ζ₂.im = -(u / 2) by simp [ζ₂]]; nlinarith [hu_sq], Real.sqrt_one]
      have hz_norm : ‖z‖ ≤ 1 := by
        rw [hz_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs_pos),
          hw_norm, mul_one]
        exact inv_le_one_of_one_le₀ hs_ge1
      exact_mod_cast hz_norm
    · obtain ⟨-, hu_sq, hr_gt1, -, hw1_le, hw2_le, -, hfac_fn⟩ := hypRoot_spec hgt2
      set u := Real.sqrt (Δ ^ 2 - 4)
      set r := hypRoot Δ
      have hr_pos : 0 < r := zero_lt_one.trans hr_gt1
      have hr_le_s : r ≤ s := by
        by_contra hgt; push Not at hgt
        have hnonpos : (r - s) * (r * s - 1) ≤ 0 := by
          rw [hfac_fn κ]
          exact mul_nonpos_of_nonneg_of_nonpos (mul_pos hr_pos hs_pos).le (sub_nonpos.2 htr)
        linarith [mul_pos (sub_pos.2 hgt) (sub_pos.2 (show 1 < r * s by nlinarith))]
      have hprod_w : ((Δ + u) / 2) * ((Δ - u) / 2) = 1 := by nlinarith [hu_sq]
      have hfac_w : (w - (((Δ + u) / 2 : ℝ) : ℂ)) * (w - (((Δ - u) / 2 : ℝ) : ℂ)) = 0 := by
        calc (w - (((Δ + u) / 2 : ℝ) : ℂ)) * (w - (((Δ - u) / 2 : ℝ) : ℂ))
            = w ^ 2 - (Δ : ℂ) * w + (((((Δ + u) / 2) * ((Δ - u) / 2) : ℝ) : ℂ)) := by
                push_cast; ring
          _ = w ^ 2 - (Δ : ℂ) * w + 1 := by congr 1; exact_mod_cast hprod_w
          _ = 0 := hz
      have hw_le_r : ‖w‖ ≤ r := by
        rcases mul_eq_zero.1 hfac_w with hw1 | hw2
        · rw [sub_eq_zero.1 hw1, Complex.norm_real, Real.norm_eq_abs]; exact hw1_le
        · rw [sub_eq_zero.1 hw2, Complex.norm_real, Real.norm_eq_abs]; exact hw2_le
      have hz_norm : ‖z‖ ≤ 1 := by
        rw [hz_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs_pos)]
        calc s⁻¹ * ‖w‖ ≤ s⁻¹ * r := mul_le_mul_of_nonneg_left hw_le_r (inv_pos.2 hs_pos).le
          _ ≤ s⁻¹ * s := mul_le_mul_of_nonneg_left hr_le_s (inv_pos.2 hs_pos).le
          _ = 1 := inv_mul_cancel₀ hs_pos.ne'
      exact_mod_cast hz_norm

/-- Contrapositive exact spectral instability equivalence for nonnegative damping ($\kappa \ge 0$):
$1 < \bar{\sigma}(\Theta(2\pi, 0; a, \epsilon, \kappa))$ if and only if
$2\cosh(2\pi\kappa) < |\mathrm{Tr}[\Phi(2\pi, 0; a, \epsilon, \kappa)]|$. -/
theorem one_lt_spectralRadius_dampedHillMonodromy_iff {p : ℝ → ℝ} (hp : Continuous p) {κ : ℝ}
    (hκ : 0 ≤ κ) (a ε : ℝ) :
    1 < spectralRadius ℂ ((dampedHillMonodromy p a ε κ).map (algebraMap ℝ ℂ)) ↔
      2 * Real.cosh (2 * Real.pi * κ) < |(transformedHillMonodromy p a ε κ).trace| := by
  rw [← not_le, spectralRadius_dampedHillMonodromy_le_one_iff hp hκ, not_le]

/-- Equivalence between $|\mathrm{Tr}[\Phi(2\pi, 0; a, \epsilon, \kappa)]| \le 2\cosh(2\pi\kappa)$
and $|\mathrm{Tr}[\Theta(2\pi, 0; a, \epsilon, \kappa)]| \le 1 + e^{-4\pi\kappa}$. -/
theorem abs_trace_transformedHillMonodromy_le_iff_damped {p : ℝ → ℝ} (hp : Continuous p)
    (a ε κ : ℝ) :
    |(transformedHillMonodromy p a ε κ).trace| ≤ 2 * Real.cosh (2 * Real.pi * κ) ↔
      |(dampedHillMonodromy p a ε κ).trace| ≤ 1 + Real.exp (-4 * Real.pi * κ) := by
  have hexp_pos : 0 < Real.exp (2 * Real.pi * κ) := Real.exp_pos _
  have hprod : Real.exp (2 * Real.pi * κ) * (1 + Real.exp (-4 * Real.pi * κ)) =
      2 * Real.cosh (2 * Real.pi * κ) := by
    rw [mul_add, mul_one, ← Real.exp_add,
      show 2 * Real.pi * κ + -4 * Real.pi * κ = -2 * Real.pi * κ by ring,
      exp_add_exp_neg_eq_two_mul_cosh]
  rw [trace_transformedHillMonodromy_eq hp, abs_mul, abs_of_pos hexp_pos, ← hprod,
    mul_le_mul_iff_right₀ hexp_pos]

/-- Sharp spectral stability criterion in terms of the original damped monodromy trace for
$\kappa \ge 0$: $\bar{\sigma}(\Theta(2\pi, 0; a, \epsilon, \kappa)) \le 1 \iff
|\mathrm{Tr}[\Theta(2\pi, 0; a, \epsilon, \kappa)]| \le 1 + e^{-4\pi\kappa}$. -/
theorem spectralRadius_dampedHillMonodromy_le_one_iff_damped_trace {p : ℝ → ℝ}
    (hp : Continuous p) {κ : ℝ} (hκ : 0 ≤ κ) (a ε : ℝ) :
    spectralRadius ℂ ((dampedHillMonodromy p a ε κ).map (algebraMap ℝ ℂ)) ≤ 1 ↔
      |(dampedHillMonodromy p a ε κ).trace| ≤ 1 + Real.exp (-4 * Real.pi * κ) :=
  (spectralRadius_dampedHillMonodromy_le_one_iff hp hκ a ε).trans
    (abs_trace_transformedHillMonodromy_le_iff_damped hp a ε κ)

private lemma cayley_hamilton_unimodular_fin_two {N : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : N.det = 1) :
    N * N = N.trace • N - 1 := by
  ext i j
  rw [Matrix.det_fin_two] at hdet
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.trace_fin_two, smul_eq_mul, Matrix.one_apply, Fin.isValue,
      ↓reduceIte, one_ne_zero, zero_ne_one] <;> linarith

private lemma exists_pow_norm_bound_damped_of_pos_kappa {p : ℝ → ℝ} (hp : Continuous p)
    {a ε κ : ℝ} (hκ : 0 < κ) (hge2 : 2 ≤ |(transformedHillMonodromy p a ε κ).trace|)
    (hle : |(transformedHillMonodromy p a ε κ).trace| ≤ 2 * Real.cosh (2 * Real.pi * κ)) :
    ∃ B > 0, ∀ k : ℕ, ‖dampedHillMonodromy p a ε κ ^ k‖ ≤ B := by
  set s := Real.exp (2 * Real.pi * κ)
  have hs_pos : 0 < s := Real.exp_pos _
  have hs_gt1 : 1 < s := Real.one_lt_exp_iff.2 (mul_pos Real.two_pi_pos hκ)
  generalize hN_def : s • dampedHillMonodromy p a ε κ = N
  have hM_eq : dampedHillMonodromy p a ε κ = s⁻¹ • N := by
    rw [← hN_def, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]
  have hN_det : N.det = 1 := hN_def ▸ det_exp_two_pi_smul_dampedHillMonodromy hp a ε κ
  set Δ := (transformedHillMonodromy p a ε κ).trace
  have hN_tr : N.trace = Δ := by
    rw [← hN_def, Matrix.trace_smul, smul_eq_mul, ← trace_transformedHillMonodromy_eq hp]
  have hCH : N * N = Δ • N - 1 := hN_tr ▸ cayley_hamilton_unimodular_fin_two hN_det
  rcases eq_or_lt_of_le hge2 with heq2 | hgt2
  · have hσ_ex : ∃ σ : ℝ, |σ| = 1 ∧ σ * σ = 1 ∧ Δ = 2 * σ := by
      rcases eq_or_eq_neg_of_abs_eq heq2.symm with hΔ | hΔ
      · exact ⟨1, by norm_num, by norm_num, by linarith⟩
      · exact ⟨-1, by norm_num, by norm_num, by linarith⟩
    obtain ⟨σ, hσ_abs, hσ_sq, hΔ_eq⟩ := hσ_ex
    generalize hN1_def : σ • N = N₁
    have hN_N1 : N = σ • N₁ := by rw [← hN1_def, smul_smul, hσ_sq, one_smul]
    have hnil : (N₁ - 1) * (N₁ - 1) = 0 := by
      rw [← hN1_def, sub_mul, mul_sub, mul_sub, Matrix.mul_one, Matrix.one_mul, smul_mul_smul_comm,
        hσ_sq, one_smul, hCH, hΔ_eq]
      ext i j; simp; ring
    have hind (k : ℕ) : N₁ ^ k = 1 + (k : ℝ) • (N₁ - 1) := by
      induction k with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ih, add_mul, Matrix.one_mul, smul_mul_assoc,
          show (N₁ - 1) * N₁ = N₁ - 1 + (N₁ - 1) * (N₁ - 1) by noncomm_ring, hnil, add_zero,
          Nat.cast_succ, add_smul, one_smul]; abel
    set α := 2 * Real.pi * κ
    have hα_pos : 0 < α := mul_pos Real.two_pi_pos hκ
    refine ⟨‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ + α⁻¹ * ‖N₁ - 1‖ + 1, by positivity, fun k ↦ ?_⟩
    have hNk : ‖N ^ k‖ ≤ ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ + k * ‖N₁ - 1‖ := by
      rw [hN_N1, smul_pow, norm_smul, Real.norm_eq_abs, abs_pow, hσ_abs, one_pow, one_mul, hind k]
      exact (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_natCast])
    rw [hM_eq, smul_pow, norm_smul, Real.norm_eq_abs, abs_pow, abs_of_pos (inv_pos.2 hs_pos)]
    have hle1 : (s⁻¹) ^ k ≤ 1 :=
      pow_le_one₀ (inv_pos.2 hs_pos).le (inv_le_one_of_one_le₀ hs_gt1.le)
    have hk_exp : (s⁻¹) ^ k * k ≤ α⁻¹ := by
      rw [inv_pow, ← Real.exp_nat_mul, mul_comm (k : ℝ) α, inv_mul_le_iff₀ (Real.exp_pos _)]
      have hmul := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (α * k)) (inv_pos.2 hα_pos).le
      rw [mul_add, inv_mul_cancel_left₀ hα_pos.ne', mul_one] at hmul
      linarith [inv_pos.2 hα_pos]
    calc (s⁻¹) ^ k * ‖N ^ k‖
        ≤ (s⁻¹) ^ k * (‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ + k * ‖N₁ - 1‖) :=
          mul_le_mul_of_nonneg_left hNk (by positivity)
      _ ≤ 1 * ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ + α⁻¹ * ‖N₁ - 1‖ := by
          rw [mul_add, ← mul_assoc]
          exact add_le_add (mul_le_mul_of_nonneg_right hle1 (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hk_exp (norm_nonneg _))
      _ ≤ ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ + α⁻¹ * ‖N₁ - 1‖ + 1 := by linarith
  · obtain ⟨hu_pos, hu_sq, hr_gt1, -, hw1_r, hw2_r, -, hfac_fn⟩ := hypRoot_spec hgt2
    set u := Real.sqrt (Δ ^ 2 - 4)
    set r := hypRoot Δ
    have hr_pos : 0 < r := zero_lt_one.trans hr_gt1
    have hr_le_s : r ≤ s := by
      by_contra hgt; push Not at hgt
      have hnonpos : (r - s) * (r * s - 1) ≤ 0 := by
        rw [hfac_fn κ]
        exact mul_nonpos_of_nonneg_of_nonpos (mul_pos hr_pos hs_pos).le (sub_nonpos.2 hle)
      linarith [mul_pos (sub_pos.2 hgt) (sub_pos.2 (show 1 < r * s by nlinarith))]
    set w₁ := (Δ + u) / 2
    set w₂ := (Δ - u) / 2
    have hu_ne : u ≠ 0 := hu_pos.ne'
    generalize hP1_def : u⁻¹ • (N - w₂ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = P₁
    generalize hP2_def : (-u⁻¹) • (N - w₁ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = P₂
    have hP_sum : P₁ + P₂ = 1 := by
      rw [← hP1_def, ← hP2_def]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
        smul_eq_mul, w₁, w₂]
      field_simp [hu_ne]; ring
    have hNP (w w' : ℝ) (hw_sum : w + w' = Δ) (hw_prod : w * w' = 1) :
        (N - w' • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * N =
          w • (N - w' • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
      rw [sub_mul, smul_mul_assoc, Matrix.one_mul, hCH]
      ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      linear_combination -N i j * hw_sum + (if i = j then 1 else 0) * hw_prod
    have hNP1 : P₁ * N = w₁ • P₁ := by
      rw [← hP1_def, smul_mul_assoc,
        hNP w₁ w₂ (by dsimp [w₁, w₂]; ring) (by dsimp [w₁, w₂]; nlinarith [hu_sq]), smul_comm]
    have hNP2 : P₂ * N = w₂ • P₂ := by
      rw [← hP2_def, smul_mul_assoc,
        hNP w₂ w₁ (by dsimp [w₁, w₂]; ring) (by dsimp [w₁, w₂]; nlinarith [hu_sq]), smul_comm]
    have hN_pow (k : ℕ) : N ^ k = (w₁ ^ k) • P₁ + (w₂ ^ k) • P₂ := by
      induction k with
      | zero => simp [hP_sum.symm]
      | succ n ih =>
        rw [pow_succ, ih, add_mul, smul_mul_assoc, smul_mul_assoc, hNP1, hNP2, smul_smul,
          smul_smul, ← pow_succ, ← pow_succ]
    have hw_le1 {w : ℝ} (hw : |w| ≤ r) : |s⁻¹ * w| ≤ 1 := by
      rw [abs_mul, abs_of_pos (inv_pos.2 hs_pos)]
      calc s⁻¹ * |w| ≤ s⁻¹ * r := mul_le_mul_of_nonneg_left hw (inv_pos.2 hs_pos).le
        _ ≤ s⁻¹ * s := mul_le_mul_of_nonneg_left hr_le_s (inv_pos.2 hs_pos).le
        _ = 1 := inv_mul_cancel₀ hs_pos.ne'
    refine ⟨‖P₁‖ + ‖P₂‖ + 1, by positivity, fun k ↦ ?_⟩
    rw [hM_eq, smul_pow, hN_pow k, smul_add, smul_smul, smul_smul, ← mul_pow, ← mul_pow]
    have h1 := norm_add_le (((s⁻¹ * w₁) ^ k) • P₁) (((s⁻¹ * w₂) ^ k) • P₂)
    simp only [norm_smul, Real.norm_eq_abs, abs_pow] at h1
    have hp1 : |s⁻¹ * w₁| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg _) (hw_le1 hw1_r)
    have hp2 : |s⁻¹ * w₂| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg _) (hw_le1 hw2_r)
    nlinarith [norm_nonneg P₁, norm_nonneg P₂]

/-- Forward-time trajectory stability below $2\cosh(2\pi\kappa)$: if `p` is continuous and
$2\pi$-periodic, $\kappa \ge 0$, and $|\mathrm{Tr}[\Phi(2\pi, 0; a, \epsilon, \kappa)]| <
2\cosh(2\pi\kappa)$, then there exists $C > 0$ such that every global solution of
$\dot{x} = A_{\kappa}(t; a, \epsilon) x$ satisfies $\|x(t)\| \le C \|x(0)\|$ for all $t \ge 0$. -/
theorem exists_pos_forall_dampedHill_norm_le_of_lt_two_mul_cosh {p : ℝ → ℝ} (hp : Continuous p)
    (hper : Function.Periodic p (2 * Real.pi)) {a ε κ : ℝ} (hκ : 0 ≤ κ)
    (htr : |(transformedHillMonodromy p a ε κ).trace| < 2 * Real.cosh (2 * Real.pi * κ)) :
    ∃ C > 0, ∀ x : ℝ → Fin 2 → ℝ,
      (∀ t, HasDerivAt x (dampedHillGenerator p a ε κ t *ᵥ x t) t) →
      ∀ t ≥ 0, ‖x t‖ ≤ C * ‖x 0‖ := by
  rcases lt_or_ge |(transformedHillMonodromy p a ε κ).trace| 2 with hlt2 | hge2
  · rw [transformedHillMonodromy_def] at hlt2
    obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_pos_forall_norm_le_of_abs_trace_lt_two hp hper hlt2
    set K := dampingTransformMatrix κ
    set Kinv := (dampingTransformMatrix κ)⁻¹
    refine ⟨(‖Kinv‖ + 1) * C₀ * (‖K‖ + 1), by positivity, fun x hx t ht ↦ ?_⟩
    have hx_eq : x t = dampedHillSTM p t 0 a ε κ *ᵥ x 0 := by
      rw [dampedHillSTM_zero_right]
      exact TauCeti.eq_dysonSeriesLeft_mulVec (continuous_dampedHillGenerator hp a ε κ) hx t
    have hd_eq : dampedHillSTM p t 0 a ε κ =
        Real.exp (-κ * t) • (Kinv * hillSTM p t 0 (a - κ ^ 2) ε * K) := by
      have hconj := exp_smul_dampedHillSTM_eq_conj hp t 0 a ε κ
      rw [sub_zero, transformedHillSTM_def] at hconj
      have hmul := congrArg (fun M ↦ Real.exp (-κ * t) • M) hconj
      rwa [smul_smul, ← Real.exp_add, show -κ * t + κ * t = 0 by ring, Real.exp_zero,
        one_smul] at hmul
    let y : ℝ → Fin 2 → ℝ := fun τ ↦ TauCeti.dysonSeriesLeft
      (hillGenerator p (a - κ ^ 2) ε) τ *ᵥ (K *ᵥ x 0)
    have hy_deriv : ∀ τ, HasDerivAt y (hillGenerator p (a - κ ^ 2) ε τ *ᵥ y τ) τ :=
      TauCeti.hasDerivAt_dysonSeriesLeft_mulVec (continuous_hillGenerator hp (a - κ ^ 2) ε) _
    have hxt_y : x t = Real.exp (-κ * t) • (Kinv *ᵥ y t) := by
      rw [hx_eq, hd_eq, show y t = hillSTM p t 0 (a - κ ^ 2) ε *ᵥ (K *ᵥ x 0) by
          rw [hillSTM_zero_right],
        Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hexp_le : Real.exp (-κ * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have hy_bound : ‖y t‖ ≤ C₀ * ‖K *ᵥ x 0‖ := by simpa [y] using hC₀ y hy_deriv t
    calc ‖x t‖
        = Real.exp (-κ * t) * ‖Kinv *ᵥ y t‖ := by
          rw [hxt_y, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      _ ≤ 1 * ((‖Kinv‖ + 1) * ‖y t‖) := by
          gcongr
          exact (Matrix.linfty_opNorm_mulVec Kinv (y t)).trans
            (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
      _ ≤ (‖Kinv‖ + 1) * (C₀ * ((‖K‖ + 1) * ‖x 0‖)) := by
          rw [one_mul]
          refine mul_le_mul_of_nonneg_left (hy_bound.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left
            ((Matrix.linfty_opNorm_mulVec K (x 0)).trans
              (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))) hC₀_pos.le
      _ = (‖Kinv‖ + 1) * C₀ * (‖K‖ + 1) * ‖x 0‖ := by ring
  · have hκ_pos : 0 < κ := by
      rcases eq_or_lt_of_le hκ with rfl | hpos; · simp at htr hge2; linarith
      · exact hpos
    obtain ⟨B, hB_pos, hB⟩ := exists_pow_norm_bound_damped_of_pos_kappa hp hκ_pos hge2 htr.le
    set A := dampedHillGenerator p a ε κ
    have hA : Continuous A := continuous_dampedHillGenerator hp a ε κ
    have hAper : Function.Periodic A (2 * Real.pi) := periodic_dampedHillGenerator hper a ε κ
    set T := 2 * Real.pi
    have hT_pos : 0 < T := Real.two_pi_pos
    obtain ⟨K₀, hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((TauCeti.continuous_dysonSeriesLeft hA).continuousOn (s := Icc 0 T))
    set M₀ := max K₀ 1
    refine ⟨M₀ * B, mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right K₀ 1)) hB_pos,
      fun x hx t ht ↦ ?_⟩
    set k : ℕ := ⌊t / T⌋₊
    set r : ℝ := t - k * T
    have hr0 : 0 ≤ r := by
      have hle := mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg ht hT_pos.le)) hT_pos.le
      rw [div_mul_cancel₀ t hT_pos.ne'] at hle; linarith
    have hrT : r ≤ T := by
      have hlt := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (t / T)) hT_pos
      rw [div_mul_cancel₀ t hT_pos.ne'] at hlt; linarith
    have hnorm_r : ‖TauCeti.dysonSeriesLeft A r‖ ≤ M₀ :=
      (hK₀ r ⟨hr0, hrT⟩).trans (le_max_left K₀ 1)
    have hB_k : ‖TauCeti.dysonSeriesLeft A T ^ k‖ ≤ B := by
      simpa only [dampedHillMonodromy_def, dampedHillSTM_zero_right, A, T] using hB k
    rw [TauCeti.eq_dysonSeriesLeft_mulVec hA hx t, show t = r + k * T by simp [r],
      dysonSeriesLeft_add_natCast_mul_of_periodic hA hAper r k]
    exact ((Matrix.linfty_opNorm_mulVec _ _).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))).trans (by gcongr)

end Papers.arxiv_2408_08390

end
