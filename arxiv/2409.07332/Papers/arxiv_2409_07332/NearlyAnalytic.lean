module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver O'Brien, Christoph Sünderhauf,
   "Quantum state preparation via piecewise QSVT", arXiv:2409.07332,
   https://arxiv.org/abs/2409.07332, DOI: https://doi.org/10.22331/q-2025-07-03-1786. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2409_07332.ChebyshevApprox
public import Papers.arxiv_2409_07332.PiecewiseQSVT

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Piecewise Approximations of Nearly-Analytic Functions: `x^α` and `log x` (Section 3.1)

Formalization of Sections 3.1.1 (`section:sqrt`, Eqs. 8–10, lines 580–605) and 3.1.2
(`section:inverse`, Eqs. 11–17, lines 606–641) plus Table 1 rows 1–2 of O'Brien and Sünderhauf,
"Quantum state preparation via piecewise QSVT" (`arXiv:2409.07332`).

## Main definitions

* `Papers.arxiv_2409_07332.rpowNorm`, `rpowSegmentPoly`:
  normalization `𝒩 = √(∑_{x=0}^{2^n-1} (2^{-n} x)^{2α})` and degree-`≤ d` Chebyshev approximants
  on `[2^{-i-1}, 2^{-i}]`.
* `Papers.arxiv_2409_07332.logNorm`, `logTaylorPoly`:
  normalization `𝒩 = √(∑_{x=1}^{2^n-1} (log(2^{-n} x))^2)` and degree-`≤ d` Taylor polynomials
  for `log x`.

## Main results

* `Papers.arxiv_2409_07332.rpow_segment_error_le`:
  **Equation (8)** (line 591) proved unconditionally via the shifted-disk bound `|(w/4)^α - c| < 1`
  on the Bernstein ellipse `E_{3 + √8}`.
* `Papers.arxiv_2409_07332.rpowNorm_lt_one_counterexample`,
  `Papers.arxiv_2409_07332.rpowNorm_gt_one_of_ge_three`, and
  `Papers.arxiv_2409_07332.rpow_piecewise_error_le_of_ge_three`:
  Case-1 counterexample at `n = 2, α = 9/10` to `1 / 𝒩 < 1` for `n > 1` (line 593), sharp repair
  for all `n ≥ 3`, and **Equation (9)** (line 595).
* `Papers.arxiv_2409_07332.rpowNorm_bounds`:
  **Equation (10)** (line 601): `√(N / (2α + 1) - 1) ≤ 𝒩 ≤ √(N / (2α + 1))`.
* `Papers.arxiv_2409_07332.log_taylor_remainder`,
  `Papers.arxiv_2409_07332.log_segment_left_error_le`,
  `Papers.arxiv_2409_07332.log_segment_right_error_le`:
  **Equations (11)–(15)** (lines 611–628).
* `Papers.arxiv_2409_07332.log_piecewise_error_counterexample_n2`,
  `Papers.arxiv_2409_07332.log_piecewise_error_le_sharp`, and
  `Papers.arxiv_2409_07332.log_piecewise_error_le_of_ge_seven`:
  Case-1 counterexample at `n = 2, d = 0, x = 3/4` to literal **Equation (16)** (line 632), sharp
  repair for all `n ≥ 2` (with factor `1 / (n (d + 1) ln 2)`), and literal Eq. (16) for `n ≥ 7`.
* `Papers.arxiv_2409_07332.logNorm_bounds`:
  **Equation (17)** (line 638).
-/

public section

namespace Papers.arxiv_2409_07332

open Polynomial MeasureTheory
open scoped Real

/-! ### Section 3.1.1: Piecewise Chebyshev Approximation of `x^α` (Eqs. 8–10) -/

/-- Maximal Bernstein ellipse parameter `ρ = 3 + √8` on each dyadic segment `[2^{-i-1}, 2^{-i}]`
(Section 3.1.1, line 589). -/
public noncomputable def rpowRho : ℝ :=
  3 + Real.sqrt 8

/-- `1 < 3 + √8`. -/
public theorem one_lt_rpowRho : 1 < rpowRho := by
  unfold rpowRho
  linarith [Real.sqrt_nonneg 8]

/-- Normalization `𝒩 = √(∑_{x=0}^{2^n-1} (2^{-n} x)^{2α})` for `x^α` (Eq. 10, line 601). -/
public noncomputable def rpowNorm (n : ℕ) (α : ℝ) : ℝ :=
  Real.sqrt (∑ x ∈ Finset.range (2 ^ n), ((2 : ℝ) ^ (-(n : ℤ)) * (x : ℝ)) ^ (2 * α))

/-- Normalized target function `x^α / 𝒩` on `[0, 1]`. -/
public noncomputable def rpowTarget (n : ℕ) (α : ℝ) (x : ℝ) : ℝ :=
  x ^ α / rpowNorm n α

/-- Degree-`≤ d` Chebyshev approximant to `u ↦ (2^{-i-2} (3 + u))^α / 𝒩` on `u ∈ [-1, 1]`
(corresponding to `x = 2^{-i-2} (3 + u) ∈ [2^{-i-1}, 2^{-i}]`). -/
public noncomputable def rpowSegmentPoly (n : ℕ) (α : ℝ) (i d : ℕ) : ℝ[X] :=
  chebyshevTrunc (fun u : ℝ ↦ ((2 : ℝ) ^ (-(i : ℤ) - 2) * (3 + u)) ^ α / rpowNorm n α) d

/-- Degree bound `(rpowSegmentPoly n α i d).natDegree ≤ d`. -/
public theorem natDegree_rpowSegmentPoly_le (n : ℕ) (α : ℝ) (i d : ℕ) :
    (rpowSegmentPoly n α i d).natDegree ≤ d :=
  natDegree_chebyshevTrunc_le _ d

/-- Elementary cosine concavity inequality: `(cos φ)^α ≤ cos(α φ)` for `α ∈ (0, 1)` and
`|φ| < π / 2`. -/
private theorem rpow_cos_le_cos_mul {α φ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hφ : |φ| < Real.pi / 2) :
    (Real.cos φ) ^ α ≤ Real.cos (α * φ) := by
  -- By evenness of `cos`, reduce to `0 ≤ φ < π / 2`
  have hnonneg : ∀ θ : ℝ, 0 ≤ θ → θ < Real.pi / 2 → (Real.cos θ) ^ α ≤ Real.cos (α * θ) := by
    intro θ hθ0 hθlt
    let g : ℝ → ℝ := fun t ↦ Real.log (Real.cos (α * t)) - α * Real.log (Real.cos t)
    have hcos_pos : ∀ t ∈ Set.Icc (0 : ℝ) θ, 0 < Real.cos t := fun t ht ↦
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht.1], lt_of_le_of_lt ht.2 hθlt⟩
    have hcos_α_pos : ∀ t ∈ Set.Icc (0 : ℝ) θ, 0 < Real.cos (α * t) := fun t ht ↦
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, ht.1], by nlinarith [ht.2]⟩
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) θ,
        HasDerivAt g (α * (Real.sin t / Real.cos t - Real.sin (α * t) / Real.cos (α * t))) t := by
      intro t ht
      have h1 : HasDerivAt (fun s ↦ Real.cos (α * s)) (-Real.sin (α * t) * α) t := by
        have ha : HasDerivAt (fun s : ℝ ↦ α * s) α t := by simpa using (hasDerivAt_id t).const_mul α
        exact (Real.hasDerivAt_cos (α * t)).comp t ha
      have h2 : HasDerivAt (fun s ↦ Real.log (Real.cos (α * s)))
          ((-Real.sin (α * t) * α) / Real.cos (α * t)) t :=
        h1.log (hcos_α_pos t ht).ne'
      have h3 : HasDerivAt (fun s ↦ α * Real.log (Real.cos s))
          (α * (-Real.sin t / Real.cos t)) t :=
        ((Real.hasDerivAt_cos t).log (hcos_pos t ht).ne').const_mul α
      have h4 := h2.sub h3
      have hsimp : (-Real.sin (α * t) * α) / Real.cos (α * t) - α * (-Real.sin t / Real.cos t) =
          α * (Real.sin t / Real.cos t - Real.sin (α * t) / Real.cos (α * t)) := by ring
      rwa [hsimp] at h4
    have hg_mono : MonotoneOn g (Set.Icc 0 θ) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 θ)
        (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact (hderiv t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ ?_)
      rw [interior_Icc] at ht
      have ht_icc : t ∈ Set.Icc (0 : ℝ) θ := Set.Ioo_subset_Icc_self ht
      rw [(hderiv t ht_icc).deriv]
      refine mul_nonneg hα0.le (sub_nonneg.mpr ?_)
      have htan_le : Real.tan (α * t) ≤ Real.tan t := by
        have hlt : α * t ≤ t := by nlinarith [ht.1]
        have hmem1 : α * t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by nlinarith [Real.pi_pos, ht.1], by nlinarith [ht.2]⟩
        have hmem2 : t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [Real.pi_pos, ht.1], lt_trans ht.2 hθlt⟩
        exact Real.strictMonoOn_tan.monotoneOn hmem1 hmem2 hlt
      simpa [Real.tan_eq_sin_div_cos] using htan_le
    have hge0 : 0 ≤ g θ := by
      have hg0 : g 0 = 0 := by simp [g]
      rw [← hg0]
      exact hg_mono ⟨le_rfl, hθ0⟩ ⟨hθ0, le_rfl⟩ hθ0
    have hlog_le : Real.log ((Real.cos θ) ^ α) ≤ Real.log (Real.cos (α * θ)) := by
      rw [Real.log_rpow (hcos_pos θ ⟨hθ0, le_rfl⟩)]
      linarith
    exact (Real.log_le_log_iff (Real.rpow_pos_of_pos (hcos_pos θ ⟨hθ0, le_rfl⟩) α)
      (hcos_α_pos θ ⟨hθ0, le_rfl⟩)).mp hlog_le
  have h1 := hnonneg |φ| (abs_nonneg φ) hφ
  rw [Real.cos_abs, show α * |φ| = |α * φ| by rw [abs_mul, abs_of_pos hα0], Real.cos_abs] at h1
  exact h1

/-- Shifted-disk holomorphicity and uniform bound for `((3 + u) / 4)^α` on `E_{3 + √8}`:
for `α ∈ (0, 1)` and `c = (1/2) * (3/2)^α`, `‖((3 + u) / 4)^α - c‖ ≤ 1` throughout `E_{3 + √8}`.
-/
private theorem rpow_shifted_bernstein_bound {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    let F : ℂ → ℂ := fun u ↦ ((3 + u) / 4) ^ (α : ℂ)
    let c : ℝ := (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ α
    DifferentiableOn ℂ F (bernsteinEllipse rpowRho) ∧
      ∀ u ∈ bernsteinEllipse rpowRho, ‖F u - (c : ℂ)‖ ≤ 1 := by
  intro F c
  have hρpos : 0 < rpowRho := by linarith [one_lt_rpowRho]
  have hρinv : rpowRho⁻¹ = 3 - Real.sqrt 8 := by
    have hmul : rpowRho * (3 - Real.sqrt 8) = 1 := by
      unfold rpowRho
      have hsq : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
      linear_combination -hsq
    exact inv_eq_of_mul_eq_one_right hmul
  have hnorm_lt3 : ∀ u ∈ bernsteinEllipse rpowRho, ‖u‖ < 3 := by
    intro u hu
    rcases (mem_bernsteinEllipse_iff rpowRho u).mp hu with ⟨w, hw, rfl⟩
    have hcosh_lt : Real.cosh w.im < 3 := by
      rw [Real.cosh_eq]
      have h1 : Real.exp w.im < rpowRho := by
        rw [← Real.exp_log hρpos]; exact Real.exp_lt_exp.mpr (abs_lt.mp hw).2
      have h2 : Real.exp (-w.im) < rpowRho := by
        rw [← Real.exp_log hρpos]; exact Real.exp_lt_exp.mpr (by linarith [(abs_lt.mp hw).1])
      have h1' : rpowRho⁻¹ < Real.exp w.im := by
        rw [← Real.exp_log hρpos, ← Real.exp_neg]
        exact Real.exp_lt_exp.mpr (by linarith [(abs_lt.mp hw).1])
      have hprod : (rpowRho - Real.exp w.im) * (Real.exp w.im - rpowRho⁻¹) > 0 :=
        mul_pos (by linarith) (by linarith)
      have hinv_e : Real.exp w.im * Real.exp (-w.im) = 1 := by rw [← Real.exp_add]; simp
      have hsum : Real.exp w.im + Real.exp (-w.im) < rpowRho + rpowRho⁻¹ := by
        have hpos_e : 0 < Real.exp w.im := Real.exp_pos w.im
        have hmul_pos : 0 < Real.exp w.im *
            (rpowRho + rpowRho⁻¹ - (Real.exp w.im + Real.exp (-w.im))) := by
          have : Real.exp w.im * (rpowRho + rpowRho⁻¹ - (Real.exp w.im + Real.exp (-w.im))) =
              (rpowRho - Real.exp w.im) * (Real.exp w.im - rpowRho⁻¹) := by
            have hrr : rpowRho * rpowRho⁻¹ = 1 := mul_inv_cancel₀ hρpos.ne'
            linear_combination -hinv_e + hrr
          rw [this]; exact hprod
        nlinarith
      rw [hρinv, rpowRho] at hsum
      linarith
    have hsinh_sq : Real.sinh w.im ^ 2 < 8 := by
      have h1 : Real.cosh w.im ^ 2 - Real.sinh w.im ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq w.im
      nlinarith [Real.cosh_pos w.im]
    have hnorm_sq : ‖Complex.cos w‖ ^ 2 = Real.cos w.re ^ 2 + Real.sinh w.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : (Complex.cos w).re = Real.cos w.re * Real.cosh w.im := by
        have h1 : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
        conv_lhs => rw [h1, Complex.cos_add]
        simp [Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
      have him : (Complex.cos w).im = -Real.sin w.re * Real.sinh w.im := by
        have h1 : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
        conv_lhs => rw [h1, Complex.cos_add]
        simp [Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
      rw [hre, him]
      have htrig := Real.cos_sq_add_sin_sq w.re
      have hhyp := Real.cosh_sq_sub_sinh_sq w.im
      linear_combination Real.sinh w.im ^ 2 * htrig + Real.cos w.re ^ 2 * hhyp
    have hcos_sq : Real.cos w.re ^ 2 ≤ 1 := Real.cos_sq_le_one w.re
    nlinarith [norm_nonneg (Complex.cos w)]
  have hslit : ∀ u ∈ bernsteinEllipse rpowRho, (3 + u) / 4 ∈ Complex.slitPlane := by
    intro u hu
    rw [Complex.mem_slitPlane_iff]
    left
    have hre_lt : |u.re| < 3 := lt_of_le_of_lt (Complex.abs_re_le_norm u) (hnorm_lt3 u hu)
    have hre_gt : -3 < u.re := (abs_lt.mp hre_lt).1
    have hdiv_re : ((3 + u) / 4).re = (3 + u.re) / 4 := by
      rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]
      simp
    rw [hdiv_re]; linarith
  constructor
  · refine DifferentiableOn.cpow_const ?_ hslit
    exact ((differentiableOn_const 3).add differentiableOn_id).div_const 4
  · intro u hu
    set ζ : ℂ := (3 + u) / 4
    have hζ_re_pos : 0 < ζ.re := by
      have hre_lt : |u.re| < 3 := lt_of_le_of_lt (Complex.abs_re_le_norm u) (hnorm_lt3 u hu)
      have hre_gt : -3 < u.re := (abs_lt.mp hre_lt).1
      have hdiv_re : ζ.re = (3 + u.re) / 4 := by
        simp only [ζ, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]
        simp
      rw [hdiv_re]; linarith
    have hζ_ne : ζ ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hζ_re_pos; linarith
    have hζ_norm_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ_ne
    have hdisk : ‖ζ - (3 / 4 : ℂ)‖ < 3 / 4 := by
      have hsub : ζ - (3 / 4 : ℂ) = u / 4 := by simp only [ζ]; ring
      rw [hsub, norm_div, Complex.norm_ofNat]
      linarith [hnorm_lt3 u hu]
    have hnorm_le_cos : ‖ζ‖ ≤ (3 / 2 : ℝ) * Real.cos ζ.arg := by
      have hsq_disk : ‖ζ - (3 / 4 : ℂ)‖ ^ 2 < (3 / 4 : ℝ) ^ 2 := by
        nlinarith [norm_nonneg (ζ - 3 / 4)]
      have hexpand : ‖ζ - (3 / 4 : ℂ)‖ ^ 2 = ‖ζ‖ ^ 2 - (3 / 2 : ℝ) * ζ.re + (3 / 4 : ℝ) ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        have hre : (ζ - (3 / 4 : ℂ)).re = ζ.re - 3 / 4 := by norm_num
        have him : (ζ - (3 / 4 : ℂ)).im = ζ.im := by norm_num
        rw [hre, him]; ring
      have hre_eq : ζ.re = ‖ζ‖ * Real.cos ζ.arg := by
        rw [Complex.cos_arg hζ_ne]
        field_simp [hζ_norm_pos.ne']
      rw [hexpand, hre_eq] at hsq_disk
      nlinarith
    have harg_lt : |ζ.arg| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hζ_re_pos)
    have hcos_pos : 0 < Real.cos ζ.arg :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp harg_lt).1], (abs_lt.mp harg_lt).2⟩
    have hcpow_norm : ‖ζ ^ (α : ℂ)‖ = ‖ζ‖ ^ α := by
      rw [Complex.cpow_def_of_ne_zero hζ_ne, Complex.norm_exp,
        show (Complex.log ζ * (α : ℂ)).re = α * Real.log ‖ζ‖ by simp [Complex.log_re]; ring,
        Real.rpow_def_of_pos hζ_norm_pos, mul_comm]
    have hcpow_re : (ζ ^ (α : ℂ)).re = ‖ζ‖ ^ α * Real.cos (α * ζ.arg) := by
      rw [Complex.cpow_def_of_ne_zero hζ_ne, Complex.exp_re]
      have h1 : (Complex.log ζ * (α : ℂ)).re = α * Real.log ‖ζ‖ := by
        simp [Complex.log_re]; ring
      have h2 : (Complex.log ζ * (α : ℂ)).im = α * ζ.arg := by
        simp [Complex.log_im]; ring
      rw [h1, h2, Real.rpow_def_of_pos hζ_norm_pos, mul_comm (Real.log ‖ζ‖) α]
    have hrpow_le : ‖ζ‖ ^ α ≤ (3 / 2 : ℝ) ^ α * Real.cos (α * ζ.arg) := by
      calc ‖ζ‖ ^ α ≤ ((3 / 2 : ℝ) * Real.cos ζ.arg) ^ α :=
            Real.rpow_le_rpow hζ_norm_pos.le hnorm_le_cos hα.1.le
        _ = (3 / 2 : ℝ) ^ α * (Real.cos ζ.arg) ^ α :=
            Real.mul_rpow (by norm_num) hcos_pos.le
        _ ≤ (3 / 2 : ℝ) ^ α * Real.cos (α * ζ.arg) :=
            mul_le_mul_of_nonneg_left (rpow_cos_le_cos_mul hα.1 hα.2 harg_lt) (by positivity)
    have hsq_le : ‖ζ ^ (α : ℂ) - (c : ℂ)‖ ^ 2 ≤ c ^ 2 := by
      have hexpand : ‖ζ ^ (α : ℂ) - (c : ℂ)‖ ^ 2 =
          ‖ζ ^ (α : ℂ)‖ ^ 2 - 2 * c * (ζ ^ (α : ℂ)).re + c ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
        ring
      rw [hexpand, hcpow_norm, hcpow_re]
      have h2c : 2 * c = (3 / 2 : ℝ) ^ α := by simp only [c]; ring
      rw [h2c]
      nlinarith [Real.rpow_pos_of_pos hζ_norm_pos α]
    have hc_le_one : c ≤ 1 := by
      have hpow_le : (3 / 2 : ℝ) ^ α ≤ (3 / 2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hα.2.le
      simp only [Real.rpow_one] at hpow_le
      simp only [c]; linarith
    have hc_pos : 0 ≤ c := by simp only [c]; positivity
    have hnorm_le_c : ‖ζ ^ (α : ℂ) - (c : ℂ)‖ ≤ c := by
      nlinarith [norm_nonneg (ζ ^ (α : ℂ) - (c : ℂ))]
    exact le_trans hnorm_le_c hc_le_one

/-- **Equation (8)** (Section 3.1.1, line 591): on every dyadic segment `[2^{-i-1}, 2^{-i}]`,
the degree-`≤ d` Chebyshev approximation `rpowSegmentPoly n α i d` satisfies
`|x^α / 𝒩 - f_{d,i}(x)| ≤ (2 * 2^{-α i} / (𝒩 * (2 + √8))) * (3 + √8)^{-d}`
for all `n ≥ 1`, `α ∈ (0, 1)`, `i, d : ℕ`. -/
public theorem rpow_segment_error_le {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (i d : ℕ) {x : ℝ} (hx : x ∈ Set.Icc ((2 : ℝ) ^ (-(i : ℤ) - 1)) ((2 : ℝ) ^ (-(i : ℤ)))) :
    |rpowTarget n α x - (rpowSegmentPoly n α i d).eval ((2 : ℝ) ^ (i + 2) * x - 3)| ≤
      (2 * (2 : ℝ) ^ (-α * (i : ℝ)) / (rpowNorm n α * (2 + Real.sqrt 8))) *
        (3 + Real.sqrt 8) ^ (-(d : ℤ)) := by
  have hN_pos : 0 < rpowNorm n α := by
    unfold rpowNorm
    refine Real.sqrt_pos.mpr ?_
    have hmem : 1 ∈ Finset.range (2 ^ n) := by
      rw [Finset.mem_range]
      have : 2 ≤ 2 ^ n := calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      omega
    have hterm_pos : 0 < ((2 : ℝ) ^ (-(n : ℤ)) * (1 : ℝ)) ^ (2 * α) := by positivity
    have hle := Finset.single_le_sum (f := fun k : ℕ ↦ ((2 : ℝ) ^ (-(n : ℤ)) * (k : ℝ)) ^ (2 * α))
      (fun k _ ↦ Real.rpow_nonneg (by positivity) _) hmem
    simp only [Nat.cast_one] at hle
    linarith
  rcases rpow_shifted_bernstein_bound hα with ⟨hFdiff, hFbnd⟩
  let scale : ℝ := (2 : ℝ) ^ (-α * (i : ℝ)) / rpowNorm n α
  have hscale_nn : 0 ≤ scale := by positivity
  let c₀ : ℂ := ((scale * ((1 / 2 : ℝ) * (3 / 2 : ℝ) ^ α) : ℝ) : ℂ)
  let F : ℂ → ℂ := fun u ↦ (scale : ℂ) * ((3 + u) / 4) ^ (α : ℂ)
  have hF_diff : DifferentiableOn ℂ F (bernsteinEllipse rpowRho) :=
    (differentiableOn_const (scale : ℂ)).mul hFdiff
  have hF_bnd : ∀ u ∈ bernsteinEllipse rpowRho, ‖F u - c₀‖ ≤ scale := by
    intro u hu
    have hfac : F u - c₀ =
        (scale : ℂ) * (((3 + u) / 4) ^ (α : ℂ) - (((1 / 2 : ℝ) * (3 / 2 : ℝ) ^ α : ℝ) : ℂ)) := by
      simp only [F, c₀, Complex.ofReal_mul]; ring
    rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hscale_nn]
    calc scale * ‖((3 + u) / 4) ^ (α : ℂ) - (((1 / 2 : ℝ) * (3 / 2 : ℝ) ^ α : ℝ) : ℂ)‖
        ≤ scale * 1 := mul_le_mul_of_nonneg_left (hFbnd u hu) hscale_nn
      _ = scale := mul_one scale
  have hagree : ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      ((((2 : ℝ) ^ (-(i : ℤ) - 2) * (3 + u)) ^ α / rpowNorm n α : ℝ) : ℂ) = F (u : ℂ) := by
    intro u hu
    have h3u_pos : 0 < 3 + u := by linarith [hu.1]
    have hsplit : (2 : ℝ) ^ (-(i : ℤ) - 2) * (3 + u) = (2 : ℝ) ^ (-(i : ℤ)) * ((3 + u) / 4) := by
      have h4 : (2 : ℝ) ^ (-(i : ℤ) - 2) = (2 : ℝ) ^ (-(i : ℤ)) / 4 := by
        rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      rw [h4]; ring
    have hreal : ((2 : ℝ) ^ (-(i : ℤ) - 2) * (3 + u)) ^ α / rpowNorm n α =
        scale * ((3 + u) / 4) ^ α := by
      rw [hsplit, Real.mul_rpow (by positivity) (by positivity)]
      have hpow2 : ((2 : ℝ) ^ (-(i : ℤ))) ^ α = (2 : ℝ) ^ (-α * (i : ℝ)) := by
        rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
        congr 1; push_cast; ring
      rw [hpow2]; simp only [scale]; ring
    rw [hreal, Complex.ofReal_mul]
    congr 1
    have harg_eq : ((3 + (u : ℂ)) / 4) = (((3 + u) / 4 : ℝ) : ℂ) := by push_cast; ring
    rw [harg_eq, Complex.ofReal_cpow (by positivity)]
  -- Map `x ∈ [2^{-i-1}, 2^{-i}]` to `u = 2^{i+2} * x - 3 ∈ [-1, 1]`
  set u : ℝ := (2 : ℝ) ^ (i + 2) * x - 3
  have hu_mem : u ∈ Set.Icc (-1 : ℝ) 1 := by
    have hmul_lo : (2 : ℝ) ^ (i + 2) * (2 : ℝ) ^ (-(i : ℤ) - 1) = 2 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      have hexp : ((i + 2 : ℕ) : ℤ) + (-(i : ℤ) - 1) = 1 := by push_cast; ring
      rw [hexp, zpow_one]
    have hmul_hi : (2 : ℝ) ^ (i + 2) * (2 : ℝ) ^ (-(i : ℤ)) = 4 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      have hexp : ((i + 2 : ℕ) : ℤ) + -(i : ℤ) = 2 := by push_cast; ring
      rw [hexp]; norm_num
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (i + 2) := by positivity
    constructor
    · have := mul_le_mul_of_nonneg_left hx.1 h2pos.le
      rw [hmul_lo] at this
      simp only [u]; linarith
    · have := mul_le_mul_of_nonneg_left hx.2 h2pos.le
      rw [hmul_hi] at this
      simp only [u]; linarith
  have hx_eq : (2 : ℝ) ^ (-(i : ℤ) - 2) * (3 + u) = x := by
    simp only [u]
    have hcancel : (2 : ℝ) ^ (-(i : ℤ) - 2) * (2 : ℝ) ^ (i + 2) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      have hexp : -(i : ℤ) - 2 + ((i + 2 : ℕ) : ℤ) = 0 := by push_cast; ring
      rw [hexp, zpow_zero]
    calc (2 : ℝ) ^ (-(i : ℤ) - 2) * (3 + ((2 : ℝ) ^ (i + 2) * x - 3))
        = ((2 : ℝ) ^ (-(i : ℤ) - 2) * (2 : ℝ) ^ (i + 2)) * x := by ring
      _ = x := by rw [hcancel, one_mul]
  have hmain := chebyshevApprox_error_le one_lt_rpowRho hscale_nn hF_diff hF_bnd hagree d u hu_mem
  rw [hx_eq] at hmain
  have hrho_sub : rpowRho - 1 = 2 + Real.sqrt 8 := by unfold rpowRho; ring
  rw [hrho_sub] at hmain
  unfold rpowTarget rpowSegmentPoly
  have hrhs_eq :
      2 * scale / (2 + Real.sqrt 8) * rpowRho ^ (-(d : ℤ)) =
      2 * (2 : ℝ) ^ (-α * (i : ℝ)) / (rpowNorm n α * (2 + Real.sqrt 8)) *
        (3 + Real.sqrt 8) ^ (-(d : ℤ)) := by
    simp only [scale, rpowRho]
    field_simp
  rwa [hrhs_eq] at hmain

/-- **Equation (10)** (Section 3.1.1, line 601): exact two-sided Riemann-sum bounds on the
normalization `rpowNorm n α = √(∑_{x=0}^{2^n-1} (2^{-n} x)^{2α})`:
`√(2^n / (2α + 1) - 1) ≤ rpowNorm n α ≤ √(2^n / (2α + 1))`. -/
public theorem rpowNorm_bounds (n : ℕ) {α : ℝ} (hα : 0 < α) :
    Real.sqrt ((2 ^ n : ℝ) / (2 * α + 1) - 1) ≤ rpowNorm n α ∧
      rpowNorm n α ≤ Real.sqrt ((2 ^ n : ℝ) / (2 * α + 1)) := by
  set N : ℕ := 2 ^ n
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have h2α_pos : 0 < 2 * α := by linarith
  have h2α1_pos : 0 < 2 * α + 1 := by linarith
  have hterm_eq : ∀ k : ℕ, ((2 : ℝ) ^ (-(n : ℤ)) * (k : ℝ)) ^ (2 * α) =
      ((k : ℝ) / (N : ℝ)) ^ (2 * α) := fun k ↦ by
    congr 1
    rw [zpow_neg, zpow_natCast, div_eq_inv_mul]
    simp [N]
  have hsum_eq : (∑ k ∈ Finset.range N, ((2 : ℝ) ^ (-(n : ℤ)) * (k : ℝ)) ^ (2 * α)) =
      ∑ k ∈ Finset.range N, ((k : ℝ) / (N : ℝ)) ^ (2 * α) :=
    Finset.sum_congr rfl fun k _ ↦ hterm_eq k
  -- Upper bound via `((k/N)^{2α}) / N ≤ ∫_{k/N}^{(k+1)/N} t^{2α} dt`
  have hupper_sum : ∑ k ∈ Finset.range N, ((k : ℝ) / (N : ℝ)) ^ (2 * α) ≤
      (N : ℝ) / (2 * α + 1) := by
    have hstep : ∀ k ∈ Finset.range N,
        ((k : ℝ) / (N : ℝ)) ^ (2 * α) * (1 / (N : ℝ)) ≤
          ∫ t in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)), t ^ (2 * α) := by
      intro k _
      have hlo : (k : ℝ) / (N : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ) := by
        gcongr; exact_mod_cast Nat.le_succ k
      have hconst : ((k : ℝ) / (N : ℝ)) ^ (2 * α) * (1 / (N : ℝ)) =
          ∫ _t in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)),
            ((k : ℝ) / (N : ℝ)) ^ (2 * α) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        have hlen : ((k + 1 : ℕ) : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
          push_cast; field_simp [hNpos.ne']; ring
        rw [hlen, mul_comm]
      rw [hconst]
      refine intervalIntegral.integral_mono_on hlo intervalIntegrable_const ?_ fun t ht ↦ ?_
      · exact ContinuousOn.intervalIntegrable (by
          refine ContinuousOn.rpow_const continuousOn_id fun t _ ↦ Or.inr h2α_pos.le)
      · exact Real.rpow_le_rpow (by positivity) ht.1 h2α_pos.le
    have hsum_le := Finset.sum_le_sum hstep
    rw [← Finset.sum_mul] at hsum_le
    have htele :
        (∑ k ∈ Finset.range N,
          ∫ t in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)), t ^ (2 * α)) =
        ∫ t in (0 : ℝ)..(1 : ℝ), t ^ (2 * α) := by
      have hcomb := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
        (a := fun k : ℕ ↦ (k : ℝ) / (N : ℝ)) (f := fun t : ℝ ↦ t ^ (2 * α)) (n := N)
        (fun k _ ↦ ContinuousOn.intervalIntegrable (by
          refine ContinuousOn.rpow_const continuousOn_id fun t _ ↦ Or.inr h2α_pos.le))
      simpa [div_self hNpos.ne'] using hcomb
    have hint_val : ∫ t in (0 : ℝ)..(1 : ℝ), t ^ (2 * α) = 1 / (2 * α + 1) := by
      rw [integral_rpow (Or.inl (by linarith))]
      simp [Real.zero_rpow h2α1_pos.ne']
    rw [htele, hint_val] at hsum_le
    have hmul := mul_le_mul_of_nonneg_right hsum_le hNpos.le
    have hcancel : (1 / (N : ℝ)) * (N : ℝ) = 1 := by field_simp [hNpos.ne']
    calc ∑ k ∈ Finset.range N, ((k : ℝ) / (N : ℝ)) ^ (2 * α)
        = (∑ k ∈ Finset.range N, ((k : ℝ) / (N : ℝ)) ^ (2 * α)) * (1 / (N : ℝ)) * (N : ℝ) := by
            rw [mul_assoc, hcancel, mul_one]
      _ ≤ 1 / (2 * α + 1) * (N : ℝ) := hmul
      _ = (N : ℝ) / (2 * α + 1) := by ring
  -- Lower bound: `∑_{k=0}^{N-1} (k/N)^{2α} + 1 = ∑_{k=1}^N (k/N)^{2α} ≥ N * ∫_0^1 t^{2α} dt`
  have hlower_sum : (N : ℝ) / (2 * α + 1) - 1 ≤
      ∑ k ∈ Finset.range N, ((k : ℝ) / (N : ℝ)) ^ (2 * α) := by
    have hstep : ∀ k ∈ Finset.range N,
        ∫ t in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)), t ^ (2 * α) ≤
          (((k + 1 : ℕ) : ℝ) / (N : ℝ)) ^ (2 * α) * (1 / (N : ℝ)) := by
      intro k _
      have hlo : (k : ℝ) / (N : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ) := by
        gcongr; exact_mod_cast Nat.le_succ k
      have hconst : (((k + 1 : ℕ) : ℝ) / (N : ℝ)) ^ (2 * α) * (1 / (N : ℝ)) =
          ∫ _t in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)),
            (((k + 1 : ℕ) : ℝ) / (N : ℝ)) ^ (2 * α) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        have hlen : ((k + 1 : ℕ) : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
          push_cast; field_simp [hNpos.ne']; ring
        rw [hlen, mul_comm]
      rw [hconst]
      refine intervalIntegral.integral_mono_on hlo ?_ intervalIntegrable_const fun t ht ↦ ?_
      · exact ContinuousOn.intervalIntegrable (by
          refine ContinuousOn.rpow_const continuousOn_id fun t _ ↦ Or.inr h2α_pos.le)
      · exact Real.rpow_le_rpow (le_trans (by positivity) ht.1) ht.2 h2α_pos.le
    have hsum_ge := Finset.sum_le_sum hstep
    rw [← Finset.sum_mul] at hsum_ge
    have htele :
        (∑ k ∈ Finset.range N,
          ∫ t in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)), t ^ (2 * α)) =
        1 / (2 * α + 1) := by
      have hcomb := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
        (a := fun k : ℕ ↦ (k : ℝ) / (N : ℝ)) (f := fun t : ℝ ↦ t ^ (2 * α)) (n := N)
        (fun k _ ↦ ContinuousOn.intervalIntegrable (by
          refine ContinuousOn.rpow_const continuousOn_id fun t _ ↦ Or.inr h2α_pos.le))
      have h01 : (∑ k ∈ Finset.range N,
          ∫ t in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)), t ^ (2 * α)) =
          ∫ t in (0 : ℝ)..(1 : ℝ), t ^ (2 * α) := by
        simpa [div_self hNpos.ne'] using hcomb
      rw [h01, integral_rpow (Or.inl (by linarith))]
      simp [Real.zero_rpow h2α1_pos.ne']
    rw [htele] at hsum_ge
    have hshift :
        (∑ k ∈ Finset.range N, (((k + 1 : ℕ) : ℝ) / (N : ℝ)) ^ (2 * α)) =
        (∑ k ∈ Finset.range N, ((k : ℝ) / (N : ℝ)) ^ (2 * α)) + 1 := by
      have h0 : ((0 : ℕ) : ℝ) / (N : ℝ) = 0 := by simp
      have htop : ((N : ℝ) / (N : ℝ)) ^ (2 * α) = 1 := by rw [div_self hNpos.ne', Real.one_rpow]
      have h1 := Finset.sum_range_succ' (fun k : ℕ ↦ ((k : ℝ) / (N : ℝ)) ^ (2 * α)) N
      have h2 := Finset.sum_range_succ (fun k : ℕ ↦ ((k : ℝ) / (N : ℝ)) ^ (2 * α)) N
      rw [h0, Real.zero_rpow h2α_pos.ne', add_zero] at h1
      rw [htop] at h2
      linarith
    rw [hshift] at hsum_ge
    have hmul := mul_le_mul_of_nonneg_right hsum_ge hNpos.le
    have hcancel : (1 / (N : ℝ)) * (N : ℝ) = 1 := by field_simp [hNpos.ne']
    have hge : (N : ℝ) / (2 * α + 1) ≤
        (∑ k ∈ Finset.range N, ((k : ℝ) / (N : ℝ)) ^ (2 * α)) + 1 := by
      calc (N : ℝ) / (2 * α + 1) = 1 / (2 * α + 1) * (N : ℝ) := by ring
        _ ≤ ((∑ k ∈ Finset.range N, ((k : ℝ) / (N : ℝ)) ^ (2 * α)) + 1) *
              (1 / (N : ℝ)) * (N : ℝ) := hmul
        _ = (∑ k ∈ Finset.range N, ((k : ℝ) / (N : ℝ)) ^ (2 * α)) + 1 := by
            rw [mul_assoc, hcancel, mul_one]
    linarith
  have hNcast : (N : ℝ) = (2 ^ n : ℝ) := by simp [N]
  rw [hNcast] at hsum_eq hlower_sum hupper_sum
  constructor
  · unfold rpowNorm
    rw [hsum_eq]
    exact Real.sqrt_le_sqrt hlower_sum
  · unfold rpowNorm
    rw [hsum_eq]
    exact Real.sqrt_le_sqrt hupper_sum

/-- **Case-1 Counterexample** (Section 3.1.1, line 593):
the paper states `1 / 𝒩 < 1` for all `n > 1`, but at `n = 2`, `α = 9/10 ∈ (0, 1)` we have
`rpowNorm 2 (9/10) < 1` (hence `1 / rpowNorm 2 (9/10) > 1`). -/
public theorem rpowNorm_lt_one_counterexample :
    (9 / 10 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ rpowNorm 2 (9 / 10 : ℝ) < 1 := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  unfold rpowNorm
  rw [Real.sqrt_lt' (by norm_num)]
  have hsum :
      (∑ x ∈ Finset.range (2 ^ 2), ((2 : ℝ) ^ (-((2 : ℕ) : ℤ)) * (x : ℝ)) ^ (2 * (9 / 10 : ℝ))) =
      (1 / 4 : ℝ) ^ (9 / 5 : ℝ) + (1 / 2 : ℝ) ^ (9 / 5 : ℝ) + (3 / 4 : ℝ) ^ (9 / 5 : ℝ) := by
    rw [show 2 ^ 2 = 4 by rfl, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [Real.zero_rpow (by norm_num : (2 : ℝ) * (9 / 10) ≠ 0)]
  rw [hsum]
  have hpow5 : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 9 < b ^ 5 → a ^ (9 / 5 : ℝ) < b := by
    intro a b ha hb hlt
    have h1 : (a ^ (9 / 5 : ℝ)) ^ (5 : ℕ) = a ^ (9 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
      norm_num
    have hlt' : (a ^ (9 / 5 : ℝ)) ^ (5 : ℕ) < b ^ (5 : ℕ) := by rwa [h1]
    by_contra hge
    push Not at hge
    have := pow_le_pow_left₀ hb hge 5
    linarith
  have h1 : (1 / 4 : ℝ) ^ (9 / 5 : ℝ) < 1 / 10 :=
    hpow5 _ _ (by norm_num) (by norm_num) (by norm_num)
  have h2 : (1 / 2 : ℝ) ^ (9 / 5 : ℝ) < 3 / 10 :=
    hpow5 _ _ (by norm_num) (by norm_num) (by norm_num)
  have h3 : (3 / 4 : ℝ) ^ (9 / 5 : ℝ) < 3 / 5 :=
    hpow5 _ _ (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- **Case-1 Sharp Repair** (Section 3.1.1, line 593): `1 < rpowNorm n α` (equivalently
`1 / rpowNorm n α < 1`) holds for ALL `n ≥ 3` and ALL `α ∈ (0, 1)`. -/
public theorem rpowNorm_gt_one_of_ge_three {n : ℕ} (hn : 3 ≤ n) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) : 1 < rpowNorm n α := by
  have hlo := (rpowNorm_bounds n hα.1).1
  have hN_ge : (8 : ℝ) ≤ (2 ^ n : ℝ) := by
    exact_mod_cast (calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn)
  have h2α1_lt : 2 * α + 1 < 3 := by linarith [hα.2]
  have h2α1_pos : 0 < 2 * α + 1 := by linarith [hα.1]
  have hquot : (2 : ℝ) < (2 ^ n : ℝ) / (2 * α + 1) := by
    rw [lt_div_iff₀ h2α1_pos]; linarith
  have hgt1 : 1 < Real.sqrt ((2 ^ n : ℝ) / (2 * α + 1) - 1) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  exact lt_of_lt_of_le hgt1 hlo

/-- **Equation (9)** (Section 3.1.1, line 595, repaired hypothesis `n ≥ 3`):
for all `n ≥ 3`, `α ∈ (0, 1)`, `i, d : ℕ`, and `x ∈ [2^{-i-1}, 2^{-i}]`,
`|x^α / 𝒩 - f_{d,i}(x)| ≤ (2 / (2 + √8)) * (3 + √8)^{-d}`. -/
public theorem rpow_piecewise_error_le_of_ge_three {n : ℕ} (hn : 3 ≤ n) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (i d : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc ((2 : ℝ) ^ (-(i : ℤ) - 1)) ((2 : ℝ) ^ (-(i : ℤ)))) :
    |rpowTarget n α x - (rpowSegmentPoly n α i d).eval ((2 : ℝ) ^ (i + 2) * x - 3)| ≤
      (2 / (2 + Real.sqrt 8)) * (3 + Real.sqrt 8) ^ (-(d : ℤ)) := by
  have h8 := rpow_segment_error_le (by omega : 1 ≤ n) hα i d hx
  have hN_gt : 1 < rpowNorm n α := rpowNorm_gt_one_of_ge_three hn hα
  have h2pow_le : (2 : ℝ) ^ (-α * (i : ℝ)) ≤ 1 := by
    calc (2 : ℝ) ^ (-α * (i : ℝ)) ≤ (2 : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (by nlinarith [hα.1, Nat.cast_nonneg (α := ℝ) i])
      _ = 1 := Real.rpow_zero 2
  have hdenom : 2 + Real.sqrt 8 ≤ rpowNorm n α * (2 + Real.sqrt 8) := by
    have hpos : 0 < 2 + Real.sqrt 8 := by positivity
    nlinarith
  have hfrac : 2 * (2 : ℝ) ^ (-α * (i : ℝ)) / (rpowNorm n α * (2 + Real.sqrt 8)) ≤
      2 / (2 + Real.sqrt 8) := by
    have hpos1 : 0 < 2 + Real.sqrt 8 := by positivity
    have hpos2 : 0 < rpowNorm n α * (2 + Real.sqrt 8) := by positivity
    rw [div_le_div_iff₀ hpos2 hpos1]
    nlinarith
  have hrho_nn : 0 ≤ (3 + Real.sqrt 8) ^ (-(d : ℤ)) := by positivity
  exact le_trans h8 (mul_le_mul_of_nonneg_right hfrac hrho_nn)

/-- Constant `0` approximation on `[0, 2^{-n})` matches `x = 0` exactly (Section 3.1.1, line 597).
-/
public theorem rpowTarget_zero (n : ℕ) {α : ℝ} (hα : 0 < α) : rpowTarget n α 0 = 0 := by
  unfold rpowTarget
  rw [Real.zero_rpow hα.ne', zero_div]

/-! ### Section 3.1.2: Piecewise Taylor Approximation of `log x` (Eqs. 11–17) -/

/-- Normalization `𝒩 = √(∑_{x=1}^{2^n-1} (log(2^{-n} x))^2)` for `log x` (Eq. 17, line 638). -/
public noncomputable def logNorm (n : ℕ) : ℝ :=
  Real.sqrt (∑ x ∈ Finset.Ico (1 : ℕ) (2 ^ n), (Real.log ((2 : ℝ) ^ (-(n : ℤ)) * (x : ℝ))) ^ 2)

/-- Equivalent sum starting at `x = 0` (matching Eq. 17, line 638, since `Real.log 0 = 0`). -/
public theorem logNorm_eq_sum_range (n : ℕ) :
    logNorm n =
      Real.sqrt (∑ x ∈ Finset.range (2 ^ n), (Real.log ((2 : ℝ) ^ (-(n : ℤ)) * (x : ℝ))) ^ 2) := by
  unfold logNorm
  congr 1
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hsplit : Finset.range (2 ^ n) = insert 0 (Finset.Ico 1 (2 ^ n)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  simp

/-- Degree-`≤ d` Taylor polynomial of `Real.log` around center `a > 0`:
`log a + ∑_{k=1}^d ((-1)^{k-1} / k) * a^{-k} * (X - a)^k` (Eq. 11, line 611). -/
public noncomputable def logTaylorPoly (d : ℕ) (a : ℝ) : ℝ[X] :=
  Polynomial.C (Real.log a) +
    ∑ k ∈ Finset.Icc 1 d,
      Polynomial.C ((-1 : ℝ) ^ (k - 1) / (k : ℝ) * a ^ (-(k : ℤ))) * (X - Polynomial.C a) ^ k

/-- `(logTaylorPoly d a).natDegree ≤ d`. -/
public theorem natDegree_logTaylorPoly_le (d : ℕ) (a : ℝ) :
    (logTaylorPoly d a).natDegree ≤ d := by
  unfold logTaylorPoly
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
  have hkd : k ≤ d := (Finset.mem_Icc.mp hk).2
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  exact hkd

/-- Exact `k`-th derivative of `Real.log` on `(0, ∞)`:
`iteratedDeriv k Real.log x = (-1)^{k-1} * (k-1)! * x^{-k}` for all `k ≥ 1`, `x > 0`. -/
public theorem iteratedDeriv_log :
    ∀ k : ℕ, 1 ≤ k → ∀ {x : ℝ}, 0 < x →
      iteratedDeriv k Real.log x =
        (-1 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ) * x ^ (-(k : ℤ))
  | 0, hk, _, _ => by omega
  | 1, _, x, hx => by
    simp only [iteratedDeriv_one, Real.deriv_log x, Nat.sub_self, pow_zero, Nat.factorial_zero,
      Nat.cast_one, mul_one, one_mul, Nat.cast_one, zpow_neg_one]
  | k + 2, _, x, hx => by
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv (k + 1) Real.log =ᶠ[nhds x]
        fun y : ℝ ↦ (-1 : ℝ) ^ k * (k.factorial : ℝ) * y ^ (-((k + 1 : ℕ) : ℤ)) := by
      filter_upwards [lt_mem_nhds hx] with y hy
      exact iteratedDeriv_log (k + 1) (by omega) hy
    rw [heq.deriv_eq]
    have hdz := hasDerivAt_zpow (-((k + 1 : ℕ) : ℤ)) x (Or.inl hx.ne')
    have hd := hdz.const_mul ((-1 : ℝ) ^ k * (k.factorial : ℝ))
    rw [hd.deriv]
    have hexp : (-((k + 1 : ℕ) : ℤ) - 1) = -((k + 2 : ℕ) : ℤ) := by push_cast; ring
    have hsub : k + 2 - 1 = k + 1 := by omega
    rw [hexp, hsub, Nat.factorial_succ, pow_succ]
    push_cast
    ring

/-- **Equations (11)–(13)** (Section 3.1.2, lines 611–617):
for `a > 0`, `x > 0`, `x ≠ a`, and `d : ℕ`, there exists `xStar ∈ uIoo a x` such that
`Real.log x - (logTaylorPoly d a).eval x = ((-1)^d / (d + 1)) * xStar^{-(d+1)} * (x - a)^{d+1}`.
(Note the exact sign `(-1)^d`, matching `(-1)^0 = +1` for `d = 0`.) -/
public theorem log_taylor_remainder {a x : ℝ} (ha : 0 < a) (hx : 0 < x) (hne : a ≠ x) (d : ℕ) :
    ∃ xStar ∈ Set.uIoo a x,
      Real.log x - (logTaylorPoly d a).eval x =
        ((-1 : ℝ) ^ d / ((d + 1 : ℕ) : ℝ)) * xStar ^ (-((d + 1 : ℕ) : ℤ)) *
          (x - a) ^ (d + 1) := by
  have hpos_uIcc : ∀ y ∈ Set.uIcc a x, 0 < y := fun y hy ↦ by
    rcases le_total a x with hax | hxa
    · rw [Set.uIcc_of_le hax] at hy; linarith [hy.1]
    · rw [Set.uIcc_of_ge hxa] at hy; linarith [hy.1]
  have hcd : ContDiffOn ℝ (d + 1) Real.log (Set.uIcc a x) := by
    intro y hy
    exact (Real.contDiffAt_log.mpr (hpos_uIcc y hy).ne').contDiffWithinAt
  rcases taylor_mean_remainder_lagrange_iteratedDeriv hne hcd with ⟨xStar, hxStar, hrem⟩
  have hxStar_pos : 0 < xStar := hpos_uIcc xStar (Set.Ioo_subset_Icc_self hxStar)
  have htaylor_eq : taylorWithinEval Real.log d (Set.uIcc a x) a x =
      (logTaylorPoly d a).eval x := by
    rw [taylor_within_apply]
    unfold logTaylorPoly
    rw [eval_add, eval_C]
    have hsum_eval :
        (∑ k ∈ Finset.Icc 1 d,
          C ((-1 : ℝ) ^ (k - 1) / (k : ℝ) * a ^ (-(k : ℤ))) * (X - C a) ^ k).eval x =
        ∑ k ∈ Finset.Icc 1 d,
          ((-1 : ℝ) ^ (k - 1) / (k : ℝ) * a ^ (-(k : ℤ))) * (x - a) ^ k := by
      rw [← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by simp
    rw [hsum_eval]
    have hsplit : Finset.range (d + 1) = insert 0 (Finset.Icc 1 d) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
      iteratedDerivWithin_zero, one_smul]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have huniq : UniqueDiffOn ℝ (Set.uIcc a x) := uniqueDiffOn_Icc (min_lt_max.mpr hne)
    have hid : iteratedDerivWithin k Real.log (Set.uIcc a x) a = iteratedDeriv k Real.log a :=
      iteratedDerivWithin_eq_iteratedDeriv huniq (Real.contDiffAt_log.mpr ha.ne') Set.left_mem_uIcc
    rw [hid, iteratedDeriv_log k hk1 ha, smul_eq_mul]
    have hfac : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
      cases k with
      | zero => omega
      | succ m => simp [Nat.factorial_succ]
    have hfac_ne : ((k - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hfac]
    field_simp [hfac_ne, hk_ne]
  refine ⟨xStar, hxStar, ?_⟩
  rw [← htaylor_eq, hrem, iteratedDeriv_log (d + 1) (by omega) hxStar_pos]
  have hfac : ((d + 1).factorial : ℝ) = ((d + 1 : ℕ) : ℝ) * (d.factorial : ℝ) := by
    simp [Nat.factorial_succ]
  have hfac_ne : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have hd1_ne : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [Nat.add_sub_cancel]
  rw [hfac]
  field_simp [hfac_ne, hd1_ne]

/-- **Equation (14)–(15) (left half-segment)** (Section 3.1.2, lines 620–628):
on `[2^{-i-1}, 3 * 2^{-i-2}]`, expanding `log x` around `a = 2^{-i-1}` gives
`|log x - P_d(x)| ≤ 2^{-(d+1)} / (d + 1)`. -/
public theorem log_segment_left_error_le (i d : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc ((2 : ℝ) ^ (-(i : ℤ) - 1)) (3 * (2 : ℝ) ^ (-(i : ℤ) - 2))) :
    |Real.log x - (logTaylorPoly d ((2 : ℝ) ^ (-(i : ℤ) - 1))).eval x| ≤
      (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ)) / ((d + 1 : ℕ) : ℝ) := by
  set a : ℝ := (2 : ℝ) ^ (-(i : ℤ) - 1)
  have ha_pos : 0 < a := by positivity
  have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
  by_cases hxa : a = x
  · subst hxa
    have heval : (logTaylorPoly d a).eval a = Real.log a := by
      unfold logTaylorPoly
      rw [eval_add, eval_C, ← Polynomial.coe_evalRingHom, map_sum]
      have h0 : (∑ k ∈ Finset.Icc 1 d,
          (Polynomial.evalRingHom a)
            (C ((-1 : ℝ) ^ (k - 1) / (k : ℝ) * a ^ (-(k : ℤ))) * (X - C a) ^ k)) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk1 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
        simp [zero_pow hk1]
      rw [h0, add_zero]
    rw [heval, sub_self, abs_zero]
    positivity
  · rcases log_taylor_remainder ha_pos hx_pos hxa d with ⟨xStar, hxStar, hrem⟩
    rw [hrem]
    have hax : a ≤ x := hx.1
    rw [Set.uIoo_of_le hax] at hxStar
    have hxStar_ge : a ≤ xStar := hxStar.1.le
    have hdiff_le : x - a ≤ a / 2 := by
      have ha_half : a / 2 = (2 : ℝ) ^ (-(i : ℤ) - 2) := by
        simp only [a, show -(i : ℤ) - 2 = (-(i : ℤ) - 1) - 1 by ring,
          zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0), div_eq_mul_inv]
      linarith [hx.2]
    have hratio : (x - a) / xStar ≤ 1 / 2 := by
      rw [div_le_iff₀ (lt_of_lt_of_le ha_pos hxStar_ge)]
      linarith
    have hratio_nn : 0 ≤ (x - a) / xStar :=
      div_nonneg (by linarith) (lt_of_lt_of_le ha_pos hxStar_ge).le
    have habs_eq :
        |((-1 : ℝ) ^ d / ((d + 1 : ℕ) : ℝ)) * xStar ^ (-((d + 1 : ℕ) : ℤ)) * (x - a) ^ (d + 1)| =
        ((x - a) / xStar) ^ (d + 1) / ((d + 1 : ℕ) : ℝ) := by
      rw [abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos (by positivity : (0 : ℝ) < ((d + 1 : ℕ) : ℝ)),
        abs_of_pos (zpow_pos (lt_of_lt_of_le ha_pos hxStar_ge) _),
        abs_of_nonneg (pow_nonneg (by linarith) _),
        zpow_neg, zpow_natCast, div_pow]
      ring
    rw [habs_eq, zpow_neg, zpow_natCast, ← inv_pow, ← one_div]
    gcongr

/-- **Equation (14)–(15) (right half-segment)** (Section 3.1.2, lines 620–628):
on `[3 * 2^{-i-2}, 2^{-i}]`, expanding `log x` around `a = 2^{-i}` gives
`|log x - P_d(x)| ≤ 2^{-(d+1)} / (d + 1)` (in fact `≤ 3^{-(d+1)} / (d + 1)`). -/
public theorem log_segment_right_error_le (i d : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (3 * (2 : ℝ) ^ (-(i : ℤ) - 2)) ((2 : ℝ) ^ (-(i : ℤ)))) :
    |Real.log x - (logTaylorPoly d ((2 : ℝ) ^ (-(i : ℤ)))).eval x| ≤
      (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ)) / ((d + 1 : ℕ) : ℝ) := by
  set a : ℝ := (2 : ℝ) ^ (-(i : ℤ))
  have ha_pos : 0 < a := by positivity
  have hlo_pos : 0 < 3 * (2 : ℝ) ^ (-(i : ℤ) - 2) := by positivity
  have hx_pos : 0 < x := lt_of_lt_of_le hlo_pos hx.1
  by_cases hxa : a = x
  · subst hxa
    have heval : (logTaylorPoly d a).eval a = Real.log a := by
      unfold logTaylorPoly
      rw [eval_add, eval_C, ← Polynomial.coe_evalRingHom, map_sum]
      have h0 : (∑ k ∈ Finset.Icc 1 d,
          (Polynomial.evalRingHom a)
            (C ((-1 : ℝ) ^ (k - 1) / (k : ℝ) * a ^ (-(k : ℤ))) * (X - C a) ^ k)) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk1 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
        simp [zero_pow hk1]
      rw [h0, add_zero]
    rw [heval, sub_self, abs_zero]
    positivity
  · rcases log_taylor_remainder ha_pos hx_pos hxa d with ⟨xStar, hxStar, hrem⟩
    rw [hrem]
    have hxa_le : x ≤ a := hx.2
    rw [Set.uIoo_of_ge hxa_le] at hxStar
    have hxStar_ge : 3 * (2 : ℝ) ^ (-(i : ℤ) - 2) ≤ xStar := le_trans hx.1 hxStar.1.le
    have hdiff_le : a - x ≤ (2 : ℝ) ^ (-(i : ℤ) - 2) := by
      have ha4 : a = 4 * (2 : ℝ) ^ (-(i : ℤ) - 2) := by
        simp only [a, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring
      linarith [hx.1]
    have hratio : (a - x) / xStar ≤ 1 / 2 := by
      rw [div_le_iff₀ (lt_of_lt_of_le hlo_pos hxStar_ge)]
      linarith
    have hratio_nn : 0 ≤ (a - x) / xStar :=
      div_nonneg (by linarith) (lt_of_lt_of_le hlo_pos hxStar_ge).le
    have habs_eq :
        |((-1 : ℝ) ^ d / ((d + 1 : ℕ) : ℝ)) * xStar ^ (-((d + 1 : ℕ) : ℤ)) * (x - a) ^ (d + 1)| =
        ((a - x) / xStar) ^ (d + 1) / ((d + 1 : ℕ) : ℝ) := by
      rw [abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos (by positivity : (0 : ℝ) < ((d + 1 : ℕ) : ℝ)),
        abs_of_pos (zpow_pos (lt_of_lt_of_le hlo_pos hxStar_ge) _),
        abs_pow, show |x - a| = a - x by rw [abs_sub_comm, abs_of_nonneg (by linarith)],
        zpow_neg, zpow_natCast, div_pow]
      ring
    rw [habs_eq, zpow_neg, zpow_natCast, ← inv_pow, ← one_div]
    gcongr

/-- **Equation (17)** (Section 3.1.2, line 638): exact two-sided Riemann-sum bounds on
`logNorm n = √(∑_{x=1}^{2^n-1} (log(2^{-n} x))^2)`:
`√(2 N - (log N)^2 - 2 log N - 2) ≤ logNorm n ≤ √(2 N + (log N)^2)`. -/
public theorem logNorm_bounds {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt (2 * (2 ^ n : ℝ) - (Real.log (2 ^ n : ℝ)) ^ 2 - 2 * Real.log (2 ^ n : ℝ) - 2) ≤
      logNorm n ∧
    logNorm n ≤ Real.sqrt (2 * (2 ^ n : ℝ) + (Real.log (2 ^ n : ℝ)) ^ 2) := by
  set N : ℕ := 2 ^ n
  have hNge2 : 2 ≤ N := calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hterm_eq : ∀ k : ℕ, (Real.log ((2 : ℝ) ^ (-(n : ℤ)) * (k : ℝ))) ^ 2 =
      (Real.log ((k : ℝ) / (N : ℝ))) ^ 2 := fun k ↦ by
    congr 2; rw [zpow_neg, zpow_natCast, div_eq_inv_mul]; simp [N]
  have hsum_eq : (∑ k ∈ Finset.Ico 1 N, (Real.log ((2 : ℝ) ^ (-(n : ℤ)) * (k : ℝ))) ^ 2) =
      ∑ k ∈ Finset.Ico 1 N, (Real.log ((k : ℝ) / (N : ℝ))) ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ hterm_eq k
  -- Exact antiderivative `F(t) = t * ((log t)^2 - 2 log t + 2)` of `(log t)^2` on `(0, ∞)`
  have hint_log2 : ∫ t in ((1 : ℝ) / (N : ℝ))..(1 : ℝ), (Real.log t) ^ 2 =
      2 - ((Real.log (N : ℝ)) ^ 2 + 2 * Real.log (N : ℝ) + 2) / (N : ℝ) := by
    let F : ℝ → ℝ := fun t ↦ t * ((Real.log t) ^ 2 - 2 * Real.log t + 2)
    have hlo : (1 : ℝ) / (N : ℝ) ≤ 1 := by rw [div_le_one hNpos]; exact hNge1
    have hderiv : ∀ t ∈ Set.uIcc ((1 : ℝ) / (N : ℝ)) (1 : ℝ),
        HasDerivAt F ((Real.log t) ^ 2) t := by
      intro t ht
      rw [Set.uIcc_of_le hlo] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht.1
      have hlog := Real.hasDerivAt_log ht_pos.ne'
      have h1 : HasDerivAt (fun s ↦ (Real.log s) ^ 2 - 2 * Real.log s + 2)
          (2 * Real.log t * t⁻¹ - 2 * t⁻¹) t := by
        have hsq : HasDerivAt (fun s ↦ (Real.log s) ^ 2) (2 * Real.log t * t⁻¹) t := by
          simpa [pow_one] using hlog.fun_pow 2
        have hlin : HasDerivAt (fun s ↦ 2 * Real.log s) (2 * t⁻¹) t := hlog.const_mul 2
        simpa using (hsq.sub hlin).add_const 2
      have hmul : HasDerivAt F (1 * ((Real.log t) ^ 2 - 2 * Real.log t + 2) +
          t * (2 * Real.log t * t⁻¹ - 2 * t⁻¹)) t :=
        (hasDerivAt_id t).fun_mul h1
      have hsimp : 1 * ((Real.log t) ^ 2 - 2 * Real.log t + 2) +
          t * (2 * Real.log t * t⁻¹ - 2 * t⁻¹) = (Real.log t) ^ 2 := by
        field_simp [ht_pos.ne']; ring
      rwa [hsimp] at hmul
    have hint : IntervalIntegrable (fun t : ℝ ↦ (Real.log t) ^ 2) volume ((1 : ℝ) / (N : ℝ)) 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hlo]
      have hlog_c : ContinuousOn Real.log (Set.Icc ((1 : ℝ) / (N : ℝ)) 1) :=
        ContinuousOn.log continuousOn_id fun t ht ↦ (lt_of_lt_of_le (by positivity) ht.1).ne'
      exact hlog_c.pow 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [F, Real.log_one, zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero, zero_add,
      one_mul, one_div, Real.log_inv]
    ring
  -- `t ↦ (log t)^2` is antitone on `(0, 1]`
  have hanti : AntitoneOn (fun t : ℝ ↦ (Real.log t) ^ 2) (Set.Ioc 0 1) := by
    intro x hx y hy hxy
    have hlog_le : Real.log x ≤ Real.log y := Real.log_le_log hx.1 hxy
    have hlog_y : Real.log y ≤ 0 := Real.log_nonpos hy.1.le hy.2
    nlinarith
  have htele :
      (∑ k ∈ Finset.Ico 1 N,
        ∫ t in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)), (Real.log t) ^ 2) =
      ∫ t in ((1 : ℝ) / (N : ℝ))..(1 : ℝ), (Real.log t) ^ 2 := by
    have hshift :
        (∑ k ∈ Finset.Ico 1 N,
          ∫ t in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)), (Real.log t) ^ 2) =
        ∑ j ∈ Finset.range (N - 1),
          ∫ t in (((j + 1 : ℕ) : ℝ) / (N : ℝ))..(((j + 2 : ℕ) : ℝ) / (N : ℝ)),
            (Real.log t) ^ 2 := by
      refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Ico] at hk₁ hk₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        refine ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; rw [Finset.mem_Ico] at hk
        have h1 : k - 1 + 1 = k := by omega
        have h2 : k - 1 + 2 = k + 1 := by omega
        rw [h1, h2]
    rw [hshift]
    have hcomb := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (a := fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) / (N : ℝ))
      (f := fun t : ℝ ↦ (Real.log t) ^ 2) (n := N - 1) (fun j _ ↦ by
        refine ContinuousOn.intervalIntegrable ?_
        have hle : ((j + 1 : ℕ) : ℝ) / (N : ℝ) ≤ ((j + 2 : ℕ) : ℝ) / (N : ℝ) := by
          gcongr; norm_num
        rw [Set.uIcc_of_le hle]
        have hlog_c : ContinuousOn Real.log
            (Set.Icc (((j + 1 : ℕ) : ℝ) / (N : ℝ)) (((j + 2 : ℕ) : ℝ) / (N : ℝ))) :=
          ContinuousOn.log continuousOn_id fun t ht ↦ (lt_of_lt_of_le (by positivity) ht.1).ne'
        exact hlog_c.pow 2)
    have htop : (((N - 1 : ℕ) : ℝ) + 1) / (N : ℝ) = 1 := by
      rw [← Nat.cast_add_one, show N - 1 + 1 = N by omega, div_self hNpos.ne']
    simpa [htop, add_assoc, one_add_one_eq_two] using hcomb
  -- Lower bound: `(log(k/N))^2 / N ≥ ∫_{k/N}^{(k+1)/N} (log t)^2 dt`
  have hlower_sum : 2 * (N : ℝ) - (Real.log (N : ℝ)) ^ 2 - 2 * Real.log (N : ℝ) - 2 ≤
      ∑ k ∈ Finset.Ico 1 N, (Real.log ((k : ℝ) / (N : ℝ))) ^ 2 := by
    have hstep : ∀ k ∈ Finset.Ico 1 N,
        ∫ t in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)), (Real.log t) ^ 2 ≤
          (Real.log ((k : ℝ) / (N : ℝ))) ^ 2 * (1 / (N : ℝ)) := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      have hlo : (k : ℝ) / (N : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ) := by
        gcongr; exact_mod_cast Nat.le_succ k
      have hk_pos : (0 : ℝ) < (k : ℝ) / (N : ℝ) :=
        div_pos (by exact_mod_cast (by omega : 0 < k)) hNpos
      have hk1_le : ((k + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 := by
        rw [div_le_one hNpos]; exact_mod_cast hk.2
      have hconst : (Real.log ((k : ℝ) / (N : ℝ))) ^ 2 * (1 / (N : ℝ)) =
          ∫ _t in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)),
            (Real.log ((k : ℝ) / (N : ℝ))) ^ 2 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        have hlen : ((k + 1 : ℕ) : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
          push_cast; field_simp [hNpos.ne']; ring
        rw [hlen, mul_comm]
      rw [hconst]
      refine intervalIntegral.integral_mono_on hlo ?_ intervalIntegrable_const fun t ht ↦ ?_
      · refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hlo]
        have hlog_c : ContinuousOn Real.log
            (Set.Icc ((k : ℝ) / (N : ℝ)) (((k + 1 : ℕ) : ℝ) / (N : ℝ))) :=
          ContinuousOn.log continuousOn_id fun t ht ↦ (lt_of_lt_of_le hk_pos ht.1).ne'
        exact hlog_c.pow 2
      · exact hanti ⟨hk_pos, le_trans hlo hk1_le⟩ ⟨lt_of_lt_of_le hk_pos ht.1, le_trans ht.2 hk1_le⟩
          ht.1
    have hsum_ge := Finset.sum_le_sum hstep
    rw [← Finset.sum_mul, htele, hint_log2] at hsum_ge
    have hmul := mul_le_mul_of_nonneg_right hsum_ge hNpos.le
    have hcancel : (1 / (N : ℝ)) * (N : ℝ) = 1 := by field_simp [hNpos.ne']
    have h1 : (2 - ((Real.log (N : ℝ)) ^ 2 + 2 * Real.log (N : ℝ) + 2) / (N : ℝ)) * (N : ℝ) =
        2 * (N : ℝ) - (Real.log (N : ℝ)) ^ 2 - 2 * Real.log (N : ℝ) - 2 := by
      field_simp [hNpos.ne']; ring
    rw [h1, mul_assoc, hcancel, mul_one] at hmul
    exact hmul
  -- Upper bound: `∑_{k=2}^{N-1} (log(k/N))^2 ≤ N * ∫_{1/N}^1 (log t)^2 dt ≤ 2N`
  have hupper_sum : ∑ k ∈ Finset.Ico 1 N, (Real.log ((k : ℝ) / (N : ℝ))) ^ 2 ≤
      2 * (N : ℝ) + (Real.log (N : ℝ)) ^ 2 := by
    have hstep : ∀ k ∈ Finset.Ico 1 N,
        (Real.log (((k + 1 : ℕ) : ℝ) / (N : ℝ))) ^ 2 * (1 / (N : ℝ)) ≤
          ∫ t in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)), (Real.log t) ^ 2 := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      have hlo : (k : ℝ) / (N : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ) := by
        gcongr; exact_mod_cast Nat.le_succ k
      have hk_pos : (0 : ℝ) < (k : ℝ) / (N : ℝ) :=
        div_pos (by exact_mod_cast (by omega : 0 < k)) hNpos
      have hk1_le : ((k + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 := by
        rw [div_le_one hNpos]; exact_mod_cast hk.2
      have hconst : (Real.log (((k + 1 : ℕ) : ℝ) / (N : ℝ))) ^ 2 * (1 / (N : ℝ)) =
          ∫ _t in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)),
            (Real.log (((k + 1 : ℕ) : ℝ) / (N : ℝ))) ^ 2 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        have hlen : ((k + 1 : ℕ) : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
          push_cast; field_simp [hNpos.ne']; ring
        rw [hlen, mul_comm]
      rw [hconst]
      refine intervalIntegral.integral_mono_on hlo intervalIntegrable_const ?_ fun t ht ↦ ?_
      · refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hlo]
        have hlog_c : ContinuousOn Real.log
            (Set.Icc ((k : ℝ) / (N : ℝ)) (((k + 1 : ℕ) : ℝ) / (N : ℝ))) :=
          ContinuousOn.log continuousOn_id fun t ht ↦ (lt_of_lt_of_le hk_pos ht.1).ne'
        exact hlog_c.pow 2
      · exact hanti ⟨lt_of_lt_of_le hk_pos ht.1, le_trans ht.2 hk1_le⟩
          ⟨lt_of_lt_of_le hk_pos hlo, hk1_le⟩ ht.2
    have hsum_le := Finset.sum_le_sum hstep
    rw [← Finset.sum_mul, htele, hint_log2] at hsum_le
    have hmul := mul_le_mul_of_nonneg_right hsum_le hNpos.le
    have hcancel : (1 / (N : ℝ)) * (N : ℝ) = 1 := by field_simp [hNpos.ne']
    rw [mul_assoc, hcancel, mul_one] at hmul
    have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hNge1
    have hshift :
        (∑ k ∈ Finset.Ico 1 N, (Real.log ((k : ℝ) / (N : ℝ))) ^ 2) =
        (Real.log (N : ℝ)) ^ 2 +
          ∑ k ∈ Finset.Ico 1 N, (Real.log (((k + 1 : ℕ) : ℝ) / (N : ℝ))) ^ 2 := by
      have h1 : Finset.Ico 1 N = insert 1 (Finset.Ico 2 N) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have h2 : ∑ k ∈ Finset.Ico 1 N, (Real.log (((k + 1 : ℕ) : ℝ) / (N : ℝ))) ^ 2 =
          ∑ k ∈ Finset.Ico 2 (N + 1), (Real.log ((k : ℝ) / (N : ℝ))) ^ 2 := by
        refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
        · intro k₁ _ k₂ _ h; omega
        · intro j hj; rw [Finset.mem_Ico] at hj
          refine ⟨j - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k _; rfl
      have h3 : Finset.Ico 2 (N + 1) = insert N (Finset.Ico 2 N) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      conv_lhs => rw [h1, Finset.sum_insert (by simp)]
      conv_rhs => rw [h2, h3, Finset.sum_insert (by simp)]
      simp only [Nat.cast_one, one_div, Real.log_inv, neg_sq, div_self hNpos.ne', Real.log_one,
        zero_pow (by norm_num : 2 ≠ 0), zero_add]
    rw [hshift]
    have h2N : (2 - ((Real.log (N : ℝ)) ^ 2 + 2 * Real.log (N : ℝ) + 2) / (N : ℝ)) * (N : ℝ) ≤
        2 * (N : ℝ) := by
      have hfrac_nn : 0 ≤ ((Real.log (N : ℝ)) ^ 2 + 2 * Real.log (N : ℝ) + 2) / (N : ℝ) := by
        positivity
      nlinarith
    linarith
  have hNcast : (N : ℝ) = (2 ^ n : ℝ) := by simp [N]
  rw [hNcast] at hsum_eq hlower_sum hupper_sum
  constructor
  · unfold logNorm; rw [hsum_eq]; exact Real.sqrt_le_sqrt hlower_sum
  · unfold logNorm; rw [hsum_eq]; exact Real.sqrt_le_sqrt hupper_sum

/-- For all `n ≥ 2`, `|log(2^{-n})| < logNorm n` (verifying `|log 2^{-n}| / 𝒩 < 1`, line 630). -/
public theorem abs_log_two_pow_neg_lt_logNorm {n : ℕ} (hn : 2 ≤ n) :
    |Real.log ((2 : ℝ) ^ (-(n : ℤ)))| < logNorm n := by
  have hlog_eq : |Real.log ((2 : ℝ) ^ (-(n : ℤ)))| = (n : ℝ) * Real.log 2 := by
    rw [Real.log_zpow, Int.cast_neg, Int.cast_natCast, neg_mul, abs_neg,
      abs_of_pos (mul_pos (by positivity) (Real.log_pos (by norm_num)))]
  rw [hlog_eq]
  unfold logNorm
  rw [Real.lt_sqrt (by positivity)]
  have h2n_ge4 : 4 ≤ 2 ^ n := calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.Ico 1 (2 ^ n) := by
    intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [Finset.mem_Ico]; rcases hk with rfl | rfl <;> omega
  have hsum_ge := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun k : ℕ ↦ (Real.log ((2 : ℝ) ^ (-(n : ℤ)) * (k : ℝ))) ^ 2) hsub
    (fun _ _ _ ↦ sq_nonneg _)
  rw [Finset.sum_pair (by norm_num)] at hsum_ge
  have h1 : (Real.log ((2 : ℝ) ^ (-(n : ℤ)) * (1 : ℝ))) ^ 2 = ((n : ℝ) * Real.log 2) ^ 2 := by
    rw [mul_one, Real.log_zpow]; push_cast; ring
  have h2 : 0 < (Real.log ((2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ))) ^ 2 := by
    have hmul : (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) = (2 : ℝ) ^ (1 - (n : ℤ)) := by
      conv_lhs => rhs; rw [← zpow_one (2 : ℝ)]
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
    rw [hmul, Real.log_zpow]
    have hne : ((1 - (n : ℤ) : ℤ) : ℝ) * Real.log 2 ≠ 0 := by
      have h1 : ((1 - (n : ℤ) : ℤ) : ℝ) ≠ 0 := by
        push_cast; linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]
      exact mul_ne_zero h1 (Real.log_pos (by norm_num)).ne'
    exact sq_pos_of_ne_zero hne
  simp only [Nat.cast_one, Nat.cast_ofNat] at hsum_ge
  linarith

/-- **Case-1 Sharp Repair of Equation (16)** (Section 3.1.2, lines 630–633):
valid for ALL `n ≥ 2` and ALL `d : ℕ`: dividing Eq. (15) by `logNorm n > n * ln 2` gives
`|log x / 𝒩 - P_d(x) / 𝒩| ≤ 1 / (n * (d + 1) * ln 2) * 2^{-(d+1)}` on both halves of
`[2^{-i-1}, 2^{-i}]`. -/
public theorem log_piecewise_error_le_sharp {n : ℕ} (hn : 2 ≤ n) (i d : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc ((2 : ℝ) ^ (-(i : ℤ) - 1)) ((2 : ℝ) ^ (-(i : ℤ)))) :
    let a : ℝ := if x ≤ 3 * (2 : ℝ) ^ (-(i : ℤ) - 2) then (2 : ℝ) ^ (-(i : ℤ) - 1)
                 else (2 : ℝ) ^ (-(i : ℤ))
    |Real.log x / logNorm n - (logTaylorPoly d a).eval x / logNorm n| ≤
      (1 / ((n : ℝ) * ((d + 1 : ℕ) : ℝ) * Real.log 2)) * (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ)) := by
  intro a
  have hnlog_pos : 0 < (n : ℝ) * Real.log 2 := mul_pos (by positivity) (Real.log_pos (by norm_num))
  have hN_gt : (n : ℝ) * Real.log 2 < logNorm n := by
    have h := abs_log_two_pow_neg_lt_logNorm hn
    rwa [Real.log_zpow, Int.cast_neg, Int.cast_natCast, neg_mul, abs_neg,
      abs_of_pos hnlog_pos] at h
  have hN_pos : 0 < logNorm n := lt_trans hnlog_pos hN_gt
  have herr : |Real.log x - (logTaylorPoly d a).eval x| ≤
      (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ)) / ((d + 1 : ℕ) : ℝ) := by
    by_cases hle : x ≤ 3 * (2 : ℝ) ^ (-(i : ℤ) - 2)
    · have ha : a = (2 : ℝ) ^ (-(i : ℤ) - 1) := by simp [a, hle]
      rw [ha]
      exact log_segment_left_error_le i d ⟨hx.1, hle⟩
    · have ha : a = (2 : ℝ) ^ (-(i : ℤ)) := by simp [a, hle]
      rw [ha]
      exact log_segment_right_error_le i d ⟨le_of_not_ge hle, hx.2⟩
  rw [← sub_div, abs_div, abs_of_pos hN_pos]
  calc |Real.log x - (logTaylorPoly d a).eval x| / logNorm n
      ≤ ((2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ)) / ((d + 1 : ℕ) : ℝ)) / logNorm n := by gcongr
    _ ≤ ((2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ)) / ((d + 1 : ℕ) : ℝ)) / ((n : ℝ) * Real.log 2) := by
        gcongr
    _ = (1 / ((n : ℝ) * ((d + 1 : ℕ) : ℝ) * Real.log 2)) * (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ)) := by
        ring

/-- **Case-1 Counterexample to Literal Equation (16)** (Section 3.1.2, line 632):
at `n = 2`, `d = 0`, `x = 3/4 ∈ [1/2, 3/4]` (left half-segment with `i = 0`, center `a = 1/2`),
`|log(3/4) / 𝒩 - P_0(3/4) / 𝒩| > 1 / (2 * (0 + 1)) * 2^{-2} = 1/8`. -/
public theorem log_piecewise_error_counterexample_n2 :
    (1 / ((2 : ℝ) * ((0 + 1 : ℕ) : ℝ))) * (2 : ℝ) ^ (-((0 + 2 : ℕ) : ℤ)) <
      |Real.log (3 / 4 : ℝ) / logNorm 2 -
        (logTaylorPoly 0 ((2 : ℝ) ^ (-(0 : ℤ) - 1))).eval (3 / 4 : ℝ) / logNorm 2| := by
  have hlog2_lt : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog43_lt : Real.log (4 / 3 : ℝ) < 1 / 3 := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
    have hne : (4 / 3 : ℝ) ≠ 1 := by norm_num
    have hlt := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3) hne
    linarith
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN2_lt : logNorm 2 < 2 := by
    unfold logNorm
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)]
    have hsum : (∑ x ∈ Finset.Ico (1 : ℕ) (2 ^ 2),
          (Real.log ((2 : ℝ) ^ (-((2 : ℕ) : ℤ)) * (x : ℝ))) ^ 2) =
        (Real.log (1 / 4 : ℝ)) ^ 2 + (Real.log (1 / 2 : ℝ)) ^ 2 + (Real.log (3 / 4 : ℝ)) ^ 2 := by
      have hico : Finset.Ico (1 : ℕ) (2 ^ 2) = {1, 2, 3} := by decide
      rw [hico, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      norm_num; ring
    rw [hsum]
    have h1 : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
      rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]; ring
    have h2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    have h3 : Real.log (3 / 4 : ℝ) = -Real.log (4 / 3 : ℝ) := by
      rw [show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv]
    rw [h1, h2, h3]
    nlinarith
  have hN2_pos : 0 < logNorm 2 := lt_trans (by positivity : (0 : ℝ) < (2 : ℝ) * Real.log 2) (by
    have h := abs_log_two_pow_neg_lt_logNorm (n := 2) le_rfl
    rwa [Real.log_zpow, Int.cast_neg, Int.cast_natCast, Nat.cast_ofNat, neg_mul, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.log 2)] at h)
  have hP0 : (logTaylorPoly 0 ((2 : ℝ) ^ (-(0 : ℤ) - 1))).eval (3 / 4 : ℝ) =
      Real.log (1 / 2 : ℝ) := by
    unfold logTaylorPoly
    simp
  rw [hP0, ← sub_div, abs_div, abs_of_pos hN2_pos]
  have hdiff : Real.log (3 / 4 : ℝ) - Real.log (1 / 2 : ℝ) = Real.log (3 / 2 : ℝ) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  rw [hdiff, abs_of_pos (Real.log_pos (by norm_num))]
  -- Show `log(3/2) > 1/3` (since `1 - (2/3) = 1/3 < log(3/2)`)
  have hlog32_gt : (1 / 3 : ℝ) < Real.log (3 / 2 : ℝ) := by
    have h1 := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num)
    have h2 : Real.log (2 / 3 : ℝ) = -Real.log (3 / 2 : ℝ) := by
      rw [show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    linarith
  have hlhs : (1 / ((2 : ℝ) * ((0 + 1 : ℕ) : ℝ))) * (2 : ℝ) ^ (-((0 + 2 : ℕ) : ℤ)) = 1 / 8 := by
    norm_num
  rw [hlhs, lt_div_iff₀ hN2_pos]
  linarith

/-- **Literal Equation (16) for `n ≥ 7`** (Section 3.1.2, line 632):
for all `n ≥ 7`, `2 * n ≤ logNorm n`, so literal Eq. (16) holds verbatim:
`|log x / 𝒩 - P_d(x) / 𝒩| ≤ 1 / (n * (d + 1)) * 2^{-(d + 2)}`. -/
public theorem log_piecewise_error_le_of_ge_seven {n : ℕ} (hn : 7 ≤ n) (i d : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc ((2 : ℝ) ^ (-(i : ℤ) - 1)) ((2 : ℝ) ^ (-(i : ℤ)))) :
    let a : ℝ := if x ≤ 3 * (2 : ℝ) ^ (-(i : ℤ) - 2) then (2 : ℝ) ^ (-(i : ℤ) - 1)
                 else (2 : ℝ) ^ (-(i : ℤ))
    |Real.log x / logNorm n - (logTaylorPoly d a).eval x / logNorm n| ≤
      (1 / ((n : ℝ) * ((d + 1 : ℕ) : ℝ))) * (2 : ℝ) ^ (-((d + 2 : ℕ) : ℤ)) := by
  intro a
  -- First prove `2 * n ≤ logNorm n` for `n ≥ 7` via `logNorm_bounds`
  have h2n_le : 2 * (n : ℝ) ≤ logNorm n := by
    have hlo := (logNorm_bounds (by omega : 1 ≤ n)).1
    have hlog2_lt : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogN : Real.log (2 ^ n : ℝ) = (n : ℝ) * Real.log 2 := by rw [Real.log_pow]
    have h2pow_ge : ∀ m : ℕ, 7 ≤ m → 9 * m ^ 2 + 4 * m + 4 ≤ 4 * 2 ^ m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have hpow : 4 * 2 ^ (k + 1) = 2 * (4 * 2 ^ k) := by rw [pow_succ']; ring
        have hstep : 9 * (k + 1) ^ 2 + 4 * (k + 1) + 4 ≤ 2 * (9 * k ^ 2 + 4 * k + 4) := by
          nlinarith
        omega
    have hge_real : (4 * (n : ℝ) ^ 2) ≤
        2 * (2 ^ n : ℝ) - (Real.log (2 ^ n : ℝ)) ^ 2 - 2 * Real.log (2 ^ n : ℝ) - 2 := by
      rw [hlogN]
      have h1 : (9 * (n : ℝ) ^ 2 + 4 * (n : ℝ) + 4) ≤ 4 * (2 ^ n : ℝ) := by
        exact_mod_cast h2pow_ge n hn
      have hlog2_sq : (Real.log 2) ^ 2 ≤ 1 / 2 := by nlinarith
      have h2 : ((n : ℝ) * Real.log 2) ^ 2 ≤ (1 / 2 : ℝ) * (n : ℝ) ^ 2 := by
        rw [mul_pow]
        nlinarith [sq_nonneg (n : ℝ)]
      have h3 : 2 * ((n : ℝ) * Real.log 2) ≤ 2 * (n : ℝ) := by nlinarith
      linarith
    have hsqrt_ge : 2 * (n : ℝ) ≤
        Real.sqrt (2 * (2 ^ n : ℝ) - (Real.log (2 ^ n : ℝ)) ^ 2 -
          2 * Real.log (2 ^ n : ℝ) - 2) := by
      rw [Real.le_sqrt (by positivity) (by linarith [sq_nonneg (n : ℝ)])]
      nlinarith
    exact le_trans hsqrt_ge hlo
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hN_pos : 0 < logNorm n := lt_of_lt_of_le h2n_pos h2n_le
  have herr : |Real.log x - (logTaylorPoly d a).eval x| ≤
      (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ)) / ((d + 1 : ℕ) : ℝ) := by
    by_cases hle : x ≤ 3 * (2 : ℝ) ^ (-(i : ℤ) - 2)
    · have ha : a = (2 : ℝ) ^ (-(i : ℤ) - 1) := by simp [a, hle]
      rw [ha]; exact log_segment_left_error_le i d ⟨hx.1, hle⟩
    · have ha : a = (2 : ℝ) ^ (-(i : ℤ)) := by simp [a, hle]
      rw [ha]; exact log_segment_right_error_le i d ⟨le_of_not_ge hle, hx.2⟩
  rw [← sub_div, abs_div, abs_of_pos hN_pos]
  calc |Real.log x - (logTaylorPoly d a).eval x| / logNorm n
      ≤ ((2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ)) / ((d + 1 : ℕ) : ℝ)) / logNorm n := by gcongr
    _ ≤ ((2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ)) / ((d + 1 : ℕ) : ℝ)) / (2 * (n : ℝ)) := by gcongr
    _ = (1 / ((n : ℝ) * ((d + 1 : ℕ) : ℝ))) * (2 : ℝ) ^ (-((d + 2 : ℕ) : ℤ)) := by
        have hpow : (2 : ℝ) ^ (-((d + 2 : ℕ) : ℤ)) = (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ)) / 2 := by
          rw [show -((d + 2 : ℕ) : ℤ) = -((d + 1 : ℕ) : ℤ) - 1 by push_cast; ring,
            zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0), div_eq_mul_inv]
        rw [hpow]; ring

/-- Exact degree-1 linear polynomial interpolating any two values `y₀, y₁` at `x = 0` and
`x = 2^{-n}` on `[0, 2^{-n+1})`, yielding `S = 2n - 1` total segments (Section 3.1.2, line 634). -/
public theorem log_small_segment_exact (n : ℕ) (y₀ y₁ : ℝ) :
    ∃ p : ℝ[X], p.natDegree ≤ 1 ∧ p.eval 0 = y₀ ∧ p.eval ((2 : ℝ) ^ (-(n : ℤ))) = y₁ := by
  let p : ℝ[X] := Polynomial.C y₀ + Polynomial.C ((y₁ - y₀) * (2 : ℝ) ^ n) * X
  refine ⟨p, ?_, by simp [p], ?_⟩
  · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  · simp only [p, eval_add, eval_mul, eval_C, eval_X]
    have hcancel : (2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℤ)) = 1 := by
      rw [zpow_neg, zpow_natCast]
      exact mul_inv_cancel₀ (by positivity)
    calc y₀ + (y₁ - y₀) * (2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℤ))
        = y₀ + (y₁ - y₀) * ((2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℤ))) := by ring
      _ = y₁ := by rw [hcancel]; ring

/-- **Table 1 rows 1–2 Toffoli scaling** (Section 3.1.1 line 604 & Section 3.1.2 line 640):
for `S = n + 1` (resp. `S = 2n - 1`) segments with `n ≥ 1`, `lMax ≤ n`, `d ≥ 1`,
the state-preparation Toffoli cost scales as `O(A * d * max(n, b))`, explicitly
`statePrepToffoliCost A n d S lMax b ≤ 70 * A * (d * max n b)` whenever `S ≤ 2 * n`. -/
public theorem nearlyAnalytic_toffoli_cost_bound {A n d S lMax b : ℕ}
    (hd : 1 ≤ d) (hS : 1 ≤ S) (hlMax : lMax ≤ n) (hSn : S ≤ 2 * n) :
    statePrepToffoliCost A n d S lMax b ≤ 70 * A * (d * max n b) := by
  simpa using statePrepToffoliCost_linear_segments (c := 2) hd hS (by omega) hlMax hSn

end Papers.arxiv_2409_07332
