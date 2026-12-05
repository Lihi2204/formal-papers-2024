module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Yurko, "Global Solution of the
   Inverse Spectral Problem for Differential Operators on a Finite Interval with Complex
   Weights", arXiv:2402.05697 (v1), https://arxiv.org/abs/2402.05697. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05697.CanonicalSolutions
public import TauCeti.Analysis.Complex.Conformal.Rouche
public import TauCeti.Analysis.Meromorphic.PrincipalPart
public import TauCeti.Analysis.Contour.Residue.Basic

import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Analytic.ZeroCount
import TauCeti.Analysis.Contour.Residue.PrincipalPart
import TauCeti.Analysis.Contour.Residue.Quotient
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Residue.Theorem

/-!
# Complex Contour, Rouché Perturbation, and Principal-Part Tools

This module develops the complex-analytic contour, Rouché perturbation, principal-part, and
meromorphic Cauchy-residue infrastructure used in the spectral-asymptotics and main-equation
derivations of V. A. Yurko, *"Global Solution of the Inverse Spectral Problem for Differential
Operators on a Finite Interval with Complex Weights"* (`arXiv:2402.05697v1`).

## Main declarations

* `existsUnique_simple_zero_of_rouche_ball`: quantitative Rouché perturbation locator showing
  that a small holomorphic perturbation of an analytic function with a unique simple zero on a
  closed disc possesses a unique zero in the open disc, which is also simple.
* `expZeroLowerConst`, `exp_sub_const_simple_zero_lower_bound`: uniform quantitative lower bound
  for `‖Complex.exp (α * z) - A‖` on small circles around roots of `Complex.exp (α * z) = A`.
* `meromPrincipalPoly`, `coeff_zero_meromPrincipalPoly`, `natDegree_meromPrincipalPoly_le`,
  `exists_analyticAt_sub_meromPrincipalPoly`, `simple_pole_principalPart`: finite principal-part
  polynomial of a quotient `N / D` of entire functions and its simple-pole evaluation.
* `circleIntegral_div_entire_eq_sum_residues`, `circleIntegral_div_entire_eq_sum_simple_residues`:
  circle-integral residue formulas for quotients of entire functions.
* `weylM_circle_mittagLeffler_remainder`, `weylM_circle_mittagLeffler_remainder_of_simple`:
  decomposition of the Weyl function `M(λ) = Δ₀(λ) / Δ(λ)` on a circle-free disc into its finite
  sum of principal parts plus a holomorphic remainder (Eq. (2.8)).
* `cauchyIntegral_div_sub_circle`, `meromorphicCauchy_div_circle`,
  `meromorphicCauchy_div_circle_of_simple`: Cauchy integral formulas on `C(0, R)` for holomorphic
  functions and for meromorphic integrands `g(μ) / (D(μ) (μ - λ))`.

## Source correspondence

* `main.tex` (`arXiv:2402.05697v1`), lines 206–214 (Eq. (2.6)):
  Rouché localization of simple eigenvalues from the leading exponential asymptotics of $\Delta$.
* `main.tex` (`arXiv:2402.05697v1`), lines 240–248 (Eq. (2.8)):
  principal-part decomposition of the Weyl function $M(\lambda)$ around eigenvalues in a disc.
* `main.tex` (`arXiv:2402.05697v1`), lines 411–459 (Theorem 3.2):
  Cauchy and residue contour-integral identities along circles avoiding the spectrum.
-/

public section

noncomputable section

open Complex Filter Metric Polynomial Set Topology

namespace Papers.arxiv_2402_05697

/-! ### Part 1: Rouché Perturbation Locator and Exponential Simple-Zero Lower Bound -/

/-- **Rouché perturbation locator for a simple zero on a disc.**
If `f` and `g` are analytic on `Metric.closedBall c r` (`0 < r`), `f` has a unique zero `c` in
`Metric.closedBall c r` which is simple (`deriv f c ≠ 0`), and `‖g z‖ < ‖f z‖` on
`Metric.sphere c r`, then:
1. The total zero multiplicity of `f + g` in `Metric.ball c r` is `1`;
2. There exists a unique `w ∈ Metric.ball c r` with `f w + g w = 0`, and `deriv (f + g) w ≠ 0`. -/
theorem existsUnique_simple_zero_of_rouche_ball {f g : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hf : AnalyticOnNhd ℂ f (Metric.closedBall c r))
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall c r))
    (hfc : f c = 0) (hf'c : deriv f c ≠ 0)
    (hf_uniq : ∀ z ∈ Metric.closedBall c r, f z = 0 → z = c)
    (hs : ∀ z ∈ Metric.sphere c r, ‖g z‖ < ‖f z‖) :
    (∑ᶠ z ∈ Metric.ball c r, analyticOrderNatAt (fun z ↦ f z + g z) z) = 1 ∧
      ∃ w ∈ Metric.ball c r, (f w + g w = 0 ∧ deriv (fun z ↦ f z + g z) w ≠ 0) ∧
        ∀ w' ∈ Metric.ball c r, f w' + g w' = 0 → w' = w := by
  let h : ℂ → ℂ := fun z ↦ f z + g z
  have hh : AnalyticOnNhd ℂ h (Metric.closedBall c r) := hf.add hg
  have hc_ball : c ∈ Metric.ball c r := Metric.mem_ball_self hr
  have hc_cball : c ∈ Metric.closedBall c r := Metric.mem_closedBall_self hr.le
  have hfc_an : AnalyticAt ℂ f c := hf c hc_cball
  have hord_fc : analyticOrderNatAt f c = 1 := by
    have h1 : analyticOrderAt f c = 1 :=
      hfc_an.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hfc hf'c
    simp [analyticOrderNatAt, h1]
  have hf_sum_one : (∑ᶠ z ∈ Metric.ball c r, analyticOrderNatAt f z) = 1 := by
    have heq : (∑ᶠ z ∈ Metric.ball c r, analyticOrderNatAt f z) =
        ∑ z ∈ ({c} : Finset ℂ), analyticOrderNatAt f z := by
      refine finsum_mem_eq_sum_of_subset _ (fun z hz ↦ ?_) (fun z hz ↦ ?_)
      · rw [Finset.coe_singleton, Set.mem_singleton_iff]
        by_contra hzc
        have hfz : f z ≠ 0 := fun h0 ↦ hzc (hf_uniq z (Metric.ball_subset_closedBall hz.1) h0)
        have h0 : analyticOrderNatAt f z = 0 := by
          simp [analyticOrderNatAt, analyticOrderAt_eq_zero.2 (Or.inr hfz)]
        exact Function.mem_support.1 hz.2 h0
      · rw [Finset.coe_singleton, Set.mem_singleton_iff] at hz
        rw [hz]
        exact hc_ball
    rw [heq, Finset.sum_singleton, hord_fc]
  have hcount : (∑ᶠ z ∈ Metric.ball c r, analyticOrderNatAt h z) = 1 :=
    (TauCeti.rouche_add hf hg hs).symm.trans hf_sum_one
  have h_sph_ne : ∀ z ∈ Metric.sphere c r, h z ≠ 0 := by
    intro z hz h0
    have hlt := hs z hz
    have heq : g z = -f z := eq_neg_of_add_eq_zero_right h0
    rw [heq, norm_neg] at hlt
    exact lt_irrefl _ hlt
  have h_ex_ne : ∃ z ∈ Metric.closedBall c r, h z ≠ 0 :=
    TauCeti.exists_mem_closedBall_ne_zero_of_forall_mem_sphere_ne_zero hr.le h_sph_ne
  have h_wit_ord0 : analyticOrderAt h h_ex_ne.choose = 0 :=
    (hh _ h_ex_ne.choose_spec.1).analyticOrderAt_eq_zero.2 h_ex_ne.choose_spec.2
  obtain ⟨S, hS_mem, hS_sum⟩ := hh.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum
    h_ex_ne.choose_spec.1 h_ex_ne.choose_spec.2
  rw [hcount] at hS_sum
  have hS_pos : ∀ z ∈ S, 1 ≤ analyticOrderNatAt h z := by
    intro z hz
    obtain ⟨hz_ball, hhz⟩ := (hS_mem z).1 hz
    have hz_cball : z ∈ Metric.closedBall c r := Metric.ball_subset_closedBall hz_ball
    have htop : analyticOrderAt h z ≠ ⊤ :=
      hh.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall c r).isPreconnected
        h_ex_ne.choose_spec.1 hz_cball (fun h0 ↦ ENat.zero_ne_top (h_wit_ord0.symm.trans h0))
    have hne0 : analyticOrderAt h z ≠ 0 :=
      fun h0 ↦ absurd hhz ((hh z hz_cball).analyticOrderAt_eq_zero.1 h0)
    have hnat_ne0 : analyticOrderNatAt h z ≠ 0 := by
      simp [analyticOrderNatAt, ENat.toNat_eq_zero, htop, hne0]
    exact Nat.one_le_iff_ne_zero.2 hnat_ne0
  have hS_ne : S.Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    simp [h_empty] at hS_sum
  obtain ⟨w, hwS⟩ := hS_ne
  obtain ⟨hw_ball, hhw⟩ := (hS_mem w).1 hwS
  have hw_uniq : ∀ w' ∈ Metric.ball c r, h w' = 0 → w' = w := by
    intro w' hw'_ball hhw'
    have hw'S : w' ∈ S := (hS_mem w').2 ⟨hw'_ball, hhw'⟩
    by_contra hne
    have hsub : ({w, w'} : Finset ℂ) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle : ∑ z ∈ ({w, w'} : Finset ℂ), analyticOrderNatAt h z ≤
        ∑ z ∈ S, analyticOrderNatAt h z :=
      Finset.sum_le_sum_of_subset hsub
    rw [Finset.sum_pair (Ne.symm hne)] at hle
    have h1 := hS_pos w hwS
    have h2 := hS_pos w' hw'S
    omega
  have hS_eq : S = {w} := by
    ext z
    simp only [Finset.mem_singleton]
    exact ⟨fun hz ↦ hw_uniq z ((hS_mem z).1 hz).1 ((hS_mem z).1 hz).2, fun hzw ↦ hzw ▸ hwS⟩
  have hord_hw_nat : analyticOrderNatAt h w = 1 := by
    rw [hS_eq, Finset.sum_singleton] at hS_sum
    exact hS_sum.symm
  have hw_cball : w ∈ Metric.closedBall c r := Metric.ball_subset_closedBall hw_ball
  have htop_w : analyticOrderAt h w ≠ ⊤ :=
    hh.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall c r).isPreconnected
      h_ex_ne.choose_spec.1 hw_cball (fun h0 ↦ ENat.zero_ne_top (h_wit_ord0.symm.trans h0))
  have hord_hw : analyticOrderAt h w = 1 := by
    have hcoe : ((analyticOrderNatAt h w : ℕ) : ℕ∞) = analyticOrderAt h w :=
      ENat.natCast_toNat htop_w
    rw [← hcoe, hord_hw_nat]
    rfl
  have hderiv_w : deriv h w ≠ 0 := by
    have hsub : analyticOrderAt (fun z ↦ h z - h w) w = 1 := by
      simpa [hhw] using hord_hw
    exact ((hh w hw_cball).analyticOrderAt_sub_eq_one_iff_deriv_ne_zero).1 hsub
  exact ⟨hcount, w, hw_ball, ⟨hhw, hderiv_w⟩, hw_uniq⟩

/-- Uniform quantitative lower bound constant `(exp(π/2) · π)⁻¹ · ‖α‖` for `exp(α z) - A` on
small circles centered at roots of `exp(α z) = A`. -/
@[expose]
def expZeroLowerConst (α : ℂ) : ℝ :=
  (Real.exp (Real.pi / 2) * Real.pi)⁻¹ * ‖α‖

theorem expZeroLowerConst_def (α : ℂ) :
    expZeroLowerConst α = (Real.exp (Real.pi / 2) * Real.pi)⁻¹ * ‖α‖ := rfl

/-- Positivity of `expZeroLowerConst α` whenever `α ≠ 0`. -/
theorem expZeroLowerConst_pos {α : ℂ} (hα : α ≠ 0) : 0 < expZeroLowerConst α := by
  rw [expZeroLowerConst_def]
  have h1 : 0 < Real.exp (Real.pi / 2) := Real.exp_pos _
  have h2 : 0 < Real.pi := Real.pi_pos
  have h3 : 0 < ‖α‖ := norm_pos_iff.2 hα
  positivity

private lemma norm_exp_sub_one_ge_of_norm_le_pi_div_two {w : ℂ} (hw : ‖w‖ ≤ Real.pi / 2) :
    (Real.exp (Real.pi / 2) * Real.pi)⁻¹ * ‖w‖ ≤ ‖Complex.exp w - 1‖ := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_gt_two : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have hexp_pos : 0 < Real.exp (Real.pi / 2) := Real.exp_pos _
  have hexp_ge_one : 1 ≤ Real.exp (Real.pi / 2) := Real.one_le_exp (by positivity)
  have hpi_inv_le_half : Real.pi⁻¹ ≤ 1 / 2 := by
    rw [one_div, inv_le_inv₀ hpi_pos zero_lt_two]
    linarith
  have hconst_le_half : (Real.exp (Real.pi / 2) * Real.pi)⁻¹ ≤ 1 / 2 := by
    rw [one_div, inv_le_inv₀ (mul_pos hexp_pos hpi_pos) zero_lt_two]
    nlinarith
  have hsplit : ‖w‖ / 2 ≤ |w.re| ∨ ‖w‖ / 2 ≤ |w.im| := by
    by_contra hboth
    push Not at hboth
    have hsq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    have hnorm_nonneg : 0 ≤ ‖w‖ := norm_nonneg w
    have hlt : w.re ^ 2 + w.im ^ 2 < ‖w‖ ^ 2 := by
      by_cases hw0 : ‖w‖ = 0
      · rw [hw0] at hboth
        linarith [abs_nonneg w.re]
      · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne hnorm_nonneg (Ne.symm hw0)
        have hre_lt : w.re ^ 2 < (‖w‖ / 2) ^ 2 := by
          rw [← sq_abs]
          nlinarith [abs_nonneg w.re, hboth.1]
        have him_lt : w.im ^ 2 < (‖w‖ / 2) ^ 2 := by
          rw [← sq_abs]
          nlinarith [abs_nonneg w.im, hboth.2]
        nlinarith
    linarith
  rcases hsplit with hre | him
  · have hrev : |Real.exp w.re - 1| ≤ ‖Complex.exp w - 1‖ := by
      have h1 : |‖Complex.exp w‖ - ‖(1 : ℂ)‖| ≤ ‖Complex.exp w - 1‖ := abs_norm_sub_norm_le _ _
      simpa [Complex.norm_exp] using h1
    rcases le_or_gt 0 w.re with hpos | hneg
    · rw [abs_of_nonneg hpos] at hre
      have hexp_ge : 1 + w.re ≤ Real.exp w.re := by linarith [Real.add_one_le_exp w.re]
      have hhalf_le : ‖w‖ / 2 ≤ |Real.exp w.re - 1| := by
        rw [abs_of_nonneg (by linarith)]
        linarith
      calc
        (Real.exp (Real.pi / 2) * Real.pi)⁻¹ * ‖w‖
            ≤ (1 / 2) * ‖w‖ := by nlinarith [norm_nonneg w]
        _ = ‖w‖ / 2 := by ring
        _ ≤ |Real.exp w.re - 1| := hhalf_le
        _ ≤ ‖Complex.exp w - 1‖ := hrev
    · rw [abs_of_neg hneg] at hre
      have hu_le : -w.re ≤ Real.pi / 2 := by
        linarith [Complex.abs_re_le_norm w, abs_of_neg hneg]
      have hexp_u_le : Real.exp (-w.re) ≤ Real.exp (Real.pi / 2) := Real.exp_le_exp.2 hu_le
      have hexp_u_ge : 1 + (-w.re) ≤ Real.exp (-w.re) := by linarith [Real.add_one_le_exp (-w.re)]
      have hexp_wr : Real.exp w.re = (Real.exp (-w.re))⁻¹ := by
        rw [← Real.exp_neg, neg_neg]
      have hexp_wr_lt : Real.exp w.re < 1 := Real.exp_lt_one_iff.2 hneg
      have h_id : 1 - (Real.exp (-w.re))⁻¹ = (Real.exp (-w.re))⁻¹ * (Real.exp (-w.re) - 1) := by
        field_simp [(Real.exp_pos (-w.re)).ne']
      have hinv_le : (Real.exp (Real.pi / 2))⁻¹ ≤ (Real.exp (-w.re))⁻¹ :=
        inv_anti₀ (Real.exp_pos (-w.re)) hexp_u_le
      calc
        (Real.exp (Real.pi / 2) * Real.pi)⁻¹ * ‖w‖
            = (Real.exp (Real.pi / 2))⁻¹ * (Real.pi⁻¹ * ‖w‖) := by ring
        _ ≤ (Real.exp (-w.re))⁻¹ * (Real.exp (-w.re) - 1) := by
            have h1 : Real.pi⁻¹ * ‖w‖ ≤ (1 / 2) * ‖w‖ := by nlinarith [norm_nonneg w]
            have h2 : Real.pi⁻¹ * ‖w‖ ≤ Real.exp (-w.re) - 1 := by linarith
            gcongr
        _ = |Real.exp w.re - 1| := by rw [← h_id, ← hexp_wr, abs_of_neg (by linarith), neg_sub]
        _ ≤ ‖Complex.exp w - 1‖ := hrev
  · have him_bound : |(Complex.exp w - 1).im| ≤ ‖Complex.exp w - 1‖ := Complex.abs_im_le_norm _
    have him_eq : (Complex.exp w - 1).im = Real.exp w.re * Real.sin w.im := by
      simp [Complex.exp_im]
    have hre_ge : -(Real.pi / 2) ≤ w.re := by
      have h1 : -‖w‖ ≤ w.re := neg_le_of_abs_le (Complex.abs_re_le_norm w)
      linarith
    have hexp_re_ge : (Real.exp (Real.pi / 2))⁻¹ ≤ Real.exp w.re := by
      rw [← Real.exp_neg]
      exact Real.exp_le_exp.2 hre_ge
    have hy_le : |w.im| ≤ Real.pi / 2 := le_trans (Complex.abs_im_le_norm w) hw
    have hy_abs_le : -(Real.pi / 2) ≤ w.im ∧ w.im ≤ Real.pi / 2 := abs_le.1 hy_le
    have hsin_abs : |Real.sin w.im| = Real.sin |w.im| := by
      rcases le_or_gt 0 w.im with hy | hy
      · rw [abs_of_nonneg hy,
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy (by linarith [hy_abs_le.2]))]
      · have hsin_neg : Real.sin w.im = -Real.sin (-w.im) := by
          rw [Real.sin_neg, neg_neg]
        rw [abs_of_neg hy, hsin_neg, abs_neg,
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
            (by linarith) (by linarith [hy_abs_le.1]))]
    have hjordan : 2 / Real.pi * |w.im| ≤ |Real.sin w.im| := by
      rw [hsin_abs]
      exact Real.mul_le_sin (abs_nonneg w.im) hy_le
    have hsin_ge : Real.pi⁻¹ * ‖w‖ ≤ |Real.sin w.im| := by
      have h1 : 2 / Real.pi * (‖w‖ / 2) ≤ 2 / Real.pi * |w.im| := by
        gcongr
      calc
        Real.pi⁻¹ * ‖w‖ = 2 / Real.pi * (‖w‖ / 2) := by ring
        _ ≤ 2 / Real.pi * |w.im| := h1
        _ ≤ |Real.sin w.im| := hjordan
    calc
      (Real.exp (Real.pi / 2) * Real.pi)⁻¹ * ‖w‖
          = (Real.exp (Real.pi / 2))⁻¹ * (Real.pi⁻¹ * ‖w‖) := by ring
      _ ≤ Real.exp w.re * |Real.sin w.im| := by gcongr
      _ = |Real.exp w.re * Real.sin w.im| := by
          rw [abs_mul, abs_of_pos (Real.exp_pos w.re)]
      _ = |(Complex.exp w - 1).im| := by rw [him_eq]
      _ ≤ ‖Complex.exp w - 1‖ := him_bound

/-- **Uniform simple-zero lower bound for `exp(α z) - A` on circles.**
For `A ≠ 0`, `α ≠ 0`, any root `z₀` of `Complex.exp (α * z) - A = 0`, and any radius
`0 < r ≤ Real.pi / (2 * ‖α‖)`, we have `‖Complex.exp (α * z) - A‖ ≥ expZeroLowerConst α * r * ‖A‖`
for every `z ∈ Metric.sphere z₀ r`. -/
theorem exp_sub_const_simple_zero_lower_bound {A α z₀ : ℂ} (_hA : A ≠ 0) (hα : α ≠ 0)
    (hz₀ : Complex.exp (α * z₀) - A = 0) {r : ℝ} (_hr : 0 < r)
    (hr_le : r ≤ Real.pi / (2 * ‖α‖)) {z : ℂ} (hz : z ∈ Metric.sphere z₀ r) :
    expZeroLowerConst α * r * ‖A‖ ≤ ‖Complex.exp (α * z) - A‖ := by
  have hexp_z₀ : Complex.exp (α * z₀) = A := sub_eq_zero.1 hz₀
  have hdist : ‖z - z₀‖ = r := by simpa [dist_eq_norm] using hz
  let w : ℂ := α * (z - z₀)
  have hw_norm : ‖w‖ = ‖α‖ * r := by
    simp [w, hdist]
  have hα_pos : 0 < ‖α‖ := norm_pos_iff.2 hα
  have hw_le : ‖w‖ ≤ Real.pi / 2 := by
    rw [hw_norm]
    have hmul := (le_div_iff₀' (by positivity : (0 : ℝ) < 2 * ‖α‖)).1 hr_le
    linarith
  have hfac : Complex.exp (α * z) - A = A * (Complex.exp w - 1) := by
    have harg : α * z = α * z₀ + w := by
      dsimp [w]
      ring
    rw [harg, Complex.exp_add, hexp_z₀]
    ring
  have hbound := norm_exp_sub_one_ge_of_norm_le_pi_div_two hw_le
  rw [hfac, norm_mul, expZeroLowerConst_def]
  calc
    (Real.exp (Real.pi / 2) * Real.pi)⁻¹ * ‖α‖ * r * ‖A‖
        = ‖A‖ * ((Real.exp (Real.pi / 2) * Real.pi)⁻¹ * (‖α‖ * r)) := by ring
    _ = ‖A‖ * ((Real.exp (Real.pi / 2) * Real.pi)⁻¹ * ‖w‖) := by rw [hw_norm]
    _ ≤ ‖A‖ * ‖Complex.exp w - 1‖ := by gcongr

/-! ### Part 2: Principal Parts of Quotients of Entire Functions and Circle Residues -/

/-- Principal-part polynomial `P(X) ∈ ℂ[X]` of the meromorphic quotient `z ↦ N z / D z` at `z₀`,
defined via `TauCeti.meromorphicGerms.principalPart` so that `N z / D z - P((z - z₀)⁻¹)` has a
removable singularity at `z₀`. -/
def meromPrincipalPoly (N D : ℂ → ℂ) (z₀ : ℂ) : ℂ[X] :=
  let := Classical.dec (MeromorphicAt (fun z ↦ N z / D z) z₀)
  if h : MeromorphicAt (fun z ↦ N z / D z) z₀ then
    TauCeti.meromorphicGerms.principalPart (TauCeti.meromorphicGerms.mk (fun z ↦ N z / D z) h)
  else 0

/-- The principal-part polynomial has zero constant term. -/
@[simp]
theorem coeff_zero_meromPrincipalPoly (N D : ℂ → ℂ) (z₀ : ℂ) :
    (meromPrincipalPoly N D z₀).coeff 0 = 0 := by
  dsimp only [meromPrincipalPoly]
  split_ifs with h
  · exact TauCeti.meromorphicGerms.coeff_zero_principalPart _
  · simp

/-- Degree bound for `meromPrincipalPoly N D z₀` in terms of the vanishing order of `D` at `z₀`. -/
theorem natDegree_meromPrincipalPoly_le {N D : ℂ → ℂ} {z₀ : ℂ}
    (hN : Differentiable ℂ N) (hD : Differentiable ℂ D)
    (_hD0 : D z₀ = 0) (hord_pos : 0 < analyticOrderNatAt D z₀) :
    (meromPrincipalPoly N D z₀).natDegree ≤ analyticOrderNatAt D z₀ := by
  have hN_an : AnalyticAt ℂ N z₀ := hN.analyticAt z₀
  have hD_an : AnalyticAt ℂ D z₀ := hD.analyticAt z₀
  have hmero : MeromorphicAt (fun z ↦ N z / D z) z₀ :=
    hN_an.meromorphicAt.fun_div hD_an.meromorphicAt
  dsimp only [meromPrincipalPoly]
  rw [dite_eq_left hmero]
  refine TauCeti.meromorphicGerms.natDegree_principalPart_mk_le hmero ?_
  have htop : analyticOrderAt D z₀ ≠ ⊤ := by
    intro h
    simp [analyticOrderNatAt, h] at hord_pos
  have hD_ord : meromorphicOrderAt D z₀ = (analyticOrderNatAt D z₀ : WithTop ℤ) := by
    rw [hD_an.meromorphicOrderAt_eq]
    have hcoe : ((analyticOrderNatAt D z₀ : ℕ) : ℕ∞) = analyticOrderAt D z₀ :=
      ENat.natCast_toNat htop
    rw [← hcoe]
    rfl
  rw [fun_meromorphicOrderAt_div hN_an.meromorphicAt hD_an.meromorphicAt, hD_ord]
  have hN_nonneg : (0 : WithTop ℤ) ≤ meromorphicOrderAt N z₀ := hN_an.meromorphicOrderAt_nonneg
  have hsub : (0 : WithTop ℤ) - (analyticOrderNatAt D z₀ : WithTop ℤ) ≤
      meromorphicOrderAt N z₀ - (analyticOrderNatAt D z₀ : WithTop ℤ) := by
    cases h : meromorphicOrderAt N z₀ with
    | top => simp
    | coe m =>
      rw [h] at hN_nonneg
      have hm : (0 : ℤ) ≤ m := WithTop.coe_le_coe.1 hN_nonneg
      exact WithTop.coe_le_coe.2 (by linarith)
  simpa using hsub

/-- Subtracting `(meromPrincipalPoly N D z₀).eval (z - z₀)⁻¹` from `N z / D z` leaves a function
locally equal on `𝓝[≠] z₀` to a function analytic at `z₀`. -/
theorem exists_analyticAt_sub_meromPrincipalPoly {N D : ℂ → ℂ} (hN : Differentiable ℂ N)
    (hD : Differentiable ℂ D) (z₀ : ℂ) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧
      (fun z ↦ N z / D z - (meromPrincipalPoly N D z₀).eval (z - z₀)⁻¹) =ᶠ[𝓝[≠] z₀] g := by
  have hmero : MeromorphicAt (fun z ↦ N z / D z) z₀ :=
    (hN.analyticAt z₀).meromorphicAt.fun_div (hD.analyticAt z₀).meromorphicAt
  obtain ⟨g, hg, hfg⟩ := TauCeti.meromorphicGerms.exists_analyticAt_coe_sub_evalInvSub_principalPart
    (TauCeti.meromorphicGerms.mk (fun z ↦ N z / D z) hmero)
  refine ⟨g, hg, ?_⟩
  dsimp only [meromPrincipalPoly]
  rw [dite_eq_left hmero]
  rw [AddSubgroupClass.coe_sub, TauCeti.meromorphicGerms.coe_mk,
    Polynomial.coe_evalInvSub, ← Germ.coe_sub, Germ.coe_eq] at hfg
  exact hfg

/-- At a simple zero `z₀` of `D` (`D z₀ = 0`, `deriv D z₀ ≠ 0`), the principal part of `N / D`
is `(N z₀ / deriv D z₀) * (z - z₀)⁻¹`. -/
theorem simple_pole_principalPart {N D : ℂ → ℂ} {z₀ : ℂ}
    (hN : Differentiable ℂ N) (hD : Differentiable ℂ D)
    (hD0 : D z₀ = 0) (hD' : deriv D z₀ ≠ 0) (z : ℂ) :
    (meromPrincipalPoly N D z₀).eval (z - z₀)⁻¹ = (N z₀ / deriv D z₀) * (z - z₀)⁻¹ := by
  have hN_an : AnalyticAt ℂ N z₀ := hN.analyticAt z₀
  have hD_an : AnalyticAt ℂ D z₀ := hD.analyticAt z₀
  have hmero : MeromorphicAt (fun w ↦ N w / D w) z₀ :=
    hN_an.meromorphicAt.fun_div hD_an.meromorphicAt
  have hord_D : analyticOrderNatAt D z₀ = 1 := by
    have h1 : analyticOrderAt D z₀ = 1 :=
      hD_an.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hD0 hD'
    simp [analyticOrderNatAt, h1]
  have hdeg : (meromPrincipalPoly N D z₀).natDegree ≤ 1 := by
    rw [← hord_D]
    exact natDegree_meromPrincipalPoly_le hN hD hD0 (by omega)
  have hcoeff0 : (meromPrincipalPoly N D z₀).coeff 0 = 0 :=
    coeff_zero_meromPrincipalPoly N D z₀
  have hcoeff1 : (meromPrincipalPoly N D z₀).coeff 1 = N z₀ / deriv D z₀ := by
    have h_eq : (meromPrincipalPoly N D z₀).coeff 1 =
        TauCeti.Contour.residue (fun w ↦ N w / D w) z₀ := by
      dsimp only [meromPrincipalPoly]
      rw [dite_eq_left hmero]
      exact TauCeti.meromorphicGerms.coeff_principalPart_one_eq_residue
        (TauCeti.meromorphicGerms.coe_mk _ hmero)
    rw [h_eq, TauCeti.Contour.residue_div_of_zero_deriv_ne_zero hN_an hD_an hD0 hD']
  have hpoly : meromPrincipalPoly N D z₀ =
      Polynomial.C (N z₀ / deriv D z₀) * Polynomial.X := by
    ext n
    rcases n with _ | _ | n
    · simp [hcoeff0]
    · simp [hcoeff1]
    · have hgt : (meromPrincipalPoly N D z₀).natDegree < n + 2 := by omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  rw [hpoly]
  simp

/-- Finiteness of the zero set of a non-identically-zero entire function inside an open disc. -/
theorem exists_finset_zeros_of_entire_ball {D : ℂ → ℂ} (hD : Differentiable ℂ D)
    {c : ℂ} {R : ℝ} (hR : 0 < R) (hsph : ∀ z ∈ Metric.sphere c R, D z ≠ 0) :
    ∃ S : Finset ℂ, (S : Set ℂ) = {z ∈ Metric.ball c R | D z = 0} := by
  have hne := TauCeti.exists_mem_closedBall_ne_zero_of_forall_mem_sphere_ne_zero hR.le hsph
  have hD_an : AnalyticOnNhd ℂ D (Metric.closedBall c R) := fun z _ ↦ hD.analyticAt z
  obtain ⟨S, hS, _⟩ := hD_an.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum
    hne.choose_spec.1 hne.choose_spec.2
  refine ⟨S, ?_⟩
  ext z
  simpa using hS z

/-- **Circle-integral residue theorem for quotients of entire functions.**
If `N, D : ℂ → ℂ` are entire, `0 < R`, `D` has no zeros on `Metric.sphere 0 R`, and `S : Finset ℂ`
is the finite set of zeros of `D` in `Metric.ball 0 R`, then
`∮ z in C(0, R), (N z / D z) = 2 * π * I * ∑ z₀ ∈ S, residue (fun z ↦ N z / D z) z₀`. -/
theorem circleIntegral_div_entire_eq_sum_residues {N D : ℂ → ℂ}
    (hN : Differentiable ℂ N) (hD : Differentiable ℂ D) {R : ℝ} (hR : 0 < R)
    (hsph : ∀ z ∈ Metric.sphere 0 R, D z ≠ 0)
    (S : Finset ℂ) (hS : (S : Set ℂ) = {z ∈ Metric.ball 0 R | D z = 0}) :
    (∮ z in C(0, R), (N z / D z)) =
      2 * (Real.pi : ℂ) * Complex.I *
        ∑ z₀ ∈ S, TauCeti.Contour.residue (fun z ↦ N z / D z) z₀ := by
  refine TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg hR S
    (fun z _ ↦ (hN.analyticAt z).meromorphicAt.fun_div (hD.analyticAt z).meromorphicAt)
    (fun z hz ↦ ?_) (fun z hz hneg ↦ ?_)
  · have hz' : z ∈ (S : Set ℂ) := Finset.mem_coe.2 hz
    rw [hS] at hz'
    exact hz'.1
  · have hDz : D z = 0 := by
      by_contra hne
      have han : AnalyticAt ℂ (fun w ↦ N w / D w) z :=
        (hN.analyticAt z).div (hD.analyticAt z) hne
      exact han.meromorphicOrderAt_nonneg.not_gt hneg
    have hnot_sph : z ∉ Metric.sphere 0 R := fun hzs ↦ hsph z hzs hDz
    have hz_ball : z ∈ Metric.ball 0 R := by
      rw [Metric.mem_ball]
      rw [Metric.mem_closedBall] at hz
      rw [Metric.mem_sphere] at hnot_sph
      exact lt_of_le_of_ne hz hnot_sph
    rw [← Finset.mem_coe, hS]
    exact ⟨hz_ball, hDz⟩

/-- Simple-zero specialization of `circleIntegral_div_entire_eq_sum_residues`. -/
theorem circleIntegral_div_entire_eq_sum_simple_residues {N D : ℂ → ℂ}
    (hN : Differentiable ℂ N) (hD : Differentiable ℂ D) {R : ℝ} (hR : 0 < R)
    (hsph : ∀ z ∈ Metric.sphere 0 R, D z ≠ 0)
    (S : Finset ℂ) (hS : (S : Set ℂ) = {z ∈ Metric.ball 0 R | D z = 0})
    (hsimple : ∀ z₀ ∈ S, deriv D z₀ ≠ 0) :
    (∮ z in C(0, R), (N z / D z)) =
      2 * (Real.pi : ℂ) * Complex.I * ∑ z₀ ∈ S, N z₀ / deriv D z₀ := by
  rw [circleIntegral_div_entire_eq_sum_residues hN hD hR hsph S hS]
  congr 1
  refine Finset.sum_congr rfl fun z₀ hz₀ ↦ ?_
  have hz₀_mem : z₀ ∈ (S : Set ℂ) := Finset.mem_coe.2 hz₀
  rw [hS] at hz₀_mem
  exact TauCeti.Contour.residue_div_of_zero_deriv_ne_zero
    (hN.analyticAt z₀) (hD.analyticAt z₀) hz₀_mem.2 (hsimple z₀ hz₀)

/-! ### Part 3: Local Mittag-Leffler Remainder for the Weyl Function `M(λ)` (Eq. (2.8)) -/

private lemma analyticAt_polynomial_eval_inv_sub (P : ℂ[X]) (a z : ℂ) (hza : z ≠ a) :
    AnalyticAt ℂ (fun w ↦ P.eval (w - a)⁻¹) z := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [Polynomial.eval_add]
    exact hP.add hQ
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact analyticAt_const.mul
      (((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.2 hza)).pow n)

private lemma analyticAt_sum_principalPoly {N D : ℂ → ℂ} (T : Finset ℂ) {z : ℂ}
    (hz : z ∉ T) :
    AnalyticAt ℂ (fun w ↦ ∑ z₀ ∈ T, (meromPrincipalPoly N D z₀).eval (w - z₀)⁻¹) z := by
  induction T using Finset.induction_on with
  | empty =>
    simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ ↦ (0 : ℂ)) z)
  | insert a T' ha ih =>
    have hza : z ≠ a := fun h ↦ hz (h ▸ Finset.mem_insert_self a T')
    have hzT' : z ∉ T' := fun h ↦ hz (Finset.mem_insert_of_mem h)
    have hterm : AnalyticAt ℂ
        (fun w ↦ (meromPrincipalPoly N D a).eval (w - a)⁻¹) z :=
      analyticAt_polynomial_eval_inv_sub (meromPrincipalPoly N D a) a z hza
    have hsum : (fun w ↦ ∑ z₀ ∈ insert a T', (meromPrincipalPoly N D z₀).eval (w - z₀)⁻¹) =
        fun w ↦ (meromPrincipalPoly N D a).eval (w - a)⁻¹ +
          ∑ z₀ ∈ T', (meromPrincipalPoly N D z₀).eval (w - z₀)⁻¹ := by
      ext w
      exact Finset.sum_insert ha
    rw [hsum]
    exact hterm.add (ih hzT')

/-- **Local principal-part decomposition of `M(λ) = Δ₀(λ) / Δ(λ)` on a disc (Eq. (2.8)).**
For `L : JumpSturmLiouville`, `0 < R` with `Δ(z) ≠ 0` on `Metric.sphere 0 R`, and `S : Finset ℂ` the
zero set of `Δ` in `Metric.ball 0 R`, there exists a remainder `R_hol : ℂ → ℂ` holomorphic on
`Metric.ball 0 R` and continuous on `Metric.closedBall 0 R` such that on
`Metric.ball 0 R \ {z | L.charDelta z = 0}`, `L.weylM lam` equals the sum of
`(meromPrincipalPoly L.charDeltaZero L.charDelta z₀).eval (lam - z₀)⁻¹` plus `R_hol lam`. -/
theorem weylM_circle_mittagLeffler_remainder (L : JumpSturmLiouville) {R : ℝ} (_hR : 0 < R)
    (hsph : ∀ z ∈ Metric.sphere 0 R, L.charDelta z ≠ 0)
    (S : Finset ℂ) (hS : (S : Set ℂ) = {z ∈ Metric.ball 0 R | L.charDelta z = 0}) :
    ∃ R_hol : ℂ → ℂ,
      DifferentiableOn ℂ R_hol (Metric.ball 0 R) ∧
      ContinuousOn R_hol (Metric.closedBall 0 R) ∧
      ∀ lam ∈ Metric.ball 0 R \ {z | L.charDelta z = 0},
        L.weylM lam =
          (∑ z₀ ∈ S, (meromPrincipalPoly L.charDeltaZero L.charDelta z₀).eval (lam - z₀)⁻¹) +
            R_hol lam := by
  classical
  let raw : ℂ → ℂ := fun lam ↦
    L.weylM lam -
      ∑ z₀ ∈ S, (meromPrincipalPoly L.charDeltaZero L.charDelta z₀).eval (lam - z₀)⁻¹
  have hex : ∀ z₀ : ℂ, ∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧
      (fun z ↦ L.weylM z -
        (meromPrincipalPoly L.charDeltaZero L.charDelta z₀).eval (z - z₀)⁻¹) =ᶠ[𝓝[≠] z₀] g := by
    intro z₀
    simpa only [JumpSturmLiouville.weylM_def] using
      exists_analyticAt_sub_meromPrincipalPoly L.differentiable_charDeltaZero
        L.differentiable_charDelta z₀
  let G : ℂ → ℂ → ℂ := fun z₀ ↦ (hex z₀).choose
  have hG_an : ∀ z₀, AnalyticAt ℂ (G z₀) z₀ := fun z₀ ↦ (hex z₀).choose_spec.1
  have hG_eq : ∀ z₀, (fun z ↦ L.weylM z -
      (meromPrincipalPoly L.charDeltaZero L.charDelta z₀).eval (z - z₀)⁻¹) =ᶠ[𝓝[≠] z₀] G z₀ :=
    fun z₀ ↦ (hex z₀).choose_spec.2
  let R_hol : ℂ → ℂ := fun lam ↦
    if h : lam ∈ S then
      G lam lam - ∑ z₀ ∈ S.erase lam,
        (meromPrincipalPoly L.charDeltaZero L.charDelta z₀).eval (lam - z₀)⁻¹
    else raw lam
  have hR_an : AnalyticOnNhd ℂ R_hol (Metric.closedBall 0 R) := by
    intro z hz
    by_cases hzS : z ∈ S
    · let F : ℂ → ℂ := fun w ↦
        G z w - ∑ z₀ ∈ S.erase z,
          (meromPrincipalPoly L.charDeltaZero L.charDelta z₀).eval (w - z₀)⁻¹
      have hF_an : AnalyticAt ℂ F z :=
        (hG_an z).sub (analyticAt_sum_principalPoly (S.erase z) (Finset.notMem_erase z S))
      have h_diff_open : IsOpen (((S.erase z : Finset ℂ) : Set ℂ)ᶜ) :=
        (Finset.finite_toSet _).isClosed.isOpen_compl
      have h_mem_nhds : (((S.erase z : Finset ℂ) : Set ℂ)ᶜ) ∈ 𝓝 z :=
        h_diff_open.mem_nhds (by simp)
      have h_nhdsNE : R_hol =ᶠ[𝓝[≠] z] F := by
        filter_upwards [hG_eq z, nhdsWithin_le_nhds h_mem_nhds, self_mem_nhdsWithin] with
          w hw_g hw_not_erase hw_ne_z
        have hw_not_S : w ∉ S := by
          intro hwS
          exact hw_not_erase (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hw_ne_z, hwS⟩))
        have hsplit : (∑ z₀ ∈ S,
            (meromPrincipalPoly L.charDeltaZero L.charDelta z₀).eval (w - z₀)⁻¹) =
            (meromPrincipalPoly L.charDeltaZero L.charDelta z).eval (w - z)⁻¹ +
              ∑ z₀ ∈ S.erase z,
                (meromPrincipalPoly L.charDeltaZero L.charDelta z₀).eval (w - z₀)⁻¹ :=
          (Finset.add_sum_erase S _ hzS).symm
        have hR_w : R_hol w = raw w := dite_eq_right hw_not_S
        rw [hR_w]
        change L.weylM w -
            ∑ z₀ ∈ S, (meromPrincipalPoly L.charDeltaZero L.charDelta z₀).eval (w - z₀)⁻¹ =
          G z w - ∑ z₀ ∈ S.erase z,
            (meromPrincipalPoly L.charDeltaZero L.charDelta z₀).eval (w - z₀)⁻¹
        rw [hsplit]
        linear_combination hw_g
      have h_nhds : R_hol =ᶠ[𝓝 z] F := by
        filter_upwards [eventually_nhdsWithin_iff.1 h_nhdsNE] with w hw
        by_cases hwz : w = z
        · subst hwz
          exact dite_eq_left hzS
        · exact hw hwz
      exact hF_an.congr h_nhds.symm
    · have hΔz : L.charDelta z ≠ 0 := by
        intro h0
        have hnot_sph : z ∉ Metric.sphere 0 R := fun hzs ↦ hsph z hzs h0
        have hz_ball : z ∈ Metric.ball 0 R := by
          rw [Metric.mem_ball]
          rw [Metric.mem_closedBall] at hz
          rw [Metric.mem_sphere] at hnot_sph
          exact lt_of_le_of_ne hz hnot_sph
        have hz_in : z ∈ (S : Set ℂ) := by
          rw [hS]
          exact ⟨hz_ball, h0⟩
        exact hzS (Finset.mem_coe.1 hz_in)
      have hraw_an : AnalyticAt ℂ raw z := by
        have hM_an : AnalyticAt ℂ L.weylM z := by
          have heq : L.weylM = fun w ↦ L.charDeltaZero w / L.charDelta w := by
            ext w; exact L.weylM_def w
          rw [heq]
          exact (L.differentiable_charDeltaZero.analyticAt z).div
            (L.differentiable_charDelta.analyticAt z) hΔz
        exact hM_an.sub (analyticAt_sum_principalPoly S hzS)
      have h_open : IsOpen ((S : Set ℂ)ᶜ) := (Finset.finite_toSet S).isClosed.isOpen_compl
      have h_nhds : R_hol =ᶠ[𝓝 z] raw := by
        filter_upwards [h_open.mem_nhds (by simpa using hzS)] with w hw
        have hwS : w ∉ S := by simpa using hw
        exact dite_eq_right hwS
      exact hraw_an.congr h_nhds.symm
  refine ⟨R_hol, hR_an.differentiableOn.mono Metric.ball_subset_closedBall,
    hR_an.continuousOn, fun lam hlam ↦ ?_⟩
  have hlam_not_S : lam ∉ S := by
    intro hlamS
    have hmem : lam ∈ (S : Set ℂ) := Finset.mem_coe.2 hlamS
    rw [hS] at hmem
    exact hlam.2 hmem.2
  have hR_lam : R_hol lam = raw lam := dite_eq_right hlam_not_S
  rw [hR_lam]
  dsimp [raw]
  ring

/-- Simple-pole specialization of `weylM_circle_mittagLeffler_remainder` (Eq. (2.8) when all
eigenvalues in `Metric.ball 0 R` are simple). -/
theorem weylM_circle_mittagLeffler_remainder_of_simple (L : JumpSturmLiouville) {R : ℝ}
    (hR : 0 < R) (hsph : ∀ z ∈ Metric.sphere 0 R, L.charDelta z ≠ 0)
    (S : Finset ℂ) (hS : (S : Set ℂ) = {z ∈ Metric.ball 0 R | L.charDelta z = 0})
    (hsimple : ∀ z₀ ∈ S, deriv L.charDelta z₀ ≠ 0) :
    ∃ R_hol : ℂ → ℂ,
      DifferentiableOn ℂ R_hol (Metric.ball 0 R) ∧
      ContinuousOn R_hol (Metric.closedBall 0 R) ∧
      ∀ lam ∈ Metric.ball 0 R \ {z | L.charDelta z = 0},
        L.weylM lam =
          (∑ z₀ ∈ S, (L.charDeltaZero z₀ / deriv L.charDelta z₀) / (lam - z₀)) + R_hol lam := by
  obtain ⟨R_hol, hdiff, hcont, hdecomp⟩ :=
    weylM_circle_mittagLeffler_remainder L hR hsph S hS
  refine ⟨R_hol, hdiff, hcont, fun lam hlam ↦ ?_⟩
  rw [hdecomp lam hlam]
  congr 1
  refine Finset.sum_congr rfl fun z₀ hz₀ ↦ ?_
  have hz₀_mem : z₀ ∈ (S : Set ℂ) := Finset.mem_coe.2 hz₀
  rw [hS] at hz₀_mem
  rw [simple_pole_principalPart L.differentiable_charDeltaZero L.differentiable_charDelta
    hz₀_mem.2 (hsimple z₀ hz₀) lam, ← div_eq_mul_inv]

/-! ### Part 4: Holomorphic and Meromorphic Cauchy Circle Integral Formulas -/

/-- **Cauchy integral formula on `C(0, R)`** for `f` holomorphic on `Metric.closedBall 0 R` and
`lam ∈ Metric.ball 0 R`. -/
theorem cauchyIntegral_div_sub_circle {f : ℂ → ℂ} {R : ℝ} {lam : ℂ}
    (hf : DifferentiableOn ℂ f (Metric.closedBall 0 R)) (hlam : lam ∈ Metric.ball 0 R) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (∮ μ in C(0, R), f μ / (μ - lam)) = f lam := by
  have hR : 0 ≤ R := le_of_lt (lt_of_le_of_lt dist_nonneg (Metric.mem_ball.1 hlam))
  have h := hf.circleIntegral_sub_inv_smul hlam
  have heq : (∮ μ in C(0, R), (μ - lam)⁻¹ • f μ) = ∮ μ in C(0, R), f μ / (μ - lam) :=
    circleIntegral.integral_congr hR fun μ _ ↦ by simp [smul_eq_mul, div_eq_inv_mul]
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [← heq, h, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]

/-- **Meromorphic Cauchy integral formula on `C(0, R)`** for `g(μ) / (D(μ) (μ - λ))` when `g, D`
are entire, `D ≠ 0` on `Metric.sphere 0 R`, `lam ∈ Metric.ball 0 R`, and `D lam ≠ 0`. -/
theorem meromorphicCauchy_div_circle {g D : ℂ → ℂ} (hN : Differentiable ℂ g)
    (hD : Differentiable ℂ D) {R : ℝ} (hR : 0 < R)
    (hsph : ∀ z ∈ Metric.sphere 0 R, D z ≠ 0)
    {lam : ℂ} (hlam : lam ∈ Metric.ball 0 R) (hD_lam : D lam ≠ 0)
    (S : Finset ℂ) (hS : (S : Set ℂ) = {z ∈ Metric.ball 0 R | D z = 0}) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∮ μ in C(0, R), g μ / (D μ * (μ - lam))) =
      g lam / D lam +
        ∑ z₀ ∈ S, TauCeti.Contour.residue (fun μ ↦ g μ / (D μ * (μ - lam))) z₀ := by
  classical
  let D₁ : ℂ → ℂ := fun μ ↦ D μ * (μ - lam)
  have hD₁ : Differentiable ℂ D₁ := hD.mul (differentiable_id.sub (differentiable_const lam))
  have hsph₁ : ∀ z ∈ Metric.sphere 0 R, D₁ z ≠ 0 := by
    intro z hz
    have hz_ne_lam : z ≠ lam := by
      intro hzl
      subst hzl
      rw [Metric.mem_sphere] at hz
      rw [Metric.mem_ball] at hlam
      linarith
    exact mul_ne_zero (hsph z hz) (sub_ne_zero.2 hz_ne_lam)
  have hS_iff : ∀ z, z ∈ S ↔ z ∈ Metric.ball 0 R ∧ D z = 0 := by
    intro z
    have hz := Set.ext_iff.1 hS z
    simpa only [Finset.mem_coe, Set.mem_ofPred_eq] using hz
  have hS₁ : ((insert lam S : Finset ℂ) : Set ℂ) = {z ∈ Metric.ball 0 R | D₁ z = 0} := by
    ext z
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Set.mem_ofPred_eq, D₁,
      mul_eq_zero, sub_eq_zero, hS_iff]
    constructor
    · rintro (rfl | ⟨hzb, hDz⟩)
      · exact ⟨hlam, Or.inr rfl⟩
      · exact ⟨hzb, Or.inl hDz⟩
    · rintro ⟨hzb, hDz | rfl⟩
      · exact Or.inr ⟨hzb, hDz⟩
      · exact Or.inl rfl
  have hlam_not_S : lam ∉ S := fun hlamS ↦ hD_lam ((hS_iff lam).1 hlamS).2
  have hint := circleIntegral_div_entire_eq_sum_residues hN hD₁ hR hsph₁ (insert lam S) hS₁
  rw [Finset.sum_insert hlam_not_S] at hint
  have hres_lam : TauCeti.Contour.residue (fun μ ↦ g μ / D₁ μ) lam = g lam / D lam := by
    have hD₁_an : AnalyticAt ℂ D₁ lam := hD₁.analyticAt lam
    have hD₁_0 : D₁ lam = 0 := by simp [D₁]
    have hderiv_D₁ : deriv D₁ lam = D lam := by
      have hd : HasDerivAt D₁ (deriv D lam * (lam - lam) + D lam * 1) lam :=
        (hD.differentiableAt.hasDerivAt).mul ((hasDerivAt_id lam).sub_const lam)
      rw [hd.deriv]
      ring
    rw [TauCeti.Contour.residue_div_of_zero_deriv_ne_zero (hN.analyticAt lam) hD₁_an hD₁_0
      (by rwa [hderiv_D₁]), hderiv_D₁]
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  dsimp only [D₁] at hint hres_lam
  rw [hint, hres_lam, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]

/-- Simple-zero specialization of `meromorphicCauchy_div_circle` (used in Theorem 3.2 of
`arXiv:2402.05697v1` to evaluate the contour residue sum over simple eigenvalues). -/
theorem meromorphicCauchy_div_circle_of_simple {g D : ℂ → ℂ} (hN : Differentiable ℂ g)
    (hD : Differentiable ℂ D) {R : ℝ} (hR : 0 < R)
    (hsph : ∀ z ∈ Metric.sphere 0 R, D z ≠ 0)
    {lam : ℂ} (hlam : lam ∈ Metric.ball 0 R) (hD_lam : D lam ≠ 0)
    (S : Finset ℂ) (hS : (S : Set ℂ) = {z ∈ Metric.ball 0 R | D z = 0})
    (hsimple : ∀ z₀ ∈ S, deriv D z₀ ≠ 0) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∮ μ in C(0, R), g μ / (D μ * (μ - lam))) =
      g lam / D lam + ∑ z₀ ∈ S, (g z₀ / deriv D z₀) / (z₀ - lam) := by
  rw [meromorphicCauchy_div_circle hN hD hR hsph hlam hD_lam S hS]
  congr 1
  refine Finset.sum_congr rfl fun z₀ hz₀ ↦ ?_
  have hz₀_mem : z₀ ∈ (S : Set ℂ) := Finset.mem_coe.2 hz₀
  rw [hS] at hz₀_mem
  have hz₀_ne_lam : z₀ ≠ lam := fun h ↦ hD_lam (h ▸ hz₀_mem.2)
  let D₁ : ℂ → ℂ := fun μ ↦ D μ * (μ - lam)
  have hD₁ : Differentiable ℂ D₁ := hD.mul (differentiable_id.sub (differentiable_const lam))
  have hD₁_0 : D₁ z₀ = 0 := by simp [D₁, hz₀_mem.2]
  have hderiv_D₁ : deriv D₁ z₀ = deriv D z₀ * (z₀ - lam) := by
    have hd : HasDerivAt D₁ (deriv D z₀ * (z₀ - lam) + D z₀ * 1) z₀ :=
      (hD.differentiableAt.hasDerivAt).mul ((hasDerivAt_id z₀).sub_const lam)
    rw [hd.deriv, hz₀_mem.2]
    ring
  have hderiv_ne : deriv D₁ z₀ ≠ 0 := by
    rw [hderiv_D₁]
    exact mul_ne_zero (hsimple z₀ hz₀) (sub_ne_zero.2 hz₀_ne_lam)
  have hres := TauCeti.Contour.residue_div_of_zero_deriv_ne_zero
    (hN.analyticAt z₀) (hD₁.analyticAt z₀) hD₁_0 hderiv_ne
  rw [hderiv_D₁, div_mul_eq_div_div] at hres
  exact hres

end Papers.arxiv_2402_05697
