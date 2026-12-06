module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William D. Banks, "Shifting the ordinates
   of zeros of the Riemann zeta function", arXiv:2405.11084, https://arxiv.org/abs/2405.11084,
   DOI: https://doi.org/10.1515/forum-2024-0095. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11084.ContourSetup
public import Papers.arxiv_2405_11084.LittlewoodZetaBound

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2405_11084.ConditionalZetaBounds
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.LogDerivFTC
import TauCeti.Analysis.Contour.Residue.Basic
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma

/-!
# Horizontal and Reflected Contour Estimates (`I₂`, `I₄`, and `I₃`)

This module formalizes the remaining contour estimates of Section 3.2 of W. D. Banks,
*Shifting the ordinates of zeros of the Riemann zeta function* (`arXiv:2405.11084v2`):

1. **Canonical Littlewood exponent (`littlewoodShiftExp`)**:
   the absolute exponent $\lambda > 0$ from `norm_riemannZeta_shift_le_rpow`, with
   `littlewoodShiftExp_pos` and `littlewoodShiftExp_spec`.
2. **Horizontal contour bounds (`contourI2_bound`, `contourI4_bound`)**:
   using the local partial fraction of $\zeta'/\zeta$ and Gonek's vertical contour shift
   to $T_j + 10i$, proving $I_2, I_4 \ll \mathbf{T} \mathscr{L}^{-\Theta + \lambda + 1}$.
3. **Reflected left-vertical contour identity (`contourI3_eq_contourJ_sum_add_error`)**:
   applying the functional equations of $\zeta(s+iy)$ and $(\zeta'/\zeta)(s)$, substituting
   $s \mapsto 1 - s$, and shifting the vertical segment from $\mathrm{Re}\,s = b'$ to $c$ to
   obtain $I_3 = J_1 + J_2 + J_3 + O(\mathbf{T}^{1/2} \mathscr{L}^{\lambda + 1})$.

## Main declarations

* `Papers.arxiv_2405_11084.littlewoodShiftExp`
* `Papers.arxiv_2405_11084.littlewoodShiftExp_pos`
* `Papers.arxiv_2405_11084.littlewoodShiftExp_spec`
* `Papers.arxiv_2405_11084.contourI2_bound` (`\eqref{eq:I2result}`)
* `Papers.arxiv_2405_11084.contourI4_bound` (`\eqref{eq:I4result}`)
* `Papers.arxiv_2405_11084.contourI3_eq_contourJ_sum_add_error` (`\eqref{eq:I3Js equation}`)

## Source correspondence

* `shiftzeta_v2.tex` (`arXiv:2405.11084v2`, Section 3.2):
  - `\eqref{eq:I2result}`: `contourI2_bound`.
  - `\eqref{eq:I4result}`: `contourI4_bound`.
  - `\eqref{eq:I3Js equation}`: `contourI3_eq_contourJ_sum_add_error`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_11084

open Complex Real Filter Set Finset MeasureTheory Metric intervalIntegral
open scoped Topology ArithmeticFunction Interval

/-! ### Section 1: Canonical Littlewood exponent `λ` -/

/-- Absolute constant `λ > 0` from the conditional Littlewood bound
`norm_riemannZeta_shift_le_rpow`. -/
noncomputable def littlewoodShiftExp (hRH : RiemannHypothesis) : ℝ :=
  Classical.choose (norm_riemannZeta_shift_le_rpow hRH)

/-- Positivity of `littlewoodShiftExp hRH`. -/
lemma littlewoodShiftExp_pos (hRH : RiemannHypothesis) : 0 < littlewoodShiftExp hRH :=
  (Classical.choose_spec (norm_riemannZeta_shift_le_rpow hRH)).1

/-- Shifted-strip Littlewood bound at the canonical exponent `littlewoodShiftExp hRH`. -/
lemma littlewoodShiftExp_spec (hRH : RiemannHypothesis) (y : ℝ) :
    ∃ T₀ > 0, ∀ (Tbf : ℝ) (s : ℂ),
      T₀ ≤ Tbf → 1 / 2 - 1 / Real.log (Real.log Tbf) ≤ s.re →
      (1 / 100 : ℝ) * Tbf ≤ |s.im| → |s.im| ≤ 100 * Tbf →
      ‖riemannZeta (s + (y : ℂ) * Complex.I)‖ ≤
        (subExpScale Tbf) ^ littlewoodShiftExp hRH ∧
      ‖riemannZeta (s - (y : ℂ) * Complex.I)‖ ≤
        (subExpScale Tbf) ^ littlewoodShiftExp hRH :=
  (Classical.choose_spec (norm_riemannZeta_shift_le_rpow hRH)).2 y

/-! ### Section 2: Shared RH, zero-count, and analyticity helpers -/

private lemma riemannZeta_re_eq_half_of_pos (hRH : RiemannHypothesis) {s : ℂ}
    (hs_pos : 0 < s.re) (hz : riemannZeta s = 0) : s.re = 1 / 2 := by
  have hs1 : s ≠ 1 := fun h ↦ riemannZeta_ne_zero_of_one_le_re (by rw [h, one_re]) hz
  have htriv : ¬ ∃ n : ℕ, s = -2 * (n + 1) := by
    rintro ⟨n, rfl⟩
    have hre : ((-2 : ℂ) * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact hRH s hz htriv hs1

private lemma re_eq_half_of_mem_box (hRH : RiemannHypothesis) {T : ℝ} {ρ : ℂ}
    (hρ : ρ ∈ RiemannZeta.zetaZerosInBox 0 T) : ρ.re = 1 / 2 :=
  riemannZeta_re_eq_half_of_pos hRH (RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hρ).1
    (RiemannZeta.mem_zetaZerosInBox.mp hρ).1

private lemma exists_sum_zetaZeroOrder_near_strip_le :
    ∃ C > 0, ∀ (s₀ : ℝ), 10 ≤ |s₀| →
      ∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 (|s₀| + 1)).filter (fun ρ ↦ |ρ.im - s₀| < 1),
        (RiemannZeta.zetaZeroOrder ρ : ℝ) ≤ C * Real.log (|s₀| + 2) := by
  obtain ⟨C_u, hC_u, hunit⟩ := RiemannZeta.exists_zetaZeroCount_unit_strip_le
  refine ⟨2 * C_u, by positivity, fun s₀ hs₀ ↦ ?_⟩
  set t₀ : ℝ := |s₀|
  set S_box := (RiemannZeta.zetaZerosInBox 0 (t₀ + 1)).filter (fun ρ ↦ |ρ.im - s₀| < 1)
  set A₁ := RiemannZeta.zetaZerosInBox 0 t₀ \ RiemannZeta.zetaZerosInBox 0 (t₀ - 1)
  set A₂ := RiemannZeta.zetaZerosInBox 0 (t₀ + 1) \ RiemannZeta.zetaZerosInBox 0 t₀
  have hsub : S_box ⊆ A₁ ∪ A₂ := by
    intro ρ hρ
    obtain ⟨hbox, him_diff⟩ := Finset.mem_filter.mp hρ
    obtain ⟨hζ, h0, h1, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp hbox
    have hgt : t₀ - 1 < |ρ.im| := by
      have htri : |s₀| - |ρ.im| ≤ |ρ.im - s₀| := by
        simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub s₀ ρ.im
      linarith
    rcases le_or_gt |ρ.im| t₀ with hle | hgt_t₀
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
        ⟨RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, h0, h1, hle⟩, fun hb ↦ by
          linarith [(RiemannZeta.mem_zetaZerosInBox.mp hb).2.2.2]⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hbox, fun hb ↦ by
        linarith [(RiemannZeta.mem_zetaZerosInBox.mp hb).2.2.2]⟩)
  have hcount_diff : ∀ T : ℝ, 0 ≤ T →
      ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 (T + 1) \ RiemannZeta.zetaZerosInBox 0 T,
        (RiemannZeta.zetaZeroOrder ρ : ℝ) ≤ C_u * Real.log (T + 2) := by
    intro T hT
    have hsubT : RiemannZeta.zetaZerosInBox 0 T ⊆ RiemannZeta.zetaZerosInBox 0 (T + 1) := by
      intro ρ hρ
      obtain ⟨hζ, h0, h1, him⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
      exact RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, h0, h1, by linarith⟩
    have hdiff : RiemannZeta.zetaZeroCount 0 (T + 1) - RiemannZeta.zetaZeroCount 0 T =
        ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 (T + 1) \ RiemannZeta.zetaZerosInBox 0 T,
          RiemannZeta.zetaZeroOrder ρ := by
      have hzc : ∀ U : ℝ, RiemannZeta.zetaZeroCount 0 U =
          ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 U, RiemannZeta.zetaZeroOrder ρ := fun _ ↦ rfl
      rw [hzc (T + 1), hzc T]
      have hadd := Finset.sum_sdiff (f := RiemannZeta.zetaZeroOrder) hsubT
      omega
    have hc := hunit T hT; rw [hdiff] at hc; simpa using hc
  have hA₁ : ∑ ρ ∈ A₁, (RiemannZeta.zetaZeroOrder ρ : ℝ) ≤ C_u * Real.log (t₀ + 1) := by
    have h := hcount_diff (t₀ - 1) (by linarith)
    rwa [show t₀ - 1 + 1 = t₀ by ring, show t₀ - 1 + 2 = t₀ + 1 by ring] at h
  have hA₂ : ∑ ρ ∈ A₂, (RiemannZeta.zetaZeroOrder ρ : ℝ) ≤ C_u * Real.log (t₀ + 2) :=
    hcount_diff t₀ (by positivity)
  have hdisj : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun ρ h1 h2 ↦
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
  have hlog_le : Real.log (t₀ + 1) ≤ Real.log (t₀ + 2) :=
    Real.log_le_log (by linarith) (by linarith)
  calc ∑ ρ ∈ S_box, (RiemannZeta.zetaZeroOrder ρ : ℝ)
      ≤ ∑ ρ ∈ A₁ ∪ A₂, (RiemannZeta.zetaZeroOrder ρ : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ Nat.cast_nonneg _)
    _ = (∑ ρ ∈ A₁, (RiemannZeta.zetaZeroOrder ρ : ℝ)) +
          (∑ ρ ∈ A₂, (RiemannZeta.zetaZeroOrder ρ : ℝ)) := Finset.sum_union hdisj
    _ ≤ C_u * Real.log (t₀ + 1) + C_u * Real.log (t₀ + 2) := add_le_add hA₁ hA₂
    _ ≤ 2 * C_u * Real.log (t₀ + 2) := by
        nlinarith only [mul_le_mul_of_nonneg_left hlog_le hC_u.le]

private lemma differentiableAt_digamma_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) :
    DifferentiableAt ℂ Complex.digamma z := by
  have hS_open : IsOpen {w : ℂ | w.im ≠ 0} := isOpen_ne.preimage Complex.continuous_im
  have hne : ∀ w ∈ {w : ℂ | w.im ≠ 0}, ∀ m : ℕ, w ≠ -(m : ℂ) := fun w hw m h ↦
    hw (by simpa using congrArg Complex.im h)
  have hΓ_diff : DifferentiableOn ℂ Complex.Gamma {w : ℂ | w.im ≠ 0} := fun w hw ↦
    (Complex.differentiableAt_Gamma w (hne w hw)).differentiableWithinAt
  have hΓ_an : AnalyticAt ℂ Complex.Gamma z := hΓ_diff.analyticAt (hS_open.mem_nhds hz)
  have hld : logDeriv Complex.Gamma = fun w ↦ deriv Complex.Gamma w / Complex.Gamma w :=
    funext fun w ↦ logDeriv_apply Complex.Gamma w
  rw [Complex.digamma_def, hld]
  exact (hΓ_an.deriv.div hΓ_an (Complex.Gamma_ne_zero (hne z hz))).differentiableAt

private lemma differentiableAt_chiFactor_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) :
    DifferentiableAt ℂ PaperLib.RiemannZeta.chiFactor z := by
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hsub : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - w) z :=
    (differentiableAt_const 1).sub differentiableAt_id
  have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ (2 * (Real.pi : ℂ)) ^ (-(1 - w))) z :=
    hsub.neg.const_cpow (Or.inl h2pi)
  have hΓ_ne : ∀ m : ℕ, 1 - z ≠ -(m : ℂ) := fun m hm ↦ by
    have him := congrArg Complex.im hm
    simp only [sub_im, one_im, zero_sub, neg_im, natCast_im, neg_zero] at him
    exact hz (neg_eq_zero.mp him)
  have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma (1 - w)) z :=
    (Complex.differentiableAt_Gamma _ hΓ_ne).comp z hsub
  have h3 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.cos ((Real.pi : ℂ) * (1 - w) / 2)) z :=
    Complex.differentiableAt_cos.comp z (((differentiableAt_const _).mul hsub).div_const 2)
  change DifferentiableAt ℂ (fun w : ℂ ↦
    (2 : ℂ) * (2 * (Real.pi : ℂ)) ^ (-(1 - w)) * Complex.Gamma (1 - w) *
      Complex.cos ((Real.pi : ℂ) * (1 - w) / 2)) z
  exact (((differentiableAt_const 2).mul h1).mul h2).mul h3

private lemma norm_digamma_le_of_two_mul_abs_re_le_abs_im {z : ℂ}
    (him : 1 ≤ |z.im|) (hre : 2 * |z.re| ≤ |z.im|) :
    ‖Complex.digamma z‖ ≤ 17 + Real.log ‖z‖ + Real.pi := by
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, zero_im, abs_zero] at him; linarith
  have hnorm_ge1 : 1 ≤ ‖z‖ := him.trans (Complex.abs_im_le_norm z)
  have harg_le : |z.arg| ≤ Real.pi - Real.pi / 3 := by
    have hcos_le : Real.cos (Real.pi - Real.pi / 3) ≤ Real.cos |z.arg| := by
      rw [Real.cos_pi_sub, Real.cos_pi_div_three, Real.cos_abs, Complex.cos_arg hz0,
        le_div_iff₀ (norm_pos_iff.mpr hz0)]
      have hre_le : |z.re| ≤ (1 / 2 : ℝ) * ‖z‖ := by linarith [Complex.abs_im_le_norm z]
      linarith [neg_abs_le z.re]
    by_contra hlt; push Not at hlt
    have hlt_cos := Real.strictAntiOn_cos
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨abs_nonneg _, Complex.abs_arg_le_pi z⟩ hlt
    linarith
  have hsect := Complex.norm_digamma_sub_log_le_of_abs_arg_le
    (by positivity : (0 : ℝ) < Real.pi / 3) (by linarith [Real.pi_pos]) harg_le
  rw [Real.cos_pi_div_three] at hsect
  have h17 : (1 + 4 / (1 - (1 / 2 : ℝ)) ^ 2) / ‖z‖ ≤ 17 := by
    rw [show (1 + 4 / (1 - (1 / 2 : ℝ)) ^ 2 : ℝ) = 17 by norm_num]
    exact div_le_self (by norm_num) hnorm_ge1
  have hlog_norm : ‖Complex.log z‖ ≤ Real.log ‖z‖ + Real.pi := by
    have hdecomp : Complex.log z = (Real.log ‖z‖ : ℂ) + (z.arg : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [Complex.log_re, Complex.log_im]
    rw [hdecomp]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hnorm_ge1), norm_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    linarith [Complex.abs_arg_le_pi z]
  have htri : ‖Complex.digamma z‖ ≤ ‖Complex.digamma z - Complex.log z‖ + ‖Complex.log z‖ := by
    simpa [sub_add_cancel] using norm_add_le (Complex.digamma z - Complex.log z) (Complex.log z)
  linarith

private lemma log_mul_log_log_le_subExpScale {Tbf : ℝ} (hTbf : Real.exp (Real.exp 7) ≤ Tbf) :
    Real.log Tbf * Real.log (Real.log Tbf) ≤ subExpScale Tbf := by
  obtain ⟨hlog1096, _, _⟩ := log_log_ge_seven_of_exp_exp_seven_le hTbf
  obtain ⟨_, _, hlog2_le_L, _⟩ := subExpScale_bounds hTbf
  have hll_le_l : Real.log (Real.log Tbf) ≤ Real.log Tbf := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log Tbf)]
  exact ((mul_le_mul_of_nonneg_left hll_le_l (by linarith)).trans_eq (sq _).symm).trans hlog2_le_L

private lemma leftAbscissa_mem_Ioo {Tbf : ℝ} (hTbf : Real.exp (Real.exp 7) ≤ Tbf) :
    0 < leftAbscissa Tbf ∧ leftAbscissa Tbf < 1 / 2 := by
  obtain ⟨_, hll7, _⟩ := log_log_ge_seven_of_exp_exp_seven_le hTbf
  have h1 : 1 / Real.log (Real.log Tbf) ≤ 1 / 7 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) hll7
  have hpos : 0 < 1 / Real.log (Real.log Tbf) := by positivity
  change 0 < 1 / 2 - 1 / Real.log (Real.log Tbf) ∧
    1 / 2 - 1 / Real.log (Real.log Tbf) < 1 / 2
  exact ⟨by linarith, by linarith⟩

/-! ### Section 3: Horizontal contour bounds (`I₂` and `I₄`) -/

private lemma horiz_zero_term_norm_le (hRH : RiemannHypothesis) {y Theta x Tbf t₀ lam : ℝ}
    {ρ : ℂ} (hy : y ≠ 0)
    (hlam_spec : ∀ s : ℂ,
      1 / 2 - 1 / Real.log (Real.log Tbf) ≤ s.re →
      (1 / 100 : ℝ) * Tbf ≤ |s.im| → |s.im| ≤ 100 * Tbf →
      ‖riemannZeta (s + (y : ℂ) * Complex.I)‖ ≤ (subExpScale Tbf) ^ lam)
    (hTbf : Real.exp (Real.exp 7) ≤ Tbf) (hTheta2 : 2 ≤ Theta)
    (hll_Theta : Theta ^ 2 ≤ Real.log (Real.log Tbf))
    (hx_pos : 0 < x) (hx_ge1 : 1 ≤ x) (hx_hi : x ≤ primeScaleUpper y Tbf Theta)
    (hxc : x ^ rightAbscissa x = Real.exp 1 * x)
    (hc_gt1 : 1 < rightAbscissa x) (hc_le2 : rightAbscissa x ≤ 2)
    (ht₀_10 : 10 * (|y| + 1) ≤ t₀) (ht₀_lo : (1 / 2 : ℝ) * Tbf ≤ t₀)
    (ht₀_hi : t₀ ≤ (4 / 3 : ℝ) * Tbf)
    (hρ_box : ρ ∈ (RiemannZeta.zetaZerosInBox 0 (t₀ + 1)).filter (fun r ↦ |r.im - t₀| < 1))
    (hρ_ne : ρ.im ≠ t₀) :
    ‖∫ σ in leftAbscissa Tbf..rightAbscissa x,
        riemannZeta ((σ : ℂ) + (t₀ : ℂ) * Complex.I + (y : ℂ) * Complex.I) *
          (x : ℂ) ^ ((σ : ℂ) + (t₀ : ℂ) * Complex.I) /
          ((σ : ℂ) + (t₀ : ℂ) * Complex.I - ρ)‖ ≤
      (2 * Real.pi * Real.exp (Real.pi / (2 * |y|)) +
        22 * Real.exp (1 + Real.pi / |y|)) * (Tbf * (subExpScale Tbf) ^ (-Theta + lam)) +
      (10 * Real.exp (1 + Real.pi / |y|)) *
        Real.log (Real.log Tbf) * (Tbf * (subExpScale Tbf) ^ (-Theta + lam)) := by
  let b : ℝ := leftAbscissa Tbf
  let c : ℝ := rightAbscissa x
  let L_scale : ℝ := subExpScale Tbf
  obtain ⟨_, hll7, hT65536⟩ := log_log_ge_seven_of_exp_exp_seven_le hTbf
  obtain ⟨hL_gt1, _, _, _⟩ := subExpScale_bounds hTbf
  have hTbf_pos : 0 < Tbf := lt_of_lt_of_le (Real.exp_pos _) hTbf
  have hL_pos : 0 < L_scale := lt_of_lt_of_le zero_lt_one hL_gt1.le
  have hll_pos : 0 < Real.log (Real.log Tbf) := by linarith
  obtain ⟨hb_gt0, hb_lt_half⟩ : 0 < b ∧ b < 1 / 2 := leftAbscissa_mem_Ioo hTbf
  have hb_le_c : b ≤ c := by linarith
  have hcb_le2 : c - b ≤ 2 := by linarith
  have ht₀_ge10 : 10 ≤ t₀ := by linarith [abs_nonneg y]
  have hpi_y_pos : 0 < Real.pi / |y| := div_pos Real.pi_pos (abs_pos.mpr hy)
  obtain ⟨hρ_mem, hρ_im_diff⟩ := Finset.mem_filter.mp hρ_box
  have hρ_half : ρ.re = 1 / 2 := re_eq_half_of_mem_box hRH hρ_mem
  have hρ_im_lo : t₀ - 1 < ρ.im := by linarith [(abs_lt.mp hρ_im_diff).1]
  have hρ_im_hi : ρ.im < t₀ + 1 := by linarith [(abs_lt.mp hρ_im_diff).2]
  have hxc_le : x ^ c ≤ Real.exp (1 + Real.pi / |y|) * (Tbf * L_scale ^ (-Theta)) := by
    rw [hxc]; have h1 : x ≤ Real.exp (Real.pi / |y|) * (Tbf * L_scale ^ (-Theta)) := hx_hi
    exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le).trans_eq (by rw [Real.exp_add]; ring)
  let g : ℂ → ℂ := fun s ↦ riemannZeta (s + (y : ℂ) * Complex.I) * (x : ℂ) ^ s
  let F : ℂ → ℂ := fun s ↦ g s / (s - ρ)
  let z_bl : ℂ := (b : ℂ) + (t₀ : ℂ) * Complex.I
  let w_tr : ℂ := (c : ℂ) + ((t₀ + 10 : ℝ) : ℂ) * Complex.I
  have hz_re : z_bl.re = b := by simp [z_bl]
  have hz_im : z_bl.im = t₀ := by simp [z_bl]
  have hw_re : w_tr.re = c := by simp [w_tr]
  have hw_im : w_tr.im = t₀ + 10 := by simp [w_tr]
  have hmem_rect : ∀ σ' t' : ℝ, b ≤ σ' → σ' ≤ c → t₀ ≤ t' → t' ≤ t₀ + 10 →
      (σ' : ℂ) + (t' : ℂ) * Complex.I ∈ Complex.Rectangle z_bl w_tr := by
    intro σ' t' h1 h2 h3 h4; dsimp [Complex.Rectangle]
    rw [Complex.mem_reProdIm, hz_re, hz_im, hw_re, hw_im,
      Set.uIcc_of_le hb_le_c, Set.uIcc_of_le (by linarith), Set.mem_Icc, Set.mem_Icc]
    exact ⟨⟨by simpa using h1, by simpa using h2⟩, ⟨by simpa using h3, by simpa using h4⟩⟩
  have hF_bd : ∀ s ∈ Complex.Rectangle z_bl w_tr, ∀ d : ℝ, 0 < d → d ≤ ‖s - ρ‖ →
      ‖F s‖ ≤ d⁻¹ * (Real.exp (1 + Real.pi / |y|) * (Tbf * L_scale ^ (-Theta + lam))) := by
    intro s hs d hd hden; dsimp [Complex.Rectangle] at hs
    rw [Complex.mem_reProdIm, hz_re, hz_im, hw_re, hw_im,
      Set.uIcc_of_le hb_le_c, Set.uIcc_of_le (by linarith), Set.mem_Icc, Set.mem_Icc] at hs
    have hsim_pos : 0 < s.im := by linarith [hs.2.1]
    have hζs : ‖riemannZeta (s + (y : ℂ) * Complex.I)‖ ≤ L_scale ^ lam := by
      refine hlam_spec s hs.1.1 ?_ ?_
      · rw [abs_of_pos hsim_pos]; linarith [hs.2.1]
      · rw [abs_of_pos hsim_pos]; linarith [hs.2.2]
    have hxs : ‖(x : ℂ) ^ s‖ ≤ Real.exp (1 + Real.pi / |y|) * (Tbf * L_scale ^ (-Theta)) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
      exact (Real.rpow_le_rpow_of_exponent_le hx_ge1 hs.1.2).trans hxc_le
    have hL_comb : L_scale ^ (-Theta) * L_scale ^ lam = L_scale ^ (-Theta + lam) :=
      (Real.rpow_add hL_pos _ _).symm
    dsimp [F, g]; rw [norm_div, div_eq_inv_mul, norm_mul]
    exact (mul_le_mul (inv_anti₀ hd hden) (mul_le_mul hζs hxs (norm_nonneg _)
      (Real.rpow_nonneg hL_pos.le _)) (by positivity) (by positivity)).trans_eq
      (by rw [← hL_comb]; ring)
  have hrect_J : ∫ σ in b..c, F ((σ : ℂ) + (t₀ : ℂ) * Complex.I) =
      (if t₀ < ρ.im then 2 * (Real.pi : ℂ) * Complex.I * g ρ else 0) +
        (∫ σ in b..c, F ((σ : ℂ) + ((t₀ + 10 : ℝ) : ℂ) * Complex.I)) -
        Complex.I • (∫ t in t₀..(t₀ + 10), F ((c : ℂ) + (t : ℂ) * Complex.I)) +
        Complex.I • (∫ t in t₀..(t₀ + 10), F ((b : ℂ) + (t : ℂ) * Complex.I)) := by
    let U : Set ℂ := {s : ℂ | |y| + 1 < s.im}
    have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
    have hRect_sub : Complex.Rectangle z_bl w_tr ⊆ U := fun s hs ↦ by
      dsimp [Complex.Rectangle] at hs
      rw [Complex.mem_reProdIm, hz_re, hz_im, hw_re, hw_im, Set.uIcc_of_le hb_le_c,
        Set.uIcc_of_le (by linarith : t₀ ≤ t₀ + 10), Set.mem_Icc, Set.mem_Icc] at hs
      change |y| + 1 < s.im; linarith [hs.2.1, abs_nonneg y]
    have hg_anal : ∀ s ∈ U, AnalyticAt ℂ g s := fun s hs ↦ by
      have hsy_ne1 : s + (y : ℂ) * Complex.I ≠ 1 := fun h1 ↦ by
        have him := congrArg Complex.im h1; simp at him
        change |y| + 1 < s.im at hs; linarith [neg_abs_le y]
      have hcp : AnalyticAt ℂ (fun z : ℂ ↦ (x : ℂ) ^ z) s :=
        (Differentiable.const_cpow differentiable_id
          (Or.inl (Complex.ofReal_ne_zero.mpr hx_pos.ne'))).analyticAt s
      exact ((analyticOn_riemannZeta (s + (y : ℂ) * Complex.I) hsy_ne1).comp_of_eq
        (analyticAt_id.add analyticAt_const) rfl).mul hcp
    split_ifs with hρ_gt
    · have hF_diff : DifferentiableOn ℂ F (U \ ((({ρ} : Finset ℂ) : Finset ℂ) : Set ℂ)) := by
        intro s ⟨hsU, hsρ⟩
        exact ((hg_anal s hsU).differentiableAt.div (differentiableAt_id.sub_const ρ)
          (sub_ne_zero.mpr (by simpa using hsρ))).differentiableWithinAt
      have hF_mer : ∀ s ∈ ({ρ} : Finset ℂ), s ∈ U → MeromorphicAt F s := by
        intro s hs hsU
        obtain rfl := Finset.mem_singleton.mp hs
        have heq : F = fun z ↦ g z * (z - s)⁻¹ := by ext z; simp [F, div_eq_mul_inv]
        rw [heq]
        exact (hg_anal s hsU).meromorphicAt.mul (TauCeti.Contour.meromorphicAt_sub_inv s)
      have hfront_off : ∀ s ∈ frontier (Complex.Rectangle z_bl w_tr),
          s ∉ (({ρ} : Finset ℂ) : Set ℂ) := by
        intro s hsfront hmem
        have hsρ : s = ρ := by simpa using hmem
        subst hsρ
        rw [Complex.frontier_rectangle, hz_re, hz_im, hw_re, hw_im, Set.uIcc_of_le hb_le_c,
          Set.uIcc_of_le (by linarith : t₀ ≤ t₀ + 10)] at hsfront
        simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff,
          Set.mem_singleton_iff, hρ_half] at hsfront
        rcases hsfront with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> linarith
      have hclosed : Complex.rectBoundary z_bl w_tr 0 = Complex.rectBoundary z_bl w_tr 4 :=
        (Complex.rectBoundary_zero z_bl w_tr).trans (Complex.rectBoundary_four z_bl w_tr).symm
      have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous hU_open hF_diff hF_mer
        (Complex.isPiecewiseC1On_rectBoundary z_bl w_tr)
        (fun u _ ↦ hRect_sub (Complex.rectBoundary_mem_rectangle u)) hclosed
        (fun u _ ↦ hfront_off _ (Complex.rectBoundary_mem_frontier u))
        (TauCeti.Contour.isNullHomologous_rectBoundary hRect_sub)
      have hrect_int := Complex.integral_rectBoundary (hF_diff.continuousOn.mono fun s hs ↦
        ⟨hRect_sub ((Complex.isClosed_rectangle z_bl w_tr).frontier_subset hs), hfront_off s hs⟩)
      rw [hz_re, hz_im, hw_re, hw_im] at hrect_int
      rw [hrect_int] at hres
      have hw : TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 ρ = 1 :=
        TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
          rw [Complex.mem_reProdIm, hz_re, hz_im, hw_re, hw_im, Set.mem_Ioo, Set.mem_Ioo,
            hρ_half]
          exact ⟨⟨hb_lt_half, by linarith⟩, ⟨hρ_gt, by linarith⟩⟩)
      have hres_ρ : TauCeti.Contour.residue F ρ = g ρ := by
        have hρ_U : ρ ∈ U := by change |y| + 1 < ρ.im; linarith [abs_nonneg y]
        simpa [F] using TauCeti.Contour.residue_div_sub_pow_of_analyticAt (hg_anal ρ hρ_U) 0
      rw [Finset.sum_singleton, hw, one_mul, hres_ρ] at hres
      linear_combination hres
    · have hρ_lt : ρ.im < t₀ := lt_of_le_of_ne (not_lt.mp hρ_gt) hρ_ne
      have hF_diff : DifferentiableOn ℂ F ([[z_bl.re, w_tr.re]] ×ℂ [[z_bl.im, w_tr.im]]) := by
        intro s hs
        have hsub : s - ρ ≠ 0 := fun h0 ↦ by
          have him := congrArg Complex.im h0
          rw [Complex.mem_reProdIm, hz_re, hz_im, hw_re, hw_im, Set.uIcc_of_le hb_le_c,
            Set.uIcc_of_le (by linarith : t₀ ≤ t₀ + 10), Set.mem_Icc, Set.mem_Icc] at hs
          simp only [sub_im, zero_im] at him; linarith [hs.2.1]
        exact ((hg_anal s (hRect_sub hs)).differentiableAt.div
          (differentiableAt_id.sub_const ρ) hsub).differentiableWithinAt
      have hbot := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F z_bl w_tr hF_diff
      rw [hz_re, hz_im, hw_re, hw_im] at hbot
      rw [zero_add]; linear_combination hbot
  have hres_bd : (if t₀ < ρ.im then ‖2 * (Real.pi : ℂ) * Complex.I * g ρ‖ else 0) ≤
      (2 * Real.pi * Real.exp (Real.pi / (2 * |y|))) * (Tbf * L_scale ^ (-Theta + lam)) := by
    split_ifs with hgt
    · have hρ_pos : 0 < ρ.im := by linarith
      have hζ_ρ : ‖riemannZeta (ρ + (y : ℂ) * Complex.I)‖ ≤ L_scale ^ lam := by
        refine hlam_spec ρ (by rw [hρ_half]; linarith [one_div_pos.mpr hll_pos]) ?_ ?_
        · rw [abs_of_pos hρ_pos]; linarith only [hρ_im_lo, ht₀_lo, hT65536]
        · rw [abs_of_pos hρ_pos]; linarith only [hρ_im_hi, ht₀_hi, hT65536]
      have hx_ρ : ‖(x : ℂ) ^ ρ‖ ≤
          Real.exp (Real.pi / (2 * |y|)) * Tbf ^ (1 / 2 : ℝ) * L_scale ^ (-Theta / 2) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, hρ_half]
        have hx_le' : x ≤ Real.exp (Real.pi / |y|) * (Tbf * L_scale ^ (-Theta)) := hx_hi
        have h1 : (Real.exp (Real.pi / |y|)) ^ (1 / 2 : ℝ) = Real.exp (Real.pi / (2 * |y|)) := by
          rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1; ring
        have h2 : (L_scale ^ (-Theta)) ^ (1 / 2 : ℝ) = L_scale ^ (-Theta / 2) := by
          rw [← Real.rpow_mul hL_pos.le]; congr 1; ring
        refine (Real.rpow_le_rpow hx_pos.le hx_le' (by norm_num)).trans_eq ?_
        rw [Real.mul_rpow (Real.exp_pos _).le (by positivity),
          Real.mul_rpow hTbf_pos.le (by positivity), h1, h2]; ring
      have hL_half : L_scale ^ (Theta / 2) ≤ Tbf ^ (1 / 2 : ℝ) := by
        have hΘ_le_ll : Theta ≤ Real.log (Real.log Tbf) :=
          (by nlinarith only [hTheta2] : Theta ≤ Theta ^ 2).trans hll_Theta
        have hratio : Theta / (2 * Real.log (Real.log Tbf)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        change (Real.exp (Real.log Tbf / Real.log (Real.log Tbf))) ^ (Theta / 2) ≤ _
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, Real.rpow_def_of_pos hTbf_pos]
        exact Real.exp_le_exp.mpr ((show (Real.log Tbf / Real.log (Real.log Tbf)) * (Theta / 2) =
          Real.log Tbf * (Theta / (2 * Real.log (Real.log Tbf))) by ring).trans_le
          (mul_le_mul_of_nonneg_left hratio (Real.log_pos (by linarith)).le))
      have hT_half : Tbf ^ (1 / 2 : ℝ) * L_scale ^ (-Theta / 2) ≤ Tbf * L_scale ^ (-Theta) := by
        have hsplit : L_scale ^ (-Theta / 2) = L_scale ^ (-Theta) * L_scale ^ (Theta / 2) := by
          rw [← Real.rpow_add hL_pos]; congr 1; ring
        calc Tbf ^ (1 / 2 : ℝ) * L_scale ^ (-Theta / 2)
            = L_scale ^ (-Theta) * (Tbf ^ (1 / 2 : ℝ) * L_scale ^ (Theta / 2)) := by
              rw [hsplit]; ring
          _ ≤ L_scale ^ (-Theta) * (Tbf ^ (1 / 2 : ℝ) * Tbf ^ (1 / 2 : ℝ)) := by gcongr
          _ = Tbf * L_scale ^ (-Theta) := by rw [← Real.rpow_add hTbf_pos]; norm_num; ring
      have hL_comb : L_scale ^ (-Theta) * L_scale ^ lam = L_scale ^ (-Theta + lam) :=
        (Real.rpow_add hL_pos _ _).symm
      have hnorm_pref : ‖2 * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      rw [norm_mul, hnorm_pref]; dsimp [g]; rw [norm_mul]
      calc 2 * Real.pi * (‖riemannZeta (ρ + (y : ℂ) * Complex.I)‖ * ‖(x : ℂ) ^ ρ‖)
          ≤ 2 * Real.pi * Real.exp (Real.pi / (2 * |y|)) *
              (L_scale ^ lam * (Tbf ^ (1 / 2 : ℝ) * L_scale ^ (-Theta / 2))) := by
            have h1 := mul_le_mul hζ_ρ hx_ρ (norm_nonneg _) (Real.rpow_nonneg hL_pos.le _)
            exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
        _ ≤ 2 * Real.pi * Real.exp (Real.pi / (2 * |y|)) *
              (L_scale ^ lam * (Tbf * L_scale ^ (-Theta))) := by gcongr
        _ = (2 * Real.pi * Real.exp (Real.pi / (2 * |y|))) *
              (Tbf * L_scale ^ (-Theta + lam)) := by rw [← hL_comb]; ring
    · positivity
  have htop_bd : ‖∫ σ in b..c, F ((σ : ℂ) + ((t₀ + 10 : ℝ) : ℂ) * Complex.I)‖ ≤
      2 * Real.exp (1 + Real.pi / |y|) * (Tbf * L_scale ^ (-Theta + lam)) := by
    have hpt : ∀ σ ∈ Set.uIoc b c,
        ‖F ((σ : ℂ) + ((t₀ + 10 : ℝ) : ℂ) * Complex.I)‖ ≤
          Real.exp (1 + Real.pi / |y|) * (Tbf * L_scale ^ (-Theta + lam)) := by
      intro σ hσ; rw [Set.uIoc_of_le hb_le_c, Set.mem_Ioc] at hσ
      have hden : (1 : ℝ) ≤ ‖(σ : ℂ) + ((t₀ + 10 : ℝ) : ℂ) * Complex.I - ρ‖ := by
        have him : (9 : ℝ) ≤ |(((σ : ℂ) + ((t₀ + 10 : ℝ) : ℂ) * Complex.I) - ρ).im| := by
          rw [show (((σ : ℂ) + ((t₀ + 10 : ℝ) : ℂ) * Complex.I) - ρ).im = t₀ + 10 - ρ.im by
            simp, abs_of_pos (by linarith)]
          linarith
        exact (by linarith : (1 : ℝ) ≤ 9).trans (him.trans (Complex.abs_im_le_norm _))
      simpa using hF_bd _ (hmem_rect σ (t₀ + 10) hσ.1.le hσ.2 (by linarith) le_rfl) 1
        zero_lt_one hden
    have hbnd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have habs_cb : |c - b| = c - b := abs_of_nonneg (sub_nonneg.mpr hb_le_c)
    rw [habs_cb] at hbnd
    exact hbnd.trans ((mul_le_mul_of_nonneg_left hcb_le2 (by positivity)).trans_eq (by ring))
  have hrect_vert : ∀ (σ₀ d L : ℝ), b ≤ σ₀ → σ₀ ≤ c → 0 < d →
      (∀ t ∈ Set.Icc t₀ (t₀ + 10), d ≤ ‖(σ₀ : ℂ) + (t : ℂ) * Complex.I - ρ‖) →
      10 * d⁻¹ = L →
      ‖∫ t in t₀..(t₀ + 10), F ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        L * (Real.exp (1 + Real.pi / |y|) * (Tbf * L_scale ^ (-Theta + lam))) := by
    intro σ₀ d L hσ1 hσ2 hd hden hL_eq
    have hpt : ∀ t ∈ Set.uIoc t₀ (t₀ + 10),
        ‖F ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          d⁻¹ * (Real.exp (1 + Real.pi / |y|) * (Tbf * L_scale ^ (-Theta + lam))) := by
      intro t ht; rw [Set.uIoc_of_le (by linarith), Set.mem_Ioc] at ht
      exact hF_bd _ (hmem_rect σ₀ t hσ1 hσ2 ht.1.le ht.2) d hd (hden t ⟨ht.1.le, ht.2⟩)
    have hbnd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have habs10 : |t₀ + 10 - t₀| = 10 := by rw [show t₀ + 10 - t₀ = 10 by ring]; norm_num
    rw [habs10] at hbnd
    exact hbnd.trans_eq (by rw [← hL_eq]; ring)
  have hright_bd : ‖∫ t in t₀..(t₀ + 10), F ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      20 * Real.exp (1 + Real.pi / |y|) * (Tbf * L_scale ^ (-Theta + lam)) := by
    refine (hrect_vert c (1 / 2) 20 hb_le_c le_rfl (by norm_num) (fun t _ ↦ ?_)
      (by norm_num)).trans_eq (by ring)
    have hre : (1 / 2 : ℝ) ≤ |((c : ℂ) + (t : ℂ) * Complex.I - ρ).re| := by
      rw [show ((c : ℂ) + (t : ℂ) * Complex.I - ρ).re = c - 1 / 2 by simp [hρ_half],
        abs_of_pos (by linarith)]
      linarith
    exact hre.trans (Complex.abs_re_le_norm _)
  have hleft_bd : ‖∫ t in t₀..(t₀ + 10), F ((b : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      10 * Real.exp (1 + Real.pi / |y|) * Real.log (Real.log Tbf) *
        (Tbf * L_scale ^ (-Theta + lam)) := by
    refine (hrect_vert b (1 / Real.log (Real.log Tbf)) (10 * Real.log (Real.log Tbf))
      le_rfl hb_le_c (one_div_pos.mpr hll_pos) (fun t _ ↦ ?_)
      (by rw [one_div, inv_inv])).trans_eq (by ring)
    have hre : 1 / Real.log (Real.log Tbf) ≤ |((b : ℂ) + (t : ℂ) * Complex.I - ρ).re| := by
      have hb_eq : b = 1 / 2 - 1 / Real.log (Real.log Tbf) := rfl
      have hs_re : ((b : ℂ) + (t : ℂ) * Complex.I - ρ).re = -(1 / Real.log (Real.log Tbf)) := by
        rw [show ((b : ℂ) + (t : ℂ) * Complex.I - ρ).re = b - 1 / 2 by simp [hρ_half], hb_eq]
        ring
      rw [hs_re, abs_neg, abs_of_pos (one_div_pos.mpr hll_pos)]
    exact hre.trans (Complex.abs_re_le_norm _)
  have htri : ‖∫ σ in b..c, F ((σ : ℂ) + (t₀ : ℂ) * Complex.I)‖ ≤
      (if t₀ < ρ.im then ‖2 * (Real.pi : ℂ) * Complex.I * g ρ‖ else 0) +
        ‖∫ σ in b..c, F ((σ : ℂ) + ((t₀ + 10 : ℝ) : ℂ) * Complex.I)‖ +
        ‖∫ t in t₀..(t₀ + 10), F ((c : ℂ) + (t : ℂ) * Complex.I)‖ +
        ‖∫ t in t₀..(t₀ + 10), F ((b : ℂ) + (t : ℂ) * Complex.I)‖ := by
    have hsm : ∀ u : ℂ, ‖Complex.I • u‖ = ‖u‖ := fun u ↦ by
      rw [norm_smul, Complex.norm_I, one_mul]
    have hif : ‖if t₀ < ρ.im then 2 * (Real.pi : ℂ) * Complex.I * g ρ else 0‖ =
        if t₀ < ρ.im then ‖2 * (Real.pi : ℂ) * Complex.I * g ρ‖ else 0 := by split_ifs <;> simp
    rw [hrect_J, ← hif]
    exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
      (norm_add_le _ _) (hsm _).le)) (hsm _).le)
  exact (htri.trans (add_le_add (add_le_add (add_le_add hres_bd htop_bd) hright_bd)
    hleft_bd)).trans_eq (by ring)

private lemma contour_horiz_integral_bound (hRH : RiemannHypothesis) (y Theta : ℝ)
    (hy : y ≠ 0) (hTheta : 2 ≤ Theta) :
    ∃ C > 0, ∃ T₀ > 0, ∀ (T₁ T₂ x t₀ : ℝ),
      T₀ ≤ midHeight T₁ T₂ → 10 * (|y| + 1) ≤ T₁ → T₁ < T₂ → T₂ < 2 * T₁ →
      T₁ ≤ t₀ → t₀ ≤ T₂ →
      Real.exp (Real.exp 7) ≤ midHeight T₁ T₂ →
      Theta ^ 2 ≤ Real.log (Real.log (midHeight T₁ T₂)) →
      |y|⁻¹ ≤ Real.log (midHeight T₁ T₂) / Real.log (Real.log (midHeight T₁ T₂)) →
      primeScaleLower (midHeight T₁ T₂) Theta ≤ x →
      x ≤ primeScaleUpper y (midHeight T₁ T₂) Theta →
      (∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ t₀) →
      ‖∫ σ in leftAbscissa (midHeight T₁ T₂)..rightAbscissa x,
          shiftZetaMeromorphic y ((σ : ℂ) + (t₀ : ℂ) * Complex.I) *
            (x : ℂ) ^ ((σ : ℂ) + (t₀ : ℂ) * Complex.I)‖ ≤
        C * (midHeight T₁ T₂ *
          (subExpScale (midHeight T₁ T₂)) ^ (-Theta + littlewoodShiftExp hRH + 1)) := by
  obtain ⟨T₀_shift, hT₀_pos, hshift⟩ := littlewoodShiftExp_spec hRH y
  obtain ⟨C_pf, hC_pf, hpf⟩ := logDeriv_riemannZeta_local_partial_fraction
  obtain ⟨C_cnt, hC_cnt, hcnt⟩ := exists_sum_zetaZeroOrder_near_strip_le
  let A_res : ℝ := 2 * Real.pi * Real.exp (Real.pi / (2 * |y|)) +
    22 * Real.exp (1 + Real.pi / |y|)
  let A_log : ℝ := 10 * Real.exp (1 + Real.pi / |y|)
  let C_tot : ℝ := 4 * C_pf * Real.exp (1 + Real.pi / |y|) + 2 * C_cnt * (A_res + A_log) + 1
  refine ⟨C_tot, by positivity, T₀_shift, hT₀_pos,
    fun T₁ T₂ x t₀ hT₀ hT₁ h12 h21 ht₀_1 ht₀_2 hTbf hll_Theta hll_y hx_lo hx_hi hno0 ↦ ?_⟩
  let Tbf := midHeight T₁ T₂
  let L_scale := subExpScale Tbf
  let b := leftAbscissa Tbf
  let c := rightAbscissa x
  let lam := littlewoodShiftExp hRH
  obtain ⟨_, hll7, hT65536⟩ := log_log_ge_seven_of_exp_exp_seven_le hTbf
  obtain ⟨hL_gt1, hlog_le_L, _, _⟩ := subExpScale_bounds hTbf
  obtain ⟨_, hlogx_lo, _, hc_gt1, hc_le2, hx_pos⟩ :=
    log_prime_approx hTheta hTbf hll_Theta hll_y hx_lo hx_hi
  obtain ⟨hxc, _⟩ := rpow_rightAbscissa_bounds hTbf hx_pos hlogx_lo
  obtain ⟨_, hTbf_2T₁, h34_T₂, _, _, _, _⟩ := midHeight_comparability hT₁ h12 h21
  have hTbf_pos : 0 < Tbf := lt_of_lt_of_le (Real.exp_pos _) hTbf
  have hL_pos : 0 < L_scale := lt_of_lt_of_le zero_lt_one hL_gt1.le
  have hx_ge1 : 1 ≤ x := by
    have h0 : 0 ≤ Real.log x := by linarith [Real.log_pos (by linarith : 1 < Tbf)]
    simpa using (Real.exp_le_exp.mpr h0).trans_eq (Real.exp_log hx_pos)
  obtain ⟨hb_gt0, hb_lt_half⟩ : 0 < b ∧ b < 1 / 2 := leftAbscissa_mem_Ioo hTbf
  have hb_le_c : b ≤ c := by change b ≤ rightAbscissa x; linarith
  have ht₀_10 : 10 * (|y| + 1) ≤ t₀ := hT₁.trans ht₀_1
  have ht₀_ge10 : 10 ≤ t₀ := by linarith [abs_nonneg y]
  have ht₀_lo : (1 / 2 : ℝ) * Tbf ≤ t₀ := by change (1 / 2 : ℝ) * midHeight T₁ T₂ ≤ t₀; linarith
  have ht₀_hi : t₀ ≤ (4 / 3 : ℝ) * Tbf := by change t₀ ≤ (4 / 3 : ℝ) * midHeight T₁ T₂; linarith
  have ht₀_pos : 0 < t₀ := by linarith
  have hlam_spec : ∀ s : ℂ, 1 / 2 - 1 / Real.log (Real.log Tbf) ≤ s.re →
      (1 / 100 : ℝ) * Tbf ≤ |s.im| → |s.im| ≤ 100 * Tbf →
      ‖riemannZeta (s + (y : ℂ) * Complex.I)‖ ≤ L_scale ^ lam :=
    fun s hsre him1 him2 ↦ (hshift Tbf s hT₀ hsre him1 him2).1
  let S_box : Finset ℂ :=
    (RiemannZeta.zetaZerosInBox 0 (t₀ + 1)).filter (fun ρ ↦ |ρ.im - t₀| < 1)
  have hS_eq_abs : S_box =
      (RiemannZeta.zetaZerosInBox 0 (|t₀| + 1)).filter (fun ρ ↦ |ρ.im - t₀| < 1) := by
    dsimp [S_box]; rw [abs_of_pos ht₀_pos]
  let f_err : ℝ → ℂ := fun σ ↦
    (logDeriv riemannZeta ((σ : ℂ) + (t₀ : ℂ) * Complex.I) -
      ∑ ρ ∈ S_box, (RiemannZeta.zetaZeroOrder ρ : ℂ) /
        ((σ : ℂ) + (t₀ : ℂ) * Complex.I - ρ)) *
    (riemannZeta ((σ : ℂ) + (t₀ : ℂ) * Complex.I + (y : ℂ) * Complex.I) *
      (x : ℂ) ^ ((σ : ℂ) + (t₀ : ℂ) * Complex.I))
  let f_zero : ℂ → ℝ → ℂ := fun ρ σ ↦
    (RiemannZeta.zetaZeroOrder ρ : ℂ) *
      (riemannZeta ((σ : ℂ) + (t₀ : ℂ) * Complex.I + (y : ℂ) * Complex.I) *
        (x : ℂ) ^ ((σ : ℂ) + (t₀ : ℂ) * Complex.I) / ((σ : ℂ) + (t₀ : ℂ) * Complex.I - ρ))
  have hsplit_pt : ∀ σ : ℝ,
      shiftZetaMeromorphic y ((σ : ℂ) + (t₀ : ℂ) * Complex.I) *
          (x : ℂ) ^ ((σ : ℂ) + (t₀ : ℂ) * Complex.I) =
        f_err σ + ∑ ρ ∈ S_box, f_zero ρ σ := fun σ ↦ by
    rw [shiftZetaMeromorphic_def]; dsimp only [f_err, f_zero]; rw [sub_mul, Finset.sum_mul]
    simp only [div_mul_eq_mul_div, mul_div_assoc]; ring
  have hcont_base : ContinuousOn (fun σ : ℝ ↦
      riemannZeta ((σ : ℂ) + (t₀ : ℂ) * Complex.I + (y : ℂ) * Complex.I) *
        (x : ℂ) ^ ((σ : ℂ) + (t₀ : ℂ) * Complex.I)) (Set.uIcc b c) := by
    intro σ _
    have hsy1 : (σ : ℂ) + (t₀ : ℂ) * Complex.I + (y : ℂ) * Complex.I ≠ 1 := fun h1 ↦ by
      have him := congrArg Complex.im h1; simp at him; linarith [neg_abs_le y]
    have hζc : ContinuousAt (fun u : ℝ ↦
        riemannZeta ((u : ℂ) + (t₀ : ℂ) * Complex.I + (y : ℂ) * Complex.I)) σ :=
      (differentiableAt_riemannZeta hsy1).continuousAt.comp_of_eq
        ((Complex.continuous_ofReal.add continuous_const).add continuous_const).continuousAt rfl
    have hcp : ContinuousAt (fun u : ℝ ↦ (x : ℂ) ^ ((u : ℂ) + (t₀ : ℂ) * Complex.I)) σ :=
      (Differentiable.const_cpow (differentiable_id.add_const _)
        (Or.inl (Complex.ofReal_ne_zero.mpr hx_pos.ne'))).continuous.continuousAt.comp
        Complex.continuous_ofReal.continuousAt
    exact (hζc.mul hcp).continuousWithinAt
  have hzero_int : ∀ ρ ∈ S_box, IntervalIntegrable (f_zero ρ) volume b c := fun ρ hρ ↦ by
    have hρ_ne : ρ.im ≠ t₀ :=
      hno0 ρ (RiemannZeta.mem_zetaZerosInBox.mp (Finset.mem_filter.mp hρ).1).1
    have hdiv : ContinuousOn (fun σ : ℝ ↦
        (riemannZeta ((σ : ℂ) + (t₀ : ℂ) * Complex.I + (y : ℂ) * Complex.I) *
          (x : ℂ) ^ ((σ : ℂ) + (t₀ : ℂ) * Complex.I)) /
          ((σ : ℂ) + (t₀ : ℂ) * Complex.I - ρ)) (Set.uIcc b c) :=
      hcont_base.div ((Complex.continuous_ofReal.add continuous_const).sub
        continuous_const).continuousOn fun σ _ h0 ↦ by
          have him : t₀ - ρ.im = 0 := by simpa using congrArg Complex.im h0
          exact hρ_ne (by linarith only [him])
    exact (continuousOn_const.mul hdiv).intervalIntegrable
  have herr_int : IntervalIntegrable f_err volume b c := by
    have hld_cont : ContinuousOn (fun σ : ℝ ↦
        logDeriv riemannZeta ((σ : ℂ) + (t₀ : ℂ) * Complex.I)) (Set.uIcc b c) := fun σ _ ↦ by
      set s : ℂ := (σ : ℂ) + (t₀ : ℂ) * Complex.I
      have hs1 : s ≠ 1 := fun h ↦ by
        have him := congrArg Complex.im h; simp [s] at him; linarith
      have han := AnalyticAt.logDeriv
        (analyticOn_riemannZeta s hs1) (fun h ↦ hno0 s h (by simp [s]))
      exact (han.continuousAt.comp_of_eq
        (Complex.continuous_ofReal.add continuous_const).continuousAt rfl).continuousWithinAt
    have hsum_cont : ContinuousOn (fun σ : ℝ ↦ ∑ ρ ∈ S_box,
        (RiemannZeta.zetaZeroOrder ρ : ℂ) / ((σ : ℂ) + (t₀ : ℂ) * Complex.I - ρ))
        (Set.uIcc b c) := continuousOn_finsetSum S_box fun ρ hρ ↦ by
      have hρ_ne : ρ.im ≠ t₀ :=
        hno0 ρ (RiemannZeta.mem_zetaZerosInBox.mp (Finset.mem_filter.mp hρ).1).1
      exact continuousOn_const.div
        ((Complex.continuous_ofReal.add continuous_const).sub continuous_const).continuousOn
        fun σ _ h0 ↦ by
          have him : t₀ - ρ.im = 0 := by simpa using congrArg Complex.im h0
          exact hρ_ne (by linarith only [him])
    exact ((hld_cont.sub hsum_cont).mul hcont_base).intervalIntegrable
  have hsum_int : IntervalIntegrable (fun σ ↦ ∑ ρ ∈ S_box, f_zero ρ σ) volume b c := by
    have heq : (fun σ ↦ ∑ ρ ∈ S_box, f_zero ρ σ) = ∑ ρ ∈ S_box, f_zero ρ := by ext σ; simp
    rw [heq]; exact IntervalIntegrable.sum S_box hzero_int
  have hint_split :
      (∫ σ in b..c, shiftZetaMeromorphic y ((σ : ℂ) + (t₀ : ℂ) * Complex.I) *
          (x : ℂ) ^ ((σ : ℂ) + (t₀ : ℂ) * Complex.I)) =
        (∫ σ in b..c, f_err σ) +
          ∑ ρ ∈ S_box, (RiemannZeta.zetaZeroOrder ρ : ℂ) *
            (∫ σ in b..c, riemannZeta ((σ : ℂ) + (t₀ : ℂ) * Complex.I + (y : ℂ) * Complex.I) *
              (x : ℂ) ^ ((σ : ℂ) + (t₀ : ℂ) * Complex.I) /
              ((σ : ℂ) + (t₀ : ℂ) * Complex.I - ρ)) := by
    rw [intervalIntegral.integral_congr (fun σ _ ↦ hsplit_pt σ),
      intervalIntegral.integral_add herr_int hsum_int,
      intervalIntegral.integral_finsetSum hzero_int]
    exact congrArg _ (Finset.sum_congr rfl fun ρ _ ↦ intervalIntegral.integral_const_mul _ _)
  have hL_mul : ∀ a : ℝ, L_scale ^ a * L_scale = L_scale ^ (a + 1) := fun a ↦
    (congrArg (L_scale ^ a * ·) (Real.rpow_one L_scale).symm).trans
      (Real.rpow_add hL_pos a 1).symm
  have herr_bd : ‖∫ σ in b..c, f_err σ‖ ≤
      4 * C_pf * Real.exp (1 + Real.pi / |y|) * (Tbf * L_scale ^ (-Theta + lam + 1)) := by
    have hxc_le : x ^ c ≤ Real.exp (1 + Real.pi / |y|) * (Tbf * L_scale ^ (-Theta)) := by
      rw [show c = rightAbscissa x from rfl, hxc]
      have hx_hi' : x ≤ Real.exp (Real.pi / |y|) * (Tbf * L_scale ^ (-Theta)) := hx_hi
      exact (mul_le_mul_of_nonneg_left hx_hi' (Real.exp_pos 1).le).trans_eq
        (by rw [Real.exp_add]; ring)
    have hlog_t₀ : Real.log t₀ ≤ 2 * Real.log Tbf :=
      (Real.log_le_log ht₀_pos (by nlinarith only [ht₀_hi, hT65536] : t₀ ≤ Tbf ^ 2)).trans_eq
        (by rw [Real.log_pow]; norm_num)
    have hpt : ∀ σ ∈ Set.uIoc b c,
        ‖f_err σ‖ ≤ 2 * C_pf * Real.exp (1 + Real.pi / |y|) *
          (Tbf * L_scale ^ (-Theta + lam + 1)) := by
      intro σ hσ
      rw [Set.uIoc_of_le hb_le_c, Set.mem_Ioc] at hσ
      set s : ℂ := (σ : ℂ) + (t₀ : ℂ) * Complex.I
      have hζs : riemannZeta s ≠ 0 := fun h ↦ hno0 s h (by simp [s])
      have hpf_σ := hpf σ t₀ (by linarith only [hσ.1, hb_gt0]) (by linarith only [hσ.2, hc_le2])
        (by rw [abs_of_pos ht₀_pos]; exact ht₀_ge10) hζs
      rw [← hS_eq_abs, abs_of_pos ht₀_pos] at hpf_σ
      have hre_eq : s.re = σ := by simp [s]
      have him_eq : s.im = t₀ := by simp [s]
      have hs_re : 1 / 2 - 1 / Real.log (Real.log Tbf) ≤ s.re := by rw [hre_eq]; exact hσ.1.le
      have hζ_y : ‖riemannZeta (s + (y : ℂ) * Complex.I)‖ ≤ L_scale ^ lam := by
        refine hlam_spec s hs_re ?_ ?_
        · rw [him_eq, abs_of_pos ht₀_pos]; linarith only [ht₀_lo, hTbf_pos]
        · rw [him_eq, abs_of_pos ht₀_pos]; linarith only [ht₀_hi, hTbf_pos]
      have hxs : ‖(x : ℂ) ^ s‖ ≤ Real.exp (1 + Real.pi / |y|) * (Tbf * L_scale ^ (-Theta)) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
        exact (Real.rpow_le_rpow_of_exponent_le hx_ge1 (hre_eq ▸ hσ.2)).trans hxc_le
      have hL_comb : L_scale ^ (-Theta) * L_scale ^ lam * L_scale =
          L_scale ^ (-Theta + lam + 1) := by
        rw [← Real.rpow_add hL_pos]; exact hL_mul (-Theta + lam)
      have hprod_1 : ‖logDeriv riemannZeta s -
            ∑ ρ ∈ S_box, (RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ)‖ ≤
          2 * C_pf * L_scale :=
        hpf_σ.trans ((mul_le_mul_of_nonneg_left (hlog_t₀.trans
          (mul_le_mul_of_nonneg_left hlog_le_L zero_le_two)) hC_pf.le).trans_eq (by ring))
      have hprod_2 : ‖riemannZeta (s + (y : ℂ) * Complex.I)‖ * ‖(x : ℂ) ^ s‖ ≤
          L_scale ^ lam * (Real.exp (1 + Real.pi / |y|) * (Tbf * L_scale ^ (-Theta))) :=
        mul_le_mul hζ_y hxs (norm_nonneg _) (Real.rpow_nonneg hL_pos.le _)
      dsimp [f_err]; rw [norm_mul, norm_mul]
      exact (mul_le_mul hprod_1 hprod_2 (by positivity) (by positivity)).trans_eq
        (by rw [← hL_comb]; ring)
    have hbnd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have habs_cb : |c - b| = c - b := abs_of_nonneg (sub_nonneg.mpr hb_le_c)
    rw [habs_cb] at hbnd
    exact hbnd.trans ((mul_le_mul_of_nonneg_left (by linarith only [hb_gt0, hc_le2] : c - b ≤ 2)
      (by positivity)).trans_eq (by ring))
  have hsum_bd : ‖∑ ρ ∈ S_box, (RiemannZeta.zetaZeroOrder ρ : ℂ) *
      (∫ σ in b..c, riemannZeta ((σ : ℂ) + (t₀ : ℂ) * Complex.I + (y : ℂ) * Complex.I) *
        (x : ℂ) ^ ((σ : ℂ) + (t₀ : ℂ) * Complex.I) /
        ((σ : ℂ) + (t₀ : ℂ) * Complex.I - ρ))‖ ≤
      2 * C_cnt * (A_res + A_log) * (Tbf * L_scale ^ (-Theta + lam + 1)) := by
    have hlog_t₀2 : Real.log (t₀ + 2) ≤ 2 * Real.log Tbf :=
      (Real.log_le_log (by positivity)
        (by nlinarith only [ht₀_hi, hT65536] : t₀ + 2 ≤ Tbf ^ 2)).trans_eq
        (by rw [Real.log_pow]; norm_num)
    have hcnt_t₀ : ∑ ρ ∈ S_box, (RiemannZeta.zetaZeroOrder ρ : ℝ) ≤ 2 * C_cnt * Real.log Tbf := by
      have h1 := hcnt t₀ (by rw [abs_of_pos ht₀_pos]; exact ht₀_ge10)
      rw [← hS_eq_abs, abs_of_pos ht₀_pos] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left hlog_t₀2 hC_cnt.le).trans_eq (by ring))
    have heach : ∀ ρ ∈ S_box,
        ‖(RiemannZeta.zetaZeroOrder ρ : ℂ) *
          (∫ σ in b..c, riemannZeta ((σ : ℂ) + (t₀ : ℂ) * Complex.I + (y : ℂ) * Complex.I) *
            (x : ℂ) ^ ((σ : ℂ) + (t₀ : ℂ) * Complex.I) /
            ((σ : ℂ) + (t₀ : ℂ) * Complex.I - ρ))‖ ≤
          (RiemannZeta.zetaZeroOrder ρ : ℝ) *
            (A_res * (Tbf * L_scale ^ (-Theta + lam)) +
              A_log * Real.log (Real.log Tbf) * (Tbf * L_scale ^ (-Theta + lam))) := fun ρ hρ ↦ by
      rw [norm_mul, Complex.norm_natCast]
      have hρ_ne : ρ.im ≠ t₀ :=
        hno0 ρ (RiemannZeta.mem_zetaZerosInBox.mp (Finset.mem_filter.mp hρ).1).1
      exact mul_le_mul_of_nonneg_left
        (horiz_zero_term_norm_le hRH hy hlam_spec hTbf hTheta hll_Theta hx_pos hx_ge1 hx_hi hxc
          hc_gt1 hc_le2 ht₀_10 ht₀_lo ht₀_hi hρ hρ_ne)
        (Nat.cast_nonneg _)
    have hL1 : L_scale ^ (-Theta + lam) * Real.log Tbf ≤ L_scale ^ (-Theta + lam + 1) :=
      (mul_le_mul_of_nonneg_left hlog_le_L (Real.rpow_nonneg hL_pos.le _)).trans_eq (hL_mul _)
    have hL2 : L_scale ^ (-Theta + lam) * (Real.log Tbf * Real.log (Real.log Tbf)) ≤
        L_scale ^ (-Theta + lam + 1) :=
      (mul_le_mul_of_nonneg_left (log_mul_log_log_le_subExpScale hTbf)
        (Real.rpow_nonneg hL_pos.le _)).trans_eq (hL_mul _)
    have hbr_nn : 0 ≤ A_res * (Tbf * L_scale ^ (-Theta + lam)) +
        A_log * Real.log (Real.log Tbf) * (Tbf * L_scale ^ (-Theta + lam)) := by
      have : 0 ≤ Real.log (Real.log Tbf) := by linarith
      dsimp [A_res, A_log]; positivity
    calc ‖∑ ρ ∈ S_box, _‖ ≤ ∑ ρ ∈ S_box, ‖_‖ := norm_sum_le _ _
      _ ≤ (∑ ρ ∈ S_box, (RiemannZeta.zetaZeroOrder ρ : ℝ)) *
            (A_res * (Tbf * L_scale ^ (-Theta + lam)) +
              A_log * Real.log (Real.log Tbf) * (Tbf * L_scale ^ (-Theta + lam))) :=
          (Finset.sum_le_sum heach).trans_eq (Finset.sum_mul _ _ _).symm
      _ ≤ 2 * C_cnt * A_res * (Tbf * (L_scale ^ (-Theta + lam) * Real.log Tbf)) +
          2 * C_cnt * A_log *
            (Tbf * (L_scale ^ (-Theta + lam) * (Real.log Tbf * Real.log (Real.log Tbf)))) :=
          (mul_le_mul_of_nonneg_right hcnt_t₀ hbr_nn).trans_eq (by ring)
      _ ≤ 2 * C_cnt * A_res * (Tbf * L_scale ^ (-Theta + lam + 1)) +
          2 * C_cnt * A_log * (Tbf * L_scale ^ (-Theta + lam + 1)) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL1 hTbf_pos.le)
              (by positivity))
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL2 hTbf_pos.le)
              (by positivity))
      _ = 2 * C_cnt * (A_res + A_log) * (Tbf * L_scale ^ (-Theta + lam + 1)) := by ring
  rw [hint_split]
  have hRHS_nn : 0 ≤ Tbf * L_scale ^ (-Theta + lam + 1) := by positivity
  have hC_le : 4 * C_pf * Real.exp (1 + Real.pi / |y|) + 2 * C_cnt * (A_res + A_log) ≤ C_tot := by
    dsimp [C_tot]; linarith only
  exact ((norm_add_le _ _).trans (add_le_add herr_bd hsum_bd)).trans
    (((add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hC_le hRHS_nn)).trans_eq'
      (by ring))

/-- Horizontal contour bound `\eqref{eq:I2result}`:
`‖contourI2 y x T₁ T₂‖ ≤ C * (Tbf * L_scale ^ (-Theta + littlewoodShiftExp hRH + 1))`. -/
theorem contourI2_bound (hRH : RiemannHypothesis) (y Theta : ℝ) (hy : y ≠ 0)
    (hTheta : 2 ≤ Theta) :
    ∃ C > 0, ∃ T₀ > 0, ∀ (T₁ T₂ x : ℝ),
      T₀ ≤ midHeight T₁ T₂ →
      10 * (|y| + 1) ≤ T₁ → T₁ < T₂ → T₂ < 2 * T₁ →
      let Tbf := midHeight T₁ T₂
      let L_scale := subExpScale Tbf
      Real.exp (Real.exp 7) ≤ Tbf →
      Theta ^ 2 ≤ Real.log (Real.log Tbf) → |y|⁻¹ ≤ Real.log Tbf / Real.log (Real.log Tbf) →
      primeScaleLower Tbf Theta ≤ x → x ≤ primeScaleUpper y Tbf Theta →
      (∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T₂) →
      ‖contourI2 y x T₁ T₂‖ ≤
        C * (Tbf * L_scale ^ (-Theta + littlewoodShiftExp hRH + 1)) := by
  obtain ⟨C, hC, T₀, hT₀, hbd⟩ := contour_horiz_integral_bound hRH y Theta hy hTheta
  refine ⟨C / (2 * Real.pi), by positivity, T₀, hT₀,
    fun T₁ T₂ x hT₀' hT₁ h12 h21 hTbf hll_Theta hll_y hx_lo hx_hi hno0 ↦ ?_⟩
  have hI2 : contourI2 y x T₁ T₂ = -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
      ∫ σ in leftAbscissa (midHeight T₁ T₂)..rightAbscissa x,
        shiftZetaMeromorphic y ((σ : ℂ) + (T₂ : ℂ) * Complex.I) *
          (x : ℂ) ^ ((σ : ℂ) + (T₂ : ℂ) * Complex.I) := rfl
  rw [hI2, norm_mul, norm_neg, one_div, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  exact (mul_le_mul_of_nonneg_left (hbd T₁ T₂ x T₂ hT₀' hT₁ h12 h21 h12.le le_rfl
    hTbf hll_Theta hll_y hx_lo hx_hi hno0) (by positivity)).trans_eq (by ring)

/-- Horizontal contour bound `\eqref{eq:I4result}`:
`‖contourI4 y x T₁ T₂‖ ≤ C * (Tbf * L_scale ^ (-Theta + littlewoodShiftExp hRH + 1))`. -/
theorem contourI4_bound (hRH : RiemannHypothesis) (y Theta : ℝ) (hy : y ≠ 0)
    (hTheta : 2 ≤ Theta) :
    ∃ C > 0, ∃ T₀ > 0, ∀ (T₁ T₂ x : ℝ),
      T₀ ≤ midHeight T₁ T₂ → 10 * (|y| + 1) ≤ T₁ → T₁ < T₂ → T₂ < 2 * T₁ →
      let Tbf := midHeight T₁ T₂
      let L_scale := subExpScale Tbf
      Real.exp (Real.exp 7) ≤ Tbf →
      Theta ^ 2 ≤ Real.log (Real.log Tbf) →
      |y|⁻¹ ≤ Real.log Tbf / Real.log (Real.log Tbf) → primeScaleLower Tbf Theta ≤ x →
      x ≤ primeScaleUpper y Tbf Theta →
      (∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T₁) →
      ‖contourI4 y x T₁ T₂‖ ≤
        C * (Tbf * L_scale ^ (-Theta + littlewoodShiftExp hRH + 1)) := by
  obtain ⟨C, hC, T₀, hT₀, hbd⟩ := contour_horiz_integral_bound hRH y Theta hy hTheta
  refine ⟨C / (2 * Real.pi), by positivity, T₀, hT₀,
    fun T₁ T₂ x hT₀' hT₁ h12 h21 hTbf hll_Theta hll_y hx_lo hx_hi hno0 ↦ ?_⟩
  have hI4 : contourI4 y x T₁ T₂ = (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
      ∫ σ in leftAbscissa (midHeight T₁ T₂)..rightAbscissa x,
        shiftZetaMeromorphic y ((σ : ℂ) + (T₁ : ℂ) * Complex.I) *
          (x : ℂ) ^ ((σ : ℂ) + (T₁ : ℂ) * Complex.I) := rfl
  rw [hI4, norm_mul, one_div, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  exact (mul_le_mul_of_nonneg_left (hbd T₁ T₂ x T₁ hT₀' hT₁ h12 h21 le_rfl h12.le
    hTbf hll_Theta hll_y hx_lo hx_hi hno0) (by positivity)).trans_eq (by ring)

/-! ### Section 4: Reflected left-vertical contour identity (`I₃`) -/

private noncomputable def reflectedIntegrand (y x : ℝ) (w : ℂ) : ℂ :=
  (-logDeriv riemannZeta w + (Real.log Real.pi : ℂ) -
      (1 / 2 : ℂ) * (Complex.digamma (w / 2) + Complex.digamma ((1 - w) / 2))) *
    riemannZeta (w - (y : ℂ) * Complex.I) *
    PaperLib.RiemannZeta.chiFactor (1 - w + (y : ℂ) * Complex.I) *
    (x : ℂ) ^ (1 - w)

private lemma reflectedIntegrand_differentiableOn (hRH : RiemannHypothesis) {y x b' c T₁ T₂ : ℝ}
    (hx_pos : 0 < x) (hb' : 1 / 2 < b') (hb'_le_c : b' ≤ c) (hT₁ : 10 * (|y| + 1) ≤ T₁)
    (h12 : T₁ ≤ T₂) :
    DifferentiableOn ℂ (reflectedIntegrand y x) ([[b', c]] ×ℂ [[-T₂, -T₁]]) := by
  intro w hw
  rw [Complex.mem_reProdIm, Set.uIcc_of_le hb'_le_c, Set.uIcc_of_le (neg_le_neg h12),
    Set.mem_Icc, Set.mem_Icc] at hw
  have hw_re : b' ≤ w.re := hw.1.1
  have hw_im : w.im ≤ -T₁ := hw.2.2
  have hw_im_neg10 : w.im ≤ -10 := by linarith [abs_nonneg y]
  have hw_ne1 : w ≠ 1 := fun h ↦ by rw [h, one_im] at hw_im_neg10; linarith
  have hld_diff : DifferentiableAt ℂ (logDeriv riemannZeta) w := by
    have hζw : riemannZeta w ≠ 0 := fun h0 ↦ by
      linarith [riemannZeta_re_eq_half_of_pos hRH (lt_of_lt_of_le (by norm_num)
        (hb'.le.trans hw_re)) h0]
    exact (AnalyticAt.logDeriv
      (analyticOn_riemannZeta w hw_ne1) hζw).differentiableAt
  have hdig1 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.digamma (z / 2)) w :=
    (differentiableAt_digamma_of_im_ne_zero (by simp; linarith)).comp w
      (differentiableAt_id.div_const 2)
  have hdig2 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.digamma ((1 - z) / 2)) w :=
    (differentiableAt_digamma_of_im_ne_zero (by simp; linarith)).comp w
      ((differentiableAt_const 1 |>.sub differentiableAt_id).div_const 2)
  have hpref : DifferentiableAt ℂ (fun z : ℂ ↦
      -logDeriv riemannZeta z + (Real.log Real.pi : ℂ) -
        (1 / 2 : ℂ) * (Complex.digamma (z / 2) + Complex.digamma ((1 - z) / 2))) w :=
    (hld_diff.neg.add (differentiableAt_const _)).sub
      ((differentiableAt_const _).mul (hdig1.add hdig2))
  have hwy_im : (w - (y : ℂ) * Complex.I).im ≤ -10 := by
    have him : (w - (y : ℂ) * Complex.I).im = w.im - y := by simp
    rw [him]; linarith [neg_abs_le y]
  have hwy_ne1 : w - (y : ℂ) * Complex.I ≠ 1 := fun h ↦ by rw [h, one_im] at hwy_im; linarith
  have hζ_diff : DifferentiableAt ℂ (fun z : ℂ ↦ riemannZeta (z - (y : ℂ) * Complex.I)) w :=
    (differentiableAt_riemannZeta hwy_ne1).comp w (differentiableAt_id.sub_const _)
  have hchi_im : (1 - w + (y : ℂ) * Complex.I).im ≠ 0 := by
    have him : (1 - w + (y : ℂ) * Complex.I).im = -w.im + y := by simp
    rw [him]; linarith [neg_abs_le y]
  have hchi_diff :
      DifferentiableAt ℂ
        (fun z : ℂ ↦ PaperLib.RiemannZeta.chiFactor (1 - z + (y : ℂ) * Complex.I)) w :=
    (differentiableAt_chiFactor_of_im_ne_zero hchi_im).comp w
      ((differentiableAt_const 1 |>.sub differentiableAt_id).add_const _)
  have hcp : DifferentiableAt ℂ (fun z : ℂ ↦ (x : ℂ) ^ (1 - z)) w :=
    DifferentiableAt.const_cpow (differentiableAt_const 1 |>.sub differentiableAt_id)
      (Or.inl (Complex.ofReal_ne_zero.mpr hx_pos.ne'))
  exact (((hpref.mul hζ_diff).mul hchi_diff).mul hcp).differentiableWithinAt

private lemma contourI3_integrand_eq_reflected (hRH : RiemannHypothesis) {y x Tbf t : ℝ}
    (hTbf : Real.exp (Real.exp 7) ≤ Tbf) (hT₁ : 10 * (|y| + 1) ≤ t) :
    shiftZetaMeromorphic y ((leftAbscissa Tbf : ℂ) + (t : ℂ) * Complex.I) *
        (x : ℂ) ^ ((leftAbscissa Tbf : ℂ) + (t : ℂ) * Complex.I) =
      reflectedIntegrand y x ((rightReflAbscissa Tbf : ℂ) - (t : ℂ) * Complex.I) := by
  set b : ℝ := leftAbscissa Tbf
  set b' : ℝ := rightReflAbscissa Tbf
  set w : ℂ := (b' : ℂ) - (t : ℂ) * Complex.I
  set s : ℂ := (b : ℂ) + (t : ℂ) * Complex.I
  have hs_eq : s = 1 - w := by
    have hb_eq : b + b' = 1 := by
      change (1 / 2 - 1 / Real.log (Real.log Tbf)) + (1 / 2 + 1 / Real.log (Real.log Tbf)) = 1
      ring
    apply Complex.ext <;> simp [s, w]; linarith
  have ht_ge10 : 10 ≤ t := by linarith [abs_nonneg y]
  obtain ⟨hb_gt0, hb_lt_half⟩ : 0 < b ∧ b < 1 / 2 := leftAbscissa_mem_Ioo hTbf
  have hζs_ne : riemannZeta s ≠ 0 := fun hz ↦ by
    have hs_re : s.re = b := by dsimp [s]; simp
    have hhalf := riemannZeta_re_eq_half_of_pos hRH (hs_re ▸ hb_gt0) hz
    linarith [hs_re, hhalf, hb_lt_half]
  have hs_ne_int : ∀ n : ℤ, s ≠ (n : ℂ) := fun n h ↦ by
    have him := congrArg Complex.im h; simp [s] at him; linarith
  have hld := logDeriv_riemannZeta_eq_neg_logDeriv_one_sub_add_digamma hs_ne_int hζs_ne
  have hsy0 : s + (y : ℂ) * Complex.I ≠ 0 := fun h ↦ by
    have him := congrArg Complex.im h; simp [s] at him; linarith [neg_abs_le y]
  have hsy1 : ∀ n : ℕ, s + (y : ℂ) * Complex.I ≠ (n : ℂ) + 1 := fun n h ↦ by
    have him := congrArg Complex.im h; simp [s] at him; linarith [neg_abs_le y]
  have hfe := riemannZeta_eq_riemannZeta_one_sub_mul_chiFactor hsy0 hsy1
  have hw1 : 1 - s = w := by rw [hs_eq]; ring
  have hwy1 : 1 - (s + (y : ℂ) * Complex.I) = w - (y : ℂ) * Complex.I := by rw [hs_eq]; ring
  have hwy2 : s + (y : ℂ) * Complex.I = 1 - w + (y : ℂ) * Complex.I := by rw [hs_eq]
  rw [shiftZetaMeromorphic_def, hld, hfe, hw1, hwy1, hwy2, hs_eq]
  dsimp [reflectedIntegrand]; ring

private lemma norm_reflectedIntegrand_horiz_le (hRH : RiemannHypothesis) {y Theta x Tbf t₀ σ : ℝ}
    {lam C_χ C_pf C_cnt : ℝ} (hy : y ≠ 0)
    (hlam_spec : ∀ s : ℂ,
      1 / 2 - 1 / Real.log (Real.log Tbf) ≤ s.re →
      (1 / 100 : ℝ) * Tbf ≤ |s.im| → |s.im| ≤ 100 * Tbf →
      ‖riemannZeta (s - (y : ℂ) * Complex.I)‖ ≤ (subExpScale Tbf) ^ lam)
    (hχ_spec : ∀ σ' t' : ℝ, 0 ≤ σ' → σ' ≤ 2 → 1 ≤ t' →
      ‖PaperLib.RiemannZeta.chiFactor ((1 - σ' : ℝ) + (t' : ℂ) * Complex.I) -
          Complex.exp ((Real.pi : ℂ) * Complex.I / 4) *
            Complex.exp (-(t' : ℂ) * Complex.I *
              Complex.log (|t'| / (2 * Real.pi * Real.exp 1))) *
            ((|t'| / (2 * Real.pi) : ℝ) : ℂ) ^ ((σ' - 1 / 2 : ℝ) : ℂ)‖ ≤
        C_χ * (|t'| / (2 * Real.pi)) ^ (σ' - 1 / 2) * t'⁻¹)
    (hpf : ∀ σ' t' : ℝ, -1 ≤ σ' → σ' ≤ 2 → 10 ≤ |t'| →
      riemannZeta ((σ' : ℂ) + (t' : ℂ) * Complex.I) ≠ 0 →
      ‖logDeriv riemannZeta ((σ' : ℂ) + (t' : ℂ) * Complex.I) -
        ∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 (|t'| + 1)).filter (fun ρ ↦ |ρ.im - t'| < 1),
          (RiemannZeta.zetaZeroOrder ρ : ℂ) / (((σ' : ℂ) + (t' : ℂ) * Complex.I) - ρ)‖ ≤
        C_pf * Real.log |t'|)
    (hcnt : ∀ s₀ : ℝ, 10 ≤ |s₀| →
      ∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 (|s₀| + 1)).filter (fun ρ ↦ |ρ.im - s₀| < 1),
        (RiemannZeta.zetaZeroOrder ρ : ℝ) ≤ C_cnt * Real.log (|s₀| + 2))
    (hC_χ : 0 < C_χ) (hC_pf : 0 < C_pf) (hC_cnt : 0 < C_cnt)
    (hTbf : Real.exp (Real.exp 7) ≤ Tbf) (hTheta : 2 ≤ Theta)
    (hll_Theta : Theta ^ 2 ≤ Real.log (Real.log Tbf))
    (hx_pos : 0 < x) (hlogx_lo : (1 / 2 : ℝ) * Real.log Tbf ≤ Real.log x)
    (hx_lo : primeScaleLower Tbf Theta ≤ x) (hx_hi : x ≤ primeScaleUpper y Tbf Theta)
    (hc_le2 : rightAbscissa x ≤ 2)
    (ht₀_10 : 10 * (|y| + 1) ≤ t₀)
    (ht₀_lo : (1 / 2 : ℝ) * Tbf ≤ t₀) (ht₀_hi : t₀ ≤ (4 / 3 : ℝ) * Tbf)
    (hty_hi : t₀ + y ≤ 3 * Tbf)
    (hσ_lo : rightReflAbscissa Tbf ≤ σ) (hσ_hi : σ ≤ rightAbscissa x) :
    ‖reflectedIntegrand y x ((σ : ℂ) - (t₀ : ℂ) * Complex.I)‖ ≤
      ((2 * C_pf + 2 * C_cnt + 25) * (9 * (1 + C_χ)) *
        Real.exp (1 + Real.pi / |y|)) *
        (Tbf ^ (1 / 2 : ℝ) * (subExpScale Tbf) ^ (lam + 1)) := by
  let L_scale : ℝ := subExpScale Tbf
  let w : ℂ := (σ : ℂ) - (t₀ : ℂ) * Complex.I
  obtain ⟨_, hll7, hT65536⟩ := log_log_ge_seven_of_exp_exp_seven_le hTbf
  obtain ⟨hL_gt1, hlog_le_L, _, _⟩ := subExpScale_bounds hTbf
  have hTbf_pos : 0 < Tbf := lt_of_lt_of_le (Real.exp_pos _) hTbf
  have hL_pos : 0 < L_scale := lt_of_lt_of_le zero_lt_one hL_gt1.le
  have hll_pos : 0 < Real.log (Real.log Tbf) := by linarith
  have hpi_y_pos : 0 < Real.pi / |y| := div_pos Real.pi_pos (abs_pos.mpr hy)
  have hσ_gt_half : 1 / 2 < σ := by
    have h2 : 1 / 2 < rightReflAbscissa Tbf := by
      change 1 / 2 < 1 / 2 + 1 / Real.log (Real.log Tbf); linarith [one_div_pos.mpr hll_pos]
    exact h2.trans_le hσ_lo
  have hσ_nn : 0 ≤ σ := by linarith
  have hσ_le2 : σ ≤ 2 := hσ_hi.trans hc_le2
  have ht₀_ge10 : 10 ≤ t₀ := by linarith [abs_nonneg y]
  have ht₀_pos : 0 < t₀ := by linarith
  have hty_ge10 : 10 ≤ t₀ + y := by linarith [neg_abs_le y]
  have hlog_bd_Tbf : ∀ u : ℝ, 0 < u → u ≤ Tbf ^ 2 → Real.log u ≤ 2 * Real.log Tbf :=
    fun u hu hsq ↦ (Real.log_le_log hu hsq).trans_eq (by rw [Real.log_pow]; norm_num)
  have hlog_t₀ : Real.log t₀ ≤ 2 * Real.log Tbf :=
    hlog_bd_Tbf t₀ ht₀_pos (by nlinarith only [ht₀_hi, hT65536])
  have hlog_t₀2 : Real.log (t₀ + 2) ≤ 2 * Real.log Tbf :=
    hlog_bd_Tbf (t₀ + 2) (by positivity) (by nlinarith only [ht₀_hi, hT65536])
  have hw_re_eq : w.re = σ := by dsimp [w]; simp
  have hld_bd : ‖logDeriv riemannZeta w‖ ≤ (2 * C_pf + 2 * C_cnt) * L_scale := by
    have hw_re : 1 / 2 < w.re := hw_re_eq ▸ hσ_gt_half
    have hζw : riemannZeta w ≠ 0 := fun h0 ↦ by
      linarith [riemannZeta_re_eq_half_of_pos hRH (by linarith) h0]
    have hw_eq : w = (σ : ℂ) + ((-t₀ : ℝ) : ℂ) * Complex.I := by dsimp [w]; push_cast; ring
    have hpf_w := hpf σ (-t₀) (by linarith) hσ_le2
      (by rw [abs_neg, abs_of_pos ht₀_pos]; exact ht₀_ge10) (by rw [← hw_eq]; exact hζw)
    rw [← hw_eq, abs_neg, abs_of_pos ht₀_pos] at hpf_w
    let S_neg := (RiemannZeta.zetaZerosInBox 0 (t₀ + 1)).filter (fun ρ ↦ |ρ.im - (-t₀)| < 1)
    have hsum_bd : ‖∑ ρ ∈ S_neg, (RiemannZeta.zetaZeroOrder ρ : ℂ) / (w - ρ)‖ ≤
        2 * C_cnt * L_scale := by
      have hterm : ∀ ρ ∈ S_neg,
          ‖(RiemannZeta.zetaZeroOrder ρ : ℂ) / (w - ρ)‖ ≤
            (RiemannZeta.zetaZeroOrder ρ : ℝ) * Real.log (Real.log Tbf) := by
        intro ρ hρ
        have hρ_half : ρ.re = 1 / 2 := re_eq_half_of_mem_box hRH (Finset.mem_filter.mp hρ).1
        have hdist : 1 / Real.log (Real.log Tbf) ≤ ‖w - ρ‖ := by
          have hre : 1 / Real.log (Real.log Tbf) ≤ |(w - ρ).re| := by
            have hre_eq : (w - ρ).re = σ - 1 / 2 := by dsimp [w]; simp [hρ_half]
            rw [hre_eq, abs_of_pos (sub_pos.mpr hσ_gt_half)]
            have hdiff : 1 / Real.log (Real.log Tbf) = rightReflAbscissa Tbf - 1 / 2 := by
              change _ = 1 / 2 + 1 / Real.log (Real.log Tbf) - 1 / 2; ring
            linarith only [hdiff, hσ_lo]
          exact hre.trans (Complex.abs_re_le_norm _)
        rw [norm_div, Complex.norm_natCast, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left
          (inv_le_of_inv_le₀ hll_pos (by simpa [one_div] using hdist)) (Nat.cast_nonneg _)
      have hcnt' := hcnt (-t₀) (by rw [abs_neg, abs_of_pos ht₀_pos]; exact ht₀_ge10)
      rw [abs_neg, abs_of_pos ht₀_pos] at hcnt'
      calc ‖∑ ρ ∈ S_neg, (RiemannZeta.zetaZeroOrder ρ : ℂ) / (w - ρ)‖
          ≤ ∑ ρ ∈ S_neg, ‖(RiemannZeta.zetaZeroOrder ρ : ℂ) / (w - ρ)‖ := norm_sum_le _ _
        _ ≤ (∑ ρ ∈ S_neg, (RiemannZeta.zetaZeroOrder ρ : ℝ)) * Real.log (Real.log Tbf) :=
            (Finset.sum_le_sum hterm).trans_eq (Finset.sum_mul _ _ _).symm
        _ ≤ (C_cnt * (2 * Real.log Tbf)) * Real.log (Real.log Tbf) :=
            mul_le_mul_of_nonneg_right
              (hcnt'.trans (mul_le_mul_of_nonneg_left hlog_t₀2 hC_cnt.le)) hll_pos.le
        _ = 2 * C_cnt * (Real.log Tbf * Real.log (Real.log Tbf)) := by ring
        _ ≤ 2 * C_cnt * L_scale :=
            mul_le_mul_of_nonneg_left (log_mul_log_log_le_subExpScale hTbf) (by positivity)
    have htri := norm_add_le (logDeriv riemannZeta w -
      ∑ ρ ∈ S_neg, (RiemannZeta.zetaZeroOrder ρ : ℂ) / (w - ρ))
      (∑ ρ ∈ S_neg, (RiemannZeta.zetaZeroOrder ρ : ℂ) / (w - ρ))
    rw [sub_add_cancel] at htri
    have hpf2 : ‖logDeriv riemannZeta w -
        ∑ ρ ∈ S_neg, (RiemannZeta.zetaZeroOrder ρ : ℂ) / (w - ρ)‖ ≤ 2 * C_pf * L_scale :=
      calc _ ≤ C_pf * Real.log t₀ := hpf_w
        _ ≤ C_pf * (2 * Real.log Tbf) := mul_le_mul_of_nonneg_left hlog_t₀ hC_pf.le
        _ ≤ C_pf * (2 * L_scale) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_le_L zero_le_two) hC_pf.le
        _ = 2 * C_pf * L_scale := by ring
    exact htri.trans ((add_le_add hpf2 hsum_bd).trans_eq (by ring))
  have hdig_gen : ∀ z : ℂ, 1 ≤ |z.im| → 2 * |z.re| ≤ |z.im| → ‖z‖ ≤ Tbf →
      ‖Complex.digamma z‖ ≤ 22 * L_scale := by
    intro z him hre hnorm
    have hlog_bd : Real.log ‖z‖ ≤ Real.log Tbf :=
      Real.log_le_log (lt_of_lt_of_le zero_lt_one (him.trans (Complex.abs_im_le_norm _))) hnorm
    have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
    calc ‖Complex.digamma z‖ ≤ 17 + Real.log ‖z‖ + Real.pi :=
          norm_digamma_le_of_two_mul_abs_re_le_abs_im him hre
      _ ≤ 21 + Real.log Tbf := by linarith only [hlog_bd, hpi4]
      _ ≤ 21 * L_scale + L_scale := by linarith only [hL_gt1, hlog_le_L]
      _ = 22 * L_scale := by ring
  have hdig1_bd : ‖Complex.digamma (w / 2)‖ ≤ 22 * L_scale := by
    have hr : (w / 2).re = σ / 2 := by dsimp [w]; simp
    have hi : (w / 2).im = -(t₀ / 2) := by dsimp [w]; simp; ring
    have him : |-(t₀ / 2)| = t₀ / 2 := by rw [abs_neg, abs_of_pos (by linarith)]
    have hre : |σ / 2| = σ / 2 := abs_of_nonneg (by linarith)
    refine hdig_gen (w / 2) (by rw [hi, him]; linarith) (by rw [hr, hi, hre, him]; linarith) ?_
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by rw [hr, hi, hre, him]; linarith)
  have hdig2_bd : ‖Complex.digamma ((1 - w) / 2)‖ ≤ 22 * L_scale := by
    have hr : ((1 - w) / 2).re = (1 - σ) / 2 := by dsimp [w]; simp
    have hi : ((1 - w) / 2).im = t₀ / 2 := by dsimp [w]; simp
    have him : |t₀ / 2| = t₀ / 2 := abs_of_pos (by linarith)
    have hre_le : |(1 - σ) / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
    refine hdig_gen ((1 - w) / 2) (by rw [hi, him]; linarith)
      (by rw [hr, hi, him]; linarith only [hre_le, ht₀_ge10]) ?_
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by rw [hr, hi, him]; linarith)
  have hpref_bd : ‖-logDeriv riemannZeta w + (Real.log Real.pi : ℂ) -
      (1 / 2 : ℂ) * (Complex.digamma (w / 2) + Complex.digamma ((1 - w) / 2))‖ ≤
      (2 * C_pf + 2 * C_cnt + 25) * L_scale := by
    have hlogπ_le : ‖(Real.log Real.pi : ℂ)‖ ≤ 3 * L_scale := by
      have h3 : (4 : ℝ) ≤ Real.exp 3 := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        calc (4 : ℝ) ≤ 2 ^ 3 := by norm_num
          _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
          _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      have hlog3 : Real.log Real.pi ≤ 3 :=
        (Real.log_le_log Real.pi_pos (Real.pi_le_four.trans h3)).trans_eq (Real.log_exp 3)
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by linarith [Real.two_le_pi]))]
      linarith only [hlog3, hL_gt1]
    have hdig_sum : ‖(1 / 2 : ℂ) * (Complex.digamma (w / 2) + Complex.digamma ((1 - w) / 2))‖ ≤
        22 * L_scale := by
      rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      linarith only [(norm_add_le _ _).trans (add_le_add hdig1_bd hdig2_bd)]
    have h1 := norm_sub_le (-logDeriv riemannZeta w + (Real.log Real.pi : ℂ))
      ((1 / 2 : ℂ) * (Complex.digamma (w / 2) + Complex.digamma ((1 - w) / 2)))
    have h2 := norm_add_le (-logDeriv riemannZeta w) (Real.log Real.pi : ℂ)
    rw [norm_neg] at h2; linarith only [h1, h2, hld_bd, hlogπ_le, hdig_sum]
  have hζ_bd : ‖riemannZeta (w - (y : ℂ) * Complex.I)‖ ≤ L_scale ^ lam := by
    have hw_re : 1 / 2 - 1 / Real.log (Real.log Tbf) ≤ w.re := by
      rw [hw_re_eq]; linarith only [hσ_gt_half, one_div_pos.mpr hll_pos]
    have him_w : |w.im| = t₀ := by dsimp [w]; simp [ht₀_pos.le]
    exact hlam_spec w hw_re (by rw [him_w]; linarith only [ht₀_lo, hTbf_pos])
      (by rw [him_w]; linarith only [ht₀_hi, hTbf_pos])
  have hχ_bd :
      ‖PaperLib.RiemannZeta.chiFactor (1 - w + (y : ℂ) * Complex.I)‖ ≤
        9 * (1 + C_χ) * Tbf ^ (σ - 1 / 2) := by
    set u : ℝ := t₀ + y
    have hu_ge1 : 1 ≤ u := by linarith
    have hu_pos : 0 < u := by linarith
    have harg_eq : 1 - w + (y : ℂ) * Complex.I = ((1 - σ : ℝ) : ℂ) + (u : ℂ) * Complex.I := by
      dsimp [w, u]; push_cast; ring
    rw [harg_eq]
    have hχ1 := hχ_spec σ u hσ_nn hσ_le2 hu_ge1
    rw [abs_of_pos hu_pos] at hχ1
    set main : ℂ := Complex.exp ((Real.pi : ℂ) * Complex.I / 4) *
      Complex.exp (-(u : ℂ) * Complex.I *
        Complex.log ((u : ℂ) / (2 * (Real.pi : ℂ) * (Real.exp 1 : ℂ)))) *
      (((u / (2 * Real.pi) : ℝ) : ℂ) ^ ((σ - 1 / 2 : ℝ) : ℂ))
    have hmain_norm : ‖main‖ = (u / (2 * Real.pi)) ^ (σ - 1 / 2) := by
      dsimp [main]
      have harg_ofReal : (u : ℂ) / (2 * (Real.pi : ℂ) * (Real.exp 1 : ℂ)) =
          ((u / (2 * Real.pi * Real.exp 1) : ℝ) : ℂ) := by push_cast; ring
      rw [norm_mul, norm_mul,
        show (Real.pi : ℂ) * Complex.I / 4 = (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) by
          push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, harg_ofReal,
        show -(u : ℂ) * Complex.I * Complex.log (((u / (2 * Real.pi * Real.exp 1) : ℝ) : ℂ)) =
          ((-(u * Real.log (u / (2 * Real.pi * Real.exp 1))) : ℝ) : ℂ) * Complex.I by
            rw [← Complex.ofReal_log (by positivity)]; push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      simp
    have htri : ‖PaperLib.RiemannZeta.chiFactor ((1 - σ : ℝ) + (u : ℂ) * Complex.I)‖ ≤
        ‖PaperLib.RiemannZeta.chiFactor ((1 - σ : ℝ) + (u : ℂ) * Complex.I) - main‖ + ‖main‖ := by
      simpa [sub_add_cancel] using norm_add_le
        (PaperLib.RiemannZeta.chiFactor ((1 - σ : ℝ) + (u : ℂ) * Complex.I) - main) main
    have hinv : C_χ * u⁻¹ ≤ C_χ := mul_le_of_le_one_right hC_χ.le (inv_le_one_of_one_le₀ hu_ge1)
    have hpow : (u / (2 * Real.pi)) ^ (σ - 1 / 2) ≤ 9 * Tbf ^ (σ - 1 / 2) := by
      have hbase : u / (2 * Real.pi) ≤ 3 * Tbf :=
        (div_le_self hu_pos.le (by linarith [Real.two_le_pi])).trans hty_hi
      have h3 : (3 : ℝ) ^ (σ - 1 / 2) ≤ 9 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by linarith only [hσ_le2] : σ - 1 / 2 ≤ 2)).trans_eq
            (by norm_num : (3 : ℝ) ^ (2 : ℝ) = 9)
      calc (u / (2 * Real.pi)) ^ (σ - 1 / 2)
          ≤ (3 * Tbf) ^ (σ - 1 / 2) := Real.rpow_le_rpow (by positivity) hbase (by linarith)
        _ = (3 : ℝ) ^ (σ - 1 / 2) * Tbf ^ (σ - 1 / 2) := Real.mul_rpow (by norm_num) hTbf_pos.le
        _ ≤ 9 * Tbf ^ (σ - 1 / 2) :=
            mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hTbf_pos.le _)
    have hpow_nn : 0 ≤ (u / (2 * Real.pi)) ^ (σ - 1 / 2) := Real.rpow_nonneg (by positivity) _
    calc ‖PaperLib.RiemannZeta.chiFactor ((1 - σ : ℝ) + (u : ℂ) * Complex.I)‖
        ≤ ‖PaperLib.RiemannZeta.chiFactor ((1 - σ : ℝ) + (u : ℂ) * Complex.I) - main‖ +
            ‖main‖ := htri
      _ ≤ C_χ * (u / (2 * Real.pi)) ^ (σ - 1 / 2) * u⁻¹ + (u / (2 * Real.pi)) ^ (σ - 1 / 2) :=
          add_le_add hχ1 hmain_norm.le
      _ = (1 + C_χ * u⁻¹) * (u / (2 * Real.pi)) ^ (σ - 1 / 2) := by ring
      _ ≤ (1 + C_χ) * (9 * Tbf ^ (σ - 1 / 2)) :=
          mul_le_mul (by linarith only [hinv]) hpow hpow_nn (by positivity)
      _ = 9 * (1 + C_χ) * Tbf ^ (σ - 1 / 2) := by ring
  have hxp_bd : ‖(x : ℂ) ^ (1 - w)‖ ≤ Real.exp (1 + Real.pi / |y|) * Tbf ^ (1 - σ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, show (1 - w).re = 1 - σ by dsimp [w]; simp]
    rcases le_or_gt σ 1 with hσ_le1 | hσ_gt1
    · have hL_neg_le1 : L_scale ^ (-Theta) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hL_gt1.le (by linarith)
      have hx_Tbf : x ≤ Real.exp (Real.pi / |y|) * Tbf :=
        (hx_hi : x ≤ Real.exp (Real.pi / |y|) * (Tbf * L_scale ^ (-Theta))).trans
          (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hTbf_pos.le hL_neg_le1)
            (Real.exp_pos _).le)
      calc x ^ (1 - σ) ≤ (Real.exp (Real.pi / |y|) * Tbf) ^ (1 - σ) :=
            Real.rpow_le_rpow hx_pos.le hx_Tbf (by linarith)
        _ = (Real.exp (Real.pi / |y|)) ^ (1 - σ) * Tbf ^ (1 - σ) :=
            Real.mul_rpow (Real.exp_pos _).le hTbf_pos.le
        _ ≤ Real.exp (Real.pi / |y|) * Tbf ^ (1 - σ) := by
            gcongr; exact Real.rpow_le_self_of_one_le (Real.one_le_exp hpi_y_pos.le) (by linarith)
        _ ≤ Real.exp (1 + Real.pi / |y|) * Tbf ^ (1 - σ) := by gcongr; linarith
    · have hT_div_x : Tbf / x ≤ L_scale ^ Theta := by
        rw [div_le_iff₀ hx_pos]
        calc Tbf = (Tbf * L_scale ^ (-Theta)) * L_scale ^ Theta := by
              rw [mul_assoc, ← Real.rpow_add hL_pos, neg_add_cancel, Real.rpow_zero, mul_one]
          _ ≤ x * L_scale ^ Theta := mul_le_mul_of_nonneg_right hx_lo (by positivity)
          _ = L_scale ^ Theta * x := by ring
      have hσ_sub1_le : σ - 1 ≤ 2 / Real.log Tbf := by
        have hc_sub : rightAbscissa x - 1 = 1 / Real.log x := by
          change 1 + 1 / Real.log x - 1 = _; ring
        have hlogT_pos : 0 < Real.log Tbf := Real.log_pos (by linarith)
        have hlogx_pos : 0 < Real.log x := by linarith only [hlogx_lo, hlogT_pos]
        have h2 : 1 / Real.log x ≤ 2 / Real.log Tbf := by
          rw [div_le_div_iff₀ hlogx_pos hlogT_pos]; linarith only [hlogx_lo]
        linarith only [hσ_hi, hc_sub, h2]
      have hratio_bd : (Tbf / x) ^ (σ - 1) ≤ Real.exp 1 := by
        have hL_Theta_ge1 : 1 ≤ L_scale ^ Theta := Real.one_le_rpow hL_gt1.le (by linarith)
        calc (Tbf / x) ^ (σ - 1) ≤ (L_scale ^ Theta) ^ (σ - 1) :=
              Real.rpow_le_rpow (by positivity) hT_div_x (by linarith)
          _ ≤ (L_scale ^ Theta) ^ (2 / Real.log Tbf) :=
              Real.rpow_le_rpow_of_exponent_le hL_Theta_ge1 hσ_sub1_le
          _ = L_scale ^ (Theta * (2 / Real.log Tbf)) := (Real.rpow_mul hL_pos.le _ _).symm
          _ = Real.exp (2 * Theta / Real.log (Real.log Tbf)) := by
              change (Real.exp (Real.log Tbf / Real.log (Real.log Tbf))) ^ _ = _
              rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
              have hlogT_ne : Real.log Tbf ≠ 0 := (Real.log_pos (by linarith)).ne'
              congr 1; field_simp [hlogT_ne]
          _ ≤ Real.exp 1 := Real.exp_le_exp.mpr ((div_le_one hll_pos).mpr
              ((by nlinarith only [hTheta] : 2 * Theta ≤ Theta ^ 2).trans hll_Theta))
      have hxp_eq : x ^ (1 - σ) = (Tbf / x) ^ (σ - 1) * Tbf ^ (1 - σ) := by
        have hx_rw : x ^ (1 - σ) = (x ^ (σ - 1))⁻¹ := by
          rw [← Real.rpow_neg hx_pos.le]; congr 1; ring
        have hT_rw : Tbf ^ (σ - 1) * Tbf ^ (1 - σ) = 1 := by
          rw [← Real.rpow_add hTbf_pos]; norm_num
        calc x ^ (1 - σ) = 1 * (x ^ (σ - 1))⁻¹ := by rw [one_mul, hx_rw]
          _ = (Tbf ^ (σ - 1) * Tbf ^ (1 - σ)) * (x ^ (σ - 1))⁻¹ := congrArg (· * _) hT_rw.symm
          _ = (Tbf ^ (σ - 1) / x ^ (σ - 1)) * Tbf ^ (1 - σ) := by rw [div_eq_mul_inv]; ring
          _ = (Tbf / x) ^ (σ - 1) * Tbf ^ (1 - σ) := by
              rw [← Real.div_rpow hTbf_pos.le hx_pos.le]
      rw [hxp_eq]
      exact (mul_le_mul_of_nonneg_right hratio_bd (Real.rpow_nonneg hTbf_pos.le _)).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hpi_y_pos]))
          (Real.rpow_nonneg hTbf_pos.le _))
  have hT_comb : Tbf ^ (σ - 1 / 2) * Tbf ^ (1 - σ) = Tbf ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hTbf_pos]; congr 1; ring
  have hL_comb : L_scale * L_scale ^ lam = L_scale ^ (lam + 1) :=
    ((congrArg (· * L_scale ^ lam) (Real.rpow_one L_scale).symm).trans
      (Real.rpow_add hL_pos 1 lam).symm).trans (congrArg (L_scale ^ ·) (add_comm 1 lam))
  dsimp [reflectedIntegrand]; rw [norm_mul, norm_mul, norm_mul]
  calc _ ≤ (2 * C_pf + 2 * C_cnt + 25) * L_scale * L_scale ^ lam *
          (9 * (1 + C_χ) * Tbf ^ (σ - 1 / 2)) *
          (Real.exp (1 + Real.pi / |y|) * Tbf ^ (1 - σ)) := by gcongr
    _ = ((2 * C_pf + 2 * C_cnt + 25) * (9 * (1 + C_χ)) * Real.exp (1 + Real.pi / |y|)) *
          (Tbf ^ (1 / 2 : ℝ) * L_scale ^ (lam + 1)) := by
        rw [← hT_comb, ← hL_comb]; ring

/-- Reflected left-vertical contour identity `\eqref{eq:I3Js equation}`:
`contourI3 y x T₁ T₂ = contourJ1 y x T₁ T₂ + contourJ2 y x T₁ T₂ + contourJ3 y x T₁ T₂ +
  O(Tbf ^ (1 / 2) * L_scale ^ (littlewoodShiftExp hRH + 1))`. -/
theorem contourI3_eq_contourJ_sum_add_error (hRH : RiemannHypothesis) (y Theta : ℝ)
    (hy : y ≠ 0) (hTheta : 2 ≤ Theta) :
    ∃ C > 0, ∃ T₀ > 0, ∀ (T₁ T₂ x : ℝ),
      T₀ ≤ midHeight T₁ T₂ → 10 * (|y| + 1) ≤ T₁ → T₁ < T₂ → T₂ < 2 * T₁ →
      let Tbf := midHeight T₁ T₂
      let L_scale := subExpScale Tbf
      Real.exp (Real.exp 7) ≤ Tbf → Theta ^ 2 ≤ Real.log (Real.log Tbf) →
      |y|⁻¹ ≤ Real.log Tbf / Real.log (Real.log Tbf) →
      primeScaleLower Tbf Theta ≤ x → x ≤ primeScaleUpper y Tbf Theta →
      ‖contourI3 y x T₁ T₂ -
          (contourJ1 y x T₁ T₂ + contourJ2 y x T₁ T₂ + contourJ3 y x T₁ T₂)‖ ≤
        C * (Tbf ^ (1 / 2 : ℝ) * L_scale ^ (littlewoodShiftExp hRH + 1)) := by
  obtain ⟨T₀_shift, hT₀_pos, hshift⟩ := littlewoodShiftExp_spec hRH y
  obtain ⟨C_χ, hC_χ, hχ_spec⟩ := chiFactor_one_sub_add_mul_I_asymptotic 0 2
  obtain ⟨C_pf, hC_pf, hpf⟩ := logDeriv_riemannZeta_local_partial_fraction
  obtain ⟨C_cnt, hC_cnt, hcnt⟩ := exists_sum_zetaZeroOrder_near_strip_le
  let K_h : ℝ := (2 * C_pf + 2 * C_cnt + 25) * (9 * (1 + C_χ)) * Real.exp (1 + Real.pi / |y|)
  let C_tot : ℝ := (2 / Real.pi) * K_h + 1
  refine ⟨C_tot, by positivity, T₀_shift, hT₀_pos,
    fun T₁ T₂ x hT₀ hT₁ h12 h21 hTbf hll_Theta hll_y hx_lo hx_hi ↦ ?_⟩
  let Tbf := midHeight T₁ T₂
  let L_scale := subExpScale Tbf
  let b' := rightReflAbscissa Tbf
  let c := rightAbscissa x
  let lam := littlewoodShiftExp hRH
  obtain ⟨_, hll7, _⟩ := log_log_ge_seven_of_exp_exp_seven_le hTbf
  obtain ⟨_, hlogx_lo, _, hc_gt1, hc_le2, hx_pos⟩ :=
    log_prime_approx hTheta hTbf hll_Theta hll_y hx_lo hx_hi
  obtain ⟨_, hTbf_2T₁, h34_T₂, _, _, _, hT₂_y⟩ := midHeight_comparability hT₁ h12 h21
  have hTbf_pos : 0 < Tbf := lt_of_lt_of_le (Real.exp_pos _) hTbf
  have hL_pos : 0 < L_scale := Real.exp_pos _
  have hK_nn : 0 ≤ K_h := mul_nonneg (mul_nonneg (by positivity) (by positivity))
    (Real.exp_pos _).le
  have hTL_nn : 0 ≤ Tbf ^ (1 / 2 : ℝ) * L_scale ^ (lam + 1) :=
    mul_nonneg (Real.rpow_nonneg hTbf_pos.le _) (Real.rpow_nonneg hL_pos.le _)
  have hb'_gt_half : 1 / 2 < b' := by
    change 1 / 2 < 1 / 2 + 1 / Real.log (Real.log Tbf)
    linarith [show 0 < 1 / Real.log (Real.log Tbf) by positivity]
  have hb'_lt_c : b' < c := by
    have h1 : 1 / Real.log (Real.log Tbf) ≤ 1 / 7 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) hll7
    have hb'_le : b' ≤ 9 / 14 := by change 1 / 2 + 1 / Real.log (Real.log Tbf) ≤ 9 / 14; linarith
    change b' < rightAbscissa x; linarith
  have hcb'_le2 : c - b' ≤ 2 := by
    have hb'_gt0 : 0 < b' := by linarith
    change rightAbscissa x - b' ≤ 2; linarith
  have hI3_eq : contourI3 y x T₁ T₂ =
      -(1 / (2 * (Real.pi : ℂ))) *
        ∫ t in T₁..T₂, reflectedIntegrand y x ((b' : ℂ) - (t : ℂ) * Complex.I) := by
    have hI3_def : contourI3 y x T₁ T₂ = -(1 / (2 * (Real.pi : ℂ))) *
        ∫ t in T₁..T₂,
          shiftZetaMeromorphic y ((leftAbscissa Tbf : ℂ) + (t : ℂ) * Complex.I) *
            (x : ℂ) ^ ((leftAbscissa Tbf : ℂ) + (t : ℂ) * Complex.I) := rfl
    rw [hI3_def]; congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le h12.le, Set.mem_Icc] at ht
    exact contourI3_integrand_eq_reflected hRH hTbf (by linarith [ht.1])
  have hG_diff : DifferentiableOn ℂ (reflectedIntegrand y x) ([[b', c]] ×ℂ [[-T₂, -T₁]]) :=
    reflectedIntegrand_differentiableOn hRH hx_pos hb'_gt_half hb'_lt_c.le hT₁ h12.le
  have hJ_sum_eq :
      contourJ1 y x T₁ T₂ + contourJ2 y x T₁ T₂ + contourJ3 y x T₁ T₂ =
        -(1 / (2 * (Real.pi : ℂ))) *
          ∫ t in T₁..T₂, reflectedIntegrand y x ((c : ℂ) - (t : ℂ) * Complex.I) := by
    let A : ℝ → ℂ := fun t ↦
      riemannZeta ((c : ℂ) - (t : ℂ) * Complex.I - (y : ℂ) * Complex.I) *
        PaperLib.RiemannZeta.chiFactor (1 - ((c : ℂ) - (t : ℂ) * Complex.I) + (y : ℂ) * Complex.I) *
        (x : ℂ) ^ (-((c : ℂ) - (t : ℂ) * Complex.I))
    let f₁ : ℝ → ℂ := fun t ↦ logDeriv riemannZeta ((c : ℂ) - (t : ℂ) * Complex.I) * A t
    let f₃ : ℝ → ℂ := fun t ↦
      (Complex.digamma (((c : ℂ) - (t : ℂ) * Complex.I) / 2) +
        Complex.digamma ((1 - ((c : ℂ) - (t : ℂ) * Complex.I)) / 2)) * A t
    have hw_line : ∀ t : ℝ, ContinuousAt (fun u : ℝ ↦ (c : ℂ) - (u : ℂ) * Complex.I) t :=
      fun _ ↦ (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).continuousAt
    have hcont_A : ContinuousOn A (Set.uIcc T₁ T₂) := by
      intro t ht
      have htI := ht
      rw [Set.uIcc_of_le h12.le, Set.mem_Icc] at htI
      set w : ℂ := (c : ℂ) - (t : ℂ) * Complex.I
      have hwy_im : (w - (y : ℂ) * Complex.I).im ≤ -10 := by
        have him : (w - (y : ℂ) * Complex.I).im = -t - y := by simp [w]
        rw [him]; linarith [neg_abs_le y, htI.1]
      have hwy1 : w - (y : ℂ) * Complex.I ≠ 1 := fun h ↦ by rw [h, one_im] at hwy_im; linarith
      have hζc : ContinuousAt (fun u : ℝ ↦
          riemannZeta ((c : ℂ) - (u : ℂ) * Complex.I - (y : ℂ) * Complex.I)) t :=
        (differentiableAt_riemannZeta hwy1).continuousAt.comp_of_eq ((hw_line t).sub_const _) rfl
      have hchi_im : (1 - w + (y : ℂ) * Complex.I).im ≠ 0 := by
        have him : (1 - w + (y : ℂ) * Complex.I).im = t + y := by simp [w]
        rw [him]; linarith [neg_abs_le y, htI.1]
      have hchi_at : ContinuousAt (fun u : ℝ ↦
          PaperLib.RiemannZeta.chiFactor
            (1 - ((c : ℂ) - (u : ℂ) * Complex.I) + (y : ℂ) * Complex.I)) t :=
        (differentiableAt_chiFactor_of_im_ne_zero hchi_im).continuousAt.comp_of_eq
          ((continuousAt_const.sub (hw_line t)).add continuousAt_const) (by simp [w])
      have hcp_at : ContinuousAt (fun u : ℝ ↦ (x : ℂ) ^ (-((c : ℂ) - (u : ℂ) * Complex.I))) t :=
        ((Differentiable.const_cpow differentiable_id.neg
          (Or.inl (Complex.ofReal_ne_zero.mpr hx_pos.ne'))).continuous.continuousAt).comp
          (hw_line t)
      exact ((hζc.mul hchi_at).mul hcp_at).continuousWithinAt
    have hcont_f1 : ContinuousOn f₁ (Set.uIcc T₁ T₂) := by
      intro t ht
      have htI := ht
      rw [Set.uIcc_of_le h12.le, Set.mem_Icc] at htI
      set w : ℂ := (c : ℂ) - (t : ℂ) * Complex.I
      have hw1 : w ≠ 1 := fun h ↦ by
        have him := congrArg Complex.im h; simp [w] at him; linarith [abs_nonneg y, htI.1]
      have hζw : riemannZeta w ≠ 0 := fun h0 ↦ by
        have hre : (1 / 2 : ℝ) < w.re := by
          rw [show w.re = c by dsimp [w]; simp]; exact lt_trans (by norm_num) hc_gt1
        linarith [riemannZeta_re_eq_half_of_pos hRH (by linarith) h0]
      have hld_at : ContinuousAt (fun u : ℝ ↦
          logDeriv riemannZeta ((c : ℂ) - (u : ℂ) * Complex.I)) t :=
        (AnalyticAt.logDeriv
          (analyticOn_riemannZeta w hw1) hζw).continuousAt.comp_of_eq (hw_line t) rfl
      exact hld_at.continuousWithinAt.mul (hcont_A t ht)
    have hcont_f3 : ContinuousOn f₃ (Set.uIcc T₁ T₂) := by
      intro t ht
      have htI := ht
      rw [Set.uIcc_of_le h12.le, Set.mem_Icc] at htI
      set w : ℂ := (c : ℂ) - (t : ℂ) * Complex.I
      have ht_pos : 0 < t := by linarith [abs_nonneg y, htI.1]
      have hw2_im : (w / 2).im ≠ 0 := by dsimp [w]; simp; linarith
      have h1w2_im : ((1 - w) / 2).im ≠ 0 := by dsimp [w]; simp; linarith
      have hd1 : ContinuousAt (fun u : ℝ ↦
          Complex.digamma (((c : ℂ) - (u : ℂ) * Complex.I) / 2)) t :=
        (differentiableAt_digamma_of_im_ne_zero hw2_im).continuousAt.comp_of_eq
          ((hw_line t).div_const 2) (by simp [w])
      have hd2 : ContinuousAt (fun u : ℝ ↦
          Complex.digamma ((1 - ((c : ℂ) - (u : ℂ) * Complex.I)) / 2)) t :=
        (differentiableAt_digamma_of_im_ne_zero h1w2_im).continuousAt.comp_of_eq
          ((continuousAt_const.sub (hw_line t)).div_const 2) (by simp [w])
      exact (hd1.add hd2).continuousWithinAt.mul (hcont_A t ht)
    have hG_eq : -(1 / (2 * (Real.pi : ℂ))) *
          ∫ t in T₁..T₂, reflectedIntegrand y x ((c : ℂ) - (t : ℂ) * Complex.I) =
        ∫ t in T₁..T₂,
          (((x : ℂ) / (2 * (Real.pi : ℂ))) * f₁ t +
            (-((x : ℂ) * (Real.log Real.pi : ℂ)) / (2 * (Real.pi : ℂ))) * A t +
            ((x : ℂ) / (4 * (Real.pi : ℂ))) * f₃ t) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      set w : ℂ := (c : ℂ) - (t : ℂ) * Complex.I
      have hcp : (x : ℂ) ^ (1 - w) = (x : ℂ) * (x : ℂ) ^ (-w) := by
        rw [show 1 - w = 1 + (-w) by ring,
          Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx_pos.ne'), Complex.cpow_one]
      dsimp [reflectedIntegrand, f₁, f₃, A]; rw [hcp]; ring
    have hJ1 : ((x : ℂ) / (2 * (Real.pi : ℂ))) * ∫ t in T₁..T₂, f₁ t = contourJ1 y x T₁ T₂ := by
      have hJ1_def : contourJ1 y x T₁ T₂ = ((x : ℂ) / (2 * (Real.pi : ℂ))) *
          ∫ t in T₁..T₂, logDeriv riemannZeta ((c : ℂ) - (t : ℂ) * Complex.I) *
            riemannZeta ((c : ℂ) - (t : ℂ) * Complex.I - (y : ℂ) * Complex.I) *
            PaperLib.RiemannZeta.chiFactor
              (1 - ((c : ℂ) - (t : ℂ) * Complex.I) + (y : ℂ) * Complex.I) *
            (x : ℂ) ^ (-((c : ℂ) - (t : ℂ) * Complex.I)) := rfl
      rw [hJ1_def]; dsimp [f₁, A]; congr 1
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    have hJ2 : (-((x : ℂ) * (Real.log Real.pi : ℂ)) / (2 * (Real.pi : ℂ))) *
        ∫ t in T₁..T₂, A t = contourJ2 y x T₁ T₂ := rfl
    have hJ3 : ((x : ℂ) / (4 * (Real.pi : ℂ))) * ∫ t in T₁..T₂, f₃ t = contourJ3 y x T₁ T₂ := by
      have hJ3_def : contourJ3 y x T₁ T₂ = ((x : ℂ) / (4 * (Real.pi : ℂ))) *
          ∫ t in T₁..T₂,
            (Complex.digamma (((c : ℂ) - (t : ℂ) * Complex.I) / 2) +
              Complex.digamma ((1 - ((c : ℂ) - (t : ℂ) * Complex.I)) / 2)) *
            riemannZeta ((c : ℂ) - (t : ℂ) * Complex.I - (y : ℂ) * Complex.I) *
            PaperLib.RiemannZeta.chiFactor
              (1 - ((c : ℂ) - (t : ℂ) * Complex.I) + (y : ℂ) * Complex.I) *
            (x : ℂ) ^ (-((c : ℂ) - (t : ℂ) * Complex.I)) := rfl
      rw [hJ3_def]; dsimp [f₃, A]; congr 1
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hG_eq, intervalIntegral.integral_add
      ((hcont_f1.intervalIntegrable.const_mul _).add (hcont_A.intervalIntegrable.const_mul _))
      (hcont_f3.intervalIntegrable.const_mul _),
      intervalIntegral.integral_add (hcont_f1.intervalIntegrable.const_mul _)
        (hcont_A.intervalIntegrable.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hJ1, hJ2, hJ3]
  have hrect :
      (∫ σ in b'..c, reflectedIntegrand y x ((σ : ℂ) - (T₂ : ℂ) * Complex.I)) -
        (∫ σ in b'..c, reflectedIntegrand y x ((σ : ℂ) - (T₁ : ℂ) * Complex.I)) +
        Complex.I • (∫ t in T₁..T₂, reflectedIntegrand y x ((c : ℂ) - (t : ℂ) * Complex.I)) -
        Complex.I • (∫ t in T₁..T₂, reflectedIntegrand y x ((b' : ℂ) - (t : ℂ) * Complex.I)) =
      0 := by
    let z_bl : ℂ := (b' : ℂ) + ((-T₂ : ℝ) : ℂ) * Complex.I
    let w_tr : ℂ := (c : ℂ) + ((-T₁ : ℝ) : ℂ) * Complex.I
    have hz_re : z_bl.re = b' := by simp [z_bl]
    have hw_re : w_tr.re = c := by simp [w_tr]
    have hz_im : z_bl.im = -T₂ := by simp [z_bl]
    have hw_im : w_tr.im = -T₁ := by simp [w_tr]
    have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      (reflectedIntegrand y x) z_bl w_tr (by rwa [hz_re, hw_re, hz_im, hw_im])
    have hcomp_neg : ∀ σ : ℝ,
        (∫ u in (-T₂)..(-T₁), reflectedIntegrand y x ((σ : ℂ) + (u : ℂ) * Complex.I)) =
          ∫ t in T₁..T₂, reflectedIntegrand y x ((σ : ℂ) - (t : ℂ) * Complex.I) := fun σ ↦ by
      rw [← intervalIntegral.integral_comp_neg
        (fun u : ℝ ↦ reflectedIntegrand y x ((σ : ℂ) + (u : ℂ) * Complex.I)) (a := T₁) (b := T₂)]
      exact intervalIntegral.integral_congr fun t _ ↦ by congr 1; push_cast; ring
    have hsub1 : (fun σ : ℝ ↦ reflectedIntegrand y x ((σ : ℂ) + ((-T₂ : ℝ) : ℂ) * Complex.I)) =
        fun σ : ℝ ↦ reflectedIntegrand y x ((σ : ℂ) - (T₂ : ℂ) * Complex.I) := by
      ext σ; congr 1; push_cast; ring
    have hsub2 : (fun σ : ℝ ↦ reflectedIntegrand y x ((σ : ℂ) + ((-T₁ : ℝ) : ℂ) * Complex.I)) =
        fun σ : ℝ ↦ reflectedIntegrand y x ((σ : ℂ) - (T₁ : ℂ) * Complex.I) := by
      ext σ; congr 1; push_cast; ring
    rw [hz_re, hw_re, hz_im, hw_im, hsub1, hsub2, hcomp_neg c, hcomp_neg b'] at h0
    exact h0
  have hdiff_norm :
      ‖(∫ t in T₁..T₂, reflectedIntegrand y x ((b' : ℂ) - (t : ℂ) * Complex.I)) -
          (∫ t in T₁..T₂, reflectedIntegrand y x ((c : ℂ) - (t : ℂ) * Complex.I))‖ =
        ‖(∫ σ in b'..c, reflectedIntegrand y x ((σ : ℂ) - (T₂ : ℂ) * Complex.I)) -
          (∫ σ in b'..c, reflectedIntegrand y x ((σ : ℂ) - (T₁ : ℂ) * Complex.I))‖ := by
    have heq_I : Complex.I *
          ((∫ t in T₁..T₂, reflectedIntegrand y x ((b' : ℂ) - (t : ℂ) * Complex.I)) -
            (∫ t in T₁..T₂, reflectedIntegrand y x ((c : ℂ) - (t : ℂ) * Complex.I))) =
        (∫ σ in b'..c, reflectedIntegrand y x ((σ : ℂ) - (T₂ : ℂ) * Complex.I)) -
          (∫ σ in b'..c, reflectedIntegrand y x ((σ : ℂ) - (T₁ : ℂ) * Complex.I)) := by
      simp only [smul_eq_mul] at hrect; linear_combination -hrect
    rw [← heq_I, norm_mul, Complex.norm_I, one_mul]
  have hhoriz_bd : ∀ t₀ : ℝ, T₁ ≤ t₀ → t₀ ≤ T₂ →
      ‖∫ σ in b'..c, reflectedIntegrand y x ((σ : ℂ) - (t₀ : ℂ) * Complex.I)‖ ≤
        2 * K_h * (Tbf ^ (1 / 2 : ℝ) * L_scale ^ (lam + 1)) := by
    intro t₀ ht₀_1 ht₀_2
    have ht₀_lo : (1 / 2 : ℝ) * Tbf ≤ t₀ := by change (1 / 2 : ℝ) * midHeight T₁ T₂ ≤ t₀; linarith
    have ht₀_hi : t₀ ≤ (4 / 3 : ℝ) * Tbf := by
      change t₀ ≤ (4 / 3 : ℝ) * midHeight T₁ T₂; linarith
    have hty_hi : t₀ + y ≤ 3 * Tbf := by change t₀ + y ≤ 3 * midHeight T₁ T₂; linarith
    have hlam_s : ∀ s : ℂ, 1 / 2 - 1 / Real.log (Real.log Tbf) ≤ s.re →
        (1 / 100 : ℝ) * Tbf ≤ |s.im| → |s.im| ≤ 100 * Tbf →
        ‖riemannZeta (s - (y : ℂ) * Complex.I)‖ ≤ L_scale ^ lam :=
      fun s hsre him1 him2 ↦ (hshift Tbf s hT₀ hsre him1 him2).2
    have hpt : ∀ σ ∈ Set.uIoc b' c,
        ‖reflectedIntegrand y x ((σ : ℂ) - (t₀ : ℂ) * Complex.I)‖ ≤
          K_h * (Tbf ^ (1 / 2 : ℝ) * L_scale ^ (lam + 1)) := by
      intro σ hσ
      rw [Set.uIoc_of_le hb'_lt_c.le, Set.mem_Ioc] at hσ
      exact norm_reflectedIntegrand_horiz_le hRH hy hlam_s hχ_spec hpf hcnt hC_χ hC_pf hC_cnt
        hTbf hTheta hll_Theta hx_pos hlogx_lo hx_lo hx_hi hc_le2 (hT₁.trans ht₀_1) ht₀_lo ht₀_hi
        hty_hi hσ.1.le hσ.2
    have hbnd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have habs_cb' : |c - b'| = c - b' := abs_of_nonneg (sub_nonneg.mpr hb'_lt_c.le)
    rw [habs_cb'] at hbnd
    exact hbnd.trans ((mul_le_mul_of_nonneg_left hcb'_le2 (mul_nonneg hK_nn hTL_nn)).trans_eq
      (by ring))
  have htri :
      ‖(∫ σ in b'..c, reflectedIntegrand y x ((σ : ℂ) - (T₂ : ℂ) * Complex.I)) -
          (∫ σ in b'..c, reflectedIntegrand y x ((σ : ℂ) - (T₁ : ℂ) * Complex.I))‖ ≤
        4 * K_h * (Tbf ^ (1 / 2 : ℝ) * L_scale ^ (lam + 1)) :=
    (norm_sub_le _ _).trans
      ((add_le_add (hhoriz_bd T₂ h12.le le_rfl) (hhoriz_bd T₁ le_rfl h12.le)).trans_eq (by ring))
  rw [hI3_eq, hJ_sum_eq, ← mul_sub, norm_mul, norm_neg, one_div, norm_inv, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, hdiff_norm]
  calc (2 * Real.pi)⁻¹ *
        ‖(∫ σ in b'..c, reflectedIntegrand y x ((σ : ℂ) - (T₂ : ℂ) * Complex.I)) -
          (∫ σ in b'..c, reflectedIntegrand y x ((σ : ℂ) - (T₁ : ℂ) * Complex.I))‖
      ≤ (2 * Real.pi)⁻¹ * (4 * K_h * (Tbf ^ (1 / 2 : ℝ) * L_scale ^ (lam + 1))) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
    _ = ((2 / Real.pi) * K_h) * (Tbf ^ (1 / 2 : ℝ) * L_scale ^ (lam + 1)) := by
        field_simp [Real.pi_ne_zero]; ring
    _ ≤ C_tot * (Tbf ^ (1 / 2 : ℝ) * L_scale ^ (lam + 1)) :=
        mul_le_mul_of_nonneg_right (by dsimp [C_tot]; linarith only) hTL_nn

end Papers.arxiv_2405_11084
