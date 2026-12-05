module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "On quantum Floquet
   theorem", arXiv:2404.06999, https://arxiv.org/abs/2404.06999. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06999.ForcingResonant
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Quantitative Decay Estimates for the First-Order Forcing Term

This module completes the proof of Lemma 3.2 (`norm_phiForcing_le`) for the forcing term
$\Phi_k(t)$ in the variation-of-constants equation governing the difference $\psi_k - \psi_k^{(1)}$
between the exact $k_0$-th column of the quantum Schrödinger propagator and its first-order
approximation.

## Main declarations

* `Papers.arxiv_2404_06999.norm_phiForcing_self_le`: diagonal estimate ($k = k_0$) exploiting
  symmetry cancellation between $j = k_0 \pm l$ and integration by parts.
* `Papers.arxiv_2404_06999.norm_phiForcing_of_sq_ne_le`: non-resonant estimate
  ($k \neq \pm k_0$) via integration by parts and discrete convolution bounds.
* `Papers.arxiv_2404_06999.phiBoundConst` and `Papers.arxiv_2404_06999.norm_phiForcing_le`:
  unified bound
  $\|\Phi_k(t)\| \le c_\Phi e^{-\beta |k - k_0|} /
    (\langle k_0 \rangle^2 \langle k - k_0 \rangle^{\alpha - 1})$
  for all $k_0, k \in \mathbb{Z}$ and $|t| \le t_0$.

## Source correspondence

* Diagonal forcing bound (`\label{lem:Phi}`, case `(a)`, `\label{A}`--`\label{C}`):
  `norm_phiForcing_self_le`.
* Non-resonant forcing bound (`\label{lem:Phi}`, case `(b)`, `\label{D}`--`\label{G}`):
  `norm_phiForcing_of_sq_ne_le`.
* Combined Lemma 3.2 (`\label{lem:Phi}`, Section 5.3): `phiBoundConst`, `norm_phiForcing_le`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Topology
open scoped Interval Real
open scoped Papers.arxiv_2404_06999

namespace Papers.arxiv_2404_06999

/-! ### 1. Case (a): Diagonal forcing bound (`k = k₀`) -/

private lemma tsum_nat_shift_inv_jb_sq_le :
    (∑' n : ℕ, 1 / (japaneseBracket ((n + 1 : ℕ) : ℤ)) ^ 2) ≤
      ∑' m : ℤ, 1 / (japaneseBracket m) ^ 2 := by
  let g : ℤ → ℝ := fun m ↦ 1 / (japaneseBracket m) ^ 2
  have hg : Summable g := summable_inv_japaneseBracket_pow (by norm_num)
  have hpos : Summable (fun n : ℕ ↦ g (n : ℤ)) := hg.comp_injective Nat.cast_injective
  have hneg : Summable (fun n : ℕ ↦ g (-((n : ℤ) + 1))) :=
    hg.comp_injective fun a b h ↦ by omega
  have hsplit := tsum_of_nat_of_neg_add_one hpos hneg
  have hzero : (∑' n : ℕ, g (n : ℤ)) = g 0 + ∑' n : ℕ, g ((n + 1 : ℕ) : ℤ) :=
    hpos.tsum_eq_zero_add
  have hg0 : 0 ≤ g 0 := by positivity
  have hneg_nn : 0 ≤ ∑' n : ℕ, g (-((n : ℤ) + 1)) := tsum_nonneg fun _ ↦ by positivity
  linarith

private lemma norm_a1_pair_of_ne_two_abs {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ}
    {β c_v : ℝ} (hV : IsSmoothPotential V α γ β c_v) (hα : 2 ≤ α) (k₀ : ℤ) {l : ℕ}
    (hl_pos : 1 ≤ l) (hl_ne : (l : ℤ) ≠ 2 * |k₀|) (t : ℝ) :
    ‖(∫ τ in (0 : ℝ)..t,
        (spatialFourierCoeff V (k₀ - (k₀ + (l : ℤ))) τ *
          spatialFourierCoeff V ((k₀ + (l : ℤ)) - k₀) τ) /
          ((k₀ : ℂ) ^ 2 - ((k₀ + (l : ℤ) : ℤ) : ℂ) ^ 2)) +
      (∫ τ in (0 : ℝ)..t,
        (spatialFourierCoeff V (k₀ - (k₀ - (l : ℤ))) τ *
          spatialFourierCoeff V ((k₀ - (l : ℤ)) - k₀) τ) /
          ((k₀ : ℂ) ^ 2 - ((k₀ - (l : ℤ) : ℤ) : ℂ) ^ 2))‖ ≤
      |t| * c_v ^ 2 * (3 / ((japaneseBracket k₀) ^ 2 * (japaneseBracket l) ^ 2)) := by
  have hcv := hV.cv_nonneg
  have hden1 : (k₀ : ℂ) ^ 2 - ((k₀ + (l : ℤ) : ℤ) : ℂ) ^ 2 ≠ 0 := by
    have hr : (k₀ : ℝ) ^ 2 - ((k₀ + (l : ℤ) : ℤ) : ℝ) ^ 2 ≠ 0 := by
      apply sq_sub_sq_ne_zero_real
      intro hsq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | heq <;>
        rcases le_total 0 k₀ with hk | hk <;>
        simp_all [abs_of_nonneg, abs_of_nonpos] <;>
        omega
    exact_mod_cast hr
  have hden2 : (k₀ : ℂ) ^ 2 - ((k₀ - (l : ℤ) : ℤ) : ℂ) ^ 2 ≠ 0 := by
    have hr : (k₀ : ℝ) ^ 2 - ((k₀ - (l : ℤ) : ℤ) : ℝ) ^ 2 ≠ 0 := by
      apply sq_sub_sq_ne_zero_real
      intro hsq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | heq <;>
        rcases le_total 0 k₀ with hk | hk <;>
        simp_all [abs_of_nonneg, abs_of_nonpos] <;>
        omega
    exact_mod_cast hr
  have hden4_real : (4 : ℝ) * (k₀ : ℝ) ^ 2 - (l : ℝ) ^ 2 ≠ 0 := by
    intro hz
    have hzi : (2 * k₀) ^ 2 - (l : ℤ) ^ 2 = 0 := by
      have : ((2 * k₀ : ℤ) : ℝ) ^ 2 - (l : ℝ) ^ 2 = 0 := by push_cast; linarith
      exact_mod_cast this
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp hzi) with heq | heq <;>
      rcases le_total 0 k₀ with hk | hk <;>
      simp_all [abs_of_nonneg, abs_of_nonpos] <;>
      omega
  have hden4 : (4 : ℂ) * (k₀ : ℂ) ^ 2 - (l : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden4_real
  have hsub1 : k₀ - (k₀ + (l : ℤ)) = -(l : ℤ) := by ring
  have hsub2 : (k₀ + (l : ℤ)) - k₀ = (l : ℤ) := by ring
  have hsub3 : k₀ - (k₀ - (l : ℤ)) = (l : ℤ) := by ring
  have hsub4 : (k₀ - (l : ℤ)) - k₀ = -(l : ℤ) := by ring
  have hc1 : Continuous (fun τ : ℝ ↦
      (spatialFourierCoeff V (k₀ - (k₀ + (l : ℤ))) τ *
        spatialFourierCoeff V ((k₀ + (l : ℤ)) - k₀) τ) /
        ((k₀ : ℂ) ^ 2 - ((k₀ + (l : ℤ) : ℤ) : ℂ) ^ 2)) :=
    ((hV.contDiff_fourier _).continuous.mul (hV.contDiff_fourier _).continuous).div_const _
  have hc2 : Continuous (fun τ : ℝ ↦
      (spatialFourierCoeff V (k₀ - (k₀ - (l : ℤ))) τ *
        spatialFourierCoeff V ((k₀ - (l : ℤ)) - k₀) τ) /
        ((k₀ : ℂ) ^ 2 - ((k₀ - (l : ℤ) : ℤ) : ℂ) ^ 2)) :=
    ((hV.contDiff_fourier _).continuous.mul (hV.contDiff_fourier _).continuous).div_const _
  rw [← intervalIntegral.integral_add
    (hc1.intervalIntegrable 0 t (μ := volume)) (hc2.intervalIntegrable 0 t (μ := volume))]
  have hint_eq :
      (∫ τ in (0 : ℝ)..t,
        ((spatialFourierCoeff V (k₀ - (k₀ + (l : ℤ))) τ *
          spatialFourierCoeff V ((k₀ + (l : ℤ)) - k₀) τ) /
          ((k₀ : ℂ) ^ 2 - ((k₀ + (l : ℤ) : ℤ) : ℂ) ^ 2) +
        (spatialFourierCoeff V (k₀ - (k₀ - (l : ℤ))) τ *
          spatialFourierCoeff V ((k₀ - (l : ℤ)) - k₀) τ) /
          ((k₀ : ℂ) ^ 2 - ((k₀ - (l : ℤ) : ℤ) : ℂ) ^ 2))) =
      ∫ τ in (0 : ℝ)..t,
        (spatialFourierCoeff V (-(l : ℤ)) τ * spatialFourierCoeff V (l : ℤ) τ) *
          (2 / ((4 : ℂ) * (k₀ : ℂ) ^ 2 - (l : ℂ) ^ 2)) := by
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [hsub1, hsub2, hsub3, hsub4]
    have hfrac :
        1 / ((k₀ : ℂ) ^ 2 - ((k₀ + (l : ℤ) : ℤ) : ℂ) ^ 2) +
          1 / ((k₀ : ℂ) ^ 2 - ((k₀ - (l : ℤ) : ℤ) : ℂ) ^ 2) =
        2 / ((4 : ℂ) * (k₀ : ℂ) ^ 2 - (l : ℂ) ^ 2) := by
      have hmul :
          (((k₀ : ℂ) ^ 2 - ((k₀ + (l : ℤ) : ℤ) : ℂ) ^ 2) +
              ((k₀ : ℂ) ^ 2 - ((k₀ - (l : ℤ) : ℤ) : ℂ) ^ 2)) *
            ((4 : ℂ) * (k₀ : ℂ) ^ 2 - (l : ℂ) ^ 2) =
          (2 : ℂ) *
            (((k₀ : ℂ) ^ 2 - ((k₀ + (l : ℤ) : ℤ) : ℂ) ^ 2) *
              ((k₀ : ℂ) ^ 2 - ((k₀ - (l : ℤ) : ℤ) : ℂ) ^ 2)) := by
        push_cast; ring
      rw [one_div_add_one_div hden1 hden2, div_eq_div_iff (mul_ne_zero hden1 hden2) hden4]
      exact hmul
    calc
      (spatialFourierCoeff V (-(l : ℤ)) τ * spatialFourierCoeff V (l : ℤ) τ) /
          ((k₀ : ℂ) ^ 2 - ((k₀ + (l : ℤ) : ℤ) : ℂ) ^ 2) +
        (spatialFourierCoeff V (l : ℤ) τ * spatialFourierCoeff V (-(l : ℤ)) τ) /
          ((k₀ : ℂ) ^ 2 - ((k₀ - (l : ℤ) : ℤ) : ℂ) ^ 2)
        = (spatialFourierCoeff V (-(l : ℤ)) τ * spatialFourierCoeff V (l : ℤ) τ) *
            (1 / ((k₀ : ℂ) ^ 2 - ((k₀ + (l : ℤ) : ℤ) : ℂ) ^ 2) +
              1 / ((k₀ : ℂ) ^ 2 - ((k₀ - (l : ℤ) : ℤ) : ℂ) ^ 2)) := by ring
      _ = (spatialFourierCoeff V (-(l : ℤ)) τ * spatialFourierCoeff V (l : ℤ) τ) *
            (2 / ((4 : ℂ) * (k₀ : ℂ) ^ 2 - (l : ℂ) ^ 2)) := by rw [hfrac]
  rw [hint_eq]
  let C : ℝ := c_v ^ 2 * (2 / ((japaneseBracket l) ^ (2 * α) *
    |(4 : ℝ) * (k₀ : ℝ) ^ 2 - (l : ℝ) ^ 2|))
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
    (C := C) fun τ _ ↦ by
      rw [norm_mul (spatialFourierCoeff V (-(l : ℤ)) τ * spatialFourierCoeff V (l : ℤ) τ)
          (2 / ((4 : ℂ) * (k₀ : ℂ) ^ 2 - (l : ℂ) ^ 2)),
        norm_mul (spatialFourierCoeff V (-(l : ℤ)) τ) (spatialFourierCoeff V (l : ℤ) τ),
        norm_div]
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      have h4 :
          ‖(4 : ℂ) * (k₀ : ℂ) ^ 2 - (l : ℂ) ^ 2‖ = |(4 : ℝ) * (k₀ : ℝ) ^ 2 - (l : ℝ) ^ 2| := by
        have hcast : (4 : ℂ) * (k₀ : ℂ) ^ 2 - (l : ℂ) ^ 2 =
            (((4 : ℝ) * (k₀ : ℝ) ^ 2 - (l : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [hcast, Complex.norm_real, Real.norm_eq_abs]
      rw [h2, h4]
      have hv1 := norm_spatialFourierCoeff_le hV (-(l : ℤ)) τ
      have hv2 := norm_spatialFourierCoeff_le hV (l : ℤ) τ
      have hexp1 : Real.exp (-β * |((-(l : ℤ) : ℤ) : ℝ)|) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hV.beta_nonneg, abs_nonneg ((-(l : ℤ) : ℤ) : ℝ)])
      have hexp2 : Real.exp (-β * |(((l : ℤ) : ℤ) : ℝ)|) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hV.beta_nonneg, abs_nonneg (((l : ℤ) : ℤ) : ℝ)])
      have hv1' : ‖spatialFourierCoeff V (-(l : ℤ)) τ‖ ≤ c_v / (japaneseBracket l) ^ α := by
        refine hv1.trans ?_
        rw [japaneseBracket_neg]
        exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hcv hexp1)
          (japaneseBracket_pow_pos (l : ℤ) α).le
      have hv2' : ‖spatialFourierCoeff V (l : ℤ) τ‖ ≤ c_v / (japaneseBracket l) ^ α :=
        hv2.trans (div_le_div_of_nonneg_right (mul_le_of_le_one_right hcv hexp2)
          (japaneseBracket_pow_pos (l : ℤ) α).le)
      calc
        ‖spatialFourierCoeff V (-(l : ℤ)) τ‖ * ‖spatialFourierCoeff V (l : ℤ) τ‖ *
            (2 / |(4 : ℝ) * (k₀ : ℝ) ^ 2 - (l : ℝ) ^ 2|)
          ≤ (c_v / (japaneseBracket l) ^ α) * (c_v / (japaneseBracket l) ^ α) *
              (2 / |(4 : ℝ) * (k₀ : ℝ) ^ 2 - (l : ℝ) ^ 2|) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hv1' hv2' (norm_nonneg _)
                (div_nonneg hcv (japaneseBracket_pow_pos _ α).le))
              (by positivity)
        _ = C := by
            simp only [C, two_mul, pow_add]
            ring
  have hle' : ‖∫ τ in (0 : ℝ)..t,
      (spatialFourierCoeff V (-(l : ℤ)) τ * spatialFourierCoeff V (l : ℤ) τ) *
        (2 / ((4 : ℂ) * (k₀ : ℂ) ^ 2 - (l : ℂ) ^ 2))‖ ≤ C * |t| := by
    simpa [sub_zero] using hle
  have hcancel := inv_jb_sq_sub_sq_cancel_le (k₀ := k₀) hα hl_pos hl_ne
  calc
    ‖∫ τ in (0 : ℝ)..t,
        (spatialFourierCoeff V (-(l : ℤ)) τ * spatialFourierCoeff V (l : ℤ) τ) *
          (2 / ((4 : ℂ) * (k₀ : ℂ) ^ 2 - (l : ℂ) ^ 2))‖
      ≤ C * |t| := hle'
    _ = |t| * c_v ^ 2 * (2 / ((japaneseBracket l) ^ (2 * α) *
          |(4 : ℝ) * (k₀ : ℝ) ^ 2 - (l : ℝ) ^ 2|)) := by simp only [C]; ring
    _ ≤ |t| * c_v ^ 2 * (3 / ((japaneseBracket k₀) ^ 2 * (japaneseBracket l) ^ 2)) :=
        mul_le_mul_of_nonneg_left hcancel (by positivity)

private lemma norm_a1_triple_le {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (_hα : 2 ≤ α) {k₀ : ℤ} (hk₀ : k₀ ≠ 0) (t : ℝ) :
    ‖∫ τ in (0 : ℝ)..t,
        (spatialFourierCoeff V (k₀ - 3 * k₀) τ * spatialFourierCoeff V (3 * k₀ - k₀) τ) /
          ((k₀ : ℂ) ^ 2 - ((3 * k₀ : ℤ) : ℂ) ^ 2)‖ ≤
      |t| * c_v ^ 2 / (japaneseBracket k₀) ^ 2 := by
  have hcv := hV.cv_nonneg
  have hk₀_abs : (1 : ℝ) ≤ |(k₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hk₀
  have hjb_k₀ : (japaneseBracket k₀) ^ 2 ≤ 8 * (k₀ : ℝ) ^ 2 := by
    have h1 : japaneseBracket k₀ ≤ 2 * |(k₀ : ℝ)| := by rw [japaneseBracket_def]; linarith
    have hpow := pow_le_pow_left₀ (japaneseBracket_pos k₀).le h1 2
    have h4 : (japaneseBracket k₀) ^ 2 ≤ 4 * (k₀ : ℝ) ^ 2 := by
      simpa [mul_pow, sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] using hpow
    nlinarith [sq_nonneg (k₀ : ℝ)]
  have hden_abs : |(k₀ : ℝ) ^ 2 - ((3 * k₀ : ℤ) : ℝ) ^ 2| = 8 * (k₀ : ℝ) ^ 2 := by
    have heq : (k₀ : ℝ) ^ 2 - ((3 * k₀ : ℤ) : ℝ) ^ 2 = -(8 * (k₀ : ℝ) ^ 2) := by push_cast; ring
    rw [heq, abs_neg, abs_of_nonneg (by positivity)]
  have hden_pos : 0 < 8 * (k₀ : ℝ) ^ 2 := by
    have hk₀_r : (k₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk₀
    positivity
  let C : ℝ := c_v ^ 2 / (8 * (k₀ : ℝ) ^ 2)
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
    (C := C) fun τ _ ↦ by
      have hden : ‖(k₀ : ℂ) ^ 2 - ((3 * k₀ : ℤ) : ℂ) ^ 2‖ =
          |(k₀ : ℝ) ^ 2 - ((3 * k₀ : ℤ) : ℝ) ^ 2| := by
        have hcast : ((k₀ : ℂ) ^ 2 - ((3 * k₀ : ℤ) : ℂ) ^ 2) =
            (((k₀ : ℝ) ^ 2 - ((3 * k₀ : ℤ) : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [hcast, Complex.norm_real, Real.norm_eq_abs]
      rw [norm_div (spatialFourierCoeff V (k₀ - 3 * k₀) τ * spatialFourierCoeff V (3 * k₀ - k₀) τ)
          ((k₀ : ℂ) ^ 2 - ((3 * k₀ : ℤ) : ℂ) ^ 2),
        norm_mul (spatialFourierCoeff V (k₀ - 3 * k₀) τ) (spatialFourierCoeff V (3 * k₀ - k₀) τ),
        hden, hden_abs]
      have hv1 := norm_spatialFourierCoeff_le hV (k₀ - 3 * k₀) τ
      have hv2 := norm_spatialFourierCoeff_le hV (3 * k₀ - k₀) τ
      have hexp1 : Real.exp (-β * |((k₀ - 3 * k₀ : ℤ) : ℝ)|) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hV.beta_nonneg, abs_nonneg ((k₀ - 3 * k₀ : ℤ) : ℝ)])
      have hexp2 : Real.exp (-β * |((3 * k₀ - k₀ : ℤ) : ℝ)|) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hV.beta_nonneg, abs_nonneg ((3 * k₀ - k₀ : ℤ) : ℝ)])
      have hv1' : ‖spatialFourierCoeff V (k₀ - 3 * k₀) τ‖ ≤ c_v :=
        hv1.trans ((div_le_self (mul_nonneg hcv (Real.exp_pos _).le)
          (one_le_japaneseBracket_pow _ α)).trans
          (mul_le_of_le_one_right hcv (by simpa only [Int.cast_sub] using hexp1)))
      have hv2' : ‖spatialFourierCoeff V (3 * k₀ - k₀) τ‖ ≤ c_v :=
        hv2.trans ((div_le_self (mul_nonneg hcv (Real.exp_pos _).le)
          (one_le_japaneseBracket_pow _ α)).trans
          (mul_le_of_le_one_right hcv (by simpa only [Int.cast_sub] using hexp2)))
      calc
        ‖spatialFourierCoeff V (k₀ - 3 * k₀) τ‖ * ‖spatialFourierCoeff V (3 * k₀ - k₀) τ‖ /
            (8 * (k₀ : ℝ) ^ 2)
          ≤ (c_v * c_v) / (8 * (k₀ : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right
              (mul_le_mul hv1' hv2' (norm_nonneg _) hcv) hden_pos.le
        _ = C := by simp only [C, sq]
  have hle' : ‖∫ τ in (0 : ℝ)..t,
      (spatialFourierCoeff V (k₀ - 3 * k₀) τ * spatialFourierCoeff V (3 * k₀ - k₀) τ) /
        ((k₀ : ℂ) ^ 2 - ((3 * k₀ : ℤ) : ℂ) ^ 2)‖ ≤ C * |t| := by
    simpa [sub_zero] using hle
  refine hle'.trans ?_
  have hdiv : C * |t| = |t| * c_v ^ 2 / (8 * (k₀ : ℝ) ^ 2) := by simp only [C]; ring
  rw [hdiv]
  exact div_le_div_of_nonneg_left (by positivity) (japaneseBracket_pow_pos k₀ 2) hjb_k₀

private lemma norm_phi_a4_term_le {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (hα : 2 ≤ α) {h : ℝ} (hh : 0 < h)
    (k₀ : ℤ) {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : |t| ≤ t₀) :
    ‖phiTerm V h k₀ k₀ t (-k₀)‖ ≤ c_v ^ 2 * (t₀ ^ 2 / h) / (japaneseBracket k₀) ^ 2 := by
  have hcv := hV.cv_nonneg
  by_cases hk₀ : k₀ = 0
  · subst hk₀
    simp only [neg_zero, phiTerm_self, norm_zero]
    exact div_nonneg (by positivity) (japaneseBracket_pow_pos 0 2).le
  have hne : -k₀ ≠ k₀ := by omega
  have hterm_eq : phiTerm V h k₀ k₀ t (-k₀) =
      (1 / (Complex.I * (h : ℂ))) * ∫ τ in (0 : ℝ)..t,
        spatialFourierCoeff V (2 * k₀) τ *
          ∫ σ in (0 : ℝ)..τ, spatialFourierCoeff V (-2 * k₀) σ := by
    rw [phiTerm_of_ne V h hne, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [firstApproxMode_neg_self V h hk₀ τ, show k₀ - (-k₀) = 2 * k₀ by ring]
    calc
      star (freePhase h τ k₀) * spatialFourierCoeff V (2 * k₀) τ *
          (freePhase h τ k₀ / (Complex.I * (h : ℂ)) *
            ∫ σ in (0 : ℝ)..τ, spatialFourierCoeff V (-2 * k₀) σ)
        = (1 / (Complex.I * (h : ℂ))) * (star (freePhase h τ k₀) * freePhase h τ k₀) *
            (spatialFourierCoeff V (2 * k₀) τ *
              ∫ σ in (0 : ℝ)..τ, spatialFourierCoeff V (-2 * k₀) σ) := by ring
      _ = (1 / (Complex.I * (h : ℂ))) *
            (spatialFourierCoeff V (2 * k₀) τ *
              ∫ σ in (0 : ℝ)..τ, spatialFourierCoeff V (-2 * k₀) σ) := by
            rw [star_freePhase_mul_self, mul_one]
  have hih_norm : ‖1 / (Complex.I * (h : ℂ))‖ = 1 / h := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg hh.le, one_mul]
  have hjb_le : japaneseBracket k₀ ≤ japaneseBracket (2 * k₀) := by
    refine japaneseBracket_mono_abs ?_
    have : |k₀| ≤ 2 * |k₀| := by linarith [abs_nonneg k₀]
    simpa [abs_mul] using this
  have hjb_pow : (japaneseBracket k₀) ^ 2 ≤ (japaneseBracket (2 * k₀)) ^ (2 * α) :=
    (pow_le_pow_left₀ (japaneseBracket_pos k₀).le hjb_le 2).trans
      (pow_le_pow_right₀ (one_le_japaneseBracket _) (by omega))
  have hv_le : ∀ m : ℤ, ∀ σ : ℝ,
      ‖spatialFourierCoeff V m σ‖ ≤ c_v / (japaneseBracket m) ^ α := fun m σ ↦ by
    have hexp : Real.exp (-β * |((m : ℤ) : ℝ)|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hV.beta_nonneg, abs_nonneg ((m : ℤ) : ℝ)])
    exact (norm_spatialFourierCoeff_le hV m σ).trans
      (div_le_div_of_nonneg_right (mul_le_of_le_one_right hcv hexp)
        (japaneseBracket_pow_pos m α).le)
  let C : ℝ := c_v ^ 2 * t₀ / (japaneseBracket (2 * k₀)) ^ (2 * α)
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
    (C := C) fun τ hτ ↦ by
      have hτ_le : |τ| ≤ t₀ := (abs_le_abs_of_mem_uIcc (Set.uIoc_subset_uIcc hτ)).trans ht
      have hjb_neg : japaneseBracket (-2 * k₀) = japaneseBracket (2 * k₀) := by
        rw [show (-2 * k₀ : ℤ) = -(2 * k₀) by ring, japaneseBracket_neg]
      have hinner : ‖∫ σ in (0 : ℝ)..τ, spatialFourierCoeff V (-2 * k₀) σ‖ ≤
          (c_v / (japaneseBracket (2 * k₀)) ^ α) * |τ| := by
        rw [← hjb_neg]
        simpa [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (0 : ℝ)) (b := τ) (C := c_v / (japaneseBracket (-2 * k₀)) ^ α)
          fun σ _ ↦ hv_le (-2 * k₀) σ
      have hsq_term :
          (c_v / (japaneseBracket (2 * k₀)) ^ α) * (c_v / (japaneseBracket (2 * k₀)) ^ α) =
          c_v ^ 2 / (japaneseBracket (2 * k₀)) ^ (2 * α) := by
        rw [div_mul_div_comm, ← pow_add, ← two_mul]
        ring
      rw [norm_mul (spatialFourierCoeff V (2 * k₀) τ)]
      calc
        ‖spatialFourierCoeff V (2 * k₀) τ‖ *
            ‖∫ σ in (0 : ℝ)..τ, spatialFourierCoeff V (-2 * k₀) σ‖
          ≤ (c_v / (japaneseBracket (2 * k₀)) ^ α) *
              ((c_v / (japaneseBracket (2 * k₀)) ^ α) * |τ|) :=
            mul_le_mul (hv_le (2 * k₀) τ) hinner (norm_nonneg _)
              (div_nonneg hcv (japaneseBracket_pow_pos _ α).le)
        _ ≤ (c_v / (japaneseBracket (2 * k₀)) ^ α) *
              ((c_v / (japaneseBracket (2 * k₀)) ^ α) * t₀) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hτ_le (div_nonneg hcv (japaneseBracket_pow_pos _ α).le))
              (div_nonneg hcv (japaneseBracket_pow_pos _ α).le)
        _ = C := by
            rw [← mul_assoc, hsq_term]
            simp only [C]; ring
  rw [hterm_eq, norm_mul, hih_norm]
  have hint_le' : ‖∫ τ in (0 : ℝ)..t, spatialFourierCoeff V (2 * k₀) τ *
      ∫ σ in (0 : ℝ)..τ, spatialFourierCoeff V (-2 * k₀) σ‖ ≤ C * t₀ :=
    (by simpa [sub_zero] using hint_le : _ ≤ C * |t|).trans
      (mul_le_mul_of_nonneg_left ht (div_nonneg (by positivity) (japaneseBracket_pow_pos _ _).le))
  calc
    (1 / h) * ‖∫ τ in (0 : ℝ)..t, spatialFourierCoeff V (2 * k₀) τ *
        ∫ σ in (0 : ℝ)..τ, spatialFourierCoeff V (-2 * k₀) σ‖
      ≤ (1 / h) * (C * t₀) := mul_le_mul_of_nonneg_left hint_le' (by positivity)
    _ = c_v ^ 2 * (t₀ ^ 2 / h) / (japaneseBracket (2 * k₀)) ^ (2 * α) := by
          simp only [C]; ring
    _ ≤ c_v ^ 2 * (t₀ ^ 2 / h) / (japaneseBracket k₀) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (japaneseBracket_pow_pos k₀ 2) hjb_pow

/-- Case (a) of Lemma 3.2: diagonal forcing estimate ($k = k_0$). -/
theorem norm_phiForcing_self_le {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (hα : 2 ≤ α) (hγ : 1 ≤ γ) {h : ℝ} (hh : 0 < h)
    (k₀ : ℤ) {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : |t| ≤ t₀) :
    ‖phiForcing V h k₀ k₀ t‖ ≤
      c_v ^ 2 *
        (t₀ * (3 * (∑' m : ℤ, 1 / (japaneseBracket m) ^ 2) + 1) +
          9 * (2 + 3 * t₀ + t₀ ^ 2) * h * (∑' m : ℤ, 1 / (japaneseBracket m) ^ 2) +
          t₀ ^ 2 / h) / (japaneseBracket k₀) ^ 2 := by
  have hcv := hV.cv_nonneg
  let a₁Term : ℤ → ℂ := fun j ↦
    if j ^ 2 = k₀ ^ 2 then 0
    else ∫ τ in (0 : ℝ)..t,
      (spatialFourierCoeff V (k₀ - j) τ * spatialFourierCoeff V (j - k₀) τ) /
        ((k₀ : ℂ) ^ 2 - (j : ℂ) ^ 2)
  let a₂Term : ℤ → ℂ := fun j ↦
    if j ^ 2 = k₀ ^ 2 then 0
    else -∫ τ in (0 : ℝ)..t,
      star (freePhase h τ k₀) * spatialFourierCoeff V (k₀ - j) τ *
        (spatialFourierCoeff V (j - k₀) 0 * freePhase h τ j / ((k₀ : ℂ) ^ 2 - (j : ℂ) ^ 2))
  let a₃Term : ℤ → ℂ := fun j ↦
    if j ^ 2 = k₀ ^ 2 then 0
    else ∫ τ in (0 : ℝ)..t,
      star (freePhase h τ k₀) * spatialFourierCoeff V (k₀ - j) τ * firstApproxRem V h k₀ j τ
  let a₄Term : ℤ → ℂ := fun j ↦ if j = -k₀ then phiTerm V h k₀ k₀ t (-k₀) else 0
  have ha₁_bound : ∀ j : ℤ,
      ‖a₁Term j‖ ≤ |t| * c_v ^ 2 * (1 / (japaneseBracket (j - k₀)) ^ α) := fun j ↦ by
    dsimp only [a₁Term]
    split_ifs with hsq
    · rw [norm_zero]
      exact mul_nonneg (mul_nonneg (abs_nonneg t) (sq_nonneg c_v))
        (div_nonneg zero_le_one (japaneseBracket_pow_pos _ α).le)
    · have h1 : (1 : ℝ) ≤ |(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2| := by
        have hzi : k₀ ^ 2 - j ^ 2 ≠ 0 := fun hz ↦ hsq (sub_eq_zero.mp hz).symm
        exact_mod_cast Int.one_le_abs hzi
      let C : ℝ := c_v ^ 2 * (1 / (japaneseBracket (j - k₀)) ^ α)
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
        (C := C) fun τ _ ↦ by
          have hden : ‖(k₀ : ℂ) ^ 2 - (j : ℂ) ^ 2‖ = |(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2| := by
            have hcast : ((k₀ : ℂ) ^ 2 - (j : ℂ) ^ 2) =
                (((k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
            rw [hcast, Complex.norm_real, Real.norm_eq_abs]
          rw [norm_div (spatialFourierCoeff V (k₀ - j) τ * spatialFourierCoeff V (j - k₀) τ)
              ((k₀ : ℂ) ^ 2 - (j : ℂ) ^ 2),
            norm_mul (spatialFourierCoeff V (k₀ - j) τ) (spatialFourierCoeff V (j - k₀) τ),
            hden]
          have hv1 := norm_spatialFourierCoeff_le hV (k₀ - j) τ
          have hv2 := norm_spatialFourierCoeff_le hV (j - k₀) τ
          have hexp1 : Real.exp (-β * |((k₀ - j : ℤ) : ℝ)|) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [hV.beta_nonneg, abs_nonneg ((k₀ - j : ℤ) : ℝ)])
          have hexp2 : Real.exp (-β * |((j - k₀ : ℤ) : ℝ)|) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [hV.beta_nonneg, abs_nonneg ((j - k₀ : ℤ) : ℝ)])
          have hv1' : ‖spatialFourierCoeff V (k₀ - j) τ‖ ≤ c_v :=
            hv1.trans ((div_le_self (mul_nonneg hcv (Real.exp_pos _).le)
              (one_le_japaneseBracket_pow _ α)).trans
              (mul_le_of_le_one_right hcv (by simpa only [Int.cast_sub] using hexp1)))
          have hv2' : ‖spatialFourierCoeff V (j - k₀) τ‖ ≤ c_v / (japaneseBracket (j - k₀)) ^ α :=
            hv2.trans (div_le_div_of_nonneg_right
              (mul_le_of_le_one_right hcv (by simpa only [Int.cast_sub] using hexp2))
              (japaneseBracket_pow_pos _ α).le)
          calc
            ‖spatialFourierCoeff V (k₀ - j) τ‖ * ‖spatialFourierCoeff V (j - k₀) τ‖ /
                |(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2|
              ≤ (c_v * (c_v / (japaneseBracket (j - k₀)) ^ α)) / 1 :=
                div_le_div₀
                  (mul_nonneg hcv (div_nonneg hcv (japaneseBracket_pow_pos _ α).le))
                  (mul_le_mul hv1' hv2' (norm_nonneg _) hcv) zero_lt_one h1
            _ = C := by simp only [C]; ring
      exact (by simpa [sub_zero] using hle : _ ≤ C * |t|).trans_eq (by simp only [C]; ring)
  have ha₂_bound : ∀ j : ℤ,
      ‖a₂Term j‖ ≤ (2 + t₀) * h * c_v ^ 2 *
        (9 / ((japaneseBracket k₀) ^ 2 * (japaneseBracket (j - k₀)) ^ 2)) := fun j ↦ by
    dsimp only [a₂Term]
    split_ifs with hsq
    · rw [norm_zero]
      positivity
    · rw [norm_neg]
      have hb := norm_phi_b2_term_le hV hγ hh (k₀ := k₀) (k := k₀) hsq hsq t
      have hexp : Real.exp (-β * |(k₀ - j : ℝ)| - β * |(j - k₀ : ℝ)|) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          nlinarith [hV.beta_nonneg, abs_nonneg (k₀ - j : ℝ), abs_nonneg (j - k₀ : ℝ)])
      have hjb_eq : japaneseBracket (k₀ - j) = japaneseBracket (j - k₀) :=
        japaneseBracket_sub_comm k₀ j
      have hden := inv_sq_sub_sq_jb_sq_le hα hsq
      have hnum :
          (2 + |t|) * h * c_v ^ 2 * Real.exp (-β * |(k₀ - j : ℝ)| - β * |(j - k₀ : ℝ)|) ≤
          (2 + t₀) * h * c_v ^ 2 * 1 :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) hh.le) (sq_nonneg c_v))
          hexp (Real.exp_pos _).le (by positivity)
      calc
        ‖∫ τ in (0 : ℝ)..t, star (freePhase h τ k₀) * spatialFourierCoeff V (k₀ - j) τ *
            (spatialFourierCoeff V (j - k₀) 0 * freePhase h τ j / ((k₀ : ℂ) ^ 2 - (j : ℂ) ^ 2))‖
          ≤ (2 + |t|) * h * c_v ^ 2 * Real.exp (-β * |(k₀ - j : ℝ)| - β * |(j - k₀ : ℝ)|) /
              (|(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2| ^ 2 * (japaneseBracket (j - k₀)) ^ (2 * α)) := by
              refine hb.trans_eq ?_
              rw [hjb_eq, sq, two_mul, pow_add]
              ring
        _ ≤ (2 + t₀) * h * c_v ^ 2 * 1 *
              (1 / (|(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2| ^ 2 * (japaneseBracket (j - k₀)) ^ (2 * α))) := by
              rw [div_eq_mul_one_div]
              exact mul_le_mul_of_nonneg_right hnum
                (div_nonneg zero_le_one (mul_nonneg (sq_nonneg _) (japaneseBracket_pow_pos _ _).le))
        _ ≤ (2 + t₀) * h * c_v ^ 2 *
              (9 / ((japaneseBracket k₀) ^ 2 * (japaneseBracket (j - k₀)) ^ 2)) := by
              rw [mul_one]
              exact mul_le_mul_of_nonneg_left hden (by positivity)
  have ha₃_bound : ∀ j : ℤ,
      ‖a₃Term j‖ ≤ (2 * t₀ + t₀ ^ 2) * h * c_v ^ 2 *
        (9 / ((japaneseBracket k₀) ^ 2 * (japaneseBracket (j - k₀)) ^ 2)) := fun j ↦ by
    dsimp only [a₃Term]
    split_ifs with hsq
    · rw [norm_zero]
      positivity
    · have hb := norm_phi_rem_ibp_term_le hV hγ hh (k₀ := k₀) (k := k₀) hsq hsq t
      have hexp : Real.exp (-β * |(k₀ - j : ℝ)| - β * |(j - k₀ : ℝ)|) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          nlinarith [hV.beta_nonneg, abs_nonneg (k₀ - j : ℝ), abs_nonneg (j - k₀ : ℝ)])
      have hjb_eq : japaneseBracket (k₀ - j) = japaneseBracket (j - k₀) :=
        japaneseBracket_sub_comm k₀ j
      have htsq : t ^ 2 ≤ t₀ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg t) ht 2
      have hden := inv_sq_sub_sq_jb_sq_le hα hsq
      have hnum :
          (2 * |t| + t ^ 2) * h * c_v ^ 2 * Real.exp (-β * |(k₀ - j : ℝ)| - β * |(j - k₀ : ℝ)|) ≤
          (2 * t₀ + t₀ ^ 2) * h * c_v ^ 2 * 1 :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by nlinarith) hh.le) (sq_nonneg c_v))
          hexp (Real.exp_pos _).le (by positivity)
      calc
        ‖∫ τ in (0 : ℝ)..t, star (freePhase h τ k₀) * spatialFourierCoeff V (k₀ - j) τ *
            firstApproxRem V h k₀ j τ‖
          ≤ (2 * |t| + t ^ 2) * h * c_v ^ 2 *
              Real.exp (-β * |(k₀ - j : ℝ)| - β * |(j - k₀ : ℝ)|) /
              (|(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2| ^ 2 * (japaneseBracket (j - k₀)) ^ (2 * α)) := by
              refine hb.trans_eq ?_
              rw [hjb_eq,
                mul_assoc (|(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2| * |(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2|),
                ← pow_add, ← two_mul, ← sq]
        _ ≤ (2 * t₀ + t₀ ^ 2) * h * c_v ^ 2 * 1 *
              (1 / (|(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2| ^ 2 * (japaneseBracket (j - k₀)) ^ (2 * α))) := by
              rw [div_eq_mul_one_div]
              exact mul_le_mul_of_nonneg_right hnum
                (div_nonneg zero_le_one (mul_nonneg (sq_nonneg _) (japaneseBracket_pow_pos _ _).le))
        _ ≤ (2 * t₀ + t₀ ^ 2) * h * c_v ^ 2 *
              (9 / ((japaneseBracket k₀) ^ 2 * (japaneseBracket (j - k₀)) ^ 2)) := by
              rw [mul_one]
              exact mul_le_mul_of_nonneg_left hden (by positivity)
  have ha₁_sum : Summable a₁Term :=
    Summable.of_norm_bounded
      (((Equiv.subRight k₀).summable_iff.mpr (summable_inv_japaneseBracket_pow hα)).mul_left _)
      ha₁_bound
  have ha₂_sum : Summable a₂Term :=
    Summable.of_norm_bounded
      ((((Equiv.subRight k₀).summable_iff.mpr
        (summable_inv_japaneseBracket_pow (show 2 ≤ (2 : ℕ) by norm_num))).mul_left
          (9 / (japaneseBracket k₀) ^ 2)).mul_left ((2 + t₀) * h * c_v ^ 2) |>.congr fun j ↦ by
            simp only [Function.comp_apply, Equiv.subRight_apply]; ring)
      ha₂_bound
  have ha₃_sum : Summable a₃Term :=
    Summable.of_norm_bounded
      ((((Equiv.subRight k₀).summable_iff.mpr
        (summable_inv_japaneseBracket_pow (show 2 ≤ (2 : ℕ) by norm_num))).mul_left
          (9 / (japaneseBracket k₀) ^ 2)).mul_left
            ((2 * t₀ + t₀ ^ 2) * h * c_v ^ 2) |>.congr fun j ↦ by
            simp only [Function.comp_apply, Equiv.subRight_apply]; ring)
      ha₃_bound
  have ha₄_sum : Summable a₄Term :=
    (hasSum_single (-k₀) fun j hj ↦ ite_eq_right hj).summable
  have hsplit_j : ∀ j : ℤ,
      phiTerm V h k₀ k₀ t j = a₁Term j + a₂Term j + a₃Term j + a₄Term j := fun j ↦ by
    by_cases hj : j = k₀
    · subst hj
      by_cases hk₀ : j = 0
      · subst hk₀
        simp [a₁Term, a₂Term, a₃Term, a₄Term]
      · have hne : j ≠ -j := by omega
        simp [a₁Term, a₂Term, a₃Term, a₄Term, hne]
    · by_cases hneg : j = -k₀
      · subst hneg
        simp [a₁Term, a₂Term, a₃Term, a₄Term]
      · have hsq : j ^ 2 ≠ k₀ ^ 2 := fun h ↦
          (sq_eq_sq_iff_eq_or_eq_neg.mp h).elim hj hneg
        rw [phiTerm_of_ne V h hj]
        simp only [hsq, hneg, ↓reduceIte, a₁Term, a₂Term, a₃Term, a₄Term, add_zero]
        have hc1 : Continuous (fun τ : ℝ ↦
            (spatialFourierCoeff V (k₀ - j) τ * spatialFourierCoeff V (j - k₀) τ) /
              ((k₀ : ℂ) ^ 2 - (j : ℂ) ^ 2)) :=
          ((hV.contDiff_fourier _).continuous.mul (hV.contDiff_fourier _).continuous).div_const _
        have hc2 : Continuous (fun τ : ℝ ↦
            star (freePhase h τ k₀) * spatialFourierCoeff V (k₀ - j) τ *
              (spatialFourierCoeff V (j - k₀) 0 * freePhase h τ j /
                ((k₀ : ℂ) ^ 2 - (j : ℂ) ^ 2))) := by
          have hstar : Continuous (fun τ : ℝ ↦ star (freePhase h τ k₀)) := by
            simp_rw [star_freePhase]
            exact (continuous_freePhase h k₀).comp continuous_neg
          exact (hstar.mul (hV.contDiff_fourier _).continuous).mul
            ((continuous_const.mul (continuous_freePhase h j)).div_const _)
        have hc3 : Continuous (fun τ : ℝ ↦
            star (freePhase h τ k₀) * spatialFourierCoeff V (k₀ - j) τ *
              firstApproxRem V h k₀ j τ) := by
          have hstar : Continuous (fun τ : ℝ ↦ star (freePhase h τ k₀)) := by
            simp_rw [star_freePhase]
            exact (continuous_freePhase h k₀).comp continuous_neg
          have hrem : Continuous (firstApproxRem V h k₀ j) := by
            have heq : firstApproxRem V h k₀ j = fun τ ↦
                firstApproxMode V h k₀ j τ -
                  (spatialFourierCoeff V (j - k₀) τ * freePhase h τ k₀ -
                    spatialFourierCoeff V (j - k₀) 0 * freePhase h τ j) /
                    ((k₀ : ℂ) ^ 2 - (j : ℂ) ^ 2) := by
              ext τ
              rw [firstApproxMode_eq_ibp hV hγ hh hsq τ]
              ring
            rw [heq]
            exact (continuous_firstApproxMode hV h k₀ j).sub
              ((((hV.contDiff_fourier _).continuous.mul (continuous_freePhase h k₀)).sub
                (continuous_const.mul (continuous_freePhase h j))).div_const _)
          exact (hstar.mul (hV.contDiff_fourier _).continuous).mul hrem
        have hadd := intervalIntegral.integral_add
          ((hc1.sub hc2).intervalIntegrable 0 t (μ := volume))
          (hc3.intervalIntegrable 0 t (μ := volume))
        simp only [Pi.sub_apply] at hadd
        rw [← sub_eq_add_neg,
          ← intervalIntegral.integral_sub
            (hc1.intervalIntegrable 0 t) (hc2.intervalIntegrable 0 t),
          ← hadd]
        refine intervalIntegral.integral_congr fun τ _ ↦ ?_
        rw [firstApproxMode_eq_ibp hV hγ hh hsq τ]
        have hphase : star (freePhase h τ k₀) * freePhase h τ k₀ = 1 :=
          star_freePhase_mul_self h τ k₀
        calc
          star (freePhase h τ k₀) * spatialFourierCoeff V (k₀ - j) τ *
              ((spatialFourierCoeff V (j - k₀) τ * freePhase h τ k₀ -
                spatialFourierCoeff V (j - k₀) 0 * freePhase h τ j) /
                ((k₀ : ℂ) ^ 2 - (j : ℂ) ^ 2) + firstApproxRem V h k₀ j τ)
            = (star (freePhase h τ k₀) * freePhase h τ k₀) *
                ((spatialFourierCoeff V (k₀ - j) τ * spatialFourierCoeff V (j - k₀) τ) /
                  ((k₀ : ℂ) ^ 2 - (j : ℂ) ^ 2)) -
              star (freePhase h τ k₀) * spatialFourierCoeff V (k₀ - j) τ *
                (spatialFourierCoeff V (j - k₀) 0 * freePhase h τ j /
                  ((k₀ : ℂ) ^ 2 - (j : ℂ) ^ 2)) +
              star (freePhase h τ k₀) * spatialFourierCoeff V (k₀ - j) τ *
                firstApproxRem V h k₀ j τ := by ring
          _ = (spatialFourierCoeff V (k₀ - j) τ * spatialFourierCoeff V (j - k₀) τ) /
                ((k₀ : ℂ) ^ 2 - (j : ℂ) ^ 2) -
              star (freePhase h τ k₀) * spatialFourierCoeff V (k₀ - j) τ *
                (spatialFourierCoeff V (j - k₀) 0 * freePhase h τ j /
                  ((k₀ : ℂ) ^ 2 - (j : ℂ) ^ 2)) +
              star (freePhase h τ k₀) * spatialFourierCoeff V (k₀ - j) τ *
                firstApproxRem V h k₀ j τ := by rw [hphase, one_mul]
  have ha₁_tsum_le : ‖∑' j : ℤ, a₁Term j‖ ≤
      c_v ^ 2 * (t₀ * (3 * (∑' m : ℤ, 1 / (japaneseBracket m) ^ 2) + 1)) /
        (japaneseBracket k₀) ^ 2 := by
    have hshift : (∑' j : ℤ, a₁Term j) = ∑' m : ℤ, a₁Term (k₀ + m) :=
      ((Equiv.addLeft k₀).tsum_eq a₁Term).symm
    have hf_sum : Summable (fun m : ℤ ↦ a₁Term (k₀ + m)) :=
      (Equiv.addLeft k₀).summable_iff.mpr ha₁_sum
    have hpos_sum : Summable (fun n : ℕ ↦ a₁Term (k₀ + (n : ℤ))) :=
      hf_sum.comp_injective Nat.cast_injective
    have hneg_sum : Summable (fun n : ℕ ↦ a₁Term (k₀ + (-((n : ℤ) + 1)))) :=
      hf_sum.comp_injective fun a b h ↦ by omega
    have hpos_shift : Summable (fun n : ℕ ↦ a₁Term (k₀ + ((n : ℤ) + 1))) := by
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using (summable_nat_add_iff 1).mpr hpos_sum
    have h_split_nat : (∑' m : ℤ, a₁Term (k₀ + m)) =
        (∑' n : ℕ, a₁Term (k₀ + (n : ℤ))) + ∑' n : ℕ, a₁Term (k₀ + (-((n : ℤ) + 1))) :=
      tsum_of_nat_of_neg_add_one hpos_sum hneg_sum
    have h_sum_pair := hpos_shift.tsum_add hneg_sum
    have h0 : a₁Term (k₀ + (0 : ℕ)) = 0 := by simp [a₁Term]
    have h_cast : (∑' n : ℕ, a₁Term (k₀ + ((n + 1 : ℕ) : ℤ))) =
        ∑' n : ℕ, a₁Term (k₀ + ((n : ℤ) + 1)) := by
      congr 1 with n
    have h_goal_eq :
        (∑' n : ℕ, a₁Term (k₀ + ((n : ℤ) + 1))) +
          ∑' n : ℕ, a₁Term (k₀ + (-((n : ℤ) + 1))) =
        ∑' n : ℕ, (a₁Term (k₀ + ((n : ℤ) + 1)) + a₁Term (k₀ + (-((n : ℤ) + 1)))) :=
      h_sum_pair.symm
    rw [hshift, h_split_nat, hpos_sum.tsum_eq_zero_add, h0,
      zero_add, h_cast, h_goal_eq]
    let g₁ : ℕ → ℝ := fun n ↦
      if ((n + 1 : ℕ) : ℤ) = 2 * |k₀| then 0
      else t₀ * c_v ^ 2 *
        (3 / ((japaneseBracket k₀) ^ 2 * (japaneseBracket ((n + 1 : ℕ) : ℤ)) ^ 2))
    let g₂ : ℕ → ℝ := fun n ↦
      if ((n + 1 : ℕ) : ℤ) = 2 * |k₀| then t₀ * c_v ^ 2 / (japaneseBracket k₀) ^ 2 else 0
    have hg₁_sum : Summable g₁ := by
      have hbase : Summable (fun n : ℕ ↦
          t₀ * c_v ^ 2 *
            (3 / ((japaneseBracket k₀) ^ 2 * (japaneseBracket ((n + 1 : ℕ) : ℤ)) ^ 2))) :=
        (((summable_nat_add_iff 1).mpr
          ((summable_inv_japaneseBracket_pow (show 2 ≤ 2 by norm_num)).comp_injective
            Nat.cast_injective)).mul_left (3 / (japaneseBracket k₀) ^ 2)).mul_left
          (t₀ * c_v ^ 2) |>.congr fun n ↦ by simp only [Function.comp_apply]; push_cast; ring
      exact Summable.of_nonneg_of_le (fun n ↦ by dsimp only [g₁]; split_ifs <;> positivity)
        (fun n ↦ by dsimp only [g₁]; split_ifs <;> [positivity; exact le_rfl]) hbase
    have hg₂_sum : Summable g₂ := by
      by_cases hk₀ : k₀ = 0
      · have hz : g₂ = 0 := by
          ext n
          dsimp only [g₂]
          split_ifs with h
          · exfalso; simp [hk₀] at h; omega
          · rfl
        rw [hz]
        exact summable_zero
      · refine summable_of_ne_finset_zero (s := {2 * k₀.natAbs - 1}) fun n hn ↦ ?_
        simp only [Finset.mem_singleton] at hn
        have habs : (k₀.natAbs : ℤ) = |k₀| := by
          rcases le_total 0 k₀ with hk | hk
          · rw [abs_of_nonneg hk, Int.ofNat_natAbs_of_nonneg hk]
          · rw [abs_of_nonpos hk, Int.ofNat_natAbs_of_nonpos hk]
        have hne : ((n + 1 : ℕ) : ℤ) ≠ 2 * |k₀| := by
          have : 1 ≤ k₀.natAbs := Int.natAbs_pos.mpr hk₀
          omega
        dsimp only [g₂]
        split_ifs with h
        · exact absurd h hne
        · rfl
    have hpair_bound : ∀ n : ℕ,
        ‖a₁Term (k₀ + ((n + 1 : ℕ) : ℤ)) + a₁Term (k₀ + (-((n : ℤ) + 1)))‖ ≤ g₁ n + g₂ n := by
      intro n
      set l : ℕ := n + 1
      have hl_pos : 1 ≤ l := Nat.succ_le_succ (Nat.zero_le n)
      have hneg_eq : k₀ + (-((n : ℤ) + 1)) = k₀ - (l : ℤ) := by simp [l]; ring
      rw [hneg_eq]
      by_cases hl_res : (l : ℤ) = 2 * |k₀|
      · have hk₀ : k₀ ≠ 0 := by intro h0; simp [h0] at hl_res
        dsimp only [g₁, g₂]
        split_ifs with h1
        · rw [zero_add]
          have htrip : a₁Term (k₀ + (l : ℤ)) + a₁Term (k₀ - (l : ℤ)) = a₁Term (3 * k₀) := by
            rcases le_total 0 k₀ with hk | hk
            · have hl_eq : (l : ℤ) = 2 * k₀ := by simpa [abs_of_nonneg hk] using hl_res
              have h1' : k₀ + (l : ℤ) = 3 * k₀ := by linarith
              have h2' : k₀ - (l : ℤ) = -k₀ := by linarith
              rw [h1', h2']
              have hz : a₁Term (-k₀) = 0 := by simp [a₁Term]
              rw [hz, add_zero]
            · have hl_eq : (l : ℤ) = -2 * k₀ := by simpa [abs_of_nonpos hk] using hl_res
              have h1' : k₀ + (l : ℤ) = -k₀ := by linarith
              have h2' : k₀ - (l : ℤ) = 3 * k₀ := by linarith
              rw [h1', h2']
              have hz : a₁Term (-k₀) = 0 := by simp [a₁Term]
              rw [hz, zero_add]
          rw [htrip]
          have h3sq : (3 * k₀) ^ 2 ≠ k₀ ^ 2 := by
            intro hsq
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | heq <;> omega
          simp only [a₁Term, h3sq, ↓reduceIte]
          exact (norm_a1_triple_le hV hα hk₀ t).trans
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht (sq_nonneg c_v))
              (japaneseBracket_pow_pos k₀ 2).le)
        · exact absurd hl_res h1
      · dsimp only [g₁, g₂]
        split_ifs with h1
        · exact absurd h1 hl_res
        · rw [add_zero]
          have hsq1 : (k₀ + (l : ℤ)) ^ 2 ≠ k₀ ^ 2 := by
            intro hsq
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | heq <;>
              rcases le_total 0 k₀ with hk | hk <;>
              simp_all [abs_of_nonneg, abs_of_nonpos] <;>
              omega
          have hsq2 : (k₀ - (l : ℤ)) ^ 2 ≠ k₀ ^ 2 := by
            intro hsq
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | heq <;>
              rcases le_total 0 k₀ with hk | hk <;>
              simp_all [abs_of_nonneg, abs_of_nonpos] <;>
              omega
          simp only [a₁Term, hsq1, hsq2, ↓reduceIte]
          exact (norm_a1_pair_of_ne_two_abs hV hα k₀ hl_pos hl_res t).trans
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right ht (sq_nonneg c_v)) (by positivity))
    have hg₁_tsum : (∑' n : ℕ, g₁ n) ≤
        t₀ * c_v ^ 2 * (3 / (japaneseBracket k₀) ^ 2) *
          ∑' m : ℤ, 1 / (japaneseBracket m) ^ 2 := by
      have hle1 : (∑' n : ℕ, g₁ n) ≤ ∑' n : ℕ,
          t₀ * c_v ^ 2 * (3 / (japaneseBracket k₀) ^ 2) *
            (1 / (japaneseBracket ((n + 1 : ℕ) : ℤ)) ^ 2) := by
        refine hg₁_sum.tsum_le_tsum (fun n ↦ ?_)
          (((summable_nat_add_iff 1).mpr
            ((summable_inv_japaneseBracket_pow (show 2 ≤ 2 by norm_num)).comp_injective
              Nat.cast_injective)).mul_left _)
        dsimp only [g₁]
        split_ifs
        · positivity
        · ring_nf; exact le_rfl
      rw [tsum_mul_left] at hle1
      exact hle1.trans (mul_le_mul_of_nonneg_left tsum_nat_shift_inv_jb_sq_le (by positivity))
    have hg₂_tsum : (∑' n : ℕ, g₂ n) ≤ t₀ * c_v ^ 2 / (japaneseBracket k₀) ^ 2 := by
      by_cases hk₀ : k₀ = 0
      · have hz : g₂ = 0 := by
          ext n
          dsimp only [g₂]
          split_ifs with h
          · exfalso; simp [hk₀] at h; omega
          · rfl
        simp only [hz, Pi.zero_apply, tsum_zero]
        positivity
      · let n₀ : ℕ := 2 * k₀.natAbs - 1
        have habs : (k₀.natAbs : ℤ) = |k₀| := by
          rcases le_total 0 k₀ with hk | hk
          · rw [abs_of_nonneg hk, Int.ofNat_natAbs_of_nonneg hk]
          · rw [abs_of_nonpos hk, Int.ofNat_natAbs_of_nonpos hk]
        have hres₀ : ((n₀ + 1 : ℕ) : ℤ) = 2 * |k₀| := by
          dsimp only [n₀]
          have : 1 ≤ k₀.natAbs := Int.natAbs_pos.mpr hk₀
          omega
        have hsingle : (∑' n : ℕ, g₂ n) = g₂ n₀ := by
          refine tsum_eq_single n₀ fun n hn ↦ ?_
          have hne : ((n + 1 : ℕ) : ℤ) ≠ 2 * |k₀| := by
            dsimp only [n₀] at hn
            have : 1 ≤ k₀.natAbs := Int.natAbs_pos.mpr hk₀
            omega
          dsimp only [g₂]
          split_ifs with h
          · exact absurd h hne
          · rfl
        rw [hsingle]
        dsimp only [g₂]
        split_ifs
        exact le_rfl
    calc
      ‖∑' n : ℕ, (a₁Term (k₀ + ((n + 1 : ℕ) : ℤ)) + a₁Term (k₀ + (-((n : ℤ) + 1))))‖
        ≤ ∑' n : ℕ, (g₁ n + g₂ n) :=
          norm_tsum_le_of_nonneg_bound (hg₁_sum.add hg₂_sum) hpair_bound
      _ = (∑' n : ℕ, g₁ n) + ∑' n : ℕ, g₂ n := hg₁_sum.tsum_add hg₂_sum
      _ ≤ t₀ * c_v ^ 2 * (3 / (japaneseBracket k₀) ^ 2) *
            (∑' m : ℤ, 1 / (japaneseBracket m) ^ 2) +
          t₀ * c_v ^ 2 / (japaneseBracket k₀) ^ 2 := add_le_add hg₁_tsum hg₂_tsum
      _ = c_v ^ 2 * (t₀ * (3 * (∑' m : ℤ, 1 / (japaneseBracket m) ^ 2) + 1)) /
            (japaneseBracket k₀) ^ 2 := by ring
  have ha₂_tsum_le : ‖∑' j : ℤ, a₂Term j‖ ≤
      c_v ^ 2 * (9 * (2 + t₀) * h * ∑' m : ℤ, 1 / (japaneseBracket m) ^ 2) /
        (japaneseBracket k₀) ^ 2 := by
    have hsum_maj : Summable (fun j : ℤ ↦
        (2 + t₀) * h * c_v ^ 2 * (9 / (japaneseBracket k₀) ^ 2) *
          (1 / (japaneseBracket (j - k₀)) ^ 2)) :=
      (((Equiv.subRight k₀).summable_iff.mpr
        (summable_inv_japaneseBracket_pow (by norm_num))).mul_left _)
    have hts : (∑' j : ℤ, 1 / (japaneseBracket (j - k₀)) ^ 2) =
        ∑' m : ℤ, 1 / (japaneseBracket m) ^ 2 :=
      (Equiv.subRight k₀).tsum_eq (fun m ↦ 1 / (japaneseBracket m) ^ 2)
    calc
      ‖∑' j : ℤ, a₂Term j‖
        ≤ ∑' j : ℤ, (2 + t₀) * h * c_v ^ 2 * (9 / (japaneseBracket k₀) ^ 2) *
            (1 / (japaneseBracket (j - k₀)) ^ 2) :=
          norm_tsum_le_of_nonneg_bound hsum_maj fun j ↦
            (ha₂_bound j).trans_eq (by ring)
      _ = (2 + t₀) * h * c_v ^ 2 * (9 / (japaneseBracket k₀) ^ 2) *
            ∑' j : ℤ, 1 / (japaneseBracket (j - k₀)) ^ 2 := tsum_mul_left
      _ = c_v ^ 2 * (9 * (2 + t₀) * h * ∑' m : ℤ, 1 / (japaneseBracket m) ^ 2) /
            (japaneseBracket k₀) ^ 2 := by
          rw [hts]
          ring
  have ha₃_tsum_le : ‖∑' j : ℤ, a₃Term j‖ ≤
      c_v ^ 2 * (9 * (2 * t₀ + t₀ ^ 2) * h * ∑' m : ℤ, 1 / (japaneseBracket m) ^ 2) /
        (japaneseBracket k₀) ^ 2 := by
    have hsum_maj : Summable (fun j : ℤ ↦
        (2 * t₀ + t₀ ^ 2) * h * c_v ^ 2 * (9 / (japaneseBracket k₀) ^ 2) *
          (1 / (japaneseBracket (j - k₀)) ^ 2)) :=
      (((Equiv.subRight k₀).summable_iff.mpr
        (summable_inv_japaneseBracket_pow (by norm_num))).mul_left _)
    have hts : (∑' j : ℤ, 1 / (japaneseBracket (j - k₀)) ^ 2) =
        ∑' m : ℤ, 1 / (japaneseBracket m) ^ 2 :=
      (Equiv.subRight k₀).tsum_eq (fun m ↦ 1 / (japaneseBracket m) ^ 2)
    calc
      ‖∑' j : ℤ, a₃Term j‖
        ≤ ∑' j : ℤ, (2 * t₀ + t₀ ^ 2) * h * c_v ^ 2 * (9 / (japaneseBracket k₀) ^ 2) *
            (1 / (japaneseBracket (j - k₀)) ^ 2) :=
          norm_tsum_le_of_nonneg_bound hsum_maj fun j ↦
            (ha₃_bound j).trans_eq (by ring)
      _ = (2 * t₀ + t₀ ^ 2) * h * c_v ^ 2 * (9 / (japaneseBracket k₀) ^ 2) *
            ∑' j : ℤ, 1 / (japaneseBracket (j - k₀)) ^ 2 := tsum_mul_left
      _ = c_v ^ 2 * (9 * (2 * t₀ + t₀ ^ 2) * h * ∑' m : ℤ, 1 / (japaneseBracket m) ^ 2) /
            (japaneseBracket k₀) ^ 2 := by
          rw [hts]
          ring
  have ha₄_tsum_le : ‖∑' j : ℤ, a₄Term j‖ ≤
      c_v ^ 2 * (t₀ ^ 2 / h) / (japaneseBracket k₀) ^ 2 := by
    have heq : (∑' j : ℤ, a₄Term j) = phiTerm V h k₀ k₀ t (-k₀) := tsum_ite_eq (-k₀) _
    rw [heq]
    exact norm_phi_a4_term_le hV hα hh k₀ ht₀ ht
  rw [phiForcing_eq_tsum_phiTerm hV hα hh k₀ k₀ t]
  have hfun_eq : (fun j : ℤ ↦ phiTerm V h k₀ k₀ t j) =
      fun j : ℤ ↦ a₁Term j + a₂Term j + a₃Term j + a₄Term j := funext hsplit_j
  rw [hfun_eq, ((ha₁_sum.add ha₂_sum).add ha₃_sum).tsum_add ha₄_sum,
    (ha₁_sum.add ha₂_sum).tsum_add ha₃_sum, ha₁_sum.tsum_add ha₂_sum]
  have htri1 := norm_add_le
    ((∑' j : ℤ, a₁Term j) + (∑' j : ℤ, a₂Term j) + (∑' j : ℤ, a₃Term j)) (∑' j : ℤ, a₄Term j)
  have htri2 := norm_add_le ((∑' j : ℤ, a₁Term j) + (∑' j : ℤ, a₂Term j)) (∑' j : ℤ, a₃Term j)
  have htri3 := norm_add_le (∑' j : ℤ, a₁Term j) (∑' j : ℤ, a₂Term j)
  calc
    ‖(∑' j : ℤ, a₁Term j) + (∑' j : ℤ, a₂Term j) + (∑' j : ℤ, a₃Term j) +
        (∑' j : ℤ, a₄Term j)‖
      ≤ ‖∑' j : ℤ, a₁Term j‖ + ‖∑' j : ℤ, a₂Term j‖ + ‖∑' j : ℤ, a₃Term j‖ +
          ‖∑' j : ℤ, a₄Term j‖ := by linarith
    _ ≤ c_v ^ 2 * (t₀ * (3 * (∑' m : ℤ, 1 / (japaneseBracket m) ^ 2) + 1)) /
            (japaneseBracket k₀) ^ 2 +
          c_v ^ 2 * (9 * (2 + t₀) * h * ∑' m : ℤ, 1 / (japaneseBracket m) ^ 2) /
            (japaneseBracket k₀) ^ 2 +
          c_v ^ 2 * (9 * (2 * t₀ + t₀ ^ 2) * h * ∑' m : ℤ, 1 / (japaneseBracket m) ^ 2) /
            (japaneseBracket k₀) ^ 2 +
          c_v ^ 2 * (t₀ ^ 2 / h) / (japaneseBracket k₀) ^ 2 := by
        linarith
    _ = c_v ^ 2 *
          (t₀ * (3 * (∑' m : ℤ, 1 / (japaneseBracket m) ^ 2) + 1) +
            9 * (2 + 3 * t₀ + t₀ ^ 2) * h * (∑' m : ℤ, 1 / (japaneseBracket m) ^ 2) +
            t₀ ^ 2 / h) / (japaneseBracket k₀) ^ 2 := by ring

/-! ### 2. Case (b): Non-resonant forcing bound (`k ≠ ±k₀`) -/

/-- Case (b) of Lemma 3.2: non-resonant forcing estimate ($k \neq \pm k_0$). -/
theorem norm_phiForcing_of_sq_ne_le {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (hmean : HasZeroSpatialMean V)
    (hα : 2 ≤ α) (hγ : 1 ≤ γ) {h : ℝ} (hh : 0 < h)
    {k₀ k : ℤ} (hk : k ≠ k₀ ∧ k ≠ -k₀) {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : |t| ≤ t₀) :
    ‖phiForcing V h k₀ k t‖ ≤
      c_v ^ 2 * ((42 + 54 * t₀ + 12 * t₀ ^ 2) * h * convConst α + 16 * (3 * t₀ + 2 * t₀ ^ 2)) *
        Real.exp (-β * |(k - k₀ : ℝ)|) /
          ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) := by
  have hcv := hV.cv_nonneg
  have hsq_k : k ^ 2 ≠ k₀ ^ 2 := fun hsq ↦
    (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).elim hk.1 hk.2
  have hconv_pos : 0 ≤ convConst α := convConst_nonneg α
  have hjb_km : (japaneseBracket (k - k₀)) ^ (α - 1) ≤ (japaneseBracket (k - k₀)) ^ α :=
    pow_le_pow_right₀ (one_le_japaneseBracket _) (by omega)
  have hα_real : (1 : ℝ) < (α : ℝ) := by exact_mod_cast (lt_of_lt_of_le one_lt_two hα)
  let b₁Term : ℤ → ℂ := fun j ↦
    if j ^ 2 = k₀ ^ 2 then 0
    else ∫ τ in (0 : ℝ)..t,
      star (freePhase h τ k) * spatialFourierCoeff V (k - j) τ *
        (spatialFourierCoeff V (j - k₀) τ * freePhase h τ k₀ / ((k₀ : ℂ) ^ 2 - (j : ℂ) ^ 2))
  let b₂Term : ℤ → ℂ := fun j ↦
    if j ^ 2 = k₀ ^ 2 ∨ j ^ 2 = k ^ 2 then 0
    else -∫ τ in (0 : ℝ)..t,
      star (freePhase h τ k) * spatialFourierCoeff V (k - j) τ *
        (spatialFourierCoeff V (j - k₀) 0 * freePhase h τ j / ((k₀ : ℂ) ^ 2 - (j : ℂ) ^ 2))
  let b₂Prime : ℤ → ℂ := fun j ↦
    if j = -k then
      if k = 0 then 0
      else -∫ τ in (0 : ℝ)..t,
        star (freePhase h τ k) * spatialFourierCoeff V (k - (-k)) τ *
          (spatialFourierCoeff V (-k - k₀) 0 * freePhase h τ (-k) /
            ((k₀ : ℂ) ^ 2 - ((-k : ℤ) : ℂ) ^ 2))
    else 0
  let b₃Term : ℤ → ℂ := fun j ↦
    if j ^ 2 = k₀ ^ 2 ∨ j ^ 2 = k ^ 2 then 0
    else ∫ τ in (0 : ℝ)..t,
      star (freePhase h τ k) * spatialFourierCoeff V (k - j) τ * firstApproxRem V h k₀ j τ
  let b₃Prime : ℤ → ℂ := fun j ↦
    if j = -k then
      if k = 0 then 0
      else ∫ τ in (0 : ℝ)..t,
        star (freePhase h τ k) * spatialFourierCoeff V (k - (-k)) τ *
          firstApproxRem V h k₀ (-k) τ
    else 0
  let b₄Term : ℤ → ℂ := fun j ↦ if j = -k₀ then phiTerm V h k₀ k t (-k₀) else 0
  have hb₁_bound : ∀ j : ℤ,
      ‖b₁Term j‖ ≤ (2 + 2 * t₀) * h * c_v ^ 2 * (9 / (japaneseBracket k₀) ^ 2) *
        (Real.exp (-β * |(k - j : ℝ)| - β * |(j - k₀ : ℝ)|) /
          ((japaneseBracket (k - j)) ^ α * (japaneseBracket (j - k₀)) ^ α)) := fun j ↦ by
    dsimp only [b₁Term]
    split_ifs with hsq
    · rw [norm_zero]
      exact mul_nonneg (by positivity)
        (div_nonneg (Real.exp_pos _).le
          (mul_nonneg (japaneseBracket_pow_pos _ α).le (japaneseBracket_pow_pos _ α).le))
    · have hb := norm_phi_b1_term_le hV hγ hh hsq_k hsq t
      have hdiv1 : 1 / |(k₀ : ℝ) ^ 2 - (k : ℝ) ^ 2| ≤ 3 / japaneseBracket k₀ :=
        (inv_abs_sq_sub_sq_le_of_sq_ne (Ne.symm hsq_k)).trans
          (div_le_div_of_nonneg_left (by norm_num) (japaneseBracket_pos k₀)
            (by linarith [japaneseBracket_pos k]))
      have hdiv2 : 1 / |(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2| ≤ 3 / japaneseBracket k₀ :=
        (inv_abs_sq_sub_sq_le_of_sq_ne (Ne.symm hsq)).trans
          (div_le_div_of_nonneg_left (by norm_num) (japaneseBracket_pos k₀)
            (by linarith [japaneseBracket_pos j]))
      have hprod_div : 1 / (|(k₀ : ℝ) ^ 2 - (k : ℝ) ^ 2| * |(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2|) ≤
          9 / (japaneseBracket k₀) ^ 2 := by
        calc
          1 / (|(k₀ : ℝ) ^ 2 - (k : ℝ) ^ 2| * |(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2|)
            = (1 / |(k₀ : ℝ) ^ 2 - (k : ℝ) ^ 2|) * (1 / |(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2|) := by ring
          _ ≤ (3 / japaneseBracket k₀) * (3 / japaneseBracket k₀) :=
              mul_le_mul hdiv1 hdiv2 (div_nonneg zero_le_one (abs_nonneg _))
                (div_nonneg (by norm_num) (japaneseBracket_pos k₀).le)
          _ = 9 / (japaneseBracket k₀) ^ 2 := by ring
      have hterm0 : 0 ≤ Real.exp (-β * |(k - j : ℝ)| - β * |(j - k₀ : ℝ)|) /
          ((japaneseBracket (k - j)) ^ α * (japaneseBracket (j - k₀)) ^ α) :=
        div_nonneg (Real.exp_pos _).le
          (mul_nonneg (japaneseBracket_pow_pos _ α).le (japaneseBracket_pow_pos _ α).le)
      calc
        ‖∫ τ in (0 : ℝ)..t, star (freePhase h τ k) * spatialFourierCoeff V (k - j) τ *
            (spatialFourierCoeff V (j - k₀) τ * freePhase h τ k₀ / ((k₀ : ℂ) ^ 2 - (j : ℂ) ^ 2))‖
          ≤ (2 + 2 * |t|) * h * c_v ^ 2 *
              (Real.exp (-β * |(k - j : ℝ)| - β * |(j - k₀ : ℝ)|) /
                ((japaneseBracket (k - j)) ^ α * (japaneseBracket (j - k₀)) ^ α)) *
              (1 / (|(k₀ : ℝ) ^ 2 - (k : ℝ) ^ 2| * |(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2|)) := by
              refine hb.trans_eq ?_
              ring
        _ ≤ (2 + 2 * t₀) * h * c_v ^ 2 *
              (Real.exp (-β * |(k - j : ℝ)| - β * |(j - k₀ : ℝ)|) /
                ((japaneseBracket (k - j)) ^ α * (japaneseBracket (j - k₀)) ^ α)) *
              (9 / (japaneseBracket k₀) ^ 2) := by
              refine mul_le_mul ?_ hprod_div
                (div_nonneg zero_le_one
                  (mul_nonneg (abs_nonneg ((k₀ : ℝ) ^ 2 - (k : ℝ) ^ 2)) (abs_nonneg _)))
                (mul_nonneg (by positivity) hterm0)
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg c_v)) hterm0
        _ = (2 + 2 * t₀) * h * c_v ^ 2 * (9 / (japaneseBracket k₀) ^ 2) *
              (Real.exp (-β * |(k - j : ℝ)| - β * |(j - k₀ : ℝ)|) /
                ((japaneseBracket (k - j)) ^ α * (japaneseBracket (j - k₀)) ^ α)) := by ring
  have hb₂_bound : ∀ j : ℤ,
      ‖b₂Term j‖ ≤ (2 + t₀) * h * c_v ^ 2 * (12 / (japaneseBracket k₀) ^ 2) *
        (Real.exp (-β * |(k - j : ℝ)| - β * |(j - k₀ : ℝ)|) /
          ((japaneseBracket (k - j)) ^ α * (japaneseBracket (j - k₀)) ^ α)) := fun j ↦ by
    dsimp only [b₂Term]
    split_ifs with hsq
    · rw [norm_zero]
      exact mul_nonneg (by positivity)
        (div_nonneg (Real.exp_pos _).le
          (mul_nonneg (japaneseBracket_pow_pos _ α).le (japaneseBracket_pow_pos _ α).le))
    · push Not at hsq
      rw [norm_neg]
      have hb := norm_phi_b2_term_le hV hγ hh hsq.2 hsq.1 t
      have hdiv := inv_abs_sq_sub_sq_mul_le_of_sq_ne hsq.1 hsq.2
      have hterm0 : 0 ≤ Real.exp (-β * |(k - j : ℝ)| - β * |(j - k₀ : ℝ)|) /
          ((japaneseBracket (k - j)) ^ α * (japaneseBracket (j - k₀)) ^ α) :=
        div_nonneg (Real.exp_pos _).le
          (mul_nonneg (japaneseBracket_pow_pos _ α).le (japaneseBracket_pow_pos _ α).le)
      calc
        ‖∫ τ in (0 : ℝ)..t, star (freePhase h τ k) * spatialFourierCoeff V (k - j) τ *
            (spatialFourierCoeff V (j - k₀) 0 * freePhase h τ j / ((k₀ : ℂ) ^ 2 - (j : ℂ) ^ 2))‖
          ≤ (2 + |t|) * h * c_v ^ 2 *
              (Real.exp (-β * |(k - j : ℝ)| - β * |(j - k₀ : ℝ)|) /
                ((japaneseBracket (k - j)) ^ α * (japaneseBracket (j - k₀)) ^ α)) *
              (1 / (|(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2| * |(k : ℝ) ^ 2 - (j : ℝ) ^ 2|)) := by
              refine hb.trans_eq ?_
              ring
        _ ≤ (2 + t₀) * h * c_v ^ 2 *
              (Real.exp (-β * |(k - j : ℝ)| - β * |(j - k₀ : ℝ)|) /
                ((japaneseBracket (k - j)) ^ α * (japaneseBracket (j - k₀)) ^ α)) *
              (12 / (japaneseBracket k₀) ^ 2) := by
              refine mul_le_mul ?_ hdiv
                (div_nonneg zero_le_one
                  (mul_nonneg (abs_nonneg ((k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2)) (abs_nonneg _)))
                (mul_nonneg (by positivity) hterm0)
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg c_v)) hterm0
        _ = (2 + t₀) * h * c_v ^ 2 * (12 / (japaneseBracket k₀) ^ 2) *
              (Real.exp (-β * |(k - j : ℝ)| - β * |(j - k₀ : ℝ)|) /
                ((japaneseBracket (k - j)) ^ α * (japaneseBracket (j - k₀)) ^ α)) := by ring
  have hb₃_bound : ∀ j : ℤ,
      ‖b₃Term j‖ ≤ (2 * t₀ + t₀ ^ 2) * h * c_v ^ 2 * (12 / (japaneseBracket k₀) ^ 2) *
        (Real.exp (-β * |(k - j : ℝ)| - β * |(j - k₀ : ℝ)|) /
          ((japaneseBracket (k - j)) ^ α * (japaneseBracket (j - k₀)) ^ α)) := fun j ↦ by
    dsimp only [b₃Term]
    split_ifs with hsq
    · rw [norm_zero]
      exact mul_nonneg (by positivity)
        (div_nonneg (Real.exp_pos _).le
          (mul_nonneg (japaneseBracket_pow_pos _ α).le (japaneseBracket_pow_pos _ α).le))
    · push Not at hsq
      have htsq : t ^ 2 ≤ t₀ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg t) ht 2
      have hb := norm_phi_rem_ibp_term_le hV hγ hh hsq.2 hsq.1 t
      have hdiv := inv_abs_sq_sub_sq_mul_le_of_sq_ne hsq.1 hsq.2
      have hterm0 : 0 ≤ Real.exp (-β * |(k - j : ℝ)| - β * |(j - k₀ : ℝ)|) /
          ((japaneseBracket (k - j)) ^ α * (japaneseBracket (j - k₀)) ^ α) :=
        div_nonneg (Real.exp_pos _).le
          (mul_nonneg (japaneseBracket_pow_pos _ α).le (japaneseBracket_pow_pos _ α).le)
      calc
        ‖∫ τ in (0 : ℝ)..t, star (freePhase h τ k) * spatialFourierCoeff V (k - j) τ *
            firstApproxRem V h k₀ j τ‖
          ≤ (2 * |t| + t ^ 2) * h * c_v ^ 2 *
              (Real.exp (-β * |(k - j : ℝ)| - β * |(j - k₀ : ℝ)|) /
                ((japaneseBracket (k - j)) ^ α * (japaneseBracket (j - k₀)) ^ α)) *
              (1 / (|(k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2| * |(k : ℝ) ^ 2 - (j : ℝ) ^ 2|)) := by
              refine hb.trans_eq ?_
              ring
        _ ≤ (2 * t₀ + t₀ ^ 2) * h * c_v ^ 2 *
              (Real.exp (-β * |(k - j : ℝ)| - β * |(j - k₀ : ℝ)|) /
                ((japaneseBracket (k - j)) ^ α * (japaneseBracket (j - k₀)) ^ α)) *
              (12 / (japaneseBracket k₀) ^ 2) := by
              refine mul_le_mul ?_ hdiv
                (div_nonneg zero_le_one
                  (mul_nonneg (abs_nonneg ((k₀ : ℝ) ^ 2 - (j : ℝ) ^ 2)) (abs_nonneg _)))
                (mul_nonneg (by positivity) hterm0)
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (by nlinarith) hh.le) (sq_nonneg c_v)) hterm0
        _ = (2 * t₀ + t₀ ^ 2) * h * c_v ^ 2 * (12 / (japaneseBracket k₀) ^ 2) *
              (Real.exp (-β * |(k - j : ℝ)| - β * |(j - k₀ : ℝ)|) /
                ((japaneseBracket (k - j)) ^ α * (japaneseBracket (j - k₀)) ^ α)) := by ring
  have hconv_sum : Summable (fun j : ℤ ↦
      Real.exp (-β * |(k - j : ℝ)| - β * |(j - k₀ : ℝ)|) /
        ((japaneseBracket (k - j)) ^ α * (japaneseBracket (j - k₀)) ^ α)) := by
    simpa only [Int.cast_sub] using
      summable_exp_japaneseBracket_pow hα hV.beta_nonneg k k₀
  have hconv_le : (∑' j : ℤ,
      Real.exp (-β * |(k - j : ℝ)| - β * |(j - k₀ : ℝ)|) /
        ((japaneseBracket (k - j)) ^ α * (japaneseBracket (j - k₀)) ^ α)) ≤
      convConst α * Real.exp (-β * |(k - k₀ : ℝ)|) /
        (japaneseBracket (k - k₀)) ^ (α - 1) := by
    have h1 : (∑' j : ℤ,
        Real.exp (-β * |(k - j : ℝ)| - β * |(j - k₀ : ℝ)|) /
          ((japaneseBracket (k - j)) ^ α * (japaneseBracket (j - k₀)) ^ α)) ≤
        convConst α * Real.exp (-β * |(k - k₀ : ℝ)|) / (japaneseBracket (k - k₀)) ^ α := by
      simpa only [Int.cast_sub] using
        tsum_exp_japaneseBracket_pow_le hα hV.beta_nonneg k k₀
    exact h1.trans (div_le_div_of_nonneg_left (by positivity)
      (japaneseBracket_pow_pos _ (α - 1)) hjb_km)
  have hb₁_sum : Summable b₁Term := Summable.of_norm_bounded (hconv_sum.mul_left _) hb₁_bound
  have hb₂_sum : Summable b₂Term := Summable.of_norm_bounded (hconv_sum.mul_left _) hb₂_bound
  have hb₂p_sum : Summable b₂Prime := summable_of_ne_finset_zero (s := {-k}) fun j hj ↦ by
    by_cases h : j = -k
    · exact absurd h (by simpa using hj)
    · simp [b₂Prime, h]
  have hb₃_sum : Summable b₃Term := Summable.of_norm_bounded (hconv_sum.mul_left _) hb₃_bound
  have hb₃p_sum : Summable b₃Prime := summable_of_ne_finset_zero (s := {-k}) fun j hj ↦ by
    by_cases h : j = -k
    · exact absurd h (by simpa using hj)
    · simp [b₃Prime, h]
  have hb₄_sum : Summable b₄Term := summable_of_ne_finset_zero (s := {-k₀}) fun j hj ↦ by
    dsimp only [b₄Term]
    split_ifs with h
    · exact absurd h (by simpa using hj)
    · rfl
  have hsplit_j : ∀ j : ℤ,
      phiTerm V h k₀ k t j =
        b₁Term j + b₂Term j + b₂Prime j + b₃Term j + b₃Prime j + b₄Term j := fun j ↦ by
    by_cases hj : j = k₀
    · subst hj
      have hj_nk : j ≠ -k := fun heq ↦ hk.2 (by omega)
      by_cases hj0 : j = 0
      · subst hj0
        by_cases hk0 : k = 0 <;>
          simp [phiTerm_self, b₁Term, b₂Term, b₂Prime, b₃Term, b₃Prime, b₄Term, hk0]
      · have hjnj : j ≠ -j := by omega
        simp [phiTerm_self, b₁Term, b₂Term, b₂Prime, b₃Term, b₃Prime, b₄Term, hj_nk, hjnj]
    · by_cases hneg₀ : j = -k₀
      · subst hneg₀
        have hnk : -k₀ ≠ -k := fun heq ↦ hk.1 (by omega)
        simp [b₁Term, b₂Term, b₂Prime, b₃Term, b₃Prime, b₄Term, hnk]
      · have hsq₀ : j ^ 2 ≠ k₀ ^ 2 := fun h ↦
          (sq_eq_sq_iff_eq_or_eq_neg.mp h).elim hj hneg₀
        by_cases hjk : j = k
        · subst hjk
          have hzero : spatialFourierCoeff V 0 = fun _ ↦ 0 := by
            ext τ
            exact (hasZeroSpatialMean_iff V).mp hmean τ
          have hj_nk0 : j ≠ -k₀ := hk.2
          rw [phiTerm_of_ne V h hj]
          by_cases hj0 : j = 0
          · subst hj0
            have h0k0 : (0 : ℤ) ≠ k₀ ^ 2 := by simpa using hsq₀
            simp [h0k0, hzero, b₁Term, b₂Term, b₂Prime, b₃Term, b₃Prime, b₄Term, hj_nk0]
          · have hjnj : j ≠ -j := by omega
            simp [hzero, hjnj, hj_nk0, b₁Term, b₂Term, b₂Prime, b₃Term, b₃Prime, b₄Term]
        · by_cases hjnk : j = -k
          · subst hjnk
            have hk0 : k ≠ 0 := fun hz ↦ hjk (by simp [hz])
            have hsqk : k ^ 2 ≠ k₀ ^ 2 := by simpa using hsq₀
            rw [phiTerm_of_ne V h hj]
            simp only [hsqk, hk0, hneg₀, neg_sq, or_true, ↓reduceIte, b₁Term, b₂Term, b₂Prime,
              b₃Term, b₃Prime, b₄Term, add_zero]
            have hc1a : Continuous (fun τ : ℝ ↦
                star (freePhase h τ k) * spatialFourierCoeff V (k - (-k)) τ *
                  (spatialFourierCoeff V (-k - k₀) τ * freePhase h τ k₀ /
                    ((k₀ : ℂ) ^ 2 - ((-k : ℤ) : ℂ) ^ 2))) := by
              have hstar : Continuous (fun τ : ℝ ↦ star (freePhase h τ k)) := by
                simp_rw [star_freePhase]
                exact (continuous_freePhase h k).comp continuous_neg
              exact (hstar.mul (hV.contDiff_fourier _).continuous).mul
                (((hV.contDiff_fourier _).continuous.mul (continuous_freePhase h k₀)).div_const _)
            have hc1b : Continuous (fun τ : ℝ ↦
                star (freePhase h τ k) * spatialFourierCoeff V (k - (-k)) τ *
                  (spatialFourierCoeff V (-k - k₀) 0 * freePhase h τ (-k) /
                    ((k₀ : ℂ) ^ 2 - ((-k : ℤ) : ℂ) ^ 2))) := by
              have hstar : Continuous (fun τ : ℝ ↦ star (freePhase h τ k)) := by
                simp_rw [star_freePhase]
                exact (continuous_freePhase h k).comp continuous_neg
              exact (hstar.mul (hV.contDiff_fourier _).continuous).mul
                ((continuous_const.mul (continuous_freePhase h (-k))).div_const _)
            have hc3 : Continuous (fun τ : ℝ ↦
                star (freePhase h τ k) * spatialFourierCoeff V (k - (-k)) τ *
                  firstApproxRem V h k₀ (-k) τ) := by
              have hstar : Continuous (fun τ : ℝ ↦ star (freePhase h τ k)) := by
                simp_rw [star_freePhase]
                exact (continuous_freePhase h k).comp continuous_neg
              have hrem : Continuous (firstApproxRem V h k₀ (-k)) := by
                have heq : firstApproxRem V h k₀ (-k) = fun τ ↦
                    firstApproxMode V h k₀ (-k) τ -
                      (spatialFourierCoeff V (-k - k₀) τ * freePhase h τ k₀ -
                        spatialFourierCoeff V (-k - k₀) 0 * freePhase h τ (-k)) /
                        ((k₀ : ℂ) ^ 2 - ((-k : ℤ) : ℂ) ^ 2) := by
                  ext τ
                  rw [firstApproxMode_eq_ibp hV hγ hh hsq₀ τ]
                  ring
                rw [heq]
                exact (continuous_firstApproxMode hV h k₀ (-k)).sub
                  ((((hV.contDiff_fourier _).continuous.mul (continuous_freePhase h k₀)).sub
                    (continuous_const.mul (continuous_freePhase h (-k)))).div_const _)
              exact (hstar.mul (hV.contDiff_fourier _).continuous).mul hrem
            have hadd := intervalIntegral.integral_add
              ((hc1a.sub hc1b).intervalIntegrable 0 t (μ := volume))
              (hc3.intervalIntegrable 0 t (μ := volume))
            simp only [Pi.sub_apply] at hadd
            rw [← sub_eq_add_neg,
              ← intervalIntegral.integral_sub
                (hc1a.intervalIntegrable 0 t) (hc1b.intervalIntegrable 0 t),
              ← hadd]
            refine intervalIntegral.integral_congr fun τ _ ↦ ?_
            rw [firstApproxMode_eq_ibp hV hγ hh hsq₀ τ]
            ring
          · have hsqk : j ^ 2 ≠ k ^ 2 := fun h ↦
              (sq_eq_sq_iff_eq_or_eq_neg.mp h).elim hjk hjnk
            rw [phiTerm_of_ne V h hj]
            simp only [hsq₀, hneg₀, hjnk, hsqk, or_self, ↓reduceIte,
              b₁Term, b₂Term, b₂Prime, b₃Term, b₃Prime, b₄Term, add_zero]
            have hc1a : Continuous (fun τ : ℝ ↦
                star (freePhase h τ k) * spatialFourierCoeff V (k - j) τ *
                  (spatialFourierCoeff V (j - k₀) τ * freePhase h τ k₀ /
                    ((k₀ : ℂ) ^ 2 - (j : ℂ) ^ 2))) := by
              have hstar : Continuous (fun τ : ℝ ↦ star (freePhase h τ k)) := by
                simp_rw [star_freePhase]
                exact (continuous_freePhase h k).comp continuous_neg
              exact (hstar.mul (hV.contDiff_fourier _).continuous).mul
                (((hV.contDiff_fourier _).continuous.mul (continuous_freePhase h k₀)).div_const _)
            have hc1b : Continuous (fun τ : ℝ ↦
                star (freePhase h τ k) * spatialFourierCoeff V (k - j) τ *
                  (spatialFourierCoeff V (j - k₀) 0 * freePhase h τ j /
                    ((k₀ : ℂ) ^ 2 - (j : ℂ) ^ 2))) := by
              have hstar : Continuous (fun τ : ℝ ↦ star (freePhase h τ k)) := by
                simp_rw [star_freePhase]
                exact (continuous_freePhase h k).comp continuous_neg
              exact (hstar.mul (hV.contDiff_fourier _).continuous).mul
                ((continuous_const.mul (continuous_freePhase h j)).div_const _)
            have hc3 : Continuous (fun τ : ℝ ↦
                star (freePhase h τ k) * spatialFourierCoeff V (k - j) τ *
                  firstApproxRem V h k₀ j τ) := by
              have hstar : Continuous (fun τ : ℝ ↦ star (freePhase h τ k)) := by
                simp_rw [star_freePhase]
                exact (continuous_freePhase h k).comp continuous_neg
              have hrem : Continuous (firstApproxRem V h k₀ j) := by
                have heq : firstApproxRem V h k₀ j = fun τ ↦
                    firstApproxMode V h k₀ j τ -
                      (spatialFourierCoeff V (j - k₀) τ * freePhase h τ k₀ -
                        spatialFourierCoeff V (j - k₀) 0 * freePhase h τ j) /
                        ((k₀ : ℂ) ^ 2 - (j : ℂ) ^ 2) := by
                  ext τ
                  rw [firstApproxMode_eq_ibp hV hγ hh hsq₀ τ]
                  ring
                rw [heq]
                exact (continuous_firstApproxMode hV h k₀ j).sub
                  ((((hV.contDiff_fourier _).continuous.mul (continuous_freePhase h k₀)).sub
                    (continuous_const.mul (continuous_freePhase h j))).div_const _)
              exact (hstar.mul (hV.contDiff_fourier _).continuous).mul hrem
            have hadd := intervalIntegral.integral_add
              ((hc1a.sub hc1b).intervalIntegrable 0 t (μ := volume))
              (hc3.intervalIntegrable 0 t (μ := volume))
            simp only [Pi.sub_apply] at hadd
            rw [← sub_eq_add_neg,
              ← intervalIntegral.integral_sub
                (hc1a.intervalIntegrable 0 t) (hc1b.intervalIntegrable 0 t),
              ← hadd]
            refine intervalIntegral.integral_congr (E := ℂ) (μ := volume) fun τ _ ↦ ?_
            rw [firstApproxMode_eq_ibp hV hγ hh hsq₀ τ]
            ring
  have hb₁_tsum : ‖∑' j : ℤ, b₁Term j‖ ≤
      c_v ^ 2 * ((18 + 18 * t₀) * h * convConst α) * Real.exp (-β * |(k - k₀ : ℝ)|) /
        ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) := by
    calc
      ‖∑' j : ℤ, b₁Term j‖
        ≤ ∑' j : ℤ, (2 + 2 * t₀) * h * c_v ^ 2 * (9 / (japaneseBracket k₀) ^ 2) *
            (Real.exp (-β * |(k - j : ℝ)| - β * |(j - k₀ : ℝ)|) /
              ((japaneseBracket (k - j)) ^ α * (japaneseBracket (j - k₀)) ^ α)) :=
          norm_tsum_le_of_nonneg_bound (hconv_sum.mul_left _) hb₁_bound
      _ = (2 + 2 * t₀) * h * c_v ^ 2 * (9 / (japaneseBracket k₀) ^ 2) *
            ∑' j : ℤ, Real.exp (-β * |(k - j : ℝ)| - β * |(j - k₀ : ℝ)|) /
              ((japaneseBracket (k - j)) ^ α * (japaneseBracket (j - k₀)) ^ α) := tsum_mul_left
      _ ≤ (2 + 2 * t₀) * h * c_v ^ 2 * (9 / (japaneseBracket k₀) ^ 2) *
            (convConst α * Real.exp (-β * |(k - k₀ : ℝ)|) /
              (japaneseBracket (k - k₀)) ^ (α - 1)) :=
          mul_le_mul_of_nonneg_left hconv_le (by positivity)
      _ = c_v ^ 2 * ((18 + 18 * t₀) * h * convConst α) * Real.exp (-β * |(k - k₀ : ℝ)|) /
            ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) := by ring
  have hb₂_tsum : ‖∑' j : ℤ, b₂Term j‖ ≤
      c_v ^ 2 * ((24 + 12 * t₀) * h * convConst α) * Real.exp (-β * |(k - k₀ : ℝ)|) /
        ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) := by
    calc
      ‖∑' j : ℤ, b₂Term j‖
        ≤ ∑' j : ℤ, (2 + t₀) * h * c_v ^ 2 * (12 / (japaneseBracket k₀) ^ 2) *
            (Real.exp (-β * |(k - j : ℝ)| - β * |(j - k₀ : ℝ)|) /
              ((japaneseBracket (k - j)) ^ α * (japaneseBracket (j - k₀)) ^ α)) :=
          norm_tsum_le_of_nonneg_bound (hconv_sum.mul_left _) hb₂_bound
      _ = (2 + t₀) * h * c_v ^ 2 * (12 / (japaneseBracket k₀) ^ 2) *
            ∑' j : ℤ, Real.exp (-β * |(k - j : ℝ)| - β * |(j - k₀ : ℝ)|) /
              ((japaneseBracket (k - j)) ^ α * (japaneseBracket (j - k₀)) ^ α) := tsum_mul_left
      _ ≤ (2 + t₀) * h * c_v ^ 2 * (12 / (japaneseBracket k₀) ^ 2) *
            (convConst α * Real.exp (-β * |(k - k₀ : ℝ)|) /
              (japaneseBracket (k - k₀)) ^ (α - 1)) :=
          mul_le_mul_of_nonneg_left hconv_le (by positivity)
      _ = c_v ^ 2 * ((24 + 12 * t₀) * h * convConst α) * Real.exp (-β * |(k - k₀ : ℝ)|) /
            ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) := by ring
  have hb₃_tsum : ‖∑' j : ℤ, b₃Term j‖ ≤
      c_v ^ 2 * ((24 * t₀ + 12 * t₀ ^ 2) * h * convConst α) * Real.exp (-β * |(k - k₀ : ℝ)|) /
        ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) := by
    calc
      ‖∑' j : ℤ, b₃Term j‖
        ≤ ∑' j : ℤ, (2 * t₀ + t₀ ^ 2) * h * c_v ^ 2 * (12 / (japaneseBracket k₀) ^ 2) *
            (Real.exp (-β * |(k - j : ℝ)| - β * |(j - k₀ : ℝ)|) /
              ((japaneseBracket (k - j)) ^ α * (japaneseBracket (j - k₀)) ^ α)) :=
          norm_tsum_le_of_nonneg_bound (hconv_sum.mul_left _) hb₃_bound
      _ = (2 * t₀ + t₀ ^ 2) * h * c_v ^ 2 * (12 / (japaneseBracket k₀) ^ 2) *
            ∑' j : ℤ, Real.exp (-β * |(k - j : ℝ)| - β * |(j - k₀ : ℝ)|) /
              ((japaneseBracket (k - j)) ^ α * (japaneseBracket (j - k₀)) ^ α) := tsum_mul_left
      _ ≤ (2 * t₀ + t₀ ^ 2) * h * c_v ^ 2 * (12 / (japaneseBracket k₀) ^ 2) *
            (convConst α * Real.exp (-β * |(k - k₀ : ℝ)|) /
              (japaneseBracket (k - k₀)) ^ (α - 1)) :=
          mul_le_mul_of_nonneg_left hconv_le (by positivity)
      _ = c_v ^ 2 * ((24 * t₀ + 12 * t₀ ^ 2) * h * convConst α) *
            Real.exp (-β * |(k - k₀ : ℝ)|) /
            ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) := by ring
  have hb₂p_tsum : ‖∑' j : ℤ, b₂Prime j‖ ≤
      c_v ^ 2 * (16 * t₀) * Real.exp (-β * |(k - k₀ : ℝ)|) /
        ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) := by
    rw [tsum_ite_eq (-k)]
    exact (norm_phi_b2_prime_le hV hα hh hsq_k ht₀ ht).trans_eq (by ring)
  have hb₃p_tsum : ‖∑' j : ℤ, b₃Prime j‖ ≤
      c_v ^ 2 * (8 * t₀ ^ 2) * Real.exp (-β * |(k - k₀ : ℝ)|) /
        ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) := by
    rw [tsum_ite_eq (-k)]
    exact (norm_phi_b3_prime_le hV hα hγ hh hsq_k ht).trans_eq (by ring)
  have hb₄_tsum : ‖∑' j : ℤ, b₄Term j‖ ≤
      c_v ^ 2 * (32 * t₀ + 16 * t₀ ^ 2) * Real.exp (-β * |(k - k₀ : ℝ)|) /
        ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) := by
    rw [tsum_ite_eq (-k₀)]
    by_cases hk₀ : k₀ = 0
    · subst hk₀
      simp only [neg_zero, phiTerm_self, norm_zero]
      exact div_nonneg (by positivity)
        (mul_nonneg (japaneseBracket_pow_pos 0 2).le (japaneseBracket_pow_pos _ (α - 1)).le)
    · refine (norm_phi_b4_term_le hV hα hγ hh hsq_k hk₀ t).trans ?_
      have htsq : t ^ 2 ≤ t₀ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg t) ht 2
      have hfac : 16 * (2 * |t| + t ^ 2) ≤ 32 * t₀ + 16 * t₀ ^ 2 := by linarith
      calc
        16 * (2 * |t| + t ^ 2) * c_v ^ 2 * Real.exp (-β * |(k - k₀ : ℝ)|) /
            ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1))
          ≤ (32 * t₀ + 16 * t₀ ^ 2) * c_v ^ 2 * Real.exp (-β * |(k - k₀ : ℝ)|) /
              ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac (sq_nonneg c_v))
                (Real.exp_pos _).le)
              (mul_nonneg (japaneseBracket_pow_pos k₀ 2).le
                (japaneseBracket_pow_pos _ (α - 1)).le)
        _ = c_v ^ 2 * (32 * t₀ + 16 * t₀ ^ 2) * Real.exp (-β * |(k - k₀ : ℝ)|) /
              ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) := by ring
  rw [phiForcing_eq_tsum_phiTerm hV hα hh k₀ k t, funext hsplit_j,
    ((((hb₁_sum.add hb₂_sum).add hb₂p_sum).add hb₃_sum).add hb₃p_sum).tsum_add hb₄_sum,
    (((hb₁_sum.add hb₂_sum).add hb₂p_sum).add hb₃_sum).tsum_add hb₃p_sum,
    ((hb₁_sum.add hb₂_sum).add hb₂p_sum).tsum_add hb₃_sum,
    (hb₁_sum.add hb₂_sum).tsum_add hb₂p_sum,
    hb₁_sum.tsum_add hb₂_sum]
  have htri1 := norm_add_le
    ((∑' j : ℤ, b₁Term j) + (∑' j : ℤ, b₂Term j) + (∑' j : ℤ, b₂Prime j) +
      (∑' j : ℤ, b₃Term j) + (∑' j : ℤ, b₃Prime j)) (∑' j : ℤ, b₄Term j)
  have htri2 := norm_add_le
    ((∑' j : ℤ, b₁Term j) + (∑' j : ℤ, b₂Term j) + (∑' j : ℤ, b₂Prime j) +
      (∑' j : ℤ, b₃Term j)) (∑' j : ℤ, b₃Prime j)
  have htri3 := norm_add_le
    ((∑' j : ℤ, b₁Term j) + (∑' j : ℤ, b₂Term j) + (∑' j : ℤ, b₂Prime j)) (∑' j : ℤ, b₃Term j)
  have htri4 := norm_add_le ((∑' j : ℤ, b₁Term j) + (∑' j : ℤ, b₂Term j)) (∑' j : ℤ, b₂Prime j)
  have htri5 := norm_add_le (∑' j : ℤ, b₁Term j) (∑' j : ℤ, b₂Term j)
  have htsq_nn : 0 ≤ c_v ^ 2 * (8 * t₀ ^ 2) * Real.exp (-β * |(k - k₀ : ℝ)|) /
      ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) :=
    div_nonneg (by positivity)
      (mul_nonneg (japaneseBracket_pow_pos k₀ 2).le (japaneseBracket_pow_pos _ (α - 1)).le)
  calc
    ‖(∑' j : ℤ, b₁Term j) + (∑' j : ℤ, b₂Term j) + (∑' j : ℤ, b₂Prime j) +
        (∑' j : ℤ, b₃Term j) + (∑' j : ℤ, b₃Prime j) + (∑' j : ℤ, b₄Term j)‖
      ≤ ‖∑' j : ℤ, b₁Term j‖ + ‖∑' j : ℤ, b₂Term j‖ + ‖∑' j : ℤ, b₂Prime j‖ +
          ‖∑' j : ℤ, b₃Term j‖ + ‖∑' j : ℤ, b₃Prime j‖ + ‖∑' j : ℤ, b₄Term j‖ := by
        linarith
    _ ≤ c_v ^ 2 * ((18 + 18 * t₀) * h * convConst α) * Real.exp (-β * |(k - k₀ : ℝ)|) /
            ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) +
          c_v ^ 2 * ((24 + 12 * t₀) * h * convConst α) * Real.exp (-β * |(k - k₀ : ℝ)|) /
            ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) +
          c_v ^ 2 * (16 * t₀) * Real.exp (-β * |(k - k₀ : ℝ)|) /
            ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) +
          c_v ^ 2 * ((24 * t₀ + 12 * t₀ ^ 2) * h * convConst α) * Real.exp (-β * |(k - k₀ : ℝ)|) /
            ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) +
          c_v ^ 2 * (8 * t₀ ^ 2) * Real.exp (-β * |(k - k₀ : ℝ)|) /
            ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) +
          c_v ^ 2 * (32 * t₀ + 16 * t₀ ^ 2) * Real.exp (-β * |(k - k₀ : ℝ)|) /
            ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) := by
        linarith
    _ ≤ c_v ^ 2 *
          ((42 + 54 * t₀ + 12 * t₀ ^ 2) * h * convConst α + 16 * (3 * t₀ + 2 * t₀ ^ 2)) *
          Real.exp (-β * |(k - k₀ : ℝ)|) /
          ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) := by
        have hstep :
            c_v ^ 2 * ((18 + 18 * t₀) * h * convConst α) * Real.exp (-β * |(k - k₀ : ℝ)|) /
                ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) +
              c_v ^ 2 * ((24 + 12 * t₀) * h * convConst α) * Real.exp (-β * |(k - k₀ : ℝ)|) /
                ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) +
              c_v ^ 2 * (16 * t₀) * Real.exp (-β * |(k - k₀ : ℝ)|) /
                ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) +
              c_v ^ 2 * ((24 * t₀ + 12 * t₀ ^ 2) * h * convConst α) *
                Real.exp (-β * |(k - k₀ : ℝ)|) /
                ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) +
              c_v ^ 2 * (8 * t₀ ^ 2) * Real.exp (-β * |(k - k₀ : ℝ)|) /
                ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) +
              c_v ^ 2 * (32 * t₀ + 16 * t₀ ^ 2) * Real.exp (-β * |(k - k₀ : ℝ)|) /
                ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) =
            c_v ^ 2 *
              ((42 + 54 * t₀ + 12 * t₀ ^ 2) * h * convConst α + 48 * t₀ + 24 * t₀ ^ 2) *
              Real.exp (-β * |(k - k₀ : ℝ)|) /
              ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) := by ring
        rw [hstep]
        have hsum_eq :
            c_v ^ 2 *
              ((42 + 54 * t₀ + 12 * t₀ ^ 2) * h * convConst α + 16 * (3 * t₀ + 2 * t₀ ^ 2)) *
              Real.exp (-β * |(k - k₀ : ℝ)|) /
              ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) =
            c_v ^ 2 *
              ((42 + 54 * t₀ + 12 * t₀ ^ 2) * h * convConst α + 48 * t₀ + 24 * t₀ ^ 2) *
              Real.exp (-β * |(k - k₀ : ℝ)|) /
              ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) +
            c_v ^ 2 * (8 * t₀ ^ 2) * Real.exp (-β * |(k - k₀ : ℝ)|) /
              ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) := by ring
        linarith

/-! ### 3. Unified Lemma 3.2 -/

/-- Explicit constant $c_\Phi = c_\Phi(h, c_v, \alpha, t_0)$ in Lemma 3.2. -/
noncomputable def phiBoundConst (h c_v : ℝ) (α : ℕ) (t₀ : ℝ) : ℝ :=
  c_v ^ 2 *
    (t₀ * (3 * (∑' m : ℤ, 1 / (japaneseBracket m) ^ 2) + 1) +
      9 * (2 + 3 * t₀ + t₀ ^ 2) * h * (∑' m : ℤ, 1 / (japaneseBracket m) ^ 2) +
      t₀ ^ 2 / h +
      ((42 + 54 * t₀ + 12 * t₀ ^ 2) * h + 6 * t₀ + 2 * t₀ ^ 2) * convConst α +
      16 * (3 * t₀ + 2 * t₀ ^ 2))

lemma phiBoundConst_nonneg {h c_v t₀ : ℝ} (hh : 0 ≤ h) (ht₀ : 0 ≤ t₀) (α : ℕ) :
    0 ≤ phiBoundConst h c_v α t₀ := by
  unfold phiBoundConst
  have htsum : 0 ≤ ∑' m : ℤ, 1 / (japaneseBracket m) ^ 2 := tsum_nonneg fun _ ↦ by positivity
  have hconv : 0 ≤ convConst α := convConst_nonneg α
  have hdiv : 0 ≤ t₀ ^ 2 / h := div_nonneg (sq_nonneg t₀) hh
  positivity

/-- Lemma 3.2 (`\label{lem:Phi}`, Section 5.3): uniform decay bound
$\|\Phi_k(t)\| \le c_\Phi e^{-\beta |k - k_0|} /
(\langle k_0 \rangle^2 \langle k - k_0 \rangle^{\alpha - 1})$
for all $k_0, k \in \mathbb{Z}$ and $|t| \le t_0$. -/
theorem norm_phiForcing_le {V : AddCircle (2 * Real.pi) → ℝ → ℝ} {α γ : ℕ} {β c_v : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (hmean : HasZeroSpatialMean V)
    (hα : 2 ≤ α) (hγ : 1 ≤ γ) {h : ℝ} (hh : 0 < h)
    (k₀ k : ℤ) {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : |t| ≤ t₀) :
    ‖phiForcing V h k₀ k t‖ ≤
      phiBoundConst h c_v α t₀ * Real.exp (-β * |(k - k₀ : ℝ)|) /
        ((japaneseBracket k₀) ^ 2 * (japaneseBracket (k - k₀)) ^ (α - 1)) := by
  have hcv := hV.cv_nonneg
  have htsum : 0 ≤ ∑' m : ℤ, 1 / (japaneseBracket m) ^ 2 := tsum_nonneg fun _ ↦ by positivity
  have hconv : 0 ≤ convConst α := convConst_nonneg α
  have hdiv : 0 ≤ t₀ ^ 2 / h := div_nonneg (sq_nonneg t₀) hh.le
  by_cases hkk₀ : k = k₀
  · subst hkk₀
    have hself := norm_phiForcing_self_le hV hα hγ hh k ht₀ ht
    simp only [sub_self, abs_zero, mul_zero, Real.exp_zero, mul_one,
      japaneseBracket_zero, one_pow]
    refine hself.trans ?_
    refine div_le_div_of_nonneg_right ?_ (japaneseBracket_pow_pos k 2).le
    unfold phiBoundConst
    have hrem :
        0 ≤ c_v ^ 2 *
          (((42 + 54 * t₀ + 12 * t₀ ^ 2) * h + 6 * t₀ + 2 * t₀ ^ 2) * convConst α +
            16 * (3 * t₀ + 2 * t₀ ^ 2)) := by positivity
    linarith
  · by_cases hknk₀ : k = -k₀
    · subst hknk₀
      have hk₀ : k₀ ≠ 0 := fun hz ↦ hkk₀ (by simp [hz])
      have hneg := norm_phiForcing_neg_self_le hV hmean hα hγ hh hk₀ ht₀ ht
      simp only [Int.cast_sub] at hneg ⊢
      refine hneg.trans ?_
      refine div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
        (mul_nonneg (japaneseBracket_pow_pos k₀ 2).le (japaneseBracket_pow_pos _ (α - 1)).le)
      unfold phiBoundConst
      have hrem : 0 ≤ c_v ^ 2 *
          (t₀ * (3 * (∑' m : ℤ, 1 / (japaneseBracket m) ^ 2) + 1) +
            9 * (2 + 3 * t₀ + t₀ ^ 2) * h * (∑' m : ℤ, 1 / (japaneseBracket m) ^ 2) +
            t₀ ^ 2 / h + (42 + 54 * t₀ + 12 * t₀ ^ 2) * h * convConst α +
            16 * (3 * t₀ + 2 * t₀ ^ 2)) := by positivity
      linarith
    · have hnr := norm_phiForcing_of_sq_ne_le hV hmean hα hγ hh ⟨hkk₀, hknk₀⟩ ht₀ ht
      refine hnr.trans ?_
      refine div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
        (mul_nonneg (japaneseBracket_pow_pos k₀ 2).le (japaneseBracket_pow_pos _ (α - 1)).le)
      unfold phiBoundConst
      have hrem : 0 ≤ c_v ^ 2 *
          (t₀ * (3 * (∑' m : ℤ, 1 / (japaneseBracket m) ^ 2) + 1) +
            9 * (2 + 3 * t₀ + t₀ ^ 2) * h * (∑' m : ℤ, 1 / (japaneseBracket m) ^ 2) +
            t₀ ^ 2 / h + (6 * t₀ + 2 * t₀ ^ 2) * convConst α) := by positivity
      linarith

end Papers.arxiv_2404_06999
