module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ming-Sheng Liu, Hao XU, "On the elliptic
   harmonic mappings and sense-preserving harmonic mappings", arXiv:2404.07666,
   https://arxiv.org/abs/2404.07666, DOI: https://doi.org/10.1007/s00605-024-02019-0. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicMapping.Basic
public import Papers.arxiv_2404_07666.Classes

import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Papers.arxiv_2404_07666.KeyLemmas
import Papers.arxiv_2404_07666.ParsevalBounds

/-!
# Coefficient Estimates and Conjecture 1 for Elliptic and Quasiregular Harmonic Mappings

This module proves Theorem 3 (`HLP-th2`), Corollaries 3–5 (`HLP-cr5`, `HLP-cr3`, `HLP-cr4`),
sharpness via `ellipticCoeffExtremal` (`f_n`), and formalizes Conjecture 1 (`HLP-con2`) together
with verification on the extremal mapping `quasiregularCoeffExtremal` (`F_n`) from Section 2 of
Liu and Xu (`main.tex`, lines 535–611 and 810–844).

## Main declarations

* `Papers.arxiv_2404_07666.elliptic_coeff_estimates_jacobian_one` (**Theorem 3**, `HLP-th2`):
  sharp zeroth-, first-, and higher-order coefficient bounds `a_0 + conj b_0 = 0`,
  `1 / √(K+K') ≤ |a_1| + |b_1| ≤ √(K+K')`, and `|a_n| + |b_n| ≤ ellipticCoeffBound K K' Λ n`
  (`n ≥ 2`) under `f 0 = 0`, `J_f(0) = 1`, `λ_f ≤ Λ`.
* `Papers.arxiv_2404_07666.elliptic_coeff_estimates_minStretch_one` (**Corollary 3**, `HLP-cr5`):
  sharp bounds `a_0 + conj b_0 = 0`, `1 ≤ |a_1| + |b_1| ≤ (K + √(K^2 + 4K')) / 2`, and
  `|a_n| + |b_n| ≤ ellipticStretchCoeffBound K K' Λ n` (`n ≥ 2`) under `f 0 = 0`,
  `λ_f(0) = 1`, `λ_f ≤ Λ`.
* `Papers.arxiv_2404_07666.quasiregular_coeff_estimates_jacobian_one` (**Corollary 4**,
  `HLP-cr3`): `K' = 0` specialization of Theorem 3.
* `Papers.arxiv_2404_07666.quasiregular_coeff_estimates_minStretch_one` (**Corollary 5**,
  `HLP-cr4`): `K' = 0` specialization of Corollary 3.
* `Papers.arxiv_2404_07666.elliptic_coeff_estimates_sharp`: equality in both bounds at
  `K = 1, K' = 0` for every `n ≥ 2` and `1 ≤ Λ` attained by `ellipticCoeffExtremal Λ n` (`f_n`).
* `Papers.arxiv_2404_07666.QuasiregularCoeffConjecture`: **Conjecture 1** (`HLP-con2`) stated as
  a `Prop`, plus `Papers.arxiv_2404_07666.quasiregularCoeffConjecture_extremal_equality`
  verifying all hypotheses and equality on `quasiregularCoeffExtremal K Λ n` (`F_n`).

## Source correspondence

Corresponds to `main.tex`, Sections 2 and 4.4:

* Theorem 3 (`\label{HLP-th2}`, lines 535–554, 810–844):
  `elliptic_coeff_estimates_jacobian_one`, `elliptic_coeff_estimates_sharp`.
* Corollary 3 (`\label{HLP-cr5}`, lines 559–569): `elliptic_coeff_estimates_minStretch_one`.
* Corollary 4 (`\label{HLP-cr3}`, lines 574–580): `quasiregular_coeff_estimates_jacobian_one`.
* Corollary 5 (`\label{HLP-cr4}`, lines 585–591): `quasiregular_coeff_estimates_minStretch_one`.
* Conjecture 1 (`\label{HLP-con2}`, lines 601–611): `QuasiregularCoeffConjecture`,
  `quasiregularCoeffConjecture_extremal_equality`.

## Formalization Notes

None. In `main.tex` line 811 (`Proof of Theorem 3`), the text prints the strict inequality
`λ_f(z) < Λ`, whereas Theorem 3 assumes `λ_f(z) ≤ Λ`; Lemma E applies directly under the
non-strict bound `λ_f(z) ≤ Λ`.
-/

public section

namespace Papers.arxiv_2404_07666

open Complex Filter InnerProductSpace Metric Real Set
open scoped ComplexConjugate Topology

section Helpers

private lemma norm_taylorCoeff_add_le_of_bound {h g : ℂ → ℂ} {Λ₁ c : ℝ} {n : ℕ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hg : DifferentiableOn ℂ g (ball 0 1))
    (hΛ₁ : 0 < Λ₁)
    (hmax : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv h z‖ + ‖deriv g z‖ ≤ Λ₁)
    (hc_nn : 0 ≤ c) (hc_le : c ≤ |‖deriv h 0‖ - ‖deriv g 0‖|) (hn : 2 ≤ n) :
    ‖iteratedDeriv n h 0 / (n.factorial : ℂ)‖ +
      ‖iteratedDeriv n g 0 / (n.factorial : ℂ)‖ ≤
      (Λ₁ ^ 2 - c ^ 2) / ((n : ℝ) * Λ₁) := by
  set a : ℕ → ℂ := fun k ↦ iteratedDeriv k h 0 / (k.factorial : ℂ)
  set b : ℕ → ℂ := fun k ↦ iteratedDeriv k g 0 / (k.factorial : ℂ)
  have ha1 : a 1 = deriv h 0 := by simp [a]
  have hb1 : b 1 = deriv g 0 := by simp [b]
  have h_for_unit : ∀ μ : ℂ, ‖μ‖ = 1 →
      ‖(n : ℂ) * (a n + μ * b n)‖ ≤ Λ₁ - c ^ 2 / Λ₁ := by
    intro μ hμ
    let H' : ℂ → ℂ := fun z ↦ deriv h z + μ * deriv g z
    have hH'_diff : DifferentiableOn ℂ H' (ball 0 1) :=
      (hh.deriv isOpen_ball).add ((hg.deriv isOpen_ball).const_mul μ)
    have hH'_le : ∀ z ∈ ball (0 : ℂ) 1, ‖H' z‖ ≤ Λ₁ := fun z hz ↦ by
      calc ‖deriv h z + μ * deriv g z‖ ≤ ‖deriv h z‖ + ‖μ * deriv g z‖ := norm_add_le _ _
        _ = ‖deriv h z‖ + ‖deriv g z‖ := by rw [norm_mul, hμ, one_mul]
        _ ≤ Λ₁ := hmax z hz
    have hcoeff := norm_taylorCoeff_le_sub_sq_div_of_norm_le hH'_diff hΛ₁ hH'_le
      (by omega : 1 ≤ n - 1)
    have h_iter : iteratedDeriv (n - 1) H' 0 / ((n - 1).factorial : ℂ) =
        (n : ℂ) * (a n + μ * b n) := by
      have hh_sm : ContDiffAt ℂ (n - 1) (deriv h) 0 :=
        (((hh.deriv isOpen_ball).analyticOnNhd isOpen_ball) 0 (mem_ball_self one_pos)).contDiffAt
      have hg_sm : ContDiffAt ℂ (n - 1) (deriv g) 0 :=
        (((hg.deriv isOpen_ball).analyticOnNhd isOpen_ball) 0 (mem_ball_self one_pos)).contDiffAt
      have h_mul_sm : ContDiffAt ℂ (n - 1) (fun z ↦ μ * deriv g z) 0 :=
        contDiffAt_const.mul hg_sm
      have hd_add : iteratedDeriv (n - 1) H' 0 =
          iteratedDeriv (n - 1) (deriv h) 0 + μ * iteratedDeriv (n - 1) (deriv g) 0 := by
        rw [show H' = fun z ↦ deriv h z + μ * deriv g z from rfl,
          iteratedDeriv_fun_add hh_sm h_mul_sm, iteratedDeriv_const_mul_field]
      rw [hd_add, ← iteratedDeriv_succ', ← iteratedDeriv_succ', Nat.sub_add_cancel (by omega)]
      have hfact : (n.factorial : ℂ) = (n : ℂ) * ((n - 1).factorial : ℂ) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        rw [Nat.succ_sub_one, Nat.factorial_succ]; push_cast; ring
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp [a, b]
      rw [hfact]
      field_simp [hn_ne]
    rw [h_iter] at hcoeff
    have hH'0 : c ≤ ‖H' 0‖ := by
      have hrev := abs_norm_sub_norm_le (deriv h 0) (-(μ * deriv g 0))
      rw [sub_neg_eq_add, norm_neg, norm_mul, hμ, one_mul] at hrev
      exact hc_le.trans hrev
    have hsq : c ^ 2 / Λ₁ ≤ ‖H' 0‖ ^ 2 / Λ₁ :=
      div_le_div_of_nonneg_right (sq_le_sq₀ hc_nn (norm_nonneg _) |>.mpr hH'0) hΛ₁.le
    linarith
  have hsum_le : ‖a n‖ + ‖b n‖ ≤ (Λ₁ - c ^ 2 / Λ₁) / (n : ℝ) := by
    by_cases hb0 : b n = 0
    · have h1 := h_for_unit 1 norm_one
      rw [hb0, mul_zero, add_zero, norm_mul, Complex.norm_natCast, mul_comm] at h1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hle := (le_div_iff₀ hn_pos).mpr h1
      simpa [hb0] using hle
    · by_cases ha0 : a n = 0
      · have h1 := h_for_unit 1 norm_one
        rw [ha0, zero_add, one_mul, norm_mul, Complex.norm_natCast, mul_comm] at h1
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hle := (le_div_iff₀ hn_pos).mpr h1
        simpa [ha0] using hle
      · let μ : ℂ := (a n / ‖a n‖) / (b n / ‖b n‖)
        have hμ : ‖μ‖ = 1 := by
          have ha_pos : 0 < ‖a n‖ := norm_pos_iff.mpr ha0
          have hb_pos : 0 < ‖b n‖ := norm_pos_iff.mpr hb0
          have hna : ‖(a n / ((‖a n‖ : ℝ) : ℂ))‖ = 1 := by
            rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha_pos.le, div_self ha_pos.ne']
          have hnb : ‖(b n / ((‖b n‖ : ℝ) : ℂ))‖ = 1 := by
            rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hb_pos.le, div_self hb_pos.ne']
          dsimp [μ]
          rw [norm_div, hna, hnb, div_one]
        have h_align : a n + μ * b n = ((‖a n‖ + ‖b n‖ : ℝ) : ℂ) * (a n / ‖a n‖) := by
          have ha_pos : (‖a n‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_pos_iff.mpr ha0).ne'
          have hb_pos : (‖b n‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_pos_iff.mpr hb0).ne'
          dsimp [μ]
          push_cast
          field_simp [ha_pos, hb_pos, hb0]
        have h_norm_align : ‖a n + μ * b n‖ = ‖a n‖ + ‖b n‖ := by
          have ha_pos : 0 < ‖a n‖ := norm_pos_iff.mpr ha0
          have hna : ‖(a n / ((‖a n‖ : ℝ) : ℂ))‖ = 1 := by
            rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha_pos.le, div_self ha_pos.ne']
          rw [h_align, norm_mul, hna, mul_one, Complex.norm_real,
            Real.norm_of_nonneg (add_nonneg ha_pos.le (norm_nonneg _))]
        have h1 := h_for_unit μ hμ
        rw [norm_mul, Complex.norm_natCast, h_norm_align, mul_comm] at h1
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        exact (le_div_iff₀ hn_pos).mpr h1
  refine hsum_le.trans_eq ?_
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  field_simp [hΛ₁.ne', hn_pos.ne']

end Helpers

section MainTheorems

/-- **Theorem 3 (`HLP-th2`)**: let `f` be a $(K, K')$-elliptic harmonic mapping on
`Metric.ball 0 1` with `f 0 = 0`, `complexJacobian f 0 = 1`, and `minDirectionalStretch f z ≤ Λ`
for all `z ∈ Metric.ball 0 1`. For any canonical decomposition `f = h + conj g` on `Metric.ball 0 1`
with `g 0 = 0` and Taylor coefficients `a_n = h^{(n)}(0) / n!`, `b_n = g^{(n)}(0) / n!`:
1. `1 / √(K + K') ≤ ‖a_1‖ + ‖b_1‖ ≤ √(K + K')`;
2. `‖a_n‖ + ‖b_n‖ ≤ ellipticCoeffBound K K' Λ n` for every `n ≥ 2`. -/
theorem elliptic_coeff_estimates_jacobian_one {K K' Λ : ℝ} {f h g : ℂ → ℂ}
    (hf : IsEllipticHarmonicOn K K' f (ball 0 1)) (hf0 : f 0 = 0)
    (hJ0 : complexJacobian f 0 = 1)
    (hlam : ∀ z ∈ ball (0 : ℂ) 1, minDirectionalStretch f z ≤ Λ)
    (hh : AnalyticOnNhd ℂ h (ball 0 1)) (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z)) :
    let a := fun n : ℕ ↦ iteratedDeriv n h 0 / (n.factorial : ℂ)
    let b := fun n : ℕ ↦ iteratedDeriv n g 0 / (n.factorial : ℂ)
    a 0 + conj (b 0) = 0 ∧
      (1 / Real.sqrt (K + K') ≤ ‖a 1‖ + ‖b 1‖ ∧ ‖a 1‖ + ‖b 1‖ ≤ Real.sqrt (K + K')) ∧
      ∀ n : ℕ, 2 ≤ n → ‖a n‖ + ‖b n‖ ≤ ellipticCoeffBound K K' Λ n := by
  have hK : 1 ≤ K := hf.one_le
  have hK' : 0 ≤ K' := hf.k'_nonneg
  have hKK' : 0 < K + K' := by linarith
  have hsqrt_pos : 0 < Real.sqrt (K + K') := Real.sqrt_pos.mpr hKK'
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hev0 : f =ᶠ[𝓝 (0 : ℂ)] fun z ↦ h z + conj (g z) :=
    eventually_of_mem (isOpen_ball.mem_nhds h0) hfg
  have hda0 := (hh 0 h0).differentiableAt
  have hdb0 := (hg 0 h0).differentiableAt
  have hLam0_eq : maxDirectionalStretch f 0 = ‖deriv h 0‖ + ‖deriv g 0‖ := by
    rw [maxDirectionalStretch_apply, hev0.planarWirtingerDeriv, hev0.planarWirtingerDerivBar,
      planarWirtingerDeriv_add_conj hda0 hdb0, planarWirtingerDerivBar_add_conj hda0 hdb0,
      norm_conj]
  have hlam0_eq : minDirectionalStretch f 0 = |‖deriv h 0‖ - ‖deriv g 0‖| := by
    rw [minDirectionalStretch_apply, hev0.planarWirtingerDeriv, hev0.planarWirtingerDerivBar,
      planarWirtingerDeriv_add_conj hda0 hdb0, planarWirtingerDerivBar_add_conj hda0 hdb0,
      norm_conj]
  have hLam0_sq : maxDirectionalStretch f 0 ^ 2 ≤ K + K' := by
    have := hf.stretch_sq_le h0
    rwa [hJ0, mul_one] at this
  have hLam0_le : maxDirectionalStretch f 0 ≤ Real.sqrt (K + K') := by
    rw [← Real.sqrt_sq (maxDirectionalStretch_nonneg f 0)]
    exact Real.sqrt_le_sqrt hLam0_sq
  have hJ0_fac : maxDirectionalStretch f 0 * minDirectionalStretch f 0 = 1 := by
    have hpos_J0 : 0 < complexJacobian f 0 := by linarith
    have h_lt : ‖planarWirtingerDerivBar f 0‖ < ‖planarWirtingerDeriv f 0‖ :=
      (complexJacobian_pos_iff_norm_lt f 0).mp hpos_J0
    rw [maxDirectionalStretch_apply, minDirectionalStretch_apply,
      abs_of_pos (sub_pos.mpr h_lt)]
    have hsq : (‖planarWirtingerDeriv f 0‖ + ‖planarWirtingerDerivBar f 0‖) *
        (‖planarWirtingerDeriv f 0‖ - ‖planarWirtingerDerivBar f 0‖) =
        complexJacobian f 0 := by
      rw [complexJacobian_apply]; ring
    linarith
  have hLam0_pos : 0 < maxDirectionalStretch f 0 := by
    by_contra hle
    have hzero : maxDirectionalStretch f 0 = 0 :=
      le_antisymm (not_lt.mp hle) (maxDirectionalStretch_nonneg f 0)
    rw [hzero, zero_mul] at hJ0_fac
    exact zero_ne_one hJ0_fac
  have hlam0_ge : 1 / Real.sqrt (K + K') ≤ minDirectionalStretch f 0 := by
    have h_eq : minDirectionalStretch f 0 = 1 / maxDirectionalStretch f 0 := by
      field_simp [hLam0_pos.ne']
      linarith
    rw [h_eq]
    exact div_le_div_of_nonneg_left one_pos.le hLam0_pos hLam0_le
  have hlam0_le_Lam0 : minDirectionalStretch f 0 ≤ maxDirectionalStretch f 0 := by
    rw [hLam0_eq, hlam0_eq]
    rcases abs_cases (‖deriv h 0‖ - ‖deriv g 0‖) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      linarith [norm_nonneg (deriv h 0), norm_nonneg (deriv g 0)]
  have ha1 : iteratedDeriv 1 h 0 / ((1 : ℕ).factorial : ℂ) = deriv h 0 := by simp
  have hb1 : iteratedDeriv 1 g 0 / ((1 : ℕ).factorial : ℂ) = deriv g 0 := by simp
  refine ⟨?_, ⟨?_, ?_⟩, fun n hn ↦ ?_⟩
  · dsimp only
    simpa [← hfg 0 h0] using hf0
  · dsimp only
    rw [ha1, hb1, ← hLam0_eq]
    exact hlam0_ge.trans hlam0_le_Lam0
  · dsimp only
    rw [ha1, hb1, ← hLam0_eq]
    exact hLam0_le
  · set Λ₁ := ellipticStretchBound K K' Λ
    have hΛ₁_ge : 1 ≤ Λ₁ := by
      have h1 : 1 ≤ maxDirectionalStretch f 0 := by
        nlinarith [hJ0_fac, hlam0_le_Lam0]
      have h2 := hf.maxDirectionalStretch_le h0 (hlam 0 h0)
      have h_eb : (K * Λ + Real.sqrt ((K * Λ) ^ 2 + 4 * K')) / 2 = Λ₁ := by
        dsimp [Λ₁]; rw [ellipticStretchBound_def]; ring_nf
      linarith
    have hΛ₁_pos : 0 < Λ₁ := zero_lt_one.trans_le hΛ₁_ge
    have hmax_hg : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv h z‖ + ‖deriv g z‖ ≤ Λ₁ := fun z hz ↦ by
      have hev : f =ᶠ[𝓝 z] fun w ↦ h w + conj (g w) :=
        eventually_of_mem (isOpen_ball.mem_nhds hz) hfg
      have hda := (hh z hz).differentiableAt
      have hdb := (hg z hz).differentiableAt
      have hle := hf.maxDirectionalStretch_le hz (hlam z hz)
      rw [maxDirectionalStretch_apply, hev.planarWirtingerDeriv, hev.planarWirtingerDerivBar,
        planarWirtingerDeriv_add_conj hda hdb, planarWirtingerDerivBar_add_conj hda hdb,
        norm_conj] at hle
      simpa [Λ₁, ellipticStretchBound_def, mul_pow] using hle
    have h_bound := norm_taylorCoeff_add_le_of_bound hh.differentiableOn hg.differentiableOn
      hΛ₁_pos hmax_hg (div_nonneg one_pos.le hsqrt_pos.le)
      (by simpa only [← hlam0_eq] using hlam0_ge) hn
    refine h_bound.trans_eq ?_
    set S := K * Λ + Real.sqrt (K ^ 2 * Λ ^ 2 + 4 * K')
    have hΛ₁_eq : Λ₁ = S / 2 := by dsimp [Λ₁]; rw [ellipticStretchBound_def]
    have hS_pos : 0 < S := by linarith
    have hc_sq : (1 / Real.sqrt (K + K')) ^ 2 = 1 / (K + K') := by
      rw [div_pow, one_pow, Real.sq_sqrt hKK'.le]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [hΛ₁_eq, hc_sq, ellipticCoeffBound_def]
    change ((S / 2) ^ 2 - 1 / (K + K')) / ((n : ℝ) * (S / 2)) =
      ((K + K') * S ^ 2 - 4) / (2 * (n : ℝ) * (K + K') * S)
    field_simp [hKK'.ne', hS_pos.ne', hn_pos.ne']
    ring

/-- **Corollary 3 (`HLP-cr5`)**: coefficient estimates under `minDirectionalStretch f 0 = 1`.
1. `a_0 + conj b_0 = 0` and `1 ≤ ‖a_1‖ + ‖b_1‖ ≤ (K + √(K^2 + 4K')) / 2`;
2. `‖a_n‖ + ‖b_n‖ ≤ ellipticStretchCoeffBound K K' Λ n` for every `n ≥ 2`. -/
theorem elliptic_coeff_estimates_minStretch_one {K K' Λ : ℝ} {f h g : ℂ → ℂ}
    (hf : IsEllipticHarmonicOn K K' f (ball 0 1)) (hf0 : f 0 = 0)
    (hlam0 : minDirectionalStretch f 0 = 1)
    (hlam : ∀ z ∈ ball (0 : ℂ) 1, minDirectionalStretch f z ≤ Λ)
    (hh : AnalyticOnNhd ℂ h (ball 0 1)) (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z)) :
    let a := fun n : ℕ ↦ iteratedDeriv n h 0 / (n.factorial : ℂ)
    let b := fun n : ℕ ↦ iteratedDeriv n g 0 / (n.factorial : ℂ)
    a 0 + conj (b 0) = 0 ∧
      (1 ≤ ‖a 1‖ + ‖b 1‖ ∧ ‖a 1‖ + ‖b 1‖ ≤ (K + Real.sqrt (K ^ 2 + 4 * K')) / 2) ∧
      ∀ n : ℕ, 2 ≤ n → ‖a n‖ + ‖b n‖ ≤ ellipticStretchCoeffBound K K' Λ n := by
  have hK : 1 ≤ K := hf.one_le
  have hK' : 0 ≤ K' := hf.k'_nonneg
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hev0 : f =ᶠ[𝓝 (0 : ℂ)] fun z ↦ h z + conj (g z) :=
    eventually_of_mem (isOpen_ball.mem_nhds h0) hfg
  have hda0 := (hh 0 h0).differentiableAt
  have hdb0 := (hg 0 h0).differentiableAt
  have hLam0_eq : maxDirectionalStretch f 0 = ‖deriv h 0‖ + ‖deriv g 0‖ := by
    rw [maxDirectionalStretch_apply, hev0.planarWirtingerDeriv, hev0.planarWirtingerDerivBar,
      planarWirtingerDeriv_add_conj hda0 hdb0, planarWirtingerDerivBar_add_conj hda0 hdb0,
      norm_conj]
  have hlam0_eq : minDirectionalStretch f 0 = |‖deriv h 0‖ - ‖deriv g 0‖| := by
    rw [minDirectionalStretch_apply, hev0.planarWirtingerDeriv, hev0.planarWirtingerDerivBar,
      planarWirtingerDeriv_add_conj hda0 hdb0, planarWirtingerDerivBar_add_conj hda0 hdb0,
      norm_conj]
  have hLam0_le : maxDirectionalStretch f 0 ≤ (K + Real.sqrt (K ^ 2 + 4 * K')) / 2 := by
    have h := hf.maxDirectionalStretch_le h0 (hlam0.le)
    simpa [mul_one, one_pow] using h
  have hlam0_le_Lam0 : minDirectionalStretch f 0 ≤ maxDirectionalStretch f 0 := by
    rw [hLam0_eq, hlam0_eq]
    rcases abs_cases (‖deriv h 0‖ - ‖deriv g 0‖) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      linarith [norm_nonneg (deriv h 0), norm_nonneg (deriv g 0)]
  have ha1 : iteratedDeriv 1 h 0 / ((1 : ℕ).factorial : ℂ) = deriv h 0 := by simp
  have hb1 : iteratedDeriv 1 g 0 / ((1 : ℕ).factorial : ℂ) = deriv g 0 := by simp
  refine ⟨?_, ⟨?_, ?_⟩, fun n hn ↦ ?_⟩
  · dsimp only
    simpa [← hfg 0 h0] using hf0
  · dsimp only
    rw [ha1, hb1, ← hLam0_eq]; linarith
  · dsimp only
    rw [ha1, hb1, ← hLam0_eq]; exact hLam0_le
  · set Λ₁ := ellipticStretchBound K K' Λ
    have hΛ₁_ge : 1 ≤ Λ₁ := by
      have h1 : 1 ≤ maxDirectionalStretch f 0 := by linarith
      have h2 := hf.maxDirectionalStretch_le h0 (hlam 0 h0)
      have h_eb : (K * Λ + Real.sqrt ((K * Λ) ^ 2 + 4 * K')) / 2 = Λ₁ := by
        dsimp [Λ₁]; rw [ellipticStretchBound_def]; ring_nf
      linarith
    have hΛ₁_pos : 0 < Λ₁ := zero_lt_one.trans_le hΛ₁_ge
    have hmax_hg : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv h z‖ + ‖deriv g z‖ ≤ Λ₁ := fun z hz ↦ by
      have hev : f =ᶠ[𝓝 z] fun w ↦ h w + conj (g w) :=
        eventually_of_mem (isOpen_ball.mem_nhds hz) hfg
      have hda := (hh z hz).differentiableAt
      have hdb := (hg z hz).differentiableAt
      have hle := hf.maxDirectionalStretch_le hz (hlam z hz)
      rw [maxDirectionalStretch_apply, hev.planarWirtingerDeriv, hev.planarWirtingerDerivBar,
        planarWirtingerDeriv_add_conj hda hdb, planarWirtingerDerivBar_add_conj hda hdb,
        norm_conj] at hle
      simpa [Λ₁, ellipticStretchBound_def, mul_pow] using hle
    have h_bound := norm_taylorCoeff_add_le_of_bound hh.differentiableOn hg.differentiableOn
      hΛ₁_pos hmax_hg zero_le_one (by simpa only [← hlam0_eq] using hlam0.ge) hn
    refine h_bound.trans_eq ?_
    set S := K * Λ + Real.sqrt (K ^ 2 * Λ ^ 2 + 4 * K')
    have hΛ₁_eq : Λ₁ = S / 2 := by dsimp [Λ₁]; rw [ellipticStretchBound_def]
    have hS_pos : 0 < S := by linarith
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [hΛ₁_eq, one_pow, ellipticStretchCoeffBound_def]
    change ((S / 2) ^ 2 - 1) / ((n : ℝ) * (S / 2)) = (S ^ 2 - 4) / (2 * (n : ℝ) * S)
    field_simp [hS_pos.ne', hn_pos.ne']
    ring

/-- **Corollary 4 (`HLP-cr3`)**: $K$-quasiregular specialization (`K' = 0`) of Theorem 3. -/
theorem quasiregular_coeff_estimates_jacobian_one {K Λ : ℝ} {f h g : ℂ → ℂ}
    (hf : IsQuasiregularHarmonicOn K f (ball 0 1)) (hf0 : f 0 = 0)
    (hJ0 : complexJacobian f 0 = 1)
    (hlam : ∀ z ∈ ball (0 : ℂ) 1, minDirectionalStretch f z ≤ Λ)
    (hh : AnalyticOnNhd ℂ h (ball 0 1)) (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z)) :
    let a := fun n : ℕ ↦ iteratedDeriv n h 0 / (n.factorial : ℂ)
    let b := fun n : ℕ ↦ iteratedDeriv n g 0 / (n.factorial : ℂ)
    a 0 + conj (b 0) = 0 ∧
      (1 / Real.sqrt K ≤ ‖a 1‖ + ‖b 1‖ ∧ ‖a 1‖ + ‖b 1‖ ≤ Real.sqrt K) ∧
      ∀ n : ℕ, 2 ≤ n → ‖a n‖ + ‖b n‖ ≤ (K ^ 3 * Λ ^ 2 - 1) / ((n : ℝ) * Λ * K ^ 2) := by
  have h3 := elliptic_coeff_estimates_jacobian_one (hf.isEllipticHarmonicOn le_rfl) hf0 hJ0 hlam
    hh hg hfg
  have hK0 : 0 < K := zero_lt_one.trans_le hf.one_le
  have hΛ0 : 0 < Λ := by
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hLam0_le : maxDirectionalStretch f 0 ≤ Real.sqrt K := by
      have := hf.stretch_sq_le h0
      rw [hJ0, mul_one] at this
      rw [← Real.sqrt_sq (maxDirectionalStretch_nonneg f 0)]
      exact Real.sqrt_le_sqrt this
    have hpos_J0 : 0 < complexJacobian f 0 := by linarith
    have h_lt := (complexJacobian_pos_iff_norm_lt f 0).mp hpos_J0
    have hJ0_fac : maxDirectionalStretch f 0 * minDirectionalStretch f 0 = 1 := by
      rw [maxDirectionalStretch_apply, minDirectionalStretch_apply, abs_of_pos (sub_pos.mpr h_lt)]
      have hsq : (‖planarWirtingerDeriv f 0‖ + ‖planarWirtingerDerivBar f 0‖) *
          (‖planarWirtingerDeriv f 0‖ - ‖planarWirtingerDerivBar f 0‖) =
          complexJacobian f 0 := by
        rw [complexJacobian_apply]; ring
      linarith
    have hlam0_pos : 0 < minDirectionalStretch f 0 := by
      by_contra hle
      have h0' : minDirectionalStretch f 0 = 0 :=
        le_antisymm (not_lt.mp hle) (minDirectionalStretch_nonneg f 0)
      rw [h0', mul_zero] at hJ0_fac
      exact zero_ne_one hJ0_fac
    exact hlam0_pos.trans_le (hlam 0 h0)
  refine ⟨h3.1, by simpa using h3.2.1, fun n hn ↦ ?_⟩
  have h4 := h3.2.2 n hn
  have hKL : 0 ≤ K * Λ := mul_nonneg hK0.le hΛ0.le
  have h_eq : ellipticCoeffBound K 0 Λ n = (K ^ 3 * Λ ^ 2 - 1) / ((n : ℝ) * Λ * K ^ 2) := by
    rw [ellipticCoeffBound_def, mul_zero, add_zero, add_zero,
      show K ^ 2 * Λ ^ 2 = (K * Λ) ^ 2 by ring, Real.sqrt_sq hKL]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    field_simp [hK0.ne', hΛ0.ne', hn_pos.ne']
    ring
  rwa [h_eq] at h4

/-- **Corollary 5 (`HLP-cr4`)**: $K$-quasiregular specialization (`K' = 0`) of Corollary 3. -/
theorem quasiregular_coeff_estimates_minStretch_one {K Λ : ℝ} {f h g : ℂ → ℂ}
    (hf : IsQuasiregularHarmonicOn K f (ball 0 1)) (hf0 : f 0 = 0)
    (hlam0 : minDirectionalStretch f 0 = 1)
    (hlam : ∀ z ∈ ball (0 : ℂ) 1, minDirectionalStretch f z ≤ Λ)
    (hh : AnalyticOnNhd ℂ h (ball 0 1)) (hg : AnalyticOnNhd ℂ g (ball 0 1))
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z)) :
    let a := fun n : ℕ ↦ iteratedDeriv n h 0 / (n.factorial : ℂ)
    let b := fun n : ℕ ↦ iteratedDeriv n g 0 / (n.factorial : ℂ)
    a 0 + conj (b 0) = 0 ∧
      (1 ≤ ‖a 1‖ + ‖b 1‖ ∧ ‖a 1‖ + ‖b 1‖ ≤ K) ∧
      ∀ n : ℕ, 2 ≤ n → ‖a n‖ + ‖b n‖ ≤ (K ^ 2 * Λ ^ 2 - 1) / ((n : ℝ) * Λ * K) := by
  have h3 := elliptic_coeff_estimates_minStretch_one (hf.isEllipticHarmonicOn le_rfl) hf0 hlam0 hlam
    hh hg hfg
  have hK0 : 0 < K := zero_lt_one.trans_le hf.one_le
  have hΛ : 1 ≤ Λ := by
    have := hlam 0 (mem_ball_self one_pos)
    linarith
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  have hKL : 0 ≤ K * Λ := mul_nonneg hK0.le hΛ0.le
  refine ⟨h3.1, ?_, fun n hn ↦ ?_⟩
  · have h_sqrt : (K + Real.sqrt (K ^ 2 + 4 * 0)) / 2 = K := by
      rw [mul_zero, add_zero, Real.sqrt_sq hK0.le]; ring
    have h31 := h3.2.1
    dsimp only at h31 ⊢
    rwa [h_sqrt] at h31
  · have h4 := h3.2.2 n hn
    have h_eq : ellipticStretchCoeffBound K 0 Λ n = (K ^ 2 * Λ ^ 2 - 1) / ((n : ℝ) * Λ * K) := by
      rw [ellipticStretchCoeffBound_def, mul_zero, add_zero,
        show K ^ 2 * Λ ^ 2 = (K * Λ) ^ 2 by ring, Real.sqrt_sq hKL]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      field_simp [hK0.ne', hΛ0.ne', hn_pos.ne']
      ring
    rwa [h_eq] at h4

private lemma taylorCoeff_ellipticCoeffExtremal_eq {Λ : ℝ} (hΛ : 1 ≤ Λ) {n : ℕ} (hn : 2 ≤ n) :
    iteratedDeriv n (ellipticCoeffExtremal Λ n) 0 / (n.factorial : ℂ) =
      (((Λ ^ 2 - 1) / ((n : ℝ) * Λ) : ℝ) : ℂ) := by
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  have hΛc : (Λ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hΛ0.ne'
  have hdiff := differentiableOn_ellipticCoeffExtremal hΛ hn
  let m := n - 1
  have hm_pos : 1 ≤ m := by omega
  let Φ : ℂ → ℂ := fun z ↦
    ((Λ : ℂ) * (1 + (Λ : ℂ) * z ^ m) / ((Λ : ℂ) + z ^ m))
  have hderiv_eq : EqOn Φ (deriv (ellipticCoeffExtremal Λ n)) (ball 0 1) := fun z hz ↦
    (deriv_ellipticCoeffExtremal hΛ hn hz).symm
  have hΦ_diff : DifferentiableOn ℂ Φ (ball 0 1) :=
    (hdiff.deriv isOpen_ball).congr hderiv_eq
  let ψ : ℂ → ℂ := fun w ↦ (Λ : ℂ) * (1 + (Λ : ℂ) * w) / ((Λ : ℂ) + w)
  have hψ_diff : DifferentiableOn ℂ ψ (ball 0 1) := by
    intro w hw
    have hden : (Λ : ℂ) + w ≠ 0 := by
      simpa using add_pow_ne_zero_of_mem_ball hΛ (k := 1) hw
    exact ((((differentiableAt_const (Λ : ℂ)).mul
      ((differentiableAt_id.const_mul (Λ : ℂ)).const_add 1)).div
      (differentiableAt_id.const_add (Λ : ℂ)) hden)).differentiableWithinAt
  have hψ_hasSum : ∀ w ∈ ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ (iteratedDeriv k ψ 0 / (k.factorial : ℂ)) * w ^ k) (ψ w) :=
    fun w hw ↦ hasSum_taylorCoeff_mul_pow hψ_diff hw
  have h_eq_comp : ∀ z ∈ ball (0 : ℂ) 1, Φ z = ψ (z ^ m) := fun _ _ ↦ rfl
  have hΦ_hasSum : ∀ z ∈ ball (0 : ℂ) 1,
      HasSum (fun j : ℕ ↦
        (if j % m = 0 then iteratedDeriv (j / m) ψ 0 / ((j / m).factorial : ℂ) else 0) * z ^ j)
        (Φ z) := by
    intro z hz
    have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hzm_ball : z ^ m ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_pow]
      exact pow_lt_one₀ (norm_nonneg z) hz_norm (by omega)
    have hsum_m := hψ_hasSum (z ^ m) hzm_ball
    rw [← h_eq_comp z hz] at hsum_m
    let c : ℕ → ℂ := fun j ↦
      (if j % m = 0 then iteratedDeriv (j / m) ψ 0 / ((j / m).factorial : ℂ) else 0) * z ^ j
    have hsum_c : HasSum (fun k : ℕ ↦ c (m * k)) (Φ z) := by
      refine hsum_m.congr_fun fun k ↦ ?_
      dsimp only [c]
      rw [ite_eq_left (Nat.mul_mod_right m k), Nat.mul_div_right k hm_pos, pow_mul]
    have h_zero : ∀ j : ℕ, j ∉ Set.range (fun k ↦ m * k) → c j = 0 := by
      intro j hj
      have hmod : j % m ≠ 0 := by
        intro h0
        apply hj
        exact ⟨j / m, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h0))⟩
      dsimp only [c]
      rw [ite_eq_right hmod, zero_mul]
    have hinj_m : Function.Injective (fun k : ℕ ↦ m * k) :=
      fun k₁ k₂ heq ↦ mul_left_cancel₀ (by omega : m ≠ 0) heq
    exact (Function.Injective.hasSum_iff hinj_m h_zero).mp hsum_c
  have hm_coeff : iteratedDeriv m Φ 0 / (m.factorial : ℂ) = deriv ψ 0 := by
    have h_c := coeff_eq_taylorCoeff_of_hasSum_pow hΦ_hasSum m
    rw [ite_eq_left (Nat.mod_self m), Nat.div_self hm_pos] at h_c
    simpa [iteratedDeriv_one, Nat.factorial_one] using h_c.symm
  have hderiv_ψ0 : deriv ψ 0 = (((Λ ^ 2 - 1) / Λ : ℝ) : ℂ) := by
    have h1 : HasDerivAt (fun w : ℂ ↦ (Λ : ℂ) * (1 + (Λ : ℂ) * w)) ((Λ : ℂ) ^ 2) 0 := by
      have h1' := ((hasDerivAt_id (0 : ℂ)).const_mul (Λ : ℂ)).const_add 1 |>.const_mul (Λ : ℂ)
      refine h1'.congr_deriv ?_
      ring
    have h2 : HasDerivAt (fun w : ℂ ↦ (Λ : ℂ) + w) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_add (Λ : ℂ)
    have hq : HasDerivAt ψ (((Λ : ℂ) ^ 2 * ((Λ : ℂ) + 0) -
        (Λ : ℂ) * (1 + (Λ : ℂ) * 0) * 1) / ((Λ : ℂ) + 0) ^ 2) 0 :=
      h1.fun_div h2 (by simpa using hΛc)
    rw [hq.deriv]
    push_cast
    field_simp [hΛc]
    ring
  have hΦ_deriv_eq :
      iteratedDeriv m Φ 0 = iteratedDeriv m (deriv (ellipticCoeffExtremal Λ n)) 0 := by
    have hev : Φ =ᶠ[𝓝 (0 : ℂ)] deriv (ellipticCoeffExtremal Λ n) :=
      eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos)) hderiv_eq
    exact hev.iteratedDeriv_eq m
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfact : (n.factorial : ℂ) = (n : ℂ) * (m.factorial : ℂ) := by
    have hm_succ : m + 1 = n := by omega
    rw [← hm_succ, Nat.factorial_succ]
    push_cast
    ring
  have hm_succ : m + 1 = n := by omega
  have hm_deriv_val : iteratedDeriv m Φ 0 = (m.factorial : ℂ) * deriv ψ 0 := by
    rw [← hm_coeff, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]
  have h_top : iteratedDeriv n (ellipticCoeffExtremal Λ n) 0 =
      iteratedDeriv m (deriv (ellipticCoeffExtremal Λ n)) 0 := by
    rw [← hm_succ, iteratedDeriv_succ']
  rw [h_top, ← hΦ_deriv_eq, hm_deriv_val, hderiv_ψ0, hfact]
  push_cast
  field_simp [hn_ne, hΛc, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)]

/-- Sharpness of Theorem 3 and Corollaries 3–5 when `K = 1, K' = 0`: for every `n ≥ 2` and
`1 ≤ Λ`, `f_n = ellipticCoeffExtremal Λ n` satisfies all hypotheses of Theorem 3 and Corollaries
3–5 and attains equality `‖a_n‖ + ‖b_n‖ = (Λ^2 - 1) / (n * Λ) = ellipticCoeffBound 1 0 Λ n`. -/
theorem elliptic_coeff_estimates_sharp {Λ : ℝ} (hΛ : 1 ≤ Λ) {n : ℕ} (hn : 2 ≤ n) :
    let f := ellipticCoeffExtremal Λ n
    IsEllipticHarmonicOn 1 0 f (ball 0 1) ∧ f 0 = 0 ∧ complexJacobian f 0 = 1 ∧
      minDirectionalStretch f 0 = 1 ∧ (∀ z ∈ ball (0 : ℂ) 1, minDirectionalStretch f z ≤ Λ) ∧
      ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ +
        ‖iteratedDeriv n (fun _ : ℂ ↦ (0 : ℂ)) 0 / (n.factorial : ℂ)‖ =
        ellipticCoeffBound 1 0 Λ n ∧
      ellipticCoeffBound 1 0 Λ n = ellipticStretchCoeffBound 1 0 Λ n ∧
      ellipticStretchCoeffBound 1 0 Λ n = (Λ ^ 2 - 1) / ((n : ℝ) * Λ) := by
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  obtain ⟨hE, hf0, hJ0, hlam0, hlam⟩ := isEllipticHarmonicOn_ellipticCoeffExtremal hΛ hn
  have hcoeff : ‖iteratedDeriv n (ellipticCoeffExtremal Λ n) 0 / (n.factorial : ℂ)‖ =
      (Λ ^ 2 - 1) / ((n : ℝ) * Λ) := by
    rw [taylorCoeff_ellipticCoeffExtremal_eq hΛ hn, Complex.norm_real, Real.norm_of_nonneg
      (div_nonneg (by nlinarith) (mul_pos hn_pos hΛ0).le)]
  have hb0 : iteratedDeriv n (fun _ : ℂ ↦ (0 : ℂ)) 0 = 0 := by
    rw [iteratedDeriv_const]; simp [show n ≠ 0 by omega]
  have h_eq1 : ellipticCoeffBound 1 0 Λ n = ellipticStretchCoeffBound 1 0 Λ n := by
    rw [ellipticCoeffBound_def, ellipticStretchCoeffBound_def]
    simp only [add_zero, one_mul, mul_one]
  have h_eq2 : ellipticStretchCoeffBound 1 0 Λ n = (Λ ^ 2 - 1) / ((n : ℝ) * Λ) := by
    rw [ellipticStretchCoeffBound_def]
    simp only [one_mul, one_pow, mul_zero, add_zero, Real.sqrt_sq hΛ0.le]
    field_simp [hn_pos.ne', hΛ0.ne']
    ring
  refine ⟨hE, hf0, hJ0, hlam0, hlam, ?_, h_eq1, h_eq2⟩
  rw [hb0, zero_div, norm_zero, add_zero, hcoeff, h_eq1, h_eq2]

/-- **Conjecture 1 (`HLP-con2`)**: for every $K$-quasiregular harmonic mapping
$F = h + \overline{g}$ on `Metric.ball 0 1` with $F(0) = 0$, $\lambda_F(0) = 1$, and
$\lambda_F(z) \le \Lambda$ for all $z \in \mathbb{D}$, its canonical Taylor coefficients satisfy
$|a_n| + |b_n| \le K \frac{\Lambda^2 - 1}{n \Lambda}$ for all $n \ge 2$. -/
def QuasiregularCoeffConjecture : Prop :=
  ∀ (K Λ : ℝ) (F h g : ℂ → ℂ),
    IsQuasiregularHarmonicOn K F (ball 0 1) →
    F 0 = 0 →
    minDirectionalStretch F 0 = 1 →
    (∀ z ∈ ball (0 : ℂ) 1, minDirectionalStretch F z ≤ Λ) →
    AnalyticOnNhd ℂ h (ball 0 1) →
    AnalyticOnNhd ℂ g (ball 0 1) →
    g 0 = 0 →
    (∀ z ∈ ball (0 : ℂ) 1, F z = h z + conj (g z)) →
    ∀ n : ℕ, 2 ≤ n →
      ‖iteratedDeriv n h 0 / (n.factorial : ℂ)‖ +
        ‖iteratedDeriv n g 0 / (n.factorial : ℂ)‖ ≤ K * (Λ ^ 2 - 1) / ((n : ℝ) * Λ)

/-- Extremal verification for Conjecture 1 (`HLP-con2`): `F_n = quasiregularCoeffExtremal K Λ n`
satisfies all hypotheses of Conjecture 1 and attains equality
`‖a_n‖ + ‖b_n‖ = K * (Λ^2 - 1) / (n * Λ)` for every `1 ≤ K`, `1 ≤ Λ`, and `2 ≤ n`. -/
theorem quasiregularCoeffConjecture_extremal_equality {K Λ : ℝ} (hK : 1 ≤ K) (hΛ : 1 ≤ Λ)
    {n : ℕ} (hn : 2 ≤ n) :
    let h := fun z : ℂ ↦ (((K + 1) / 2 : ℝ) : ℂ) * ellipticCoeffExtremal Λ n z
    let g := fun z : ℂ ↦ (((K - 1) / 2 : ℝ) : ℂ) * ellipticCoeffExtremal Λ n z
    IsQuasiregularHarmonicOn K (quasiregularCoeffExtremal K Λ n) (ball 0 1) ∧
      quasiregularCoeffExtremal K Λ n 0 = 0 ∧
      minDirectionalStretch (quasiregularCoeffExtremal K Λ n) 0 = 1 ∧
      (∀ z ∈ ball (0 : ℂ) 1, minDirectionalStretch (quasiregularCoeffExtremal K Λ n) z ≤ Λ) ∧
      AnalyticOnNhd ℂ h (ball 0 1) ∧
      AnalyticOnNhd ℂ g (ball 0 1) ∧
      g 0 = 0 ∧
      (∀ z ∈ ball (0 : ℂ) 1, quasiregularCoeffExtremal K Λ n z = h z + conj (g z)) ∧
      ‖iteratedDeriv n h 0 / (n.factorial : ℂ)‖ +
        ‖iteratedDeriv n g 0 / (n.factorial : ℂ)‖ = K * (Λ ^ 2 - 1) / ((n : ℝ) * Λ) := by
  obtain ⟨hQR, hf0, hlam0, hlam⟩ := isQuasiregularHarmonicOn_quasiregularCoeffExtremal hK hΛ hn
  have hfn := differentiableOn_ellipticCoeffExtremal hΛ hn
  let h : ℂ → ℂ := fun z ↦ (((K + 1) / 2 : ℝ) : ℂ) * ellipticCoeffExtremal Λ n z
  let g : ℂ → ℂ := fun z ↦ (((K - 1) / 2 : ℝ) : ℂ) * ellipticCoeffExtremal Λ n z
  have hh_an : AnalyticOnNhd ℂ h (ball 0 1) :=
    ((differentiableOn_const _).mul hfn).analyticOnNhd isOpen_ball
  have hg_an : AnalyticOnNhd ℂ g (ball 0 1) :=
    ((differentiableOn_const _).mul hfn).analyticOnNhd isOpen_ball
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h_coeff_fn := taylorCoeff_ellipticCoeffExtremal_eq hΛ hn
  have h_coeff_h : iteratedDeriv n h 0 / (n.factorial : ℂ) =
      (((K + 1) / 2 : ℝ) : ℂ) *
        (iteratedDeriv n (ellipticCoeffExtremal Λ n) 0 / (n.factorial : ℂ)) := by
    dsimp [h]
    rw [iteratedDeriv_const_mul_field, mul_div_assoc]
  have h_coeff_g : iteratedDeriv n g 0 / (n.factorial : ℂ) =
      (((K - 1) / 2 : ℝ) : ℂ) *
        (iteratedDeriv n (ellipticCoeffExtremal Λ n) 0 / (n.factorial : ℂ)) := by
    dsimp [g]
    rw [iteratedDeriv_const_mul_field, mul_div_assoc]
  have heq : ‖iteratedDeriv n h 0 / (n.factorial : ℂ)‖ +
      ‖iteratedDeriv n g 0 / (n.factorial : ℂ)‖ = K * (Λ ^ 2 - 1) / ((n : ℝ) * Λ) := by
    rw [h_coeff_h, h_coeff_g, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith), h_coeff_fn,
      Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by nlinarith) (mul_pos hn_pos hΛ0).le)]
    ring
  refine ⟨hQR, hf0, hlam0, hlam, hh_an, hg_an, ?_, fun z _ ↦ ?_, heq⟩
  · dsimp only [g]; simp
  · dsimp only [h, g]
    rw [quasiregularCoeffExtremal_def, map_mul, conj_ofReal]

end MainTheorems

end Papers.arxiv_2404_07666
