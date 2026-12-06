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

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.DivisorMeanValue
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.LSeries.RiemannZetaLogDeriv
public import Papers.arxiv_2405_11084.DirichletCoeffs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Functional-Equation Factor `PaperLib.RiemannZeta.chiFactor` and Uniform Stirling Asymptotics

This module establishes the extended asymmetric functional equation `\eqref{eq:fun1}`, the
digamma logarithmic-derivative identity `\eqref{eq:fun2}`, and the uniform Stirling asymptotic
expansion `\label{lem:X expansion}` (`\eqref{eq:spray}`) for
`PaperLib.RiemannZeta.chiFactor (1 - σ + it)` on bounded horizontal strips `a ≤ σ ≤ b` for
`t ≥ 1`.

## Main declarations

- `Papers.arxiv_2405_11084.riemannZeta_eq_riemannZeta_one_sub_mul_chiFactor`:
  the asymmetric functional equation `ζ(s) = ζ(1 - s) * PaperLib.RiemannZeta.chiFactor s` for
  `s ≠ 0` and `s ≠ n + 1`.
- `Papers.arxiv_2405_11084.logDeriv_riemannZeta_eq_neg_logDeriv_one_sub_add_digamma`:
  the symmetric logarithmic-derivative functional equation in digamma form.
- `Papers.arxiv_2405_11084.chiFactor_one_sub_add_mul_I_asymptotic`:
  uniform Stirling asymptotic expansion for `PaperLib.RiemannZeta.chiFactor (1 - σ + it)`.

## Source correspondence

All references are to `arXiv:2405.11084v2`:

- `\eqref{eq:barchetta}`, `\eqref{eq:fun1}`: `PaperLib.RiemannZeta.chiFactor`
  (`PaperLib.NumberTheory.ExplicitPrimeAbundancy.DivisorMeanValue`) and
  `riemannZeta_eq_riemannZeta_one_sub_mul_chiFactor`.
- `\eqref{eq:fun2}`: `logDeriv_riemannZeta_eq_neg_logDeriv_one_sub_add_digamma`.
- `\label{lem:X expansion}` and `\eqref{eq:spray}`:
  `chiFactor_one_sub_add_mul_I_asymptotic`.

## Formalization Notes

None.
-/

@[expose] public section

open Complex Real Filter Set Topology
open scoped Real

namespace Papers.arxiv_2405_11084

/-! ### 1. Functional equations with `PaperLib.RiemannZeta.chiFactor` -/

private lemma chiFactor_eq_asymmetric (s : ℂ) :
    PaperLib.RiemannZeta.chiFactor s =
      (2 : ℂ) ^ s * (Real.pi : ℂ) ^ (s - 1) * Complex.Gamma (1 - s) *
        Complex.sin ((Real.pi : ℂ) / 2 * s) := by
  have hdef : PaperLib.RiemannZeta.chiFactor s =
      (2 : ℂ) * (2 * (Real.pi : ℂ)) ^ (-(1 - s)) * Complex.Gamma (1 - s) *
        Complex.cos ((Real.pi : ℂ) * (1 - s) / 2) := rfl
  rw [hdef]
  have hpow : (2 * (Real.pi : ℂ)) ^ (-(1 - s)) =
      (2 : ℂ) ^ (s - 1) * (Real.pi : ℂ) ^ (s - 1) := by
    rw [show -(1 - s) = s - 1 by ring]
    simpa using Complex.mul_cpow_ofReal_nonneg (a := 2) (b := Real.pi)
      (by norm_num) Real.pi_pos.le (s - 1)
  have h2pow : (2 : ℂ) * (2 : ℂ) ^ (s - 1) = (2 : ℂ) ^ s := by
    have h := Complex.cpow_add (1 : ℂ) (s - 1) (by norm_num : (2 : ℂ) ≠ 0)
    simpa [add_sub_cancel] using h.symm
  have hcos : Complex.cos ((Real.pi : ℂ) * (1 - s) / 2) =
      Complex.sin ((Real.pi : ℂ) / 2 * s) := by
    rw [show (Real.pi : ℂ) * (1 - s) / 2 = (Real.pi : ℂ) / 2 - (Real.pi : ℂ) / 2 * s by ring,
      Complex.cos_pi_div_two_sub]
  rw [hpow, hcos]
  calc (2 : ℂ) * ((2 : ℂ) ^ (s - 1) * (Real.pi : ℂ) ^ (s - 1)) * Complex.Gamma (1 - s) *
        Complex.sin ((Real.pi : ℂ) / 2 * s)
      = ((2 : ℂ) * (2 : ℂ) ^ (s - 1)) * (Real.pi : ℂ) ^ (s - 1) * Complex.Gamma (1 - s) *
          Complex.sin ((Real.pi : ℂ) / 2 * s) := by ring
    _ = (2 : ℂ) ^ s * (Real.pi : ℂ) ^ (s - 1) * Complex.Gamma (1 - s) *
          Complex.sin ((Real.pi : ℂ) / 2 * s) := by rw [h2pow]

private lemma chiFactor_one_sub (s : ℂ) :
    PaperLib.RiemannZeta.chiFactor (1 - s) =
      (2 : ℂ) ^ (1 - s) * (Real.pi : ℂ) ^ (-s) * Complex.Gamma s *
        Complex.sin ((Real.pi : ℂ) / 2 * (1 - s)) := by
  rw [chiFactor_eq_asymmetric]
  ring_nf

/-- Asymmetric functional equation `ζ(s) = ζ(1 - s) * PaperLib.RiemannZeta.chiFactor s` away from
the poles `s = 0` and `s = 1, 2, 3, …`. -/
theorem riemannZeta_eq_riemannZeta_one_sub_mul_chiFactor {s : ℂ}
    (hs0 : s ≠ 0) (hs1 : ∀ n : ℕ, s ≠ (n : ℂ) + 1) :
    riemannZeta s = riemannZeta (1 - s) * PaperLib.RiemannZeta.chiFactor s := by
  have hw0 : ∀ n : ℕ, 1 - s ≠ -(n : ℂ) := fun n h ↦ hs1 n (by linear_combination -h)
  have hw1 : 1 - s ≠ 1 := fun h ↦ hs0 (by linear_combination -h)
  have hfe := riemannZeta_one_sub hw0 hw1
  rw [sub_sub_cancel, neg_sub] at hfe
  have hdef : PaperLib.RiemannZeta.chiFactor s =
      (2 : ℂ) * (2 * (Real.pi : ℂ)) ^ (-(1 - s)) * Complex.Gamma (1 - s) *
        Complex.cos ((Real.pi : ℂ) * (1 - s) / 2) := rfl
  rw [hfe, hdef]
  ring_nf

/-- Symmetric digamma form of the functional equation for `(ζ'/ζ)(s)`. -/
theorem logDeriv_riemannZeta_eq_neg_logDeriv_one_sub_add_digamma
    {s : ℂ} (hs : ∀ n : ℤ, s ≠ n) (hζ : riemannZeta s ≠ 0) :
    logDeriv riemannZeta s =
      -logDeriv riemannZeta (1 - s) + Real.log Real.pi -
        (1 / 2 : ℂ) * Complex.digamma (s / 2) -
        (1 / 2 : ℂ) * Complex.digamma ((1 - s) / 2) := by
  have hld := logDeriv_riemannZeta_one_sub hs hζ
  have h2m : ∀ m : ℕ, 2 * (s / 2) ≠ -(m : ℂ) := by
    intro m hm
    rw [mul_div_cancel₀ _ two_ne_zero] at hm
    exact hs (-m) (by simpa using hm)
  have hdup := Complex.digamma_two_mul h2m
  rw [mul_div_cancel₀ _ two_ne_zero] at hdup
  have h1m : ∀ n : ℤ, (1 - s) / 2 ≠ n := fun n hn ↦
    hs (1 - 2 * n) (by push_cast; linear_combination -2 * hn)
  have hrefl := Complex.digamma_one_sub h1m
  have hhalf : s / 2 + 1 / 2 = 1 - (1 - s) / 2 := by ring
  have hcot : Complex.cot ((Real.pi : ℂ) * ((1 - s) / 2)) =
      Complex.tan ((Real.pi : ℂ) * s / 2) := by
    rw [show (Real.pi : ℂ) * ((1 - s) / 2) = (Real.pi : ℂ) / 2 - (Real.pi : ℂ) * s / 2 by ring,
      Complex.cot_eq_cos_div_sin, Complex.cos_pi_div_two_sub, Complex.sin_pi_div_two_sub,
      Complex.tan_eq_sin_div_cos]
  have hlog : Complex.log (2 * (Real.pi : ℂ)) = Complex.log 2 + (Real.log Real.pi : ℂ) := by
    have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [h2, ← Complex.ofReal_mul, ← Complex.ofReal_log (by positivity),
      ← Complex.ofReal_log (by norm_num),
      Real.log_mul two_ne_zero Real.pi_ne_zero, Complex.ofReal_add]
  rw [hhalf, hrefl, hcot] at hdup
  linear_combination hld - hdup + hlog

/-! ### 2. Stirling asymptotic expansion of `χ(1 - σ + it)` -/

private lemma abs_arctan_sub_self_le (x : ℝ) :
    |Real.arctan x - x| ≤ 3 * |x| ^ 3 := by
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.arctan - id) (f' := fun u : ℝ ↦ (1 + u ^ 2)⁻¹ - 1) (C := |x| ^ 2)
    (fun t _ ↦ by
      simpa [one_div] using ((Real.hasDerivAt_arctan t).sub (hasDerivAt_id t)).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [Real.norm_eq_abs, show (1 + t ^ 2)⁻¹ - 1 = -(t ^ 2 / (1 + t ^ 2)) by field_simp; ring,
        abs_neg, abs_of_nonneg (by positivity)]
      have ht_le : |t| ≤ |x| := by
        rcases mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
        · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
      calc t ^ 2 / (1 + t ^ 2) ≤ t ^ 2 / 1 :=
            div_le_div_of_nonneg_left (sq_nonneg t) zero_lt_one (by linarith [sq_nonneg t])
        _ = |t| ^ 2 := by rw [div_one, sq_abs]
        _ ≤ |x| ^ 2 := pow_le_pow_left₀ (abs_nonneg t) ht_le 2)
    (convex_uIcc 0 x) right_mem_uIcc left_mem_uIcc
  simp only [Pi.sub_apply, Real.arctan_zero, id_eq, sub_zero, Real.norm_eq_abs] at hmv
  rw [zero_sub, abs_neg, zero_sub, abs_neg] at hmv
  calc |Real.arctan x - x| ≤ |x| ^ 2 * |x| := hmv
    _ = |x| ^ 3 := by ring
    _ ≤ 3 * |x| ^ 3 := by linarith [pow_nonneg (abs_nonneg x) 3]

private lemma norm_ofReal_sub_mul_I {σ t : ℝ} (ht : 0 < t) :
    ‖(σ : ℂ) - (t : ℂ) * I‖ = t * Real.sqrt (1 + (σ / t) ^ 2) := by
  set s : ℂ := (σ : ℂ) - (t : ℂ) * I
  have hsq : ‖s‖ ^ 2 = (t * Real.sqrt (1 + (σ / t) ^ 2)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, Real.sq_sqrt (by positivity),
      show s.re = σ by simp [s], show s.im = -t by simp [s]]
    field_simp [ht.ne']; ring
  exact (sq_eq_sq₀ (norm_nonneg s) (by positivity)).mp hsq

private lemma arg_ofReal_sub_mul_I {σ t : ℝ} (ht : 0 < t) :
    ((σ : ℂ) - (t : ℂ) * I).arg = -(Real.pi / 2) + Real.arctan (σ / t) := by
  set s : ℂ := (σ : ℂ) - (t : ℂ) * I
  set θ : ℝ := -(Real.pi / 2) + Real.arctan (σ / t)
  have hs0 : s ≠ 0 := fun h ↦ ht.ne' (by simpa [s] using congrArg Complex.im h)
  have hnorm_eq : ‖s‖ = t * Real.sqrt (1 + (σ / t) ^ 2) := norm_ofReal_sub_mul_I ht
  have hsqrt_pos : 0 < Real.sqrt (1 + (σ / t) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hcos : Real.cos θ = s.re / ‖s‖ := by
    rw [show θ = Real.arctan (σ / t) - Real.pi / 2 by ring,
      Real.cos_sub_pi_div_two, Real.sin_arctan, hnorm_eq, show s.re = σ by simp [s]]
    field_simp [ht.ne', hsqrt_pos.ne']
  have hsin : Real.sin θ = s.im / ‖s‖ := by
    rw [show θ = -(Real.pi / 2 - Real.arctan (σ / t)) by ring,
      Real.sin_neg, Real.sin_pi_div_two_sub, Real.cos_arctan, hnorm_eq, show s.im = -t by simp [s]]
    field_simp [ht.ne', hsqrt_pos.ne']
  have hpolar : (‖s‖ : ℂ) * (Complex.cos θ + Complex.sin θ * I) = s := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext <;> simp [hcos, hsin, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hs0)]
  conv_lhs => rw [← hpolar]
  have hθ_mem : θ ∈ Ioc (-Real.pi) Real.pi := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hlo : -(Real.pi / 2) < Real.arctan (σ / t) := Real.neg_pi_div_two_lt_arctan (σ / t)
    have hhi : Real.arctan (σ / t) < Real.pi / 2 := Real.arctan_lt_pi_div_two (σ / t)
    dsimp [θ]
    exact ⟨by linarith, by linarith⟩
  exact Complex.arg_mul_cos_add_sin_mul_I (norm_pos_iff.mpr hs0) hθ_mem

private lemma abs_arg_ofReal_sub_mul_I_le {M σ t : ℝ} (hM : 3 ≤ M) (hσ : |σ| ≤ M) (ht : 1 ≤ t) :
    |((σ : ℂ) - (t : ℂ) * I).arg| ≤ Real.pi - 1 / (2 * M) := by
  have ht0 : 0 < t := by linarith
  have hM0 : 0 < M := by linarith
  rw [arg_ofReal_sub_mul_I ht0]
  have hdiv : |σ / t| ≤ M := by
    rw [abs_div, abs_of_pos ht0]; exact (div_le_self (abs_nonneg σ) ht).trans hσ
  have harctan_M : Real.arctan M ≤ Real.pi / 2 - 1 / (2 * M) := by
    set u : ℝ := 1 / (2 * M)
    have hu0 : 0 < u := by positivity
    have hu1 : u ≤ 1 / 6 := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    have htan : M ≤ Real.tan (Real.pi / 2 - u) := by
      rw [Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos, inv_div]
      have hsin : 0 < Real.sin u :=
        Real.sin_pos_of_pos_of_lt_pi hu0 (by linarith [Real.two_le_pi])
      have hcos : 1 / 2 ≤ Real.cos u := by nlinarith [Real.one_sub_sq_div_two_le_cos (x := u)]
      calc M = (1 / 2) / u := by dsimp [u]; field_simp
        _ ≤ Real.cos u / Real.sin u :=
          div_le_div₀ (by linarith) hcos hsin (Real.sin_le hu0.le)
    have hm := Real.arctan_mono htan
    rwa [Real.arctan_tan (by linarith [Real.two_le_pi]) (by linarith)] at hm
  have h1 := (Real.arctan_mono (abs_le.mp hdiv).2).trans harctan_M
  have h2 := Real.arctan_mono (abs_le.mp hdiv).1
  rw [Real.arctan_neg] at h2
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [abs_le]; constructor <;> linarith

private lemma sin_pi_div_two_mul_one_sub (s : ℂ) :
    Complex.sin ((Real.pi : ℂ) / 2 * (1 - s)) =
      (1 / 2 : ℂ) * Complex.exp (I * (Real.pi : ℂ) * s / 2) *
        (1 - Complex.exp (I * (Real.pi : ℂ) * (1 - s))) := by
  have he1 : Complex.exp ((Real.pi : ℂ) / 2 * (1 - s) * I) =
      I * Complex.exp (-I * (Real.pi : ℂ) * s / 2) := by
    rw [show (Real.pi : ℂ) / 2 * (1 - s) * I =
        (Real.pi : ℂ) / 2 * I + (-I * (Real.pi : ℂ) * s / 2) by ring,
      Complex.exp_add, Complex.exp_pi_div_two_mul_I]
  have he2 : Complex.exp (-((Real.pi : ℂ) / 2 * (1 - s)) * I) =
      -I * Complex.exp (I * (Real.pi : ℂ) * s / 2) := by
    rw [show -((Real.pi : ℂ) / 2 * (1 - s)) * I =
        -((Real.pi : ℂ) / 2 * I) + I * (Real.pi : ℂ) * s / 2 by ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  have he3 : Complex.exp (I * (Real.pi : ℂ) * (1 - s)) =
      -Complex.exp (-I * (Real.pi : ℂ) * s) := by
    rw [show I * (Real.pi : ℂ) * (1 - s) = (Real.pi : ℂ) * I + (-I * (Real.pi : ℂ) * s) by ring,
      Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have he4 : Complex.exp (I * (Real.pi : ℂ) * s / 2) * Complex.exp (-I * (Real.pi : ℂ) * s) =
      Complex.exp (-I * (Real.pi : ℂ) * s / 2) := by rw [← Complex.exp_add]; congr 1; ring
  rw [Complex.sin, he1, he2, he3]
  have hI : (1 / 2 : ℂ) * (Complex.exp (I * (Real.pi : ℂ) * s / 2) +
      Complex.exp (-I * (Real.pi : ℂ) * s / 2)) =
      (1 / 2 : ℂ) * Complex.exp (I * (Real.pi : ℂ) * s / 2) *
        (1 - -Complex.exp (-I * (Real.pi : ℂ) * s)) := by
    linear_combination (1 / 2 : ℂ) * he4.symm
  rw [← hI]
  field_simp [Complex.I_ne_zero]
  simp [Complex.I_sq]
  ring

private lemma norm_exp_sub_one_le {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) :
    ‖Complex.exp z - 1‖ ≤ Real.exp R * ‖z‖ := by
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Complex.exp) (f' := Complex.exp) (C := Real.exp R)
    (fun w _ ↦ (Complex.hasDerivAt_exp w).hasDerivWithinAt)
    (fun w hw ↦ by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ((Complex.re_le_norm w).trans ?_)
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
      rw [smul_zero, zero_add, norm_smul, Real.norm_of_nonneg hb]
      nlinarith [norm_nonneg z])
    (convex_segment (0 : ℂ) z) (left_mem_segment ℝ 0 z) (right_mem_segment ℝ 0 z)
  simpa [dist_eq_norm] using hmv

private lemma chiFactor_one_sub_sub_main_bound {M : ℝ} (hM : 3 ≤ M) :
    ∃ C > 0, ∀ (σ t : ℝ), |σ| ≤ M → 1 ≤ t →
      ‖PaperLib.RiemannZeta.chiFactor ((1 - σ : ℝ) + (t : ℂ) * I) -
          Complex.exp ((Real.pi : ℂ) * I / 4) *
            Complex.exp (-(t : ℂ) * I *
              Complex.log (|t| / (2 * Real.pi * Real.exp 1))) *
            ((|t| / (2 * Real.pi) : ℝ) : ℂ) ^ ((σ - 1 / 2 : ℝ) : ℂ)‖ ≤
        C * (|t| / (2 * Real.pi)) ^ (σ - 1 / 2) * t⁻¹ := by
  have hM0 : 0 < M := by linarith
  set δ : ℝ := 1 / (2 * M)
  have hδ : 0 < δ := by positivity
  have hδπ : δ < Real.pi := by
    have : δ ≤ 1 / 6 := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    linarith [Real.two_le_pi]
  have hcos_pos : 0 < 1 - Real.cos δ := by
    have hcos_eq : 1 - Real.cos δ = 2 * Real.sin (δ / 2) ^ 2 := by
      have h := Real.sin_sq_eq_half_sub (δ / 2)
      ring_nf at h ⊢
      linarith
    rw [hcos_eq]
    have hsin : 0 < Real.sin (δ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
    positivity
  set C_stirling : ℝ := 2 / (1 - Real.cos δ) ^ 3
  set C_log : ℝ := (M + 1) * M ^ 2 + (M + 1) * M + M ^ 2 + 3 * M ^ 3
  set C_exp : ℝ := Real.exp (C_log + C_stirling) * (C_log + C_stirling)
  refine ⟨max 1 (2 * C_exp + Real.exp (-Real.pi)), by positivity, fun σ t hσ ht ↦ ?_⟩
  have ht0 : 0 < t := by linarith
  have habs_t : |t| = t := abs_of_pos ht0
  set s : ℂ := (σ : ℂ) - (t : ℂ) * I
  have hs_arg : |s.arg| ≤ Real.pi - δ := abs_arg_ofReal_sub_mul_I_le hM hσ ht
  have hs0 : s ≠ 0 := fun h ↦ ht0.ne' (by simpa [s] using congrArg Complex.im h)
  have hs_slit : s ∈ slitPlane := Complex.mem_slitPlane_of_abs_arg_le hδ hs_arg hs0
  have hnorm_s : t ≤ ‖s‖ := by
    rw [norm_ofReal_sub_mul_I ht0]
    exact le_mul_of_one_le_right ht0.le (Real.one_le_sqrt.mpr (by linarith [sq_nonneg (σ / t)]))
  set L₁ : ℂ := (-s) * Complex.log 2 + (-s) * Complex.log Real.pi +
    I * (Real.pi : ℂ) * s / 2 +
    ((s - 1 / 2) * Complex.log s - s + (Real.log (2 * Real.pi) / 2 : ℝ))
  set L₂ : ℂ := (Real.pi : ℂ) * I / 4 +
    (-(t : ℂ) * I * Complex.log (|t| / (2 * Real.pi * Real.exp 1))) +
    ((σ - 1 / 2 : ℝ) : ℂ) * Complex.log (|t| / (2 * Real.pi))
  set E_stirl : ℂ := TauCeti.logGamma s -
    ((s - 1 / 2) * Complex.log s - s + (Real.log (2 * Real.pi) / 2 : ℝ))
  set Δ : ℂ := (L₁ - L₂) + E_stirl
  set w : ℂ := Complex.exp (I * (Real.pi : ℂ) * (1 - s))
  set Main : ℂ := Complex.exp ((Real.pi : ℂ) * I / 4) *
    Complex.exp (-(t : ℂ) * I * Complex.log (|t| / (2 * Real.pi * Real.exp 1))) *
    ((|t| / (2 * Real.pi) : ℝ) : ℂ) ^ ((σ - 1 / 2 : ℝ) : ℂ)
  have hMain_eq : Main = Complex.exp L₂ := by
    dsimp [Main, L₂]
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)),
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hchi_eq :
      PaperLib.RiemannZeta.chiFactor ((1 - σ : ℝ) + (t : ℂ) * I) =
        Main * Complex.exp Δ * (1 - w) := by
    rw [show ((1 - σ : ℝ) : ℂ) + (t : ℂ) * I = 1 - s by simp only [s, ofReal_sub, ofReal_one]; ring,
      chiFactor_one_sub, sin_pi_div_two_mul_one_sub, ← TauCeti.exp_logGamma hs_slit, hMain_eq]
    have h2 : (2 : ℂ) ^ (1 - s) * (1 / 2 : ℂ) = (2 : ℂ) ^ (-s) := by
      rw [show 1 - s = (-s) + 1 by ring,
        Complex.cpow_add (-s) 1 (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_one]; ring
    rw [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)] at h2
    rw [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
      show TauCeti.logGamma s = ((s - 1 / 2) * Complex.log s - s +
        (Real.log (2 * Real.pi) / 2 : ℝ)) + E_stirl by dsimp [E_stirl]; ring]
    calc Complex.exp (Complex.log 2 * (1 - s)) * Complex.exp (Complex.log Real.pi * (-s)) *
            Complex.exp (((s - 1 / 2) * Complex.log s - s +
              (Real.log (2 * Real.pi) / 2 : ℝ)) + E_stirl) *
            ((1 / 2 : ℂ) * Complex.exp (I * (Real.pi : ℂ) * s / 2) * (1 - w))
        = (Complex.exp (Complex.log 2 * (1 - s)) * (1 / 2 : ℂ)) *
            Complex.exp (Complex.log Real.pi * (-s)) *
            Complex.exp (((s - 1 / 2) * Complex.log s - s +
              (Real.log (2 * Real.pi) / 2 : ℝ)) + E_stirl) *
            Complex.exp (I * (Real.pi : ℂ) * s / 2) * (1 - w) := by ring
      _ = Complex.exp (L₂ + Δ) * (1 - w) := by
            rw [h2, Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0),
              ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
            congr 2; dsimp [Δ, L₁]; ring
      _ = Complex.exp L₂ * Complex.exp Δ * (1 - w) := by rw [Complex.exp_add]
  have hlog_s : Complex.log s =
      ((Real.log t + (1 / 2) * Real.log (1 + (σ / t) ^ 2) : ℝ) : ℂ) +
        ((-(Real.pi / 2) + Real.arctan (σ / t) : ℝ) : ℂ) * I := by
    rw [← Complex.re_add_im (Complex.log s), Complex.log_re, Complex.log_im,
      norm_ofReal_sub_mul_I ht0, arg_ofReal_sub_mul_I ht0,
      Real.log_mul ht0.ne' (Real.sqrt_ne_zero'.mpr (by positivity)), Real.log_sqrt (by positivity)]
    push_cast; ring
  have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  have hL_diff : L₁ - L₂ =
      (((σ - 1 / 2) * ((1 / 2) * Real.log (1 + (σ / t) ^ 2)) : ℝ) : ℂ) +
        (((σ - 1 / 2) * Real.arctan (σ / t) : ℝ) : ℂ) * I -
        ((t * ((1 / 2) * Real.log (1 + (σ / t) ^ 2)) : ℝ) : ℂ) * I +
        ((t * Real.arctan (σ / t) - σ : ℝ) : ℂ) := by
    have hlog_t1 : Complex.log (((|t| : ℝ) : ℂ) / (2 * (Real.pi : ℂ))) =
        (Real.log t : ℂ) - Complex.log 2 - Complex.log Real.pi := by
      rw [show (((|t| : ℝ) : ℂ) / (2 * (Real.pi : ℂ))) = ((t / (2 * Real.pi) : ℝ) : ℂ) by
          rw [habs_t]; push_cast; rfl,
        ← Complex.ofReal_log (by positivity), Real.log_div ht0.ne' (by positivity),
        Real.log_mul two_ne_zero Real.pi_ne_zero, h2, ← Complex.ofReal_log (by norm_num),
        ← Complex.ofReal_log Real.pi_pos.le]; push_cast; ring
    have hlog_t2 : Complex.log (((|t| : ℝ) : ℂ) / (2 * (Real.pi : ℂ) * (Real.exp 1 : ℂ))) =
        (Real.log t : ℂ) - Complex.log 2 - Complex.log Real.pi - 1 := by
      rw [show (((|t| : ℝ) : ℂ) / (2 * (Real.pi : ℂ) * (Real.exp 1 : ℂ))) =
          ((t / (2 * Real.pi * Real.exp 1) : ℝ) : ℂ) by rw [habs_t]; push_cast; rfl,
        ← Complex.ofReal_log (by positivity), Real.log_div ht0.ne' (by positivity),
        Real.log_mul (by positivity) (Real.exp_pos 1).ne',
        Real.log_mul two_ne_zero Real.pi_ne_zero, Real.log_exp, h2,
        ← Complex.ofReal_log (by norm_num), ← Complex.ofReal_log Real.pi_pos.le]; push_cast; ring
    have hlog2π : ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) =
        (Complex.log 2 + Complex.log Real.pi) / 2 := by
      rw [Real.log_mul two_ne_zero Real.pi_ne_zero]; push_cast
      rw [h2, ← Complex.ofReal_log (by norm_num), ← Complex.ofReal_log Real.pi_pos.le]
    dsimp [L₁, L₂, s]; rw [hlog_s, hlog_t1, hlog_t2, hlog2π]; push_cast
    apply Complex.ext <;> simp <;> ring
  have hlog1p : 0 ≤ Real.log (1 + (σ / t) ^ 2) ∧ Real.log (1 + (σ / t) ^ 2) ≤ (σ / t) ^ 2 :=
    ⟨Real.log_nonneg (by linarith [sq_nonneg (σ / t)]),
      by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (σ / t) ^ 2)]⟩
  have hinv2 : (t ^ 2)⁻¹ ≤ t⁻¹ := by rw [inv_le_inv₀ (by positivity) ht0]; nlinarith
  have hσ2 : σ ^ 2 ≤ M ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hM0.le])
  have hL_norm : ‖L₁ - L₂‖ ≤ C_log * t⁻¹ := by
    rw [hL_diff]
    have hσ_bd : |σ - 1 / 2| ≤ M + 1 := by rw [abs_le] at hσ ⊢; constructor <;> linarith
    have hsq_bd : (1 / 2) * Real.log (1 + (σ / t) ^ 2) ≤ M ^ 2 * t⁻¹ := by
      have : (σ / t) ^ 2 ≤ M ^ 2 * t⁻¹ := by
        rw [div_pow, div_eq_mul_inv]; nlinarith [show 0 ≤ (t ^ 2)⁻¹ by positivity]
      linarith [hlog1p.2]
    have h1 : ‖(((σ - 1 / 2) * ((1 / 2) * Real.log (1 + (σ / t) ^ 2)) : ℝ) : ℂ)‖ ≤
        (M + 1) * M ^ 2 * t⁻¹ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mul_nonneg (by norm_num) hlog1p.1), mul_assoc]
      exact mul_le_mul hσ_bd hsq_bd (mul_nonneg (by norm_num) hlog1p.1) (by linarith)
    have harc : |Real.arctan (σ / t)| ≤ M * t⁻¹ := by
      have h1' : |Real.arctan (σ / t)| ≤ |σ / t| := by
        rcases le_total 0 (σ / t) with hd | hd
        · rw [abs_of_nonneg (Real.arctan_zero ▸ Real.arctan_mono hd), abs_of_nonneg hd]
          exact Real.arctan_le_self hd
        · rw [abs_of_nonpos (Real.arctan_zero ▸ Real.arctan_mono hd), abs_of_nonpos hd]
          have hneg := Real.arctan_le_self (neg_nonneg.mpr hd)
          rw [Real.arctan_neg] at hneg
          linarith
      rw [abs_div, abs_of_pos ht0, div_eq_mul_inv] at h1'
      exact h1'.trans (mul_le_mul_of_nonneg_right hσ (inv_nonneg.mpr ht0.le))
    have h2' : ‖(((σ - 1 / 2) * Real.arctan (σ / t) : ℝ) : ℂ) * I‖ ≤ (M + 1) * M * t⁻¹ := by
      rw [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      nlinarith [abs_nonneg (σ - 1 / 2), abs_nonneg (Real.arctan (σ / t))]
    have h3 : ‖((t * ((1 / 2) * Real.log (1 + (σ / t) ^ 2)) : ℝ) : ℂ) * I‖ ≤ M ^ 2 * t⁻¹ := by
      rw [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos ht0, abs_of_nonneg (by linarith [hlog1p.1])]
      have h4 : t * ((1 / 2) * (σ / t) ^ 2) = (1 / 2) * σ ^ 2 * t⁻¹ := by field_simp [ht0.ne']
      nlinarith [hlog1p.2, inv_nonneg.mpr ht0.le]
    have h4 : ‖((t * Real.arctan (σ / t) - σ : ℝ) : ℂ)‖ ≤ 3 * M ^ 3 * t⁻¹ := by
      rw [Complex.norm_real, Real.norm_eq_abs,
        show t * Real.arctan (σ / t) - σ = t * (Real.arctan (σ / t) - σ / t) by
          field_simp [ht0.ne'], abs_mul, abs_of_pos ht0]
      have h3' := abs_arctan_sub_self_le (σ / t)
      rw [abs_div, abs_of_pos ht0] at h3'
      have hcube : |σ| ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (abs_nonneg σ) hσ 3
      calc t * |Real.arctan (σ / t) - σ / t|
          ≤ t * (3 * (|σ| / t) ^ 3) := mul_le_mul_of_nonneg_left h3' ht0.le
        _ = 3 * |σ| ^ 3 * (t ^ 2)⁻¹ := by field_simp [ht0.ne']
        _ ≤ 3 * M ^ 3 * t⁻¹ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcube (by norm_num)) hinv2
            (by positivity) (by positivity)
    have ht1 := norm_add_le (((σ - 1 / 2) * ((1 / 2) * Real.log (1 + (σ / t) ^ 2)) : ℝ) +
      (((σ - 1 / 2) * Real.arctan (σ / t) : ℝ) : ℂ) * I -
      ((t * ((1 / 2) * Real.log (1 + (σ / t) ^ 2)) : ℝ) : ℂ) * I)
      ((t * Real.arctan (σ / t) - σ : ℝ) : ℂ)
    have ht2 := norm_sub_le (((σ - 1 / 2) * ((1 / 2) * Real.log (1 + (σ / t) ^ 2)) : ℝ) +
      (((σ - 1 / 2) * Real.arctan (σ / t) : ℝ) : ℂ) * I)
      (((t * ((1 / 2) * Real.log (1 + (σ / t) ^ 2)) : ℝ) : ℂ) * I)
    have ht3 := norm_add_le (((σ - 1 / 2) * ((1 / 2) * Real.log (1 + (σ / t) ^ 2)) : ℝ) : ℂ)
      ((((σ - 1 / 2) * Real.arctan (σ / t) : ℝ) : ℂ) * I)
    dsimp [C_log]; linarith
  have hE_norm : ‖E_stirl‖ ≤ C_stirling * t⁻¹ := by
    have h1 := TauCeti.norm_logGamma_sub_stirling_le hδ hδπ hs_arg hs0
    have h2' : (1 - Real.cos δ) ^ 3 * t ≤ (1 - Real.cos δ) ^ 3 * ‖s‖ :=
      mul_le_mul_of_nonneg_left hnorm_s (pow_nonneg hcos_pos.le 3)
    calc ‖E_stirl‖ ≤ 2 / ((1 - Real.cos δ) ^ 3 * ‖s‖) := h1
      _ ≤ 2 / ((1 - Real.cos δ) ^ 3 * t) :=
        div_le_div_of_nonneg_left zero_le_two (by positivity) h2'
      _ = C_stirling * t⁻¹ := by dsimp [C_stirling]; field_simp
  have hΔ_norm : ‖Δ‖ ≤ (C_log + C_stirling) * t⁻¹ := by
    have := norm_add_le (L₁ - L₂) E_stirl
    linarith [show C_log * t⁻¹ + C_stirling * t⁻¹ = (C_log + C_stirling) * t⁻¹ by ring]
  have hexpΔ : ‖Complex.exp Δ - 1‖ ≤ C_exp * t⁻¹ := by
    have hΔ_le : ‖Δ‖ ≤ C_log + C_stirling := by
      nlinarith [inv_le_one_of_one_le₀ ht, show 0 ≤ C_log + C_stirling by positivity]
    calc ‖Complex.exp Δ - 1‖ ≤ Real.exp (C_log + C_stirling) * ‖Δ‖ := norm_exp_sub_one_le hΔ_le
      _ ≤ Real.exp (C_log + C_stirling) * ((C_log + C_stirling) * t⁻¹) :=
          mul_le_mul_of_nonneg_left hΔ_norm (Real.exp_pos _).le
      _ = C_exp * t⁻¹ := by dsimp [C_exp]; ring
  have hw_norm : ‖w‖ ≤ Real.exp (-Real.pi) * t⁻¹ := by
    rw [Complex.norm_exp, show (I * (Real.pi : ℂ) * (1 - s)).re = -Real.pi * t by simp [s],
      show Real.exp (-Real.pi * t) = Real.exp (-Real.pi) * Real.exp (-Real.pi * (t - 1)) by
        rw [← Real.exp_add]; congr 1; ring]
    have hexp_inv : Real.exp (-Real.pi * (t - 1)) ≤ t⁻¹ := by
      rw [show -Real.pi * (t - 1) = -(Real.pi * (t - 1)) by ring, Real.exp_neg]
      refine inv_anti₀ ht0 ?_
      nlinarith [Real.add_one_le_exp (Real.pi * (t - 1)), Real.two_le_pi]
    exact mul_le_mul_of_nonneg_left hexp_inv (Real.exp_pos _).le
  have hw_le1 : ‖w‖ ≤ 1 := by
    have hexp1 : Real.exp (-Real.pi) ≤ 1 :=
      (Real.exp_le_one_iff (x := -Real.pi)).mpr (by linarith [Real.pi_pos])
    nlinarith [inv_le_one_of_one_le₀ ht, inv_nonneg.mpr ht0.le]
  have hMain_norm : ‖Main‖ = (|t| / (2 * Real.pi)) ^ (σ - 1 / 2) := by
    dsimp [Main]
    have hre2 : (-(t : ℂ) * I * Complex.log (((|t| : ℝ) : ℂ) /
        (2 * (Real.pi : ℂ) * (Real.exp 1 : ℂ)))).re = 0 := by
      rw [show (((|t| : ℝ) : ℂ) / (2 * (Real.pi : ℂ) * (Real.exp 1 : ℂ))) =
          ((t / (2 * Real.pi * Real.exp 1) : ℝ) : ℂ) by rw [habs_t]; push_cast; rfl,
        ← Complex.ofReal_log (by positivity)]; simp
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp,
      show ((Real.pi : ℂ) * I / 4).re = 0 by simp, hre2, Real.exp_zero,
      mul_one, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]; simp
  rw [hchi_eq, show Main * Complex.exp Δ * (1 - w) - Main =
    Main * ((Complex.exp Δ - 1) * (1 - w) - w) by ring, norm_mul, hMain_norm]
  have h1w : ‖1 - w‖ ≤ 2 := by
    have := norm_sub_le (1 : ℂ) w; rw [norm_one] at this; linarith
  have hbracket : ‖(Complex.exp Δ - 1) * (1 - w) - w‖ ≤
      (2 * C_exp + Real.exp (-Real.pi)) * t⁻¹ := by
    have := (norm_sub_le ((Complex.exp Δ - 1) * (1 - w)) w).trans (by rw [norm_mul])
    nlinarith [norm_nonneg (Complex.exp Δ - 1)]
  have hrpow_nn : 0 ≤ (|t| / (2 * Real.pi)) ^ (σ - 1 / 2) := Real.rpow_nonneg (by positivity) _
  have hC_le : 2 * C_exp + Real.exp (-Real.pi) ≤ max 1 (2 * C_exp + Real.exp (-Real.pi)) :=
    le_max_right _ _
  calc (|t| / (2 * Real.pi)) ^ (σ - 1 / 2) * ‖(Complex.exp Δ - 1) * (1 - w) - w‖
      ≤ (|t| / (2 * Real.pi)) ^ (σ - 1 / 2) * ((2 * C_exp + Real.exp (-Real.pi)) * t⁻¹) :=
        mul_le_mul_of_nonneg_left hbracket hrpow_nn
    _ ≤ (|t| / (2 * Real.pi)) ^ (σ - 1 / 2) *
          (max 1 (2 * C_exp + Real.exp (-Real.pi)) * t⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC_le (inv_nonneg.mpr ht0.le))
          hrpow_nn
    _ = max 1 (2 * C_exp + Real.exp (-Real.pi)) *
          (|t| / (2 * Real.pi)) ^ (σ - 1 / 2) * t⁻¹ := by ring

/-- Uniform Stirling asymptotic expansion for `PaperLib.RiemannZeta.chiFactor (1 - σ + it)` on
horizontal strips `a ≤ σ ≤ b` for `t ≥ 1`. -/
theorem chiFactor_one_sub_add_mul_I_asymptotic (a b : ℝ) :
    ∃ C > 0, ∀ (σ t : ℝ), a ≤ σ → σ ≤ b → 1 ≤ t →
      ‖PaperLib.RiemannZeta.chiFactor ((1 - σ : ℝ) + (t : ℂ) * Complex.I) -
          Complex.exp ((Real.pi : ℂ) * Complex.I / 4) *
            Complex.exp (-(t : ℂ) * Complex.I *
              Complex.log (|t| / (2 * Real.pi * Real.exp 1))) *
            ((|t| / (2 * Real.pi) : ℝ) : ℂ) ^ ((σ - 1 / 2 : ℝ) : ℂ)‖ ≤
        C * (|t| / (2 * Real.pi)) ^ (σ - 1 / 2) * t⁻¹ := by
  set M : ℝ := max 3 (max |a| |b|)
  obtain ⟨C, hC, hbound⟩ := chiFactor_one_sub_sub_main_bound (le_max_left 3 (max |a| |b|))
  refine ⟨C, hC, fun σ t ha hb ht ↦ hbound σ t ?_ ht⟩
  have hσ : |σ| ≤ max |a| |b| := by
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
      by linarith [le_abs_self b, le_max_right |a| |b|]⟩
  exact hσ.trans (le_max_right 3 _)

end Papers.arxiv_2405_11084
