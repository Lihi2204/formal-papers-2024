module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Jawecki, "On the restriction to
   unitarity for rational approximations to the exponential function", arXiv:2410.06903v1,
   https://arxiv.org/abs/2410.06903v1. Original paper copyright (c) 2024 Tobias Jawecki, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2410_06903.Existence

import PaperLib.NumericalAnalysis.Approximation.Equioscillation.Alternation
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Unitary Sub-Threshold Error Bound, Smooth Phase Lift, and Tangent Alternation

Sub-threshold error bound $E_{n,\omega}^u < 2$, smooth phase lift $g$ of unitary rational
approximants, tangent-space surjectivity, and phase-error alternation for unitary best
approximants on $\omega \in (0, (n + 1)\pi)$, formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_06903.unitaryError_lt_two_of_lt`: sub-threshold strict upper bound
  $E_{n,\omega}^u < 2$ for $\omega \in (0, (n + 1)\pi)$.
* `Papers.arxiv_2410_06903.exists_smooth_phase_and_alternation_of_isUnitaryBestApproximant`:
  smooth phase lift, rational derivative representation, and phase-perturbation alternation of any
  unitary best approximant for $\omega \in (0, (n + 1)\pi)$.

## Source correspondence

`unitarityrestriction.tex`:
* Section 3 (`\label{eq:equialpha}`, lines 226–236): `unitaryError_lt_two_of_lt`,
  `exists_smooth_phase_and_alternation_of_isUnitaryBestApproximant`.
-/

public section

open scoped Polynomial Topology

namespace Papers.arxiv_2410_06903

/-! ### Trigonometric, Cayley-phase, and `arctan` estimates -/

private lemma continuousOn_ratEval_sub_expScaled {r : RatFunc ℂ}
    (hp : IsPoleFreeOn r imagUnitIcc) (ω : ℝ) :
    ContinuousOn (fun x : ℝ ↦ ratEval r (Complex.I * (x : ℂ)) - expScaled ω (Complex.I * (x : ℂ)))
      (Set.Icc (-1 : ℝ) 1) := by
  have hexp : ContinuousOn (expScaled ω) imagUnitIcc := by
    rw [show expScaled ω = fun z : ℂ ↦ Complex.exp ((ω : ℂ) * z) from funext (expScaled_apply ω)]
    exact (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  exact (hp.continuousOn_ratEval.sub hexp).comp
    (continuous_const.mul Complex.continuous_ofReal).continuousOn
    fun x hx ↦ mem_imagUnitIcc_iff.mpr ⟨x, hx, rfl⟩

private lemma norm_exp_I_sub_exp_I (θ₁ θ₂ : ℝ) :
    ‖Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ))‖ =
      2 * |Real.sin ((θ₁ - θ₂) / 2)| := by
  set s : ℝ := (θ₁ + θ₂) / 2
  set d : ℝ := (θ₁ - θ₂) / 2
  rw [show Complex.I * (θ₁ : ℂ) = (s : ℂ) * Complex.I + (d : ℂ) * Complex.I by
      dsimp [s, d]; push_cast; ring,
    show Complex.I * (θ₂ : ℂ) = (s : ℂ) * Complex.I + ((-d : ℝ) : ℂ) * Complex.I by
      dsimp [s, d]; push_cast; ring,
    Complex.exp_add, Complex.exp_add, ← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I,
    one_mul, Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  rw [show ((Real.cos d : ℂ) + (Real.sin d : ℂ) * Complex.I) -
      ((Real.cos d : ℂ) + -(Real.sin d : ℂ) * Complex.I) =
      (2 : ℂ) * (Real.sin d : ℂ) * Complex.I by ring,
    norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
    mul_one]

private lemma abs_sin_half_eq_sin_abs_half {t : ℝ} (ht : |t| ≤ Real.pi) :
    |Real.sin (t / 2)| = Real.sin (|t| / 2) := by
  have hnn : 0 ≤ Real.sin (|t| / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  rcases le_total 0 t with h0 | h0
  · rw [abs_of_nonneg h0, abs_of_nonneg (by rwa [abs_of_nonneg h0] at hnn)]
  · rw [abs_of_nonpos h0, show t / 2 = -(-t / 2) by ring, Real.sin_neg, abs_neg,
      abs_of_nonneg (by rwa [abs_of_nonpos h0] at hnn)]

private lemma norm_exp_I_sub_eq_two_sin {θ₁ θ₂ : ℝ} (h : |θ₁ - θ₂| ≤ Real.pi) :
    ‖Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ))‖ =
      2 * Real.sin (|θ₁ - θ₂| / 2) := by
  rw [norm_exp_I_sub_exp_I, abs_sin_half_eq_sin_abs_half h]

private lemma two_sin_half_strictMonoOn :
    StrictMonoOn (fun t : ℝ ↦ 2 * Real.sin (t / 2)) (Set.Icc 0 Real.pi) := by
  intro a ha b hb hab
  have hlt : Real.sin (a / 2) < Real.sin (b / 2) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [ha.1, Real.pi_pos])
      (by linarith [hb.2]) (by linarith)
  linarith

private lemma imagUniformNorm_le_two_sin_of_phase_le {r : RatFunc ℂ}
    (hpf : IsPoleFreeOn r imagUnitIcc) {ω B : ℝ} {g : ℝ → ℝ} (hB0 : 0 ≤ B) (hBpi : B ≤ Real.pi)
    (hrat : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ratEval r (Complex.I * (x : ℂ)) = Complex.exp (Complex.I * (g x : ℂ)))
    (hbound : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |g x - ω * x| ≤ B) :
    imagUniformNorm (fun z ↦ ratEval r z - expScaled ω z) ≤ 2 * Real.sin (B / 2) := by
  rw [imagUniformNorm_le_iff (continuousOn_ratEval_sub_expScaled hpf ω)]
  intro x hx
  have hbx : |g x - ω * x| ≤ B := hbound x hx
  rw [hrat x hx, show expScaled ω (Complex.I * (x : ℂ)) =
    Complex.exp (Complex.I * ((ω * x : ℝ) : ℂ)) by rw [expScaled_imag]; push_cast; ring_nf,
    norm_exp_I_sub_eq_two_sin (hbx.trans hBpi)]
  exact two_sin_half_strictMonoOn.monotoneOn ⟨abs_nonneg _, hbx.trans hBpi⟩ ⟨hB0, hBpi⟩ hbx

private lemma cayley_unitary_eq_exp_two_arctan {a d : ℝ} (ha : a ≠ 0) :
    ((a : ℂ) + Complex.I * (d : ℂ)) / ((a : ℂ) - Complex.I * (d : ℂ)) =
      Complex.exp (Complex.I * ((2 * Real.arctan (d / a) : ℝ) : ℂ)) := by
  set θ := Real.arctan (d / a)
  set c := Real.cos θ
  set s := Real.sin θ
  have hc_pos : 0 < c := Real.cos_arctan_pos (d / a)
  have htan : s / c = d / a := by rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
  have hrel : a * s = d * c := by have := (div_eq_div_iff hc_pos.ne' ha).mp htan; linarith
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hden_ne : (a : ℂ) - Complex.I * (d : ℂ) ≠ 0 := fun h0 ↦
    ha (by simpa using congrArg Complex.re h0)
  have hexp_θ : Complex.exp (Complex.I * (θ : ℂ)) = (c : ℂ) + Complex.I * (s : ℂ) := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      mul_comm _ Complex.I]
  have hexp_2θ : Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) =
      ((c : ℂ) + Complex.I * (s : ℂ)) ^ 2 := by
    rw [show Complex.I * ((2 * θ : ℝ) : ℂ) = Complex.I * (θ : ℂ) + Complex.I * (θ : ℂ) by
      push_cast; ring, Complex.exp_add, hexp_θ, sq]
  rw [hexp_2θ, div_eq_iff hden_ne]
  apply Complex.ext <;> simp [sq]
  · linear_combination -a * hcs + 2 * s * hrel
  · linear_combination -d * hcs - 2 * c * hrel

private lemma linear_factor_paraConj_div_imag {a b : ℝ} (ha : a ≠ 0) (x : ℝ) :
    (paraConj (Polynomial.X - Polynomial.C ((a : ℂ) + Complex.I * (b : ℂ)))).eval
        (Complex.I * (x : ℂ)) /
      (Polynomial.X - Polynomial.C ((a : ℂ) + Complex.I * (b : ℂ))).eval
        (Complex.I * (x : ℂ)) =
      Complex.exp (Complex.I * ((2 * Real.arctan ((x - b) / a) : ℝ) : ℂ)) ∧
    (Polynomial.X - Polynomial.C ((a : ℂ) + Complex.I * (b : ℂ))).eval
        (Complex.I * (x : ℂ)) ≠ 0 := by
  have hev : (Polynomial.X - Polynomial.C ((a : ℂ) + Complex.I * (b : ℂ))).eval
      (Complex.I * (x : ℂ)) = -((a : ℂ) - Complex.I * ((x - b : ℝ) : ℂ)) := by
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; push_cast; ring
  have hne : (Polynomial.X - Polynomial.C ((a : ℂ) + Complex.I * (b : ℂ))).eval
      (Complex.I * (x : ℂ)) ≠ 0 := by
    rw [hev, neg_ne_zero]; exact fun h0 ↦ ha (by simpa using congrArg Complex.re h0)
  refine ⟨?_, hne⟩
  rw [eval_paraConj_imag, hev, star_neg, neg_div_neg_eq]
  have hstar : star ((a : ℂ) - Complex.I * ((x - b : ℝ) : ℂ)) =
      (a : ℂ) + Complex.I * ((x - b : ℝ) : ℂ) := by simp [RCLike.star_def, Complex.conj_I]
  rw [hstar]; exact cayley_unitary_eq_exp_two_arctan ha

private lemma paraConj_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) :
    paraConj (∏ i ∈ s, f i) = ∏ i ∈ s, paraConj (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.prod_cons, paraConj_mul, ih, Finset.prod_cons]

private lemma arctan_le_self_of_nonneg {t : ℝ} (ht : 0 ≤ t) : Real.arctan t ≤ t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp
  · obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope Real.arctan
      (fun y ↦ (1 + y ^ 2)⁻¹) hpos Real.continuous_arctan.continuousOn
      fun y _ ↦ Real.hasDerivAt_arctan' y
    rw [Real.arctan_zero, sub_zero, sub_zero, eq_div_iff hpos.ne'] at hc
    have hle : (1 + c ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    nlinarith

private lemma half_mul_le_arctan_of_mem_Icc {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t / 2 ≤ Real.arctan t := by
  rcases eq_or_lt_of_le ht0 with rfl | hpos
  · simp
  · obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope Real.arctan
      (fun y ↦ (1 + y ^ 2)⁻¹) hpos Real.continuous_arctan.continuousOn
      fun y _ ↦ Real.hasDerivAt_arctan' y
    rw [Real.arctan_zero, sub_zero, sub_zero, eq_div_iff hpos.ne'] at hc
    have hc2 : 1 + c ^ 2 ≤ 2 := by nlinarith [hc_mem.1, hc_mem.2]
    have hinv := mul_inv_cancel₀ (show (1 + c ^ 2) ≠ 0 by positivity)
    have hnn : 0 ≤ (1 + c ^ 2)⁻¹ := by positivity
    nlinarith

private lemma abs_arctan_sub_le_sq (y : ℝ) : |Real.arctan y - y| ≤ y ^ 2 := by
  wlog hy : 0 ≤ y generalizing y
  · have h := this (-y) (by linarith)
    rwa [Real.arctan_neg, show -Real.arctan y - -y = -(Real.arctan y - y) by ring, abs_neg,
      even_two.neg_pow] at h
  rcases eq_or_lt_of_le hy with rfl | hpos
  · simp
  · obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope (fun t ↦ Real.arctan t - t)
      (fun t ↦ (1 + t ^ 2)⁻¹ - 1) hpos
      (Real.continuous_arctan.sub continuous_id).continuousOn
      fun t _ ↦ (Real.hasDerivAt_arctan' t).sub (hasDerivAt_id t)
    simp only [Real.arctan_zero, sub_zero] at hc
    rw [eq_div_iff hpos.ne'] at hc
    have hd : |(1 + c ^ 2)⁻¹ - 1| ≤ y := by
      rw [show (1 + c ^ 2)⁻¹ - 1 = -(c ^ 2 / (1 + c ^ 2)) by field_simp; ring, abs_neg,
        abs_of_nonneg (by positivity)]
      have hle1 : c ^ 2 / (1 + c ^ 2) ≤ c := by
        rw [div_le_iff₀ (by positivity)]; nlinarith [hc_mem.1, sq_nonneg (c - 1), sq_nonneg c]
      linarith [hc_mem.2]
    rw [← hc, abs_mul, abs_of_pos hpos]; nlinarith

/-! ### Sub-threshold bound $E_{n,\omega}^u < 2$ for $\omega \in (0, (n + 1)\pi)$ -/

private lemma abs_two_arctan_sub_mul_le {ω ε u : ℝ} (hω : 0 < ω) (hε : 0 < ε)
    (hε1 : ε ≤ Real.pi / (2 * ω)) (hε2 : 2 * Real.sqrt (ω * ε) ≤ Real.pi / 2)
    (hu : |u| ≤ Real.pi / ω) :
    |2 * Real.arctan (u / ε) - ω * u| ≤ Real.pi - 2 * Real.sqrt (ω * ε) := by
  wlog hu0 : 0 ≤ u generalizing u
  · have h := this (u := -u) (by rwa [abs_neg]) (by linarith)
    rwa [neg_div, Real.arctan_neg, show 2 * -Real.arctan (u / ε) - ω * -u =
      -(2 * Real.arctan (u / ε) - ω * u) by ring, abs_neg] at h
  rw [abs_of_nonneg hu0] at hu
  have hωu_le : ω * u ≤ Real.pi := by rwa [le_div_iff₀ hω, mul_comm] at hu
  rcases eq_or_lt_of_le hu0 with rfl | hupos
  · simp only [zero_div, Real.arctan_zero, mul_zero, sub_self, abs_zero]; linarith [Real.pi_pos]
  · have hlow : -(Real.pi - 2 * Real.sqrt (ω * ε)) ≤ 2 * Real.arctan (u / ε) - ω * u := by
      suffices -(Real.pi / 2) ≤ 2 * Real.arctan (u / ε) - ω * u by linarith
      by_cases hmid : u < Real.pi / (2 * ω)
      · have := (lt_div_iff₀ (mul_pos two_pos hω)).mp hmid
        linarith [Real.arctan_pos.mpr (div_pos hupos hε)]
      · push Not at hmid
        have hat1 : Real.pi / 4 ≤ Real.arctan (u / ε) := by
          rw [← Real.arctan_one]; exact Real.arctan_mono ((one_le_div hε).mpr (hε1.trans hmid))
        linarith
    have hhigh : 2 * Real.arctan (u / ε) - ω * u ≤ Real.pi - 2 * Real.sqrt (ω * ε) := by
      by_cases hue : u ≤ ε
      · have hat_le : Real.arctan (u / ε) ≤ Real.pi / 4 := by
          rw [← Real.arctan_one]; exact Real.arctan_mono ((div_le_one hε).mpr hue)
        linarith [mul_pos hω hupos]
      · push Not at hue
        have hinv := Real.arctan_inv_of_pos (div_pos hupos hε)
        rw [inv_div] at hinv
        have hge := half_mul_le_arctan_of_mem_Icc (by positivity) ((div_le_one hupos).mpr hue.le)
        have hsq : 0 ≤ (Real.sqrt (ε / u) - Real.sqrt (ω * u)) ^ 2 := sq_nonneg _
        have hexp : (Real.sqrt (ε / u) - Real.sqrt (ω * u)) ^ 2 =
            ε / u + ω * u - 2 * Real.sqrt (ω * ε) := by
          rw [sub_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
            mul_assoc 2, ← Real.sqrt_mul (by positivity),
            show (ε / u) * (ω * u) = ω * ε by field_simp [hupos.ne']]
          ring
        linarith
    exact abs_le.mpr ⟨hlow, hhigh⟩

private lemma sum_two_arctan_large {ι : Type*} (S : Finset ι) {ω ε : ℝ} (hω0 : 0 < ω)
    (hε : 0 < ε) (f : ι → ℝ) (hf : ∀ k ∈ S, Real.pi / ω ≤ f k) :
    (∀ k ∈ S, 0 < 2 * Real.arctan (ε / f k)) ∧
    0 ≤ ∑ k ∈ S, 2 * Real.arctan (ε / f k) ∧
    (∑ k ∈ S, 2 * Real.arctan (ε / f k)) ≤ (S.card : ℝ) * (2 * ω / Real.pi * ε) ∧
    (∑ k ∈ S, 2 * Real.arctan (f k / ε)) =
      (S.card : ℝ) * Real.pi - ∑ k ∈ S, 2 * Real.arctan (ε / f k) ∧
    (∑ k ∈ S, 2 * Real.arctan (-f k / ε)) =
      -(S.card : ℝ) * Real.pi + ∑ k ∈ S, 2 * Real.arctan (ε / f k) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpos : ∀ k ∈ S, 0 < 2 * Real.arctan (ε / f k) := fun k hk ↦ by
    have hfk : 0 < f k := lt_of_lt_of_le (div_pos hpi hω0) (hf k hk)
    linarith [Real.arctan_pos.mpr (div_pos hε hfk)]
  have hub : ∀ k ∈ S, 2 * Real.arctan (ε / f k) ≤ 2 * ω / Real.pi * ε := fun k hk ↦ by
    have hfk : 0 < f k := lt_of_lt_of_le (div_pos hpi hω0) (hf k hk)
    have h1 := arctan_le_self_of_nonneg (div_nonneg hε.le hfk.le)
    have h2 := div_le_div_of_nonneg_left hε.le (div_pos hpi hω0) (hf k hk)
    have h3 : 2 * (ε / (Real.pi / ω)) = 2 * ω / Real.pi * ε := by field_simp [hpi.ne', hω0.ne']
    linarith
  have hpos_sum : (∑ k ∈ S, 2 * Real.arctan (f k / ε)) =
      (S.card : ℝ) * Real.pi - ∑ k ∈ S, 2 * Real.arctan (ε / f k) := by
    rw [Finset.sum_congr rfl fun k hk ↦ show 2 * Real.arctan (f k / ε) =
      Real.pi - 2 * Real.arctan (ε / f k) by
      have hinv := Real.arctan_inv_of_pos
        (div_pos (lt_of_lt_of_le (div_pos hpi hω0) (hf k hk)) hε)
      rw [inv_div] at hinv; linarith, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  refine ⟨hpos, Finset.sum_nonneg fun k hk ↦ (hpos k hk).le,
    (Finset.sum_le_sum hub).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]), hpos_sum, ?_⟩
  rw [Finset.sum_congr rfl fun k _ ↦ show 2 * Real.arctan (-f k / ε) =
    -(2 * Real.arctan (f k / ε)) by rw [neg_div, Real.arctan_neg]; ring,
    Finset.sum_neg_distrib, hpos_sum]
  ring

private lemma exists_trial_unitary_lt_two {n m : ℕ} {ω : ℝ} (hω0 : 0 < ω) (hm_pos : 0 < m)
    (hm_le_n : m ≤ n) (hm_pi_le : (m : ℝ) * Real.pi ≤ ω)
    (hω_lt_m : ω < ((m : ℝ) + 1) * Real.pi) :
    unitaryError n ω < 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set gap : ℝ := Real.pi - (ω - (m : ℝ) * Real.pi)
  have hgap_pos : 0 < gap := by dsimp [gap]; linarith
  set K : ℝ := 2 * (m : ℝ) * ω / Real.pi
  have hK_pos : 0 < K := by dsimp [K]; positivity
  set ε : ℝ := min (min (Real.pi / (2 * ω)) (Real.pi ^ 2 / (16 * ω)))
    (min (gap / (2 * K)) (Real.pi ^ 2 / (4 * (m : ℝ) ^ 2 * ω)))
  have hε_pos : 0 < ε :=
    lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))
  have hε1 : ε ≤ Real.pi / (2 * ω) := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : 2 * Real.sqrt (ω * ε) ≤ Real.pi / 2 := by
    have h : ε ≤ Real.pi ^ 2 / (16 * ω) := (min_le_left _ _).trans (min_le_right _ _)
    have hle : ω * ε ≤ (Real.pi / 4) ^ 2 := by
      have := mul_le_mul_of_nonneg_left h hω0.le
      have hsimp : ω * (Real.pi ^ 2 / (16 * ω)) = (Real.pi / 4) ^ 2 := by
        field_simp [hω0.ne']; ring
      linarith
    have hsq := Real.sqrt_le_sqrt hle
    rw [Real.sqrt_sq (by positivity)] at hsq; linarith
  have hKε_gap : K * ε < gap := by
    have h : ε ≤ gap / (2 * K) := (min_le_right _ _).trans (min_le_left _ _)
    have := mul_le_mul_of_nonneg_left h hK_pos.le
    have hsimp : K * (gap / (2 * K)) = gap / 2 := by field_simp [hK_pos.ne']
    linarith
  have hKε_sqrt : K * ε < 2 * Real.sqrt (ω * ε) := by
    have h : ε ≤ Real.pi ^ 2 / (4 * (m : ℝ) ^ 2 * ω) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have hsq_le : K ^ 2 * ε ≤ ω := by
      dsimp [K]
      have := mul_le_mul_of_nonneg_left h (sq_nonneg (2 * (m : ℝ) * ω / Real.pi))
      have hsimp : (2 * (m : ℝ) * ω / Real.pi) ^ 2 *
          (Real.pi ^ 2 / (4 * (m : ℝ) ^ 2 * ω)) = ω := by
        field_simp [hpi.ne', hm_ne, hω0.ne']; ring
      linarith
    have hprod : (K * ε) ^ 2 < (2 * Real.sqrt (ω * ε)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; nlinarith [mul_pos hω0 hε_pos]
    nlinarith [Real.sqrt_nonneg (ω * ε)]
  set b : Fin m → ℝ := fun k ↦ (2 * (k : ℝ) + 1 - (m : ℝ)) * Real.pi / ω
  set p : ℂ[X] := ∏ k : Fin m, (Polynomial.X - Polynomial.C ((ε : ℂ) + Complex.I * (b k : ℂ)))
  have hp_monic : p.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hp_deg : p.natDegree ≤ n := by
    have hdeg_eq : p.natDegree = m := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]
    omega
  set r : RatFunc ℂ :=
    algebraMap ℂ[X] (RatFunc ℂ) (paraConj p) / algebraMap ℂ[X] (RatFunc ℂ) p
  have hr_mem : r ∈ unitaryApproxClass n :=
    paraConj_div_mem_unitaryApproxClass hp_deg hp_monic.ne_zero
  set g : ℝ → ℝ := fun x ↦ ∑ k : Fin m, 2 * Real.arctan ((x - b k) / ε)
  have hrat_eq : ∀ x : ℝ, ratEval r (Complex.I * (x : ℂ)) =
      Complex.exp (Complex.I * (g x : ℂ)) := fun x ↦ by
    have hfac := fun k : Fin m ↦ linear_factor_paraConj_div_imag hε_pos.ne' (b := b k) x
    have hp_ne : p.eval (Complex.I * (x : ℂ)) ≠ 0 := by
      rw [Polynomial.eval_prod]; exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ (hfac k).2
    rw [ratEval_div_algebraMap_of_eval_ne_zero hp_ne, paraConj_finset_prod,
      Polynomial.eval_prod, Polynomial.eval_prod, ← Finset.prod_div_distrib,
      Finset.prod_congr rfl fun k _ ↦ (hfac k).1, ← Complex.exp_sum]
    congr 1; dsimp [g]; push_cast; rw [Finset.mul_sum]
  have hg_lt_pi : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |g x - ω * x| < Real.pi := by
    intro x hx
    set c_pt : ℕ → ℝ := fun j ↦ (2 * (j : ℝ) - (m : ℝ)) * Real.pi / ω
    by_cases hleft : x ≤ c_pt 0
    · have hdist : ∀ k ∈ (Finset.univ : Finset (Fin m)), Real.pi / ω ≤ b k - x := fun k _ ↦ by
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hbc : Real.pi / ω ≤ b k - c_pt 0 := by
          dsimp [b, c_pt]; simp only [Nat.cast_zero, mul_zero, zero_sub]
          rw [← sub_div, div_le_div_iff_of_pos_right hω0]; nlinarith
        linarith
      obtain ⟨hpos_t, -, hub_t, -, hneg_eq⟩ := sum_two_arctan_large Finset.univ hω0 hε_pos
        (fun k ↦ b k - x) hdist
      have hg_eq : g x = -(m : ℝ) * Real.pi + ∑ k : Fin m, 2 * Real.arctan (ε / (b k - x)) := by
        rw [show g x = ∑ k : Fin m, 2 * Real.arctan (-(b k - x) / ε) from
          Finset.sum_congr rfl fun k _ ↦ by rw [show (x - b k) / ε = -(b k - x) / ε by ring],
          hneg_eq, Finset.card_univ, Fintype.card_fin]
      have hE_pos : 0 < ∑ k : Fin m, 2 * Real.arctan (ε / (b k - x)) :=
        Finset.sum_pos hpos_t (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm_pos⟩⟩)
      have hE_le : (∑ k : Fin m, 2 * Real.arctan (ε / (b k - x))) ≤ K * ε :=
        hub_t.trans_eq (by simp [K]; ring)
      have hωx1 : -(m : ℝ) * Real.pi - ω * x ≥ 0 := by
        have := mul_le_mul_of_nonneg_left hleft hω0.le
        have hc0 : ω * c_pt 0 = -(m : ℝ) * Real.pi := by
          dsimp [c_pt]; simp only [Nat.cast_zero, mul_zero, zero_sub]; field_simp [hω0.ne']
        linarith
      rw [hg_eq, abs_lt]; exact ⟨by linarith, by dsimp [gap] at hKε_gap; nlinarith [hx.1]⟩
    · by_cases hright : c_pt m ≤ x
      · have hdist : ∀ k ∈ (Finset.univ : Finset (Fin m)), Real.pi / ω ≤ x - b k := fun k _ ↦ by
          have hlt_m : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast k.isLt
          have hbc : Real.pi / ω ≤ c_pt m - b k := by
            dsimp [b, c_pt]; rw [← sub_div, div_le_div_iff_of_pos_right hω0]; nlinarith
          linarith
        obtain ⟨hpos_t, -, hub_t, hpos_eq, -⟩ := sum_two_arctan_large Finset.univ hω0 hε_pos
          (fun k ↦ x - b k) hdist
        have hg_eq : g x = (m : ℝ) * Real.pi - ∑ k : Fin m, 2 * Real.arctan (ε / (x - b k)) := by
          simpa [g] using hpos_eq
        have hE_pos : 0 < ∑ k : Fin m, 2 * Real.arctan (ε / (x - b k)) :=
          Finset.sum_pos hpos_t (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm_pos⟩⟩)
        have hE_le : (∑ k : Fin m, 2 * Real.arctan (ε / (x - b k))) ≤ K * ε :=
          hub_t.trans_eq (by simp [K]; ring)
        have hωx1 : (m : ℝ) * Real.pi - ω * x ≤ 0 := by
          have := mul_le_mul_of_nonneg_left hright hω0.le
          have hcm : ω * c_pt m = (m : ℝ) * Real.pi := by dsimp [c_pt]; field_simp [hω0.ne']; ring
          linarith
        rw [hg_eq, abs_lt]; exact ⟨by dsimp [gap] at hKε_gap; nlinarith [hx.2], by linarith⟩
      · push Not at hleft hright
        set t_idx : ℝ := (ω * x / Real.pi + (m : ℝ)) / 2
        have ht_pos : 0 < t_idx := by
          dsimp [c_pt] at hleft; simp only [Nat.cast_zero, mul_zero, zero_sub] at hleft
          have h1 : -(m : ℝ) * Real.pi < ω * x := by have := (div_lt_iff₀ hω0).mp hleft; linarith
          have h2 : -(m : ℝ) < ω * x / Real.pi := (lt_div_iff₀ hpi).mpr h1
          dsimp [t_idx]; linarith
        have ht_lt_m : t_idx < (m : ℝ) := by
          dsimp [c_pt] at hright
          have h1 : ω * x < (m : ℝ) * Real.pi := by have := (lt_div_iff₀ hω0).mp hright; linarith
          have h2 : ω * x / Real.pi < (m : ℝ) := (div_lt_iff₀ hpi).mpr h1
          dsimp [t_idx]; linarith
        set j_nat : ℕ := ⌊t_idx⌋₊
        have hj_lt_m : j_nat < m := (Nat.floor_lt ht_pos.le).mpr ht_lt_m
        let j : Fin m := ⟨j_nat, hj_lt_m⟩
        have hx_ge_cj : c_pt j_nat ≤ x := by
          have hj_le : (j_nat : ℝ) ≤ t_idx := Nat.floor_le ht_pos.le
          dsimp [t_idx] at hj_le
          have h1 : (2 * (j_nat : ℝ) - (m : ℝ)) * Real.pi ≤ ω * x := by
            have := (le_div_iff₀ hpi).mp
              (show 2 * (j_nat : ℝ) - (m : ℝ) ≤ ω * x / Real.pi by linarith)
            linarith
          dsimp [c_pt]; rwa [div_le_iff₀ hω0, mul_comm x]
        have hx_le_cj1 : x ≤ c_pt (j_nat + 1) := by
          have hlt1 : t_idx < (j_nat : ℝ) + 1 := Nat.lt_floor_add_one t_idx
          dsimp [t_idx] at hlt1
          have h1 : ω * x ≤ (2 * ((j_nat + 1 : ℕ) : ℝ) - (m : ℝ)) * Real.pi := by
            push_cast
            have := (div_le_iff₀ hpi).mp
              (show ω * x / Real.pi ≤ 2 * ((j_nat : ℝ) + 1) - (m : ℝ) by linarith)
            linarith
          dsimp [c_pt]; rwa [le_div_iff₀ hω0, mul_comm x]
        have hu_le : |x - b j| ≤ Real.pi / ω := by
          have h1 : c_pt j_nat = b j - Real.pi / ω := by
            dsimp [c_pt, b, j]; field_simp [hω0.ne']; ring
          have h2 : c_pt (j_nat + 1) = b j + Real.pi / ω := by
            dsimp [c_pt, b, j]; push_cast; field_simp [hω0.ne']; ring
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        let S_lt : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ (k : ℕ) < j_nat
        let S_gt : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ j_nat < (k : ℕ)
        have hdisj_S : Disjoint S_lt S_gt := by
          rw [Finset.disjoint_filter]; intro k _ h1 h2; omega
        have hunion_S : S_lt ∪ S_gt = Finset.univ.erase j := by
          ext k
          simp only [S_lt, S_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_erase, and_true]
          exact ⟨by rintro (h1 | h2) rfl <;> exact lt_irrefl j_nat ‹_›,
            fun hne ↦ lt_or_gt_of_ne fun heq ↦ hne (Fin.ext heq)⟩
        have hcard_lt : S_lt.card = j_nat := by
          have heq : S_lt = Finset.univ.map (Fin.castLEEmb hj_lt_m.le) := by
            ext k; simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_map, Fin.castLEEmb_apply]
            exact ⟨fun hk ↦ ⟨⟨k.1, hk⟩, rfl⟩, by rintro ⟨i, rfl⟩; exact i.2⟩
          rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
        have hcard_gt : S_gt.card = m - 1 - j_nat := by
          have hc := congrArg Finset.card hunion_S
          rw [Finset.card_union_of_disjoint hdisj_S,
            Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
            hcard_lt] at hc
          omega
        have hdist_lt : ∀ k ∈ S_lt, Real.pi / ω ≤ x - b k := fun k hk ↦ by
          have hk_r : (k : ℝ) + 1 ≤ (j_nat : ℝ) := by
            exact_mod_cast (show (k : ℕ) + 1 ≤ j_nat from (Finset.mem_filter.mp hk).2)
          have hbc : Real.pi / ω ≤ c_pt j_nat - b k := by
            dsimp [b, c_pt]; rw [← sub_div, div_le_div_iff_of_pos_right hω0]; nlinarith
          linarith
        have hdist_gt : ∀ k ∈ S_gt, Real.pi / ω ≤ b k - x := fun k hk ↦ by
          have hk_r : (j_nat : ℝ) + 1 ≤ (k : ℝ) := by
            exact_mod_cast (show j_nat + 1 ≤ (k : ℕ) from (Finset.mem_filter.mp hk).2)
          have hbc : Real.pi / ω ≤ b k - c_pt (j_nat + 1) := by
            dsimp [b, c_pt]; push_cast; rw [← sub_div, div_le_div_iff_of_pos_right hω0]; nlinarith
          linarith
        obtain ⟨-, h2, hub2, hsum_lt, -⟩ := sum_two_arctan_large S_lt hω0 hε_pos
          (fun k ↦ x - b k) hdist_lt
        obtain ⟨-, h1, hub1, -, hsum_gt0⟩ := sum_two_arctan_large S_gt hω0 hε_pos
          (fun k ↦ b k - x) hdist_gt
        have hsum_gt : (∑ k ∈ S_gt, 2 * Real.arctan ((x - b k) / ε)) =
            -(S_gt.card : ℝ) * Real.pi + ∑ k ∈ S_gt, 2 * Real.arctan (ε / (b k - x)) := by
          rw [Finset.sum_congr rfl fun k _ ↦ by
            rw [show (x - b k) / ε = -(b k - x) / ε by ring], hsum_gt0]
        have hg_split : g x = 2 * Real.arctan ((x - b j) / ε) +
            (∑ k ∈ S_lt, 2 * Real.arctan ((x - b k) / ε)) +
            (∑ k ∈ S_gt, 2 * Real.arctan ((x - b k) / ε)) := by
          dsimp [g]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← hunion_S,
            Finset.sum_union hdisj_S, add_assoc]
        have hstep : ((S_lt.card : ℝ) - (S_gt.card : ℝ)) * Real.pi = ω * b j := by
          rw [hcard_lt, hcard_gt, Nat.cast_sub (by omega), Nat.cast_sub hm_pos, Nat.cast_one]
          dsimp [b, j]; field_simp [hω0.ne']; ring
        set R_err := (∑ k ∈ S_gt, 2 * Real.arctan (ε / (b k - x))) -
          (∑ k ∈ S_lt, 2 * Real.arctan (ε / (x - b k)))
        have hg_diff : g x - ω * x =
            (2 * Real.arctan ((x - b j) / ε) - ω * (x - b j)) + R_err := by
          rw [hg_split, hsum_lt, hsum_gt]; dsimp [R_err]; linarith [hstep]
        have hR_abs : |R_err| ≤ K * ε := by
          have hcards : (S_gt.card : ℝ) + (S_lt.card : ℝ) ≤ (m : ℝ) := by
            rw [hcard_gt, hcard_lt]; exact_mod_cast (show m - 1 - j_nat + j_nat ≤ m by omega)
          have hmul := mul_le_mul_of_nonneg_right hcards (by positivity : 0 ≤ 2 * ω / Real.pi * ε)
          have hK_eq : (m : ℝ) * (2 * ω / Real.pi * ε) = K * ε := by dsimp [K]; ring
          dsimp [R_err]; exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hmain := abs_two_arctan_sub_mul_le hω0 hε_pos hε1 hε2 hu_le
        rw [hg_diff]
        linarith [abs_add_le (2 * Real.arctan ((x - b j) / ε) - ω * (x - b j)) R_err]
  have hg_cont : Continuous (fun x : ℝ ↦ |g x - ω * x|) :=
    (((ContDiff.sum fun k _ ↦ contDiff_const.mul
      (Real.contDiff_arctan.comp ((contDiff_id.sub contDiff_const).div_const _))) :
      ContDiff ℝ ⊤ g).continuous.sub (continuous_const.mul continuous_id)).abs
  obtain ⟨x_max, hx_max_mem, hx_max⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)) hg_cont.continuousOn
  set α_ε := |g x_max - ω * x_max|
  have hα_lt_pi : α_ε < Real.pi := hg_lt_pi x_max hx_max_mem
  have herr_le : unitaryError n ω ≤ 2 * Real.sin (α_ε / 2) :=
    (unitaryError_le_of_mem hr_mem).trans
      (imagUniformNorm_le_two_sin_of_phase_le
        (isPoleFreeOn_imagUnitIcc_of_mem_unitaryApproxClass hr_mem) (abs_nonneg _) hα_lt_pi.le
        (fun x _ ↦ hrat_eq x) hx_max)
  have hsin_lt : Real.sin (α_ε / 2) < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [abs_nonneg (g x_max - ω * x_max)])
      le_rfl (by linarith)
  linarith

/-- Sub-threshold strict upper bound $E_{n,\omega}^u < 2$ for every frequency
$\omega \in (0, (n + 1)\pi)$. -/
theorem unitaryError_lt_two_of_lt (n : ℕ) {ω : ℝ} (hω0 : 0 < ω)
    (hω : ω < ((n : ℝ) + 1) * Real.pi) :
    unitaryError n ω < 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set m : ℕ := ⌊ω / Real.pi⌋₊
  have hm_pi_le : (m : ℝ) * Real.pi ≤ ω := (le_div_iff₀ hpi).mp (Nat.floor_le (by positivity))
  have hω_lt_m : ω < ((m : ℝ) + 1) * Real.pi :=
    (div_lt_iff₀ hpi).mp (Nat.lt_floor_add_one (ω / Real.pi))
  have hm_le_n : m ≤ n := Nat.le_of_lt_succ ((Nat.floor_lt (by positivity)).mpr
    (by push_cast; exact (div_lt_iff₀ hpi).mpr hω))
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · rw [hm0, Nat.cast_zero, zero_add, one_mul] at hω_lt_m
    have hle : unitaryError n ω ≤ 2 * Real.sin (ω / 2) :=
      (unitaryError_le_of_mem (one_mem_unitaryApproxClass n)).trans
        (imagUniformNorm_le_two_sin_of_phase_le (isPoleFreeOn_one imagUnitIcc)
          (g := fun _ ↦ 0) hω0.le hω_lt_m.le (fun _ _ ↦ by simp) fun x hx ↦ by
            rw [zero_sub, abs_neg, abs_mul, abs_of_pos hω0]; nlinarith [abs_le.mpr hx])
    have hsin_lt : Real.sin (ω / 2) < 1 := by
      rw [← Real.sin_pi_div_two]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl (by linarith)
    linarith
  · exact exists_trial_unitary_lt_two hω0 hm_pos hm_le_n hm_pi_le hω_lt_m

/-! ### Smooth phase lift for unitary rational functions with error $< 2$ -/

private lemma exists_prod_X_sub_C_of_ne_zero :
    ∀ (m : ℕ) (p : ℂ[X]), p.natDegree = m → p ≠ 0 →
      ∃ (c : ℂ) (z : Fin m → ℂ), c ≠ 0 ∧
        p = Polynomial.C c * ∏ k : Fin m, (Polynomial.X - Polynomial.C (z k)) := by
  intro m
  induction m with
  | zero =>
    intro p hm hp0
    obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hm
    exact ⟨c, Fin.elim0, fun h0 ↦ hp0 (by simp [h0]), by simp⟩
  | succ m ih =>
    intro p hm hp0
    have hdeg_ne : p.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hp0, hm]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    obtain ⟨z₀, hz₀⟩ := IsAlgClosed.exists_root p hdeg_ne
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hz₀
    have hq0 : q ≠ 0 := fun h0 ↦ hp0 (by rw [hq, h0, mul_zero])
    have hq_deg : q.natDegree = m := by
      have hmul := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero z₀) hq0
      rw [← hq, hm, Polynomial.natDegree_X_sub_C] at hmul; omega
    obtain ⟨c, z', hc, hq_eq⟩ := ih q hq_deg hq0
    refine ⟨c, Fin.cons z₀ z', hc, ?_⟩
    rw [Fin.prod_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]; rw [hq, hq_eq]; ring

private lemma exists_smooth_phase_of_paraConj {ω : ℝ} {p : ℂ[X]} (hp0 : p ≠ 0)
    (hp_imag : ∀ x : ℝ, p.eval (Complex.I * (x : ℂ)) ≠ 0) {r : RatFunc ℂ}
    (hr_eq : r = algebraMap ℂ[X] (RatFunc ℂ) (paraConj p) / algebraMap ℂ[X] (RatFunc ℂ) p)
    (herr_lt : imagUniformNorm (fun z ↦ ratEval r z - expScaled ω z) < 2) :
    ∃ (g : ℝ → ℝ) (a b : Fin p.natDegree → ℝ),
      ContDiff ℝ ⊤ g ∧ (∀ k, a k ≠ 0) ∧
      (∀ x : ℝ, ratEval r (Complex.I * (x : ℂ)) = Complex.exp (Complex.I * (g x : ℂ))) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |g x - ω * x| < Real.pi) ∧
      (∀ x : ℝ, deriv g x = ∑ k : Fin p.natDegree, 2 * a k / (a k ^ 2 + (x - b k) ^ 2)) ∧
      imagUniformNorm (fun z ↦ ratEval r z - expScaled ω z) =
        2 * Real.sin ((sSup ((fun x : ℝ ↦ |g x - ω * x|) '' Set.Icc (-1 : ℝ) 1)) / 2) := by
  set m := p.natDegree
  obtain ⟨c, z, hc, hp_fac⟩ := exists_prod_X_sub_C_of_ne_zero m p rfl hp0
  set a : Fin m → ℝ := fun k ↦ (z k).re
  set b : Fin m → ℝ := fun k ↦ (z k).im
  have hz_eq : ∀ k : Fin m, (a k : ℂ) + Complex.I * (b k : ℂ) = z k := fun k ↦ by
    dsimp [a, b]; rw [mul_comm Complex.I, Complex.re_add_im]
  have ha_ne : ∀ k : Fin m, a k ≠ 0 := fun k hk0 ↦ by
    apply hp_imag (b k)
    rw [hp_fac, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ k) ?_)
    rw [← hz_eq k, hk0]; simp
  set u : ℂ := star c / c
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]; rw [norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hc)]
  set θ₀ : ℝ := Complex.arg u
  have hexp_θ₀ : Complex.exp (Complex.I * (θ₀ : ℂ)) = u := by
    rw [mul_comm Complex.I]; simpa [θ₀, hu_norm] using Complex.norm_mul_exp_arg_mul_I u
  set g₀ : ℝ → ℝ := fun x ↦ θ₀ + ∑ k : Fin m, 2 * Real.arctan ((x - b k) / a k)
  have hg₀_smooth : ContDiff ℝ ⊤ g₀ := contDiff_const.add (ContDiff.sum fun k _ ↦
    contDiff_const.mul (Real.contDiff_arctan.comp ((contDiff_id.sub contDiff_const).div_const _)))
  have hrat_g₀ : ∀ x : ℝ, ratEval r (Complex.I * (x : ℂ)) =
      Complex.exp (Complex.I * (g₀ x : ℂ)) := fun x ↦ by
    rw [hr_eq, ratEval_div_algebraMap_of_eval_ne_zero (hp_imag x),
      show paraConj p = Polynomial.C (star c) *
        ∏ k : Fin m, paraConj (Polynomial.X - Polynomial.C (z k)) by
        rw [hp_fac, paraConj_mul, paraConj_C, paraConj_finset_prod],
      hp_fac, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_prod, mul_div_mul_comm, show star c / c = u from rfl,
      ← hexp_θ₀, ← Finset.prod_div_distrib,
      Finset.prod_congr rfl fun k _ ↦ show
        (paraConj (Polynomial.X - Polynomial.C (z k))).eval (Complex.I * (x : ℂ)) /
          (Polynomial.X - Polynomial.C (z k)).eval (Complex.I * (x : ℂ)) =
        Complex.exp (Complex.I * ((2 * Real.arctan ((x - b k) / a k) : ℝ) : ℂ)) by
        rw [← hz_eq k]; exact (linear_factor_paraConj_div_imag (ha_ne k) x).1,
      ← Complex.exp_sum, ← Complex.exp_add]
    congr 1; dsimp [g₀]; push_cast; rw [mul_add, Finset.mul_sum]
  have hr_mem : r ∈ unitaryApproxClass m :=
    hr_eq ▸ paraConj_div_mem_unitaryApproxClass le_rfl hp0
  have hpf : IsPoleFreeOn r imagUnitIcc :=
    isPoleFreeOn_imagUnitIcc_of_mem_unitaryApproxClass hr_mem
  have hsin_lt_one : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Real.sin ((g₀ x - ω * x) / 2)| < 1 := by
    intro x hx
    have hle := (norm_le_imagUniformNorm (g := fun z ↦ ratEval r z - expScaled ω z)
      (continuousOn_ratEval_sub_expScaled hpf ω) hx).trans_lt herr_lt
    rw [hrat_g₀ x, show expScaled ω (Complex.I * (x : ℂ)) =
      Complex.exp (Complex.I * ((ω * x : ℝ) : ℂ)) by rw [expScaled_imag]; push_cast; ring_nf,
      norm_exp_I_sub_exp_I] at hle
    linarith
  set h : ℝ → ℝ := fun x ↦ (g₀ x - ω * x) / (2 * Real.pi) + 1 / 2
  have hh_cont : Continuous h :=
    ((hg₀_smooth.continuous.sub (continuous_const.mul continuous_id)).div_const _).add
      continuous_const
  have hh_no_int : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ k : ℤ, h x ≠ (k : ℝ) := fun x hx k hk_eq ↦ by
    have harg : (g₀ x - ω * x) / 2 = -(Real.pi / 2) + (k : ℝ) * Real.pi := by
      dsimp [h] at hk_eq
      have := (div_eq_iff (mul_pos two_pos Real.pi_pos).ne').mp
        (show (g₀ x - ω * x) / (2 * Real.pi) = (k : ℝ) - 1 / 2 by linarith)
      linarith
    refine (hsin_lt_one x hx).ne ?_
    rw [harg, Real.sin_add_int_mul_pi, Real.sin_neg, Real.sin_pi_div_two, abs_mul, abs_neg,
      abs_one, mul_one, abs_zpow, abs_neg, abs_one, one_zpow]
  set ℓ₀ : ℤ := ⌊h 0⌋
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h0_gt : (ℓ₀ : ℝ) < h 0 := lt_of_le_of_ne (Int.floor_le (h 0)) (hh_no_int 0 h0_mem ℓ₀).symm
  have h0_lt : h 0 < (ℓ₀ : ℝ) + 1 := Int.lt_floor_add_one (h 0)
  have hh_bounds : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (ℓ₀ : ℝ) < h x ∧ h x < (ℓ₀ : ℝ) + 1 := by
    intro x hx
    have hsub : Set.Icc (min 0 x) (max 0 x) ⊆ Set.Icc (-1 : ℝ) 1 := fun y hy ↦
      ⟨le_trans (le_min h0_mem.1 hx.1) hy.1, le_trans hy.2 (max_le h0_mem.2 hx.2)⟩
    constructor
    · by_contra hle; push Not at hle
      rcases le_total 0 x with h0x | hx0
      · obtain ⟨y, hy, hy_eq⟩ := intermediate_value_Icc' h0x hh_cont.continuousOn ⟨hle, h0_gt.le⟩
        exact hh_no_int y (hsub (by simpa [min_eq_left h0x, max_eq_right h0x] using hy)) ℓ₀ hy_eq
      · obtain ⟨y, hy, hy_eq⟩ := intermediate_value_Icc hx0 hh_cont.continuousOn ⟨hle, h0_gt.le⟩
        exact hh_no_int y (hsub (by simpa [min_eq_right hx0, max_eq_left hx0] using hy)) ℓ₀ hy_eq
    · by_contra hge; push Not at hge
      have hcast1 : (ℓ₀ : ℝ) + 1 = ((ℓ₀ + 1 : ℤ) : ℝ) := by push_cast; ring
      rcases le_total 0 x with h0x | hx0
      · obtain ⟨y, hy, hy_eq⟩ := intermediate_value_Icc h0x hh_cont.continuousOn ⟨h0_lt.le, hge⟩
        exact hh_no_int y (hsub (by simpa [min_eq_left h0x, max_eq_right h0x] using hy))
          (ℓ₀ + 1) (hy_eq.trans hcast1)
      · obtain ⟨y, hy, hy_eq⟩ := intermediate_value_Icc' hx0 hh_cont.continuousOn ⟨h0_lt.le, hge⟩
        exact hh_no_int y (hsub (by simpa [min_eq_right hx0, max_eq_left hx0] using hy))
          (ℓ₀ + 1) (hy_eq.trans hcast1)
  set g : ℝ → ℝ := fun x ↦ g₀ x - 2 * Real.pi * (ℓ₀ : ℝ)
  have hg_smooth : ContDiff ℝ ⊤ g := hg₀_smooth.sub contDiff_const
  have hrat_g : ∀ x : ℝ, ratEval r (Complex.I * (x : ℂ)) =
      Complex.exp (Complex.I * (g x : ℂ)) := fun x ↦ by
    rw [hrat_g₀ x, show Complex.I * (g x : ℂ) =
      Complex.I * (g₀ x : ℂ) + ((-ℓ₀ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
      dsimp [g]; push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hg_lt_pi : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |g x - ω * x| < Real.pi := by
    intro x hx; obtain ⟨h1, h2⟩ := hh_bounds x hx; dsimp [h] at h1 h2
    have hpi2 : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
    have hl := (lt_div_iff₀ hpi2).mp
      (show (ℓ₀ : ℝ) - 1 / 2 < (g₀ x - ω * x) / (2 * Real.pi) by linarith)
    have hu := (div_lt_iff₀ hpi2).mp
      (show (g₀ x - ω * x) / (2 * Real.pi) < (ℓ₀ : ℝ) + 1 / 2 by linarith)
    exact abs_lt.mpr ⟨by dsimp [g]; linarith, by dsimp [g]; linarith⟩
  have hg_deriv : ∀ x : ℝ, deriv g x = ∑ k : Fin m, 2 * a k / (a k ^ 2 + (x - b k) ^ 2) :=
    fun x ↦ by
    have hsum_deriv : HasDerivAt (fun x ↦ ∑ k : Fin m, 2 * Real.arctan ((x - b k) / a k))
        (∑ k : Fin m, 2 * a k / (a k ^ 2 + (x - b k) ^ 2)) x := by
      refine HasDerivAt.fun_sum fun k _ ↦ ?_
      have hlin : HasDerivAt (fun x ↦ (x - b k) / a k) ((a k)⁻¹) x := by
        simpa [one_div] using ((hasDerivAt_id x).sub_const (b k)).div_const (a k)
      have hmul := ((Real.hasDerivAt_arctan' ((x - b k) / a k)).comp x hlin).const_mul 2
      have hane := ha_ne k
      have hpos : a k ^ 2 + (x - b k) ^ 2 ≠ 0 := by positivity
      rwa [show 2 * ((1 + ((x - b k) / a k) ^ 2)⁻¹ * (a k)⁻¹) =
        2 * a k / (a k ^ 2 + (x - b k) ^ 2) by field_simp [hane, hpos]] at hmul
    exact ((hsum_deriv.const_add θ₀).sub_const (2 * Real.pi * (ℓ₀ : ℝ))).deriv
  have herr_sin : imagUniformNorm (fun z ↦ ratEval r z - expScaled ω z) =
      2 * Real.sin ((sSup ((fun x : ℝ ↦ |g x - ω * x|) '' Set.Icc (-1 : ℝ) 1)) / 2) := by
    set α := sSup ((fun x : ℝ ↦ |g x - ω * x|) '' Set.Icc (-1 : ℝ) 1)
    have hcont_abs : ContinuousOn (fun x : ℝ ↦ |g x - ω * x|) (Set.Icc (-1 : ℝ) 1) :=
      (hg_smooth.continuous.sub (continuous_const.mul continuous_id)).abs.continuousOn
    obtain ⟨x₀, hx₀, hx₀_eq⟩ := isCompact_Icc.exists_sSup_image_eq
      (Set.nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)) hcont_abs
    have hα_lt : α < Real.pi := by dsimp [α]; rw [hx₀_eq]; exact hg_lt_pi x₀ hx₀
    have hα_nn : 0 ≤ α := by dsimp [α]; rw [hx₀_eq]; exact abs_nonneg _
    apply le_antisymm
    · exact imagUniformNorm_le_two_sin_of_phase_le hpf hα_nn hα_lt.le (fun x _ ↦ hrat_g x)
        fun x hx ↦ le_csSup (isCompact_Icc.bddAbove_image hcont_abs) ⟨x, hx, rfl⟩
    · have hle := norm_le_imagUniformNorm (g := fun z ↦ ratEval r z - expScaled ω z)
        (continuousOn_ratEval_sub_expScaled hpf ω) hx₀
      rw [hrat_g x₀, show expScaled ω (Complex.I * (x₀ : ℂ)) =
        Complex.exp (Complex.I * ((ω * x₀ : ℝ) : ℂ)) by rw [expScaled_imag]; push_cast; ring_nf,
        norm_exp_I_sub_eq_two_sin (hg_lt_pi x₀ hx₀).le] at hle
      have hα_eq : |g x₀ - ω * x₀| = α := hx₀_eq.symm
      rwa [hα_eq] at hle
  exact ⟨g, a, b, hg_smooth, ha_ne, hrat_g, hg_lt_pi, hg_deriv, herr_sin⟩

/-! ### Tangent-space linear maps and `finrank` surjectivity -/

private lemma coeff_sum_C_mul_X_pow {K : Type*} [Semiring K] {k : ℕ} (v : Fin (k + 1) → K)
    (i : Fin (k + 1)) :
    (∑ j : Fin (k + 1), Polynomial.C (v j) * Polynomial.X ^ (j : ℕ)).coeff i = v i := by
  rw [Polynomial.finsetSum_coeff]; simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; exact ite_eq_right fun h ↦ hj (Fin.ext h.symm)
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma eq_sum_C_mul_X_pow_of_mem_degreeLE {K : Type*} [Semiring K] {k : ℕ}
    {p : K[X]} (hp : p ∈ Polynomial.degreeLE K k) :
    ∑ j : Fin (k + 1), Polynomial.C (p.coeff j) * Polynomial.X ^ (j : ℕ) = p := by
  ext m
  by_cases hm : m < k + 1
  · exact coeff_sum_C_mul_X_pow (fun j : Fin (k + 1) ↦ p.coeff j) ⟨m, hm⟩
  · rw [Polynomial.finsetSum_coeff]; simp_rw [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by have := j.isLt; omega)]
    exact (Polynomial.coeff_eq_zero_of_degree_lt
      ((Polynomial.mem_degreeLE.mp hp).trans_lt (by exact_mod_cast (show k < m by omega)))).symm

private noncomputable def coeffEquivDegreeLE (K : Type*) [Semiring K] (k : ℕ) :
    Polynomial.degreeLE K k ≃ₗ[K] (Fin (k + 1) → K) where
  toFun p i := p.1.coeff i
  invFun v := ⟨∑ i : Fin (k + 1), Polynomial.C (v i) * Polynomial.X ^ (i : ℕ),
    Polynomial.mem_degreeLE.mpr ((Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun i _ ↦
      (Polynomial.degree_C_mul_X_pow_le (i : ℕ) (v i)).trans
        (Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt))))⟩
  map_add' p q := by ext i; simp
  map_smul' c p := by ext i; simp
  left_inv p := Subtype.ext (eq_sum_C_mul_X_pow_of_mem_degreeLE p.2)
  right_inv v := funext (coeff_sum_C_mul_X_pow v)

private lemma finrank_degreeLE_eq (K : Type*) [DivisionRing K] (k : ℕ) :
    Module.finrank K (Polynomial.degreeLE K k) = k + 1 := by
  rw [(coeffEquivDegreeLE K k).finrank_eq, Module.finrank_pi, Fintype.card_fin]

private instance finite_degreeLE_real (k : ℕ) : Module.Finite ℝ (Polynomial.degreeLE ℝ k) :=
  Module.Finite.equiv (coeffEquivDegreeLE ℝ k).symm

private noncomputable def coeffEquivDegreeLEComplexReal (m : ℕ) :
    Polynomial.degreeLE ℂ m ≃ₗ[ℝ] (Fin (m + 1) → ℝ × ℝ) where
  toFun p i := ((p.1.coeff i).re, (p.1.coeff i).im)
  invFun v := ⟨∑ i : Fin (m + 1),
      Polynomial.C (((v i).1 : ℂ) + Complex.I * ((v i).2 : ℂ)) * Polynomial.X ^ (i : ℕ),
    Polynomial.mem_degreeLE.mpr ((Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun i _ ↦
      (Polynomial.degree_C_mul_X_pow_le (i : ℕ) _).trans
        (Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt))))⟩
  map_add' p q := by ext i <;> simp
  map_smul' c p := by ext i <;> simp
  left_inv p := Subtype.ext ((Finset.sum_congr rfl fun i _ ↦ by
    rw [mul_comm Complex.I, Complex.re_add_im]).trans (eq_sum_C_mul_X_pow_of_mem_degreeLE p.2))
  right_inv v := by
    ext i <;> (
      dsimp only
      rw [coeff_sum_C_mul_X_pow (fun j : Fin (m + 1) ↦ ((v j).1 : ℂ) + Complex.I * ((v j).2 : ℂ))]
      simp)

private instance finite_degreeLE_complex_real (m : ℕ) :
    Module.Finite ℝ (Polynomial.degreeLE ℂ m) :=
  Module.Finite.equiv (coeffEquivDegreeLEComplexReal m).symm

private lemma finrank_degreeLE_complex_real (m : ℕ) :
    Module.finrank ℝ (Polynomial.degreeLE ℂ m) = 2 * m + 2 := by
  rw [(coeffEquivDegreeLEComplexReal m).finrank_eq, Module.finrank_pi_fintype]
  simp only [Module.finrank_prod, Module.finrank_self, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]; omega

private noncomputable def reTruncPoly (N : ℕ) (f : ℂ[X]) : Polynomial.degreeLE ℝ N :=
  ⟨∑ k : Fin (N + 1), Polynomial.C (f.coeff k).re * Polynomial.X ^ (k : ℕ),
    Polynomial.mem_degreeLE.mpr ((Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun k _ ↦
      (Polynomial.degree_C_mul_X_pow_le (k : ℕ) _).trans
        (Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.isLt))))⟩

private lemma eval_reTruncPoly {N : ℕ} {f : ℂ[X]} (hf : f.natDegree ≤ N) (x : ℝ) :
    (reTruncPoly N f).1.eval x = (f.eval (x : ℂ)).re := by
  dsimp [reTruncPoly]
  rw [Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hf),
    ← Fin.sum_univ_eq_sum_range, Complex.re_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]

private noncomputable def unitaryTangentMap (p : ℂ[X]) :
    Polynomial.degreeLE ℂ p.natDegree →ₗ[ℝ] Polynomial.degreeLE ℝ ((2 * p.natDegree : ℕ)) where
  toFun q := reTruncPoly (2 * p.natDegree)
    ((Polynomial.C (-Complex.I / 2) * (q.1 * paraConj p - paraConj q.1 * p)).comp
      (Polynomial.C Complex.I * Polynomial.X))
  map_add' q₁ q₂ := by
    apply Subtype.ext; dsimp [reTruncPoly]; ext k
    simp only [Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (q₁.1 + q₂.1) * paraConj p - paraConj (q₁.1 + q₂.1) * p =
      (q₁.1 * paraConj p - paraConj q₁.1 * p) + (q₂.1 * paraConj p - paraConj q₂.1 * p) by
      rw [paraConj_add]; ring, mul_add, Polynomial.add_comp, Polynomial.coeff_add, Complex.add_re]
    split_ifs <;> ring
  map_smul' c q := by
    apply Subtype.ext; dsimp [reTruncPoly]; ext k
    have hsmul_q : c • q.1 = Polynomial.C (c : ℂ) * q.1 := by
      ext m; simp [Polynomial.coeff_C_mul, Complex.real_smul]
    rw [hsmul_q, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Polynomial.finsetSum_coeff,
      Polynomial.finsetSum_coeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [show Polynomial.C (-Complex.I / 2) *
        ((Polynomial.C (c : ℂ) * q.1) * paraConj p - paraConj (Polynomial.C (c : ℂ) * q.1) * p) =
        Polynomial.C (c : ℂ) * (Polynomial.C (-Complex.I / 2) *
          (q.1 * paraConj p - paraConj q.1 * p)) by
        rw [paraConj_mul, paraConj_C, RCLike.star_def, Complex.conj_ofReal]; ring,
      Polynomial.mul_comp, Polynomial.C_comp, Polynomial.coeff_C_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    split_ifs <;> ring

private lemma eval_unitaryTangentMap (p : ℂ[X]) (q : Polynomial.degreeLE ℂ p.natDegree) (x : ℝ) :
    (unitaryTangentMap p q).1.eval x =
      (q.1.eval (Complex.I * (x : ℂ)) * star (p.eval (Complex.I * (x : ℂ)))).im := by
  have hq_deg : q.1.natDegree ≤ p.natDegree :=
    Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp q.2)
  have hf_deg : ((Polynomial.C (-Complex.I / 2) * (q.1 * paraConj p - paraConj q.1 * p)).comp
      (Polynomial.C Complex.I * Polynomial.X)).natDegree ≤ 2 * p.natDegree := by
    rw [Polynomial.natDegree_comp]
    have h1 : (Polynomial.C Complex.I * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X])
    refine (Nat.mul_le_mul_left _ h1).trans ?_
    rw [mul_one]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_sub_le _ _).trans ?_)
    exact max_le (Polynomial.natDegree_mul_le.trans (by rw [natDegree_paraConj]; omega))
      (Polynomial.natDegree_mul_le.trans (by rw [natDegree_paraConj]; omega))
  rw [unitaryTangentMap, LinearMap.coe_mk, AddHom.coe_mk, eval_reTruncPoly hf_deg]
  simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_X, eval_paraConj_imag]
  set w := q.1.eval (Complex.I * (x : ℂ)) * star (p.eval (Complex.I * (x : ℂ)))
  rw [show star (q.1.eval (Complex.I * (x : ℂ))) * p.eval (Complex.I * (x : ℂ)) = star w by
    simp [w, mul_comm]]
  simp [RCLike.star_def]; ring

private lemma surjective_unitaryTangentMap {p : ℂ[X]} (hp0 : p ≠ 0)
    (hp_imag : ∀ x : ℝ, p.eval (Complex.I * (x : ℂ)) ≠ 0)
    (hcop : IsCoprime (paraConj p) p) :
    Function.Surjective (unitaryTangentMap p) := by
  let p_sub : Polynomial.degreeLE ℂ p.natDegree :=
    ⟨p, Polynomial.mem_degreeLE.mpr Polynomial.degree_le_natDegree⟩
  have hp_sub_ne : p_sub ≠ 0 := fun h0 ↦ hp0 (congrArg Subtype.val h0)
  have hker : LinearMap.ker (unitaryTangentMap p) = ℝ ∙ p_sub := by
    ext q
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro hq0
      have him0 : ∀ x : ℝ, (q.1.eval (Complex.I * (x : ℂ)) *
          star (p.eval (Complex.I * (x : ℂ)))).im = 0 := fun x ↦ by
        simpa [eval_unitaryTangentMap] using
          congrArg (fun b : Polynomial.degreeLE ℝ ((2 * p.natDegree : ℕ)) ↦ b.1.eval x) hq0
      have hpoly_eq : q.1 * paraConj p = paraConj q.1 * p := by
        refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
        have hinj : Function.Injective (fun x : ℝ ↦ Complex.I * (x : ℂ)) := fun a b hab ↦
          Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero hab)
        refine (Set.infinite_univ.image hinj.injOn).mono ?_
        rintro _ ⟨x, -, rfl⟩
        simp only [Set.mem_ofPred, Polynomial.eval_mul, eval_paraConj_imag]
        set w := q.1.eval (Complex.I * (x : ℂ)) * star (p.eval (Complex.I * (x : ℂ)))
        have hw : star (q.1.eval (Complex.I * (x : ℂ))) * p.eval (Complex.I * (x : ℂ)) =
            star w := by simp [w, mul_comm]
        have hw_im : w.im = 0 := him0 x
        rw [hw]; apply Complex.ext
        · simp [RCLike.star_def]
        · simp [RCLike.star_def]; linarith
      obtain ⟨h, hh⟩ := hcop.symm.dvd_of_dvd_mul_right
        (⟨paraConj q.1, by rw [hpoly_eq, mul_comm]⟩ : p ∣ q.1 * paraConj p)
      by_cases hq_z : q.1 = 0
      · exact ⟨0, Subtype.ext (by simp [hq_z])⟩
      · have hh0 : h ≠ 0 := fun h0 ↦ hq_z (by rw [hh, h0, mul_zero])
        have hq_deg := Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp q.2)
        have hh_deg : h.natDegree = 0 := by
          have := Polynomial.natDegree_mul hp0 hh0; rw [← hh] at this; omega
        obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hh_deg
        have him_c : c.im = 0 := by
          have h0 := him0 0
          simp only [Complex.ofReal_zero, mul_zero, hh, Polynomial.eval_mul,
            Polynomial.eval_C] at h0
          have hmul : p.eval 0 * c * star (p.eval 0) = c * ((‖p.eval 0‖ ^ 2 : ℝ) : ℂ) := by
            calc p.eval 0 * c * star (p.eval 0) = c * (p.eval 0 * star (p.eval 0)) := by ring
              _ = c * ((‖p.eval 0‖ ^ 2 : ℝ) : ℂ) := by
                  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          rw [hmul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] at h0
          exact (mul_eq_zero.mp h0).resolve_right
            (pow_ne_zero 2 (norm_ne_zero_iff.mpr (by simpa using hp_imag 0)))
        refine ⟨c.re, Subtype.ext ?_⟩
        have hc_eq : (c.re : ℂ) = c := by apply Complex.ext <;> simp [him_c]
        rw [Submodule.coe_smul_of_tower, show p_sub.1 = p from rfl, hh, ← hc_eq]
        ext k; simp [mul_comm p, Polynomial.coeff_C_mul, Complex.real_smul]
    · rintro ⟨c, rfl⟩
      have hp_zero : unitaryTangentMap p p_sub = 0 := by
        apply Subtype.ext
        refine Polynomial.eq_of_infinite_eval_eq _ 0 (Set.infinite_univ.mono fun x _ ↦ ?_)
        rw [Set.mem_ofPred, Polynomial.eval_zero, eval_unitaryTangentMap,
          show p.eval (Complex.I * (x : ℂ)) * star (p.eval (Complex.I * (x : ℂ))) =
            ((‖p.eval (Complex.I * (x : ℂ))‖ ^ 2 : ℝ) : ℂ) by
            rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq],
          Complex.ofReal_im]
      rw [map_smul, hp_zero, smul_zero]
  have hker_dim : Module.finrank ℝ (LinearMap.ker (unitaryTangentMap p)) = 1 := by
    rw [hker, finrank_span_singleton hp_sub_ne]
  have hdim := LinearMap.finrank_range_add_finrank_ker (unitaryTangentMap p)
  rw [finrank_degreeLE_complex_real p.natDegree, hker_dim] at hdim
  rw [← LinearMap.range_eq_top]
  exact Submodule.eq_top_of_finrank_eq
    (by rw [finrank_degreeLE_eq ℝ (2 * p.natDegree)]; omega)

private noncomputable def normSqImagPoly (p : ℂ[X]) :
    Polynomial.degreeLE ℝ ((2 * p.natDegree : ℕ)) :=
  reTruncPoly (2 * p.natDegree) ((p * paraConj p).comp (Polynomial.C Complex.I * Polynomial.X))

private lemma eval_normSqImagPoly (p : ℂ[X]) (x : ℝ) :
    (normSqImagPoly p).1.eval x = ‖p.eval (Complex.I * (x : ℂ))‖ ^ 2 := by
  have hf_deg : ((p * paraConj p).comp (Polynomial.C Complex.I * Polynomial.X)).natDegree ≤
      2 * p.natDegree := by
    rw [Polynomial.natDegree_comp]
    have h1 : (Polynomial.C Complex.I * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X])
    exact (Nat.mul_le_mul_left _ h1).trans
      (by rw [mul_one]; exact Polynomial.natDegree_mul_le.trans (by rw [natDegree_paraConj]; omega))
  rw [normSqImagPoly, eval_reTruncPoly hf_deg]
  simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    eval_paraConj_imag, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_re]

private noncomputable def extendedTangentCombine (p : ℂ[X]) :
    (Polynomial.degreeLE ℝ ((2 * p.natDegree : ℕ)) × ℝ) →ₗ[ℝ]
      Polynomial.degreeLE ℝ ((2 * p.natDegree + 1 : ℕ)) where
  toFun bc := ⟨(Polynomial.C 2 - Polynomial.X) * bc.1.1 -
      Polynomial.C bc.2 * (normSqImagPoly p).1, by
    rw [Polynomial.mem_degreeLE]
    refine (Polynomial.degree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.degree_mul_le _ _).trans ?_
      have hd1 : (Polynomial.C (2 : ℝ) - Polynomial.X).degree ≤ 1 := by compute_degree!
      exact (add_le_add hd1 (Polynomial.mem_degreeLE.mp bc.1.2)).trans
        (by push_cast; rw [add_comm])
    · exact (Polynomial.degree_mul_le _ _).trans
        ((add_le_add Polynomial.degree_C_le (Polynomial.mem_degreeLE.mp (normSqImagPoly p).2)).trans
          (by rw [zero_add]; exact Nat.cast_le.mpr (Nat.le_succ _)))⟩
  map_add' x y := by apply Subtype.ext; simp [mul_add, add_mul]; ring
  map_smul' c x := by apply Subtype.ext; simp [Polynomial.smul_eq_C_mul]; ring

private lemma surjective_extendedTangentCombine {p : ℂ[X]}
    (hp_imag : ∀ x : ℝ, p.eval (Complex.I * (x : ℂ)) ≠ 0) :
    Function.Surjective (extendedTangentCombine p) := by
  have hinj : Function.Injective (extendedTangentCombine p) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨B, c⟩ h0
    have hpoly : (Polynomial.C 2 - Polynomial.X) * B.1 -
        Polynomial.C c * (normSqImagPoly p).1 = 0 := congrArg Subtype.val h0
    have hev2 := congrArg (Polynomial.eval 2) hpoly
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      sub_self, zero_mul, zero_sub, Polynomial.eval_zero, neg_eq_zero, mul_eq_zero] at hev2
    rw [eval_normSqImagPoly] at hev2
    have hc0 : c = 0 := hev2.resolve_right
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (by simpa using hp_imag 2)))
    rw [hc0, map_zero, zero_mul, sub_zero] at hpoly
    have hlin_ne : (Polynomial.C (2 : ℝ) - Polynomial.X) ≠ 0 := fun h ↦ by
      have := congrArg (Polynomial.eval 0) h; norm_num at this
    exact Prod.ext (Subtype.ext ((mul_eq_zero.mp hpoly).resolve_left hlin_ne)) hc0
  have hker0 : Module.finrank ℝ (LinearMap.ker (extendedTangentCombine p)) = 0 := by
    rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot]
  have hdim := LinearMap.finrank_range_add_finrank_ker (extendedTangentCombine p)
  rw [Module.finrank_prod, finrank_degreeLE_eq ℝ (2 * p.natDegree), Module.finrank_self, hker0,
    add_zero] at hdim
  rw [← LinearMap.range_eq_top]
  exact Submodule.eq_top_of_finrank_eq
    (by rw [hdim, finrank_degreeLE_eq ℝ (2 * p.natDegree + 1)])

/-! ### Phase-perturbation alternation for unitary best approximants -/

private lemma exists_phase_equioscillation_of_perturb {n K : ℕ} {ω : ℝ} {g : ℝ → ℝ}
    (hg_cont : Continuous g)
    (hα_pos : 0 < sSup ((fun x : ℝ ↦ |g x - ω * x|) '' Set.Icc (-1 : ℝ) 1))
    (hα_lt : sSup ((fun x : ℝ ↦ |g x - ω * x|) '' Set.Icc (-1 : ℝ) 1) < Real.pi)
    (herr_eq : 2 * Real.sin ((sSup ((fun x : ℝ ↦ |g x - ω * x|) '' Set.Icc (-1 : ℝ) 1)) / 2) =
      unitaryError n ω)
    (hpert : ∀ s : Polynomial.degreeLE ℝ K,
      ∃ (D : ℝ → ℝ) (t₀ C₀ : ℝ),
        ContinuousOn D (Set.Icc (-1 : ℝ) 1) ∧
        (∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < D x) ∧
        0 < t₀ ∧ 0 ≤ C₀ ∧
        ∀ t ∈ Set.Ioo 0 t₀, ∃ (r_t : RatFunc ℂ) (g_t : ℝ → ℝ),
          r_t ∈ unitaryApproxClass n ∧
          (∀ x ∈ Set.Icc (-1 : ℝ) 1,
            ratEval r_t (Complex.I * (x : ℂ)) = Complex.exp (Complex.I * (g_t x : ℂ))) ∧
          (∀ x ∈ Set.Icc (-1 : ℝ) 1,
            |g_t x - (g x - t * (s.1.eval x / D x))| ≤ C₀ * t ^ 2)) :
    ∃ (η : Fin (K + 2) → ℝ) (σ : ℝ),
      StrictMono η ∧ (∀ j, η j ∈ Set.Icc (-1 : ℝ) 1) ∧ (σ = 1 ∨ σ = -1) ∧
      ∀ j, g (η j) - ω * η j =
        σ * (-1 : ℝ) ^ (j : ℕ) * sSup ((fun x : ℝ ↦ |g x - ω * x|) '' Set.Icc (-1 : ℝ) 1) := by
  set α := sSup ((fun x : ℝ ↦ |g x - ω * x|) '' Set.Icc (-1 : ℝ) 1)
  let f₀ : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    ⟨fun x ↦ g x.1 - ω * x.1,
      (hg_cont.comp continuous_subtype_val).sub (continuous_const.mul continuous_subtype_val)⟩
  have h0_map : (0 : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) = 0 :=
    map_zero (Polynomial.toContinuousMapOnAlgHom (Set.Icc (-1 : ℝ) 1))
  have hf₀_norm : ‖f₀‖ = α := by
    have hcont_abs : ContinuousOn (fun x : ℝ ↦ |g x - ω * x|) (Set.Icc (-1 : ℝ) 1) :=
      (hg_cont.sub (continuous_const.mul continuous_id)).abs.continuousOn
    apply le_antisymm
    · refine (ContinuousMap.norm_le _ hα_pos.le).mpr fun x ↦ ?_
      simpa [f₀, Real.norm_eq_abs] using
        le_csSup (isCompact_Icc.bddAbove_image hcont_abs) ⟨x.1, x.2, rfl⟩
    · obtain ⟨x₀, hx₀, hx₀_eq⟩ := isCompact_Icc.exists_sSup_image_eq
        (Set.nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)) hcont_abs
      dsimp [α]; rw [hx₀_eq]
      simpa [f₀, Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f₀ ⟨x₀, hx₀⟩
  by_cases hequi : Polynomial.IsEquioscillatingOn (-1) 1 K f₀ 0
  · obtain ⟨-, η, hη_mem, σ, hη_mono, hσ, halt⟩ := Polynomial.isEquioscillatingOn_iff.mp hequi
    refine ⟨η, σ, hη_mono, hη_mem, hσ, fun j ↦ ?_⟩
    have hj := halt j
    rwa [h0_map, sub_zero, Polynomial.eval_zero, sub_zero, hf₀_norm] at hj
  · exfalso
    have hne : α ≠ Polynomial.bestUniformError (-1) 1 K f₀ := by
      have := mt (Polynomial.bestUniformError_eq_norm_iff_isEquioscillatingOn
        (by norm_num : (-1 : ℝ) < 1) K f₀ (zero_mem _)).mp hequi
      rwa [h0_map, sub_zero, hf₀_norm] at this
    obtain ⟨s, hs_mem, hs_opt⟩ := Polynomial.exists_bestUniformApproximant (-1) 1 K f₀
    have hs_le : Polynomial.bestUniformError (-1) 1 K f₀ ≤ α := by
      have := Polynomial.bestUniformError_le_of_mem_degreeLE f₀
        (zero_mem (Polynomial.degreeLE ℝ K))
      rwa [h0_map, sub_zero, hf₀_norm] at this
    set M₁ := ‖f₀ - s.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖
    have hM₁_lt : M₁ < α := lt_of_le_of_ne (hs_opt.trans_le hs_le) (hs_opt.trans_ne hne.symm)
    obtain ⟨D, t₀, C₀, hD_cont, hD_pos, ht₀, hC₀, hfam⟩ := hpert ⟨s, hs_mem⟩
    have hIcc_ne : (Set.Icc (-1 : ℝ) 1).Nonempty := Set.nonempty_Icc.mpr (by norm_num)
    obtain ⟨xD, _, hxD_max⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hD_cont
    set D_hi : ℝ := max 1 (D xD)
    have hD_hi_pos : 0 < D_hi := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hD_le_hi : ∀ x ∈ Set.Icc (-1 : ℝ) 1, D x ≤ D_hi := fun x hx ↦
      (hxD_max hx).trans (le_max_right _ _)
    have hv_cont : ContinuousOn (fun x : ℝ ↦ |s.eval x / D x|) (Set.Icc (-1 : ℝ) 1) :=
      (s.continuous.continuousOn.div hD_cont fun x hx ↦ (hD_pos x hx).ne').abs
    obtain ⟨xV, _, hxV_max⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hv_cont
    set V_max : ℝ := |s.eval xV / D xV|
    have hV_nn : 0 ≤ V_max := abs_nonneg _
    set δ : ℝ := (α - M₁) / 2
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    set t : ℝ := min (min (t₀ / 2) 1)
      (min (δ / (4 * (V_max + 1))) (δ / (4 * D_hi * (C₀ + 1))))
    have ht_pos : 0 < t := lt_min (lt_min (by positivity) zero_lt_one)
      (lt_min (by positivity) (by positivity))
    have ht_lt_t₀ : t < t₀ :=
      lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self ht₀)
    have htV : t * V_max ≤ δ / 4 := by
      have h1 : t ≤ δ / (4 * (V_max + 1)) := (min_le_right _ _).trans (min_le_left _ _)
      have h2 := mul_le_mul_of_nonneg_right h1 hV_nn
      have h3 : δ / (4 * (V_max + 1)) * V_max ≤ δ / 4 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    have hCt : C₀ * t ≤ δ / (4 * D_hi) := by
      have h1 : t ≤ δ / (4 * D_hi * (C₀ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
      have h2 := mul_le_mul_of_nonneg_left h1 hC₀
      have h3 : C₀ * (δ / (4 * D_hi * (C₀ + 1))) ≤ δ / (4 * D_hi) := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith
    have hCt2 : C₀ * t ^ 2 ≤ δ / (4 * D_hi) * t := by
      rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hCt ht_pos.le
    have hCt2_quarter : C₀ * t ^ 2 ≤ δ / 4 := by
      have ht_le1 : t ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
      have h1 : δ / (4 * D_hi) ≤ δ / 4 :=
        div_le_div_of_nonneg_left hδ_pos.le (by norm_num) (by linarith [le_max_left 1 (D xD)])
      nlinarith
    obtain ⟨r_t, g_t, hr_t_mem, hrat_t, hg_t_err⟩ := hfam t ⟨ht_pos, ht_lt_t₀⟩
    set B : ℝ := max (α - δ / 4) (α - δ / (2 * D_hi) * t)
    have hB_lt_α : B < α := max_lt (by linarith)
      (by linarith [show 0 < δ / (2 * D_hi) * t by positivity])
    have hgt_le_B : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |g_t x - ω * x| ≤ B := by
      intro x hx
      have herr_x := hg_t_err x hx
      have htv_le : t * |s.eval x / D x| ≤ δ / 4 :=
        (mul_le_mul_of_nonneg_left (hxV_max hx) ht_pos.le).trans htV
      have hex_le_α : |g x - ω * x| ≤ α := by
        simpa [f₀, Real.norm_eq_abs, hf₀_norm] using ContinuousMap.norm_coe_le_norm f₀ ⟨x, hx⟩
      have htri1 : |g_t x - ω * x| ≤
          |(g x - ω * x) - t * (s.eval x / D x)| + C₀ * t ^ 2 := by
        rw [show g_t x - ω * x = ((g x - ω * x) - t * (s.eval x / D x)) +
          (g_t x - (g x - t * (s.eval x / D x))) by ring]
        exact (abs_add_le _ _).trans (by linarith)
      by_cases hsmall : |g x - ω * x| ≤ α - δ
      · have := abs_sub (g x - ω * x) (t * (s.eval x / D x))
        rw [abs_mul, abs_of_pos ht_pos] at this
        exact (by linarith : |g_t x - ω * x| ≤ α - δ / 4).trans (le_max_left _ _)
      · push Not at hsmall
        have hres_M₁ : |(g x - ω * x) - s.eval x| ≤ M₁ := by
          simpa [M₁, f₀, Real.norm_eq_abs] using
            ContinuousMap.norm_coe_le_norm (f₀ - s.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) ⟨x, hx⟩
        have hDx_pos : 0 < D x := hD_pos x hx
        have hDx_hi : D x ≤ D_hi := hD_le_hi x hx
        have hM₁_nn : 0 ≤ M₁ := norm_nonneg _
        have hlin_le : |(g x - ω * x) - t * (s.eval x / D x)| ≤ α - δ / D_hi * t := by
          rcases le_or_gt 0 (g x - ω * x) with hpos_e | hneg_e
          · rw [abs_of_nonneg hpos_e] at hsmall hex_le_α
            have hs_ge : δ ≤ s.eval x := by have := (abs_le.mp hres_M₁).2; dsimp [δ] at *; linarith
            have hv_ge : δ / D_hi ≤ s.eval x / D x :=
              (div_le_div_of_nonneg_left hδ_pos.le hDx_pos hDx_hi).trans
                (div_le_div_of_nonneg_right hs_ge hDx_pos.le)
            have htv_ge := mul_le_mul_of_nonneg_left hv_ge ht_pos.le
            have htv_upper : t * (s.eval x / D x) ≤ δ / 4 :=
              (le_abs_self _).trans (by rwa [abs_mul, abs_of_pos ht_pos])
            rw [abs_of_nonneg (by dsimp [δ] at *; linarith)]; linarith
          · rw [abs_of_neg hneg_e] at hsmall hex_le_α
            have hs_le_neg : s.eval x ≤ -δ := by
              have := (abs_le.mp hres_M₁).1; dsimp [δ] at *; linarith
            have hv_ge : δ / D_hi ≤ -(s.eval x) / D x :=
              (div_le_div_of_nonneg_left hδ_pos.le hDx_pos hDx_hi).trans
                (div_le_div_of_nonneg_right (by linarith) hDx_pos.le)
            have htv_ge := mul_le_mul_of_nonneg_left hv_ge ht_pos.le
            have htv_lower : -(δ / 4) ≤ t * (s.eval x / D x) := by
              have := neg_abs_le (t * (s.eval x / D x))
              rw [abs_mul, abs_of_pos ht_pos] at this; linarith
            rw [abs_of_nonpos (by dsimp [δ] at *; linarith)]
            have : t * (-(s.eval x) / D x) = -(t * (s.eval x / D x)) := by ring
            linarith
        have hdiff : δ / D_hi * t - (δ / (4 * D_hi) * t + δ / (2 * D_hi) * t) =
            δ / (4 * D_hi) * t := by field_simp [hD_hi_pos.ne']; ring
        have hpos_q : 0 ≤ δ / (4 * D_hi) * t := by positivity
        exact (by linarith : |g_t x - ω * x| ≤ α - δ / (2 * D_hi) * t).trans (le_max_right _ _)
    have hB_nn : 0 ≤ B := (abs_nonneg _).trans (hgt_le_B 0 ⟨by norm_num, by norm_num⟩)
    have herr_t : unitaryError n ω ≤ 2 * Real.sin (B / 2) :=
      (unitaryError_le_of_mem hr_t_mem).trans
        (imagUniformNorm_le_two_sin_of_phase_le
          (isPoleFreeOn_imagUnitIcc_of_mem_unitaryApproxClass hr_t_mem) hB_nn
          (hB_lt_α.le.trans hα_lt.le) hrat_t hgt_le_B)
    linarith [two_sin_half_strictMonoOn ⟨hB_nn, hB_lt_α.le.trans hα_lt.le⟩
      ⟨hα_pos.le, hα_lt.le⟩ hB_lt_α]

private lemma cayley_poly_perturb {p : ℂ[X]}
    (hp_imag : ∀ x : ℝ, p.eval (Complex.I * (x : ℂ)) ≠ 0) {g : ℝ → ℝ}
    (hg_ratio : ∀ x : ℝ, (paraConj p).eval (Complex.I * (x : ℂ)) /
        p.eval (Complex.I * (x : ℂ)) = Complex.exp (Complex.I * (g x : ℂ)))
    (q : Polynomial.degreeLE ℂ p.natDegree) :
    ∃ (t₀ C_q : ℝ), 0 < t₀ ∧ 0 ≤ C_q ∧
      ∀ t ∈ Set.Ioo 0 t₀,
        let p_t : ℂ[X] := p + Polynomial.C (t : ℂ) * q.1
        let w : ℝ → ℂ := fun x ↦
          q.1.eval (Complex.I * (x : ℂ)) / p.eval (Complex.I * (x : ℂ))
        let φ_t : ℝ → ℝ := fun x ↦
          g x - 2 * Real.arctan ((t * (w x).im) / (1 + t * (w x).re))
        (∀ x ∈ Set.Icc (-1 : ℝ) 1, p_t.eval (Complex.I * (x : ℂ)) ≠ 0) ∧
        (∀ x ∈ Set.Icc (-1 : ℝ) 1,
          (paraConj p_t).eval (Complex.I * (x : ℂ)) / p_t.eval (Complex.I * (x : ℂ)) =
            Complex.exp (Complex.I * (φ_t x : ℂ))) ∧
        (∀ x ∈ Set.Icc (-1 : ℝ) 1,
          |φ_t x - (g x - t * ((unitaryTangentMap p q).1.eval x /
              (‖p.eval (Complex.I * (x : ℂ))‖ ^ 2 / 2)))| ≤ C_q * t ^ 2) := by
  set w : ℝ → ℂ := fun x ↦ q.1.eval (Complex.I * (x : ℂ)) / p.eval (Complex.I * (x : ℂ))
  have hw_cont : Continuous w :=
    (q.1.continuous.comp (continuous_const.mul Complex.continuous_ofReal)).div
      (p.continuous.comp (continuous_const.mul Complex.continuous_ofReal)) hp_imag
  obtain ⟨x_w, _, hxw_max⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)) hw_cont.norm.continuousOn
  set M_w : ℝ := ‖w x_w‖
  have hMw_nn : 0 ≤ M_w := norm_nonneg _
  set t₀ : ℝ := 1 / (2 * (M_w + 1))
  refine ⟨t₀, 12 * M_w ^ 2, by positivity, by positivity, fun t ht ↦ ?_⟩
  dsimp only
  have ht_Mw : t * M_w ≤ 1 / 2 := by
    have h2 := mul_le_mul_of_nonneg_right (show t ≤ 1 / (2 * (M_w + 1)) from ht.2.le) hMw_nn
    have h3 : 1 / (2 * (M_w + 1)) * M_w ≤ 1 / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have ha_ge : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 1 / 2 ≤ 1 + t * (w x).re := fun x hx ↦ by
    have hre : |(w x).re| ≤ M_w := (Complex.abs_re_le_norm (w x)).trans (hxw_max hx)
    have htre : |t * (w x).re| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos ht.1]
      exact (mul_le_mul_of_nonneg_left hre ht.1.le).trans ht_Mw
    linarith [(abs_le.mp htre).1]
  have hpt_fac : ∀ x : ℝ,
      (p + Polynomial.C (t : ℂ) * q.1).eval (Complex.I * (x : ℂ)) =
        p.eval (Complex.I * (x : ℂ)) * (1 + (t : ℂ) * w x) := fun x ↦ by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, w]
    have hp_ne := hp_imag x; field_simp [hp_ne]
  have h1w_ne : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 1 + (t : ℂ) * w x ≠ 0 := fun x hx h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at hre
    linarith [ha_ge x hx]
  have hpt_ne : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      (p + Polynomial.C (t : ℂ) * q.1).eval (Complex.I * (x : ℂ)) ≠ 0 := fun x hx ↦ by
    rw [hpt_fac x]; exact mul_ne_zero (hp_imag x) (h1w_ne x hx)
  refine ⟨hpt_ne, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [eval_paraConj_imag, hpt_fac x, star_mul', mul_div_mul_comm, ← eval_paraConj_imag,
      hg_ratio x]
    set a_x : ℝ := 1 + t * (w x).re
    set d_x : ℝ := -(t * (w x).im)
    have ha_ne : a_x ≠ 0 := by linarith [ha_ge x hx]
    have hnum : star (1 + (t : ℂ) * w x) = (a_x : ℂ) + Complex.I * (d_x : ℂ) := by
      dsimp [a_x, d_x]; apply Complex.ext <;> simp
    have hden : 1 + (t : ℂ) * w x = (a_x : ℂ) - Complex.I * (d_x : ℂ) := by
      dsimp [a_x, d_x]; apply Complex.ext <;> simp
    rw [hnum, hden, cayley_unitary_eq_exp_two_arctan ha_ne, ← Complex.exp_add]
    congr 1
    rw [show d_x / a_x = -((t * (w x).im) / (1 + t * (w x).re)) by dsimp [a_x, d_x]; ring,
      Real.arctan_neg]; push_cast; ring
  · have hw_im : (w x).im =
        (unitaryTangentMap p q).1.eval x / ‖p.eval (Complex.I * (x : ℂ))‖ ^ 2 := by
      rw [eval_unitaryTangentMap]
      have hstar_ne : star (p.eval (Complex.I * (x : ℂ))) ≠ 0 := star_ne_zero.mpr (hp_imag x)
      have hw_eq : w x = (q.1.eval (Complex.I * (x : ℂ)) * star (p.eval (Complex.I * (x : ℂ)))) /
          ((‖p.eval (Complex.I * (x : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
        dsimp [w]
        rw [(mul_div_mul_right (q.1.eval (Complex.I * (x : ℂ)))
          (p.eval (Complex.I * (x : ℂ))) hstar_ne).symm]
        congr 1; rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hw_eq, div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, div_eq_mul_inv, mul_comm]
    have hlin : t * ((unitaryTangentMap p q).1.eval x /
        (‖p.eval (Complex.I * (x : ℂ))‖ ^ 2 / 2)) = 2 * (t * (w x).im) := by
      rw [hw_im]
      have hp_norm_ne : ‖p.eval (Complex.I * (x : ℂ))‖ ≠ 0 := norm_ne_zero_iff.mpr (hp_imag x)
      field_simp [hp_norm_ne]
    rw [hlin]
    set y : ℝ := (t * (w x).im) / (1 + t * (w x).re)
    rw [show (g x - 2 * Real.arctan y) - (g x - 2 * (t * (w x).im)) =
      -2 * ((Real.arctan y - y) + (y - t * (w x).im)) by ring,
      abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    have ht_pos : 0 < t := ht.1
    have him_le : |(w x).im| ≤ M_w := (Complex.abs_im_le_norm (w x)).trans (hxw_max hx)
    have hre_le : |(w x).re| ≤ M_w := (Complex.abs_re_le_norm (w x)).trans (hxw_max hx)
    have ha_pos : 0 < 1 + t * (w x).re := by linarith [ha_ge x hx]
    have hy_abs : |y| ≤ 2 * M_w * t := by
      dsimp [y]
      rw [abs_div, abs_mul, abs_of_pos ht_pos, abs_of_pos ha_pos, div_le_iff₀ ha_pos]
      have h1 := mul_le_mul_of_nonneg_left him_le ht_pos.le
      have h2 := mul_le_mul_of_nonneg_left (ha_ge x hx) (by positivity : 0 ≤ 2 * M_w * t)
      nlinarith
    have hy_sq : |Real.arctan y - y| ≤ 4 * M_w ^ 2 * t ^ 2 := by
      have h1 : y ^ 2 ≤ (2 * M_w * t) ^ 2 :=
        sq_le_sq.mpr (by rwa [abs_of_nonneg (by positivity : 0 ≤ 2 * M_w * t)])
      linarith [abs_arctan_sub_le_sq y]
    have hy_lin : |y - t * (w x).im| ≤ 2 * M_w ^ 2 * t ^ 2 := by
      rw [show y - t * (w x).im = -(t ^ 2 * ((w x).im * (w x).re) / (1 + t * (w x).re)) by
        dsimp [y]; field_simp [ha_pos.ne']; ring, abs_neg, abs_div, abs_mul,
        abs_of_nonneg (sq_nonneg t), abs_mul, abs_of_pos ha_pos, div_le_iff₀ ha_pos]
      have hprod : |(w x).im| * |(w x).re| ≤ M_w ^ 2 := by
        rw [sq]; exact mul_le_mul him_le hre_le (abs_nonneg _) hMw_nn
      have h1 := mul_le_mul_of_nonneg_left hprod (sq_nonneg t)
      have h2 := mul_le_mul_of_nonneg_left (ha_ge x hx) (by positivity : 0 ≤ 2 * M_w ^ 2 * t ^ 2)
      nlinarith
    linarith [abs_add_le (Real.arctan y - y) (y - t * (w x).im)]

/-- Smooth phase representation and phase-perturbation alternation of any unitary best approximant
$r \in \mathcal{U}_n$ for $\omega \in (0, (n + 1)\pi)$. -/
theorem exists_smooth_phase_and_alternation_of_isUnitaryBestApproximant (n : ℕ) {ω : ℝ}
    (hω0 : 0 < ω) (hω : ω < ((n : ℝ) + 1) * Real.pi) {r : RatFunc ℂ}
    (hr : IsUnitaryBestApproximant n ω r) :
    ∃ (p : ℂ[X]) (g : ℝ → ℝ) (a b : Fin p.natDegree → ℝ),
      p.natDegree ≤ n ∧ p ≠ 0 ∧ (∀ x : ℝ, p.eval (Complex.I * (x : ℂ)) ≠ 0) ∧
      IsCoprime (paraConj p) p ∧
      r = algebraMap ℂ[X] (RatFunc ℂ) (paraConj p) / algebraMap ℂ[X] (RatFunc ℂ) p ∧
      ContDiff ℝ ⊤ g ∧ (∀ k, a k ≠ 0) ∧
      (∀ x : ℝ, ratEval r (Complex.I * (x : ℂ)) = Complex.exp (Complex.I * (g x : ℂ))) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |g x - ω * x| < Real.pi) ∧
      (∀ x : ℝ, deriv g x = ∑ k : Fin p.natDegree, 2 * a k / (a k ^ 2 + (x - b k) ^ 2)) ∧
      sSup ((fun x : ℝ ↦ |g x - ω * x|) '' Set.Icc (-1 : ℝ) 1) ∈ Set.Ioo 0 Real.pi ∧
      unitaryError n ω =
        2 * Real.sin ((sSup ((fun x : ℝ ↦ |g x - ω * x|) '' Set.Icc (-1 : ℝ) 1)) / 2) ∧
      (∃ (η : Fin (2 * p.natDegree + 2) → ℝ) (σ : ℝ),
        StrictMono η ∧ (∀ j, η j ∈ Set.Icc (-1 : ℝ) 1) ∧ (σ = 1 ∨ σ = -1) ∧
        ∀ j, g (η j) - ω * η j =
          σ * (-1 : ℝ) ^ (j : ℕ) *
            sSup ((fun x : ℝ ↦ |g x - ω * x|) '' Set.Icc (-1 : ℝ) 1)) ∧
      (p.natDegree < n →
        ∃ (η : Fin (2 * p.natDegree + 3) → ℝ) (σ : ℝ),
          StrictMono η ∧ (∀ j, η j ∈ Set.Icc (-1 : ℝ) 1) ∧ (σ = 1 ∨ σ = -1) ∧
          ∀ j, g (η j) - ω * η j =
            σ * (-1 : ℝ) ^ (j : ℕ) *
              sSup ((fun x : ℝ ↦ |g x - ω * x|) '' Set.Icc (-1 : ℝ) 1)) := by
  obtain ⟨hr_mem, hr_opt⟩ := isUnitaryBestApproximant_iff.mp hr
  have herr_lt2 : imagUniformNorm (fun z ↦ ratEval r z - expScaled ω z) < 2 := by
    rw [hr_opt]; exact unitaryError_lt_two_of_lt n hω0 hω
  have herr_pos : 0 < unitaryError n ω := unitaryError_pos_of_pos n hω0
  obtain ⟨p, hp_deg, hp0, hp_imag, hcop, hr_eq⟩ :=
    mem_unitaryApproxClass_iff_exists_paraConj.mp hr_mem
  obtain ⟨g, a, b, hg_smooth, ha_ne, hrat_g, hg_lt_pi, hg_deriv, herr_sin⟩ :=
    exists_smooth_phase_of_paraConj hp0 hp_imag hr_eq herr_lt2
  set α := sSup ((fun x : ℝ ↦ |g x - ω * x|) '' Set.Icc (-1 : ℝ) 1)
  have hcont_abs : ContinuousOn (fun x : ℝ ↦ |g x - ω * x|) (Set.Icc (-1 : ℝ) 1) :=
    (hg_smooth.continuous.sub (continuous_const.mul continuous_id)).abs.continuousOn
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := isCompact_Icc.exists_sSup_image_eq
    (Set.nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)) hcont_abs
  have hα_lt : α < Real.pi := by dsimp [α]; rw [hx₀_eq]; exact hg_lt_pi x₀ hx₀
  have hα_nn : 0 ≤ α := by dsimp [α]; rw [hx₀_eq]; exact abs_nonneg _
  have hu_sin : unitaryError n ω = 2 * Real.sin (α / 2) := hr_opt.symm.trans herr_sin
  have hα_pos : 0 < α := by
    rcases eq_or_lt_of_le hα_nn with h0 | hpos
    · exfalso; rw [← h0, zero_div, Real.sin_zero, mul_zero] at hu_sin; linarith
    · exact hpos
  have hg_ratio : ∀ x : ℝ, (paraConj p).eval (Complex.I * (x : ℂ)) /
      p.eval (Complex.I * (x : ℂ)) = Complex.exp (Complex.I * (g x : ℂ)) := fun x ↦ by
    have := hrat_g x; rwa [hr_eq, ratEval_div_algebraMap_of_eval_ne_zero (hp_imag x)] at this
  have halt_base : ∃ (η : Fin (2 * p.natDegree + 2) → ℝ) (σ : ℝ),
      StrictMono η ∧ (∀ j, η j ∈ Set.Icc (-1 : ℝ) 1) ∧ (σ = 1 ∨ σ = -1) ∧
      ∀ j, g (η j) - ω * η j = σ * (-1 : ℝ) ^ (j : ℕ) * α := by
    refine exists_phase_equioscillation_of_perturb hg_smooth.continuous hα_pos hα_lt hu_sin.symm
      fun s ↦ ?_
    obtain ⟨q, hq_eq⟩ := surjective_unitaryTangentMap hp0 hp_imag hcop s
    obtain ⟨t₀, C_q, ht₀, hCq, hpert_q⟩ := cayley_poly_perturb hp_imag hg_ratio q
    set D : ℝ → ℝ := fun x ↦ ‖p.eval (Complex.I * (x : ℂ))‖ ^ 2 / 2
    have hD_cont : ContinuousOn D (Set.Icc (-1 : ℝ) 1) :=
      (((p.continuous.comp (continuous_const.mul Complex.continuous_ofReal)).norm.pow
        2).div_const 2).continuousOn
    have hD_pos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < D x := fun x _ ↦
      div_pos (pow_pos (norm_pos_iff.mpr (hp_imag x)) 2) two_pos
    refine ⟨D, t₀, C_q, hD_cont, hD_pos, ht₀, hCq, fun t ht ↦ ?_⟩
    obtain ⟨hpt_ne, hpt_rat, hφ_err⟩ := hpert_q t ht
    set p_t : ℂ[X] := p + Polynomial.C (t : ℂ) * q.1
    have hpt_0 : p_t ≠ 0 := fun h0 ↦ hpt_ne 0 ⟨by norm_num, by norm_num⟩ (by simp [h0])
    have hpt_deg : p_t.natDegree ≤ n :=
      (Polynomial.natDegree_add_le _ _).trans (max_le hp_deg
        ((Polynomial.natDegree_C_mul_le _ _).trans
          ((Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp q.2)).trans hp_deg)))
    refine ⟨algebraMap ℂ[X] (RatFunc ℂ) (paraConj p_t) / algebraMap ℂ[X] (RatFunc ℂ) p_t,
      fun x ↦ g x - 2 * Real.arctan ((t * (q.1.eval (Complex.I * (x : ℂ)) /
          p.eval (Complex.I * (x : ℂ))).im) /
        (1 + t * (q.1.eval (Complex.I * (x : ℂ)) / p.eval (Complex.I * (x : ℂ))).re)),
      paraConj_div_mem_unitaryApproxClass hpt_deg hpt_0, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [ratEval_div_algebraMap_of_eval_ne_zero (hpt_ne x hx)]; exact hpt_rat x hx
    · rw [← hq_eq]; exact hφ_err x hx
  have halt_ext : p.natDegree < n →
      ∃ (η : Fin (2 * p.natDegree + 3) → ℝ) (σ : ℝ),
        StrictMono η ∧ (∀ j, η j ∈ Set.Icc (-1 : ℝ) 1) ∧ (σ = 1 ∨ σ = -1) ∧
        ∀ j, g (η j) - ω * η j = σ * (-1 : ℝ) ^ (j : ℕ) * α := by
    intro hlt_n
    refine exists_phase_equioscillation_of_perturb (K := 2 * p.natDegree + 1)
      hg_smooth.continuous hα_pos hα_lt hu_sin.symm fun s ↦ ?_
    obtain ⟨⟨B, c⟩, hbc_eq⟩ := surjective_extendedTangentCombine hp_imag s
    obtain ⟨q, hq_eq⟩ := surjective_unitaryTangentMap hp0 hp_imag hcop B
    obtain ⟨t₀, C_q, ht₀, hCq, hpert_q⟩ := cayley_poly_perturb hp_imag hg_ratio q
    set D : ℝ → ℝ := fun x ↦ (2 - x) * ‖p.eval (Complex.I * (x : ℂ))‖ ^ 2 / 2
    have hD_cont : ContinuousOn D (Set.Icc (-1 : ℝ) 1) :=
      (((continuous_const.sub continuous_id).mul
        ((p.continuous.comp (continuous_const.mul Complex.continuous_ofReal)).norm.pow
          2)).div_const 2).continuousOn
    have hD_pos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < D x := fun x hx ↦
      div_pos (mul_pos (by linarith [hx.2]) (pow_pos (norm_pos_iff.mpr (hp_imag x)) 2)) two_pos
    refine ⟨D, t₀, C_q + 2 * c ^ 2, hD_cont, hD_pos, ht₀, by positivity, fun t ht ↦ ?_⟩
    set φ_t : ℝ → ℝ := fun x ↦
      g x - 2 * Real.arctan ((t * (q.1.eval (Complex.I * (x : ℂ)) /
          p.eval (Complex.I * (x : ℂ))).im) /
        (1 + t * (q.1.eval (Complex.I * (x : ℂ)) / p.eval (Complex.I * (x : ℂ))).re))
    obtain ⟨hpt_ne, hpt_rat, hφ_err⟩ := hpert_q t ht
    set p_t : ℂ[X] := p + Polynomial.C (t : ℂ) * q.1
    set G_t : ℂ[X] := Polynomial.C Complex.I *
      (Polynomial.X - Polynomial.C (((c * t : ℝ) : ℂ) + 2 * Complex.I))
    set P_t : ℂ[X] := G_t * p_t
    have hGt_eval : ∀ x : ℝ, G_t.eval (Complex.I * (x : ℂ)) =
        ((2 - x : ℝ) : ℂ) - Complex.I * ((c * t : ℝ) : ℂ) := fun x ↦ by
      simp only [G_t, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
        Polynomial.eval_X]
      push_cast; linear_combination -(2 - (x : ℂ)) * Complex.I_sq
    have hGt_ne : ∀ x ∈ Set.Icc (-1 : ℝ) 1, G_t.eval (Complex.I * (x : ℂ)) ≠ 0 := fun x hx h0 ↦ by
      have hre := congrArg Complex.re (hGt_eval x ▸ h0)
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, one_mul, Complex.ofReal_im, sub_zero, Complex.zero_re] at hre
      linarith [hx.2]
    have hPt_ne : ∀ x ∈ Set.Icc (-1 : ℝ) 1, P_t.eval (Complex.I * (x : ℂ)) ≠ 0 := fun x hx ↦ by
      rw [Polynomial.eval_mul]; exact mul_ne_zero (hGt_ne x hx) (hpt_ne x hx)
    have hPt_0 : P_t ≠ 0 := fun h0 ↦ hPt_ne 0 ⟨by norm_num, by norm_num⟩ (by simp [h0])
    have hPt_deg : P_t.natDegree ≤ n := by
      refine Polynomial.natDegree_mul_le.trans ?_
      have hG_deg : G_t.natDegree ≤ 1 :=
        (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_sub_C _).le
      have hpt_deg : p_t.natDegree ≤ p.natDegree :=
        (Polynomial.natDegree_add_le _ _).trans (max_le le_rfl
          ((Polynomial.natDegree_C_mul_le _ _).trans
            (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp q.2))))
      omega
    set ψ_t : ℝ → ℝ := fun x ↦ φ_t x + 2 * Real.arctan ((c * t) / (2 - x))
    refine ⟨algebraMap ℂ[X] (RatFunc ℂ) (paraConj P_t) / algebraMap ℂ[X] (RatFunc ℂ) P_t, ψ_t,
      paraConj_div_mem_unitaryApproxClass hPt_deg hPt_0, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [ratEval_div_algebraMap_of_eval_ne_zero (hPt_ne x hx), paraConj_mul,
        Polynomial.eval_mul, Polynomial.eval_mul, mul_div_mul_comm, hpt_rat x hx,
        eval_paraConj_imag, hGt_eval x]
      have hstar_G : star (((2 - x : ℝ) : ℂ) - Complex.I * ((c * t : ℝ) : ℂ)) =
          ((2 - x : ℝ) : ℂ) + Complex.I * ((c * t : ℝ) : ℂ) := by simp
      have h2x_ne : (2 - x : ℝ) ≠ 0 := by linarith [hx.2]
      rw [hstar_G, cayley_unitary_eq_exp_two_arctan h2x_ne, mul_comm, ← Complex.exp_add]
      congr 1; dsimp [ψ_t, φ_t]; push_cast; ring
    · have hs_eval : s.1.eval x =
          (2 - x) * (unitaryTangentMap p q).1.eval x -
            c * ‖p.eval (Complex.I * (x : ℂ))‖ ^ 2 := by
        have h1 := congrArg (fun u : Polynomial.degreeLE ℝ ((2 * p.natDegree + 1 : ℕ)) ↦
          u.1.eval x) hbc_eq
        simp only [extendedTangentCombine, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.eval_sub,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, eval_normSqImagPoly] at h1
        rw [← hq_eq] at h1; exact h1.symm
      set L_x : ℝ := g x - t * ((unitaryTangentMap p q).1.eval x /
        (‖p.eval (Complex.I * (x : ℂ))‖ ^ 2 / 2))
      have hlin_split : g x - t * (s.1.eval x / D x) = L_x + 2 * ((c * t) / (2 - x)) := by
        rw [hs_eval]; dsimp [D, L_x]
        have h2x_ne : (2 - x : ℝ) ≠ 0 := by linarith [hx.2]
        have hp_norm_ne : ‖p.eval (Complex.I * (x : ℂ))‖ ≠ 0 := norm_ne_zero_iff.mpr (hp_imag x)
        field_simp [h2x_ne, hp_norm_ne]; ring
      rw [hlin_split, show ψ_t x - (L_x + 2 * ((c * t) / (2 - x))) =
        (φ_t x - L_x) + 2 * (Real.arctan ((c * t) / (2 - x)) - (c * t) / (2 - x)) by
        dsimp [ψ_t]; ring, add_mul]
      have herr1 : |φ_t x - L_x| ≤ C_q * t ^ 2 := hφ_err x hx
      have herr2 : |2 * (Real.arctan ((c * t) / (2 - x)) - (c * t) / (2 - x))| ≤
          2 * c ^ 2 * t ^ 2 := by
        rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
        have hsq := abs_arctan_sub_le_sq ((c * t) / (2 - x))
        have hle_ct : ((c * t) / (2 - x)) ^ 2 ≤ c ^ 2 * t ^ 2 := by
          rw [div_pow, mul_pow]; exact div_le_self (by positivity) (by nlinarith [hx.2])
        linarith
      linarith [abs_add_le (φ_t x - L_x)
        (2 * (Real.arctan ((c * t) / (2 - x)) - (c * t) / (2 - x)))]
  exact ⟨p, g, a, b, hp_deg, hp0, hp_imag, hcop, hr_eq, hg_smooth, ha_ne, hrat_g, hg_lt_pi,
    hg_deriv, ⟨hα_pos, hα_lt⟩, hu_sin, halt_base, halt_ext⟩

end Papers.arxiv_2410_06903
