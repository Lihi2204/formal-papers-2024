module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark J. Crumpton, Tim R. Würfel, "Spectral
   density of complex eigenvalues and associated mean eigenvector self-overlaps at the edge of
   elliptic Ginibre ensembles", arXiv:2405.02103 (v1), https://arxiv.org/abs/2405.02103.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_02103.Defs

import PaperLib.Probability.RandomMatrixUniversality.AiryAsymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# Complex Hermite Edge Asymptotics in the Weak Non-Hermiticity Regime

This module proves, under standard Lean axioms, the complex Fourier integral representation of the
probabilists' Hermite polynomials `He_k(w)` for arbitrary `w ∈ ℂ`, its horizontal contour shift,
the pointwise Airy edge limit of the weak non-Hermiticity (WNH) Hermite summand at
`k_N(t) = N - 1 - ⌊t N^{1/3}⌋`, and a uniform upper bound on compact windows
`N - k ≤ M N^{1/3}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_02103

open Complex Real MeasureTheory Filter Set Topology

/-! ### Rescaled WNH Hermite Summand -/

/-- Rescaled `k`-th Hermite summand in the WNH edge scaling:
`wnhTerm N κ x y k = N^{-1/3} * prefactorUE(τ_N, z_N) * ‖h_k(z_N, τ_N)‖² / k!`. -/
def wnhTerm (N : ℕ) (κ x y : ℝ) (k : ℕ) : ℝ :=
  (N : ℝ) ^ (-(1 / 3 : ℝ)) *
    prefactorUE (wnhTau N κ) (wnhEdgePoint N x y) *
    (‖scaledHermite k (wnhEdgePoint N x y) (wnhTau N κ)‖ ^ 2 / (k.factorial : ℝ))

/-- Definitional expansion of `wnhTerm`. -/
theorem wnhTerm_def (N : ℕ) (κ x y : ℝ) (k : ℕ) :
    wnhTerm N κ x y k =
      (N : ℝ) ^ (-(1 / 3 : ℝ)) *
        prefactorUE (wnhTau N κ) (wnhEdgePoint N x y) *
        (‖scaledHermite k (wnhEdgePoint N x y) (wnhTau N κ)‖ ^ 2 / (k.factorial : ℝ)) := by rfl

/-- Nonnegativity of `wnhTerm N κ x y k` for `0 < κ < N`. -/
theorem wnhTerm_nonneg (N : ℕ) {κ : ℝ} (hκ : 0 < κ) (x y : ℝ) (k : ℕ)
    (hN : κ < (N : ℝ)) : 0 ≤ wnhTerm N κ x y k := by
  rw [wnhTerm_def]
  have hNpos : (0 : ℝ) < (N : ℝ) := hκ.trans hN
  have hτ_abs : |wnhTau N κ| < 1 := by
    rw [wnhTau_def, abs_lt]
    exact ⟨by linarith [(div_lt_one hNpos).mpr hN], by linarith [div_pos hκ hNpos]⟩
  have hpre : 0 < prefactorUE (wnhTau N κ) (wnhEdgePoint N x y) :=
    prefactorUE_pos hτ_abs (wnhEdgePoint N x y)
  positivity

/-! ### Elementary Real and Complex Analytic Helpers -/

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (hf0 : 0 ≤ f 0)
    (hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ici (0 : ℝ), 0 ≤ f' x) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t :=
  hf0.trans <| monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [(hd x (interior_subset hx)).deriv]; exact hf' x (interior_subset hx))
    (by simp) ht ht

private lemma hasDerivAt_log_one_add {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + x)) x := by
  simpa using ((hasDerivAt_id' x).const_add (1 : ℝ)).log (by linarith)

private lemma hasDerivAt_pow_div_const (k : ℕ) (c : ℝ) (hc : c = (k + 1 : ℝ)) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y ^ (k + 1) / c) (x ^ k) x := by
  have hne : c ≠ 0 := by rw [hc]; positivity
  convert (hasDerivAt_pow (k + 1) x).div_const c using 1
  rw [hc]; push_cast; field_simp [hne]

private lemma quad_le_log_one_add {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 2 / 2 ≤ Real.log (1 + t) := by
  have h := nonneg_of_hasDerivAt_nonneg (f := fun x ↦ Real.log (1 + x) - (x - x ^ 2 / 2))
    (f' := fun x ↦ x ^ 2 / (1 + x)) (by simp) (fun x hx ↦ by
      convert (hasDerivAt_log_one_add (mem_Ici.mp hx)).fun_sub
        ((hasDerivAt_id' x).fun_sub (hasDerivAt_pow_div_const 1 2 (by norm_num) x)) using 1
      field_simp [(by linarith [mem_Ici.mp hx] : (1 + x : ℝ) ≠ 0)]; ring)
    (fun x hx ↦ by have := mem_Ici.mp hx; positivity) ht
  linarith

private lemma log_one_add_le_cubic {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t) ≤ t - t ^ 2 / 2 + t ^ 3 / 3 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun x ↦ x - x ^ 2 / 2 + x ^ 3 / 3 - Real.log (1 + x))
    (f' := fun x ↦ x ^ 3 / (1 + x)) (by simp) (fun x hx ↦ by
      convert (((hasDerivAt_id' x).fun_sub
        (hasDerivAt_pow_div_const 1 2 (by norm_num) x)).fun_add
        (hasDerivAt_pow_div_const 2 3 (by norm_num) x)).fun_sub
        (hasDerivAt_log_one_add (mem_Ici.mp hx)) using 1
      field_simp [(by linarith [mem_Ici.mp hx] : (1 + x : ℝ) ≠ 0)]; ring)
    (fun x hx ↦ by have := mem_Ici.mp hx; positivity) ht
  linarith

private lemma quartic_le_log_one_add {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4 ≤ Real.log (1 + t) := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun x ↦ Real.log (1 + x) - (x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4))
    (f' := fun x ↦ x ^ 4 / (1 + x)) (by simp) (fun x hx ↦ by
      convert (hasDerivAt_log_one_add (mem_Ici.mp hx)).fun_sub
        ((((hasDerivAt_id' x).fun_sub (hasDerivAt_pow_div_const 1 2 (by norm_num) x)).fun_add
          (hasDerivAt_pow_div_const 2 3 (by norm_num) x)).fun_sub
          (hasDerivAt_pow_div_const 3 4 (by norm_num) x)) using 1
      field_simp [(by linarith [mem_Ici.mp hx] : (1 + x : ℝ) ≠ 0)]; ring)
    (fun x hx ↦ by have := mem_Ici.mp hx; positivity) ht
  linarith

private lemma abs_arctan_sub_cubic_le (θ : ℝ) :
    |Real.arctan θ - (θ - θ ^ 3 / 3)| ≤ |θ| ^ 5 / 5 := by
  have hpos_case : ∀ x : ℝ, 0 ≤ x →
      0 ≤ Real.arctan x - (x - x ^ 3 / 3) ∧
        Real.arctan x - (x - x ^ 3 / 3) ≤ x ^ 5 / 5 := fun x hx ↦ by
    have hfd : ∀ y : ℝ, HasDerivAt (fun z ↦ Real.arctan z - (z - z ^ 3 / 3))
        (y ^ 4 / (1 + y ^ 2)) y := fun y ↦ by
      have hne : (1 + y ^ 2 : ℝ) ≠ 0 := by positivity
      convert (Real.hasDerivAt_arctan y).fun_sub
        ((hasDerivAt_id' y).fun_sub (hasDerivAt_pow_div_const 2 3 (by norm_num) y)) using 1
      field_simp [hne]; ring
    refine ⟨nonneg_of_hasDerivAt_nonneg (by simp) (fun y _ ↦ hfd y)
      (fun _ _ ↦ by positivity) hx, ?_⟩
    have h2 := nonneg_of_hasDerivAt_nonneg
      (f := fun z ↦ z ^ 5 / 5 - (Real.arctan z - (z - z ^ 3 / 3)))
      (f' := fun y ↦ y ^ 6 / (1 + y ^ 2)) (by simp) (fun y _ ↦ by
        have hne : (1 + y ^ 2 : ℝ) ≠ 0 := by positivity
        convert (hasDerivAt_pow_div_const 4 5 (by norm_num) y).fun_sub (hfd y) using 1
        field_simp [hne]; ring) (fun _ _ ↦ by positivity) hx
    linarith
  rcases le_total 0 θ with hθ | hθ
  · obtain ⟨h1, h2⟩ := hpos_case θ hθ; rw [abs_of_nonneg h1, abs_of_nonneg hθ]; exact h2
  · obtain ⟨h1, h2⟩ := hpos_case (-θ) (neg_nonneg.mpr hθ)
    rw [show Real.arctan (-θ) - (-θ - (-θ) ^ 3 / 3) =
        -(Real.arctan θ - (θ - θ ^ 3 / 3)) by rw [Real.arctan_neg]; ring] at h1 h2
    rw [← abs_neg, abs_of_nonneg h1, ← abs_neg, abs_of_nonneg (neg_nonneg.mpr hθ)]; exact h2

private lemma one_sub_I_mul_pow (n : ℕ) (θ : ℝ) :
    (1 - Complex.I * (θ : ℂ)) ^ n =
      Complex.exp ((((n : ℝ) / 2 * Real.log (1 + θ ^ 2) : ℝ) : ℂ) -
        Complex.I * (((n : ℝ) * Real.arctan θ : ℝ) : ℂ)) := by
  have h1 : Complex.exp (((Real.log (1 + θ ^ 2) / 2 : ℝ) : ℂ) -
      Complex.I * ((Real.arctan θ : ℝ) : ℂ)) = 1 - Complex.I * (θ : ℂ) := by
    have hpos : 0 < 1 + θ ^ 2 := by positivity
    have hsp : 0 < Real.sqrt (1 + θ ^ 2) := Real.sqrt_pos.mpr hpos
    rw [show (((Real.log (1 + θ ^ 2) / 2 : ℝ) : ℂ) - Complex.I * ((Real.arctan θ : ℝ) : ℂ)) =
        ((Real.log (1 + θ ^ 2) / 2 : ℝ) : ℂ) + ((-Real.arctan θ : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
      Complex.exp_add, ← Complex.ofReal_exp,
      show Real.exp (Real.log (1 + θ ^ 2) / 2) = Real.sqrt (1 + θ ^ 2) by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos, div_eq_mul_inv]; ring_nf,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_arctan, Real.sin_arctan]
    apply Complex.ext <;> simp [mul_inv_cancel₀ hsp.ne', mul_div_cancel₀ _ hsp.ne']
  rw [← h1, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

private lemma integrable_abs_pow_mul_exp_neg_mul_sq (m : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun t : ℝ ↦ |t| ^ m * Real.exp (-b * t ^ 2)) :=
  ((integrable_rpow_mul_exp_neg_mul_sq hb (s := (m : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) m])).norm).congr
    (ae_of_all _ fun t ↦ by simp [Real.rpow_natCast, abs_of_pos (Real.exp_pos _)])

private lemma pow_add_le_two_pow_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℕ) :
    (a + b) ^ m ≤ (2 : ℝ) ^ m * (a ^ m + b ^ m) := by
  have h1 := (pow_le_pow_left₀ (by linarith)
    (by linarith [le_max_left a b, le_max_right a b] : a + b ≤ 2 * max a b) m).trans_eq
    (mul_pow 2 _ m)
  have h2 : (max a b) ^ m ≤ a ^ m + b ^ m := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; linarith [pow_nonneg ha m]
    · rw [max_eq_left hba]; linarith [pow_nonneg hb m]
  exact h1.trans (by gcongr)

/-! ### Step 1: Complex Fourier Integral for `Polynomial.hermite` and Contour Shift -/

private def complexHermiteIntegrand (k : ℕ) (w z : ℂ) : ℂ :=
  (-Complex.I * z) ^ k * Complex.exp (-(z ^ 2 / 2) + Complex.I * w * z)

private lemma complexHermite_exp_re (w : ℂ) (s v : ℝ) :
    (-(((s : ℂ) + Complex.I * (v : ℂ)) ^ 2 / 2) +
      Complex.I * w * ((s : ℂ) + Complex.I * (v : ℂ))).re =
      v ^ 2 / 2 - w.re * v - w.im * s - s ^ 2 / 2 := by
  simp only [Complex.add_re, Complex.neg_re, Complex.div_ofNat_re, sq, Complex.mul_re,
    Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  ring

private lemma complexHermiteIntegrand_norm_le (k : ℕ) (w : ℂ) (s v c : ℝ) (hv : |v| ≤ |c|) :
    ‖complexHermiteIntegrand k w ((s : ℂ) + Complex.I * (v : ℂ))‖ ≤
      Real.exp (c ^ 2 / 2 + |w.re| * |c| + w.im ^ 2) * (2 : ℝ) ^ k *
        (|s| ^ k * Real.exp (-(1 / 4 : ℝ) * s ^ 2) +
          |c| ^ k * Real.exp (-(1 / 4 : ℝ) * s ^ 2)) := by
  simp only [complexHermiteIntegrand, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_exp, complexHermite_exp_re]
  have hpow : ‖(s : ℂ) + Complex.I * (v : ℂ)‖ ^ k ≤ (2 : ℝ) ^ k * (|s| ^ k + |c| ^ k) :=
    (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_add_le _ _).trans (by simp; linarith) :
        ‖(s : ℂ) + Complex.I * (v : ℂ)‖ ≤ |s| + |c|) k).trans
      (pow_add_le_two_pow_mul (abs_nonneg s) (abs_nonneg c) k)
  have hv2 : v ^ 2 ≤ c ^ 2 := by
    rw [← sq_abs v, ← sq_abs c]; exact pow_le_pow_left₀ (abs_nonneg v) hv 2
  have hwv : -w.re * v ≤ |w.re| * |c| := by
    linarith [(neg_le_abs (w.re * v)).trans_eq (abs_mul w.re v),
      mul_le_mul_of_nonneg_left hv (abs_nonneg w.re)]
  have hsq : -w.im * s - s ^ 2 / 2 ≤ w.im ^ 2 - (1 / 4 : ℝ) * s ^ 2 := by
    nlinarith [sq_nonneg (s / 2 + w.im)]
  have hexp : Real.exp (v ^ 2 / 2 - w.re * v - w.im * s - s ^ 2 / 2) ≤
      Real.exp (c ^ 2 / 2 + |w.re| * |c| + w.im ^ 2) * Real.exp (-(1 / 4 : ℝ) * s ^ 2) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  exact (mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity)).trans_eq (by ring)

private lemma integrable_complexHermiteIntegrand (k : ℕ) (w : ℂ) (c : ℝ) :
    Integrable (fun s : ℝ ↦ complexHermiteIntegrand k w ((s : ℂ) + Complex.I * (c : ℂ))) :=
  Integrable.mono'
    (((integrable_abs_pow_mul_exp_neg_mul_sq k (by norm_num)).add
      ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _)).const_mul _)
    (by unfold complexHermiteIntegrand; fun_prop : Continuous _).aestronglyMeasurable
    (ae_of_all _ fun s ↦ complexHermiteIntegrand_norm_le k w s c c le_rfl)

private lemma tendsto_complexHermiteIntegrand_cocompact (k : ℕ) (w : ℂ) :
    Tendsto (fun t : ℝ ↦ complexHermiteIntegrand k w (t : ℂ)) (cocompact ℝ) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hpow : Tendsto (fun t : ℝ ↦ |t| ^ k * Real.exp (-(1 / 4 : ℝ) * t ^ 2))
      (cocompact ℝ) (𝓝 0) :=
    (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := (1 / 4 : ℝ)) (by norm_num)
      (s := (k : ℝ))).congr fun _ ↦ by simp only [Real.rpow_natCast]
  have h0 : Tendsto (fun t : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * t ^ 2)) (cocompact ℝ) (𝓝 0) := by
    simpa only [pow_zero, one_mul] using
      (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := (1 / 4 : ℝ)) (by norm_num)
        (s := (0 : ℝ))).congr fun _ ↦ by simp
  have hdom : Tendsto (fun t : ℝ ↦
      Real.exp (0 ^ 2 / 2 + |w.re| * |0| + w.im ^ 2) * (2 : ℝ) ^ k *
        (|t| ^ k * Real.exp (-(1 / 4 : ℝ) * t ^ 2) +
          |0| ^ k * Real.exp (-(1 / 4 : ℝ) * t ^ 2))) (cocompact ℝ) (𝓝 0) := by
    simpa using (hpow.add (h0.const_mul (|(0 : ℝ)| ^ k))).const_mul _
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hdom
  simpa using complexHermiteIntegrand_norm_le k w t 0 0 le_rfl

private lemma hasDerivAt_complexHermite_exp (w : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (-((s : ℂ) ^ 2 / 2) + Complex.I * w * (s : ℂ)))
      (Complex.exp (-((t : ℂ) ^ 2 / 2) + Complex.I * w * (t : ℂ)) *
        (-(t : ℂ) + Complex.I * w)) t := by
  have hof : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := (hasDerivAt_id' t).ofReal_comp
  have h1 : HasDerivAt (fun s : ℝ ↦ -((s : ℂ) ^ 2 / 2)) (-(t : ℂ)) t := by
    convert ((hof.fun_pow 2).div_const (2 : ℂ)).neg using 1; ring
  exact (h1.fun_add (by simpa using hof.const_mul (Complex.I * w))).cexp

private lemma integral_complexHermiteIntegrand_one (w : ℂ) :
    ∫ t : ℝ, complexHermiteIntegrand 1 w (t : ℂ) =
      w * ∫ t : ℝ, complexHermiteIntegrand 0 w (t : ℂ) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ complexHermiteIntegrand 0 w (s : ℂ))
      (Complex.I * (w * complexHermiteIntegrand 0 w (t : ℂ) -
        complexHermiteIntegrand 1 w (t : ℂ))) t := fun t ↦ by
    simp only [complexHermiteIntegrand, pow_zero, one_mul, pow_one]
    convert hasDerivAt_complexHermite_exp w t using 1; ring_nf; rw [Complex.I_sq]; ring
  have hint0 : Integrable (fun t : ℝ ↦ complexHermiteIntegrand 0 w (t : ℂ)) := by
    simpa using integrable_complexHermiteIntegrand 0 w 0
  have hint1 : Integrable (fun t : ℝ ↦ complexHermiteIntegrand 1 w (t : ℂ)) := by
    simpa using integrable_complexHermiteIntegrand 1 w 0
  have hzero := integral_of_hasDerivAt_of_tendsto hderiv
    (((hint0.const_mul w).sub hint1).const_mul Complex.I)
    ((tendsto_complexHermiteIntegrand_cocompact 0 w).comp atBot_le_cocompact)
    ((tendsto_complexHermiteIntegrand_cocompact 0 w).comp atTop_le_cocompact)
  rw [sub_self, integral_const_mul, integral_sub (hint0.const_mul w) hint1,
    integral_const_mul] at hzero
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left Complex.I_ne_zero)).symm

private lemma integral_complexHermiteIntegrand_add_two (k : ℕ) (w : ℂ) :
    ∫ t : ℝ, complexHermiteIntegrand (k + 2) w (t : ℂ) =
      w * (∫ t : ℝ, complexHermiteIntegrand (k + 1) w (t : ℂ)) -
        ((k + 1 : ℕ) : ℂ) * ∫ t : ℝ, complexHermiteIntegrand k w (t : ℂ) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ complexHermiteIntegrand (k + 1) w (s : ℂ))
      (Complex.I * (w * complexHermiteIntegrand (k + 1) w (t : ℂ) -
        ((k + 1 : ℕ) : ℂ) * complexHermiteIntegrand k w (t : ℂ) -
        complexHermiteIntegrand (k + 2) w (t : ℂ))) t := fun t ↦ by
    have hpow : HasDerivAt (fun s : ℝ ↦ (-Complex.I * (s : ℂ)) ^ (k + 1))
        (((k + 1 : ℕ) : ℂ) * (-Complex.I * (t : ℂ)) ^ k * (-Complex.I)) t := by
      simpa using (by simpa using ((hasDerivAt_id' t).ofReal_comp).const_mul (-Complex.I) :
        HasDerivAt (fun s : ℝ ↦ -Complex.I * (s : ℂ)) (-Complex.I) t).fun_pow (k + 1)
    simp only [complexHermiteIntegrand]
    convert hpow.fun_mul (hasDerivAt_complexHermite_exp w t) using 1
    rw [show (-Complex.I * (t : ℂ)) ^ (k + 2) =
        (-Complex.I * (t : ℂ)) ^ (k + 1) * (-Complex.I * (t : ℂ)) by rw [pow_succ]]
    ring_nf; rw [show Complex.I ^ 3 = Complex.I ^ 2 * Complex.I by ring, Complex.I_sq]; ring
  have hint : ∀ m : ℕ, Integrable (fun t : ℝ ↦ complexHermiteIntegrand m w (t : ℂ)) := fun m ↦ by
    simpa using integrable_complexHermiteIntegrand m w 0
  have h10 : Integrable (fun t : ℝ ↦ w * complexHermiteIntegrand (k + 1) w (t : ℂ) -
      ((k + 1 : ℕ) : ℂ) * complexHermiteIntegrand k w (t : ℂ)) :=
    ((hint (k + 1)).const_mul w).sub ((hint k).const_mul ((k + 1 : ℕ) : ℂ))
  have hzero := integral_of_hasDerivAt_of_tendsto hderiv
    ((h10.sub (hint (k + 2))).const_mul Complex.I)
    ((tendsto_complexHermiteIntegrand_cocompact (k + 1) w).comp atBot_le_cocompact)
    ((tendsto_complexHermiteIntegrand_cocompact (k + 1) w).comp atTop_le_cocompact)
  rw [sub_self, integral_const_mul, integral_sub h10 (hint (k + 2)),
    integral_sub ((hint (k + 1)).const_mul w) ((hint k).const_mul ((k + 1 : ℕ) : ℂ)),
    integral_const_mul, integral_const_mul] at hzero
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left Complex.I_ne_zero)).symm

/-- Complex Fourier integral representation of the probabilists' Hermite polynomial (Eq. 3.1):
`He_k(w) = (2π)^{-1/2} exp(w² / 2) ∫_{-∞}^∞ (-i t)^k exp(-t² / 2 + i w t) dt`, for all `w : ℂ`. -/
theorem hermite_eq_complex_fourier (k : ℕ) (w : ℂ) :
    Polynomial.aeval w (Polynomial.hermite k) =
      ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹) * Complex.exp (w ^ 2 / 2) *
        ∫ t : ℝ, (-Complex.I * (t : ℂ)) ^ k *
          Complex.exp (-((t : ℂ) ^ 2 / 2) + Complex.I * w * (t : ℂ)) := by
  have hsqrt_ne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  suffices h : ∫ t : ℝ, complexHermiteIntegrand k w (t : ℂ) =
      (Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (-(w ^ 2 / 2)) *
        Polynomial.aeval w (Polynomial.hermite k) by
    change _ = ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹) * Complex.exp (w ^ 2 / 2) *
      ∫ t : ℝ, complexHermiteIntegrand k w (t : ℂ)
    rw [h]
    have hexp : Complex.exp (w ^ 2 / 2) * Complex.exp (-(w ^ 2 / 2)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    calc
      Polynomial.aeval w (Polynomial.hermite k)
          = ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * (Real.sqrt (2 * Real.pi) : ℂ)) *
              (Complex.exp (w ^ 2 / 2) * Complex.exp (-(w ^ 2 / 2))) *
              Polynomial.aeval w (Polynomial.hermite k) := by
            rw [inv_mul_cancel₀ hsqrt_ne, hexp, one_mul, one_mul]
      _ = _ := by ring
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      simp only [complexHermiteIntegrand, pow_zero, one_mul, Polynomial.hermite_zero, map_one,
        mul_one]
      rw [show (fun t : ℝ ↦ Complex.exp (-((t : ℂ) ^ 2 / 2) + Complex.I * w * (t : ℂ))) =
          fun t : ℝ ↦ Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) ^ 2 + (Complex.I * w) * (t : ℂ) + 0)
          by funext t; congr 1; ring,
        integral_cexp_quadratic (b := -(1 / 2 : ℂ)) (by norm_num) (Complex.I * w) 0]
      congr 1
      · rw [show (Real.pi : ℂ) / -(-(1 / 2 : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
          Real.sqrt_eq_rpow, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
          ← Complex.ofReal_cpow (by positivity)]
      · congr 1
        calc
          0 - (Complex.I * w) ^ 2 / (4 * -(1 / 2 : ℂ))
              = -(Complex.I ^ 2 * w ^ 2) / (-2 : ℂ) := by ring
          _ = -(w ^ 2 / 2) := by rw [Complex.I_sq]; ring
    | 1 =>
      rw [integral_complexHermiteIntegrand_one, ih 0 (by omega)]
      simp only [Polynomial.hermite_zero, Polynomial.hermite_one, map_one, Polynomial.aeval_X]
      ring
    | m + 2 =>
      rw [integral_complexHermiteIntegrand_add_two, ih (m + 1) (by omega), ih m (by omega),
        Polynomial.hermite_add_two, map_sub, map_mul, Polynomial.aeval_X,
        map_nsmul, nsmul_eq_mul]
      ring

/-- Horizontal contour shift `t ↦ s + i c` of the complex Hermite Fourier integral. -/
theorem hermite_complex_fourier_shift (k : ℕ) (w : ℂ) (c : ℝ) :
    ∫ t : ℝ, (-Complex.I * (t : ℂ)) ^ k *
        Complex.exp (-((t : ℂ) ^ 2 / 2) + Complex.I * w * (t : ℂ)) =
      ∫ s : ℝ, (-Complex.I * ((s : ℂ) + Complex.I * (c : ℂ))) ^ k *
        Complex.exp (-(((s : ℂ) + Complex.I * (c : ℂ)) ^ 2 / 2) +
          Complex.I * w * ((s : ℂ) + Complex.I * (c : ℂ))) := by
  let f : ℂ → ℂ := complexHermiteIntegrand k w
  have hrect : ∀ R : ℝ,
      (∫ x : ℝ in -R..R, f (x : ℂ)) - (∫ x : ℝ in -R..R, f ((x : ℂ) + (c : ℂ) * Complex.I)) +
        Complex.I * (∫ v : ℝ in (0 : ℝ)..c, f ((R : ℂ) + (v : ℂ) * Complex.I)) -
        Complex.I * (∫ v : ℝ in (0 : ℝ)..c, f ((-R : ℂ) + (v : ℂ) * Complex.I)) = 0 := fun R ↦ by
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (-(R : ℂ))
      ((R : ℂ) + (c : ℂ) * Complex.I)
      (by unfold f complexHermiteIntegrand; fun_prop : Differentiable ℂ f).differentiableOn
    simpa only [Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero,
      Complex.ofReal_zero, zero_mul, add_zero, Complex.add_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.I_im, sub_zero, Complex.add_im, Complex.mul_im, mul_one, zero_add,
      smul_eq_mul, Complex.ofReal_neg] using h
  have h_vert : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun R : ℝ ↦ ∫ v : ℝ in (0 : ℝ)..c,
        f (((sgn * R : ℝ) : ℂ) + (v : ℂ) * Complex.I)) atTop (𝓝 0) := fun sgn hsgn ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set M : ℝ := |c| * Real.exp (c ^ 2 / 2 + |w.re| * |c| + w.im ^ 2) * (2 : ℝ) ^ k
    have hpow_lim : ∀ m : ℕ,
        Tendsto (fun R : ℝ ↦ |R| ^ m * Real.exp (-(1 / 4 : ℝ) * R ^ 2)) atTop (𝓝 0) := fun m ↦
      ((tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := (1 / 4 : ℝ)) (by norm_num)
        (s := (m : ℝ))).comp atTop_le_cocompact).congr fun _ ↦ by
        simp only [Function.comp_def, Real.rpow_natCast]
    have hdom : Tendsto (fun R : ℝ ↦
        M * (|R| ^ k * Real.exp (-(1 / 4 : ℝ) * R ^ 2) +
          |c| ^ k * Real.exp (-(1 / 4 : ℝ) * R ^ 2))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun R : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * R ^ 2)) atTop (𝓝 0) := by
        simpa only [pow_zero, one_mul] using hpow_lim 0
      simpa using ((hpow_lim k).add (h0.const_mul (|c| ^ k))).const_mul M
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun R ↦ ?_) hdom
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := c)
      (C := Real.exp (c ^ 2 / 2 + |w.re| * |c| + w.im ^ 2) * (2 : ℝ) ^ k *
        (|R| ^ k * Real.exp (-(1 / 4 : ℝ) * R ^ 2) +
          |c| ^ k * Real.exp (-(1 / 4 : ℝ) * R ^ 2)))
      (f := fun v : ℝ ↦ f (((sgn * R : ℝ) : ℂ) + (v : ℂ) * Complex.I)) fun v hv ↦ by
        have hv_le : |v| ≤ |c| := by
          rcases le_total 0 c with hc | hc
          · rw [Set.uIoc_of_le hc] at hv
            rw [abs_of_nonneg hv.1.le, abs_of_nonneg hc]; exact hv.2
          · rw [Set.uIoc_of_ge hc] at hv
            rw [abs_of_nonpos hv.2, abs_of_nonpos hc]; linarith [hv.1]
        have hbd := complexHermiteIntegrand_norm_le k w (sgn * R) v c hv_le
        rw [show |sgn * R| = |R| by rw [abs_mul, hsgn, one_mul],
          show (sgn * R) ^ 2 = R ^ 2 by rw [mul_pow, ← sq_abs sgn, hsgn]; ring] at hbd
        simpa only [f, mul_comm Complex.I (v : ℂ)] using hbd
    refine hle.trans_eq ?_; rw [sub_zero]; simp only [M]; ring
  have hleft : Tendsto (fun R : ℝ ↦ ∫ x : ℝ in -R..R, f (x : ℂ)) atTop
      (𝓝 (∫ t : ℝ, f (t : ℂ))) :=
    intervalIntegral_tendsto_integral (by simpa [f] using integrable_complexHermiteIntegrand k w 0)
      tendsto_neg_atTop_atBot tendsto_id
  have hright : Tendsto (fun R : ℝ ↦ ∫ x : ℝ in -R..R, f ((x : ℂ) + (c : ℂ) * Complex.I)) atTop
      (𝓝 (∫ s : ℝ, f ((s : ℂ) + (c : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral
      ((integrable_complexHermiteIntegrand k w c).congr (ae_of_all _ fun s ↦ by
        simp only [f, mul_comm Complex.I (c : ℂ)])) tendsto_neg_atTop_atBot tendsto_id
  have hv_pos : Tendsto (fun R : ℝ ↦ Complex.I *
      ∫ v : ℝ in (0 : ℝ)..c, f ((R : ℂ) + (v : ℂ) * Complex.I)) atTop (𝓝 0) := by
    simpa using (h_vert 1 (by norm_num)).const_mul Complex.I
  have hv_neg : Tendsto (fun R : ℝ ↦ Complex.I *
      ∫ v : ℝ in (0 : ℝ)..c, f ((-R : ℂ) + (v : ℂ) * Complex.I)) atTop (𝓝 0) := by
    simpa [neg_mul, one_mul] using (h_vert (-1) (by norm_num)).const_mul Complex.I
  have hzero := tendsto_nhds_unique (((hleft.sub hright).add hv_pos).sub hv_neg)
    (by simp_rw [hrect]; exact tendsto_const_nhds)
  have heq : ∫ t : ℝ, f (t : ℂ) = ∫ s : ℝ, f ((s : ℂ) + (c : ℂ) * Complex.I) :=
    sub_eq_zero.mp (by simpa using hzero)
  exact heq.trans (by
    congr 1; funext s; simp only [f, complexHermiteIntegrand, mul_comm Complex.I (c : ℂ)])

/-! ### Step 2: Complex Saddle-Point Reduction, Uniform Bound, and Airy Limit -/

private def rSixth (k : ℕ) : ℝ := (k : ℝ) ^ ((1 : ℝ) / 6)

private lemma rSixth_pos {k : ℕ} (hk : 1 ≤ k) : 0 < rSixth k := by unfold rSixth; positivity

private lemma one_le_rSixth {k : ℕ} (hk : 1 ≤ k) : 1 ≤ rSixth k :=
  Real.one_le_rpow (by exact_mod_cast hk) (by norm_num)

private lemma rSixth_cube {k : ℕ} (hk : 1 ≤ k) : (rSixth k) ^ 3 = Real.sqrt (k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  rw [rSixth, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hkpos.le]; norm_num

private lemma rSixth_six {k : ℕ} (hk : 1 ≤ k) : (rSixth k) ^ 6 = (k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  rw [rSixth, ← Real.rpow_natCast, ← Real.rpow_mul hkpos.le]; norm_num

private lemma rSixth_sq {k : ℕ} (hk : 1 ≤ k) : (rSixth k) ^ 2 = (k : ℝ) ^ ((1 : ℝ) / 3) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  rw [rSixth, ← Real.rpow_natCast, ← Real.rpow_mul hkpos.le]; norm_num

private lemma log_rSixth_le {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * Real.log (1 + 1 / (rSixth k) ^ 2) ≤ (rSixth k) ^ 4 - (rSixth k) ^ 2 / 2 + 1 / 3 := by
  have hr := rSixth_pos hk
  rw [← rSixth_six hk]
  calc
    _ ≤ (rSixth k) ^ 6 * (1 / (rSixth k) ^ 2 - (1 / (rSixth k) ^ 2) ^ 2 / 2 +
          (1 / (rSixth k) ^ 2) ^ 3 / 3) :=
      mul_le_mul_of_nonneg_left (log_one_add_le_cubic (by positivity)) (by positivity)
    _ = _ := by field_simp [hr.ne']

private def complexSaddleIntegrand (k : ℕ) (u v ξ : ℝ) : ℂ :=
  let r : ℝ := rSixth k
  let E : ℝ := -r ^ 4 + r ^ 2 / 2 - u + u ^ 2 / (4 * r ^ 2) + (k : ℝ) * Real.log (1 + 1 / r ^ 2)
  let θ : ℝ := ξ / (r ^ 2 + 1)
  Complex.exp ((E : ℂ) +
    (((k : ℝ) / 2 * Real.log (1 + θ ^ 2) - (ξ * r) ^ 2 / 2 - v * ξ : ℝ) : ℂ) +
    Complex.I * ((-(k : ℝ) * Real.arctan θ + (ξ * r) * (r ^ 3 + u / r - r) : ℝ) : ℂ))

private lemma continuous_complexSaddleIntegrand (k : ℕ) (u v : ℝ) :
    Continuous (complexSaddleIntegrand k u v) := by
  unfold complexSaddleIntegrand
  have hlog : Continuous (fun ξ : ℝ ↦ Real.log (1 + (ξ / ((rSixth k) ^ 2 + 1)) ^ 2)) :=
    Continuous.log (by fun_prop) (fun ξ ↦ by positivity)
  have hre : Continuous (fun ξ : ℝ ↦
      (k : ℝ) / 2 * Real.log (1 + (ξ / ((rSixth k) ^ 2 + 1)) ^ 2) -
        (ξ * rSixth k) ^ 2 / 2 - v * ξ) :=
    ((continuous_const.mul hlog).sub (by fun_prop)).sub (by fun_prop)
  exact Complex.continuous_exp.comp
    ((continuous_const.add (Complex.continuous_ofReal.comp hre)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop))))

private lemma norm_complexSaddleIntegrand_le {k : ℕ} (hk : 1 ≤ k) (u v ξ : ℝ) :
    ‖complexSaddleIntegrand k u v ξ‖ ≤
      Real.exp (1 / 3 - u + u ^ 2 / 4 + 2 * v ^ 2) * Real.exp (-(1 / 8 : ℝ) * ξ ^ 2) := by
  have hr := rSixth_pos hk
  have hr2_ge : 1 ≤ (rSixth k) ^ 2 := one_le_pow₀ (one_le_rSixth hk)
  have hr6 := rSixth_six hk
  set E : ℝ := -(rSixth k) ^ 4 + (rSixth k) ^ 2 / 2 - u + u ^ 2 / (4 * (rSixth k) ^ 2) +
    (k : ℝ) * Real.log (1 + 1 / (rSixth k) ^ 2)
  set θ : ℝ := ξ / ((rSixth k) ^ 2 + 1)
  have hnorm : ‖complexSaddleIntegrand k u v ξ‖ =
      Real.exp (E + ((k : ℝ) / 2 * Real.log (1 + θ ^ 2) - (ξ * rSixth k) ^ 2 / 2 - v * ξ)) := by
    simp only [complexSaddleIntegrand, Complex.norm_exp, E, θ]
    congr 1
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
  have hE_le : E ≤ 1 / 3 - u + u ^ 2 / 4 := by
    have hu2 : u ^ 2 / (4 * (rSixth k) ^ 2) ≤ u ^ 2 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq_nonneg u]
    simp only [E]; linarith only [log_rSixth_le hk, hu2]
  have hξ_le : (k : ℝ) / 2 * Real.log (1 + θ ^ 2) - (ξ * rSixth k) ^ 2 / 2 ≤
      -(1 / 4 : ℝ) * ξ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left
      (by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + θ ^ 2)] :
        Real.log (1 + θ ^ 2) ≤ θ ^ 2) (by positivity : (0 : ℝ) ≤ (k : ℝ) / 2)
    have h2 : (k : ℝ) / 2 * θ ^ 2 - (ξ * rSixth k) ^ 2 / 2 =
        -ξ ^ 2 * ((2 * (rSixth k) ^ 4 + (rSixth k) ^ 2) / (2 * ((rSixth k) ^ 2 + 1) ^ 2)) := by
      rw [← hr6]; simp only [θ]
      field_simp [(by positivity : (rSixth k) ^ 2 + 1 ≠ 0)]; ring
    have h3 : 1 / 4 ≤ (2 * (rSixth k) ^ 4 + (rSixth k) ^ 2) / (2 * ((rSixth k) ^ 2 + 1) ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
    nlinarith [sq_nonneg ξ]
  have hv_le : -(1 / 4 : ℝ) * ξ ^ 2 - v * ξ ≤ 2 * v ^ 2 - (1 / 8 : ℝ) * ξ ^ 2 := by
    nlinarith [sq_nonneg (ξ + 4 * v)]
  rw [hnorm, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [hE_le, hξ_le, hv_le])

private lemma norm_integral_complexSaddleIntegrand_le {k : ℕ} (hk : 1 ≤ k) (u v : ℝ) :
    ‖∫ ξ : ℝ, complexSaddleIntegrand k u v ξ‖ ≤
      Real.exp (1 / 3 - u + u ^ 2 / 4 + 2 * v ^ 2) * Real.sqrt (8 * Real.pi) := by
  have hrhs : Integrable (fun ξ : ℝ ↦
      Real.exp (1 / 3 - u + u ^ 2 / 4 + 2 * v ^ 2) * Real.exp (-(1 / 8 : ℝ) * ξ ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).const_mul _
  have hint_norm : Integrable (fun ξ : ℝ ↦ ‖complexSaddleIntegrand k u v ξ‖) :=
    Integrable.mono' hrhs (continuous_complexSaddleIntegrand k u v).norm.aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ by
        simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
          norm_complexSaddleIntegrand_le hk u v ξ)
  refine (norm_integral_le_integral_norm _).trans <|
    (integral_mono hint_norm hrhs (norm_complexSaddleIntegrand_le hk u v)).trans_eq ?_
  rw [integral_const_mul, integral_gaussian (1 / 8 : ℝ)]; congr 2; ring

private lemma norm_hermite_eq_saddle {k : ℕ} (hk : 1 ≤ k) (w : ℂ) :
    ‖Polynomial.aeval w (Polynomial.hermite k)‖ ^ 2 / (k.factorial : ℝ) =
      (2 * Real.pi * Stirling.stirlingSeq k * Real.sqrt (2 * (k : ℝ)))⁻¹ *
        (k : ℝ) ^ ((1 : ℝ) / 3) * Real.exp (w.re ^ 2 / 2 - w.im ^ 2) *
        ‖∫ ξ : ℝ, complexSaddleIntegrand k
          ((w.re - 2 * Real.sqrt (k : ℝ)) * rSixth k) (w.im * rSixth k) ξ‖ ^ 2 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hr := rSixth_pos hk; have hr3 := rSixth_cube hk
  have hr6 := rSixth_six hk; have hr2 := rSixth_sq hk
  set r : ℝ := rSixth k
  set c : ℝ := r ^ 3 + r
  set u : ℝ := (w.re - 2 * Real.sqrt (k : ℝ)) * r
  set v : ℝ := w.im * r
  set E : ℝ := -r ^ 4 + r ^ 2 / 2 - u + u ^ 2 / (4 * r ^ 2) +
    (k : ℝ) * Real.log (1 + 1 / r ^ 2)
  have hc_pos : 0 < c := by positivity
  have hwr_eq : w.re = 2 * r ^ 3 + u / r := by
    have h1 : u = (w.re - 2 * r ^ 3) * r := by simp only [u, hr3, r]
    rw [h1]; field_simp [hr.ne']; ring
  have hE_eq : w.re ^ 2 / 4 + c ^ 2 / 2 - c * w.re + (k : ℝ) / 2 +
      (k : ℝ) * Real.log (c / Real.sqrt (k : ℝ)) = E := by
    have hcr : c / Real.sqrt (k : ℝ) = 1 + 1 / r ^ 2 := by
      rw [← hr3]; simp only [c]; field_simp [hr.ne']
    rw [hcr, hwr_eq]; simp only [E, c]; rw [← hr6]; field_simp [hr.ne']; ring
  have hshift_pt : ∀ ξ : ℝ,
      complexHermiteIntegrand k w (((ξ * r : ℝ) : ℂ) + Complex.I * (c : ℂ)) =
        (((Real.sqrt (k : ℝ)) ^ k * Real.exp (-(w.re ^ 2 / 4) - (k : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((w.im * c : ℝ) : ℂ)) *
          complexSaddleIntegrand k u v ξ := fun ξ ↦ by
    set θ : ℝ := ξ / (r ^ 2 + 1)
    have hθ_eq : ξ * r / c = θ := by
      simp only [θ, c]; field_simp [hr.ne', (by positivity : r ^ 2 + 1 ≠ 0)]
    have hbase : -Complex.I * (((ξ * r : ℝ) : ℂ) + Complex.I * (c : ℂ)) =
        (c : ℂ) * (1 - Complex.I * (θ : ℂ)) := by
      have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
      rw [← hθ_eq]; push_cast; field_simp [hc_ne]; ring_nf; rw [Complex.I_sq]; ring
    have hpow : (-Complex.I * (((ξ * r : ℝ) : ℂ) + Complex.I * (c : ℂ))) ^ k =
        ((c ^ k : ℝ) : ℂ) * Complex.exp ((((k : ℝ) / 2 * Real.log (1 + θ ^ 2) : ℝ) : ℂ) -
          Complex.I * (((k : ℝ) * Real.arctan θ : ℝ) : ℂ)) := by
      rw [hbase, mul_pow, one_sub_I_mul_pow, Complex.ofReal_pow]
    have hquad : -((((ξ * r : ℝ) : ℂ) + Complex.I * (c : ℂ)) ^ 2 / 2) +
        Complex.I * w * (((ξ * r : ℝ) : ℂ) + Complex.I * (c : ℂ)) =
        ((c ^ 2 / 2 - c * w.re : ℝ) : ℂ) + (-Complex.I * ((w.im * c : ℝ) : ℂ)) +
          ((-(ξ * r) ^ 2 / 2 - v * ξ : ℝ) : ℂ) +
          Complex.I * (((ξ * r) * (r ^ 3 + u / r - r) : ℝ) : ℂ) := by
      have hwc : w.re - c = r ^ 3 + u / r - r := by rw [hwr_eq]; simp only [c]; ring
      have hv_eq : w.im * (ξ * r) = v * ξ := by simp only [v]; ring
      apply Complex.ext
      · simp only [Complex.add_re, Complex.neg_re, Complex.div_ofNat_re, sq, Complex.mul_re,
          Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im]
        linarith only [hv_eq]
      · simp only [Complex.add_im, Complex.neg_im, Complex.div_ofNat_im, sq, Complex.mul_re,
          Complex.mul_im, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im]
        rw [← hwc]; ring
    have hreal_const : ((c ^ k : ℝ) : ℂ) * Complex.exp ((c ^ 2 / 2 - c * w.re : ℝ) : ℂ) =
        (((Real.sqrt (k : ℝ)) ^ k * Real.exp (-(w.re ^ 2 / 4) - (k : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp (E : ℂ) := by
      rw [← Complex.ofReal_exp, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      rw [← hE_eq,
        show w.re ^ 2 / 4 + c ^ 2 / 2 - c * w.re + (k : ℝ) / 2 +
            (k : ℝ) * Real.log (c / Real.sqrt (k : ℝ)) =
          (w.re ^ 2 / 4 + (k : ℝ) / 2) + (c ^ 2 / 2 - c * w.re) +
            (k : ℝ) * Real.log (c / Real.sqrt (k : ℝ)) by ring,
        Real.exp_add, Real.exp_add, Real.exp_nat_mul,
        Real.exp_log (div_pos hc_pos (Real.sqrt_pos.mpr hkpos)), div_pow]
      have hexp_c : Real.exp (-(w.re ^ 2 / 4) - (k : ℝ) / 2) *
          Real.exp (w.re ^ 2 / 4 + (k : ℝ) / 2) = 1 := by
        rw [← Real.exp_add]; simp [show -(w.re ^ 2 / 4) - (k : ℝ) / 2 +
          (w.re ^ 2 / 4 + (k : ℝ) / 2) = 0 by ring]
      have hmul : (Real.sqrt (k : ℝ)) ^ k * Real.exp (-(w.re ^ 2 / 4) - (k : ℝ) / 2) *
          (Real.exp (w.re ^ 2 / 4 + (k : ℝ) / 2) * Real.exp (c ^ 2 / 2 - c * w.re) *
            (c ^ k / (Real.sqrt (k : ℝ)) ^ k)) = c ^ k * Real.exp (c ^ 2 / 2 - c * w.re) := by
        calc
          _ = ((Real.sqrt (k : ℝ)) ^ k * ((Real.sqrt (k : ℝ)) ^ k)⁻¹) *
                (Real.exp (-(w.re ^ 2 / 4) - (k : ℝ) / 2) *
                  Real.exp (w.re ^ 2 / 4 + (k : ℝ) / 2)) *
                (c ^ k * Real.exp (c ^ 2 / 2 - c * w.re)) := by rw [div_eq_mul_inv]; ring
          _ = _ := by rw [mul_inv_cancel₀ (by positivity), hexp_c, one_mul, one_mul]
      exact hmul.symm
    simp only [complexHermiteIntegrand, complexSaddleIntegrand]
    rw [hpow, hquad, Complex.exp_add, Complex.exp_add, Complex.exp_add]
    have hexp_comb : Complex.exp (E : ℂ) *
        Complex.exp ((((k : ℝ) / 2 * Real.log (1 + θ ^ 2) : ℝ) : ℂ) -
          Complex.I * (((k : ℝ) * Real.arctan θ : ℝ) : ℂ)) *
        Complex.exp ((-(ξ * r) ^ 2 / 2 - v * ξ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((ξ * r) * (r ^ 3 + u / r - r) : ℝ) : ℂ)) =
        Complex.exp ((E : ℂ) +
          (((k : ℝ) / 2 * Real.log (1 + θ ^ 2) - (ξ * r) ^ 2 / 2 - v * ξ : ℝ) : ℂ) +
          Complex.I * ((-(k : ℝ) * Real.arctan θ + (ξ * r) * (r ^ 3 + u / r - r) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [← hexp_comb]
    linear_combination Complex.exp ((((k : ℝ) / 2 * Real.log (1 + θ ^ 2) : ℝ) : ℂ) -
        Complex.I * (((k : ℝ) * Real.arctan θ : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * ((w.im * c : ℝ) : ℂ)) *
      Complex.exp ((-(ξ * r) ^ 2 / 2 - v * ξ : ℝ) : ℂ) *
      Complex.exp (Complex.I * (((ξ * r) * (r ^ 3 + u / r - r) : ℝ) : ℂ)) * hreal_const
  have hchg : ∫ s : ℝ, complexHermiteIntegrand k w ((s : ℂ) + Complex.I * (c : ℂ)) =
      (r : ℂ) * ∫ ξ : ℝ, complexHermiteIntegrand k w (((ξ * r : ℝ) : ℂ) + Complex.I * (c : ℂ)) := by
    have h := Measure.integral_comp_mul_right
      (fun s : ℝ ↦ complexHermiteIntegrand k w ((s : ℂ) + Complex.I * (c : ℂ))) r
    rw [abs_of_pos (inv_pos.mpr hr), Complex.real_smul] at h
    calc
      ∫ s : ℝ, complexHermiteIntegrand k w ((s : ℂ) + Complex.I * (c : ℂ))
          = (r : ℂ) * (((r⁻¹ : ℝ) : ℂ) *
              ∫ s : ℝ, complexHermiteIntegrand k w ((s : ℂ) + Complex.I * (c : ℂ))) := by
            rw [← mul_assoc, Complex.ofReal_inv,
              mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne'), one_mul]
      _ = _ := by rw [← h]
  have hint_eq : ∫ s : ℝ, complexHermiteIntegrand k w ((s : ℂ) + Complex.I * (c : ℂ)) =
      (r : ℂ) *
        ((((Real.sqrt (k : ℝ)) ^ k * Real.exp (-(w.re ^ 2 / 4) - (k : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((w.im * c : ℝ) : ℂ))) *
        ∫ ξ : ℝ, complexSaddleIntegrand k u v ξ := by
    rw [hchg, integral_congr_ae (ae_of_all _ hshift_pt), integral_const_mul]; ring
  have hnorm_phase : ‖Complex.exp (-Complex.I * ((w.im * c : ℝ) : ℂ))‖ = 1 := by
    rw [Complex.norm_exp, show (-Complex.I * ((w.im * c : ℝ) : ℂ)).re = 0 by simp, Real.exp_zero]
  have hnorm_w2 : ‖Complex.exp (w ^ 2 / 2)‖ = Real.exp ((w.re ^ 2 - w.im ^ 2) / 2) := by
    rw [Complex.norm_exp]; congr 1; simp only [Complex.div_ofNat_re, sq, Complex.mul_re]
  have hfac : (k.factorial : ℝ) =
      Stirling.stirlingSeq k * Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k := by
    rw [Stirling.stirlingSeq]
    field_simp [(by positivity : Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k ≠ 0)]
  rw [hermite_eq_complex_fourier, hermite_complex_fourier_shift k w c]
  change ‖((Real.sqrt (2 * Real.pi) : ℂ)⁻¹) * Complex.exp (w ^ 2 / 2) *
      ∫ s : ℝ, complexHermiteIntegrand k w ((s : ℂ) + Complex.I * (c : ℂ))‖ ^ 2 /
      (k.factorial : ℝ) = _
  rw [hint_eq]
  simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, hnorm_phase, mul_one,
    hnorm_w2]
  rw [hfac, div_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, inv_pow,
    sq_abs, sq_abs, sq_abs, sq_abs,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi), hr2,
    ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_one,
    show ((Real.sqrt (k : ℝ)) ^ k) ^ 2 = (k : ℝ) ^ k by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hkpos.le],
    show (2 : ℕ) * (-(w.re ^ 2 / 4) - (k : ℝ) / 2) = -(w.re ^ 2 / 2) - (k : ℝ) by
      push_cast; ring,
    show (2 : ℕ) * ((w.re ^ 2 - w.im ^ 2) / 2) = w.re ^ 2 - w.im ^ 2 by
      push_cast; ring]
  have hexp_all : Real.exp (w.re ^ 2 - w.im ^ 2) * Real.exp (-(w.re ^ 2 / 2) - (k : ℝ)) *
      Real.exp (k : ℝ) = Real.exp (w.re ^ 2 / 2 - w.im ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hk_cancel : (k : ℝ) ^ k * ((k : ℝ) ^ k)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  calc
    (2 * Real.pi)⁻¹ * Real.exp (w.re ^ 2 - w.im ^ 2) *
        ((k : ℝ) ^ ((1 : ℝ) / 3) * ((k : ℝ) ^ k * Real.exp (-(w.re ^ 2 / 2) - (k : ℝ))) *
          ‖∫ ξ : ℝ, complexSaddleIntegrand k u v ξ‖ ^ 2) /
        (Stirling.stirlingSeq k * Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) ^ k / Real.exp (k : ℝ)))
        = (2 * Real.pi * Stirling.stirlingSeq k * Real.sqrt (2 * (k : ℝ)))⁻¹ *
            (k : ℝ) ^ ((1 : ℝ) / 3) * ((k : ℝ) ^ k * ((k : ℝ) ^ k)⁻¹) *
            (Real.exp (w.re ^ 2 - w.im ^ 2) * Real.exp (-(w.re ^ 2 / 2) - (k : ℝ)) *
              Real.exp (k : ℝ)) *
            ‖∫ ξ : ℝ, complexSaddleIntegrand k u v ξ‖ ^ 2 := by
          simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
    _ = _ := by rw [hk_cancel, hexp_all, mul_one]

private lemma wnhTerm_eq_saddle (N : ℕ) {κ : ℝ} (hκ : 0 < κ) (x y : ℝ) {k : ℕ}
    (hk : 1 ≤ k) (hN : κ < (N : ℝ)) :
    wnhTerm N κ x y k =
      ((N : ℝ) ^ (-(1 / 3 : ℝ)) * (k : ℝ) ^ ((1 : ℝ) / 3)) *
        (Real.pi * Real.sqrt (1 - (wnhTau N κ) ^ 2) * (2 * Real.pi) *
          Stirling.stirlingSeq k * Real.sqrt (2 * (k : ℝ)))⁻¹ *
        Real.exp ((1 - wnhTau N κ) / (2 * wnhTau N κ * (1 + wnhTau N κ)) *
            (wnhEdgePoint N x y).re ^ 2 + (k : ℝ) * Real.log (wnhTau N κ) -
            (wnhEdgePoint N x y).im ^ 2 / (1 - wnhTau N κ) -
            (wnhEdgePoint N x y).im ^ 2 / wnhTau N κ) *
        ‖∫ ξ : ℝ, complexSaddleIntegrand k
          (((wnhEdgePoint N x y).re / Real.sqrt (wnhTau N κ) - 2 * Real.sqrt (k : ℝ)) *
            rSixth k)
          (((wnhEdgePoint N x y).im / Real.sqrt (wnhTau N κ)) * rSixth k) ξ‖ ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := hκ.trans hN
  set τ : ℝ := wnhTau N κ; set z : ℂ := wnhEdgePoint N x y
  have hτ_pos : 0 < τ := by simp only [τ, wnhTau_def]; linarith [(div_lt_one hNpos).mpr hN]
  have hτ_lt : τ < 1 := by simp only [τ, wnhTau_def]; linarith [div_pos hκ hNpos]
  set w : ℂ := z / (Real.sqrt τ : ℂ)
  rw [wnhTerm_def, prefactorUE_def, ue_exponent_eq (abs_lt.mpr ⟨by linarith, hτ_lt⟩) z,
    scaledHermite_eq_sqrt_pow_mul_hermite k z hτ_pos, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hτ_pos),
    mul_pow, show ((Real.sqrt τ) ^ k) ^ 2 = τ ^ k by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hτ_pos.le],
    mul_div_assoc, norm_hermite_eq_saddle hk w]
  simp only [w, Complex.div_ofReal_re, Complex.div_ofReal_im]
  have hτ_pow : τ ^ k = Real.exp ((k : ℝ) * Real.log τ) := by
    rw [Real.exp_nat_mul, Real.exp_log hτ_pos]
  have hexp_eq :
      Real.exp (-(z.re ^ 2 / (1 + τ) + z.im ^ 2 / (1 - τ))) *
        Real.exp ((k : ℝ) * Real.log τ) *
        Real.exp ((z.re / Real.sqrt τ) ^ 2 / 2 - (z.im / Real.sqrt τ) ^ 2) =
      Real.exp ((1 - τ) / (2 * τ * (1 + τ)) * z.re ^ 2 + (k : ℝ) * Real.log τ -
        z.im ^ 2 / (1 - τ) - z.im ^ 2 / τ) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    rw [div_pow, div_pow, Real.sq_sqrt hτ_pos.le]
    field_simp [hτ_pos.ne', (by linarith : (1 + τ : ℝ) ≠ 0), (by linarith : (1 - τ : ℝ) ≠ 0)]
    ring
  have hinv : (Real.pi * Real.sqrt (1 - τ ^ 2))⁻¹ *
      (2 * Real.pi * Stirling.stirlingSeq k * Real.sqrt (2 * (k : ℝ)))⁻¹ =
      (Real.pi * Real.sqrt (1 - τ ^ 2) * (2 * Real.pi) *
        Stirling.stirlingSeq k * Real.sqrt (2 * (k : ℝ)))⁻¹ := by
    rw [← mul_inv]; ring_nf
  rw [hτ_pow, ← hinv, ← hexp_eq]; ring

private lemma twAiContourInt₁_one_eq (u ξ : ℝ) :
    ProbabilityTheory.twAiContourInt₁ 1 u ξ =
      Complex.exp (((-ξ ^ 2 + 1 / 3 - u : ℝ) : ℂ) +
        Complex.I * ((ξ ^ 3 / 3 + (u - 1) * ξ : ℝ) : ℂ)) := by
  rw [ProbabilityTheory.tw_aiContourInt_def₁]; congr 1; push_cast; ring_nf
  rw [show Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 by ring,
    show Complex.I ^ 3 = Complex.I ^ 2 * Complex.I by ring, Complex.I_sq]; ring

private lemma integral_twAiContourInt₁_eq_ofReal (u : ℝ) :
    ∫ ξ : ℝ, ProbabilityTheory.twAiContourInt₁ 1 u ξ =
      ((2 * Real.pi * Real.airyAi u : ℝ) : ℂ) := by
  have hint : Integrable (fun ξ : ℝ ↦ ProbabilityTheory.twAiContourInt₁ 1 u ξ) := by
    have hcont : Continuous (fun ξ : ℝ ↦ ProbabilityTheory.twAiContourInt₁ 1 u ξ) := by
      simp_rw [twAiContourInt₁_one_eq]; fun_prop
    refine Integrable.mono'
      ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul
        (Real.exp (1 / 3 - u))) hcont.aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
    rw [ProbabilityTheory.norm_airyContourIntegrand, ← Real.exp_add]
    exact le_of_eq (by congr 1; ring)
  have hconj : ∀ ξ : ℝ,
      ProbabilityTheory.twAiContourInt₁ 1 u (-ξ) =
        starRingEnd ℂ (ProbabilityTheory.twAiContourInt₁ 1 u ξ) := fun ξ ↦ by
    rw [twAiContourInt₁_one_eq, twAiContourInt₁_one_eq, ← Complex.exp_conj]; congr 1
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  have him_zero : (∫ ξ : ℝ, ProbabilityTheory.twAiContourInt₁ 1 u ξ).im = 0 := by
    have h1 : (∫ ξ : ℝ, ProbabilityTheory.twAiContourInt₁ 1 u ξ).im =
        ∫ ξ : ℝ, (ProbabilityTheory.twAiContourInt₁ 1 u ξ).im :=
      (Complex.imCLM.integral_comp_comm hint).symm
    have h2 : ∫ ξ : ℝ, (ProbabilityTheory.twAiContourInt₁ 1 u (-ξ)).im =
        ∫ ξ : ℝ, (ProbabilityTheory.twAiContourInt₁ 1 u ξ).im := by
      simpa using Measure.integral_comp_mul_left
        (fun ξ : ℝ ↦ (ProbabilityTheory.twAiContourInt₁ 1 u ξ).im) (-1 : ℝ)
    have h3 : ∫ ξ : ℝ, (ProbabilityTheory.twAiContourInt₁ 1 u (-ξ)).im =
        -(∫ ξ : ℝ, (ProbabilityTheory.twAiContourInt₁ 1 u ξ).im) := by
      simp_rw [hconj, Complex.conj_im, integral_neg]
    linarith
  have hre : (∫ ξ : ℝ, ProbabilityTheory.twAiContourInt₁ 1 u ξ).re =
      2 * Real.pi * Real.airyAi u := by
    rw [ProbabilityTheory.tw_ai_eq_contourInt₁ zero_lt_one u]
    field_simp [(by positivity : (2 * Real.pi) ≠ 0)]
  apply Complex.ext <;> simp [hre, him_zero]

private lemma tendsto_complexSaddleIntegrand {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {u v : ℕ → ℝ} {u₀ : ℝ} (hu : Tendsto u atTop (𝓝 u₀)) (hv : Tendsto v atTop (𝓝 0))
    (ξ : ℝ) :
    Tendsto (fun N : ℕ ↦ complexSaddleIntegrand (k N) (u N) (v N) ξ) atTop
      (𝓝 (ProbabilityTheory.twAiContourInt₁ 1 u₀ ξ)) := by
  have hk1 : ∀ᶠ N in atTop, 1 ≤ k N := hk.eventually_ge_atTop 1
  have hr_top : Tendsto (fun N : ℕ ↦ rSixth (k N)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp
      (tendsto_natCast_atTop_atTop.comp hk)
  have hinvR2 : Tendsto (fun N : ℕ ↦ 1 / (rSixth (k N)) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hr_top)
  have hone_add : Tendsto (fun N : ℕ ↦ 1 + 1 / (rSixth (k N)) ^ 2) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hinvR2
  have hE0 : Tendsto (fun N : ℕ ↦
      -(rSixth (k N)) ^ 4 + (rSixth (k N)) ^ 2 / 2 +
        (k N : ℝ) * Real.log (1 + 1 / (rSixth (k N)) ^ 2)) atTop (𝓝 (1 / 3 : ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [mul_zero, sub_zero] using
        (tendsto_const_nhds (x := (1 / 3 : ℝ))).sub (hinvR2.const_mul (1 / 4 : ℝ)))
      tendsto_const_nhds ?_ ?_
    · filter_upwards [hk1] with N hN
      have hr := rSixth_pos hN
      have hq := mul_le_mul_of_nonneg_left
        (quartic_le_log_one_add (t := 1 / (rSixth (k N)) ^ 2) (by positivity))
        (by positivity : (0 : ℝ) ≤ (k N : ℝ))
      have halg : (k N : ℝ) * (1 / (rSixth (k N)) ^ 2 - (1 / (rSixth (k N)) ^ 2) ^ 2 / 2 +
          (1 / (rSixth (k N)) ^ 2) ^ 3 / 3 - (1 / (rSixth (k N)) ^ 2) ^ 4 / 4) =
          (rSixth (k N)) ^ 4 - (rSixth (k N)) ^ 2 / 2 + 1 / 3 -
            (1 / 4 : ℝ) * (1 / (rSixth (k N)) ^ 2) := by
        rw [← rSixth_six hN]; field_simp [hr.ne']
      linarith only [hq, halg]
    · filter_upwards [hk1] with N hN; linarith only [log_rSixth_le hN]
  have hu2_lim : Tendsto (fun N : ℕ ↦ (u N) ^ 2 / (4 * (rSixth (k N)) ^ 2)) atTop (𝓝 0) := by
    simpa using (((hu.pow 2).mul hinvR2).div_const 4).congr fun N ↦ by ring
  have hre_ξ : Tendsto (fun N : ℕ ↦
      (k N : ℝ) / 2 * Real.log (1 + (ξ / ((rSixth (k N)) ^ 2 + 1)) ^ 2) -
        (ξ * rSixth (k N)) ^ 2 / 2) atTop (𝓝 (-ξ ^ 2)) := by
    have hmain : Tendsto (fun N : ℕ ↦ -ξ ^ 2 *
        ((1 + (1 / (rSixth (k N)) ^ 2) / 2) / (1 + 1 / (rSixth (k N)) ^ 2) ^ 2))
        atTop (𝓝 (-ξ ^ 2)) := by
      have hnum : Tendsto (fun N : ℕ ↦ 1 + (1 / (rSixth (k N)) ^ 2) / 2) atTop (𝓝 1) := by
        simpa only [zero_div, add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
          (hinvR2.div_const 2)
      have hden : Tendsto (fun N : ℕ ↦ (1 + 1 / (rSixth (k N)) ^ 2) ^ 2) atTop (𝓝 1) := by
        simpa only [one_pow] using hone_add.pow 2
      simpa only [Pi.div_apply, div_one, mul_one] using
        (hnum.div hden one_ne_zero).const_mul (-ξ ^ 2)
    have herr : Tendsto (fun N : ℕ ↦ ξ ^ 4 / 4 * (1 / (rSixth (k N)) ^ 2)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hinvR2.const_mul (ξ ^ 4 / 4)
    have halg_fn : ∀ N, 1 ≤ k N →
        (k N : ℝ) / 2 * (ξ / ((rSixth (k N)) ^ 2 + 1)) ^ 2 - (ξ * rSixth (k N)) ^ 2 / 2 =
        -ξ ^ 2 * ((1 + (1 / (rSixth (k N)) ^ 2) / 2) / (1 + 1 / (rSixth (k N)) ^ 2) ^ 2) :=
      fun N hN ↦ by
        rw [← rSixth_six hN]
        field_simp [(rSixth_pos hN).ne', (by positivity : (rSixth (k N)) ^ 2 + 1 ≠ 0)]; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [sub_zero] using hmain.sub herr) hmain ?_ ?_
    · filter_upwards [hk1] with N hN
      have hr := rSixth_pos hN
      set θ := ξ / ((rSixth (k N)) ^ 2 + 1)
      have hq := mul_le_mul_of_nonneg_left (quad_le_log_one_add (t := θ ^ 2) (by positivity))
        (by positivity : (0 : ℝ) ≤ (k N : ℝ) / 2)
      have herr_le : (k N : ℝ) / 2 * ((θ ^ 2) ^ 2 / 2) ≤ ξ ^ 4 / 4 * (1 / (rSixth (k N)) ^ 2) := by
        rw [← rSixth_six hN]; simp only [θ]
        rw [show (rSixth (k N)) ^ 6 / 2 * (((ξ / ((rSixth (k N)) ^ 2 + 1)) ^ 2) ^ 2 / 2) =
            ξ ^ 4 / 4 * ((rSixth (k N)) ^ 6 / ((rSixth (k N)) ^ 2 + 1) ^ 4) by
          field_simp [(by positivity : (rSixth (k N)) ^ 2 + 1 ≠ 0)]; ring]
        have hden : (rSixth (k N)) ^ 8 ≤ ((rSixth (k N)) ^ 2 + 1) ^ 4 :=
          (show (rSixth (k N)) ^ 8 = ((rSixth (k N)) ^ 2) ^ 4 by ring).trans_le
            (pow_le_pow_left₀ (by positivity) (by linarith) 4)
        exact mul_le_mul_of_nonneg_left
          ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)) (by positivity)
      linarith only [hq, halg_fn N hN, herr_le]
    · filter_upwards [hk1] with N hN
      set θ := ξ / ((rSixth (k N)) ^ 2 + 1)
      have hle := mul_le_mul_of_nonneg_left
        (by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + θ ^ 2)] :
          Real.log (1 + θ ^ 2) ≤ θ ^ 2) (by positivity : (0 : ℝ) ≤ (k N : ℝ) / 2)
      linarith only [hle, halg_fn N hN]
  have him_base : Tendsto (fun N : ℕ ↦
      -(k N : ℝ) * Real.arctan (ξ / ((rSixth (k N)) ^ 2 + 1)) +
        (ξ * rSixth (k N)) * ((rSixth (k N)) ^ 3 - rSixth (k N))) atTop (𝓝 (ξ ^ 3 / 3 - ξ)) := by
    have hmain : Tendsto (fun N : ℕ ↦ (ξ ^ 3 / 3) * ((1 + 1 / (rSixth (k N)) ^ 2) ^ 3)⁻¹ -
        ξ * (1 + 1 / (rSixth (k N)) ^ 2)⁻¹) atTop (𝓝 (ξ ^ 3 / 3 - ξ)) := by
      have h1 : Tendsto (fun N : ℕ ↦ (ξ ^ 3 / 3) * ((1 + 1 / (rSixth (k N)) ^ 2) ^ 3)⁻¹)
          atTop (𝓝 (ξ ^ 3 / 3)) := by
        simpa only [one_pow, inv_one, mul_one] using
          ((hone_add.pow 3).inv₀ (by norm_num)).const_mul (ξ ^ 3 / 3)
      exact h1.sub (by simpa only [inv_one, mul_one] using (hone_add.inv₀ one_ne_zero).const_mul ξ)
    have herr : Tendsto (fun N : ℕ ↦ (|ξ| ^ 5 / 5) * (1 / (rSixth (k N)) ^ 2) ^ 2)
        atTop (𝓝 0) := by
      simpa only [zero_pow (by norm_num : 2 ≠ 0), mul_zero] using
        (hinvR2.pow 2).const_mul (|ξ| ^ 5 / 5)
    have hdiff : ∀ᶠ N in atTop,
        |(-(k N : ℝ) * Real.arctan (ξ / ((rSixth (k N)) ^ 2 + 1)) +
            (ξ * rSixth (k N)) * ((rSixth (k N)) ^ 3 - rSixth (k N))) -
          ((ξ ^ 3 / 3) * ((1 + 1 / (rSixth (k N)) ^ 2) ^ 3)⁻¹ -
            ξ * (1 + 1 / (rSixth (k N)) ^ 2)⁻¹)| ≤
        (|ξ| ^ 5 / 5) * (1 / (rSixth (k N)) ^ 2) ^ 2 := by
      filter_upwards [hk1] with N hN
      have hr := rSixth_pos hN; have hkpos : (0 : ℝ) < (k N : ℝ) := by positivity
      set θ := ξ / ((rSixth (k N)) ^ 2 + 1)
      have halg : -(k N : ℝ) * (θ - θ ^ 3 / 3) +
          (ξ * rSixth (k N)) * ((rSixth (k N)) ^ 3 - rSixth (k N)) =
          (ξ ^ 3 / 3) * ((1 + 1 / (rSixth (k N)) ^ 2) ^ 3)⁻¹ -
            ξ * (1 + 1 / (rSixth (k N)) ^ 2)⁻¹ := by
        rw [← rSixth_six hN]; simp only [θ]
        field_simp [hr.ne', (by positivity : (rSixth (k N)) ^ 2 + 1 ≠ 0)]; ring
      rw [show (-(k N : ℝ) * Real.arctan θ +
            (ξ * rSixth (k N)) * ((rSixth (k N)) ^ 3 - rSixth (k N))) -
          ((ξ ^ 3 / 3) * ((1 + 1 / (rSixth (k N)) ^ 2) ^ 3)⁻¹ -
            ξ * (1 + 1 / (rSixth (k N)) ^ 2)⁻¹) =
          -(k N : ℝ) * (Real.arctan θ - (θ - θ ^ 3 / 3)) by linarith only [halg],
        abs_mul, abs_neg, abs_of_pos hkpos]
      refine (mul_le_mul_of_nonneg_left (abs_arctan_sub_cubic_le θ) hkpos.le).trans ?_
      rw [show |θ| = |ξ| / ((rSixth (k N)) ^ 2 + 1) by
          simp only [θ, abs_div, abs_of_pos (by positivity : 0 < (rSixth (k N)) ^ 2 + 1)],
        div_pow, ← rSixth_six hN,
        show (rSixth (k N)) ^ 6 * (|ξ| ^ 5 / ((rSixth (k N)) ^ 2 + 1) ^ 5 / 5) =
          (|ξ| ^ 5 / 5) * ((rSixth (k N)) ^ 6 / ((rSixth (k N)) ^ 2 + 1) ^ 5) by ring]
      have hden : (rSixth (k N)) ^ 10 ≤ ((rSixth (k N)) ^ 2 + 1) ^ 5 :=
        (show (rSixth (k N)) ^ 10 = ((rSixth (k N)) ^ 2) ^ 5 by ring).trans_le
          (pow_le_pow_left₀ (by positivity) (by linarith) 5)
      exact mul_le_mul_of_nonneg_left (by
        rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]; linarith)
        (by positivity)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [sub_zero] using hmain.sub herr)
      (by simpa only [add_zero] using hmain.add herr)
      (hdiff.mono fun _ h ↦ by linarith only [(abs_le.mp h).1])
      (hdiff.mono fun _ h ↦ by linarith only [(abs_le.mp h).2])
  have hre_tot : Tendsto (fun N : ℕ ↦
      (-(rSixth (k N)) ^ 4 + (rSixth (k N)) ^ 2 / 2 - u N +
          (u N) ^ 2 / (4 * (rSixth (k N)) ^ 2) +
          (k N : ℝ) * Real.log (1 + 1 / (rSixth (k N)) ^ 2)) +
        ((k N : ℝ) / 2 * Real.log (1 + (ξ / ((rSixth (k N)) ^ 2 + 1)) ^ 2) -
          (ξ * rSixth (k N)) ^ 2 / 2 - v N * ξ)) atTop (𝓝 (-ξ ^ 2 + 1 / 3 - u₀)) := by
    have hcomb := ((hE0.sub hu).add hu2_lim).add
      (hre_ξ.sub (by simpa only [zero_mul] using hv.mul_const ξ))
    rw [show 1 / 3 - u₀ + 0 + (-ξ ^ 2 - 0) = -ξ ^ 2 + 1 / 3 - u₀ by ring] at hcomb
    exact hcomb.congr fun _ ↦ by ring
  have him_tot : Tendsto (fun N : ℕ ↦
      -(k N : ℝ) * Real.arctan (ξ / ((rSixth (k N)) ^ 2 + 1)) +
        (ξ * rSixth (k N)) * ((rSixth (k N)) ^ 3 + u N / rSixth (k N) - rSixth (k N)))
      atTop (𝓝 (ξ ^ 3 / 3 + (u₀ - 1) * ξ)) := by
    have hcomb := him_base.add (hu.mul_const ξ)
    rw [show ξ ^ 3 / 3 - ξ + u₀ * ξ = ξ ^ 3 / 3 + (u₀ - 1) * ξ by ring] at hcomb
    exact hcomb.congr' (hk1.mono fun N hN ↦ by field_simp [(rSixth_pos hN).ne']; ring)
  have hexp_lim := Complex.continuous_exp.continuousAt.tendsto.comp
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp hre_tot).add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp him_tot).const_mul Complex.I))
  rw [twAiContourInt₁_one_eq]
  exact hexp_lim.congr fun N ↦ by
    simp only [Function.comp_def, complexSaddleIntegrand]; congr 1; push_cast; ring

private lemma tendsto_integral_complexSaddleIntegrand {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {u v : ℕ → ℝ} {u₀ : ℝ} (hu : Tendsto u atTop (𝓝 u₀)) (hv : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ ∫ ξ : ℝ, complexSaddleIntegrand (k N) (u N) (v N) ξ) atTop
      (𝓝 ((2 * Real.pi * Real.airyAi u₀ : ℝ) : ℂ)) := by
  rw [← integral_twAiContourInt₁_eq_ofReal u₀]
  set U : ℝ := |u₀| + 1
  set M₀ : ℝ := Real.exp (1 / 3 + U + U ^ 2 / 4 + 2)
  have hu_bd : ∀ᶠ N in atTop, |u N| ≤ U := by
    filter_upwards [Metric.tendsto_nhds.mp hu 1 zero_lt_one] with N hN
    rw [Real.dist_eq] at hN; linarith [abs_sub_abs_le_abs_sub (u N) u₀]
  have hv_bd : ∀ᶠ N in atTop, |v N| ≤ 1 := by
    filter_upwards [Metric.tendsto_nhds.mp hv 1 zero_lt_one] with N hN
    simpa [Real.dist_eq] using hN.le
  refine tendsto_integral_filter_of_dominated_convergence
    (bound := fun ξ : ℝ ↦ M₀ * Real.exp (-(1 / 8 : ℝ) * ξ ^ 2)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun N ↦
      (continuous_complexSaddleIntegrand (k N) (u N) (v N)).aestronglyMeasurable
  · filter_upwards [hk.eventually_ge_atTop 1, hu_bd, hv_bd] with N hN huN hvN
    refine ae_of_all _ fun ξ ↦ (norm_complexSaddleIntegrand_le hN (u N) (v N) ξ).trans ?_
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    have h1 : -u N ≤ U := by linarith [(abs_le.mp huN).1]
    have h2 : (u N) ^ 2 ≤ U ^ 2 := by
      rw [← sq_abs (u N)]; exact pow_le_pow_left₀ (abs_nonneg _) huN 2
    have h3 : (v N) ^ 2 ≤ 1 := by
      rw [← sq_abs (v N)]; simpa using pow_le_pow_left₀ (abs_nonneg _) hvN 2
    linarith
  · exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).const_mul M₀
  · exact ae_of_all _ fun ξ ↦ tendsto_complexSaddleIntegrand hk hu hv ξ

/-! ### Main WNH Edge Theorems -/

private lemma inv_sqrt_sub_one_eq {τ : ℝ} (hτ : 0 < τ) :
    (Real.sqrt τ)⁻¹ - 1 = (1 - τ) / (Real.sqrt τ * (1 + Real.sqrt τ)) := by
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hsq : 1 - τ = (1 - Real.sqrt τ) * (1 + Real.sqrt τ) := by nlinarith [Real.sq_sqrt hτ.le]
  rw [hsq]; field_simp [hs.ne', (by linarith : 1 + Real.sqrt τ ≠ 0)]

/-- Pointwise Airy edge limit of the WNH summand at `k_N(t) = N - 1 - ⌊t N^{1/3}⌋` for `t > 0`. -/
theorem tendsto_wnhTerm_pointwise {κ : ℝ} (hκ : 0 < κ) (x y : ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto
      (fun N : ℕ => wnhTerm N κ x y (N - 1 - Nat.floor (t * (N : ℝ) ^ ((1 : ℝ) / 3))))
      atTop
      (𝓝 ((Real.sqrt (Real.pi * κ))⁻¹ * Real.exp (-(y ^ 2 / κ)) * Real.airyAi (x + t) ^ 2)) := by
  let k : ℕ → ℕ := fun N ↦ N - 1 - Nat.floor (t * (N : ℝ) ^ ((1 : ℝ) / 3))
  let τ : ℕ → ℝ := fun N ↦ wnhTau N κ
  let z : ℕ → ℂ := fun N ↦ wnhEdgePoint N x y
  let u : ℕ → ℝ := fun N ↦ ((z N).re / Real.sqrt (τ N) - 2 * Real.sqrt (k N : ℝ)) * rSixth (k N)
  let v : ℕ → ℝ := fun N ↦ ((z N).im / Real.sqrt (τ N)) * rSixth (k N)
  have hN_top : Tendsto (fun N : ℕ ↦ (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hN_inv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hN_top
  have hN13_inv : Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ ((1 : ℝ) / 3))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hN_top)
  have hN23_inv : Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ ((2 : ℝ) / 3))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hN_top)
  have hτ_lim : Tendsto τ atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hN_inv.const_mul κ)
    rw [mul_zero, sub_zero] at h
    exact h.congr fun _ ↦ by simp only [τ, wnhTau_def, div_eq_mul_inv]
  have hsqrtτ_lim : Tendsto (fun N ↦ Real.sqrt (τ N)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.sqrt_one] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hτ_lim
  have hfloor_div : Tendsto (fun N : ℕ ↦
      (1 + (Nat.floor (t * (N : ℝ) ^ ((1 : ℝ) / 3)) : ℝ)) / (N : ℝ) ^ ((1 : ℝ) / 3))
      atTop (𝓝 t) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using (tendsto_const_nhds (x := t)).add hN13_inv) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hpos : (0 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) := by positivity
      rw [le_div_iff₀ hpos]; linarith [Nat.lt_floor_add_one (t * (N : ℝ) ^ ((1 : ℝ) / 3))]
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hpos : (0 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) := by positivity
      rw [div_le_iff₀ hpos, add_mul, inv_mul_cancel₀ hpos.ne']
      linarith [Nat.floor_le (by positivity : 0 ≤ t * (N : ℝ) ^ ((1 : ℝ) / 3))]
  have hfl_div_N : Tendsto (fun N : ℕ ↦
      (1 + (Nat.floor (t * (N : ℝ) ^ ((1 : ℝ) / 3)) : ℝ)) / (N : ℝ)) atTop (𝓝 0) := by
    have h := hfloor_div.mul hN23_inv; rw [mul_zero] at h
    refine h.congr' (eventually_ge_atTop 1 |>.mono fun N hN ↦ ?_)
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hpow : (N : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ ((2 : ℝ) / 3) = (N : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    rw [div_eq_mul_inv, mul_assoc, ← mul_inv, hpow, ← div_eq_mul_inv]
  have hfl_lt_N : ∀ᶠ N : ℕ in atTop, 1 + Nat.floor (t * (N : ℝ) ^ ((1 : ℝ) / 3)) < N := by
    filter_upwards [hfl_div_N.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      eventually_ge_atTop 1] with N hlt hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    rw [div_lt_iff₀ hNpos] at hlt
    exact_mod_cast (by linarith : (1 + Nat.floor (t * (N : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) < (N : ℝ))
  have hk_div_N : Tendsto (fun N : ℕ ↦ (k N : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hfl_div_N; rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hfl_lt_N, eventually_ge_atTop 1] with N hlt hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hk_cast : (k N : ℝ) = (N : ℝ) - (1 + (Nat.floor (t * (N : ℝ) ^ ((1 : ℝ) / 3)) : ℝ)) := by
      simp only [k]; rw [Nat.sub_sub, Nat.cast_sub hlt.le]; push_cast; ring
    rw [hk_cast, sub_div, div_self hNpos.ne']
  have hk_top : Tendsto k atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      ((hk_div_N.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
        (eventually_ge_atTop (2 * b + 1)))
    refine ⟨N₀, fun N hN ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hN₀ N hN
    have hN1 : 1 ≤ N := by omega
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    rw [le_div_iff₀ hNpos] at h1
    have h2' : (2 * b + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2
    exact_mod_cast (by linarith : (b : ℝ) ≤ (k N : ℝ))
  have hk_div_N_rpow : ∀ p : ℝ,
      Tendsto (fun N : ℕ ↦ ((k N : ℝ) / (N : ℝ)) ^ p) atTop (𝓝 1) := fun p ↦ by
    simpa only [Function.comp_def, Real.one_rpow] using
      (Real.continuousAt_rpow_const 1 p (Or.inl one_ne_zero)).tendsto.comp hk_div_N
  have hzr_div : Tendsto (fun N : ℕ ↦ (z N).re / Real.sqrt (N : ℝ)) atTop (𝓝 2) := by
    have h := (tendsto_const_nhds (x := (2 : ℝ))).add (hN23_inv.const_mul x)
    rw [mul_zero, add_zero] at h
    refine h.congr' (eventually_ge_atTop 1 |>.mono fun N hN ↦ ?_)
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    simp only [z, wnhEdgePoint_re]
    rw [add_div, mul_div_cancel_right₀ 2 (Real.sqrt_pos.mpr hNpos).ne', div_div,
      Real.sqrt_eq_rpow, ← Real.rpow_add hNpos]
    norm_num [div_eq_mul_inv]
  have hu_lim : Tendsto u atTop (𝓝 (x + t)) := by
    have hterm1 : Tendsto (fun N : ℕ ↦
        ((Real.sqrt (τ N))⁻¹ - 1) * (z N).re * rSixth (k N)) atTop (𝓝 0) := by
      have haux : Tendsto (fun N : ℕ ↦
          κ / (Real.sqrt (τ N) * (1 + Real.sqrt (τ N))) * ((z N).re / Real.sqrt (N : ℝ)) *
            (((k N : ℝ) / (N : ℝ)) ^ ((1 : ℝ) / 6)) * ((N : ℝ) ^ ((1 : ℝ) / 3))⁻¹)
          atTop (𝓝 0) := by
        have hd := hsqrtτ_lim.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hsqrtτ_lim)
        have h1 : Tendsto (fun N : ℕ ↦ κ / (Real.sqrt (τ N) * (1 + Real.sqrt (τ N))))
            atTop (𝓝 (κ / 2)) := by
          have hq := (hd.inv₀ (by norm_num)).const_mul κ
          rw [show κ * (1 * (1 + 1))⁻¹ = κ / 2 by ring] at hq
          exact hq.congr fun _ ↦ (div_eq_mul_inv _ _).symm
        simpa only [mul_zero] using ((h1.mul hzr_div).mul (hk_div_N_rpow (1 / 6))).mul hN13_inv
      refine haux.congr' ?_
      filter_upwards [eventually_ge_atTop (Nat.ceil κ + 1), hk_top.eventually_ge_atTop 1]
        with N hN hkN
      have hNκ : κ < (N : ℝ) := lt_of_le_of_lt (Nat.le_ceil κ) (by exact_mod_cast hN)
      have hNpos : (0 : ℝ) < (N : ℝ) := hκ.trans hNκ
      have hτpos : 0 < τ N := by simp only [τ, wnhTau_def]; linarith [(div_lt_one hNpos).mpr hNκ]
      have hsτ : 0 < Real.sqrt (τ N) := Real.sqrt_pos.mpr hτpos
      rw [inv_sqrt_sub_one_eq hτpos, show 1 - τ N = κ / (N : ℝ) by simp only [τ, wnhTau_def]; ring,
        Real.div_rpow (by positivity) hNpos.le]; simp only [rSixth]
      have hpow : Real.sqrt (N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 6) * (N : ℝ) ^ ((1 : ℝ) / 3) =
          (N : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; norm_num
      field_simp [hNpos.ne', hsτ.ne', (by linarith : 1 + Real.sqrt (τ N) ≠ 0),
        (by positivity : Real.sqrt (N : ℝ) ≠ 0), (by positivity : (N : ℝ) ^ ((1 : ℝ) / 6) ≠ 0),
        (by positivity : (N : ℝ) ^ ((1 : ℝ) / 3) ≠ 0)]
      linear_combination -(z N).re * hpow
    have hterm2 : Tendsto (fun N : ℕ ↦
        ((z N).re - 2 * Real.sqrt (N : ℝ)) * rSixth (k N)) atTop (𝓝 x) := by
      have h := (hk_div_N_rpow (1 / 6)).const_mul x; rw [mul_one] at h
      refine h.congr' (eventually_ge_atTop 1 |>.mono fun N hN ↦ ?_)
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      simp only [z, wnhEdgePoint_re, rSixth]
      rw [Real.div_rpow (by positivity) hNpos.le]
      field_simp [(by positivity : (N : ℝ) ^ ((1 : ℝ) / 6) ≠ 0)]; ring
    have hterm3 : Tendsto (fun N : ℕ ↦
        2 * (Real.sqrt (N : ℝ) - Real.sqrt (k N : ℝ)) * rSixth (k N)) atTop (𝓝 t) := by
      have hsqrt_ratio : Tendsto (fun N : ℕ ↦ Real.sqrt ((k N : ℝ) / (N : ℝ))) atTop (𝓝 1) := by
        simpa only [Function.comp_def, Real.sqrt_one] using
          Real.continuous_sqrt.continuousAt.tendsto.comp hk_div_N
      have haux : Tendsto (fun N : ℕ ↦
          2 * ((1 + (Nat.floor (t * (N : ℝ) ^ ((1 : ℝ) / 3)) : ℝ)) / (N : ℝ) ^ ((1 : ℝ) / 3)) /
            (1 + Real.sqrt ((k N : ℝ) / (N : ℝ))) *
            ((k N : ℝ) / (N : ℝ)) ^ ((1 : ℝ) / 6)) atTop (𝓝 t) := by
        simpa [show 2 * t / (1 + 1) * 1 = t by ring] using
          ((hfloor_div.const_mul 2).div ((tendsto_const_nhds (x := (1 : ℝ))).add hsqrt_ratio)
            (by norm_num)).mul (hk_div_N_rpow (1 / 6))
      refine haux.congr' ?_
      filter_upwards [hfl_lt_N, eventually_ge_atTop 1, hk_top.eventually_ge_atTop 1]
        with N hlt hN hkN
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      have hkpos : (0 : ℝ) < (k N : ℝ) := by positivity
      have hdiff : Real.sqrt (N : ℝ) - Real.sqrt (k N : ℝ) =
          ((N : ℝ) - (k N : ℝ)) / (Real.sqrt (N : ℝ) + Real.sqrt (k N : ℝ)) := by
        rw [eq_div_iff (by positivity)]; nlinarith [Real.sq_sqrt hNpos.le, Real.sq_sqrt hkpos.le]
      have hsub_eq : (N : ℝ) - (k N : ℝ) = 1 + (Nat.floor (t * (N : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) := by
        simp only [k]; rw [Nat.sub_sub, Nat.cast_sub hlt.le]; push_cast; ring
      rw [hdiff, hsub_eq, Real.sqrt_div (by positivity), Real.div_rpow (by positivity) hNpos.le]
      simp only [rSixth]
      have hpow : (N : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 6) = Real.sqrt (N : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNpos]; norm_num
      field_simp [(by positivity : Real.sqrt (N : ℝ) ≠ 0),
        (by positivity : Real.sqrt (N : ℝ) + Real.sqrt (k N : ℝ) ≠ 0),
        (by positivity : (N : ℝ) ^ ((1 : ℝ) / 3) ≠ 0),
        (by positivity : (N : ℝ) ^ ((1 : ℝ) / 6) ≠ 0)]
      rw [← hpow]
    have hsum := (hterm1.add hterm2).add hterm3; rw [zero_add] at hsum
    exact hsum.congr fun _ ↦ by simp only [u]; ring
  have hv_lim : Tendsto v atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ y / Real.sqrt (τ N)) atTop (𝓝 y) := by
      have hq := (hsqrtτ_lim.inv₀ one_ne_zero).const_mul y; rw [inv_one, mul_one] at hq
      exact hq.congr fun _ ↦ (div_eq_mul_inv _ _).symm
    have haux : Tendsto (fun N : ℕ ↦ (y / Real.sqrt (τ N)) *
        (((k N : ℝ) / (N : ℝ)) ^ ((1 : ℝ) / 6)) * ((N : ℝ) ^ ((1 : ℝ) / 3))⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using (h1.mul (hk_div_N_rpow (1 / 6))).mul hN13_inv
    refine haux.congr' (eventually_ge_atTop 1 |>.mono fun N hN ↦ ?_)
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    simp only [v, z, wnhEdgePoint_im, rSixth]; rw [Real.div_rpow (by positivity) hNpos.le]
    have hpow : (N : ℝ) ^ ((1 : ℝ) / 6) * (N : ℝ) ^ ((1 : ℝ) / 3) = Real.sqrt (N : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNpos]; norm_num
    rw [← hpow]
    field_simp [(by positivity : (N : ℝ) ^ ((1 : ℝ) / 6) ≠ 0),
      (by positivity : (N : ℝ) ^ ((1 : ℝ) / 3) ≠ 0)]
  have hint_norm_sq : Tendsto (fun N : ℕ ↦
      ‖∫ ξ : ℝ, complexSaddleIntegrand (k N) (u N) (v N) ξ‖ ^ 2)
      atTop (𝓝 ((2 * Real.pi * Real.airyAi (x + t)) ^ 2)) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
      ((tendsto_integral_complexSaddleIntegrand hk_top hu_lim hv_lim).norm).pow 2
  have hpre_lim : Tendsto (fun N : ℕ ↦
      ((N : ℝ) ^ (-(1 / 3 : ℝ)) * (k N : ℝ) ^ ((1 : ℝ) / 3)) *
        (Real.pi * Real.sqrt (1 - (τ N) ^ 2) * (2 * Real.pi) *
          Stirling.stirlingSeq (k N) * Real.sqrt (2 * (k N : ℝ)))⁻¹)
      atTop (𝓝 ((4 * Real.pi ^ 2 * Real.sqrt (Real.pi * κ))⁻¹)) := by
    have hratio : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 3 : ℝ)) * (k N : ℝ) ^ ((1 : ℝ) / 3))
        atTop (𝓝 1) := by
      refine (hk_div_N_rpow (1 / 3)).congr' (eventually_ge_atTop 1 |>.mono fun N hN ↦ ?_)
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      dsimp only; rw [Real.div_rpow (by positivity) hNpos.le, Real.rpow_neg hNpos.le,
        div_eq_mul_inv, mul_comm]
    have hsqrt_prod : Tendsto (fun N : ℕ ↦
        Real.sqrt (1 - (τ N) ^ 2) * Real.sqrt (2 * (k N : ℝ))) atTop (𝓝 (2 * Real.sqrt κ)) := by
      have hinside : Tendsto (fun N : ℕ ↦ 2 * κ * (1 + τ N) * ((k N : ℝ) / (N : ℝ)))
          atTop (𝓝 (4 * κ)) := by
        simpa [show 2 * κ * (1 + 1) * 1 = 4 * κ by ring] using
          (((tendsto_const_nhds (x := (1 : ℝ))).add hτ_lim).const_mul (2 * κ)).mul hk_div_N
      have hsq : Tendsto (fun N : ℕ ↦ Real.sqrt (2 * κ * (1 + τ N) * ((k N : ℝ) / (N : ℝ))))
          atTop (𝓝 (2 * Real.sqrt κ)) := by
        simpa only [Function.comp_def, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
          show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] using
          Real.continuous_sqrt.continuousAt.tendsto.comp hinside
      refine hsq.congr' (eventually_ge_atTop (Nat.ceil κ + 1) |>.mono fun N hN ↦ ?_)
      have hNκ : κ < (N : ℝ) := lt_of_le_of_lt (Nat.le_ceil κ) (by exact_mod_cast hN)
      have hNpos : (0 : ℝ) < (N : ℝ) := hκ.trans hNκ
      have hτ0 : 0 < τ N := by simp only [τ, wnhTau_def]; linarith [(div_lt_one hNpos).mpr hNκ]
      have hτ1 : τ N < 1 := by simp only [τ, wnhTau_def]; linarith [div_pos hκ hNpos]
      dsimp only; rw [← Real.sqrt_mul (by nlinarith : 0 ≤ 1 - (τ N) ^ 2)]; congr 1
      have hfac : 1 - (τ N) ^ 2 = (κ / (N : ℝ)) * (1 + τ N) := by
        have : 1 - τ N = κ / (N : ℝ) := by simp only [τ, wnhTau_def]; ring
        linear_combination (1 + τ N) * this
      rw [hfac]; ring
    have hden : Tendsto (fun N : ℕ ↦ Real.pi * (2 * Real.pi) * Stirling.stirlingSeq (k N) *
        (Real.sqrt (1 - (τ N) ^ 2) * Real.sqrt (2 * (k N : ℝ))))
        atTop (𝓝 (4 * Real.pi ^ 2 * Real.sqrt (Real.pi * κ))) := by
      have h := ((Stirling.tendsto_stirlingSeq_sqrt_pi.comp hk_top).const_mul
        (Real.pi * (2 * Real.pi))).mul hsqrt_prod
      rwa [show Real.pi * (2 * Real.pi) * Real.sqrt Real.pi * (2 * Real.sqrt κ) =
          4 * Real.pi ^ 2 * Real.sqrt (Real.pi * κ) by
        rw [Real.sqrt_mul Real.pi_pos.le]; ring] at h
    have hprod := hratio.mul (hden.inv₀ (by positivity)); rw [one_mul] at hprod
    exact hprod.congr fun _ ↦ by ring
  have hexp_lim : Tendsto (fun N : ℕ ↦
      Real.exp ((1 - τ N) / (2 * τ N * (1 + τ N)) * (z N).re ^ 2 +
        (k N : ℝ) * Real.log (τ N) - (z N).im ^ 2 / (1 - τ N) - (z N).im ^ 2 / τ N))
      atTop (𝓝 (Real.exp (-(y ^ 2 / κ)))) := by
    have hzr2 : Tendsto (fun N : ℕ ↦ (z N).re ^ 2 / (N : ℝ)) atTop (𝓝 4) := by
      have h := hzr_div.pow 2; rw [show (2 : ℝ) ^ 2 = 4 by norm_num] at h
      refine h.congr' (eventually_ge_atTop 1 |>.mono fun N hN ↦ ?_)
      rw [div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (N : ℝ))]
    have htermA : Tendsto (fun N : ℕ ↦
        (1 - τ N) / (2 * τ N * (1 + τ N)) * (z N).re ^ 2) atTop (𝓝 κ) := by
      have hd := (hτ_lim.const_mul 2).mul ((tendsto_const_nhds (x := (1 : ℝ))).add hτ_lim)
      have h1 : Tendsto (fun N : ℕ ↦ κ / (2 * τ N * (1 + τ N))) atTop (𝓝 (κ / 4)) := by
        have hq := (hd.inv₀ (by norm_num)).const_mul κ
        rw [show κ * (2 * 1 * (1 + 1))⁻¹ = κ / 4 by ring] at hq
        exact hq.congr fun _ ↦ (div_eq_mul_inv _ _).symm
      have h := h1.mul hzr2; rw [show κ / 4 * 4 = κ by ring] at h
      exact h.congr fun N ↦ by
        rw [show 1 - τ N = κ / (N : ℝ) by simp only [τ, wnhTau_def]; ring]; ring
    have hNlog : Tendsto (fun N : ℕ ↦ (N : ℝ) * Real.log (τ N)) atTop (𝓝 (-κ)) := by
      have hlo : Tendsto (fun N : ℕ ↦ -κ / τ N) atTop (𝓝 (-κ)) := by
        have hq := (hτ_lim.inv₀ one_ne_zero).const_mul (-κ); rw [inv_one, mul_one] at hq
        exact hq.congr fun _ ↦ (div_eq_mul_inv _ _).symm
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_ge_atTop (Nat.ceil κ + 1)] with N hN
        have hNκ : κ < (N : ℝ) := lt_of_le_of_lt (Nat.le_ceil κ) (by exact_mod_cast hN)
        have hNpos : (0 : ℝ) < (N : ℝ) := hκ.trans hNκ
        have hτpos : 0 < τ N := by simp only [τ, wnhTau_def]; linarith [(div_lt_one hNpos).mpr hNκ]
        have hlog_inv : -Real.log (τ N) ≤ (τ N)⁻¹ - 1 := by
          rw [← Real.log_inv]; exact Real.log_le_sub_one_of_pos (inv_pos.mpr hτpos)
        have hdiff : (τ N)⁻¹ - 1 = κ / (N : ℝ) / τ N := by
          rw [show (τ N)⁻¹ - 1 = (1 - τ N) / τ N by field_simp [hτpos.ne'],
            show 1 - τ N = κ / (N : ℝ) by simp only [τ, wnhTau_def]; ring]
        have hmul := mul_le_mul_of_nonneg_left (hlog_inv.trans_eq hdiff) hNpos.le
        rw [show (N : ℝ) * (κ / (N : ℝ) / τ N) = κ / τ N by field_simp [hNpos.ne']] at hmul
        rw [neg_div]; linarith
      · filter_upwards [eventually_ge_atTop (Nat.ceil κ + 1)] with N hN
        have hNκ : κ < (N : ℝ) := lt_of_le_of_lt (Nat.le_ceil κ) (by exact_mod_cast hN)
        have hNpos : (0 : ℝ) < (N : ℝ) := hκ.trans hNκ
        have hτpos : 0 < τ N := by simp only [τ, wnhTau_def]; linarith [(div_lt_one hNpos).mpr hNκ]
        have hle : Real.log (τ N) ≤ -(κ / (N : ℝ)) := by
          have h := Real.log_le_sub_one_of_pos hτpos; simp only [τ, wnhTau_def] at h ⊢; linarith
        exact (mul_le_mul_of_nonneg_left hle hNpos.le).trans_eq (by field_simp [hNpos.ne'])
    have htermB : Tendsto (fun N : ℕ ↦ (k N : ℝ) * Real.log (τ N)) atTop (𝓝 (-κ)) := by
      have h := hk_div_N.mul hNlog; rw [one_mul] at h
      exact h.congr' (eventually_ge_atTop 1 |>.mono fun N hN ↦ by
        field_simp [(by positivity : (0 : ℝ) < (N : ℝ)).ne'])
    have htermC : Tendsto (fun N : ℕ ↦ (z N).im ^ 2 / (1 - τ N)) atTop (𝓝 (y ^ 2 / κ)) := by
      refine tendsto_const_nhds.congr' (eventually_ge_atTop 1 |>.mono fun N hN ↦ ?_)
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      simp only [z, wnhEdgePoint_im, τ, wnhTau_def]
      rw [div_pow, Real.sq_sqrt hNpos.le, show 1 - (1 - κ / (N : ℝ)) = κ / (N : ℝ) by ring]
      field_simp [hNpos.ne', hκ.ne']
    have htermD : Tendsto (fun N : ℕ ↦ (z N).im ^ 2 / τ N) atTop (𝓝 0) := by
      have hq := (hN_inv.const_mul (y ^ 2)).mul (hτ_lim.inv₀ one_ne_zero)
      rw [mul_zero, inv_one, mul_one] at hq
      refine hq.congr' (eventually_ge_atTop 1 |>.mono fun N hN ↦ ?_)
      simp only [z, wnhEdgePoint_im]
      rw [div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (N : ℝ)), div_eq_mul_inv (y ^ 2),
        div_eq_mul_inv]
    have hsum := ((htermA.add htermB).sub htermC).sub htermD
    rw [show κ + -κ - y ^ 2 / κ - 0 = -(y ^ 2 / κ) by ring] at hsum
    exact Real.continuous_exp.continuousAt.tendsto.comp hsum
  have htot := (hpre_lim.mul hexp_lim).mul hint_norm_sq
  rw [show (4 * Real.pi ^ 2 * Real.sqrt (Real.pi * κ))⁻¹ * Real.exp (-(y ^ 2 / κ)) *
      (2 * Real.pi * Real.airyAi (x + t)) ^ 2 =
      (Real.sqrt (Real.pi * κ))⁻¹ * Real.exp (-(y ^ 2 / κ)) * Real.airyAi (x + t) ^ 2 by
    field_simp [Real.pi_pos.ne', (by positivity : Real.sqrt (Real.pi * κ) ≠ 0)]; ring] at htot
  refine htot.congr' ?_
  filter_upwards [hk_top.eventually_ge_atTop 1, eventually_ge_atTop (Nat.ceil κ + 1)] with N hkN hN
  exact (wnhTerm_eq_saddle N hκ x y hkN
    (lt_of_le_of_lt (Nat.le_ceil κ) (by exact_mod_cast hN))).symm

private lemma abs_wnhEdgePoint_re_le {N : ℕ} (hN1 : 1 ≤ N) (x y : ℝ) :
    |(wnhEdgePoint N x y).re| ≤ (2 + |x|) * Real.sqrt (N : ℝ) := by
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  simp only [wnhEdgePoint_re]
  have hN16 : 1 ≤ (N : ℝ) ^ ((1 : ℝ) / 6) := Real.one_le_rpow hN_ge1 (by norm_num)
  have hN12 : 1 ≤ Real.sqrt (N : ℝ) := by
    rw [Real.sqrt_eq_rpow]; exact Real.one_le_rpow hN_ge1 (by norm_num)
  have hx_le : |x / (N : ℝ) ^ ((1 : ℝ) / 6)| ≤ |x| * Real.sqrt (N : ℝ) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < (N : ℝ) ^ ((1 : ℝ) / 6))]
    exact ((div_le_div_of_nonneg_left (abs_nonneg x) zero_lt_one hN16).trans_eq (div_one _)).trans
      (le_mul_of_one_le_right (abs_nonneg x) hN12)
  have h1 := abs_add_le (2 * Real.sqrt (N : ℝ)) (x / (N : ℝ) ^ ((1 : ℝ) / 6))
  rw [abs_of_pos (by positivity : 0 < 2 * Real.sqrt (N : ℝ))] at h1; linarith

private lemma compact_u_v_bounds {N k : ℕ} {κ M : ℝ} (x y : ℝ) (hκ : 0 < κ) (hM : 0 < M)
    (hN1 : 1 ≤ N) (hN2κ : 2 * κ < (N : ℝ)) (hk1 : 1 ≤ k) (hkN : k < N)
    (hwin : ((N - k : ℕ) : ℝ) ≤ M * (N : ℝ) ^ ((1 : ℝ) / 3)) :
    |((wnhEdgePoint N x y).re / Real.sqrt (wnhTau N κ) - 2 * Real.sqrt (k : ℝ)) * rSixth k| ≤
        2 * κ * (2 + |x|) + |x| + 2 * M ∧
      |((wnhEdgePoint N x y).im / Real.sqrt (wnhTau N κ)) * rSixth k| ≤ 2 * |y| := by
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_le_N : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN.le
  have hrk_pos : 0 < rSixth k := rSixth_pos hk1
  set τ : ℝ := wnhTau N κ; set z : ℂ := wnhEdgePoint N x y
  have hτ_ge_half : (1 / 2 : ℝ) ≤ τ := by
    simp only [τ, wnhTau_def]; linarith [(div_lt_iff₀ hNpos).mpr (by linarith : κ < (1 / 2) * N)]
  have hτ_pos : 0 < τ := by linarith
  have hτ_lt_one : τ < 1 := by simp only [τ, wnhTau_def]; linarith [div_pos hκ hNpos]
  have hsτ_ge : (1 / 2 : ℝ) ≤ Real.sqrt τ := by
    nlinarith only [Real.sq_sqrt hτ_pos.le, Real.sqrt_nonneg τ, hτ_ge_half, hτ_lt_one]
  have hrk_le : rSixth k ≤ (N : ℝ) ^ ((1 : ℝ) / 6) :=
    Real.rpow_le_rpow hkpos.le hk_le_N (by norm_num)
  have hzr_abs : |z.re| ≤ (2 + |x|) * Real.sqrt (N : ℝ) := abs_wnhEdgePoint_re_le hN1 x y
  constructor
  · have hdecomp : (z.re / Real.sqrt τ - 2 * Real.sqrt (k : ℝ)) * rSixth k =
        ((Real.sqrt τ)⁻¹ - 1) * z.re * rSixth k + (z.re - 2 * Real.sqrt (N : ℝ)) * rSixth k +
        2 * (Real.sqrt (N : ℝ) - Real.sqrt (k : ℝ)) * rSixth k := by ring
    have ht1 : |((Real.sqrt τ)⁻¹ - 1) * z.re * rSixth k| ≤ 2 * κ * (2 + |x|) := by
      have hdiff : (Real.sqrt τ)⁻¹ - 1 = (κ / (N : ℝ)) / (Real.sqrt τ * (1 + Real.sqrt τ)) := by
        rw [inv_sqrt_sub_one_eq hτ_pos, show 1 - τ = κ / (N : ℝ) by simp only [τ, wnhTau_def]; ring]
      have hdiff_nn : 0 ≤ (Real.sqrt τ)⁻¹ - 1 := by rw [hdiff]; positivity
      have hdiff_le : (Real.sqrt τ)⁻¹ - 1 ≤ 2 * κ / (N : ℝ) := by
        rw [hdiff]
        have hden : (1 / 2 : ℝ) ≤ Real.sqrt τ * (1 + Real.sqrt τ) := by nlinarith only [hsτ_ge]
        exact (div_le_div_of_nonneg_left (by positivity) (by norm_num) hden).trans_eq (by ring)
      have hN_pow : Real.sqrt (N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 6) ≤ (N : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNpos]
        exact (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)).trans_eq (Real.rpow_one _)
      rw [abs_mul, abs_mul, abs_of_nonneg hdiff_nn, abs_of_pos hrk_pos]
      calc
        ((Real.sqrt τ)⁻¹ - 1) * |z.re| * rSixth k
            ≤ (2 * κ / (N : ℝ)) * ((2 + |x|) * Real.sqrt (N : ℝ)) * (N : ℝ) ^ ((1 : ℝ) / 6) := by
              gcongr
        _ = (2 * κ * (2 + |x|)) * (Real.sqrt (N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 6) / (N : ℝ)) := by
              ring
        _ ≤ (2 * κ * (2 + |x|)) * 1 := by gcongr; exact (div_le_one hNpos).mpr hN_pow
        _ = 2 * κ * (2 + |x|) := mul_one _
    have ht2 : |(z.re - 2 * Real.sqrt (N : ℝ)) * rSixth k| ≤ |x| := by
      simp only [z, wnhEdgePoint_re]
      rw [show 2 * Real.sqrt (N : ℝ) + x / (N : ℝ) ^ ((1 : ℝ) / 6) - 2 * Real.sqrt (N : ℝ) =
          x / (N : ℝ) ^ ((1 : ℝ) / 6) by ring, abs_mul, abs_div,
        abs_of_pos (by positivity : 0 < (N : ℝ) ^ ((1 : ℝ) / 6)), abs_of_pos hrk_pos,
        div_mul_eq_mul_div]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrk_le (abs_nonneg x))
        (by positivity)).trans_eq (mul_div_cancel_right₀ _ (by positivity))
    have ht3 : |2 * (Real.sqrt (N : ℝ) - Real.sqrt (k : ℝ)) * rSixth k| ≤ 2 * M := by
      have hdiff_nn : 0 ≤ Real.sqrt (N : ℝ) - Real.sqrt (k : ℝ) :=
        sub_nonneg.mpr (Real.sqrt_le_sqrt hk_le_N)
      rw [abs_of_nonneg (by positivity)]
      have hdiff : Real.sqrt (N : ℝ) - Real.sqrt (k : ℝ) =
          ((N : ℝ) - (k : ℝ)) / (Real.sqrt (N : ℝ) + Real.sqrt (k : ℝ)) := by
        rw [eq_div_iff (by positivity)]
        nlinarith only [Real.sq_sqrt hNpos.le, Real.sq_sqrt hkpos.le]
      have hsub_le : (N : ℝ) - (k : ℝ) ≤ M * (N : ℝ) ^ ((1 : ℝ) / 3) := by
        rwa [← Nat.cast_sub hkN.le]
      have hden_ge : Real.sqrt (N : ℝ) ≤ Real.sqrt (N : ℝ) + Real.sqrt (k : ℝ) := by
        linarith [Real.sqrt_nonneg (k : ℝ)]
      have hpow : (N : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 6) = Real.sqrt (N : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNpos]; norm_num
      rw [hdiff]
      calc
        2 * (((N : ℝ) - (k : ℝ)) / (Real.sqrt (N : ℝ) + Real.sqrt (k : ℝ))) * rSixth k
            ≤ 2 * ((M * (N : ℝ) ^ ((1 : ℝ) / 3)) / Real.sqrt (N : ℝ)) *
                (N : ℝ) ^ ((1 : ℝ) / 6) := by gcongr
        _ = 2 * M * ((N : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 6) / Real.sqrt (N : ℝ)) := by
              ring
        _ = 2 * M := by rw [hpow, div_self (Real.sqrt_pos.mpr hNpos).ne', mul_one]
    rw [hdecomp]
    linarith [abs_add_le (((Real.sqrt τ)⁻¹ - 1) * z.re * rSixth k +
      (z.re - 2 * Real.sqrt (N : ℝ)) * rSixth k)
      (2 * (Real.sqrt (N : ℝ) - Real.sqrt (k : ℝ)) * rSixth k),
      abs_add_le (((Real.sqrt τ)⁻¹ - 1) * z.re * rSixth k)
        ((z.re - 2 * Real.sqrt (N : ℝ)) * rSixth k)]
  · simp only [z, wnhEdgePoint_im]
    rw [abs_mul, abs_div, abs_div, abs_of_pos (Real.sqrt_pos.mpr hNpos),
      abs_of_pos (Real.sqrt_pos.mpr hτ_pos), abs_of_pos hrk_pos]
    have hrk_sqrt : rSixth k ≤ Real.sqrt (N : ℝ) := hrk_le.trans <| by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
    calc
      |y| / Real.sqrt (N : ℝ) / Real.sqrt τ * rSixth k
          ≤ |y| / Real.sqrt (N : ℝ) / (1 / 2) * Real.sqrt (N : ℝ) := by gcongr
      _ = 2 * |y| := by field_simp [(Real.sqrt_pos.mpr hNpos).ne']

/-- Uniform upper bound for `wnhTerm N κ x y k` on any compact window `N - k ≤ M N^{1/3}`. -/
theorem exists_wnhTerm_le_on_compact {κ : ℝ} (hκ : 0 < κ) (x y : ℝ) {M : ℝ} (hM : 0 < M) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ k : ℕ,
      k < N → ((N - k : ℕ) : ℝ) ≤ M * (N : ℝ) ^ ((1 : ℝ) / 3) →
        wnhTerm N κ x y k ≤ C := by
  set U : ℝ := 2 * κ * (2 + |x|) + |x| + 2 * M; set V : ℝ := 2 * |y|
  set I_bd : ℝ := Real.exp (1 / 3 + U + U ^ 2 / 4 + 2 * V ^ 2) * Real.sqrt (8 * Real.pi)
  set C : ℝ := (2 * Real.pi ^ 2 * Real.sqrt Real.pi * Real.sqrt κ)⁻¹ *
    Real.exp (κ * (2 + |x|) ^ 2) * I_bd ^ 2
  set N₀ : ℕ := max 2 (max (Nat.ceil (2 * κ) + 1) (Nat.ceil ((2 * M) ^ 3) + 1))
  refine ⟨C, by positivity, N₀, fun N hN k hkN hwin ↦ ?_⟩
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN; have hN1 : 1 ≤ N := by omega
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_gt_2κ : 2 * κ < (N : ℝ) := lt_of_le_of_lt (Nat.le_ceil (2 * κ)) (by
    exact_mod_cast lt_of_lt_of_le (Nat.lt_succ_self _)
      ((le_max_left _ _).trans ((le_max_right _ _).trans hN)))
  have hN_gt_M : (2 * M) ^ 3 < (N : ℝ) := lt_of_le_of_lt (Nat.le_ceil ((2 * M) ^ 3)) (by
    exact_mod_cast lt_of_lt_of_le (Nat.lt_succ_self _)
      ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))
  have hM_le_halfN : M * (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (N : ℝ) / 2 := by
    have hcube : (2 * M * (N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 ≤ (N : ℝ) ^ 3 := by
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hNpos.le]
      norm_num
      nlinarith only [hN_gt_M, show (N : ℝ) ≤ (N : ℝ) ^ 2 by nlinarith only [hN_ge1], hNpos]
    have h1 : 2 * M * (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (N : ℝ) := by
      by_contra hlt; push Not at hlt
      linarith [pow_lt_pow_left₀ hlt hNpos.le (by norm_num : 3 ≠ 0)]
    linarith
  have hk_ge_half : (N : ℝ) / 2 ≤ (k : ℝ) := by
    have := Nat.cast_sub hkN.le (R := ℝ); linarith
  have hk1 : 1 ≤ k := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (k : ℝ))
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_le_N : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN.le
  set τ : ℝ := wnhTau N κ; set z : ℂ := wnhEdgePoint N x y
  have hτ_ge_half : (1 / 2 : ℝ) ≤ τ := by
    simp only [τ, wnhTau_def]; linarith [(div_lt_iff₀ hNpos).mpr (by linarith : κ < (1 / 2) * N)]
  have hτ_pos : 0 < τ := by linarith
  have hτ_lt_one : τ < 1 := by simp only [τ, wnhTau_def]; linarith [div_pos hκ hNpos]
  have hst : Real.sqrt Real.pi ≤ Stirling.stirlingSeq k :=
    Stirling.sqrt_pi_le_stirlingSeq (by omega)
  have hst_pos : 0 < Stirling.stirlingSeq k := (Real.sqrt_pos.mpr Real.pi_pos).trans_le hst
  have hpow_13_le : (N : ℝ) ^ (-(1 / 3 : ℝ)) * (k : ℝ) ^ ((1 : ℝ) / 3) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hkpos.le hk_le_N (by norm_num))
      (by positivity)).trans_eq (by rw [← Real.rpow_add hNpos, neg_add_cancel, Real.rpow_zero])
  have hden_ge : 2 * Real.pi ^ 2 * Real.sqrt Real.pi * Real.sqrt κ ≤
      Real.pi * Real.sqrt (1 - τ ^ 2) * (2 * Real.pi) *
        Stirling.stirlingSeq k * Real.sqrt (2 * (k : ℝ)) := by
    have hsqrt_ge : Real.sqrt κ ≤ Real.sqrt (1 - τ ^ 2) * Real.sqrt (2 * (k : ℝ)) := by
      rw [← Real.sqrt_mul (by nlinarith only [hτ_pos, hτ_lt_one])]
      apply Real.sqrt_le_sqrt
      have hfac : 1 - τ ^ 2 = (κ / (N : ℝ)) * (1 + τ) := by
        have : 1 - τ = κ / (N : ℝ) := by simp only [τ, wnhTau_def]; ring
        linear_combination (1 + τ) * this
      rw [hfac]; have h2k : (N : ℝ) ≤ 2 * (k : ℝ) := by linarith
      have h1τ : (1 : ℝ) ≤ 1 + τ := by linarith
      calc κ = (κ / (N : ℝ)) * 1 * (N : ℝ) := by field_simp [hNpos.ne']
        _ ≤ (κ / (N : ℝ)) * (1 + τ) * (2 * (k : ℝ)) := by gcongr
    calc 2 * Real.pi ^ 2 * Real.sqrt Real.pi * Real.sqrt κ
          = Real.pi * (2 * Real.pi) * Real.sqrt Real.pi * Real.sqrt κ := by ring
      _ ≤ Real.pi * (2 * Real.pi) * Stirling.stirlingSeq k *
            (Real.sqrt (1 - τ ^ 2) * Real.sqrt (2 * (k : ℝ))) := by gcongr
      _ = _ := by ring
  have hpre_le : ((N : ℝ) ^ (-(1 / 3 : ℝ)) * (k : ℝ) ^ ((1 : ℝ) / 3)) *
      (Real.pi * Real.sqrt (1 - τ ^ 2) * (2 * Real.pi) *
        Stirling.stirlingSeq k * Real.sqrt (2 * (k : ℝ)))⁻¹ ≤
      (2 * Real.pi ^ 2 * Real.sqrt Real.pi * Real.sqrt κ)⁻¹ := by
    have hinv_le := inv_anti₀ (by positivity) hden_ge
    exact (mul_le_mul hpow_13_le hinv_le (by positivity) zero_le_one).trans_eq (one_mul _)
  have hexp_le :
      Real.exp ((1 - τ) / (2 * τ * (1 + τ)) * z.re ^ 2 + (k : ℝ) * Real.log τ -
          z.im ^ 2 / (1 - τ) - z.im ^ 2 / τ) ≤ Real.exp (κ * (2 + |x|) ^ 2) := by
    apply Real.exp_le_exp.mpr
    have hzr2_le : z.re ^ 2 ≤ (2 + |x|) ^ 2 * (N : ℝ) := by
      have h := pow_le_pow_left₀ (abs_nonneg z.re) (abs_wnhEdgePoint_re_le hN1 x y) 2
      rwa [sq_abs, mul_pow, Real.sq_sqrt hNpos.le] at h
    have hlog_le := mul_nonpos_of_nonneg_of_nonpos hkpos.le (Real.log_nonpos hτ_pos.le hτ_lt_one.le)
    have hzi1 : 0 ≤ z.im ^ 2 / (1 - τ) := div_nonneg (sq_nonneg _) (by linarith)
    have hzi2 : 0 ≤ z.im ^ 2 / τ := div_nonneg (sq_nonneg _) hτ_pos.le
    have hfirst : (1 - τ) / (2 * τ * (1 + τ)) * z.re ^ 2 ≤ κ * (2 + |x|) ^ 2 := by
      have hden1 : (1 : ℝ) ≤ 2 * τ * (1 + τ) := by nlinarith only [hτ_ge_half]
      rw [show 1 - τ = κ / (N : ℝ) by simp only [τ, wnhTau_def]; ring]
      calc κ / (N : ℝ) / (2 * τ * (1 + τ)) * z.re ^ 2
            ≤ κ / (N : ℝ) / 1 * ((2 + |x|) ^ 2 * (N : ℝ)) := by gcongr
        _ = κ * (2 + |x|) ^ 2 := by field_simp [hNpos.ne']
    linarith
  obtain ⟨hu_abs, hv_abs⟩ := compact_u_v_bounds x y hκ hM hN1 hN_gt_2κ hk1 hkN hwin
  have hint_le : ‖∫ ξ : ℝ, complexSaddleIntegrand k
      ((z.re / Real.sqrt τ - 2 * Real.sqrt (k : ℝ)) * rSixth k)
      ((z.im / Real.sqrt τ) * rSixth k) ξ‖ ≤ I_bd := by
    refine (norm_integral_complexSaddleIntegrand_le hk1 _ _).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _))
    have h1 : -((z.re / Real.sqrt τ - 2 * Real.sqrt (k : ℝ)) * rSixth k) ≤ U := by
      linarith [(abs_le.mp hu_abs).1]
    have h2 : ((z.re / Real.sqrt τ - 2 * Real.sqrt (k : ℝ)) * rSixth k) ^ 2 ≤ U ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu_abs 2
    have h3 : ((z.im / Real.sqrt τ) * rSixth k) ^ 2 ≤ V ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hv_abs 2
    linarith
  rw [wnhTerm_eq_saddle N hκ x y hk1 (by linarith)]
  dsimp only [C]; gcongr

end Papers.arxiv_2405_02103
