module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iaroslav V. Blagouchine, "On a
   generalization of Watson's trigonometric sum (on Dowker's sum of order one half)",
   arXiv:2407.19223, https://arxiv.org/abs/2407.19223, DOI:
   https://doi.org/10.5281/zenodo.15091086. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.StirlingBinet
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Bernoulli
public import Papers.arxiv_2407_19223.Defs

import PaperLib.Analysis.SpecialFunctions.FermiDiracMoments
import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Complete Enveloping Asymptotics of Watson's Sum and Harmonic Error Bounds

This module formalizes two asymptotic developments in Blagouchine (2024/2025),
`arXiv:2407.19223`:

1. **Complete enveloping asymptotics of Watson's cosecant sum $S_n$** (Remark 1): deriving the
unit-interval rational integral representation
   $S_n = \frac{2n}{\pi}\int_0^1 \frac{1 - x^{n-1}}{(1 + x^n)(1 - x)}\,dx$, transforming it via
   $x = e^{-t}$ into the exact Binet–Fermi–Dirac remainder identity
   $S_n = \frac{2n}{\pi}(\log\frac{2n}{\pi} + \gamma) -
   \frac{4n}{\pi}\int_0^\infty \frac{t\,\kappa(t)}{e^{nt} + 1}\,dt$, and expanding the Binet
   kernel to obtain the strict enveloping expansion ($0 < \lambda < 1$), the general
   $O(n^{1 - 2N})$ asymptotic series, and the explicit $O(n^{-5})$ two-term specialization.
2. **Strict enveloping asymptotic expansion and explicit bounds for $f(\nu)$** (Section VI):
   expressing $H_k - \log k - \gamma - \frac{1}{2k}$ as a Laplace integral of the Binet kernel,
   deducing the alternating Mittag–Leffler kernel representation of $g(\nu)$ and $f(\nu)$, and
   proving the strict enveloping series for $f(\nu)$ together with the sharp bounds
   $0 < f(\nu) < \frac{7}{480\pi\nu^4}$ and
   $\frac{7}{480\pi\nu^4} - \frac{31}{4032\pi\nu^6} < f(\nu)$ for every $\nu \ge 1$.

## Main declarations

* `watsonSum_eq_integral_unit`, `watsonSum_eq_log_euler_sub_binet_fermiDirac`: unit-interval
  rational and Binet–Fermi–Dirac integral representations of Watson's sum $S_n$ ($n \ge 2$).
* `exists_watsonSum_expansion`, `watsonSum_asymptotics`, `watsonSum_asymptotics_order_five`:
  strict enveloping expansion ($0 < \lambda < 1$), full $O(n^{1 - 2N})$ asymptotic expansion, and
  explicit $O(n^{-5})$ specialization of $S_n$.
* `exists_errApproxF_enveloping`, `errApproxF_pos`, `errApproxF_lt`, `errApproxF_gt_two_term`:
  strict enveloping asymptotic expansion ($0 < \lambda < 1$) and explicit one- and two-term bounds
  for $f(\nu)$ ($\nu \ge 1$).

## Source correspondence

* `article.tex`:
  - Remark 1: `watsonSum_eq_integral_unit`,
    `watsonSum_eq_log_euler_sub_binet_fermiDirac`, `exists_watsonSum_expansion`,
    `watsonSum_asymptotics`, `watsonSum_asymptotics_order_five`.
  - Section VI (`\label{98432fny89}`, `\label{894cb937832x}` and surrounding display bounds):
    `exists_errApproxF_enveloping`, `errApproxF_pos`, `errApproxF_lt`, `errApproxF_gt_two_term`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2407_19223

/-! ### Shared arithmetic, Bernoulli, and half-line integral helpers -/

private lemma bernoulli_four_eq : bernoulli 4 = -1 / 30 := by
  have h5 := sum_bernoulli 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    bernoulli_zero, bernoulli_one, bernoulli_two,
    bernoulli_eq_zero_of_odd (⟨1, rfl⟩ : Odd 3) (by omega)] at h5
  norm_num at h5; linarith

private lemma bernoulli_six_eq : bernoulli 6 = 1 / 42 := by
  have h7 := sum_bernoulli 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_four_eq,
    bernoulli_eq_zero_of_odd (⟨1, rfl⟩ : Odd 3) (by omega),
    bernoulli_eq_zero_of_odd (⟨2, rfl⟩ : Odd 5) (by omega)] at h7
  norm_num at h7; linarith

private lemma factorial_two_mul_eq {r : ℕ} (hr : 1 ≤ r) :
    ((2 * r).factorial : ℝ) = 2 * (r : ℝ) * ((2 * r - 1).factorial : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.add_sub_cancel, Nat.factorial_succ]
  push_cast; ring

private lemma exists_enveloping_factor {k : ℕ} {R A : ℝ}
    (hpos : 0 < (-1 : ℝ) ^ k * R) (hlt : (-1 : ℝ) ^ k * R < (-1 : ℝ) ^ k * A) :
    ∃ lam ∈ Ioo (0 : ℝ) 1, R = lam * A := by
  have hA_pos : 0 < (-1 : ℝ) ^ k * A := hpos.trans hlt
  have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  refine ⟨((-1 : ℝ) ^ k * R) / ((-1 : ℝ) ^ k * A),
    ⟨div_pos hpos hA_pos, (div_lt_one hA_pos).mpr hlt⟩, ?_⟩
  have h1 : ((-1 : ℝ) ^ k * R) / ((-1 : ℝ) ^ k * A) * ((-1 : ℝ) ^ k * A) = (-1 : ℝ) ^ k * R :=
    div_mul_cancel₀ _ hA_pos.ne'
  have h2 : (-1 : ℝ) ^ k * (((-1 : ℝ) ^ k * R) / ((-1 : ℝ) ^ k * A) * A) = (-1 : ℝ) ^ k * R := by
    linarith
  have h3 := congrArg (fun x ↦ (-1 : ℝ) ^ k * x) h2
  simp only [← mul_assoc, hsq, one_mul] at h3
  exact h3.symm

private lemma setIntegral_Ioi_pos {f : ℝ → ℝ} (hint : IntegrableOn f (Ioi 0))
    (hpos : ∀ t ∈ Ioi (0 : ℝ), 0 < f t) :
    0 < ∫ t in Ioi (0 : ℝ), f t := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · rw [inter_eq_right.mpr fun t ht ↦ (hpos t ht).ne', Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using (hpos t ht).le
  · exact hint

private lemma integrableOn_exp_neg_mul_Ioi {w : ℝ} (hw : 0 < w) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-w * t)) (Ioi 0) :=
  (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi zero_lt_one hw).congr_fun
    (fun _ _ ↦ by simp [neg_mul]) measurableSet_Ioi

private lemma integral_exp_neg_mul_Ioi {w : ℝ} (hw : 0 < w) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-w * t) = 1 / w := by
  simpa [Real.Gamma_one, neg_mul] using Real.integral_rpow_mul_exp_neg_mul_Ioi zero_lt_one hw

private lemma integrableOn_pow_mul_exp_neg_mul_Ioi (m : ℕ) {w : ℝ} (hw : 0 < w) :
    IntegrableOn (fun t : ℝ ↦ t ^ m * Real.exp (-w * t)) (Ioi 0) :=
  (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := (m : ℝ) + 1) (by positivity) hw).congr_fun
    (fun _ _ ↦ by dsimp only; rw [add_sub_cancel_right, Real.rpow_natCast, neg_mul])
    measurableSet_Ioi

private lemma integral_pow_mul_exp_neg_mul_Ioi (m : ℕ) {w : ℝ} (hw : 0 < w) :
    ∫ t in Ioi (0 : ℝ), t ^ m * Real.exp (-w * t) = (m.factorial : ℝ) / w ^ (m + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (m : ℝ) + 1) (by positivity) hw
  have hcongr : ∫ t in Ioi (0 : ℝ), t ^ m * Real.exp (-w * t) =
      ∫ t in Ioi (0 : ℝ), t ^ ((m : ℝ) + 1 - 1) * Real.exp (-(w * t)) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
      rw [add_sub_cancel_right, Real.rpow_natCast, neg_mul]
  rw [hcongr, h, Real.Gamma_nat_eq_factorial, one_div, Real.inv_rpow hw.le,
    show w ^ ((m : ℝ) + 1) = w ^ (m + 1) by exact_mod_cast Real.rpow_natCast w (m + 1),
    div_eq_inv_mul]

private lemma integrableOn_frullani_exp {a : ℝ} (ha : 1 ≤ a) :
    IntegrableOn (fun t : ℝ ↦ (Real.exp (-t) - Real.exp (-a * t)) / t) (Ioi 0) := by
  refine ((integrableOn_exp_neg_mul_Ioi zero_lt_one).const_mul (a - 1)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hnn : 0 ≤ Real.exp (-t) - Real.exp (-a * t) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))
  rw [Real.norm_of_nonneg (div_nonneg hnn ht.le), div_le_iff₀ ht]
  have hfac : Real.exp (-t) - Real.exp (-a * t) =
      Real.exp (-t) * (1 - Real.exp (-(a - 1) * t)) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
  have hle : 1 - Real.exp (-(a - 1) * t) ≤ (a - 1) * t := by
    linarith [Real.add_one_le_exp (-(a - 1) * t)]
  rw [hfac, neg_one_mul]
  nlinarith [Real.exp_pos (-t)]

private lemma integral_frullani_exp {a : ℝ} (ha : 1 ≤ a) :
    ∫ t in Ioi (0 : ℝ), (Real.exp (-t) - Real.exp (-a * t)) / t = Real.log a := by
  have hf : LocallyIntegrableOn (fun x : ℝ ↦ Real.exp (-x)) (Ioi 0) :=
    (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-x)).locallyIntegrable.locallyIntegrableOn _
  have hL : Tendsto (fun x : ℝ ↦ Real.exp (-x)) (𝓝[>] 0) (𝓝 1) := by
    have h0 : Tendsto (fun x : ℝ ↦ Real.exp (-x)) (𝓝 0) (𝓝 (Real.exp (-0))) :=
      (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-x)).continuousAt.tendsto
    simpa using h0.mono_left nhdsWithin_le_nhds
  have hint : IntegrableOn
      (fun x : ℝ ↦ x⁻¹ • (Real.exp (-(1 * x)) - Real.exp (-(a * x)))) (Ioi 0) :=
    (integrableOn_frullani_exp ha).congr_fun
      (fun _ _ ↦ by simp only [smul_eq_mul, div_eq_inv_mul, one_mul, neg_mul]) measurableSet_Ioi
  have hfr := Frullani.integral_Ioi_eq hf zero_lt_one (zero_lt_one.trans_le ha) hL
    Real.tendsto_exp_neg_atTop_nhds_zero hint
  simp only [div_one, sub_zero, smul_eq_mul, mul_one] at hfr
  rw [← hfr]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
    simp only [div_eq_inv_mul, one_mul, neg_mul]

/-! ### Part A: Integral representations and complete enveloping asymptotics of `watsonSum` -/

private lemma rpow_sub_subst_eq {n l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n - 1) {y : ℝ} (hy : 0 < y) :
    ((n : ℝ) * y ^ ((n : ℝ) - 1)) *
        ((y ^ (n : ℝ)) ^ ((l : ℝ) / (n : ℝ) - 1) / (y ^ (n : ℝ) + 1)) =
      (n : ℝ) * (y ^ (l - 1) / (1 + y ^ n)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow1 : (y ^ (n : ℝ)) ^ ((l : ℝ) / (n : ℝ) - 1) = y ^ ((l : ℝ) - (n : ℝ)) := by
    rw [← Real.rpow_mul hy.le]; congr 1; field_simp [hn0]
  have hpow2 : y ^ ((n : ℝ) - 1) * y ^ ((l : ℝ) - (n : ℝ)) = y ^ (l - 1) := by
    rw [← Real.rpow_add hy, show (n : ℝ) - 1 + ((l : ℝ) - (n : ℝ)) = ((l - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub hl1, Nat.cast_one]; ring, Real.rpow_natCast]
  rw [hpow1, Real.rpow_natCast, add_comm (y ^ n) 1]
  calc
    (n : ℝ) * y ^ ((n : ℝ) - 1) * (y ^ ((l : ℝ) - (n : ℝ)) / (1 + y ^ n))
      = (n : ℝ) * ((y ^ ((n : ℝ) - 1) * y ^ ((l : ℝ) - (n : ℝ))) / (1 + y ^ n)) := by ring
    _ = (n : ℝ) * (y ^ (l - 1) / (1 + y ^ n)) := by rw [hpow2]

private lemma integrableOn_pow_div_one_add_pow_Ioi {n l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n - 1) :
    IntegrableOn (fun y : ℝ ↦ y ^ (l - 1) / (1 + y ^ n)) (Ioi 0) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hs0 : 0 < (l : ℝ) / (n : ℝ) := div_pos (Nat.cast_pos.mpr (by omega)) hn_pos
  have hs1 : (l : ℝ) / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast (by omega : l < n))
  have hcomp := (integrableOn_Ioi_comp_rpow_iff
    (fun x : ℝ ↦ x ^ ((l : ℝ) / (n : ℝ) - 1) / (x + 1)) hn_pos.ne').mpr
    (TauCeti.integrableOn_rpow_div_add ((l : ℝ) / (n : ℝ)) 1 hs0 hs1 zero_lt_one)
  have hscaled : IntegrableOn (fun y : ℝ ↦ (n : ℝ) * (y ^ (l - 1) / (1 + y ^ n))) (Ioi 0) :=
    hcomp.congr_fun (fun y hy ↦ by
      simp only [smul_eq_mul, abs_of_pos hn_pos]; exact rpow_sub_subst_eq hl1 hln hy)
      measurableSet_Ioi
  exact IntegrableOn.congr_fun (hscaled.const_mul (n : ℝ)⁻¹)
    (fun _ _ ↦ by field_simp [hn_pos.ne']) measurableSet_Ioi

private lemma inv_sin_pi_mul_div_eq_integral {n l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n - 1) :
    (Real.sin (Real.pi * (l : ℝ) / (n : ℝ)))⁻¹ =
      ((n : ℝ) / Real.pi) * ∫ y in Ioi (0 : ℝ), y ^ (l - 1) / (1 + y ^ n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hs0 : 0 < (l : ℝ) / (n : ℝ) := div_pos (Nat.cast_pos.mpr (by omega)) hn_pos
  have hs1 : (l : ℝ) / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast (by omega : l < n))
  have hmellin := TauCeti.integral_rpow_div_add ((l : ℝ) / (n : ℝ)) 1 hs0 hs1 zero_lt_one
  rw [Real.one_rpow, one_mul, mul_div_assoc'] at hmellin
  have hsub := integral_comp_rpow_Ioi_of_pos
    (g := fun x : ℝ ↦ x ^ ((l : ℝ) / (n : ℝ) - 1) / (x + 1)) hn_pos
  rw [hmellin] at hsub
  have hcongr : ∫ y in Ioi (0 : ℝ), (n : ℝ) * (y ^ (l - 1) / (1 + y ^ n)) =
      Real.pi / Real.sin (Real.pi * (l : ℝ) / (n : ℝ)) := by
    rw [← hsub]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    simp only [smul_eq_mul]; exact (rpow_sub_subst_eq hl1 hln hy).symm
  rw [integral_const_mul] at hcongr
  have hsin_ne : Real.sin (Real.pi * (l : ℝ) / (n : ℝ)) ≠ 0 := (sin_pi_mul_div_pos hl1 hln).ne'
  calc
    (Real.sin (Real.pi * (l : ℝ) / (n : ℝ)))⁻¹
      = (Real.pi / Real.sin (Real.pi * (l : ℝ) / (n : ℝ))) / Real.pi := by
          field_simp [Real.pi_ne_zero, hsin_ne]
    _ = ((n : ℝ) * ∫ y in Ioi (0 : ℝ), y ^ (l - 1) / (1 + y ^ n)) / Real.pi := by rw [← hcongr]
    _ = ((n : ℝ) / Real.pi) * ∫ y in Ioi (0 : ℝ), y ^ (l - 1) / (1 + y ^ n) := by ring

/-- **Unit-interval rational integral representation of Watson's sum**: for every `n ≥ 2`,
`S_n = (2 * n / π) * ∫ x in 0..1, (1 - x ^ (n - 1)) / ((1 + x ^ n) * (1 - x))`. -/
theorem watsonSum_eq_integral_unit {n : ℕ} (hn : 2 ≤ n) :
    watsonSum n =
      (2 * (n : ℝ) / Real.pi) *
        ∫ x in (0 : ℝ)..1, (1 - x ^ (n - 1)) / ((1 + x ^ n) * (1 - x)) := by
  let g : ℝ → ℝ := fun y ↦ (∑ l ∈ Finset.Icc 1 (n - 1), y ^ (l - 1)) / (1 + y ^ n)
  have hint_l (l : ℕ) (hl : l ∈ Finset.Icc 1 (n - 1)) :
      IntegrableOn (fun y : ℝ ↦ y ^ (l - 1) / (1 + y ^ n)) (Ioi 0) :=
    integrableOn_pow_div_one_add_pow_Ioi (Finset.mem_Icc.mp hl).1 (Finset.mem_Icc.mp hl).2
  have hint_g : IntegrableOn g (Ioi 0) :=
    IntegrableOn.congr_fun (integrable_finsetSum _ hint_l)
      (fun y _ ↦ by dsimp only [g]; rw [Finset.sum_div]) measurableSet_Ioi
  have hS_Ioi : watsonSum n = ((n : ℝ) / Real.pi) * ∫ y in Ioi (0 : ℝ), g y := by
    rw [watsonSum_def]
    have hsum_eq :
        ∑ l ∈ Finset.Icc 1 (n - 1), (Real.sin (Real.pi * (l : ℝ) / (n : ℝ)))⁻¹ =
          ((n : ℝ) / Real.pi) *
            ∑ l ∈ Finset.Icc 1 (n - 1), ∫ y in Ioi (0 : ℝ), y ^ (l - 1) / (1 + y ^ n) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l hl ↦
        inv_sin_pi_mul_div_eq_integral (Finset.mem_Icc.mp hl).1 (Finset.mem_Icc.mp hl).2
    rw [hsum_eq, ← integral_finsetSum _ hint_l]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by dsimp only [g]; rw [Finset.sum_div]
  have himg_inv : (fun u : ℝ ↦ u⁻¹) '' Ioo (0 : ℝ) 1 = Ioi (1 : ℝ) := by
    ext y; simp only [mem_image, mem_Ioo, mem_Ioi]
    exact ⟨fun ⟨u, ⟨hu0, hu1⟩, hy⟩ ↦ hy ▸ (one_lt_inv₀ hu0).mpr hu1,
      fun hy ↦ ⟨y⁻¹, ⟨inv_pos.mpr (zero_lt_one.trans hy), inv_lt_one_of_one_lt₀ hy⟩, inv_inv y⟩⟩
  have hinv_symm : ∀ u ∈ Ioo (0 : ℝ) 1, |-(u ^ 2)⁻¹| • g u⁻¹ = g u := by
    intro u ⟨hu0, _⟩
    have hun_pos : 0 < u ^ n := pow_pos hu0 n
    rw [smul_eq_mul, abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hu0))]
    dsimp only [g]
    have hden : 1 + (u⁻¹) ^ n = (1 + u ^ n) / u ^ n := by
      rw [inv_pow]; field_simp [hun_pos.ne']; ring
    rw [hden, mul_div_assoc', div_div_eq_mul_div, mul_comm _ (u ^ n), ← mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_bij (fun l _ ↦ n - l)
      (fun l hl ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hl; omega,
        by have := Finset.mem_Icc.mp hl; omega⟩)
      (fun l₁ hl₁ l₂ hl₂ h ↦ by
        have := Finset.mem_Icc.mp hl₁; have := Finset.mem_Icc.mp hl₂; omega)
      (fun l hl ↦ ⟨n - l, Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hl; omega,
        by have := Finset.mem_Icc.mp hl; omega⟩, by have := Finset.mem_Icc.mp hl; omega⟩)
      (fun l hl ↦ ?_)
    obtain ⟨hl1, hln⟩ := Finset.mem_Icc.mp hl
    have hsplit : u ^ n = u ^ (n - l - 1) * (u ^ 2 * u ^ (l - 1)) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [inv_pow, hsplit]
    field_simp [pow_ne_zero 2 hu0.ne', pow_ne_zero (l - 1) hu0.ne']
  have hIoi1 : ∫ y in Ioi (1 : ℝ), g y = ∫ u in Ioo (0 : ℝ) 1, g u := by
    rw [← himg_inv,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
        (fun u hu ↦ (hasDerivAt_inv hu.1.ne').hasDerivWithinAt) inv_injective.injOn]
    exact setIntegral_congr_fun measurableSet_Ioo hinv_symm
  have hsplit : ∫ y in Ioi (0 : ℝ), g y =
      (∫ y in Ioc (0 : ℝ) 1, g y) + ∫ y in Ioi (1 : ℝ), g y := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_g.mono_set Ioc_subset_Ioi_self) (hint_g.mono_set (Ioi_subset_Ioi zero_le_one)),
      Ioc_union_Ioi_eq_Ioi zero_le_one]
  have hg_rat : ∫ u in Ioo (0 : ℝ) 1, g u =
      ∫ x in (0 : ℝ)..1, (1 - x ^ (n - 1)) / ((1 + x ^ n) * (1 - x)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    refine setIntegral_congr_fun measurableSet_Ioo fun u ⟨_, hu1⟩ ↦ ?_
    dsimp only [g]
    have hreidx : ∑ l ∈ Finset.Icc 1 (n - 1), u ^ (l - 1) = ∑ j ∈ Finset.range (n - 1), u ^ j :=
      Finset.sum_bij (fun l _ ↦ l - 1)
        (fun l hl ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hl; omega))
        (fun l₁ hl₁ l₂ hl₂ h ↦ by
          have := Finset.mem_Icc.mp hl₁; have := Finset.mem_Icc.mp hl₂; omega)
        (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega,
          by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
        (fun _ _ ↦ rfl)
    have hgeom : ∑ l ∈ Finset.Icc 1 (n - 1), u ^ (l - 1) = (1 - u ^ (n - 1)) / (1 - u) := by
      rw [hreidx, geom_sum_eq hu1.ne]
      field_simp [sub_ne_zero.mpr hu1.ne', sub_ne_zero.mpr hu1.ne]; ring
    rw [hgeom, div_div, mul_comm (1 - u)]
  rw [hS_Ioi, hsplit, setIntegral_congr_set Ioo_ae_eq_Ioc.symm, hIoi1, hg_rat]; ring

private lemma two_mul_binetMu_one_sub_four_mul_binetMu_half :
    2 * Real.binetMu 1 - 4 * Real.binetMu (1 / 2) = Real.log (2 / Real.pi) := by
  have h1 := Real.log_Gamma_eq_binetMu zero_lt_one
  have h2 := Real.log_Gamma_eq_binetMu (by norm_num : (0 : ℝ) < 1 / 2)
  rw [Real.Gamma_one, Real.log_one, mul_zero, zero_sub] at h1
  rw [Real.Gamma_one_half_eq, Real.log_sqrt Real.pi_pos.le, sub_self, zero_mul, zero_sub] at h2
  rw [Real.log_mul two_ne_zero Real.pi_ne_zero] at h1 h2
  rw [Real.log_div two_ne_zero Real.pi_ne_zero]
  linarith

private lemma exp_sub_two_div_exp_add_one_eq_binet {u : ℝ} (hu : 0 < u) :
    2 * Real.binetKernel u * Real.exp (-u) - 8 * Real.binetKernel (2 * u) * Real.exp (-u) =
      (Real.exp (-u) - 2 / (Real.exp u + 1)) / u := by
  have hgt1 : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu
  have he_sub : Real.exp u - 1 ≠ 0 := by linarith
  have he_add : Real.exp u + 1 ≠ 0 := by linarith
  have h2e : Real.exp (2 * u) - 1 = (Real.exp u - 1) * (Real.exp u + 1) := by
    have hsq : Real.exp (2 * u) = Real.exp u * Real.exp u := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination hsq
  rw [Real.binetKernel_def, Real.binetKernel_def, Real.exp_neg, h2e]
  field_simp [hu.ne', he_sub, he_add, (Real.exp_pos u).ne']; ring

private lemma integrableOn_exp_sub_two_div_exp_add_one {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ (Real.exp (-c * t) - 2 / (Real.exp (c * t) + 1)) / t) (Ioi 0) := by
  refine ((integrableOn_exp_neg_mul_Ioi hc).const_mul c).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hden : 0 < Real.exp (c * t) + 1 := by positivity
  have hid : (Real.exp (-c * t) - 2 / (Real.exp (c * t) + 1)) / t =
      -((1 - Real.exp (-c * t)) / (t * (Real.exp (c * t) + 1))) := by
    rw [neg_mul, Real.exp_neg]
    field_simp [ht.ne', hden.ne', (Real.exp_pos (c * t)).ne']; ring
  have h1 : 0 ≤ 1 - Real.exp (-c * t) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  have h2 : 1 - Real.exp (-c * t) ≤ c * t := by linarith [Real.add_one_le_exp (-c * t)]
  have h3 : 1 / (Real.exp (c * t) + 1) ≤ Real.exp (-c * t) := by
    rw [neg_mul, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) (by linarith)
  rw [hid, norm_neg, Real.norm_of_nonneg (by positivity)]
  calc
    (1 - Real.exp (-c * t)) / (t * (Real.exp (c * t) + 1))
      = ((1 - Real.exp (-c * t)) / t) * (1 / (Real.exp (c * t) + 1)) := by
          rw [div_mul_div_comm, mul_one]
    _ ≤ c * Real.exp (-c * t) := mul_le_mul ((div_le_iff₀ ht).mpr h2) h3 (by positivity) hc.le

private lemma integral_exp_sub_two_div_exp_add_one {c : ℝ} (hc : 0 < c) :
    ∫ t in Ioi (0 : ℝ), (Real.exp (-c * t) - 2 / (Real.exp (c * t) + 1)) / t =
      Real.log (2 / Real.pi) := by
  have hbase :
      ∫ u in Ioi (0 : ℝ), (Real.exp (-u) - 2 / (Real.exp u + 1)) / u = Real.log (2 / Real.pi) := by
    have h1_int : IntegrableOn (fun u : ℝ ↦ 2 * Real.binetKernel u * Real.exp (-u)) (Ioi 0) :=
      IntegrableOn.congr_fun ((Real.integrableOn_binetKernel_mul_exp zero_lt_one).const_mul 2)
        (fun _ _ ↦ by ring_nf) measurableSet_Ioi
    have h2_raw := (integrableOn_Ioi_comp_mul_left_iff
      (fun t : ℝ ↦ Real.binetKernel t * Real.exp (-(1 / 2) * t)) 0 two_pos).mpr
      (by simpa only [mul_zero] using
        Real.integrableOn_binetKernel_mul_exp (by norm_num : (0 : ℝ) < 1 / 2))
    have h2_int :
        IntegrableOn (fun u : ℝ ↦ 8 * Real.binetKernel (2 * u) * Real.exp (-u)) (Ioi 0) :=
      IntegrableOn.congr_fun (h2_raw.const_mul 8)
        (fun _ _ ↦ by ring_nf) measurableSet_Ioi
    have h2_val : ∫ u in Ioi (0 : ℝ), 8 * Real.binetKernel (2 * u) * Real.exp (-u) =
        4 * Real.binetMu (1 / 2) := by
      have hsc := integral_comp_mul_left_Ioi'
        (fun t : ℝ ↦ Real.binetKernel t * Real.exp (-(1 / 2) * t)) 0 two_pos
      simp only [mul_zero, smul_eq_mul, ← Real.binetMu_def] at hsc
      rw [← hsc, ← integral_const_mul, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring_nf
    have h1_val : ∫ u in Ioi (0 : ℝ), 2 * Real.binetKernel u * Real.exp (-u) =
        2 * Real.binetMu 1 := by
      rw [Real.binetMu_def, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring_nf
    rw [← two_mul_binetMu_one_sub_four_mul_binetMu_half, ← h1_val, ← h2_val,
      ← integral_sub h1_int h2_int]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ hu ↦
      (exp_sub_two_div_exp_add_one_eq_binet hu).symm
  have hsc := integral_comp_mul_left_Ioi'
    (fun u : ℝ ↦ (Real.exp (-u) - 2 / (Real.exp u + 1)) / u) 0 hc
  simp only [mul_zero, smul_eq_mul] at hsc
  rw [← hbase, ← hsc, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
    rw [neg_mul]; field_simp [hc.ne', ht.ne']

private lemma integrableOn_mul_binetKernel_div_exp_add_one {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ t * Real.binetKernel t / (Real.exp (c * t) + 1)) (Ioi 0) := by
  have hmeas : Measurable (fun t : ℝ ↦ t * Real.binetKernel t / (Real.exp (c * t) + 1)) := by
    rw [show Real.binetKernel = fun t ↦ (1 / 2 - 1 / t + 1 / (Real.exp t - 1)) / t from
      funext Real.binetKernel_def]
    fun_prop
  refine ((Real.integrableOn_pow_div_exp_add_one_Ioi hc (le_refl 1)).const_mul (1 / 12 : ℝ)).mono'
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg ht.le (Real.binetKernel_pos ht).le)
    (by positivity)), pow_one]
  calc
    t * Real.binetKernel t / (Real.exp (c * t) + 1)
      ≤ t * (1 / 12) / (Real.exp (c * t) + 1) := by gcongr; exact Real.binetKernel_le ht
    _ = 1 / 12 * (t / (Real.exp (c * t) + 1)) := by ring

private lemma watson_exp_integrand_split {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t) :
    Real.exp (-t) *
        ((1 - Real.exp (-t) ^ (n - 1)) / ((1 + Real.exp (-t) ^ n) * (1 - Real.exp (-t)))) =
      ((1 / (1 - Real.exp (-t)) - 1 / t) * Real.exp (-t) +
        (Real.exp (-t) - Real.exp (-(n : ℝ) * t)) / t +
        (Real.exp (-(n : ℝ) * t) - 2 / (Real.exp ((n : ℝ) * t) + 1)) / t) -
        2 * (t * Real.binetKernel t / (Real.exp ((n : ℝ) * t) + 1)) := by
  have hpow_n : Real.exp (-t) ^ n = Real.exp (-(n : ℝ) * t) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hpow_n1 : Real.exp (-t) * Real.exp (-t) ^ (n - 1) = Real.exp (-(n : ℝ) * t) := by
    rw [← pow_succ', show n - 1 + 1 = n by omega, hpow_n]
  have h1et : 1 - Real.exp (-t) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))).ne'
  have het1 : Real.exp t - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)).ne'
  have hent : Real.exp ((n : ℝ) * t) + 1 ≠ 0 := by positivity
  have h1ent : 1 + Real.exp (-(n : ℝ) * t) ≠ 0 := by positivity
  have hexp_ninv : Real.exp (-(n : ℝ) * t) = (Real.exp ((n : ℝ) * t))⁻¹ := by
    rw [neg_mul, Real.exp_neg]
  rw [mul_div_assoc', mul_sub, mul_one, hpow_n1, hpow_n, Real.binetKernel_def,
    Real.exp_neg t, hexp_ninv]
  field_simp [ht.ne', h1et, het1, hent, h1ent, (Real.exp_pos t).ne',
    (Real.exp_pos ((n : ℝ) * t)).ne']
  ring

/-- **Binet–Fermi–Dirac integral representation of Watson's sum**: for every `n ≥ 2`,
`S_n = (2 * n / π) * (log (2 * n / π) + γ) -
  (4 * n / π) * ∫_{t > 0} t * binetKernel t / (e^{nt} + 1) dt`. -/
theorem watsonSum_eq_log_euler_sub_binet_fermiDirac {n : ℕ} (hn : 2 ≤ n) :
    watsonSum n =
      (2 * (n : ℝ) / Real.pi) * (Real.log (2 * (n : ℝ) / Real.pi) + Real.eulerMascheroniConstant) -
        (4 * (n : ℝ) / Real.pi) *
          ∫ t in Set.Ioi (0 : ℝ), t * Real.binetKernel t / (Real.exp ((n : ℝ) * t) + 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have himg : (fun t : ℝ ↦ Real.exp (-t)) '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
    ext x; simp only [mem_image, mem_Ioi, mem_Ioo]
    exact ⟨fun ⟨t, ht, hx⟩ ↦ hx ▸ ⟨Real.exp_pos (-t),
        Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩,
      fun ⟨hx0, hx1⟩ ↦ ⟨-Real.log x, neg_pos.mpr (Real.log_neg hx0 hx1),
        by rw [neg_neg, Real.exp_log hx0]⟩⟩
  have hderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) (Ioi 0) t := fun t _ ↦ by
    simpa using ((hasDerivAt_id t).neg.exp).hasDerivWithinAt
  have hinj : InjOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi 0) :=
    (Real.exp_injective.comp neg_injective).injOn
  have hI : ∫ x in (0 : ℝ)..1, (1 - x ^ (n - 1)) / ((1 + x ^ n) * (1 - x)) =
      (Real.log (2 * (n : ℝ) / Real.pi) + Real.eulerMascheroniConstant) -
        2 * ∫ t in Ioi (0 : ℝ), t * Real.binetKernel t / (Real.exp ((n : ℝ) * t) + 1) := by
    rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
      ← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    let f1 : ℝ → ℝ := fun t ↦ (1 / (1 - Real.exp (-t)) - 1 / t) * Real.exp (-t)
    let f2 : ℝ → ℝ := fun t ↦ (Real.exp (-t) - Real.exp (-(n : ℝ) * t)) / t
    let f3 : ℝ → ℝ := fun t ↦ (Real.exp (-(n : ℝ) * t) - 2 / (Real.exp ((n : ℝ) * t) + 1)) / t
    let f4 : ℝ → ℝ := fun t ↦ 2 * (t * Real.binetKernel t / (Real.exp ((n : ℝ) * t) + 1))
    have h1 : IntegrableOn f1 (Ioi 0) := Real.integrableOn_euler_kernel_Ioi
    have h2 : IntegrableOn f2 (Ioi 0) := integrableOn_frullani_exp hn_ge1
    have h3 : IntegrableOn f3 (Ioi 0) := integrableOn_exp_sub_two_div_exp_add_one hn_pos
    have h4 : IntegrableOn f4 (Ioi 0) :=
      (integrableOn_mul_binetKernel_div_exp_add_one hn_pos).const_mul 2
    have h12 : IntegrableOn (fun t ↦ f1 t + f2 t) (Ioi 0) := h1.add h2
    have h123 : IntegrableOn (fun t ↦ f1 t + f2 t + f3 t) (Ioi 0) := h12.add h3
    have hcongr :
        ∫ t in Ioi (0 : ℝ),
            |-Real.exp (-t)| •
              ((1 - Real.exp (-t) ^ (n - 1)) / ((1 + Real.exp (-t) ^ n) * (1 - Real.exp (-t)))) =
          ∫ t in Ioi (0 : ℝ), ((f1 t + f2 t + f3 t) - f4 t) :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
        rw [smul_eq_mul, abs_neg, abs_of_pos (Real.exp_pos (-t))]
        exact watson_exp_integrand_split hn ht
    rw [hcongr, integral_sub h123 h4, integral_add h12 h3, integral_add h1 h2]
    dsimp only [f1, f2, f3, f4]
    rw [integral_const_mul, ← Real.eulerMascheroniConstant_eq_integral,
      integral_frullani_exp hn_ge1, integral_exp_sub_two_div_exp_add_one hn_pos]
    have hlog : Real.log (n : ℝ) + Real.log (2 / Real.pi) = Real.log (2 * (n : ℝ) / Real.pi) := by
      rw [← Real.log_mul hn_pos.ne' (div_pos two_pos Real.pi_pos).ne']; congr 1; ring
    linarith
  rw [watsonSum_eq_integral_unit hn, hI]; ring

private lemma watsonTerm_eq_integral {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) :
    (4 * (n : ℝ) / Real.pi) *
        ((bernoulli (2 * r) : ℝ) / ((2 * r).factorial : ℝ) *
          ∫ t in Ioi (0 : ℝ), t ^ (2 * r - 1) / (Real.exp ((n : ℝ) * t) + 1)) =
      (2 / Real.pi) *
        ((-1 : ℝ) ^ (r + 1) * ((2 : ℝ) ^ (2 * r - 1) - 1) * Real.pi ^ (2 * r) *
          (bernoulli (2 * r) : ℝ) ^ 2 /
          ((r : ℝ) * ((2 * r).factorial : ℝ) * (n : ℝ) ^ (2 * r - 1))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac0 : ((2 * r).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [Real.integral_pow_div_exp_add_one hr hn_pos]
  have hzpow : (2 : ℝ) ^ (1 - 2 * (r : ℤ)) = 2 / (2 : ℝ) ^ (2 * r) := by
    rw [zpow_sub₀ two_ne_zero, zpow_one,
      show 2 * (r : ℤ) = ((2 * r : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  have hpow2 : (2 : ℝ) ^ (2 * r) = 2 * (2 : ℝ) ^ (2 * r - 1) := by
    have hsub : 2 * r = (2 * r - 1) + 1 := by omega
    conv_lhs => rw [hsub, pow_succ']
  have hpow_n : (n : ℝ) ^ (2 * r) = (n : ℝ) * (n : ℝ) ^ (2 * r - 1) := by
    have hsub : 2 * r = (2 * r - 1) + 1 := by omega
    conv_lhs => rw [hsub, pow_succ']
  rw [hzpow, mul_pow 2 Real.pi, hpow2, hpow_n]
  field_simp [Real.pi_ne_zero, hr0, hfac0, hn_pos.ne', pow_ne_zero (2 * r - 1) two_ne_zero,
    pow_ne_zero (2 * r - 1) hn_pos.ne']

/-- **Strict enveloping asymptotic expansion of Watson's sum `S_n`** (Remark 1): for every `n ≥
2` and `N ≥ 1`, the remainder after `N - 1`
Bernoulli-squared terms has the exact sign of the `N`-th term and strictly smaller magnitude
(`0 < lam < 1`). -/
theorem exists_watsonSum_expansion {n N : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N) :
    ∃ lam ∈ Set.Ioo (0 : ℝ) 1,
      watsonSum n =
        (2 * (n : ℝ) / Real.pi) *
            (Real.log (2 * (n : ℝ) / Real.pi) + Real.eulerMascheroniConstant) -
          (2 / Real.pi) * ∑ r ∈ Finset.Ico 1 N,
            (-1 : ℝ) ^ (r + 1) * ((2 : ℝ) ^ (2 * r - 1) - 1) * Real.pi ^ (2 * r) *
              (bernoulli (2 * r) : ℝ) ^ 2 /
              ((r : ℝ) * ((2 * r).factorial : ℝ) * (n : ℝ) ^ (2 * r - 1)) -
          (2 * lam / Real.pi) *
            ((-1 : ℝ) ^ (N + 1) * ((2 : ℝ) ^ (2 * N - 1) - 1) * Real.pi ^ (2 * N) *
              (bernoulli (2 * N) : ℝ) ^ 2 /
              ((N : ℝ) * ((2 * N).factorial : ℝ) * (n : ℝ) ^ (2 * N - 1))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let M : ℕ := N - 1
  have hM1 : M + 1 = N := by omega
  let c : ℕ → ℝ := fun j ↦ (bernoulli (2 * (j + 1)) : ℝ) / ((2 * (j + 1)).factorial : ℝ)
  have hterm_int (j : ℕ) :
      IntegrableOn (fun t : ℝ ↦ c j * (t ^ (2 * j + 1) / (Real.exp ((n : ℝ) * t) + 1))) (Ioi 0) :=
    (Real.integrableOn_pow_div_exp_add_one_Ioi hn_pos (by omega)).const_mul _
  have hsum_int : IntegrableOn
      (fun t : ℝ ↦ ∑ j ∈ Finset.range M, c j * (t ^ (2 * j + 1) / (Real.exp ((n : ℝ) * t) + 1)))
      (Ioi 0) :=
    integrable_finsetSum _ fun j _ ↦ hterm_int j
  have hrem_int : IntegrableOn
      (fun t : ℝ ↦ t * Real.binetKernelRem M t / (Real.exp ((n : ℝ) * t) + 1)) (Ioi 0) := by
    refine ((integrableOn_mul_binetKernel_div_exp_add_one hn_pos).sub hsum_int).congr_fun
      (fun t _ ↦ ?_) measurableSet_Ioi
    rw [Pi.sub_apply, Real.binetKernelRem_def, mul_sub, sub_div, Finset.mul_sum, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [c]; rw [pow_succ]; ring
  have hsplit_int :
      ∫ t in Ioi (0 : ℝ), t * Real.binetKernel t / (Real.exp ((n : ℝ) * t) + 1) =
        (∑ j ∈ Finset.range M,
          c j * ∫ t in Ioi (0 : ℝ), t ^ (2 * j + 1) / (Real.exp ((n : ℝ) * t) + 1)) +
          ∫ t in Ioi (0 : ℝ), t * Real.binetKernelRem M t / (Real.exp ((n : ℝ) * t) + 1) := by
    have hcongr :
        ∫ t in Ioi (0 : ℝ), t * Real.binetKernel t / (Real.exp ((n : ℝ) * t) + 1) =
          ∫ t in Ioi (0 : ℝ),
            ((∑ j ∈ Finset.range M, c j * (t ^ (2 * j + 1) / (Real.exp ((n : ℝ) * t) + 1))) +
              t * Real.binetKernelRem M t / (Real.exp ((n : ℝ) * t) + 1)) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        rw [Real.binetKernelRem_def, mul_sub, sub_div, Finset.mul_sum, Finset.sum_div]
        have hsum_eq :
            ∑ j ∈ Finset.range M,
              t * (c j * t ^ (2 * j)) / (Real.exp ((n : ℝ) * t) + 1) =
            ∑ j ∈ Finset.range M, c j * (t ^ (2 * j + 1) / (Real.exp ((n : ℝ) * t) + 1)) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ]; ring
        dsimp only [c] at hsum_eq ⊢; rw [hsum_eq]; ring
    rw [hcongr, integral_add hsum_int hrem_int, integral_finsetSum _ fun j _ ↦ hterm_int j]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  have hsum_eval :
      (4 * (n : ℝ) / Real.pi) *
          (∑ j ∈ Finset.range M,
            c j * ∫ t in Ioi (0 : ℝ), t ^ (2 * j + 1) / (Real.exp ((n : ℝ) * t) + 1)) =
        (2 / Real.pi) * ∑ r ∈ Finset.Ico 1 N,
          (-1 : ℝ) ^ (r + 1) * ((2 : ℝ) ^ (2 * r - 1) - 1) * Real.pi ^ (2 * r) *
            (bernoulli (2 * r) : ℝ) ^ 2 /
            ((r : ℝ) * ((2 * r).factorial : ℝ) * (n : ℝ) ^ (2 * r - 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_bij (fun j _ ↦ j + 1)
      (fun j hj ↦ Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun r hr ↦ ⟨r - 1, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hr; omega),
        by have := Finset.mem_Ico.mp hr; omega⟩)
      (fun j _ ↦ by
        simpa only [show 2 * (j + 1) - 1 = 2 * j + 1 by omega] using
          watsonTerm_eq_integral hn (by omega : 1 ≤ j + 1))
  let R : ℝ := (4 * (n : ℝ) / Real.pi) *
    ∫ t in Ioi (0 : ℝ), t * Real.binetKernelRem M t / (Real.exp ((n : ℝ) * t) + 1)
  let A : ℝ := (2 / Real.pi) *
    ((-1 : ℝ) ^ (N + 1) * ((2 : ℝ) ^ (2 * N - 1) - 1) * Real.pi ^ (2 * N) *
      (bernoulli (2 * N) : ℝ) ^ 2 /
      ((N : ℝ) * ((2 * N).factorial : ℝ) * (n : ℝ) ^ (2 * N - 1)))
  have hsign_M : (-1 : ℝ) ^ (N + 1) = (-1 : ℝ) ^ M := by
    rw [show N + 1 = M + 2 by omega, pow_add]; norm_num
  have habs_B : |(bernoulli (2 * N) : ℝ)| = (-1 : ℝ) ^ (N + 1) * (bernoulli (2 * N) : ℝ) := by
    have hpos := Real.neg_one_pow_mul_bernoulli_two_mul_pos hN
    rw [← abs_of_pos hpos, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hR_pos : 0 < (-1 : ℝ) ^ (N + 1) * R := by
    have heq : (-1 : ℝ) ^ (N + 1) * R = (4 * (n : ℝ) / Real.pi) *
        ∫ t in Ioi (0 : ℝ),
          (-1 : ℝ) ^ M * (t * Real.binetKernelRem M t / (Real.exp ((n : ℝ) * t) + 1)) := by
      dsimp only [R]; rw [hsign_M, integral_const_mul]; ring
    rw [heq]
    refine mul_pos (by positivity) (setIntegral_Ioi_pos (hrem_int.const_mul _) fun t ht ↦ ?_)
    have hker := Real.neg_one_pow_mul_binetKernelRem_pos M ht
    rw [show (-1 : ℝ) ^ M * (t * Real.binetKernelRem M t / (Real.exp ((n : ℝ) * t) + 1)) =
      t * ((-1 : ℝ) ^ M * Real.binetKernelRem M t) / (Real.exp ((n : ℝ) * t) + 1) by ring]
    exact div_pos (mul_pos ht hker) (by positivity)
  have hR_lt : (-1 : ℝ) ^ (N + 1) * R < (-1 : ℝ) ^ (N + 1) * A := by
    have htop_int : IntegrableOn
        (fun t : ℝ ↦ |(bernoulli (2 * N) : ℝ)| / ((2 * N).factorial : ℝ) *
          (t ^ (2 * N - 1) / (Real.exp ((n : ℝ) * t) + 1))) (Ioi 0) :=
      (Real.integrableOn_pow_div_exp_add_one_Ioi hn_pos (by omega)).const_mul _
    have hdiff_eq : (-1 : ℝ) ^ (N + 1) * A - (-1 : ℝ) ^ (N + 1) * R =
        (4 * (n : ℝ) / Real.pi) *
          ∫ t in Ioi (0 : ℝ),
            (|(bernoulli (2 * N) : ℝ)| / ((2 * N).factorial : ℝ) *
                (t ^ (2 * N - 1) / (Real.exp ((n : ℝ) * t) + 1)) -
              (-1 : ℝ) ^ M * (t * Real.binetKernelRem M t / (Real.exp ((n : ℝ) * t) + 1))) := by
      rw [integral_sub htop_int (hrem_int.const_mul _), integral_const_mul, integral_const_mul]
      have hterm := watsonTerm_eq_integral hn hN
      dsimp only [A, R]; rw [← hterm, habs_B, hsign_M]; ring
    rw [← sub_pos, hdiff_eq]
    refine mul_pos (by positivity)
      (setIntegral_Ioi_pos (htop_int.sub (hrem_int.const_mul _)) fun t ht ↦ ?_)
    have hlt := Real.neg_one_pow_mul_binetKernelRem_lt M ht
    rw [hM1] at hlt
    have hpow : t ^ (2 * N - 1) = t * t ^ (2 * M) := by
      rw [show 2 * N - 1 = 2 * M + 1 by omega, pow_succ']
    rw [hpow, show |(bernoulli (2 * N) : ℝ)| / ((2 * N).factorial : ℝ) *
        (t * t ^ (2 * M) / (Real.exp ((n : ℝ) * t) + 1)) -
        (-1 : ℝ) ^ M * (t * Real.binetKernelRem M t / (Real.exp ((n : ℝ) * t) + 1)) =
      t * (|(bernoulli (2 * N) : ℝ)| / ((2 * N).factorial : ℝ) * t ^ (2 * M) -
        (-1 : ℝ) ^ M * Real.binetKernelRem M t) / (Real.exp ((n : ℝ) * t) + 1) by ring]
    exact div_pos (mul_pos ht (sub_pos.mpr hlt)) (by positivity)
  obtain ⟨lam, hlam, hlamA⟩ := exists_enveloping_factor hR_pos hR_lt
  refine ⟨lam, hlam, ?_⟩
  rw [watsonSum_eq_log_euler_sub_binet_fermiDirac hn, hsplit_int,
    mul_add (4 * (n : ℝ) / Real.pi), hsum_eval]
  have hlam_rew : (2 * lam / Real.pi) *
      ((-1 : ℝ) ^ (N + 1) * ((2 : ℝ) ^ (2 * N - 1) - 1) * Real.pi ^ (2 * N) *
        (bernoulli (2 * N) : ℝ) ^ 2 /
        ((N : ℝ) * ((2 * N).factorial : ℝ) * (n : ℝ) ^ (2 * N - 1))) = R := by
    rw [hlamA]; dsimp only [A]; ring
  rw [hlam_rew]; dsimp only [R]; ring

/-- **Complete asymptotic expansion of Watson's sum `S_n`** (Remark 1):
for every `N ≥ 2`, the truncation error after `N - 1` terms is `O(n ^ (1 - 2 * N))` as `n → ∞`. -/
theorem watsonSum_asymptotics {N : ℕ} (hN : 2 ≤ N) :
    (fun n : ℕ ↦
      watsonSum n -
        ((2 * (n : ℝ) / Real.pi) *
            (Real.log (2 * (n : ℝ) / Real.pi) + Real.eulerMascheroniConstant) -
          (2 / Real.pi) * ∑ r ∈ Finset.Ico 1 N,
            (-1 : ℝ) ^ (r + 1) * ((2 : ℝ) ^ (2 * r - 1) - 1) * Real.pi ^ (2 * r) *
              (bernoulli (2 * r) : ℝ) ^ 2 /
              ((r : ℝ) * ((2 * r).factorial : ℝ) * (n : ℝ) ^ (2 * r - 1)))) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (1 - 2 * (N : ℤ))) := by
  let C : ℝ := (2 / Real.pi) *
    (((2 : ℝ) ^ (2 * N - 1) - 1) * Real.pi ^ (2 * N) * (bernoulli (2 * N) : ℝ) ^ 2 /
      ((N : ℝ) * ((2 * N).factorial : ℝ)))
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  obtain ⟨lam, ⟨hlam0, hlam1⟩, hexp⟩ := exists_watsonSum_expansion hn (by omega : 1 ≤ N)
  have hdiff :
      watsonSum n -
        ((2 * (n : ℝ) / Real.pi) *
            (Real.log (2 * (n : ℝ) / Real.pi) + Real.eulerMascheroniConstant) -
          (2 / Real.pi) * ∑ r ∈ Finset.Ico 1 N,
            (-1 : ℝ) ^ (r + 1) * ((2 : ℝ) ^ (2 * r - 1) - 1) * Real.pi ^ (2 * r) *
              (bernoulli (2 * r) : ℝ) ^ 2 /
              ((r : ℝ) * ((2 * r).factorial : ℝ) * (n : ℝ) ^ (2 * r - 1))) =
        (-1 : ℝ) ^ (N + 2) * (lam * (C * ((n : ℝ) ^ (2 * N - 1))⁻¹)) := by
    rw [hexp]; dsimp only [C]; rw [pow_succ (-1 : ℝ) (N + 1)]; ring
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h2pow_gt1 : (1 : ℝ) < (2 : ℝ) ^ (2 * N - 1) :=
    one_lt_pow₀ one_lt_two (by omega : 2 * N - 1 ≠ 0)
  have hC_nn : 0 ≤ C := by
    dsimp only [C]; have : 0 ≤ (2 : ℝ) ^ (2 * N - 1) - 1 := by linarith
    positivity
  have hCn_nn : 0 ≤ C * ((n : ℝ) ^ (2 * N - 1))⁻¹ :=
    mul_nonneg hC_nn (inv_nonneg.mpr (pow_nonneg hn_pos.le _))
  have hzpow : (n : ℝ) ^ (1 - 2 * (N : ℤ)) = ((n : ℝ) ^ (2 * N - 1))⁻¹ := by
    rw [show 1 - 2 * (N : ℤ) = -((2 * N - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
  rw [hdiff, Real.norm_eq_abs, Real.norm_eq_abs, hzpow,
    abs_of_pos (inv_pos.mpr (pow_pos hn_pos _)), abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, abs_of_nonneg (mul_nonneg hlam0.le hCn_nn)]
  exact mul_le_of_le_one_left hCn_nn hlam1.le

/-- **Two-term `O(n ^ (-5))` asymptotic specialization of Watson's sum `S_n`**:
`S_n = (2 * n / π) * (log (2 * n / π) + γ) - π / (36 * n) +
  7 * π ^ 3 / (21600 * n ^ 3) + O(n ^ (-5))`. -/
theorem watsonSum_asymptotics_order_five :
    (fun n : ℕ ↦
      watsonSum n -
        ((2 * (n : ℝ) / Real.pi) *
            (Real.log (2 * (n : ℝ) / Real.pi) + Real.eulerMascheroniConstant) -
          Real.pi / (36 * (n : ℝ)) + 7 * Real.pi ^ 3 / (21600 * (n : ℝ) ^ 3))) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-5 : ℤ)) := by
  refine (watsonSum_asymptotics (N := 3) (by omega)).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hIco : Finset.Ico 1 3 = {1, 2} := by decide
  rw [hIco, Finset.sum_pair (by omega : (1 : ℕ) ≠ 2)]
  simp only [show 2 * 1 = 2 by omega, show 2 * 2 = 4 by omega,
    show 2 * 1 - 1 = 1 by omega, show 2 * 2 - 1 = 3 by omega,
    bernoulli_two, bernoulli_four_eq, Nat.factorial]
  push_cast; field_simp [Real.pi_ne_zero, hn0]; ring

/-! ### Part B: Harmonic–Binet integral, alternating kernel remainder, and `errApproxF` bounds -/

private lemma harmonic_sub_log_sub_euler_eq_integral {k : ℕ} (hk : 1 ≤ k) :
    (harmonic k : ℝ) - Real.log (k : ℝ) - Real.eulerMascheroniConstant - 1 / (2 * (k : ℝ)) =
      -∫ t in Ioi (0 : ℝ), t * Real.binetKernel t * Real.exp (-(k : ℝ) * t) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hdig_k : (harmonic k : ℝ) - Real.eulerMascheroniConstant =
      Real.digamma (k : ℝ) + 1 / (k : ℝ) := by
    have hshift := Real.digamma_apply_add_nat (x := (1 : ℝ))
      (fun m : ℕ ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]) k
    rw [Real.digamma_one, add_comm (1 : ℝ) (k : ℝ),
      Real.digamma_apply_add_one (x := (k : ℝ))
        (fun m : ℕ ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])] at hshift
    have hharm : (harmonic k : ℝ) = ∑ i ∈ Finset.range k, (1 + (i : ℝ))⁻¹ := by
      rw [harmonic, Rat.cast_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Rat.cast_inv, Rat.cast_natCast, Nat.cast_add, Nat.cast_one, add_comm]
    linarith
  let g1 : ℝ → ℝ := fun t ↦ Real.exp (-t) / t - Real.exp (-(k : ℝ) * t) / (1 - Real.exp (-t))
  let g2 : ℝ → ℝ := fun t ↦ (Real.exp (-t) - Real.exp (-(k : ℝ) * t)) / t
  let g3 : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * Real.exp (-(k : ℝ) * t)
  have h1 : IntegrableOn g1 (Ioi 0) := Real.integrableOn_gauss_digamma_Ioi hk_pos
  have h2 : IntegrableOn g2 (Ioi 0) := integrableOn_frullani_exp hk_ge1
  have h3 : IntegrableOn g3 (Ioi 0) := (integrableOn_exp_neg_mul_Ioi hk_pos).const_mul (1 / 2 : ℝ)
  have h12 : IntegrableOn (fun t ↦ g1 t - g2 t) (Ioi 0) := h1.sub h2
  have hcomb :
      Real.digamma (k : ℝ) - Real.log (k : ℝ) + 1 / (2 * (k : ℝ)) =
        ∫ t in Ioi (0 : ℝ), -(t * Real.binetKernel t * Real.exp (-(k : ℝ) * t)) := by
    have hhalf : 1 / (2 * (k : ℝ)) = ∫ t in Ioi (0 : ℝ), g3 t := by
      dsimp only [g3]; rw [integral_const_mul, integral_exp_neg_mul_Ioi hk_pos]; ring
    rw [Real.digamma_eq_integral_Ioi hk_pos, ← integral_frullani_exp hk_ge1, hhalf]
    change (∫ t in Ioi (0 : ℝ), g1 t) - (∫ t in Ioi (0 : ℝ), g2 t) +
      ∫ t in Ioi (0 : ℝ), g3 t = _
    rw [← integral_sub h1 h2, ← integral_add h12 h3]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have h1et : 1 - Real.exp (-t) ≠ 0 :=
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))).ne'
    have het1 : Real.exp t - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)).ne'
    have hrel : 1 / (1 - Real.exp (-t)) = 1 + 1 / (Real.exp t - 1) := by
      rw [Real.exp_neg]; field_simp [h1et, het1, (Real.exp_pos t).ne']; ring
    dsimp only [g1, g2, g3]
    rw [Real.binetKernel_def, show Real.exp (-(k : ℝ) * t) / (1 - Real.exp (-t)) =
      Real.exp (-(k : ℝ) * t) * (1 / (1 - Real.exp (-t))) by ring, hrel]
    field_simp [ht.ne', het1]; ring
  have hhalf_diff : 1 / (k : ℝ) - 1 / (2 * (k : ℝ)) = 1 / (2 * (k : ℝ)) := by ring
  rw [← integral_neg, ← hcomb]; linarith

private lemma integrableOn_mul_binetKernel_mul_exp {w c : ℝ} (hw : 0 < w) (hc : 0 < c) :
    IntegrableOn (fun u : ℝ ↦ u * Real.binetKernel (c * u) * Real.exp (-w * u)) (Ioi 0) := by
  have hmeas : Measurable (fun u : ℝ ↦ u * Real.binetKernel (c * u) * Real.exp (-w * u)) := by
    rw [show Real.binetKernel = fun t ↦ (1 / 2 - 1 / t + 1 / (Real.exp t - 1)) / t from
      funext Real.binetKernel_def]
    fun_prop
  refine ((integrableOn_pow_mul_exp_neg_mul_Ioi 1 hw).const_mul (1 / 12 : ℝ)).mono'
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  have hcu : 0 < c * u := mul_pos hc hu
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hu.le (Real.binetKernel_pos hcu).le)
    (Real.exp_nonneg _)), pow_one]
  calc
    u * Real.binetKernel (c * u) * Real.exp (-w * u)
      ≤ u * (1 / 12) * Real.exp (-w * u) := by gcongr; exact Real.binetKernel_le hcu
    _ = 1 / 12 * (u * Real.exp (-w * u)) := by ring

private lemma integrableOn_altBinetKernel_mul_exp {ν : ℕ} (hν : 1 ≤ ν) :
    IntegrableOn
      (fun u : ℝ ↦ u * (Real.binetKernel (u / 2) - 2 * Real.binetKernel u) *
        Real.exp (-(ν : ℝ) * u)) (Ioi 0) := by
  have hν_pos : (0 : ℝ) < ν := Nat.cast_pos.mpr (by omega)
  have h1 : IntegrableOn
      (fun u : ℝ ↦ u * Real.binetKernel (u / 2) * Real.exp (-(ν : ℝ) * u)) (Ioi 0) :=
    (integrableOn_mul_binetKernel_mul_exp hν_pos (by norm_num : (0 : ℝ) < 1 / 2)).congr_fun
      (fun _ _ ↦ by dsimp only; rw [one_div_mul_eq_div]) measurableSet_Ioi
  have h2 : IntegrableOn
      (fun u : ℝ ↦ 2 * (u * Real.binetKernel u * Real.exp (-(ν : ℝ) * u))) (Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_mul_binetKernel_mul_exp hν_pos zero_lt_one).const_mul 2)
      (fun _ _ ↦ by rw [one_mul]) measurableSet_Ioi
  exact (h1.sub h2).congr_fun (fun _ _ ↦ by rw [Pi.sub_apply]; ring) measurableSet_Ioi

private lemma errApproxG_eq_integral {ν : ℕ} (hν : 1 ≤ ν) :
    errApproxG ν =
      (1 / Real.pi) *
        ∫ u in Ioi (0 : ℝ),
          u * (Real.binetKernel (u / 2) - 2 * Real.binetKernel u) * Real.exp (-(ν : ℝ) * u) := by
  have hν_pos : (0 : ℝ) < ν := Nat.cast_pos.mpr (by omega)
  have hΔ2 := harmonic_sub_log_sub_euler_eq_integral (k := 2 * ν) (by omega)
  have hΔ1 := harmonic_sub_log_sub_euler_eq_integral (k := ν) hν
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul two_ne_zero hν_pos.ne'] at hΔ2
  have halg :
      4 * (harmonic (2 * ν) : ℝ) - 2 * (harmonic ν : ℝ) - 2 * Real.log (ν : ℝ) -
        4 * Real.log 2 - 2 * Real.eulerMascheroniConstant =
      4 * ((harmonic (2 * ν) : ℝ) - (Real.log 2 + Real.log (ν : ℝ)) -
            Real.eulerMascheroniConstant - 1 / (2 * (2 * (ν : ℝ)))) -
        2 * ((harmonic ν : ℝ) - Real.log (ν : ℝ) -
            Real.eulerMascheroniConstant - 1 / (2 * (ν : ℝ))) := by
    field_simp [hν_pos.ne']; ring
  have hscale :
      4 * ∫ t in Ioi (0 : ℝ), t * Real.binetKernel t * Real.exp (-(2 * (ν : ℝ)) * t) =
        ∫ u in Ioi (0 : ℝ), u * Real.binetKernel (u / 2) * Real.exp (-(ν : ℝ) * u) := by
    have hsc := integral_comp_mul_left_Ioi'
      (fun u : ℝ ↦ u * Real.binetKernel (u / 2) * Real.exp (-(ν : ℝ) * u)) 0 two_pos
    simp only [mul_zero, smul_eq_mul] at hsc
    rw [← hsc, ← integral_const_mul, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [show 2 * t / 2 = t by ring]; ring_nf
  have hint1 : IntegrableOn
      (fun u : ℝ ↦ u * Real.binetKernel (u / 2) * Real.exp (-(ν : ℝ) * u)) (Ioi 0) :=
    (integrableOn_mul_binetKernel_mul_exp hν_pos (by norm_num : (0 : ℝ) < 1 / 2)).congr_fun
      (fun _ _ ↦ by dsimp only; rw [one_div_mul_eq_div]) measurableSet_Ioi
  have hint2 : IntegrableOn
      (fun u : ℝ ↦ 2 * (u * Real.binetKernel u * Real.exp (-(ν : ℝ) * u))) (Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_mul_binetKernel_mul_exp hν_pos zero_lt_one).const_mul 2)
      (fun _ _ ↦ by rw [one_mul]) measurableSet_Ioi
  rw [errApproxG_def, halg, hΔ2, hΔ1]
  have hdiff :
      -(4 * (-∫ t in Ioi (0 : ℝ), t * Real.binetKernel t * Real.exp (-(2 * (ν : ℝ)) * t)) -
        2 * (-∫ t in Ioi (0 : ℝ), t * Real.binetKernel t * Real.exp (-(ν : ℝ) * t))) =
      (∫ u in Ioi (0 : ℝ), u * Real.binetKernel (u / 2) * Real.exp (-(ν : ℝ) * u)) -
        ∫ u in Ioi (0 : ℝ), 2 * (u * Real.binetKernel u * Real.exp (-(ν : ℝ) * u)) := by
    rw [← hscale, integral_const_mul]; ring
  rw [neg_mul, ← mul_neg, hdiff, ← integral_sub hint1 hint2]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring

private lemma hasSum_alt_of_even_odd {f : ℕ → ℝ} {s_odd s_all : ℝ}
    (hodd : HasSum (fun m : ℕ ↦ 2 * f (2 * m + 1)) s_odd) (hall : HasSum f s_all) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ (k + 1) * f k) (s_odd - s_all) := by
  let h : ℕ → ℝ := fun k ↦ if Even k then 0 else 2 * f k
  have hh : HasSum h s_odd := by
    have heven : HasSum (fun m : ℕ ↦ h (2 * m)) 0 := by simp [h, hasSum_zero]
    have hodd' : HasSum (fun m : ℕ ↦ h (2 * m + 1)) s_odd :=
      hodd.congr_fun fun m ↦ by
        simp only [h, show ¬Even (2 * m + 1) from Nat.not_even_iff_odd.mpr ⟨m, rfl⟩, ite_false]
    simpa only [zero_add] using heven.even_add_odd hodd'
  refine (hh.sub hall).congr_fun fun k ↦ ?_
  dsimp only [h]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · simp only [show Even (m + m) from ⟨m, rfl⟩, ite_true, zero_sub]
    rw [show m + m + 1 = 2 * m + 1 by omega, pow_succ, pow_mul]; norm_num
  · simp only [show ¬Even (2 * m + 1) from Nat.not_even_iff_odd.mpr ⟨m, rfl⟩, ite_false]
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul]; norm_num; ring

private lemma tsum_neg_one_pow_mul_pos {a : ℕ → ℝ} (hsum : Summable a) (hanti : StrictAnti a) :
    0 < ∑' k : ℕ, (-1 : ℝ) ^ k * a k := by
  have heven : Summable fun m : ℕ ↦ a (2 * m) := hsum.comp_injective fun _ _ h ↦ by omega
  have hodd : Summable fun m : ℕ ↦ a (2 * m + 1) := hsum.comp_injective fun _ _ h ↦ by omega
  have hpair : HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * a k)
      ((∑' m : ℕ, a (2 * m)) + ∑' m : ℕ, -a (2 * m + 1)) :=
    (heven.hasSum.congr_fun fun m ↦ by rw [pow_mul]; norm_num).even_add_odd
      (hodd.neg.hasSum.congr_fun fun m ↦ by rw [pow_succ, pow_mul]; norm_num)
  rw [hpair.tsum_eq, ← heven.tsum_add hodd.neg]
  have hterm_pos (m : ℕ) : 0 < a (2 * m) + -a (2 * m + 1) := by
    linarith [hanti (by omega : 2 * m < 2 * m + 1)]
  exact lt_of_lt_of_le (hterm_pos 0) ((heven.add hodd.neg).le_tsum 0 fun m _ ↦ (hterm_pos m).le)

private lemma tsum_neg_one_pow_div_two_pi_pow_mul_sq_add_pos (m : ℕ) {u C : ℝ}
    (hu : 0 < u) (hC : 0 < C) :
    0 < ∑' k : ℕ, (-1 : ℝ) ^ k *
      (C / ((2 * Real.pi * ((k + 1 : ℕ) : ℝ)) ^ (2 * m) *
        (u ^ 2 + (2 * Real.pi * ((k + 1 : ℕ) : ℝ)) ^ 2))) := by
  let a : ℕ → ℝ := fun k ↦
    C / ((2 * Real.pi * ((k + 1 : ℕ) : ℝ)) ^ (2 * m) *
      (u ^ 2 + (2 * Real.pi * ((k + 1 : ℕ) : ℝ)) ^ 2))
  have ha_sum : Summable a := by
    have hmaj : Summable fun k : ℕ ↦
        C / (2 * Real.pi * ((k + 1 : ℕ) : ℝ)) ^ (2 * (m + 1)) := by
      have h2 := (summable_nat_add_iff 1).mpr
        (Real.summable_one_div_nat_pow.mpr (by omega : 1 < 2 * (m + 1)))
      exact (h2.mul_left (C / (2 * Real.pi) ^ (2 * (m + 1)))).congr fun k ↦ by rw [mul_pow]; ring
    refine hmaj.of_nonneg_of_le (fun _ ↦ by dsimp only [a]; positivity) fun k ↦ ?_
    dsimp only [a]
    rw [show (2 * Real.pi * ((k + 1 : ℕ) : ℝ)) ^ (2 * (m + 1)) =
      (2 * Real.pi * ((k + 1 : ℕ) : ℝ)) ^ (2 * m) *
        (2 * Real.pi * ((k + 1 : ℕ) : ℝ)) ^ 2 by ring]
    exact div_le_div_of_nonneg_left hC.le (by positivity)
      (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
  have ha_anti : StrictAnti a := by
    intro k₁ k₂ hk
    dsimp only [a]
    have hlt : 2 * Real.pi * ((k₁ + 1 : ℕ) : ℝ) < 2 * Real.pi * ((k₂ + 1 : ℕ) : ℝ) := by
      have hk' : ((k₁ + 1 : ℕ) : ℝ) < ((k₂ + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : k₁ + 1 < k₂ + 1)
      exact mul_lt_mul_of_pos_left hk' (by positivity)
    have hden_lt :
        (2 * Real.pi * ((k₁ + 1 : ℕ) : ℝ)) ^ (2 * m) *
            (u ^ 2 + (2 * Real.pi * ((k₁ + 1 : ℕ) : ℝ)) ^ 2) <
          (2 * Real.pi * ((k₂ + 1 : ℕ) : ℝ)) ^ (2 * m) *
            (u ^ 2 + (2 * Real.pi * ((k₂ + 1 : ℕ) : ℝ)) ^ 2) := by
      have hsq : (2 * Real.pi * ((k₁ + 1 : ℕ) : ℝ)) ^ 2 <
          (2 * Real.pi * ((k₂ + 1 : ℕ) : ℝ)) ^ 2 := by gcongr
      have hpow : (2 * Real.pi * ((k₁ + 1 : ℕ) : ℝ)) ^ (2 * m) ≤
          (2 * Real.pi * ((k₂ + 1 : ℕ) : ℝ)) ^ (2 * m) := by gcongr
      have hsum : u ^ 2 + (2 * Real.pi * ((k₁ + 1 : ℕ) : ℝ)) ^ 2 <
          u ^ 2 + (2 * Real.pi * ((k₂ + 1 : ℕ) : ℝ)) ^ 2 := by linarith
      exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hpow hsum (by positivity) (by positivity)
    exact div_lt_div_of_pos_left hC (by positivity) hden_lt
  exact tsum_neg_one_pow_mul_pos ha_sum ha_anti

private noncomputable def altBinetCoeff (r : ℕ) : ℝ :=
  -2 * (1 - (2 : ℝ) ^ (1 - 2 * (r : ℤ))) * (bernoulli (2 * r) : ℝ) / ((2 * r).factorial : ℝ)

private noncomputable def altBinetRem (M : ℕ) (u : ℝ) : ℝ :=
  (Real.binetKernel (u / 2) - 2 * Real.binetKernel u) -
    ∑ j ∈ Finset.range M, altBinetCoeff (j + 1) * u ^ (2 * j)

private lemma hasSum_alt_binetKernel {u : ℝ} (hu : 0 < u) :
    HasSum
      (fun k : ℕ ↦ 4 * (-1 : ℝ) ^ (k + 1) / (u ^ 2 + (2 * Real.pi * ((k + 1 : ℕ) : ℝ)) ^ 2))
      (Real.binetKernel (u / 2) - 2 * Real.binetKernel u) := by
  have hodd : HasSum
      (fun m : ℕ ↦ 2 * ((4 : ℝ) / (u ^ 2 + (2 * Real.pi * ((2 * m + 1 + 1 : ℕ) : ℝ)) ^ 2)))
      (Real.binetKernel (u / 2)) := by
    refine (Real.hasSum_binetKernel (half_pos hu)).congr_fun fun m ↦ ?_
    have h1 : (u / 2) ^ 2 + (2 * Real.pi * ((m + 1 : ℕ) : ℝ)) ^ 2 ≠ 0 := by positivity
    have h2 : u ^ 2 + (2 * Real.pi * ((2 * m + 1 + 1 : ℕ) : ℝ)) ^ 2 ≠ 0 := by positivity
    push_cast; field_simp [h1, h2]; ring
  have hall : HasSum
      (fun k : ℕ ↦ (4 : ℝ) / (u ^ 2 + (2 * Real.pi * ((k + 1 : ℕ) : ℝ)) ^ 2))
      (2 * Real.binetKernel u) :=
    ((Real.hasSum_binetKernel hu).mul_left 2).congr_fun fun _ ↦ by ring
  exact (hasSum_alt_of_even_odd hodd hall).congr_fun fun _ ↦ by ring

private lemma hasSum_alt_four_div_two_pi_pow (j : ℕ) :
    HasSum
      (fun k : ℕ ↦ 4 * (-1 : ℝ) ^ (k + 1) / (2 * Real.pi * ((k + 1 : ℕ) : ℝ)) ^ (2 * (j + 1)))
      ((-1 : ℝ) ^ j * altBinetCoeff (j + 1)) := by
  have hr0 : j + 1 ≠ 0 := Nat.succ_ne_zero j
  have h2r0 : 2 * (j + 1) ≠ 0 := by omega
  have hzeta := (hasSum_nat_add_iff' 1).mpr (hasSum_zeta_nat hr0)
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_pow h2r0, div_zero, sub_zero] at hzeta
  set S : ℝ := (-1 : ℝ) ^ (j + 1 + 1) * (2 : ℝ) ^ (2 * (j + 1) - 1) * Real.pi ^ (2 * (j + 1)) *
    (bernoulli (2 * (j + 1)) : ℝ) / ((2 * (j + 1)).factorial : ℝ) with hS_def
  let f : ℕ → ℝ := fun k ↦ (4 : ℝ) / (2 * Real.pi * ((k + 1 : ℕ) : ℝ)) ^ (2 * (j + 1))
  have hall : HasSum f (4 / (2 * Real.pi) ^ (2 * (j + 1)) * S) :=
    (hzeta.mul_left (4 / (2 * Real.pi) ^ (2 * (j + 1)))).congr_fun fun _ ↦ by
      dsimp only [f]; rw [mul_pow]; ring
  have hodd : HasSum (fun m : ℕ ↦ 2 * f (2 * m + 1)) (8 / (4 * Real.pi) ^ (2 * (j + 1)) * S) :=
    (hzeta.mul_left (8 / (4 * Real.pi) ^ (2 * (j + 1)))).congr_fun fun m ↦ by
      dsimp only [f]
      rw [show 2 * Real.pi * ((2 * m + 1 + 1 : ℕ) : ℝ) =
        (4 * Real.pi) * ((m + 1 : ℕ) : ℝ) by push_cast; ring, mul_pow]; ring
  have hval : 8 / (4 * Real.pi) ^ (2 * (j + 1)) * S -
      4 / (2 * Real.pi) ^ (2 * (j + 1)) * S = (-1 : ℝ) ^ j * altBinetCoeff (j + 1) := by
    rw [hS_def, altBinetCoeff]
    have hzpow : (2 : ℝ) ^ (1 - 2 * ((j + 1 : ℕ) : ℤ)) = 2 / (2 : ℝ) ^ (2 * (j + 1)) := by
      rw [zpow_sub₀ two_ne_zero, zpow_one,
        show 2 * ((j + 1 : ℕ) : ℤ) = ((2 * (j + 1) : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    have hpow2 : (2 : ℝ) ^ (2 * (j + 1)) = 2 * (2 : ℝ) ^ (2 * (j + 1) - 1) := by
      have hsub : 2 * (j + 1) = (2 * (j + 1) - 1) + 1 := by omega
      conv_lhs => rw [hsub, pow_succ']
    have h4pi : (4 * Real.pi) ^ (2 * (j + 1)) =
        (2 : ℝ) ^ (2 * (j + 1)) * (2 * Real.pi) ^ (2 * (j + 1)) := by
      rw [show (4 : ℝ) * Real.pi = 2 * (2 * Real.pi) by ring, mul_pow]
    have hsign : (-1 : ℝ) ^ (j + 1 + 1) = (-1 : ℝ) ^ j := by
      rw [show j + 1 + 1 = j + 2 by omega, pow_add]; norm_num
    rw [h4pi, mul_pow 2 Real.pi, hzpow, hpow2, hsign]
    generalize (bernoulli (2 * (j + 1)) : ℝ) = B
    generalize hF : ((2 * (j + 1)).factorial : ℝ) = F
    have hF0 : F ≠ 0 := hF ▸ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    generalize hP : Real.pi ^ (2 * (j + 1)) = P
    have hP0 : P ≠ 0 := hP ▸ pow_ne_zero _ Real.pi_ne_zero
    generalize hT : (2 : ℝ) ^ (2 * (j + 1) - 1) = T
    have hT0 : T ≠ 0 := hT ▸ pow_ne_zero _ two_ne_zero
    generalize (-1 : ℝ) ^ j = s
    field_simp [hF0, hP0, hT0]
    ring
  rw [← hval]
  exact (hasSum_alt_of_even_odd hodd hall).congr_fun fun _ ↦ by dsimp only [f]; ring

private lemma geometric_alt_binet_identity (M : ℕ) {u a : ℝ} (ha : 0 < a) :
    1 / (u ^ 2 + a ^ 2) -
        ∑ j ∈ Finset.range M, (-1 : ℝ) ^ j * u ^ (2 * j) / a ^ (2 * (j + 1)) =
      (-1 : ℝ) ^ M * u ^ (2 * M) / (a ^ (2 * M) * (u ^ 2 + a ^ 2)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, sub_add_eq_sub_sub, ih]
    have hua : u ^ 2 + a ^ 2 ≠ 0 := by positivity
    rw [pow_succ (-1 : ℝ), show u ^ (2 * (M + 1)) = u ^ (2 * M) * u ^ 2 by ring,
      show a ^ (2 * (M + 1)) = a ^ (2 * M) * a ^ 2 by ring]
    field_simp [hua, pow_ne_zero (2 * M) ha.ne', ha.ne']; ring

private lemma hasSum_neg_one_pow_mul_altBinetRem (M : ℕ) {u : ℝ} (hu : 0 < u) :
    HasSum
      (fun k : ℕ ↦
        (-1 : ℝ) ^ k *
          (4 * u ^ (2 * M) /
            ((2 * Real.pi * ((k + 1 : ℕ) : ℝ)) ^ (2 * M) *
              (u ^ 2 + (2 * Real.pi * ((k + 1 : ℕ) : ℝ)) ^ 2))))
      ((-1 : ℝ) ^ (M + 1) * altBinetRem M u) := by
  have hterm_j (j : ℕ) :
      HasSum
        (fun k : ℕ ↦
          4 * (-1 : ℝ) ^ (k + 1) *
            ((-1 : ℝ) ^ j * u ^ (2 * j) /
              (2 * Real.pi * ((k + 1 : ℕ) : ℝ)) ^ (2 * (j + 1))))
        (altBinetCoeff (j + 1) * u ^ (2 * j)) := by
    have hs := (hasSum_alt_four_div_two_pi_pow j).mul_left ((-1 : ℝ) ^ j * u ^ (2 * j))
    have hsq : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
    have hval : (-1 : ℝ) ^ j * u ^ (2 * j) * ((-1 : ℝ) ^ j * altBinetCoeff (j + 1)) =
        altBinetCoeff (j + 1) * u ^ (2 * j) := by
      calc
        (-1 : ℝ) ^ j * u ^ (2 * j) * ((-1 : ℝ) ^ j * altBinetCoeff (j + 1))
          = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) * (altBinetCoeff (j + 1) * u ^ (2 * j)) := by ring
        _ = altBinetCoeff (j + 1) * u ^ (2 * j) := by rw [hsq, one_mul]
    rw [hval] at hs
    exact hs.congr_fun fun _ ↦ by ring
  have hfin := hasSum_sum fun j (_ : j ∈ Finset.range M) ↦ hterm_j j
  have hdiff := ((hasSum_alt_binetKernel hu).sub hfin).mul_left ((-1 : ℝ) ^ (M + 1))
  refine hdiff.congr_fun fun k ↦ ?_
  have hpull :
      4 * (-1 : ℝ) ^ (k + 1) / (u ^ 2 + (2 * Real.pi * ((k + 1 : ℕ) : ℝ)) ^ 2) -
        ∑ j ∈ Finset.range M,
          4 * (-1 : ℝ) ^ (k + 1) *
            ((-1 : ℝ) ^ j * u ^ (2 * j) / (2 * Real.pi * ((k + 1 : ℕ) : ℝ)) ^ (2 * (j + 1))) =
      4 * (-1 : ℝ) ^ (k + 1) *
        (1 / (u ^ 2 + (2 * Real.pi * ((k + 1 : ℕ) : ℝ)) ^ 2) -
          ∑ j ∈ Finset.range M,
            (-1 : ℝ) ^ j * u ^ (2 * j) / (2 * Real.pi * ((k + 1 : ℕ) : ℝ)) ^ (2 * (j + 1))) := by
    rw [mul_sub, Finset.mul_sum]; congr 1; ring
  have hsign : (-1 : ℝ) ^ (M + 1) * (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ M = (-1 : ℝ) ^ k := by
    rw [show (-1 : ℝ) ^ (M + 1) * (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ M =
      ((-1 : ℝ) ^ M * (-1 : ℝ) ^ M) * ((-1 : ℝ) * (-1 : ℝ)) * (-1 : ℝ) ^ k by
        rw [pow_succ (-1 : ℝ) M, pow_succ (-1 : ℝ) k]; ring,
      ← mul_pow]; norm_num
  rw [hpull, geometric_alt_binet_identity M (u := u) (by positivity)]
  symm
  calc
    (-1 : ℝ) ^ (M + 1) *
        (4 * (-1 : ℝ) ^ (k + 1) *
          ((-1 : ℝ) ^ M * u ^ (2 * M) /
            ((2 * Real.pi * ((k + 1 : ℕ) : ℝ)) ^ (2 * M) *
              (u ^ 2 + (2 * Real.pi * ((k + 1 : ℕ) : ℝ)) ^ 2))))
      = ((-1 : ℝ) ^ (M + 1) * (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ M) *
          (4 * u ^ (2 * M) /
            ((2 * Real.pi * ((k + 1 : ℕ) : ℝ)) ^ (2 * M) *
              (u ^ 2 + (2 * Real.pi * ((k + 1 : ℕ) : ℝ)) ^ 2))) := by ring
    _ = _ := by rw [hsign]

private lemma neg_one_pow_mul_altBinetRem_pos (M : ℕ) {u : ℝ} (hu : 0 < u) :
    0 < (-1 : ℝ) ^ (M + 1) * altBinetRem M u := by
  rw [← (hasSum_neg_one_pow_mul_altBinetRem M hu).tsum_eq]
  exact tsum_neg_one_pow_div_two_pi_pow_mul_sq_add_pos M hu (by positivity)

private lemma neg_one_pow_mul_altBinetRem_lt (M : ℕ) {u : ℝ} (hu : 0 < u) :
    (-1 : ℝ) ^ (M + 1) * altBinetRem M u <
      (-1 : ℝ) ^ (M + 1) * (altBinetCoeff (M + 1) * u ^ (2 * M)) := by
  have hmaj : HasSum
      (fun k : ℕ ↦
        (-1 : ℝ) ^ k *
          (4 * u ^ (2 * M) / (2 * Real.pi * ((k + 1 : ℕ) : ℝ)) ^ (2 * (M + 1))))
      ((-1 : ℝ) ^ (M + 1) * (altBinetCoeff (M + 1) * u ^ (2 * M))) := by
    have h := (hasSum_alt_four_div_two_pi_pow M).mul_left (-u ^ (2 * M))
    rw [show -u ^ (2 * M) * ((-1 : ℝ) ^ M * altBinetCoeff (M + 1)) =
      (-1 : ℝ) ^ (M + 1) * (altBinetCoeff (M + 1) * u ^ (2 * M)) by
        rw [pow_succ (-1 : ℝ) M]; ring] at h
    exact h.congr_fun fun k ↦ by rw [pow_succ (-1 : ℝ) k]; ring
  have hdiff := (hmaj.sub (hasSum_neg_one_pow_mul_altBinetRem M hu)).congr_fun
    (g := fun k : ℕ ↦
      (-1 : ℝ) ^ k *
        (4 * u ^ (2 * M + 2) /
          ((2 * Real.pi * ((k + 1 : ℕ) : ℝ)) ^ (2 * (M + 1)) *
            (u ^ 2 + (2 * Real.pi * ((k + 1 : ℕ) : ℝ)) ^ 2)))) fun k ↦ by
    set a : ℝ := 2 * Real.pi * ((k + 1 : ℕ) : ℝ)
    have ha : 0 < a := by positivity
    have hua : u ^ 2 + a ^ 2 ≠ 0 := by positivity
    rw [show u ^ (2 * M + 2) = u ^ (2 * M) * u ^ 2 by ring,
      show a ^ (2 * (M + 1)) = a ^ (2 * M) * a ^ 2 by ring]
    field_simp [hua, pow_ne_zero (2 * M) ha.ne', ha.ne']; ring
  have hpos := tsum_neg_one_pow_div_two_pi_pow_mul_sq_add_pos (M + 1)
    (C := 4 * u ^ (2 * M + 2)) hu (by positivity)
  rw [hdiff.tsum_eq] at hpos
  linarith

private lemma errApproxF_term_integral {ν r : ℕ} (hν : 1 ≤ ν) (hr : 1 ≤ r) :
    (1 / Real.pi) *
        (altBinetCoeff r *
          ∫ u in Ioi (0 : ℝ), u ^ (2 * r - 1) * Real.exp (-(ν : ℝ) * u)) =
      -(1 / Real.pi) *
        ((1 - (2 : ℝ) ^ (1 - 2 * (r : ℤ))) * (bernoulli (2 * r) : ℝ) /
          ((r : ℝ) * (ν : ℝ) ^ (2 * r))) := by
  have hν_pos : (0 : ℝ) < ν := Nat.cast_pos.mpr (by omega)
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac0 : ((2 * r - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  dsimp only [altBinetCoeff]
  rw [integral_pow_mul_exp_neg_mul_Ioi (2 * r - 1) hν_pos, show 2 * r - 1 + 1 = 2 * r by omega,
    factorial_two_mul_eq hr]
  field_simp [Real.pi_ne_zero, hr0, hfac0, pow_ne_zero (2 * r) hν_pos.ne']

/-- **Strict enveloping asymptotic expansion of `errApproxF ν`** (Section VI):
for every `ν ≥ 1` and `N ≥ 2`, the remainder after `r = 2, …, N - 1` has the exact sign of the
`r = N` term and strictly smaller magnitude (`0 < lam < 1`). -/
theorem exists_errApproxF_enveloping {ν N : ℕ} (hν : 1 ≤ ν) (hN : 2 ≤ N) :
    ∃ lam ∈ Set.Ioo (0 : ℝ) 1,
      errApproxF ν =
        -(1 / Real.pi) * ∑ r ∈ Finset.Ico 2 N,
          (1 - (2 : ℝ) ^ (1 - 2 * (r : ℤ))) * (bernoulli (2 * r) : ℝ) /
            ((r : ℝ) * (ν : ℝ) ^ (2 * r)) -
        lam / Real.pi *
          ((1 - (2 : ℝ) ^ (1 - 2 * (N : ℤ))) * (bernoulli (2 * N) : ℝ) /
            ((N : ℝ) * (ν : ℝ) ^ (2 * N))) := by
  have hν_pos : (0 : ℝ) < ν := Nat.cast_pos.mpr (by omega)
  let M : ℕ := N - 1
  have hM1 : M + 1 = N := by omega
  have hterm_int (j : ℕ) :
      IntegrableOn
        (fun u : ℝ ↦ altBinetCoeff (j + 1) * (u ^ (2 * j + 1) * Real.exp (-(ν : ℝ) * u)))
        (Ioi 0) :=
    (integrableOn_pow_mul_exp_neg_mul_Ioi (2 * j + 1) hν_pos).const_mul _
  have hsum_int : IntegrableOn
      (fun u : ℝ ↦ ∑ j ∈ Finset.range M,
        altBinetCoeff (j + 1) * (u ^ (2 * j + 1) * Real.exp (-(ν : ℝ) * u))) (Ioi 0) :=
    integrable_finsetSum _ fun j _ ↦ hterm_int j
  have hrem_pt (u : ℝ) :
      u * altBinetRem M u * Real.exp (-(ν : ℝ) * u) =
        u * (Real.binetKernel (u / 2) - 2 * Real.binetKernel u) * Real.exp (-(ν : ℝ) * u) -
          ∑ j ∈ Finset.range M,
            altBinetCoeff (j + 1) * (u ^ (2 * j + 1) * Real.exp (-(ν : ℝ) * u)) := by
    dsimp only [altBinetRem]
    have hmul_sum :
        u * (∑ j ∈ Finset.range M, altBinetCoeff (j + 1) * u ^ (2 * j)) * Real.exp (-(ν : ℝ) * u) =
          ∑ j ∈ Finset.range M,
            altBinetCoeff (j + 1) * (u ^ (2 * j + 1) * Real.exp (-(ν : ℝ) * u)) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ]; ring
    rw [mul_sub u (_ - _), sub_mul, hmul_sum]
  have hrem_int : IntegrableOn
      (fun u : ℝ ↦ u * altBinetRem M u * Real.exp (-(ν : ℝ) * u)) (Ioi 0) :=
    ((integrableOn_altBinetKernel_mul_exp hν).sub hsum_int).congr_fun
      (fun u _ ↦ by rw [Pi.sub_apply, hrem_pt u]) measurableSet_Ioi
  have hsplit_int :
      ∫ u in Ioi (0 : ℝ),
          u * (Real.binetKernel (u / 2) - 2 * Real.binetKernel u) * Real.exp (-(ν : ℝ) * u) =
        (∑ j ∈ Finset.range M,
          altBinetCoeff (j + 1) * ∫ u in Ioi (0 : ℝ), u ^ (2 * j + 1) * Real.exp (-(ν : ℝ) * u)) +
          ∫ u in Ioi (0 : ℝ), u * altBinetRem M u * Real.exp (-(ν : ℝ) * u) := by
    have hcongr :
        ∫ u in Ioi (0 : ℝ),
            u * (Real.binetKernel (u / 2) - 2 * Real.binetKernel u) * Real.exp (-(ν : ℝ) * u) =
          ∫ u in Ioi (0 : ℝ),
            ((∑ j ∈ Finset.range M,
              altBinetCoeff (j + 1) * (u ^ (2 * j + 1) * Real.exp (-(ν : ℝ) * u))) +
              u * altBinetRem M u * Real.exp (-(ν : ℝ) * u)) :=
      setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by linarith [hrem_pt u]
    rw [hcongr, integral_add hsum_int hrem_int, integral_finsetSum _ fun j _ ↦ hterm_int j]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  have hsum_eval :
      (1 / Real.pi) *
          (∑ j ∈ Finset.range M,
            altBinetCoeff (j + 1) *
              ∫ u in Ioi (0 : ℝ), u ^ (2 * j + 1) * Real.exp (-(ν : ℝ) * u)) =
        -1 / (12 * Real.pi * (ν : ℝ) ^ 2) -
          (1 / Real.pi) * ∑ r ∈ Finset.Ico 2 N,
            (1 - (2 : ℝ) ^ (1 - 2 * (r : ℤ))) * (bernoulli (2 * r) : ℝ) /
              ((r : ℝ) * (ν : ℝ) ^ (2 * r)) := by
    have hbij :
        (1 / Real.pi) *
            (∑ j ∈ Finset.range M,
              altBinetCoeff (j + 1) *
                ∫ u in Ioi (0 : ℝ), u ^ (2 * j + 1) * Real.exp (-(ν : ℝ) * u)) =
          -(1 / Real.pi) * ∑ r ∈ Finset.Ico 1 N,
            (1 - (2 : ℝ) ^ (1 - 2 * (r : ℤ))) * (bernoulli (2 * r) : ℝ) /
              ((r : ℝ) * (ν : ℝ) ^ (2 * r)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_bij (fun j _ ↦ j + 1)
        (fun j hj ↦ Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun r hr ↦ ⟨r - 1, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hr; omega),
          by have := Finset.mem_Ico.mp hr; omega⟩)
        (fun j _ ↦ by
          simpa only [show 2 * (j + 1) - 1 = 2 * j + 1 by omega] using
            errApproxF_term_integral hν (by omega : 1 ≤ j + 1))
    rw [hbij, Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < N), mul_add]
    have hr1 : -(1 / Real.pi) *
        ((1 - (2 : ℝ) ^ (1 - 2 * ((1 : ℕ) : ℤ))) * (bernoulli (2 * 1) : ℝ) /
          (((1 : ℕ) : ℝ) * (ν : ℝ) ^ (2 * 1))) = -1 / (12 * Real.pi * (ν : ℝ) ^ 2) := by
      rw [show (1 : ℤ) - 2 * ((1 : ℕ) : ℤ) = -1 by omega, zpow_neg_one,
        show 2 * 1 = 2 by omega, bernoulli_two, Nat.cast_one]
      push_cast; field_simp [Real.pi_ne_zero, hν_pos.ne']; ring
    rw [hr1]; ring
  let Rem : ℝ := (1 / Real.pi) *
    ∫ u in Ioi (0 : ℝ), u * altBinetRem M u * Real.exp (-(ν : ℝ) * u)
  let Next : ℝ := -(1 / Real.pi) *
    ((1 - (2 : ℝ) ^ (1 - 2 * (N : ℤ))) * (bernoulli (2 * N) : ℝ) /
      ((N : ℝ) * (ν : ℝ) ^ (2 * N)))
  have hRem_pos : 0 < (-1 : ℝ) ^ N * Rem := by
    have heq : (-1 : ℝ) ^ N * Rem = (1 / Real.pi) *
        ∫ u in Ioi (0 : ℝ),
          (-1 : ℝ) ^ (M + 1) * (u * altBinetRem M u * Real.exp (-(ν : ℝ) * u)) := by
      dsimp only [Rem]; rw [← hM1, integral_const_mul]; ring
    rw [heq]
    refine mul_pos (by positivity) (setIntegral_Ioi_pos (hrem_int.const_mul _) fun u hu ↦ ?_)
    have hker := neg_one_pow_mul_altBinetRem_pos M hu
    rw [show (-1 : ℝ) ^ (M + 1) * (u * altBinetRem M u * Real.exp (-(ν : ℝ) * u)) =
      u * ((-1 : ℝ) ^ (M + 1) * altBinetRem M u) * Real.exp (-(ν : ℝ) * u) by ring]
    exact mul_pos (mul_pos hu hker) (Real.exp_pos _)
  have hRem_lt : (-1 : ℝ) ^ N * Rem < (-1 : ℝ) ^ N * Next := by
    have htop_int : IntegrableOn
        (fun u : ℝ ↦ (-1 : ℝ) ^ (M + 1) * altBinetCoeff (M + 1) *
          (u ^ (2 * M + 1) * Real.exp (-(ν : ℝ) * u))) (Ioi 0) :=
      (integrableOn_pow_mul_exp_neg_mul_Ioi (2 * M + 1) hν_pos).const_mul _
    have hdiff_eq : (-1 : ℝ) ^ N * Next - (-1 : ℝ) ^ N * Rem =
        (1 / Real.pi) *
          ∫ u in Ioi (0 : ℝ),
            ((-1 : ℝ) ^ (M + 1) * altBinetCoeff (M + 1) *
                (u ^ (2 * M + 1) * Real.exp (-(ν : ℝ) * u)) -
              (-1 : ℝ) ^ (M + 1) * (u * altBinetRem M u * Real.exp (-(ν : ℝ) * u))) := by
      rw [integral_sub htop_int (hrem_int.const_mul _), integral_const_mul, integral_const_mul]
      have hterm := errApproxF_term_integral hν (by omega : 1 ≤ N)
      dsimp only [Next, Rem]
      rw [← hterm, ← hM1, show 2 * (M + 1) - 1 = 2 * M + 1 by omega]; ring
    rw [← sub_pos, hdiff_eq]
    refine mul_pos (by positivity)
      (setIntegral_Ioi_pos (htop_int.sub (hrem_int.const_mul _)) fun u hu ↦ ?_)
    have hlt := neg_one_pow_mul_altBinetRem_lt M hu
    rw [show u ^ (2 * M + 1) = u * u ^ (2 * M) by rw [pow_succ'],
      show (-1 : ℝ) ^ (M + 1) * altBinetCoeff (M + 1) *
          (u * u ^ (2 * M) * Real.exp (-(ν : ℝ) * u)) -
        (-1 : ℝ) ^ (M + 1) * (u * altBinetRem M u * Real.exp (-(ν : ℝ) * u)) =
      u * ((-1 : ℝ) ^ (M + 1) * (altBinetCoeff (M + 1) * u ^ (2 * M)) -
        (-1 : ℝ) ^ (M + 1) * altBinetRem M u) * Real.exp (-(ν : ℝ) * u) by ring]
    exact mul_pos (mul_pos hu (sub_pos.mpr hlt)) (Real.exp_pos _)
  obtain ⟨lam, hlam, hlamN⟩ := exists_enveloping_factor hRem_pos hRem_lt
  refine ⟨lam, hlam, ?_⟩
  rw [errApproxF_eq_errApproxG_add, errApproxG_eq_integral hν, hsplit_int,
    mul_add (1 / Real.pi), hsum_eval]
  have hlam_rew : -(lam / Real.pi *
      ((1 - (2 : ℝ) ^ (1 - 2 * (N : ℤ))) * (bernoulli (2 * N) : ℝ) /
        ((N : ℝ) * (ν : ℝ) ^ (2 * N)))) = Rem := by
    rw [hlamN]; dsimp only [Next]; ring
  dsimp only [Rem] at hlam_rew ⊢
  rw [← hlam_rew]; ring

private lemma errApproxF_r2_val {ν : ℕ} (hν : 1 ≤ ν) :
    -((1 - (2 : ℝ) ^ (1 - 2 * (2 : ℤ))) * (bernoulli (2 * 2) : ℝ) /
        ((2 : ℝ) * (ν : ℝ) ^ (2 * 2))) / Real.pi =
      7 / (480 * Real.pi * (ν : ℝ) ^ 4) := by
  have hν0 : (ν : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show (1 : ℤ) - 2 * 2 = -(3 : ℤ) by omega, zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl,
    zpow_natCast, show 2 * 2 = 4 from rfl, bernoulli_four_eq]
  push_cast; field_simp [Real.pi_ne_zero, hν0]; ring

private lemma errApproxF_r3_val {ν : ℕ} (hν : 1 ≤ ν) :
    ((1 - (2 : ℝ) ^ (1 - 2 * (3 : ℤ))) * (bernoulli (2 * 3) : ℝ) /
        ((3 : ℝ) * (ν : ℝ) ^ (2 * 3))) / Real.pi =
      31 / (4032 * Real.pi * (ν : ℝ) ^ 6) := by
  have hν0 : (ν : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show (1 : ℤ) - 2 * 3 = -(5 : ℤ) by omega, zpow_neg, show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl,
    zpow_natCast, show 2 * 3 = 6 from rfl, bernoulli_six_eq]
  push_cast; field_simp [Real.pi_ne_zero, hν0]; ring

private lemma exists_errApproxF_eq_mul_one_term {ν : ℕ} (hν : 1 ≤ ν) :
    ∃ lam ∈ Ioo (0 : ℝ) 1, errApproxF ν = lam * (7 / (480 * Real.pi * (ν : ℝ) ^ 4)) := by
  obtain ⟨lam, hlam, hexp⟩ := exists_errApproxF_enveloping hν (le_refl 2)
  refine ⟨lam, hlam, ?_⟩
  rw [hexp, Finset.Ico_self, Finset.sum_empty, mul_zero, zero_sub, ← errApproxF_r2_val hν]
  push_cast; ring

/-- Strict positivity `0 < errApproxF ν` for every `ν ≥ 1` (Section VI). -/
theorem errApproxF_pos {ν : ℕ} (hν : 1 ≤ ν) : 0 < errApproxF ν := by
  obtain ⟨lam, ⟨hlam0, _⟩, hexp⟩ := exists_errApproxF_eq_mul_one_term hν
  have hν_pos : (0 : ℝ) < ν := Nat.cast_pos.mpr (by omega)
  rw [hexp]; positivity

/-- Strict one-term upper bound `errApproxF ν < 7 / (480 * π * ν ^ 4)` for every `ν ≥ 1`
(Section VI). -/
theorem errApproxF_lt {ν : ℕ} (hν : 1 ≤ ν) :
    errApproxF ν < 7 / (480 * Real.pi * (ν : ℝ) ^ 4) := by
  obtain ⟨lam, ⟨_, hlam1⟩, hexp⟩ := exists_errApproxF_eq_mul_one_term hν
  have hν_pos : (0 : ℝ) < ν := Nat.cast_pos.mpr (by omega)
  rw [hexp]; exact mul_lt_of_lt_one_left (by positivity) hlam1

/-- Strict two-term lower bound
`7 / (480 * π * ν ^ 4) - 31 / (4032 * π * ν ^ 6) < errApproxF ν` for every `ν ≥ 1` (Section VI). -/
theorem errApproxF_gt_two_term {ν : ℕ} (hν : 1 ≤ ν) :
    7 / (480 * Real.pi * (ν : ℝ) ^ 4) - 31 / (4032 * Real.pi * (ν : ℝ) ^ 6) < errApproxF ν := by
  obtain ⟨lam, ⟨_, hlam1⟩, hexp⟩ := exists_errApproxF_enveloping hν (by omega : 2 ≤ 3)
  have hν_pos : (0 : ℝ) < ν := Nat.cast_pos.mpr (by omega)
  have hIco : Finset.Ico 2 3 = {2} := by decide
  rw [hexp, hIco, Finset.sum_singleton]
  have h1 : -(1 / Real.pi) *
      ((1 - (2 : ℝ) ^ (1 - 2 * ((2 : ℕ) : ℤ))) * (bernoulli (2 * 2) : ℝ) /
        (((2 : ℕ) : ℝ) * (ν : ℝ) ^ (2 * 2))) =
      7 / (480 * Real.pi * (ν : ℝ) ^ 4) := by
    rw [← errApproxF_r2_val hν]; push_cast; ring
  have h2 : lam / Real.pi *
      ((1 - (2 : ℝ) ^ (1 - 2 * ((3 : ℕ) : ℤ))) * (bernoulli (2 * 3) : ℝ) /
        (((3 : ℕ) : ℝ) * (ν : ℝ) ^ (2 * 3))) =
      lam * (31 / (4032 * Real.pi * (ν : ℝ) ^ 6)) := by
    rw [← errApproxF_r3_val hν]; push_cast; ring
  rw [h1, h2]
  have hpos : 0 < 31 / (4032 * Real.pi * (ν : ℝ) ^ 6) := by positivity
  nlinarith

end Papers.arxiv_2407_19223
