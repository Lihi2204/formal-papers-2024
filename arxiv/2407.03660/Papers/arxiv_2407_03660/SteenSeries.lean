module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diksha Rani Bansal, Bibekananda Maji, "A
   number field analogue of Ramanujan's identity for ζ(2m + 1)", arXiv:2407.03660,
   https://arxiv.org/abs/2407.03660, DOI: https://doi.org/10.1016/j.jmaa.2025.129538. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexBesselK
public import Papers.arxiv_2407_03660.GeneralizedDivisor
public import Papers.arxiv_2407_03660.SteenSectorial

import PaperLib.Analysis.MellinTransform.Convolution
import TauCeti.Analysis.MellinInversion
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical

/-!
# Closed-Form Steen Specializations, Dedekind–Steen Series, and Mellin–Barnes Representation

This module formalizes the closed-form Voronoï–Steen special cases, the generalized Dedekind–Steen
series $\mathfrak{F}_{K, \ell}(z)$, its holomorphy and decay on the upper half-plane, its rational
and quadratic specializations, and its Mellin–Barnes vertical integral representation in
`arXiv:2407.03660`:

1. **Steen special cases and $K_0$ monotonicity**: $V(z \mid 0) = e^{-z}$,
   $V(z \mid a, b) = 2 z^{(a + b)/2} K_{a - b}(2 z^{1/2})$, and positivity and strict
   anti-monotonicity of `Real.besselK 0` on $(0, \infty)$.
2. **Generalized Dedekind–Steen series $\mathfrak{F}_{K, \ell}(z)$**: summability, holomorphy on
   $\{\mathrm{Im}(z) > 0\}$, vanishing along $+i\infty$, specialization over $\mathbb{Q}$ to
   `grosswaldSeries`, and degree-$2$ expansions via `Complex.besselK 0`.
3. **Mellin–Barnes vertical integral**: Fubini interchange equating $\mathfrak{F}_{K, \ell}(i y)$
   with the vertical line integral of
   $\Gamma(s)^d \zeta_K(s) \zeta_K(s + \ell) ((2\pi)^d y / |D_K|)^{-s}$.

## Source correspondence

* `main.tex` (`arXiv:2407.03660`):
  * `\label{Voronoi-exp}`, `\label{Bessel fn formula}` (lines 264–268):
    `steenFunction_singleton_zero`, `steenZero_one`, `steenFunction_pair_eq_besselK`,
    `steenZero_two`, `besselK_zero_pos`, `strictAntiOn_besselK_zero`.
  * `\label{Infinite series F}` (lines 275–280): `dedekindSteenArg`, `dedekindSteenArg_def`,
    `re_dedekindSteenArg_pos`, `dedekindSteenArg_mul_I`, `dedekindSteenSeries`,
    `dedekindSteenSeries_def`, `summable_dedekindSteenSeriesTerm`,
    `analyticOnNhd_dedekindSteenSeries`, `tendsto_dedekindSteenSeries_mul_I_atTop`,
    `dedekindSteenSeries_rat`.
  * `\label{particular V}` and degree-`2` series (lines 413, 509, 567, 1122–1124):
    `steenZero_dedekindSteenArg_of_finrank_eq_two_of_discr_eq_four_mul`,
    `dedekindSteenSeries_of_finrank_eq_two`,
    `dedekindSteenSeries_of_finrank_eq_two_of_discr_eq_four_mul`.
  * `\label{1st_Integral}`–`\label{sum_to_integral}`, `\label{sum_to_integral_k=0}` (lines 845–852,
    1243–1246): `dedekindSteenSeries_mul_I_eq_vertical_integral`.

-/

public section

noncomputable section

namespace Papers.arxiv_2407_03660

open Complex Filter Set MeasureTheory
open scoped Topology

/-! ### Closed-form special cases: exponential and Macdonald modified Bessel formulas -/

/-- **Single-parameter exponential formula**: for `0 < c` and `0 < z.re`,
`steenFunction c (fun _ : Fin 1 ↦ 0) z = Complex.exp (-z)`. -/
theorem steenFunction_singleton_zero {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : 0 < z.re) :
    steenFunction c (fun _ : Fin 1 ↦ 0) z = Complex.exp (-z) := by
  refine eqOn_rightHalfPlane_of_eqOn_pos (g := fun w ↦ Complex.exp (-w))
    (analyticOnNhd_steenFunction_re_pos le_rfl (fun _ ↦ by simpa using hc))
    ((by fun_prop : Differentiable ℂ fun w : ℂ ↦ Complex.exp (-w)).differentiableOn.analyticOnNhd
      (isOpen_lt continuous_const continuous_re))
    (fun x hx ↦ ?_) hz
  rw [steenFunction_ofReal c _ hx,
    show (fun s : ℂ ↦ ∏ _ : Fin 1, Complex.Gamma (s + 0)) = Complex.Gamma by ext s; simp,
    Complex.mellinInv_Gamma hc hx, ← ofReal_neg, ofReal_exp]

/-- Specialization of `steenFunction_singleton_zero` to `steenZero 1`: for `0 < z.re`,
`steenZero 1 z = Complex.exp (-z)`. -/
theorem steenZero_one {z : ℂ} (hz : 0 < z.re) : steenZero 1 z = Complex.exp (-z) := by
  rw [steenZero_def]; exact steenFunction_singleton_zero zero_lt_one hz

private lemma hasMellin_exp_neg_mul_rpow (p : ℝ) {s : ℂ} (hs : 0 < s.re + p) :
    HasMellin (fun t : ℝ ↦ ((Real.exp (-t) * t ^ p : ℝ) : ℂ)) s
      (Complex.Gamma (s + (p : ℂ))) := by
  have hs_re : 0 < (s + (p : ℂ)).re := by simpa using hs
  have hcongr : EqOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • ((Real.exp (-t) * t ^ p : ℝ) : ℂ))
      (fun t : ℝ ↦ (Real.exp (-t) : ℂ) * (t : ℂ) ^ (s + (p : ℂ) - 1)) (Ioi 0) :=
    fun t (ht : 0 < t) ↦ by
      dsimp only
      rw [smul_eq_mul, ofReal_mul, ofReal_cpow ht.le p,
        show (t : ℂ) ^ (s - 1) * ((Real.exp (-t) : ℂ) * (t : ℂ) ^ (p : ℂ)) =
          (Real.exp (-t) : ℂ) * ((t : ℂ) ^ (s - 1) * (t : ℂ) ^ (p : ℂ)) by ring,
        ← cpow_add _ _ (ofReal_ne_zero.mpr ht.ne'),
        show s - 1 + (p : ℂ) = s + (p : ℂ) - 1 by ring]
  exact ⟨(GammaIntegral_convergent hs_re).congr_fun hcongr.symm measurableSet_Ioi, by
    rw [mellin, setIntegral_congr_fun measurableSet_Ioi hcongr, Gamma_eq_integral hs_re,
      GammaIntegral]⟩

private lemma mellinMulConv_exp_rpow_eq_besselK (a b : ℝ) {u : ℝ} (hu : 0 < u) :
    MeasureTheory.mellinMulConv
        (fun t : ℝ ↦ ((Real.exp (-t) * t ^ b : ℝ) : ℂ))
        (fun t : ℝ ↦ ((Real.exp (-t) * t ^ a : ℝ) : ℂ)) u =
      ((2 * u ^ ((a + b) / 2) * Real.besselK (a - b) (2 * Real.sqrt u) : ℝ) : ℂ) := by
  set r : ℝ := Real.sqrt u
  have hr : 0 < r := Real.sqrt_pos.mpr hu
  let h : ℝ → ℝ := fun w ↦ (Real.exp (-(u / w)) * (u / w) ^ b) * (Real.exp (-w) * w ^ a)
  rw [MeasureTheory.mellinMulConv_eq_integral,
    show (∫ w : ℝ in Ioi 0, w⁻¹ • (((Real.exp (-(u / w)) * (u / w) ^ b : ℝ) : ℂ) *
        ((Real.exp (-w) * w ^ a : ℝ) : ℂ))) =
      Complex.ofReal (∫ w : ℝ in Ioi 0, w⁻¹ • h w) from
      (setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ by dsimp [h]; push_cast; ring).trans
        integral_ofReal]
  refine congrArg Complex.ofReal ?_
  rw [← MeasureTheory.integral_Ioi_inv_smul_comp_mul_left hr h,
    Real.besselK_eq_basset_integral (a - b) (mul_pos two_pos hr),
    show 2 * u ^ ((a + b) / 2) *
        (1 / 2 * ∫ t in Ioi (0 : ℝ), t ^ (a - b - 1) * Real.exp (-(2 * r / 2) * (t + t⁻¹))) =
      u ^ ((a + b) / 2) * ∫ t in Ioi (0 : ℝ), t ^ (a - b - 1) * Real.exp (-r * (t + t⁻¹)) by
      rw [mul_div_cancel_left₀ r two_ne_zero]; ring,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  dsimp [h]
  rw [show u / (r * t) = r * t⁻¹ by
    rw [← Real.mul_self_sqrt hu.le, mul_div_mul_left r t hr.ne', div_eq_mul_inv]]
  have hpow : t⁻¹ * ((r * t⁻¹) ^ b * (r * t) ^ a) = u ^ ((a + b) / 2) * t ^ (a - b - 1) := by
    rw [Real.rpow_def_of_pos (mul_pos hr (inv_pos.mpr ht)), Real.rpow_def_of_pos (mul_pos hr ht),
      Real.rpow_def_of_pos hu, Real.rpow_def_of_pos ht,
      Real.log_mul hr.ne' (inv_ne_zero ht.ne'), Real.log_inv, Real.log_mul hr.ne' ht.ne',
      Real.log_sqrt hu.le,
      show t⁻¹ = Real.exp (-Real.log t) by rw [Real.exp_neg, Real.exp_log ht],
      ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hexp : Real.exp (-(r * t⁻¹)) * Real.exp (-(r * t)) = Real.exp (-r * (t + t⁻¹)) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination Real.exp (-r * (t + t⁻¹)) * hpow +
    (t⁻¹ * ((r * t⁻¹) ^ b * (r * t) ^ a)) * hexp

private lemma re_two_mul_cpow_half_pos {z : ℂ} (hz : 0 < z.re) :
    0 < (2 * z ^ (1 / 2 : ℂ)).re := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have harg : |z.arg| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  rw [show (2 * z ^ (1 / 2 : ℂ)).re = 2 * (z ^ (1 / 2 : ℂ)).re by simp,
    cpow_def_of_ne_zero hz0, exp_re,
    show (Complex.log z * (1 / 2 : ℂ)).im = z.arg / 2 by simp [log_im, div_eq_mul_inv]]
  have hcos : 0 < Real.cos (z.arg / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp harg).1, Real.pi_pos],
      by linarith [(abs_lt.mp harg).2, Real.pi_pos]⟩
  positivity

/-- **Two-parameter Voronoï–Macdonald Bessel formula**: for `max (-a) (-b) < c` and `0 < z.re`,
`steenFunction c ![a, b] z` equals
`2 * z ^ ((a + b) / 2) * Complex.besselK (a - b) (2 * z ^ (1 / 2))`. -/
theorem steenFunction_pair_eq_besselK {c a b : ℝ} (hc : max (-a) (-b) < c)
    {z : ℂ} (hz : 0 < z.re) :
    steenFunction c ![((a : ℂ)), ((b : ℂ))] z =
      2 * z ^ (((a + b) / 2 : ℝ) : ℂ) * Complex.besselK (a - b) (2 * z ^ (1 / 2 : ℂ)) := by
  have hca : -a < c := (le_max_left (-a) (-b)).trans_lt hc
  have hcb : -b < c := (le_max_right (-a) (-b)).trans_lt hc
  have hc_fin : ∀ j : Fin 2, -(![((a : ℂ)), ((b : ℂ))] j).re < c := by
    intro j; fin_cases j <;> simpa using ‹_›
  have hdiff_rhs : DifferentiableOn ℂ
      (fun w : ℂ ↦ 2 * w ^ (((a + b) / 2 : ℝ) : ℂ) *
        Complex.besselK (a - b) (2 * w ^ (1 / 2 : ℂ)))
      {w : ℂ | 0 < w.re} := fun w (hw : 0 < w.re) ↦ by
    have hw_slit : w ∈ Complex.slitPlane := mem_slitPlane_iff.mpr (Or.inl hw)
    have hp1 :=
      (differentiableAt_id.cpow_const (c := (((a + b) / 2 : ℝ) : ℂ)) hw_slit).const_mul 2
    have hp2 := (differentiableAt_id.cpow_const (c := (1 / 2 : ℂ)) hw_slit).const_mul 2
    exact (hp1.mul ((differentiableAt_besselK (a - b)
      (re_two_mul_cpow_half_pos hw)).comp w hp2)).differentiableWithinAt
  refine eqOn_rightHalfPlane_of_eqOn_pos
    (analyticOnNhd_steenFunction_re_pos (by omega) hc_fin)
    (hdiff_rhs.analyticOnNhd (isOpen_lt continuous_const continuous_re)) (fun x hx ↦ ?_) hz
  let K_fn : ℝ → ℂ := fun u ↦
    ((2 * u ^ ((a + b) / 2) * Real.besselK (a - b) (2 * Real.sqrt u) : ℝ) : ℂ)
  let fb : ℝ → ℂ := fun t ↦ ((Real.exp (-t) * t ^ b : ℝ) : ℂ)
  let fa : ℝ → ℂ := fun t ↦ ((Real.exp (-t) * t ^ a : ℝ) : ℂ)
  have hK_mellin : ∀ {s : ℂ}, max (-a) (-b) < s.re →
      HasMellin K_fn s (Complex.Gamma (s + (a : ℂ)) * Complex.Gamma (s + (b : ℂ))) :=
    fun {s} hs ↦ by
      have hsa : 0 < s.re + a := by linarith [(le_max_left (-a) (-b)).trans_lt hs]
      have hsb : 0 < s.re + b := by linarith [(le_max_right (-a) (-b)).trans_lt hs]
      have hconv := MeasureTheory.hasMellin_mellinMulConv
        (hasMellin_exp_neg_mul_rpow b hsb).1 (hasMellin_exp_neg_mul_rpow a hsa).1
      rw [(hasMellin_exp_neg_mul_rpow b hsb).2, (hasMellin_exp_neg_mul_rpow a hsa).2,
        mul_comm (Complex.Gamma (s + (b : ℂ)))] at hconv
      have hsmul : EqOn (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) • MeasureTheory.mellinMulConv fb fa u)
          (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) • K_fn u) (Ioi 0) :=
        fun u hu ↦ congrArg ((u : ℂ) ^ (s - 1) • ·) (mellinMulConv_exp_rpow_eq_besselK a b hu)
      exact ⟨hconv.1.congr_fun hsmul measurableSet_Ioi,
        (setIntegral_congr_fun measurableSet_Ioi hsmul.symm).trans hconv.2⟩
  have hline : ∀ t : ℝ,
      mellin K_fn ((c : ℂ) + (t : ℂ) * Complex.I) =
        ∏ j : Fin 2, Complex.Gamma ((c : ℂ) + (t : ℂ) * Complex.I + ![((a : ℂ)), ((b : ℂ))] j) :=
    fun t ↦ by rw [(hK_mellin (by simpa using hc)).2, Fin.prod_univ_two]; simp
  have hint_mellin : VerticalIntegrable (mellin K_fn) c :=
    (verticalIntegrable_prod_Gamma (by omega) hc_fin).congr
      (Filter.Eventually.of_forall fun t ↦ (hline t).symm)
  have hcont_K : ContinuousAt K_fn x := by
    have hc1 := (Real.continuousAt_rpow_const x ((a + b) / 2) (Or.inl hx.ne')).const_mul 2
    have hc2 := ContinuousAt.comp (f := fun u : ℝ ↦ 2 * Real.sqrt u)
      (Real.hasDerivAt_besselK (a - b) (mul_pos two_pos (Real.sqrt_pos.mpr hx))).continuousAt
      (by fun_prop)
    exact continuous_ofReal.continuousAt.comp (hc1.mul hc2)
  rw [steenFunction_ofReal c _ hx,
    show mellinInv c (fun s ↦ ∏ j : Fin 2, Complex.Gamma (s + ![((a : ℂ)), ((b : ℂ))] j)) x =
      mellinInv c (mellin K_fn) x by
      rw [mellinInv, mellinInv]; congr 1
      exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by dsimp only; rw [hline t]),
    mellinInv_mellin_eq c K_fn hx (hK_mellin (by simpa using hc)).1 hint_mellin hcont_K]
  dsimp [K_fn]
  rw [ofReal_mul, ofReal_mul, ofReal_ofNat, ofReal_cpow hx.le ((a + b) / 2), ← besselK_ofReal,
    show ((2 * Real.sqrt x : ℝ) : ℂ) = 2 * (x : ℂ) ^ (1 / 2 : ℂ) by
      rw [Real.sqrt_eq_rpow, ofReal_mul, ofReal_ofNat, ofReal_cpow hx.le (1 / 2 : ℝ)]
      push_cast; rfl]

/-- Specialization of `steenFunction_pair_eq_besselK` to `steenZero 2`: for `0 < z.re`,
`steenZero 2 z = 2 * Complex.besselK 0 (2 * z ^ (1 / 2))`. -/
theorem steenZero_two {z : ℂ} (hz : 0 < z.re) :
    steenZero 2 z = 2 * Complex.besselK 0 (2 * z ^ (1 / 2 : ℂ)) := by
  have htuple : (fun _ : Fin 2 ↦ (0 : ℂ)) = ![((0 : ℝ) : ℂ), ((0 : ℝ) : ℂ)] := by
    ext j; fin_cases j <;> simp
  rw [steenZero_def, htuple,
    steenFunction_pair_eq_besselK (c := 1) (a := 0) (b := 0) (by simp) hz]
  simp

/-! ### Positivity and strict anti-monotonicity of `Real.besselK 0` on `(0, ∞)` -/

/-- Strict positivity of Macdonald's modified Bessel function of order `0` on `(0, ∞)`. -/
theorem besselK_zero_pos {x : ℝ} (hx : 0 < x) : 0 < Real.besselK 0 x :=
  Real.besselK_pos 0 hx

/-- Strict anti-monotonicity of `Real.besselK 0` on `(0, ∞)`. -/
theorem strictAntiOn_besselK_zero : StrictAntiOn (Real.besselK 0) (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun x hx ↦ (Real.hasDerivAt_besselK 0 hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [isOpen_Ioi.interior_eq] at hx
  rw [Real.deriv_besselK_eq_neg_add_div 0 hx]
  exact div_neg_of_neg_of_pos
    (neg_neg_of_pos (add_pos (Real.besselK_pos _ hx) (Real.besselK_pos _ hx))) two_pos

/-! ### Generalized Dedekind–Steen series on the upper half-plane -/

/-- Scaled complex argument `-(2 * π)^d * n * I * z / |discr K|` entering the Voronoï–Steen kernel
of the generalized Dedekind–Steen series attached to a number field `K`. -/
def dedekindSteenArg (K : Type*) [Field K] [NumberField K] (n : ℕ) (z : ℂ) : ℂ :=
  -(2 * (Real.pi : ℂ)) ^ Module.finrank ℚ K * (n : ℂ) * Complex.I * z /
    ((NumberField.discr K).natAbs : ℂ)

/-- Explicit formula for `dedekindSteenArg`. -/
theorem dedekindSteenArg_def (K : Type*) [Field K] [NumberField K] (n : ℕ) (z : ℂ) :
    dedekindSteenArg K n z = -(2 * (Real.pi : ℂ)) ^ Module.finrank ℚ K * (n : ℂ) * Complex.I * z /
      ((NumberField.discr K).natAbs : ℂ) := by rfl

private lemma natAbs_discr_pos (K : Type*) [Field K] [NumberField K] :
    0 < (NumberField.discr K).natAbs := Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)

private lemma dedekindSteenArg_eq_ofReal_mul_neg_I_mul (K : Type*) [Field K] [NumberField K]
    (n : ℕ) (z : ℂ) :
    dedekindSteenArg K n z = (((2 * Real.pi) ^ Module.finrank ℚ K * (n : ℝ) /
      ((NumberField.discr K).natAbs : ℝ) : ℝ) : ℂ) * (-Complex.I * z) := by
  rw [dedekindSteenArg_def]; push_cast; ring

/-- For `1 ≤ n` and `z` in the open upper half-plane (`0 < z.im`), `dedekindSteenArg K n z` has
strictly positive real part. -/
theorem re_dedekindSteenArg_pos (K : Type*) [Field K] [NumberField K] {n : ℕ} (hn : 1 ≤ n)
    {z : ℂ} (hz : 0 < z.im) : 0 < (dedekindSteenArg K n z).re := by
  have hD : 0 < ((NumberField.discr K).natAbs : ℝ) := Nat.cast_pos.mpr (natAbs_discr_pos K)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [dedekindSteenArg_eq_ofReal_mul_neg_I_mul, re_ofReal_mul,
    show (-Complex.I * z).re = z.im by simp]
  positivity

/-- Along the imaginary axis `z = I * y` (`y : ℝ`), `dedekindSteenArg K n (I * y)` is the real
quantity `(2 * π)^d * n * y / |discr K|` cast to `ℂ`. -/
theorem dedekindSteenArg_mul_I (K : Type*) [Field K] [NumberField K] (n : ℕ) (y : ℝ) :
    dedekindSteenArg K n (Complex.I * (y : ℂ)) =
      (((2 * Real.pi) ^ Module.finrank ℚ K * (n : ℝ) * y /
        ((NumberField.discr K).natAbs : ℝ) : ℝ) : ℂ) := by
  rw [dedekindSteenArg_eq_ofReal_mul_neg_I_mul,
    show -Complex.I * (Complex.I * (y : ℂ)) = (y : ℂ) by
      rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]]
  push_cast; ring

/-- The generalized Dedekind–Steen infinite series
$\mathfrak{F}_{K, \ell}(z) = \sum_{n = 1}^\infty \sigma_{K, -\ell}(n)\,
V(-(2\pi)^d n i z / |D_K| \mid \bar{0}_d)$, indexed over `n : ℕ` via the shift `n + 1`. -/
def dedekindSteenSeries (K : Type*) [Field K] [NumberField K] (ℓ : ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, generalizedDivisor K (-ℓ) (n + 1) *
    steenZero (Module.finrank ℚ K) (dedekindSteenArg K (n + 1) z)

/-- Explicit `tsum` expansion of `dedekindSteenSeries`. -/
theorem dedekindSteenSeries_def (K : Type*) [Field K] [NumberField K] (ℓ : ℂ) (z : ℂ) :
    dedekindSteenSeries K ℓ z = ∑' n : ℕ, generalizedDivisor K (-ℓ) (n + 1) *
      steenZero (Module.finrank ℚ K) (dedekindSteenArg K (n + 1) z) := by rfl

private lemma exists_dedekindSteenSeriesTerm_norm_bound (K : Type*) [Field K] [NumberField K]
    (ℓ : ℂ) {θ₁ : ℝ} (hθ₁ : 0 ≤ θ₁) (hθ₂ : θ₁ < Real.pi / 2) :
    ∃ B > (0 : ℝ), ∃ p > (0 : ℝ), ∀ w : ℂ, 0 < w.im → |(-Complex.I * w).arg| ≤ θ₁ →
      ∀ n : ℕ,
        ‖generalizedDivisor K (-ℓ) (n + 1) *
            steenZero (Module.finrank ℚ K) (dedekindSteenArg K (n + 1) w)‖ ≤
          B * ‖w‖ ^ (-p) * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hd_cast : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.one_le_cast.mpr hd
  obtain ⟨C₁, hC₁, M, hM⟩ := exists_norm_generalizedDivisor_le_pow K (-ℓ)
  set p : ℝ := (M : ℝ) + 2
  have hp : 0 < p := by positivity
  obtain ⟨C₂, hC₂, hC₂_bd⟩ :=
    exists_norm_steenZero_le_rpow_neg hd p hp hθ₁ (by nlinarith [Real.pi_pos])
  have hD : 0 < ((NumberField.discr K).natAbs : ℝ) := Nat.cast_pos.mpr (natAbs_discr_pos K)
  set κ : ℝ := (2 * Real.pi) ^ Module.finrank ℚ K / ((NumberField.discr K).natAbs : ℝ)
  have hκ : 0 < κ := by positivity
  refine ⟨C₁ * C₂ * κ ^ (-p), by positivity, p, hp, fun w hw hw_arg n ↦ ?_⟩
  have hnw : 0 < ‖w‖ := norm_pos_iff.mpr fun h ↦ by simp [h] at hw
  have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have harg_eq : (dedekindSteenArg K (n + 1) w).arg = (-Complex.I * w).arg := by
    rw [dedekindSteenArg_eq_ofReal_mul_neg_I_mul,
      show (2 * Real.pi) ^ Module.finrank ℚ K * ((n + 1 : ℕ) : ℝ) /
        ((NumberField.discr K).natAbs : ℝ) = κ * ((n + 1 : ℕ) : ℝ) by dsimp [κ]; ring]
    exact Complex.arg_real_mul (-Complex.I * w) (mul_pos hκ hn1)
  have hnorm_arg : ‖dedekindSteenArg K (n + 1) w‖ = (κ * ‖w‖) * ((n + 1 : ℕ) : ℝ) := by
    rw [dedekindSteenArg_eq_ofReal_mul_neg_I_mul, norm_mul, norm_real,
      Real.norm_of_nonneg (by positivity), norm_mul, norm_neg, norm_I, one_mul]
    dsimp [κ]; ring
  have hsteen := hC₂_bd (dedekindSteenArg K (n + 1) w)
    (mem_slitPlane_iff.mpr (Or.inl (re_dedekindSteenArg_pos K (Nat.le_add_left 1 n) hw)))
    (harg_eq ▸ hw_arg)
  have hpow_split : ((n + 1 : ℕ) : ℝ) ^ M * ((n + 1 : ℕ) : ℝ) ^ (-p) =
      (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast ((n + 1 : ℕ) : ℝ) M, ← Real.rpow_add hn1,
      show (M : ℝ) + -p = -(2 : ℝ) by dsimp [p]; ring, Real.rpow_neg hn1.le, Real.rpow_two]
  rw [norm_mul]
  refine (mul_le_mul (hM (n + 1) (Nat.le_add_left 1 n)) hsteen (norm_nonneg _)
    (by positivity)).trans_eq ?_
  rw [hnorm_arg, Real.mul_rpow (mul_pos hκ hnw).le hn1.le, Real.mul_rpow hκ.le hnw.le]
  linear_combination C₁ * C₂ * κ ^ (-p) * ‖w‖ ^ (-p) * hpow_split

private lemma summable_inv_nat_add_one_sq :
    Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
  simpa only [one_div] using (summable_nat_add_iff (f := fun m : ℕ ↦ 1 / (m : ℝ) ^ 2) 1).mpr
    (Real.summable_one_div_nat_pow.mpr one_lt_two)

/-- For every number field `K`, parameter `ℓ : ℂ`, and `z` in the open upper half-plane
(`0 < z.im`), the defining summand of `dedekindSteenSeries K ℓ z` is summable. -/
theorem summable_dedekindSteenSeriesTerm (K : Type*) [Field K] [NumberField K] (ℓ : ℂ)
    {z : ℂ} (hz : 0 < z.im) :
    Summable (fun n : ℕ ↦ generalizedDivisor K (-ℓ) (n + 1) *
      steenZero (Module.finrank ℚ K) (dedekindSteenArg K (n + 1) z)) := by
  have hre_pos : 0 < (-Complex.I * z).re := by simpa using hz
  obtain ⟨B, _, p, _, hbd⟩ := exists_dedekindSteenSeriesTerm_norm_bound K ℓ (abs_nonneg _)
    (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos))
  exact Summable.of_norm_bounded (summable_inv_nat_add_one_sq.mul_left (B * ‖z‖ ^ (-p)))
    fun n ↦ hbd z hz le_rfl n

/-- For every number field `K` and `ℓ : ℂ`, `dedekindSteenSeries K ℓ` is complex-analytic
(`AnalyticOnNhd ℂ`) on the open upper half-plane `{z : ℂ | 0 < z.im}`. -/
theorem analyticOnNhd_dedekindSteenSeries (K : Type*) [Field K] [NumberField K] (ℓ : ℂ) :
    AnalyticOnNhd ℂ (dedekindSteenSeries K ℓ) {z : ℂ | 0 < z.im} := by
  refine DifferentiableOn.analyticOnNhd (fun z₀ (hz₀ : 0 < z₀.im) ↦ ?_)
    (isOpen_lt continuous_const Complex.continuous_im)
  set ε : ℝ := z₀.im / 2
  have hε : 0 < ε := half_pos hz₀
  have hre₀ : 0 < (-Complex.I * z₀).re := by simpa using hz₀
  have harg₀ : |(-Complex.I * z₀).arg| < Real.pi / 2 :=
    abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre₀)
  set θ₁ : ℝ := (|(-Complex.I * z₀).arg| + Real.pi / 2) / 2
  have hcont_arg : ContinuousAt (fun w : ℂ ↦ |(-Complex.I * w).arg|) z₀ :=
    continuous_abs.continuousAt.comp
      ((Complex.continuousAt_arg (mem_slitPlane_iff.mpr (Or.inl hre₀))).comp
        (by fun_prop : Continuous fun w : ℂ ↦ -Complex.I * w).continuousAt)
  have hnhds : {w : ℂ | ε < w.im ∧ |(-Complex.I * w).arg| ≤ θ₁} ∈ 𝓝 z₀ :=
    Filter.inter_mem ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds
      (half_lt_self hz₀)) (hcont_arg.eventually (ge_mem_nhds (by dsimp [θ₁]; linarith)))
  obtain ⟨U, hU_sub, hU, hz₀U⟩ := mem_nhds_iff.mp hnhds
  obtain ⟨B, hB, p, hp, hbd⟩ := exists_dedekindSteenSeriesTerm_norm_bound K ℓ (θ₁ := θ₁)
    (by positivity) (by dsimp [θ₁]; linarith)
  have hdU : DifferentiableOn ℂ (dedekindSteenSeries K ℓ) U := by
    rw [funext (dedekindSteenSeries_def K ℓ)]
    refine Complex.differentiableOn_tsum_of_summable_norm
      (summable_inv_nat_add_one_sq.mul_left (B * ε ^ (-p))) (fun n w hw ↦ ?_) hU (fun n w hw ↦ ?_)
    · have hw_im : 0 < w.im := hε.trans (hU_sub hw).1
      have hlin : DifferentiableAt ℂ (dedekindSteenArg K (n + 1)) w := by
        rw [funext (dedekindSteenArg_def K (n + 1))]
        exact (differentiableAt_id.const_mul _).div_const _
      have hst := (analyticOnNhd_steenZero_re_pos (Module.finrank_pos (R := ℚ) (M := K)) _
        (re_dedekindSteenArg_pos K (Nat.le_add_left 1 n) hw_im)).differentiableAt
      exact ((hst.comp w hlin).const_mul _).differentiableWithinAt
    · obtain ⟨hw_ε, hw_arg⟩ := hU_sub hw
      have hrpow_le : ‖w‖ ^ (-p) ≤ ε ^ (-p) :=
        Real.rpow_le_rpow_of_nonpos hε
          (hw_ε.le.trans ((le_abs_self w.im).trans (abs_im_le_norm w))) (neg_nonpos.mpr hp.le)
      exact (hbd w (hε.trans hw_ε) hw_arg n).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_le hB.le) (by positivity))
  exact (hdU.differentiableAt (hU.mem_nhds hz₀U)).differentiableWithinAt

/-- Along the positive imaginary axis `z = I * y`, `dedekindSteenSeries K ℓ (I * y) → 0` as
`y → +∞`. -/
theorem tendsto_dedekindSteenSeries_mul_I_atTop (K : Type*) [Field K] [NumberField K] (ℓ : ℂ) :
    Tendsto (fun y : ℝ ↦ dedekindSteenSeries K ℓ (Complex.I * (y : ℂ))) atTop (𝓝 0) := by
  obtain ⟨B, _, p, hp, hbd⟩ :=
    exists_dedekindSteenSeriesTerm_norm_bound K ℓ le_rfl (half_pos Real.pi_pos)
  set S : ℝ := ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using (tendsto_rpow_neg_atTop hp).const_mul (B * S))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  have hz_im : 0 < (Complex.I * (y : ℂ)).im := by simpa using hy
  have harg0 : |(-Complex.I * (Complex.I * (y : ℂ))).arg| ≤ 0 := by
    rw [show -Complex.I * (Complex.I * (y : ℂ)) = (y : ℂ) by
      rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul],
      arg_ofReal_of_nonneg hy.le, abs_zero]
  have hnorm_Iy : ‖Complex.I * (y : ℂ)‖ = y := by
    rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg hy.le]
  rw [dedekindSteenSeries_def]
  have hsum_term := (summable_dedekindSteenSeriesTerm K ℓ hz_im).norm
  refine (norm_tsum_le_tsum_norm hsum_term).trans
    ((hsum_term.tsum_le_tsum
      (fun n ↦ (hbd (Complex.I * (y : ℂ)) hz_im harg0 n).trans_eq (by rw [hnorm_Iy]))
      (summable_inv_nat_add_one_sq.mul_left (B * y ^ (-p)))).trans_eq ?_)
  rw [tsum_mul_left]; dsimp [S]; ring

/-- Over `ℚ`, `dedekindSteenSeries ℚ ℓ z` coincides with Grosswald's divisor series
`grosswaldSeries ℓ z` throughout the open upper half-plane `{z : ℂ | 0 < z.im}`. -/
theorem dedekindSteenSeries_rat (ℓ : ℂ) {z : ℂ} (hz : 0 < z.im) :
    dedekindSteenSeries ℚ ℓ z = grosswaldSeries ℓ z := by
  rw [dedekindSteenSeries_def, grosswaldSeries_def]
  refine tsum_congr fun n ↦ ?_
  rw [generalizedDivisor_rat, Module.finrank_self,
    steenZero_one (re_dedekindSteenArg_pos ℚ (Nat.le_add_left 1 n) hz)]
  congr 2
  rw [dedekindSteenArg_def, Module.finrank_self, NumberField.discr_rat]
  simp only [pow_one, Int.natAbs_one, Nat.cast_one, div_one]; ring

/-! ### Quadratic specializations via `Complex.besselK 0` -/

private lemma ofReal_sq_mul_neg_I_mul_cpow_half {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : 0 < w.im) :
    (((a ^ 2 : ℝ) : ℂ) * (-Complex.I * w)) ^ (1 / 2 : ℂ) =
      (a : ℂ) * w ^ (1 / 2 : ℂ) * Complex.exp (-Complex.I * Real.pi / 4) := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hsin_pos : 0 < Real.sin w.arg := by rw [Complex.sin_arg]; exact div_pos hw hnw
  have hw_arg_pos : 0 < w.arg :=
    lt_of_le_of_ne (arg_nonneg_iff.mpr hw.le) fun h0 ↦ by simp [← h0] at hsin_pos
  have hw_arg_lt : w.arg < Real.pi :=
    lt_of_le_of_ne (arg_le_pi w) fun hpi ↦ by simp [hpi] at hsin_pos
  set u : ℂ := ((a ^ 2 : ℝ) : ℂ) * (-Complex.I * w)
  set r : ℝ := a ^ 2 * ‖w‖
  have hr : 0 < r := by positivity
  set φ : ℝ := w.arg - Real.pi / 2
  have hu_polar : (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) = u := by
    rw [show (φ : ℂ) * Complex.I = (w.arg : ℂ) * Complex.I + (-(Real.pi / 2 : ℝ) : ℂ) * Complex.I
        by dsimp [φ]; push_cast; ring, Complex.exp_add,
      show Complex.exp ((-(Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -Complex.I by
        rw [Complex.exp_mul_I]; simp]
    have hnorm_w := norm_mul_exp_arg_mul_I w
    dsimp [r, u]; push_cast; linear_combination -((a : ℂ) ^ 2) * Complex.I * hnorm_w
  have hu0 : u ≠ 0 := hu_polar ▸ mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
  have hu_norm : ‖u‖ = r := by
    rw [← hu_polar, norm_mul, norm_real, Real.norm_of_nonneg hr.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hu_arg : u.arg = φ := by
    rw [← hu_polar, Complex.exp_mul_I]
    exact arg_mul_cos_add_sin_mul_I hr ⟨by dsimp [φ]; linarith, by dsimp [φ]; linarith⟩
  have hlog_u : Complex.log u = (2 * Real.log a + Real.log ‖w‖ : ℝ) + (φ : ℂ) * Complex.I := by
    apply Complex.ext <;>
      simp [log_re, log_im, hu_norm, hu_arg, r, Real.log_mul (pow_pos ha 2).ne' hnw.ne',
        Real.log_pow]
  have hlog_w : Complex.log w = (Real.log ‖w‖ : ℂ) + (w.arg : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [log_re, log_im]
  rw [cpow_def_of_ne_zero hu0, cpow_def_of_ne_zero hw0, hlog_u, hlog_w,
    show ((2 * Real.log a + Real.log ‖w‖ : ℝ) + (φ : ℂ) * Complex.I) * (1 / 2 : ℂ) =
      (Real.log a : ℂ) + ((Real.log ‖w‖ : ℂ) + (w.arg : ℂ) * Complex.I) * (1 / 2 : ℂ) +
        (-Complex.I * Real.pi / 4) by dsimp [φ]; push_cast; ring,
    Complex.exp_add, Complex.exp_add, ← ofReal_exp, Real.exp_log ha]

private lemma im_natCast_mul_div_pos {n d : ℕ} (hn : 1 ≤ n) (hd : 0 < d) {z : ℂ} (hz : 0 < z.im) :
    0 < ((n : ℂ) * z / (d : ℂ)).im := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [show (n : ℂ) * z / (d : ℂ) = (((n : ℝ) / (d : ℝ) : ℝ) : ℂ) * z by push_cast; ring,
    im_ofReal_mul]
  positivity

private lemma steenZero_two_ofReal_sq_mul {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : 0 < w.im) :
    steenZero 2 (((a ^ 2 : ℝ) : ℂ) * (-Complex.I * w)) =
      2 * Complex.besselK 0
        (2 * (a : ℂ) * w ^ (1 / 2 : ℂ) * Complex.exp (-Complex.I * Real.pi / 4)) := by
  have hre : 0 < (((a ^ 2 : ℝ) : ℂ) * (-Complex.I * w)).re := by
    rw [re_ofReal_mul, show (-Complex.I * w).re = w.im by simp]; positivity
  rw [steenZero_two hre, ofReal_sq_mul_neg_I_mul_cpow_half ha hw]
  ring_nf

/-- When `Module.finrank ℚ K = 2` and `(NumberField.discr K).natAbs = 4 * m`, `1 ≤ n`, and
`0 < z.im`, the Steen kernel simplifies to
`2 * Complex.besselK 0 (2 * π * (n * z / m) ^ (1 / 2) * exp (-I * π / 4))`. -/
theorem steenZero_dedekindSteenArg_of_finrank_eq_two_of_discr_eq_four_mul (K : Type*) [Field K]
    [NumberField K] (hd : Module.finrank ℚ K = 2) {m : ℕ}
    (hD : (NumberField.discr K).natAbs = 4 * m) {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : 0 < z.im) :
    steenZero (Module.finrank ℚ K) (dedekindSteenArg K n z) =
      2 * Complex.besselK 0
        (2 * Real.pi * ((n : ℂ) * z / (m : ℂ)) ^ (1 / 2 : ℂ) *
          Complex.exp (-Complex.I * Real.pi / 4)) := by
  have hm : 0 < m := by have := natAbs_discr_pos K; omega
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [hd, show dedekindSteenArg K n z =
      ((Real.pi ^ 2 : ℝ) : ℂ) * (-Complex.I * ((n : ℂ) * z / (m : ℂ))) by
    rw [dedekindSteenArg_def, hd, hD]; push_cast; field_simp [hm_ne]; ring,
    steenZero_two_ofReal_sq_mul Real.pi_pos (im_natCast_mul_div_pos hn hm hz)]

/-- Quadratic specialization of `dedekindSteenSeries`: when `Module.finrank ℚ K = 2` and
`0 < z.im`, `dedekindSteenSeries K ℓ z` expands as a modified Bessel `K_0` series. -/
theorem dedekindSteenSeries_of_finrank_eq_two (K : Type*) [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 2) (ℓ : ℂ) {z : ℂ} (hz : 0 < z.im) :
    dedekindSteenSeries K ℓ z = 2 * ∑' n : ℕ, generalizedDivisor K (-ℓ) (n + 1) *
      Complex.besselK 0 (4 * Real.pi *
        (((n + 1 : ℕ) : ℂ) * z / ((NumberField.discr K).natAbs : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (-Complex.I * Real.pi / 4)) := by
  rw [dedekindSteenSeries_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hker := steenZero_two_ofReal_sq_mul (mul_pos two_pos Real.pi_pos)
    (im_natCast_mul_div_pos (Nat.le_add_left 1 n) (natAbs_discr_pos K) hz)
  rw [hd, show dedekindSteenArg K (n + 1) z = (((2 * Real.pi) ^ 2 : ℝ) : ℂ) *
      (-Complex.I * (((n + 1 : ℕ) : ℂ) * z / ((NumberField.discr K).natAbs : ℂ))) by
    rw [dedekindSteenArg_def, hd]; push_cast; ring, hker]
  push_cast; ring_nf

/-- Quadratic specialization of `dedekindSteenSeries` when `(NumberField.discr K).natAbs = 4 * m`:
for `Module.finrank ℚ K = 2` and `0 < z.im`, the argument inside `Complex.besselK 0` reduces to
`2 * π * ((n + 1) * z / m) ^ (1 / 2) * exp (-I * π / 4)`. -/
theorem dedekindSteenSeries_of_finrank_eq_two_of_discr_eq_four_mul (K : Type*) [Field K]
    [NumberField K] (hd : Module.finrank ℚ K = 2) {m : ℕ}
    (hD : (NumberField.discr K).natAbs = 4 * m) (ℓ : ℂ) {z : ℂ} (hz : 0 < z.im) :
    dedekindSteenSeries K ℓ z = 2 * ∑' n : ℕ, generalizedDivisor K (-ℓ) (n + 1) *
      Complex.besselK 0 (2 * Real.pi * (((n + 1 : ℕ) : ℂ) * z / (m : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (-Complex.I * Real.pi / 4)) := by
  rw [dedekindSteenSeries_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [steenZero_dedekindSteenArg_of_finrank_eq_two_of_discr_eq_four_mul K hd hD
    (Nat.le_add_left 1 n) hz]; ring

/-! ### Mellin–Barnes vertical integral representation on the positive imaginary axis -/

/-- **Mellin–Barnes vertical integral representation of `dedekindSteenSeries`**: for every number
field `K`, parameter `ℓ : ℂ`, vertical abscissa `c > max 1 (1 - ℓ.re)`, and `y > 0`,
`dedekindSteenSeries K ℓ (I * y)` equals `(2 * π)⁻¹` times the vertical line integral of
`Γ(c + i t)^d * ζ_K(c + i t) * ζ_K(c + i t + ℓ) * ((2 * π)^d * y / |discr K|)^(-(c + i t))`. -/
theorem dedekindSteenSeries_mul_I_eq_vertical_integral (K : Type*) [Field K] [NumberField K]
    (ℓ : ℂ) {c y : ℝ} (hc : max 1 (1 - ℓ.re) < c) (hy : 0 < y) :
    dedekindSteenSeries K ℓ (Complex.I * (y : ℂ)) =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ t : ℝ, Complex.Gamma ((c : ℂ) + (t : ℂ) * Complex.I) ^ Module.finrank ℚ K *
          NumberField.dedekindZeta K ((c : ℂ) + (t : ℂ) * Complex.I) *
          NumberField.dedekindZeta K ((c : ℂ) + (t : ℂ) * Complex.I + ℓ) *
          (((2 * Real.pi) ^ Module.finrank ℚ K * y /
            ((NumberField.discr K).natAbs : ℝ) : ℝ) : ℂ) ^
            (-((c : ℂ) + (t : ℂ) * Complex.I)) := by
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  obtain ⟨hc1, hc2⟩ := max_lt_iff.mp hc
  have hc0 : 0 < c := zero_lt_one.trans hc1
  have hD : 0 < ((NumberField.discr K).natAbs : ℝ) := Nat.cast_pos.mpr (natAbs_discr_pos K)
  set x : ℝ := (2 * Real.pi) ^ Module.finrank ℚ K * y / ((NumberField.discr K).natAbs : ℝ)
  have hx : 0 < x := by positivity
  have hΓd : VerticalIntegrable (fun s : ℂ ↦ Complex.Gamma s ^ Module.finrank ℚ K) c :=
    (verticalIntegrable_prod_Gamma hd (a := fun _ : Fin (Module.finrank ℚ K) ↦ 0)
      (fun _ ↦ by simpa using hc0)).congr (Filter.Eventually.of_forall fun t ↦ by simp)
  let g : ℕ → ℝ → ℂ := fun n t ↦
    generalizedDivisor K (-ℓ) (n + 1) *
      ((((n + 1 : ℕ) : ℝ) * x : ℝ) : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) *
      Complex.Gamma ((c : ℂ) + (t : ℂ) * Complex.I) ^ Module.finrank ℚ K
  have hg_int : ∀ n : ℕ, Integrable (g n) := fun n ↦ by
    have hnx : 0 < ((n + 1 : ℕ) : ℝ) * x := mul_pos (by positivity) hx
    exact ((hΓd.integrable_cpow_smul hnx).const_mul (generalizedDivisor K (-ℓ) (n + 1))).congr
      (Filter.Eventually.of_forall fun t ↦ by dsimp [g]; ring)
  have hsum_dir : Summable (fun n : ℕ ↦
      ‖generalizedDivisor K (-ℓ) (n + 1)‖ / ((n + 1 : ℕ) : ℝ) ^ c) := by
    have hL : LSeriesSummable (generalizedDivisor K (-ℓ)) (c : ℂ) :=
      lSeriesSummable_generalizedDivisor K (by simpa using hc1)
        (by rw [ofReal_re, neg_re]; linarith)
    refine ((summable_nat_add_iff 1).mpr hL.norm).congr fun n ↦ ?_
    rw [LSeries.norm_term_eq, ite_eq_right (Nat.succ_ne_zero n), ofReal_re]
  have hnorm_int : ∀ n : ℕ, ∫ t : ℝ, ‖g n t‖ =
      (‖generalizedDivisor K (-ℓ) (n + 1)‖ / ((n + 1 : ℕ) : ℝ) ^ c) *
        (x ^ (-c) * ∫ t : ℝ,
          ‖Complex.Gamma ((c : ℂ) + (t : ℂ) * Complex.I) ^ Module.finrank ℚ K‖) := fun n ↦ by
    have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp [g]
    rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos (mul_pos hn1 hx),
      show (-((c : ℂ) + (t : ℂ) * Complex.I)).re = -c by simp,
      Real.mul_rpow hn1.le hx.le, Real.rpow_neg hn1.le, div_eq_mul_inv]
    ring
  have hfubini := (hasSum_integral_of_summable_integral_norm hg_int
    (by simp_rw [hnorm_int]; exact hsum_dir.mul_right _)).tsum_eq
  have hterm_eq : ∀ n : ℕ,
      generalizedDivisor K (-ℓ) (n + 1) *
          steenZero (Module.finrank ℚ K) (dedekindSteenArg K (n + 1) (Complex.I * (y : ℂ))) =
        (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, g n t := fun n ↦ by
    have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have harg_x : dedekindSteenArg K (n + 1) (Complex.I * (y : ℂ)) =
        ((((n + 1 : ℕ) : ℝ) * x : ℝ) : ℂ) := by
      rw [dedekindSteenArg_mul_I]; dsimp [x]; congr 1; ring
    rw [harg_x, steenZero_ofReal hd hc0 (mul_pos hn1 hx), mellinInv, one_div, real_smul,
      show (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = (2 * Real.pi : ℂ)⁻¹ by push_cast; rfl,
      ← mul_assoc, mul_comm (generalizedDivisor K (-ℓ) (n + 1)), mul_assoc, ← integral_const_mul]
    exact congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by dsimp [g]; ring))
  rw [dedekindSteenSeries_def]
  simp_rw [hterm_eq]
  rw [tsum_mul_left, hfubini]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  set s : ℂ := (c : ℂ) + (t : ℂ) * Complex.I
  have hs_re : s.re = c := by simp [s]
  have hs_gt : max 1 (1 + (-ℓ).re) < s.re := by rw [hs_re, neg_re, ← sub_eq_add_neg]; exact hc
  have hL_s : LSeriesSummable (generalizedDivisor K (-ℓ)) s :=
    lSeriesSummable_generalizedDivisor K (by rwa [hs_re]) (by rw [hs_re, neg_re]; linarith)
  have hg_factor : ∀ n : ℕ, g n t =
      (Complex.Gamma s ^ Module.finrank ℚ K * (x : ℂ) ^ (-s)) *
        LSeries.term (generalizedDivisor K (-ℓ)) s (n + 1) := fun n ↦ by
    have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    dsimp [g]
    rw [ofReal_mul, mul_cpow_ofReal_nonneg hn1.le hx.le, cpow_neg, ofReal_natCast,
      LSeries.term_of_ne_zero (Nat.succ_ne_zero n), div_eq_mul_inv]
    ring
  simp_rw [hg_factor]
  rw [tsum_mul_left]
  have h0 := hL_s.tsum_eq_zero_add
  rw [LSeries.term_zero, zero_add] at h0
  rw [← h0, ← LSeries, lSeries_generalizedDivisor K hs_gt, sub_neg_eq_add]
  ring

end Papers.arxiv_2407_03660

end
