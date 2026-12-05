module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ha Pham, Florian Faucher, Damien Fournier,
   Hélène Barucq, Laurent Gizon, "Assembling algorithm for Green's tensors and absorbing
   boundary conditions for Galbrun's equation in radial symmetry", arXiv:2401.17080 (v1),
   https://arxiv.org/abs/2401.17080. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Papers.arxiv_2401_17080.Background
public import Papers.arxiv_2401_17080.SpectralParams
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Absorbing Boundary Conditions in Radial Symmetry

Formalizes the absorbing boundary condition (ABC) analysis of Ha Pham, Florian Faucher, Damien
Fournier, Hélène Barucq, and Laurent Gizon, *Assembling algorithm for Green's tensors and
absorbing boundary conditions for Galbrun's equation in radial symmetry* (`arXiv:2401.17080v1`):
complex square-root branches, atmospheric constants and cut-off frequency, the total solar mass
integral and asymptotic gravitational potential $Q_\ell^{\mathrm{G}}$, exact square-root
factorizations, local HFG/HF and SAIG/SAI absorbing boundary conditions with quantitative error
bounds, and pointwise/$L^2$ relative error metrics. All results are proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2401_17080.argUpper`, `sqrtUpper`, `sqrtPrincipal`: Upper-half-plane and
  principal complex square roots, branch comparison, multiplicative factorizations, vanishing
  attenuation limits, and `sqrtPrincipal_one_add_sub_linear_le`.
- `Papers.arxiv_2401_17080.schrodinger_const_factorization`: Constant-potential factorization
  of $-\partial_r^2 + V$.
- `Papers.arxiv_2401_17080.SolarBackground.kAtmoSq`, `ksfAtmoSq`, `etaAtmo`, `cutoffFreqAtmo`,
  `potentialV_atmo`, `potentialVScalar`, `re_ksfAtmoSq_pos_iff`, `tendsto_cutoffFreqSq_atTop`:
  Atmospheric constants, Schrödinger potential for $r > r_{\mathrm{a}}$, and cut-off frequency.
- `Papers.arxiv_2401_17080.SolarBackground.totalSolarMass`, `totalSolarMass_eq_integral`,
  `neg_deriv_phi0Deriv_div_c_a_sq_eq`, `potQG`, `potQ0`, `etaAtmoG`, `muGSqSubQuarter`:
  Total solar mass integral, exact gravity decomposition, and equivalent forms of
  $Q_\ell^{\mathrm{G}}$.
- `Papers.arxiv_2401_17080.SolarBackground.zNonlocal`, `zApproxNonlocalG`, `zApproxNonlocal`,
  `zHF0`, `zHFG1`, `zHFG2`, `zSAIG0`, `zSAIG1`, `zSAIG2`, `zHF1`, `zHF2`, `zSAI0`, `zSAI1`:
  Nonlocal, approximate nonlocal, and local HFG/HF/SAIG/SAI ABC coefficients with error bounds.
- `Papers.arxiv_2401_17080.potentialRelErr`, `l2RelErr`, `l2RelErrAtmo`: Relative errors.

## Source correspondence

- `sections/3.forward.tex`: Equations `Vellatmo`, `eq:atmospheric-quantities-k-eta`, `scalarSODE`,
  `sqrt::def`, `awc::def`, `signatt::def`, `NLBC::def`, `CZsign`, Remark `inCZ::rmk`, Equations
  `QGell::def`, `muell::def`, `eq:atmospheric-quantities-etaG`, `zNLG::def`,
  `eq:error:point-wise`, `Q0::def`, `sqrtapp::Ass`, `sqrtTaylor`, `smallquant::assu`, and
  `eq:rbc:ZSAI-ZHF`.
- `sections/4.numerics_01.tex`: Equation `eq:error:norm`.

## Formalization Notes

Three minor typos in `sections/3.forward.tex` are repaired: the polar square-root formulas in
`sqrt::def` use $|z|^{1/2}$ rather than $|z|$; `signatt::def` is
$\mathrm{Im}\,\mathsf{k}_{\mathrm{a}}^2 = 2 R_{\mathrm{S}}^2 \omega \Gamma_{\mathrm{a}}(\omega) /
c_{\mathrm{a}}^2$; and $\mathrm{Im}\,\sqrt{z} > 0$ holds on $\mathbb{C} \setminus [0, \infty)$
rather than on $\mathbb{C} \setminus \{0\}$.
-/

@[expose] public section

namespace Papers.arxiv_2401_17080

open scoped Real

/-! ### Complex square-root branches and Schrödinger factorization -/

/-- Modified argument $\tilde{\Theta}(z) \in [0, 2\pi)$ obtained by shifting negative principal
arguments by $2\pi$. -/
noncomputable def argUpper (z : ℂ) : ℝ :=
  if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi

theorem argUpper_def (z : ℂ) :
    argUpper z = if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi := rfl

theorem argUpper_nonneg (z : ℂ) : 0 ≤ argUpper z := by
  rw [argUpper]; split_ifs with h
  · exact h
  · linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]

theorem argUpper_lt_two_pi (z : ℂ) : argUpper z < 2 * Real.pi := by
  rw [argUpper]; split_ifs with h
  · linarith [Complex.arg_le_pi z, Real.pi_pos]
  · linarith

theorem argUpper_eq_arg_of_im_nonneg {z : ℂ} (hz : 0 ≤ z.im) : argUpper z = Complex.arg z :=
  ite_eq_left_iff.mpr fun h ↦ absurd (Complex.arg_nonneg_iff.mpr hz) h

/-- Upper-half-plane square root $\sqrt{z} = |z|^{1/2} e^{\mathrm{i}\tilde{\Theta}(z)/2}$ with
branch cut on $[0, \infty)$ and $\mathrm{Im}\,\sqrt{z} \ge 0$. -/
noncomputable def sqrtUpper (z : ℂ) : ℂ :=
  ((Real.sqrt ‖z‖ : ℝ) : ℂ) * Complex.exp (Complex.I * ((argUpper z / 2 : ℝ) : ℂ))

theorem sqrtUpper_def (z : ℂ) :
    sqrtUpper z =
      ((Real.sqrt ‖z‖ : ℝ) : ℂ) * Complex.exp (Complex.I * ((argUpper z / 2 : ℝ) : ℂ)) := rfl

/-- Principal complex square root $z^{1/2}$ with branch cut on $(-\infty, 0]$. -/
noncomputable def sqrtPrincipal (z : ℂ) : ℂ := z ^ ((1 : ℂ) / 2)

theorem sqrtPrincipal_def (z : ℂ) : sqrtPrincipal z = z ^ ((1 : ℂ) / 2) := rfl

private theorem exp_I_mul_ofReal_re (θ : ℝ) :
    (Complex.exp (Complex.I * (θ : ℂ))).re = Real.cos θ := by
  rw [mul_comm, Complex.exp_mul_I]; simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

private theorem exp_I_mul_ofReal_im (θ : ℝ) :
    (Complex.exp (Complex.I * (θ : ℂ))).im = Real.sin θ := by
  rw [mul_comm, Complex.exp_mul_I]; simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem sqrtUpper_re (z : ℂ) : (sqrtUpper z).re = Real.sqrt ‖z‖ * Real.cos (argUpper z / 2) := by
  rw [sqrtUpper, Complex.re_ofReal_mul, exp_I_mul_ofReal_re]

theorem sqrtUpper_im (z : ℂ) : (sqrtUpper z).im = Real.sqrt ‖z‖ * Real.sin (argUpper z / 2) := by
  rw [sqrtUpper, Complex.im_ofReal_mul, exp_I_mul_ofReal_im]

theorem sqrtUpper_sq (z : ℂ) : sqrtUpper z ^ 2 = z := by
  rw [sqrtUpper, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg z), sq,
    ← Complex.exp_add]
  have h1 : Complex.I * ((argUpper z / 2 : ℝ) : ℂ) + Complex.I * ((argUpper z / 2 : ℝ) : ℂ) =
      (argUpper z : ℂ) * Complex.I := by push_cast; ring
  have hexp : Complex.exp ((argUpper z : ℂ) * Complex.I) =
      Complex.exp ((Complex.arg z : ℂ) * Complex.I) := by
    rw [argUpper]; split_ifs
    · rfl
    · push_cast; rw [add_mul, Complex.exp_add]
      simpa [mul_assoc] using congrArg (Complex.exp ((Complex.arg z : ℂ) * Complex.I) * ·)
        Complex.exp_two_pi_mul_I
  rw [h1, hexp, Complex.norm_mul_exp_arg_mul_I]

theorem sqrtPrincipal_eq_polar (z : ℂ) :
    sqrtPrincipal z =
      ((Real.sqrt ‖z‖ : ℝ) : ℂ) * Complex.exp (Complex.I * ((Complex.arg z / 2 : ℝ) : ℂ)) := by
  by_cases hz : z = 0
  · subst hz; simp [sqrtPrincipal]
  · rw [sqrtPrincipal, Complex.cpow_def_of_ne_zero hz, Complex.log]
    have h1 : ((Real.log ‖z‖ : ℂ) + (Complex.arg z : ℂ) * Complex.I) * ((1 : ℂ) / 2) =
        ((Real.log ‖z‖ / 2 : ℝ) : ℂ) + Complex.I * ((Complex.arg z / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [h1, Complex.exp_add, ← Complex.ofReal_exp]
    congr 2
    have hsq : Real.sqrt ‖z‖ = Real.exp (Real.log ‖z‖ / 2) := by
      calc Real.sqrt ‖z‖
          = Real.sqrt (Real.exp (Real.log ‖z‖)) := by rw [Real.exp_log (norm_pos_iff.mpr hz)]
        _ = Real.sqrt (Real.exp (Real.log ‖z‖ / 2) ^ 2) := by
            rw [sq, ← Real.exp_add, add_halves]
        _ = Real.exp (Real.log ‖z‖ / 2) := Real.sqrt_sq (le_of_lt (Real.exp_pos _))
    exact hsq.symm

theorem sqrtPrincipal_re (z : ℂ) :
    (sqrtPrincipal z).re = Real.sqrt ‖z‖ * Real.cos (Complex.arg z / 2) := by
  rw [sqrtPrincipal_eq_polar, Complex.re_ofReal_mul, exp_I_mul_ofReal_re]

theorem sqrtPrincipal_im (z : ℂ) :
    (sqrtPrincipal z).im = Real.sqrt ‖z‖ * Real.sin (Complex.arg z / 2) := by
  rw [sqrtPrincipal_eq_polar, Complex.im_ofReal_mul, exp_I_mul_ofReal_im]

theorem sqrtPrincipal_sq (z : ℂ) : sqrtPrincipal z ^ 2 = z := by
  by_cases hz : z = 0
  · subst hz; simp [sqrtPrincipal]
  · rw [sqrtPrincipal, sq, ← Complex.cpow_add _ _ hz]; norm_num

theorem im_sqrtUpper_nonneg (z : ℂ) : 0 ≤ (sqrtUpper z).im := by
  rw [sqrtUpper_im]
  exact mul_nonneg (Real.sqrt_nonneg _)
    (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [argUpper_nonneg z])
      (by linarith [argUpper_lt_two_pi z]))

/-- Strict positivity $\mathrm{Im}\,\sqrt{z} > 0$ on $\mathbb{C} \setminus [0, \infty)$. -/
theorem im_sqrtUpper_pos {z : ℂ} (hz : ¬(0 ≤ z.re ∧ z.im = 0)) : 0 < (sqrtUpper z).im := by
  rw [sqrtUpper_im]
  have hz0 : z ≠ 0 := fun h ↦ hz (by rw [h]; simp)
  have harg_pos : 0 < argUpper z := by
    rw [argUpper]; split_ifs with h
    · exact lt_of_le_of_ne h fun heq ↦ hz (Complex.arg_eq_zero_iff.mp heq.symm)
    · linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]
  exact mul_pos (Real.sqrt_pos.mpr (norm_pos_iff.mpr hz0))
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [argUpper_lt_two_pi z]))

theorem sqrtUpper_eq_sqrtPrincipal_of_im_nonneg {z : ℂ} (hz : 0 ≤ z.im) :
    sqrtUpper z = sqrtPrincipal z := by
  rw [sqrtUpper, sqrtPrincipal_eq_polar, argUpper_eq_arg_of_im_nonneg hz]

theorem sqrtUpper_eq_neg_sqrtPrincipal_of_im_neg {z : ℂ} (hz : z.im < 0) :
    sqrtUpper z = -sqrtPrincipal z := by
  have harg : ¬(0 ≤ Complex.arg z) := by rw [Complex.arg_nonneg_iff]; linarith
  rw [sqrtUpper, sqrtPrincipal_eq_polar, argUpper, ite_eq_right_iff.mpr fun h ↦ absurd h harg]
  have h1 : Complex.I * (((Complex.arg z + 2 * Real.pi) / 2 : ℝ) : ℂ) =
      Complex.I * ((Complex.arg z / 2 : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, Complex.exp_add, Complex.exp_pi_mul_I]; ring

theorem re_sqrtPrincipal_pos_of_re_pos {z : ℂ} (hz : 0 < z.re) : 0 < (sqrtPrincipal z).re := by
  rw [sqrtPrincipal_re]
  have hz0 : z ≠ 0 := fun h ↦ by rw [h] at hz; simp at hz
  have habs : |Complex.arg z| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  exact mul_pos (Real.sqrt_pos.mpr (norm_pos_iff.mpr hz0))
    (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [(abs_lt.mp habs).1, Real.pi_pos],
        by linarith [(abs_lt.mp habs).2, Real.pi_pos]⟩)

private theorem arg_mem_Ioo_of_im_pos {a : ℂ} (ha : 0 < a.im) :
    0 < Complex.arg a ∧ Complex.arg a < Real.pi := by
  have h0 : 0 ≤ Complex.arg a := Complex.arg_nonneg_iff.mpr (le_of_lt ha)
  have hne0 : Complex.arg a ≠ 0 := fun h ↦ by linarith [(Complex.arg_eq_zero_iff.mp h).2]
  have hnepi : Complex.arg a ≠ Real.pi := fun h ↦ by linarith [(Complex.arg_eq_pi_iff.mp h).2]
  exact ⟨lt_of_le_of_ne h0 hne0.symm, lt_of_le_of_ne (Complex.arg_le_pi a) hnepi⟩

theorem sqrtPrincipal_mul_of_im_pos {a b : ℂ} (ha : 0 < a.im) (hb : 0 < b.re)
    (hab : 0 ≤ (a * b).im) : sqrtPrincipal (a * b) = sqrtPrincipal a * sqrtPrincipal b := by
  have ha0 : a ≠ 0 := fun h ↦ by rw [h] at ha; simp at ha
  have hb0 : b ≠ 0 := fun h ↦ by rw [h] at hb; simp at hb
  obtain ⟨ha_lo, ha_hi⟩ := arg_mem_Ioo_of_im_pos ha
  have hb_abs : |Complex.arg b| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hb)
  have hlo : -Real.pi < Complex.arg a + Complex.arg b := by
    linarith [(abs_lt.mp hb_abs).1, Real.pi_pos]
  have hhi : Complex.arg a + Complex.arg b ≤ Real.pi := by
    by_contra hgt; push Not at hgt
    have hmul : a * b = ((‖a‖ * ‖b‖ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Complex.arg a + Complex.arg b : ℝ) : ℂ)) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I a, ← Complex.norm_mul_exp_arg_mul_I b]
      have he : Complex.exp ((Complex.arg a : ℂ) * Complex.I) *
          Complex.exp ((Complex.arg b : ℂ) * Complex.I) =
          Complex.exp (Complex.I * ((Complex.arg a + Complex.arg b : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [mul_mul_mul_comm, he]; push_cast; rfl
    have him : (a * b).im = ‖a‖ * ‖b‖ * Real.sin (Complex.arg a + Complex.arg b) := by
      rw [hmul, Complex.im_ofReal_mul, exp_I_mul_ofReal_im]
    have hsp := Real.sin_pos_of_pos_of_lt_pi
      (by linarith : 0 < Complex.arg a + Complex.arg b - Real.pi)
      (by linarith [(abs_lt.mp hb_abs).2, Real.pi_pos])
    have hsin_neg : Real.sin (Complex.arg a + Complex.arg b) < 0 := by
      linarith [Real.sin_sub_pi (Complex.arg a + Complex.arg b)]
    have hnorm : 0 < ‖a‖ * ‖b‖ := mul_pos (norm_pos_iff.mpr ha0) (norm_pos_iff.mpr hb0)
    linarith [mul_neg_of_pos_of_neg hnorm hsin_neg]
  rw [sqrtPrincipal, sqrtPrincipal, sqrtPrincipal,
    Complex.cpow_def_of_ne_zero (mul_ne_zero ha0 hb0), Complex.cpow_def_of_ne_zero ha0,
    Complex.cpow_def_of_ne_zero hb0, Complex.log_mul ha0 hb0 ⟨hlo, hhi⟩, add_mul, Complex.exp_add]

theorem sqrtPrincipal_add_ofReal_eq_mul {a : ℂ} (ha : 0 < a.im) (x : ℝ) :
    sqrtPrincipal (a + (x : ℂ)) = sqrtPrincipal a * sqrtPrincipal (1 + (x : ℂ) / a) := by
  set c : ℂ := a + (x : ℂ)
  have hc_im : 0 < c.im := by simp [c, ha]
  have ha0 : a ≠ 0 := fun h ↦ by rw [h] at ha; simp at ha
  have hc0 : c ≠ 0 := fun h ↦ by rw [h] at hc_im; simp at hc_im
  rw [show 1 + (x : ℂ) / a = c / a by simp only [c]; field_simp [ha0]]
  obtain ⟨ha_lo, ha_hi⟩ := arg_mem_Ioo_of_im_pos ha
  obtain ⟨hc_lo, hc_hi⟩ := arg_mem_Ioo_of_im_pos hc_im
  have hmem : Complex.arg c - Complex.arg a ∈ Set.Ioc (-Real.pi) Real.pi :=
    ⟨by linarith, by linarith⟩
  have hpolar : c / a = ((‖c‖ / ‖a‖ : ℝ) : ℂ) *
      (Complex.cos ((Complex.arg c - Complex.arg a : ℝ) : ℂ) +
        Complex.sin ((Complex.arg c - Complex.arg a : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_mul_I]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I c, ← Complex.norm_mul_exp_arg_mul_I a]
    have hna : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (norm_pos_iff.mpr ha0))
    push_cast; rw [sub_mul, Complex.exp_sub]; field_simp [hna, Complex.exp_ne_zero _]
  have harg_div : Complex.arg (c / a) = Complex.arg c - Complex.arg a := by
    rw [hpolar, Complex.arg_real_mul _ (div_pos (norm_pos_iff.mpr hc0) (norm_pos_iff.mpr ha0))]
    exact Complex.arg_cos_add_sin_mul_I hmem
  have hsum : Complex.arg a + Complex.arg (c / a) ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [harg_div, add_sub_cancel]; exact ⟨by linarith [Real.pi_pos], le_of_lt hc_hi⟩
  rw [sqrtPrincipal, sqrtPrincipal, sqrtPrincipal, Complex.cpow_def_of_ne_zero hc0,
    Complex.cpow_def_of_ne_zero ha0, Complex.cpow_def_of_ne_zero (div_ne_zero hc0 ha0),
    ← Complex.exp_add, ← add_mul]
  congr 2; rw [← Complex.log_mul ha0 (div_ne_zero hc0 ha0) hsum, mul_div_cancel₀ c ha0]

/-- Quantitative first-order Taylor error bound for $(1 + \varepsilon)^{1/2}$ on
$\|\varepsilon\| < 1$. -/
theorem sqrtPrincipal_one_add_sub_linear_le {ε : ℂ} (hε : ‖ε‖ < 1) :
    ‖sqrtPrincipal (1 + ε) - (1 + ε / 2)‖ ≤ ‖ε‖ ^ 2 / (4 * (1 - ‖ε‖ / 2)) := by
  set s : ℂ := sqrtPrincipal (1 + ε)
  have hre : -‖ε‖ ≤ ε.re := neg_le_of_abs_le (Complex.abs_re_le_norm ε)
  have hs_re : 0 < s.re := re_sqrtPrincipal_pos_of_re_pos (by simp; linarith)
  have hdenom_pos : 0 < 1 - ‖ε‖ / 2 := by linarith
  have hsum_re : 1 - ‖ε‖ / 2 ≤ (s + (1 + ε / 2)).re := by simp; linarith
  have hsum_norm : 1 - ‖ε‖ / 2 ≤ ‖s + (1 + ε / 2)‖ :=
    le_trans hsum_re (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
  have hprod : (s - (1 + ε / 2)) * (s + (1 + ε / 2)) = -(ε ^ 2) / 4 := by
    linear_combination sqrtPrincipal_sq (1 + ε)
  have hnorm_prod : ‖s - (1 + ε / 2)‖ * ‖s + (1 + ε / 2)‖ = ‖ε‖ ^ 2 / 4 := by
    rw [← norm_mul, hprod, norm_div, norm_neg, norm_pow]; norm_num
  rw [eq_div_iff (ne_of_gt (lt_of_lt_of_le hdenom_pos hsum_norm)) |>.mpr hnorm_prod]
  exact (div_le_div_of_nonneg_left (by positivity) hdenom_pos hsum_norm).trans_eq (div_div _ _ _)

theorem sqrtUpper_ofReal_of_neg {x : ℝ} (hx : x < 0) :
    sqrtUpper (x : ℂ) = Complex.I * ((Real.sqrt (-x) : ℝ) : ℂ) := by
  rw [sqrtUpper, argUpper, Complex.arg_ofReal_of_neg hx,
    ite_eq_left_iff.mpr fun h ↦ absurd (le_of_lt Real.pi_pos) h]
  have hnorm : ‖(x : ℂ)‖ = -x := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hx]
  have hexp : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]; simp
  rw [hnorm, hexp, mul_comm]

theorem sqrtPrincipal_ofReal_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    sqrtPrincipal (x : ℂ) = ((Real.sqrt x : ℝ) : ℂ) := by
  rw [sqrtPrincipal_eq_polar, Complex.arg_ofReal_of_nonneg hx, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hx]; simp

/-- Vanishing-attenuation outgoing limit: $\sqrt{x + \mathrm{i}\varepsilon} \to \sqrt{x}$ as
$\varepsilon \to 0^+$ for $x > 0$. -/
theorem tendsto_sqrtUpper_add_I_mul {x : ℝ} (hx : 0 < x) :
    Filter.Tendsto (fun ε : ℝ ↦ sqrtUpper ((x : ℂ) + Complex.I * (ε : ℂ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((Real.sqrt x : ℝ) : ℂ)) := by
  have hev : (fun ε : ℝ ↦ sqrtUpper ((x : ℂ) + Complex.I * (ε : ℂ))) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      (fun ε : ℝ ↦ sqrtPrincipal ((x : ℂ) + Complex.I * (ε : ℂ))) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact sqrtUpper_eq_sqrtPrincipal_of_im_nonneg (by simp [le_of_lt hε])
  rw [Filter.tendsto_congr' hev, ← sqrtPrincipal_ofReal_of_nonneg (le_of_lt hx)]
  have hcont : ContinuousAt sqrtPrincipal (x : ℂ) :=
    continuousAt_cpow_const (Or.inl (by simp [hx]))
  have harg : Filter.Tendsto (fun ε : ℝ ↦ (x : ℂ) + Complex.I * (ε : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (x : ℂ)) := by
    simpa using (show ContinuousAt (fun ε : ℝ ↦ (x : ℂ) + Complex.I * (ε : ℂ)) 0 by
      fun_prop).tendsto.mono_left nhdsWithin_le_nhds
  exact hcont.tendsto.comp harg

/-- Vanishing-attenuation incoming limit: $\sqrt{x - \mathrm{i}\varepsilon} \to -\sqrt{x}$ as
$\varepsilon \to 0^+$ for $x > 0$. -/
theorem tendsto_sqrtUpper_sub_I_mul {x : ℝ} (hx : 0 < x) :
    Filter.Tendsto (fun ε : ℝ ↦ sqrtUpper ((x : ℂ) - Complex.I * (ε : ℂ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-((Real.sqrt x : ℝ) : ℂ))) := by
  have hev : (fun ε : ℝ ↦ sqrtUpper ((x : ℂ) - Complex.I * (ε : ℂ))) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      (fun ε : ℝ ↦ -sqrtPrincipal ((x : ℂ) - Complex.I * (ε : ℂ))) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact sqrtUpper_eq_neg_sqrtPrincipal_of_im_neg (by simp [hε])
  rw [Filter.tendsto_congr' hev, ← sqrtPrincipal_ofReal_of_nonneg (le_of_lt hx)]
  have hcont : ContinuousAt (fun z ↦ -sqrtPrincipal z) (x : ℂ) :=
    (continuousAt_cpow_const (Or.inl (by simp [hx]))).neg
  have harg : Filter.Tendsto (fun ε : ℝ ↦ (x : ℂ) - Complex.I * (ε : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (x : ℂ)) := by
    simpa using (show ContinuousAt (fun ε : ℝ ↦ (x : ℂ) - Complex.I * (ε : ℂ)) 0 by
      fun_prop).tendsto.mono_left nhdsWithin_le_nhds
  exact hcont.tendsto.comp harg

/-- Constant-potential factorization of $-\partial_r^2 + V$ into
$-(\partial_r - \mathrm{i}\sqrt{-V})(\partial_r + \mathrm{i}\sqrt{-V})$. -/
theorem schrodinger_const_factorization {u : ℝ → ℂ} {V : ℂ} {r : ℝ}
    (hu₁ : DifferentiableAt ℝ u r) (hu₂ : DifferentiableAt ℝ (deriv u) r) :
    -(deriv (deriv u) r) + V * u r =
      -((deriv (fun t ↦ deriv u t + Complex.I * sqrtUpper (-V) * u t) r) -
        Complex.I * sqrtUpper (-V) * (deriv u r + Complex.I * sqrtUpper (-V) * u r)) := by
  rw [deriv_fun_add hu₂ (hu₁.const_mul _), deriv_const_mul _ hu₁]
  have hsq : (Complex.I * sqrtUpper (-V)) ^ 2 = V := by
    rw [mul_pow, Complex.I_sq, sqrtUpper_sq]; ring
  linear_combination -hsq * u r

/-- Companion constant-potential factorization showing $\partial_r u = \mathrm{i}\sqrt{-V}\,u$
annihilates $-\partial_r^2 u + V u$. -/
theorem schrodinger_const_factorization_outgoing {u : ℝ → ℂ} {V : ℂ} {r : ℝ}
    (hu₁ : DifferentiableAt ℝ u r) (hu₂ : DifferentiableAt ℝ (deriv u) r) :
    -(deriv (deriv u) r) + V * u r =
      -((deriv (fun t ↦ deriv u t - Complex.I * sqrtUpper (-V) * u t) r) +
        Complex.I * sqrtUpper (-V) * (deriv u r - Complex.I * sqrtUpper (-V) * u r)) := by
  rw [deriv_fun_sub hu₂ (hu₁.const_mul _), deriv_const_mul _ hu₁]
  have hsq : (Complex.I * sqrtUpper (-V)) ^ 2 = V := by
    rw [mul_pow, Complex.I_sq, sqrtUpper_sq]; ring
  linear_combination -hsq * u r

/-! ### Atmospheric constants, potential, and cut-off frequency -/

namespace SolarBackground

variable (B : SolarBackground)

/-- Squared atmospheric acoustic wavenumber
$k_{\mathrm{a}}^2(\omega) = R_{\mathrm{S}}^2 (\omega^2 +
2\mathrm{i}\omega\Gamma_{\mathrm{a}}(\omega)) / c_{\mathrm{a}}^2$. -/
noncomputable def kAtmoSq (ω : ℝ) : ℂ :=
  ((B.Rsun ^ 2 : ℝ) : ℂ) *
    ((((ω ^ 2 : ℝ) : ℂ) + 2 * Complex.I * (ω : ℂ) * (B.Gamma_a ω : ℂ)) / ((B.c_a ^ 2 : ℝ) : ℂ))

theorem kAtmoSq_def (ω : ℝ) :
    B.kAtmoSq ω = ((B.Rsun ^ 2 : ℝ) : ℂ) *
      ((((ω ^ 2 : ℝ) : ℂ) + 2 * Complex.I * (ω : ℂ) * (B.Gamma_a ω : ℂ)) /
        ((B.c_a ^ 2 : ℝ) : ℂ)) := rfl

/-- Squared modified atmospheric wavenumber
$\mathsf{k}_{\mathrm{a}}^2(\omega) = k_{\mathrm{a}}^2(\omega) - \alpha_{\mathrm{a}}^2 / 4$. -/
noncomputable def ksfAtmoSq (ω : ℝ) : ℂ := B.kAtmoSq ω - ((B.alpha_a ^ 2 / 4 : ℝ) : ℂ)

theorem ksfAtmoSq_def (ω : ℝ) :
    B.ksfAtmoSq ω = B.kAtmoSq ω - ((B.alpha_a ^ 2 / 4 : ℝ) : ℂ) := rfl

/-- Atmospheric scale-height parameter
$\eta_{\mathrm{a}} = (\alpha_{\mathrm{a}} / \gamma_{\mathrm{a}})(2 - \gamma_{\mathrm{a}})$. -/
noncomputable def etaAtmo : ℝ := (B.alpha_a / B.gamma_a) * (2 - B.gamma_a)

theorem etaAtmo_def : B.etaAtmo = (B.alpha_a / B.gamma_a) * (2 - B.gamma_a) := rfl

theorem k0Sq_atmo (ω : ℝ) {r : ℝ} (hr : B.ra ≤ r) : B.k0Sq ω r = B.kAtmoSq ω := by
  rw [B.k0Sq_def, B.sigmaSq_def, B.Gamma_atmo ω r hr, B.c0_atmo r hr, kAtmoSq_def]

theorem ksfSq_atmo (ω : ℝ) {r : ℝ} (hr : B.ra < r) : B.ksfSq ω r = B.ksfAtmoSq ω := by
  rw [B.ksfSq_def, B.invScaleHeight_gamma_p0_atmo hr, B.deriv_invScaleHeight_gamma_p0_atmo hr,
    B.k0Sq_atmo ω (le_of_lt hr), ksfAtmoSq_def]
  simp only [zero_div, Complex.ofReal_zero, add_zero]; ring

theorem etaCoeff_atmo {r : ℝ} (hr : B.ra < r) : B.etaCoeff r = B.etaAtmo := by
  rw [B.etaCoeff_def, B.invScaleHeight_p0_atmo hr, B.gamma_atmo r (le_of_lt hr),
    B.invScaleHeight_gamma_p0_atmo hr, etaAtmo_def]
  have hγ : B.gamma_a ≠ 0 := ne_of_gt B.gamma_a_pos
  field_simp [hγ]

/-- Atmospheric form of the modal Schrödinger potential $V_\ell(r)$ for $r > r_{\mathrm{a}}$. -/
theorem potentialV_atmo (ω : ℝ) (ℓ : ℕ) {r : ℝ} (hr : B.ra < r)
    (hF0 : B.F0 ω r ≠ 0) (hFell : B.Fell ω ℓ r ≠ 0) :
    B.potentialV ω ℓ r =
      -B.ksfAtmoSq ω + ((deriv B.phi0Deriv r / B.c_a ^ 2 : ℝ) : ℂ) -
        ((B.etaAtmo / r : ℝ) : ℂ) + (B.nuSq ω ℓ r - 1 / 4) / (r : ℂ) ^ 2 := by
  rw [B.potentialV_eq_scattering ω ℓ (lt_trans B.ra_pos hr) hF0 hFell,
    B.ksfSq_atmo ω hr, B.c0_atmo r (le_of_lt hr), B.etaCoeff_atmo hr]

/-- Scalar-equation atmospheric Schrödinger potential
$V_\ell^{\mathrm{scalar}}(r) = -\mathsf{k}_{\mathrm{a}}^2 + \alpha_{\mathrm{a}}/r
+ \ell(\ell+1)/r^2$. -/
noncomputable def potentialVScalar (ω : ℝ) (ℓ : ℕ) (r : ℝ) : ℂ :=
  -B.ksfAtmoSq ω + ((B.alpha_a / r : ℝ) : ℂ) + (((ℓ * (ℓ + 1) : ℕ) : ℂ) / (r : ℂ) ^ 2)

theorem potentialVScalar_def (ω : ℝ) (ℓ : ℕ) (r : ℝ) :
    B.potentialVScalar ω ℓ r =
      -B.ksfAtmoSq ω + ((B.alpha_a / r : ℝ) : ℂ) + (((ℓ * (ℓ + 1) : ℕ) : ℂ) / (r : ℂ) ^ 2) := rfl

/-- Atmospheric acoustic cut-off angular frequency
$\omega_t = \alpha_{\mathrm{a}} c_{\mathrm{a}} / (2 R_{\mathrm{S}})$. -/
noncomputable def cutoffFreqAtmo : ℝ := B.alpha_a * B.c_a / (2 * B.Rsun)

theorem cutoffFreqAtmo_def : B.cutoffFreqAtmo = B.alpha_a * B.c_a / (2 * B.Rsun) := rfl

theorem cutoffFreqAtmo_pos : 0 < B.cutoffFreqAtmo := by
  rw [cutoffFreqAtmo_def]
  have := B.alpha_a_pos; have := B.c_a_pos; have := B.Rsun_pos; positivity

theorem re_ksfAtmoSq_eq (ω : ℝ) :
    (B.ksfAtmoSq ω).re = B.Rsun ^ 2 * ω ^ 2 / B.c_a ^ 2 - B.alpha_a ^ 2 / 4 := by
  rw [ksfAtmoSq_def, kAtmoSq_def, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul,
    Complex.div_ofReal_re]
  simp [Complex.mul_re, Complex.mul_im, -Complex.ofReal_pow]; ring

theorem im_ksfAtmoSq_eq (ω : ℝ) :
    (B.ksfAtmoSq ω).im = 2 * B.Rsun ^ 2 * ω * B.Gamma_a ω / B.c_a ^ 2 := by
  rw [ksfAtmoSq_def, kAtmoSq_def, Complex.sub_im, Complex.ofReal_im, sub_zero,
    Complex.im_ofReal_mul, Complex.div_ofReal_im]
  simp [Complex.mul_re, Complex.mul_im, -Complex.ofReal_pow]; ring

theorem im_ksfAtmoSq_pos {ω : ℝ} (hω : 0 < ω) (hΓ : 0 < B.Gamma_a ω) :
    0 < (B.ksfAtmoSq ω).im := by
  rw [B.im_ksfAtmoSq_eq]; have := B.Rsun_pos; have := B.c_a_pos; positivity

theorem re_ksfAtmoSq_pos_iff {ω : ℝ} (hω : 0 < ω) :
    0 < (B.ksfAtmoSq ω).re ↔ B.cutoffFreqAtmo < ω := by
  rw [B.re_ksfAtmoSq_eq, cutoffFreqAtmo_def]
  have hR : B.Rsun ≠ 0 := ne_of_gt B.Rsun_pos
  have hc : B.c_a ≠ 0 := ne_of_gt B.c_a_pos
  have hfac : B.Rsun ^ 2 * ω ^ 2 / B.c_a ^ 2 - B.alpha_a ^ 2 / 4 =
      (B.Rsun ^ 2 / B.c_a ^ 2) * (ω - B.alpha_a * B.c_a / (2 * B.Rsun)) *
        (ω + B.alpha_a * B.c_a / (2 * B.Rsun)) := by field_simp [hR, hc]; ring
  rw [hfac]
  have h1 : 0 < B.Rsun ^ 2 / B.c_a ^ 2 :=
    div_pos (sq_pos_of_pos B.Rsun_pos) (sq_pos_of_pos B.c_a_pos)
  have h2 : 0 < ω + B.alpha_a * B.c_a / (2 * B.Rsun) := by
    have := B.alpha_a_pos; have := B.c_a_pos; have := B.Rsun_pos; positivity
  constructor
  · intro h; by_contra hle; push Not at hle
    have hle' := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (le_of_lt h1) (sub_nonpos.mpr hle)) (le_of_lt h2)
    linarith
  · intro h; exact mul_pos (mul_pos h1 (by linarith)) h2

/-! ### Total solar mass integral, gravity decomposition, and cut-off limit -/

private theorem hasDerivAt_expQuadAntideriv {a r : ℝ} (ha : 0 < a) (s : ℝ) :
    HasDerivAt (fun t ↦ -Real.exp (-a * (t - r)) * ((a * t) ^ 2 + 2 * a * t + 2) / a ^ 3)
      (s ^ 2 * Real.exp (-a * (s - r))) s := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hexp : HasDerivAt (fun t ↦ -Real.exp (-a * (t - r)))
      (a * Real.exp (-a * (s - r))) s := by
    have hlin : HasDerivAt (fun t ↦ -a * (t - r)) (-a) s := by
      simpa using ((hasDerivAt_id s).sub_const r).const_mul (-a)
    convert hlin.exp.neg using 1; ring
  have hpoly : HasDerivAt (fun t ↦ (a * t) ^ 2 + 2 * a * t + 2) (2 * a ^ 2 * s + 2 * a) s := by
    have h1 : HasDerivAt (fun t ↦ a ^ 2 * t ^ 2) (a ^ 2 * (2 * s)) s := by
      simpa using (hasDerivAt_pow 2 s).const_mul (a ^ 2)
    have h2 : HasDerivAt (fun t ↦ 2 * a * t) (2 * a) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * a)
    have h3 : HasDerivAt (fun t ↦ a ^ 2 * t ^ 2 + 2 * a * t + 2) (2 * a ^ 2 * s + 2 * a) s := by
      convert (h1.add h2).add_const 2 using 1; ring
    have heq : (fun t ↦ (a * t) ^ 2 + 2 * a * t + 2) =
        (fun t ↦ a ^ 2 * t ^ 2 + 2 * a * t + 2) := by
      funext t; ring
    rwa [heq]
  convert (hexp.mul hpoly).div_const (a ^ 3) using 1
  field_simp [ha0]; ring

private theorem tendsto_expQuadAntideriv_atTop {a r : ℝ} (ha : 0 < a) :
    Filter.Tendsto
      (fun t ↦ -Real.exp (-a * (t - r)) * ((a * t) ^ 2 + 2 * a * t + 2) / a ^ 3)
      Filter.atTop (nhds 0) := by
  have hmul : Filter.Tendsto (fun t : ℝ ↦ a * t) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop ha Filter.tendsto_id
  have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hmul
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hmul
  have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp hmul
  have hcomb : Filter.Tendsto
      (fun t : ℝ ↦ -(Real.exp (a * r) / a ^ 3) *
        ((a * t) ^ 2 * Real.exp (-(a * t)) + 2 * ((a * t) ^ 1 * Real.exp (-(a * t))) +
          2 * ((a * t) ^ 0 * Real.exp (-(a * t)))))
      Filter.atTop (nhds 0) := by
    simpa using ((h2.add (h1.const_mul 2)).add (h0.const_mul 2)).const_mul
      (-(Real.exp (a * r) / a ^ 3))
  refine hcomb.congr fun t ↦ ?_
  have hexp : Real.exp (-a * (t - r)) = Real.exp (a * r) * Real.exp (-(a * t)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp, pow_one, pow_zero, one_mul]; ring

private theorem integrableOn_sq_mul_exp_Ioi {a r : ℝ} (ha : 0 < a) :
    MeasureTheory.IntegrableOn (fun s ↦ s ^ 2 * Real.exp (-a * (s - r))) (Set.Ioi r) :=
  MeasureTheory.integrableOn_Ioi_deriv_of_nonneg'
    (fun s _ ↦ hasDerivAt_expQuadAntideriv ha s)
    (fun s _ ↦ mul_nonneg (sq_nonneg s) (le_of_lt (Real.exp_pos _)))
    (tendsto_expQuadAntideriv_atTop ha)

private theorem integral_sq_mul_exp_Ioi {a r : ℝ} (ha : 0 < a) :
    ∫ s in Set.Ioi r, s ^ 2 * Real.exp (-a * (s - r)) =
      ((a * r) ^ 2 + 2 * a * r + 2) / a ^ 3 := by
  refine (MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun s _ ↦ hasDerivAt_expQuadAntideriv ha s)
    (fun s _ ↦ mul_nonneg (sq_nonneg s) (le_of_lt (Real.exp_pos _)))
    (tendsto_expQuadAntideriv_atTop ha)).trans ?_
  simp only [sub_self, mul_zero, Real.exp_zero]; ring

/-- Total solar mass $\mathfrak{m} = 4\pi \int_0^{r_{\mathrm{a}}} s^2 \rho_0(s)\,\mathrm{d}s +
4\pi \rho_0(r_{\mathrm{a}}) \frac{(\alpha_{\mathrm{a}} r_{\mathrm{a}})^2 +
2\alpha_{\mathrm{a}} r_{\mathrm{a}} + 2}{\alpha_{\mathrm{a}}^3}$. -/
noncomputable def totalSolarMass : ℝ :=
  4 * Real.pi * (∫ s in (0 : ℝ)..B.ra, s ^ 2 * B.rho0 s) +
    4 * Real.pi * B.rho0 B.ra * ((B.alpha_a * B.ra) ^ 2 + 2 * B.alpha_a * B.ra + 2) /
      B.alpha_a ^ 3

theorem totalSolarMass_def :
    B.totalSolarMass =
      4 * Real.pi * (∫ s in (0 : ℝ)..B.ra, s ^ 2 * B.rho0 s) +
        4 * Real.pi * B.rho0 B.ra * ((B.alpha_a * B.ra) ^ 2 + 2 * B.alpha_a * B.ra + 2) /
          B.alpha_a ^ 3 := rfl

private theorem rho0_atmo_shift {r s : ℝ} (hr : B.ra ≤ r) (hs : r ≤ s) :
    B.rho0 s = B.rho0 r * Real.exp (-B.alpha_a * (s - r)) := by
  rw [B.rho0_atmo s (le_trans hr hs), B.rho0_atmo r hr, mul_assoc, ← Real.exp_add]
  congr 2; ring

theorem integrableOn_sq_mul_rho0_Ioi_atmo {r : ℝ} (hr : B.ra ≤ r) :
    MeasureTheory.IntegrableOn (fun s ↦ s ^ 2 * B.rho0 s) (Set.Ioi r) :=
  MeasureTheory.IntegrableOn.congr_fun
    ((integrableOn_sq_mul_exp_Ioi (r := r) B.alpha_a_pos).const_mul (B.rho0 r))
    (fun s (hs : r < s) ↦ by rw [B.rho0_atmo_shift hr (le_of_lt hs)]; ring) measurableSet_Ioi

theorem integral_Ioi_sq_mul_rho0_atmo {r : ℝ} (hr : B.ra ≤ r) :
    ∫ s in Set.Ioi r, s ^ 2 * B.rho0 s =
      B.rho0 r * ((B.alpha_a * r) ^ 2 + 2 * B.alpha_a * r + 2) / B.alpha_a ^ 3 := by
  have hcongr : ∫ s in Set.Ioi r, s ^ 2 * B.rho0 s =
      ∫ s in Set.Ioi r, B.rho0 r * (s ^ 2 * Real.exp (-B.alpha_a * (s - r))) :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s (hs : r < s) ↦ by
      rw [B.rho0_atmo_shift hr (le_of_lt hs)]; ring
  rw [hcongr, MeasureTheory.integral_const_mul, integral_sq_mul_exp_Ioi B.alpha_a_pos]; ring

private theorem integrableOn_sq_mul_rho0_Ioc (r : ℝ) :
    MeasureTheory.IntegrableOn (fun s ↦ s ^ 2 * B.rho0 s) (Set.Ioc 0 r) := by
  have hcont : ContinuousOn (fun s ↦ s ^ 2 * B.rho0 s) (Set.Icc 0 r) :=
    (continuousOn_pow 2).mul (B.contDiff_rho0.continuousOn.mono fun _ hx ↦ hx.1)
  exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

theorem integrableOn_sq_mul_rho0_Ioi :
    MeasureTheory.IntegrableOn (fun s ↦ s ^ 2 * B.rho0 s) (Set.Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (le_of_lt B.ra_pos)]
  exact (B.integrableOn_sq_mul_rho0_Ioc B.ra).union (B.integrableOn_sq_mul_rho0_Ioi_atmo le_rfl)

private theorem integral_Ioi_zero_eq_add_tail {r : ℝ} (hr : B.ra ≤ r) :
    ∫ s in Set.Ioi (0 : ℝ), s ^ 2 * B.rho0 s =
      (∫ s in (0 : ℝ)..r, s ^ 2 * B.rho0 s) + ∫ s in Set.Ioi r, s ^ 2 * B.rho0 s := by
  have hr0 : 0 ≤ r := le_trans (le_of_lt B.ra_pos) hr
  rw [← Set.Ioc_union_Ioi_eq_Ioi hr0,
    MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (B.integrableOn_sq_mul_rho0_Ioc r) (B.integrableOn_sq_mul_rho0_Ioi_atmo hr),
    intervalIntegral.integral_of_le hr0]

/-- Exact representation $\mathfrak{m} = 4\pi \int_0^\infty s^2 \rho_0(s)\,\mathrm{d}s$. -/
theorem totalSolarMass_eq_integral :
    B.totalSolarMass = 4 * Real.pi * ∫ s in Set.Ioi (0 : ℝ), s ^ 2 * B.rho0 s := by
  rw [B.integral_Ioi_zero_eq_add_tail le_rfl, B.integral_Ioi_sq_mul_rho0_atmo le_rfl,
    totalSolarMass_def]; ring

/-- Exact atmospheric decomposition of $-\phi_0''(r) / c_{\mathrm{a}}^2$ into the total-mass
dipole term, local density term, and outer exponential mass tail. -/
theorem neg_deriv_phi0Deriv_div_c_a_sq_eq {r : ℝ} (hr : B.ra < r) :
    -(deriv B.phi0Deriv r / B.c_a ^ 2) =
      2 * B.Rsun ^ 2 * B.G * B.totalSolarMass / (B.c_a ^ 2 * r ^ 3) -
        4 * Real.pi * B.G * B.Rsun ^ 2 * B.rho0 r / B.c_a ^ 2 -
        (2 * B.Rsun ^ 2 * B.G / (B.c_a ^ 2 * r ^ 3)) *
          (4 * Real.pi * ∫ s in Set.Ioi r, s ^ 2 * B.rho0 s) := by
  have hrpos : 0 < r := lt_trans B.ra_pos hr
  have hcomm : ∫ s in (0 : ℝ)..r, B.rho0 s * s ^ 2 = ∫ s in (0 : ℝ)..r, s ^ 2 * B.rho0 s :=
    intervalIntegral.integral_congr fun s _ ↦ mul_comm _ _
  have hmass : 4 * Real.pi * ∫ s in (0 : ℝ)..r, s ^ 2 * B.rho0 s =
      B.totalSolarMass - 4 * Real.pi * ∫ s in Set.Ioi r, s ^ 2 * B.rho0 s := by
    rw [B.totalSolarMass_eq_integral, B.integral_Ioi_zero_eq_add_tail (le_of_lt hr)]; ring
  rw [B.deriv_phi0Deriv hrpos, B.phi0Deriv_def, gravPotentialDeriv_def, hcomm,
    show (4 * Real.pi * B.G * B.Rsun ^ 2 / r ^ 2) * (∫ s in (0 : ℝ)..r, s ^ 2 * B.rho0 s) =
      (B.G * B.Rsun ^ 2 / r ^ 2) * (4 * Real.pi * ∫ s in (0 : ℝ)..r, s ^ 2 * B.rho0 s) by ring,
    hmass]
  field_simp [ne_of_gt hrpos, ne_of_gt B.c_a_pos]; ring

/-- Asymptotic limit $\lim_{r \to \infty} \omega_c^2(r) = \omega_t^2$. -/
theorem tendsto_cutoffFreqSq_atTop :
    Filter.Tendsto B.cutoffFreqSq Filter.atTop (nhds (B.cutoffFreqAtmo ^ 2)) := by
  have hinv : Filter.Tendsto (fun r : ℝ ↦ r⁻¹) Filter.atTop (nhds 0) := tendsto_inv_atTop_zero
  have hinv2 : Filter.Tendsto (fun r : ℝ ↦ (r ^ 2)⁻¹) Filter.atTop (nhds 0) := by
    simpa [inv_pow] using hinv.pow 2
  have hinv3 : Filter.Tendsto (fun r : ℝ ↦ (r ^ 3)⁻¹) Filter.atTop (nhds 0) := by
    simpa [inv_pow] using hinv.pow 3
  have hrho : Filter.Tendsto B.rho0 Filter.atTop (nhds 0) := by
    have hev : B.rho0 =ᶠ[Filter.atTop]
        (fun r ↦ B.rho0 B.ra * Real.exp (B.alpha_a * B.ra) * Real.exp (-(B.alpha_a * r))) := by
      filter_upwards [Filter.eventually_ge_atTop B.ra] with r hr
      rw [B.rho0_atmo r hr, mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [Filter.tendsto_congr' hev]
    have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp
      (Filter.Tendsto.const_mul_atTop B.alpha_a_pos Filter.tendsto_id)
    simpa [pow_zero] using h0.const_mul (B.rho0 B.ra * Real.exp (B.alpha_a * B.ra))
  have htail : Filter.Tendsto (fun r : ℝ ↦ ∫ s in Set.Ioi r, s ^ 2 * B.rho0 s)
      Filter.atTop (nhds 0) := by
    have hev : (fun r : ℝ ↦ ∫ s in Set.Ioi r, s ^ 2 * B.rho0 s) =ᶠ[Filter.atTop]
        (fun r ↦ -B.rho0 B.ra * (-Real.exp (-B.alpha_a * (r - B.ra)) *
          ((B.alpha_a * r) ^ 2 + 2 * B.alpha_a * r + 2) / B.alpha_a ^ 3)) := by
      filter_upwards [Filter.eventually_ge_atTop B.ra] with r hr
      rw [B.integral_Ioi_sq_mul_rho0_atmo hr, B.rho0_atmo r hr]; ring
    rw [Filter.tendsto_congr' hev]
    simpa using
      (tendsto_expQuadAntideriv_atTop (r := B.ra) B.alpha_a_pos).const_mul (-B.rho0 B.ra)
  have hgrav : Filter.Tendsto (fun r : ℝ ↦ deriv B.phi0Deriv r / B.c_a ^ 2)
      Filter.atTop (nhds 0) := by
    have hneg : Filter.Tendsto (fun r : ℝ ↦ -(deriv B.phi0Deriv r / B.c_a ^ 2))
        Filter.atTop (nhds 0) := by
      have hev : (fun r : ℝ ↦ -(deriv B.phi0Deriv r / B.c_a ^ 2)) =ᶠ[Filter.atTop]
          (fun r ↦ (2 * B.Rsun ^ 2 * B.G * B.totalSolarMass / B.c_a ^ 2) * (r ^ 3)⁻¹ -
            (4 * Real.pi * B.G * B.Rsun ^ 2 / B.c_a ^ 2) * B.rho0 r -
            (2 * B.Rsun ^ 2 * B.G / B.c_a ^ 2) * (r ^ 3)⁻¹ *
              (4 * Real.pi * ∫ s in Set.Ioi r, s ^ 2 * B.rho0 s)) := by
        filter_upwards [Filter.eventually_gt_atTop B.ra] with r hr
        rw [B.neg_deriv_phi0Deriv_div_c_a_sq_eq hr]; ring
      rw [Filter.tendsto_congr' hev]
      simpa using ((hinv3.const_mul _).sub (hrho.const_mul _)).sub
        ((hinv3.const_mul _).mul (htail.const_mul (4 * Real.pi)))
    simpa using hneg.neg
  have hev : B.cutoffFreqSq =ᶠ[Filter.atTop]
      (fun r ↦ (B.c_a ^ 2 / B.Rsun ^ 2) *
        (B.alpha_a ^ 2 / 4 + deriv B.phi0Deriv r / B.c_a ^ 2 -
          B.etaAtmo * r⁻¹ + 2 * (r ^ 2)⁻¹)) := by
    filter_upwards [Filter.eventually_gt_atTop B.ra] with r hr
    rw [B.cutoffFreqSq_def, B.c0_atmo r (le_of_lt hr), B.invScaleHeight_gamma_p0_atmo hr,
      B.deriv_invScaleHeight_gamma_p0_atmo hr, B.etaCoeff_atmo hr]; ring
  rw [Filter.tendsto_congr' hev]
  have hlim := ((((tendsto_const_nhds (x := B.alpha_a ^ 2 / 4)).add hgrav).sub
    (hinv.const_mul B.etaAtmo)).add (hinv2.const_mul 2)).const_mul (B.c_a ^ 2 / B.Rsun ^ 2)
  convert hlim using 2
  rw [cutoffFreqAtmo_def]; field_simp [ne_of_gt B.Rsun_pos]; ring

/-! ### Asymptotic atmospheric potentials $Q_\ell^{\mathrm{G}}$ and $Q_\ell^0$ -/

/-- Asymptotic centrifugal exponent $\mu_\ell^2 - 1/4$ in the isothermal atmosphere. -/
noncomputable def muSqSubQuarter (ω : ℝ) (ℓ : ℕ) : ℂ :=
  2 + ((ℓ * (ℓ + 1) : ℕ) : ℂ) +
    (((ℓ * (ℓ + 1) : ℕ) : ℂ) / B.kAtmoSq ω) *
      ((B.alpha_a / B.gamma_a : ℝ) : ℂ) * ((B.alpha_a / B.gamma_a - B.alpha_a : ℝ) : ℂ)

theorem muSqSubQuarter_def (ω : ℝ) (ℓ : ℕ) :
    B.muSqSubQuarter ω ℓ = 2 + ((ℓ * (ℓ + 1) : ℕ) : ℂ) +
      (((ℓ * (ℓ + 1) : ℕ) : ℂ) / B.kAtmoSq ω) *
        ((B.alpha_a / B.gamma_a : ℝ) : ℂ) * ((B.alpha_a / B.gamma_a - B.alpha_a : ℝ) : ℂ) := rfl

/-- Asymptotic potential $Q_\ell^{\mathrm{G}}(r)$ approximating $-V_\ell(r)$ with gravity. -/
noncomputable def potQG (ω : ℝ) (ℓ : ℕ) (r : ℝ) : ℂ :=
  B.ksfAtmoSq ω + ((B.etaAtmo / r : ℝ) : ℂ) +
    ((2 * B.Rsun ^ 2 * B.G * B.totalSolarMass / (B.c_a ^ 2 * r ^ 3) : ℝ) : ℂ) -
    B.muSqSubQuarter ω ℓ / (r : ℂ) ^ 2

theorem potQG_def (ω : ℝ) (ℓ : ℕ) (r : ℝ) :
    B.potQG ω ℓ r = B.ksfAtmoSq ω + ((B.etaAtmo / r : ℝ) : ℂ) +
      ((2 * B.Rsun ^ 2 * B.G * B.totalSolarMass / (B.c_a ^ 2 * r ^ 3) : ℝ) : ℂ) -
      B.muSqSubQuarter ω ℓ / (r : ℂ) ^ 2 := rfl

/-- Zero-gravity asymptotic potential $Q_\ell^0(r)$ approximating $-V_\ell(r)$. -/
noncomputable def potQ0 (ω : ℝ) (ℓ : ℕ) (r : ℝ) : ℂ :=
  B.ksfAtmoSq ω + ((B.etaAtmo / r : ℝ) : ℂ) - B.muSqSubQuarter ω ℓ / (r : ℂ) ^ 2

theorem potQ0_def (ω : ℝ) (ℓ : ℕ) (r : ℝ) :
    B.potQ0 ω ℓ r =
      B.ksfAtmoSq ω + ((B.etaAtmo / r : ℝ) : ℂ) - B.muSqSubQuarter ω ℓ / (r : ℂ) ^ 2 := rfl

/-- Gravity-modified scale-height coefficient
$\eta_{\mathrm{a}}^{\mathrm{G}}(r) = \eta_{\mathrm{a}} +
2 R_{\mathrm{S}}^2 G \mathfrak{m} / (c_{\mathrm{a}}^2 r^2)$. -/
noncomputable def etaAtmoG (r : ℝ) : ℝ :=
  B.etaAtmo + 2 * B.Rsun ^ 2 * B.G * B.totalSolarMass / (B.c_a ^ 2 * r ^ 2)

theorem etaAtmoG_def (r : ℝ) :
    B.etaAtmoG r =
      B.etaAtmo + 2 * B.Rsun ^ 2 * B.G * B.totalSolarMass / (B.c_a ^ 2 * r ^ 2) := rfl

/-- Gravity-modified centrifugal exponent
$(\mu_\ell^{\mathrm{G}}(r))^2 - 1/4 = (\mu_\ell^2 - 1/4) -
2 R_{\mathrm{S}}^2 G \mathfrak{m} / (c_{\mathrm{a}}^2 r)$. -/
noncomputable def muGSqSubQuarter (ω : ℝ) (ℓ : ℕ) (r : ℝ) : ℂ :=
  B.muSqSubQuarter ω ℓ - ((2 * B.Rsun ^ 2 * B.G * B.totalSolarMass / (B.c_a ^ 2 * r) : ℝ) : ℂ)

theorem muGSqSubQuarter_def (ω : ℝ) (ℓ : ℕ) (r : ℝ) :
    B.muGSqSubQuarter ω ℓ r = B.muSqSubQuarter ω ℓ -
      ((2 * B.Rsun ^ 2 * B.G * B.totalSolarMass / (B.c_a ^ 2 * r) : ℝ) : ℂ) := rfl

theorem potQG_eq_etaAtmoG (ω : ℝ) (ℓ : ℕ) {r : ℝ} (hr : r ≠ 0) :
    B.potQG ω ℓ r =
      B.ksfAtmoSq ω + ((B.etaAtmoG r / r : ℝ) : ℂ) - B.muSqSubQuarter ω ℓ / (r : ℂ) ^ 2 := by
  rw [potQG_def, etaAtmoG_def]
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hc' : (B.c_a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt B.c_a_pos)
  push_cast; field_simp [hr', hc']; ring

theorem potQG_eq_muGSq (ω : ℝ) (ℓ : ℕ) {r : ℝ} (hr : r ≠ 0) :
    B.potQG ω ℓ r =
      B.ksfAtmoSq ω + ((B.etaAtmo / r : ℝ) : ℂ) - B.muGSqSubQuarter ω ℓ r / (r : ℂ) ^ 2 := by
  rw [potQG_def, muGSqSubQuarter_def]
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hc' : (B.c_a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt B.c_a_pos)
  push_cast; field_simp [hr', hc']; ring

theorem potQG_zero_gravity (hG : B.G = 0) (ω : ℝ) (ℓ : ℕ) (r : ℝ) :
    B.potQG ω ℓ r = B.potQ0 ω ℓ r := by simp [potQG_def, potQ0_def, hG]

theorem etaAtmoG_zero_gravity (hG : B.G = 0) (r : ℝ) : B.etaAtmoG r = B.etaAtmo := by
  simp [etaAtmoG_def, hG]

theorem muGSqSubQuarter_zero_gravity (hG : B.G = 0) (ω : ℝ) (ℓ : ℕ) (r : ℝ) :
    B.muGSqSubQuarter ω ℓ r = B.muSqSubQuarter ω ℓ := by simp [muGSqSubQuarter_def, hG]

/-! ### Nonlocal BC, square-root factorizations, and HFG/SAIG local ABCs -/

/-- Modified atmospheric wavenumber $\mathsf{k}_{\mathrm{a}}(\omega) =
\sqrt{\mathsf{k}_{\mathrm{a}}^2(\omega)}$. -/
noncomputable def ksfAtmo (ω : ℝ) : ℂ := sqrtUpper (B.ksfAtmoSq ω)

theorem ksfAtmo_def (ω : ℝ) : B.ksfAtmo ω = sqrtUpper (B.ksfAtmoSq ω) := rfl

theorem ksfAtmo_sq (ω : ℝ) : B.ksfAtmo ω ^ 2 = B.ksfAtmoSq ω := sqrtUpper_sq _

theorem ksfAtmo_eq_sqrtPrincipal {ω : ℝ} (hω : 0 ≤ ω) :
    B.ksfAtmo ω = sqrtPrincipal (B.ksfAtmoSq ω) := by
  apply sqrtUpper_eq_sqrtPrincipal_of_im_nonneg
  rw [B.im_ksfAtmoSq_eq]
  have := B.Gamma_a_nonneg ω; have := B.Rsun_pos; have := B.c_a_pos; positivity

/-- Exact nonlocal absorbing boundary coefficient
$\mathcal{Z}_{\mathrm{NL},\ell}(r) = \mathrm{i}\sqrt{-V_\ell(r)}$. -/
noncomputable def zNonlocal (ω : ℝ) (ℓ : ℕ) (r : ℝ) : ℂ :=
  Complex.I * sqrtUpper (-B.potentialV ω ℓ r)

theorem zNonlocal_def (ω : ℝ) (ℓ : ℕ) (r : ℝ) :
    B.zNonlocal ω ℓ r = Complex.I * sqrtUpper (-B.potentialV ω ℓ r) := rfl

/-- Decay norm of the nonlocal boundary mode $\exp(\mathcal{Z}_{\mathrm{NL},\ell} t)$. -/
theorem norm_exp_zNonlocal (ω : ℝ) (ℓ : ℕ) (r t : ℝ) :
    ‖Complex.exp (B.zNonlocal ω ℓ r * (t : ℂ))‖ =
      Real.exp (-(sqrtUpper (-B.potentialV ω ℓ r)).im * t) := by
  rw [zNonlocal_def, Complex.norm_exp]; congr 1
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Strict exponential decay of the nonlocal boundary mode for $t > 0$ whenever
$-V_\ell(r) \notin [0, \infty)$. -/
theorem norm_exp_zNonlocal_lt_one {ω r t : ℝ} {ℓ : ℕ} (ht : 0 < t)
    (hV : ¬(0 ≤ (-B.potentialV ω ℓ r).re ∧ (-B.potentialV ω ℓ r).im = 0)) :
    ‖Complex.exp (B.zNonlocal ω ℓ r * (t : ℂ))‖ < 1 := by
  rw [B.norm_exp_zNonlocal, Real.exp_lt_one_iff]
  have him : 0 < (sqrtUpper (-B.potentialV ω ℓ r)).im := im_sqrtUpper_pos hV
  nlinarith

/-- Approximate nonlocal boundary coefficient with gravity,
$\mathcal{Z}_{\mathrm{aNLG},\ell}(r) = \mathrm{i}\sqrt{Q_\ell^{\mathrm{G}}(r)}$. -/
noncomputable def zApproxNonlocalG (ω : ℝ) (ℓ : ℕ) (r : ℝ) : ℂ :=
  Complex.I * sqrtUpper (B.potQG ω ℓ r)

theorem zApproxNonlocalG_def (ω : ℝ) (ℓ : ℕ) (r : ℝ) :
    B.zApproxNonlocalG ω ℓ r = Complex.I * sqrtUpper (B.potQG ω ℓ r) := rfl

/-- Zero-gravity approximate nonlocal boundary coefficient
$\mathcal{Z}_{\mathrm{aNL},\ell}(r) = \mathrm{i}\sqrt{Q_\ell^0(r)}$. -/
noncomputable def zApproxNonlocal (ω : ℝ) (ℓ : ℕ) (r : ℝ) : ℂ :=
  Complex.I * sqrtUpper (B.potQ0 ω ℓ r)

theorem zApproxNonlocal_def (ω : ℝ) (ℓ : ℕ) (r : ℝ) :
    B.zApproxNonlocal ω ℓ r = Complex.I * sqrtUpper (B.potQ0 ω ℓ r) := rfl

/-- Small expansion parameter $\varepsilon(r)$ for the HFG square-root approximation. -/
noncomputable def epsHFG (ω : ℝ) (ℓ : ℕ) (r : ℝ) : ℂ :=
  (B.etaAtmoG r : ℂ) / ((r : ℂ) * B.ksfAtmoSq ω) +
    (-B.muSqSubQuarter ω ℓ) / ((r : ℂ) ^ 2 * B.ksfAtmoSq ω)

theorem epsHFG_def (ω : ℝ) (ℓ : ℕ) (r : ℝ) :
    B.epsHFG ω ℓ r = (B.etaAtmoG r : ℂ) / ((r : ℂ) * B.ksfAtmoSq ω) +
      (-B.muSqSubQuarter ω ℓ) / ((r : ℂ) ^ 2 * B.ksfAtmoSq ω) := rfl

/-- Small expansion parameter $\tilde{\varepsilon}(r)$ for the SAIG1 approximation. -/
noncomputable def epsSAIG1 (ω : ℝ) (ℓ : ℕ) (r : ℝ) : ℂ :=
  (-B.muSqSubQuarter ω ℓ) / (B.ksfAtmoSq ω * (r : ℂ) ^ 2 + (r : ℂ) * (B.etaAtmoG r : ℂ))

theorem epsSAIG1_def (ω : ℝ) (ℓ : ℕ) (r : ℝ) :
    B.epsSAIG1 ω ℓ r = (-B.muSqSubQuarter ω ℓ) /
      (B.ksfAtmoSq ω * (r : ℂ) ^ 2 + (r : ℂ) * (B.etaAtmoG r : ℂ)) := rfl

/-- Small expansion parameter $\check{\varepsilon}(r)$ for the SAIG2 approximation. -/
noncomputable def epsSAIG2 (ω : ℝ) (ℓ : ℕ) (r : ℝ) : ℂ :=
  (-B.muGSqSubQuarter ω ℓ r) / (B.ksfAtmoSq ω * (r : ℂ) ^ 2 + (r : ℂ) * (B.etaAtmo : ℂ))

theorem epsSAIG2_def (ω : ℝ) (ℓ : ℕ) (r : ℝ) :
    B.epsSAIG2 ω ℓ r = (-B.muGSqSubQuarter ω ℓ r) /
      (B.ksfAtmoSq ω * (r : ℂ) ^ 2 + (r : ℂ) * (B.etaAtmo : ℂ)) := rfl

private theorem re_one_add_pos_of_norm_lt_one {ε : ℂ} (hε : ‖ε‖ < 1) : 0 < (1 + ε).re := by
  have hre : -‖ε‖ ≤ ε.re := neg_le_of_abs_le (Complex.abs_re_le_norm ε)
  simp only [Complex.add_re, Complex.one_re]; linarith

private theorem ksfAtmoSq_ne_zero {ω : ℝ} (hω : 0 < ω) (hΓ : 0 < B.Gamma_a ω) :
    B.ksfAtmoSq ω ≠ 0 := fun h ↦ by
  have him := B.im_ksfAtmoSq_pos hω hΓ; rw [h, Complex.zero_im] at him; exact lt_irrefl 0 him

private theorem ksfAtmoSq_mul_sq_add_ne_zero {ω r : ℝ} (hr : 0 < r) (hω : 0 < ω)
    (hΓ : 0 < B.Gamma_a ω) (c : ℝ) : B.ksfAtmoSq ω * (r : ℂ) ^ 2 + (r : ℂ) * (c : ℂ) ≠ 0 := by
  intro h
  have him : (B.ksfAtmoSq ω * (r : ℂ) ^ 2 + (r : ℂ) * (c : ℂ)).im =
      (B.ksfAtmoSq ω).im * r ^ 2 := by
    have h1 : ((r : ℂ) * (c : ℂ)).im = 0 := by
      rw [← Complex.ofReal_mul]; exact Complex.ofReal_im _
    have h2 : (B.ksfAtmoSq ω * (r : ℂ) ^ 2).im = (B.ksfAtmoSq ω).im * r ^ 2 := by
      rw [← Complex.ofReal_pow, mul_comm, Complex.im_ofReal_mul, mul_comm]
    rw [Complex.add_im, h1, h2, add_zero]
  rw [h, Complex.zero_im] at him
  linarith [mul_pos (B.im_ksfAtmoSq_pos hω hΓ) (sq_pos_of_pos hr)]

/-- HFG square-root factorization
$\mathcal{Z}_{\mathrm{aNLG},\ell}(r) =
\mathrm{i}\mathsf{k}_{\mathrm{a}}(1 + \varepsilon)^{1/2}$. -/
theorem zApproxNonlocalG_eq_HFG_factor {ω r : ℝ} {ℓ : ℕ}
    (hr : 0 < r) (hω : 0 < ω) (hΓ : 0 < B.Gamma_a ω)
    (hQ : 0 ≤ (B.potQG ω ℓ r).im) (hε : ‖B.epsHFG ω ℓ r‖ < 1) :
    B.zApproxNonlocalG ω ℓ r =
      Complex.I * B.ksfAtmo ω * sqrtPrincipal (1 + B.epsHFG ω ℓ r) := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
  have hk0 : B.ksfAtmoSq ω ≠ 0 := B.ksfAtmoSq_ne_zero hω hΓ
  have hprod : B.potQG ω ℓ r = B.ksfAtmoSq ω * (1 + B.epsHFG ω ℓ r) := by
    rw [B.potQG_eq_etaAtmoG ω ℓ (ne_of_gt hr), epsHFG_def]
    push_cast; field_simp [hr0, hk0]; ring
  rw [zApproxNonlocalG_def, sqrtUpper_eq_sqrtPrincipal_of_im_nonneg hQ, hprod,
    sqrtPrincipal_mul_of_im_pos (B.im_ksfAtmoSq_pos hω hΓ) (re_one_add_pos_of_norm_lt_one hε)
      (hprod ▸ hQ),
    ← B.ksfAtmo_eq_sqrtPrincipal (le_of_lt hω), mul_assoc]

/-- SAIG1 square-root factorization
$\mathcal{Z}_{\mathrm{aNLG},\ell}(r) = \mathrm{i}(\mathsf{k}_{\mathrm{a}}^2 +
\eta_{\mathrm{a}}^{\mathrm{G}}(r)/r)^{1/2}(1 + \tilde{\varepsilon})^{1/2}$. -/
theorem zApproxNonlocalG_eq_SAIG1_factor {ω r : ℝ} {ℓ : ℕ}
    (hr : 0 < r) (hω : 0 < ω) (hΓ : 0 < B.Gamma_a ω)
    (hQ : 0 ≤ (B.potQG ω ℓ r).im) (hε : ‖B.epsSAIG1 ω ℓ r‖ < 1) :
    B.zApproxNonlocalG ω ℓ r =
      Complex.I * sqrtPrincipal (B.ksfAtmoSq ω + ((B.etaAtmoG r / r : ℝ) : ℂ)) *
        sqrtPrincipal (1 + B.epsSAIG1 ω ℓ r) := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
  have hden := B.ksfAtmoSq_mul_sq_add_ne_zero hr hω hΓ (B.etaAtmoG r)
  have hpre : B.ksfAtmoSq ω + ((B.etaAtmoG r / r : ℝ) : ℂ) =
      (B.ksfAtmoSq ω * (r : ℂ) ^ 2 + (r : ℂ) * (B.etaAtmoG r : ℂ)) / (r : ℂ) ^ 2 := by
    push_cast; field_simp [hr0]
  have hprod : B.potQG ω ℓ r =
      (B.ksfAtmoSq ω + ((B.etaAtmoG r / r : ℝ) : ℂ)) * (1 + B.epsSAIG1 ω ℓ r) := by
    rw [B.potQG_eq_etaAtmoG ω ℓ (ne_of_gt hr), epsSAIG1_def, hpre]
    set A : ℂ := B.ksfAtmoSq ω * (r : ℂ) ^ 2 + (r : ℂ) * (B.etaAtmoG r : ℂ)
    field_simp [hr0, hden]; ring
  rw [zApproxNonlocalG_def, sqrtUpper_eq_sqrtPrincipal_of_im_nonneg hQ, hprod,
    sqrtPrincipal_mul_of_im_pos (by simpa using B.im_ksfAtmoSq_pos hω hΓ)
      (re_one_add_pos_of_norm_lt_one hε) (hprod ▸ hQ),
    mul_assoc]

/-- SAIG2 square-root factorization
$\mathcal{Z}_{\mathrm{aNLG},\ell}(r) = \mathrm{i}(\mathsf{k}_{\mathrm{a}}^2 +
\eta_{\mathrm{a}}/r)^{1/2}(1 + \check{\varepsilon})^{1/2}$. -/
theorem zApproxNonlocalG_eq_SAIG2_factor {ω r : ℝ} {ℓ : ℕ}
    (hr : 0 < r) (hω : 0 < ω) (hΓ : 0 < B.Gamma_a ω)
    (hQ : 0 ≤ (B.potQG ω ℓ r).im) (hε : ‖B.epsSAIG2 ω ℓ r‖ < 1) :
    B.zApproxNonlocalG ω ℓ r =
      Complex.I * sqrtPrincipal (B.ksfAtmoSq ω + ((B.etaAtmo / r : ℝ) : ℂ)) *
        sqrtPrincipal (1 + B.epsSAIG2 ω ℓ r) := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
  have hden := B.ksfAtmoSq_mul_sq_add_ne_zero hr hω hΓ B.etaAtmo
  have hpre : B.ksfAtmoSq ω + ((B.etaAtmo / r : ℝ) : ℂ) =
      (B.ksfAtmoSq ω * (r : ℂ) ^ 2 + (r : ℂ) * (B.etaAtmo : ℂ)) / (r : ℂ) ^ 2 := by
    push_cast; field_simp [hr0]
  have hprod : B.potQG ω ℓ r =
      (B.ksfAtmoSq ω + ((B.etaAtmo / r : ℝ) : ℂ)) * (1 + B.epsSAIG2 ω ℓ r) := by
    rw [B.potQG_eq_muGSq ω ℓ (ne_of_gt hr), epsSAIG2_def, hpre]
    set A : ℂ := B.ksfAtmoSq ω * (r : ℂ) ^ 2 + (r : ℂ) * (B.etaAtmo : ℂ)
    field_simp [hr0, hden]; ring
  rw [zApproxNonlocalG_def, sqrtUpper_eq_sqrtPrincipal_of_im_nonneg hQ, hprod,
    sqrtPrincipal_mul_of_im_pos (by simpa using B.im_ksfAtmoSq_pos hω hΓ)
      (re_one_add_pos_of_norm_lt_one hε) (hprod ▸ hQ),
    mul_assoc]

/-- Zeroth-order high-frequency ABC
$\mathcal{Z}_{\mathrm{HF0}} = \mathrm{i}\mathsf{k}_{\mathrm{a}}$. -/
noncomputable def zHF0 (ω : ℝ) : ℂ := Complex.I * B.ksfAtmo ω

theorem zHF0_def (ω : ℝ) : B.zHF0 ω = Complex.I * B.ksfAtmo ω := rfl

/-- First-order high-frequency ABC with gravity, $\mathcal{Z}_{\mathrm{HFG1}}(r)$. -/
noncomputable def zHFG1 (ω r : ℝ) : ℂ :=
  Complex.I * B.ksfAtmo ω * (1 + (B.etaAtmoG r : ℂ) / (2 * B.ksfAtmoSq ω * (r : ℂ)))

theorem zHFG1_def (ω r : ℝ) :
    B.zHFG1 ω r =
      Complex.I * B.ksfAtmo ω * (1 + (B.etaAtmoG r : ℂ) / (2 * B.ksfAtmoSq ω * (r : ℂ))) := rfl

/-- Second-order high-frequency ABC with gravity, $\mathcal{Z}_{\mathrm{HFG2},\ell}(r)$. -/
noncomputable def zHFG2 (ω : ℝ) (ℓ : ℕ) (r : ℝ) : ℂ :=
  Complex.I * B.ksfAtmo ω *
    (1 + (B.etaAtmoG r : ℂ) / (2 * B.ksfAtmoSq ω * (r : ℂ)) +
      (-B.muSqSubQuarter ω ℓ) / (2 * B.ksfAtmoSq ω * (r : ℂ) ^ 2))

theorem zHFG2_def (ω : ℝ) (ℓ : ℕ) (r : ℝ) :
    B.zHFG2 ω ℓ r = Complex.I * B.ksfAtmo ω *
      (1 + (B.etaAtmoG r : ℂ) / (2 * B.ksfAtmoSq ω * (r : ℂ)) +
        (-B.muSqSubQuarter ω ℓ) / (2 * B.ksfAtmoSq ω * (r : ℂ) ^ 2)) := rfl

/-- Zeroth-order small-angle-of-incidence ABC with gravity, $\mathcal{Z}_{\mathrm{SAIG0}}(r)$. -/
noncomputable def zSAIG0 (ω r : ℝ) : ℂ :=
  Complex.I * B.ksfAtmo ω * sqrtPrincipal (1 + (B.etaAtmoG r : ℂ) / ((r : ℂ) * B.ksfAtmoSq ω))

theorem zSAIG0_def (ω r : ℝ) :
    B.zSAIG0 ω r = Complex.I * B.ksfAtmo ω *
      sqrtPrincipal (1 + (B.etaAtmoG r : ℂ) / ((r : ℂ) * B.ksfAtmoSq ω)) := rfl

/-- First-order small-angle-of-incidence ABC with gravity,
$\mathcal{Z}_{\mathrm{SAIG1},\ell}(r)$. -/
noncomputable def zSAIG1 (ω : ℝ) (ℓ : ℕ) (r : ℝ) : ℂ :=
  Complex.I * B.ksfAtmo ω * sqrtPrincipal (1 + (B.etaAtmoG r : ℂ) / ((r : ℂ) * B.ksfAtmoSq ω)) *
    (1 + (-B.muSqSubQuarter ω ℓ) /
      (2 * (B.ksfAtmoSq ω * (r : ℂ) ^ 2 + (r : ℂ) * (B.etaAtmoG r : ℂ))))

theorem zSAIG1_def (ω : ℝ) (ℓ : ℕ) (r : ℝ) :
    B.zSAIG1 ω ℓ r = Complex.I * B.ksfAtmo ω *
      sqrtPrincipal (1 + (B.etaAtmoG r : ℂ) / ((r : ℂ) * B.ksfAtmoSq ω)) *
      (1 + (-B.muSqSubQuarter ω ℓ) /
        (2 * (B.ksfAtmoSq ω * (r : ℂ) ^ 2 + (r : ℂ) * (B.etaAtmoG r : ℂ)))) := rfl

/-- Gravity-absorbed small-angle-of-incidence ABC $\mathcal{Z}_{\mathrm{SAIG2},\ell}(r)$. -/
noncomputable def zSAIG2 (ω : ℝ) (ℓ : ℕ) (r : ℝ) : ℂ :=
  Complex.I * B.ksfAtmo ω * sqrtPrincipal (1 + (B.etaAtmo : ℂ) / ((r : ℂ) * B.ksfAtmoSq ω)) *
    (1 + (-B.muGSqSubQuarter ω ℓ r) /
      (2 * (B.ksfAtmoSq ω * (r : ℂ) ^ 2 + (r : ℂ) * (B.etaAtmo : ℂ))))

theorem zSAIG2_def (ω : ℝ) (ℓ : ℕ) (r : ℝ) :
    B.zSAIG2 ω ℓ r = Complex.I * B.ksfAtmo ω *
      sqrtPrincipal (1 + (B.etaAtmo : ℂ) / ((r : ℂ) * B.ksfAtmoSq ω)) *
      (1 + (-B.muGSqSubQuarter ω ℓ r) /
        (2 * (B.ksfAtmoSq ω * (r : ℂ) ^ 2 + (r : ℂ) * (B.etaAtmo : ℂ)))) := rfl

/-- Zero-gravity first-order high-frequency ABC $\mathcal{Z}_{\mathrm{HF1}}(r)$. -/
noncomputable def zHF1 (ω r : ℝ) : ℂ :=
  Complex.I * B.ksfAtmo ω * (1 + (B.etaAtmo : ℂ) / (2 * B.ksfAtmoSq ω * (r : ℂ)))

theorem zHF1_def (ω r : ℝ) :
    B.zHF1 ω r =
      Complex.I * B.ksfAtmo ω * (1 + (B.etaAtmo : ℂ) / (2 * B.ksfAtmoSq ω * (r : ℂ))) := rfl

/-- Zero-gravity second-order high-frequency ABC $\mathcal{Z}_{\mathrm{HF2},\ell}(r)$. -/
noncomputable def zHF2 (ω : ℝ) (ℓ : ℕ) (r : ℝ) : ℂ :=
  Complex.I * B.ksfAtmo ω *
    (1 + (B.etaAtmo : ℂ) / (2 * B.ksfAtmoSq ω * (r : ℂ)) +
      (-B.muSqSubQuarter ω ℓ) / (2 * B.ksfAtmoSq ω * (r : ℂ) ^ 2))

theorem zHF2_def (ω : ℝ) (ℓ : ℕ) (r : ℝ) :
    B.zHF2 ω ℓ r = Complex.I * B.ksfAtmo ω *
      (1 + (B.etaAtmo : ℂ) / (2 * B.ksfAtmoSq ω * (r : ℂ)) +
        (-B.muSqSubQuarter ω ℓ) / (2 * B.ksfAtmoSq ω * (r : ℂ) ^ 2)) := rfl

/-- Zero-gravity zeroth-order small-angle-of-incidence ABC $\mathcal{Z}_{\mathrm{SAI0}}(r)$. -/
noncomputable def zSAI0 (ω r : ℝ) : ℂ :=
  Complex.I * B.ksfAtmo ω * sqrtPrincipal (1 + (B.etaAtmo : ℂ) / ((r : ℂ) * B.ksfAtmoSq ω))

theorem zSAI0_def (ω r : ℝ) :
    B.zSAI0 ω r = Complex.I * B.ksfAtmo ω *
      sqrtPrincipal (1 + (B.etaAtmo : ℂ) / ((r : ℂ) * B.ksfAtmoSq ω)) := rfl

/-- Zero-gravity first-order small-angle-of-incidence ABC
$\mathcal{Z}_{\mathrm{SAI1},\ell}(r)$. -/
noncomputable def zSAI1 (ω : ℝ) (ℓ : ℕ) (r : ℝ) : ℂ :=
  Complex.I * B.ksfAtmo ω * sqrtPrincipal (1 + (B.etaAtmo : ℂ) / ((r : ℂ) * B.ksfAtmoSq ω)) *
    (1 + (-B.muSqSubQuarter ω ℓ) /
      (2 * (B.ksfAtmoSq ω * (r : ℂ) ^ 2 + (r : ℂ) * (B.etaAtmo : ℂ))))

theorem zSAI1_def (ω : ℝ) (ℓ : ℕ) (r : ℝ) :
    B.zSAI1 ω ℓ r = Complex.I * B.ksfAtmo ω *
      sqrtPrincipal (1 + (B.etaAtmo : ℂ) / ((r : ℂ) * B.ksfAtmoSq ω)) *
      (1 + (-B.muSqSubQuarter ω ℓ) /
        (2 * (B.ksfAtmoSq ω * (r : ℂ) ^ 2 + (r : ℂ) * (B.etaAtmo : ℂ)))) := rfl

theorem zSAIG0_eq_sqrtPrincipal {ω r : ℝ} (hω : 0 < ω) (hΓ : 0 < B.Gamma_a ω) :
    B.zSAIG0 ω r =
      Complex.I * sqrtPrincipal (B.ksfAtmoSq ω + ((B.etaAtmoG r / r : ℝ) : ℂ)) := by
  rw [zSAIG0_def, sqrtPrincipal_add_ofReal_eq_mul (B.im_ksfAtmoSq_pos hω hΓ) (B.etaAtmoG r / r),
    ← B.ksfAtmo_eq_sqrtPrincipal (le_of_lt hω), mul_assoc]
  congr 3; push_cast; ring

theorem zSAI0_eq_sqrtPrincipal {ω r : ℝ} (hω : 0 < ω) (hΓ : 0 < B.Gamma_a ω) :
    B.zSAI0 ω r =
      Complex.I * sqrtPrincipal (B.ksfAtmoSq ω + ((B.etaAtmo / r : ℝ) : ℂ)) := by
  rw [zSAI0_def, sqrtPrincipal_add_ofReal_eq_mul (B.im_ksfAtmoSq_pos hω hΓ) (B.etaAtmo / r),
    ← B.ksfAtmo_eq_sqrtPrincipal (le_of_lt hω), mul_assoc]
  congr 3; push_cast; ring

/-- Quantitative $O(\|\varepsilon\|^2)$ bound for $\mathcal{Z}_{\mathrm{HFG2},\ell}$ against
$\mathcal{Z}_{\mathrm{aNLG},\ell}$. -/
theorem norm_zApproxNonlocalG_sub_zHFG2_le {ω r : ℝ} {ℓ : ℕ}
    (hr : 0 < r) (hω : 0 < ω) (hΓ : 0 < B.Gamma_a ω)
    (hQ : 0 ≤ (B.potQG ω ℓ r).im) (hε : ‖B.epsHFG ω ℓ r‖ < 1) :
    ‖B.zApproxNonlocalG ω ℓ r - B.zHFG2 ω ℓ r‖ ≤
      ‖B.ksfAtmo ω‖ * (‖B.epsHFG ω ℓ r‖ ^ 2 / (4 * (1 - ‖B.epsHFG ω ℓ r‖ / 2))) := by
  rw [B.zApproxNonlocalG_eq_HFG_factor hr hω hΓ hQ hε]
  have hlin : B.zHFG2 ω ℓ r = Complex.I * B.ksfAtmo ω * (1 + B.epsHFG ω ℓ r / 2) := by
    rw [zHFG2_def, epsHFG_def]; ring
  rw [hlin, ← mul_sub, norm_mul, norm_mul, Complex.norm_I, one_mul]
  exact mul_le_mul_of_nonneg_left (sqrtPrincipal_one_add_sub_linear_le hε) (norm_nonneg _)

/-- Quantitative $O(\|\tilde{\varepsilon}\|^2)$ bound for $\mathcal{Z}_{\mathrm{SAIG1},\ell}$
against $\mathcal{Z}_{\mathrm{aNLG},\ell}$. -/
theorem norm_zApproxNonlocalG_sub_zSAIG1_le {ω r : ℝ} {ℓ : ℕ}
    (hr : 0 < r) (hω : 0 < ω) (hΓ : 0 < B.Gamma_a ω)
    (hQ : 0 ≤ (B.potQG ω ℓ r).im) (hε : ‖B.epsSAIG1 ω ℓ r‖ < 1) :
    ‖B.zApproxNonlocalG ω ℓ r - B.zSAIG1 ω ℓ r‖ ≤
      ‖B.zSAIG0 ω r‖ * (‖B.epsSAIG1 ω ℓ r‖ ^ 2 / (4 * (1 - ‖B.epsSAIG1 ω ℓ r‖ / 2))) := by
  rw [B.zApproxNonlocalG_eq_SAIG1_factor hr hω hΓ hQ hε, ← B.zSAIG0_eq_sqrtPrincipal hω hΓ]
  have hlin : B.zSAIG1 ω ℓ r = B.zSAIG0 ω r * (1 + B.epsSAIG1 ω ℓ r / 2) := by
    rw [zSAIG1_def, zSAIG0_def, epsSAIG1_def, div_div, mul_comm _ (2 : ℂ)]
  rw [hlin, ← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (sqrtPrincipal_one_add_sub_linear_le hε) (norm_nonneg _)

/-- Quantitative $O(\|\check{\varepsilon}\|^2)$ bound for $\mathcal{Z}_{\mathrm{SAIG2},\ell}$
against $\mathcal{Z}_{\mathrm{aNLG},\ell}$. -/
theorem norm_zApproxNonlocalG_sub_zSAIG2_le {ω r : ℝ} {ℓ : ℕ}
    (hr : 0 < r) (hω : 0 < ω) (hΓ : 0 < B.Gamma_a ω)
    (hQ : 0 ≤ (B.potQG ω ℓ r).im) (hε : ‖B.epsSAIG2 ω ℓ r‖ < 1) :
    ‖B.zApproxNonlocalG ω ℓ r - B.zSAIG2 ω ℓ r‖ ≤
      ‖B.zSAI0 ω r‖ * (‖B.epsSAIG2 ω ℓ r‖ ^ 2 / (4 * (1 - ‖B.epsSAIG2 ω ℓ r‖ / 2))) := by
  rw [B.zApproxNonlocalG_eq_SAIG2_factor hr hω hΓ hQ hε, ← B.zSAI0_eq_sqrtPrincipal hω hΓ]
  have hlin : B.zSAIG2 ω ℓ r = B.zSAI0 ω r * (1 + B.epsSAIG2 ω ℓ r / 2) := by
    rw [zSAIG2_def, zSAI0_def, epsSAIG2_def, div_div, mul_comm _ (2 : ℂ)]
  rw [hlin, ← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (sqrtPrincipal_one_add_sub_linear_le hε) (norm_nonneg _)

/-- Quantitative quadratic bound for $\mathcal{Z}_{\mathrm{HFG1}}$ against
$\mathcal{Z}_{\mathrm{SAIG0}}$. -/
theorem norm_zSAIG0_sub_zHFG1_le {ω r : ℝ}
    (hε : ‖(B.etaAtmoG r : ℂ) / ((r : ℂ) * B.ksfAtmoSq ω)‖ < 1) :
    ‖B.zSAIG0 ω r - B.zHFG1 ω r‖ ≤
      ‖B.ksfAtmo ω‖ *
        (‖(B.etaAtmoG r : ℂ) / ((r : ℂ) * B.ksfAtmoSq ω)‖ ^ 2 /
          (4 * (1 - ‖(B.etaAtmoG r : ℂ) / ((r : ℂ) * B.ksfAtmoSq ω)‖ / 2))) := by
  have hlin : B.zHFG1 ω r = Complex.I * B.ksfAtmo ω *
      (1 + ((B.etaAtmoG r : ℂ) / ((r : ℂ) * B.ksfAtmoSq ω)) / 2) := by rw [zHFG1_def]; ring
  rw [zSAIG0_def, hlin, ← mul_sub, norm_mul, norm_mul, Complex.norm_I, one_mul]
  exact mul_le_mul_of_nonneg_left (sqrtPrincipal_one_add_sub_linear_le hε) (norm_nonneg _)

theorem zHFG1_zero_gravity (hG : B.G = 0) (ω r : ℝ) : B.zHFG1 ω r = B.zHF1 ω r := by
  rw [zHFG1_def, zHF1_def, B.etaAtmoG_zero_gravity hG]

theorem zHFG2_zero_gravity (hG : B.G = 0) (ω : ℝ) (ℓ : ℕ) (r : ℝ) :
    B.zHFG2 ω ℓ r = B.zHF2 ω ℓ r := by rw [zHFG2_def, zHF2_def, B.etaAtmoG_zero_gravity hG]

theorem zSAIG0_zero_gravity (hG : B.G = 0) (ω r : ℝ) : B.zSAIG0 ω r = B.zSAI0 ω r := by
  rw [zSAIG0_def, zSAI0_def, B.etaAtmoG_zero_gravity hG]

theorem zSAIG1_zero_gravity (hG : B.G = 0) (ω : ℝ) (ℓ : ℕ) (r : ℝ) :
    B.zSAIG1 ω ℓ r = B.zSAI1 ω ℓ r := by rw [zSAIG1_def, zSAI1_def, B.etaAtmoG_zero_gravity hG]

theorem zSAIG2_zero_gravity (hG : B.G = 0) (ω : ℝ) (ℓ : ℕ) (r : ℝ) :
    B.zSAIG2 ω ℓ r = B.zSAI1 ω ℓ r := by
  rw [zSAIG2_def, zSAI1_def, B.muGSqSubQuarter_zero_gravity hG]

theorem zApproxNonlocalG_zero_gravity (hG : B.G = 0) (ω : ℝ) (ℓ : ℕ) (r : ℝ) :
    B.zApproxNonlocalG ω ℓ r = B.zApproxNonlocal ω ℓ r := by
  rw [zApproxNonlocalG_def, zApproxNonlocal_def, B.potQG_zero_gravity hG]

end SolarBackground

/-! ### Relative errors for potentials and numerical solutions -/

/-- Pointwise relative error $\mathfrak{e}(Q, r) = |(-V(r)) - Q(r)| / |V(r)|$. -/
noncomputable def potentialRelErr (V Q : ℝ → ℂ) (r : ℝ) : ℝ := ‖(-V r) - Q r‖ / ‖V r‖

theorem potentialRelErr_def (V Q : ℝ → ℂ) (r : ℝ) :
    potentialRelErr V Q r = ‖(-V r) - Q r‖ / ‖V r‖ := rfl

theorem potentialRelErr_nonneg (V Q : ℝ → ℂ) (r : ℝ) : 0 ≤ potentialRelErr V Q r :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

theorem potentialRelErr_eq_zero_of_eq {V Q : ℝ → ℂ} {r : ℝ} (h : Q r = -V r) :
    potentialRelErr V Q r = 0 := by simp [potentialRelErr_def, h]

theorem potentialRelErr_eq_zero_iff {V Q : ℝ → ℂ} {r : ℝ} (hV : V r ≠ 0) :
    potentialRelErr V Q r = 0 ↔ Q r = -V r := by
  rw [potentialRelErr_def, div_eq_zero_iff, norm_eq_zero, norm_eq_zero, or_iff_left hV,
    sub_eq_zero, eq_comm]

/-- $L^2$ relative error $\|w^{\mathrm{ref}} - w^{\mathrm{num}}\|_{L^2(a, b)} /
\|w^{\mathrm{ref}}\|_{L^2(a, b)}$ on an open interval $(a, b)$. -/
noncomputable def l2RelErr (wRef wNum : ℝ → ℂ) (a b : ℝ) : ℝ :=
  (MeasureTheory.eLpNorm (fun r ↦ wRef r - wNum r) 2
    (MeasureTheory.volume.restrict (Set.Ioo a b))).toReal /
  (MeasureTheory.eLpNorm wRef 2 (MeasureTheory.volume.restrict (Set.Ioo a b))).toReal

theorem l2RelErr_def (wRef wNum : ℝ → ℂ) (a b : ℝ) :
    l2RelErr wRef wNum a b =
      (MeasureTheory.eLpNorm (fun r ↦ wRef r - wNum r) 2
        (MeasureTheory.volume.restrict (Set.Ioo a b))).toReal /
      (MeasureTheory.eLpNorm wRef 2 (MeasureTheory.volume.restrict (Set.Ioo a b))).toReal := rfl

theorem l2RelErr_nonneg (wRef wNum : ℝ → ℂ) (a b : ℝ) : 0 ≤ l2RelErr wRef wNum a b :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem l2RelErr_eq_zero_of_ae_eq {wRef wNum : ℝ → ℂ} {a b : ℝ}
    (h : wRef =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a b)] wNum) :
    l2RelErr wRef wNum a b = 0 := by
  have hsub : (fun r ↦ wRef r - wNum r) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a b)] 0 := by
    filter_upwards [h] with r hr; simp [hr]
  rw [l2RelErr_def, MeasureTheory.eLpNorm_congr_ae hsub, MeasureTheory.eLpNorm_zero,
    ENNReal.toReal_zero, zero_div]

theorem l2RelErr_self (wRef : ℝ → ℂ) (a b : ℝ) : l2RelErr wRef wRef a b = 0 :=
  l2RelErr_eq_zero_of_ae_eq Filter.EventuallyEq.rfl

/-- $L^2$ relative error specialized to the computational solar domain $(0, 1.001)$. -/
noncomputable def l2RelErrAtmo (wRef wNum : ℝ → ℂ) : ℝ := l2RelErr wRef wNum 0 (1001 / 1000)

theorem l2RelErrAtmo_def (wRef wNum : ℝ → ℂ) :
    l2RelErrAtmo wRef wNum = l2RelErr wRef wNum 0 (1001 / 1000) := rfl

theorem l2RelErrAtmo_nonneg (wRef wNum : ℝ → ℂ) : 0 ≤ l2RelErrAtmo wRef wNum :=
  l2RelErr_nonneg _ _ _ _

theorem l2RelErrAtmo_self (wRef : ℝ → ℂ) : l2RelErrAtmo wRef wRef = 0 := l2RelErr_self _ _ _

end Papers.arxiv_2401_17080
