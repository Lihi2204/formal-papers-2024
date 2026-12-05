module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziluo Zhang, Shurui Yuan, Shigeyuki Komura,
   "Field Theory of Active Brownian Particles with Dry Friction", arXiv:2406.03817 (v1),
   https://arxiv.org/abs/2406.03817, DOI: https://doi.org/10.1088/1367-2630/ad748e. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral

/-!
# Frequency-Space Propagator Fourier–Laplace Transforms

Formalizes the forward half-line Fourier–Laplace transform and the causal symmetric inverse
Fourier transform of the damped frequency-space propagator $(-i\omega + a)^{-1}$ ($a > 0$) used
in Section 3 (`eq:1d_corr_time_depen`, `main.tex:905`) and Section 5 (`main.tex:1148, 1157`) of
Ziluo Zhang, Shurui Yuan, and Shigeyuki Komura, *Field Theory of Active Brownian Particles with
Dry Friction* (`arXiv:2406.03817v1`).

## Main declarations

- `integral_cexp_mul_exp_Ioi`: forward half-line Fourier–Laplace transform
  $\int_0^\infty \mathrm{e}^{i\omega t} \mathrm{e}^{-a t}\,\mathrm{d}t = (a - i\omega)^{-1}$
  for $a > 0$.
- `tendsto_symmetric_invFourier_barePropagator`: symmetric principal-value inverse Fourier
  transform
  $\lim_{R \to \infty} \frac{1}{2\pi} \int_{-R}^R \mathrm{e}^{-i\omega \tau}
  (-i\omega + a)^{-1}\,\mathrm{d}\omega = \Theta(\tau)\,\mathrm{e}^{-a\tau}$ for $a > 0$,
  yielding $\mathrm{e}^{-a\tau}$ for $\tau > 0$, $0$ for $\tau < 0$, and $1/2$ at $\tau = 0$.

## Source correspondence

- `eq:1d_corr_time_depen` (`main.tex:905`): `tendsto_symmetric_invFourier_barePropagator`
- ABP inverse Fourier transforms (`main.tex:1148, 1157`):
  `tendsto_symmetric_invFourier_barePropagator`

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2406_03817

open MeasureTheory Real Filter Topology intervalIntegral

/-- Forward half-line Fourier–Laplace transform for $a > 0$:
$\int_0^\infty \mathrm{e}^{i\omega t} \mathrm{e}^{-at}\,\mathrm{d}t = (a - i\omega)^{-1}$. -/
theorem integral_cexp_mul_exp_Ioi {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    (∫ t in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * ω * t) * Real.exp (-a * t)) =
      1 / ((a : ℂ) - Complex.I * ω) := by
  let z : ℂ := -(a : ℂ) + Complex.I * ω
  have hz_re : z.re < 0 := by
    simp only [z, Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero]
    linarith
  have hfn : (fun t : ℝ => Complex.exp (Complex.I * ω * t) * Real.exp (-a * t)) =
      fun t : ℝ => Complex.exp (z * t) := by
    ext t
    simp only [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    dsimp [z]
    push_cast
    ring
  rw [hfn, integral_exp_mul_complex_Ioi hz_re 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hden : (a : ℂ) - Complex.I * ω ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    simp at hre
    linarith
  have hz_ne : z ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    simp [z] at hre
    linarith
  rw [div_eq_div_iff hz_ne hden]
  dsimp [z]
  ring

private theorem integral_cexp_mul_I_interval (R y : ℝ) :
    (∫ ω in (-R)..R, Complex.exp (Complex.I * ω * y)) =
      (2 * R : ℝ) * (Real.sinc (R * y) : ℂ) := by
  by_cases hy : y = 0
  · subst hy
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, intervalIntegral.integral_const,
      Complex.real_smul, Real.sinc_zero, Complex.ofReal_one, mul_one]
    push_cast
    ring
  · have hfn : (fun ω : ℝ => Complex.exp (Complex.I * ω * y)) =
        fun ω : ℝ => Complex.exp (((ω * y : ℝ) : ℂ) * Complex.I) := by
      ext ω
      congr 1
      push_cast
      ring
    rw [hfn, intervalIntegral.integral_comp_mul_right
      (fun u : ℝ => Complex.exp ((u : ℂ) * Complex.I)) hy,
      show -R * y = -(R * y) by ring, integral_exp_mul_I_eq_sinc (R * y)]
    simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
    have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
    field_simp [hyc]

private theorem integral_cexp_mul_inv_sub_I_mul_interval {a : ℝ} (ha : 0 < a) (R τ : ℝ) :
    (∫ ω in (-R)..R, Complex.exp (-Complex.I * ω * τ) * (1 / ((a : ℂ) - Complex.I * ω))) =
      ((∫ s in Set.Ioi (0 : ℝ),
        Real.exp (-a * s) * ((2 * R) * Real.sinc (R * (s - τ))) : ℝ) : ℂ) := by
  by_cases hR : R = 0
  · subst hR
    simp
  have hint_eq : ∀ ω : ℝ,
      Complex.exp (-Complex.I * ω * τ) * (1 / ((a : ℂ) - Complex.I * ω)) =
        ∫ s in Set.Ioi (0 : ℝ),
          Complex.exp (Complex.I * ω * (s - τ)) * (Real.exp (-a * s) : ℂ) := by
    intro ω
    rw [← integral_cexp_mul_exp_Ioi ha ω, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  simp_rw [hint_eq]
  have hswap : ∀ A B : ℝ, A ≤ B →
      (∫ ω in A..B, ∫ s in Set.Ioi (0 : ℝ),
        Complex.exp (Complex.I * ω * (s - τ)) * (Real.exp (-a * s) : ℂ)) =
      ∫ s in Set.Ioi (0 : ℝ), ∫ ω in A..B,
        Complex.exp (Complex.I * ω * (s - τ)) * (Real.exp (-a * s) : ℂ) := by
    intro A B hAB
    simp_rw [intervalIntegral.integral_of_le hAB]
    rw [MeasureTheory.integral_integral_swap]
    have hdom : Integrable
        (Function.uncurry fun (_ : ℝ) (s : ℝ) => Real.exp (-a * s))
        ((volume.restrict (Set.Ioc A B)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
      rw [MeasureTheory.integrable_prod_iff (by fun_prop)]
      refine ⟨Filter.Eventually.of_forall fun _ =>
        integrableOn_exp_mul_Ioi (a := -a) (by linarith) 0, ?_⟩
      have hconst : IntegrableOn (fun _ : ℝ =>
          ∫ s in Set.Ioi (0 : ℝ), ‖Real.exp (-a * s)‖) (Set.Ioc A B) :=
        integrableOn_const (by simp)
      exact hconst
    refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (Filter.Eventually.of_forall fun ⟨ω, s⟩ => ?_)
    dsimp only [Function.uncurry]
    have hexp_eq :
        Complex.exp (Complex.I * ω * (s - τ)) =
          Complex.exp (((ω * (s - τ) : ℝ) : ℂ) * Complex.I) := by
      congr 1
      push_cast
      ring
    rw [norm_mul, hexp_eq, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hinner : ∀ s : ℝ,
      (∫ ω in (-R)..R, Complex.exp (Complex.I * ω * (s - τ)) * (Real.exp (-a * s) : ℂ)) =
        ((Real.exp (-a * s) * ((2 * R) * Real.sinc (R * (s - τ))) : ℝ) : ℂ) := by
    intro s
    have hmul :
        (∫ ω in (-R)..R, Complex.exp (Complex.I * ω * (s - τ)) * (Real.exp (-a * s) : ℂ)) =
          (∫ ω in (-R)..R, Complex.exp (Complex.I * ω * (s - τ))) * (Real.exp (-a * s) : ℂ) :=
      intervalIntegral.integral_mul_const _ _
    have hsinc := integral_cexp_mul_I_interval R (s - τ)
    push_cast at hsinc
    rw [hmul, hsinc]
    push_cast
    ring
  rcases le_total (-R) R with hle | hle
  · rw [hswap (-R) R hle]
    simp_rw [hinner]
    exact _root_.integral_ofReal
  · rw [intervalIntegral.integral_symm, hswap R (-R) hle]
    have hinner' : ∀ s : ℝ,
        (∫ ω in R..(-R), Complex.exp (Complex.I * ω * (s - τ)) * (Real.exp (-a * s) : ℂ)) =
          -((Real.exp (-a * s) * ((2 * R) * Real.sinc (R * (s - τ))) : ℝ) : ℂ) := by
      intro s
      rw [intervalIntegral.integral_symm, hinner s]
    simp_rw [hinner', MeasureTheory.integral_neg]
    rw [neg_neg]
    exact _root_.integral_ofReal

private theorem exists_bound_integral_sinc :
    ∃ M : ℝ, 0 < M ∧ ∀ X : ℝ, 0 ≤ X → |∫ u in (0 : ℝ)..X, Real.sinc u| ≤ M := by
  obtain ⟨X₀, hX₀⟩ :=
    Metric.tendsto_atTop.mp TauCeti.Contour.tendsto_integral_sinc_atTop 1 zero_lt_one
  let B : ℝ := max X₀ 0
  have hcont : Continuous fun X : ℝ => |∫ u in (0 : ℝ)..X, Real.sinc u| :=
    (intervalIntegral.continuous_primitive (Real.continuous_sinc.intervalIntegrable · ·) 0).abs
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max (Real.pi / 2 + 1) (max M₀ 1), by positivity, fun X hX => ?_⟩
  by_cases hXB : X ≤ B
  · have hb := hM₀ X ⟨hX, hXB⟩
    rw [Real.norm_eq_abs, abs_abs] at hb
    exact hb.trans ((le_max_left _ _).trans (le_max_right _ _))
  · push Not at hXB
    have hdist := hX₀ X ((le_max_left X₀ 0).trans hXB.le)
    rw [Real.dist_eq, abs_lt] at hdist
    have habs : |∫ u in (0 : ℝ)..X, Real.sinc u| ≤ Real.pi / 2 + 1 := by
      rw [abs_le]
      constructor <;> linarith [Real.pi_pos]
    exact habs.trans (le_max_left _ _)

private theorem integrableOn_exp_neg_mul_sinc_shift {a R τ : ℝ} (ha : 0 < a) (hR : 0 ≤ R) :
    IntegrableOn (fun s : ℝ => Real.exp (-a * s) * ((2 * R) * Real.sinc (R * (s - τ))))
      (Set.Ioi 0) := by
  have hdom : IntegrableOn (fun s : ℝ => (2 * R) * Real.exp (-a * s)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := -a) (by linarith) 0).const_mul (2 * R)
  refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2 * R)]
  have hsinc : |Real.sinc (R * (s - τ))| ≤ 1 := Real.abs_sinc_le_one _
  calc Real.exp (-a * s) * ((2 * R) * |Real.sinc (R * (s - τ))|)
      ≤ Real.exp (-a * s) * ((2 * R) * 1) := by gcongr
    _ = (2 * R) * Real.exp (-a * s) := by ring

private theorem integral_exp_neg_mul_sinc_shift_Ioi {a R c : ℝ}
    (ha : 0 < a) (hR : 0 < R) (hc : 0 ≤ c) :
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-a * t) * ((2 * R) * Real.sinc (R * (t + c)))) =
      -2 * (∫ u in (0 : ℝ)..(R * c), Real.sinc u) +
        2 * ∫ t in Set.Ioi (0 : ℝ),
          a * Real.exp (-a * t) * (∫ u in (0 : ℝ)..(R * (t + c)), Real.sinc u) := by
  obtain ⟨M, hMpos, hM⟩ := exists_bound_integral_sinc
  let F : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..(R * (t + c)), Real.sinc u
  let G : ℝ → ℝ := fun t => 2 * Real.exp (-a * t) * F t
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (R * Real.sinc (R * (t + c))) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => ∫ u in (0 : ℝ)..x, Real.sinc u)
        (Real.sinc (R * (t + c))) (R * (t + c)) :=
      intervalIntegral.integral_hasDerivAt_right
        (Real.continuous_sinc.intervalIntegrable _ _)
        (Real.continuous_sinc.stronglyMeasurableAtFilter volume (𝓝 (R * (t + c))))
        Real.continuous_sinc.continuousAt
    have h2 : HasDerivAt (fun s : ℝ => R * (s + c)) R t := by
      simpa using ((hasDerivAt_id t).add_const c).const_mul R
    change HasDerivAt ((fun x : ℝ => ∫ u in (0 : ℝ)..x, Real.sinc u) ∘
      fun s : ℝ => R * (s + c)) _ t
    convert h1.comp t h2 using 1
    ring
  have hG_deriv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt G
        (Real.exp (-a * t) * ((2 * R) * Real.sinc (R * (t + c))) -
          2 * (a * Real.exp (-a * t) * F t)) t := by
    intro t _
    have hexp : HasDerivAt (fun s : ℝ => 2 * Real.exp (-a * s))
        (2 * (-a * Real.exp (-a * t))) t := by
      simpa [mul_comm] using (((hasDerivAt_id t).const_mul (-a)).exp).const_mul 2
    convert hexp.mul (hF_deriv t) using 1
    ring
  have hF_cont : Continuous F :=
    (intervalIntegral.continuous_primitive (Real.continuous_sinc.intervalIntegrable · ·) 0).comp
      (by fun_prop)
  have hint1 : IntegrableOn
      (fun t : ℝ => Real.exp (-a * t) * ((2 * R) * Real.sinc (R * (t + c)))) (Set.Ioi 0) := by
    simpa [sub_neg_eq_add] using
      integrableOn_exp_neg_mul_sinc_shift (a := a) (R := R) (τ := -c) ha hR.le
  have hint2 : IntegrableOn (fun t : ℝ => a * Real.exp (-a * t) * F t) (Set.Ioi 0) := by
    have hdom : IntegrableOn (fun t : ℝ => (a * M) * Real.exp (-a * t)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (a := -a) (by linarith) 0).const_mul (a * M)
    refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos ha, abs_of_pos (Real.exp_pos _)]
    calc a * Real.exp (-a * t) * |F t|
        ≤ a * Real.exp (-a * t) * M := by
          gcongr
          exact hM _ (mul_nonneg hR.le (by linarith [ht.out]))
      _ = (a * M) * Real.exp (-a * t) := by ring
  have hlim : Tendsto G atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hdom_lim : Tendsto (fun t : ℝ => (2 * M) * Real.exp (-a * t)) atTop (𝓝 0) := by
      have hneg_lim : Tendsto (fun t : ℝ => -a * t) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha)
      simpa using (Real.tendsto_exp_atBot.comp hneg_lim).const_mul (2 * M)
    refine squeeze_zero_norm' ?_ hdom_lim
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t ht
    have ht0 : 0 ≤ t := ht.out.le
    dsimp [G]
    rw [abs_abs, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (Real.exp_pos _)]
    calc 2 * Real.exp (-a * t) * |F t|
        ≤ 2 * Real.exp (-a * t) * M := by gcongr; exact hM _ (mul_nonneg hR.le (by linarith))
      _ = (2 * M) * Real.exp (-a * t) := by ring
  have hibp := integral_Ioi_of_hasDerivAt_of_tendsto' hG_deriv (hint1.sub (hint2.const_mul 2)) hlim
  rw [integral_sub hint1 (hint2.const_mul 2), MeasureTheory.integral_const_mul] at hibp
  dsimp [G, F] at hibp
  simp only [mul_zero, Real.exp_zero, mul_one, zero_add] at hibp
  linarith

private theorem tendsto_integral_exp_neg_mul_sinc_shift_nonneg {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) :
    Tendsto
      (fun R : ℝ =>
        ∫ t in Set.Ioi (0 : ℝ),
          a * Real.exp (-a * t) * (∫ u in (0 : ℝ)..(R * (t + c)), Real.sinc u))
      atTop (𝓝 (Real.pi / 2)) := by
  obtain ⟨M, hMpos, hM⟩ := exists_bound_integral_sinc
  have hdom_lim :
      Tendsto
        (fun R : ℝ =>
          ∫ t in Set.Ioi (0 : ℝ),
            a * Real.exp (-a * t) * (∫ u in (0 : ℝ)..(R * (t + c)), Real.sinc u))
        atTop (𝓝 (∫ t in Set.Ioi (0 : ℝ), a * Real.exp (-a * t) * (Real.pi / 2))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun t : ℝ => (a * M) * Real.exp (-a * t)) ?_ ?_
      ((integrableOn_exp_mul_Ioi (a := -a) (by linarith) 0).const_mul (a * M)) ?_
    · filter_upwards with R
      have hcont : Continuous fun t : ℝ =>
          a * Real.exp (-a * t) * (∫ u in (0 : ℝ)..(R * (t + c)), Real.sinc u) :=
        (by fun_prop : Continuous fun t : ℝ => a * Real.exp (-a * t)).mul
          ((intervalIntegral.continuous_primitive
            (Real.continuous_sinc.intervalIntegrable · ·) 0).comp (by fun_prop))
      exact hcont.aestronglyMeasurable
    · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with R hR
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos ha, abs_of_pos (Real.exp_pos _)]
      calc a * Real.exp (-a * t) * |∫ u in (0 : ℝ)..(R * (t + c)), Real.sinc u|
          ≤ a * Real.exp (-a * t) * M := by
            gcongr
            exact hM _ (mul_nonneg hR.le (by linarith [ht.out]))
        _ = (a * M) * Real.exp (-a * t) := by ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have htc : 0 < t + c := by linarith [ht.out]
      exact (TauCeti.Contour.tendsto_integral_sinc_atTop.comp
        (tendsto_id.atTop_mul_const htc)).const_mul _
  have hval : (∫ t in Set.Ioi (0 : ℝ), a * Real.exp (-a * t) * (Real.pi / 2)) = Real.pi / 2 := by
    have hrew : (fun t : ℝ => a * Real.exp (-a * t) * (Real.pi / 2)) =
        fun t : ℝ => (a * (Real.pi / 2)) * Real.exp (-a * t) := by ext t; ring
    rw [hrew, MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (a := -a) (by linarith) 0]
    simp only [mul_zero, Real.exp_zero]
    field_simp [ha.ne']
  rwa [hval] at hdom_lim

private theorem tendsto_integral_exp_neg_mul_sinc_shift_pos {a τ : ℝ} (ha : 0 < a) (hτ : 0 < τ) :
    Tendsto
      (fun R : ℝ => ∫ s in Set.Ioi (0 : ℝ), Real.exp (-a * s) * ((2 * R) * Real.sinc (R * (s - τ))))
      atTop (𝓝 (2 * Real.pi * Real.exp (-a * τ))) := by
  obtain ⟨M, hMpos, hM⟩ := exists_bound_integral_sinc
  have hright :
      Tendsto
        (fun R : ℝ => ∫ s in Set.Ioi τ, Real.exp (-a * s) * ((2 * R) * Real.sinc (R * (s - τ))))
        atTop (𝓝 (Real.pi * Real.exp (-a * τ))) := by
    have hrew : ∀ᶠ R : ℝ in atTop,
        (∫ s in Set.Ioi τ, Real.exp (-a * s) * ((2 * R) * Real.sinc (R * (s - τ)))) =
          Real.exp (-a * τ) *
            (2 * ∫ t in Set.Ioi (0 : ℝ),
              a * Real.exp (-a * t) * (∫ u in (0 : ℝ)..(R * (t + 0)), Real.sinc u)) := by
      filter_upwards [Ioi_mem_atTop (0 : ℝ)] with R hR
      have hshift :
          (∫ s in Set.Ioi τ, Real.exp (-a * s) * ((2 * R) * Real.sinc (R * (s - τ)))) =
            ∫ t in Set.Ioi (0 : ℝ),
              Real.exp (-a * (t + τ)) * ((2 * R) * Real.sinc (R * ((t + τ) - τ))) := by
        rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
          ← MeasureTheory.integral_indicator measurableSet_Ioi,
          ← MeasureTheory.integral_add_right_eq_self
            ((Set.Ioi τ).indicator fun s : ℝ =>
              Real.exp (-a * s) * ((2 * R) * Real.sinc (R * (s - τ)))) τ]
        congr 1
        ext t
        by_cases ht : 0 < t
        · have htτ : τ < t + τ := by linarith
          simp [Set.indicator_of_mem, ht, htτ]
        · have htτ : ¬ (τ < t + τ) := by linarith
          simp [Set.indicator_of_notMem, ht, htτ]
      have hfac :
          (∫ t in Set.Ioi (0 : ℝ),
            Real.exp (-a * (t + τ)) * ((2 * R) * Real.sinc (R * ((t + τ) - τ)))) =
          Real.exp (-a * τ) *
            ∫ t in Set.Ioi (0 : ℝ), Real.exp (-a * t) * ((2 * R) * Real.sinc (R * (t + 0))) := by
        rw [← MeasureTheory.integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
        have hexp : Real.exp (-a * (t + τ)) = Real.exp (-a * τ) * Real.exp (-a * t) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp]
        simp only [add_sub_cancel_right, add_zero]
        ring
      rw [hshift, hfac, integral_exp_neg_mul_sinc_shift_Ioi ha hR le_rfl]
      simp
    rw [tendsto_congr' hrew]
    have hlim := ((tendsto_integral_exp_neg_mul_sinc_shift_nonneg ha le_rfl).const_mul 2).const_mul
      (Real.exp (-a * τ))
    convert hlim using 2
    ring
  have hleft :
      Tendsto
        (fun R : ℝ => ∫ s in (0 : ℝ)..τ, Real.exp (-a * s) * ((2 * R) * Real.sinc (R * (s - τ))))
        atTop (𝓝 (Real.pi * Real.exp (-a * τ))) := by
    have hibp : ∀ᶠ R : ℝ in atTop,
        (∫ s in (0 : ℝ)..τ, Real.exp (-a * s) * ((2 * R) * Real.sinc (R * (s - τ)))) =
          2 * (∫ u in (0 : ℝ)..(R * τ), Real.sinc u) -
            2 * ∫ s in (0 : ℝ)..τ,
              a * Real.exp (-a * s) * (∫ u in (0 : ℝ)..(R * (τ - s)), Real.sinc u) := by
      filter_upwards [Ioi_mem_atTop (0 : ℝ)] with R hR
      let H : ℝ → ℝ := fun s => -2 * ∫ u in (0 : ℝ)..(R * (τ - s)), Real.sinc u
      have hH_deriv : ∀ s : ℝ, HasDerivAt H ((2 * R) * Real.sinc (R * (s - τ))) s := by
        intro s
        have h1 : HasDerivAt (fun x : ℝ => ∫ u in (0 : ℝ)..x, Real.sinc u)
            (Real.sinc (R * (τ - s))) (R * (τ - s)) :=
          intervalIntegral.integral_hasDerivAt_right
            (Real.continuous_sinc.intervalIntegrable _ _)
            (Real.continuous_sinc.stronglyMeasurableAtFilter volume (𝓝 (R * (τ - s))))
            Real.continuous_sinc.continuousAt
        have h2 : HasDerivAt (fun x : ℝ => R * (τ - x)) (-R) s := by
          simpa using ((hasDerivAt_const s τ).sub (hasDerivAt_id s)).const_mul R
        change HasDerivAt (fun y : ℝ => -2 * ((fun x : ℝ => ∫ u in (0 : ℝ)..x, Real.sinc u) ∘
          fun x : ℝ => R * (τ - x)) y) _ s
        have hsinc_eq : Real.sinc (R * (τ - s)) = Real.sinc (R * (s - τ)) := by
          rw [show R * (τ - s) = -(R * (s - τ)) by ring, Real.sinc_neg]
        convert (h1.comp s h2).const_mul (-2) using 1
        rw [hsinc_eq]
        ring
      have hprod : ∀ s ∈ Set.uIcc (0 : ℝ) τ,
          HasDerivAt (fun x : ℝ => Real.exp (-a * x) * H x)
            (Real.exp (-a * s) * ((2 * R) * Real.sinc (R * (s - τ))) +
              2 * (a * Real.exp (-a * s) * (∫ u in (0 : ℝ)..(R * (τ - s)), Real.sinc u))) s := by
        intro s _
        have hexp : HasDerivAt (fun x : ℝ => Real.exp (-a * x)) (-a * Real.exp (-a * s)) s := by
          simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-a)).exp
        convert hexp.mul (hH_deriv s) using 1
        dsimp [H]
        ring
      have hH_cont : Continuous H :=
        continuous_const.mul
          ((intervalIntegral.continuous_primitive
            (Real.continuous_sinc.intervalIntegrable · ·) 0).comp (by fun_prop))
      have hint_a : IntervalIntegrable
          (fun s : ℝ => Real.exp (-a * s) * ((2 * R) * Real.sinc (R * (s - τ)))) volume 0 τ :=
        (by fun_prop : Continuous fun s : ℝ =>
          Real.exp (-a * s) * ((2 * R) * Real.sinc (R * (s - τ)))).intervalIntegrable 0 τ
      have hint_b : IntervalIntegrable
          (fun s : ℝ =>
            2 * (a * Real.exp (-a * s) * (∫ u in (0 : ℝ)..(R * (τ - s)), Real.sinc u)))
          volume 0 τ :=
        (by fun_prop : Continuous fun s : ℝ =>
          2 * (a * Real.exp (-a * s) *
            (∫ u in (0 : ℝ)..(R * (τ - s)), Real.sinc u))).intervalIntegrable 0 τ
      have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (hint_a.add hint_b)
      rw [intervalIntegral.integral_add hint_a hint_b, intervalIntegral.integral_const_mul] at heq
      dsimp [H] at heq
      simp only [mul_zero, Real.exp_zero, sub_self, intervalIntegral.integral_same, sub_zero] at heq
      linarith
    rw [tendsto_congr' hibp]
    have hfirst : Tendsto (fun R : ℝ => 2 * ∫ u in (0 : ℝ)..(R * τ), Real.sinc u)
        atTop (𝓝 (2 * (Real.pi / 2))) :=
      (TauCeti.Contour.tendsto_integral_sinc_atTop.comp (tendsto_id.atTop_mul_const hτ)).const_mul 2
    have hsecond :
        Tendsto
          (fun R : ℝ =>
            ∫ s in (0 : ℝ)..τ,
              a * Real.exp (-a * s) * (∫ u in (0 : ℝ)..(R * (τ - s)), Real.sinc u))
          atTop (𝓝 (∫ s in (0 : ℝ)..τ, a * Real.exp (-a * s) * (Real.pi / 2))) := by
      simp_rw [intervalIntegral.integral_of_le hτ.le]
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun _ : ℝ => a * M) ?_ ?_ (integrableOn_const (by simp)) ?_
      · filter_upwards with R
        have hcont : Continuous fun s : ℝ =>
            a * Real.exp (-a * s) * (∫ u in (0 : ℝ)..(R * (τ - s)), Real.sinc u) :=
          (by fun_prop : Continuous fun s : ℝ => a * Real.exp (-a * s)).mul
            ((intervalIntegral.continuous_primitive
              (Real.continuous_sinc.intervalIntegrable · ·) 0).comp (by fun_prop))
        exact hcont.aestronglyMeasurable
      · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with R hR
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hs_pos : 0 ≤ s := hs.1.le
        have hτs : 0 ≤ τ - s := sub_nonneg.mpr hs.2
        have hexp_le : Real.exp (-a * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos ha, abs_of_pos (Real.exp_pos _)]
        calc a * Real.exp (-a * s) * |∫ u in (0 : ℝ)..(R * (τ - s)), Real.sinc u|
            ≤ a * 1 * M := by gcongr; exact hM _ (mul_nonneg hR.le hτs)
          _ = a * M := by ring
      · have hae_ne : ∀ᵐ s ∂(volume.restrict (Set.Ioc (0 : ℝ) τ)), s ∉ ({τ} : Set ℝ) := by
          rw [ae_restrict_iff' measurableSet_Ioc, ae_iff]
          exact measure_mono_null (fun x (hx : ¬ (0 < x ∧ x ≤ τ → x ≠ τ)) => by
            push Not at hx; exact hx.2) (measure_singleton τ)
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_ne] with s hs hne
        have hτs : 0 < τ - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hne)
        exact (TauCeti.Contour.tendsto_integral_sinc_atTop.comp
          (tendsto_id.atTop_mul_const hτs)).const_mul _
    have hval2 : (∫ s in (0 : ℝ)..τ, a * Real.exp (-a * s) * (Real.pi / 2)) =
        (Real.pi / 2) * (1 - Real.exp (-a * τ)) := by
      have hrew2 : (fun s : ℝ => a * Real.exp (-a * s) * (Real.pi / 2)) =
          fun s : ℝ => (Real.pi / 2) * (a * Real.exp (-a * s)) := by ext s; ring
      rw [hrew2, intervalIntegral.integral_const_mul]
      have hd : ∀ s ∈ Set.uIcc (0 : ℝ) τ,
          HasDerivAt (fun x : ℝ => -Real.exp (-a * x)) (a * Real.exp (-a * s)) s := by
        intro s _
        have hexp : HasDerivAt (fun x : ℝ => Real.exp (-a * x)) (-a * Real.exp (-a * s)) s := by
          simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-a)).exp
        convert hexp.neg using 1
        ring
      have hint_exp : IntervalIntegrable (fun x : ℝ => a * Real.exp (-a * x)) volume 0 τ :=
        (by fun_prop : Continuous fun x : ℝ => a * Real.exp (-a * x)).intervalIntegrable 0 τ
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_exp]
      simp only [mul_zero, Real.exp_zero]
      ring
    rw [hval2] at hsecond
    have hsub := hfirst.sub (hsecond.const_mul 2)
    convert hsub using 2
    ring
  have hev_all : ∀ᶠ R : ℝ in atTop,
      (∫ s in Set.Ioi (0 : ℝ), Real.exp (-a * s) * ((2 * R) * Real.sinc (R * (s - τ)))) =
        (∫ s in (0 : ℝ)..τ, Real.exp (-a * s) * ((2 * R) * Real.sinc (R * (s - τ)))) +
          (∫ s in Set.Ioi τ, Real.exp (-a * s) * ((2 * R) * Real.sinc (R * (s - τ)))) := by
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with R hR
    have hint := integrableOn_exp_neg_mul_sinc_shift (a := a) (R := R) (τ := τ) ha hR.le
    have hunion : Set.Ioc (0 : ℝ) τ ∪ Set.Ioi τ = Set.Ioi (0 : ℝ) :=
      Set.Ioc_union_Ioi_eq_Ioi hτ.le
    rw [intervalIntegral.integral_of_le hτ.le, ← hunion,
      MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hτ.le))]
  rw [tendsto_congr' hev_all]
  have hsum := hleft.add hright
  convert hsum using 2
  ring

private theorem tendsto_integral_exp_neg_mul_sinc_shift_neg {a τ : ℝ} (ha : 0 < a) (hτ : τ < 0) :
    Tendsto
      (fun R : ℝ => ∫ s in Set.Ioi (0 : ℝ), Real.exp (-a * s) * ((2 * R) * Real.sinc (R * (s - τ))))
      atTop (𝓝 0) := by
  have hc : 0 < -τ := neg_pos.mpr hτ
  have hev : ∀ᶠ R : ℝ in atTop,
      (∫ s in Set.Ioi (0 : ℝ), Real.exp (-a * s) * ((2 * R) * Real.sinc (R * (s - τ)))) =
        -2 * (∫ u in (0 : ℝ)..(R * (-τ)), Real.sinc u) +
          2 * ∫ t in Set.Ioi (0 : ℝ),
            a * Real.exp (-a * t) * (∫ u in (0 : ℝ)..(R * (t + (-τ))), Real.sinc u) := by
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with R hR
    simpa [sub_eq_add_neg] using integral_exp_neg_mul_sinc_shift_Ioi ha hR hc.le
  rw [tendsto_congr' hev]
  have hfirst : Tendsto (fun R : ℝ => -2 * ∫ u in (0 : ℝ)..(R * (-τ)), Real.sinc u)
      atTop (𝓝 (-2 * (Real.pi / 2))) :=
    (TauCeti.Contour.tendsto_integral_sinc_atTop.comp
      (tendsto_id.atTop_mul_const hc)).const_mul (-2)
  have hsum := hfirst.add ((tendsto_integral_exp_neg_mul_sinc_shift_nonneg ha hc.le).const_mul 2)
  convert hsum using 2
  ring

/-- Symmetric inverse Fourier transform of the damped propagator $(-i\omega + a)^{-1}$ for
$a > 0$ (`eq:1d_corr_time_depen`, `main.tex:905`): converges to $\mathrm{e}^{-a\tau}$ for
$\tau > 0$ and to $0$ for $\tau < 0$ (causal Heaviside factor $\Theta(\tau)$). -/
theorem tendsto_symmetric_invFourier_barePropagator {a : ℝ} (ha : 0 < a) (τ : ℝ) :
    Tendsto
      (fun R : ℝ =>
        (1 / (2 * Real.pi : ℂ)) *
          ∫ ω in (-R)..R, Complex.exp (-Complex.I * ω * τ) * (1 / (-Complex.I * ω + (a : ℂ))))
      atTop
      (𝓝
        (if 0 < τ then ((Real.exp (-a * τ) : ℝ) : ℂ)
        else if τ < 0 then 0 else (1 / 2 : ℂ))) := by
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  have hrew :
      (fun R : ℝ =>
        (1 / (2 * Real.pi : ℂ)) *
          ∫ ω in (-R)..R, Complex.exp (-Complex.I * ω * τ) * (1 / (-Complex.I * ω + (a : ℂ)))) =
      fun R : ℝ =>
        (1 / (2 * Real.pi : ℂ)) *
          ((∫ s in Set.Ioi (0 : ℝ),
            Real.exp (-a * s) * ((2 * R) * Real.sinc (R * (s - τ))) : ℝ) : ℂ) := by
    ext R
    have hsub : ∀ ω : ℝ, -Complex.I * ω + (a : ℂ) = (a : ℂ) - Complex.I * ω := fun ω => by ring
    simp_rw [hsub]
    rw [integral_cexp_mul_inv_sub_I_mul_interval ha R τ]
  rw [hrew]
  rcases lt_trichotomy 0 τ with hpos | rfl | hneg
  · simp only [hpos, ↓reduceIte]
    have hlim := tendsto_const_nhds (x := (1 / (2 * Real.pi : ℂ))).mul
      (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_integral_exp_neg_mul_sinc_shift_pos ha hpos))
    have hval : (1 / (2 * Real.pi : ℂ)) * ((2 * Real.pi * Real.exp (-a * τ) : ℝ) : ℂ) =
        ((Real.exp (-a * τ) : ℝ) : ℂ) := by
      push_cast
      field_simp [hpi]
    rwa [hval] at hlim
  · simp only [lt_irrefl, ↓reduceIte]
    have h0 :
        Tendsto
          (fun R : ℝ => ∫ s in Set.Ioi (0 : ℝ),
            Real.exp (-a * s) * ((2 * R) * Real.sinc (R * (s - 0))))
          atTop (𝓝 Real.pi) := by
      have hev : ∀ᶠ R : ℝ in atTop,
          (∫ s in Set.Ioi (0 : ℝ), Real.exp (-a * s) * ((2 * R) * Real.sinc (R * (s - 0)))) =
            2 * ∫ t in Set.Ioi (0 : ℝ),
              a * Real.exp (-a * t) * (∫ u in (0 : ℝ)..(R * (t + 0)), Real.sinc u) := by
        filter_upwards [Ioi_mem_atTop (0 : ℝ)] with R hR
        simpa using integral_exp_neg_mul_sinc_shift_Ioi ha hR le_rfl
      rw [tendsto_congr' hev]
      have hlim := (tendsto_integral_exp_neg_mul_sinc_shift_nonneg ha le_rfl).const_mul 2
      convert hlim using 2
      ring
    have hlim := tendsto_const_nhds (x := (1 / (2 * Real.pi : ℂ))).mul
      (Complex.continuous_ofReal.continuousAt.tendsto.comp h0)
    have hval : (1 / (2 * Real.pi : ℂ)) * ((Real.pi : ℝ) : ℂ) = (1 / 2 : ℂ) := by
      field_simp [hpi]
    rwa [hval] at hlim
  · have hnot : ¬ (0 < τ) := not_lt.mpr hneg.le
    simp only [hnot, hneg, ↓reduceIte]
    have hlim := tendsto_const_nhds (x := (1 / (2 * Real.pi : ℂ))).mul
      (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_integral_exp_neg_mul_sinc_shift_neg ha hneg))
    have hval : (1 / (2 * Real.pi : ℂ)) * ((0 : ℝ) : ℂ) = 0 := by simp
    rwa [hval] at hlim

end Papers.arxiv_2406_03817

end
