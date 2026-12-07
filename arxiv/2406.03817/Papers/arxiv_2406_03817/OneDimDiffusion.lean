module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziluo Zhang, Shurui Yuan, Shigeyuki Komura,
   "Field Theory of Active Brownian Particles with Dry Friction", arXiv:2406.03817 (v2),
   https://arxiv.org/abs/2406.03817, DOI: https://doi.org/10.1088/1367-2630/ad748e. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2406_03817.Model
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Probability.Gaussian.KibbleSlepian.HermiteIdentities
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality

/-!
# One-Dimensional Diffusion with Dry Friction

Formalizes Section 3 (`sec:1d_diffusion`, Eqs. 10–44) and Appendix A.1 (`app:observables_pure`,
Eqs. 77–79) of Ziluo Zhang, Shurui Yuan, and Shigeyuki Komura, *Field Theory of Active Brownian
Particles with Dry Friction* (`arXiv:2406.03817v2`).

## Main declarations

- `dryFrictionOp1D`, `barePropagator1D`, and `frictionVertex1D`: the 1D dry-friction operator
  $\mathcal{L}_\mu$, bare propagator $G(n,\omega) = (-i\omega + \gamma n + r)^{-1}$, and
  perturbative friction vertex $\Lambda^{m,n}$.
- `frictionVertex1D_eq_hermite_zero`, `frictionVertex1D_zero_left`, and `frictionVertex1D_parity`:
  the closed-form Hermite-zero expression for $\Lambda^{m,n}$, vanishing of $\Lambda^{0,n}$, and
  the parity selection rule $\Lambda^{m,n} = 0$ for odd $m + n$.
- `propagatorOrder1D` and `stationaryOrder1D`: the Dyson propagator recurrence $E_j(n,m,\omega)$ and
  stationary recurrence $E_j(n)$.
- `beta1D`, `hasSum_stationaryOrder1DTrunc2_two`, and `stationaryTimeIndepFactor1DTrunc2`:
  the dimensionless friction parameter $\beta = \sqrt{2/\pi}\,\mu/(\Omega\gamma)$ and the
  second-order geometric series
  $\langle\phi_2\tilde{\phi}_0\rangle_{\le 2} = -\Omega\beta/(2+\beta)$.
- `stationaryPhi20Trunc4`, `effDiffusion1DTrunc4_eq_repaired`, and `source_eq58_counterexample`:
  fourth-order ($n,m \le 4$) resummation and the repaired fourth-order effective diffusion formula.
- `tsum_propagator11Trunc2`, `velocityCorr1DTrunc2`, `effDiffusion1D`, and
  `greenKuboDiffusion_velocityCorr1DTrunc2`: propagator resummation, the 1D velocity-velocity
  correlation function, the Green–Kubo effective diffusion coefficient $\tilde{D}$, its
  zero-friction limit $D$, and its first-order expansion $D(1 - 2\beta)$.

## Source correspondence

- `eq:one_d_FPE` (`main.tex:687`–`695`): `dryFrictionOp1D`
- Bare propagator (`main.tex:745`): `barePropagator1D`
- `eq:1d_action_p` (`main.tex:752`–`772`): `frictionVertex1D`, `frictionVertex1D_eq_hermite_zero`
- `eq:1D_0n_Lambda` (`main.tex:778`–`782`): `frictionVertex1D_zero_left`, `frictionVertex1D_parity`
- `eq:1d_vertices` (`main.tex:790`–`792`): `frictionVertex1D_two_zero`, `frictionVertex1D_one_one`,
  `frictionVertex1D_two_two`
- `eq:one_d_recurrence_time` (`main.tex:815`–`823`): `propagatorOrder1D`
- `eq:one_d_recurs` (`main.tex:860`–`862`): `stationaryOrder1D`
- `eq:1D_time_independent_observable` (`main.tex:882`–`894`): `beta1D`,
  `tsum_stationaryOrder1DTrunc2_two`, `stationaryTimeIndepFactor1DTrunc2`
- `eq:1d_corr_time_depen` (`main.tex:905`): `tsum_propagator11Trunc2`
- `eq:1d_corr_func` (`main.tex:913`): `velocityCorr1DTrunc2`
- `eq:1d_effe_D` (`main.tex:919`): `effDiffusion1D`, `greenKuboDiffusion_velocityCorr1DTrunc2`
- `eq:1d_first_order_correction` (`main.tex:925`): `effDiffusion1D_sub_firstOrder`
- `eq:20_higher_order_3` (`main.tex:1283`): `stationaryPhi20Trunc4`
- `eq:higher_order_effeD` (`main.tex:1292`): `effDiffusion1DTrunc4_eq_repaired`

## Formalization notes

- In `main.tex:772` (`eq:1d_action_p`), the Hermite-zero summation for $\Lambda^{m,n}$ runs up to
  $k = \min(n + 1, m)$ with summand $\mathrm{He}_{n+m-2k}(0)$, which produces a negative Hermite
  index $\mathrm{He}_{-1}(0)$ when $m = n + 1$ and $k = n + 1$ (since $\int \mathrm{sgn}(v)
  \mathrm{e}^{-v^2/2}\mathrm{He}_0(v)\,\mathrm{d}v = 0$); `frictionVertex1D_eq_hermite_zero`
  restricts the summand to $2k \le n + m$.
- In `main.tex:1292` (`eq:higher_order_effeD`), the final term in the 1D fourth-order effective
  diffusion coefficient is written with a minus sign $-\frac{\beta^2}{24}\cdots$; substituting
  `eq:20_higher_order_3` (`main.tex:1283`) with $\Lambda^{2,4} = \sqrt{2/\pi}\,\mu/\Omega^2$ and
  $\Lambda^{4,0} = \frac{1}{6}\sqrt{2/\pi}\,\mu/\Omega^2$ yields $+\frac{\beta^2}{24}\cdots$.
  `effDiffusion1DTrunc4_eq_repaired` establishes the exact identity, and
  `source_eq58_counterexample` exhibits the discrepancy at $\beta = 1, D = 1$
  ($577/3366 \ne 641/3366$).
-/

public section

namespace Papers.arxiv_2406_03817

open MeasureTheory Polynomial Real Filter Topology intervalIntegral Asymptotics

/-! ### 1. 1D Dry-Friction Operator, Bare Propagator, and Friction Vertex -/

/-- One-dimensional dry-friction Fokker–Planck operator
$(\mathcal{L}_\mu f)(v) = \mu \partial_v (\mathrm{regularizedSign}(v)\,f(v))$. -/
noncomputable def dryFrictionOp1D (μ : ℝ) (f : ℝ → ℝ) (v : ℝ) : ℝ :=
  μ * deriv (fun x => regularizedSign x * f x) v

theorem dryFrictionOp1D_def (μ : ℝ) (f : ℝ → ℝ) :
    dryFrictionOp1D μ f = fun v => μ * deriv (fun x => regularizedSign x * f x) v := by
  ext v; simp [dryFrictionOp1D]

@[simp]
theorem dryFrictionOp1D_apply (μ : ℝ) (f : ℝ → ℝ) (v : ℝ) :
    dryFrictionOp1D μ f v = μ * deriv (fun x => regularizedSign x * f x) v := by
  simp [dryFrictionOp1D]

/-- Bare frequency-space propagator $G(n, \omega) = (-i\omega + \gamma n + r)^{-1}$ in 1D. -/
noncomputable def barePropagator1D (γ r : ℝ) (n : ℕ) (ω : ℂ) : ℂ :=
  1 / (-Complex.I * ω + ((γ * (n : ℝ) + r : ℝ) : ℂ))

theorem barePropagator1D_def (γ r : ℝ) (n : ℕ) :
    barePropagator1D γ r n = fun ω => 1 / (-Complex.I * ω + ((γ * (n : ℝ) + r : ℝ) : ℂ)) := by
  ext ω; simp [barePropagator1D]

@[simp]
theorem barePropagator1D_apply (γ r : ℝ) (n : ℕ) (ω : ℂ) :
    barePropagator1D γ r n ω = 1 / (-Complex.I * ω + ((γ * (n : ℝ) + r : ℝ) : ℂ)) := by
  simp [barePropagator1D]

/-- Perturbative dry-friction vertex $\Lambda^{m,n}$ in 1D velocity space:
$\Lambda^{m,n} = \frac{\mu}{\Omega^2}\bigl(2\tilde{u}_m(0)u_n(0) +
\int_{-\infty}^\infty \mathrm{sgn}(v)\tilde{u}_m(v)u_n'(v)\,\mathrm{d}v\bigr)$. -/
noncomputable def frictionVertex1D (μ Ω : ℝ) (m n : ℕ) : ℝ :=
  (μ / Ω ^ 2) * (2 * hermiteLeftEigenfn Ω m 0 * hermiteRightEigenfn Ω n 0 +
    ∫ v : ℝ, regularizedSign v * hermiteLeftEigenfn Ω m v * deriv (hermiteRightEigenfn Ω n) v)

theorem frictionVertex1D_def (μ Ω : ℝ) (m n : ℕ) :
    frictionVertex1D μ Ω m n =
      (μ / Ω ^ 2) * (2 * hermiteLeftEigenfn Ω m 0 * hermiteRightEigenfn Ω n 0 +
        ∫ v : ℝ,
          regularizedSign v * hermiteLeftEigenfn Ω m v * deriv (hermiteRightEigenfn Ω n) v) := by
  simp [frictionVertex1D]

/-! ### 2. Analytic Evaluation and Selection Rules for the 1D Friction Vertex -/

private theorem integrable_regularizedSign_mul_exp_mul_hermite (r : ℕ) :
    Integrable (fun x : ℝ =>
      regularizedSign x * (Real.exp (-(x ^ 2 / 2)) * aeval x (hermite r))) := by
  have hbase := TauCeti.integrable_aeval_mul_gaussian (hermite r)
  refine hbase.norm.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · have hmeas : Measurable regularizedSign := by
      have heq : regularizedSign =
          (Set.Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) -
            (Set.Iio (0 : ℝ)).indicator (fun _ => (1 : ℝ)) := by
        ext x
        rcases lt_trichotomy x 0 with hx | rfl | hx
        · have hnot : x ∉ Set.Ioi (0 : ℝ) := not_lt.mpr hx.le
          simp [regularizedSign_of_neg hx, Set.indicator_of_notMem hnot,
            Set.indicator_of_mem (Set.mem_Iio.mpr hx)]
        · simp
        · have hnot : x ∉ Set.Iio (0 : ℝ) := not_lt.mpr hx.le
          simp [regularizedSign_of_pos hx, Set.indicator_of_mem (Set.mem_Ioi.mpr hx),
            Set.indicator_of_notMem hnot]
      rw [heq]
      exact (measurable_const.indicator measurableSet_Ioi).sub
        (measurable_const.indicator measurableSet_Iio)
    exact hmeas.aestronglyMeasurable.mul
      (hbase.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun _ => mul_comm _ _))
  · rw [Real.norm_eq_abs, abs_mul]
    have hsgn : |regularizedSign x| ≤ 1 := by
      rcases lt_trichotomy x 0 with hx | rfl | hx
      · simp [regularizedSign_of_neg hx]
      · simp
      · simp [regularizedSign_of_pos hx]
    calc |regularizedSign x| * |Real.exp (-(x ^ 2 / 2)) * aeval x (hermite r)|
        ≤ 1 * ‖aeval x (hermite r) * Real.exp (-(x ^ 2 / 2))‖ := by
          gcongr
          rw [Real.norm_eq_abs, mul_comm]
      _ = ‖aeval x (hermite r) * Real.exp (-(x ^ 2 / 2))‖ := one_mul _

private theorem integral_regularizedSign_mul_exp_mul_hermite_succ (r : ℕ) :
    (∫ x : ℝ, regularizedSign x *
      (Real.exp (-(x ^ 2 / 2)) * aeval x (hermite (r + 1)))) =
      2 * aeval (0 : ℝ) (hermite r) := by
  let f : ℝ → ℝ := fun x => Real.exp (-(x ^ 2 / 2)) * aeval x (hermite r)
  let f' : ℝ → ℝ := fun x => -(Real.exp (-(x ^ 2 / 2)) * aeval x (hermite (r + 1)))
  have hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x := hasDerivAt_exp_mul_hermite r
  have hf_int : Integrable f := by
    simpa [f, mul_comm] using TauCeti.integrable_aeval_mul_gaussian (hermite r)
  have hf'_int : Integrable f' := by
    have h := TauCeti.integrable_aeval_mul_gaussian (hermite (r + 1))
    simpa [f', mul_comm] using h.neg
  have hbot : Tendsto f atBot (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := 0)
      (fun x _ => hderiv x) hf'_int.integrableOn hf_int.integrableOn
  have htop : Tendsto f atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
      (fun x _ => hderiv x) hf'_int.integrableOn hf_int.integrableOn
  have hIic : (∫ x in Set.Iic (0 : ℝ),
      regularizedSign x * (Real.exp (-(x ^ 2 / 2)) * aeval x (hermite (r + 1)))) =
      aeval (0 : ℝ) (hermite r) := by
    have hae : (fun x : ℝ =>
        regularizedSign x * (Real.exp (-(x ^ 2 / 2)) * aeval x (hermite (r + 1)))) =ᵐ[
          volume.restrict (Set.Iic (0 : ℝ))] f' := by
      have hae0 : ∀ᵐ x ∂(volume.restrict (Set.Iic (0 : ℝ))), x ∉ ({(0 : ℝ)} : Set ℝ) := by
        rw [ae_restrict_iff' measurableSet_Iic, ae_iff]
        exact measure_mono_null (fun x (hx : ¬ (x ≤ 0 → x ≠ 0)) => by
          push Not at hx; exact hx.2) (measure_singleton 0)
      filter_upwards [ae_restrict_mem measurableSet_Iic, hae0] with x hx hne
      have hxlt : x < 0 := lt_of_le_of_ne hx hne
      simp [regularizedSign_of_neg hxlt, f']
    rw [integral_congr_ae hae,
      integral_Iic_of_hasDerivAt_of_tendsto' (fun x _ => hderiv x) hf'_int.integrableOn hbot]
    simp [f]
  have hIoi : (∫ x in (Set.Iic (0 : ℝ))ᶜ,
      regularizedSign x * (Real.exp (-(x ^ 2 / 2)) * aeval x (hermite (r + 1)))) =
      aeval (0 : ℝ) (hermite r) := by
    rw [Set.compl_Iic]
    have hae : (fun x : ℝ =>
        regularizedSign x * (Real.exp (-(x ^ 2 / 2)) * aeval x (hermite (r + 1)))) =ᵐ[
          volume.restrict (Set.Ioi (0 : ℝ))] fun x => -f' x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      simp [regularizedSign_of_pos hx, f']
    rw [integral_congr_ae hae, MeasureTheory.integral_neg,
      integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hderiv x) hf'_int.integrableOn htop]
    simp [f]
  rw [← integral_add_compl measurableSet_Iic
    (integrable_regularizedSign_mul_exp_mul_hermite (r + 1)), hIic, hIoi]
  ring

private theorem integral_regularizedSign_mul_exp_mul_hermite_zero :
    (∫ x : ℝ, regularizedSign x * (Real.exp (-(x ^ 2 / 2)) * aeval x (hermite 0))) = 0 := by
  have hint := integrable_regularizedSign_mul_exp_mul_hermite 0
  have hIic : (∫ x in Set.Iic (0 : ℝ),
      regularizedSign x * (Real.exp (-(x ^ 2 / 2)) * aeval x (hermite 0))) =
      -(∫ x in Set.Ioi (0 : ℝ), Real.exp (-(x ^ 2 / 2))) := by
    have hae : (fun x : ℝ =>
        regularizedSign x * (Real.exp (-(x ^ 2 / 2)) * aeval x (hermite 0))) =ᵐ[
          volume.restrict (Set.Iic (0 : ℝ))] fun x => -Real.exp (-(x ^ 2 / 2)) := by
      have hae0 : ∀ᵐ x ∂(volume.restrict (Set.Iic (0 : ℝ))), x ∉ ({(0 : ℝ)} : Set ℝ) := by
        rw [ae_restrict_iff' measurableSet_Iic, ae_iff]
        exact measure_mono_null (fun x (hx : ¬ (x ≤ 0 → x ≠ 0)) => by
          push Not at hx; exact hx.2) (measure_singleton 0)
      filter_upwards [ae_restrict_mem measurableSet_Iic, hae0] with x hx hne
      have hxlt : x < 0 := lt_of_le_of_ne hx hne
      simp [regularizedSign_of_neg hxlt]
    have hflip : (∫ x in Set.Iic (0 : ℝ), Real.exp (-(x ^ 2 / 2))) =
        ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(x ^ 2 / 2)) := by
      have hsub : (∫ x in Set.Iic (0 : ℝ), Real.exp (-(x ^ 2 / 2))) =
          ∫ x in Set.Iio (0 : ℝ), Real.exp (-(x ^ 2 / 2)) :=
        MeasureTheory.integral_Iic_eq_integral_Iio
      rw [hsub, ← MeasureTheory.integral_indicator measurableSet_Iio,
        ← MeasureTheory.integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_neg_eq_self]
      congr 1
      ext x
      by_cases hx : x < 0
      · have hnot : -x ∉ Set.Iio (0 : ℝ) := Set.notMem_Iio.mpr (neg_pos.mpr hx).le
        have hnot' : x ∉ Set.Ioi (0 : ℝ) := Set.notMem_Ioi.mpr hx.le
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hnot']
      · push Not at hx
        rcases eq_or_lt_of_le hx with rfl | hpos
        · simp
        · have hmem : -x ∈ Set.Iio (0 : ℝ) := Set.mem_Iio.mpr (neg_lt_zero.mpr hpos)
          have hmem' : x ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr hpos
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
          congr 1
          ring
    rw [integral_congr_ae hae, MeasureTheory.integral_neg, hflip]
  have hIoi : (∫ x in (Set.Iic (0 : ℝ))ᶜ,
      regularizedSign x * (Real.exp (-(x ^ 2 / 2)) * aeval x (hermite 0))) =
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(x ^ 2 / 2)) := by
    rw [Set.compl_Iic]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    simp [regularizedSign_of_pos hx]
  rw [← integral_add_compl measurableSet_Iic hint, hIic, hIoi]
  ring

private theorem regularizedSign_mul_pos {c x : ℝ} (hc : 0 < c) :
    regularizedSign (c * x) = regularizedSign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [regularizedSign_of_neg hx, regularizedSign_of_neg (mul_neg_of_pos_of_neg hc hx)]
  · simp
  · rw [regularizedSign_of_pos hx, regularizedSign_of_pos (mul_pos hc hx)]

private theorem factorial_choose_identity (a b k : ℕ) (hka : k ≤ a) (hkb : k ≤ b) :
    ((a.choose k : ℝ) * (b.choose k : ℝ) * (k.factorial : ℝ)) =
      ((a.factorial * b.factorial : ℝ) /
        (((a - k).factorial * (b - k).factorial * k.factorial : ℝ))) := by
  have ha : (a.choose k : ℝ) = (a.factorial : ℝ) / (k.factorial * (a - k).factorial) := by
    rw [Nat.cast_choose ℝ hka]
  have hb : (b.choose k : ℝ) = (b.factorial : ℝ) / (k.factorial * (b - k).factorial) := by
    rw [Nat.cast_choose ℝ hkb]
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hak : ((a - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hbk : ((b - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [ha, hb]
  field_simp [hk, hak, hbk]

/-- Closed-form Hermite-zero formula for the 1D dry-friction vertex $\Lambda^{m,n}$
(`main.tex:772`, Eq. 23, expanding `eq:1d_action_p`) for all $m, n \in \mathbb{N}$ and $\Omega > 0$
(restricting the Hermite-zero summand to $2k \le n + m$, where $n + 1 + m - 2k \ge 1$). -/
theorem frictionVertex1D_eq_hermite_zero (μ : ℝ) {Ω : ℝ} (hΩ : 0 < Ω) (m n : ℕ) :
    frictionVertex1D μ Ω m n =
      (μ / Ω ^ 2) * (2 / (Real.sqrt (2 * Real.pi) * (m.factorial : ℝ))) *
        (aeval (0 : ℝ) (hermite n) * aeval (0 : ℝ) (hermite m) -
          ∑ k ∈ Finset.range (min (n + 1) m + 1),
            if 2 * k ≤ n + m then
              (((n + 1).factorial * m.factorial : ℝ) /
                (((n + 1 - k).factorial * (m - k).factorial * k.factorial : ℝ))) *
                aeval (0 : ℝ) (hermite (n + m - 2 * k))
            else 0) := by
  have hΩne : Ω ≠ 0 := hΩ.ne'
  let c : ℝ := 1 / (Real.sqrt (2 * Real.pi) * (m.factorial : ℝ))
  have hint_rew :
      (∫ v : ℝ, regularizedSign v * hermiteLeftEigenfn Ω m v *
        deriv (hermiteRightEigenfn Ω n) v) =
      -c * ∫ x : ℝ, regularizedSign x *
        (Real.exp (-(x ^ 2 / 2)) * aeval x (hermite (n + 1)) * aeval x (hermite m)) := by
    have hfn :
        (fun v : ℝ => regularizedSign v * hermiteLeftEigenfn Ω m v *
          deriv (hermiteRightEigenfn Ω n) v) =
        fun v : ℝ => (-Ω⁻¹ * c) * (regularizedSign (v / Ω) *
          (Real.exp (-((v / Ω) ^ 2 / 2)) * aeval (v / Ω) (hermite (n + 1)) *
            aeval (v / Ω) (hermite m))) := by
      ext v
      rw [deriv_hermiteRightEigenfn hΩne n v, hermiteLeftEigenfn_def, hermiteRightEigenfn_def]
      dsimp only
      have hsq : -(v ^ 2 / (2 * Ω ^ 2)) = -((v / Ω) ^ 2 / 2) := by field_simp [hΩne]
      have hsgn : regularizedSign v = regularizedSign (v / Ω) := by
        have hmul : Ω * (v / Ω) = v := mul_div_cancel₀ v hΩne
        conv_lhs => rw [← hmul]
        exact regularizedSign_mul_pos hΩ
      rw [hsq, hsgn]
      dsimp [c]
      ring
    rw [hfn, MeasureTheory.integral_const_mul, Measure.integral_comp_div
      (fun x : ℝ => regularizedSign x *
        (Real.exp (-(x ^ 2 / 2)) * aeval x (hermite (n + 1)) * aeval x (hermite m))) Ω,
      abs_of_pos hΩ]
    simp only [smul_eq_mul]
    field_simp [hΩne]
  have hsum_int :
      (∫ x : ℝ, regularizedSign x *
        (Real.exp (-(x ^ 2 / 2)) * aeval x (hermite (n + 1)) * aeval x (hermite m))) =
      2 * ∑ k ∈ Finset.range (min (n + 1) m + 1),
        if 2 * k ≤ n + m then
          (((n + 1).factorial * m.factorial : ℝ) /
            (((n + 1 - k).factorial * (m - k).factorial * k.factorial : ℝ))) *
            aeval (0 : ℝ) (hermite (n + m - 2 * k))
        else 0 := by
    have hdecomp :
        (fun x : ℝ => regularizedSign x *
          (Real.exp (-(x ^ 2 / 2)) * aeval x (hermite (n + 1)) * aeval x (hermite m))) =
        fun x : ℝ => ∑ k ∈ Finset.range (min (n + 1) m + 1),
          (((n + 1).choose k : ℝ) * (m.choose k : ℝ) * (k.factorial : ℝ)) *
            (regularizedSign x *
              (Real.exp (-(x ^ 2 / 2)) * aeval x (hermite (n + 1 + m - 2 * k)))) := by
      ext x
      have hmul_her : aeval x (hermite (n + 1)) * aeval x (hermite m) =
          ∑ j ∈ Finset.range (min (n + 1) m + 1),
            ((n + 1).choose j : ℝ) * (m.choose j : ℝ) * (j.factorial : ℝ) *
              aeval x (hermite (n + 1 + m - 2 * j)) := by
        simpa [Nat.cast_mul] using
          PaperLib.Polynomial.aeval_hermite_mul_hermite (n + 1) m x
      calc regularizedSign x *
            (Real.exp (-(x ^ 2 / 2)) * aeval x (hermite (n + 1)) * aeval x (hermite m))
          = regularizedSign x * Real.exp (-(x ^ 2 / 2)) *
              (aeval x (hermite (n + 1)) * aeval x (hermite m)) := by ring
        _ = regularizedSign x * Real.exp (-(x ^ 2 / 2)) *
              ∑ j ∈ Finset.range (min (n + 1) m + 1),
                ((n + 1).choose j : ℝ) * (m.choose j : ℝ) * (j.factorial : ℝ) *
                  aeval x (hermite (n + 1 + m - 2 * j)) := by rw [hmul_her]
        _ = ∑ k ∈ Finset.range (min (n + 1) m + 1),
              (((n + 1).choose k : ℝ) * (m.choose k : ℝ) * (k.factorial : ℝ)) *
                (regularizedSign x *
                  (Real.exp (-(x ^ 2 / 2)) * aeval x (hermite (n + 1 + m - 2 * k)))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
    have hsum_fn :
        ∀ s : Finset ℕ,
          Integrable (fun x : ℝ => ∑ k ∈ s,
            (((n + 1).choose k : ℝ) * (m.choose k : ℝ) * (k.factorial : ℝ)) *
              (regularizedSign x *
                (Real.exp (-(x ^ 2 / 2)) * aeval x (hermite (n + 1 + m - 2 * k))))) ∧
          (∫ x : ℝ, ∑ k ∈ s,
            (((n + 1).choose k : ℝ) * (m.choose k : ℝ) * (k.factorial : ℝ)) *
              (regularizedSign x *
                (Real.exp (-(x ^ 2 / 2)) * aeval x (hermite (n + 1 + m - 2 * k))))) =
          ∑ k ∈ s,
            (((n + 1).choose k : ℝ) * (m.choose k : ℝ) * (k.factorial : ℝ)) *
              ∫ x : ℝ, regularizedSign x *
                (Real.exp (-(x ^ 2 / 2)) * aeval x (hermite (n + 1 + m - 2 * k))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        have ha_int : Integrable (fun x : ℝ =>
            (((n + 1).choose a : ℝ) * (m.choose a : ℝ) * (a.factorial : ℝ)) *
              (regularizedSign x *
                (Real.exp (-(x ^ 2 / 2)) * aeval x (hermite (n + 1 + m - 2 * a))))) :=
          (integrable_regularizedSign_mul_exp_mul_hermite _).const_mul _
        refine ⟨ha_int.add ih.1, ?_⟩
        rw [MeasureTheory.integral_add ha_int ih.1, MeasureTheory.integral_const_mul, ih.2]
    rw [hdecomp, (hsum_fn _).2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ min (n + 1) m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hka : k ≤ n + 1 := le_trans hk_le (min_le_left _ _)
    have hkb : k ≤ m := le_trans hk_le (min_le_right _ _)
    by_cases h2k : 2 * k ≤ n + m
    · simp only [h2k, ↓reduceIte]
      have hidx : n + 1 + m - 2 * k = (n + m - 2 * k) + 1 := by omega
      rw [hidx, integral_regularizedSign_mul_exp_mul_hermite_succ (n + m - 2 * k),
        factorial_choose_identity (n + 1) m k hka hkb]
      ring
    · simp only [h2k, ↓reduceIte, mul_zero]
      have hidx0 : n + 1 + m - 2 * k = 0 := by omega
      rw [hidx0, integral_regularizedSign_mul_exp_mul_hermite_zero, mul_zero]
  rw [frictionVertex1D_def, hint_rew, hsum_int, hermiteLeftEigenfn_def, hermiteRightEigenfn_def]
  dsimp only [c]
  simp only [zero_div, zero_pow two_ne_zero, neg_zero, Real.exp_zero, one_mul]
  ring

/-- Vanishing of the 1D friction vertex with outgoing index $0$: $\Lambda^{0,n} = 0$ for all
$n \in \mathbb{N}$ and $\Omega > 0$ (`eq:1D_0n_Lambda`). -/
theorem frictionVertex1D_zero_left (μ : ℝ) {Ω : ℝ} (hΩ : 0 < Ω) (n : ℕ) :
    frictionVertex1D μ Ω 0 n = 0 := by
  rw [frictionVertex1D_eq_hermite_zero μ hΩ 0 n]
  have hn1 : ((n + 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
  simp [hermite_zero, hn1]

private theorem aeval_zero_hermite_eq_zero_of_odd {r : ℕ} (hr : Odd r) :
    aeval (0 : ℝ) (hermite r) = 0 := by
  rw [aeval_def, Polynomial.eval₂_at_zero,
    Polynomial.coeff_hermite_of_odd_add (by simpa using hr)]
  simp

/-- Parity selection rule (`main.tex:782`): $\Lambda^{m,n} = 0$ whenever $m + n$ is odd and
$\Omega > 0$. -/
theorem frictionVertex1D_parity (μ : ℝ) {Ω : ℝ} (hΩ : 0 < Ω) {m n : ℕ} (h : Odd (m + n)) :
    frictionVertex1D μ Ω m n = 0 := by
  rw [frictionVertex1D_eq_hermite_zero μ hΩ m n]
  have hprod : aeval (0 : ℝ) (hermite n) * aeval (0 : ℝ) (hermite m) = 0 := by
    have hpar : Odd m ↔ Even n := Nat.odd_add.mp h
    by_cases hm : Odd m
    · simp [aeval_zero_hermite_eq_zero_of_odd hm]
    · have hn : Odd n := by
        rw [← Nat.not_even_iff_odd]
        exact fun hne => hm (hpar.mpr hne)
      simp [aeval_zero_hermite_eq_zero_of_odd hn]
  have hsum : (∑ k ∈ Finset.range (min (n + 1) m + 1),
      if 2 * k ≤ n + m then
        (((n + 1).factorial * m.factorial : ℝ) /
          (((n + 1 - k).factorial * (m - k).factorial * k.factorial : ℝ))) *
          aeval (0 : ℝ) (hermite (n + m - 2 * k))
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs with h2k
    · have hodd : Odd (n + m - 2 * k) := by
        have hadd : (n + m - 2 * k) + 2 * k = m + n := by omega
        have htot : Odd ((n + m - 2 * k) + 2 * k) := by rwa [hadd]
        rw [Nat.odd_add] at htot
        exact htot.mpr (even_two_mul k)
      simp [aeval_zero_hermite_eq_zero_of_odd hodd]
    · rfl
  rw [hprod, hsum]
  ring

private theorem aeval_zero_hermite_two : aeval (0 : ℝ) (hermite 2) = -1 := by
  simp [hermite_succ]

private theorem aeval_zero_hermite_four : aeval (0 : ℝ) (hermite 4) = 3 := by
  have h3 : hermite 3 = X ^ 3 - C 3 * X := by simp [hermite_succ]; ring
  have h4 : hermite 4 = X * hermite 3 - derivative (hermite 3) := hermite_succ 3
  rw [h4, h3]
  simp [derivative_sub, map_ofNat]

private theorem aeval_zero_hermite_six : aeval (0 : ℝ) (hermite 6) = -15 := by
  have h3 : hermite 3 = X ^ 3 - C 3 * X := by simp [hermite_succ]; ring
  have h4 : hermite 4 = X ^ 4 - C 6 * X ^ 2 + C 3 := by
    rw [hermite_succ 3, h3]; simp [derivative_sub]; ring
  have h5 : hermite 5 = X ^ 5 - C 10 * X ^ 3 + C 15 * X := by
    rw [hermite_succ 4, h4]; simp [derivative_add, derivative_sub]; ring
  have h6 : hermite 6 = X * hermite 5 - derivative (hermite 5) := hermite_succ 5
  rw [h6, h5]
  simp [derivative_add, derivative_sub, map_ofNat]

private theorem aeval_zero_hermite_eight : aeval (0 : ℝ) (hermite 8) = 105 := by
  have h3 : hermite 3 = X ^ 3 - C 3 * X := by simp [hermite_succ]; ring
  have h4 : hermite 4 = X ^ 4 - C 6 * X ^ 2 + C 3 := by
    rw [hermite_succ 3, h3]; simp [derivative_sub]; ring
  have h5 : hermite 5 = X ^ 5 - C 10 * X ^ 3 + C 15 * X := by
    rw [hermite_succ 4, h4]; simp [derivative_add, derivative_sub]; ring
  have h6 : hermite 6 = X ^ 6 - C 15 * X ^ 4 + C 45 * X ^ 2 - C 15 := by
    rw [hermite_succ 5, h5]; simp [derivative_add, derivative_sub]; ring
  have h7 : hermite 7 = X ^ 7 - C 21 * X ^ 5 + C 105 * X ^ 3 - C 105 * X := by
    rw [hermite_succ 6, h6]; simp [derivative_add, derivative_sub]; ring
  have h8 : hermite 8 = X * hermite 7 - derivative (hermite 7) := hermite_succ 7
  rw [h8, h7]
  simp [derivative_add, derivative_sub, map_ofNat]

private theorem two_div_sqrt_two_pi :
    2 / Real.sqrt (2 * Real.pi) = Real.sqrt (2 / Real.pi) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : Real.sqrt (2 * Real.pi) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (mul_pos two_pos hpi)
  rw [Real.sqrt_div (by positivity), eq_div_iff (Real.sqrt_ne_zero'.mpr hpi),
    div_mul_eq_mul_div, div_eq_iff h2pi, Real.sqrt_mul (by positivity)]
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by positivity)
  calc 2 * Real.sqrt Real.pi
      = (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt Real.pi := by rw [hsq2]
    _ = Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt Real.pi) := by ring

/-- Explicit value $\Lambda^{2,0} = -\sqrt{2/\pi}\,\mu/\Omega^2$ (`eq:1d_vertices`). -/
theorem frictionVertex1D_two_zero (μ : ℝ) {Ω : ℝ} (hΩ : 0 < Ω) :
    frictionVertex1D μ Ω 2 0 = -Real.sqrt (2 / Real.pi) * (μ / Ω ^ 2) := by
  rw [frictionVertex1D_eq_hermite_zero μ hΩ 2 0]
  have hmin : min (0 + 1) 2 + 1 = 2 := by decide
  rw [hmin, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  have hsq : Real.sqrt (2 * Real.pi) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (mul_pos two_pos Real.pi_pos)
  rw [← two_div_sqrt_two_pi]
  norm_num [Nat.factorial, hermite_zero, aeval_zero_hermite_two]
  field_simp [hsq]

/-- Explicit value $\Lambda^{1,1} = -\sqrt{2/\pi}\,\mu/\Omega^2$ (`eq:1d_vertices`). -/
theorem frictionVertex1D_one_one (μ : ℝ) {Ω : ℝ} (hΩ : 0 < Ω) :
    frictionVertex1D μ Ω 1 1 = -Real.sqrt (2 / Real.pi) * (μ / Ω ^ 2) := by
  rw [frictionVertex1D_eq_hermite_zero μ hΩ 1 1]
  have hmin : min (1 + 1) 1 + 1 = 2 := by decide
  have h1 : aeval (0 : ℝ) (hermite 1) = 0 := aeval_zero_hermite_eq_zero_of_odd odd_one
  rw [hmin, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    ← two_div_sqrt_two_pi]
  norm_num [Nat.factorial, hermite_zero, h1, aeval_zero_hermite_two]
  ring

/-- Explicit value $\Lambda^{2,2} = -\sqrt{2/\pi}\,\mu/\Omega^2$ (`eq:1d_vertices`). -/
theorem frictionVertex1D_two_two (μ : ℝ) {Ω : ℝ} (hΩ : 0 < Ω) :
    frictionVertex1D μ Ω 2 2 = -Real.sqrt (2 / Real.pi) * (μ / Ω ^ 2) := by
  rw [frictionVertex1D_eq_hermite_zero μ hΩ 2 2]
  have hmin : min (2 + 1) 2 + 1 = 3 := by decide
  rw [hmin, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty]
  have hsq : Real.sqrt (2 * Real.pi) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (mul_pos two_pos Real.pi_pos)
  rw [← two_div_sqrt_two_pi]
  norm_num [Nat.factorial, hermite_zero, map_ofNat, aeval_zero_hermite_two,
    aeval_zero_hermite_four]
  field_simp [hsq]

/-- Explicit value $\Lambda^{4,0} = \frac{1}{6}\sqrt{2/\pi}\,\mu/\Omega^2$ (App. A.1). -/
theorem frictionVertex1D_four_zero (μ : ℝ) {Ω : ℝ} (hΩ : 0 < Ω) :
    frictionVertex1D μ Ω 4 0 = (1 / 6) * Real.sqrt (2 / Real.pi) * (μ / Ω ^ 2) := by
  rw [frictionVertex1D_eq_hermite_zero μ hΩ 4 0]
  have hmin : min (0 + 1) 4 + 1 = 2 := by decide
  rw [hmin, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  have hsq : Real.sqrt (2 * Real.pi) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (mul_pos two_pos Real.pi_pos)
  rw [← two_div_sqrt_two_pi]
  norm_num [Nat.factorial, hermite_zero, aeval_zero_hermite_two, aeval_zero_hermite_four]
  field_simp [hsq]
  ring

/-- Explicit value $\Lambda^{2,4} = \sqrt{2/\pi}\,\mu/\Omega^2$ (App. A.1). -/
theorem frictionVertex1D_two_four (μ : ℝ) {Ω : ℝ} (hΩ : 0 < Ω) :
    frictionVertex1D μ Ω 2 4 = Real.sqrt (2 / Real.pi) * (μ / Ω ^ 2) := by
  rw [frictionVertex1D_eq_hermite_zero μ hΩ 2 4]
  have hmin : min (4 + 1) 2 + 1 = 3 := by decide
  rw [hmin, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty]
  have hsq : Real.sqrt (2 * Real.pi) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (mul_pos two_pos Real.pi_pos)
  rw [← two_div_sqrt_two_pi]
  norm_num [Nat.factorial, map_ofNat, aeval_zero_hermite_two, aeval_zero_hermite_four,
    aeval_zero_hermite_six]
  field_simp [hsq]

/-- Explicit value $\Lambda^{4,2} = -\frac{1}{2}\sqrt{2/\pi}\,\mu/\Omega^2$ (App. A.1). -/
theorem frictionVertex1D_four_two (μ : ℝ) {Ω : ℝ} (hΩ : 0 < Ω) :
    frictionVertex1D μ Ω 4 2 = -(1 / 2) * Real.sqrt (2 / Real.pi) * (μ / Ω ^ 2) := by
  rw [frictionVertex1D_eq_hermite_zero μ hΩ 4 2]
  have hmin : min (2 + 1) 4 + 1 = 4 := by decide
  rw [hmin, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  have hsq : Real.sqrt (2 * Real.pi) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (mul_pos two_pos Real.pi_pos)
  rw [← two_div_sqrt_two_pi]
  norm_num [Nat.factorial, hermite_zero, map_ofNat, aeval_zero_hermite_two,
    aeval_zero_hermite_four, aeval_zero_hermite_six]
  field_simp [hsq]
  ring

/-- Explicit value $\Lambda^{4,4} = -\frac{3}{2}\sqrt{2/\pi}\,\mu/\Omega^2$ (App. A.1). -/
theorem frictionVertex1D_four_four (μ : ℝ) {Ω : ℝ} (hΩ : 0 < Ω) :
    frictionVertex1D μ Ω 4 4 = -(3 / 2) * Real.sqrt (2 / Real.pi) * (μ / Ω ^ 2) := by
  rw [frictionVertex1D_eq_hermite_zero μ hΩ 4 4]
  have hmin : min (4 + 1) 4 + 1 = 5 := by decide
  rw [hmin, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  have hsq : Real.sqrt (2 * Real.pi) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (mul_pos two_pos Real.pi_pos)
  rw [← two_div_sqrt_two_pi]
  norm_num [Nat.factorial, hermite_zero, map_ofNat, aeval_zero_hermite_two,
    aeval_zero_hermite_four, aeval_zero_hermite_six, aeval_zero_hermite_eight]
  field_simp [hsq]
  ring

/-! ### 3. Dyson Propagator Recurrence and Stationary Recurrence -/

/-- Perturbative propagator order $E_j(n, m, \omega)$ (`eq:one_d_recurrence_time`, Eqs. 29–30):
$E_0(n, m, \omega) = \Omega \delta_{n,m} G(n,\omega)$ and
$E_{j+1}(n, m, \omega) = \Omega G(n,\omega) \sum_{q=0}^\infty \Lambda^{n,q} E_j(q, m, \omega)$. -/
noncomputable def propagatorOrder1D (μ Ω γ r : ℝ) : ℕ → ℕ → ℕ → ℂ → ℂ
  | 0, n, m, ω => if n = m then (Ω : ℂ) * barePropagator1D γ r n ω else 0
  | j + 1, n, m, ω =>
    (Ω : ℂ) * barePropagator1D γ r n ω *
      ∑' q : ℕ, (frictionVertex1D μ Ω n q : ℂ) * propagatorOrder1D μ Ω γ r j q m ω

@[simp]
theorem propagatorOrder1D_zero (μ Ω γ r : ℝ) (n m : ℕ) (ω : ℂ) :
    propagatorOrder1D μ Ω γ r 0 n m ω =
      if n = m then (Ω : ℂ) * barePropagator1D γ r n ω else 0 := by
  simp [propagatorOrder1D]

theorem propagatorOrder1D_succ (μ Ω γ r : ℝ) (j n m : ℕ) (ω : ℂ) :
    propagatorOrder1D μ Ω γ r (j + 1) n m ω =
      (Ω : ℂ) * barePropagator1D γ r n ω *
        ∑' q : ℕ, (frictionVertex1D μ Ω n q : ℂ) * propagatorOrder1D μ Ω γ r j q m ω := by
  simp [propagatorOrder1D]

/-- First-order propagator $E_1(n, m, \omega) = \Omega^2 G(n,\omega) \Lambda^{n,m} G(m,\omega)$
(Eq. 29b). -/
theorem propagatorOrder1D_one (μ Ω γ r : ℝ) (n m : ℕ) (ω : ℂ) :
    propagatorOrder1D μ Ω γ r 1 n m ω =
      (Ω : ℂ) ^ 2 * barePropagator1D γ r n ω *
        (frictionVertex1D μ Ω n m : ℂ) * barePropagator1D γ r m ω := by
  rw [propagatorOrder1D_succ]
  have hterm : (fun q : ℕ =>
      (frictionVertex1D μ Ω n q : ℂ) * propagatorOrder1D μ Ω γ r 0 q m ω) =
      fun q : ℕ => if q = m then
        (frictionVertex1D μ Ω n m : ℂ) * ((Ω : ℂ) * barePropagator1D γ r m ω) else 0 := by
    ext q
    by_cases hqm : q = m
    · subst hqm; simp
    · simp [hqm]
  rw [hterm, tsum_ite_eq]
  ring

/-- Every higher-order propagator with outgoing index $0$ vanishes: $E_{j+1}(0, m, \omega) = 0$
for $\Omega > 0$. -/
theorem propagatorOrder1D_zero_left (μ : ℝ) {Ω : ℝ} (hΩ : 0 < Ω) (γ r : ℝ) (j m : ℕ) (ω : ℂ) :
    propagatorOrder1D μ Ω γ r (j + 1) 0 m ω = 0 := by
  rw [propagatorOrder1D_succ]
  simp [frictionVertex1D_zero_left μ hΩ]

/-- Parity conservation for all propagator orders: $E_j(n, m, \omega) = 0$ whenever $n + m$ is
odd and $\Omega > 0$. -/
theorem propagatorOrder1D_parity (μ : ℝ) {Ω : ℝ} (hΩ : 0 < Ω) (γ r : ℝ) :
    ∀ (j n m : ℕ) (ω : ℂ), Odd (n + m) → propagatorOrder1D μ Ω γ r j n m ω = 0
  | 0, n, m, ω, hnm => by
    rw [propagatorOrder1D_zero]
    have hne : n ≠ m := by
      rintro rfl
      rw [← two_mul] at hnm
      exact (Nat.not_odd_iff_even.mpr (even_two_mul n)) hnm
    simp [hne]
  | j + 1, n, m, ω, hnm => by
    rw [propagatorOrder1D_succ]
    have hsum : (∑' q : ℕ,
        (frictionVertex1D μ Ω n q : ℂ) * propagatorOrder1D μ Ω γ r j q m ω) = 0 := by
      have hfn : (fun q : ℕ =>
          (frictionVertex1D μ Ω n q : ℂ) * propagatorOrder1D μ Ω γ r j q m ω) =
          fun _ => (0 : ℂ) := by
        ext q
        by_cases hnq : Odd (n + q)
        · simp [frictionVertex1D_parity μ hΩ hnq]
        · have hqm : Odd (q + m) := by
            rw [Nat.not_odd_iff_even, Nat.even_add] at hnq
            rw [Nat.odd_add] at hnm ⊢
            exact ⟨fun hq =>
                hnm.mp (Nat.not_even_iff_odd.mp (mt hnq.mp (Nat.not_even_iff_odd.mpr hq))),
              fun hm => by
                rw [← Nat.not_even_iff_odd]
                exact fun hq => (Nat.not_odd_iff_even.mpr (hnq.mpr hq)) (hnm.mpr hm)⟩
          simp [propagatorOrder1D_parity μ hΩ γ r j q m ω hqm]
      rw [hfn, tsum_zero]
    rw [hsum, mul_zero]

/-- Stationary perturbative amplitude $E_j(n)$ (`eq:one_d_recurs`, Eqs. 35a–35c):
$E_0(n) = \Omega \delta_{n,0}$, $E_1(n) = \Lambda^{n,0} \Omega^2 / (n\gamma)$, and
$E_{j+2}(n) = \sum_{q=1}^\infty (\Lambda^{n,q} \Omega / (n\gamma)) E_{j+1}(q)$. -/
noncomputable def stationaryOrder1D (μ Ω γ : ℝ) : ℕ → ℕ → ℝ
  | 0, n => if n = 0 then Ω else 0
  | 1, n => (frictionVertex1D μ Ω n 0 * Ω ^ 2) / ((n : ℝ) * γ)
  | j + 2, n =>
    ∑' q : ℕ,
      ((frictionVertex1D μ Ω n (q + 1) * Ω) / ((n : ℝ) * γ)) *
        stationaryOrder1D μ Ω γ (j + 1) (q + 1)

@[simp]
theorem stationaryOrder1D_zero (μ Ω γ : ℝ) (n : ℕ) :
    stationaryOrder1D μ Ω γ 0 n = if n = 0 then Ω else 0 := by
  simp [stationaryOrder1D]

theorem stationaryOrder1D_one (μ Ω γ : ℝ) (n : ℕ) :
    stationaryOrder1D μ Ω γ 1 n = (frictionVertex1D μ Ω n 0 * Ω ^ 2) / ((n : ℝ) * γ) := by
  simp [stationaryOrder1D]

theorem stationaryOrder1D_succ_succ (μ Ω γ : ℝ) (j n : ℕ) :
    stationaryOrder1D μ Ω γ (j + 2) n =
      ∑' q : ℕ,
        ((frictionVertex1D μ Ω n (q + 1) * Ω) / ((n : ℝ) * γ)) *
          stationaryOrder1D μ Ω γ (j + 1) (q + 1) := by
  simp [stationaryOrder1D]

/-- Second-order ($n, q \le 2$) truncated stationary amplitude $E_j^{\le 2}(n)$. -/
noncomputable def stationaryOrder1DTrunc2 (μ Ω γ : ℝ) : ℕ → ℕ → ℝ
  | 0, n => if n = 0 then Ω else 0
  | 1, n => if n ≤ 2 then (frictionVertex1D μ Ω n 0 * Ω ^ 2) / ((n : ℝ) * γ) else 0
  | j + 2, n =>
    if n ≤ 2 then
      ∑ q ∈ Finset.Icc 1 2,
        ((frictionVertex1D μ Ω n q * Ω) / ((n : ℝ) * γ)) *
          stationaryOrder1DTrunc2 μ Ω γ (j + 1) q
    else 0

/-! ### 4. Dimensionless Parameter $\beta$, Geometric Series, and Fourth-Order Observables -/

/-- Dimensionless 1D dry-friction parameter $\beta = \sqrt{2/\pi}\,\mu/(\Omega\gamma)$
(`eq:1d_dimensionless_para`, Eq. 39). -/
noncomputable def beta1D (μ Ω γ : ℝ) : ℝ :=
  Real.sqrt (2 / Real.pi) * (μ / (Ω * γ))

theorem beta1D_def (μ Ω γ : ℝ) :
    beta1D μ Ω γ = Real.sqrt (2 / Real.pi) * (μ / (Ω * γ)) := by
  simp [beta1D]

@[simp]
theorem beta1D_apply (μ Ω γ : ℝ) :
    beta1D μ Ω γ = Real.sqrt (2 / Real.pi) * (μ / (Ω * γ)) := by
  simp [beta1D]

private theorem vertex_mul_omega_div_gamma_two_zero (μ : ℝ) {Ω γ : ℝ} (hΩ : 0 < Ω) (hγ : γ ≠ 0) :
    (frictionVertex1D μ Ω 2 0 * Ω) / (2 * γ) = -(beta1D μ Ω γ / 2) := by
  rw [frictionVertex1D_two_zero μ hΩ, beta1D]
  have hΩne : Ω ≠ 0 := hΩ.ne'
  field_simp [hΩne, hγ]

private theorem vertex_mul_omega_div_gamma_two_two (μ : ℝ) {Ω γ : ℝ} (hΩ : 0 < Ω) (hγ : γ ≠ 0) :
    (frictionVertex1D μ Ω 2 2 * Ω) / (2 * γ) = -(beta1D μ Ω γ / 2) := by
  rw [frictionVertex1D_two_two μ hΩ, beta1D]
  have hΩne : Ω ≠ 0 := hΩ.ne'
  field_simp [hΩne, hγ]

private theorem vertex_mul_omega_div_gamma_two_four (μ : ℝ) {Ω γ : ℝ} (hΩ : 0 < Ω) (hγ : γ ≠ 0) :
    (frictionVertex1D μ Ω 2 4 * Ω) / (2 * γ) = beta1D μ Ω γ / 2 := by
  rw [frictionVertex1D_two_four μ hΩ, beta1D]
  have hΩne : Ω ≠ 0 := hΩ.ne'
  field_simp [hΩne, hγ]

private theorem vertex_mul_omega_div_gamma_four_two (μ : ℝ) {Ω γ : ℝ} (hΩ : 0 < Ω) (hγ : γ ≠ 0) :
    (frictionVertex1D μ Ω 4 2 * Ω) / (4 * γ) = -(beta1D μ Ω γ / 8) := by
  rw [frictionVertex1D_four_two μ hΩ, beta1D]
  have hΩne : Ω ≠ 0 := hΩ.ne'
  field_simp [hΩne, hγ]
  ring

private theorem vertex_mul_omega_div_gamma_four_four (μ : ℝ) {Ω γ : ℝ} (hΩ : 0 < Ω) (hγ : γ ≠ 0) :
    (frictionVertex1D μ Ω 4 4 * Ω) / (4 * γ) = -(3 * beta1D μ Ω γ / 8) := by
  rw [frictionVertex1D_four_four μ hΩ, beta1D]
  have hΩne : Ω ≠ 0 := hΩ.ne'
  field_simp [hΩne, hγ]
  ring

private theorem vertex_mul_omega_div_gamma_four_zero (μ : ℝ) {Ω γ : ℝ} (hΩ : 0 < Ω) (hγ : γ ≠ 0) :
    (frictionVertex1D μ Ω 4 0 * Ω) / (4 * γ) = beta1D μ Ω γ / 24 := by
  rw [frictionVertex1D_four_zero μ hΩ, beta1D]
  have hΩne : Ω ≠ 0 := hΩ.ne'
  field_simp [hΩne, hγ]
  ring

theorem stationaryOrder1DTrunc2_one (μ : ℝ) {Ω : ℝ} (hΩ : 0 < Ω) (γ : ℝ) :
    ∀ j : ℕ, stationaryOrder1DTrunc2 μ Ω γ j 1 = 0
  | 0 => by simp [stationaryOrder1DTrunc2]
  | 1 => by
    simp [stationaryOrder1DTrunc2, frictionVertex1D_parity μ hΩ (by decide : Odd (1 + 0))]
  | j + 2 => by
    have hsum : Finset.Icc 1 2 = {1, 2} := by decide
    simp only [stationaryOrder1DTrunc2, Nat.one_le_ofNat, ↓reduceIte, hsum,
      Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true, Finset.sum_insert,
      Finset.sum_singleton]
    rw [frictionVertex1D_parity μ hΩ (by decide : Odd (1 + 2)),
      stationaryOrder1DTrunc2_one μ hΩ γ (j + 1)]
    ring

theorem stationaryOrder1DTrunc2_two_succ (μ : ℝ) {Ω γ : ℝ} (hΩ : 0 < Ω) (hγ : γ ≠ 0) :
    ∀ k : ℕ, stationaryOrder1DTrunc2 μ Ω γ (k + 1) 2 = Ω * (-(beta1D μ Ω γ / 2)) ^ (k + 1)
  | 0 => by
    simp only [stationaryOrder1DTrunc2, Nat.le_refl, ↓reduceIte, Nat.cast_ofNat]
    have h20 : (frictionVertex1D μ Ω 2 0 * Ω ^ 2) / (2 * γ) =
        Ω * ((frictionVertex1D μ Ω 2 0 * Ω) / (2 * γ)) := by ring
    rw [h20, vertex_mul_omega_div_gamma_two_zero μ hΩ hγ, pow_one]
  | k + 1 => by
    have hsum : Finset.Icc 1 2 = {1, 2} := by decide
    simp only [stationaryOrder1DTrunc2, Nat.le_refl, ↓reduceIte, hsum,
      Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true, Finset.sum_insert,
      Finset.sum_singleton, Nat.cast_ofNat]
    rw [stationaryOrder1DTrunc2_one μ hΩ γ (k + 1),
      stationaryOrder1DTrunc2_two_succ μ hΩ hγ k,
      vertex_mul_omega_div_gamma_two_two μ hΩ hγ]
    ring

/-- Geometric series `HasSum` for $\langle \phi_2 \tilde{\phi}_0 \rangle_{\le 2} =
\sum_{j=0}^\infty E_j^{\le 2}(2) = -\Omega \beta / (2 + \beta)$ for $|\beta| < 2$
(`eq:one_d_field_20`, `eq:one_d_phi20`). -/
theorem hasSum_stationaryOrder1DTrunc2_two (μ : ℝ) {Ω γ : ℝ} (hΩ : 0 < Ω) (hγ : γ ≠ 0)
    (hβ : |beta1D μ Ω γ| < 2) :
    HasSum (fun j : ℕ => stationaryOrder1DTrunc2 μ Ω γ j 2)
      (-Ω * beta1D μ Ω γ / (2 + beta1D μ Ω γ)) := by
  let r : ℝ := -(beta1D μ Ω γ / 2)
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hgeom : HasSum (fun k : ℕ => Ω * r * r ^ k) ((Ω * r) * (1 - r)⁻¹) :=
    (hasSum_geometric_of_norm_lt_one hr).mul_left (Ω * r)
  have hval : (Ω * r) * (1 - r)⁻¹ = -Ω * beta1D μ Ω γ / (2 + beta1D μ Ω γ) := by
    have h2β : 2 + beta1D μ Ω γ ≠ 0 := by
      have hlo : -2 < beta1D μ Ω γ := (abs_lt.mp hβ).1
      linarith
    have h1mr : 1 - r = (2 + beta1D μ Ω γ) / 2 := by
      dsimp [r]
      ring
    rw [h1mr]
    dsimp [r]
    field_simp [h2β]
  rw [hval] at hgeom
  have hshift :
      HasSum (fun j : ℕ => stationaryOrder1DTrunc2 μ Ω γ (j + 1) 2)
        (-Ω * beta1D μ Ω γ / (2 + beta1D μ Ω γ)) := by
    refine hgeom.congr_fun fun k => ?_
    rw [stationaryOrder1DTrunc2_two_succ μ hΩ hγ k, pow_succ']
    dsimp [r]
    ring
  have h0 : stationaryOrder1DTrunc2 μ Ω γ 0 2 = 0 := by simp [stationaryOrder1DTrunc2]
  have hshift' :
      HasSum (fun j : ℕ => stationaryOrder1DTrunc2 μ Ω γ (j + 1) 2)
        ((-Ω * beta1D μ Ω γ / (2 + beta1D μ Ω γ)) -
          ∑ i ∈ Finset.range 1, stationaryOrder1DTrunc2 μ Ω γ i 2) := by
    rw [Finset.sum_range_one, h0, sub_zero]
    exact hshift
  exact (hasSum_nat_add_iff' 1).mp hshift'

/-- Infinite sum evaluation $\sum_{j=0}^\infty E_j^{\le 2}(2) = -\Omega\beta / (2 + \beta)$
(`eq:one_d_field_20`, `eq:one_d_phi20`). -/
theorem tsum_stationaryOrder1DTrunc2_two (μ : ℝ) {Ω γ : ℝ} (hΩ : 0 < Ω) (hγ : γ ≠ 0)
    (hβ : |beta1D μ Ω γ| < 2) :
    (∑' j : ℕ, stationaryOrder1DTrunc2 μ Ω γ j 2) =
      -Ω * beta1D μ Ω γ / (2 + beta1D μ Ω γ) :=
  (hasSum_stationaryOrder1DTrunc2_two μ hΩ hγ hβ).tsum_eq

/-- Time-independent prefactor identity (`eq:1d_corr_time_indepen`, Eq. 40):
$2\langle\phi_2\tilde{\phi}_0\rangle_{\le 2} + \langle\phi_0\tilde{\phi}_0\rangle =
2(-\Omega\beta/(2+\beta)) + \Omega = \Omega(1 - \beta/(1 + \beta/2))$. -/
theorem stationaryTimeIndepFactor1DTrunc2 (Ω β : ℝ) (hβ : 2 + β ≠ 0) :
    2 * (-Ω * β / (2 + β)) + Ω = Ω * (1 - β / (1 + β / 2)) := by
  have h1 : 1 + β / 2 ≠ 0 := by
    intro h0
    apply hβ
    linarith
  field_simp [hβ, h1]
  ring

/-- Fourth-order ($n, m \le 4$) diagrammatic resummation for $\langle\phi_2\tilde{\phi}_0\rangle$
(`eq:20_higher_order_3`, `main.tex:1283`). -/
noncomputable def stationaryPhi20Trunc4 (μ Ω γ : ℝ) : ℝ :=
  let a20 := frictionVertex1D μ Ω 2 0 * Ω / (2 * γ)
  let a22 := frictionVertex1D μ Ω 2 2 * Ω / (2 * γ)
  let a24 := frictionVertex1D μ Ω 2 4 * Ω / (2 * γ)
  let a42 := frictionVertex1D μ Ω 4 2 * Ω / (4 * γ)
  let a44 := frictionVertex1D μ Ω 4 4 * Ω / (4 * γ)
  let a40 := frictionVertex1D μ Ω 4 0 * Ω / (4 * γ)
  let loop24 := a24 * a42
  Ω * a20 * (1 / (1 - a22)) * (1 + (loop24 / (1 - loop24)) * (1 / (1 - a44))) +
    Ω * (a24 * a40) * (1 / (1 - a22)) * (1 / (1 - loop24)) * (1 / (1 - a44))

theorem stationaryPhi20Trunc4_def (μ Ω γ : ℝ) :
    stationaryPhi20Trunc4 μ Ω γ =
      let a20 := frictionVertex1D μ Ω 2 0 * Ω / (2 * γ)
      let a22 := frictionVertex1D μ Ω 2 2 * Ω / (2 * γ)
      let a24 := frictionVertex1D μ Ω 2 4 * Ω / (2 * γ)
      let a42 := frictionVertex1D μ Ω 4 2 * Ω / (4 * γ)
      let a44 := frictionVertex1D μ Ω 4 4 * Ω / (4 * γ)
      let a40 := frictionVertex1D μ Ω 4 0 * Ω / (4 * γ)
      let loop24 := a24 * a42
      Ω * a20 * (1 / (1 - a22)) * (1 + (loop24 / (1 - loop24)) * (1 / (1 - a44))) +
        Ω * (a24 * a40) * (1 / (1 - a22)) * (1 / (1 - loop24)) * (1 / (1 - a44)) := by
  rfl

/-- Fourth-order effective diffusion expression obtained from `stationaryPhi20Trunc4`
(`eq:higher_order_effeD`, `main.tex:1292`). -/
noncomputable def effDiffusion1DTrunc4 (D μ Ω γ : ℝ) : ℝ :=
  (D / (1 + beta1D μ Ω γ)) * (1 + (2 / Ω) * stationaryPhi20Trunc4 μ Ω γ)

theorem effDiffusion1DTrunc4_def (D μ Ω γ : ℝ) :
    effDiffusion1DTrunc4 D μ Ω γ =
      (D / (1 + beta1D μ Ω γ)) * (1 + (2 / Ω) * stationaryPhi20Trunc4 μ Ω γ) := by
  simp [effDiffusion1DTrunc4]

/-- Exact evaluation of the 1D fourth-order effective diffusion coefficient in terms of $D$ and
$\beta = \beta_{1\mathrm{D}}(\mu, \Omega, \gamma)$ (repairing the sign of the $\beta^2/24$ term in
`main.tex:1292`). -/
theorem effDiffusion1DTrunc4_eq_repaired (D μ : ℝ) {Ω γ : ℝ} (hΩ : 0 < Ω) (hγ : γ ≠ 0) :
    let β := beta1D μ Ω γ
    effDiffusion1DTrunc4 D μ Ω γ =
      (D / (1 + β)) *
        (1 - (β / (1 + β / 2)) *
          (1 - ((β ^ 2 / 16) / (1 + β ^ 2 / 16)) * (1 / (1 + 3 * β / 8))) +
          (β ^ 2 / 24) * (1 / (1 + β / 2)) * (1 / (1 + β ^ 2 / 16)) * (1 / (1 + 3 * β / 8))) := by
  intro β
  have hΩne : Ω ≠ 0 := hΩ.ne'
  have ha20 : frictionVertex1D μ Ω 2 0 * Ω / (2 * γ) = -(β / 2) :=
    vertex_mul_omega_div_gamma_two_zero μ hΩ hγ
  have ha22 : frictionVertex1D μ Ω 2 2 * Ω / (2 * γ) = -(β / 2) :=
    vertex_mul_omega_div_gamma_two_two μ hΩ hγ
  have ha24 : frictionVertex1D μ Ω 2 4 * Ω / (2 * γ) = β / 2 :=
    vertex_mul_omega_div_gamma_two_four μ hΩ hγ
  have ha42 : frictionVertex1D μ Ω 4 2 * Ω / (4 * γ) = -(β / 8) :=
    vertex_mul_omega_div_gamma_four_two μ hΩ hγ
  have ha44 : frictionVertex1D μ Ω 4 4 * Ω / (4 * γ) = -(3 * β / 8) :=
    vertex_mul_omega_div_gamma_four_four μ hΩ hγ
  have ha40 : frictionVertex1D μ Ω 4 0 * Ω / (4 * γ) = β / 24 :=
    vertex_mul_omega_div_gamma_four_zero μ hΩ hγ
  dsimp only [effDiffusion1DTrunc4, stationaryPhi20Trunc4]
  change (D / (1 + β)) * _ = _
  rw [ha20, ha22, ha24, ha42, ha44, ha40]
  have hloop : (β / 2) * -(β / 8) = -(β ^ 2 / 16) := by ring
  have h40 : (β / 2) * (β / 24) = β ^ 2 / 48 := by ring
  rw [hloop, h40]
  have h1 : 1 - -(β / 2) = 1 + β / 2 := by ring
  have h2 : 1 - -(β ^ 2 / 16) = 1 + β ^ 2 / 16 := by ring
  have h3 : 1 - -(3 * β / 8) = 1 + 3 * β / 8 := by ring
  rw [h1, h2, h3]
  by_cases h12 : 1 + β / 2 = 0
  · simp [h12]
  · by_cases h38 : 1 + 3 * β / 8 = 0
    · simp only [h38, div_zero]
      field_simp [hΩne, h12]
      ring
    · have h16 : 1 + β ^ 2 / 16 ≠ 0 := by positivity
      have h2' : 2 + β ≠ 0 := by intro h; apply h12; linarith
      have h4' : 8 + 3 * β ≠ 0 := by intro h; apply h38; linarith
      have hq' : 16 + β * 14 + β ^ 2 * 3 ≠ 0 := by
        have hfac : 16 + β * 14 + β ^ 2 * 3 = (2 + β) * (8 + 3 * β) := by ring
        rw [hfac]
        exact mul_ne_zero h2' h4'
      congr 1
      field_simp [hΩne, h12, h16, h38, h2', h4', hq']
      ring

/-- Discrepancy witness for `main.tex:1292` (`eq:higher_order_effeD`): at $\beta = 1, D = 1$,
the printed formula in `main.tex:1292` (with $-\beta^2/24$) evaluates to $577/3366$, whereas the
exact fourth-order formula from `eq:20_higher_order_3` evaluates to $641/3366$. -/
theorem source_eq58_counterexample :
    let β : ℝ := 1
    let D : ℝ := 1
    (D / (1 + β)) *
      (1 - (β / (1 + β / 2)) *
        (1 - ((β ^ 2 / 16) / (1 + β ^ 2 / 16)) * (1 / (1 + 3 * β / 8))) -
        (β ^ 2 / 24) * (1 / (1 + β / 2)) * (1 / (1 + β ^ 2 / 16)) * (1 / (1 + 3 * β / 8))) ≠
    (D / (1 + β)) *
      (1 - (β / (1 + β / 2)) *
        (1 - ((β ^ 2 / 16) / (1 + β ^ 2 / 16)) * (1 / (1 + 3 * β / 8))) +
        (β ^ 2 / 24) * (1 / (1 + β / 2)) * (1 / (1 + β ^ 2 / 16)) * (1 / (1 + 3 * β / 8))) := by
  norm_num

/-! ### 5. Propagator Resummation, 1D Correlation Function, and Effective Diffusion -/

/-- Geometric resummation of the $(1, 1)$ propagator chain (`eq:1d_corr_time_depen`,
`main.tex:902–904`):
$\sum_{\ell=0}^\infty \Omega G(1,\omega) (\Omega G(1,\omega)\Lambda^{1,1})^\ell =
\frac{\Omega}{-i\omega + \gamma(1 + \beta) + r}$ when $\|\Omega G(1,\omega)\Lambda^{1,1}\| < 1$. -/
theorem tsum_propagator11Trunc2 (μ : ℝ) {Ω γ r : ℝ} (hΩ : 0 < Ω) (hγ : γ ≠ 0) (ω : ℂ)
    (hnorm : ‖(Ω : ℂ) * barePropagator1D γ r 1 ω * (frictionVertex1D μ Ω 1 1 : ℂ)‖ < 1)
    (hden0 : -Complex.I * ω + ((γ + r : ℝ) : ℂ) ≠ 0)
    (hdenβ : -Complex.I * ω + ((γ * (1 + beta1D μ Ω γ) + r : ℝ) : ℂ) ≠ 0) :
    (∑' l : ℕ,
      (Ω : ℂ) * barePropagator1D γ r 1 ω *
        ((Ω : ℂ) * barePropagator1D γ r 1 ω * (frictionVertex1D μ Ω 1 1 : ℂ)) ^ l) =
      (Ω : ℂ) / (-Complex.I * ω + ((γ * (1 + beta1D μ Ω γ) + r : ℝ) : ℂ)) := by
  let q : ℂ := (Ω : ℂ) * barePropagator1D γ r 1 ω * (frictionVertex1D μ Ω 1 1 : ℂ)
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hnorm]
  have h11 : (frictionVertex1D μ Ω 1 1 : ℂ) = -((γ * beta1D μ Ω γ : ℝ) : ℂ) / (Ω : ℂ) := by
    rw [frictionVertex1D_one_one μ hΩ, beta1D]
    have hΩc : (Ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΩ.ne'
    push_cast
    field_simp [hΩc, hγ]
  have hG : barePropagator1D γ r 1 ω = 1 / (-Complex.I * ω + ((γ + r : ℝ) : ℂ)) := by
    simp [barePropagator1D]
  have hΩc : (Ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΩ.ne'
  have hq : q = -((γ * beta1D μ Ω γ : ℝ) : ℂ) / (-Complex.I * ω + ((γ + r : ℝ) : ℂ)) := by
    dsimp [q]
    rw [hG, h11]
    field_simp [hden0, hΩc]
  have h1mq : 1 - q =
      (-Complex.I * ω + ((γ * (1 + beta1D μ Ω γ) + r : ℝ) : ℂ)) /
        (-Complex.I * ω + ((γ + r : ℝ) : ℂ)) := by
    rw [hq, one_sub_div hden0]
    congr 1
    push_cast
    ring
  have h1mq_ne : 1 - q ≠ 0 := by
    rw [h1mq]
    exact div_ne_zero hdenβ hden0
  have hq_eq :
      (Ω : ℂ) * barePropagator1D γ r 1 ω * (frictionVertex1D μ Ω 1 1 : ℂ) = q := rfl
  rw [hq_eq, hG, h1mq, inv_div]
  field_simp [hden0, hdenβ]
  rw [← neg_mul]
  conv_lhs => arg 1; rw [← mul_one (-Complex.I * ω + ((γ + r : ℝ) : ℂ))]
  exact mul_div_mul_left 1 _ hden0

/-- Second-order truncated 1D stationary velocity-velocity correlation function
$\langle v(t) v(t') \rangle = \Theta(\tau) \Omega^2 \mathrm{e}^{-\gamma(1 + \beta)\tau}
\bigl(1 - \frac{\beta}{1 + \beta/2}\bigr)$ for elapsed time $\tau = t - t'$
(`eq:1d_corr_func`, `main.tex:913`). -/
noncomputable def velocityCorr1DTrunc2 (Ω γ β τ : ℝ) : ℝ :=
  if 0 < τ then
    Ω ^ 2 * Real.exp (-(γ * (1 + β) * τ)) * (1 - β / (1 + β / 2))
  else 0

theorem velocityCorr1DTrunc2_def (Ω γ β : ℝ) :
    velocityCorr1DTrunc2 Ω γ β = fun τ =>
      if 0 < τ then
        Ω ^ 2 * Real.exp (-(γ * (1 + β) * τ)) * (1 - β / (1 + β / 2))
      else 0 := by
  ext τ; simp [velocityCorr1DTrunc2]

theorem velocityCorr1DTrunc2_of_pos {Ω γ β τ : ℝ} (hτ : 0 < τ) :
    velocityCorr1DTrunc2 Ω γ β τ =
      Ω ^ 2 * Real.exp (-(γ * (1 + β) * τ)) * (1 - β / (1 + β / 2)) := by
  simp [velocityCorr1DTrunc2, hτ]

theorem velocityCorr1DTrunc2_of_nonpos {Ω γ β τ : ℝ} (hτ : τ ≤ 0) :
    velocityCorr1DTrunc2 Ω γ β τ = 0 := by
  simp [velocityCorr1DTrunc2, not_lt.mpr hτ]

/-- Factorization of `velocityCorr1DTrunc2` as the product of the inverse-Fourier propagator
$\Theta(\tau)\Omega \mathrm{e}^{-\gamma(1+\beta)\tau}$ and the stationary observable factor
$2\langle\phi_2\tilde{\phi}_0\rangle_{\le 2} + \langle\phi_0\tilde{\phi}_0\rangle$
(`eq:eq_to_corr`, `eq:1d_corr_func`, `main.tex:875, 913`). -/
theorem velocityCorr1DTrunc2_eq_prop_mul_stationary {Ω γ β τ : ℝ} (hβ : 2 + β ≠ 0) :
    velocityCorr1DTrunc2 Ω γ β τ =
      (if 0 < τ then Ω * Real.exp (-(γ * (1 + β) * τ)) else 0) *
        (2 * (-Ω * β / (2 + β)) + Ω) := by
  rw [stationaryTimeIndepFactor1DTrunc2 Ω β hβ, velocityCorr1DTrunc2]
  split_ifs with hτ
  · ring
  · ring

/-- Second-order truncated 1D effective diffusion coefficient
$\tilde{D} = \frac{D}{1 + \beta}\bigl(1 - \frac{\beta}{1 + \beta/2}\bigr)$
(`eq:1d_effe_D`, `main.tex:919`). -/
noncomputable def effDiffusion1D (D β : ℝ) : ℝ :=
  (D / (1 + β)) * (1 - β / (1 + β / 2))

theorem effDiffusion1D_def (D β : ℝ) :
    effDiffusion1D D β = (D / (1 + β)) * (1 - β / (1 + β / 2)) := by
  simp [effDiffusion1D]

/-- Green–Kubo derivation of the 1D effective diffusion coefficient (`eq:1d_effe_D`, `main.tex:919`)
from `velocityCorr1DTrunc2` with $\Omega^2 = D\gamma$ and $d = 1$. -/
theorem greenKuboDiffusion_velocityCorr1DTrunc2 {D Ω γ β : ℝ}
    (hγ : 0 < γ) (hβ : -1 < β) (hΩsq : Ω ^ 2 = D * γ) :
    greenKuboDiffusion 1 (velocityCorr1DTrunc2 Ω γ β) = effDiffusion1D D β := by
  have h1β : 0 < 1 + β := by linarith
  have hc : 0 < γ * (1 + β) := mul_pos hγ h1β
  have hexp_int :
      (∫ τ in Set.Ioi (0 : ℝ), Real.exp (-(γ * (1 + β) * τ))) = (γ * (1 + β))⁻¹ := by
    have hfn :
        (fun τ : ℝ => Real.exp (-(γ * (1 + β) * τ))) =
          fun τ : ℝ => Real.exp (-(γ * (1 + β)) * τ) := by
      ext τ; ring_nf
    rw [hfn, integral_exp_mul_Ioi (a := -(γ * (1 + β))) (by linarith) 0]
    simp only [mul_zero, Real.exp_zero]
    field_simp [hc.ne']
  rw [greenKuboDiffusion_def, velocityCorr1DTrunc2_def]
  have hcongr :
      (∫ τ in Set.Ioi (0 : ℝ),
        if 0 < τ then Ω ^ 2 * Real.exp (-(γ * (1 + β) * τ)) * (1 - β / (1 + β / 2)) else 0) =
      ∫ τ in Set.Ioi (0 : ℝ),
        (Ω ^ 2 * (1 - β / (1 + β / 2))) * Real.exp (-(γ * (1 + β) * τ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ => ?_
    simp only [hτ.out, ↓reduceIte]
    ring
  rw [hcongr, MeasureTheory.integral_const_mul, hexp_int, hΩsq, effDiffusion1D]
  simp only [one_div, inv_one, one_mul]
  field_simp [hγ.ne', h1β.ne']

/-- Zero-dry-friction limit $\beta \to 0$ recovers the normal translational diffusion coefficient
$\tilde{D}|_{\beta=0} = D$ (`main.tex:922`). -/
@[simp]
theorem effDiffusion1D_zero_beta (D : ℝ) : effDiffusion1D D 0 = D := by
  simp [effDiffusion1D]

/-- First-order perturbative expansion $\tilde{D} = D(1 - 2\beta) + \mathcal{O}(\beta^2)$
(`eq:1d_first_order_correction`, `main.tex:925`). -/
theorem effDiffusion1D_sub_firstOrder {D β : ℝ} (h1 : 1 + β ≠ 0) (h2 : 1 + β / 2 ≠ 0) :
    effDiffusion1D D β - D * (1 - 2 * β) =
      D * β ^ 2 * (5 / 2 + β) / ((1 + β) * (1 + β / 2)) := by
  have h2' : 2 + β ≠ 0 := by intro h; apply h2; linarith
  rw [effDiffusion1D]
  field_simp [h1, h2, h2']
  ring

end Papers.arxiv_2406_03817

end
