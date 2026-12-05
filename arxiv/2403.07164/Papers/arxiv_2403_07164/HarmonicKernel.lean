module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Garbaczewski, M. Zaba, "Killing versus
   branching: Unexplored facets of diffusive relaxation", arXiv:2403.07164 (v1),
   https://arxiv.org/abs/2403.07164v1, DOI: https://doi.org/10.1103/PhysRevE.110.014127. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Mehler
public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeck
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Harmonic Feynman-Kac Propagators, Ornstein-Uhlenbeck Bridge, and Branching Mass Growth

This module formalizes Section II.A-C (Eqs. 19-30) of Garbaczewski and Zaba (arXiv:2403.07164v1)
under standard Lean axioms:

1. **Untamed and tamed harmonic Feynman-Kac kernels** (`untamedHarmonicKernel`,
   `tamedHarmonicKernel`): exact propagators $k_0(y, 0, x, t)$ and $k(y, 0, x, t) = e^{t/2} k_0$,
   equivalence with `Real.mehlerKernel (Real.exp (-t)) x y`, symmetry, strict positivity, and
   Euclidean Schrodinger PDEs for $V(x) = \frac{1}{2} x^2$ and
   $\mathcal{V}(x) = \frac{1}{2}(x^2 - 1)$.
2. **Ornstein-Uhlenbeck transition density** (`harmonicOrnsteinUhlenbeckDensity`): Doob
   ground-state similarity bridge $p(y, 0, x, t) = k(y, 0, x, t)\rho_*^{1/2}(x)/\rho_*^{1/2}(y)$,
   identification with `ProbabilityTheory.gaussianPDFReal`, and unit spatial integral.
3. **Origin-released kernel and total mass** (`harmonicOriginKernel`, `harmonicAsymptoticProfile`,
   `harmonicTotalMass`, `untamedHarmonicSurvivalProb`): large-time convergence
   $k_{\mathrm{harm}}(x, t) \to K_{\mathrm{harm}}(x) = \pi^{-1/2} e^{-x^2/2}$, spatial integrals
   $K_{\mathrm{harm}}(t) = \sqrt{2 / (1 + e^{-2t})}$ and $K_0(t) = (\cosh t)^{-1/2}$, strict
   monotonicity from $1$ to $\sqrt{2}$, and survival probability decay $K_0(t) \to 0$.
4. **Normalized density, compensating killing rate, and small-time expansion**
   (`harmonicNormalizedDensity`, `compensatingKillingRate`, `harmonicQuasiStationaryDensity`):
   conservation of probability, $\mathcal{K}(t) = \frac{d}{dt}\ln K_{\mathrm{harm}}(t) =
   (e^{2t} + 1)^{-1} > 0$, corrected Fokker-Planck/Schrodinger evolution PDE (together with a
   counterexample at $(x, t) = (0, 1)$ to the $-\frac{1}{2}\Delta\rho$ sign typo in Eq. 26),
   quasi-stationary Gaussian limit $\rho_{*,\mathrm{quasiharm}}(x) = (2\pi)^{-1/2} e^{-x^2/2}$,
   and small-time asymptotics $K_{\mathrm{harm}}(t) = 1 + t/2 - t^2/8 + O(t^3)$.

## Source correspondence

* `killingbranching.tex`, Section II.A-C (lines 228-345):
  - Eq. 19: `untamedHarmonicKernel`, `untamedHarmonicKernel_comm`, `untamedHarmonicKernel_pos`,
    `untamedHarmonicKernel_pde`.
  - Eq. 20: `tamedHarmonicKernel`, `tamedHarmonicKernel_eq_exp_form`,
    `tamedHarmonicKernel_eq_mehlerKernel`, `tamedHarmonicKernel_comm`, `tamedHarmonicKernel_pos`,
    `tamedHarmonicKernel_pde`.
  - Remark 2, Eq. 21: `harmonicOrnsteinUhlenbeckDensity`,
    `harmonicOrnsteinUhlenbeckDensity_eq_doob`,
    `harmonicOrnsteinUhlenbeckDensity_eq_gaussianPDFReal`,
    `integral_harmonicOrnsteinUhlenbeckDensity`.
  - Eqs. 22-24: `harmonicOriginKernel`, `harmonicAsymptoticProfile`, `harmonicTotalMass`,
    `untamedHarmonicSurvivalProb`, `tendsto_harmonicOriginKernel_atTop`,
    `integral_harmonicOriginKernel_eq`, `integral_untamedHarmonicOriginKernel_eq`,
    `harmonicTotalMass_zero`, `harmonicTotalMass_bounds`, `hasDerivAt_harmonicTotalMass`,
    `strictMonoOn_harmonicTotalMass`, `tendsto_harmonicTotalMass_atTop`,
    `tendsto_untamedHarmonicSurvivalProb_atTop`.
  - Eqs. 25-30: `harmonicNormalizedDensity`, `compensatingKillingRate`,
    `harmonicQuasiStationaryDensity`, `integral_harmonicNormalizedDensity_eq_one`,
    `hasDerivAt_log_harmonicTotalMass`, `harmonicNormalizedDensity_pde`,
    `eq26_literal_minus_laplacian_false`, `tendsto_harmonicNormalizedDensity_atTop`,
    `harmonicTotalMass_taylor_asymptotics`, `harmonicBirthRate_at_origin`.

## Formalization Notes

* Equation (26) in `killingbranching.tex` (line 300) prints
  $-\frac{1}{2}\Delta\rho$ instead of $+\frac{1}{2}\Delta\rho$ in the evolution equation for
  $\rho(x, t) = k(x, t) / K(t)$. The corrected PDE is proved in `harmonicNormalizedDensity_pde`,
  and the literal minus sign is refuted at $(x, t) = (0, 1)$ in
  `eq26_literal_minus_laplacian_false`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2403_07164

/-! ### Section 1: Untamed and Tamed Harmonic Feynman-Kac Kernels (Eqs. 19-20) -/

/-- Untamed harmonic Feynman-Kac propagator $k_0(y, 0, x, t) = [\exp(-t H_0)](y, x)$ for
$H_0 = -\frac{1}{2}\Delta + \frac{1}{2} x^2$ (Eq. 19). -/
def untamedHarmonicKernel (y x t : ℝ) : ℝ :=
  (2 * Real.pi * Real.sinh t) ^ (-(1 / 2 : ℝ)) *
    Real.exp (-(((x ^ 2 + y ^ 2) * Real.cosh t - 2 * x * y) / (2 * Real.sinh t)))

/-- Definitional function equality for `untamedHarmonicKernel`. -/
theorem untamedHarmonicKernel_def : untamedHarmonicKernel = fun y x t ↦
    (2 * Real.pi * Real.sinh t) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-(((x ^ 2 + y ^ 2) * Real.cosh t - 2 * x * y) / (2 * Real.sinh t))) := rfl

/-- Pointwise evaluation of `untamedHarmonicKernel`. -/
@[simp, grind =]
theorem untamedHarmonicKernel_apply (y x t : ℝ) : untamedHarmonicKernel y x t =
    (2 * Real.pi * Real.sinh t) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-(((x ^ 2 + y ^ 2) * Real.cosh t - 2 * x * y) / (2 * Real.sinh t))) := rfl

/-- Tamed harmonic Feynman-Kac propagator $k(y, 0, x, t) = e^{t/2} k_0(y, 0, x, t)$ for the
shifted harmonic potential $\mathcal{V}(x) = \frac{1}{2}(x^2 - 1)$ (Eq. 20). -/
def tamedHarmonicKernel (y x t : ℝ) : ℝ := Real.exp (t / 2) * untamedHarmonicKernel y x t

/-- Definitional function equality for `tamedHarmonicKernel`. -/
theorem tamedHarmonicKernel_def :
    tamedHarmonicKernel = fun y x t ↦ Real.exp (t / 2) * untamedHarmonicKernel y x t := rfl

/-- Pointwise evaluation of `tamedHarmonicKernel`. -/
@[simp, grind =]
theorem tamedHarmonicKernel_apply (y x t : ℝ) :
    tamedHarmonicKernel y x t = Real.exp (t / 2) * untamedHarmonicKernel y x t := rfl

private lemma sinh_eq_exp_factor (t : ℝ) :
    2 * Real.sinh t = Real.exp t * (1 - Real.exp (-2 * t)) := by
  have h1 : Real.exp t * Real.exp (-2 * t) = Real.exp (-t) := by rw [← Real.exp_add]; congr 1; ring
  calc 2 * Real.sinh t = Real.exp t - Real.exp (-t) := by rw [Real.sinh_eq]; ring
    _ = Real.exp t * (1 - Real.exp (-2 * t)) := by rw [mul_sub, mul_one, h1]

private lemma cosh_eq_exp_factor (t : ℝ) :
    2 * Real.cosh t = Real.exp t * (1 + Real.exp (-2 * t)) := by
  have h1 : Real.exp t * Real.exp (-2 * t) = Real.exp (-t) := by rw [← Real.exp_add]; congr 1; ring
  calc 2 * Real.cosh t = Real.exp t + Real.exp (-t) := by rw [Real.cosh_eq]; ring
    _ = Real.exp t * (1 + Real.exp (-2 * t)) := by rw [mul_add, mul_one, h1]

private lemma one_sub_exp_neg_two_mul_pos {t : ℝ} (ht : 0 < t) : 0 < 1 - Real.exp (-2 * t) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))

private lemma rpow_neg_half_eq_inv_sqrt {a : ℝ} (ha : 0 < a) :
    a ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt a := by
  rw [Real.rpow_neg ha.le, ← Real.sqrt_eq_rpow, one_div]

/-- Spatial symmetry $k_0(y, 0, x, t) = k_0(x, 0, y, t)$ of `untamedHarmonicKernel`. -/
theorem untamedHarmonicKernel_comm (y x t : ℝ) :
    untamedHarmonicKernel y x t = untamedHarmonicKernel x y t := by
  simp only [untamedHarmonicKernel_apply]; ring_nf

/-- Spatial symmetry $k(y, 0, x, t) = k(x, 0, y, t)$ of `tamedHarmonicKernel`. -/
theorem tamedHarmonicKernel_comm (y x t : ℝ) :
    tamedHarmonicKernel y x t = tamedHarmonicKernel x y t := by
  simp only [tamedHarmonicKernel_apply, untamedHarmonicKernel_comm]

/-- Strict positivity of `untamedHarmonicKernel` for $t > 0$. -/
theorem untamedHarmonicKernel_pos {t : ℝ} (ht : 0 < t) (y x : ℝ) :
    0 < untamedHarmonicKernel y x t := by
  rw [untamedHarmonicKernel_apply]
  exact mul_pos (Real.rpow_pos_of_pos (mul_pos (by positivity) (Real.sinh_pos_iff.mpr ht)) _)
    (Real.exp_pos _)

/-- Strict positivity of `tamedHarmonicKernel` for $t > 0$. -/
theorem tamedHarmonicKernel_pos {t : ℝ} (ht : 0 < t) (y x : ℝ) :
    0 < tamedHarmonicKernel y x t := mul_pos (Real.exp_pos _) (untamedHarmonicKernel_pos ht y x)

/-- Identification of `tamedHarmonicKernel y x t` with `Real.mehlerKernel (Real.exp (-t)) x y`
for $t > 0$. -/
theorem tamedHarmonicKernel_eq_mehlerKernel {t : ℝ} (ht : 0 < t) (y x : ℝ) :
    tamedHarmonicKernel y x t = Real.mehlerKernel (Real.exp (-t)) x y := by
  have h1w : 0 < 1 - Real.exp (-2 * t) := one_sub_exp_neg_two_mul_pos ht
  have hw2 : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by rw [sq, ← Real.exp_add]; congr 1; ring
  have hpref : Real.exp (t / 2) * (2 * Real.pi * Real.sinh t) ^ (-(1 / 2 : ℝ)) =
      1 / Real.sqrt (Real.pi * (1 - Real.exp (-t) ^ 2)) := by
    have h2pi : 2 * Real.pi * Real.sinh t = Real.exp t * (Real.pi * (1 - Real.exp (-2 * t))) := by
      have h := sinh_eq_exp_factor t; linear_combination Real.pi * h
    have hexp_half : Real.exp (t / 2) * Real.exp t ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.exp_mul, ← Real.exp_add, show t / 2 + t * -(1 / 2 : ℝ) = 0 by ring, Real.exp_zero]
    rw [h2pi, Real.mul_rpow (Real.exp_nonneg t) (by positivity), ← mul_assoc, hexp_half, one_mul,
      rpow_neg_half_eq_inv_sqrt (by positivity), hw2]
  have hexp : -(((x ^ 2 + y ^ 2) * Real.cosh t - 2 * x * y) / (2 * Real.sinh t)) =
      -(((1 + Real.exp (-t) ^ 2) * (x ^ 2 + y ^ 2) - 4 * Real.exp (-t) * x * y) /
        (2 * (1 - Real.exp (-t) ^ 2))) := by
    have hch : Real.cosh t = Real.exp t * (1 + Real.exp (-2 * t)) / 2 := by
      linarith [cosh_eq_exp_factor t]
    have hexp_prod : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [sinh_eq_exp_factor t, hch, hw2]
    set a : ℝ := Real.exp t
    set w : ℝ := Real.exp (-t)
    set e : ℝ := Real.exp (-2 * t)
    have ha : a ≠ 0 := (Real.exp_pos t).ne'
    field_simp [ha, h1w.ne']
    ring_nf
    rw [show x * y * a * w * 4 = x * y * (a * w) * 4 by ring, hexp_prod]; ring
  rw [tamedHarmonicKernel_apply, untamedHarmonicKernel_apply, Real.mehlerKernel_def,
    ← mul_assoc, hpref, hexp]

/-- Exponential-quadratic representation of `tamedHarmonicKernel` (Eq. 20) for $t > 0$. -/
theorem tamedHarmonicKernel_eq_exp_form {t : ℝ} (ht : 0 < t) (y x : ℝ) :
    tamedHarmonicKernel y x t = (Real.pi * (1 - Real.exp (-2 * t))) ^ (-(1 / 2 : ℝ)) *
      Real.exp ((1 / 2 : ℝ) * (x ^ 2 - y ^ 2) -
        (x - Real.exp (-t) * y) ^ 2 / (1 - Real.exp (-2 * t))) := by
  have h1w : 0 < 1 - Real.exp (-2 * t) := one_sub_exp_neg_two_mul_pos ht
  have hw2 : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by rw [sq, ← Real.exp_add]; congr 1; ring
  rw [tamedHarmonicKernel_eq_mehlerKernel ht y x, Real.mehlerKernel_def, hw2,
    rpow_neg_half_eq_inv_sqrt (by positivity)]
  congr 2
  set w : ℝ := Real.exp (-t)
  set e : ℝ := Real.exp (-2 * t)
  field_simp [h1w.ne']
  ring_nf; rw [hw2]; ring

private lemma hasDerivAt_untamedHarmonicKernel_time {t : ℝ} (ht : 0 < t) (y x : ℝ) :
    HasDerivAt (fun s ↦ untamedHarmonicKernel y x s)
      ((-(Real.cosh t / (2 * Real.sinh t)) +
        ((x ^ 2 + y ^ 2) - 2 * x * y * Real.cosh t) / (2 * Real.sinh t ^ 2)) *
        untamedHarmonicKernel y x t) t := by
  have hsh_pos : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hbase_pos : 0 < 2 * Real.pi * Real.sinh t := by positivity
  have hA : HasDerivAt (fun s ↦ (2 * Real.pi * Real.sinh s) ^ (-(1 / 2 : ℝ)))
      (-(Real.cosh t / (2 * Real.sinh t)) * (2 * Real.pi * Real.sinh t) ^ (-(1 / 2 : ℝ))) t := by
    refine (((Real.hasDerivAt_sinh t).const_mul (2 * Real.pi)).rpow_const
      (Or.inl hbase_pos.ne')).congr_deriv ?_
    rw [Real.rpow_sub hbase_pos, Real.rpow_one, div_eq_mul_inv]
    field_simp [hbase_pos.ne', hsh_pos.ne']
  have hnum : HasDerivAt (fun s ↦ (x ^ 2 + y ^ 2) * Real.cosh s - 2 * x * y)
      ((x ^ 2 + y ^ 2) * Real.sinh t) t :=
    ((Real.hasDerivAt_cosh t).const_mul (x ^ 2 + y ^ 2)).sub_const (2 * x * y)
  have hB : HasDerivAt (fun s ↦ -(((x ^ 2 + y ^ 2) * Real.cosh s - 2 * x * y) /
      (2 * Real.sinh s)))
      (((x ^ 2 + y ^ 2) - 2 * x * y * Real.cosh t) / (2 * Real.sinh t ^ 2)) t := by
    refine (hnum.fun_div ((Real.hasDerivAt_sinh t).const_mul 2)
      (by positivity)).fun_neg.congr_deriv ?_
    have hcs : Real.cosh t ^ 2 = 1 + Real.sinh t ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq t]
    field_simp [hsh_pos.ne']; ring_nf; rw [hcs]; ring
  refine (hA.fun_mul hB.exp).congr_deriv ?_; rw [untamedHarmonicKernel_apply]; ring

private lemma hasDerivAt_untamedHarmonicKernel_space {t : ℝ} (ht : 0 < t) (y x : ℝ) :
    HasDerivAt (fun z ↦ untamedHarmonicKernel y z t)
      (-((x * Real.cosh t - y) / Real.sinh t) * untamedHarmonicKernel y x t) x := by
  have hsh_pos : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hpoly : HasDerivAt (fun z ↦ (z ^ 2 + y ^ 2) * Real.cosh t - 2 * z * y)
      (2 * x * Real.cosh t - 2 * y) x := by
    have hz2 : HasDerivAt (fun z : ℝ ↦ z ^ 2 + y ^ 2) (2 * x) x :=
      ((hasDerivAt_pow 2 x).add_const (y ^ 2)).congr_deriv (by ring)
    exact ((hz2.mul_const (Real.cosh t)).sub
      (((hasDerivAt_id x).const_mul 2).mul_const y)).congr_deriv (by ring)
  have hexp_arg : HasDerivAt
      (fun z ↦ -(((z ^ 2 + y ^ 2) * Real.cosh t - 2 * z * y) / (2 * Real.sinh t)))
      (-((x * Real.cosh t - y) / Real.sinh t)) x := by
    refine (hpoly.div_const (2 * Real.sinh t)).fun_neg.congr_deriv ?_; field_simp [hsh_pos.ne']
  refine (hexp_arg.exp.const_mul ((2 * Real.pi * Real.sinh t) ^ (-(1 / 2 : ℝ)))).congr_deriv ?_
  rw [untamedHarmonicKernel_apply]; ring

private lemma hasDerivAt_untamedHarmonicKernel_space_second {t : ℝ} (ht : 0 < t) (y x : ℝ) :
    HasDerivAt (deriv (fun z ↦ untamedHarmonicKernel y z t))
      ((-(Real.cosh t / Real.sinh t) + ((x * Real.cosh t - y) / Real.sinh t) ^ 2) *
        untamedHarmonicKernel y x t) x := by
  rw [show deriv (fun z ↦ untamedHarmonicKernel y z t) =
      fun z ↦ -((z * Real.cosh t - y) / Real.sinh t) * untamedHarmonicKernel y z t from
    funext fun z ↦ (hasDerivAt_untamedHarmonicKernel_space ht y z).deriv]
  have hlin : HasDerivAt (fun z ↦ -((z * Real.cosh t - y) / Real.sinh t))
      (-(Real.cosh t / Real.sinh t)) x := by
    have h1 : HasDerivAt (fun z : ℝ ↦ z * Real.cosh t - y) (Real.cosh t) x :=
      (((hasDerivAt_id x).mul_const (Real.cosh t)).sub_const y).congr_deriv (by ring)
    exact (h1.div_const (Real.sinh t)).fun_neg
  refine (hlin.fun_mul (hasDerivAt_untamedHarmonicKernel_space ht y x)).congr_deriv ?_; ring

/-- Euclidean Schrodinger PDE $\partial_t k_0 = \frac{1}{2}\partial_x^2 k_0 - \frac{1}{2} x^2 k_0$
for `untamedHarmonicKernel` at $t > 0$. -/
theorem untamedHarmonicKernel_pde {t : ℝ} (ht : 0 < t) (y x : ℝ) :
    deriv (fun s ↦ untamedHarmonicKernel y x s) t =
      (1 / 2 : ℝ) * deriv (deriv (fun z ↦ untamedHarmonicKernel y z t)) x -
        (1 / 2 : ℝ) * x ^ 2 * untamedHarmonicKernel y x t := by
  rw [(hasDerivAt_untamedHarmonicKernel_time ht y x).deriv,
    (hasDerivAt_untamedHarmonicKernel_space_second ht y x).deriv]
  have hcs : Real.cosh t ^ 2 = 1 + Real.sinh t ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq t]
  field_simp [(Real.sinh_pos_iff.mpr ht).ne', (untamedHarmonicKernel_pos ht y x).ne']
  ring_nf; rw [hcs]; ring

/-- Euclidean Schrodinger PDE
$\partial_t k = \frac{1}{2}\partial_x^2 k - \frac{1}{2}(x^2 - 1) k$ for `tamedHarmonicKernel`
at $t > 0$. -/
theorem tamedHarmonicKernel_pde {t : ℝ} (ht : 0 < t) (y x : ℝ) :
    deriv (fun s ↦ tamedHarmonicKernel y x s) t =
      (1 / 2 : ℝ) * deriv (deriv (fun z ↦ tamedHarmonicKernel y z t)) x -
        (1 / 2 : ℝ) * (x ^ 2 - 1) * tamedHarmonicKernel y x t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (s / 2)) ((1 / 2 : ℝ) * Real.exp (t / 2)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2 : ℝ) t :=
      ((hasDerivAt_id t).div_const 2).congr_deriv (by ring)
    exact h1.exp.congr_deriv (by ring)
  have ht_deriv : deriv (fun s ↦ tamedHarmonicKernel y x s) t =
      (1 / 2 : ℝ) * Real.exp (t / 2) * untamedHarmonicKernel y x t +
        Real.exp (t / 2) * deriv (fun s ↦ untamedHarmonicKernel y x s) t := by
    have hd := (hexp.fun_mul (hasDerivAt_untamedHarmonicKernel_time ht y x)).deriv
    rw [← (hasDerivAt_untamedHarmonicKernel_time ht y x).deriv] at hd
    simp only [tamedHarmonicKernel_def]; exact hd
  have hx_deriv : deriv (deriv (fun z ↦ tamedHarmonicKernel y z t)) x =
      Real.exp (t / 2) * deriv (deriv (fun z ↦ untamedHarmonicKernel y z t)) x := by
    have h1 : deriv (fun z ↦ tamedHarmonicKernel y z t) =
        fun z ↦ Real.exp (t / 2) * deriv (fun w ↦ untamedHarmonicKernel y w t) z := by
      funext z
      have hz := ((hasDerivAt_untamedHarmonicKernel_space ht y z).const_mul
        (Real.exp (t / 2))).deriv
      rw [← (hasDerivAt_untamedHarmonicKernel_space ht y z).deriv] at hz
      simp only [tamedHarmonicKernel_def]; exact hz
    rw [h1]
    have hz2 := ((hasDerivAt_untamedHarmonicKernel_space_second ht y x).const_mul
      (Real.exp (t / 2))).deriv
    rwa [← (hasDerivAt_untamedHarmonicKernel_space_second ht y x).deriv] at hz2
  rw [ht_deriv, hx_deriv, untamedHarmonicKernel_pde ht y x, tamedHarmonicKernel_apply]; ring

/-! ### Section 2: Ornstein-Uhlenbeck Transition Density via Doob Similarity (Eq. 21) -/

/-- Ornstein-Uhlenbeck transition probability density $p(y, 0, x, t)$ with drift $b(x) = -x$
and diffusion constant $\nu = 1/2$ (Remark 2, Eq. 21). -/
def harmonicOrnsteinUhlenbeckDensity (y x t : ℝ) : ℝ :=
  (Real.pi * (1 - Real.exp (-2 * t))) ^ (-(1 / 2 : ℝ)) *
    Real.exp (-((x - Real.exp (-t) * y) ^ 2 / (1 - Real.exp (-2 * t))))

/-- Definitional function equality for `harmonicOrnsteinUhlenbeckDensity`. -/
theorem harmonicOrnsteinUhlenbeckDensity_def : harmonicOrnsteinUhlenbeckDensity = fun y x t ↦
    (Real.pi * (1 - Real.exp (-2 * t))) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-((x - Real.exp (-t) * y) ^ 2 / (1 - Real.exp (-2 * t)))) := rfl

/-- Pointwise evaluation of `harmonicOrnsteinUhlenbeckDensity`. -/
@[simp, grind =]
theorem harmonicOrnsteinUhlenbeckDensity_apply (y x t : ℝ) :
    harmonicOrnsteinUhlenbeckDensity y x t =
      (Real.pi * (1 - Real.exp (-2 * t))) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((x - Real.exp (-t) * y) ^ 2 / (1 - Real.exp (-2 * t)))) := rfl

/-- Doob ground-state similarity identity
$p(y, 0, x, t) = k(y, 0, x, t)\,\rho_*^{1/2}(x) / \rho_*^{1/2}(y)$ for
$\rho_*(x) = \pi^{-1/2} e^{-x^2}$ and $t > 0$ (Eq. 21). -/
theorem harmonicOrnsteinUhlenbeckDensity_eq_doob {t : ℝ} (ht : 0 < t) (y x : ℝ) :
    harmonicOrnsteinUhlenbeckDensity y x t = tamedHarmonicKernel y x t *
      Real.sqrt ((Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2)) /
      Real.sqrt ((Real.sqrt Real.pi)⁻¹ * Real.exp (-y ^ 2)) := by
  have hpi_inv_pos : 0 < (Real.sqrt Real.pi)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)
  have hsq : ∀ z : ℝ, Real.sqrt ((Real.sqrt Real.pi)⁻¹ * Real.exp (-z ^ 2)) =
      Real.sqrt (Real.sqrt Real.pi)⁻¹ * Real.exp (-z ^ 2 / 2) := fun z ↦ by
    rw [Real.sqrt_mul hpi_inv_pos.le, ← Real.exp_half]
  have hc_ne : Real.sqrt (Real.sqrt Real.pi)⁻¹ ≠ 0 := (Real.sqrt_pos.mpr hpi_inv_pos).ne'
  rw [harmonicOrnsteinUhlenbeckDensity_apply, tamedHarmonicKernel_eq_exp_form ht y x,
    hsq x, hsq y]
  have hratio : Real.exp (-x ^ 2 / 2) / Real.exp (-y ^ 2 / 2) =
      Real.exp (-(1 / 2 : ℝ) * (x ^ 2 - y ^ 2)) := by rw [← Real.exp_sub]; congr 1; ring
  calc
    (Real.pi * (1 - Real.exp (-2 * t))) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((x - Real.exp (-t) * y) ^ 2 / (1 - Real.exp (-2 * t))))
      = (Real.pi * (1 - Real.exp (-2 * t))) ^ (-(1 / 2 : ℝ)) *
          (Real.exp ((1 / 2 : ℝ) * (x ^ 2 - y ^ 2) -
            (x - Real.exp (-t) * y) ^ 2 / (1 - Real.exp (-2 * t))) *
            Real.exp (-(1 / 2 : ℝ) * (x ^ 2 - y ^ 2))) := by
          rw [← Real.exp_add]; congr 2; ring
    _ = (Real.pi * (1 - Real.exp (-2 * t))) ^ (-(1 / 2 : ℝ)) *
          Real.exp ((1 / 2 : ℝ) * (x ^ 2 - y ^ 2) -
            (x - Real.exp (-t) * y) ^ 2 / (1 - Real.exp (-2 * t))) *
          (Real.sqrt (Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2 / 2)) /
          (Real.sqrt (Real.sqrt Real.pi)⁻¹ * Real.exp (-y ^ 2 / 2)) := by
          rw [← hratio]; field_simp [hc_ne]

/-- Identification of `harmonicOrnsteinUhlenbeckDensity` with
`ProbabilityTheory.gaussianPDFReal (Real.exp (-t) * y) (ornsteinUhlenbeckVar 1 1 t) x`
for $t > 0$. -/
theorem harmonicOrnsteinUhlenbeckDensity_eq_gaussianPDFReal {t : ℝ} (ht : 0 < t) (y x : ℝ) :
    harmonicOrnsteinUhlenbeckDensity y x t =
      ProbabilityTheory.gaussianPDFReal (Real.exp (-t) * y)
        (ProbabilityTheory.ornsteinUhlenbeckVar 1 1 t) x := by
  have h1w : 0 < 1 - Real.exp (-2 * t) := one_sub_exp_neg_two_mul_pos ht
  have hv : (ProbabilityTheory.ornsteinUhlenbeckVar 1 1 t : ℝ) =
      (1 - Real.exp (-2 * t)) / 2 := by
    rw [ProbabilityTheory.coe_ornsteinUhlenbeckVar one_pos ht.le 1]; norm_num; ring
  have h2piv : 2 * Real.pi * (ProbabilityTheory.ornsteinUhlenbeckVar 1 1 t : ℝ) =
      Real.pi * (1 - Real.exp (-2 * t)) := by rw [hv]; ring
  rw [harmonicOrnsteinUhlenbeckDensity_apply, ProbabilityTheory.gaussianPDFReal_def,
    rpow_neg_half_eq_inv_sqrt (by positivity), h2piv, hv, one_div]
  congr 2; field_simp [h1w.ne']

/-- Conservation of probability $\int_{-\infty}^{\infty} p(y, 0, x, t)\,dx = 1$ for $t > 0$. -/
theorem integral_harmonicOrnsteinUhlenbeckDensity {t : ℝ} (ht : 0 < t) (y : ℝ) :
    (∫ x : ℝ, harmonicOrnsteinUhlenbeckDensity y x t) = 1 := by
  have h1w : 0 < 1 - Real.exp (-2 * t) := one_sub_exp_neg_two_mul_pos ht
  have hv_ne : ProbabilityTheory.ornsteinUhlenbeckVar 1 1 t ≠ 0 := by
    intro h
    have hc : (ProbabilityTheory.ornsteinUhlenbeckVar 1 1 t : ℝ) = 0 := congrArg NNReal.toReal h
    rw [ProbabilityTheory.coe_ornsteinUhlenbeckVar one_pos ht.le 1] at hc
    linarith
  rw [show (fun x : ℝ ↦ harmonicOrnsteinUhlenbeckDensity y x t) =
      ProbabilityTheory.gaussianPDFReal (Real.exp (-t) * y)
        (ProbabilityTheory.ornsteinUhlenbeckVar 1 1 t) from
    funext fun x ↦ harmonicOrnsteinUhlenbeckDensity_eq_gaussianPDFReal ht y x,
    ProbabilityTheory.integral_gaussianPDFReal_eq_one _ hv_ne]

/-! ### Section 3: Origin-Released Kernel, Asymptotic Profile, and Total Mass (Eqs. 22-24) -/

/-- Origin-released tamed harmonic propagator $k_{\mathrm{harm}}(x, t) = k(0, 0, x, t)$
(Eq. 22). -/
def harmonicOriginKernel (x t : ℝ) : ℝ := tamedHarmonicKernel 0 x t

/-- Definitional function equality for `harmonicOriginKernel`. -/
theorem harmonicOriginKernel_def : harmonicOriginKernel = fun x t ↦ tamedHarmonicKernel 0 x t := rfl

/-- Pointwise evaluation of `harmonicOriginKernel`. -/
@[simp, grind =]
theorem harmonicOriginKernel_apply (x t : ℝ) :
    harmonicOriginKernel x t = tamedHarmonicKernel 0 x t := rfl

/-- Large-time asymptotic profile $K_{\mathrm{harm}}(x) = \pi^{-1/2} e^{-x^2/2}$ of
$k_{\mathrm{harm}}(x, t)$ as $t \to \infty$ (Eq. 23). -/
def harmonicAsymptoticProfile (x : ℝ) : ℝ := (Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2 / 2)

/-- Definitional function equality for `harmonicAsymptoticProfile`. -/
theorem harmonicAsymptoticProfile_def :
    harmonicAsymptoticProfile = fun x ↦ (Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2 / 2) := rfl

/-- Pointwise evaluation of `harmonicAsymptoticProfile`. -/
@[simp, grind =]
theorem harmonicAsymptoticProfile_apply (x : ℝ) :
    harmonicAsymptoticProfile x = (Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2 / 2) := rfl

/-- Total alive trajectory mass $K_{\mathrm{harm}}(t) = \sqrt{2 / (1 + e^{-2t})}$ (Eq. 24). -/
def harmonicTotalMass (t : ℝ) : ℝ := Real.sqrt (2 / (1 + Real.exp (-2 * t)))

/-- Definitional function equality for `harmonicTotalMass`. -/
theorem harmonicTotalMass_def :
    harmonicTotalMass = fun t ↦ Real.sqrt (2 / (1 + Real.exp (-2 * t))) := rfl

/-- Pointwise evaluation of `harmonicTotalMass`. -/
@[simp, grind =]
theorem harmonicTotalMass_apply (t : ℝ) :
    harmonicTotalMass t = Real.sqrt (2 / (1 + Real.exp (-2 * t))) := rfl

/-- Survival probability $K_0(t) = (\cosh t)^{-1/2}$ of the pure-killing harmonic process. -/
def untamedHarmonicSurvivalProb (t : ℝ) : ℝ := (Real.cosh t) ^ (-(1 / 2 : ℝ))

/-- Definitional function equality for `untamedHarmonicSurvivalProb`. -/
theorem untamedHarmonicSurvivalProb_def :
    untamedHarmonicSurvivalProb = fun t ↦ (Real.cosh t) ^ (-(1 / 2 : ℝ)) := rfl

/-- Pointwise evaluation of `untamedHarmonicSurvivalProb`. -/
@[simp, grind =]
theorem untamedHarmonicSurvivalProb_apply (t : ℝ) :
    untamedHarmonicSurvivalProb t = (Real.cosh t) ^ (-(1 / 2 : ℝ)) := rfl

/-- Explicit exponential-quadratic formula for $k_{\mathrm{harm}}(x, t)$ at $t > 0$ (Eq. 22). -/
theorem harmonicOriginKernel_eq_exp_form {t : ℝ} (ht : 0 < t) (x : ℝ) :
    harmonicOriginKernel x t = (Real.pi * (1 - Real.exp (-2 * t))) ^ (-(1 / 2 : ℝ)) *
      Real.exp (x ^ 2 / 2 - x ^ 2 / (1 - Real.exp (-2 * t))) := by
  rw [harmonicOriginKernel_apply, tamedHarmonicKernel_eq_exp_form ht 0 x]; congr 2; ring

private lemma tendsto_exp_neg_two_mul_atTop :
    Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp
    (Filter.tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))

/-- Pointwise large-time convergence $k_{\mathrm{harm}}(x, t) \to K_{\mathrm{harm}}(x)$ as
$t \to \infty$ (Eq. 23). -/
theorem tendsto_harmonicOriginKernel_atTop (x : ℝ) :
    Tendsto (fun t ↦ harmonicOriginKernel x t) atTop (𝓝 (harmonicAsymptoticProfile x)) := by
  have h1w : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-2 * t)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub tendsto_exp_neg_two_mul_atTop
  have hpref : Tendsto (fun t : ℝ ↦ (Real.pi * (1 - Real.exp (-2 * t))) ^ (-(1 / 2 : ℝ)))
      atTop (𝓝 (Real.sqrt Real.pi)⁻¹) := by
    have hrpow : Tendsto (fun t : ℝ ↦ (Real.pi * (1 - Real.exp (-2 * t))) ^ (-(1 / 2 : ℝ)))
        atTop (𝓝 (Real.pi ^ (-(1 / 2 : ℝ)))) :=
      (Real.continuousAt_rpow_const Real.pi (-(1 / 2 : ℝ))
        (Or.inl Real.pi_pos.ne')).tendsto.comp (by simpa using h1w.const_mul Real.pi)
    rw [rpow_neg_half_eq_inv_sqrt Real.pi_pos] at hrpow
    simpa [one_div] using hrpow
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (x ^ 2 / 2 - x ^ 2 / (1 - Real.exp (-2 * t))))
      atTop (𝓝 (Real.exp (-x ^ 2 / 2))) := by
    have hdiv : Tendsto (fun t : ℝ ↦ x ^ 2 / (1 - Real.exp (-2 * t))) atTop (𝓝 (x ^ 2)) := by
      simpa [div_eq_mul_inv] using (h1w.inv₀ one_ne_zero).const_mul (x ^ 2)
    have hsub : Tendsto (fun t : ℝ ↦ x ^ 2 / 2 - x ^ 2 / (1 - Real.exp (-2 * t)))
        atTop (𝓝 (-x ^ 2 / 2)) := by convert tendsto_const_nhds.sub hdiv using 2; ring
    exact (Real.continuous_exp.tendsto _).comp hsub
  have hlim : Tendsto (fun t : ℝ ↦ (Real.pi * (1 - Real.exp (-2 * t))) ^ (-(1 / 2 : ℝ)) *
      Real.exp (x ^ 2 / 2 - x ^ 2 / (1 - Real.exp (-2 * t))))
      atTop (𝓝 (harmonicAsymptoticProfile x)) := by
    simpa [harmonicAsymptoticProfile_apply] using hpref.mul hexp
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (harmonicOriginKernel_eq_exp_form ht x).symm

/-- Spatial integral $\int_{-\infty}^{\infty} k_{\mathrm{harm}}(x, t)\,dx = K_{\mathrm{harm}}(t)$
for $t > 0$ (Eq. 24). -/
theorem integral_harmonicOriginKernel_eq {t : ℝ} (ht : 0 < t) :
    (∫ x : ℝ, harmonicOriginKernel x t) = harmonicTotalMass t := by
  have h1w : 0 < 1 - Real.exp (-2 * t) := one_sub_exp_neg_two_mul_pos ht
  have h1wa : 0 < 1 + Real.exp (-2 * t) := by positivity
  set e : ℝ := Real.exp (-2 * t)
  set b : ℝ := (1 + e) / (2 * (1 - e))
  have hb_eq : Real.pi / b = 2 * Real.pi * (1 - e) / (1 + e) := by
    dsimp only [b]; field_simp [h1w.ne', h1wa.ne']
  rw [show (fun x : ℝ ↦ harmonicOriginKernel x t) = fun x : ℝ ↦
      (Real.pi * (1 - e)) ^ (-(1 / 2 : ℝ)) * Real.exp (-b * x ^ 2) from
    funext fun x ↦ by
      rw [harmonicOriginKernel_eq_exp_form ht x]
      change (Real.pi * (1 - e)) ^ (-(1 / 2 : ℝ)) * Real.exp (x ^ 2 / 2 - x ^ 2 / (1 - e)) = _
      congr 2; dsimp only [b]; field_simp [h1w.ne']; ring,
    integral_const_mul, integral_gaussian b, rpow_neg_half_eq_inv_sqrt (by positivity),
    harmonicTotalMass_apply]
  change 1 / Real.sqrt (Real.pi * (1 - e)) * Real.sqrt (Real.pi / b) = Real.sqrt (2 / (1 + e))
  rw [hb_eq, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    Real.sqrt_mul Real.pi_pos.le, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2),
    Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2)]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr h1w).ne',
    (Real.sqrt_pos.mpr h1wa).ne']

/-- Survival probability integral $\int_{-\infty}^{\infty} k_0(0, x, t)\,dx = (\cosh t)^{-1/2}$
for $t > 0$. -/
theorem integral_untamedHarmonicOriginKernel_eq {t : ℝ} (ht : 0 < t) :
    (∫ x : ℝ, untamedHarmonicKernel 0 x t) = untamedHarmonicSurvivalProb t := by
  have hexp_half : Real.exp (-t / 2) * Real.exp (t / 2) = 1 := by
    rw [← Real.exp_add, show -t / 2 + t / 2 = 0 by ring, Real.exp_zero]
  rw [show (fun x : ℝ ↦ untamedHarmonicKernel 0 x t) =
      fun x : ℝ ↦ Real.exp (-t / 2) * harmonicOriginKernel x t from
    funext fun x ↦ by rw [harmonicOriginKernel_apply, tamedHarmonicKernel_apply, ← mul_assoc,
      hexp_half, one_mul],
    integral_const_mul, integral_harmonicOriginKernel_eq ht, untamedHarmonicSurvivalProb_apply,
    harmonicTotalMass_apply, rpow_neg_half_eq_inv_sqrt (Real.cosh_pos t),
    show Real.exp (-t / 2) = Real.sqrt (Real.exp (-t)) by
      rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring,
    ← Real.sqrt_mul (Real.exp_nonneg (-t))]
  have hfrac : Real.exp (-t) * (2 / (1 + Real.exp (-2 * t))) = 1 / Real.cosh t := by
    have h1 : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [mul_div_assoc', ← mul_div_mul_left (Real.exp (-t) * 2) (1 + Real.exp (-2 * t))
      (Real.exp_pos t).ne', ← cosh_eq_exp_factor]
    have hnum : Real.exp t * (Real.exp (-t) * 2) = 2 := by
      calc Real.exp t * (Real.exp (-t) * 2) = (Real.exp t * Real.exp (-t)) * 2 := by ring
        _ = 2 := by rw [h1, one_mul]
    rw [hnum]
    simpa using mul_div_mul_left 1 (Real.cosh t) (by norm_num : (2 : ℝ) ≠ 0)
  rw [hfrac, Real.sqrt_div zero_le_one, Real.sqrt_one]

/-- Initial normalization $K_{\mathrm{harm}}(0) = 1$. -/
theorem harmonicTotalMass_zero : harmonicTotalMass 0 = 1 := by
  simp [harmonicTotalMass_apply]; norm_num

/-- Strict positivity $0 < K_{\mathrm{harm}}(t)$ for all $t \in \mathbb{R}$. -/
theorem harmonicTotalMass_pos (t : ℝ) : 0 < harmonicTotalMass t := by
  rw [harmonicTotalMass_apply]; exact Real.sqrt_pos.mpr (div_pos (by positivity) (by positivity))

/-- Two-sided growth bounds $1 < K_{\mathrm{harm}}(t) < \sqrt{2}$ for all $t > 0$ (Eq. 24). -/
theorem harmonicTotalMass_bounds {t : ℝ} (ht : 0 < t) :
    1 < harmonicTotalMass t ∧ harmonicTotalMass t < Real.sqrt 2 := by
  have hexp_pos : 0 < Real.exp (-2 * t) := Real.exp_pos _
  have hexp_lt : Real.exp (-2 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  rw [harmonicTotalMass_apply]
  refine ⟨?_, Real.sqrt_lt_sqrt (by positivity) ((div_lt_iff₀ (by positivity)).mpr (by linarith))⟩
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ < Real.sqrt (2 / (1 + Real.exp (-2 * t))) :=
        Real.sqrt_lt_sqrt zero_le_one ((one_lt_div (by positivity)).mpr (by linarith))

/-- Derivative of $K_{\mathrm{harm}}(t)$ for all $t \in \mathbb{R}$. -/
theorem hasDerivAt_harmonicTotalMass (t : ℝ) : HasDerivAt harmonicTotalMass
    (2 * Real.exp (-2 * t) / ((1 + Real.exp (-2 * t)) ^ 2 * harmonicTotalMass t)) t := by
  have hden_pos : 0 < 1 + Real.exp (-2 * t) := by positivity
  have hexp : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2 : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
    exact (h1.exp.const_add (1 : ℝ)).congr_deriv (by ring)
  have hquot : HasDerivAt (fun s : ℝ ↦ 2 / (1 + Real.exp (-2 * s)))
      (4 * Real.exp (-2 * t) / (1 + Real.exp (-2 * t)) ^ 2) t := by
    refine ((hasDerivAt_const t (2 : ℝ)).fun_div hexp hden_pos.ne').congr_deriv ?_; ring
  refine (hquot.sqrt (div_pos (by positivity) hden_pos).ne').congr_deriv ?_
  rw [← harmonicTotalMass_apply]; field_simp [hden_pos.ne', (harmonicTotalMass_pos t).ne']; ring

/-- Positivity $\partial_t K_{\mathrm{harm}}(t) > 0$ for all $t \in \mathbb{R}$. -/
theorem harmonicTotalMass_deriv_pos (t : ℝ) : 0 < deriv harmonicTotalMass t := by
  rw [(hasDerivAt_harmonicTotalMass t).deriv]; have hmass := harmonicTotalMass_pos t; positivity

/-- Strict monotonicity of $K_{\mathrm{harm}}(t)$ on $[0, \infty)$. -/
theorem strictMonoOn_harmonicTotalMass : StrictMonoOn harmonicTotalMass (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun t _ ↦ (hasDerivAt_harmonicTotalMass t).differentiableAt.continuousAt.continuousWithinAt)
    (fun t _ ↦ harmonicTotalMass_deriv_pos t)

/-- Saturation limit $\lim_{t \to \infty} K_{\mathrm{harm}}(t) = \sqrt{2}$ (Eq. 24). -/
theorem tendsto_harmonicTotalMass_atTop : Tendsto harmonicTotalMass atTop (𝓝 (Real.sqrt 2)) := by
  have hden : Tendsto (fun t : ℝ ↦ 1 + Real.exp (-2 * t)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add tendsto_exp_neg_two_mul_atTop
  exact (Real.continuous_sqrt.tendsto 2).comp
    (by simpa [div_eq_mul_inv] using (hden.inv₀ one_ne_zero).const_mul (2 : ℝ))

/-- Survival probability decay $\lim_{t \to \infty} K_0(t) = 0$. -/
theorem tendsto_untamedHarmonicSurvivalProb_atTop :
    Tendsto untamedHarmonicSurvivalProb atTop (𝓝 0) := by
  have hcosh : Tendsto Real.cosh atTop atTop := by
    refine tendsto_atTop_mono (fun t ↦ ?_) (Real.tendsto_exp_atTop.atTop_div_const zero_lt_two)
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-t)]
  exact (by simpa using tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2) :
    Tendsto (fun y : ℝ ↦ y ^ (-(1 / 2 : ℝ))) atTop (𝓝 0)).comp hcosh

/-! ### Section 4: Normalized Density, Compensating Killing Rate, and Asymptotics (Eqs. 25-30) -/

/-- Normalized harmonic probability density
$\rho_{\mathrm{harm}}(x, t) = k_{\mathrm{harm}}(x, t) / K_{\mathrm{harm}}(t)$ (Eq. 25). -/
def harmonicNormalizedDensity (x t : ℝ) : ℝ := harmonicOriginKernel x t / harmonicTotalMass t

/-- Definitional function equality for `harmonicNormalizedDensity`. -/
theorem harmonicNormalizedDensity_def :
    harmonicNormalizedDensity = fun x t ↦ harmonicOriginKernel x t / harmonicTotalMass t := rfl

/-- Pointwise evaluation of `harmonicNormalizedDensity`. -/
@[simp, grind =]
theorem harmonicNormalizedDensity_apply (x t : ℝ) :
    harmonicNormalizedDensity x t = harmonicOriginKernel x t / harmonicTotalMass t := rfl

/-- Time-dependent compensating killing rate $\mathcal{K}(t) = (e^{2t} + 1)^{-1}$ (Eq. 27). -/
def compensatingKillingRate (t : ℝ) : ℝ := (Real.exp (2 * t) + 1)⁻¹

/-- Definitional function equality for `compensatingKillingRate`. -/
theorem compensatingKillingRate_def :
    compensatingKillingRate = fun t ↦ (Real.exp (2 * t) + 1)⁻¹ := rfl

/-- Pointwise evaluation of `compensatingKillingRate`. -/
@[simp, grind =]
theorem compensatingKillingRate_apply (t : ℝ) :
    compensatingKillingRate t = (Real.exp (2 * t) + 1)⁻¹ := rfl

/-- Quasi-stationary Gaussian density
$\rho_{*,\mathrm{quasiharm}}(x) = (2\pi)^{-1/2} e^{-x^2/2}$ (Eq. 28). -/
def harmonicQuasiStationaryDensity (x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)

/-- Definitional function equality for `harmonicQuasiStationaryDensity`. -/
theorem harmonicQuasiStationaryDensity_def : harmonicQuasiStationaryDensity = fun x ↦
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := rfl

/-- Pointwise evaluation of `harmonicQuasiStationaryDensity`. -/
@[simp, grind =]
theorem harmonicQuasiStationaryDensity_apply (x : ℝ) :
    harmonicQuasiStationaryDensity x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := rfl

/-- Conservation of probability mass $\int_{-\infty}^{\infty} \rho_{\mathrm{harm}}(x, t)\,dx = 1$
for $t > 0$. -/
theorem integral_harmonicNormalizedDensity_eq_one {t : ℝ} (ht : 0 < t) :
    (∫ x : ℝ, harmonicNormalizedDensity x t) = 1 := by
  rw [show (fun x : ℝ ↦ harmonicNormalizedDensity x t) =
      fun x : ℝ ↦ (harmonicTotalMass t)⁻¹ * harmonicOriginKernel x t from
    funext fun x ↦ by rw [harmonicNormalizedDensity_apply, div_eq_inv_mul],
    integral_const_mul, integral_harmonicOriginKernel_eq ht,
    inv_mul_cancel₀ (harmonicTotalMass_pos t).ne']

/-- Logarithmic growth rate $\frac{d}{dt} \ln K_{\mathrm{harm}}(t) = \mathcal{K}(t)$ (Eq. 27). -/
theorem hasDerivAt_log_harmonicTotalMass (t : ℝ) :
    HasDerivAt (fun s ↦ Real.log (harmonicTotalMass s)) (compensatingKillingRate t) t := by
  have hmass_pos : 0 < harmonicTotalMass t := harmonicTotalMass_pos t
  refine ((hasDerivAt_harmonicTotalMass t).log hmass_pos.ne').congr_deriv ?_
  have hmass_sq : harmonicTotalMass t ^ 2 = 2 / (1 + Real.exp (-2 * t)) := by
    rw [harmonicTotalMass_apply, Real.sq_sqrt (by positivity)]
  have hexp_prod : Real.exp (2 * t) * Real.exp (-2 * t) = 1 := by
    rw [← Real.exp_add, show 2 * t + -2 * t = 0 by ring, Real.exp_zero]
  rw [compensatingKillingRate_apply]
  set e_neg : ℝ := Real.exp (-2 * t)
  set e_pos : ℝ := Real.exp (2 * t)
  have h1 : 2 * e_neg / ((1 + e_neg) ^ 2 * harmonicTotalMass t) / harmonicTotalMass t =
      2 * e_neg / ((1 + e_neg) ^ 2 * harmonicTotalMass t ^ 2) := by
    field_simp [hmass_pos.ne']
  have hden_sq : (1 + e_neg) ^ 2 * (2 / (1 + e_neg)) = 2 * (1 + e_neg) := by
    field_simp [(by positivity : 0 < 1 + e_neg)]
  have hexp_prod' : e_neg * e_pos = 1 := by
    linarith [show e_neg * e_pos = e_pos * e_neg by ring, hexp_prod]
  rw [h1, hmass_sq, hden_sq, ← one_div, div_eq_div_iff (by positivity) (by positivity)]
  ring_nf; rw [hexp_prod']; ring

/-- Strict positivity $\mathcal{K}(t) > 0$ of the compensating killing rate. -/
theorem compensatingKillingRate_pos (t : ℝ) : 0 < compensatingKillingRate t := by
  rw [compensatingKillingRate_apply]; positivity

/-- Corrected evolution PDE for $\rho_{\mathrm{harm}}(x, t) = k_{\mathrm{harm}}(x, t) /
K_{\mathrm{harm}}(t)$ (Eq. 26 with $+\frac{1}{2}\Delta \rho$). -/
theorem harmonicNormalizedDensity_pde {t : ℝ} (ht : 0 < t) (x : ℝ) :
    deriv (fun s ↦ harmonicNormalizedDensity x s) t =
      (1 / 2 : ℝ) * deriv (deriv (fun z ↦ harmonicNormalizedDensity z t)) x -
        ((1 / 2 : ℝ) * (x ^ 2 - 1) + compensatingKillingRate t) *
          harmonicNormalizedDensity x t := by
  have hmass_pos : 0 < harmonicTotalMass t := harmonicTotalMass_pos t
  have hk_t : HasDerivAt (fun s ↦ harmonicOriginKernel x s)
      (deriv (fun s ↦ tamedHarmonicKernel 0 x s) t) t := by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (s / 2)) ((1 / 2 : ℝ) * Real.exp (t / 2)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2 : ℝ) t :=
        ((hasDerivAt_id t).div_const 2).congr_deriv (by ring)
      exact h1.exp.congr_deriv (by ring)
    have hd := hexp.fun_mul (hasDerivAt_untamedHarmonicKernel_time ht 0 x)
    simp only [harmonicOriginKernel_def, tamedHarmonicKernel_def]
    exact hd.congr_deriv hd.deriv.symm
  have hquot : deriv (fun s ↦ harmonicNormalizedDensity x s) t =
      (deriv (fun s ↦ tamedHarmonicKernel 0 x s) t * harmonicTotalMass t -
        harmonicOriginKernel x t * deriv harmonicTotalMass t) / harmonicTotalMass t ^ 2 := by
    have hd := hk_t.fun_div (hasDerivAt_harmonicTotalMass t) hmass_pos.ne'
    rw [← (hasDerivAt_harmonicTotalMass t).deriv] at hd; exact hd.deriv
  have hx_deriv : deriv (deriv (fun z ↦ harmonicNormalizedDensity z t)) x =
      deriv (deriv (fun z ↦ tamedHarmonicKernel 0 z t)) x / harmonicTotalMass t := by
    have h1 : deriv (fun z ↦ harmonicNormalizedDensity z t) = fun z ↦
        (Real.exp (t / 2) * deriv (fun w ↦ untamedHarmonicKernel 0 w t) z) /
          harmonicTotalMass t := funext fun z ↦ by
      have hz := (((hasDerivAt_untamedHarmonicKernel_space ht 0 z).const_mul
        (Real.exp (t / 2))).div_const (harmonicTotalMass t)).deriv
      rwa [← (hasDerivAt_untamedHarmonicKernel_space ht 0 z).deriv] at hz
    have h2 : deriv (deriv (fun z ↦ tamedHarmonicKernel 0 z t)) x =
        Real.exp (t / 2) * deriv (deriv (fun z ↦ untamedHarmonicKernel 0 z t)) x := by
      rw [show deriv (fun z ↦ tamedHarmonicKernel 0 z t) = fun z ↦
          Real.exp (t / 2) * deriv (fun w ↦ untamedHarmonicKernel 0 w t) z from funext fun z ↦ by
        have hz := ((hasDerivAt_untamedHarmonicKernel_space ht 0 z).const_mul
          (Real.exp (t / 2))).deriv
        rwa [← (hasDerivAt_untamedHarmonicKernel_space ht 0 z).deriv] at hz]
      have hz2 := ((hasDerivAt_untamedHarmonicKernel_space_second ht 0 x).const_mul
        (Real.exp (t / 2))).deriv
      rwa [← (hasDerivAt_untamedHarmonicKernel_space_second ht 0 x).deriv] at hz2
    rw [h1, h2]
    have hz2 := (((hasDerivAt_untamedHarmonicKernel_space_second ht 0 x).const_mul
      (Real.exp (t / 2))).div_const (harmonicTotalMass t)).deriv
    rwa [← (hasDerivAt_untamedHarmonicKernel_space_second ht 0 x).deriv] at hz2
  have hlog : deriv harmonicTotalMass t / harmonicTotalMass t = compensatingKillingRate t := by
    have hd := ((hasDerivAt_harmonicTotalMass t).log hmass_pos.ne').deriv
    rw [← (hasDerivAt_harmonicTotalMass t).deriv] at hd
    rw [← hd, (hasDerivAt_log_harmonicTotalMass t).deriv]
  have hsplit : (deriv (fun s ↦ tamedHarmonicKernel 0 x s) t * harmonicTotalMass t -
        harmonicOriginKernel x t * deriv harmonicTotalMass t) / harmonicTotalMass t ^ 2 =
      deriv (fun s ↦ tamedHarmonicKernel 0 x s) t / harmonicTotalMass t -
        (deriv harmonicTotalMass t / harmonicTotalMass t) *
          (harmonicOriginKernel x t / harmonicTotalMass t) := by field_simp [hmass_pos.ne']
  rw [hquot, hsplit, hx_deriv, tamedHarmonicKernel_pde ht 0 x, hlog,
    harmonicNormalizedDensity_apply, harmonicOriginKernel_apply]
  field_simp [hmass_pos.ne']; ring

/-- Refutation at $(x, t) = (0, 1)$ of the literal $-\frac{1}{2}\Delta \rho$ sign printed in
Eq. (26) of `killingbranching.tex` (line 300). -/
theorem eq26_literal_minus_laplacian_false :
    ¬ (deriv (fun s ↦ harmonicNormalizedDensity 0 s) 1 =
      -(1 / 2 : ℝ) * deriv (deriv (fun z ↦ harmonicNormalizedDensity z 1)) 0 -
        ((1 / 2 : ℝ) * ((0 : ℝ) ^ 2 - 1) + compensatingKillingRate 1) *
          harmonicNormalizedDensity 0 1) := by
  intro hfalse
  have htrue := harmonicNormalizedDensity_pde zero_lt_one 0
  have hlap_zero : deriv (deriv (fun z ↦ harmonicNormalizedDensity z 1)) 0 = 0 := by linarith
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have hderiv1 : deriv (fun z ↦ harmonicNormalizedDensity z 1) =
      fun z ↦ (Real.exp ((1 : ℝ) / 2) / harmonicTotalMass 1) *
        (-((z * Real.cosh 1 - 0) / Real.sinh 1) * untamedHarmonicKernel 0 z 1) := funext fun z ↦ by
    have hz := (((hasDerivAt_untamedHarmonicKernel_space h1 0 z).const_mul
      (Real.exp ((1 : ℝ) / 2))).div_const (harmonicTotalMass 1)).deriv
    simpa [harmonicNormalizedDensity_def, harmonicOriginKernel_def, tamedHarmonicKernel_def,
      div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hz
  have hderiv2 : deriv (deriv (fun z ↦ harmonicNormalizedDensity z 1)) 0 =
      (Real.exp ((1 : ℝ) / 2) / harmonicTotalMass 1) *
        (-(Real.cosh 1 / Real.sinh 1) * untamedHarmonicKernel 0 0 1) := by
    rw [hderiv1]
    have hz2 := ((hasDerivAt_untamedHarmonicKernel_space_second h1 0 0).const_mul
      (Real.exp ((1 : ℝ) / 2) / harmonicTotalMass 1)).deriv
    rw [show deriv (fun z ↦ untamedHarmonicKernel 0 z 1) =
        fun z ↦ -((z * Real.cosh 1 - 0) / Real.sinh 1) * untamedHarmonicKernel 0 z 1 from
      funext fun z ↦ (hasDerivAt_untamedHarmonicKernel_space h1 0 z).deriv] at hz2
    simpa using hz2
  rw [hlap_zero] at hderiv2
  have hsh_pos : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr h1
  have hcosh_pos : 0 < Real.cosh 1 := Real.cosh_pos 1
  have hmass_pos : 0 < harmonicTotalMass 1 := harmonicTotalMass_pos 1
  have hk_pos : 0 < untamedHarmonicKernel 0 0 1 := untamedHarmonicKernel_pos h1 0 0
  have hpos : 0 < (Real.exp ((1 : ℝ) / 2) / harmonicTotalMass 1) *
      ((Real.cosh 1 / Real.sinh 1) * untamedHarmonicKernel 0 0 1) := by positivity
  linarith

/-- Relaxation to the quasi-stationary standard Gaussian density
$\rho_{\mathrm{harm}}(x, t) \to (2\pi)^{-1/2} e^{-x^2/2}$ as $t \to \infty$ (Eq. 28). -/
theorem tendsto_harmonicNormalizedDensity_atTop (x : ℝ) :
    Tendsto (fun t ↦ harmonicNormalizedDensity x t) atTop
      (𝓝 (harmonicQuasiStationaryDensity x)) := by
  have hdiv := (tendsto_harmonicOriginKernel_atTop x).div tendsto_harmonicTotalMass_atTop
    (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2)).ne'
  have hlim : harmonicAsymptoticProfile x / Real.sqrt 2 = harmonicQuasiStationaryDensity x := by
    rw [harmonicAsymptoticProfile_apply, harmonicQuasiStationaryDensity_apply,
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2), mul_inv]; ring
  rwa [hlim] at hdiv

private lemma abs_le_of_hasDerivAt_zero {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t)
    (hg0 : g 0 = 0) {k : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ s ∈ Icc (-1 : ℝ) 1, |g' s| ≤ M * |s| ^ k) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    |g t| ≤ M * |t| ^ (k + 1) := by
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' ht_neg
      (fun s _ ↦ (hg s).differentiableAt.continuousAt.continuousWithinAt) (fun s _ ↦ hg s)
    have hgt : g t = -g' c * (-t) := by
      have : g' c = (g 0 - g t) / (0 - t) := hslope
      rw [hg0] at this; field_simp [ht_neg.ne] at this; linarith
    have hc_abs : |c| ≤ |t| := by
      rw [abs_of_neg ht_neg, abs_le]; constructor <;> linarith [hc.1, hc.2]
    rw [hgt, abs_mul, abs_neg, abs_of_pos (neg_pos.mpr ht_neg), ← abs_of_neg ht_neg, pow_succ]
    calc |g' c| * |t| ≤ (M * |c| ^ k) * |t| :=
          mul_le_mul_of_nonneg_right (hb c ⟨by linarith [ht.1, hc.1], by linarith [hc.2]⟩)
            (abs_nonneg t)
      _ ≤ (M * |t| ^ k) * |t| := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg c) hc_abs k) hM) (abs_nonneg t)
      _ = M * (|t| ^ k * |t|) := by ring
  · simp [hg0]
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' ht_pos
      (fun s _ ↦ (hg s).differentiableAt.continuousAt.continuousWithinAt) (fun s _ ↦ hg s)
    have hgt : g t = g' c * t := by
      have : g' c = (g t - g 0) / (t - 0) := hslope
      rw [hg0] at this; field_simp [ht_pos.ne'] at this; linarith
    have hc_abs : |c| ≤ |t| := by
      rw [abs_of_pos ht_pos, abs_le]; constructor <;> linarith [hc.1, hc.2]
    rw [hgt, abs_mul, abs_of_pos ht_pos, ← abs_of_pos ht_pos, pow_succ]
    calc |g' c| * |t| ≤ (M * |c| ^ k) * |t| :=
          mul_le_mul_of_nonneg_right (hb c ⟨by linarith [hc.1], by linarith [hc.2, ht.2]⟩)
            (abs_nonneg t)
      _ ≤ (M * |t| ^ k) * |t| := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg c) hc_abs k) hM) (abs_nonneg t)
      _ = M * (|t| ^ k * |t|) := by ring

/-- Small-time Taylor expansion $K_{\mathrm{harm}}(t) = 1 + \frac{t}{2} - \frac{t^2}{8} + O(t^3)$
as $t \to 0$ (Eq. 29). -/
theorem harmonicTotalMass_taylor_asymptotics : Asymptotics.IsBigO (𝓝 (0 : ℝ))
    (fun t ↦ harmonicTotalMass t - (1 + t / 2 - t ^ 2 / 8)) (fun t ↦ t ^ 3) := by
  let r : ℝ → ℝ := fun t ↦ Real.exp (-2 * t) - (1 - 2 * t + 2 * t ^ 2)
  let r1 : ℝ → ℝ := fun t ↦ -2 * Real.exp (-2 * t) - (-2 + 4 * t)
  let r2 : ℝ → ℝ := fun t ↦ 4 * Real.exp (-2 * t) - 4
  have hexp_d : ∀ t, HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t :=
    fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2 : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
      exact h1.exp.congr_deriv (by ring)
  have hr_d : ∀ t, HasDerivAt r (r1 t) t := fun t ↦ by
    have hp : HasDerivAt (fun s : ℝ ↦ 1 - 2 * s + 2 * s ^ 2) (-2 + 4 * t) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - 2 * s) (-2 : ℝ) t := by
        simpa using ((hasDerivAt_id t).const_mul 2).const_sub 1
      have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 2) (4 * t) t := by
        refine ((hasDerivAt_pow 2 t).const_mul 2).congr_deriv ?_; ring
      exact h1.add h2
    exact (hexp_d t).sub hp
  have hr1_d : ∀ t, HasDerivAt r1 (r2 t) t := fun t ↦ by
    have hp : HasDerivAt (fun s : ℝ ↦ -2 + 4 * s) (4 : ℝ) t := by
      simpa using ((hasDerivAt_id t).const_mul 4).const_add (-2 : ℝ)
    exact ((hexp_d t).const_mul (-2 : ℝ)).congr_deriv (by ring) |>.sub hp
  have hr2_d : ∀ t, HasDerivAt r2 (-8 * Real.exp (-2 * t)) t := fun t ↦ by
    dsimp only [r2]
    exact (((hexp_d t).const_mul 4).sub_const 4).congr_deriv (by ring)
  set M : ℝ := 8 * Real.exp 2
  have hM : 0 ≤ M := by positivity
  have hr2_b : ∀ s ∈ Icc (-1 : ℝ) 1, |r2 s| ≤ M * |s| ^ 1 := fun s hs ↦ by
    refine abs_le_of_hasDerivAt_zero hr2_d (by simp [r2]) hM (fun u hu ↦ ?_) hs
    rw [pow_zero, mul_one, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 8),
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hu.1])) (by norm_num)
  have hr1_b : ∀ s ∈ Icc (-1 : ℝ) 1, |r1 s| ≤ M * |s| ^ 2 := fun s hs ↦
    abs_le_of_hasDerivAt_zero hr1_d (by simp [r1]) hM hr2_b hs
  have hr_b : ∀ t ∈ Icc (-1 : ℝ) 1, |r t| ≤ M * |t| ^ 3 := fun t ht ↦
    abs_le_of_hasDerivAt_zero hr_d (by simp [r]) hM hr1_b ht
  rw [Asymptotics.isBigO_iff]
  refine ⟨(8 / 3 : ℝ) * (4 + 4 * M), ?_⟩
  filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with t ht
  have ht2 : 0 ≤ t ^ 2 ∧ t ^ 2 ≤ 1 := ⟨sq_nonneg t, by nlinarith [ht.1, ht.2]⟩
  have ht3 : -1 ≤ t ^ 3 ∧ t ^ 3 ≤ 1 := ⟨by nlinarith [ht.1, ht2.2], by nlinarith [ht.2, ht2.2]⟩
  have hp_ge : 3 / 8 ≤ 1 + t / 2 - t ^ 2 / 8 := by linarith [ht.1, ht2.2]
  have hden_ge : 3 / 8 ≤ harmonicTotalMass t + (1 + t / 2 - t ^ 2 / 8) := by
    linarith [harmonicTotalMass_pos t]
  have hdiff_eq : harmonicTotalMass t - (1 + t / 2 - t ^ 2 / 8) =
      (2 - (1 + Real.exp (-2 * t)) * (1 + t / 2 - t ^ 2 / 8) ^ 2) /
        ((1 + Real.exp (-2 * t)) * (harmonicTotalMass t + (1 + t / 2 - t ^ 2 / 8))) := by
    have hmsq : harmonicTotalMass t ^ 2 = 2 / (1 + Real.exp (-2 * t)) := by
      rw [harmonicTotalMass_apply, Real.sq_sqrt (by positivity)]
    have hden1_ne : 1 + Real.exp (-2 * t) ≠ 0 := by positivity
    have hden2_ne : harmonicTotalMass t + (1 + t / 2 - t ^ 2 / 8) ≠ 0 := by linarith
    have hnum_split : 2 - (1 + Real.exp (-2 * t)) * (1 + t / 2 - t ^ 2 / 8) ^ 2 =
        (1 + Real.exp (-2 * t)) * (harmonicTotalMass t ^ 2 - (1 + t / 2 - t ^ 2 / 8) ^ 2) := by
      rw [hmsq]; field_simp [hden1_ne]
    rw [hnum_split, mul_div_mul_left _ _ hden1_ne, sq_sub_sq, mul_div_cancel_left₀ _ hden2_ne]
  have hnum_id : 2 - (1 + Real.exp (-2 * t)) * (1 + t / 2 - t ^ 2 / 8) ^ 2 =
      t ^ 3 * (-(7 / 4 : ℝ) - (9 / 32 : ℝ) * t + (9 / 32 : ℝ) * t ^ 2 - (1 / 32 : ℝ) * t ^ 3) -
        r t * (1 + t - t ^ 3 / 8 + t ^ 4 / 64) := by dsimp only [r]; ring
  have hpoly1_le : |-(7 / 4 : ℝ) - (9 / 32 : ℝ) * t + (9 / 32 : ℝ) * t ^ 2 -
      (1 / 32 : ℝ) * t ^ 3| ≤ 4 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  have hpoly2_le : |1 + t - t ^ 3 / 8 + t ^ 4 / 64| ≤ 4 := by
    have ht4 : 0 ≤ t ^ 4 ∧ t ^ 4 ≤ 1 := ⟨by positivity, by nlinarith [ht2.2]⟩
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  have hnum_le : |2 - (1 + Real.exp (-2 * t)) * (1 + t / 2 - t ^ 2 / 8) ^ 2| ≤
      (4 + 4 * M) * |t| ^ 3 := by
    rw [hnum_id]
    calc |t ^ 3 * (-(7 / 4 : ℝ) - (9 / 32 : ℝ) * t + (9 / 32 : ℝ) * t ^ 2 -
            (1 / 32 : ℝ) * t ^ 3) - r t * (1 + t - t ^ 3 / 8 + t ^ 4 / 64)|
        ≤ |t ^ 3 * (-(7 / 4 : ℝ) - (9 / 32 : ℝ) * t + (9 / 32 : ℝ) * t ^ 2 -
            (1 / 32 : ℝ) * t ^ 3)| + |r t * (1 + t - t ^ 3 / 8 + t ^ 4 / 64)| := abs_sub _ _
      _ = |t| ^ 3 * |-(7 / 4 : ℝ) - (9 / 32 : ℝ) * t + (9 / 32 : ℝ) * t ^ 2 -
            (1 / 32 : ℝ) * t ^ 3| + |r t| * |1 + t - t ^ 3 / 8 + t ^ 4 / 64| := by
            rw [abs_mul, abs_mul, abs_pow]
      _ ≤ |t| ^ 3 * 4 + (M * |t| ^ 3) * 4 := add_le_add
            (mul_le_mul_of_nonneg_left hpoly1_le (by positivity))
            (mul_le_mul (hr_b t ht) hpoly2_le (abs_nonneg _) (by positivity))
      _ = (4 + 4 * M) * |t| ^ 3 := by ring
  have hden_prod : 3 / 8 ≤ (1 + Real.exp (-2 * t)) *
      (harmonicTotalMass t + (1 + t / 2 - t ^ 2 / 8)) := by
    have h1 : 1 ≤ 1 + Real.exp (-2 * t) := by linarith [Real.exp_pos (-2 * t)]
    nlinarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, hdiff_eq, abs_div,
    abs_of_pos (by linarith : 0 < (1 + Real.exp (-2 * t)) *
      (harmonicTotalMass t + (1 + t / 2 - t ^ 2 / 8))),
    div_le_iff₀ (by linarith)]
  calc |2 - (1 + Real.exp (-2 * t)) * (1 + t / 2 - t ^ 2 / 8) ^ 2|
      ≤ (4 + 4 * M) * |t| ^ 3 := hnum_le
    _ = ((8 / 3 : ℝ) * (4 + 4 * M) * |t| ^ 3) * (3 / 8) := by ring
    _ ≤ ((8 / 3 : ℝ) * (4 + 4 * M) * |t| ^ 3) *
          ((1 + Real.exp (-2 * t)) * (harmonicTotalMass t + (1 + t / 2 - t ^ 2 / 8))) :=
        mul_le_mul_of_nonneg_left hden_prod (by positivity)

/-- Short-time cloning/birth rate $-\mathcal{V}(0) = \frac{1}{2}$ at the release origin $x = 0$
for the shifted harmonic potential $\mathcal{V}(x) = \frac{1}{2}(x^2 - 1)$ (Eq. 30). -/
theorem harmonicBirthRate_at_origin : -((1 / 2 : ℝ) * ((0 : ℝ) ^ 2 - 1)) = 1 / 2 := by norm_num

end Papers.arxiv_2403_07164
