module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nour-eddine Toutlini, Abdelaziz Beljadid, and
   Azzeddine Soulaïmani, "A semi-implicit second-order temporal scheme for solving the pressure
   head-based form of Richards' and advection-dispersion equations", arXiv:2404.03603 (v3),
   https://arxiv.org/abs/2404.03603. Dedicated to the public domain (2024) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03603.Constitutive
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Error Metrics, Analytical Green–Ampt Solutions, and Application Scenarios

Formalization of the empirical $L^2$ convergence order, relative $L^2$ error, relative mass
balance error ($\mathrm{MBE}$), two-dimensional analytical Green–Ampt infiltration Fourier series
(Test 1 and Test 2) with summability and exact boundary-condition verification, the heterogeneous
L-shaped hydraulic conductivity field, the soil salt Cauchy inflow condition, and the three
surface drip-fertigation strategies from Toutlini, Beljadid, and Soulaïmani (`arXiv:2404.03603v3`).

## Main declarations

- **Error & mass-balance metrics**: `empiricalConvergenceOrder`,
  `empiricalConvergenceOrder_pow`, `relativeL2Error`, `totalWaterMass`, `massBalanceChange`,
  `relativeMassBalanceError`, `relativeMassBalanceError_eq_zero`.
- **2D Green–Ampt analytical infiltration**: `gaZeta`, `gaDiffusivityParam`, `gaLambda`,
  `gaBeta`, `gaDecayRate`, `gaSeriesTerm`, `summable_gaSeriesTerm`, `gaPsi0Test1`,
  `gaPsi0Test2`, `gaHeadTest1`, `gaHeadTest2`, `gaHeadTest1_left_eq`, `gaHeadTest1_right_eq`,
  `gaHeadTest1_bottom_eq`, `gaHeadTest2_bottom_eq`, `gaHeadTest2_left_eq`,
  `gaHeadTest2_right_eq`.
- **Heterogeneous & solute-transport scenarios**: `heterogeneousLShapeKs`,
  `saltCauchyInflowFlux`, `NitrateFertigationStrategy`, `fertigationWindow`,
  `fertigationWindow_subset_Icc`.

## Source correspondence

- `main.tex` (Eq. (4.1), line 130): `empiricalConvergenceOrder`,
  `empiricalConvergenceOrder_pow`.
- `Docts/numerical_tests.tex` (lines 38–91, Eq. (4.10)): `gaZeta`, `gaDiffusivityParam`,
  `gaLambda`, `gaBeta`, `gaDecayRate`, `gaSeriesTerm`, `summable_gaSeriesTerm`, `gaPsi0Test1`,
  `gaPsi0Test2`, `gaHeadTest1`, `gaHeadTest2`, `totalWaterMass`, `massBalanceChange`,
  `relativeMassBalanceError`, `relativeMassBalanceError_eq_zero`.
- `Docts/Heter.tex` (lines 32–35): `heterogeneousLShapeKs`, `relativeL2Error`.
- `Docts/SolutePENNS.tex` (line 7): `saltCauchyInflowFlux`.
- `Docts/Nitrate.tex` (lines 89–94): `NitrateFertigationStrategy`, `fertigationWindow`,
  `fertigationWindow_subset_Icc`.

## Formalization notes

- Statement note: `Docts/numerical_tests.tex:54` writes $\Psi(x, z, t=0) = \Psi(x=0, z, t) = \Psi_d$
  when describing Test 2's bottom Dirichlet condition (line 49); `gaHeadTest2` satisfies both
  the bottom condition $\Psi(x, 0, t) = \Psi_d$ (`gaHeadTest2_bottom_eq`) and the lateral
  vanishing $\Psi(0, z, t) = \Psi(L, z, t) = \Psi_d$ (`gaHeadTest2_left_eq`,
  `gaHeadTest2_right_eq`).
- Statement note: `Docts/Nitrate.tex:84` describes Strategy (C) as $1/8$ water, $1/2$ fertilizer,
  and the "remaining $3/4$" water (where $1 - 1/8 - 1/2 = 3/8$), and `Imgs/Strategies.pdf` labels
  the $180^\circ$ semicircle endpoint $255\;\mathrm{min}$ instead of $5T/8 = 225\;\mathrm{min}$;
  `fertigationWindow .strategyC T` models the $1/2$-duration window $[T/8, 5T/8]$.
-/

public section

namespace Papers.arxiv_2404_03603

open MeasureTheory

/-! ### Part 1: Empirical Convergence Order and Relative Mass Balance Error -/

section ErrorMetrics

/-- Empirical order of convergence $p = \ln(\|u - u_h\|_{L^2} / \|u - u_{h/k}\|_{L^2}) / \ln(k)$
between consecutive refinement levels with factor $k > 1$. -/
noncomputable def empiricalConvergenceOrder (eH eHk k : ℝ) : ℝ :=
  Real.log (eH / eHk) / Real.log k

/-- Definitional unfolding of `empiricalConvergenceOrder`. -/
lemma empiricalConvergenceOrder_def (eH eHk k : ℝ) :
    empiricalConvergenceOrder eH eHk k = Real.log (eH / eHk) / Real.log k := by rfl

/-- Exact order recovery: if $\|u - u_h\|_{L^2} = C h^r$ and $\|u - u_{h/k}\|_{L^2} = C (h/k)^r$
with $C > 0$, $h > 0$, and $k > 1$, then `empiricalConvergenceOrder` equals $r$. -/
theorem empiricalConvergenceOrder_pow {C h k r : ℝ} (hC : 0 < C) (hh : 0 < h) (hk : 1 < k) :
    empiricalConvergenceOrder (C * h ^ r) (C * (h / k) ^ r) k = r := by
  have hk_pos : 0 < k := zero_lt_one.trans hk
  have hlogk : Real.log k ≠ 0 := (Real.log_pos hk).ne'
  have hratio : (C * h ^ r) / (C * (h / k) ^ r) = k ^ r := by
    rw [mul_div_mul_left _ _ hC.ne', Real.div_rpow hh.le hk_pos.le,
      div_div_eq_mul_div, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hh r).ne']
  rw [empiricalConvergenceOrder_def, hratio, Real.log_rpow hk_pos,
    mul_div_cancel_right₀ _ hlogk]

/-- Relative $L^2$ error $\|u_{\mathrm{ref},h} - u_h\|_{L^2} / \|u_{\mathrm{ref},h}\|_{L^2}$. -/
noncomputable def relativeL2Error (uRefNorm diffNorm : ℝ) : ℝ :=
  diffNorm / uRefNorm

/-- Definitional unfolding of `relativeL2Error`. -/
lemma relativeL2Error_def (uRefNorm diffNorm : ℝ) :
    relativeL2Error uRefNorm diffNorm = diffNorm / uRefNorm := by rfl

/-- Total water mass $\int_\Omega \theta(\mathbf{x})\,d\mathbf{x}$ stored in $\Omega$. -/
noncomputable def totalWaterMass {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (θ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x in Ω, θ x ∂μ

/-- Definitional unfolding of `totalWaterMass`. -/
lemma totalWaterMass_def {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (θ : EuclideanSpace ℝ (Fin d) → ℝ) :
    totalWaterMass μ Ω θ = ∫ x in Ω, θ x ∂μ := by rfl

/-- Net water mass change $\mathrm{MB}(t) = \int_\Omega [\theta(\mathbf{x}, t) -
\theta_0(\mathbf{x})]\,d\mathbf{x}$ relative to the initial moisture profile $\theta_0$. -/
noncomputable def massBalanceChange {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (θ θ0 : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x in Ω, (θ x - θ0 x) ∂μ

/-- Definitional unfolding of `massBalanceChange`. -/
lemma massBalanceChange_def {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (θ θ0 : EuclideanSpace ℝ (Fin d) → ℝ) :
    massBalanceChange μ Ω θ θ0 = ∫ x in Ω, (θ x - θ0 x) ∂μ := by rfl

/-- Percentage relative mass balance error
$\mathrm{MBE}(t) = |1 - \mathrm{MB}_{\mathrm{num}}(t) / \mathrm{MB}_{\mathrm{ex}}(t)| \times 100$.
-/
noncomputable def relativeMassBalanceError (mbNum mbEx : ℝ) : ℝ :=
  |1 - mbNum / mbEx| * 100

/-- Exact mass conservation (`mbNum = mbEx` with `mbEx ≠ 0`) yields zero relative mass balance
error. -/
theorem relativeMassBalanceError_eq_zero {mbNum mbEx : ℝ} (hmb : mbEx ≠ 0)
    (heq : mbNum = mbEx) :
    relativeMassBalanceError mbNum mbEx = 0 := by
  rw [relativeMassBalanceError, heq, div_self hmb, sub_self, abs_zero, zero_mul]

example : relativeMassBalanceError 0 1 = 100 := by
  norm_num [relativeMassBalanceError]

end ErrorMetrics

/-! ### Part 2: Analytical 2D Green–Ampt Infiltration Solutions -/

section GreenAmptAnalytical

/-- Background saturation ratio $\zeta = \exp(\alpha_v \Psi_d)$ for the Gardner Green–Ampt
analytical solution. -/
noncomputable def gaZeta (αv ψd : ℝ) : ℝ := Real.exp (αv * ψd)
lemma gaZeta_def (αv ψd : ℝ) : gaZeta αv ψd = Real.exp (αv * ψd) := by rfl

/-- Diffusivity parameter $d = \alpha_v \phi / K_s$ in the linearized Gardner Richards equation. -/
noncomputable def gaDiffusivityParam (αv φ kS : ℝ) : ℝ := αv * φ / kS
lemma gaDiffusivityParam_def (αv φ kS : ℝ) : gaDiffusivityParam αv φ kS = αv * φ / kS := by rfl

/-- Vertical Fourier eigenvalue $\lambda_p = \pi p / L$ for mode $p \in \mathbb{N}$. -/
noncomputable def gaLambda (L : ℝ) (p : ℕ) : ℝ := Real.pi * (p : ℝ) / L
lemma gaLambda_def (L : ℝ) (p : ℕ) : gaLambda L p = Real.pi * (p : ℝ) / L := by rfl

/-- Horizontal-vertical wavenumber $\beta_i = \sqrt{\alpha_v^2 / 4 + (i \pi / L)^2}$. -/
noncomputable def gaBeta (αv L : ℝ) (i : ℕ) : ℝ :=
  Real.sqrt (αv ^ 2 / 4 + ((i : ℝ) * Real.pi / L) ^ 2)
lemma gaBeta_def (αv L : ℝ) (i : ℕ) :
    gaBeta αv L i = Real.sqrt (αv ^ 2 / 4 + ((i : ℝ) * Real.pi / L) ^ 2) := by rfl

/-- Temporal modal decay rate $\nu_{ip} = (\beta_i^2 + \lambda_p^2) / d$. -/
noncomputable def gaDecayRate (αv φ kS L : ℝ) (i p : ℕ) : ℝ :=
  (gaBeta αv L i ^ 2 + gaLambda L p ^ 2) / gaDiffusivityParam αv φ kS
lemma gaDecayRate_def (αv φ kS L : ℝ) (i p : ℕ) :
    gaDecayRate αv φ kS L i p =
      (gaBeta αv L i ^ 2 + gaLambda L p ^ 2) / gaDiffusivityParam αv φ kS := by rfl

/-- $p$-th Fourier modal summand
$(-1)^p \frac{\lambda_p}{\nu_{ip}} \sin(\lambda_p z) \exp(-\nu_{ip} t)$ in the 2D Green–Ampt
analytical solution. -/
noncomputable def gaSeriesTerm (αv φ kS L z t : ℝ) (i p : ℕ) : ℝ :=
  (-1 : ℝ) ^ p * (gaLambda L p / gaDecayRate αv φ kS L i p) *
    Real.sin (gaLambda L p * z) * Real.exp (-gaDecayRate αv φ kS L i p * t)
lemma gaSeriesTerm_def (αv φ kS L z t : ℝ) (i p : ℕ) :
    gaSeriesTerm αv φ kS L z t i p =
      (-1 : ℝ) ^ p * (gaLambda L p / gaDecayRate αv φ kS L i p) *
        Real.sin (gaLambda L p * z) * Real.exp (-gaDecayRate αv φ kS L i p * t) := by rfl

/-- The $p = 0$ Fourier term vanishes identically because $\lambda_0 = 0$. -/
@[simp, grind =]
lemma gaSeriesTerm_zero (αv φ kS L z t : ℝ) (i : ℕ) :
    gaSeriesTerm αv φ kS L z t i 0 = 0 := by
  simp [gaSeriesTerm, gaLambda]

/-- At $z = 0$, every Fourier modal term vanishes because $\sin(0) = 0$. -/
@[simp, grind =]
lemma gaSeriesTerm_z_zero (αv φ kS L t : ℝ) (i p : ℕ) :
    gaSeriesTerm αv φ kS L 0 t i p = 0 := by
  simp [gaSeriesTerm]

/-- Positivity of `gaDiffusivityParam` for physical soil parameters. -/
lemma gaDiffusivityParam_pos {αv φ kS : ℝ} (hα : 0 < αv) (hφ : 0 < φ) (hk : 0 < kS) :
    0 < gaDiffusivityParam αv φ kS := by
  rw [gaDiffusivityParam]; positivity

/-- Positivity of `gaDecayRate` for physical soil parameters, $L > 0$, and $p \ge 1$. -/
lemma gaDecayRate_pos {αv φ kS L : ℝ} (hα : 0 < αv) (hφ : 0 < φ) (hk : 0 < kS)
    (hL : 0 < L) (i : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    0 < gaDecayRate αv φ kS L i p := by
  have hd : 0 < gaDiffusivityParam αv φ kS := gaDiffusivityParam_pos hα hφ hk
  have hb : 0 ≤ gaBeta αv L i ^ 2 := sq_nonneg _
  have hlam : 0 < gaLambda L p := by
    rw [gaLambda]
    have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hp)
    positivity
  rw [gaDecayRate]; positivity

/-- Exponential-decay summability of the 2D Green–Ampt Fourier series for all $t > 0$ under
physical soil parameters $\alpha_v > 0$, $\phi > 0$, $K_s > 0$, and domain side length $L > 0$. -/
theorem summable_gaSeriesTerm {αv φ kS L z t : ℝ}
    (hα : 0 < αv) (hφ : 0 < φ) (hk : 0 < kS) (hL : 0 < L) (ht : 0 < t) (i : ℕ) :
    Summable (fun p : ℕ ↦ gaSeriesTerm αv φ kS L z t i p) := by
  let d := gaDiffusivityParam αv φ kS
  have hd : 0 < d := gaDiffusivityParam_pos hα hφ hk
  let c : ℝ := (Real.pi ^ 2 / (L ^ 2 * d)) * t
  have hc : 0 < c := by have := Real.pi_pos; positivity
  let M : ℝ := L * d / Real.pi
  have hM : 0 ≤ M := by have := Real.pi_pos; positivity
  have hgeom : Summable (fun p : ℕ ↦ M * (Real.exp (-c)) ^ p) :=
    (summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (by linarith))).mul_left M
  refine Summable.of_norm_bounded hgeom fun p ↦ ?_
  rcases eq_or_ne p 0 with rfl | hp0
  · simp only [gaSeriesTerm_zero, norm_zero, pow_zero, mul_one]; positivity
  · have hp1 : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr hp0
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hp1)
    have hnu_pos : 0 < gaDecayRate αv φ kS L i p := gaDecayRate_pos hα hφ hk hL i hp1
    have hlam_pos : 0 < gaLambda L p := by rw [gaLambda]; have := Real.pi_pos; positivity
    have hnu_ge : gaLambda L p ^ 2 / d ≤ gaDecayRate αv φ kS L i p := by
      rw [gaDecayRate]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) hd.le
    have hamp : gaLambda L p / gaDecayRate αv φ kS L i p ≤ M := by
      have h1 : gaLambda L p / gaDecayRate αv φ kS L i p ≤
          gaLambda L p / (gaLambda L p ^ 2 / d) :=
        div_le_div_of_nonneg_left hlam_pos.le (by positivity) hnu_ge
      have h2 : gaLambda L p / (gaLambda L p ^ 2 / d) = d / gaLambda L p := by
        field_simp [hlam_pos.ne']
      have h3 : d / gaLambda L p = M / (p : ℝ) := by
        simp only [M, gaLambda]; field_simp [hL.ne', Real.pi_ne_zero, hp_pos.ne']
      have hp_ge1 : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp1
      exact h1.trans ((h2.trans h3).le.trans (div_le_self hM hp_ge1))
    have hexp_le : Real.exp (-gaDecayRate αv φ kS L i p * t) ≤ (Real.exp (-c)) ^ p := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      have hlam_sq : gaLambda L p ^ 2 / d = (Real.pi ^ 2 / (L ^ 2 * d)) * (p : ℝ) ^ 2 := by
        rw [gaLambda]; ring
      have hp_ge1 : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp1
      have hp_le_sq : (p : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
      have hct : c * (p : ℝ) ≤ gaDecayRate αv φ kS L i p * t := by
        have hstep1 : c * (p : ℝ) = (Real.pi ^ 2 / (L ^ 2 * d)) * (p : ℝ) * t := by
          simp only [c]; ring
        have hstep2 : (Real.pi ^ 2 / (L ^ 2 * d)) * (p : ℝ) * t ≤
            (Real.pi ^ 2 / (L ^ 2 * d)) * (p : ℝ) ^ 2 * t := by
          have := Real.pi_pos; gcongr
        nlinarith [mul_le_mul_of_nonneg_right hnu_ge ht.le]
      have hneg : (p : ℝ) * -c = -(c * (p : ℝ)) := by ring
      linarith
    rw [Real.norm_eq_abs, gaSeriesTerm, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_of_pos (div_pos hlam_pos hnu_pos)]
    have hsin : |Real.sin (gaLambda L p * z)| ≤ 1 := Real.abs_sin_le_one _
    have hexp_abs : |Real.exp (-gaDecayRate αv φ kS L i p * t)| =
        Real.exp (-gaDecayRate αv φ kS L i p * t) := abs_of_pos (Real.exp_pos _)
    rw [hexp_abs]
    have h1 : (gaLambda L p / gaDecayRate αv φ kS L i p) * |Real.sin (gaLambda L p * z)| ≤
        M * 1 := mul_le_mul hamp hsin (abs_nonneg _) hM
    exact (mul_le_mul h1 hexp_le (Real.exp_nonneg _) (by positivity)).trans_eq (by ring)

/-- Auxiliary vertical-temporal modal factor
$\frac{\sinh(\beta_i z)}{\sinh(\beta_i L)} + \frac{2}{L d}\sum_{p=1}^\infty (-1)^p
\frac{\lambda_p}{\nu_{ip}}\sin(\lambda_p z)\exp(-\nu_{ip} t)$. -/
noncomputable def gaVerticalModalFactor (αv φ kS L z t : ℝ) (i : ℕ) : ℝ :=
  Real.sinh (gaBeta αv L i * z) / Real.sinh (gaBeta αv L i * L) +
    (2 / (L * gaDiffusivityParam αv φ kS)) * ∑' p : ℕ, gaSeriesTerm αv φ kS L z t i p
lemma gaVerticalModalFactor_def (αv φ kS L z t : ℝ) (i : ℕ) :
    gaVerticalModalFactor αv φ kS L z t i =
      Real.sinh (gaBeta αv L i * z) / Real.sinh (gaBeta αv L i * L) +
        (2 / (L * gaDiffusivityParam αv φ kS)) * ∑' p : ℕ, gaSeriesTerm αv φ kS L z t i p := by
  rfl

/-- Kirchhoff perturbation function $\Psi_0(x, z, t)$ for Test 1 (four-sided Dirichlet
boundary conditions). -/
noncomputable def gaPsi0Test1 (αv φ kS L ψd x z t : ℝ) : ℝ :=
  (1 - gaZeta αv ψd) * Real.exp ((αv / 2) * (L - z)) *
    ((3 / 4) * Real.sin (Real.pi * x / L) * gaVerticalModalFactor αv φ kS L z t 1 -
      (1 / 4) * Real.sin (3 * Real.pi * x / L) * gaVerticalModalFactor αv φ kS L z t 3)
lemma gaPsi0Test1_def (αv φ kS L ψd x z t : ℝ) :
    gaPsi0Test1 αv φ kS L ψd x z t =
      (1 - gaZeta αv ψd) * Real.exp ((αv / 2) * (L - z)) *
        ((3 / 4) * Real.sin (Real.pi * x / L) * gaVerticalModalFactor αv φ kS L z t 1 -
          (1 / 4) * Real.sin (3 * Real.pi * x / L) * gaVerticalModalFactor αv φ kS L z t 3) := by
  rfl

/-- Kirchhoff perturbation function $\Psi_0(x, z, t)$ for Test 2 (lateral no-flux, top and
bottom Dirichlet boundary conditions). -/
noncomputable def gaPsi0Test2 (αv φ kS L ψd x z t : ℝ) : ℝ :=
  (1 - gaZeta αv ψd) * Real.sin (Real.pi * x / L) * Real.exp ((αv / 2) * (L - z)) *
    gaVerticalModalFactor αv φ kS L z t 1
lemma gaPsi0Test2_def (αv φ kS L ψd x z t : ℝ) :
    gaPsi0Test2 αv φ kS L ψd x z t =
      (1 - gaZeta αv ψd) * Real.sin (Real.pi * x / L) * Real.exp ((αv / 2) * (L - z)) *
        gaVerticalModalFactor αv φ kS L z t 1 := by rfl

/-- Analytical pressure head $\Psi(x, z, t) = \psi_c \log(\zeta + \Psi_0(x, z, t))$ for Test 1. -/
noncomputable def gaHeadTest1 (αv φ kS L ψd x z t : ℝ) : ℝ :=
  gardnerCapillaryRise αv * Real.log (gaZeta αv ψd + gaPsi0Test1 αv φ kS L ψd x z t)
lemma gaHeadTest1_def (αv φ kS L ψd x z t : ℝ) :
    gaHeadTest1 αv φ kS L ψd x z t =
      gardnerCapillaryRise αv * Real.log (gaZeta αv ψd + gaPsi0Test1 αv φ kS L ψd x z t) := by rfl

/-- Analytical pressure head $\Psi(x, z, t) = \psi_c \log(\zeta + \Psi_0(x, z, t))$ for Test 2. -/
noncomputable def gaHeadTest2 (αv φ kS L ψd x z t : ℝ) : ℝ :=
  gardnerCapillaryRise αv * Real.log (gaZeta αv ψd + gaPsi0Test2 αv φ kS L ψd x z t)
lemma gaHeadTest2_def (αv φ kS L ψd x z t : ℝ) :
    gaHeadTest2 αv φ kS L ψd x z t =
      gardnerCapillaryRise αv * Real.log (gaZeta αv ψd + gaPsi0Test2 αv φ kS L ψd x z t) := by rfl

/-- Left boundary condition $\Psi(0, z, t) = \Psi_d$ for Test 1 when $\alpha_v \ne 0$. -/
theorem gaHeadTest1_left_eq {αv : ℝ} (hα : αv ≠ 0) (φ kS L ψd z t : ℝ) :
    gaHeadTest1 αv φ kS L ψd 0 z t = ψd := by
  simp only [gaHeadTest1, gaPsi0Test1, zero_div, mul_zero, Real.sin_zero, zero_mul, sub_self,
    add_zero, gaZeta, gardnerCapillaryRise_def, Real.log_exp]
  field_simp [hα]

/-- Right boundary condition $\Psi(L, z, t) = \Psi_d$ for Test 1 when $\alpha_v \ne 0$ and
$L \ne 0$. -/
theorem gaHeadTest1_right_eq {αv L : ℝ} (hα : αv ≠ 0) (hL : L ≠ 0) (φ kS ψd z t : ℝ) :
    gaHeadTest1 αv φ kS L ψd L z t = ψd := by
  have h1 : Real.pi * L / L = Real.pi := mul_div_cancel_right₀ Real.pi hL
  have h3 : 3 * Real.pi * L / L = 3 * Real.pi := mul_div_cancel_right₀ (3 * Real.pi) hL
  have hs3 : Real.sin (3 * Real.pi) = 0 := by
    rw [show (3 : ℝ) * Real.pi = Real.pi + 2 * Real.pi by ring, Real.sin_add_two_pi,
      Real.sin_pi]
  simp only [gaHeadTest1, gaPsi0Test1, h1, h3, Real.sin_pi, hs3, mul_zero, zero_mul, sub_self,
    add_zero, gaZeta, gardnerCapillaryRise_def, Real.log_exp]
  field_simp [hα]

/-- Bottom boundary condition $\Psi(x, 0, t) = \Psi_d$ for Test 1 when $\alpha_v \ne 0$. -/
theorem gaHeadTest1_bottom_eq {αv : ℝ} (hα : αv ≠ 0) (φ kS L ψd x t : ℝ) :
    gaHeadTest1 αv φ kS L ψd x 0 t = ψd := by
  simp only [gaHeadTest1, gaPsi0Test1, gaVerticalModalFactor, mul_zero, Real.sinh_zero, zero_div,
    gaSeriesTerm_z_zero, tsum_zero, add_zero, sub_self, gaZeta,
    gardnerCapillaryRise_def, Real.log_exp]
  field_simp [hα]

/-- Bottom boundary condition $\Psi(x, 0, t) = \Psi_d$ for Test 2 when $\alpha_v \ne 0$. -/
theorem gaHeadTest2_bottom_eq {αv : ℝ} (hα : αv ≠ 0) (φ kS L ψd x t : ℝ) :
    gaHeadTest2 αv φ kS L ψd x 0 t = ψd := by
  simp only [gaHeadTest2, gaPsi0Test2, gaVerticalModalFactor, mul_zero, Real.sinh_zero, zero_div,
    gaSeriesTerm_z_zero, tsum_zero, add_zero, gaZeta, gardnerCapillaryRise_def, Real.log_exp]
  field_simp [hα]

/-- Left boundary value $\Psi(0, z, t) = \Psi_d$ for Test 2 when $\alpha_v \ne 0$. -/
theorem gaHeadTest2_left_eq {αv : ℝ} (hα : αv ≠ 0) (φ kS L ψd z t : ℝ) :
    gaHeadTest2 αv φ kS L ψd 0 z t = ψd := by
  simp only [gaHeadTest2, gaPsi0Test2, zero_div, mul_zero, Real.sin_zero, zero_mul, add_zero,
    gaZeta, gardnerCapillaryRise_def, Real.log_exp]
  field_simp [hα]

/-- Right boundary value $\Psi(L, z, t) = \Psi_d$ for Test 2 when $\alpha_v \ne 0$ and
$L \ne 0$. -/
theorem gaHeadTest2_right_eq {αv L : ℝ} (hα : αv ≠ 0) (hL : L ≠ 0) (φ kS ψd z t : ℝ) :
    gaHeadTest2 αv φ kS L ψd L z t = ψd := by
  have h1 : Real.pi * L / L = Real.pi := mul_div_cancel_right₀ Real.pi hL
  simp only [gaHeadTest2, gaPsi0Test2, h1, Real.sin_pi, mul_zero, zero_mul, add_zero,
    gaZeta, gardnerCapillaryRise_def, Real.log_exp]
  field_simp [hα]

end GreenAmptAnalytical

/-! ### Part 3: Heterogeneous L-Shaped Soil and Solute-Transport Scenarios -/

section ApplicationScenarios

/-- Piecewise-constant saturated hydraulic conductivity field on $[0, 100]^2$ for the L-shaped
heterogeneous soil benchmark (`Docts/Heter.tex:7-13`, `Imgs/Lshape_diagram.pdf`): $K_s$ in the
upper-left subregion $\{(x, z) : (x \le 50 \land z \ge 20) \lor z \ge 80\}$ and $3 K_s$ in the
complementary lower-right L-shaped subregion. -/
noncomputable def heterogeneousLShapeKs (kS x z : ℝ) : ℝ :=
  if (x ≤ 50 ∧ 20 ≤ z) ∨ 80 ≤ z then kS else 3 * kS

/-- Definitional unfolding of `heterogeneousLShapeKs`. -/
lemma heterogeneousLShapeKs_def (kS x z : ℝ) :
    heterogeneousLShapeKs kS x z = if (x ≤ 50 ∧ 20 ≤ z) ∨ 80 ≤ z then kS else 3 * kS := by rfl

/-- Cauchy solute inflow boundary flux $q_c = q_{\mathrm{in}} c_{\mathrm{in}}$ applied along the
infiltration strip in the soil salt transport test. -/
def saltCauchyInflowFlux (qIn cIn : ℝ) : ℝ := qIn * cIn

/-- Definitional unfolding of `saltCauchyInflowFlux`. -/
lemma saltCauchyInflowFlux_def (qIn cIn : ℝ) :
    saltCauchyInflowFlux qIn cIn = qIn * cIn := by rfl

/-- Three surface drip-fertigation schedules for applying ammonium nitrate
($\mathrm{NH}_4\mathrm{NO}_3$) over a total irrigation duration $T$. -/
inductive NitrateFertigationStrategy where
  /-- Strategy A: apply fertilizer during the first half $[0, T / 2]$. -/
  | strategyA
  /-- Strategy B: apply fertilizer during the middle half $[T / 4, 3 T / 4]$. -/
  | strategyB
  /-- Strategy C: apply fertilizer during $[T / 8, 5 T / 8]$. -/
  | strategyC
  deriving DecidableEq, Repr

/-- Active fertilizer application time interval $[t_{\mathrm{start}}, t_{\mathrm{end}}]$ for a
given drip-fertigation strategy over total irrigation duration $T$. -/
noncomputable def fertigationWindow (s : NitrateFertigationStrategy) (T : ℝ) : Set ℝ :=
  match s with
  | .strategyA => Set.Icc 0 (T / 2)
  | .strategyB => Set.Icc (T / 4) (3 * T / 4)
  | .strategyC => Set.Icc (T / 8) (5 * T / 8)

/-- Definitional unfolding of `fertigationWindow`. -/
lemma fertigationWindow_def (s : NitrateFertigationStrategy) (T : ℝ) :
    fertigationWindow s T =
      match s with
      | .strategyA => Set.Icc 0 (T / 2)
      | .strategyB => Set.Icc (T / 4) (3 * T / 4)
      | .strategyC => Set.Icc (T / 8) (5 * T / 8) := by rfl

/-- Every drip-fertigation strategy's active fertilizer window is contained within $[0, T]$ for
$T \ge 0$. -/
theorem fertigationWindow_subset_Icc (s : NitrateFertigationStrategy) {T : ℝ} (hT : 0 ≤ T) :
    fertigationWindow s T ⊆ Set.Icc 0 T := by
  intro t ht
  cases s <;> simp only [fertigationWindow, Set.mem_Icc] at ht ⊢ <;> constructor <;> linarith

end ApplicationScenarios

end Papers.arxiv_2404_03603
