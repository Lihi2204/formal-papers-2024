module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex V. Plyukhin, "Brownian oscillator with
   time-dependent strength: a delta function protocol", arXiv:2402.12124 (v1),
   https://arxiv.org/abs/2402.12124v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_12124.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Genuine-Carrier Counterexamples to Errata in `arXiv:2402.12124v1`

Formal verification on genuine `DeltaProtocolParams` and `ℂ` carriers of compiled claims in
Alex V. Plyukhin, *Brownian oscillator with time-dependent strength: A delta function protocol*
(`arXiv:2402.12124v1`) that fail as literally printed:

## Main declarations

- `printedAsympPos`, `printedAsympNeg`, `negStrengthParams`, `deltaWorkPDF_pos_of_ne_zero`,
  `counterexample_eq26_printedAsympPos_neg`, `counterexample_eq26_at_three`,
  `counterexample_eq27_printedAsympNeg_neg`, `counterexample_eq27_at_neg_three`: proof that the
  printed Eqs. (26)–(27) with bare $\alpha$ become strictly negative for $a < 0$, whereas the true
  work density $f(W) > 0$ (and the $|\alpha|$-corrected forms are positive).
- `printedBromwichIntegrand`, `norm_bromwichIntegrand_vert_le_one`,
  `printedBromwichIntegrand_unbounded`: proof that replacing $e^{sw}$ by the literally printed
  $s^{sw}$ in Eqs. (A7)–(A9) produces exponential growth $\ge \exp(\frac{\pi}{2} y)/(1 + y)$ on
  the vertical Bromwich ray $s = i y$ ($y \ge 1$) for $w = -1$ and fails integrability on
  $(1, \infty)$, whereas `bromwichIntegrand 1 (-1) (i y)` has norm $\le 1$.
- `printedRectangularWorkDecomp`, `counterexample_eq72_rectangular_sign`: proof that the printed
  sign before $(S_1 q + G_1 v) L_1$ inside the second curly bracket of Eq. (72) (`WW1`) disagrees
  with `rectangularMicroWork` on genuine parameter values ($1/2 \ne -3/2$).

## Source correspondence

- Section 2 (`main.tex` lines 298–312): printed asymptotic formulas (Eqs. 26–27).
- Section 6 (`main.tex` lines 714–724): printed rectangular-impulse expansion (`WW1`, Eq. 72).
- Appendix (`main.tex` lines 1011–1037): printed Bromwich integrand $s^{sw}$ (Eqs. A7–A9).

## Formalization Notes

- This module formalizes the genuine-carrier refutations of the literal printed Eqs. (26)–(27),
  Eq. (72), and Eqs. (A7)–(A9) documented in `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2402_12124

open Filter MeasureTheory Set
open scoped Topology

@[expose] public section

/-! ### 1. Asymptotic Work Distribution Tail Prefactor Sign (Eqs. 26–27) -/

/-- Printed right-tail ($W > 0$) asymptotic formula for $f(W)$ in Eq. (26) of `arXiv:2402.12124v1`,
which uses $\alpha$ rather than $|\alpha|$ in the prefactor. -/
noncomputable def printedAsympPos (p : DeltaProtocolParams) (W : ℝ) : ℝ :=
  (1 / (p.α * Real.sqrt (p.Δ * Real.pi * p.T * W))) *
    Real.exp (-(p.Δ - 1) / (2 * p.T) * W)

/-- Definitional unfolding of `printedAsympPos`. -/
theorem printedAsympPos_def (p : DeltaProtocolParams) (W : ℝ) :
    printedAsympPos p W =
      (1 / (p.α * Real.sqrt (p.Δ * Real.pi * p.T * W))) *
        Real.exp (-(p.Δ - 1) / (2 * p.T) * W) := rfl

/-- Printed left-tail ($W < 0$) asymptotic formula for $f(W)$ in Eq. (27) of `arXiv:2402.12124v1`,
which uses $\alpha$ rather than $|\alpha|$ in the prefactor. -/
noncomputable def printedAsympNeg (p : DeltaProtocolParams) (W : ℝ) : ℝ :=
  (1 / (p.α * Real.sqrt (p.Δ * Real.pi * p.T * |W|))) *
    Real.exp ((p.Δ + 1) / (2 * p.T) * W)

/-- Definitional unfolding of `printedAsympNeg`. -/
theorem printedAsympNeg_def (p : DeltaProtocolParams) (W : ℝ) :
    printedAsympNeg p W =
      (1 / (p.α * Real.sqrt (p.Δ * Real.pi * p.T * |W|))) *
        Real.exp ((p.Δ + 1) / (2 * p.T) * W) := rfl

/-- Non-degenerate delta-protocol parameter witness with negative perturbation strength
$a = -1 < 0$ ($m = 1$, $k_0 = 1$, $T = 1$, giving $\alpha = -1$ and $\Delta = \sqrt{5}$). -/
def negStrengthParams : DeltaProtocolParams where
  m := 1
  k₀ := 1
  T := 1
  a := -1
  hm := zero_lt_one
  hk₀ := zero_lt_one
  hT := zero_lt_one

/-- Natural angular frequency $\omega_0 = 1$ for `negStrengthParams`. -/
theorem negStrengthParams_ω₀ : negStrengthParams.ω₀ = 1 := by
  rw [OscillatorParams.ω₀_def]
  simp [negStrengthParams]

/-- Dimensionless perturbation strength $\alpha = -1$ for `negStrengthParams`. -/
theorem negStrengthParams_α : negStrengthParams.α = -1 := by
  rw [DeltaProtocolParams.α_def, negStrengthParams_ω₀]
  simp [negStrengthParams]

/-- Auxiliary dimensionless parameter $\Delta = \sqrt{5}$ for `negStrengthParams`. -/
theorem negStrengthParams_Δ : negStrengthParams.Δ = Real.sqrt 5 := by
  rw [DeltaProtocolParams.Δ_def, negStrengthParams_α, deltaParam_def]
  norm_num

/-- Strict positivity $f(W) > 0$ of the true delta-protocol work probability density (Eq. 24)
for every non-zero perturbation strength $a \ne 0$ and every $W \ne 0$. -/
theorem deltaWorkPDF_pos_of_ne_zero (p : DeltaProtocolParams) (ha : p.a ≠ 0)
    {W : ℝ} (hW : W ≠ 0) : 0 < deltaWorkPDF p W := by
  have hω : 0 < p.ω₀ := Real.sqrt_pos.mpr (div_pos p.hk₀ p.hm)
  have hα : p.α ≠ 0 := div_ne_zero ha (mul_ne_zero p.hm.ne' hω.ne')
  have hΔ : 0 < p.Δ := Real.sqrt_pos.mpr (by positivity)
  have hT : 0 < p.T := p.hT
  have habsW : 0 < |W| := abs_pos.mpr hW
  have harg : 0 < p.Δ / (2 * p.T) * |W| := by positivity
  have hK : 0 < Real.besselK 0 (p.Δ / (2 * p.T) * |W|) := Real.besselK_pos 0 harg
  have hα_abs : 0 < |p.α| := abs_pos.mpr hα
  have hpi : 0 < Real.pi := Real.pi_pos
  have hexp : 0 < Real.exp (W / (2 * p.T)) := Real.exp_pos _
  rw [deltaWorkPDF_def]
  positivity

/-- Counterexample to Eq. (26) of `arXiv:2402.12124v1`: for `p = negStrengthParams` ($a = -1$,
$\alpha = -1 < 0$) and any $W > 0$, the printed formula `printedAsympPos p W` is strictly
negative, whereas `0 < deltaWorkPDF p W` and `deltaWorkAsympPos p W = -printedAsympPos p W > 0`. -/
theorem counterexample_eq26_printedAsympPos_neg {W : ℝ} (hW : 0 < W) :
    printedAsympPos negStrengthParams W < 0 ∧
      0 < deltaWorkPDF negStrengthParams W ∧
      deltaWorkAsympPos negStrengthParams W = -printedAsympPos negStrengthParams W ∧
      0 < deltaWorkAsympPos negStrengthParams W := by
  have hΔ : 0 < negStrengthParams.Δ := by
    rw [negStrengthParams_Δ]
    positivity
  have hT : negStrengthParams.T = 1 := rfl
  have hα : negStrengthParams.α = -1 := negStrengthParams_α
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt : 0 < Real.sqrt (negStrengthParams.Δ * Real.pi * negStrengthParams.T * W) :=
    Real.sqrt_pos.mpr (by rw [hT]; positivity)
  have hneg : printedAsympPos negStrengthParams W < 0 := by
    rw [printedAsympPos_def, hα]
    have hexp : 0 < Real.exp (-(negStrengthParams.Δ - 1) / (2 * negStrengthParams.T) * W) :=
      Real.exp_pos _
    have hden : -1 * Real.sqrt (negStrengthParams.Δ * Real.pi * negStrengthParams.T * W) < 0 := by
      linarith
    exact mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg zero_lt_one hden) hexp
  have hpdf : 0 < deltaWorkPDF negStrengthParams W :=
    deltaWorkPDF_pos_of_ne_zero negStrengthParams (by norm_num [negStrengthParams]) hW.ne'
  have heq : deltaWorkAsympPos negStrengthParams W = -printedAsympPos negStrengthParams W := by
    rw [deltaWorkAsympPos_def, printedAsympPos_def, hα]
    norm_num
  refine ⟨hneg, hpdf, heq, ?_⟩
  linarith

/-- Concrete specialization of `counterexample_eq26_printedAsympPos_neg` at $W = 3$, inside the
asymptotic tail regime $W > 2 T / \Delta$ stated for Eq. (26). -/
theorem counterexample_eq26_at_three :
    2 * negStrengthParams.T / negStrengthParams.Δ < 3 ∧
      printedAsympPos negStrengthParams 3 < 0 ∧
      0 < deltaWorkPDF negStrengthParams 3 ∧
      deltaWorkAsympPos negStrengthParams 3 = -printedAsympPos negStrengthParams 3 := by
  have hΔ : negStrengthParams.Δ = Real.sqrt 5 := negStrengthParams_Δ
  have hT : negStrengthParams.T = 1 := rfl
  have hreg : 2 * negStrengthParams.T / negStrengthParams.Δ < 3 := by
    rw [hT, hΔ]
    have hsqrt5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    rw [div_lt_iff₀ hsqrt5]
    have h2 : (2 : ℝ) < Real.sqrt 5 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  obtain ⟨h1, h2, h3, _⟩ := counterexample_eq26_printedAsympPos_neg (by norm_num : (0 : ℝ) < 3)
  exact ⟨hreg, h1, h2, h3⟩

/-- Counterexample to Eq. (27) of `arXiv:2402.12124v1`: for `p = negStrengthParams` ($a = -1$,
$\alpha = -1 < 0$) and any $W < 0$, the printed formula `printedAsympNeg p W` is strictly
negative, whereas `0 < deltaWorkPDF p W` and `deltaWorkAsympNeg p W = -printedAsympNeg p W > 0`. -/
theorem counterexample_eq27_printedAsympNeg_neg {W : ℝ} (hW : W < 0) :
    printedAsympNeg negStrengthParams W < 0 ∧
      0 < deltaWorkPDF negStrengthParams W ∧
      deltaWorkAsympNeg negStrengthParams W = -printedAsympNeg negStrengthParams W ∧
      0 < deltaWorkAsympNeg negStrengthParams W := by
  have hΔ : 0 < negStrengthParams.Δ := by
    rw [negStrengthParams_Δ]
    positivity
  have hT : negStrengthParams.T = 1 := rfl
  have hα : negStrengthParams.α = -1 := negStrengthParams_α
  have hpi : 0 < Real.pi := Real.pi_pos
  have habsW : 0 < |W| := abs_pos.mpr hW.ne
  have hsqrt : 0 < Real.sqrt (negStrengthParams.Δ * Real.pi * negStrengthParams.T * |W|) :=
    Real.sqrt_pos.mpr (by rw [hT]; positivity)
  have hneg : printedAsympNeg negStrengthParams W < 0 := by
    rw [printedAsympNeg_def, hα]
    have hexp : 0 < Real.exp ((negStrengthParams.Δ + 1) / (2 * negStrengthParams.T) * W) :=
      Real.exp_pos _
    have hden : -1 * Real.sqrt (negStrengthParams.Δ * Real.pi * negStrengthParams.T * |W|) < 0 := by
      linarith
    exact mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg zero_lt_one hden) hexp
  have hpdf : 0 < deltaWorkPDF negStrengthParams W :=
    deltaWorkPDF_pos_of_ne_zero negStrengthParams (by norm_num [negStrengthParams]) hW.ne
  have heq : deltaWorkAsympNeg negStrengthParams W = -printedAsympNeg negStrengthParams W := by
    rw [deltaWorkAsympNeg_def, printedAsympNeg_def, hα]
    norm_num
  refine ⟨hneg, hpdf, heq, ?_⟩
  linarith

/-- Concrete specialization of `counterexample_eq27_printedAsympNeg_neg` at $W = -3$, inside the
asymptotic tail regime $W < -2 T / \Delta$ stated for Eq. (27). -/
theorem counterexample_eq27_at_neg_three :
    -3 < -(2 * negStrengthParams.T / negStrengthParams.Δ) ∧
      printedAsympNeg negStrengthParams (-3) < 0 ∧
      0 < deltaWorkPDF negStrengthParams (-3) ∧
      deltaWorkAsympNeg negStrengthParams (-3) = -printedAsympNeg negStrengthParams (-3) := by
  have hΔ : negStrengthParams.Δ = Real.sqrt 5 := negStrengthParams_Δ
  have hT : negStrengthParams.T = 1 := rfl
  have hreg : -3 < -(2 * negStrengthParams.T / negStrengthParams.Δ) := by
    rw [hT, hΔ]
    have hsqrt5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have hlt : 2 / Real.sqrt 5 < 3 := by
      rw [div_lt_iff₀ hsqrt5]
      have h2 : (2 : ℝ) < Real.sqrt 5 := by
        rw [Real.lt_sqrt (by norm_num)]
        norm_num
      linarith
    linarith
  obtain ⟨h1, h2, h3, _⟩ := counterexample_eq27_printedAsympNeg_neg (by norm_num : (-3 : ℝ) < 0)
  exact ⟨hreg, h1, h2, h3⟩

/-! ### 2. Typographical Slip $s^{sw}$ for $e^{sw}$ in the Bromwich Integrand (Eqs. A7–A9) -/

/-- Printed Bromwich inversion integrand $\frac{s^{s w}}{|\alpha|\sqrt{(s - t_1)(t_2 - s)}}$
in Eqs. (A7)–(A9) of `arXiv:2402.12124v1`, which prints $s^{s w}$ instead of $e^{s w}$. -/
noncomputable def printedBromwichIntegrand (α w : ℝ) (s : ℂ) : ℂ :=
  (s ^ (s * (w : ℂ))) /
    (((|α| : ℝ) : ℂ) *
      Complex.cpow ((s - bromwichLowerRoot α) * (bromwichUpperRoot α - s)) (1 / 2 : ℂ))

/-- Definitional unfolding of `printedBromwichIntegrand`. -/
theorem printedBromwichIntegrand_def (α w : ℝ) (s : ℂ) :
    printedBromwichIntegrand α w s =
      (s ^ (s * (w : ℂ))) /
        (((|α| : ℝ) : ℂ) *
          Complex.cpow ((s - bromwichLowerRoot α) * (bromwichUpperRoot α - s))
            (1 / 2 : ℂ)) := rfl

private noncomputable def unitBranchPoly (s : ℂ) : ℂ :=
  (s - bromwichLowerRoot 1) * (bromwichUpperRoot 1 - s)

private lemma unitBranchPoly_vert (y : ℝ) :
    unitBranchPoly ((y : ℂ) * Complex.I) = ((1 + y ^ 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I := by
  have hsum : (bromwichLowerRoot 1 : ℂ) + bromwichUpperRoot 1 = 1 := by
    norm_cast
    rw [bromwichLowerRoot_def, bromwichUpperRoot_def]
    ring
  have hprod : (bromwichLowerRoot 1 : ℂ) * bromwichUpperRoot 1 = -1 := by
    have hsq : deltaParam 1 ^ 2 = 5 := by
      rw [deltaParam_def, Real.sq_sqrt (by norm_num)]
      norm_num
    have hreal : bromwichLowerRoot 1 * bromwichUpperRoot 1 = -1 := by
      rw [bromwichLowerRoot_def, bromwichUpperRoot_def]
      linear_combination -hsq / 4
    exact_mod_cast hreal
  dsimp [unitBranchPoly]
  calc
    ((y : ℂ) * Complex.I - bromwichLowerRoot 1) * (bromwichUpperRoot 1 - (y : ℂ) * Complex.I)
      = -(((y : ℂ) * Complex.I) ^ 2) +
          ((bromwichLowerRoot 1 : ℂ) + bromwichUpperRoot 1) * ((y : ℂ) * Complex.I) -
          (bromwichLowerRoot 1 : ℂ) * bromwichUpperRoot 1 := by ring
    _ = -((y : ℂ) ^ 2 * Complex.I ^ 2) + 1 * ((y : ℂ) * Complex.I) - (-1) := by
          rw [hsum, hprod, mul_pow]
    _ = ((1 + y ^ 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I := by
          rw [Complex.I_sq]
          push_cast
          ring

private lemma unitBranchPoly_vert_re (y : ℝ) :
    (unitBranchPoly ((y : ℂ) * Complex.I)).re = 1 + y ^ 2 := by
  rw [unitBranchPoly_vert]
  simp
  norm_cast

private lemma unitBranchPoly_vert_im (y : ℝ) :
    (unitBranchPoly ((y : ℂ) * Complex.I)).im = y := by
  rw [unitBranchPoly_vert]
  simp
  norm_cast

private lemma one_add_sq_le_norm_unitBranchPoly (y : ℝ) :
    1 + y ^ 2 ≤ ‖unitBranchPoly ((y : ℂ) * Complex.I)‖ := by
  rw [← unitBranchPoly_vert_re y]
  exact Complex.re_le_norm _

private lemma norm_unitBranchPoly_pos (y : ℝ) :
    0 < ‖unitBranchPoly ((y : ℂ) * Complex.I)‖ := by
  have h1 : (0 : ℝ) < 1 + y ^ 2 := by positivity
  exact h1.trans_le (one_add_sq_le_norm_unitBranchPoly y)

private lemma norm_unitBranchPoly_cpow_eq (y : ℝ) :
    ‖Complex.cpow (unitBranchPoly ((y : ℂ) * Complex.I)) (1 / 2 : ℂ)‖ =
      ‖unitBranchPoly ((y : ℂ) * Complex.I)‖ ^ (1 / 2 : ℝ) := by
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  change ‖(unitBranchPoly ((y : ℂ) * Complex.I)) ^ (1 / 2 : ℂ)‖ = _
  rw [hhalf]
  exact Complex.norm_cpow_real _ (1 / 2)

private lemma norm_unitBranchPoly_cpow_bounds {y : ℝ} (hy : 0 ≤ y) :
    1 ≤ ‖Complex.cpow (unitBranchPoly ((y : ℂ) * Complex.I)) (1 / 2 : ℂ)‖ ∧
      ‖Complex.cpow (unitBranchPoly ((y : ℂ) * Complex.I)) (1 / 2 : ℂ)‖ ≤ 1 + y := by
  have hpos := norm_unitBranchPoly_pos y
  rw [norm_unitBranchPoly_cpow_eq]
  refine ⟨?_, ?_⟩
  · have hge1 : 1 ≤ ‖unitBranchPoly ((y : ℂ) * Complex.I)‖ := by
      have : (1 : ℝ) ≤ 1 + y ^ 2 := by nlinarith
      exact this.trans (one_add_sq_le_norm_unitBranchPoly y)
    exact Real.one_le_rpow hge1 (by norm_num)
  · have hle : ‖unitBranchPoly ((y : ℂ) * Complex.I)‖ ≤ (1 + y) ^ 2 := by
      have htri := Complex.norm_le_abs_re_add_abs_im (unitBranchPoly ((y : ℂ) * Complex.I))
      rw [unitBranchPoly_vert_re, unitBranchPoly_vert_im, abs_of_pos (by positivity),
        abs_of_nonneg hy] at htri
      nlinarith
    calc
      ‖unitBranchPoly ((y : ℂ) * Complex.I)‖ ^ (1 / 2 : ℝ)
        ≤ ((1 + y) ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hpos.le hle (by norm_num)
      _ = 1 + y := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
          norm_num

private lemma norm_vert_cpow_neg_one {y : ℝ} (hy : 0 < y) :
    ‖((y : ℂ) * Complex.I) ^ (((y : ℂ) * Complex.I) * ((-1 : ℝ) : ℂ))‖ =
      Real.exp ((Real.pi / 2) * y) := by
  have hs : (y : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne') Complex.I_ne_zero
  rw [Complex.cpow_def_of_ne_zero hs, Complex.norm_exp]
  congr 1
  have harg : (Complex.log ((y : ℂ) * Complex.I)).im = Real.pi / 2 := by
    rw [Complex.log_im, Complex.arg_real_mul _ hy, Complex.arg_I]
  have hwre : (((y : ℂ) * Complex.I) * ((-1 : ℝ) : ℂ)).re = 0 := by simp
  have hwim : (((y : ℂ) * Complex.I) * ((-1 : ℝ) : ℂ)).im = -y := by simp
  rw [Complex.mul_re, harg, hwre, hwim]
  ring

/-- Along the vertical Bromwich line $\mathrm{Re}(s) = 0 \in (t_1, t_2)$ ($s = i y$), the
true Bromwich integrand for $\alpha = 1$ and every $w \in \mathbb{R}$ satisfies
$\|\mathrm{bromwichIntegrand}\ 1\ w\ (i y)\| \le 1$. -/
theorem norm_bromwichIntegrand_vert_le_one (w y : ℝ) :
    ‖bromwichIntegrand 1 w ((y : ℂ) * Complex.I)‖ ≤ 1 := by
  rw [bromwichIntegrand_def, norm_div, norm_mul]
  have hexp : ‖Complex.exp ((y : ℂ) * Complex.I * (w : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  have hα : ‖((|1| : ℝ) : ℂ)‖ = 1 := by simp
  rw [hexp, hα, one_mul]
  have hge1 : 1 ≤ ‖unitBranchPoly ((y : ℂ) * Complex.I)‖ := by
    have : (1 : ℝ) ≤ 1 + y ^ 2 := by nlinarith
    exact this.trans (one_add_sq_le_norm_unitBranchPoly y)
  have hden : 1 ≤ ‖Complex.cpow (unitBranchPoly ((y : ℂ) * Complex.I)) (1 / 2 : ℂ)‖ := by
    rw [norm_unitBranchPoly_cpow_eq]
    exact Real.one_le_rpow hge1 (by norm_num)
  exact div_le_one_of_le₀ hden (zero_le_one.trans hden)

/-- Counterexample to the printed Bromwich integrand $s^{sw} / (|\alpha|\sqrt{(s-t_1)(t_2-s)})$
in Eqs. (A7)–(A9) of `arXiv:2402.12124v1`: for $\alpha = 1$, $w = -1$, and $\gamma = 0 \in
(t_1, t_2)$, along the vertical Bromwich line $s = i y$ ($y \ge 1$) the printed integrand grows
at least as $\exp(\frac{\pi}{2} y) / (1 + y) \to +\infty$ and fails to be integrable on
$(1, \infty)$, whereas the true Bromwich integrand has norm at most $1$. -/
theorem printedBromwichIntegrand_unbounded :
    (0 : ℝ) ∈ Ioo (bromwichLowerRoot 1) (bromwichUpperRoot 1) ∧
      (∀ y : ℝ, 1 ≤ y →
        Real.exp ((Real.pi / 2) * y) / (1 + y) ≤
          ‖printedBromwichIntegrand 1 (-1) ((y : ℂ) * Complex.I)‖) ∧
      Tendsto (fun y : ℝ ↦ ‖printedBromwichIntegrand 1 (-1) ((y : ℂ) * Complex.I)‖) atTop atTop ∧
      ¬ IntegrableOn (fun y : ℝ ↦ printedBromwichIntegrand 1 (-1) ((y : ℂ) * Complex.I))
        (Ioi 1) ∧
      (∀ y : ℝ, ‖bromwichIntegrand 1 (-1) ((y : ℂ) * Complex.I)‖ ≤ 1) := by
  have hstrip : (0 : ℝ) ∈ Ioo (bromwichLowerRoot 1) (bromwichUpperRoot 1) := by
    refine ⟨?_, ?_⟩
    · rw [bromwichLowerRoot_def, deltaParam_def]
      have h1 : (1 : ℝ) < Real.sqrt (4 / 1 ^ 2 + 1) := by
        rw [Real.lt_sqrt (by norm_num)]
        norm_num
      linarith
    · rw [bromwichUpperRoot_def, deltaParam_def]
      have h0 : 0 ≤ Real.sqrt (4 / 1 ^ 2 + 1) := Real.sqrt_nonneg _
      linarith
  have hbound : ∀ y : ℝ, 1 ≤ y →
      Real.exp ((Real.pi / 2) * y) / (1 + y) ≤
        ‖printedBromwichIntegrand 1 (-1) ((y : ℂ) * Complex.I)‖ := by
    intro y hy
    have hy_pos : 0 < y := zero_lt_one.trans_le hy
    rw [printedBromwichIntegrand_def, norm_div, norm_mul, norm_vert_cpow_neg_one hy_pos]
    have hα : ‖((|1| : ℝ) : ℂ)‖ = 1 := by simp
    rw [hα, one_mul]
    obtain ⟨hden1, hden2⟩ := norm_unitBranchPoly_cpow_bounds hy_pos.le
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (zero_lt_one.trans_le hden1) hden2
  have hlin : ∀ y : ℝ, 1 ≤ y →
      y / 4 ≤ ‖printedBromwichIntegrand 1 (-1) ((y : ℂ) * Complex.I)‖ := by
    intro y hy
    have hy_pos : 0 < y := zero_lt_one.trans_le hy
    have hpi : 1 ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
    have hexp1 : Real.exp y ≤ Real.exp ((Real.pi / 2) * y) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hsum : 1 + y + y ^ 2 / 2 ≤ Real.exp y := by
      have h := Real.sum_le_exp_of_nonneg hy_pos.le 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at h
      linarith
    have hnum : y ^ 2 / 2 ≤ Real.exp ((Real.pi / 2) * y) := by linarith
    have hden : 1 + y ≤ 2 * y := by linarith
    calc
      y / 4 = (y ^ 2 / 2) / (2 * y) := by field_simp [hy_pos.ne']; norm_num
      _ ≤ Real.exp ((Real.pi / 2) * y) / (1 + y) :=
          div_le_div₀ (Real.exp_pos _).le hnum (by linarith) hden
      _ ≤ ‖printedBromwichIntegrand 1 (-1) ((y : ℂ) * Complex.I)‖ := hbound y hy
  have htend :
      Tendsto (fun y : ℝ ↦ ‖printedBromwichIntegrand 1 (-1) ((y : ℂ) * Complex.I)‖)
        atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 4))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    exact hlin y hy
  have hnot_int :
      ¬ IntegrableOn (fun y : ℝ ↦ printedBromwichIntegrand 1 (-1) ((y : ℂ) * Complex.I))
        (Ioi 1) := by
    intro hint
    have hnorm_int :
        IntegrableOn (fun y : ℝ ↦ ‖printedBromwichIntegrand 1 (-1) ((y : ℂ) * Complex.I)‖)
          (Ioi (4 : ℝ)) :=
      (hint.mono_set (Ioi_subset_Ioi (by norm_num : (1 : ℝ) ≤ 4))).norm
    have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioi (4 : ℝ)) := by
      refine hnorm_int.mono' aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 4 < y)
      rw [Real.norm_eq_abs, abs_one]
      have h4 := hlin y (by linarith)
      linarith
    have hfin : volume (Ioi (4 : ℝ)) < ⊤ :=
      (integrableOn_const_iff (C := (1 : ℝ))).mp hconst |>.resolve_left (by simp)
    simp at hfin
  exact ⟨hstrip, hbound, htend, hnot_int, norm_bromwichIntegrand_vert_le_one (-1)⟩

/-! ### 3. Sign Slip before $(S_1(\epsilon) q + G_1(\epsilon) v) L_1(\epsilon)$ in Eq. (72) -/

/-- Printed right-hand side of Eq. (72) (`WW1`) of `arXiv:2402.12124v1`, which writes a minus sign
before $(S_1(\epsilon) q + G_1(\epsilon) v) L_1(\epsilon)$ inside the negated second curly
bracket. -/
noncomputable def printedRectangularWorkDecomp (a ε S₁ G₁ L₁ q₀ v₀ : ℝ) : ℝ :=
  (a / (2 * ε)) * ((1 - S₁ ^ 2) * q₀ ^ 2 - G₁ ^ 2 * v₀ ^ 2 - L₁ ^ 2) -
    (a / ε) * (S₁ * G₁ * q₀ * v₀ - (S₁ * q₀ + G₁ * v₀) * L₁)

/-- Definitional unfolding of `printedRectangularWorkDecomp`. -/
theorem printedRectangularWorkDecomp_def (a ε S₁ G₁ L₁ q₀ v₀ : ℝ) :
    printedRectangularWorkDecomp a ε S₁ G₁ L₁ q₀ v₀ =
      (a / (2 * ε)) * ((1 - S₁ ^ 2) * q₀ ^ 2 - G₁ ^ 2 * v₀ ^ 2 - L₁ ^ 2) -
        (a / ε) * (S₁ * G₁ * q₀ * v₀ - (S₁ * q₀ + G₁ * v₀) * L₁) := rfl

/-- Counterexample to the literal printed sign in Eq. (72) (`WW1`) of `arXiv:2402.12124v1`: for
`a = 1`, `ε = 1`, `S₁ = 1`, `G₁ = 1`, `L₁ = 1`, `q₀ = 1`, `v₀ = 0`, the true work is
`rectangularMicroWork 1 1 1 (1 * 1 + 0 * 1 + 1) = -3 / 2`, whereas the printed Eq. (72)
evaluates to `1 / 2`. -/
theorem counterexample_eq72_rectangular_sign :
    rectangularMicroWork 1 1 1 (1 * 1 + 0 * 1 + 1) = -3 / 2 ∧
      printedRectangularWorkDecomp 1 1 1 1 1 1 0 = 1 / 2 ∧
      rectangularMicroWork 1 1 1 (1 * 1 + 0 * 1 + 1) ≠
        printedRectangularWorkDecomp 1 1 1 1 1 1 0 := by
  rw [rectangularMicroWork_def, printedRectangularWorkDecomp_def]
  norm_num

end

end Papers.arxiv_2402_12124
