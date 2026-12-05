module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Peter Olamide Olanipekun,
"Fractional Integral Estimates of Hermite-Hadamard type in Global Nonpositive Curvature Spaces",
arXiv:2404.09400 (v1), https://arxiv.org/abs/2404.09400v1.
Original paper copyright (c) 2024 Peter Olamide Olanipekun, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original author is implied. See README.md. -/

public import PaperLib.Analysis.FractionalCalculus.Katugampola.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Riemann–Liouville, Hadamard, and Katugampola Fractional Integral Operators

Formalization of Section 3 (lines 337–351 and 365–371) of Peter Olamide Olanipekun, *"Fractional
Integral Estimates of Hermite-Hadamard type in Global Nonpositive Curvature Spaces"*
(`arXiv:2404.09400v1`, `main.tex`), built on
`PaperLib.Analysis.FractionalCalculus.Katugampola.Basic`:

1. **Riemann–Liouville integrals & Gamma (lines 337–343)**: left/right Riemann–Liouville operators
   (`MeasureTheory.riemannLiouvilleIntegral`, `MeasureTheory.riemannLiouvilleIntegralRight`,
   `MeasureTheory.RiemannLiouvilleIntegrable`, `MeasureTheory.RiemannLiouvilleIntegrableRight`),
   Euler's Gamma integral `Real.Gamma_eq_integral` (source states $n - 1 < \alpha < n$, while
   operators and Gamma integral hold for all $\alpha > 0$), right-sided integrability, monotonicity,
   constant/power evaluations, and `ℂ`/`ℝ` witnesses.
2. **Hadamard integrals (lines 346–351)**: `MeasureTheory.Katugampola.hadamardIntegral`,
   `MeasureTheory.Katugampola.hadamardIntegralRight`,
   `MeasureTheory.Katugampola.HadamardIntegrable`,
   `MeasureTheory.Katugampola.HadamardIntegrableRight`, log-exponential reductions,
   constant/log-power rules, and `ℂ`/`ℝ` witnesses.
3. **Katugampola integrals (lines 365–371)**: `MeasureTheory.Katugampola.katugampolaIntegral`,
   `MeasureTheory.Katugampola.katugampolaIntegralRight`,
   `MeasureTheory.Katugampola.KatugampolaIntegrable`,
   `MeasureTheory.Katugampola.KatugampolaIntegrableRight`, interval-integral denominator forms on
   `ℂ`/`ℝ`, power-composition reductions, and concrete evaluations.

## Main declarations (all in `Papers.arxiv_2404_09400`)

- **Riemann–Liouville**: `ContinuousOn.riemannLiouvilleIntegrableRight`,
  `riemannLiouvilleIntegralRight_nonneg`, `riemannLiouvilleIntegralRight_mono_on`,
  `riemannLiouvilleIntegralRight_const`, `riemannLiouvilleIntegral_eq_gamma_integral_div`,
  `riemannLiouvilleIntegralRight_eq_gamma_integral_div`, `riemannLiouvilleIntegral_sub_rpow_smul`,
  `riemannLiouvilleIntegralRight_sub_rpow_smul`, `gamma_three_halves_integral_witness`,
  `riemannLiouvilleIntegral_complex_witness`, `riemannLiouvilleIntegral_real_witness`.
- **Hadamard**: `hadamardIntegralRight_const`, `hadamardIntegral_eq_intervalIntegral`,
  `hadamardIntegralRight_eq_intervalIntegral`, `hadamardIntegral_log_div_rpow_smul`,
  `hadamardIntegralRight_log_div_rpow_smul`, `hadamardIntegral_complex_witness`,
  `hadamardIntegral_real_witness`.
- **Katugampola**: `katugampolaIntegral_eq_intervalIntegral_div`,
  `katugampolaIntegralRight_eq_intervalIntegral_div`,
  `katugampolaIntegral_complex_eq_intervalIntegral`,
  `katugampolaIntegralRight_complex_eq_intervalIntegral`, `katugampolaIntegral_rpow_smul`,
  `katugampolaIntegral_complex_witness`, `katugampolaIntegral_real_witness`.

## Source correspondence

Corresponds to Section 3 (lines 337–351 and 365–371) of `main.tex`
(lines 337–343, 346–351, and 365–371).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_09400

open Filter MeasureTheory MeasureTheory.Katugampola Set
open scoped ENNReal Topology

private lemma gamma_three_halves_eq : Real.Gamma (3 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]; ring

private lemma gamma_two_eq : Real.Gamma (2 : ℝ) = 1 := by simp

private lemma gamma_three_eq : Real.Gamma (3 : ℝ) = 2 := by simp

private lemma complex_rpow_smul_eq_mul (r : ℝ) (z : ℂ) : r • z = ((r : ℂ) * z) :=
  Complex.real_smul

/-! ### 1. Riemann–Liouville Fractional Integrals and Euler's Gamma Function -/

section RiemannLiouville

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For every $\alpha > 0$, any function continuous on $[x, b]$ is right-sided Riemann–Liouville
integrable of order $\alpha$ anchored at $b$ (the source assumes $n - 1 < \alpha < n$ with
$n \in \mathbb{N}$, whereas integrability holds for all $\alpha > 0$). -/
theorem ContinuousOn.riemannLiouvilleIntegrableRight {α b x : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hf : ContinuousOn f (Icc x b)) :
    RiemannLiouvilleIntegrableRight α b f x := by
  rcases le_or_gt b x with hle | _
  · exact riemannLiouvilleIntegrableRight_of_le hle f
  · rw [riemannLiouvilleIntegrableRight_iff_left_comp_sub α x b f x, add_sub_cancel_left]
    exact ContinuousOn.riemannLiouvilleIntegrable hα
      (hf.comp (continuousOn_const.sub continuousOn_id) fun _ hs ↦
        ⟨by linarith [hs.2], by linarith [hs.1]⟩)

/-- For $\alpha > 0$, `riemannLiouvilleIntegralRight` preserves nonnegativity on $(x, b)$. -/
theorem riemannLiouvilleIntegralRight_nonneg {α b x : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (hf : ∀ t ∈ Ioo x b, 0 ≤ f t) :
    0 ≤ riemannLiouvilleIntegralRight α b f x := by
  rw [riemannLiouvilleIntegralRight_eq_left_comp_sub α 0 b f x, zero_add]
  exact riemannLiouvilleIntegral_nonneg hα fun _ hs ↦
    hf _ ⟨by linarith [hs.2], by linarith [hs.1]⟩

/-- For $\alpha > 0$, `riemannLiouvilleIntegralRight` is monotone on right-integrable functions
ordered pointwise on $(x, b)$. -/
theorem riemannLiouvilleIntegralRight_mono_on {α b x : ℝ} {f g : ℝ → ℝ}
    (hα : 0 < α) (hf : RiemannLiouvilleIntegrableRight α b f x)
    (hg : RiemannLiouvilleIntegrableRight α b g x) (hfg : ∀ t ∈ Ioo x b, f t ≤ g t) :
    riemannLiouvilleIntegralRight α b f x ≤ riemannLiouvilleIntegralRight α b g x := by
  rw [← sub_nonneg, ← riemannLiouvilleIntegralRight_sub hg hf]
  exact riemannLiouvilleIntegralRight_nonneg hα fun t ht ↦ sub_nonneg.mpr (hfg t ht)

/-- Constant evaluation of `riemannLiouvilleIntegralRight` on a real Banach space ($\alpha > 0$,
$x \le b$). -/
theorem riemannLiouvilleIntegralRight_const [CompleteSpace E] {α b x : ℝ}
    (hα : 0 < α) (hxb : x ≤ b) (c : E) :
    riemannLiouvilleIntegralRight α b (fun _ ↦ c) x =
      ((b - x) ^ α / Real.Gamma (α + 1)) • c := by
  rw [riemannLiouvilleIntegralRight_eq_left_comp_sub α 0 b (fun _ ↦ c) x, zero_add,
    riemannLiouvilleIntegral_const hα (by linarith : 0 ≤ b - x) c, sub_zero]

private lemma gamma_eq_integral_comm {α : ℝ} (hα : 0 < α) :
    Real.Gamma α = ∫ u in Ioi (0 : ℝ), u ^ (α - 1) * Real.exp (-u) := by
  rw [Real.Gamma_eq_integral hα]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _

/-- Euler Gamma integral representation of `riemannLiouvilleIntegral` for $\alpha > 0$ and
$a \le x$ (valid for all $\alpha > 0$, beyond $n - 1 < \alpha < n$). -/
theorem riemannLiouvilleIntegral_eq_gamma_integral_div {α a x : ℝ} (hα : 0 < α)
    (hax : a ≤ x) (f : ℝ → E) :
    riemannLiouvilleIntegral α a f x =
      (∫ u in Ioi (0 : ℝ), u ^ (α - 1) * Real.exp (-u))⁻¹ •
        ∫ t in a..x, (x - t) ^ (α - 1) • f t := by
  rw [← gamma_eq_integral_comm hα, riemannLiouvilleIntegral_def,
    intervalIntegral.integral_of_le hax, integral_Ioc_eq_integral_Ioo, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ ?_; rw [div_eq_inv_mul, smul_smul]

/-- Euler Gamma integral representation of `riemannLiouvilleIntegralRight` for $\alpha > 0$ and
$x \le b$ (valid for all $\alpha > 0$, beyond $n - 1 < \alpha < n$). -/
theorem riemannLiouvilleIntegralRight_eq_gamma_integral_div {α b x : ℝ} (hα : 0 < α)
    (hxb : x ≤ b) (f : ℝ → E) :
    riemannLiouvilleIntegralRight α b f x =
      (∫ u in Ioi (0 : ℝ), u ^ (α - 1) * Real.exp (-u))⁻¹ •
        ∫ t in x..b, (t - x) ^ (α - 1) • f t := by
  rw [← gamma_eq_integral_comm hα, riemannLiouvilleIntegralRight_def,
    intervalIntegral.integral_of_le hxb, integral_Ioc_eq_integral_Ioo, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ ?_; rw [div_eq_inv_mul, smul_smul]

/-- Shifted-power evaluation for `riemannLiouvilleIntegral` on any real Banach space ($\alpha > 0$,
$\beta > -1$, $a < x$). -/
theorem riemannLiouvilleIntegral_sub_rpow_smul [CompleteSpace E] {α β a x : ℝ}
    (hα : 0 < α) (hβ : -1 < β) (hax : a < x) (c : E) :
    riemannLiouvilleIntegral α a (fun t ↦ (t - a) ^ β • c) x =
      (Real.Gamma (β + 1) / Real.Gamma (α + β + 1) * (x - a) ^ (α + β)) • c := by
  rw [riemannLiouvilleIntegral_def]
  have heq : (∫ t in Ioo a x, ((x - t) ^ (α - 1) / Real.Gamma α) • ((t - a) ^ β • c)) =
      (∫ t in Ioo a x, ((x - t) ^ (α - 1) / Real.Gamma α) • (t - a) ^ β) • c := by
    rw [← integral_smul_const]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [smul_smul, smul_eq_mul]
  rw [heq, ← riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_sub_rpow hα hβ hax]

/-- Shifted-power evaluation for `riemannLiouvilleIntegralRight` on any real Banach space
($\alpha > 0$, $\beta > -1$, $x < b$). -/
theorem riemannLiouvilleIntegralRight_sub_rpow_smul [CompleteSpace E] {α β b x : ℝ}
    (hα : 0 < α) (hβ : -1 < β) (hxb : x < b) (c : E) :
    riemannLiouvilleIntegralRight α b (fun t ↦ (b - t) ^ β • c) x =
      (Real.Gamma (β + 1) / Real.Gamma (α + β + 1) * (b - x) ^ (α + β)) • c := by
  rw [riemannLiouvilleIntegralRight_eq_left_comp_sub α 0 b _ x, zero_add,
    riemannLiouvilleIntegral_congr (g := fun s ↦ (s - 0) ^ β • c) fun s _ ↦ by
      dsimp only; rw [sub_sub_cancel, sub_zero],
    riemannLiouvilleIntegral_sub_rpow_smul hα hβ (sub_pos.mpr hxb) c, sub_zero]

/-- Euler Gamma integral witness at $\alpha = 3 / 2$ (satisfying $1 < 3/2 < 2$). -/
theorem gamma_three_halves_integral_witness :
    Real.Gamma (3 / 2 : ℝ) = ∫ t in Ioi (0 : ℝ), t ^ (3 / 2 - 1 : ℝ) * Real.exp (-t) ∧
      Real.Gamma (3 / 2 : ℝ) = Real.sqrt Real.pi / 2 :=
  ⟨gamma_eq_integral_comm (by norm_num), gamma_three_halves_eq⟩

/-- Concrete `ℂ`-valued Riemann–Liouville witnesses at $\alpha = 3 / 2$ ($n = 2$, $1 < \alpha < 2$)
and non-integrability witness at $\alpha = 1 / 2$. -/
theorem riemannLiouvilleIntegral_complex_witness :
    RiemannLiouvilleIntegrable (3 / 2) 0 (fun _ : ℝ ↦ (1 + Complex.I : ℂ)) 1 ∧
      riemannLiouvilleIntegral (3 / 2) 0 (fun _ : ℝ ↦ (1 + Complex.I : ℂ)) 1 =
        ((4 / (3 * Real.sqrt Real.pi) : ℝ) • (1 + Complex.I : ℂ)) ∧
      riemannLiouvilleIntegralRight (3 / 2) 1 (fun _ : ℝ ↦ (1 - Complex.I : ℂ)) 0 =
        ((4 / (3 * Real.sqrt Real.pi) : ℝ) • (1 - Complex.I : ℂ)) ∧
      ¬ RiemannLiouvilleIntegrable (1 / 2) 0
          (fun t : ℝ ↦ (1 - t) ^ (-1 / 2 : ℝ) • Complex.I) 1 := by
  have hG : Real.Gamma (3 / 2 + 1 : ℝ) = 3 * Real.sqrt Real.pi / 4 := by
    rw [Real.Gamma_add_one (by norm_num), gamma_three_halves_eq]; ring
  refine ⟨ContinuousOn.riemannLiouvilleIntegrable (by norm_num) continuousOn_const, ?_, ?_, ?_⟩
  · rw [riemannLiouvilleIntegral_const (by norm_num) zero_le_one, sub_zero, Real.one_rpow, hG]
    congr 1; ring
  · rw [riemannLiouvilleIntegralRight_const (by norm_num) zero_le_one, sub_zero, Real.one_rpow, hG]
    congr 1; ring
  · intro h
    rw [riemannLiouvilleIntegrable_iff] at h
    have hGhalf : 0 < Real.Gamma (1 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
    have hnorm : IntegrableOn (fun t : ℝ ↦ ‖((1 - t) ^ (1 / 2 - 1 : ℝ) / Real.Gamma (1 / 2)) •
        ((1 - t) ^ (-1 / 2 : ℝ) • Complex.I)‖) (Ioo 0 1) := h.norm
    have hinv : IntegrableOn (fun t : ℝ ↦ (1 - t)⁻¹) (Ioo 0 1) :=
      (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (inv_ne_zero hGhalf.ne')) _).mp
        (hnorm.congr_fun (fun t ht ↦ by
          have h1t : 0 < 1 - t := sub_pos.mpr ht.2
          dsimp only; rw [smul_smul, norm_smul, Complex.norm_I, mul_one,
            Real.norm_of_nonneg (by positivity), show (1 / 2 - 1 : ℝ) = -1 / 2 by norm_num,
            div_mul_eq_mul_div, ← Real.rpow_add h1t,
            show (-1 / 2 : ℝ) + (-1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, inv_mul_eq_div])
          measurableSet_Ioo)
    have hI : IntervalIntegrable (fun u : ℝ ↦ u⁻¹) volume 0 1 := by
      simpa [sub_self] using (((intervalIntegrable_iff_integrableOn_Ioo_of_le
        zero_le_one).mpr hinv).comp_sub_left 1).symm
    rw [intervalIntegrable_inv_iff] at hI
    rcases hI with h0 | h1
    · norm_num at h0
    · exact h1 (by rw [uIcc_of_le zero_le_one]; exact ⟨le_rfl, zero_le_one⟩)

/-- Concrete `ℝ`-valued Riemann–Liouville evaluation and nonnegativity witness. -/
theorem riemannLiouvilleIntegral_real_witness :
    0 ≤ riemannLiouvilleIntegral (1 / 2) 0 (fun t : ℝ ↦ t) 1 ∧
      riemannLiouvilleIntegral (1 / 2) 0 (fun t : ℝ ↦ t) 1 = 4 / (3 * Real.sqrt Real.pi) ∧
      riemannLiouvilleIntegralRight (1 / 2) 1 (fun _ : ℝ ↦ (1 : ℝ)) 0 =
        2 / Real.sqrt Real.pi := by
  refine ⟨riemannLiouvilleIntegral_nonneg (by norm_num) fun _ ht ↦ ht.1.le, ?_, ?_⟩
  · rw [riemannLiouvilleIntegral_congr (g := fun t ↦ (t - 0) ^ (1 : ℝ)) fun t _ ↦ by
        dsimp only; rw [sub_zero, Real.rpow_one],
      riemannLiouvilleIntegral_sub_rpow (by norm_num) (by norm_num) zero_lt_one, sub_zero,
      Real.one_rpow, mul_one, show (1 / 2 : ℝ) + 1 + 1 = 3 / 2 + 1 by norm_num,
      show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_add_one (by norm_num),
      gamma_three_halves_eq, gamma_two_eq]; ring
  · rw [riemannLiouvilleIntegralRight_const (by norm_num) zero_le_one, sub_zero, Real.one_rpow,
      smul_eq_mul, mul_one, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, gamma_three_halves_eq]; ring

end RiemannLiouville

/-! ### 2. Left- and Right-Sided Hadamard Fractional Integrals -/

section Hadamard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Constant evaluation of `hadamardIntegralRight` on a real Banach space ($\alpha > 0$,
$0 < x \le b$). -/
theorem hadamardIntegralRight_const [CompleteSpace E] {α b x : ℝ} (hα : 0 < α) (hx : 0 < x)
    (hxb : x ≤ b) (c : E) :
    hadamardIntegralRight α b (fun _ ↦ c) x =
      ((Real.log (b / x)) ^ α / Real.Gamma (α + 1)) • c := by
  have hb : 0 < b := hx.trans_le hxb
  rw [hadamardIntegralRight_eq_riemannLiouvilleIntegralRight hx hb,
    riemannLiouvilleIntegralRight_const hα (Real.log_le_log hx hxb) c, ← Real.log_div hb.ne' hx.ne']

/-- Interval-integral form of `hadamardIntegral` for $a \le x$. -/
theorem hadamardIntegral_eq_intervalIntegral {α a x : ℝ} (hax : a ≤ x) (f : ℝ → E) :
    hadamardIntegral α a f x =
      (Real.Gamma α)⁻¹ • ∫ t in a..x, ((Real.log (x / t)) ^ (α - 1) / t) • f t := by
  rw [hadamardIntegral_def, intervalIntegral.integral_of_le hax, integral_Ioc_eq_integral_Ioo,
    ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ ?_
  rw [smul_smul, div_mul_eq_div_div, div_eq_inv_mul]; congr 1; ring

/-- Interval-integral form of `hadamardIntegralRight` for $x \le b$. -/
theorem hadamardIntegralRight_eq_intervalIntegral {α b x : ℝ} (hxb : x ≤ b) (f : ℝ → E) :
    hadamardIntegralRight α b f x =
      (Real.Gamma α)⁻¹ • ∫ t in x..b, ((Real.log (t / x)) ^ (α - 1) / t) • f t := by
  rw [hadamardIntegralRight_def, intervalIntegral.integral_of_le hxb, integral_Ioc_eq_integral_Ioo,
    ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ ?_
  rw [smul_smul, div_mul_eq_div_div, div_eq_inv_mul]; congr 1; ring

/-- Logarithmic-power evaluation of `hadamardIntegral` on a real Banach space ($\alpha > 0$,
$\beta > -1$, $0 < a < x$). -/
theorem hadamardIntegral_log_div_rpow_smul [CompleteSpace E] {α β a x : ℝ}
    (hα : 0 < α) (hβ : -1 < β) (ha : 0 < a) (hax : a < x) (c : E) :
    hadamardIntegral α a (fun t ↦ (Real.log (t / a)) ^ β • c) x =
      (Real.Gamma (β + 1) / Real.Gamma (α + β + 1) * (Real.log (x / a)) ^ (α + β)) • c := by
  have hx : 0 < x := ha.trans hax
  rw [hadamardIntegral_eq_riemannLiouvilleIntegral ha hx,
    riemannLiouvilleIntegral_congr (g := fun u ↦ (u - Real.log a) ^ β • c) fun u _ ↦ by
      rw [Real.log_div (Real.exp_pos u).ne' ha.ne', Real.log_exp],
    riemannLiouvilleIntegral_sub_rpow_smul hα hβ (Real.log_lt_log ha hax) c,
    ← Real.log_div hx.ne' ha.ne']

/-- Logarithmic-power evaluation of `hadamardIntegralRight` on a real Banach space ($\alpha > 0$,
$\beta > -1$, $0 < x < b$). -/
theorem hadamardIntegralRight_log_div_rpow_smul [CompleteSpace E] {α β b x : ℝ}
    (hα : 0 < α) (hβ : -1 < β) (hx : 0 < x) (hxb : x < b) (c : E) :
    hadamardIntegralRight α b (fun t ↦ (Real.log (b / t)) ^ β • c) x =
      (Real.Gamma (β + 1) / Real.Gamma (α + β + 1) * (Real.log (b / x)) ^ (α + β)) • c := by
  have hb : 0 < b := hx.trans hxb
  rw [hadamardIntegralRight_eq_riemannLiouvilleIntegralRight hx hb,
    riemannLiouvilleIntegralRight_congr (g := fun u ↦ (Real.log b - u) ^ β • c) fun u _ ↦ by
      rw [Real.log_div hb.ne' (Real.exp_pos u).ne', Real.log_exp],
    riemannLiouvilleIntegralRight_sub_rpow_smul hα hβ (Real.log_lt_log hx hxb) c,
    ← Real.log_div hb.ne' hx.ne']

/-- Concrete `ℂ`-valued Hadamard integral witness on $[1, e]$ at $\alpha = 1 / 2$ alongside a
negative integrability witness. -/
theorem hadamardIntegral_complex_witness :
    HadamardIntegrable (1 / 2) 1 (fun _ : ℝ ↦ (1 + Complex.I : ℂ)) (Real.exp 1) ∧
      hadamardIntegral (1 / 2) 1 (fun _ : ℝ ↦ (1 + Complex.I : ℂ)) (Real.exp 1) =
        ((2 / Real.sqrt Real.pi : ℝ) • (1 + Complex.I : ℂ)) ∧
      hadamardIntegralRight (1 / 2) (Real.exp 1) (fun _ : ℝ ↦ Complex.I) 1 =
        ((2 / Real.sqrt Real.pi : ℝ) • Complex.I) ∧
      ¬ HadamardIntegrable (1 / 2) 1
        (fun t : ℝ ↦ (Real.log (Real.exp 1 / t)) ^ (-1 / 2 : ℝ) • Complex.I) (Real.exp 1) := by
  have hexp : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hG : Real.Gamma (1 / 2 + 1 : ℝ) = Real.sqrt Real.pi / 2 := by
    rw [show (1 / 2 + 1 : ℝ) = 3 / 2 by norm_num, gamma_three_halves_eq]
  refine ⟨ContinuousOn.hadamardIntegrable (by norm_num) zero_lt_one continuousOn_const, ?_, ?_, ?_⟩
  · rw [hadamardIntegral_const (by norm_num) zero_lt_one hexp.le, div_one, Real.log_exp,
      Real.one_rpow, hG]; congr 1; ring
  · rw [hadamardIntegralRight_const (by norm_num) zero_lt_one hexp.le, div_one, Real.log_exp,
      Real.one_rpow, hG]; congr 1; ring
  · intro h
    rw [hadamardIntegrable_iff_riemannLiouvilleIntegrable zero_lt_one (zero_lt_one.trans hexp),
      Real.log_one, Real.log_exp, riemannLiouvilleIntegrable_iff] at h
    refine riemannLiouvilleIntegral_complex_witness.2.2.2 (h.congr_fun (fun u _ ↦ ?_)
      measurableSet_Ioo)
    dsimp only; rw [Real.log_div (Real.exp_pos 1).ne' (Real.exp_pos u).ne', Real.log_exp,
      Real.log_exp]

/-- Concrete `ℝ`-valued Hadamard evaluation witness on $[1, e^2]$ via log-power reduction. -/
theorem hadamardIntegral_real_witness :
    hadamardIntegral 1 1 (fun t : ℝ ↦ Real.log t) (Real.exp 2) = 2 ∧
      hadamardIntegralRight 1 (Real.exp 1) (fun _ : ℝ ↦ (3 : ℝ)) 1 = 3 := by
  have h1e2 : (1 : ℝ) < Real.exp 2 := Real.one_lt_exp_iff.mpr zero_lt_two
  have h1e1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  refine ⟨?_, ?_⟩
  · rw [hadamardIntegral_congr (g := fun t ↦ (Real.log (t / 1)) ^ (1 : ℝ) • (1 : ℝ)) fun _ _ ↦ by
        simp,
      hadamardIntegral_log_div_rpow_smul one_pos (by norm_num) zero_lt_one h1e2 (1 : ℝ), div_one,
      Real.log_exp, smul_eq_mul, mul_one, show (1 : ℝ) + 1 + 1 = 3 by norm_num,
      show (1 : ℝ) + 1 = 2 by norm_num, gamma_two_eq, gamma_three_eq]; norm_num
  · rw [hadamardIntegralRight_const one_pos zero_lt_one h1e1.le (3 : ℝ), div_one, Real.log_exp,
      Real.one_rpow, show (1 : ℝ) + 1 = 2 by norm_num, gamma_two_eq, div_one, smul_eq_mul, one_mul]

end Hadamard

/-! ### 3. Left- and Right-Sided Katugampola Fractional Integrals -/

section Katugampola

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Interval-integral form of `katugampolaIntegral` with denominator
$(x^\rho - t^\rho)^{1 - \alpha}$ ($\rho > 0$, $0 \le a \le x$). -/
theorem katugampolaIntegral_eq_intervalIntegral_div {ρ α a x : ℝ}
    (hρ : 0 < ρ) (ha : 0 ≤ a) (hax : a ≤ x) (f : ℝ → E) :
    katugampolaIntegral ρ α a f x =
      (ρ ^ (1 - α) / Real.Gamma α) •
        ∫ t in a..x, (t ^ (ρ - 1) / (x ^ ρ - t ^ ρ) ^ (1 - α)) • f t := by
  rw [katugampolaIntegral_def, intervalIntegral.integral_of_le hax, integral_Ioc_eq_integral_Ioo,
    ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [sub_rpow_sub_one_eq_inv_rpow ha ht.1.le ht.2 hρ, smul_smul, div_eq_mul_inv (t ^ (ρ - 1))]
  congr 1; ring

/-- Interval-integral form of `katugampolaIntegralRight` with denominator
$(t^\rho - x^\rho)^{1 - \alpha}$ ($\rho > 0$, $0 \le x \le b$). -/
theorem katugampolaIntegralRight_eq_intervalIntegral_div {ρ α b x : ℝ}
    (hρ : 0 < ρ) (hx : 0 ≤ x) (hxb : x ≤ b) (f : ℝ → E) :
    katugampolaIntegralRight ρ α b f x =
      (ρ ^ (1 - α) / Real.Gamma α) •
        ∫ t in x..b, (t ^ (ρ - 1) / (t ^ ρ - x ^ ρ) ^ (1 - α)) • f t := by
  rw [katugampolaIntegralRight_def, intervalIntegral.integral_of_le hxb,
    integral_Ioc_eq_integral_Ioo, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [sub_rpow_sub_one_eq_inv_rpow_right hx ht.1 hρ, smul_smul, div_eq_mul_inv (t ^ (ρ - 1))]
  congr 1; ring

/-- Complex-valued interval-integral formula for `katugampolaIntegral` ($\rho > 0$,
$0 \le a \le x$). -/
theorem katugampolaIntegral_complex_eq_intervalIntegral {ρ α a x : ℝ}
    (hρ : 0 < ρ) (ha : 0 ≤ a) (hax : a ≤ x) (f : ℝ → ℂ) :
    katugampolaIntegral ρ α a f x =
      ((ρ ^ (1 - α) / Real.Gamma α : ℝ) : ℂ) *
        ∫ t in a..x, ((t ^ (ρ - 1) / (x ^ ρ - t ^ ρ) ^ (1 - α) : ℝ) : ℂ) * f t := by
  rw [katugampolaIntegral_eq_intervalIntegral_div hρ ha hax, complex_rpow_smul_eq_mul]
  congr 1

/-- Complex-valued interval-integral formula for `katugampolaIntegralRight` ($\rho > 0$,
$0 \le x \le b$). -/
theorem katugampolaIntegralRight_complex_eq_intervalIntegral {ρ α b x : ℝ}
    (hρ : 0 < ρ) (hx : 0 ≤ x) (hxb : x ≤ b) (f : ℝ → ℂ) :
    katugampolaIntegralRight ρ α b f x =
      ((ρ ^ (1 - α) / Real.Gamma α : ℝ) : ℂ) *
        ∫ t in x..b, ((t ^ (ρ - 1) / (t ^ ρ - x ^ ρ) ^ (1 - α) : ℝ) : ℂ) * f t := by
  rw [katugampolaIntegralRight_eq_intervalIntegral_div hρ hx hxb, complex_rpow_smul_eq_mul]
  congr 1

/-- Power-composition evaluation of `katugampolaIntegral` from basepoint $a = 0$ on any real Banach
space ($\rho > 0$, $\alpha > 0$, $\gamma > -\rho$, $x > 0$). -/
theorem katugampolaIntegral_rpow_smul [CompleteSpace E] {ρ α γ x : ℝ}
    (hρ : 0 < ρ) (hα : 0 < α) (hγ : -ρ < γ) (hx : 0 < x) (c : E) :
    katugampolaIntegral ρ α 0 (fun t : ℝ ↦ t ^ γ • c) x =
      (ρ ^ (-α) * (Real.Gamma (γ / ρ + 1) / Real.Gamma (α + γ / ρ + 1)) * x ^ (ρ * α + γ)) •
        c := by
  have hcongr : katugampolaIntegral ρ α 0 (fun t : ℝ ↦ t ^ γ • c) x =
      katugampolaIntegral ρ α 0 (fun t : ℝ ↦ ((t ^ ρ) ^ (γ / ρ)) • c) x :=
    katugampolaIntegral_congr fun t ht ↦ by rw [← Real.rpow_mul ht.1.le, mul_div_cancel₀ _ hρ.ne']
  rw [hcongr, katugampolaIntegral_comp_rpow_eq_riemannLiouvilleIntegral
    (g := fun u : ℝ ↦ u ^ (γ / ρ) • c) hρ le_rfl hx.le, Real.zero_rpow hρ.ne']
  have heq : riemannLiouvilleIntegral α 0 (fun u : ℝ ↦ u ^ (γ / ρ) • c) (x ^ ρ) =
      riemannLiouvilleIntegral α 0 (fun u : ℝ ↦ (u - 0) ^ (γ / ρ) • c) (x ^ ρ) :=
    riemannLiouvilleIntegral_congr fun _ _ ↦ by simp
  have hβ : -1 < γ / ρ := by rw [lt_div_iff₀ hρ]; linarith
  rw [heq, riemannLiouvilleIntegral_sub_rpow_smul hα hβ (Real.rpow_pos_of_pos hx ρ) c, sub_zero,
    smul_smul, ← Real.rpow_mul hx.le, show ρ * (α + γ / ρ) = ρ * α + γ by field_simp [hρ.ne']]
  congr 1; ring

/-- Concrete `ℂ`-valued Katugampola evaluations and power-composition witnesses. -/
theorem katugampolaIntegral_complex_witness :
    katugampolaIntegral 2 (1 / 2) 0 (fun _ : ℝ ↦ (1 + Complex.I : ℂ)) 1 =
        ((Real.sqrt 2 / Real.sqrt Real.pi : ℝ) • (1 + Complex.I : ℂ)) ∧
      katugampolaIntegralRight 2 1 2 (fun _ : ℝ ↦ Complex.I) 1 = ((3 / 2 : ℝ) • Complex.I) ∧
      katugampolaIntegral 2 (1 / 2) 0 (fun t : ℝ ↦ (t ^ (2 : ℝ)) • Complex.I) 1 =
        ((2 * Real.sqrt 2 / (3 * Real.sqrt Real.pi) : ℝ) • Complex.I) := by
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsqp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [katugampolaIntegral_const (by norm_num) (by norm_num) le_rfl zero_le_one,
      Real.zero_rpow (by norm_num), Real.one_rpow, sub_zero, Real.one_rpow,
      show (1 / 2 + 1 : ℝ) = 3 / 2 by norm_num, gamma_three_halves_eq, ← Real.sqrt_eq_rpow]
    congr 1; field_simp [hsq2, hsqp]; rw [Real.sq_sqrt zero_le_two]
  · rw [katugampolaIntegralRight_const (by norm_num) one_pos zero_le_one one_le_two,
      Real.one_rpow, Real.rpow_one, Real.rpow_one, show (1 + 1 : ℝ) = 2 by norm_num, gamma_two_eq]
    congr 1; norm_num
  · rw [katugampolaIntegral_rpow_smul (by norm_num) (by norm_num) (by norm_num) zero_lt_one
      Complex.I, div_self (by norm_num), show (1 / 2 : ℝ) + 1 + 1 = 3 / 2 + 1 by norm_num,
      show (1 : ℝ) + 1 = 2 by norm_num, gamma_two_eq, Real.Gamma_add_one (by norm_num),
      gamma_three_halves_eq, Real.one_rpow, mul_one,
      show (2 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt 2)⁻¹ by
        rw [Real.rpow_neg zero_le_two, Real.sqrt_eq_rpow]]
    congr 1; field_simp [hsq2, hsqp]; rw [Real.sq_sqrt zero_le_two]

/-- Concrete `ℝ`-valued Katugampola power-composition and right-sided evaluation witnesses. -/
theorem katugampolaIntegral_real_witness :
    katugampolaIntegral 2 1 0 (fun t : ℝ ↦ t ^ (2 : ℝ)) 1 = 1 / 4 ∧
      katugampolaIntegralRight 2 (1 / 2) 2 (fun t : ℝ ↦ t ^ (2 : ℝ) - 4) 1 =
        -(2 * Real.sqrt 6 / Real.sqrt Real.pi) := by
  refine ⟨?_, ?_⟩
  · rw [katugampolaIntegral_rpow_zero (by norm_num) one_pos (by norm_num) zero_lt_one,
      div_self (by norm_num), show (1 : ℝ) + 1 + 1 = 3 by norm_num,
      show (1 : ℝ) + 1 = 2 by norm_num, gamma_two_eq, gamma_three_eq, Real.rpow_neg_one,
      Real.one_rpow]
    norm_num
  · rw [show katugampolaIntegralRight 2 (1 / 2) 2 (fun t : ℝ ↦ t ^ (2 : ℝ) - 4) 1 =
        katugampolaIntegralRight 2 (1 / 2) 2 (fun t : ℝ ↦ (fun u : ℝ ↦ u - 4) (t ^ (2 : ℝ))) 1
        from rfl,
      katugampolaIntegralRight_comp_rpow_eq_riemannLiouvilleIntegralRight
        (g := fun u : ℝ ↦ u - 4) (ρ := 2) (by norm_num) zero_le_one (by norm_num),
      Real.one_rpow, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num, smul_eq_mul]
    have hrl : riemannLiouvilleIntegralRight (1 / 2) 4 (fun u : ℝ ↦ u - 4) 1 =
        -(4 * Real.sqrt 3 / Real.sqrt Real.pi) := by
      rw [riemannLiouvilleIntegralRight_congr (g := -(fun u : ℝ ↦ (4 - u) ^ (1 : ℝ) • (1 : ℝ)))
          fun u _ ↦ by dsimp only [Pi.neg_apply]; rw [smul_eq_mul, mul_one, Real.rpow_one]; ring,
        riemannLiouvilleIntegralRight_neg, riemannLiouvilleIntegralRight_sub_rpow_smul (by norm_num)
          (by norm_num) (by norm_num : (1 : ℝ) < 4) (1 : ℝ),
        smul_eq_mul, mul_one, show (1 / 2 : ℝ) + 1 + 1 = 3 / 2 + 1 by norm_num,
        show (1 : ℝ) + 1 = 2 by norm_num, gamma_two_eq, Real.Gamma_add_one (by norm_num),
        gamma_three_halves_eq, show (4 - 1 : ℝ) ^ (1 / 2 + 1 : ℝ) = 3 * Real.sqrt 3 by
          rw [show (4 - 1 : ℝ) = 3 by norm_num, add_comm,
            Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_one, ← Real.sqrt_eq_rpow]]; ring
    rw [hrl, show (2 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt 2)⁻¹ by
        rw [Real.rpow_neg zero_le_two, Real.sqrt_eq_rpow],
      show Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 by
        rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul zero_le_two]]
    have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hsqp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hsq2, hsqp]; rw [Real.sq_sqrt zero_le_two]; ring

end Katugampola

end Papers.arxiv_2404_09400
