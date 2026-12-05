module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ken Yamamoto, "Exact solution of the
   propagation of ON-OFF signals by dispersive waves", arXiv:2405.00271,
   https://arxiv.org/abs/2405.00271v1, DOI: https://doi.org/10.1088/1402-4896/ad478b. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Mehler
public import PaperLib.Analysis.SpecialFunctions.TrigPrincipalValue
public import Papers.arxiv_2405_00271.IntegralSolution

import PaperLib.Analysis.SpecialFunctions.FresnelSineTransform
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# Closed-Form Dispersive Wave Solution for Quadratic Dispersion $\omega(k) = D k^2$

This module formalizes the exact closed-form solution, Cauchy principal-value derivation,
spatiotemporal partial derivatives, classical Euler--Bernoulli beam partial differential equation,
initial and boundary regularity, and fixed-position large-time sinusoidal asymptotics for ON--OFF
signal propagation under the quadratic dispersion relation $\omega(k) = D k^2$ ($D > 0$) in Ken
Yamamoto, *Exact solution of the propagation of ON--OFF signals by dispersive waves*
(`arXiv:2405.00271v1`, `manuscript.tex`).

## Main declarations

* `quadraticWave`, `quadraticWave_def`,
  `quadraticWave_of_nonpos`, `quadraticWave_of_pos`,
  `quadraticWave_zero_right`, `quadraticWave_zero_left`:
  closed-form dispersive wave profile in terms of the normalized Euler--Fresnel integrals
  `Real.fresnelC` and `Real.fresnelS`, vanishing for $t \le 0$ and matching the harmonic source
  $A \sin(\Omega t)$ at $x = 0$ for $t \ge 0$.
* `hasImproperCauchyPV_quadratic_kernel`,
  `quadraticWave_eq_improperCauchyPV`:
  convergence and exact evaluation of the improper Cauchy principal-value integral on $[0, \infty)$
  around $k = K$, proving that the general integral-form solution specializes to `quadraticWave`
  for $0 < D$, $0 < K$, $\Omega = D K^2$, and $0 < t$.
* `hasDerivAt_quadraticWave_time`, `deriv_quadraticWave_time`,
  `hasDerivAt_quadraticWave_space`, `deriv_quadraticWave_space`:
  exact first-order temporal and spatial partial derivatives for $0 < t$, exhibiting complete
  algebraic cancellation of all Fresnel-derivative terms when $\Omega = D K^2$.
* `quadraticWave_pde`, `quadraticWave_eulerBernoulli`:
  satisfaction of the fourth-order dispersive beam equation
  $\partial_t^2 u = -D^2 \partial_x^4 u$ and the uniform Euler--Bernoulli beam equation
  $\mu \partial_t^2 u = -EI \partial_x^4 u$ ($D^2 = EI / \mu$) for all $x \in \mathbb{R}$ and
  $0 < t$.
* `continuousAt_quadraticWave_zero`,
  `hasDerivAt_quadraticWave_time_zero`,
  `continuousAt_deriv_quadraticWave_time_zero`:
  $C^1$ regularity in time across the switching instant $t = 0$ for every $0 < x$, establishing the
  quiescent initial conditions $u(x, 0) = 0$ and $\partial_t u(x, 0) = 0$.
* `tendsto_quadraticWave_sub_sin_atTop`:
  fixed-$x$ large-$t$ asymptotic convergence $u(x, t) - A \sin(\Omega t - K x) \to 0$ as
  $t \to +\infty$.

## Source correspondence

* `manuscript.tex` (`arXiv:2405.00271v1`):
  - Section 2: `quadraticWave_zero_right`,
    `quadraticWave_zero_left`, `continuousAt_quadraticWave_zero`,
    `hasDerivAt_quadraticWave_time_zero`,
    `continuousAt_deriv_quadraticWave_time_zero`,
    `quadraticWave_eq_improperCauchyPV`.
  - Section 4.1:
    `quadraticWave`, `quadraticWave_def`,
    `quadraticWave_of_nonpos`, `quadraticWave_of_pos`,
    `hasDerivAt_quadraticWave_time`, `deriv_quadraticWave_time`,
    `hasDerivAt_quadraticWave_space`, `deriv_quadraticWave_space`,
    `quadraticWave_pde`, `quadraticWave_eulerBernoulli`.
  - Section 4.2 (lines 270--272, fixed-$x$ large-$t$ sinusoidal regime):
    `tendsto_quadraticWave_sub_sin_atTop`.
  - Appendix B (`\label{apdx:b}`, derivation of `\eqref{eq:solution_Dk2}`):
    `hasImproperCauchyPV_quadratic_kernel`,
    `quadraticWave_eq_improperCauchyPV`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology

namespace Papers.arxiv_2405_00271

/-! ### Closed-Form Dispersive Wave Profile -/

/-- Exact closed-form dispersive wave solution $u(x, t)$ for an ON--OFF harmonic source
$u(0, t) = A \sin(\Omega t)$ switched on at $t = 0$ under quadratic dispersion $\omega(k) = D k^2$,
defined as $0$ for $t \le 0$ and via Euler--Fresnel integrals `Real.fresnelC` and `Real.fresnelS`
for $0 < t$. -/
def quadraticWave (A D Ω K x t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else
    let s := √(2 * π * D * t)
    let zMinus := (2 * D * K * t - x) / s
    let zPlus := (2 * D * K * t + x) / s
    let zZero := x / s
    A / 2 * (1 + Real.fresnelC zMinus + Real.fresnelS zMinus) * Real.sin (Ω * t - K * x) +
      A / 2 * (Real.fresnelC zMinus - Real.fresnelS zMinus) * Real.cos (Ω * t - K * x) +
      A / 2 * (1 - Real.fresnelC zPlus - Real.fresnelS zPlus) * Real.sin (Ω * t + K * x) -
      A / 2 * (Real.fresnelC zPlus - Real.fresnelS zPlus) * Real.cos (Ω * t + K * x) +
      A * (Real.fresnelC zZero - Real.fresnelS zZero)

/-- Defining formula for `quadraticWave`. -/
theorem quadraticWave_def (A D Ω K x t : ℝ) :
    quadraticWave A D Ω K x t =
      if t ≤ 0 then 0
      else
        let s := √(2 * π * D * t)
        let zMinus := (2 * D * K * t - x) / s
        let zPlus := (2 * D * K * t + x) / s
        let zZero := x / s
        A / 2 * (1 + Real.fresnelC zMinus + Real.fresnelS zMinus) * Real.sin (Ω * t - K * x) +
          A / 2 * (Real.fresnelC zMinus - Real.fresnelS zMinus) * Real.cos (Ω * t - K * x) +
          A / 2 * (1 - Real.fresnelC zPlus - Real.fresnelS zPlus) * Real.sin (Ω * t + K * x) -
          A / 2 * (Real.fresnelC zPlus - Real.fresnelS zPlus) * Real.cos (Ω * t + K * x) +
          A * (Real.fresnelC zZero - Real.fresnelS zZero) := by rfl

/-- `quadraticWave` vanishes for non-positive time `t ≤ 0`. -/
theorem quadraticWave_of_nonpos {A D Ω K x t : ℝ} (ht : t ≤ 0) :
    quadraticWave A D Ω K x t = 0 := by
  rw [quadraticWave_def]; split_ifs; rfl

/-- Explicit Euler--Fresnel representation of `quadraticWave` for `0 < t`. -/
theorem quadraticWave_of_pos {A D Ω K x t : ℝ} (ht : 0 < t) :
    quadraticWave A D Ω K x t =
      let s := √(2 * π * D * t)
      let zMinus := (2 * D * K * t - x) / s
      let zPlus := (2 * D * K * t + x) / s
      let zZero := x / s
      A / 2 * (1 + Real.fresnelC zMinus + Real.fresnelS zMinus) * Real.sin (Ω * t - K * x) +
        A / 2 * (Real.fresnelC zMinus - Real.fresnelS zMinus) * Real.cos (Ω * t - K * x) +
        A / 2 * (1 - Real.fresnelC zPlus - Real.fresnelS zPlus) * Real.sin (Ω * t + K * x) -
        A / 2 * (Real.fresnelC zPlus - Real.fresnelS zPlus) * Real.cos (Ω * t + K * x) +
        A * (Real.fresnelC zZero - Real.fresnelS zZero) := by
  rw [quadraticWave_def]
  split_ifs with h
  · linarith
  · rfl

/-- Initial displacement condition at $t = 0$: `quadraticWave A D Ω K x 0 = 0`. -/
@[simp, grind =]
theorem quadraticWave_zero_right (A D Ω K x : ℝ) :
    quadraticWave A D Ω K x 0 = 0 :=
  quadraticWave_of_nonpos le_rfl

/-- Boundary condition at the wave source $x = 0$: for every `0 ≤ t`,
`quadraticWave A D Ω K 0 t = A * Real.sin (Ω * t)`. -/
theorem quadraticWave_zero_left {A D Ω K t : ℝ} (ht : 0 ≤ t) :
    quadraticWave A D Ω K 0 t = A * Real.sin (Ω * t) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · rw [quadraticWave_of_pos ht_pos]
    dsimp only
    rw [sub_zero, add_zero, zero_div, fresnelC_zero, fresnelS_zero, mul_zero, sub_zero, add_zero]
    ring

/-! ### Appendix B: Exact Cauchy Principal-Value Derivation -/

private lemma sin_sq_mul_sin_div_eq_sinc (α β k : ℝ) :
    Real.sin (α * k ^ 2) * Real.sin (β * k) / k = β * Real.sin (α * k ^ 2) * Real.sinc (β * k) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rcases eq_or_ne β 0 with rfl | hβ
    · simp
    · rw [Real.sinc_of_ne_zero (mul_ne_zero hβ hk)]
      field_simp [hβ, hk]

private lemma hasImproperTailIntegral_sin_sq_mul_sin_div {α : ℝ} (hα : 0 < α) (β : ℝ) :
    MeasureTheory.HasImproperTailIntegral
      (fun k : ℝ ↦ Real.sin (α * k ^ 2) * Real.sin (β * k) / k) 0
      (π / 2 * (Real.fresnelC (β / √(2 * π * α)) - Real.fresnelS (β / √(2 * π * α)))) := by
  rw [MeasureTheory.hasImproperTailIntegral_def]
  refine ⟨fun R _ ↦ ?_, ?_⟩
  · have hcont : Continuous (fun k : ℝ ↦ β * Real.sin (α * k ^ 2) * Real.sinc (β * k)) := by
      fun_prop
    exact (hcont.intervalIntegrable 0 R).congr fun k _ ↦ (sin_sq_mul_sin_div_eq_sinc α β k).symm
  · have hlim := Real.tendsto_intervalIntegral_sin_sq_mul_sin_div_atTop α β
    rwa [Real.sign_of_pos hα, abs_of_pos hα, mul_one] at hlim

private lemma hasImproperTailIntegral_cos_sq_mul_sin_div {α : ℝ} (hα : 0 < α) (β : ℝ) :
    MeasureTheory.HasImproperTailIntegral
      (fun k : ℝ ↦ Real.cos (α * k ^ 2) * Real.sin (β * k) / k) 0
      (π / 2 * (Real.fresnelC (β / √(2 * π * α)) + Real.fresnelS (β / √(2 * π * α)))) := by
  rw [MeasureTheory.hasImproperTailIntegral_def]
  refine ⟨fun R _ ↦ ?_, ?_⟩
  · have hcont : Continuous (fun k : ℝ ↦ β * Real.cos (α * k ^ 2) * Real.sinc (β * k)) := by
      fun_prop
    refine (hcont.intervalIntegrable 0 R).congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with k hk
    have hk0 : k ≠ 0 := by simpa using hk
    rcases eq_or_ne β 0 with rfl | hβ
    · simp
    · rw [Real.sinc_of_ne_zero (mul_ne_zero hβ hk0)]
      field_simp [hβ, hk0]
  · have hlim := Real.tendsto_intervalIntegral_cos_sq_mul_sin_div_atTop hα.ne' β
    rwa [abs_of_pos hα] at hlim

private lemma shifted_quadratic_cos_diff_sum {D K Ω : ℝ} (hΩ : Ω = D * K ^ 2) (x t k : ℝ) :
    (Real.cos (D * (k + K) ^ 2 * t - (k + K) * x) -
        Real.cos (D * (k + K) ^ 2 * t + (k + K) * x)) +
      (Real.cos (D * (k - K) ^ 2 * t - (k - K) * x) -
        Real.cos (D * (k - K) ^ 2 * t + (k - K) * x)) =
      -2 * Real.sin (Ω * t - K * x) *
          (Real.cos (D * t * k ^ 2) * Real.sin ((2 * D * K * t - x) * k)) -
        2 * Real.cos (Ω * t - K * x) *
          (Real.sin (D * t * k ^ 2) * Real.sin ((2 * D * K * t - x) * k)) +
        2 * Real.sin (Ω * t + K * x) *
          (Real.cos (D * t * k ^ 2) * Real.sin ((2 * D * K * t + x) * k)) +
        2 * Real.cos (Ω * t + K * x) *
          (Real.sin (D * t * k ^ 2) * Real.sin ((2 * D * K * t + x) * k)) := by
  subst hΩ
  set θm : ℝ := D * K ^ 2 * t - K * x
  set θp : ℝ := D * K ^ 2 * t + K * x
  set βm : ℝ := 2 * D * K * t - x
  set βp : ℝ := 2 * D * K * t + x
  have h1 : D * (k + K) ^ 2 * t - (k + K) * x = (D * t * k ^ 2 + θm) + βm * k := by
    dsimp only [θm, βm]; ring
  have h2 : D * (k - K) ^ 2 * t + (k - K) * x = (D * t * k ^ 2 + θm) - βm * k := by
    dsimp only [θm, βm]; ring
  have h3 : D * (k + K) ^ 2 * t + (k + K) * x = (D * t * k ^ 2 + θp) + βp * k := by
    dsimp only [θp, βp]; ring
  have h4 : D * (k - K) ^ 2 * t - (k - K) * x = (D * t * k ^ 2 + θp) - βp * k := by
    dsimp only [θp, βp]; ring
  rw [h1, h2, h3, h4, Real.cos_add (D * t * k ^ 2 + θm), Real.cos_sub (D * t * k ^ 2 + θm),
    Real.cos_add (D * t * k ^ 2 + θp), Real.cos_sub (D * t * k ^ 2 + θp),
    Real.sin_add (D * t * k ^ 2) θm, Real.cos_add (D * t * k ^ 2) θm,
    Real.sin_add (D * t * k ^ 2) θp, Real.cos_add (D * t * k ^ 2) θp]
  ring

/-- Convergence and closed-form evaluation of the improper Cauchy principal value of the quadratic
dispersive kernel on `[0, ∞)` around `K > 0`, for `0 < D`, `Ω = D * K ^ 2`, and `0 < t`. -/
theorem hasImproperCauchyPV_quadratic_kernel {D K Ω : ℝ} (hD : 0 < D) (hK : 0 < K)
    (hΩ : Ω = D * K ^ 2) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    let s := √(2 * π * D * t)
    let zMinus := (2 * D * K * t - x) / s
    let zPlus := (2 * D * K * t + x) / s
    let zZero := x / s
    MeasureTheory.HasImproperCauchyPV
      (fun k : ℝ ↦
        k / (k ^ 2 - K ^ 2) * (1 / (D * k ^ 2)) *
          (Real.cos (D * k ^ 2 * t - k * x) - Real.cos (D * k ^ 2 * t + k * x)))
      K
      (π / (2 * Ω) *
        (-(Real.fresnelC zMinus + Real.fresnelS zMinus) * Real.sin (Ω * t - K * x) -
          (Real.fresnelC zMinus - Real.fresnelS zMinus) * Real.cos (Ω * t - K * x) +
          (Real.fresnelC zPlus + Real.fresnelS zPlus) * Real.sin (Ω * t + K * x) +
          (Real.fresnelC zPlus - Real.fresnelS zPlus) * Real.cos (Ω * t + K * x) -
          2 * (Real.fresnelC zZero - Real.fresnelS zZero))) := by
  dsimp only
  set s : ℝ := √(2 * π * D * t)
  set α : ℝ := D * t
  have hα : 0 < α := mul_pos hD ht
  have hs_eq : √(2 * π * α) = s := by
    dsimp only [α, s]; rw [show 2 * π * (D * t) = 2 * π * D * t by ring]
  set zMinus : ℝ := (2 * D * K * t - x) / s
  set zPlus : ℝ := (2 * D * K * t + x) / s
  set zZero : ℝ := x / s
  let h : ℝ → ℝ := fun k ↦ Real.cos (D * k ^ 2 * t - k * x) - Real.cos (D * k ^ 2 * t + k * x)
  have hh_sin : ∀ k : ℝ, h k = 2 * (Real.sin (α * k ^ 2) * Real.sin (x * k)) := fun k ↦ by
    dsimp only [h, α]
    rw [show D * k ^ 2 * t = D * t * k ^ 2 by ring, show k * x = x * k by ring,
      Real.cos_sub, Real.cos_add]
    ring
  have hodd : ∀ k : ℝ, h (-k) = -h k := fun k ↦ by
    dsimp only [h]; rw [neg_sq, neg_mul, sub_neg_eq_add, ← sub_eq_add_neg]; ring
  have hcont : Continuous h := by dsimp only [h]; fun_prop
  have hdiff : DifferentiableAt ℝ h K := by dsimp only [h]; fun_prop
  have htend : Tendsto (fun k : ℝ ↦ h k / k) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hk]
    refine div_le_div_of_nonneg_right ?_ hk.le
    dsimp only [h]
    calc |Real.cos (D * k ^ 2 * t - k * x) - Real.cos (D * k ^ 2 * t + k * x)|
        ≤ |Real.cos (D * k ^ 2 * t - k * x)| + |Real.cos (D * k ^ 2 * t + k * x)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
      _ = 2 := by norm_num
  have ht_cm := hasImproperTailIntegral_cos_sq_mul_sin_div hα (2 * D * K * t - x)
  have ht_sm := hasImproperTailIntegral_sin_sq_mul_sin_div hα (2 * D * K * t - x)
  have ht_cp := hasImproperTailIntegral_cos_sq_mul_sin_div hα (2 * D * K * t + x)
  have ht_sp := hasImproperTailIntegral_sin_sq_mul_sin_div hα (2 * D * K * t + x)
  rw [hs_eq] at ht_cm ht_sm ht_cp ht_sp
  have hcomb_tail :=
    (((ht_cm.const_mul (-2 * Real.sin (Ω * t - K * x))).sub
        (ht_sm.const_mul (2 * Real.cos (Ω * t - K * x)))).add
      (ht_cp.const_mul (2 * Real.sin (Ω * t + K * x)))).add
      (ht_sp.const_mul (2 * Real.cos (Ω * t + K * x)))
  have hshift_tail : MeasureTheory.HasImproperTailIntegral
      (fun k : ℝ ↦ (h (k + K) + h (k - K)) / k) 0
      ((-2 * Real.sin (Ω * t - K * x) * (π / 2 * (Real.fresnelC zMinus + Real.fresnelS zMinus)) -
          2 * Real.cos (Ω * t - K * x) * (π / 2 * (Real.fresnelC zMinus - Real.fresnelS zMinus))) +
        2 * Real.sin (Ω * t + K * x) * (π / 2 * (Real.fresnelC zPlus + Real.fresnelS zPlus)) +
        2 * Real.cos (Ω * t + K * x) * (π / 2 * (Real.fresnelC zPlus - Real.fresnelS zPlus))) := by
    refine hcomb_tail.congr fun k _ ↦ ?_
    dsimp only [h]
    rw [shifted_quadratic_cos_diff_sum hΩ x t k]
    dsimp only [α]
    ring
  have hpv₁ := MeasureTheory.hasImproperCauchyPV_div_sq_sub_sq_of_odd hK hodd hcont hdiff htend
    hshift_tail
  have hg₀_tail : MeasureTheory.HasImproperTailIntegral (fun k : ℝ ↦ h k / k) 0
      (2 * (π / 2 * (Real.fresnelC zZero - Real.fresnelS zZero))) := by
    have ht0 := (hasImproperTailIntegral_sin_sq_mul_sin_div hα x).const_mul 2
    rw [hs_eq] at ht0
    exact ht0.congr fun k _ ↦ by dsimp only; rw [hh_sin k]; ring
  have hg₀_cont : Continuous (fun k : ℝ ↦ h k / k) := by
    have hc : Continuous (fun k : ℝ ↦ 2 * (x * Real.sin (α * k ^ 2) * Real.sinc (x * k))) := by
      fun_prop
    exact hc.congr fun k ↦ by
      rw [hh_sin k, mul_div_assoc, sin_sq_mul_sin_div_eq_sinc]
  have hpv₀ := hg₀_tail.hasImproperCauchyPV hK hg₀_cont.continuousOn
  have hΩ_pos : 0 < Ω := by rw [hΩ]; positivity
  have hpv_diff := (hpv₁.sub hpv₀).const_mul (1 / Ω)
  have hval : 1 / Ω *
      ((((-2 * Real.sin (Ω * t - K * x) * (π / 2 * (Real.fresnelC zMinus + Real.fresnelS zMinus)) -
            2 * Real.cos (Ω * t - K * x) *
              (π / 2 * (Real.fresnelC zMinus - Real.fresnelS zMinus))) +
          2 * Real.sin (Ω * t + K * x) * (π / 2 * (Real.fresnelC zPlus + Real.fresnelS zPlus)) +
          2 * Real.cos (Ω * t + K * x) *
            (π / 2 * (Real.fresnelC zPlus - Real.fresnelS zPlus))) / 2) -
        2 * (π / 2 * (Real.fresnelC zZero - Real.fresnelS zZero))) =
      π / (2 * Ω) *
        (-(Real.fresnelC zMinus + Real.fresnelS zMinus) * Real.sin (Ω * t - K * x) -
          (Real.fresnelC zMinus - Real.fresnelS zMinus) * Real.cos (Ω * t - K * x) +
          (Real.fresnelC zPlus + Real.fresnelS zPlus) * Real.sin (Ω * t + K * x) +
          (Real.fresnelC zPlus - Real.fresnelS zPlus) * Real.cos (Ω * t + K * x) -
          2 * (Real.fresnelC zZero - Real.fresnelS zZero)) := by
    field_simp [hΩ_pos.ne']
  rw [hval] at hpv_diff
  refine hpv_diff.congr fun k hk ↦ ?_
  dsimp only [h]
  rcases eq_or_lt_of_le (show 0 ≤ k from hk.1) with rfl | hk_pos
  · simp
  · have hk_ne_K : k - K ≠ 0 := sub_ne_zero.mpr hk.2
    have hk_ne_negK : k + K ≠ 0 := by linarith
    have hsq_ne : k ^ 2 - K ^ 2 ≠ 0 := sq_sub_sq k K ▸ mul_ne_zero hk_ne_negK hk_ne_K
    rw [hΩ]
    field_simp [hD.ne', hK.ne', hk_pos.ne', hsq_ne]
    ring

/-- **Exact Cauchy principal-value representation of `quadraticWave`**: for `0 < D`,
`0 < K`, `Ω = D * K ^ 2`, `A x : ℝ`, and `0 < t`, the general integral-form dispersive wave
specializes to the closed-form Euler--Fresnel solution `quadraticWave A D Ω K x t`. -/
theorem quadraticWave_eq_improperCauchyPV {D K Ω : ℝ} (hD : 0 < D) (hK : 0 < K)
    (hΩ : Ω = D * K ^ 2) (A x : ℝ) {t : ℝ} (ht : 0 < t) :
    A / 2 * Real.sin (Ω * t - K * x) + A / 2 * Real.sin (Ω * t + K * x) -
      A / π * Ω *
        MeasureTheory.improperCauchyPV
          (fun k : ℝ ↦
            k / (k ^ 2 - K ^ 2) * (1 / (D * k ^ 2)) *
              (Real.cos (D * k ^ 2 * t - k * x) - Real.cos (D * k ^ 2 * t + k * x)))
          K =
      quadraticWave A D Ω K x t := by
  have hΩ_pos : 0 < Ω := by rw [hΩ]; positivity
  rw [(hasImproperCauchyPV_quadratic_kernel hD hK hΩ x ht).improperCauchyPV_eq,
    quadraticWave_of_pos ht]
  dsimp only
  field_simp [Real.pi_ne_zero, hΩ_pos.ne']
  ring

/-- **Specialization of `generalWave` to quadratic dispersion $\omega(k) = D k^2$**: for `0 < D`,
`0 < K`, `Ω = D * K ^ 2`, and all `A x t : ℝ`, `generalWave (fun k ↦ D * k ^ 2) A Ω K x t` equals
`quadraticWave A D Ω K x t`. -/
theorem generalWave_quadratic {D K Ω : ℝ} (hD : 0 < D) (hK : 0 < K)
    (hΩ : Ω = D * K ^ 2) (A x t : ℝ) :
    generalWave (fun k : ℝ ↦ D * k ^ 2) A Ω K x t = quadraticWave A D Ω K x t := by
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · rw [generalWave_of_neg _ A Ω K x ht_neg, quadraticWave_of_nonpos ht_neg.le]
  · rw [generalWave_zero_right, quadraticWave_zero_right]
  · rw [generalWave_of_nonneg _ A Ω K x ht_pos.le]
    exact quadraticWave_eq_improperCauchyPV hD hK hΩ A x ht_pos

/-! ### Exact Spatiotemporal Derivatives and Euler--Bernoulli Beam PDE -/

private def fresnelWave (z θ : ℝ) : ℝ :=
  (Real.fresnelC z + Real.fresnelS z) * Real.sin θ +
    (Real.fresnelC z - Real.fresnelS z) * Real.cos θ

private def fresnelWaveDeriv (z θ : ℝ) : ℝ :=
  (Real.fresnelC z + Real.fresnelS z) * Real.cos θ -
    (Real.fresnelC z - Real.fresnelS z) * Real.sin θ

private lemma hasDerivAt_fresnelWave {z θ : ℝ → ℝ} {z' θ' ξ : ℝ}
    (hz : HasDerivAt z z' ξ) (hθ : HasDerivAt θ θ' ξ) :
    HasDerivAt (fun u ↦ fresnelWave (z u) (θ u))
      ((Real.cos (π / 2 * z ξ ^ 2 - θ ξ) - Real.sin (π / 2 * z ξ ^ 2 - θ ξ)) * z' +
        fresnelWaveDeriv (z ξ) (θ ξ) * θ') ξ := by
  have hC : HasDerivAt (fun u ↦ Real.fresnelC (z u)) (Real.cos (π / 2 * z ξ ^ 2) * z') ξ :=
    (Real.hasDerivAt_fresnelC (z ξ)).comp ξ hz
  have hS : HasDerivAt (fun u ↦ Real.fresnelS (z u)) (Real.sin (π / 2 * z ξ ^ 2) * z') ξ :=
    (Real.hasDerivAt_fresnelS (z ξ)).comp ξ hz
  have hsin : HasDerivAt (fun u ↦ Real.sin (θ u)) (Real.cos (θ ξ) * θ') ξ := hθ.sin
  have hcos : HasDerivAt (fun u ↦ Real.cos (θ u)) (-Real.sin (θ ξ) * θ') ξ := by
    simpa only [neg_mul] using hθ.cos
  refine (((hC.add hS).mul hsin).add ((hC.sub hS).mul hcos)).congr_deriv ?_
  simp only [Pi.add_apply, Pi.sub_apply, Real.cos_sub, Real.sin_sub, fresnelWaveDeriv]
  ring

private lemma hasDerivAt_fresnelWaveDeriv {z θ : ℝ → ℝ} {z' θ' ξ : ℝ}
    (hz : HasDerivAt z z' ξ) (hθ : HasDerivAt θ θ' ξ) :
    HasDerivAt (fun u ↦ fresnelWaveDeriv (z u) (θ u))
      ((Real.cos (π / 2 * z ξ ^ 2 - θ ξ) + Real.sin (π / 2 * z ξ ^ 2 - θ ξ)) * z' -
        fresnelWave (z ξ) (θ ξ) * θ') ξ := by
  have hC : HasDerivAt (fun u ↦ Real.fresnelC (z u)) (Real.cos (π / 2 * z ξ ^ 2) * z') ξ :=
    (Real.hasDerivAt_fresnelC (z ξ)).comp ξ hz
  have hS : HasDerivAt (fun u ↦ Real.fresnelS (z u)) (Real.sin (π / 2 * z ξ ^ 2) * z') ξ :=
    (Real.hasDerivAt_fresnelS (z ξ)).comp ξ hz
  have hsin : HasDerivAt (fun u ↦ Real.sin (θ u)) (Real.cos (θ ξ) * θ') ξ := hθ.sin
  have hcos : HasDerivAt (fun u ↦ Real.cos (θ u)) (-Real.sin (θ ξ) * θ') ξ := by
    simpa only [neg_mul] using hθ.cos
  refine (((hC.add hS).mul hcos).sub ((hC.sub hS).mul hsin)).congr_deriv ?_
  simp only [Pi.add_apply, Pi.sub_apply, Real.cos_sub, Real.sin_sub, fresnelWave]
  ring

private lemma hasDerivAt_affine_div_sqrt {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (c b : ℝ) :
    HasDerivAt (fun τ ↦ (c * τ + b) / √(2 * π * D * τ))
      (((c * t - b) / √(2 * π * D * t)) / (2 * t)) t := by
  have hrad_pos : 0 < 2 * π * D * t := by positivity
  have hs_pos : 0 < √(2 * π * D * t) := Real.sqrt_pos.mpr hrad_pos
  have hnum : HasDerivAt (fun τ ↦ c * τ + b) c t := by
    simpa using ((hasDerivAt_id t).const_mul c).add_const b
  have hrad : HasDerivAt (fun τ ↦ 2 * π * D * τ) (2 * π * D) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π * D)
  have hden : HasDerivAt (fun τ ↦ √(2 * π * D * τ)) ((2 * π * D) / (2 * √(2 * π * D * t))) t :=
    hrad.sqrt hrad_pos.ne'
  refine (hnum.div hden hs_pos.ne').congr_deriv ?_
  have hsq : √(2 * π * D * t) ^ 2 = 2 * π * D * t := Real.sq_sqrt hrad_pos.le
  field_simp [hs_pos.ne', ht.ne']
  rw [hsq]
  ring

private lemma phase_zMinus_eq {D K Ω t : ℝ} (hD : 0 < D) (hΩ : Ω = D * K ^ 2) (ht : 0 < t)
    (x : ℝ) :
    π / 2 * ((2 * D * K * t - x) / √(2 * π * D * t)) ^ 2 - (Ω * t - K * x) =
      x ^ 2 / (4 * D * t) := by
  subst hΩ
  rw [div_pow, Real.sq_sqrt (by positivity)]
  field_simp [Real.pi_ne_zero, hD.ne', ht.ne']
  ring

private lemma phase_zPlus_eq {D K Ω t : ℝ} (hD : 0 < D) (hΩ : Ω = D * K ^ 2) (ht : 0 < t)
    (x : ℝ) :
    π / 2 * ((2 * D * K * t + x) / √(2 * π * D * t)) ^ 2 - (Ω * t + K * x) =
      x ^ 2 / (4 * D * t) := by
  subst hΩ
  rw [div_pow, Real.sq_sqrt (by positivity)]
  field_simp [Real.pi_ne_zero, hD.ne', ht.ne']
  ring

private lemma phase_zZero_eq {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    π / 2 * (x / √(2 * π * D * t)) ^ 2 - 0 = x ^ 2 / (4 * D * t) := by
  rw [sub_zero, div_pow, Real.sq_sqrt (by positivity)]
  field_simp [Real.pi_ne_zero, hD.ne', ht.ne']
  ring

private lemma quadraticWave_eq_fresnelWave {A D Ω K x t : ℝ} (ht : 0 < t) :
    let s := √(2 * π * D * t)
    quadraticWave A D Ω K x t =
      A / 2 * (Real.sin (Ω * t - K * x) +
        fresnelWave ((2 * D * K * t - x) / s) (Ω * t - K * x) +
        Real.sin (Ω * t + K * x) -
        fresnelWave ((2 * D * K * t + x) / s) (Ω * t + K * x)) +
      A * fresnelWave (x / s) 0 := by
  rw [quadraticWave_of_pos ht]
  dsimp only [fresnelWave]
  rw [Real.sin_zero, Real.cos_zero]
  ring

/-- Exact first-order temporal derivative of `quadraticWave` for `0 < D`,
`Ω = D * K ^ 2`, and `0 < t`, where all Fresnel-derivative contributions cancel identically. -/
theorem hasDerivAt_quadraticWave_time {D K Ω : ℝ} (hD : 0 < D) (hΩ : Ω = D * K ^ 2)
    (A x : ℝ) {t : ℝ} (ht : 0 < t) :
    let s := √(2 * π * D * t)
    let zMinus := (2 * D * K * t - x) / s
    let zPlus := (2 * D * K * t + x) / s
    HasDerivAt (fun τ ↦ quadraticWave A D Ω K x τ)
      (A * Ω / 2 * (1 + Real.fresnelC zMinus + Real.fresnelS zMinus) * Real.cos (Ω * t - K * x) -
        A * Ω / 2 * (Real.fresnelC zMinus - Real.fresnelS zMinus) * Real.sin (Ω * t - K * x) +
        A * Ω / 2 * (1 - Real.fresnelC zPlus - Real.fresnelS zPlus) * Real.cos (Ω * t + K * x) +
        A * Ω / 2 * (Real.fresnelC zPlus - Real.fresnelS zPlus) * Real.sin (Ω * t + K * x)) t := by
  dsimp only
  set s : ℝ := √(2 * π * D * t)
  have hzm : HasDerivAt (fun τ ↦ (2 * D * K * τ - x) / √(2 * π * D * τ))
      (((2 * D * K * t + x) / s) / (2 * t)) t := by
    simpa only [sub_eq_add_neg, neg_neg] using hasDerivAt_affine_div_sqrt hD ht (2 * D * K) (-x)
  have hzp : HasDerivAt (fun τ ↦ (2 * D * K * τ + x) / √(2 * π * D * τ))
      (((2 * D * K * t - x) / s) / (2 * t)) t :=
    hasDerivAt_affine_div_sqrt hD ht (2 * D * K) x
  have hz0 : HasDerivAt (fun τ ↦ x / √(2 * π * D * τ)) (((-x) / s) / (2 * t)) t := by
    simpa only [zero_mul, zero_add, zero_sub] using hasDerivAt_affine_div_sqrt hD ht 0 x
  have hθm : HasDerivAt (fun τ ↦ Ω * τ - K * x) Ω t := by
    simpa using ((hasDerivAt_id t).const_mul Ω).sub_const (K * x)
  have hθp : HasDerivAt (fun τ ↦ Ω * τ + K * x) Ω t := by
    simpa using ((hasDerivAt_id t).const_mul Ω).add_const (K * x)
  have hfw_m := hasDerivAt_fresnelWave hzm hθm
  have hfw_p := hasDerivAt_fresnelWave hzp hθp
  have hfw_0 := hasDerivAt_fresnelWave hz0 (hasDerivAt_const t (0 : ℝ))
  refine ((((((hθm.sin.add hfw_m).add hθp.sin).sub hfw_p).const_mul (A / 2)).add
      (hfw_0.const_mul A)).congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [phase_zMinus_eq hD hΩ ht x, phase_zPlus_eq hD hΩ ht x, phase_zZero_eq hD ht x]
    dsimp only [s, fresnelWaveDeriv]
    ring
  · filter_upwards [Ioi_mem_nhds ht] with τ hτ
    exact quadraticWave_eq_fresnelWave hτ

/-- `deriv` form of the first-order temporal derivative of `quadraticWave` for
`0 < D`, `Ω = D * K ^ 2`, and `0 < t`. -/
theorem deriv_quadraticWave_time {D K Ω : ℝ} (hD : 0 < D) (hΩ : Ω = D * K ^ 2)
    (A x : ℝ) {t : ℝ} (ht : 0 < t) :
    let s := √(2 * π * D * t)
    let zMinus := (2 * D * K * t - x) / s
    let zPlus := (2 * D * K * t + x) / s
    deriv (fun τ ↦ quadraticWave A D Ω K x τ) t =
      A * Ω / 2 * (1 + Real.fresnelC zMinus + Real.fresnelS zMinus) * Real.cos (Ω * t - K * x) -
        A * Ω / 2 * (Real.fresnelC zMinus - Real.fresnelS zMinus) * Real.sin (Ω * t - K * x) +
        A * Ω / 2 * (1 - Real.fresnelC zPlus - Real.fresnelS zPlus) * Real.cos (Ω * t + K * x) +
        A * Ω / 2 * (Real.fresnelC zPlus - Real.fresnelS zPlus) * Real.sin (Ω * t + K * x) :=
  (hasDerivAt_quadraticWave_time hD hΩ A x ht).deriv

/-- Exact first-order spatial derivative of `quadraticWave` for `0 < D`,
`Ω = D * K ^ 2`, and `0 < t`, where all Fresnel-derivative contributions cancel identically. -/
theorem hasDerivAt_quadraticWave_space {D K Ω : ℝ} (hD : 0 < D) (hΩ : Ω = D * K ^ 2)
    (A x : ℝ) {t : ℝ} (ht : 0 < t) :
    let s := √(2 * π * D * t)
    let zMinus := (2 * D * K * t - x) / s
    let zPlus := (2 * D * K * t + x) / s
    HasDerivAt (fun y ↦ quadraticWave A D Ω K y t)
      (-(A * K / 2) * (1 + Real.fresnelC zMinus + Real.fresnelS zMinus) * Real.cos (Ω * t - K * x) +
        A * K / 2 * (Real.fresnelC zMinus - Real.fresnelS zMinus) * Real.sin (Ω * t - K * x) +
        A * K / 2 * (1 - Real.fresnelC zPlus - Real.fresnelS zPlus) * Real.cos (Ω * t + K * x) +
        A * K / 2 * (Real.fresnelC zPlus - Real.fresnelS zPlus) * Real.sin (Ω * t + K * x)) x := by
  dsimp only
  set s : ℝ := √(2 * π * D * t)
  have hzm : HasDerivAt (fun y ↦ (2 * D * K * t - y) / s) (-1 / s) x :=
    (((hasDerivAt_const x (2 * D * K * t)).sub (hasDerivAt_id x)).div_const s).congr_deriv (by ring)
  have hzp : HasDerivAt (fun y ↦ (2 * D * K * t + y) / s) (1 / s) x :=
    (((hasDerivAt_const x (2 * D * K * t)).add (hasDerivAt_id x)).div_const s).congr_deriv (by ring)
  have hz0 : HasDerivAt (fun y ↦ y / s) (1 / s) x :=
    ((hasDerivAt_id' x).div_const s).congr_deriv (by ring)
  have hθm : HasDerivAt (fun y ↦ Ω * t - K * y) (-K) x :=
    ((hasDerivAt_const x (Ω * t)).sub ((hasDerivAt_id x).const_mul K)).congr_deriv (by ring)
  have hθp : HasDerivAt (fun y ↦ Ω * t + K * y) K x :=
    ((hasDerivAt_const x (Ω * t)).add ((hasDerivAt_id x).const_mul K)).congr_deriv (by ring)
  have hfw_m := hasDerivAt_fresnelWave hzm hθm
  have hfw_p := hasDerivAt_fresnelWave hzp hθp
  have hfw_0 := hasDerivAt_fresnelWave hz0 (hasDerivAt_const x (0 : ℝ))
  have hfn : (fun y ↦ quadraticWave A D Ω K y t) = fun y ↦
      A / 2 * (Real.sin (Ω * t - K * y) +
        fresnelWave ((2 * D * K * t - y) / s) (Ω * t - K * y) +
        Real.sin (Ω * t + K * y) -
        fresnelWave ((2 * D * K * t + y) / s) (Ω * t + K * y)) +
      A * fresnelWave (y / s) 0 :=
    funext fun _ ↦ quadraticWave_eq_fresnelWave ht
  rw [hfn]
  refine (((((hθm.sin.add hfw_m).add hθp.sin).sub hfw_p).const_mul (A / 2)).add
    (hfw_0.const_mul A)).congr_deriv ?_
  rw [phase_zMinus_eq hD hΩ ht x, phase_zPlus_eq hD hΩ ht x, phase_zZero_eq hD ht x]
  dsimp only [s, fresnelWaveDeriv]
  ring

/-- `deriv` form of the first-order spatial derivative of `quadraticWave` for
`0 < D`, `Ω = D * K ^ 2`, and `0 < t`. -/
theorem deriv_quadraticWave_space {D K Ω : ℝ} (hD : 0 < D) (hΩ : Ω = D * K ^ 2)
    (A x : ℝ) {t : ℝ} (ht : 0 < t) :
    let s := √(2 * π * D * t)
    let zMinus := (2 * D * K * t - x) / s
    let zPlus := (2 * D * K * t + x) / s
    deriv (fun y ↦ quadraticWave A D Ω K y t) x =
      -(A * K / 2) * (1 + Real.fresnelC zMinus + Real.fresnelS zMinus) * Real.cos (Ω * t - K * x) +
        A * K / 2 * (Real.fresnelC zMinus - Real.fresnelS zMinus) * Real.sin (Ω * t - K * x) +
        A * K / 2 * (1 - Real.fresnelC zPlus - Real.fresnelS zPlus) * Real.cos (Ω * t + K * x) +
        A * K / 2 * (Real.fresnelC zPlus - Real.fresnelS zPlus) * Real.sin (Ω * t + K * x) :=
  (hasDerivAt_quadraticWave_space hD hΩ A x ht).deriv

private def oscWavePart (A D Ω K x t : ℝ) : ℝ :=
  let s := √(2 * π * D * t)
  A / 2 * (Real.sin (Ω * t - K * x) + fresnelWave ((2 * D * K * t - x) / s) (Ω * t - K * x) +
    Real.sin (Ω * t + K * x) - fresnelWave ((2 * D * K * t + x) / s) (Ω * t + K * x))

private lemma iteratedDeriv_two_quadraticWave_time {D K Ω : ℝ} (hD : 0 < D)
    (hΩ : Ω = D * K ^ 2) (A x : ℝ) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv 2 (fun τ ↦ quadraticWave A D Ω K x τ) t =
      -Ω ^ 2 * oscWavePart A D Ω K x t +
        A * Ω * x / (2 * √(2 * π * D * t) * t) *
          (Real.cos (x ^ 2 / (4 * D * t)) + Real.sin (x ^ 2 / (4 * D * t))) := by
  set s : ℝ := √(2 * π * D * t)
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  let u₁ : ℝ → ℝ := fun τ ↦
    A * Ω / 2 * (Real.cos (Ω * τ - K * x) +
      fresnelWaveDeriv ((2 * D * K * τ - x) / √(2 * π * D * τ)) (Ω * τ - K * x) +
      Real.cos (Ω * τ + K * x) -
      fresnelWaveDeriv ((2 * D * K * τ + x) / √(2 * π * D * τ)) (Ω * τ + K * x))
  have hzm : HasDerivAt (fun τ ↦ (2 * D * K * τ - x) / √(2 * π * D * τ))
      (((2 * D * K * t + x) / s) / (2 * t)) t := by
    simpa only [sub_eq_add_neg, neg_neg] using hasDerivAt_affine_div_sqrt hD ht (2 * D * K) (-x)
  have hzp : HasDerivAt (fun τ ↦ (2 * D * K * τ + x) / √(2 * π * D * τ))
      (((2 * D * K * t - x) / s) / (2 * t)) t :=
    hasDerivAt_affine_div_sqrt hD ht (2 * D * K) x
  have hθm : HasDerivAt (fun τ ↦ Ω * τ - K * x) Ω t := by
    simpa using ((hasDerivAt_id t).const_mul Ω).sub_const (K * x)
  have hθp : HasDerivAt (fun τ ↦ Ω * τ + K * x) Ω t := by
    simpa using ((hasDerivAt_id t).const_mul Ω).add_const (K * x)
  have hd_u₁ : HasDerivAt u₁
      (-Ω ^ 2 * oscWavePart A D Ω K x t +
        A * Ω * x / (2 * s * t) *
          (Real.cos (x ^ 2 / (4 * D * t)) + Real.sin (x ^ 2 / (4 * D * t)))) t := by
    refine (((((hθm.cos.add (hasDerivAt_fresnelWaveDeriv hzm hθm)).add hθp.cos).sub
      (hasDerivAt_fresnelWaveDeriv hzp hθp)).const_mul (A * Ω / 2))).congr_deriv ?_
    rw [phase_zMinus_eq hD hΩ ht x, phase_zPlus_eq hD hΩ ht x]
    dsimp only [oscWavePart, s]
    field_simp [hs_ne, ht.ne']
    ring
  have hev : deriv (fun τ ↦ quadraticWave A D Ω K x τ) =ᶠ[𝓝 t] u₁ := by
    filter_upwards [Ioi_mem_nhds ht] with τ hτ
    rw [deriv_quadraticWave_time hD hΩ A x hτ]
    dsimp only [u₁, fresnelWaveDeriv]
    ring
  have hi2 : iteratedDeriv 2 (fun τ ↦ quadraticWave A D Ω K x τ) t =
      deriv (deriv (fun τ ↦ quadraticWave A D Ω K x τ)) t := by
    simp [iteratedDeriv_succ]
  rw [hi2]
  exact (hd_u₁.congr_of_eventuallyEq hev).deriv

private lemma iteratedDeriv_four_quadraticWave_space {D K Ω : ℝ} (hD : 0 < D)
    (hΩ : Ω = D * K ^ 2) (A x : ℝ) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv 4 (fun y ↦ quadraticWave A D Ω K y t) x =
      K ^ 4 * oscWavePart A D Ω K x t -
        A * K ^ 2 * x / (2 * D * √(2 * π * D * t) * t) *
          (Real.cos (x ^ 2 / (4 * D * t)) + Real.sin (x ^ 2 / (4 * D * t))) := by
  set s : ℝ := √(2 * π * D * t)
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  let v₁ : ℝ → ℝ := fun y ↦
    A * K / 2 * (-Real.cos (Ω * t - K * y) -
      fresnelWaveDeriv ((2 * D * K * t - y) / s) (Ω * t - K * y) +
      Real.cos (Ω * t + K * y) -
      fresnelWaveDeriv ((2 * D * K * t + y) / s) (Ω * t + K * y))
  let v₂ : ℝ → ℝ := fun y ↦ -K ^ 2 * oscWavePart A D Ω K y t
  let v₃ : ℝ → ℝ := fun y ↦
    -K ^ 2 * v₁ y +
      A * K ^ 2 / s * (Real.cos (y ^ 2 / (4 * D * t)) - Real.sin (y ^ 2 / (4 * D * t)))
  have hd_zm : ∀ y : ℝ, HasDerivAt (fun u ↦ (2 * D * K * t - u) / s) (-1 / s) y := fun y ↦
    (((hasDerivAt_const y (2 * D * K * t)).sub (hasDerivAt_id y)).div_const s).congr_deriv (by ring)
  have hd_zp : ∀ y : ℝ, HasDerivAt (fun u ↦ (2 * D * K * t + u) / s) (1 / s) y := fun y ↦
    (((hasDerivAt_const y (2 * D * K * t)).add (hasDerivAt_id y)).div_const s).congr_deriv (by ring)
  have hd_θm : ∀ y : ℝ, HasDerivAt (fun u ↦ Ω * t - K * u) (-K) y := fun y ↦
    ((hasDerivAt_const y (Ω * t)).sub ((hasDerivAt_id y).const_mul K)).congr_deriv (by ring)
  have hd_θp : ∀ y : ℝ, HasDerivAt (fun u ↦ Ω * t + K * u) K y := fun y ↦
    ((hasDerivAt_const y (Ω * t)).add ((hasDerivAt_id y).const_mul K)).congr_deriv (by ring)
  have hd₁ : deriv (fun y ↦ quadraticWave A D Ω K y t) = v₁ := funext fun y ↦ by
    rw [deriv_quadraticWave_space hD hΩ A y ht]
    dsimp only [v₁, s, fresnelWaveDeriv]
    ring
  have hd_v₁ : ∀ y : ℝ, HasDerivAt v₁ (v₂ y) y := fun y ↦ by
    refine ((((((hd_θm y).cos.neg.sub (hasDerivAt_fresnelWaveDeriv (hd_zm y) (hd_θm y))).add
      (hd_θp y).cos).sub (hasDerivAt_fresnelWaveDeriv (hd_zp y) (hd_θp y))).const_mul
      (A * K / 2))).congr_deriv ?_
    rw [phase_zMinus_eq hD hΩ ht y, phase_zPlus_eq hD hΩ ht y]
    dsimp only [v₂, oscWavePart, s]
    ring
  have hd₂ : deriv v₁ = v₂ := funext fun y ↦ (hd_v₁ y).deriv
  have hd_v₂ : ∀ y : ℝ, HasDerivAt v₂ (v₃ y) y := fun y ↦ by
    have hd_osc : HasDerivAt (fun u ↦ oscWavePart A D Ω K u t)
        (v₁ y - A / s * (Real.cos (y ^ 2 / (4 * D * t)) - Real.sin (y ^ 2 / (4 * D * t)))) y := by
      refine ((((((hd_θm y).sin.add (hasDerivAt_fresnelWave (hd_zm y) (hd_θm y))).add
        (hd_θp y).sin).sub (hasDerivAt_fresnelWave (hd_zp y) (hd_θp y))).const_mul
        (A / 2))).congr_deriv ?_
      rw [phase_zMinus_eq hD hΩ ht y, phase_zPlus_eq hD hΩ ht y]
      dsimp only [v₁, s]
      field_simp [hs_ne]
      ring
    refine (hd_osc.const_mul (-K ^ 2)).congr_deriv ?_
    dsimp only [v₃]; ring
  have hd₃ : deriv v₂ = v₃ := funext fun y ↦ (hd_v₂ y).deriv
  have hd_γ : HasDerivAt (fun y ↦ y ^ 2 / (4 * D * t)) (x / (2 * D * t)) x := by
    refine ((hasDerivAt_pow 2 x).div_const (4 * D * t)).congr_deriv ?_
    field_simp [hD.ne', ht.ne']; ring
  have hd_v₃ : HasDerivAt v₃
      (K ^ 4 * oscWavePart A D Ω K x t -
        A * K ^ 2 * x / (2 * D * s * t) *
          (Real.cos (x ^ 2 / (4 * D * t)) + Real.sin (x ^ 2 / (4 * D * t)))) x := by
    refine (((hd_v₁ x).const_mul (-K ^ 2)).add
      (((hd_γ.cos.sub hd_γ.sin).const_mul (A * K ^ 2 / s)))).congr_deriv ?_
    dsimp only [v₂]
    field_simp [hD.ne', hs_ne, ht.ne']
    ring
  have hi4 : iteratedDeriv 4 (fun y ↦ quadraticWave A D Ω K y t) x =
      deriv (deriv (deriv (deriv (fun y ↦ quadraticWave A D Ω K y t)))) x := by
    simp [iteratedDeriv_succ]
  rw [hi4, hd₁, hd₂, hd₃]
  exact hd_v₃.deriv

/-- **Classical dispersive fourth-order PDE**: for `0 < D`, `Ω = D * K ^ 2`, `A x : ℝ`, and `0 < t`,
`quadraticWave` satisfies $\partial_t^2 u(x, t) = -D^2 \partial_x^4 u(x, t)$. -/
theorem quadraticWave_pde {D K Ω : ℝ} (hD : 0 < D) (hΩ : Ω = D * K ^ 2)
    (A x : ℝ) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv 2 (fun τ ↦ quadraticWave A D Ω K x τ) t =
      -D ^ 2 * iteratedDeriv 4 (fun y ↦ quadraticWave A D Ω K y t) x := by
  have hs_ne : √(2 * π * D * t) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [iteratedDeriv_two_quadraticWave_time hD hΩ A x ht,
    iteratedDeriv_four_quadraticWave_space hD hΩ A x ht, hΩ]
  field_simp [hD.ne', hs_ne, ht.ne']
  ring

/-- **Classical uniform Euler--Bernoulli beam PDE**: for `0 < D`, `μ ≠ 0`, `D ^ 2 = EI / μ`,
`Ω = D * K ^ 2`, `A x : ℝ`, and `0 < t`, `quadraticWave` satisfies
$\mu \partial_t^2 u(x, t) = -EI \partial_x^4 u(x, t)$. -/
theorem quadraticWave_eulerBernoulli {D K Ω μ EI : ℝ} (hD : 0 < D) (hμ : μ ≠ 0)
    (hDEI : D ^ 2 = EI / μ) (hΩ : Ω = D * K ^ 2) (A x : ℝ) {t : ℝ} (ht : 0 < t) :
    μ * iteratedDeriv 2 (fun τ ↦ quadraticWave A D Ω K x τ) t =
      -EI * iteratedDeriv 4 (fun y ↦ quadraticWave A D Ω K y t) x := by
  rw [quadraticWave_pde hD hΩ A x ht, hDEI]
  field_simp [hμ]

/-! ### Initial Regularity Across $t = 0$ for $x > 0$ -/

private lemma tendsto_z_nhdsGT_zero {D : ℝ} (hD : 0 < D) (K : ℝ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t : ℝ ↦ (2 * D * K * t - x) / √(2 * π * D * t)) (𝓝[>] 0) atBot ∧
      Tendsto (fun t : ℝ ↦ (2 * D * K * t + x) / √(2 * π * D * t)) (𝓝[>] 0) atTop ∧
      Tendsto (fun t : ℝ ↦ x / √(2 * π * D * t)) (𝓝[>] 0) atTop := by
  have hs_cont : Continuous (fun t : ℝ ↦ √(2 * π * D * t)) := by fun_prop
  have hs_zero : Tendsto (fun t : ℝ ↦ √(2 * π * D * t)) (𝓝[>] 0) (𝓝 0) := by
    have h0 := tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ)) (hs_cont.tendsto 0)
    simpa only [mul_zero, Real.sqrt_zero] using h0
  have hs_gt : Tendsto (fun t : ℝ ↦ √(2 * π * D * t)) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs_zero,
      mem_of_superset self_mem_nhdsWithin fun t (ht : 0 < t) ↦ Real.sqrt_pos.mpr (by positivity)⟩
  have hinv : Tendsto (fun t : ℝ ↦ (√(2 * π * D * t))⁻¹) (𝓝[>] 0) atTop :=
    hs_gt.inv_tendsto_nhdsGT_zero
  have hm_num : Tendsto (fun t : ℝ ↦ x - 2 * D * K * t) (𝓝[>] 0) (𝓝 x) := by
    have h0 := tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ))
      ((by fun_prop : Continuous fun t : ℝ ↦ x - 2 * D * K * t).tendsto 0)
    simpa only [mul_zero, sub_zero] using h0
  have hp_num : Tendsto (fun t : ℝ ↦ 2 * D * K * t + x) (𝓝[>] 0) (𝓝 x) := by
    have h0 := tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ))
      ((by fun_prop : Continuous fun t : ℝ ↦ 2 * D * K * t + x).tendsto 0)
    simpa only [mul_zero, zero_add] using h0
  refine ⟨?_, ?_, ?_⟩
  · have hneg_top : Tendsto (fun t : ℝ ↦ (x - 2 * D * K * t) * (√(2 * π * D * t))⁻¹)
        (𝓝[>] 0) atTop := hm_num.pos_mul_atTop hx hinv
    exact (tendsto_neg_atTop_atBot.comp hneg_top).congr fun t ↦ by
      dsimp only [Function.comp_apply]; rw [div_eq_mul_inv]; ring
  · exact (hp_num.pos_mul_atTop hx hinv).congr fun t ↦ (div_eq_mul_inv _ _).symm
  · exact (hinv.const_mul_atTop hx).congr fun t ↦ by rw [div_eq_mul_inv]

private lemma continuousAt_zero_of_nonpos_zero {f : ℝ → ℝ} (h0 : ∀ t ≤ 0, f t = 0)
    (hgt : Tendsto f (𝓝[>] 0) (𝓝 0)) : ContinuousAt f 0 := by
  rw [continuousAt_iff_continuous_left'_right']
  refine ⟨?_, ?_⟩
  · rw [ContinuousWithinAt, h0 0 le_rfl]
    exact tendsto_const_nhds.congr'
      (mem_of_superset self_mem_nhdsWithin fun t (ht : t < 0) ↦ (h0 t ht.le).symm)
  · rwa [ContinuousWithinAt, h0 0 le_rfl]

private lemma tendsto_zero_mul_of_abs_le_one {l : Filter ℝ} {f g : ℝ → ℝ}
    (hf : Tendsto f l (𝓝 0)) (hg : ∀ t : ℝ, |g t| ≤ 1) :
    Tendsto (fun t : ℝ ↦ f t * g t) l (𝓝 0) := by
  have hfn : Tendsto (fun t : ℝ ↦ ‖f t‖) l (𝓝 0) := by
    simpa only [norm_zero] using hf.norm
  refine squeeze_zero_norm' ?_ hfn
  filter_upwards with t
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hg t)

private lemma tendsto_fresnel_pair_atBot {l : Filter ℝ} {z : ℝ → ℝ} (hz : Tendsto z l atBot) :
    Tendsto (fun t : ℝ ↦ 1 + Real.fresnelC (z t) + Real.fresnelS (z t)) l (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦ Real.fresnelC (z t) - Real.fresnelS (z t)) l (𝓝 0) := by
  have hc : Tendsto (fun t ↦ Real.fresnelC (z t)) l (𝓝 (-1 / 2)) :=
    (Real.tendsto_fresnelC_atBot.comp hz).congr fun _ ↦ rfl
  have hs : Tendsto (fun t ↦ Real.fresnelS (z t)) l (𝓝 (-1 / 2)) :=
    (Real.tendsto_fresnelS_atBot.comp hz).congr fun _ ↦ rfl
  refine ⟨?_, ?_⟩
  · have h := ((tendsto_const_nhds (x := (1 : ℝ))).add hc).add hs
    rwa [show (1 : ℝ) + -1 / 2 + -1 / 2 = 0 by norm_num] at h
  · have h := hc.sub hs
    rwa [sub_self] at h

private lemma tendsto_fresnel_pair_atTop {l : Filter ℝ} {z : ℝ → ℝ} (hz : Tendsto z l atTop) :
    Tendsto (fun t : ℝ ↦ 1 - Real.fresnelC (z t) - Real.fresnelS (z t)) l (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦ Real.fresnelC (z t) - Real.fresnelS (z t)) l (𝓝 0) := by
  have hc : Tendsto (fun t ↦ Real.fresnelC (z t)) l (𝓝 (1 / 2)) :=
    (Real.tendsto_fresnelC_atTop.comp hz).congr fun _ ↦ rfl
  have hs : Tendsto (fun t ↦ Real.fresnelS (z t)) l (𝓝 (1 / 2)) :=
    (Real.tendsto_fresnelS_atTop.comp hz).congr fun _ ↦ rfl
  refine ⟨?_, ?_⟩
  · have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hc).sub hs
    rwa [show (1 : ℝ) - 1 / 2 - 1 / 2 = 0 by norm_num] at h
  · have h := hc.sub hs
    rwa [sub_self] at h

/-- Continuity in time of `quadraticWave` at the switching instant `t = 0` for every
`0 < D` and `0 < x`, verifying $\lim_{t \to 0} u(x, t) = u(x, 0) = 0$. -/
theorem continuousAt_quadraticWave_zero {D : ℝ} (hD : 0 < D) (A Ω K : ℝ) {x : ℝ} (hx : 0 < x) :
    ContinuousAt (fun t ↦ quadraticWave A D Ω K x t) 0 := by
  refine continuousAt_zero_of_nonpos_zero (fun _ ht ↦ quadraticWave_of_nonpos ht) ?_
  obtain ⟨hzm, hzp, hz0⟩ := tendsto_z_nhdsGT_zero hD K hx
  obtain ⟨hm1, hm2⟩ := tendsto_fresnel_pair_atBot hzm
  obtain ⟨hp1, hp2⟩ := tendsto_fresnel_pair_atTop hzp
  obtain ⟨_, h02⟩ := tendsto_fresnel_pair_atTop hz0
  have ht1 := tendsto_zero_mul_of_abs_le_one (by simpa using hm1.const_mul (A / 2))
    (fun t ↦ Real.abs_sin_le_one (Ω * t - K * x))
  have ht2 := tendsto_zero_mul_of_abs_le_one (by simpa using hm2.const_mul (A / 2))
    (fun t ↦ Real.abs_cos_le_one (Ω * t - K * x))
  have ht3 := tendsto_zero_mul_of_abs_le_one (by simpa using hp1.const_mul (A / 2))
    (fun t ↦ Real.abs_sin_le_one (Ω * t + K * x))
  have ht4 := tendsto_zero_mul_of_abs_le_one (by simpa using hp2.const_mul (A / 2))
    (fun t ↦ Real.abs_cos_le_one (Ω * t + K * x))
  have ht5 : Tendsto (fun t : ℝ ↦ A * (Real.fresnelC (x / √(2 * π * D * t)) -
      Real.fresnelS (x / √(2 * π * D * t)))) (𝓝[>] 0) (𝓝 0) := by
    simpa using h02.const_mul A
  have hsum := (((ht1.add ht2).add ht3).sub ht4).add ht5
  rw [add_zero, add_zero, sub_zero, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact (quadraticWave_of_pos ht).symm

private def quadraticWaveTimeDerivCandidate (A D Ω K x t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else
    let s := √(2 * π * D * t)
    let zMinus := (2 * D * K * t - x) / s
    let zPlus := (2 * D * K * t + x) / s
    A * Ω / 2 * (1 + Real.fresnelC zMinus + Real.fresnelS zMinus) * Real.cos (Ω * t - K * x) -
      A * Ω / 2 * (Real.fresnelC zMinus - Real.fresnelS zMinus) * Real.sin (Ω * t - K * x) +
      A * Ω / 2 * (1 - Real.fresnelC zPlus - Real.fresnelS zPlus) * Real.cos (Ω * t + K * x) +
      A * Ω / 2 * (Real.fresnelC zPlus - Real.fresnelS zPlus) * Real.sin (Ω * t + K * x)

private lemma continuousAt_quadraticWaveTimeDerivCandidate_zero {D : ℝ} (hD : 0 < D)
    (A Ω K : ℝ) {x : ℝ} (hx : 0 < x) :
    ContinuousAt (fun t ↦ quadraticWaveTimeDerivCandidate A D Ω K x t) 0 := by
  refine continuousAt_zero_of_nonpos_zero
    (fun t ht ↦ by rw [quadraticWaveTimeDerivCandidate]; split_ifs; rfl) ?_
  obtain ⟨hzm, hzp, _⟩ := tendsto_z_nhdsGT_zero hD K hx
  obtain ⟨hm1, hm2⟩ := tendsto_fresnel_pair_atBot hzm
  obtain ⟨hp1, hp2⟩ := tendsto_fresnel_pair_atTop hzp
  have ht1 := tendsto_zero_mul_of_abs_le_one (by simpa using hm1.const_mul (A * Ω / 2))
    (fun t ↦ Real.abs_cos_le_one (Ω * t - K * x))
  have ht2 := tendsto_zero_mul_of_abs_le_one (by simpa using hm2.const_mul (A * Ω / 2))
    (fun t ↦ Real.abs_sin_le_one (Ω * t - K * x))
  have ht3 := tendsto_zero_mul_of_abs_le_one (by simpa using hp1.const_mul (A * Ω / 2))
    (fun t ↦ Real.abs_cos_le_one (Ω * t + K * x))
  have ht4 := tendsto_zero_mul_of_abs_le_one (by simpa using hp2.const_mul (A * Ω / 2))
    (fun t ↦ Real.abs_sin_le_one (Ω * t + K * x))
  have hsum := ((ht1.sub ht2).add ht3).add ht4
  rw [sub_zero, add_zero, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [quadraticWaveTimeDerivCandidate]
  split_ifs with h
  · linarith
  · rfl

private lemma hasDerivAt_quadraticWave_time_all {D K Ω : ℝ} (hD : 0 < D) (hΩ : Ω = D * K ^ 2)
    (A : ℝ) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    HasDerivAt (fun τ ↦ quadraticWave A D Ω K x τ)
      (quadraticWaveTimeDerivCandidate A D Ω K x t) t := by
  refine hasDerivAt_of_hasDerivAt_of_ne' (fun τ hτ ↦ ?_)
    (continuousAt_quadraticWave_zero hD A Ω K hx)
    (continuousAt_quadraticWaveTimeDerivCandidate_zero hD A Ω K hx) t
  rcases lt_or_gt_of_ne hτ with hτ_neg | hτ_pos
  · have hcand : quadraticWaveTimeDerivCandidate A D Ω K x τ = 0 := by
      rw [quadraticWaveTimeDerivCandidate]
      split_ifs with h
      · rfl
      · linarith
    rw [hcand]
    refine (hasDerivAt_const τ (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hτ_neg] with s (hs : s < 0)
    exact quadraticWave_of_nonpos hs.le
  · refine (hasDerivAt_quadraticWave_time hD hΩ A x hτ_pos).congr_deriv ?_
    rw [quadraticWaveTimeDerivCandidate]
    split_ifs with h
    · linarith
    · rfl

/-- **Initial velocity condition at $t = 0$**: for `0 < D`, `Ω = D * K ^ 2`, `A : ℝ`, and `0 < x`,
`HasDerivAt (fun t ↦ quadraticWave A D Ω K x t) 0 0`, establishing $\partial_t u(x, 0) = 0$ across
the two-sided switching instant $t = 0$. -/
theorem hasDerivAt_quadraticWave_time_zero {D K Ω : ℝ} (hD : 0 < D) (hΩ : Ω = D * K ^ 2)
    (A : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ quadraticWave A D Ω K x t) 0 0 := by
  simpa [quadraticWaveTimeDerivCandidate] using hasDerivAt_quadraticWave_time_all hD hΩ A hx 0

/-- **$C^1$ temporal regularity across $t = 0$**: for `0 < D`, `Ω = D * K ^ 2`, `A : ℝ`, and
`0 < x`, `deriv (fun t ↦ quadraticWave A D Ω K x t)` is continuous at `0`. -/
theorem continuousAt_deriv_quadraticWave_time_zero {D K Ω : ℝ} (hD : 0 < D)
    (hΩ : Ω = D * K ^ 2) (A : ℝ) {x : ℝ} (hx : 0 < x) :
    ContinuousAt (deriv (fun t ↦ quadraticWave A D Ω K x t)) 0 := by
  have hfn : deriv (fun t ↦ quadraticWave A D Ω K x t) =
      fun t ↦ quadraticWaveTimeDerivCandidate A D Ω K x t :=
    funext fun t ↦ (hasDerivAt_quadraticWave_time_all hD hΩ A hx t).deriv
  rw [hfn]
  exact continuousAt_quadraticWaveTimeDerivCandidate_zero hD A Ω K hx

/-! ### Fixed-$x$ Large-$t$ Sinusoidal Regime -/

/-- **Fixed-$x$ large-$t$ sinusoidal regime**: for `0 < D`, `0 < K`, and all `A Ω x : ℝ`,
`quadraticWave A D Ω K x t - A * Real.sin (Ω * t - K * x) → 0` as `t → +∞`. -/
theorem tendsto_quadraticWave_sub_sin_atTop {D K : ℝ} (hD : 0 < D) (hK : 0 < K) (A Ω x : ℝ) :
    Tendsto (fun t : ℝ ↦ quadraticWave A D Ω K x t - A * Real.sin (Ω * t - K * x)) atTop (𝓝 0) := by
  have hsqrt_top : Tendsto Real.sqrt atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨max 0 b ^ 2, fun t ht ↦
      (le_max_right 0 b).trans ((Real.sqrt_sq (le_max_left 0 b)).symm ▸ Real.sqrt_le_sqrt ht)⟩
  have hlead_top : Tendsto (fun t : ℝ ↦ 2 * D * K / √(2 * π * D) * √t) atTop atTop :=
    hsqrt_top.const_mul_atTop (by positivity)
  have hz0 : Tendsto (fun t : ℝ ↦ x / √(2 * π * D * t)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (hsqrt_top.comp (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * π * D)))
  have hlead_eq : ∀ {t : ℝ}, 0 < t →
      2 * D * K / √(2 * π * D) * √t = 2 * D * K * t / √(2 * π * D * t) := fun {t} ht ↦ by
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * π * D) t]
    have hsD : √(2 * π * D) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hst : √t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    field_simp [hsD, hst]
    rw [Real.sq_sqrt ht.le]
  have hzm_top : Tendsto (fun t : ℝ ↦ (2 * D * K * t - x) / √(2 * π * D * t)) atTop atTop :=
    (hlead_top.atTop_add hz0.neg).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by dsimp only; rw [hlead_eq ht]; ring)
  have hzp_top : Tendsto (fun t : ℝ ↦ (2 * D * K * t + x) / √(2 * π * D * t)) atTop atTop :=
    (hlead_top.atTop_add hz0).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by dsimp only; rw [hlead_eq ht]; ring)
  obtain ⟨hm1, hm2⟩ := tendsto_fresnel_pair_atTop hzm_top
  obtain ⟨hp1, hp2⟩ := tendsto_fresnel_pair_atTop hzp_top
  have hc_0 : Tendsto (fun t : ℝ ↦ Real.fresnelC (x / √(2 * π * D * t))) atTop (𝓝 0) := by
    rw [← Real.fresnelC_zero]
    exact ((Real.continuous_fresnelC.tendsto 0).comp hz0).congr fun _ ↦ rfl
  have hs_0 : Tendsto (fun t : ℝ ↦ Real.fresnelS (x / √(2 * π * D * t))) atTop (𝓝 0) := by
    rw [← Real.fresnelS_zero]
    exact ((Real.continuous_fresnelS.tendsto 0).comp hz0).congr fun _ ↦ rfl
  have ht1 := tendsto_zero_mul_of_abs_le_one (by simpa using hm1.neg.const_mul (A / 2))
    (fun t ↦ Real.abs_sin_le_one (Ω * t - K * x))
  have ht2 := tendsto_zero_mul_of_abs_le_one (by simpa using hm2.const_mul (A / 2))
    (fun t ↦ Real.abs_cos_le_one (Ω * t - K * x))
  have ht3 := tendsto_zero_mul_of_abs_le_one (by simpa using hp1.const_mul (A / 2))
    (fun t ↦ Real.abs_sin_le_one (Ω * t + K * x))
  have ht4 := tendsto_zero_mul_of_abs_le_one (by simpa using hp2.const_mul (A / 2))
    (fun t ↦ Real.abs_cos_le_one (Ω * t + K * x))
  have ht5 : Tendsto (fun t : ℝ ↦ A * (Real.fresnelC (x / √(2 * π * D * t)) -
      Real.fresnelS (x / √(2 * π * D * t)))) atTop (𝓝 0) := by
    simpa using (hc_0.sub hs_0).const_mul A
  have hsum := (((ht1.add ht2).add ht3).sub ht4).add ht5
  rw [add_zero, add_zero, sub_zero, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [quadraticWave_of_pos ht]
  dsimp only
  ring

end Papers.arxiv_2405_00271

end

end
