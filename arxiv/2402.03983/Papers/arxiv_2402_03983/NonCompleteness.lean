module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Randles, "A note on the completeness
   of Fourier-based metrics on measures", arXiv:2402.03983, https://arxiv.org/abs/2402.03983v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03983.CounterexampleFamily
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.IteratedFDeriv.Flat

/-!
# Non-Smoothness of the Limit Profile and Incompleteness of Fourier Metrics

Proof under standard Lean axioms that the limit profile $\phi_0$ fails to be twice differentiable
at the origin and that the Fourier-based metric space $(\mathcal{M}_m^M, d_m)$ of complex finite
Borel measures on $\mathbb{R}^d$ with prescribed moments up to order $m \ge 2$ is non-empty and
incomplete, formalized from Evan Randles, *A note on the completeness of Fourier-based metrics on
measures* (`arXiv:2402.03983v2`):

1. **Non-smoothness of $\phi_0$**: $\phi_0$ is everywhere Fréchet differentiable on
   $\mathbb{R}^d$ (`differentiable_phi_zero`), and restricting $\phi_0$ along the first
   coordinate axis isolates the oscillatory radial profile $f(x) = |x|^{m+2} \sin(1 / |x|^m)$
   ($x \neq 0$), $f(0) = 0$, whose derivative exists everywhere with $f'(0) = 0$ but whose
   difference quotient $(f'(h) - f'(0)) / h$ oscillates between $-m$ and $+m$ as $h \to 0$.
   Consequently $D\phi_0$ is not differentiable at $0$ (`not_differentiableAt_fderiv_phi_zero`,
   `not_differentiable_fderiv_phi_zero`), $\phi_0 \notin C^2(\mathbb{R}^d)$
   (`not_contDiff_two_phi_zero`), and $\phi_0 \notin C^m(\mathbb{R}^d)$
   (`not_contDiff_phi_zero`).
2. **Metric space structure on $\mathcal{M}_m^M$**: matching moments up to order $m$ imply
   vanishing iterated derivatives up to order $m$ of $\widehat{\mu} - \widehat{\nu}$ at $0$,
   yielding finiteness of $d_m$ on $\mathcal{M}_m^M$ (`bddAbove_fourierDist`), the triangle
   inequality (`fourierDist_triangle_of_mem`), definiteness (`eq_of_fourierDist_eq_zero`), the
   metric space instance (`momentMetricSpace`), and non-emptiness (`nonempty_momentMeasureSpace`).
3. **Incompleteness of $(\mathcal{M}_m^M, d_m)$**: the sequence $\mu_j$ with Fourier transforms
   $\phi_{1/j}$ is $d_m$-Cauchy (`cauchySeq_phiMeasure`) and converges pointwise on Fourier
   transforms to $\phi_0$, so any $d_m$-limit $\mu_0 \in \mathcal{M}_m^M$ would satisfy
   $\widehat{\mu_0} = \phi_0 \in C^m(\mathbb{R}^d)$, a contradiction (`not_tendsto_phiMeasure`,
   `not_completeSpace_momentMeasureSpace`, `metric_not_complete`). Non-vacuity and distinctness
   witnesses are also provided (`exists_distinct_mem_momentMeasureSpace`,
   `concrete_nondegenerate_momentMeasureSpace_witness`).

## Main declarations

* `differentiable_phi_zero`, `not_differentiableAt_fderiv_phi_zero`,
  `not_differentiable_fderiv_phi_zero`, `not_contDiff_two_phi_zero`, `not_contDiff_phi_zero`
* `bddAbove_fourierDist`, `fourierDist_triangle_of_mem`, `eq_of_fourierDist_eq_zero`,
  `momentMetricSpace`, `momentMetricSpace_dist`, `nonempty_momentMeasureSpace`
* `cauchySeq_phiMeasure`, `not_tendsto_phiMeasure`, `not_completeSpace_momentMeasureSpace`,
  `metric_not_complete`, `exists_distinct_mem_momentMeasureSpace`,
  `concrete_nondegenerate_momentMeasureSpace_witness`

## Source correspondence

* `main.tex`:
  * `\label{lem:NotSmooth}`: `differentiable_phi_zero`, `not_differentiableAt_fderiv_phi_zero`,
    `not_differentiable_fderiv_phi_zero`, `not_contDiff_two_phi_zero`, `not_contDiff_phi_zero`
  * `\label{thm:Metric_Not_Compete}`: `bddAbove_fourierDist`, `fourierDist_triangle_of_mem`,
    `eq_of_fourierDist_eq_zero`, `momentMetricSpace`, `nonempty_momentMeasureSpace`,
    `cauchySeq_phiMeasure`, `not_tendsto_phiMeasure`, `not_completeSpace_momentMeasureSpace`,
    `metric_not_complete`

## Formalization Notes

* No errata occur in `\label{lem:NotSmooth}` or `\label{thm:Metric_Not_Compete}`; see
  `Papers/arxiv_2402_03983/CounterexampleFamily.lean` for the misprint in `\label{lem:Lipshitz}`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Topology
open scoped ContDiff

namespace Papers.arxiv_2402_03983

/-! ### 1. Non-smoothness of the limit profile `phi d m M 0` -/

private def radialOsc (m : ℕ) (x : ℝ) : ℝ :=
  if x = 0 then 0 else |x| ^ (m + 2) * Real.sin (1 / |x| ^ m)

@[simp]
private lemma radialOsc_zero (m : ℕ) : radialOsc m 0 = 0 := by
  simp [radialOsc]

private lemma radialOsc_of_ne_zero (m : ℕ) {x : ℝ} (hx : x ≠ 0) :
    radialOsc m x = |x| ^ (m + 2) * Real.sin (1 / |x| ^ m) :=
  ite_eq_right hx

private lemma radialOsc_eq_of_pos (m : ℕ) {x : ℝ} (hx : 0 < x) :
    radialOsc m x = x ^ (m + 2) * Real.sin (1 / x ^ m) := by
  rw [radialOsc_of_ne_zero m hx.ne', abs_of_pos hx]

private lemma radialOsc_eq_re_phi_zero (d m : ℕ) [NeZero d] (hm : 2 ≤ m)
    (M : MultiIndex d → ℂ) (x : ℝ) :
    ((phi d m M 0 (x • EuclideanSpace.single (0 : Fin d) (1 : ℝ)) *
      (Real.exp ((x ^ 2) ^ m) : ℂ) -
      momentPoly d m M (x • EuclideanSpace.single (0 : Fin d) (1 : ℝ)))).re =
      radialOsc m x := by
  set e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hnorm : ‖x • e₀‖ = |x| := by
    rw [norm_smul, Real.norm_eq_abs, he₀, mul_one]
  rcases eq_or_ne x 0 with rfl | hx
  · have hm0 : m ≠ 0 := by omega
    simp [hm0]
  · have hxe₀ : x • e₀ ≠ 0 := fun h ↦ hx (abs_eq_zero.mp (by simpa [h] using hnorm.symm))
    rw [phi_of_ne_zero M 0 hxe₀, hnorm, radialOsc_of_ne_zero m hx]
    have hpow2m : |x| ^ (2 * m) = (x ^ 2) ^ m := by
      rw [pow_mul, sq_abs]
    rw [hpow2m]
    have hexp_mul : (Real.exp (-((x ^ 2) ^ m)) : ℂ) * (Real.exp ((x ^ 2) ^ m) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
    have h0 : (Real.exp (-0 / |x| ^ 2) : ℂ) = 1 := by simp
    rw [h0, mul_one]
    have halg : (momentPoly d m M (x • e₀) +
        ((|x| : ℝ) : ℂ) ^ (m + 2) * (Real.sin (1 / |x| ^ m) : ℂ)) *
        (Real.exp (-((x ^ 2) ^ m)) : ℂ) * (Real.exp ((x ^ 2) ^ m) : ℂ) -
        momentPoly d m M (x • e₀) =
        ((|x| ^ (m + 2) * Real.sin (1 / |x| ^ m) : ℝ) : ℂ) := by
      calc
        _ = (momentPoly d m M (x • e₀) +
              ((|x| : ℝ) : ℂ) ^ (m + 2) * (Real.sin (1 / |x| ^ m) : ℂ)) *
              ((Real.exp (-((x ^ 2) ^ m)) : ℂ) * (Real.exp ((x ^ 2) ^ m) : ℂ)) -
              momentPoly d m M (x • e₀) := by ring
        _ = ((|x| : ℝ) : ℂ) ^ (m + 2) * (Real.sin (1 / |x| ^ m) : ℂ) := by
              rw [hexp_mul, mul_one, add_sub_cancel_left]
        _ = ((|x| ^ (m + 2) * Real.sin (1 / |x| ^ m) : ℝ) : ℂ) := by
              push_cast
              rfl
    rw [halg, Complex.ofReal_re]

private lemma hasDerivAt_radialOsc_zero (m : ℕ) : HasDerivAt (radialOsc m) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_zero_iff_norm_tendsto_zero]
  have hbound : ∀ t : ℝ, ‖t⁻¹ • (radialOsc m (0 + t) - radialOsc m 0)‖ ≤ |t| ^ (m + 1) := by
    intro t
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · rw [zero_add, radialOsc_zero, sub_zero, radialOsc_of_ne_zero m ht, smul_eq_mul,
        Real.norm_eq_abs, abs_mul, abs_inv, abs_mul, abs_pow, abs_abs]
      calc
        |t|⁻¹ * (|t| ^ (m + 2) * |Real.sin (1 / |t| ^ m)|)
          ≤ |t|⁻¹ * (|t| ^ (m + 2) * 1) := by gcongr; exact Real.abs_sin_le_one _
        _ = |t| ^ (m + 1) := by
          rw [mul_one, pow_succ', ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr ht), one_mul]
  have ht0 : Tendsto (fun t : ℝ ↦ |t| ^ (m + 1)) (𝓝[≠] 0) (𝓝 0) := by
    have hcont : Continuous fun t : ℝ ↦ |t| ^ (m + 1) := continuous_abs.pow (m + 1)
    have h0 := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
    simpa using h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht0
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall hbound)

private lemma hasDerivAt_radialOsc_pos (m : ℕ) (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (radialOsc m)
      (x * ((m + 2 : ℝ) * x ^ m * Real.sin (1 / x ^ m) - (m : ℝ) * Real.cos (1 / x ^ m))) x := by
  have hev : radialOsc m =ᶠ[𝓝 x]
      ((fun y : ℝ ↦ y ^ (m + 2)) * (Real.sin ∘ fun y : ℝ ↦ (y ^ m)⁻¹)) :=
    eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ by
      simp only [Pi.mul_apply, Function.comp_apply, ← one_div]
      exact radialOsc_eq_of_pos m hy
  have h1 : HasDerivAt (fun y : ℝ ↦ y ^ (m + 2)) (((m + 2 : ℕ) : ℝ) * x ^ (m + 1)) x :=
    hasDerivAt_pow (m + 2) x
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ m) ((m : ℝ) * x ^ (m - 1)) x :=
    hasDerivAt_pow m x
  have hinv : HasDerivAt (fun y : ℝ ↦ (y ^ m)⁻¹) (-((m : ℝ) * x ^ (m - 1)) / (x ^ m) ^ 2) x :=
    hpow.inv (pow_ne_zero m hx.ne')
  have hsin : HasDerivAt (Real.sin ∘ fun y : ℝ ↦ (y ^ m)⁻¹)
      (Real.cos ((x ^ m)⁻¹) * (-((m : ℝ) * x ^ (m - 1)) / (x ^ m) ^ 2)) x :=
    (Real.hasDerivAt_sin (x ^ m)⁻¹).comp x hinv
  refine ((h1.mul hsin).congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [Function.comp_apply, ← one_div]
  have hxm : x ^ (m + 2) * x ^ (m - 1) / (x ^ m) ^ 2 = x := by
    have hexp : m + 2 + (m - 1) = 1 + 2 * m := by omega
    rw [← pow_add, hexp, pow_add, pow_one, mul_comm 2 m, pow_mul,
      mul_div_cancel_right₀ _ (sq_pos_of_pos (pow_pos hx m)).ne']
  have hcast : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by
    push_cast
    ring
  rw [hcast]
  calc
    ((m : ℝ) + 2) * x ^ (m + 1) * Real.sin (1 / x ^ m) +
        x ^ (m + 2) * (Real.cos (1 / x ^ m) * (-((m : ℝ) * x ^ (m - 1)) / (x ^ m) ^ 2))
      = x * ((m + 2 : ℝ) * x ^ m * Real.sin (1 / x ^ m)) -
          (m : ℝ) * (x ^ (m + 2) * x ^ (m - 1) / (x ^ m) ^ 2) * Real.cos (1 / x ^ m) := by
          rw [pow_succ']
          ring
    _ = x * ((m + 2 : ℝ) * x ^ m * Real.sin (1 / x ^ m) - (m : ℝ) * Real.cos (1 / x ^ m)) := by
          rw [hxm]
          ring

private lemma differentiable_oscPerturb_zero (d m : ℕ) (hm : 1 ≤ m) :
    Differentiable ℝ (oscPerturb d m 0) := by
  intro ξ
  rcases eq_or_ne ξ 0 with rfl | hξ
  · have hzero : HasFDerivAt (oscPerturb d m 0)
        (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) 0 := by
      rw [hasFDerivAt_iff_tendsto]
      have hbound : ∀ x : EuclideanSpace ℝ (Fin d),
          ‖x - 0‖⁻¹ *
            ‖oscPerturb d m 0 x - oscPerturb d m 0 0 -
              (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (x - 0)‖ ≤
            ‖x‖ ^ (m + 1) := by
        intro x
        rcases eq_or_ne x 0 with rfl | hx
        · simp
        · rw [sub_zero, oscPerturb_zero, zero_apply, sub_zero, sub_zero,
            oscPerturb_of_ne_zero 0 hx, neg_zero, zero_div, Real.exp_zero, mul_one,
            Real.norm_eq_abs, abs_mul, abs_pow, abs_norm]
          calc
            ‖x‖⁻¹ * (‖x‖ ^ (m + 2) * |Real.sin (1 / ‖x‖ ^ m)|)
              ≤ ‖x‖⁻¹ * (‖x‖ ^ (m + 2) * 1) := by gcongr; exact Real.abs_sin_le_one _
            _ = ‖x‖ ^ (m + 1) := by
              rw [mul_one, pow_succ', ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx),
                one_mul]
      have ht0 : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (m + 1)) (𝓝 0) (𝓝 0) := by
        have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (m + 1) :=
          continuous_norm.pow (m + 1)
        simpa using (hcont.continuousAt (x := (0 : EuclideanSpace ℝ (Fin d)))).tendsto
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht0
        (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall hbound)
    exact hzero.differentiableAt
  · have hev : oscPerturb d m 0 =ᶠ[𝓝 ξ] fun y : EuclideanSpace ℝ (Fin d) ↦ radialOsc m ‖y‖ := by
      refine eventually_of_mem (isOpen_ne.mem_nhds hξ) fun y hy ↦ ?_
      dsimp only
      rw [oscPerturb_of_ne_zero 0 hy, neg_zero, zero_div, Real.exp_zero, mul_one,
        radialOsc_eq_of_pos m (norm_pos_iff.mpr hy)]
    have hnormSq : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) ξ :=
      ((Function.hasTemperateGrowth_norm_sq (EuclideanSpace ℝ (Fin d))).1.differentiable
        (by decide)) ξ
    have hsqrt : DifferentiableAt ℝ Real.sqrt (‖ξ‖ ^ 2) :=
      (Real.hasDerivAt_sqrt (sq_pos_of_pos (norm_pos_iff.mpr hξ)).ne').differentiableAt
    have hnorm : DifferentiableAt ℝ (norm : EuclideanSpace ℝ (Fin d) → ℝ) ξ :=
      (hsqrt.comp ξ hnormSq).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ (Real.sqrt_sq (norm_nonneg y)).symm)
    have hrad : DifferentiableAt ℝ (radialOsc m) ‖ξ‖ :=
      (hasDerivAt_radialOsc_pos m hm (norm_pos_iff.mpr hξ)).differentiableAt
    exact (hrad.comp ξ hnorm).congr_of_eventuallyEq hev

/-- For `d : ℕ`, `m ≥ 1`, and `M : MultiIndex d → ℂ`, the limit profile `phi d m M 0` is
everywhere Fréchet differentiable on `ℝ^d`. -/
theorem differentiable_phi_zero (d m : ℕ) (hm : 1 ≤ m) (M : MultiIndex d → ℂ) :
    Differentiable ℝ (phi d m M 0) := by
  have heq : phi d m M 0 = fun ξ : EuclideanSpace ℝ (Fin d) ↦
      (momentPoly d m M ξ + (oscPerturb d m 0 ξ : ℂ)) * (Real.exp (-‖ξ‖ ^ (2 * m)) : ℂ) :=
    funext (phi_eq_mul_exp hm M 0)
  rw [heq]
  have h1 : Differentiable ℝ (momentPoly d m M) :=
    (contDiff_momentPoly M).differentiable (by decide)
  have h2 : Differentiable ℝ (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (oscPerturb d m 0 ξ : ℂ)) :=
    Complex.ofRealCLM.differentiable.comp (differentiable_oscPerturb_zero d m hm)
  have h3 : Differentiable ℝ
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (Real.exp (-‖ξ‖ ^ (2 * m)) : ℂ)) := by
    have hexp : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖ξ‖ ^ (2 * m))) =
        fun ξ ↦ Real.exp (-(‖ξ‖ ^ 2) ^ m) := funext fun ξ ↦ by rw [pow_mul]
    change Differentiable ℝ (Complex.ofRealCLM ∘ fun ξ ↦ Real.exp (-‖ξ‖ ^ (2 * m)))
    rw [hexp]
    have hcd : ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(‖ξ‖ ^ 2) ^ m)) :=
      Real.contDiff_exp.comp
        ((Function.hasTemperateGrowth_norm_sq (EuclideanSpace ℝ (Fin d))).1.pow m).neg
    exact Complex.ofRealCLM.differentiable.comp (hcd.differentiable (by decide))
  exact (h1.add h2).mul h3

private lemma not_differentiableAt_deriv_radialOsc (m : ℕ) (hm : 2 ≤ m) :
    ¬ DifferentiableAt ℝ (deriv (radialOsc m)) 0 := by
  intro hd
  have hslope : Tendsto (slope (deriv (radialOsc m)) 0) (𝓝[≠] 0)
      (𝓝 (deriv (deriv (radialOsc m)) 0)) :=
    hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt
  have hd0 : deriv (radialOsc m) 0 = 0 := (hasDerivAt_radialOsc_zero m).deriv
  have hslope_pos : ∀ {x : ℝ}, 0 < x →
      slope (deriv (radialOsc m)) 0 x =
        (m + 2 : ℝ) * x ^ m * Real.sin (1 / x ^ m) - (m : ℝ) * Real.cos (1 / x ^ m) := by
    intro x hx
    rw [slope_def_field, hd0, sub_zero, sub_zero,
      (hasDerivAt_radialOsc_pos m (by omega) hx).deriv, mul_div_cancel_left₀ _ hx.ne']
  have hm_pos : (0 : ℝ) < m := by positivity
  have hrpow_inv : ∀ {A : ℝ}, 0 < A → 1 / (A ^ (-(1 : ℝ) / m)) ^ m = A := by
    intro A hA
    have hp : (A ^ (-(1 : ℝ) / m)) ^ m = A⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hA.le, div_mul_cancel₀ _ hm_pos.ne',
        Real.rpow_neg_one]
    rw [hp, one_div, inv_inv]
  let xseq : ℕ → ℝ := fun n ↦ (2 * Real.pi * ((n : ℝ) + 1)) ^ (-(1 : ℝ) / m)
  let yseq : ℕ → ℝ := fun n ↦ (2 * Real.pi * ((n : ℝ) + 1) + Real.pi) ^ (-(1 : ℝ) / m)
  have hAn_pos : ∀ n : ℕ, 0 < 2 * Real.pi * ((n : ℝ) + 1) := fun n ↦ by positivity
  have hBn_pos : ∀ n : ℕ, 0 < 2 * Real.pi * ((n : ℝ) + 1) + Real.pi := fun n ↦ by positivity
  have hx_pos : ∀ n : ℕ, 0 < xseq n := fun n ↦ Real.rpow_pos_of_pos (hAn_pos n) _
  have hy_pos : ∀ n : ℕ, 0 < yseq n := fun n ↦ Real.rpow_pos_of_pos (hBn_pos n) _
  have hx_val : ∀ n : ℕ, slope (deriv (radialOsc m)) 0 (xseq n) = -(m : ℝ) := by
    intro n
    rw [hslope_pos (hx_pos n), hrpow_inv (hAn_pos n)]
    have hmul : 2 * Real.pi * ((n : ℝ) + 1) = ((2 * (n + 1) : ℕ) : ℝ) * Real.pi := by
      push_cast
      ring
    have heven : (-1 : ℝ) ^ (2 * (n + 1)) = 1 := Even.neg_one_pow ⟨n + 1, by ring⟩
    rw [hmul, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, heven]
    ring
  have hy_val : ∀ n : ℕ, slope (deriv (radialOsc m)) 0 (yseq n) = (m : ℝ) := by
    intro n
    rw [hslope_pos (hy_pos n), hrpow_inv (hBn_pos n)]
    have hmul : 2 * Real.pi * ((n : ℝ) + 1) + Real.pi = ((2 * n + 3 : ℕ) : ℝ) * Real.pi := by
      push_cast
      ring
    have hodd : (-1 : ℝ) ^ (2 * n + 3) = -1 := Odd.neg_one_pow ⟨n + 1, by ring⟩
    rw [hmul, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, hodd]
    ring
  have hrpow_tend : Tendsto (fun t : ℝ ↦ t ^ (-(1 : ℝ) / m)) atTop (𝓝 0) := by
    simpa [neg_div] using tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 1 / m)
  have hAn_tend : Tendsto (fun n : ℕ ↦ 2 * Real.pi * ((n : ℝ) + 1)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by positivity)
  have hBn_tend : Tendsto (fun n : ℕ ↦ 2 * Real.pi * ((n : ℝ) + 1) + Real.pi) atTop atTop :=
    hAn_tend.atTop_add tendsto_const_nhds
  have hx_tend : Tendsto xseq atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hrpow_tend.comp hAn_tend)
      (Eventually.of_forall fun n ↦ (hx_pos n).ne')
  have hy_tend : Tendsto yseq atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hrpow_tend.comp hBn_tend)
      (Eventually.of_forall fun n ↦ (hy_pos n).ne')
  have hL1 : deriv (deriv (radialOsc m)) 0 = -(m : ℝ) := by
    have h := hslope.comp hx_tend
    simp only [Function.comp_def, hx_val] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hL2 : deriv (deriv (radialOsc m)) 0 = (m : ℝ) := by
    have h := hslope.comp hy_tend
    simp only [Function.comp_def, hy_val] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hm0 : (m : ℝ) = 0 := by linarith
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  linarith

/-- For `d ≥ 1` and `m ≥ 2`, the Fréchet derivative `fderiv ℝ (phi d m M 0)` is not differentiable
at the origin, so `phi d m M 0` is not twice differentiable at `0`. -/
theorem not_differentiableAt_fderiv_phi_zero (d m : ℕ) [NeZero d] (hm : 2 ≤ m)
    (M : MultiIndex d → ℂ) :
    ¬ DifferentiableAt ℝ (fderiv ℝ (phi d m M 0)) 0 := by
  intro hd2
  set e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun x ↦ x • e₀
  have hγ : ∀ x : ℝ, HasDerivAt γ e₀ x := fun x ↦ by
    simpa [γ] using (hasDerivAt_id x).smul_const e₀
  have hphi : Differentiable ℝ (phi d m M 0) := differentiable_phi_zero d m (by omega) M
  have hslice_deriv : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ ↦ phi d m M 0 (γ t)) (fderiv ℝ (phi d m M 0) (γ x) e₀) x :=
    fun x ↦ (hphi (γ x)).hasFDerivAt.comp_hasDerivAt x (hγ x)
  have hderiv_eq : deriv (fun t : ℝ ↦ phi d m M 0 (γ t)) =
      fun x : ℝ ↦ fderiv ℝ (phi d m M 0) (γ x) e₀ :=
    funext fun x ↦ (hslice_deriv x).deriv
  have hderiv_diffAt : DifferentiableAt ℝ (deriv (fun t : ℝ ↦ phi d m M 0 (γ t))) 0 := by
    rw [hderiv_eq]
    have hd2' : DifferentiableAt ℝ (fderiv ℝ (phi d m M 0)) (γ 0) := by
      simpa [γ] using hd2
    exact (ContinuousLinearMap.apply ℝ ℂ e₀).differentiableAt.comp 0
      (hd2'.comp 0 (hγ 0).differentiableAt)
  let E : ℝ → ℂ := fun x ↦ (Real.exp ((x ^ 2) ^ m) : ℂ)
  let Q : ℝ → ℂ := fun x ↦ momentPoly d m M (γ x)
  have hE_cd : ContDiff ℝ ∞ E :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp ((contDiff_id.pow 2).pow m))
  have hQ_cd : ContDiff ℝ ∞ Q :=
    (contDiff_momentPoly M).comp (contDiff_id.smul contDiff_const)
  have hE_diff : Differentiable ℝ E := hE_cd.differentiable (by decide)
  have hQ_diff : Differentiable ℝ Q := hQ_cd.differentiable (by decide)
  have hDE_diff : Differentiable ℝ (deriv E) :=
    (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).differentiable.comp
      ((hE_cd.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero)
  have hDQ_diff : Differentiable ℝ (deriv Q) :=
    (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).differentiable.comp
      ((hQ_cd.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero)
  have hslice_diff : Differentiable ℝ (fun t : ℝ ↦ phi d m M 0 (γ t)) :=
    fun x ↦ (hslice_deriv x).differentiableAt
  have hprod_deriv : deriv (fun t : ℝ ↦ phi d m M 0 (γ t) * E t - Q t) =
      fun x : ℝ ↦ deriv (fun t : ℝ ↦ phi d m M 0 (γ t)) x * E x +
        phi d m M 0 (γ x) * deriv E x - deriv Q x := by
    ext x
    rw [(hslice_deriv x).deriv]
    exact (((hslice_deriv x).mul (hE_diff x).hasDerivAt).sub (hQ_diff x).hasDerivAt).deriv
  have hdprod_diffAt :
      DifferentiableAt ℝ (deriv (fun t : ℝ ↦ phi d m M 0 (γ t) * E t - Q t)) 0 := by
    rw [hprod_deriv]
    exact ((hderiv_diffAt.mul (hE_diff 0)).add ((hslice_diff 0).mul (hDE_diff 0))).sub (hDQ_diff 0)
  have hrad_deriv : deriv (radialOsc m) =
      fun x : ℝ ↦ Complex.reCLM (deriv (fun t : ℝ ↦ phi d m M 0 (γ t) * E t - Q t) x) := by
    ext x
    have hcomp : HasDerivAt
        (fun t : ℝ ↦ Complex.reCLM (phi d m M 0 (γ t) * E t - Q t))
        (Complex.reCLM (deriv (fun t : ℝ ↦ phi d m M 0 (γ t) * E t - Q t) x)) x :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
        ((hslice_diff.mul hE_diff).sub hQ_diff x).hasDerivAt
    have heq : (fun t : ℝ ↦ Complex.reCLM (phi d m M 0 (γ t) * E t - Q t)) = radialOsc m :=
      funext fun t ↦ radialOsc_eq_re_phi_zero d m hm M t
    rw [← heq]
    exact hcomp.deriv
  have hrad_diffAt : DifferentiableAt ℝ (deriv (radialOsc m)) 0 := by
    rw [hrad_deriv]
    exact Complex.reCLM.differentiableAt.comp 0 hdprod_diffAt
  exact not_differentiableAt_deriv_radialOsc m hm hrad_diffAt

/-- For `d ≥ 1` and `m ≥ 2`, `phi d m M 0` is not twice differentiable on `ℝ^d`. -/
theorem not_differentiable_fderiv_phi_zero (d m : ℕ) [NeZero d] (hm : 2 ≤ m)
    (M : MultiIndex d → ℂ) :
    ¬ Differentiable ℝ (fderiv ℝ (phi d m M 0)) :=
  fun h ↦ not_differentiableAt_fderiv_phi_zero d m hm M (h 0)

/-- For `d ≥ 1` and `m ≥ 2`, the limit profile `phi d m M 0` does not belong to `C^2(ℝ^d)`. -/
theorem not_contDiff_two_phi_zero (d m : ℕ) [NeZero d] (hm : 2 ≤ m) (M : MultiIndex d → ℂ) :
    ¬ ContDiff ℝ 2 (phi d m M 0) :=
  fun h ↦ not_differentiable_fderiv_phi_zero d m hm M
    ((contDiff_succ_iff_fderiv.mp h).2.2.differentiable one_ne_zero)

/-- For `d ≥ 1` and `m ≥ 2`, the limit profile `phi d m M 0` does not belong to
`C^m(ℝ^d)`. -/
theorem not_contDiff_phi_zero (d m : ℕ) [NeZero d] (hm : 2 ≤ m) (M : MultiIndex d → ℂ) :
    ¬ ContDiff ℝ m (phi d m M 0) :=
  fun h ↦ not_contDiff_two_phi_zero d m hm M (h.of_le (by exact_mod_cast hm))

/-! ### 2. Metric space structure on `MomentMeasureSpace d m M` -/

private lemma multiIndexOrder_count_eq_length {d : ℕ} (w : List (Fin d)) :
    multiIndexOrder (fun j ↦ w.count j) = w.length := by
  set β : MultiIndex d := fun j ↦ w.count j
  have hperm : w.Perm (multiIndexWords β) :=
    List.perm_iff_count.mpr fun j ↦ (count_multiIndexWords β j).symm
  rw [← length_multiIndexWords β, ← hperm.length_eq]

private lemma coordinateDeriv_eq_multiIndexWords {d : ℕ} {A : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    (w : List (Fin d)) {f : EuclideanSpace ℝ (Fin d) → A}
    (hf : ContDiff ℝ w.length f) :
    TauCeti.coordinateDeriv w f =
      TauCeti.coordinateDeriv (multiIndexWords fun j ↦ w.count j) f := by
  set β : MultiIndex d := fun j ↦ w.count j
  have hperm : w.Perm (multiIndexWords β) :=
    List.perm_iff_count.mpr fun j ↦ (count_multiIndexWords β j).symm
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun j ↦ EuclideanSpace.single j (1 : ℝ)
  rw [TauCeti.coordinateDeriv_eq_iteratedFDerivAlong w f,
    TauCeti.coordinateDeriv_eq_iteratedFDerivAlong (multiIndexWords β) f]
  exact (hperm.map e).iteratedFDerivAlong_eq hf (by simp)

private lemma fourierTransform_sub_zero {d m : ℕ} {M : MultiIndex d → ℂ}
    {μ ν : MeasureTheory.ComplexMeasure (EuclideanSpace ℝ (Fin d))}
    (hμ : μ ∈ momentMeasureSet d m M) (hν : ν ∈ momentMeasureSet d m M) :
    fourierTransform μ 0 - fourierTransform ν 0 = 0 := by
  rw [mem_momentMeasureSet_iff] at hμ hν
  rw [fourierTransform_zero, fourierTransform_zero, hμ.2 0 (by simp), hν.2 0 (by simp), sub_self]

private lemma iteratedFDeriv_fourierTransform_sub_zero {d m : ℕ} {M : MultiIndex d → ℂ}
    {μ ν : MeasureTheory.ComplexMeasure (EuclideanSpace ℝ (Fin d))}
    (hμ : μ ∈ momentMeasureSet d m M) (hν : ν ∈ momentMeasureSet d m M)
    {i : ℕ} (hi : i ≤ m) :
    iteratedFDeriv ℝ i (fun ξ ↦ fourierTransform μ ξ - fourierTransform ν ξ) 0 = 0 := by
  rw [mem_momentMeasureSet_iff] at hμ hν
  have hcμ : ContDiff ℝ m (fourierTransform μ) := contDiff_fourierTransform μ hμ.1
  have hcν : ContDiff ℝ m (fourierTransform ν) := contDiff_fourierTransform ν hν.1
  have hcf : ContDiff ℝ i (fun ξ ↦ fourierTransform μ ξ - fourierTransform ν ξ) :=
    (hcμ.sub hcν).of_le (by exact_mod_cast hi)
  rw [← norm_eq_zero]
  refine le_antisymm ?_ (norm_nonneg _)
  refine (TauCeti.norm_iteratedFDeriv_le_sum_coordinateDeriv hcf 0).trans_eq ?_
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  set w : List (Fin d) := List.ofFn r
  have hw_len : w.length = i := List.length_ofFn
  have hcw : ContDiff ℝ w.length (fun ξ ↦ fourierTransform μ ξ - fourierTransform ν ξ) :=
    hw_len ▸ hcf
  set β : MultiIndex d := fun j ↦ w.count j
  have hβ_ord : multiIndexOrder β ≤ m := by
    rw [multiIndexOrder_count_eq_length w, hw_len]
    exact hi
  have hcd_eq : TauCeti.coordinateDeriv w
      (fun ξ ↦ fourierTransform μ ξ - fourierTransform ν ξ) 0 =
      TauCeti.coordinateDeriv (multiIndexWords β)
        (fun ξ ↦ fourierTransform μ ξ - fourierTransform ν ξ) 0 :=
    congrFun (coordinateDeriv_eq_multiIndexWords w hcw) 0
  have hcμ_w : ContDiff ℝ (multiIndexWords β).length (fourierTransform μ) :=
    hcμ.of_le (by rw [length_multiIndexWords]; exact_mod_cast hβ_ord)
  have hcν_w : ContDiff ℝ (multiIndexWords β).length (-fourierTransform ν) :=
    hcν.neg.of_le (by rw [length_multiIndexWords]; exact_mod_cast hβ_ord)
  have hsub_fn : (fun ξ ↦ fourierTransform μ ξ - fourierTransform ν ξ) =
      fourierTransform μ + (-fourierTransform ν) := by
    ext ξ
    simp [sub_eq_add_neg]
  rw [hcd_eq, hsub_fn, TauCeti.coordinateDeriv_add (multiIndexWords β) hcμ_w hcν_w,
    TauCeti.coordinateDeriv_neg, Pi.add_apply, Pi.neg_apply,
    multiIndexDeriv_fourierTransform_zero μ hμ.1 β hβ_ord,
    multiIndexDeriv_fourierTransform_zero ν hν.1 β hβ_ord,
    hμ.2 β hβ_ord, hν.2 β hβ_ord, add_neg_cancel, norm_zero]

/-- For `m ≥ 2` and any two measures `μ, ν ∈ momentMeasureSet d m M`, the set of scaled Fourier
differences defining `fourierDist m μ ν` is bounded above. -/
theorem bddAbove_fourierDist {d m : ℕ} (hm : 2 ≤ m) {M : MultiIndex d → ℂ}
    {μ ν : MeasureTheory.ComplexMeasure (EuclideanSpace ℝ (Fin d))}
    (hμ : μ ∈ momentMeasureSet d m M) (hν : ν ∈ momentMeasureSet d m M) :
    BddAbove {r : ℝ | ∃ ξ : EuclideanSpace ℝ (Fin d),
      ξ ≠ 0 ∧ r = ‖fourierTransform μ ξ - fourierTransform ν ξ‖ / ‖ξ‖ ^ m} := by
  have hμ' := (mem_momentMeasureSet_iff.mp hμ).1
  have hν' := (mem_momentMeasureSet_iff.mp hν).1
  let f : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ ↦ fourierTransform μ ξ - fourierTransform ν ξ
  have hcf : ContDiff ℝ m f :=
    (contDiff_fourierTransform μ hμ').sub (contDiff_fourierTransform ν hν')
  set k : ℕ := m - 1
  have hk : k + 1 = m := Nat.sub_add_cancel (by omega)
  have hcf_k : ContDiff ℝ (k + 1 : ℕ) f := by
    simpa [hk] using hcf
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).exists_bound_of_continuousOn
      (hcf_k.continuous_iteratedFDeriv le_rfl).norm.continuousOn
  refine ⟨max C (μ.variation.real Set.univ + ν.variation.real Set.univ), ?_⟩
  rintro r ⟨ξ, hξ, rfl⟩
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  rcases le_or_gt ‖ξ‖ 1 with hξ1 | hξ1
  · have hmem : ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      mem_closedBall_zero_iff.mpr hξ1
    have htaylor := TauCeti.norm_sub_le_pow_of_iteratedFDeriv_eq_zero
      (fun z _ ↦ hcf_k.contDiffAt) (convex_closedBall 0 1)
      (Metric.mem_closedBall_self zero_le_one) hmem
      (fun z hz ↦ by simpa using hC z hz)
      (fun i _ hik ↦ iteratedFDeriv_fourierTransform_sub_zero hμ hν (by omega))
    have hf0 : f 0 = 0 := fourierTransform_sub_zero hμ hν
    rw [hf0, sub_zero, sub_zero, hk] at htaylor
    exact ((div_le_iff₀ (pow_pos hξ_pos m)).mpr htaylor).trans (le_max_left _ _)
  · have hpow_ge : 1 ≤ ‖ξ‖ ^ m := one_le_pow₀ hξ1.le
    have hfn : ‖f ξ‖ ≤ μ.variation.real Set.univ + ν.variation.real Set.univ :=
      (norm_sub_le _ _).trans (add_le_add (norm_fourierTransform_le μ ξ)
        (norm_fourierTransform_le ν ξ))
    exact ((div_le_self (norm_nonneg _) hpow_ge).trans hfn).trans (le_max_right _ _)

/-- The Fourier distance `fourierDist m` satisfies the triangle inequality on
`momentMeasureSet d m M` for `m ≥ 2`. -/
theorem fourierDist_triangle_of_mem {d m : ℕ} (hm : 2 ≤ m) {M : MultiIndex d → ℂ}
    {μ ν ρ : MeasureTheory.ComplexMeasure (EuclideanSpace ℝ (Fin d))}
    (hμ : μ ∈ momentMeasureSet d m M) (hν : ν ∈ momentMeasureSet d m M)
    (hρ : ρ ∈ momentMeasureSet d m M) :
    fourierDist m μ ρ ≤ fourierDist m μ ν + fourierDist m ν ρ :=
  fourierDist_triangle m μ ν ρ (bddAbove_fourierDist hm hμ hν) (bddAbove_fourierDist hm hν hρ)

/-- For `m ≥ 2`, two measures `μ, ν ∈ momentMeasureSet d m M` at zero `fourierDist m` are
equal. -/
theorem eq_of_fourierDist_eq_zero {d m : ℕ} (hm : 2 ≤ m) {M : MultiIndex d → ℂ}
    {μ ν : MeasureTheory.ComplexMeasure (EuclideanSpace ℝ (Fin d))}
    (hμ : μ ∈ momentMeasureSet d m M) (hν : ν ∈ momentMeasureSet d m M)
    (hdist : fourierDist m μ ν = 0) : μ = ν := by
  refine ext_of_fourierTransform (funext fun ξ ↦ ?_)
  rcases eq_or_ne ξ 0 with rfl | hξ
  · exact sub_eq_zero.mp (fourierTransform_sub_zero hμ hν)
  · have hbdd := bddAbove_fourierDist hm hμ hν
    have hmem : ‖fourierTransform μ ξ - fourierTransform ν ξ‖ / ‖ξ‖ ^ m ∈
        {r : ℝ | ∃ ζ : EuclideanSpace ℝ (Fin d),
          ζ ≠ 0 ∧ r = ‖fourierTransform μ ζ - fourierTransform ν ζ‖ / ‖ζ‖ ^ m} :=
      ⟨ξ, hξ, rfl⟩
    have hle : ‖fourierTransform μ ξ - fourierTransform ν ξ‖ / ‖ξ‖ ^ m ≤ 0 := by
      have hsup := le_csSup hbdd hmem
      rwa [← fourierDist_def, hdist] at hsup
    have hpow : 0 < ‖ξ‖ ^ m := pow_pos (norm_pos_iff.mpr hξ) m
    have hnorm0 : ‖fourierTransform μ ξ - fourierTransform ν ξ‖ ≤ 0 := by
      calc
        ‖fourierTransform μ ξ - fourierTransform ν ξ‖
          = (‖fourierTransform μ ξ - fourierTransform ν ξ‖ / ‖ξ‖ ^ m) * ‖ξ‖ ^ m :=
            (div_mul_cancel₀ _ hpow.ne').symm
        _ ≤ 0 * ‖ξ‖ ^ m := mul_le_mul_of_nonneg_right hle hpow.le
        _ = 0 := zero_mul _
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm0)

/-- The metric space structure on `MomentMeasureSpace d m M` induced by `fourierDist m` for
`m ≥ 2`. -/
@[expose, instance_reducible] def momentMetricSpace (d m : ℕ) (hm : 2 ≤ m)
    (M : MultiIndex d → ℂ) :
    MetricSpace (MomentMeasureSpace d m M) where
  dist μ ν := fourierDist m μ.1 ν.1
  dist_self μ := fourierDist_self m μ.1
  dist_comm μ ν := fourierDist_comm m μ.1 ν.1
  dist_triangle μ ν ρ := fourierDist_triangle_of_mem hm μ.2 ν.2 ρ.2
  eq_of_dist_eq_zero {μ ν} h := Subtype.ext (eq_of_fourierDist_eq_zero hm μ.2 ν.2 h)

@[simp]
lemma momentMetricSpace_dist (d m : ℕ) (hm : 2 ≤ m) (M : MultiIndex d → ℂ)
    (μ ν : MomentMeasureSpace d m M) :
    @dist _ (momentMetricSpace d m hm M).toDist μ ν = fourierDist m μ.1 ν.1 :=
  rfl

/-- For any `d : ℕ`, `m ≥ 1`, and moment specification `M : MultiIndex d → ℂ`,
`MomentMeasureSpace d m M` is non-empty. -/
theorem nonempty_momentMeasureSpace (d m : ℕ) (hm : 1 ≤ m) (M : MultiIndex d → ℂ) :
    Nonempty (MomentMeasureSpace d m M) :=
  ⟨⟨phiMeasure d m M 1, phiMeasure_mem_momentMeasureSet hm M zero_lt_one⟩⟩

/-! ### 3. Incompleteness of `(MomentMeasureSpace d m M, fourierDist m)` and witnesses -/

/-- The sequence `j ↦ phiMeasure d m M (1 / (j + 1))` is Cauchy in `MomentMeasureSpace d m M`
with respect to `fourierDist m`. -/
theorem cauchySeq_phiMeasure (d m : ℕ) (hm : 2 ≤ m) (M : MultiIndex d → ℂ) :
    @CauchySeq _ _ (momentMetricSpace d m hm M).toUniformSpace _
      (fun j : ℕ ↦
        (⟨phiMeasure d m M (1 / ((j : ℝ) + 1)),
          phiMeasure_mem_momentMeasureSet (by omega) M (by positivity)⟩ :
          MomentMeasureSpace d m M)) := by
  rw [@Metric.cauchySeq_iff _ _ (momentMetricSpace d m hm M).toPseudoMetricSpace]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun j hj k hk ↦ ?_⟩
  rw [momentMetricSpace_dist]
  have hj_pos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
  have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have hj_le : 1 / ((j : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
  have hk_le : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
  have hdist := fourierDist_phiMeasure_le (d := d) (m := m) (by omega) M hj_pos hk_pos
  have habs : |1 / ((j : ℝ) + 1) - 1 / ((k : ℝ) + 1)| < 1 / ((N : ℝ) + 1) :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  exact hdist.trans_lt (habs.trans hN)

/-- The Cauchy sequence `j ↦ phiMeasure d m M (1 / (j + 1))` does not converge to any element
of `MomentMeasureSpace d m M`. -/
theorem not_tendsto_phiMeasure (d m : ℕ) [NeZero d] (hm : 2 ≤ m) (M : MultiIndex d → ℂ)
    (μ₀ : MomentMeasureSpace d m M) :
    ¬ @Filter.Tendsto ℕ (MomentMeasureSpace d m M)
      (fun j : ℕ ↦
        ⟨phiMeasure d m M (1 / ((j : ℝ) + 1)),
          phiMeasure_mem_momentMeasureSet (by omega) M (by positivity)⟩)
      Filter.atTop
      (@nhds _ (momentMetricSpace d m hm M).toUniformSpace.toTopologicalSpace μ₀) := by
  intro htend
  let seq : ℕ → MomentMeasureSpace d m M := fun j ↦
    ⟨phiMeasure d m M (1 / ((j : ℝ) + 1)),
      phiMeasure_mem_momentMeasureSet (by omega) M (by positivity)⟩
  have hdist_tend : Tendsto (fun j : ℕ ↦ fourierDist m (seq j).1 μ₀.1) atTop (𝓝 0) := by
    have h := (@tendsto_iff_dist_tendsto_zero _ _
      (momentMetricSpace d m hm M).toPseudoMetricSpace seq atTop μ₀).mp htend
    simpa [momentMetricSpace_dist] using h
  have hft_eq : fourierTransform μ₀.1 = phi d m M 0 := by
    ext ξ
    rcases eq_or_ne ξ 0 with rfl | hξ
    · rw [fourierTransform_zero, (mem_momentMeasureSet_iff.mp μ₀.2).2 0 (by simp), phi_zero]
    · have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      have h1 : Tendsto (fun j : ℕ ↦ fourierTransform (seq j).1 ξ) atTop
          (𝓝 (fourierTransform μ₀.1 ξ)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hbound : ∀ j : ℕ,
            ‖fourierTransform (seq j).1 ξ - fourierTransform μ₀.1 ξ‖ ≤
              ‖ξ‖ ^ m * fourierDist m (seq j).1 μ₀.1 := by
          intro j
          have hbdd := bddAbove_fourierDist hm (seq j).2 μ₀.2
          have hle : ‖fourierTransform (seq j).1 ξ - fourierTransform μ₀.1 ξ‖ / ‖ξ‖ ^ m ≤
              fourierDist m (seq j).1 μ₀.1 := by
            rw [fourierDist_def]
            exact le_csSup hbdd ⟨ξ, hξ, rfl⟩
          rw [mul_comm]
          exact (div_le_iff₀ (pow_pos hξ_pos m)).mp hle
        have hmul_tend : Tendsto (fun j : ℕ ↦ ‖ξ‖ ^ m * fourierDist m (seq j).1 μ₀.1)
            atTop (𝓝 0) := by
          simpa using hdist_tend.const_mul (‖ξ‖ ^ m)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul_tend
          (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall hbound)
      have h2 : Tendsto (fun j : ℕ ↦ fourierTransform (seq j).1 ξ) atTop
          (𝓝 (phi d m M 0 ξ)) := by
        have hseq_eq : (fun j : ℕ ↦ fourierTransform (seq j).1 ξ) = fun j : ℕ ↦
            (momentPoly d m M ξ +
              (‖ξ‖ ^ (m + 2) * Real.sin (1 / ‖ξ‖ ^ m) *
                Real.exp (-(1 / ((j : ℝ) + 1)) / ‖ξ‖ ^ 2) : ℂ)) *
              (Real.exp (-‖ξ‖ ^ (2 * m)) : ℂ) := by
          ext j
          dsimp only [seq]
          rw [fourierTransform_phiMeasure (by omega) M (by positivity) ξ,
            phi_of_ne_zero M _ hξ]
        rw [hseq_eq, phi_of_ne_zero M 0 hξ]
        have hexp_tend : Tendsto
            (fun j : ℕ ↦ Real.exp (-(1 / ((j : ℝ) + 1)) / ‖ξ‖ ^ 2))
            atTop (𝓝 (Real.exp (-0 / ‖ξ‖ ^ 2))) := by
          refine Real.continuous_exp.continuousAt.tendsto.comp ?_
          exact (tendsto_one_div_add_atTop_nhds_zero_nat.neg).div_const (‖ξ‖ ^ 2)
        have hcont : Continuous fun t : ℝ ↦
            (momentPoly d m M ξ +
              (‖ξ‖ ^ (m + 2) * Real.sin (1 / ‖ξ‖ ^ m) * t : ℂ)) *
              (Real.exp (-‖ξ‖ ^ (2 * m)) : ℂ) := by
          fun_prop
        exact hcont.continuousAt.tendsto.comp hexp_tend
      exact tendsto_nhds_unique h1 h2
  have hcd : ContDiff ℝ m (phi d m M 0) := by
    rw [← hft_eq]
    exact contDiff_fourierTransform μ₀.1 (mem_momentMeasureSet_iff.mp μ₀.2).1
  exact not_contDiff_phi_zero d m hm M hcd

/-- For `d ≥ 1`, `m ≥ 2`, and any moment specification `M : MultiIndex d → ℂ`,
`(MomentMeasureSpace d m M, fourierDist m)` is not a complete metric space. -/
theorem not_completeSpace_momentMeasureSpace (d m : ℕ) [NeZero d] (hm : 2 ≤ m)
    (M : MultiIndex d → ℂ) :
    ¬ @CompleteSpace (MomentMeasureSpace d m M) (momentMetricSpace d m hm M).toUniformSpace := by
  intro hcomp
  obtain ⟨μ₀, hμ₀⟩ := @cauchySeq_tendsto_of_complete (MomentMeasureSpace d m M) ℕ
    (momentMetricSpace d m hm M).toUniformSpace _ hcomp _ (cauchySeq_phiMeasure d m hm M)
  exact not_tendsto_phiMeasure d m hm M μ₀ hμ₀

/-- **Incompleteness of Fourier-based metrics on complex Borel measures**: for every
`d ≥ 1`, `m ≥ 2`, and `M : MultiIndex d → ℂ`, `MomentMeasureSpace d m M` equipped with
`fourierDist m` is a non-empty incomplete metric space. -/
theorem metric_not_complete (d m : ℕ) [NeZero d] (hm : 2 ≤ m) (M : MultiIndex d → ℂ) :
    Nonempty (MomentMeasureSpace d m M) ∧
      ¬ @CompleteSpace (MomentMeasureSpace d m M) (momentMetricSpace d m hm M).toUniformSpace :=
  ⟨nonempty_momentMeasureSpace d m (by omega) M, not_completeSpace_momentMeasureSpace d m hm M⟩

/-- For every `d ≥ 1`, `m ≥ 2`, and `M : MultiIndex d → ℂ`, `MomentMeasureSpace d m M`
contains at least two distinct measures at strictly positive `fourierDist m` distance. -/
theorem exists_distinct_mem_momentMeasureSpace (d m : ℕ) [NeZero d] (hm : 2 ≤ m)
    (M : MultiIndex d → ℂ) :
    ∃ μ₁ μ₂ : MomentMeasureSpace d m M, μ₁ ≠ μ₂ ∧ 0 < fourierDist m μ₁.1 μ₂.1 := by
  let μ₁ : MomentMeasureSpace d m M :=
    ⟨phiMeasure d m M 1, phiMeasure_mem_momentMeasureSet (by omega) M zero_lt_one⟩
  let μ₂ : MomentMeasureSpace d m M :=
    ⟨phiMeasure d m M 2, phiMeasure_mem_momentMeasureSet (by omega) M zero_lt_two⟩
  have hpos : 0 < fourierDist m μ₁.1 μ₂.1 := by
    have h := not_fourierDist_phiMeasure_le_self_sub (d := d) (m := m) (by omega) M
      zero_lt_one zero_lt_two (by norm_num)
    rw [sub_self, abs_zero] at h
    exact lt_of_not_ge h
  have hne : μ₁ ≠ μ₂ := by
    intro heq
    have h1 : μ₁.1 = μ₂.1 := congrArg Subtype.val heq
    simp [h1] at hpos
  exact ⟨μ₁, μ₂, hne, hpos⟩

/-- Concrete non-vacuity and incompleteness witness on `ℝ^2` with `m = 3` and non-trivial
complex moments `M β = |β| + i`. -/
theorem concrete_nondegenerate_momentMeasureSpace_witness :
    let M : MultiIndex 2 → ℂ := fun β ↦ (multiIndexOrder β : ℂ) + Complex.I
    Nonempty (MomentMeasureSpace 2 3 M) ∧
      (∃ μ₁ μ₂ : MomentMeasureSpace 2 3 M, μ₁ ≠ μ₂ ∧ 0 < fourierDist 3 μ₁.1 μ₂.1) ∧
      ¬ @CompleteSpace (MomentMeasureSpace 2 3 M)
        (momentMetricSpace 2 3 (by decide) M).toUniformSpace :=
  ⟨nonempty_momentMeasureSpace 2 3 (by decide) _,
    exists_distinct_mem_momentMeasureSpace 2 3 (by decide) _,
    not_completeSpace_momentMeasureSpace 2 3 (by decide) _⟩

end Papers.arxiv_2402_03983
