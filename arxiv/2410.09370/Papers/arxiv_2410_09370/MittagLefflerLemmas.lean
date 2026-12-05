module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: La Van Thinh, Hoang The Tuan, "A
   Generalized Fractional Halanay Inequality and Its Applications", arXiv:2410.09370,
   https://arxiv.org/abs/2410.09370, DOI: https://doi.org/10.1137/24m1680945. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import PaperLib.Probability.Distributions.MittagLeffler
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Mittag-Leffler Sub-Semigroup, Fractional Primitives, and Halanay Rate Lemmas

Develops the special-function, fractional-calculus, and characteristic-root estimates underlying
the generalized fractional Halanay inequality and its stability applications in
`arXiv:2410.09370v1`, proved unconditionally in Lean with standard axioms:

1. **Positivity, decay, classical derivative, and Riemann–Liouville primitive**: for
   $\alpha \in (0, 1]$, global positivity $E_\alpha(t) > 0$ and $E_{\alpha, \alpha}(t) > 0$ on
   $\mathbb{R}$, decay $\lim_{t \to \infty} E_\alpha(-t) = 0$, derivative
   $\frac{\mathrm{d}}{\mathrm{d}t} E_\alpha(t) = \alpha^{-1} E_{\alpha, \alpha}(t)$, and for
   $\alpha \in (0, 1)$ the primitive identity
   $I_{0^+}^{1 - \alpha}(u \mapsto E_\alpha(\lambda u^\alpha) - 1)(t) =
   \int_0^t \lambda E_\alpha(\lambda s^\alpha)\,\mathrm{d}s$ on $[0, \infty)$.
2. **Sub-semigroup property**: for $\alpha \in (0, 1]$, $\lambda \ge 0$, and $t, s \ge 0$,
   $E_\alpha(-\lambda t^\alpha) E_\alpha(-\lambda s^\alpha) \le E_\alpha(-\lambda (t + s)^\alpha)$.
3. **Halanay characteristic functions and uniform positive decay rate**: strict monotonicity,
   continuity, unique positive root $\lambda(t) > 0$, and uniform positivity
   $\lambda^* = \inf_{t \ge 0} \lambda(t) > 0$ under bounded and proportional damping.
4. **Numerical Mittag-Leffler lower bounds**: $E_\alpha(-\xi) \ge 1 - \xi / \Gamma(\alpha + 1)$
   and Bohr–Mollerup convexity lower bounds on $\Gamma(\alpha + 1)$ for the numerical examples.

## Main declarations

- `Papers.arxiv_2410_09370.mittagLefflerOne_pos_all`,
  `Papers.arxiv_2410_09370.mittagLeffler_self_pos_all`,
  `Papers.arxiv_2410_09370.tendsto_mittagLefflerOne_neg`,
  `Papers.arxiv_2410_09370.hasDerivAt_mittagLefflerOne_eq`,
  `Papers.arxiv_2410_09370.riemannLiouvilleIntegral_mittagLefflerOne_sub_one`.
- `Papers.arxiv_2410_09370.mittagLefflerOne_neg_mul_le`,
  `Papers.arxiv_2410_09370.add_rpow_le_rpow_add`,
  `Papers.arxiv_2410_09370.mittagLefflerOne_subsemigroup`.
- `Papers.arxiv_2410_09370.halanayMultiCharFun`, `Papers.arxiv_2410_09370.halanayCharFun`,
  `Papers.arxiv_2410_09370.halanayMultiPointwiseRoot`,
  `Papers.arxiv_2410_09370.halanayPointwiseRoot`,
  `Papers.arxiv_2410_09370.halanayMultiUniformRate`,
  `Papers.arxiv_2410_09370.halanayUniformRate`,
  `Papers.arxiv_2410_09370.existsUnique_pos_halanayMultiCharFun_eq_zero`,
  `Papers.arxiv_2410_09370.exists_pos_lower_bound_halanayMulti_c1`,
  `Papers.arxiv_2410_09370.exists_pos_lower_bound_halanayMulti_c2`.
- `Papers.arxiv_2410_09370.one_sub_div_Gamma_le_mittagLefflerOne_neg`,
  `Papers.arxiv_2410_09370.mittagLefflerOne_ex1_gt`,
  `Papers.arxiv_2410_09370.mittagLefflerOne_ex2_gt`,
  `Papers.arxiv_2410_09370.mittagLefflerOne_ex3_gt`.

## Source correspondence

- `Phuong-trinh-phan-thu-bao-toan-thu-tu-nghiem.tex`:
  - Lemma 2.1(i)–(ii) (lines 174–189): `mittagLefflerOne_pos_all`, `mittagLeffler_self_pos_all`,
    `tendsto_mittagLefflerOne_neg`, `hasDerivAt_mittagLefflerOne_eq`, `deriv_mittagLefflerOne_eq`,
    `riemannLiouvilleIntegral_mittagLefflerOne_sub_one`,
    `hasDerivWithinAt_integral_mittagLefflerOne`,
    `hasDerivWithinAt_riemannLiouvilleIntegral_mittagLefflerOne_sub_one`.
  - Lemma 2.2 (`\label{duoicongtinh}`, lines 190–193): `mittagLefflerOne_neg_mul_le`,
    `add_rpow_le_rpow_add`, `mittagLefflerOne_subsemigroup`,
    `mittagLefflerOne_subsemigroup_nonneg`.
  - Theorem 2.4 Steps 1–2 (`\label{Theorem-Hala}`, lines 217–255) and Corollary 2.7
    (`\label{Coro-Hala}`, lines 356–362): `halanayMultiCharFun`, `halanayCharFun`,
    `existsUnique_pos_halanayMultiCharFun_eq_zero`, `existsUnique_pos_halanayCharFun_eq_zero`,
    `halanayMultiPointwiseRoot`, `halanayPointwiseRoot`, `halanayMultiUniformRate`,
    `halanayUniformRate`, `exists_pos_lower_bound_halanayMulti_c1`,
    `exists_pos_lower_bound_halanayMulti_c2`, `halanayMultiUniformRate_pos_c1`,
    `halanayMultiUniformRate_pos_c2`.
  - Section 4 numerical bounds (Examples 4.1, 4.3, 4.5, lines 591, 663, 730):
    `one_sub_div_Gamma_le_mittagLefflerOne_neg`, `add_mul_le_Gamma_add_one`,
    `mittagLefflerOne_ex1_gt`, `mittagLefflerOne_ex2_gt`, `mittagLefflerOne_ex3_gt`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Real Topology

namespace Papers.arxiv_2410_09370

/-! ### Part 1: Global Positivity, Decay, Classical Derivative, and Fractional Primitive -/

/-- Strict positivity $E_\alpha(t) > 0$ for all $\alpha \in (0, 1]$ and $t \in \mathbb{R}$. -/
theorem mittagLefflerOne_pos_all {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (t : ℝ) :
    0 < Real.mittagLefflerOne α t := by
  rcases le_or_gt 0 t with ht | ht
  · exact Real.mittagLefflerOne_pos hα0 ht
  · rw [Real.mittagLefflerOne_def, show t = -(-t) by ring]
    exact Real.mittagLeffler_neg_pos hα0 hα1 hα1 (by linarith)

/-- Nonvanishing $E_\alpha(t) \ne 0$ for all $\alpha \in (0, 1]$ and $t \in \mathbb{R}$. -/
theorem mittagLefflerOne_ne_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (t : ℝ) :
    Real.mittagLefflerOne α t ≠ 0 := (mittagLefflerOne_pos_all hα0 hα1 t).ne'

/-- Strict positivity $E_{\alpha, \alpha}(t) > 0$ for $\alpha \in (0, 1]$ and $t \in \mathbb{R}$. -/
theorem mittagLeffler_self_pos_all {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (t : ℝ) :
    0 < Real.mittagLeffler α α t := by
  rcases le_or_gt 0 t with ht | ht
  · exact Real.mittagLeffler_pos hα0 hα0 ht
  · rw [show t = -(-t) by ring]; exact Real.mittagLeffler_neg_pos hα0 hα1 le_rfl (by linarith)

/-- Asymptotic decay $\lim_{t \to +\infty} E_\alpha(-t) = 0$ for $\alpha \in (0, 1]$. -/
theorem tendsto_mittagLefflerOne_neg {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Tendsto (fun t : ℝ ↦ Real.mittagLefflerOne α (-t)) atTop (𝓝 0) :=
  ProbabilityTheory.tendsto_mittagLefflerOne_neg_atTop ⟨hα0, hα1⟩

/-- Asymptotic decay $\lim_{t \to +\infty} E_\alpha(-\lambda t^\alpha) = 0$ for
$\alpha \in (0, 1]$ and $\lambda > 0$. -/
theorem tendsto_mittagLefflerOne_neg_mul_rpow {α lam : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hlam : 0 < lam) : Tendsto (fun t : ℝ ↦ Real.mittagLefflerOne α (-lam * t ^ α)) atTop (𝓝 0) :=
  ((tendsto_mittagLefflerOne_neg hα0 hα1).comp
    ((tendsto_rpow_atTop hα0).const_mul_atTop' hlam)).congr
    fun _ ↦ by dsimp only [Function.comp_apply]; rw [neg_mul]

/-- Classical derivative $\frac{\mathrm{d}}{\mathrm{d}t} E_\alpha(t) = \frac{1}{\alpha}
E_{\alpha, \alpha}(t)$ for $\alpha > 0$ and $t \in \mathbb{R}$. -/
theorem hasDerivAt_mittagLefflerOne_eq {α : ℝ} (hα0 : 0 < α) (t : ℝ) :
    HasDerivAt (Real.mittagLefflerOne α) ((1 / α) * Real.mittagLeffler α α t) t := by
  rw [show Real.mittagLefflerOne α = Real.mittagLeffler α 1 from
    funext (Real.mittagLefflerOne_def α)]
  refine (Real.hasDerivAt_mittagLeffler hα0 1 t).congr_deriv ?_
  by_cases ht : t = 0
  · subst ht; rw [Real.prabhakar_zero, Real.mittagLeffler_zero, Real.Gamma_add_one hα0.ne']
    field_simp [hα0.ne', (Real.Gamma_pos_of_pos hα0).ne']
  · have h1 := Real.sub_one_mul_prabhakar_add hα0 1 1 t
    rw [sub_self, zero_mul, zero_add, mul_one, one_add_one_eq_two, Real.prabhakar_one_gamma] at h1
    have h2 := Real.mul_mittagLeffler_add_left hα0 0 t
    rw [add_zero, Real.Gamma_zero, inv_zero, sub_zero] at h2
    have h4 : α * Real.prabhakar α (α + 1) 2 t = Real.mittagLeffler α α t :=
      mul_right_cancel₀ ht (by linear_combination h1 - h2)
    rw [← h4]; field_simp [hα0.ne']

/-- Pointwise `deriv` formula $\mathrm{deriv}(E_\alpha)(t) = \frac{1}{\alpha} E_{\alpha, \alpha}(t)$
for $\alpha > 0$ and $t \in \mathbb{R}$. -/
theorem deriv_mittagLefflerOne_eq {α : ℝ} (hα0 : 0 < α) (t : ℝ) :
    deriv (Real.mittagLefflerOne α) t = (1 / α) * Real.mittagLeffler α α t :=
  (hasDerivAt_mittagLefflerOne_eq hα0 t).deriv

private lemma hasSum_mittagLefflerOne_sub_one {α lam u : ℝ} (hα0 : 0 < α) (hu : 0 ≤ u) :
    HasSum (fun k : ℕ ↦
        lam ^ (k + 1) * u ^ (α * ((k + 1 : ℕ) : ℝ)) / Real.Gamma (α * ((k + 1 : ℕ) : ℝ) + 1))
      (Real.mittagLefflerOne α (lam * u ^ α) - 1) := by
  have h0 := (hasSum_nat_add_iff' 1).mpr (Real.hasSum_mittagLeffler hα0 1 (lam * u ^ α))
  simp only [Finset.sum_range_one, pow_zero, Nat.cast_zero, mul_zero, zero_add, Real.Gamma_one,
    div_one, ← Real.mittagLefflerOne_def] at h0
  exact h0.congr_fun fun k ↦ by rw [mul_pow, ← Real.rpow_natCast (u ^ α), ← Real.rpow_mul hu]

/-- Definite primitive $\int_0^t \lambda E_\alpha(\lambda s^\alpha)\,\mathrm{d}s =
\lambda t E_{\alpha, 2}(\lambda t^\alpha)$ for $\alpha > 0$ and $t \ge 0$. -/
theorem integral_mittagLefflerOne_mul_rpow {α : ℝ} (hα0 : 0 < α) (lam : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, lam * Real.mittagLefflerOne α (lam * s ^ α)) =
      lam * t * Real.mittagLeffler α 2 (lam * t ^ α) := by
  rcases ht.eq_or_lt with rfl | htpos
  · simp
  · let F : ℝ → ℝ := fun s ↦ lam * (s * Real.mittagLeffler α 2 (lam * s ^ α))
    have hcontF : ContinuousOn F (Icc 0 t) :=
      continuousOn_const.mul (continuousOn_id.mul
        ((Real.contDiff_mittagLeffler hα0 2).continuous.comp_continuousOn (continuousOn_const.mul
          (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα0.le))))
    have hderiv : ∀ s ∈ Ioo 0 t,
        HasDerivAt F (lam * Real.mittagLefflerOne α (lam * s ^ α)) s := fun s hs ↦ by
      have hd := (Real.hasDerivAt_rpow_mul_prabhakar hα0 2 1 lam hs.1).const_mul lam
      rw [show (fun x : ℝ ↦ lam * (x ^ ((2 : ℝ) - 1) * Real.prabhakar α 2 1 (lam * x ^ α))) = F from
        funext fun x ↦ by
          dsimp only [F]; rw [show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one,
            Real.prabhakar_one_gamma]] at hd
      exact hd.congr_deriv (by
        rw [sub_self, Real.rpow_zero, one_mul, show (2 : ℝ) - 1 = 1 by ring,
          Real.prabhakar_one_gamma, Real.mittagLefflerOne_def])
    have hint : IntervalIntegrable (fun s : ℝ ↦ lam * Real.mittagLefflerOne α (lam * s ^ α))
        volume 0 t := by
      refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le ht]
      exact continuousOn_const.mul
        ((Real.contDiff_mittagLefflerOne hα0).continuous.comp_continuousOn (continuousOn_const.mul
          (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα0.le)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcontF hderiv hint]
    simp [F, mul_assoc]

/-- Fractional Riemann–Liouville primitive identity for $E_\alpha(\lambda u^\alpha) - 1$: for
$0 < \alpha < 1$, $\lambda \in \mathbb{R}$, and $t \ge 0$,
$I_{0^+}^{1 - \alpha}(u \mapsto E_\alpha(\lambda u^\alpha) - 1)(t) =
\int_0^t \lambda E_\alpha(\lambda s^\alpha)\,\mathrm{d}s$. -/
theorem riemannLiouvilleIntegral_mittagLefflerOne_sub_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (lam : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    riemannLiouvilleIntegral (1 - α) 0 (fun u : ℝ ↦ Real.mittagLefflerOne α (lam * u ^ α) - 1) t =
      ∫ s in (0 : ℝ)..t, lam * Real.mittagLefflerOne α (lam * s ^ α) := by
  rcases ht.eq_or_lt with rfl | htpos
  · simp
  · rw [integral_mittagLefflerOne_mul_rpow hα0 lam ht]
    have h1α : 0 < 1 - α := sub_pos.mpr hα1
    let term : ℝ → ℕ → ℝ → ℝ := fun c k u ↦
      (c ^ (k + 1) / Real.Gamma (α * ((k + 1 : ℕ) : ℝ) + 1)) *
        (((t - u) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) * (u - 0) ^ (α * ((k + 1 : ℕ) : ℝ)))
    have hint_term : ∀ (c : ℝ) (k : ℕ), IntegrableOn (term c k) (Ioo 0 t) := fun c k ↦ by
      have hβ : 0 < α * ((k + 1 : ℕ) : ℝ) := by positivity
      exact (ContinuousOn.riemannLiouvilleIntegrable (E := ℝ) h1α
        (ContinuousOn.rpow_const (continuousOn_id.sub continuousOn_const)
          fun _ _ ↦ Or.inr hβ.le)).const_mul _
    have hval_term : ∀ (c : ℝ) (k : ℕ), (∫ u in Ioo (0 : ℝ) t, term c k u) =
        (c * t) * ((c * t ^ α) ^ k / Real.Gamma (α * (k : ℝ) + 2)) := fun c k ↦ by
      have hβ : -1 < α * ((k + 1 : ℕ) : ℝ) := by
        have : 0 < α * ((k + 1 : ℕ) : ℝ) := by positivity
        linarith
      have hG1 : 0 < Real.Gamma (α * ((k + 1 : ℕ) : ℝ) + 1) :=
        Real.Gamma_pos_of_pos (by positivity)
      have heq : (∫ u in Ioo (0 : ℝ) t, term c k u) =
          (c ^ (k + 1) / Real.Gamma (α * ((k + 1 : ℕ) : ℝ) + 1)) *
            riemannLiouvilleIntegral (1 - α) 0
              (fun u : ℝ ↦ (u - 0) ^ (α * ((k + 1 : ℕ) : ℝ))) t := by
        rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by dsimp only [term, smul_eq_mul]
      rw [heq, riemannLiouvilleIntegral_sub_rpow h1α hβ htpos, sub_zero,
        show 1 - α + α * ((k + 1 : ℕ) : ℝ) + 1 = α * (k : ℝ) + 2 by push_cast; ring,
        show 1 - α + α * ((k + 1 : ℕ) : ℝ) = α * (k : ℝ) + 1 by push_cast; ring,
        show t ^ (α * (k : ℝ) + 1) = (t ^ α) ^ k * t by
          rw [Real.rpow_add htpos, Real.rpow_one, Real.rpow_mul htpos.le, Real.rpow_natCast],
        pow_succ', mul_pow]
      field_simp [hG1.ne', (Real.Gamma_pos_of_pos (by positivity : 0 < α * (k : ℝ) + 2)).ne']
    have hsum_norm : Summable fun k : ℕ ↦ ∫ u in Ioo (0 : ℝ) t, ‖term lam k u‖ := by
      refine ((Real.hasSum_mittagLeffler hα0 2 (|lam| * t ^ α)).summable.mul_left
        (|lam| * t)).congr fun k ↦ ?_
      rw [← hval_term |lam| k]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      dsimp only [term]
      rw [sub_zero, Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_div, abs_pow,
        abs_of_pos (Real.Gamma_pos_of_pos (by positivity)), abs_of_pos (Real.Gamma_pos_of_pos h1α),
        abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hu.2) _),
        abs_of_pos (Real.rpow_pos_of_pos hu.1 _)]
    have htsum := hasSum_integral_of_summable_integral_norm (hint_term lam) hsum_norm
    have hsum_rhs : HasSum (fun k : ℕ ↦ ∫ u in Ioo (0 : ℝ) t, term lam k u)
        ((lam * t) * Real.mittagLeffler α 2 (lam * t ^ α)) := by
      rw [funext (hval_term lam)]
      exact (Real.hasSum_mittagLeffler hα0 2 (lam * t ^ α)).mul_left (lam * t)
    have hint_eq : riemannLiouvilleIntegral (1 - α) 0
          (fun u : ℝ ↦ Real.mittagLefflerOne α (lam * u ^ α) - 1) t =
        ∫ u in Ioo (0 : ℝ) t, ∑' k : ℕ, term lam k u := by
      rw [riemannLiouvilleIntegral_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      rw [smul_eq_mul, ← (hasSum_mittagLefflerOne_sub_one hα0 hu.1.le).tsum_eq, ← tsum_mul_left]
      congr 1; ext k; dsimp only [term]; rw [sub_zero]; ring
    rw [hint_eq, htsum.unique hsum_rhs]

/-- Right-sided derivative on $[0, \infty)$ of $\int_0^x \lambda E_\alpha(\lambda s^\alpha)\,
\mathrm{d}s$ at any $t \ge 0$. -/
theorem hasDerivWithinAt_integral_mittagLefflerOne {α : ℝ} (hα0 : 0 < α) (lam : ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    HasDerivWithinAt (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, lam * Real.mittagLefflerOne α (lam * s ^ α))
      (lam * Real.mittagLefflerOne α (lam * t ^ α)) (Ici 0) t := by
  let g : ℝ → ℝ := fun s ↦ lam * Real.mittagLefflerOne α (lam * (max s 0) ^ α)
  have hg_cont : Continuous g :=
    continuous_const.mul ((Real.contDiff_mittagLefflerOne hα0).continuous.comp
      (continuous_const.mul
        ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hα0.le)))
  have hd : HasDerivAt (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, g s) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
  rw [show g t = lam * Real.mittagLefflerOne α (lam * t ^ α) by simp [g, max_eq_left ht]] at hd
  refine hd.hasDerivWithinAt.congr (fun x hx ↦ intervalIntegral.integral_congr fun s hs ↦ ?_)
    (intervalIntegral.integral_congr fun s hs ↦ ?_)
  · rw [uIcc_of_le (mem_Ici.mp hx)] at hs; simp [g, max_eq_left hs.1]
  · rw [uIcc_of_le ht] at hs; simp [g, max_eq_left hs.1]

/-- Right-sided derivative on $[0, \infty)$ of
$I_{0^+}^{1 - \alpha}(u \mapsto E_\alpha(\lambda u^\alpha) - 1)$ for $0 < \alpha < 1$ and
$t \ge 0$. -/
theorem hasDerivWithinAt_riemannLiouvilleIntegral_mittagLefflerOne_sub_one {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (lam : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (riemannLiouvilleIntegral (1 - α) 0 fun u : ℝ ↦ Real.mittagLefflerOne α (lam * u ^ α) - 1)
      (lam * Real.mittagLefflerOne α (lam * t ^ α)) (Ici 0) t :=
  (hasDerivWithinAt_integral_mittagLefflerOne hα0 lam ht).congr
    (fun _ hx ↦ riemannLiouvilleIntegral_mittagLefflerOne_sub_one hα0 hα1 lam (mem_Ici.mp hx))
    (riemannLiouvilleIntegral_mittagLefflerOne_sub_one hα0 hα1 lam ht)

/-- Two-sided derivative of $I_{0^+}^{1 - \alpha}(u \mapsto E_\alpha(\lambda u^\alpha) - 1)$ at
any $t > 0$ when $0 < \alpha < 1$. -/
theorem hasDerivAt_riemannLiouvilleIntegral_mittagLefflerOne_sub_one {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (riemannLiouvilleIntegral (1 - α) 0 fun u : ℝ ↦ Real.mittagLefflerOne α (lam * u ^ α) - 1)
      (lam * Real.mittagLefflerOne α (lam * t ^ α)) t :=
  (hasDerivWithinAt_riemannLiouvilleIntegral_mittagLefflerOne_sub_one hα0 hα1 lam
    ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Eigenfunction identity $\frac{\mathrm{d}}{\mathrm{d}t}
I_{0^+}^{1 - \alpha}(u \mapsto E_\alpha(\lambda u^\alpha) - 1)(t) =
\lambda E_\alpha(\lambda t^\alpha)$ for $0 < \alpha < 1$, $\lambda \in \mathbb{R}$, and $t > 0$. -/
theorem riemannLiouvilleDeriv_mittagLefflerOne_sub_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (lam : ℝ) {t : ℝ} (ht : 0 < t) :
    riemannLiouvilleDeriv α 0 (fun u : ℝ ↦ Real.mittagLefflerOne α (lam * u ^ α) - 1) t =
      lam * Real.mittagLefflerOne α (lam * t ^ α) :=
  (hasDerivAt_riemannLiouvilleIntegral_mittagLefflerOne_sub_one hα0 hα1 lam ht).deriv

/-! ### Part 2: Sub-Semigroup Property of One-Parameter Mittag-Leffler Functions -/

/-- Laplace-mixture product inequality $E_\alpha(-a) E_\alpha(-b) \le E_\alpha(-(a + b))$ for
$\alpha \in (0, 1]$ and $a, b \ge 0$. -/
theorem mittagLefflerOne_neg_mul_le {α a b : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.mittagLefflerOne α (-a) * Real.mittagLefflerOne α (-b) ≤
      Real.mittagLefflerOne α (-(a + b)) := by
  rcases ha.eq_or_lt with rfl | hapos
  · simp
  · rcases hb.eq_or_lt with rfl | hbpos
    · simp
    · rcases hα1.eq_or_lt with rfl | hαlt
      · rw [Real.mittagLefflerOne_one, Real.mittagLefflerOne_one, Real.mittagLefflerOne_one,
          neg_add, Real.exp_add]
      · let w : ℝ × ℝ → ℝ := fun p ↦ (Real.Gamma (1 - α))⁻¹ * (1 - p.1) ^ (-α) * p.1 ^ (α - 1) *
          ProbabilityTheory.stableSubDensity (2 * α) p.2 1
        let φ : ℝ × ℝ → ℝ := fun p ↦ max 0 (p.1 ^ α * p.2)
        have hw_meas : Measurable w :=
          (((measurable_const.mul ((measurable_const.sub measurable_fst).pow_const (-α))).mul
            (measurable_fst.pow_const (α - 1))).mul
            ((ProbabilityTheory.measurable_uncurry_stableSubDensity (by linarith)
              (by linarith)).comp (measurable_snd.prodMk measurable_const)))
        have hφ_meas : Measurable φ :=
          measurable_const.max ((measurable_fst.pow_const α).mul measurable_snd)
        have hφ_nn : ∀ p, 0 ≤ φ p := fun p ↦ le_max_left 0 _
        let μ₀ : Measure (ℝ × ℝ) := volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ))
        let μ : Measure (ℝ × ℝ) := μ₀.withDensity fun p ↦ ENNReal.ofReal (w p)
        have hlap : ∀ ξ > 0, ∫⁻ p, ENNReal.ofReal (Real.exp (-ξ * φ p)) ∂μ =
            ENNReal.ofReal (Real.mittagLefflerOne α (-ξ)) := fun ξ hξ ↦ by
          have hm_exp : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (-ξ * φ p)) :=
            (Real.measurable_exp.comp (measurable_const.mul hφ_meas)).ennreal_ofReal
          rw [lintegral_withDensity_eq_lintegral_mul₀ hw_meas.ennreal_ofReal.aemeasurable
              hm_exp.aemeasurable,
            show μ₀ = (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ))) from
              (Measure.prod_restrict (Ioo (0 : ℝ) 1) (Ioi (0 : ℝ))).symm,
            lintegral_prod _ (hw_meas.ennreal_ofReal.mul hm_exp).aemeasurable]
          dsimp only [Pi.mul_apply]
          have hinner : ∀ u ∈ Ioo (0 : ℝ) 1,
              (∫⁻ v in Ioi (0 : ℝ),
                ENNReal.ofReal (w (u, v)) * ENNReal.ofReal (Real.exp (-ξ * φ (u, v)))) =
              ENNReal.ofReal ((Real.Gamma (1 - α))⁻¹ * (1 - u) ^ (-α) * u ^ (α - 1) *
                Real.mittagLeffler α α (-ξ * u ^ α)) := fun u hu ↦ by
            let cu : ℝ := (Real.Gamma (1 - α))⁻¹ * (1 - u) ^ (-α) * u ^ (α - 1)
            have hcu_nn : 0 ≤ cu := mul_nonneg (mul_nonneg
              (inv_nonneg.mpr (Real.Gamma_pos_of_pos (sub_pos.mpr hαlt)).le)
              (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _)) (Real.rpow_nonneg hu.1.le _)
            have hξu : 0 < ξ * u ^ α := mul_pos hξ (Real.rpow_pos_of_pos hu.1 α)
            have hm_v : Measurable fun v : ℝ ↦ ENNReal.ofReal
                (Real.exp (-(ξ * u ^ α) * v) * ProbabilityTheory.stableSubDensity (2 * α) v 1) :=
              ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
                ((ProbabilityTheory.measurable_uncurry_stableSubDensity (by linarith)
                  (by linarith)).comp (measurable_id.prodMk measurable_const))).ennreal_ofReal
            have hcongr : (∫⁻ v in Ioi (0 : ℝ),
                  ENNReal.ofReal (w (u, v)) * ENNReal.ofReal (Real.exp (-ξ * φ (u, v)))) =
                ENNReal.ofReal cu * ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal
                  (Real.exp (-(ξ * u ^ α) * v) *
                    ProbabilityTheory.stableSubDensity (2 * α) v 1) := by
              rw [← lintegral_const_mul _ hm_v]
              refine setLIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
              dsimp only [w, cu]
              rw [show φ (u, v) = u ^ α * v from
                  max_eq_right (mul_nonneg (Real.rpow_nonneg hu.1.le α) (mem_Ioi.mp hv).le),
                show -ξ * (u ^ α * v) = -(ξ * u ^ α) * v by ring,
                ← ENNReal.ofReal_mul (mul_nonneg hcu_nn
                  (ProbabilityTheory.stableSubDensity_nonneg _ _ _)),
                ← ENNReal.ofReal_mul hcu_nn]
              congr 1; ring
            have heq_v := Real.mittagLeffler_self_neg_eq_integral_stableSubDensity hα0 hαlt hξu
            have hint_v : IntegrableOn (fun v : ℝ ↦
                Real.exp (-(ξ * u ^ α) * v) * ProbabilityTheory.stableSubDensity (2 * α) v 1)
                (Ioi 0) := by
              by_contra hnot; rw [integral_undef hnot] at heq_v
              exact (Real.mittagLeffler_neg_pos hα0 hαlt.le le_rfl hξu.le).ne' heq_v
            have hnn_v : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun v : ℝ ↦
                Real.exp (-(ξ * u ^ α) * v) * ProbabilityTheory.stableSubDensity (2 * α) v 1 :=
              ae_of_all _ fun _ ↦ mul_nonneg (Real.exp_pos _).le
                (ProbabilityTheory.stableSubDensity_nonneg _ _ _)
            rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_v hnn_v, ← heq_v,
              ← ENNReal.ofReal_mul hcu_nn, neg_mul]
          rw [setLIntegral_congr_fun measurableSet_Ioo hinner]
          have hbeta := Real.mittagLeffler_eq_integral_beta (β := 1) hα0 hαlt (-ξ)
          rw [show (1 : ℝ) - α - 1 = -α by ring,
            intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
            ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← integral_const_mul,
            ← Real.mittagLefflerOne_def] at hbeta
          have hbeta' : Real.mittagLefflerOne α (-ξ) = ∫ u in Ioo (0 : ℝ) 1,
              (Real.Gamma (1 - α))⁻¹ * (1 - u) ^ (-α) * u ^ (α - 1) *
                Real.mittagLeffler α α (-ξ * u ^ α) :=
            hbeta.trans (setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring)
          have hint_u : IntegrableOn (fun u : ℝ ↦
              (Real.Gamma (1 - α))⁻¹ * (1 - u) ^ (-α) * u ^ (α - 1) *
                Real.mittagLeffler α α (-ξ * u ^ α)) (Ioo 0 1) := by
            by_contra hnot; rw [integral_undef hnot] at hbeta'
            exact (mittagLefflerOne_pos_all hα0 hαlt.le (-ξ)).ne' hbeta'
          have hnn_u : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun u : ℝ ↦
              (Real.Gamma (1 - α))⁻¹ * (1 - u) ^ (-α) * u ^ (α - 1) *
                Real.mittagLeffler α α (-ξ * u ^ α) := by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
            exact mul_nonneg (mul_nonneg (mul_nonneg
              (inv_nonneg.mpr (Real.Gamma_pos_of_pos (sub_pos.mpr hαlt)).le)
              (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _)) (Real.rpow_nonneg hu.1.le _))
              (mittagLeffler_self_pos_all hα0 hαlt.le _).le
          rw [← ofReal_integral_eq_lintegral_ofReal hint_u hnn_u, ← hbeta']
        have hprob : IsProbabilityMeasure μ := by
          constructor
          let g : ℕ → ℝ × ℝ → ℝ≥0∞ := fun n p ↦
            ENNReal.ofReal (Real.exp (-(1 / ((n : ℝ) + 1)) * φ p))
          have hg_meas : ∀ n, AEMeasurable (g n) μ := fun n ↦
            ((Real.measurable_exp.comp (measurable_const.mul hφ_meas)).ennreal_ofReal).aemeasurable
          have hg_mono : ∀ᵐ p ∂μ, Monotone fun n ↦ g n p := by
            refine ae_of_all _ fun p m n hmn ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
            have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
              one_div_le_one_div_of_le (by positivity)
                (by exact_mod_cast Nat.add_le_add_right hmn 1)
            nlinarith [hφ_nn p]
          have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          have hg_lim : ∀ᵐ p ∂μ, Tendsto (fun n ↦ g n p) atTop (𝓝 1) := by
            refine ae_of_all _ fun p ↦ ?_
            have h0 : Tendsto (fun n : ℕ ↦ -(1 / ((n : ℝ) + 1)) * φ p) atTop (𝓝 0) := by
              simpa using hinv.neg.mul_const (φ p)
            simpa [g, Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
              (Real.continuous_exp.continuousAt.tendsto.comp h0)
          have hmct := lintegral_tendsto_of_tendsto_of_monotone hg_meas hg_mono hg_lim
          rw [lintegral_one] at hmct
          have hrhs : Tendsto (fun n : ℕ ↦ ∫⁻ p, g n p ∂μ) atTop (𝓝 1) := by
            rw [show (fun n : ℕ ↦ ∫⁻ p, g n p ∂μ) = fun n : ℕ ↦
                ENNReal.ofReal (Real.mittagLefflerOne α (-(1 / ((n : ℝ) + 1)))) from
              funext fun n ↦ hlap (1 / ((n : ℝ) + 1)) (by positivity)]
            simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
              (((Real.contDiff_mittagLefflerOne hα0).continuous.continuousAt.tendsto).comp
                hinv.neg)
          exact tendsto_nhds_unique hmct hrhs
        let f : ℝ → ℝ × ℝ → ℝ := fun c p ↦ Real.exp (-c * φ p)
        have hf_int : ∀ c ≥ 0, Integrable (f c) μ := fun c hc ↦
          Integrable.of_bound ((Real.measurable_exp.comp
            (measurable_const.mul hφ_meas)).aestronglyMeasurable) 1
            (ae_of_all _ fun p ↦ by
              dsimp only [f]; rw [Real.norm_of_nonneg (Real.exp_pos _).le]
              exact Real.exp_le_one_iff.mpr (by nlinarith [hφ_nn p]))
        have hf_eq : ∀ c > 0, ∫ p, f c p ∂μ = Real.mittagLefflerOne α (-c) := fun c hc ↦ by
          have hnn : 0 ≤ᵐ[μ] f c := ae_of_all _ fun _ ↦ (Real.exp_pos _).le
          have hof := ofReal_integral_eq_lintegral_ofReal (hf_int c hc.le) hnn
          rw [hlap c hc] at hof
          have hto := congrArg ENNReal.toReal hof
          rwa [ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn),
            ENNReal.toReal_ofReal (mittagLefflerOne_pos_all hα0 hαlt.le (-c)).le] at hto
        let Ia : ℝ := ∫ p, f a p ∂μ
        let Ib : ℝ := ∫ p, f b p ∂μ
        let Iab : ℝ := ∫ p, f (a + b) p ∂μ
        have hpt : ∀ p₁ p₂ : ℝ × ℝ,
            f b p₂ * f a p₁ + f a p₂ * f b p₁ ≤ f (a + b) p₁ + f (a + b) p₂ := fun p₁ p₂ ↦ by
          have hmul : ∀ p, f a p * f b p = f (a + b) p := fun p ↦ by
            dsimp only [f]; rw [← Real.exp_add]; congr 1; ring
          have hprod_nn : 0 ≤ (f a p₁ - f a p₂) * (f b p₁ - f b p₂) := by
            rcases le_total (φ p₁) (φ p₂) with hle | hle
            · exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith)))
                (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith)))
            · exact mul_nonneg_of_nonpos_of_nonpos
                (sub_nonpos.mpr (Real.exp_le_exp.mpr (by nlinarith)))
                (sub_nonpos.mpr (Real.exp_le_exp.mpr (by nlinarith)))
          linarith [hmul p₁, hmul p₂]
        have hstep1 : ∀ p₂ : ℝ × ℝ, f b p₂ * Ia + f a p₂ * Ib ≤ Iab + f (a + b) p₂ := fun p₂ ↦ by
          calc f b p₂ * Ia + f a p₂ * Ib
              = ∫ p₁, (f b p₂ * f a p₁ + f a p₂ * f b p₁) ∂μ := by
                rw [integral_add ((hf_int a ha).const_mul _) ((hf_int b hb).const_mul _),
                  integral_const_mul, integral_const_mul]
            _ ≤ ∫ p₁, (f (a + b) p₁ + f (a + b) p₂) ∂μ :=
                integral_mono (((hf_int a ha).const_mul _).add ((hf_int b hb).const_mul _))
                  ((hf_int (a + b) (add_nonneg ha hb)).add (integrable_const _))
                  (fun p₁ ↦ hpt p₁ p₂)
            _ = Iab + f (a + b) p₂ := by
                rw [integral_add (hf_int (a + b) (add_nonneg ha hb)) (integrable_const _),
                  integral_const, probReal_univ, one_smul]
        have hstep2 : Ib * Ia + Ia * Ib ≤ Iab + Iab := by
          calc Ib * Ia + Ia * Ib
              = ∫ p₂, (f b p₂ * Ia + f a p₂ * Ib) ∂μ := by
                rw [integral_add ((hf_int b hb).mul_const _) ((hf_int a ha).mul_const _),
                  integral_mul_const, integral_mul_const]
            _ ≤ ∫ p₂, (Iab + f (a + b) p₂) ∂μ :=
                integral_mono (((hf_int b hb).mul_const _).add ((hf_int a ha).mul_const _))
                  ((integrable_const _).add (hf_int (a + b) (add_nonneg ha hb))) hstep1
            _ = Iab + Iab := by
                rw [integral_add (integrable_const _) (hf_int (a + b) (add_nonneg ha hb)),
                  integral_const, probReal_univ, one_smul]
        have hfinal : Ia * Ib ≤ Iab := by linarith
        dsimp only [Ia, Ib, Iab] at hfinal
        rwa [hf_eq a hapos, hf_eq b hbpos, hf_eq (a + b) (add_pos hapos hbpos)] at hfinal

/-- Concave power subadditivity $(t + s)^\alpha \le t^\alpha + s^\alpha$ for $\alpha \in (0, 1]$
and $t, s \ge 0$. -/
theorem add_rpow_le_rpow_add {α t s : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ht : 0 ≤ t) (hs : 0 ≤ s) : (t + s) ^ α ≤ t ^ α + s ^ α := by
  by_cases hts : t + s = 0
  · simp [show t = 0 by linarith, show s = 0 by linarith, Real.zero_rpow hα0.ne']
  · have hpos : 0 < t + s := lt_of_le_of_ne (add_nonneg ht hs) (Ne.symm hts)
    have hself : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → x ≤ x ^ α := fun x hx0 hx1 ↦ by
      rcases hx0.eq_or_lt with rfl | hxpos
      · simp [Real.zero_rpow hα0.ne']
      · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hxpos hx1 hα1
    have hu := hself _ (div_nonneg ht hpos.le) (div_le_one_of_le₀ (by linarith) hpos.le)
    have hv := hself _ (div_nonneg hs hpos.le) (div_le_one_of_le₀ (by linarith) hpos.le)
    rw [Real.div_rpow ht hpos.le] at hu; rw [Real.div_rpow hs hpos.le] at hv
    have hsum : 1 ≤ (t ^ α + s ^ α) / (t + s) ^ α := by
      calc (1 : ℝ) = t / (t + s) + s / (t + s) := by field_simp [hpos.ne']
        _ ≤ t ^ α / (t + s) ^ α + s ^ α / (t + s) ^ α := add_le_add hu hv
        _ = (t ^ α + s ^ α) / (t + s) ^ α := (add_div _ _ _).symm
    simpa only [one_mul] using (le_div_iff₀ (Real.rpow_pos_of_pos hpos α)).mp hsum

/-- Sub-semigroup inequality $E_\alpha(-\lambda t^\alpha) E_\alpha(-\lambda s^\alpha) \le
E_\alpha(-\lambda (t + s)^\alpha)$ for $\alpha \in (0, 1]$, $\lambda \ge 0$, and $t, s \ge 0$. -/
theorem mittagLefflerOne_subsemigroup_nonneg {α lam t s : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hlam : 0 ≤ lam) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    Real.mittagLefflerOne α (-lam * t ^ α) * Real.mittagLefflerOne α (-lam * s ^ α) ≤
      Real.mittagLefflerOne α (-lam * (t + s) ^ α) := by
  have h1 := mittagLefflerOne_neg_mul_le hα0 hα1 (mul_nonneg hlam (Real.rpow_nonneg ht α))
    (mul_nonneg hlam (Real.rpow_nonneg hs α))
  have hsub : lam * (t + s) ^ α ≤ lam * t ^ α + lam * s ^ α := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (add_rpow_le_rpow_add hα0 hα1 ht hs) hlam
  have h2 := Real.antitoneOn_mittagLeffler_neg hα0 hα1 hα1
    (mem_Ici.mpr (mul_nonneg hlam (Real.rpow_nonneg (add_nonneg ht hs) α)))
    (mem_Ici.mpr (add_nonneg (mul_nonneg hlam (Real.rpow_nonneg ht α))
      (mul_nonneg hlam (Real.rpow_nonneg hs α)))) hsub
  simp only [neg_mul, ← Real.mittagLefflerOne_def] at h1 h2 ⊢; exact h1.trans h2

/-- Sub-semigroup property $E_\alpha(-\lambda t^\alpha) E_\alpha(-\lambda s^\alpha) \le
E_\alpha(-\lambda (t + s)^\alpha)$ for $\alpha \in (0, 1]$, $\lambda > 0$, and $t, s \ge 0$. -/
theorem mittagLefflerOne_subsemigroup {α lam t s : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hlam : 0 < lam) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    Real.mittagLefflerOne α (-lam * t ^ α) * Real.mittagLefflerOne α (-lam * s ^ α) ≤
      Real.mittagLefflerOne α (-lam * (t + s) ^ α) :=
  mittagLefflerOne_subsemigroup_nonneg hα0 hα1 hlam.le ht hs

/-! ### Part 3: Halanay Characteristic Functions and Uniform Positive Decay Rate -/

/-- Multi-delay Halanay characteristic function
$h(\lambda) = \lambda - a + \sum_{k=1}^m \frac{b_k}{E_\alpha(-\lambda q_k^\alpha)}$. -/
noncomputable def halanayMultiCharFun (α : ℝ) {m : ℕ} (a : ℝ) (b q : Fin m → ℝ) (lam : ℝ) : ℝ :=
  lam - a + ∑ k : Fin m, b k / Real.mittagLefflerOne α (-lam * (q k) ^ α)
/-- Definitional unfolding of `halanayMultiCharFun`. -/
lemma halanayMultiCharFun_def (α : ℝ) {m : ℕ} (a : ℝ) (b q : Fin m → ℝ) (lam : ℝ) :
    halanayMultiCharFun α a b q lam =
      lam - a + ∑ k : Fin m, b k / Real.mittagLefflerOne α (-lam * (q k) ^ α) := rfl
/-- Single-delay Halanay characteristic function
$h(\lambda) = \lambda - a + \frac{b}{E_\alpha(-\lambda q^\alpha)}$. -/
noncomputable def halanayCharFun (α a b q lam : ℝ) : ℝ :=
  lam - a + b / Real.mittagLefflerOne α (-lam * q ^ α)
/-- Definitional unfolding of `halanayCharFun`. -/
lemma halanayCharFun_def (α a b q lam : ℝ) :
    halanayCharFun α a b q lam = lam - a + b / Real.mittagLefflerOne α (-lam * q ^ α) := rfl
/-- Origin evaluation of `halanayMultiCharFun`. -/
@[simp, grind =] theorem halanayMultiCharFun_zero (α : ℝ) {m : ℕ} (a : ℝ) (b q : Fin m → ℝ) :
    halanayMultiCharFun α a b q 0 = -a + ∑ k : Fin m, b k := by simp [halanayMultiCharFun_def]
/-- Origin evaluation of `halanayCharFun`. -/
@[simp, grind =] theorem halanayCharFun_zero (α a b q : ℝ) :
    halanayCharFun α a b q 0 = -a + b := by simp [halanayCharFun_def]
/-- Zero-delay-term specialization of `halanayMultiCharFun`. -/
@[simp, grind =] theorem halanayMultiCharFun_fin_zero (α a : ℝ) (b q : Fin 0 → ℝ) (lam : ℝ) :
    halanayMultiCharFun α a b q lam = lam - a := by simp [halanayMultiCharFun_def]
/-- Single-term specialization `Fin 1` of `halanayMultiCharFun` agrees with `halanayCharFun`. -/
@[simp, grind =] theorem halanayMultiCharFun_fin_one (α a : ℝ) (b q : Fin 1 → ℝ) (lam : ℝ) :
    halanayMultiCharFun α a b q lam = halanayCharFun α a (b 0) (q 0) lam := by
  simp [halanayMultiCharFun_def, halanayCharFun_def]
/-- Representation of `halanayCharFun` as `halanayMultiCharFun` over `Fin 1`. -/
theorem halanayCharFun_eq_multi (α a b q lam : ℝ) :
    halanayCharFun α a b q lam =
      halanayMultiCharFun α a (fun _ : Fin 1 ↦ b) (fun _ : Fin 1 ↦ q) lam := by simp

private lemma continuous_sum_fin {m : ℕ} {g : Fin m → ℝ → ℝ} (hg : ∀ k, Continuous (g k)) :
    Continuous (fun x : ℝ ↦ ∑ k : Fin m, g k x) := by
  classical
  refine Finset.univ.induction_on continuous_const fun k s hks ih ↦ ?_
  rw [show (fun x : ℝ ↦ ∑ i ∈ insert k s, g i x) = fun x : ℝ ↦ g k x + ∑ i ∈ s, g i x from
    funext fun _ ↦ Finset.sum_insert hks]
  exact Continuous.add (hg k) ih

/-- Continuity of `halanayMultiCharFun` on $\mathbb{R}$ for $\alpha \in (0, 1]$. -/
theorem continuous_halanayMultiCharFun {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {m : ℕ}
    (a : ℝ) (b q : Fin m → ℝ) : Continuous (halanayMultiCharFun α a b q) :=
  (continuous_id.sub continuous_const).add (continuous_sum_fin fun _ ↦
    continuous_const.div ((Real.contDiff_mittagLefflerOne hα0).continuous.comp
      (continuous_id.neg.mul continuous_const)) fun _ ↦ mittagLefflerOne_ne_zero hα0 hα1 _)
/-- Continuity of `halanayMultiCharFun` on $[0, \infty)$ for $\alpha \in (0, 1]$. -/
theorem continuousOn_halanayMultiCharFun {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {m : ℕ}
    (a : ℝ) (b q : Fin m → ℝ) : ContinuousOn (halanayMultiCharFun α a b q) (Ici 0) :=
  (continuous_halanayMultiCharFun hα0 hα1 a b q).continuousOn
/-- Continuity of `halanayCharFun` on $\mathbb{R}$ for $\alpha \in (0, 1]$. -/
theorem continuous_halanayCharFun {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (a b q : ℝ) :
    Continuous (halanayCharFun α a b q) := by
  rw [show halanayCharFun α a b q =
      halanayMultiCharFun α a (fun _ : Fin 1 ↦ b) (fun _ : Fin 1 ↦ q) from funext fun _ ↦ by simp]
  exact continuous_halanayMultiCharFun hα0 hα1 a _ _
/-- Continuity of `halanayCharFun` on $[0, \infty)$ for $\alpha \in (0, 1]$. -/
theorem continuousOn_halanayCharFun {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (a b q : ℝ) :
    ContinuousOn (halanayCharFun α a b q) (Ici 0) :=
  (continuous_halanayCharFun hα0 hα1 a b q).continuousOn

/-- Strict monotonicity of `halanayMultiCharFun` on $[0, \infty)$ when $\alpha \in (0, 1]$,
$b_k \ge 0$, and $q_k \ge 0$. -/
theorem strictMonoOn_halanayMultiCharFun {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {m : ℕ}
    (a : ℝ) {b q : Fin m → ℝ} (hb : ∀ k, 0 ≤ b k) (hq : ∀ k, 0 ≤ q k) :
    StrictMonoOn (halanayMultiCharFun α a b q) (Ici 0) := by
  intro x hx y hy hxy; rw [halanayMultiCharFun_def, halanayMultiCharFun_def]
  refine add_lt_add_of_lt_of_le (sub_lt_sub_right hxy a) (Finset.sum_le_sum fun k _ ↦ ?_)
  have hqk : 0 ≤ (q k) ^ α := Real.rpow_nonneg (hq k) α
  have hanti := Real.antitoneOn_mittagLeffler_neg hα0 hα1 hα1
    (mem_Ici.mpr (mul_nonneg (mem_Ici.mp hx) hqk)) (mem_Ici.mpr (mul_nonneg (mem_Ici.mp hy) hqk))
    (mul_le_mul_of_nonneg_right hxy.le hqk)
  simp only [neg_mul, ← Real.mittagLefflerOne_def] at hanti ⊢
  exact div_le_div_of_nonneg_left (hb k) (mittagLefflerOne_pos_all hα0 hα1 _) hanti
/-- Strict monotonicity of `halanayCharFun` on $[0, \infty)$ when $\alpha \in (0, 1]$,
$b \ge 0$, and $q \ge 0$. -/
theorem strictMonoOn_halanayCharFun {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (a : ℝ) {b q : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q) :
    StrictMonoOn (halanayCharFun α a b q) (Ici 0) := by
  rw [show halanayCharFun α a b q =
      halanayMultiCharFun α a (fun _ : Fin 1 ↦ b) (fun _ : Fin 1 ↦ q) from funext fun _ ↦ by simp]
  exact strictMonoOn_halanayMultiCharFun hα0 hα1 a (fun _ ↦ hb) (fun _ ↦ hq)

private lemma sub_le_halanayMultiCharFun {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {m : ℕ}
    (a : ℝ) {b : Fin m → ℝ} (hb : ∀ k, 0 ≤ b k) (q : Fin m → ℝ) (lam : ℝ) :
    lam - a ≤ halanayMultiCharFun α a b q lam := by
  rw [halanayMultiCharFun_def, le_add_iff_nonneg_right]
  exact Finset.sum_nonneg fun k _ ↦ div_nonneg (hb k) (mittagLefflerOne_pos_all hα0 hα1 _).le

/-- Existence and uniqueness of a positive root $\lambda > 0$ of
`halanayMultiCharFun α a b q lam = 0` when $\alpha \in (0, 1]$, $b_k \ge 0$, $q_k \ge 0$, and
$\sum_{k=1}^m b_k < a$. -/
theorem existsUnique_pos_halanayMultiCharFun_eq_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {m : ℕ} {a : ℝ} {b q : Fin m → ℝ} (hb : ∀ k, 0 ≤ b k) (hq : ∀ k, 0 ≤ q k)
    (hab : ∑ k, b k < a) : ∃! lam : ℝ, 0 < lam ∧ halanayMultiCharFun α a b q lam = 0 := by
  let L : ℝ := max a 0 + 1
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hf0 : halanayMultiCharFun α a b q 0 < 0 := by simp [hab]
  have hfL : 0 ≤ halanayMultiCharFun α a b q L := by
    linarith [sub_le_halanayMultiCharFun hα0 hα1 a hb q L, le_max_left a 0]
  obtain ⟨lam, hlam_mem, hlam_eq⟩ := intermediate_value_Icc hL_pos.le
    (continuous_halanayMultiCharFun hα0 hα1 a b q).continuousOn ⟨hf0.le, hfL⟩
  have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_mem.1 fun h0 ↦ by subst h0; exact hf0.ne hlam_eq
  refine ⟨lam, ⟨hlam_pos, hlam_eq⟩, fun μ hμ ↦ ?_⟩
  exact (strictMonoOn_halanayMultiCharFun hα0 hα1 a hb hq).injOn
    (mem_Ici.mpr hμ.1.le) (mem_Ici.mpr hlam_pos.le) (hμ.2.trans hlam_eq.symm)
/-- Existence and uniqueness of a positive root $\lambda > 0$ of `halanayCharFun α a b q lam = 0`
when $\alpha \in (0, 1]$, $b \ge 0$, $q \ge 0$, and $b < a$. -/
theorem existsUnique_pos_halanayCharFun_eq_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {a b q : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q) (hab : b < a) :
    ∃! lam : ℝ, 0 < lam ∧ halanayCharFun α a b q lam = 0 := by
  simpa only [halanayMultiCharFun_fin_one] using
    existsUnique_pos_halanayMultiCharFun_eq_zero hα0 hα1
      (b := fun _ : Fin 1 ↦ b) (q := fun _ : Fin 1 ↦ q) (fun _ ↦ hb) (fun _ ↦ hq) (by simpa)

/-- Canonical pointwise root $\lambda = \inf\{\mu \ge 0 : h(\mu) \ge 0\}$ of the multi-delay
Halanay characteristic function. -/
noncomputable def halanayMultiPointwiseRoot (α : ℝ) {m : ℕ} (a : ℝ) (b q : Fin m → ℝ) : ℝ :=
  sInf {lam : ℝ | 0 ≤ lam ∧ 0 ≤ halanayMultiCharFun α a b q lam}
/-- Definitional unfolding of `halanayMultiPointwiseRoot`. -/
lemma halanayMultiPointwiseRoot_def (α : ℝ) {m : ℕ} (a : ℝ) (b q : Fin m → ℝ) :
    halanayMultiPointwiseRoot α a b q =
      sInf {lam : ℝ | 0 ≤ lam ∧ 0 ≤ halanayMultiCharFun α a b q lam} := rfl
/-- Canonical pointwise root $\lambda = \inf\{\mu \ge 0 : h(\mu) \ge 0\}$ of the single-delay
Halanay characteristic function. -/
noncomputable def halanayPointwiseRoot (α a b q : ℝ) : ℝ :=
  sInf {lam : ℝ | 0 ≤ lam ∧ 0 ≤ halanayCharFun α a b q lam}
/-- Definitional unfolding of `halanayPointwiseRoot`. -/
lemma halanayPointwiseRoot_def (α a b q : ℝ) :
    halanayPointwiseRoot α a b q =
      sInf {lam : ℝ | 0 ≤ lam ∧ 0 ≤ halanayCharFun α a b q lam} := rfl
/-- Single-term specialization `Fin 1` of `halanayMultiPointwiseRoot` agrees with
`halanayPointwiseRoot`. -/
@[simp, grind =] theorem halanayMultiPointwiseRoot_fin_one (α a : ℝ) (b q : Fin 1 → ℝ) :
    halanayMultiPointwiseRoot α a b q = halanayPointwiseRoot α a (b 0) (q 0) := by
  simp [halanayMultiPointwiseRoot_def, halanayPointwiseRoot_def]
/-- Representation of `halanayPointwiseRoot` via `halanayMultiPointwiseRoot` over `Fin 1`. -/
theorem halanayPointwiseRoot_eq_multi (α a b q : ℝ) :
    halanayPointwiseRoot α a b q =
      halanayMultiPointwiseRoot α a (fun _ : Fin 1 ↦ b) (fun _ : Fin 1 ↦ q) := by simp

/-- When $\sum_{k=1}^m b_k < a$, `halanayMultiPointwiseRoot` is strictly positive and solves
`halanayMultiCharFun α a b q lam = 0`. -/
theorem halanayMultiPointwiseRoot_spec {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {m : ℕ} {a : ℝ} {b q : Fin m → ℝ} (hb : ∀ k, 0 ≤ b k) (hq : ∀ k, 0 ≤ q k)
    (hab : ∑ k, b k < a) :
    0 < halanayMultiPointwiseRoot α a b q ∧
      halanayMultiCharFun α a b q (halanayMultiPointwiseRoot α a b q) = 0 := by
  obtain ⟨lam, ⟨hlam_pos, hlam_eq⟩, _⟩ :=
    existsUnique_pos_halanayMultiCharFun_eq_zero hα0 hα1 hb hq hab
  have hleast : IsLeast {μ : ℝ | 0 ≤ μ ∧ 0 ≤ halanayMultiCharFun α a b q μ} lam := by
    refine ⟨⟨hlam_pos.le, hlam_eq.symm.le⟩, fun μ hμ ↦ ?_⟩
    by_contra hlt; push Not at hlt
    linarith [hμ.2, hlam_eq, strictMonoOn_halanayMultiCharFun hα0 hα1 a hb hq
      (mem_Ici.mpr hμ.1) (mem_Ici.mpr hlam_pos.le) hlt]
  rw [halanayMultiPointwiseRoot_def, hleast.csInf_eq]; exact ⟨hlam_pos, hlam_eq⟩

/-- Strict positivity of `halanayMultiPointwiseRoot` when $\sum_{k=1}^m b_k < a$. -/
theorem halanayMultiPointwiseRoot_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {m : ℕ} {a : ℝ} {b q : Fin m → ℝ} (hb : ∀ k, 0 ≤ b k) (hq : ∀ k, 0 ≤ q k)
    (hab : ∑ k, b k < a) : 0 < halanayMultiPointwiseRoot α a b q :=
  (halanayMultiPointwiseRoot_spec hα0 hα1 hb hq hab).1
/-- Root property `halanayMultiCharFun α a b q (halanayMultiPointwiseRoot α a b q) = 0`. -/
theorem halanayMultiCharFun_pointwiseRoot {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {m : ℕ} {a : ℝ} {b q : Fin m → ℝ} (hb : ∀ k, 0 ≤ b k) (hq : ∀ k, 0 ≤ q k)
    (hab : ∑ k, b k < a) :
    halanayMultiCharFun α a b q (halanayMultiPointwiseRoot α a b q) = 0 :=
  (halanayMultiPointwiseRoot_spec hα0 hα1 hb hq hab).2
/-- Strict positivity of `halanayPointwiseRoot` when $b < a$. -/
theorem halanayPointwiseRoot_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {a b q : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q) (hab : b < a) :
    0 < halanayPointwiseRoot α a b q := by
  rw [halanayPointwiseRoot_eq_multi]
  exact halanayMultiPointwiseRoot_pos hα0 hα1 (fun _ ↦ hb) (fun _ ↦ hq) (by simpa using hab)
/-- Root property `halanayCharFun α a b q (halanayPointwiseRoot α a b q) = 0`. -/
theorem halanayCharFun_pointwiseRoot {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {a b q : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q) (hab : b < a) :
    halanayCharFun α a b q (halanayPointwiseRoot α a b q) = 0 := by
  rw [halanayPointwiseRoot_eq_multi, halanayCharFun_eq_multi]
  exact halanayMultiCharFun_pointwiseRoot hα0 hα1 (fun _ ↦ hb) (fun _ ↦ hq) (by simpa using hab)

/-- Subsolution characterization: for $\mu \ge 0$, `halanayMultiCharFun α a b q μ ≤ 0` iff
`μ ≤ halanayMultiPointwiseRoot α a b q`. -/
theorem halanayMultiCharFun_le_zero_iff {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {m : ℕ} {a : ℝ} {b q : Fin m → ℝ} (hb : ∀ k, 0 ≤ b k) (hq : ∀ k, 0 ≤ q k)
    (hab : ∑ k, b k < a) {μ : ℝ} (hμ : 0 ≤ μ) :
    halanayMultiCharFun α a b q μ ≤ 0 ↔ μ ≤ halanayMultiPointwiseRoot α a b q := by
  rw [← halanayMultiCharFun_pointwiseRoot hα0 hα1 hb hq hab]
  exact (strictMonoOn_halanayMultiCharFun hα0 hα1 a hb hq).le_iff_le
    (mem_Ici.mpr hμ) (mem_Ici.mpr (halanayMultiPointwiseRoot_pos hα0 hα1 hb hq hab).le)
/-- Strict subsolution characterization: for $\mu \ge 0$, `halanayMultiCharFun α a b q μ < 0` iff
`μ < halanayMultiPointwiseRoot α a b q`. -/
theorem halanayMultiCharFun_lt_zero_iff {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {m : ℕ} {a : ℝ} {b q : Fin m → ℝ} (hb : ∀ k, 0 ≤ b k) (hq : ∀ k, 0 ≤ q k)
    (hab : ∑ k, b k < a) {μ : ℝ} (hμ : 0 ≤ μ) :
    halanayMultiCharFun α a b q μ < 0 ↔ μ < halanayMultiPointwiseRoot α a b q := by
  rw [← halanayMultiCharFun_pointwiseRoot hα0 hα1 hb hq hab]
  exact (strictMonoOn_halanayMultiCharFun hα0 hα1 a hb hq).lt_iff_lt
    (mem_Ici.mpr hμ) (mem_Ici.mpr (halanayMultiPointwiseRoot_pos hα0 hα1 hb hq hab).le)
/-- Single-delay subsolution characterization: for $\mu \ge 0$,
`halanayCharFun α a b q μ ≤ 0 ↔ μ ≤ halanayPointwiseRoot α a b q`. -/
theorem halanayCharFun_le_zero_iff {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {a b q : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q) (hab : b < a) {μ : ℝ} (hμ : 0 ≤ μ) :
    halanayCharFun α a b q μ ≤ 0 ↔ μ ≤ halanayPointwiseRoot α a b q := by
  rw [halanayCharFun_eq_multi, halanayPointwiseRoot_eq_multi]
  exact halanayMultiCharFun_le_zero_iff hα0 hα1 (fun _ ↦ hb) (fun _ ↦ hq) (by simpa using hab) hμ
/-- Single-delay strict subsolution characterization: for $\mu \ge 0$,
`halanayCharFun α a b q μ < 0 ↔ μ < halanayPointwiseRoot α a b q`. -/
theorem halanayCharFun_lt_zero_iff {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {a b q : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q) (hab : b < a) {μ : ℝ} (hμ : 0 ≤ μ) :
    halanayCharFun α a b q μ < 0 ↔ μ < halanayPointwiseRoot α a b q := by
  rw [halanayCharFun_eq_multi, halanayPointwiseRoot_eq_multi]
  exact halanayMultiCharFun_lt_zero_iff hα0 hα1 (fun _ ↦ hb) (fun _ ↦ hq) (by simpa using hab) hμ

/-- Uniform multi-delay Halanay decay rate $\lambda^* = \inf_{t \ge 0} \lambda(t)$. -/
noncomputable def halanayMultiUniformRate (α : ℝ) {m : ℕ} (a : ℝ → ℝ)
    (b q : ℝ → Fin m → ℝ) : ℝ :=
  sInf ((fun t : ℝ ↦ halanayMultiPointwiseRoot α (a t) (b t) (q t)) '' Ici 0)
/-- Definitional unfolding of `halanayMultiUniformRate`. -/
lemma halanayMultiUniformRate_def (α : ℝ) {m : ℕ} (a : ℝ → ℝ) (b q : ℝ → Fin m → ℝ) :
    halanayMultiUniformRate α a b q =
      sInf ((fun t : ℝ ↦ halanayMultiPointwiseRoot α (a t) (b t) (q t)) '' Ici 0) := rfl
/-- Uniform single-delay Halanay decay rate $\lambda^* = \inf_{t \ge 0} \lambda(t)$. -/
noncomputable def halanayUniformRate (α : ℝ) (a b q : ℝ → ℝ) : ℝ :=
  sInf ((fun t : ℝ ↦ halanayPointwiseRoot α (a t) (b t) (q t)) '' Ici 0)
/-- Definitional unfolding of `halanayUniformRate`. -/
lemma halanayUniformRate_def (α : ℝ) (a b q : ℝ → ℝ) :
    halanayUniformRate α a b q =
      sInf ((fun t : ℝ ↦ halanayPointwiseRoot α (a t) (b t) (q t)) '' Ici 0) := rfl
/-- Single-term specialization `Fin 1` of `halanayMultiUniformRate` agrees with
`halanayUniformRate`. -/
@[simp, grind =] theorem halanayMultiUniformRate_fin_one (α : ℝ) (a : ℝ → ℝ)
    (b q : ℝ → Fin 1 → ℝ) : halanayMultiUniformRate α a b q =
      halanayUniformRate α a (fun t ↦ b t 0) (fun t ↦ q t 0) := by
  simp [halanayMultiUniformRate_def, halanayUniformRate_def]
/-- Representation of `halanayUniformRate` via `halanayMultiUniformRate` over `Fin 1`. -/
theorem halanayUniformRate_eq_multi (α : ℝ) (a b q : ℝ → ℝ) :
    halanayUniformRate α a b q =
      halanayMultiUniformRate α a (fun t (_ : Fin 1) ↦ b t) (fun t (_ : Fin 1) ↦ q t) := by simp

/-- Pointwise bound `halanayMultiUniformRate α a b q ≤ halanayMultiPointwiseRoot α (a t) (b t)
(q t)` for all $t \ge 0$. -/
theorem halanayMultiUniformRate_le_pointwiseRoot {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {m : ℕ} {a : ℝ → ℝ} {b q : ℝ → Fin m → ℝ}
    (hb : ∀ t ≥ 0, ∀ k, 0 ≤ b t k) (hq : ∀ t ≥ 0, ∀ k, 0 ≤ q t k)
    (hab : ∀ t ≥ 0, ∑ k, b t k < a t) {t : ℝ} (ht : 0 ≤ t) :
    halanayMultiUniformRate α a b q ≤ halanayMultiPointwiseRoot α (a t) (b t) (q t) := by
  refine csInf_le ⟨0, ?_⟩ ⟨t, ht, rfl⟩; rintro _ ⟨s, hs, rfl⟩
  exact (halanayMultiPointwiseRoot_pos hα0 hα1 (hb s hs) (hq s hs) (hab s hs)).le
/-- Pointwise bound `halanayUniformRate α a b q ≤ halanayPointwiseRoot α (a t) (b t) (q t)` for
all $t \ge 0$. -/
theorem halanayUniformRate_le_pointwiseRoot {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {a b q : ℝ → ℝ} (hb : ∀ t ≥ 0, 0 ≤ b t) (hq : ∀ t ≥ 0, 0 ≤ q t)
    (hab : ∀ t ≥ 0, b t < a t) {t : ℝ} (ht : 0 ≤ t) :
    halanayUniformRate α a b q ≤ halanayPointwiseRoot α (a t) (b t) (q t) := by
  rw [halanayUniformRate_eq_multi, halanayPointwiseRoot_eq_multi]
  exact halanayMultiUniformRate_le_pointwiseRoot hα0 hα1 (fun s hs _ ↦ hb s hs)
    (fun s hs _ ↦ hq s hs) (fun s hs ↦ by simpa using hab s hs) ht

/-- Strict subsolution inequality `halanayMultiCharFun α (a t) (b t) (q t) μ < 0` for any
$0 \le \mu < \lambda^*$ and $t \ge 0$. -/
theorem halanayMultiCharFun_lt_zero_of_lt_uniformRate {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {m : ℕ} {a : ℝ → ℝ} {b q : ℝ → Fin m → ℝ}
    (hb : ∀ t ≥ 0, ∀ k, 0 ≤ b t k) (hq : ∀ t ≥ 0, ∀ k, 0 ≤ q t k)
    (hab : ∀ t ≥ 0, ∑ k, b t k < a t) {μ t : ℝ} (hμ0 : 0 ≤ μ)
    (hμ : μ < halanayMultiUniformRate α a b q) (ht : 0 ≤ t) :
    halanayMultiCharFun α (a t) (b t) (q t) μ < 0 :=
  (halanayMultiCharFun_lt_zero_iff hα0 hα1 (hb t ht) (hq t ht) (hab t ht) hμ0).mpr
    (hμ.trans_le (halanayMultiUniformRate_le_pointwiseRoot hα0 hα1 hb hq hab ht))
/-- Single-delay strict subsolution inequality `halanayCharFun α (a t) (b t) (q t) μ < 0` for any
$0 \le \mu < \lambda^*$ and $t \ge 0$. -/
theorem halanayCharFun_lt_zero_of_lt_uniformRate {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {a b q : ℝ → ℝ} (hb : ∀ t ≥ 0, 0 ≤ b t) (hq : ∀ t ≥ 0, 0 ≤ q t)
    (hab : ∀ t ≥ 0, b t < a t) {μ t : ℝ} (hμ0 : 0 ≤ μ)
    (hμ : μ < halanayUniformRate α a b q) (ht : 0 ≤ t) :
    halanayCharFun α (a t) (b t) (q t) μ < 0 := by
  rw [halanayCharFun_eq_multi]; rw [halanayUniformRate_eq_multi] at hμ
  exact halanayMultiCharFun_lt_zero_of_lt_uniformRate hα0 hα1 (fun s hs _ ↦ hb s hs)
    (fun s hs _ ↦ hq s hs) (fun s hs ↦ by simpa using hab s hs) hμ0 hμ ht

/-- Comparison criterion: any $\lambda \ge 0$ satisfying
`halanayMultiCharFun α (a t) (b t) (q t) lam ≤ 0` for all $t \ge 0$ bounds
`halanayMultiUniformRate` from below. -/
theorem le_halanayMultiUniformRate_of_charFun_nonpos {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {m : ℕ} {a : ℝ → ℝ} {b q : ℝ → Fin m → ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hb : ∀ t ≥ 0, ∀ k, 0 ≤ b t k) (hq : ∀ t ≥ 0, ∀ k, 0 ≤ q t k)
    (hab : ∀ t ≥ 0, ∑ k, b t k < a t)
    (hle : ∀ t ≥ 0, halanayMultiCharFun α (a t) (b t) (q t) lam ≤ 0) :
    lam ≤ halanayMultiUniformRate α a b q := by
  refine le_csInf ⟨_, ⟨0, le_rfl, rfl⟩⟩ ?_; rintro _ ⟨t, ht, rfl⟩
  exact (halanayMultiCharFun_le_zero_iff hα0 hα1 (hb t ht) (hq t ht) (hab t ht) hlam).mp (hle t ht)
/-- Single-delay comparison criterion: any $\lambda \ge 0$ satisfying
`halanayCharFun α (a t) (b t) (q t) lam ≤ 0` for all $t \ge 0$ bounds `halanayUniformRate` from
below. -/
theorem le_halanayUniformRate_of_charFun_nonpos {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {a b q : ℝ → ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hb : ∀ t ≥ 0, 0 ≤ b t) (hq : ∀ t ≥ 0, 0 ≤ q t) (hab : ∀ t ≥ 0, b t < a t)
    (hle : ∀ t ≥ 0, halanayCharFun α (a t) (b t) (q t) lam ≤ 0) :
    lam ≤ halanayUniformRate α a b q := by
  rw [halanayUniformRate_eq_multi]
  exact le_halanayMultiUniformRate_of_charFun_nonpos hα0 hα1 hlam (fun t ht _ ↦ hb t ht)
    (fun t ht _ ↦ hq t ht) (fun t ht ↦ by simpa using hab t ht) (fun t ht ↦ by simpa using hle t ht)

private lemma halanayMultiCharFun_le_of_delay_le {α τ lam : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hlam : 0 ≤ lam) {m : ℕ} (a : ℝ) {b q : Fin m → ℝ} (hb : ∀ k, 0 ≤ b k)
    (hq : ∀ k, q k ∈ Icc 0 τ) :
    halanayMultiCharFun α a b q lam ≤
      lam - a + (∑ k, b k) / Real.mittagLefflerOne α (-lam * τ ^ α) := by
  rw [halanayMultiCharFun_def, Finset.sum_div]
  refine add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦ ?_)
  have hanti := Real.antitoneOn_mittagLeffler_neg hα0 hα1 hα1
    (mem_Ici.mpr (mul_nonneg hlam (Real.rpow_nonneg (hq k).1 α)))
    (mem_Ici.mpr (mul_nonneg hlam (Real.rpow_nonneg ((hq k).1.trans (hq k).2) α)))
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hq k).1 (hq k).2 hα0.le) hlam)
  simp only [neg_mul, ← Real.mittagLefflerOne_def] at hanti ⊢
  exact div_le_div_of_nonneg_left (hb k) (mittagLefflerOne_pos_all hα0 hα1 _) hanti

/-- Uniform positive subsolution rate under the bounded-damping regime: if $a$ is bounded above on
$[0, \infty)$ and $a(t) - \sum_{k=1}^m b_k(t) \ge \sigma > 0$ with $q_k(t) \in [0, \tau]$, then
there exists $\lambda_0 > 0$ such that `halanayMultiCharFun α (a t) (b t) (q t) lam₀ ≤ 0` and
$\lambda_0 \le \lambda(t)$ for all $t \ge 0$. -/
theorem exists_pos_lower_bound_halanayMulti_c1 {α τ σ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hτ : 0 ≤ τ) (hσ : 0 < σ) {m : ℕ} {a : ℝ → ℝ} {b q : ℝ → Fin m → ℝ}
    (ha_bdd : BddAbove (a '' Ici 0)) (hb : ∀ t ≥ 0, ∀ k, 0 ≤ b t k)
    (hq : ∀ t ≥ 0, ∀ k, q t k ∈ Icc 0 τ) (hab : ∀ t ≥ 0, σ ≤ a t - ∑ k, b t k) :
    ∃ lam₀ > 0, (∀ t ≥ 0, halanayMultiCharFun α (a t) (b t) (q t) lam₀ ≤ 0) ∧
      ∀ t ≥ 0, lam₀ ≤ halanayMultiPointwiseRoot α (a t) (b t) (q t) := by
  obtain ⟨M, hM⟩ := ha_bdd
  let a₁ : ℝ := max M 1
  have ha₁_le : ∀ t ≥ 0, a t ≤ a₁ := fun t ht ↦ (hM ⟨t, ht, rfl⟩).trans (le_max_left M 1)
  let g₁ : ℝ → ℝ := fun lam ↦ lam - σ + a₁ * (1 / Real.mittagLefflerOne α (-lam * τ ^ α) - 1)
  have hg₁_cont : Continuous g₁ :=
    (continuous_id.sub continuous_const).add (continuous_const.mul ((continuous_const.div
      ((Real.contDiff_mittagLefflerOne hα0).continuous.comp
        (continuous_id.neg.mul continuous_const))
      fun _ ↦ mittagLefflerOne_ne_zero hα0 hα1 _).sub continuous_const))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    (hg₁_cont.continuousAt.eventually (gt_mem_nhds (by simp [g₁, hσ] : g₁ 0 < 0)))
  let lam₀ : ℝ := δ / 2
  have hlam₀_pos : 0 < lam₀ := half_pos hδ_pos
  have hg₁_neg : g₁ lam₀ < 0 := hδ (y := lam₀) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hlam₀_pos]; dsimp only [lam₀]; linarith)
  have hchar : ∀ t ≥ 0, halanayMultiCharFun α (a t) (b t) (q t) lam₀ ≤ 0 := fun t ht ↦ by
    let E : ℝ := Real.mittagLefflerOne α (-lam₀ * τ ^ α)
    have hE_pos : 0 < E := mittagLefflerOne_pos_all hα0 hα1 _
    have h1E : 1 ≤ 1 / E := one_le_one_div hE_pos (by
      dsimp only [E]; rw [neg_mul]
      exact ProbabilityTheory.mittagLefflerOne_neg_le_one ⟨hα0, hα1⟩
        (mul_nonneg hlam₀_pos.le (Real.rpow_nonneg hτ α)))
    have hBt : ∑ k, b t k ≤ a t - σ := by linarith [hab t ht]
    calc halanayMultiCharFun α (a t) (b t) (q t) lam₀
        ≤ lam₀ - a t + (∑ k, b t k) / E :=
          halanayMultiCharFun_le_of_delay_le hα0 hα1 hlam₀_pos.le (a t) (hb t ht) (hq t ht)
      _ ≤ lam₀ - a t + (a t - σ) / E := by gcongr
      _ = lam₀ - σ * (1 / E) + a t * (1 / E - 1) := by ring
      _ ≤ lam₀ - σ * 1 + a₁ * (1 / E - 1) := by
          linarith [mul_le_mul_of_nonneg_left h1E hσ.le,
            mul_le_mul_of_nonneg_right (ha₁_le t ht) (sub_nonneg.mpr h1E)]
      _ = g₁ lam₀ := by dsimp only [g₁, E]; ring
      _ ≤ 0 := hg₁_neg.le
  refine ⟨lam₀, hlam₀_pos, hchar, fun t ht ↦ ?_⟩
  exact (halanayMultiCharFun_le_zero_iff hα0 hα1 (hb t ht) (fun k ↦ (hq t ht k).1)
    (by linarith [hab t ht]) hlam₀_pos.le).mp (hchar t ht)

/-- Single-delay uniform positive subsolution rate under bounded damping. -/
theorem exists_pos_lower_bound_halanay_c1 {α τ σ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hτ : 0 ≤ τ) (hσ : 0 < σ) {a b q : ℝ → ℝ} (ha_bdd : BddAbove (a '' Ici 0))
    (hb : ∀ t ≥ 0, 0 ≤ b t) (hq : ∀ t ≥ 0, q t ∈ Icc 0 τ) (hab : ∀ t ≥ 0, σ ≤ a t - b t) :
    ∃ lam₀ > 0, (∀ t ≥ 0, halanayCharFun α (a t) (b t) (q t) lam₀ ≤ 0) ∧
      ∀ t ≥ 0, lam₀ ≤ halanayPointwiseRoot α (a t) (b t) (q t) := by
  simpa only [halanayMultiCharFun_fin_one, halanayMultiPointwiseRoot_fin_one] using
    exists_pos_lower_bound_halanayMulti_c1 hα0 hα1 hτ hσ ha_bdd
      (b := fun t (_ : Fin 1) ↦ b t) (q := fun t (_ : Fin 1) ↦ q t)
      (fun t ht _ ↦ hb t ht) (fun t ht _ ↦ hq t ht) (fun t ht ↦ by simpa using hab t ht)
/-- Strict positivity `0 < halanayMultiUniformRate α a b q` under bounded damping. -/
theorem halanayMultiUniformRate_pos_c1 {α τ σ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hτ : 0 ≤ τ) (hσ : 0 < σ) {m : ℕ} {a : ℝ → ℝ} {b q : ℝ → Fin m → ℝ}
    (ha_bdd : BddAbove (a '' Ici 0)) (hb : ∀ t ≥ 0, ∀ k, 0 ≤ b t k)
    (hq : ∀ t ≥ 0, ∀ k, q t k ∈ Icc 0 τ) (hab : ∀ t ≥ 0, σ ≤ a t - ∑ k, b t k) :
    0 < halanayMultiUniformRate α a b q := by
  obtain ⟨lam₀, hlam₀_pos, hchar, _⟩ :=
    exists_pos_lower_bound_halanayMulti_c1 hα0 hα1 hτ hσ ha_bdd hb hq hab
  exact hlam₀_pos.trans_le (le_halanayMultiUniformRate_of_charFun_nonpos hα0 hα1 hlam₀_pos.le
    hb (fun t ht k ↦ (hq t ht k).1) (fun t ht ↦ by linarith [hab t ht]) hchar)
/-- Strict positivity `0 < halanayUniformRate α a b q` under single-delay bounded damping. -/
theorem halanayUniformRate_pos_c1 {α τ σ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hτ : 0 ≤ τ) (hσ : 0 < σ) {a b q : ℝ → ℝ} (ha_bdd : BddAbove (a '' Ici 0))
    (hb : ∀ t ≥ 0, 0 ≤ b t) (hq : ∀ t ≥ 0, q t ∈ Icc 0 τ) (hab : ∀ t ≥ 0, σ ≤ a t - b t) :
    0 < halanayUniformRate α a b q := by
  rw [halanayUniformRate_eq_multi]
  exact halanayMultiUniformRate_pos_c1 hα0 hα1 hτ hσ ha_bdd (fun t ht _ ↦ hb t ht)
    (fun t ht _ ↦ hq t ht) (fun t ht ↦ by simpa using hab t ht)

/-- Uniform positive subsolution rate under the proportional-damping regime: if
$a(t) \ge a_0 > 0$ and $(\sum_{k=1}^m b_k(t)) / a(t) \le p < 1$ with $q_k(t) \in [0, \tau]$, then
there exists $\lambda_0 > 0$ such that `halanayMultiCharFun α (a t) (b t) (q t) lam₀ ≤ 0` and
$\lambda_0 \le \lambda(t)$ for all $t \ge 0$. -/
theorem exists_pos_lower_bound_halanayMulti_c2 {α τ a₀ p : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ha₀ : 0 < a₀) (hp1 : p < 1) {m : ℕ} {a : ℝ → ℝ} {b q : ℝ → Fin m → ℝ}
    (ha : ∀ t ≥ 0, a₀ ≤ a t) (hb : ∀ t ≥ 0, ∀ k, 0 ≤ b t k)
    (hq : ∀ t ≥ 0, ∀ k, q t k ∈ Icc 0 τ) (hba : ∀ t ≥ 0, (∑ k, b t k) / a t ≤ p) :
    ∃ lam₀ > 0, (∀ t ≥ 0, halanayMultiCharFun α (a t) (b t) (q t) lam₀ ≤ 0) ∧
      ∀ t ≥ 0, lam₀ ≤ halanayMultiPointwiseRoot α (a t) (b t) (q t) := by
  let hE : ℝ → ℝ := fun lam ↦ Real.mittagLefflerOne α (-lam * τ ^ α)
  have hhE_cont : Continuous hE :=
    (Real.contDiff_mittagLefflerOne hα0).continuous.comp (continuous_id.neg.mul continuous_const)
  let g₂ : ℝ → ℝ := fun lam ↦ lam + a₀ * (p / hE lam - 1)
  have hg₂_cont : Continuous g₂ :=
    continuous_id.add (continuous_const.mul
      ((continuous_const.div hhE_cont fun _ ↦ mittagLefflerOne_ne_zero hα0 hα1 _).sub
        continuous_const))
  have hg₂_zero : g₂ 0 < 0 := by rw [show g₂ 0 = a₀ * (p - 1) by simp [g₂, hE]]; nlinarith
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    ((hhE_cont.continuousAt.eventually (lt_mem_nhds (by simp [hE, hp1] : p < hE 0))).and
      (hg₂_cont.continuousAt.eventually (gt_mem_nhds hg₂_zero)))
  let lam₀ : ℝ := δ / 2
  have hlam₀_pos : 0 < lam₀ := half_pos hδ_pos
  obtain ⟨hpE, hg₂_neg⟩ := hδ (y := lam₀) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hlam₀_pos]; dsimp only [lam₀]; linarith)
  have hhab : ∀ t ≥ 0, ∑ k, b t k < a t := fun t ht ↦ by
    nlinarith [(div_le_iff₀ (ha₀.trans_le (ha t ht))).mp (hba t ht), ha₀.trans_le (ha t ht)]
  have hchar : ∀ t ≥ 0, halanayMultiCharFun α (a t) (b t) (q t) lam₀ ≤ 0 := fun t ht ↦ by
    have hE_pos : 0 < hE lam₀ := mittagLefflerOne_pos_all hα0 hα1 _
    have hBt : ∑ k, b t k ≤ p * a t := (div_le_iff₀ (ha₀.trans_le (ha t ht))).mp (hba t ht)
    have hp_div : p / hE lam₀ - 1 ≤ 0 := by linarith [(div_lt_one hE_pos).mpr hpE]
    calc halanayMultiCharFun α (a t) (b t) (q t) lam₀
        ≤ lam₀ - a t + (∑ k, b t k) / hE lam₀ :=
          halanayMultiCharFun_le_of_delay_le hα0 hα1 hlam₀_pos.le (a t) (hb t ht) (hq t ht)
      _ ≤ lam₀ - a t + (p * a t) / hE lam₀ := by gcongr
      _ = lam₀ + a t * (p / hE lam₀ - 1) := by ring
      _ ≤ lam₀ + a₀ * (p / hE lam₀ - 1) :=
          add_le_add le_rfl (mul_le_mul_of_nonpos_right (ha t ht) hp_div)
      _ ≤ 0 := hg₂_neg.le
  refine ⟨lam₀, hlam₀_pos, hchar, fun t ht ↦ ?_⟩
  exact (halanayMultiCharFun_le_zero_iff hα0 hα1 (hb t ht) (fun k ↦ (hq t ht k).1)
    (hhab t ht) hlam₀_pos.le).mp (hchar t ht)

/-- Single-delay uniform positive subsolution rate under proportional damping. -/
theorem exists_pos_lower_bound_halanay_c2 {α τ a₀ p : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ha₀ : 0 < a₀) (hp1 : p < 1) {a b q : ℝ → ℝ} (ha : ∀ t ≥ 0, a₀ ≤ a t)
    (hb : ∀ t ≥ 0, 0 ≤ b t) (hq : ∀ t ≥ 0, q t ∈ Icc 0 τ) (hba : ∀ t ≥ 0, b t / a t ≤ p) :
    ∃ lam₀ > 0, (∀ t ≥ 0, halanayCharFun α (a t) (b t) (q t) lam₀ ≤ 0) ∧
      ∀ t ≥ 0, lam₀ ≤ halanayPointwiseRoot α (a t) (b t) (q t) := by
  simpa only [halanayMultiCharFun_fin_one, halanayMultiPointwiseRoot_fin_one] using
    exists_pos_lower_bound_halanayMulti_c2 hα0 hα1 ha₀ hp1 ha
      (b := fun t (_ : Fin 1) ↦ b t) (q := fun t (_ : Fin 1) ↦ q t)
      (fun t ht _ ↦ hb t ht) (fun t ht _ ↦ hq t ht) (fun t ht ↦ by simpa using hba t ht)
/-- Strict positivity `0 < halanayMultiUniformRate α a b q` under proportional damping. -/
theorem halanayMultiUniformRate_pos_c2 {α τ a₀ p : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ha₀ : 0 < a₀) (hp1 : p < 1) {m : ℕ} {a : ℝ → ℝ} {b q : ℝ → Fin m → ℝ}
    (ha : ∀ t ≥ 0, a₀ ≤ a t) (hb : ∀ t ≥ 0, ∀ k, 0 ≤ b t k)
    (hq : ∀ t ≥ 0, ∀ k, q t k ∈ Icc 0 τ) (hba : ∀ t ≥ 0, (∑ k, b t k) / a t ≤ p) :
    0 < halanayMultiUniformRate α a b q := by
  obtain ⟨lam₀, hlam₀_pos, hchar, _⟩ :=
    exists_pos_lower_bound_halanayMulti_c2 hα0 hα1 ha₀ hp1 ha hb hq hba
  have hhab : ∀ t ≥ 0, ∑ k, b t k < a t := fun t ht ↦ by
    nlinarith [(div_le_iff₀ (ha₀.trans_le (ha t ht))).mp (hba t ht), ha₀.trans_le (ha t ht)]
  exact hlam₀_pos.trans_le (le_halanayMultiUniformRate_of_charFun_nonpos hα0 hα1 hlam₀_pos.le
    hb (fun t ht k ↦ (hq t ht k).1) hhab hchar)
/-- Strict positivity `0 < halanayUniformRate α a b q` under single-delay proportional damping. -/
theorem halanayUniformRate_pos_c2 {α τ a₀ p : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ha₀ : 0 < a₀) (hp1 : p < 1) {a b q : ℝ → ℝ}
    (ha : ∀ t ≥ 0, a₀ ≤ a t) (hb : ∀ t ≥ 0, 0 ≤ b t)
    (hq : ∀ t ≥ 0, q t ∈ Icc 0 τ) (hba : ∀ t ≥ 0, b t / a t ≤ p) :
    0 < halanayUniformRate α a b q := by
  rw [halanayUniformRate_eq_multi]
  exact halanayMultiUniformRate_pos_c2 hα0 hα1 ha₀ hp1 ha (fun t ht _ ↦ hb t ht)
    (fun t ht _ ↦ hq t ht) (fun t ht ↦ by simpa using hba t ht)

/-! ### Part 4: Linear Mittag-Leffler Lower Bound and Numerical Estimates -/

/-- Mean-value linear lower bound $1 - \frac{\xi}{\Gamma(\alpha + 1)} \le E_\alpha(-\xi)$ for
$\alpha \in (0, 1]$ and $\xi \ge 0$. -/
theorem one_sub_div_Gamma_le_mittagLefflerOne_neg {α ξ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hξ : 0 ≤ ξ) : 1 - ξ / Real.Gamma (α + 1) ≤ Real.mittagLefflerOne α (-ξ) := by
  rcases hξ.eq_or_lt with rfl | hξpos
  · simp
  · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (Real.mittagLefflerOne α)
      (fun x ↦ (1 / α) * Real.mittagLeffler α α x) (by linarith : -ξ < 0)
      (Real.contDiff_mittagLefflerOne hα0).continuous.continuousOn
      (fun x _ ↦ hasDerivAt_mittagLefflerOne_eq hα0 x)
    rw [Real.mittagLefflerOne_zero, sub_neg_eq_add, zero_add] at hc_eq
    have hc_le : (1 / α) * Real.mittagLeffler α α c ≤ 1 / Real.Gamma (α + 1) := by
      have hml : Real.mittagLeffler α α c ≤ (Real.Gamma α)⁻¹ := by
        rw [show c = -(-c) by ring]
        exact Real.mittagLeffler_neg_le_inv_Gamma hα0 hα1 le_rfl (by linarith [hc_mem.2])
      calc (1 / α) * Real.mittagLeffler α α c ≤ (1 / α) * (Real.Gamma α)⁻¹ :=
            mul_le_mul_of_nonneg_left hml (by positivity)
        _ = 1 / Real.Gamma (α + 1) := by
            rw [Real.Gamma_add_one hα0.ne']
            field_simp [hα0.ne', (Real.Gamma_pos_of_pos hα0).ne']
    rw [hc_eq, div_le_iff₀ hξpos, one_div_mul_eq_div] at hc_le; linarith

/-- Affine convexity lower bound $\frac{3}{10} + \frac{7}{10}\alpha \le \Gamma(\alpha + 1)$ for
$\alpha \in [0, 1]$, obtained from Bohr–Mollerup convexity of $\Gamma$ across $\alpha + 1$, $2$,
and $5 / 2$. -/
theorem add_mul_le_Gamma_add_one {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (3 : ℝ) / 10 + (7 : ℝ) / 10 * α ≤ Real.Gamma (α + 1) := by
  have hd : 0 < 3 - 2 * α := by linarith
  have hconv := Real.convexOn_Gamma.2 (mem_Ioi.mpr (by linarith : (0 : ℝ) < α + 1))
    (mem_Ioi.mpr (by norm_num : (0 : ℝ) < 5 / 2)) (div_nonneg zero_le_one hd.le)
    (div_nonneg (by linarith : 0 ≤ 2 - 2 * α) hd.le) (by field_simp [hd.ne']; ring)
  have hcomb : 1 / (3 - 2 * α) * (α + 1) + (2 - 2 * α) / (3 - 2 * α) * (5 / 2) = 2 := by
    field_simp [hd.ne']; ring
  have hG2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
      one_mul]
  have hG52 : Real.Gamma (5 / 2) = 3 / 4 * Real.sqrt Real.pi := by
    rw [show (5 / 2 : ℝ) = (3 / 2 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num : (3 / 2 : ℝ) ≠ 0),
      show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]; ring
  simp only [smul_eq_mul, hcomb, hG2, hG52] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv hd.le
  have hrhs : (3 - 2 * α) * (1 / (3 - 2 * α) * Real.Gamma (α + 1) +
        (2 - 2 * α) / (3 - 2 * α) * (3 / 4 * Real.sqrt Real.pi)) =
      Real.Gamma (α + 1) + (2 - 2 * α) * (3 / 4 * Real.sqrt Real.pi) := by field_simp [hd.ne']
  have hsqrt : Real.sqrt Real.pi < 9 / 5 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith [Real.pi_lt_d2])
  have hprod : (2 - 2 * α) * (3 / 4 * Real.sqrt Real.pi) ≤ (2 - 2 * α) * (27 / 20) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

/-- Numerical Mittag-Leffler lower bound $0.8 < E_{0.45}(-0.075 \times 2^{0.45})$. -/
theorem mittagLefflerOne_ex1_gt :
    (0.8 : ℝ) < Real.mittagLefflerOne 0.45 (-0.075 * (2 : ℝ) ^ (0.45 : ℝ)) := by
  have h2_le : (2 : ℝ) ^ (0.45 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  have hsqrt2 : Real.sqrt 2 < 1.42 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hξ_lt : 0.075 * (2 : ℝ) ^ (0.45 : ℝ) < 0.1065 := by linarith
  have hξ_nn : 0 ≤ 0.075 * (2 : ℝ) ^ (0.45 : ℝ) := by positivity
  have hG : (0.615 : ℝ) ≤ Real.Gamma (0.45 + 1) := by
    linarith [add_mul_le_Gamma_add_one (α := 0.45) (by norm_num) (by norm_num)]
  have hdiv : (0.075 * (2 : ℝ) ^ (0.45 : ℝ)) / Real.Gamma (0.45 + 1) < 0.2 := by
    calc (0.075 * (2 : ℝ) ^ (0.45 : ℝ)) / Real.Gamma (0.45 + 1)
        ≤ (0.075 * (2 : ℝ) ^ (0.45 : ℝ)) / 0.615 :=
          div_le_div_of_nonneg_left hξ_nn (by norm_num) hG
      _ < 0.1065 / 0.615 := by gcongr
      _ < 0.2 := by norm_num
  have hmvt := one_sub_div_Gamma_le_mittagLefflerOne_neg (α := 0.45)
    (ξ := 0.075 * (2 : ℝ) ^ (0.45 : ℝ)) (by norm_num) (by norm_num) hξ_nn
  rw [show (-0.075 : ℝ) * (2 : ℝ) ^ (0.45 : ℝ) = -(0.075 * (2 : ℝ) ^ (0.45 : ℝ)) by ring]
  linarith

/-- Numerical Mittag-Leffler lower bound $0.97 < E_{0.75}(-0.02)$. -/
theorem mittagLefflerOne_ex2_gt : (0.97 : ℝ) < Real.mittagLefflerOne 0.75 (-0.02) := by
  have hG : (0.825 : ℝ) ≤ Real.Gamma (0.75 + 1) := by
    linarith [add_mul_le_Gamma_add_one (α := 0.75) (by norm_num) (by norm_num)]
  have hdiv : (0.02 : ℝ) / Real.Gamma (0.75 + 1) < 0.03 := by
    calc (0.02 : ℝ) / Real.Gamma (0.75 + 1)
        ≤ 0.02 / 0.825 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hG
      _ < 0.03 := by norm_num
  linarith [one_sub_div_Gamma_le_mittagLefflerOne_neg (α := 0.75) (ξ := 0.02)
    (by norm_num) (by norm_num) (by norm_num)]

/-- Numerical Mittag-Leffler lower bound $0.8 < E_{0.65}(-0.05 \times 2^{0.65})$. -/
theorem mittagLefflerOne_ex3_gt :
    (0.8 : ℝ) < Real.mittagLefflerOne 0.65 (-0.05 * (2 : ℝ) ^ (0.65 : ℝ)) := by
  have h2_le : (2 : ℝ) ^ (0.65 : ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (0.65 : ℝ) ≤ 1)
  have hξ_le : 0.05 * (2 : ℝ) ^ (0.65 : ℝ) ≤ 0.1 := by linarith
  have hξ_nn : 0 ≤ 0.05 * (2 : ℝ) ^ (0.65 : ℝ) := by positivity
  have hG : (0.755 : ℝ) ≤ Real.Gamma (0.65 + 1) := by
    linarith [add_mul_le_Gamma_add_one (α := 0.65) (by norm_num) (by norm_num)]
  have hdiv : (0.05 * (2 : ℝ) ^ (0.65 : ℝ)) / Real.Gamma (0.65 + 1) < 0.2 := by
    calc (0.05 * (2 : ℝ) ^ (0.65 : ℝ)) / Real.Gamma (0.65 + 1)
        ≤ 0.1 / 0.755 := div_le_div₀ (by norm_num) hξ_le (by norm_num) hG
      _ < 0.2 := by norm_num
  have hmvt := one_sub_div_Gamma_le_mittagLefflerOne_neg (α := 0.65)
    (ξ := 0.05 * (2 : ℝ) ^ (0.65 : ℝ)) (by norm_num) (by norm_num) hξ_nn
  rw [show (-0.05 : ℝ) * (2 : ℝ) ^ (0.65 : ℝ) = -(0.05 * (2 : ℝ) ^ (0.65 : ℝ)) by ring]
  linarith

end Papers.arxiv_2410_09370
