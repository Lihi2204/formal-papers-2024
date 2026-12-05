module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Juan Luis González-Santander, Giorgio Spada,
Francesco Mainardi, and Alexander Apelblat, "Calculation of the Relaxation Modulus in the Andrade
Model by Using the Laplace Transform", arXiv:2408.06369 (v1, 2024),
https://arxiv.org/abs/2408.06369 (DOI: 10.3390/fractalfract8080439; Fractal and Fractional 8.8
(2024): 439). Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Asymptotics.KaramataInverse
public import Papers.arxiv_2408_06369.TauberianTheorem

import PaperLib.Analysis.Asymptotics.Tauberian.PolynomialSqueeze
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Zero-Side Karamata Laplace Tauberian Theorems ($s \to +\infty \implies t \to 0^+$)

Formalizes the small-time ($s \to +\infty \implies t \to 0^+$) Hardy–Littlewood–Karamata and
monotone-density Tauberian theorems required for Section 4.2 (`\label{G_a(t)_inv}`,
`\label{G_a(t)_t->0}`, lines 807–818) of González-Santander, Spada, Mainardi, and Apelblat
(`arXiv:2408.06369v1`):

1. From `realLaplaceTransform f s ~[atTop] C * s ^ (-ρ)` ($C > 0$, $\rho > 0$) with $f \ge 0$ on
   $(0, a]$ and $\mathrm{e}^{-s_0 t} f(t) \in L^1(0, \infty)$, Karamata's vanishing-at-zero
   polynomial squeeze (`exists_polynomial_le_exp_step_div`, `exists_polynomial_ge_exp_step_div`)
   yields $\int_0^x f(t)\,dt \sim \frac{C}{\Gamma(\rho + 1)} x^\rho$ as $x \to 0^+$.
2. Applying `IsSlowlyVaryingAtZero.isEquivalent_of_integral_zero_isEquivalent_of_monotone` when
   $f$ is additionally monotone or antitone on $(0, a)$ yields
   $f(t) \sim \frac{C}{\Gamma(\rho)} t^{\rho - 1}$ as $t \to 0^+$.
3. Subtracting the leading $c_0 / s$ term when $\mathcal{L}[G](s) - (c_0 / s - c_1 s^{-\rho_1})
   = o(s^{-\rho_1})$ as $s \to +\infty$ ($\rho_1 > 1$, $c_0, c_1 > 0$) for nonnegative antitone
   $G$ on $(0, a)$ yields $G(t) \to c_0$ and
   $c_0 - G(t) \sim \frac{c_1}{\Gamma(\rho_1)} t^{\rho_1 - 1}$ as $t \to 0^+$.

## Main declarations

- `isEquivalent_nhdsGT_of_realLaplaceTransform_atTop_of_monotone`: direct Karamata Tauberian
  theorem as $s \to +\infty \implies t \to 0^+$.
- `tendsto_and_isEquivalent_sub_nhdsGT_of_realLaplaceTransform_atTop_of_antitone`: subtracted
  second-order Tauberian theorem as $s \to +\infty \implies t \to 0^+$ for antitone functions.

## Source correspondence

In `ANDRADE_ARXIV.tex`:
- Section 4 & Section 4.2 (`\label{Theorem_s->inf}`, `\label{G_a(t)_inv}`, `\label{G_a(t)_t->0}`,
  lines 617–659, 807–818):
  `isEquivalent_nhdsGT_of_realLaplaceTransform_atTop_of_monotone`,
  `tendsto_and_isEquivalent_sub_nhdsGT_of_realLaplaceTransform_atTop_of_antitone`.

## Formalization notes

None (uses standard nonnegativity and monotonicity side conditions in the Karamata Tauberian
direction $s \to +\infty \implies t \to 0^+$).
-/

public section

namespace Papers.arxiv_2408_06369

open Asymptotics Filter MeasureTheory Set
open scoped Topology

private lemma integrableOn_exp_neg_mul_of_le' {r : ℝ → ℝ} {s₀ s : ℝ} (hss₀ : s₀ ≤ s)
    (hint : IntegrableOn (fun t ↦ Real.exp (-s₀ * t) * r t) (Ioi 0)) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * r t) (Ioi 0) := by
  have hmeas : AEStronglyMeasurable (fun t ↦ Real.exp (-(s - s₀) * t) *
      (Real.exp (-s₀ * t) * r t)) (volume.restrict (Ioi 0)) :=
    ((continuous_const.mul continuous_id).rexp.aestronglyMeasurable).mul hint.aestronglyMeasurable
  have h1 : IntegrableOn (fun t ↦ Real.exp (-(s - s₀) * t) * (Real.exp (-s₀ * t) * r t)) (Ioi 0) :=
    hint.norm.mono' hmeas <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))
  refine h1.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [← mul_assoc, ← Real.exp_add]
  congr 1; ring_nf

private lemma laplace_poly_expand_atTop {f : ℝ → ℝ} (P : Polynomial ℝ) (s t : ℝ) :
    Real.exp (-s * t) * P.eval (Real.exp (-s * t)) * f t =
      ∑ j ∈ Finset.range (P.natDegree + 1),
        P.coeff j * (Real.exp (-(((j + 1 : ℕ) : ℝ) * s) * t) * f t) := by
  rw [P.eval_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Real.exp_nat_mul]
  have hexp : Real.exp (-s * t) * Real.exp (j * (-s * t)) =
      Real.exp (-(((j + 1 : ℕ) : ℝ) * s) * t) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  calc Real.exp (-s * t) * (P.coeff j * Real.exp (j * (-s * t))) * f t
      = P.coeff j * ((Real.exp (-s * t) * Real.exp (j * (-s * t))) * f t) := by ring
    _ = P.coeff j * (Real.exp (-(((j + 1 : ℕ) : ℝ) * s) * t) * f t) := by rw [hexp]

private lemma integrableOn_laplace_poly_mul_Ioc {f : ℝ → ℝ} {a s₀ s : ℝ}
    (hint : IntegrableOn (fun t ↦ Real.exp (-s₀ * t) * f t) (Ioi 0))
    (hss₀ : s₀ ≤ s) (hs0 : 0 ≤ s) (P : Polynomial ℝ) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * P.eval (Real.exp (-s * t)) * f t) (Ioc 0 a) := by
  have hsum : IntegrableOn (fun t ↦ ∑ j ∈ Finset.range (P.natDegree + 1),
      P.coeff j * (Real.exp (-(((j + 1 : ℕ) : ℝ) * s) * t) * f t)) (Ioi 0) :=
    integrable_finsetSum _ fun j _ ↦ by
      have hj1 : (1 : ℝ) ≤ (j + 1 : ℕ) := by exact_mod_cast Nat.succ_pos j
      have hjs : s₀ ≤ ((j + 1 : ℕ) : ℝ) * s := by nlinarith
      exact (integrableOn_exp_neg_mul_of_le' hjs hint).const_mul _
  exact (hsum.congr_fun (fun t _ ↦ (laplace_poly_expand_atTop P s t).symm)
    measurableSet_Ioi).mono_set Ioc_subset_Ioi_self

private lemma tendsto_laplace_poly_atTop {f : ℝ → ℝ} {ρ C s₀ : ℝ}
    (hint : IntegrableOn (fun t ↦ Real.exp (-s₀ * t) * f t) (Ioi 0))
    (hlap : Tendsto (fun s : ℝ ↦ LaplaceTransform.realLaplaceTransform f s / s ^ (-ρ))
      atTop (𝓝 C))
    (P : Polynomial ℝ) :
    Tendsto (fun s : ℝ ↦
      (∫ t in Ioi 0, Real.exp (-s * t) * P.eval (Real.exp (-s * t)) * f t) / s ^ (-ρ))
      atTop (𝓝 (C * P.sum fun j c ↦ c * ((j + 1 : ℕ) : ℝ) ^ (-ρ))) := by
  rw [P.sum_over_range (f := fun j c ↦ c * ((j + 1 : ℕ) : ℝ) ^ (-ρ))
    (fun j ↦ zero_mul (((j + 1 : ℕ) : ℝ) ^ (-ρ)))]
  have hterm : ∀ j : ℕ, Tendsto (fun s : ℝ ↦
      P.coeff j * (LaplaceTransform.realLaplaceTransform f (((j + 1 : ℕ) : ℝ) * s) /
        s ^ (-ρ))) atTop (𝓝 (P.coeff j * (C * ((j + 1 : ℕ) : ℝ) ^ (-ρ)))) := fun j ↦ by
    let c : ℝ := (j + 1 : ℕ)
    have hc : 0 < c := by positivity
    have hcomp := (hlap.comp (tendsto_id.const_mul_atTop hc)).mul_const (c ^ (-ρ))
    refine (hcomp.const_mul (P.coeff j)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    dsimp only [Function.comp_apply, id_eq]
    rw [Real.mul_rpow hc.le hs.le]
    dsimp only [c]
    field_simp [(Real.rpow_pos_of_pos hc (-ρ)).ne', (Real.rpow_pos_of_pos hs (-ρ)).ne']
  have hsum := tendsto_finsetSum (Finset.range (P.natDegree + 1)) fun j _ ↦ hterm j
  rw [show (∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * (C * ((j + 1 : ℕ) : ℝ) ^ (-ρ))) =
      C * ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * ((j + 1 : ℕ) : ℝ) ^ (-ρ) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 s₀)] with s hs
  have hss₀ : s₀ ≤ s := (le_max_right 0 s₀).trans hs.le
  have hs0 : 0 < s := (le_max_left 0 s₀).trans_lt hs
  have hint_j : ∀ j : ℕ, IntegrableOn (fun t ↦
      P.coeff j * (Real.exp (-(((j + 1 : ℕ) : ℝ) * s) * t) * f t)) (Ioi 0) := fun j ↦ by
    have hj1 : (1 : ℝ) ≤ (j + 1 : ℕ) := by exact_mod_cast Nat.succ_pos j
    have hjs : s₀ ≤ ((j + 1 : ℕ) : ℝ) * s := by nlinarith
    exact (integrableOn_exp_neg_mul_of_le' hjs hint).const_mul (P.coeff j)
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ laplace_poly_expand_atTop P s t),
    integral_finsetSum _ (fun j _ ↦ hint_j j), Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, LaplaceTransform.realLaplaceTransform_def, mul_div_assoc]

private lemma exp_step_div_eq_indicator_zero {f : ℝ → ℝ} {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    (if Real.exp (-1) ≤ Real.exp (-x⁻¹ * t) then (1 : ℝ) else 0) * f t =
      (Ioc (0 : ℝ) x).indicator f t := by
  have hiff : Real.exp (-1) ≤ Real.exp (-x⁻¹ * t) ↔ t ≤ x := by
    rw [Real.exp_le_exp]
    constructor <;> intro h
    · exact (div_le_one hx).mp (by rw [← inv_mul_eq_div]; linarith)
    · rw [← div_le_one hx, ← inv_mul_eq_div] at h; linarith
  by_cases htx : t ≤ x
  · rw [ite_eq_left_iff.mpr (fun hno ↦ absurd (hiff.mpr htx) hno), one_mul]
    exact (indicator_of_mem (⟨ht, htx⟩ : t ∈ Ioc 0 x) f).symm
  · rw [ite_eq_right_iff.mpr (fun hyes ↦ absurd (hiff.mp hyes) htx), zero_mul]
    exact (indicator_of_notMem (fun (h : t ∈ Ioc 0 x) ↦ htx h.2) f).symm

private lemma tendsto_integral_zero_div_of_laplace_atTop {f : ℝ → ℝ} {a ρ C s₀ : ℝ}
    (ha : 0 < a) (hρ : 0 < ρ) (hf0 : ∀ t ∈ Ioc (0 : ℝ) a, 0 ≤ f t)
    (hf_int : IntegrableOn f (Ioc 0 a))
    (hint : IntegrableOn (fun t ↦ Real.exp (-s₀ * t) * f t) (Ioi 0))
    (hlap : LaplaceTransform.realLaplaceTransform f ~[atTop] fun s ↦ C * s ^ (-ρ)) (hC : 0 < C) :
    (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, f t) ~[𝓝[>] 0]
      fun x ↦ (C / Real.Gamma (ρ + 1)) * x ^ ρ := by
  have hlim_lap : Tendsto (fun s : ℝ ↦ LaplaceTransform.realLaplaceTransform f s / s ^ (-ρ))
      atTop (𝓝 C) := by
    have h1 := ((isEquivalent_iff_tendsto_one (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      exact mul_ne_zero hC.ne' (Real.rpow_pos_of_pos hs _).ne')).mp hlap).const_mul C
    rw [mul_one] at h1
    exact h1.congr fun s ↦ by dsimp only [Pi.div_apply]; field_simp [hC.ne']
  have hΓ : 0 < Real.Gamma (ρ + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h_quot : Tendsto (fun x : ℝ ↦ (∫ t in (0 : ℝ)..x, f t) / x ^ ρ)
      (𝓝[>] 0) (𝓝 (C / Real.Gamma (ρ + 1))) := by
    let M : ℝ := ∫ t in Ioi a, ‖Real.exp (-s₀ * t) * f t‖
    have hM_nn : 0 ≤ M := setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _
    have h_step_int : ∀ x ∈ Ioc (0 : ℝ) a,
        IntegrableOn (fun t ↦ (if Real.exp (-1) ≤ Real.exp (-x⁻¹ * t) then (1 : ℝ) else 0) * f t)
          (Ioc 0 a) := fun x hx ↦ by
      have hind : IntegrableOn ((Ioc (0 : ℝ) x).indicator f) (Ioc 0 a) := by
        rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc]
        change IntegrableOn f (Ioc 0 x) (volume.restrict (Ioc 0 a))
        rw [IntegrableOn, Measure.restrict_restrict measurableSet_Ioc,
          inter_eq_left.mpr (Ioc_subset_Ioc_right hx.2)]
        exact hf_int.mono_set (Ioc_subset_Ioc_right hx.2)
      exact hind.congr_fun (fun t ht ↦ (exp_step_div_eq_indicator_zero hx.1 ht.1).symm)
        measurableSet_Ioc
    have h_step_eq : ∀ x ∈ Ioc (0 : ℝ) a, ∫ t in (0 : ℝ)..x, f t =
        ∫ t in Ioc 0 a, (if Real.exp (-1) ≤ Real.exp (-x⁻¹ * t) then (1 : ℝ) else 0) * f t :=
      fun x hx ↦ by
        rw [intervalIntegral.integral_of_le hx.1.le, setIntegral_congr_fun measurableSet_Ioc
            (fun t ht ↦ exp_step_div_eq_indicator_zero hx.1 ht.1),
          setIntegral_indicator measurableSet_Ioc,
          inter_eq_right.mpr (Ioc_subset_Ioc_right hx.2)]
    have h_tail_poly : ∀ P : Polynomial ℝ,
        Tendsto (fun s : ℝ ↦
          (∫ t in Ioi a, Real.exp (-s * t) * P.eval (Real.exp (-s * t)) * f t) / s ^ (-ρ))
          atTop (𝓝 0) := fun P ↦ by
      let B : ℝ := ∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j|
      have h_bd : ∀ᶠ s in atTop,
          ‖(∫ t in Ioi a, Real.exp (-s * t) * P.eval (Real.exp (-s * t)) * f t) / s ^ (-ρ)‖ ≤
            B * M * Real.exp (s₀ * a) * (s ^ ρ * Real.exp (-a * s)) := by
        filter_upwards [eventually_gt_atTop (max 0 s₀)] with s hs
        have hs0 : 0 < s := (le_max_left 0 s₀).trans_lt hs
        have hss₀ : s₀ ≤ s := (le_max_right 0 s₀).trans hs.le
        have hP_bd : ∀ t > (0 : ℝ), |P.eval (Real.exp (-s * t))| ≤ B := fun t ht ↦ by
          rw [P.eval_eq_sum_range]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
          exact mul_le_of_le_one_right (abs_nonneg _)
            (pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by nlinarith)))
        have hs_int : IntegrableOn
            (fun t ↦ Real.exp (-s * t) * P.eval (Real.exp (-s * t)) * f t) (Ioi a) := by
          have hsum : IntegrableOn (fun t ↦ ∑ j ∈ Finset.range (P.natDegree + 1),
              P.coeff j * (Real.exp (-(((j + 1 : ℕ) : ℝ) * s) * t) * f t)) (Ioi a) :=
            integrable_finsetSum _ fun j _ ↦ by
              have hj1 : (1 : ℝ) ≤ (j + 1 : ℕ) := by exact_mod_cast Nat.succ_pos j
              exact ((integrableOn_exp_neg_mul_of_le' (by nlinarith) hint).mono_set
                (Ioi_subset_Ioi ha.le)).const_mul _
          exact hsum.congr_fun (fun t _ ↦ (laplace_poly_expand_atTop P s t).symm) measurableSet_Ioi
        have hdom_bd : ‖∫ t in Ioi a, Real.exp (-s * t) * P.eval (Real.exp (-s * t)) * f t‖ ≤
            B * Real.exp (-(s - s₀) * a) * M := by
          have hdom : IntegrableOn
              (fun t ↦ (B * Real.exp (-(s - s₀) * a)) * ‖Real.exp (-s₀ * t) * f t‖) (Ioi a) :=
            (hint.mono_set (Ioi_subset_Ioi ha.le)).norm.const_mul _
          rw [← integral_const_mul]
          refine (norm_integral_le_integral_norm _).trans
            (setIntegral_mono_on hs_int.norm hdom measurableSet_Ioi fun t (ht : a < t) ↦ ?_)
          have ht0 : 0 < t := ha.trans ht
          have hexp_s : Real.exp (-s * t) * P.eval (Real.exp (-s * t)) * f t =
              P.eval (Real.exp (-s * t)) * Real.exp (-(s - s₀) * t) *
                (Real.exp (-s₀ * t) * f t) := by
            have hmul : Real.exp (-(s - s₀) * t) * Real.exp (-s₀ * t) = Real.exp (-s * t) := by
              rw [← Real.exp_add]; congr 1; ring
            calc Real.exp (-s * t) * P.eval (Real.exp (-s * t)) * f t
                = P.eval (Real.exp (-s * t)) * (Real.exp (-s * t) * f t) := by ring
              _ = P.eval (Real.exp (-s * t)) *
                    (Real.exp (-(s - s₀) * t) * Real.exp (-s₀ * t) * f t) := by rw [hmul]
              _ = P.eval (Real.exp (-s * t)) * Real.exp (-(s - s₀) * t) *
                    (Real.exp (-s₀ * t) * f t) := by ring
          rw [hexp_s, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _)]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact mul_le_mul (hP_bd t ht0) (Real.exp_le_exp.mpr (by nlinarith))
            (Real.exp_pos _).le (by dsimp only [B]; positivity)
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hs0 (-ρ))]
        have hdiv := div_le_div_of_nonneg_right hdom_bd (Real.rpow_pos_of_pos hs0 (-ρ)).le
        refine hdiv.trans_eq ?_
        have hexp_eq : Real.exp (-(s - s₀) * a) = Real.exp (s₀ * a) * Real.exp (-a * s) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp_eq, Real.rpow_neg hs0.le, div_inv_eq_mul]; ring
      have h_lim_zero : Tendsto
          (fun s : ℝ ↦ B * M * Real.exp (s₀ * a) * (s ^ ρ * Real.exp (-a * s))) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ρ a ha).const_mul
            (B * M * Real.exp (s₀ * a))
      exact squeeze_zero_norm' h_bd h_lim_zero
    have h_Ioc_lim : ∀ P : Polynomial ℝ,
        Tendsto (fun x : ℝ ↦
          (∫ t in Ioc 0 a, Real.exp (-x⁻¹ * t) * P.eval (Real.exp (-x⁻¹ * t)) * f t) / x ^ ρ)
          (𝓝[>] 0) (𝓝 (C * P.sum fun j c ↦ c * ((j + 1 : ℕ) : ℝ) ^ (-ρ))) := fun P ↦ by
      have hP_lim := (tendsto_laplace_poly_atTop hint hlim_lap P).comp tendsto_inv_nhdsGT_zero
      have h_tail_lim := (h_tail_poly P).comp tendsto_inv_nhdsGT_zero
      have hsub := hP_lim.sub h_tail_lim
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [self_mem_nhdsWithin, tendsto_inv_nhdsGT_zero.eventually
        (eventually_gt_atTop (max 0 s₀))] with x hx hxs
      dsimp only [Function.comp_apply]
      have hx0 : 0 < x := hx
      have hxs0 : s₀ ≤ x⁻¹ := (le_max_right 0 s₀).trans hxs.le
      have hx_inv_nn : 0 ≤ x⁻¹ := (inv_pos.mpr hx0).le
      have hint_full : IntegrableOn
          (fun t ↦ Real.exp (-x⁻¹ * t) * P.eval (Real.exp (-x⁻¹ * t)) * f t) (Ioi 0) := by
        have hsum : IntegrableOn (fun t ↦ ∑ j ∈ Finset.range (P.natDegree + 1),
            P.coeff j * (Real.exp (-(((j + 1 : ℕ) : ℝ) * x⁻¹) * t) * f t)) (Ioi 0) :=
          integrable_finsetSum _ fun j _ ↦ by
            have hj1 : (1 : ℝ) ≤ (j + 1 : ℕ) := by exact_mod_cast Nat.succ_pos j
            have hmul : x⁻¹ ≤ ((j + 1 : ℕ) : ℝ) * x⁻¹ := le_mul_of_one_le_left hx_inv_nn hj1
            exact (integrableOn_exp_neg_mul_of_le' (hxs0.trans hmul) hint).const_mul _
        exact hsum.congr_fun (fun t _ ↦ (laplace_poly_expand_atTop P x⁻¹ t).symm) measurableSet_Ioi
      rw [← Ioc_union_Ioi_eq_Ioi ha.le, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
        measurableSet_Ioi (hint_full.mono_set Ioc_subset_Ioi_self)
        (hint_full.mono_set (Ioi_subset_Ioi ha.le)),
        Real.inv_rpow hx.le, Real.rpow_neg hx.le, inv_inv, add_div, add_sub_cancel_right]
    refine tendsto_order.mpr ⟨fun l hl ↦ ?_, fun u hu ↦ ?_⟩
    · rcases lt_or_ge l 0 with hl0 | hl0
      · filter_upwards [Ioc_mem_nhdsGT ha] with x hx
        rw [intervalIntegral.integral_of_le hx.1.le]
        exact hl0.trans_le (div_nonneg (setIntegral_nonneg measurableSet_Ioc fun t ht ↦
          hf0 t ⟨ht.1, ht.2.trans hx.2⟩) (Real.rpow_pos_of_pos hx.1 ρ).le)
      · let η : ℝ := (C / Real.Gamma (ρ + 1) - l) / (2 * C)
        have hη : 0 < η := div_pos (sub_pos.mpr hl) (by positivity)
        obtain ⟨P, hP_le, hP_sum⟩ := exists_polynomial_le_exp_step_div hρ.le hη
        have h_target_gt : l < C * (P.sum fun j c ↦ c * ((j + 1 : ℕ) : ℝ) ^ (-ρ)) := by
          have h1 := mul_le_mul_of_nonneg_left hP_sum hC.le
          have h2 : C * ((Real.Gamma (ρ + 1))⁻¹ - η) = (l + C / Real.Gamma (ρ + 1)) / 2 := by
            dsimp only [η]; rw [mul_sub, ← div_eq_mul_inv]; field_simp [hC.ne']; ring
          linarith
        filter_upwards [Ioc_mem_nhdsGT ha,
          tendsto_inv_nhdsGT_zero.eventually (eventually_gt_atTop (max 0 s₀)),
          (h_Ioc_lim P).eventually (lt_mem_nhds h_target_gt)] with x hx hxs hTP
        refine hTP.trans_le (div_le_div_of_nonneg_right ?_ (Real.rpow_pos_of_pos hx.1 ρ).le)
        rw [h_step_eq x hx]
        refine setIntegral_mono_on
          (integrableOn_laplace_poly_mul_Ioc hint ((le_max_right 0 s₀).trans hxs.le)
            (inv_pos.mpr hx.1).le P)
          (h_step_int x hx) measurableSet_Ioc fun t ht ↦ ?_
        have hle := hP_le (Real.exp (-x⁻¹ * t)) ⟨Real.exp_nonneg _,
          Real.exp_le_one_iff.mpr (by nlinarith [inv_pos.mpr hx.1, ht.1])⟩
        exact mul_le_mul_of_nonneg_right hle (hf0 t ht)
    · let η : ℝ := (u - C / Real.Gamma (ρ + 1)) / (2 * C)
      have hη : 0 < η := div_pos (sub_pos.mpr hu) (by positivity)
      obtain ⟨P, hP_ge, hP_sum⟩ := exists_polynomial_ge_exp_step_div hρ.le hη
      have h_target_lt : C * (P.sum fun j c ↦ c * ((j + 1 : ℕ) : ℝ) ^ (-ρ)) < u := by
        have h1 := mul_le_mul_of_nonneg_left hP_sum hC.le
        have h2 : C * ((Real.Gamma (ρ + 1))⁻¹ + η) = (u + C / Real.Gamma (ρ + 1)) / 2 := by
          dsimp only [η]; rw [mul_add, ← div_eq_mul_inv]; field_simp [hC.ne']; ring
        linarith
      filter_upwards [Ioc_mem_nhdsGT ha,
        tendsto_inv_nhdsGT_zero.eventually (eventually_gt_atTop (max 0 s₀)),
        (h_Ioc_lim P).eventually (gt_mem_nhds h_target_lt)] with x hx hxs hTP
      refine (div_le_div_of_nonneg_right ?_ (Real.rpow_pos_of_pos hx.1 ρ).le).trans_lt hTP
      rw [h_step_eq x hx]
      refine setIntegral_mono_on (h_step_int x hx)
        (integrableOn_laplace_poly_mul_Ioc hint ((le_max_right 0 s₀).trans hxs.le)
          (inv_pos.mpr hx.1).le P)
        measurableSet_Ioc fun t ht ↦ ?_
      have hge := hP_ge (Real.exp (-x⁻¹ * t)) ⟨Real.exp_nonneg _,
        Real.exp_le_one_iff.mpr (by nlinarith [inv_pos.mpr hx.1, ht.1])⟩
      exact mul_le_mul_of_nonneg_right hge (hf0 t ht)
  refine isEquivalent_of_tendsto_one ?_
  have h1 := h_quot.div_const (C / Real.Gamma (ρ + 1))
  rw [div_self (div_pos hC hΓ).ne'] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  dsimp only [Pi.div_apply]
  field_simp [hC.ne', hΓ.ne', (Real.rpow_pos_of_pos hx ρ).ne']

/-- Repaired zero-side Karamata Laplace Tauberian Theorem ($s \to +\infty \implies t \to 0^+$)
for locally monotone/antitone functions: if $f$ is nonnegative and integrable on $(0, a]$ ($a > 0$),
monotone or antitone on $(0, a)$, exponentially integrable on $(0, \infty)$ at $s_0$, and
$\mathcal{L}_{\mathbb{R}}\{f\}(s) \sim C s^{-\rho}$ as $s \to +\infty$ ($C > 0$, $\rho > 0$), then
$f(t) \sim \frac{C}{\Gamma(\rho)} t^{\rho - 1}$ as $t \to 0^+$. -/
theorem isEquivalent_nhdsGT_of_realLaplaceTransform_atTop_of_monotone {f : ℝ → ℝ}
    {a ρ C s₀ : ℝ} (ha : 0 < a) (hρ : 0 < ρ) (hC : 0 < C)
    (hf0 : ∀ t ∈ Ioc (0 : ℝ) a, 0 ≤ f t)
    (hmono : MonotoneOn f (Ioo 0 a) ∨ AntitoneOn f (Ioo 0 a))
    (hf_int : IntegrableOn f (Ioc 0 a))
    (hint : IntegrableOn (fun t ↦ Real.exp (-s₀ * t) * f t) (Ioi 0))
    (hlap : LaplaceTransform.realLaplaceTransform f ~[atTop] fun s ↦ C * s ^ (-ρ)) :
    f ~[𝓝[>] 0] fun t ↦ (C / Real.Gamma ρ) * t ^ (ρ - 1) := by
  have hL : IsSlowlyVaryingAtZero (fun _ : ℝ ↦ (1 : ℝ)) := isSlowlyVaryingAtZero_const zero_lt_one
  have hint_eq : (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, f t) ~[𝓝[>] 0]
      fun x ↦ (C / Real.Gamma (ρ + 1)) * x ^ ρ * 1 :=
    (tendsto_integral_zero_div_of_laplace_atTop ha hρ hf0 hf_int hint hlap hC).trans
      (EventuallyEq.isEquivalent (Eventually.of_forall fun x ↦ by ring))
  have hΓ : 0 < Real.Gamma (ρ + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hd := hL.isEquivalent_of_integral_zero_isEquivalent_of_monotone ha
    (div_pos hC hΓ) hρ hmono hf_int hint_eq
  refine hd.trans (EventuallyEq.isEquivalent (Eventually.of_forall fun t ↦ ?_))
  have hγ : Real.Gamma (ρ + 1) = ρ * Real.Gamma ρ := Real.Gamma_add_one hρ.ne'
  dsimp only
  rw [mul_one, hγ]
  field_simp [hρ.ne', (Real.Gamma_pos_of_pos hρ).ne']

/-- Repaired second-order zero-side Tauberian Theorem ($s \to +\infty \implies t \to 0^+$) for
nonnegative antitone functions: if $G$ is nonnegative and integrable on $(0, a]$ ($a > 0$), antitone
on $(0, a)$, exponentially integrable on $(0, \infty)$ at $s_0$, and
$\mathcal{L}_{\mathbb{R}}\{G\}(s) - \bigl(\frac{c_0}{s} - c_1 s^{-\rho_1}\bigr) = o(s^{-\rho_1})$
as $s \to +\infty$ with $c_0, c_1 > 0$ and $\rho_1 > 1$, then $\lim_{t \to 0^+} G(t) = c_0$ and
$c_0 - G(t) \sim \frac{c_1}{\Gamma(\rho_1)} t^{\rho_1 - 1}$ as $t \to 0^+$. -/
theorem tendsto_and_isEquivalent_sub_nhdsGT_of_realLaplaceTransform_atTop_of_antitone
    {G : ℝ → ℝ} {a ρ₁ c₀ c₁ s₀ : ℝ} (ha : 0 < a) (hρ₁ : 1 < ρ₁) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hG0 : ∀ t ∈ Ioc (0 : ℝ) a, 0 ≤ G t) (hanti : AntitoneOn G (Ioo 0 a))
    (hG_int : IntegrableOn G (Ioc 0 a))
    (hint : IntegrableOn (fun t ↦ Real.exp (-s₀ * t) * G t) (Ioi 0))
    (hlap : (fun s : ℝ ↦ LaplaceTransform.realLaplaceTransform G s -
      (c₀ / s - c₁ * s ^ (-ρ₁))) =o[atTop] fun s ↦ s ^ (-ρ₁)) :
    Tendsto G (𝓝[>] 0) (𝓝 c₀) ∧
      (fun t ↦ c₀ - G t) ~[𝓝[>] 0] fun t ↦ (c₁ / Real.Gamma ρ₁) * t ^ (ρ₁ - 1) := by
  have h_diff_o1 : (fun s : ℝ ↦ LaplaceTransform.realLaplaceTransform G s - c₀ * s ^ (-1 : ℝ))
      =o[atTop] fun s ↦ c₀ * s ^ (-1 : ℝ) := by
    have hrem : (fun s : ℝ ↦ s ^ (-ρ₁)) =o[atTop] fun s : ℝ ↦ s ^ (-1 : ℝ) := by
      rw [isLittleO_iff_tendsto' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs h0
        exact absurd h0 (Real.rpow_pos_of_pos hs _).ne')]
      refine (tendsto_rpow_neg_atTop (sub_pos.mpr hρ₁)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      rw [← Real.rpow_sub hs, show -(ρ₁ - 1) = -ρ₁ - -1 by ring]
    have h1 := hlap.trans hrem
    have h2 : (fun s ↦ -c₁ * s ^ (-ρ₁)) =o[atTop] fun s : ℝ ↦ s ^ (-1 : ℝ) :=
      hrem.const_mul_left (-c₁)
    have hbo : (fun s : ℝ ↦ s ^ (-1 : ℝ)) =O[atTop] fun s : ℝ ↦ c₀ * s ^ (-1 : ℝ) := by
      refine IsBigO.of_bound c₀⁻¹ ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      rw [Real.norm_of_nonneg (mul_nonneg hc₀.le (Real.rpow_nonneg hs.le _)),
        Real.norm_of_nonneg (Real.rpow_nonneg hs.le _)]
      have hsc : s ^ (-1 : ℝ) = c₀⁻¹ * (c₀ * s ^ (-1 : ℝ)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hc₀.ne', one_mul]
      exact hsc.le
    have hsum' := (h1.add h2).trans_isBigO hbo
    refine hsum'.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    rw [Real.rpow_neg_one, ← div_eq_mul_inv]
    ring
  have hG_lap1 : LaplaceTransform.realLaplaceTransform G ~[atTop] fun s ↦ c₀ * s ^ (-1 : ℝ) := by
    rw [IsEquivalent]; exact h_diff_o1
  have hG_asymp0 : G ~[𝓝[>] 0] fun _ : ℝ ↦ c₀ := by
    have h := isEquivalent_nhdsGT_of_realLaplaceTransform_atTop_of_monotone ha zero_lt_one hc₀ hG0
      (Or.inr hanti) hG_int hint hG_lap1
    refine h.trans (EventuallyEq.isEquivalent (Eventually.of_forall fun _ ↦ ?_))
    simp only [Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]
  have hG_lim : Tendsto G (𝓝[>] 0) (𝓝 c₀) := by
    have h1 := ((isEquivalent_iff_tendsto_one (Eventually.of_forall fun _ ↦ hc₀.ne')).mp
      hG_asymp0).const_mul c₀
    rw [mul_one] at h1
    exact h1.congr fun t ↦ by dsimp only [Pi.div_apply]; field_simp [hc₀.ne']
  have hG_le : ∀ t ∈ Ioo (0 : ℝ) a, G t ≤ c₀ := fun t ht ↦ by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hG_lim ?_
    filter_upwards [Ioo_mem_nhdsGT ht.1] with x hx
    exact hanti ⟨hx.1, hx.2.trans ht.2⟩ ht hx.2.le
  let a' : ℝ := a / 2
  have ha' : 0 < a' := half_pos ha
  let H : ℝ → ℝ := fun t ↦ c₀ - G t
  have hH0 : ∀ t ∈ Ioc (0 : ℝ) a', 0 ≤ H t := fun t ht ↦
    sub_nonneg.mpr (hG_le t ⟨ht.1, ht.2.trans_lt (half_lt_self ha)⟩)
  have hH_mono : MonotoneOn H (Ioo 0 a') := fun t₁ ht₁ t₂ ht₂ h12 ↦
    sub_le_sub_left (hanti ⟨ht₁.1, ht₁.2.trans (half_lt_self ha)⟩
      ⟨ht₂.1, ht₂.2.trans (half_lt_self ha)⟩ h12) c₀
  have hH_int : IntegrableOn H (Ioc 0 a') :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).sub
      (hG_int.mono_set (Ioc_subset_Ioc_right (half_lt_self ha).le))
  have hs₁ : 0 < max 1 s₀ := lt_of_lt_of_le zero_lt_one (le_max_left 1 s₀)
  have hH_exp_int : IntegrableOn (fun t ↦ Real.exp (-(max 1 s₀) * t) * H t) (Ioi 0) := by
    have h1 : IntegrableOn (fun t ↦ Real.exp (-(max 1 s₀) * t) * c₀) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs₁) 0).mul_const c₀
    have h2 : IntegrableOn (fun t ↦ Real.exp (-(max 1 s₀) * t) * G t) (Ioi 0) :=
      integrableOn_exp_neg_mul_of_le' (le_max_right 1 s₀) hint
    exact (h1.sub h2).congr_fun (fun t _ ↦ by dsimp only [H, Pi.sub_apply]; ring) measurableSet_Ioi
  have hH_lap : LaplaceTransform.realLaplaceTransform H ~[atTop] fun s ↦ c₁ * s ^ (-ρ₁) := by
    rw [IsEquivalent]
    have hneg' : (fun s ↦ (c₀ / s - LaplaceTransform.realLaplaceTransform G s) -
        c₁ * s ^ (-ρ₁)) =o[atTop] fun s ↦ c₁ * s ^ (-ρ₁) := by
      refine hlap.neg_left.trans_isBigO ?_ |>.congr' ?_ EventuallyEq.rfl
      · refine IsBigO.of_bound c₁⁻¹ ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
        rw [Real.norm_of_nonneg (mul_nonneg hc₁.le (Real.rpow_nonneg hs.le _)),
          Real.norm_of_nonneg (Real.rpow_nonneg hs.le _), inv_mul_cancel_left₀ hc₁.ne']
      · filter_upwards with s; ring
    refine hneg'.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (max 0 s₀)] with s hs
    have hs0 : 0 < s := (le_max_left 0 s₀).trans_lt hs
    have hss₀ : s₀ ≤ s := (le_max_right 0 s₀).trans hs.le
    have h1 : IntegrableOn (fun t ↦ Real.exp (-s * t) * c₀) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs0) 0).mul_const c₀
    have h2 : IntegrableOn (fun t ↦ Real.exp (-s * t) * G t) (Ioi 0) :=
      integrableOn_exp_neg_mul_of_le' hss₀ hint
    have hc₀_lap : ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * c₀ = c₀ / s := by
      rw [integral_mul_const, integral_exp_mul_Ioi (neg_lt_zero.mpr hs0) 0, mul_zero,
        Real.exp_zero]
      field_simp [hs0.ne']
    have hH_eq : LaplaceTransform.realLaplaceTransform H s =
        c₀ / s - LaplaceTransform.realLaplaceTransform G s := by
      rw [LaplaceTransform.realLaplaceTransform_def, LaplaceTransform.realLaplaceTransform_def]
      have hcongr : (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * H t) =
          (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * c₀) -
            ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * G t := by
        rw [← integral_sub h1 h2]
        exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp only [H]; ring
      rw [hcongr, hc₀_lap]
    dsimp only [Pi.sub_apply]
    rw [hH_eq]
  exact ⟨hG_lim, isEquivalent_nhdsGT_of_realLaplaceTransform_atTop_of_monotone ha'
    (zero_lt_one.trans hρ₁) hc₁ hH0 (Or.inl hH_mono) hH_int hH_exp_int hH_lap⟩

end Papers.arxiv_2408_06369
