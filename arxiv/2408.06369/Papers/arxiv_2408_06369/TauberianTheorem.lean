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
public import Papers.arxiv_2408_06369.CreepAndVolterra

import PaperLib.Analysis.Asymptotics.Tauberian.Abelian
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Abelian and Tauberian Theorems for Power-Sum Laplace Asymptotics

Formalizes the Section 4 preamble (`\label{Section: Asymptotic}`, lines 609–680) of
González-Santander, Spada, Mainardi, and Apelblat (`arXiv:2408.06369v1`), establishing the Abelian
and Tauberian theorems connecting small- and large-time behaviour to large- and small-frequency
Laplace asymptotics:

1. **Abelian direction ($t \to 0^+ \implies s \to +\infty$)**: Watson's finite power-sum Abelian
   theorem (`isLittleO_realLaplaceTransform_sub_sum_rpow` and
   `isEquivalent_realLaplaceTransform_sum_rpow`) and the direct power-law Abelian theorem at $0^+$
   (`isEquivalent_realLaplaceTransform_of_isEquivalent_rpow_nhdsGT`).
2. **Counterexample and repaired Tauberian theorems ($s \to 0^+ \implies t \to +\infty$)**:
   - An explicit continuous, strictly positive, integrable counterexample
     `tauberianCounterexample d` ($d \in (0, 1)$) whose Laplace transform has the small-$s$
     asymptotic expansion $\bigl(\frac{1}{d} + \frac{1}{3}\bigr) + \Gamma(-d) s^d + o(s^d)$ as
     $s \to 0^+$, yet takes values $> 1$ along $t_n = n + \frac{1}{2} \to +\infty$ and therefore
     fails to decay as $t^{-(d + 1)}$ without a Tauberian monotonicity hypothesis.
   - Repaired Hardy-Littlewood-Karamata and monotone-density Tauberian theorems both in the singular
     regime $-1 < d < 0$ (`isEquivalent_of_realLaplaceTransform_rpow_of_monotone`) and in the
     integrable subtracted regime $0 < d < 1$
     (`integral_and_isEquivalent_of_realLaplaceTransform_sub_rpow_of_antitone`).

## Main declarations

- `isLittleO_realLaplaceTransform_of_isLittleO_nhdsGT`,
  `isLittleO_realLaplaceTransform_sub_sum_rpow`,
  `isEquivalent_realLaplaceTransform_sum_rpow`,
  `isEquivalent_realLaplaceTransform_of_isEquivalent_rpow_nhdsGT`: Abelian theorems as
  $t \to 0^+ \implies s \to +\infty$.
- `tauberianSpikePerturbation`, `tauberianCounterexample`,
  `continuous_tauberianCounterexample`, `tauberianCounterexample_pos`,
  `integrableOn_tauberianCounterexample`,
  `isLittleO_realLaplaceTransform_tauberianCounterexample`,
  `not_tendsto_tauberianCounterexample_zero`,
  `not_isEquivalent_tauberianCounterexample_rpow`: counterexample to the unguarded Tauberian claim.
- `isEquivalent_of_realLaplaceTransform_rpow_of_monotone`,
  `integral_and_isEquivalent_of_realLaplaceTransform_sub_rpow_of_antitone`: repaired Karamata and
  monotone-density Tauberian theorems.

## Source correspondence

In `ANDRADE_ARXIV.tex` (`\label{Section: Asymptotic}`,
lines 609–680):
- `\label{Theorem_s->inf}`, `\label{f(t)_t->0}` (lines 617–659):
  `isLittleO_realLaplaceTransform_of_isLittleO_nhdsGT`,
  `isLittleO_realLaplaceTransform_sub_sum_rpow`,
  `isEquivalent_realLaplaceTransform_sum_rpow`,
  `isEquivalent_realLaplaceTransform_of_isEquivalent_rpow_nhdsGT`
- `\label{Theorem_s->0}`, `\label{F(s)_s->inf}` (lines 627–680):
  `tauberianSpikePerturbation`, `tauberianCounterexample`,
  `isLittleO_realLaplaceTransform_tauberianCounterexample`,
  `not_isEquivalent_tauberianCounterexample_rpow`,
  `isEquivalent_of_realLaplaceTransform_rpow_of_monotone`,
  `integral_and_isEquivalent_of_realLaplaceTransform_sub_rpow_of_antitone`
-/

@[expose] public section

namespace Papers.arxiv_2408_06369

open Asymptotics Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Abelian Theorems ($t \to 0^+ \implies s \to +\infty$) -/

theorem integrableOn_exp_neg_mul_of_le {r : ℝ → ℝ} {s₀ s : ℝ} (hss₀ : s₀ ≤ s)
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
  congr 2; ring

private lemma integrableOn_exp_neg_mul_rpow_pos {b s : ℝ} (hb : -1 < b) (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * t ^ b) (Ioi 0) :=
  (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < b + 1) hs).congr_fun
    (fun t _ ↦ by dsimp only; rw [add_sub_cancel_right, neg_mul, mul_comm]) measurableSet_Ioi

private lemma integral_exp_neg_mul_rpow_pos {b s : ℝ} (hb : -1 < b) (hs : 0 < s) :
    ∫ t : ℝ in Ioi 0, Real.exp (-s * t) * t ^ b = Real.Gamma (b + 1) / s ^ (b + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < b + 1) hs
  have hcongr : (∫ t : ℝ in Ioi 0, Real.exp (-s * t) * t ^ b) =
      ∫ t : ℝ in Ioi 0, t ^ (b + 1 - 1) * Real.exp (-(s * t)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [add_sub_cancel_right, neg_mul, mul_comm]
  rw [hcongr, h, one_div, Real.inv_rpow hs.le, inv_mul_eq_div]

/-- Remainder Abelian theorem at $t \to 0^+ \implies s \to +\infty$: if $\mathrm{e}^{-s_0 t} r(t)$
is integrable on $(0, \infty)$ for some $s_0 \in \mathbb{R}$, $B > -1$, and $r(t) = o(t^B)$ as
$t \to 0^+$, then $\mathcal{L}_{\mathbb{R}}\{r\}(s) = o(s^{-(B + 1)})$ as $s \to +\infty$. -/
theorem isLittleO_realLaplaceTransform_of_isLittleO_nhdsGT {r : ℝ → ℝ} {s₀ B : ℝ}
    (hB : -1 < B) (hint : IntegrableOn (fun t ↦ Real.exp (-s₀ * t) * r t) (Ioi 0))
    (hr : r =o[𝓝[>] 0] fun t ↦ t ^ B) :
    LaplaceTransform.realLaplaceTransform r =o[atTop] fun s ↦ s ^ (-(B + 1)) := by
  have hB1 : 0 < B + 1 := by linarith
  have hΓ : 0 < Real.Gamma (B + 1) := Real.Gamma_pos_of_pos hB1
  rw [isLittleO_iff]
  intro c hc
  let ε : ℝ := c / (2 * Real.Gamma (B + 1))
  have hε : 0 < ε := div_pos hc (by positivity)
  have h_ev := hr.bound hε
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_ev
  obtain ⟨δ₀, hδ₀, hδ_bd⟩ := h_ev
  let δ : ℝ := δ₀ / 2
  have hδ : 0 < δ := half_pos hδ₀
  have hr_le : ∀ t ∈ Ioc 0 δ, |r t| ≤ ε * t ^ B := fun t ht ↦ by
    have hdist : dist t 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact lt_of_le_of_lt ht.2 (by dsimp only [δ]; linarith)
    have hb := hδ_bd hdist ht.1
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht.1 B)] at hb
  let M : ℝ := ∫ t in Ioi δ, ‖Real.exp (-s₀ * t) * r t‖
  have hM_nonneg : 0 ≤ M := setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _
  have h_tail_lim : Tendsto
      (fun s : ℝ ↦ (M * Real.exp (s₀ * δ)) * (s ^ (B + 1) * Real.exp (-δ * s)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (B + 1) δ hδ).const_mul
        (M * Real.exp (s₀ * δ))
  filter_upwards [eventually_gt_atTop (max 0 s₀),
    h_tail_lim.eventually (Metric.ball_mem_nhds 0 (half_pos hc))] with s hs h_tail_small
  have hs0 : 0 < s := (le_max_left 0 s₀).trans_lt hs
  have hss₀ : s₀ < s := (le_max_right 0 s₀).trans_lt hs
  have hs_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * r t) (Ioi 0) :=
    integrableOn_exp_neg_mul_of_le hss₀.le hint
  rw [LaplaceTransform.realLaplaceTransform_def, ← Ioc_union_Ioi_eq_Ioi hδ.le,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hs_int.mono_set Ioc_subset_Ioi_self) (hs_int.mono_set (Ioi_subset_Ioi hδ.le))]
  have h_head : ‖∫ t in Ioc 0 δ, Real.exp (-s * t) * r t‖ ≤ (c / 2) * s ^ (-(B + 1)) := by
    have hdom_Ioi : IntegrableOn (fun t ↦ ε * (Real.exp (-s * t) * t ^ B)) (Ioi 0) :=
      (integrableOn_exp_neg_mul_rpow_pos hB hs0).const_mul ε
    calc ‖∫ t in Ioc 0 δ, Real.exp (-s * t) * r t‖
        ≤ ∫ t in Ioc 0 δ, ‖Real.exp (-s * t) * r t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioc 0 δ, ε * (Real.exp (-s * t) * t ^ B) := by
          refine setIntegral_mono_on (hs_int.mono_set Ioc_subset_Ioi_self).norm
            (hdom_Ioi.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun t ht ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          nlinarith [hr_le t ht, Real.exp_pos (-s * t)]
      _ ≤ ∫ t in Ioi 0, ε * (Real.exp (-s * t) * t ^ B) :=
          setIntegral_mono_set hdom_Ioi
            ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
              mul_nonneg hε.le (mul_nonneg (Real.exp_nonneg _)
                (Real.rpow_nonneg (mem_Ioi.mp ht).le B)))
            (Eventually.of_forall Ioc_subset_Ioi_self)
      _ = (c / 2) * s ^ (-(B + 1)) := by
          rw [integral_const_mul, integral_exp_neg_mul_rpow_pos hB hs0, Real.rpow_neg hs0.le]
          dsimp only [ε]; field_simp [hΓ.ne']
  have h_tail : ‖∫ t in Ioi δ, Real.exp (-s * t) * r t‖ ≤ (c / 2) * s ^ (-(B + 1)) := by
    have h1 : ‖∫ t in Ioi δ, Real.exp (-s * t) * r t‖ ≤
        Real.exp (-(s - s₀) * δ) * M := by
      rw [← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans
        (setIntegral_mono_on (hs_int.mono_set (Ioi_subset_Ioi hδ.le)).norm
          ((hint.mono_set (Ioi_subset_Ioi hδ.le)).norm.const_mul _) measurableSet_Ioi fun t ht ↦ ?_)
      have ht_gt : δ < t := ht
      have hrew : Real.exp (-s * t) * r t =
          Real.exp (-(s - s₀) * t) * (Real.exp (-s₀ * t) * r t) := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [hrew, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (norm_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h_tail_small
    have h2 : Real.exp (-(s - s₀) * δ) * M =
        ((M * Real.exp (s₀ * δ)) * (s ^ (B + 1) * Real.exp (-δ * s))) * s ^ (-(B + 1)) := by
      have hpow : s ^ (B + 1) * s ^ (-(B + 1)) = 1 := by
        rw [← Real.rpow_add hs0, add_neg_cancel, Real.rpow_zero]
      have hexp : Real.exp (-(s - s₀) * δ) = Real.exp (s₀ * δ) * Real.exp (-δ * s) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (-(s - s₀) * δ) * M
          = M * Real.exp (s₀ * δ) * Real.exp (-δ * s) * (s ^ (B + 1) * s ^ (-(B + 1))) := by
            rw [hexp, hpow]; ring
        _ = ((M * Real.exp (s₀ * δ)) * (s ^ (B + 1) * Real.exp (-δ * s))) * s ^ (-(B + 1)) := by
            ring
    exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_right h_tail_small.le (Real.rpow_nonneg hs0.le _))
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _)]
  exact (norm_add_le _ _).trans (by linarith)

/-- Watson-Abelian finite power-sum theorem ($t \to 0^+ \implies s \to +\infty$): if
$\mathrm{e}^{-s_0 t} f(t)$ is integrable on $(0, \infty)$ for some $s_0 \in \mathbb{R}$,
$b : \mathrm{Fin}\,N \to \mathbb{R}$ satisfies $-1 < b_k$ for all $k$, $B > -1$, and
$f(t) - \sum_{k : \mathrm{Fin}\,N} a_k t^{b_k} = o(t^B)$ as $t \to 0^+$, then
$\mathcal{L}_{\mathbb{R}}\{f\}(s) -
\sum_{k : \mathrm{Fin}\,N} \frac{a_k \Gamma(b_k + 1)}{s^{b_k + 1}} = o(s^{-(B + 1)})$ as
$s \to +\infty$. -/
theorem isLittleO_realLaplaceTransform_sub_sum_rpow {N : ℕ} {f : ℝ → ℝ}
    {a b : Fin N → ℝ} {s₀ B : ℝ} (hb : ∀ k, -1 < b k) (hB : -1 < B)
    (hint : IntegrableOn (fun t ↦ Real.exp (-s₀ * t) * f t) (Ioi 0))
    (hf : (fun t ↦ f t - ∑ k : Fin N, a k * t ^ b k) =o[𝓝[>] 0] fun t ↦ t ^ B) :
    (fun s ↦ LaplaceTransform.realLaplaceTransform f s -
      ∑ k : Fin N, a k * Real.Gamma (b k + 1) / s ^ (b k + 1)) =o[atTop]
      fun s ↦ s ^ (-(B + 1)) := by
  let s₁ : ℝ := max 1 s₀
  have hs₁_pos : 0 < s₁ := zero_lt_one.trans_le (le_max_left 1 s₀)
  have hint_f₁ : IntegrableOn (fun t ↦ Real.exp (-s₁ * t) * f t) (Ioi 0) :=
    integrableOn_exp_neg_mul_of_le (le_max_right 1 s₀) hint
  have hint_sum : ∀ {s : ℝ}, 0 < s →
      IntegrableOn (fun t ↦ Real.exp (-s * t) * ∑ k : Fin N, a k * t ^ b k) (Ioi 0) :=
    fun {s} hs ↦ by
      have h1 : IntegrableOn
          (fun t ↦ ∑ k : Fin N, a k * (Real.exp (-s * t) * t ^ b k)) (Ioi 0) :=
        integrable_finsetSum Finset.univ fun k _ ↦
          (integrableOn_exp_neg_mul_rpow_pos (hb k) hs).const_mul (a k)
      exact h1.congr_fun
        (fun t _ ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring)
        measurableSet_Ioi
  have hint_r : IntegrableOn
      (fun t ↦ Real.exp (-s₁ * t) * (f t - ∑ k : Fin N, a k * t ^ b k)) (Ioi 0) :=
    IntegrableOn.congr_fun (hint_f₁.sub (hint_sum hs₁_pos))
      (fun t _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi
  refine (isLittleO_realLaplaceTransform_of_isLittleO_nhdsGT hB hint_r hf).congr' ?_
    EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop s₁] with s hs
  have hs_pos : 0 < s := hs₁_pos.trans_le hs
  have hint_fs : IntegrableOn (fun t ↦ Real.exp (-s * t) * f t) (Ioi 0) :=
    integrableOn_exp_neg_mul_of_le hs hint_f₁
  have hsum_int : ∫ t in Ioi 0, Real.exp (-s * t) * (∑ k : Fin N, a k * t ^ b k) =
      ∑ k : Fin N, a k * Real.Gamma (b k + 1) / s ^ (b k + 1) := by
    have hrew : (∫ t in Ioi 0, Real.exp (-s * t) * (∑ k : Fin N, a k * t ^ b k)) =
        ∫ t in Ioi 0, ∑ k : Fin N, a k * (Real.exp (-s * t) * t ^ b k) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hrew, integral_finsetSum Finset.univ fun k _ ↦
      (integrableOn_exp_neg_mul_rpow_pos (hb k) hs_pos).const_mul (a k)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, integral_exp_neg_mul_rpow_pos (hb k) hs_pos, mul_div_assoc]
  rw [LaplaceTransform.realLaplaceTransform_def, LaplaceTransform.realLaplaceTransform_def,
    setIntegral_congr_fun measurableSet_Ioi
      (fun t _ ↦ show Real.exp (-s * t) * (f t - ∑ k : Fin N, a k * t ^ b k) =
        Real.exp (-s * t) * f t - Real.exp (-s * t) * ∑ k : Fin N, a k * t ^ b k by ring),
    integral_sub hint_fs (hint_sum hs_pos), hsum_int]

/-- Asymptotic-equivalence form of the finite power-sum Abelian theorem: when $N \ge 1$,
$b : \mathrm{Fin}\,N \to \mathbb{R}$ is strictly increasing with $-1 < b_0$, $a_0 \ne 0$, and
$b_0 \le B$, $f(t) - \sum_{k : \mathrm{Fin}\,N} a_k t^{b_k} = o(t^B)$ as $t \to 0^+$ implies
$\mathcal{L}_{\mathbb{R}}\{f\}(s) \sim \sum_{k : \mathrm{Fin}\,N}
\frac{a_k \Gamma(b_k + 1)}{s^{b_k + 1}}$ as $s \to +\infty$. -/
theorem isEquivalent_realLaplaceTransform_sum_rpow {N : ℕ} (hN : 0 < N) {f : ℝ → ℝ}
    {a b : Fin N → ℝ} {s₀ B : ℝ} (hb0 : -1 < b ⟨0, hN⟩) (hb_mono : StrictMono b)
    (ha0 : a ⟨0, hN⟩ ≠ 0) (hbB : b ⟨0, hN⟩ ≤ B)
    (hint : IntegrableOn (fun t ↦ Real.exp (-s₀ * t) * f t) (Ioi 0))
    (hf : (fun t ↦ f t - ∑ k : Fin N, a k * t ^ b k) =o[𝓝[>] 0] fun t ↦ t ^ B) :
    LaplaceTransform.realLaplaceTransform f ~[atTop]
      fun s ↦ ∑ k : Fin N, a k * Real.Gamma (b k + 1) / s ^ (b k + 1) := by
  let k₀ : Fin N := ⟨0, hN⟩
  have hb_all : ∀ k, -1 < b k := fun k ↦
    hb0.trans_le (hb_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)))
  have hB : -1 < B := hb0.trans_le hbB
  have hrem := isLittleO_realLaplaceTransform_sub_sum_rpow hb_all hB hint hf
  have hrem_b0 : (fun s ↦ LaplaceTransform.realLaplaceTransform f s -
      ∑ k : Fin N, a k * Real.Gamma (b k + 1) / s ^ (b k + 1)) =o[atTop]
      fun s ↦ s ^ (-(b k₀ + 1)) := by
    refine hrem.trans_isBigO (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    have hs0 : 0 ≤ s := zero_le_one.trans hs
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hs0 _),
      Real.norm_of_nonneg (Real.rpow_nonneg hs0 _)]
    exact Real.rpow_le_rpow_of_exponent_le hs (by linarith)
  have htail_o : (fun s ↦ ∑ k ∈ Finset.univ.erase k₀,
      a k * Real.Gamma (b k + 1) / s ^ (b k + 1)) =o[atTop]
      fun s ↦ s ^ (-(b k₀ + 1)) := by
    have hsum : (∑ k ∈ Finset.univ.erase k₀,
        fun s : ℝ ↦ a k * Real.Gamma (b k + 1) / s ^ (b k + 1)) =o[atTop]
        fun s : ℝ ↦ s ^ (-(b k₀ + 1)) := by
      refine IsLittleO.sum fun k hk ↦ ?_
      have hk_ne : k ≠ k₀ := Finset.ne_of_mem_erase hk
      have hk_gt : b k₀ < b k :=
        hb_mono (Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h0 ↦ hk_ne (Fin.ext h0)))
      have hlim : Tendsto (fun s : ℝ ↦ (a k * Real.Gamma (b k + 1)) * s ^ (-(b k - b k₀)))
          atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_rpow_neg_atTop (sub_pos.mpr hk_gt)).const_mul (a k * Real.Gamma (b k + 1))
      rw [isLittleO_iff_tendsto' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs h0
        exact absurd h0 (Real.rpow_pos_of_pos hs _).ne')]
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      rw [div_div, ← Real.rpow_add hs, div_eq_mul_inv, ← Real.rpow_neg hs.le]
      congr 2; ring
    exact hsum.congr_left fun s ↦ Finset.sum_apply s _ _
  let c₀ : ℝ := a k₀ * Real.Gamma (b k₀ + 1)
  have hc₀ : c₀ ≠ 0 := mul_ne_zero ha0 (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hlead_eq : (fun s : ℝ ↦ ∑ k : Fin N, a k * Real.Gamma (b k + 1) / s ^ (b k + 1)) ~[atTop]
      fun s ↦ c₀ * s ^ (-(b k₀ + 1)) := by
    rw [IsEquivalent]
    have hdiff : (fun s : ℝ ↦ (∑ k : Fin N, a k * Real.Gamma (b k + 1) / s ^ (b k + 1)) -
        c₀ * s ^ (-(b k₀ + 1))) =ᶠ[atTop]
        fun s ↦ ∑ k ∈ Finset.univ.erase k₀, a k * Real.Gamma (b k + 1) / s ^ (b k + 1) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), Real.rpow_neg hs.le, div_eq_mul_inv]
      dsimp only [c₀]; ring
    exact (htail_o.congr' hdiff.symm EventuallyEq.rfl).const_mul_right hc₀
  have hsum_f : LaplaceTransform.realLaplaceTransform f ~[atTop]
      fun s ↦ c₀ * s ^ (-(b k₀ + 1)) := by
    rw [IsEquivalent]
    refine ((hrem_b0.const_mul_right hc₀).add hlead_eq.isLittleO).congr' ?_ EventuallyEq.rfl
    filter_upwards with s
    dsimp only [Pi.sub_apply]; ring
  exact hsum_f.trans hlead_eq.symm

/-- Direct power-law Abelian theorem at $t \to 0^+ \implies s \to +\infty$: if
$\mathrm{e}^{-s_0 t} f(t)$ is integrable on $(0, \infty)$ for some $s_0 \in \mathbb{R}$,
$\rho > -1$, $C \ne 0$, and $f(t) \sim C t^\rho$ as $t \to 0^+$, then
$\mathcal{L}_{\mathbb{R}}\{f\}(s) \sim C \Gamma(\rho + 1) s^{-(\rho + 1)}$ as $s \to +\infty$. -/
theorem isEquivalent_realLaplaceTransform_of_isEquivalent_rpow_nhdsGT {f : ℝ → ℝ} {s₀ ρ C : ℝ}
    (hρ : -1 < ρ) (hC : C ≠ 0)
    (hint : IntegrableOn (fun t ↦ Real.exp (-s₀ * t) * f t) (Ioi 0))
    (hf : f ~[𝓝[>] 0] fun t ↦ C * t ^ ρ) :
    LaplaceTransform.realLaplaceTransform f ~[atTop]
      fun s ↦ C * Real.Gamma (ρ + 1) * s ^ (-(ρ + 1)) := by
  have hf_o : (fun t ↦ f t - ∑ _k : Fin 1, C * t ^ ρ) =o[𝓝[>] 0] fun t ↦ t ^ ρ := by
    simp only [Finset.univ_unique, Finset.sum_singleton]
    exact hf.isLittleO.trans_isBigO (isBigO_const_mul_self C (fun t : ℝ ↦ t ^ ρ) (𝓝[>] 0))
  have hlap := isEquivalent_realLaplaceTransform_sum_rpow zero_lt_one (b := fun _ ↦ ρ)
    (a := fun _ ↦ C) hρ (fun _ _ hlt ↦ absurd (Subsingleton.elim _ _) hlt.ne) hC le_rfl hint hf_o
  refine hlap.trans (EventuallyEq.isEquivalent ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  simp only [Finset.univ_unique, Finset.sum_singleton, Real.rpow_neg hs.le, div_eq_mul_inv]

/-! ### 2. Counterexample and Repaired Karamata/Monotone-Density Tauberian Theorems -/

/-- Nonnegative continuous triangular spike perturbation supported around the half-integers
$n + \frac{1}{2}$ ($n \in \mathbb{N}$) with height $1$ and base half-width $4^{-(n + 1)}$:
$w(t) = \max\bigl(0,\, 1 - 4^{\lfloor t \rfloor_+ + 1} |t - (\lfloor t \rfloor_+ + 1/2)|\bigr)$
for $t \ge 0$, and $0$ for $t < 0$. -/
noncomputable def tauberianSpikePerturbation (t : ℝ) : ℝ :=
  if t < 0 then 0 else max 0 (1 - (4 : ℝ) ^ (⌊t⌋₊ + 1) * |t - ((⌊t⌋₊ : ℝ) + 1 / 2)|)

/-- Definitional unfolding of `tauberianSpikePerturbation`. -/
theorem tauberianSpikePerturbation_def (t : ℝ) :
    tauberianSpikePerturbation t =
      if t < 0 then 0 else max 0 (1 - (4 : ℝ) ^ (⌊t⌋₊ + 1) * |t - ((⌊t⌋₊ : ℝ) + 1 / 2)|) := rfl

/-- Nonnegativity of `tauberianSpikePerturbation` on all of $\mathbb{R}$. -/
theorem tauberianSpikePerturbation_nonneg (t : ℝ) : 0 ≤ tauberianSpikePerturbation t := by
  rw [tauberianSpikePerturbation_def]
  split_ifs
  · exact le_rfl
  · exact le_max_left 0 _

/-- At every half-integer $t = n + 1/2$ ($n \in \mathbb{N}$), `tauberianSpikePerturbation` attains
height $1$. -/
theorem tauberianSpikePerturbation_add_half (n : ℕ) :
    tauberianSpikePerturbation ((n : ℝ) + 1 / 2) = 1 := by
  have hn_nonneg : ¬ ((n : ℝ) + 1 / 2 < 0) := not_lt.mpr (by positivity)
  have hfloor : ⌊(n : ℝ) + 1 / 2⌋₊ = n :=
    (Nat.floor_eq_iff (by positivity)).mpr ⟨by linarith, by linarith⟩
  rw [tauberianSpikePerturbation_def, ite_eq_right hn_nonneg, hfloor, sub_self, abs_zero, mul_zero,
    sub_zero, max_eq_right zero_le_one]

private lemma tauberianSpikePerturbation_eq_zero_of_lt_quarter {t : ℝ} (ht : t < 1 / 4) :
    tauberianSpikePerturbation t = 0 := by
  rw [tauberianSpikePerturbation_def]
  split_ifs with ht0
  · rfl
  · push Not at ht0
    have hfloor : ⌊t⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
    rw [hfloor, Nat.cast_zero, zero_add, zero_add, pow_one]
    have habs : 1 / 4 < |t - 1 / 2| := by rw [abs_of_neg (by linarith)]; linarith
    exact max_eq_left (by linarith)

private lemma four_pow_succ_ge_four (n : ℕ) : (4 : ℝ) ≤ (4 : ℝ) ^ (n + 1) := by
  calc (4 : ℝ) = (4 : ℝ) ^ 1 := (pow_one 4).symm
    _ ≤ (4 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_pos n)

private lemma tauberianSpikePerturbation_eq_zero_near_nat (n : ℕ) {t : ℝ}
    (ht1 : (n : ℝ) + 3 / 4 < t) (ht2 : t < (n : ℝ) + 5 / 4) :
    tauberianSpikePerturbation t = 0 := by
  have ht0 : 0 ≤ t := le_of_lt (lt_trans (by positivity : (0 : ℝ) < (n : ℝ) + 3 / 4) ht1)
  rw [tauberianSpikePerturbation_def, ite_eq_right (not_lt.mpr ht0)]
  rcases lt_or_ge t ((n : ℝ) + 1) with hlt | hge
  · have hfl : ⌊t⌋₊ = n :=
      (Nat.floor_eq_iff ht0).mpr ⟨by linarith, by exact_mod_cast hlt⟩
    rw [hfl]
    have habs : 1 / 4 < |t - ((n : ℝ) + 1 / 2)| := by rw [abs_of_pos (by linarith)]; linarith
    exact max_eq_left (by nlinarith [four_pow_succ_ge_four n])
  · have hfl : ⌊t⌋₊ = n + 1 :=
      (Nat.floor_eq_iff ht0).mpr ⟨by exact_mod_cast hge, by push_cast; linarith⟩
    rw [hfl, Nat.cast_add, Nat.cast_one]
    have habs : 1 / 4 < |t - ((n : ℝ) + 1 + 1 / 2)| := by rw [abs_of_neg (by linarith)]; linarith
    exact max_eq_left (by nlinarith [four_pow_succ_ge_four (n + 1)])

/-- Continuity of `tauberianSpikePerturbation` on all of $\mathbb{R}$. -/
theorem continuous_tauberianSpikePerturbation : Continuous tauberianSpikePerturbation := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_or_ge x (1 / 4) with hx | hx
  · exact (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hx) fun t ht ↦
        tauberianSpikePerturbation_eq_zero_of_lt_quarter ht)
  · have hx0 : 0 ≤ x := by linarith
    let n : ℕ := ⌊x⌋₊
    have hnx : (n : ℝ) ≤ x := Nat.floor_le hx0
    have hxn1 : x < (n : ℝ) + 1 := by exact_mod_cast Nat.lt_floor_add_one x
    by_cases h_int : x = (n : ℝ)
    · have hn_pos : 1 ≤ n := by
        by_contra hn0; push Not at hn0
        have : n = 0 := Nat.lt_one_iff.mp hn0
        linarith [h_int, show (n : ℝ) = 0 by exact_mod_cast this]
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hn_pos
      have hx_m : x = (m : ℝ) + 1 := by rw [h_int, hm]; push_cast; rfl
      refine (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds (a := (m : ℝ) + 3 / 4) (b := (m : ℝ) + 5 / 4)
          (by linarith) (by linarith)) fun t ht ↦ ?_)
      exact tauberianSpikePerturbation_eq_zero_near_nat m ht.1 ht.2
    · have hnx_lt : (n : ℝ) < x := lt_of_le_of_ne hnx (Ne.symm h_int)
      let g : ℝ → ℝ := fun t ↦ max 0 (1 - (4 : ℝ) ^ (n + 1) * |t - ((n : ℝ) + 1 / 2)|)
      have hg : ContinuousAt g x := by unfold g; fun_prop
      refine hg.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hnx_lt hxn1) fun t ht ↦ ?_)
      have ht0 : 0 ≤ t := (Nat.cast_nonneg n).trans ht.1.le
      have hfl : ⌊t⌋₊ = n :=
        (Nat.floor_eq_iff ht0).mpr ⟨ht.1.le, by exact_mod_cast ht.2⟩
      rw [tauberianSpikePerturbation_def, ite_eq_right (not_lt.mpr ht0), hfl]

private lemma integral_spike_on_unit_cell (n : ℕ) :
    ∫ t in Ico (n : ℝ) ((n + 1 : ℕ) : ℝ), tauberianSpikePerturbation t =
      (1 / 4 : ℝ) ^ (n + 1) := by
  let c : ℝ := (n : ℝ) + 1 / 2
  let r : ℝ := (4 : ℝ) ^ (n + 1)
  let δ : ℝ := (1 / 4 : ℝ) ^ (n + 1)
  have hr_pos : 0 < r := by positivity
  have hrδ : r * δ = 1 := by dsimp only [r, δ]; rw [← mul_pow]; norm_num
  have hδ_le : δ ≤ 1 / 4 := by
    dsimp only [δ]
    calc (1 / 4 : ℝ) ^ (n + 1) ≤ (1 / 4 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_pos n)
      _ = 1 / 4 := pow_one _
  have hδ_nn : 0 ≤ δ := by positivity
  have h_ord1 : (n : ℝ) ≤ c - δ := by dsimp only [c]; linarith
  have h_ord2 : c - δ ≤ c := by linarith
  have h_ord3 : c ≤ c + δ := by linarith
  have h_ord4 : c + δ ≤ ((n + 1 : ℕ) : ℝ) := by dsimp only [c]; push_cast; linarith
  have hint_iv : ∀ a b : ℝ, IntervalIntegrable tauberianSpikePerturbation volume a b :=
    fun a b ↦ continuous_tauberianSpikePerturbation.intervalIntegrable a b
  rw [integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by exact_mod_cast n.le_succ)]
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hint_iv (n : ℝ) (c - δ)) (hint_iv (c - δ) ((n + 1 : ℕ) : ℝ))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hint_iv (c - δ) c) (hint_iv c ((n + 1 : ℕ) : ℝ))
  have hsplit3 := intervalIntegral.integral_add_adjacent_intervals
    (hint_iv c (c + δ)) (hint_iv (c + δ) ((n + 1 : ℕ) : ℝ))
  have h_on_cell : ∀ t ∈ Ioo (n : ℝ) ((n + 1 : ℕ) : ℝ),
      tauberianSpikePerturbation t = max 0 (1 - r * |t - c|) := fun t ht ↦ by
    have ht0 : 0 ≤ t := (Nat.cast_nonneg n).trans ht.1.le
    have hfl : ⌊t⌋₊ = n := (Nat.floor_eq_iff ht0).mpr ⟨ht.1.le, by exact_mod_cast ht.2⟩
    rw [tauberianSpikePerturbation_def, ite_eq_right (not_lt.mpr ht0), hfl]
  have hI1 : ∫ t in (n : ℝ)..(c - δ), tauberianSpikePerturbation t = 0 := by
    rw [intervalIntegral.integral_of_le h_ord1, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    rw [h_on_cell t ⟨ht.1, ht.2.trans_le (h_ord2.trans (h_ord3.trans h_ord4))⟩,
      abs_of_neg (by linarith [ht.2])]
    have : 1 ≤ r * (c - t) := by nlinarith [ht.2, hr_pos, hrδ]
    exact max_eq_left (by linarith)
  have hI4 : ∫ t in (c + δ)..((n + 1 : ℕ) : ℝ), tauberianSpikePerturbation t = 0 := by
    rw [intervalIntegral.integral_of_le h_ord4, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    rw [h_on_cell t ⟨(h_ord1.trans (h_ord2.trans h_ord3)).trans_lt ht.1, ht.2⟩,
      abs_of_pos (by linarith [ht.1])]
    have : 1 ≤ r * (t - c) := by nlinarith [ht.1, hr_pos, hrδ]
    exact max_eq_left (by linarith)
  have hI2 : ∫ t in (c - δ)..c, tauberianSpikePerturbation t = δ / 2 := by
    have hcongr : ∫ t in (c - δ)..c, tauberianSpikePerturbation t =
        ∫ t in (c - δ)..c, (1 + r * (t - c)) := by
      rw [intervalIntegral.integral_of_le h_ord2, intervalIntegral.integral_of_le h_ord2,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [h_on_cell t ⟨h_ord1.trans_lt ht.1, ht.2.trans_le (h_ord3.trans h_ord4)⟩,
        abs_of_neg (by linarith [ht.2])]
      have : r * (c - t) ≤ 1 := by nlinarith [ht.1, hr_pos, hrδ]
      rw [max_eq_right (by linarith)]; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ (t - c) + (r / 2) * (t - c) ^ 2)
      (f' := fun t ↦ 1 + r * (t - c)) (a := c - δ) (b := c)
      (fun t _ ↦ by
        have hd1 : HasDerivAt (fun x ↦ x - c) 1 t := (hasDerivAt_id t).sub_const c
        have hd2 : HasDerivAt (fun x ↦ (r / 2) * (x - c) ^ 2)
            ((r / 2) * (2 * (t - c) ^ 1 * 1)) t := (hd1.pow 2).const_mul (r / 2)
        convert hd1.add hd2 using 1; ring)
      ((continuous_const.add (continuous_const.mul (continuous_id.sub
        continuous_const))).intervalIntegrable _ _)
    rw [hcongr, hftc]
    have hcalc : (c - c + r / 2 * (c - c) ^ 2) - (c - δ - c + r / 2 * (c - δ - c) ^ 2) =
        δ - (r * δ) * (δ / 2) := by ring
    rw [hcalc, hrδ]; ring
  have hI3 : ∫ t in c..(c + δ), tauberianSpikePerturbation t = δ / 2 := by
    have hcongr : ∫ t in c..(c + δ), tauberianSpikePerturbation t =
        ∫ t in c..(c + δ), (1 - r * (t - c)) := by
      rw [intervalIntegral.integral_of_le h_ord3, intervalIntegral.integral_of_le h_ord3,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [h_on_cell t ⟨(h_ord1.trans h_ord2).trans_lt ht.1, ht.2.trans_le h_ord4⟩,
        abs_of_pos (by linarith [ht.1])]
      have : r * (t - c) ≤ 1 := by nlinarith [ht.2, hr_pos, hrδ]
      exact max_eq_right (by linarith)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ (t - c) - (r / 2) * (t - c) ^ 2)
      (f' := fun t ↦ 1 - r * (t - c)) (a := c) (b := c + δ)
      (fun t _ ↦ by
        have hd1 : HasDerivAt (fun x ↦ x - c) 1 t := (hasDerivAt_id t).sub_const c
        have hd2 : HasDerivAt (fun x ↦ (r / 2) * (x - c) ^ 2)
            ((r / 2) * (2 * (t - c) ^ 1 * 1)) t := (hd1.pow 2).const_mul (r / 2)
        convert hd1.sub hd2 using 1; ring)
      ((continuous_const.sub (continuous_const.mul (continuous_id.sub
        continuous_const))).intervalIntegrable _ _)
    rw [hcongr, hftc]
    have hcalc : (c + δ - c - r / 2 * (c + δ - c) ^ 2) - (c - c - r / 2 * (c - c) ^ 2) =
        δ - (r * δ) * (δ / 2) := by ring
    rw [hcalc, hrδ]; ring
  linarith

/-- Half-line integrability of `tauberianSpikePerturbation` on $(0, \infty)$ together with its exact
total mass $\int_0^\infty w(t)\,\mathrm{d}t = \frac{1}{3}$. -/
theorem integrableOn_and_integral_tauberianSpikePerturbation :
    IntegrableOn tauberianSpikePerturbation (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), tauberianSpikePerturbation t = 1 / 3 := by
  let S : ℕ → Set ℝ := fun n ↦ Ico (n : ℝ) ((n + 1 : ℕ) : ℝ)
  have h_iUnion : Ici (0 : ℝ) = ⋃ n : ℕ, S n := by
    ext x; simp only [S, mem_Ici, mem_iUnion, mem_Ico]
    exact ⟨fun hx ↦ ⟨⌊x⌋₊, Nat.floor_le hx, by exact_mod_cast Nat.lt_floor_add_one x⟩,
      fun ⟨n, hn, _⟩ ↦ (Nat.cast_nonneg n).trans hn⟩
  have hS_disj : Pairwise (fun i j ↦ Disjoint (S i) (S j)) := fun i j hij ↦ by
    dsimp only; rw [Set.disjoint_iff]; rintro x ⟨hxi, hxj⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : ((i + 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast hlt
      linarith [hxi.2, hxj.1]
    · have : ((j + 1 : ℕ) : ℝ) ≤ i := by exact_mod_cast hgt
      linarith [hxj.2, hxi.1]
  have h_piece_int : ∀ n : ℕ, IntegrableOn tauberianSpikePerturbation (S n) := fun n ↦
    (continuous_tauberianSpikePerturbation.continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ico_subset_Icc_self
  have h_geom : Summable (fun n : ℕ ↦ (1 / 4 : ℝ) ^ (n + 1)) :=
    ((summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (1 / 4)).congr fun n ↦ (pow_succ' (1 / 4 : ℝ) n).symm
  have h_norm_summ : Summable (fun n : ℕ ↦ ∫ t in S n, ‖tauberianSpikePerturbation t‖) := by
    refine h_geom.congr fun n ↦ ?_
    rw [← integral_spike_on_unit_cell n]
    exact setIntegral_congr_fun measurableSet_Ico fun t _ ↦
      (Real.norm_of_nonneg (tauberianSpikePerturbation_nonneg t)).symm
  have h_int_Ici : IntegrableOn tauberianSpikePerturbation (Ici 0) :=
    h_iUnion ▸ integrableOn_iUnion_of_summable_integral_norm h_piece_int h_norm_summ
  refine ⟨h_int_Ici.mono_set Ioi_subset_Ici_self, ?_⟩
  rw [← integral_Ici_eq_integral_Ioi, h_iUnion,
    (hasSum_integral_iUnion (fun _ ↦ measurableSet_Ico) hS_disj
      (h_iUnion ▸ h_int_Ici)).tsum_eq.symm,
    tsum_congr integral_spike_on_unit_cell]
  have htsum : (∑' n : ℕ, (1 / 4 : ℝ) ^ (n + 1)) =
      (1 / 4 : ℝ) * ∑' n : ℕ, (1 / 4 : ℝ) ^ n := by
    rw [← tsum_mul_left]; exact tsum_congr fun n ↦ pow_succ' (1 / 4 : ℝ) n
  rw [htsum, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- First-moment integrability $\int_0^\infty t\,w(t)\,\mathrm{d}t < \infty$ of
`tauberianSpikePerturbation` on $(0, \infty)$. -/
theorem integrableOn_mul_tauberianSpikePerturbation :
    IntegrableOn (fun t ↦ t * tauberianSpikePerturbation t) (Ioi 0) := by
  let S : ℕ → Set ℝ := fun n ↦ Ico (n : ℝ) ((n + 1 : ℕ) : ℝ)
  have h_iUnion : Ici (0 : ℝ) = ⋃ n : ℕ, S n := by
    ext x; simp only [S, mem_Ici, mem_iUnion, mem_Ico]
    exact ⟨fun hx ↦ ⟨⌊x⌋₊, Nat.floor_le hx, by exact_mod_cast Nat.lt_floor_add_one x⟩,
      fun ⟨n, hn, _⟩ ↦ (Nat.cast_nonneg n).trans hn⟩
  have h_w_int : ∀ n : ℕ, IntegrableOn tauberianSpikePerturbation (S n) := fun n ↦
    (continuous_tauberianSpikePerturbation.continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ico_subset_Icc_self
  have h_piece_int : ∀ n : ℕ,
      IntegrableOn (fun t ↦ t * tauberianSpikePerturbation t) (S n) := fun n ↦
    ((continuous_id.mul continuous_tauberianSpikePerturbation).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ico_subset_Icc_self
  have h_half_summ : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) :=
    (summable_geometric_two.mul_left (1 / 2 : ℝ)).congr fun n ↦ (pow_succ' (1 / 2 : ℝ) n).symm
  have h_norm_summ :
      Summable (fun n : ℕ ↦ ∫ t in S n, ‖t * tauberianSpikePerturbation t‖) := by
    refine Summable.of_nonneg_of_le (fun n ↦ setIntegral_nonneg measurableSet_Ico
      fun _ _ ↦ norm_nonneg _) (fun n ↦ ?_) h_half_summ
    have h_le1 : ∫ t in S n, ‖t * tauberianSpikePerturbation t‖ ≤
        ((n + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (n + 1) := by
      rw [← integral_spike_on_unit_cell n, ← integral_const_mul]
      refine setIntegral_mono_on (h_piece_int n).norm ((h_w_int n).const_mul _)
        measurableSet_Ico fun t ht ↦ ?_
      have ht0 : 0 ≤ t := (Nat.cast_nonneg n).trans ht.1
      have hw0 := tauberianSpikePerturbation_nonneg t
      rw [Real.norm_of_nonneg (mul_nonneg ht0 hw0)]
      exact mul_le_mul_of_nonneg_right ht.2.le hw0
    have hn_pow : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := n + 1)).le
    calc ∫ t in S n, ‖t * tauberianSpikePerturbation t‖
        ≤ ((n + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (n + 1) := h_le1
      _ ≤ (2 : ℝ) ^ (n + 1) * (1 / 4 : ℝ) ^ (n + 1) :=
          mul_le_mul_of_nonneg_right hn_pow (by positivity)
      _ = (1 / 2 : ℝ) ^ (n + 1) := by rw [← mul_pow]; norm_num
  exact (h_iUnion ▸ integrableOn_iUnion_of_summable_integral_norm h_piece_int
    h_norm_summ).mono_set Ioi_subset_Ici_self

private lemma isLittleO_realLaplaceTransform_spike {d : ℝ} (hd1 : d < 1) :
    (fun s ↦ LaplaceTransform.realLaplaceTransform tauberianSpikePerturbation s - 1 / 3) =o[𝓝[>] 0]
      fun s ↦ s ^ d := by
  have hw_int := integrableOn_and_integral_tauberianSpikePerturbation.1
  have hw_mass := integrableOn_and_integral_tauberianSpikePerturbation.2
  have htw_int := integrableOn_mul_tauberianSpikePerturbation
  let M : ℝ := ∫ t in Ioi 0, t * tauberianSpikePerturbation t
  have hO : (fun s ↦ LaplaceTransform.realLaplaceTransform tauberianSpikePerturbation s - 1 / 3)
      =O[𝓝[>] 0] fun s : ℝ ↦ s := by
    refine IsBigO.of_bound (|M| + 1) ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    have h_exp_w : IntegrableOn (fun t ↦ Real.exp (-s * t) * tauberianSpikePerturbation t)
        (Ioi 0) :=
      integrableOn_exp_neg_mul_of_le (s₀ := 0) hs.le
        (hw_int.congr_fun (fun t _ ↦ by simp) measurableSet_Ioi)
    rw [LaplaceTransform.realLaplaceTransform_def, ← hw_mass, ← integral_sub h_exp_w hw_int,
      Real.norm_of_nonneg hs.le]
    have hbd : ‖∫ t in Ioi 0,
        (Real.exp (-s * t) * tauberianSpikePerturbation t - tauberianSpikePerturbation t)‖ ≤
        s * M := by
      rw [← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans
        (setIntegral_mono_on (h_exp_w.sub hw_int).norm (htw_int.const_mul s)
          measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_)
      have hw0 := tauberianSpikePerturbation_nonneg t
      have hexp_le : Real.exp (-s * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have h1_sub : 1 - Real.exp (-s * t) ≤ s * t := by linarith [Real.add_one_le_exp (-s * t)]
      rw [show Real.exp (-s * t) * tauberianSpikePerturbation t - tauberianSpikePerturbation t =
          -(1 - Real.exp (-s * t)) * tauberianSpikePerturbation t by ring,
        Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr hexp_le),
        abs_of_nonneg hw0, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h1_sub hw0
    nlinarith [le_abs_self M, hs]
  refine hO.trans_isLittleO ?_
  rw [isLittleO_iff_tendsto' (by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s) h0
    exact absurd h0 (Real.rpow_pos_of_pos hs d).ne')]
  have h_rpow0 : Tendsto (fun s : ℝ ↦ s ^ (1 - d)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun s : ℝ ↦ s ^ (1 - d)) 0 :=
      Real.continuousAt_rpow_const 0 (1 - d) (Or.inr (by linarith))
    simpa only [Real.zero_rpow (by linarith : 1 - d ≠ 0)] using
      hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine h_rpow0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  rw [show s / s ^ d = s ^ (1 : ℝ) / s ^ d by rw [Real.rpow_one], ← Real.rpow_sub hs]

private lemma isLittleO_realLaplaceTransform_shifted_rpow {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) :
    (fun s ↦ LaplaceTransform.realLaplaceTransform (fun t ↦ (max t 0 + 1) ^ (-(d + 1))) s -
      (1 / d + Real.Gamma (-d) * s ^ d)) =o[𝓝[>] 0] fun s ↦ s ^ d := by
  have h_ibp : ∀ {s : ℝ}, 0 < s →
      LaplaceTransform.realLaplaceTransform (fun t ↦ (max t 0 + 1) ^ (-(d + 1))) s =
        1 / d - (s / d) * ∫ t in Ioi 0, Real.exp (-s * t) * (t + 1) ^ (-d) := fun {s} hs ↦ by
    let F : ℝ → ℝ := fun t ↦ -(1 / d) * Real.exp (-s * t) * (t + 1) ^ (-d)
    let f1 : ℝ → ℝ := fun t ↦ Real.exp (-s * t) * (t + 1) ^ (-(d + 1))
    let f2 : ℝ → ℝ := fun t ↦ (s / d) * (Real.exp (-s * t) * (t + 1) ^ (-d))
    have hexp_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0
    have hmeas_p1 : AEStronglyMeasurable (fun t : ℝ ↦ (t + 1) ^ (-(d + 1)))
        (volume.restrict (Ioi 0)) :=
      (ContinuousOn.rpow_const (f := fun t : ℝ ↦ t + 1) (p := -(d + 1))
        (continuous_id.add continuous_const).continuousOn
        fun t (ht : 0 < t) ↦ Or.inl (by linarith)).aestronglyMeasurable measurableSet_Ioi
    have hmeas_p2 : AEStronglyMeasurable (fun t : ℝ ↦ (t + 1) ^ (-d))
        (volume.restrict (Ioi 0)) :=
      (ContinuousOn.rpow_const (f := fun t : ℝ ↦ t + 1) (p := -d)
        (continuous_id.add continuous_const).continuousOn
        fun t (ht : 0 < t) ↦ Or.inl (by linarith)).aestronglyMeasurable measurableSet_Ioi
    have hf1_int : IntegrableOn f1 (Ioi 0) := by
      refine hexp_int.mono'
        (((continuous_const.mul continuous_id).rexp.aestronglyMeasurable).mul hmeas_p1) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have ht1 : 1 ≤ t + 1 := by linarith
      dsimp only [f1]
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _)
        (Real.rpow_nonneg (by linarith) _))]
      exact mul_le_of_le_one_right (Real.exp_nonneg _)
        (Real.rpow_le_one_of_one_le_of_nonpos ht1 (by linarith))
    have hf2_int : IntegrableOn f2 (Ioi 0) := by
      refine (hexp_int.const_mul (s / d)).mono'
        (continuous_const.aestronglyMeasurable.mul
          (((continuous_const.mul continuous_id).rexp.aestronglyMeasurable).mul hmeas_p2)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have ht1 : 1 ≤ t + 1 := by linarith
      dsimp only [f2]
      rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg hs.le hd0.le)
        (mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (by linarith) _)))]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (Real.exp_nonneg _)
          (Real.rpow_le_one_of_one_le_of_nonpos ht1 (by linarith)))
        (div_nonneg hs.le hd0.le)
    have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (f1 t + f2 t) t := fun t ht ↦ by
      have ht1 : 0 < t + 1 := by linarith [mem_Ici.mp ht]
      have hd_exp : HasDerivAt (fun x ↦ -(1 / d) * Real.exp (-s * x))
          (-(1 / d) * (-s * Real.exp (-s * t))) t := by
        have h1 : HasDerivAt (fun x ↦ -s * x) (-s) t := by
          simpa using (hasDerivAt_id t).const_mul (-s)
        exact h1.exp.const_mul (-(1 / d)) |>.congr_deriv (by ring)
      have hd_pow : HasDerivAt (fun x ↦ (x + 1) ^ (-d)) (-d * (t + 1) ^ (-d - 1)) t := by
        simpa using ((hasDerivAt_id t).add_const (1 : ℝ)).rpow_const (p := -d) (Or.inl ht1.ne')
      convert hd_exp.mul hd_pow using 1
      dsimp only [f1, f2]
      rw [show -(d + 1) = -d - 1 by ring]
      field_simp [hd0.ne']; ring
    have hF_top : Tendsto F atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun t ↦ (1 / d) * Real.exp (-s * t)) ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        have ht1 : 1 ≤ t + 1 := by linarith
        dsimp only [F]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hd0),
          abs_of_pos (Real.exp_pos _), abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
        exact mul_le_of_le_one_right (by positivity)
          (Real.rpow_le_one_of_one_le_of_nonpos ht1 (by linarith))
      · have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (-s * t)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp
            ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hs)).mpr tendsto_id)
        simpa only [mul_zero] using hexp_lim.const_mul (1 / d)
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hf1_int.add hf2_int) hF_top
    have hF0 : F 0 = -(1 / d) := by simp [F]
    rw [hF0, sub_neg_eq_add, zero_add, integral_add hf1_int hf2_int] at hftc
    have h_f2_pull : ∫ t in Ioi 0, f2 t =
        (s / d) * ∫ t in Ioi 0, Real.exp (-s * t) * (t + 1) ^ (-d) := integral_const_mul _ _
    have h_f1_eq : LaplaceTransform.realLaplaceTransform
        (fun t ↦ (max t 0 + 1) ^ (-(d + 1))) s = ∫ t in Ioi 0, f1 t := by
      rw [LaplaceTransform.realLaplaceTransform_def]
      exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
        dsimp only [f1]; rw [max_eq_left (mem_Ioi.mp ht).le]
    linarith
  have h_loc : LocallyIntegrableOn (fun t : ℝ ↦ (t + 1) ^ (-d)) (Ici 0) volume :=
    (ContinuousOn.rpow_const (f := fun t : ℝ ↦ t + 1) (p := -d)
      (continuous_id.add continuous_const).continuousOn
      fun t (ht : 0 ≤ t) ↦ Or.inl (by linarith)).locallyIntegrableOn measurableSet_Ici
  have h_tlim : Tendsto (fun t : ℝ ↦ (t + 1) ^ (-d) / (t ^ (-d) * 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ ↦ (1 + t⁻¹) ^ (-d)) atTop (𝓝 ((1 + 0) ^ (-d))) :=
      (tendsto_const_nhds.add tendsto_inv_atTop_zero).rpow_const (Or.inl (by norm_num))
    rw [add_zero, Real.one_rpow] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [mul_one, ← Real.div_rpow (by linarith) ht.le, show (t + 1) / t = 1 + t⁻¹ by
      field_simp [ht.ne']]
  have hab := (isSlowlyVarying_const zero_lt_one).tendsto_integral_exp_neg_mul_div
    measurable_const (by linarith : -1 < -d) h_loc h_tlim
  have h_gamma : -(1 / d) * (1 * Real.Gamma (-d + 1)) = Real.Gamma (-d) := by
    rw [one_mul, Real.Gamma_add_one (neg_ne_zero.mpr hd0.ne')]
    field_simp [hd0.ne']
  have h_quot : Tendsto (fun s : ℝ ↦
      (LaplaceTransform.realLaplaceTransform (fun t ↦ (max t 0 + 1) ^ (-(d + 1))) s - 1 / d) /
        s ^ d) (𝓝[>] 0) (𝓝 (Real.Gamma (-d))) := by
    have hmul := hab.const_mul (-(1 / d))
    rw [h_gamma] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [h_ibp hs, mul_one, show -(-d + 1) = d - 1 by ring, Real.rpow_sub hs, Real.rpow_one]
    field_simp [hs.ne', hd0.ne', (Real.rpow_pos_of_pos hs d).ne']; ring
  rw [isLittleO_iff_tendsto' (by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s) h0
    exact absurd h0 (Real.rpow_pos_of_pos hs d).ne')]
  have hsub := h_quot.sub (tendsto_const_nhds (x := Real.Gamma (-d)))
  rw [sub_self] at hsub
  refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  field_simp [(Real.rpow_pos_of_pos hs d).ne']; ring

/-- Explicit continuous, strictly positive, integrable counterexample for the unguarded Tauberian
claim ($d \in (0, 1)$):
$f_d(t) = (\max(t, 0) + 1)^{-(d + 1)} + w(t)$, where $w$ is `tauberianSpikePerturbation`. -/
noncomputable def tauberianCounterexample (d t : ℝ) : ℝ :=
  (max t 0 + 1) ^ (-(d + 1)) + tauberianSpikePerturbation t

/-- Definitional unfolding of `tauberianCounterexample`. -/
theorem tauberianCounterexample_def (d t : ℝ) :
    tauberianCounterexample d t =
      (max t 0 + 1) ^ (-(d + 1)) + tauberianSpikePerturbation t := rfl

/-- Continuity of `tauberianCounterexample d` on all of $\mathbb{R}$. -/
theorem continuous_tauberianCounterexample (d : ℝ) : Continuous (tauberianCounterexample d) := by
  have h1 : Continuous (fun t : ℝ ↦ (max t 0 + 1) ^ (-(d + 1))) :=
    Continuous.rpow_const (f := fun t : ℝ ↦ max t 0 + 1)
      ((continuous_id.max continuous_const).add continuous_const)
      fun t ↦ Or.inl (by linarith [le_max_right t 0])
  exact h1.add continuous_tauberianSpikePerturbation

/-- Strict positivity of `tauberianCounterexample d` on all of $\mathbb{R}$. -/
theorem tauberianCounterexample_pos (d t : ℝ) : 0 < tauberianCounterexample d t := by
  rw [tauberianCounterexample_def]
  have h1 : 0 < (max t 0 + 1) ^ (-(d + 1)) :=
    Real.rpow_pos_of_pos (by linarith [le_max_right t 0]) _
  linarith [tauberianSpikePerturbation_nonneg t]

/-- Integrability of `tauberianCounterexample d` on $(0, \infty)$ for $d > 0$. -/
theorem integrableOn_tauberianCounterexample {d : ℝ} (hd : 0 < d) :
    IntegrableOn (tauberianCounterexample d) (Ioi 0) := by
  have hbase : IntegrableOn (fun t : ℝ ↦ (max t 0 + 1) ^ (-(d + 1))) (Ioi 0) :=
    (integrableOn_add_rpow_Ioi_of_lt (a := -(d + 1)) (c := 0) (m := 1)
      (by linarith) (by norm_num)).congr_fun
      (fun t ht ↦ by dsimp only; rw [max_eq_left (mem_Ioi.mp ht).le]) measurableSet_Ioi
  exact hbase.add integrableOn_and_integral_tauberianSpikePerturbation.1

/-- For every $d \in (0, 1)$, the unilateral Laplace transform of `tauberianCounterexample d`
satisfies the small-$s$ power expansion
$\mathcal{L}_{\mathbb{R}}\{f_d\}(s) = \bigl(\frac{1}{d} + \frac{1}{3}\bigr) + \Gamma(-d) s^d +
o(s^d)$ as $s \to 0^+$. -/
theorem isLittleO_realLaplaceTransform_tauberianCounterexample {d : ℝ}
    (hd0 : 0 < d) (hd1 : d < 1) :
    (fun s ↦ LaplaceTransform.realLaplaceTransform (tauberianCounterexample d) s -
      ((1 / d + 1 / 3) + Real.Gamma (-d) * s ^ d)) =o[𝓝[>] 0] fun s ↦ s ^ d := by
  have h1 := isLittleO_realLaplaceTransform_shifted_rpow hd0 hd1
  have h2 := isLittleO_realLaplaceTransform_spike hd1
  refine (h1.add h2).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  have hb_int : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-s * t) * (max t 0 + 1) ^ (-(d + 1))) (Ioi 0) := by
    have h0 : IntegrableOn (fun t : ℝ ↦ (max t 0 + 1) ^ (-(d + 1))) (Ioi 0) :=
      (integrableOn_add_rpow_Ioi_of_lt (a := -(d + 1)) (c := 0) (m := 1)
        (by linarith) (by norm_num)).congr_fun
        (fun t ht ↦ by dsimp only; rw [max_eq_left (mem_Ioi.mp ht).le]) measurableSet_Ioi
    exact integrableOn_exp_neg_mul_of_le (s₀ := 0) hs.le
      (h0.congr_fun (fun t _ ↦ by simp) measurableSet_Ioi)
  have hw_int : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-s * t) * tauberianSpikePerturbation t) (Ioi 0) :=
    integrableOn_exp_neg_mul_of_le (s₀ := 0) hs.le
      (integrableOn_and_integral_tauberianSpikePerturbation.1.congr_fun
        (fun t _ ↦ by simp) measurableSet_Ioi)
  have h_add : LaplaceTransform.realLaplaceTransform (tauberianCounterexample d) s =
      LaplaceTransform.realLaplaceTransform (fun t ↦ (max t 0 + 1) ^ (-(d + 1))) s +
        LaplaceTransform.realLaplaceTransform tauberianSpikePerturbation s := by
    rw [LaplaceTransform.realLaplaceTransform_def, LaplaceTransform.realLaplaceTransform_def,
      LaplaceTransform.realLaplaceTransform_def, ← integral_add hb_int hw_int]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [tauberianCounterexample_def]; ring
  rw [h_add]; ring

/-- Along the sequence $t_n = n + 1/2 \to +\infty$, `tauberianCounterexample d` stays strictly
above $1$, and hence does not converge to $0$ as $t \to +\infty$. -/
theorem not_tendsto_tauberianCounterexample_zero (d : ℝ) :
    (∀ n : ℕ, 1 < tauberianCounterexample d ((n : ℝ) + 1 / 2)) ∧
      ¬ Tendsto (tauberianCounterexample d) atTop (𝓝 0) := by
  have hgt : ∀ n : ℕ, 1 < tauberianCounterexample d ((n : ℝ) + 1 / 2) := fun n ↦ by
    rw [tauberianCounterexample_def, tauberianSpikePerturbation_add_half]
    have hpos : 0 < (max ((n : ℝ) + 1 / 2) 0 + 1) ^ (-(d + 1)) :=
      Real.rpow_pos_of_pos (by linarith [le_max_right ((n : ℝ) + 1 / 2) 0]) _
    linarith
  refine ⟨hgt, fun hlim ↦ ?_⟩
  have hseq : Tendsto (fun n : ℕ ↦ tauberianCounterexample d ((n : ℝ) + 1 / 2)) atTop (𝓝 0) :=
    hlim.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hseq.eventually (Metric.ball_mem_nhds 0 one_pos))
  have hlt := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_pos (zero_lt_one.trans (hgt N))] at hlt
  linarith [hgt N]

/-- Counterexample to the unguarded Tauberian claim: for every $d \in (0, 1)$ and every constant
$K \in \mathbb{R}$, `tauberianCounterexample d` is continuous, strictly positive, and integrable on
$(0, \infty)$ with
$\mathcal{L}_{\mathbb{R}}\{f_d\}(s) = \bigl(\frac{1}{d} + \frac{1}{3}\bigr) + \Gamma(-d) s^d +
o(s^d)$ as $s \to 0^+$, yet $f_d(t)$ is NOT asymptotically equivalent to $K t^{-(d + 1)}$ as
$t \to +\infty$. -/
theorem not_isEquivalent_tauberianCounterexample_rpow {d : ℝ} (hd0 : 0 < d) (K : ℝ) :
    ¬ (tauberianCounterexample d ~[atTop] fun t ↦ K * t ^ (-(d + 1))) := by
  intro heq
  have hg0 : Tendsto (fun t : ℝ ↦ K * t ^ (-(d + 1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (by linarith : 0 < d + 1)).const_mul K
  exact (not_tendsto_tauberianCounterexample_zero d).2 (heq.symm.tendsto_nhds hg0)

/-- Repaired Karamata + monotone-density Tauberian theorem in the singular case ($-1 < d < 0$):
if $f$ is locally integrable on $[0, \infty)$, $f(t) \ge 0$ for $t > 0$,
$\mathrm{e}^{-s t} f(t)$ is integrable on $(0, \infty)$ for every $s > 0$, $f$ is monotone or
antitone on $[T_0, \infty)$, and $\mathcal{L}_{\mathbb{R}}\{f\}(s) \sim c s^d$ as $s \to 0^+$ with
$c > 0$ and $-1 < d < 0$, then $f(t) \sim \frac{c}{\Gamma(-d)} t^{-(d + 1)}$ as $t \to +\infty$. -/
theorem isEquivalent_of_realLaplaceTransform_rpow_of_monotone {f : ℝ → ℝ} {c d T₀ : ℝ}
    (hc : 0 < c) (hd_gt : -1 < d) (hd_lt : d < 0)
    (hloc : LocallyIntegrableOn f (Ici 0) volume)
    (hint : ∀ s > 0, IntegrableOn (fun t ↦ Real.exp (-s * t) * f t) (Ioi 0) volume)
    (hf0 : ∀ t > 0, 0 ≤ f t)
    (hmono : MonotoneOn f (Ici T₀) ∨ AntitoneOn f (Ici T₀))
    (hlap : LaplaceTransform.realLaplaceTransform f ~[𝓝[>] 0] fun s ↦ c * s ^ d) :
    f ~[atTop] fun t ↦ (c / Real.Gamma (-d)) * t ^ (-(d + 1)) := by
  let ρ : ℝ := -d
  have hρ : 0 < ρ := neg_pos.mpr hd_lt
  have hΓρ1 : 0 < Real.Gamma (ρ + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hL : IsSlowlyVarying (fun _ : ℝ ↦ (1 : ℝ)) := isSlowlyVarying_const zero_lt_one
  have hlap' : (fun s : ℝ ↦ ∫ t in Ioi 0, Real.exp (-s * t) * f t) ~[𝓝[>] 0]
      fun s ↦ c * s ^ (-ρ) * 1 :=
    hlap.trans (EventuallyEq.isEquivalent (Eventually.of_forall fun s ↦ by simp [ρ]))
  have hint_eq := hL.isEquivalent_integral_of_isEquivalent_laplace hρ.le hc hloc hint hf0 hlap'
  let T₁ : ℝ := max 0 T₀
  have hT₁_nonneg : 0 ≤ T₁ := le_max_left 0 T₀
  have hT₁_ge : T₀ ≤ T₁ := le_max_right 0 T₀
  have h_shift : (fun x : ℝ ↦ ∫ t in T₁..x, f t) ~[atTop]
      fun x ↦ (c / Real.Gamma (ρ + 1)) * x ^ ρ * 1 := by
    let C₀ : ℝ := ∫ t in (0 : ℝ)..T₁, f t
    have h_norm_top :
        Tendsto (fun x : ℝ ↦ ‖(c / Real.Gamma (ρ + 1)) * x ^ ρ * 1‖) atTop atTop := by
      refine ((tendsto_rpow_atTop hρ).const_mul_atTop (div_pos hc hΓρ1)).congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      rw [mul_one, Real.norm_of_nonneg (mul_nonneg (div_pos hc hΓρ1).le (Real.rpow_nonneg hx ρ))]
    have hconst_o : (fun _ : ℝ ↦ C₀) =o[atTop]
        fun x : ℝ ↦ (c / Real.Gamma (ρ + 1)) * x ^ ρ * 1 :=
      isLittleO_const_left.2 (Or.inr h_norm_top)
    rw [IsEquivalent]
    refine (hint_eq.isLittleO.sub hconst_o).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop T₁] with x hx
    have hi1 : IntervalIntegrable f volume 0 T₁ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT₁_nonneg).mpr
        (hloc.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc)
    have hi2 : IntervalIntegrable f volume T₁ x :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr
        (hloc.integrableOn_compact_subset (fun u hu ↦ hT₁_nonneg.trans hu.1) isCompact_Icc)
    have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    dsimp only [C₀, Pi.sub_apply]; linarith
  have hmono₁ : MonotoneOn f (Ici T₁) ∨ AntitoneOn f (Ici T₁) :=
    hmono.imp (fun hm ↦ hm.mono (Ici_subset_Ici.mpr hT₁_ge))
      (fun ha ↦ ha.mono (Ici_subset_Ici.mpr hT₁_ge))
  have hmd := hL.isEquivalent_of_integral_isEquivalent_of_monotone (div_pos hc hΓρ1) hρ hmono₁
    (hloc.mono_set (Ici_subset_Ici.mpr hT₁_nonneg)) h_shift
  refine hmd.trans (EventuallyEq.isEquivalent (Eventually.of_forall fun t ↦ ?_))
  have hγ : Real.Gamma (ρ + 1) = ρ * Real.Gamma ρ := Real.Gamma_add_one hρ.ne'
  dsimp only
  rw [mul_one, hγ, show ρ - 1 = -(d + 1) by dsimp only [ρ]; ring]
  dsimp only [ρ]
  have hΓ_ne : Real.Gamma (-d) ≠ 0 := (Real.Gamma_pos_of_pos hρ).ne'
  field_simp [hd_lt.ne, hΓ_ne]

private lemma tendsto_realLaplaceTransform_nhdsGT_zero {f : ℝ → ℝ}
    (hint : IntegrableOn f (Ioi 0)) :
    Tendsto (LaplaceTransform.realLaplaceTransform f) (𝓝[>] 0) (𝓝 (∫ t in Ioi 0, f t)) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hmeas : ∀ᶠ s in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (fun t ↦ Real.exp (-s * t) * f t) μ :=
    Eventually.of_forall fun s ↦
      ((continuous_const.mul continuous_id).rexp.aestronglyMeasurable).mul hint.aestronglyMeasurable
  have hbd : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ᵐ t ∂μ, ‖Real.exp (-s * t) * f t‖ ≤ ‖f t‖ := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))
  have hlim : ∀ᵐ t ∂μ, Tendsto (fun s : ℝ ↦ Real.exp (-s * t) * f t) (𝓝[>] 0) (𝓝 (f t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    have hcont : Continuous (fun s : ℝ ↦ Real.exp (-s * t) * f t) := by fun_prop
    simpa using hcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  exact tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖f t‖) hmeas hbd hint.norm hlim

private lemma realLaplaceTransform_tail_integral {f : ℝ → ℝ}
    (hint : IntegrableOn f (Ioi 0)) (hf0 : ∀ t > 0, 0 ≤ f t) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * ∫ u in Ioi t, f u) (Ioi 0) ∧
      LaplaceTransform.realLaplaceTransform (fun t ↦ ∫ u in Ioi t, f u) s =
        ((∫ u in Ioi 0, f u) - LaplaceTransform.realLaplaceTransform f s) / s := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let K : ℝ → ℝ → ℝ := fun t u ↦ if t < u then Real.exp (-s * t) * f u else 0
  have hK_meas : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ) := by
    rw [show Function.uncurry K =
      {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p ↦ Real.exp (-s * p.1) * f p.2) by
        ext ⟨t, u⟩; simp [K, indicator]]
    exact (((continuous_const.mul continuous_fst).rexp.aestronglyMeasurable).mul
      hint.aestronglyMeasurable.comp_snd).indicator
      (isOpen_lt continuous_fst continuous_snd).measurableSet
  have h_col_ind : ∀ u : ℝ,
      (fun t ↦ K t u) = (Iio u).indicator (fun t ↦ f u * Real.exp (-s * t)) := fun u ↦ by
    ext t; dsimp only [K]
    by_cases htu : t < u
    · rw [ite_eq_left htu, indicator_of_mem htu, mul_comm]
    · rw [ite_eq_right htu, indicator_of_notMem htu]
  have h_row_ind : ∀ t : ℝ,
      (fun u ↦ K t u) = (Ioi t).indicator (fun u ↦ Real.exp (-s * t) * f u) := fun t ↦ by
    ext u; dsimp only [K]
    by_cases htu : t < u
    · rw [ite_eq_left htu, indicator_of_mem htu]
    · rw [ite_eq_right htu, indicator_of_notMem htu]
  have h_col_int : ∀ u > (0 : ℝ), Integrable (fun t ↦ K t u) μ := fun u _ ↦ by
    rw [h_col_ind u, integrable_indicator_iff measurableSet_Iio]
    change IntegrableOn (fun t ↦ f u * Real.exp (-s * t)) (Iio u) (volume.restrict (Ioi 0))
    rw [IntegrableOn, Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi]
    exact (((continuous_const.mul continuous_id).rexp.continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self).const_mul (f u)
  have h_exp_iv : ∀ u > (0 : ℝ),
      ∫ t in (0 : ℝ)..u, Real.exp (-s * t) = (1 - Real.exp (-s * u)) / s := fun u _ ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x ↦ -Real.exp (-s * x) / s) (f' := fun x ↦ Real.exp (-s * x)) (a := 0) (b := u)
      (fun x _ ↦ by
        have h1 : HasDerivAt (fun y ↦ -s * y) (-s) x := by
          simpa using (hasDerivAt_id x).const_mul (-s)
        exact h1.exp.neg.div_const s |>.congr_deriv (by field_simp [hs.ne']))
      ((continuous_const.mul continuous_id).rexp.intervalIntegrable 0 u)
    rw [hftc, mul_zero, Real.exp_zero]; ring
  have h_col_eq : ∀ u > (0 : ℝ),
      ∫ t, K t u ∂μ = f u * ((1 - Real.exp (-s * u)) / s) := fun u hu ↦ by
    rw [h_col_ind u, integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi, integral_const_mul,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu.le, h_exp_iv u hu]
  have h_row_eq : ∀ t > (0 : ℝ),
      ∫ u, K t u ∂μ = Real.exp (-s * t) * ∫ u in Ioi t, f u := fun t ht ↦ by
    rw [h_row_ind t, integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi ht.le),
      integral_const_mul]
  have hK_nn : ∀ t > (0 : ℝ), ∀ u > (0 : ℝ), ‖K t u‖ = K t u := fun t _ u hu ↦ by
    dsimp only [K]; split_ifs
    · exact Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hf0 u hu))
    · exact norm_zero
  have h_col_int_u : Integrable (fun u ↦ f u * ((1 - Real.exp (-s * u)) / s)) μ := by
    refine (hint.const_mul (1 / s)).mono'
      (hint.aestronglyMeasurable.mul
        ((continuous_const.sub (continuous_const.mul continuous_id).rexp).div_const
          s).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    have hexp_le : Real.exp (-s * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h1_sub : 1 - Real.exp (-s * u) ≤ 1 := by linarith [Real.exp_pos (-s * u)]
    rw [Real.norm_of_nonneg (mul_nonneg (hf0 u hu) (div_nonneg (sub_nonneg.mpr hexp_le) hs.le)),
      mul_div_assoc', mul_comm (1 / s), one_div, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (hf0 u hu) h1_sub) hs.le
  have hG : Integrable (Function.uncurry K) (μ.prod μ) :=
    (integrable_prod_iff' hK_meas).mpr ⟨(ae_restrict_mem measurableSet_Ioi).mono h_col_int,
      h_col_int_u.congr ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ by
        dsimp only [Function.uncurry]
        rw [← h_col_eq u hu]
        exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ (hK_nn t ht u hu).symm)⟩
  have hint_tail : IntegrableOn (fun t ↦ Real.exp (-s * t) * ∫ u in Ioi t, f u) (Ioi 0) :=
    hG.integral_prod_left.congr ((ae_restrict_mem measurableSet_Ioi).mono h_row_eq)
  refine ⟨hint_tail, ?_⟩
  have hswap := integral_integral_swap hG
  have hL : ∫ t, (∫ u, K t u ∂μ) ∂μ =
      LaplaceTransform.realLaplaceTransform (fun t ↦ ∫ u in Ioi t, f u) s :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ h_row_eq t ht
  have hexp_f : IntegrableOn (fun u ↦ Real.exp (-s * u) * f u) (Ioi 0) :=
    integrableOn_exp_neg_mul_of_le (s₀ := 0) hs.le
      (hint.congr_fun (fun u _ ↦ by simp) measurableSet_Ioi)
  have hR : ∫ u, (∫ t, K t u ∂μ) ∂μ =
      ((∫ u in Ioi 0, f u) - LaplaceTransform.realLaplaceTransform f s) / s := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun u hu ↦ h_col_eq u hu),
      setIntegral_congr_fun measurableSet_Ioi
        (fun u _ ↦ show f u * ((1 - Real.exp (-s * u)) / s) =
          (f u - Real.exp (-s * u) * f u) / s by ring),
      integral_div, integral_sub hint hexp_f, LaplaceTransform.realLaplaceTransform_def]
  exact hL.symm.trans (hswap.trans hR)

private lemma isEquivalent_of_tail_integral_isEquivalent_of_antitone {f : ℝ → ℝ} {A d T₀ : ℝ}
    (hA : 0 < A) (hd : 0 < d) (hint : IntegrableOn f (Ioi 0))
    (hanti : AntitoneOn f (Ici T₀))
    (htail : (fun t ↦ ∫ u in Ioi t, f u) ~[atTop] fun t ↦ A * t ^ (-d)) :
    f ~[atTop] fun t ↦ A * d * t ^ (-(d + 1)) := by
  let F : ℝ → ℝ := fun t ↦ ∫ u in Ioi t, f u
  have hF_lim : Tendsto (fun t ↦ F t / t ^ (-d)) atTop (𝓝 A) := by
    have h1 := ((isEquivalent_iff_tendsto_one (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact mul_ne_zero hA.ne' (Real.rpow_pos_of_pos ht _).ne')).mp htail).const_mul A
    rw [mul_one] at h1
    exact h1.congr fun t ↦ by dsimp only [Pi.div_apply, F]; field_simp [hA.ne']
  have h_lim : Tendsto (fun t ↦ f t / t ^ (-(d + 1))) atTop (𝓝 (A * d)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hd_deriv : HasDerivAt (fun x : ℝ ↦ x ^ (-d)) (-d) 1 := by
      simpa using Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := -d) (Or.inl one_ne_zero)
    have hslope : Tendsto (fun x : ℝ ↦ A * ((1 - x ^ (-d)) / (x - 1))) (𝓝[≠] 1) (𝓝 (A * d)) := by
      have h1 : Tendsto (fun x : ℝ ↦ (-A) * ((x ^ (-d) - 1) / (x - 1))) (𝓝[≠] 1)
          (𝓝 ((-A) * (-d))) :=
        ((hasDerivAt_iff_tendsto_slope.mp hd_deriv).congr fun x ↦ by
          simp [slope_def_field]).const_mul (-A)
      rw [neg_mul_neg] at h1
      exact h1.congr fun x ↦ by ring
    obtain ⟨r, hr_ball, hr_Ioo⟩ := ((hslope.mono_left
      (nhdsWithin_mono 1 (s := Iio 1) fun _ hx ↦ hx.ne)).eventually
      (Metric.ball_mem_nhds _ (half_pos hε)) |>.and (Ioo_mem_nhdsLT zero_lt_one)).exists
    obtain ⟨s, hs_ball, hs_gt⟩ := ((hslope.mono_left
      (nhdsWithin_mono 1 (s := Ioi 1) fun _ hx ↦ hx.ne')).eventually
      (Metric.ball_mem_nhds _ (half_pos hε)) |>.and self_mem_nhdsWithin).exists
    have hs_pos : 0 < s := zero_lt_one.trans hs_gt
    have h_diff_lim : ∀ c > (0 : ℝ),
        Tendsto (fun t ↦ (F t - F (c * t)) / t ^ (-d)) atTop (𝓝 (A * (1 - c ^ (-d)))) :=
      fun c hc ↦ by
        have hFc : Tendsto (fun t ↦ F (c * t) / t ^ (-d)) atTop (𝓝 (A * c ^ (-d))) := by
          refine ((hF_lim.comp (tendsto_id.const_mul_atTop hc)).mul_const (c ^ (-d))).congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          dsimp only [Function.comp_apply, id_eq]
          rw [Real.mul_rpow hc.le ht.le]
          field_simp [(Real.rpow_pos_of_pos hc (-d)).ne', (Real.rpow_pos_of_pos ht (-d)).ne']
        simpa only [sub_div, mul_sub, mul_one] using hF_lim.sub hFc
    have hBs : Tendsto (fun t ↦ (F t - F (s * t)) / t ^ (-d) / (s - 1)) atTop
        (𝓝 (A * ((1 - s ^ (-d)) / (s - 1)))) := by
      simpa only [mul_div_assoc] using (h_diff_lim s hs_pos).div_const (s - 1)
    have hAr : Tendsto (fun t ↦ (F (r * t) - F t) / t ^ (-d) / (1 - r)) atTop
        (𝓝 (A * ((1 - r ^ (-d)) / (r - 1)))) := by
      have h1 : Tendsto (fun t ↦ (F t - F (r * t)) / t ^ (-d) / (r - 1)) atTop
          (𝓝 (A * ((1 - r ^ (-d)) / (r - 1)))) := by
        simpa only [mul_div_assoc] using (h_diff_lim r hr_Ioo.1).div_const (r - 1)
      refine h1.congr fun t ↦ ?_
      have hr1 : r - 1 ≠ 0 := (sub_neg.mpr hr_Ioo.2).ne
      have h1r : 1 - r ≠ 0 := (sub_pos.mpr hr_Ioo.2).ne'
      field_simp [hr1, h1r]; ring
    rw [Real.dist_eq] at hr_ball hs_ball
    obtain ⟨X, hX⟩ := eventually_atTop.mp <|
      (eventually_ge_atTop (max 1 (max T₀ (T₀ / r)))).and <|
        (hBs.eventually (Ioi_mem_nhds (by linarith [(abs_lt.mp hs_ball).1] :
          A * d - ε < A * ((1 - s ^ (-d)) / (s - 1))))).and
        (hAr.eventually (Iio_mem_nhds (by linarith [(abs_lt.mp hr_ball).2] :
          A * ((1 - r ^ (-d)) / (r - 1)) < A * d + ε)))
    refine ⟨X, fun t ht ↦ ?_⟩
    obtain ⟨ht_ge, hBs_gt, hAr_lt⟩ := hX t ht
    have ht1 : 1 ≤ t := (le_max_left _ _).trans ht_ge
    have ht0 : 0 < t := zero_lt_one.trans_le ht1
    have ht_T₀ : T₀ ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht_ge)
    have hrt_T₀ : T₀ ≤ r * t := by
      rw [mul_comm]
      exact (div_le_iff₀ hr_Ioo.1).mp ((le_max_right _ _).trans ((le_max_right _ _).trans ht_ge))
    have hrt_pos : 0 < r * t := mul_pos hr_Ioo.1 ht0
    have hrt_le : r * t ≤ t := by nlinarith [hr_Ioo.2]
    have hst_ge : t ≤ s * t := by nlinarith [hs_gt]
    have hpow_mul : t ^ (-(d + 1)) * t = t ^ (-d) := by
      rw [← Real.rpow_add_one ht0.ne', show -(d + 1) + 1 = -d by ring]
    have h_low : (F t - F (s * t)) / t ^ (-d) / (s - 1) ≤ f t / t ^ (-(d + 1)) := by
      have hu := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hint.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ht0.le)))
        (hint.mono_set (Ioi_subset_Ioi (ht0.le.trans hst_ge)))
      rw [Ioc_union_Ioi_eq_Ioi hst_ge] at hu
      have hsub : F t - F (s * t) = ∫ u in Ioc t (s * t), f u := by dsimp only [F]; linarith
      have hmono_int : ∫ u in Ioc t (s * t), f u ≤ (s - 1) * t * f t := by
        have hle := setIntegral_mono_on (s := Ioc t (s * t))
          (hint.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ht0.le)))
          (integrableOn_const (hs := by simp)) measurableSet_Ioc fun u hu ↦
            hanti ht_T₀ (ht_T₀.trans hu.1.le) hu.1.le
        rw [setIntegral_const, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hst_ge),
          smul_eq_mul, show s * t - t = (s - 1) * t by ring] at hle
        exact hle
      have hden_pos : 0 < t ^ (-d) * (s - 1) :=
        mul_pos (Real.rpow_pos_of_pos ht0 (-d)) (sub_pos.mpr hs_gt)
      rw [div_div, hsub]
      calc (∫ u in Ioc t (s * t), f u) / (t ^ (-d) * (s - 1))
          ≤ ((s - 1) * t * f t) / (t ^ (-d) * (s - 1)) :=
            div_le_div_of_nonneg_right hmono_int hden_pos.le
        _ = f t / t ^ (-(d + 1)) := by
            rw [← hpow_mul]
            field_simp [(sub_pos.mpr hs_gt).ne', ht0.ne',
              (Real.rpow_pos_of_pos ht0 (-(d + 1))).ne']
    have h_high : f t / t ^ (-(d + 1)) ≤ (F (r * t) - F t) / t ^ (-d) / (1 - r) := by
      have hu := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hint.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hrt_pos.le)))
        (hint.mono_set (Ioi_subset_Ioi ht0.le))
      rw [Ioc_union_Ioi_eq_Ioi hrt_le] at hu
      have hsub : F (r * t) - F t = ∫ u in Ioc (r * t) t, f u := by dsimp only [F]; linarith
      have hmono_int : (1 - r) * t * f t ≤ ∫ u in Ioc (r * t) t, f u := by
        have hle := setIntegral_mono_on (s := Ioc (r * t) t) (integrableOn_const (hs := by simp))
          (hint.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hrt_pos.le)))
          measurableSet_Ioc fun u hu ↦ hanti (hrt_T₀.trans hu.1.le) ht_T₀ hu.2
        rw [setIntegral_const, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hrt_le),
          smul_eq_mul, show t - r * t = (1 - r) * t by ring] at hle
        exact hle
      have hden_pos : 0 < t ^ (-d) * (1 - r) :=
        mul_pos (Real.rpow_pos_of_pos ht0 (-d)) (sub_pos.mpr hr_Ioo.2)
      rw [div_div, hsub]
      calc f t / t ^ (-(d + 1))
          = ((1 - r) * t * f t) / (t ^ (-d) * (1 - r)) := by
            rw [← hpow_mul]
            field_simp [(sub_pos.mpr hr_Ioo.2).ne', ht0.ne',
              (Real.rpow_pos_of_pos ht0 (-(d + 1))).ne']
        _ ≤ (∫ u in Ioc (r * t) t, f u) / (t ^ (-d) * (1 - r)) :=
            div_le_div_of_nonneg_right hmono_int hden_pos.le
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  refine isEquivalent_of_tendsto_one ?_
  have h1 := h_lim.div_const (A * d)
  rw [div_self (mul_pos hA hd).ne'] at h1
  exact h1.congr fun t ↦ by dsimp only [Pi.div_apply]; field_simp [(mul_pos hA hd).ne']

/-- Repaired Karamata + tail-monotone-density Tauberian theorem in the integrable subtracted case
($0 < d < 1$): if $f$ is integrable on $(0, \infty)$, $f(t) \ge 0$ for $t > 0$, $f$ is antitone on
$[T_0, \infty)$, and $\mathcal{L}_{\mathbb{R}}\{f\}(s) = c_0 + c s^d + o(s^d)$ as $s \to 0^+$ with
$0 < d < 1$ and $c < 0$, then $\int_0^\infty f(t)\,\mathrm{d}t = c_0$ and
$f(t) \sim \frac{c}{\Gamma(-d)} t^{-(d + 1)}$ as $t \to +\infty$. -/
theorem integral_and_isEquivalent_of_realLaplaceTransform_sub_rpow_of_antitone
    {f : ℝ → ℝ} {c₀ c d T₀ : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (hc : c < 0)
    (hint : IntegrableOn f (Ioi 0)) (hf0 : ∀ t > 0, 0 ≤ f t)
    (hanti : AntitoneOn f (Ici T₀))
    (hlap : (fun s ↦ LaplaceTransform.realLaplaceTransform f s - (c₀ + c * s ^ d)) =o[𝓝[>] 0]
      fun s ↦ s ^ d) :
    (∫ t in Ioi 0, f t = c₀) ∧
      (f ~[atTop] fun t ↦ (c / Real.Gamma (-d)) * t ^ (-(d + 1))) := by
  have hs_d_zero : Tendsto (fun s : ℝ ↦ s ^ d) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun s : ℝ ↦ s ^ d) 0 :=
      Real.continuousAt_rpow_const 0 d (Or.inr hd0.le)
    simpa only [Real.zero_rpow hd0.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlap_lim : Tendsto (LaplaceTransform.realLaplaceTransform f) (𝓝[>] 0) (𝓝 c₀) := by
    have hdiff := hlap.trans_tendsto hs_d_zero
    have hpoly : Tendsto (fun s : ℝ ↦ c₀ + c * s ^ d) (𝓝[>] 0) (𝓝 (c₀ + c * 0)) :=
      tendsto_const_nhds.add (hs_d_zero.const_mul c)
    rw [mul_zero, add_zero] at hpoly
    simpa only [sub_add_cancel, zero_add] using hdiff.add hpoly
  have hc₀_eq : ∫ t in Ioi 0, f t = c₀ :=
    tendsto_nhds_unique (tendsto_realLaplaceTransform_nhdsGT_zero hint) hlap_lim
  refine ⟨hc₀_eq, ?_⟩
  let F : ℝ → ℝ := fun t ↦ ∫ u in Ioi t, f u
  let c₁ : ℝ := -c
  have hc₁ : 0 < c₁ := neg_pos.mpr hc
  have hF_nn : ∀ t > (0 : ℝ), 0 ≤ F t := fun t ht ↦
    setIntegral_nonneg measurableSet_Ioi fun u hu ↦ hf0 u (ht.trans hu)
  have hF_anti : AntitoneOn F (Ici 0) := fun t₁ ht₁ t₂ _ h12 ↦
    setIntegral_mono_set (hint.mono_set (Ioi_subset_Ioi ht₁))
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ hf0 u (ht₁.trans_lt hu))
      (Eventually.of_forall (Ioi_subset_Ioi h12))
  have hF_loc : LocallyIntegrableOn F (Ici 0) volume := by
    have hf_Ici : IntegrableOn f (Ici 0) := (integrableOn_Ici_iff_integrableOn_Ioi).mpr hint
    refine ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ici
    have h_eq : EqOn F (fun t ↦ c₀ - ∫ u in (0 : ℝ)..t, f u) (Ici 0) := fun t (ht : 0 ≤ t) ↦ by
      dsimp only [F]
      rw [intervalIntegral.integral_of_le ht]
      have hu := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi ht))
      rw [Ioc_union_Ioi_eq_Ioi ht, hc₀_eq] at hu
      linarith
    refine ContinuousOn.congr ?_ h_eq
    intro x (hx : 0 ≤ x)
    have hi : IntervalIntegrable f volume 0 (x + 1) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
        (hf_Ici.mono_set Icc_subset_Ici_self)
    have hcont_iv : ContinuousOn (fun y ↦ c₀ - ∫ u in (0 : ℝ)..y, f u) (Icc 0 (x + 1)) :=
      continuousOn_const.sub (uIcc_of_le (by linarith : (0 : ℝ) ≤ x + 1) ▸
        intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc)
    exact (hcont_iv x ⟨hx, by linarith⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Iio (x + 1), isOpen_Iio, mem_Iio.mpr (by linarith),
        fun y hy ↦ ⟨hy.2, hy.1.le⟩⟩)
  let ρ : ℝ := 1 - d
  have hρ : 0 < ρ := sub_pos.mpr hd1
  have hF_lap_eq : (fun s : ℝ ↦ ∫ t in Ioi 0, Real.exp (-s * t) * F t) ~[𝓝[>] 0]
      fun s ↦ c₁ * s ^ (-ρ) * 1 := by
    rw [IsEquivalent]
    have h_num : (fun s ↦ (c₀ - LaplaceTransform.realLaplaceTransform f s) - c₁ * s ^ d) =o[𝓝[>] 0]
        fun s ↦ s ^ d := by
      refine (isLittleO_neg_left.mpr hlap).congr' ?_ EventuallyEq.rfl
      filter_upwards with s; dsimp only [c₁]; ring
    rw [isLittleO_iff_tendsto' (by
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s) h0
      exact absurd h0 (mul_pos (mul_pos hc₁ (Real.rpow_pos_of_pos hs (-ρ))) zero_lt_one).ne')]
    have hq := (isLittleO_iff_tendsto' (by
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s) h0
      exact absurd h0 (Real.rpow_pos_of_pos hs d).ne')).mp h_num
    have hq_div := hq.div_const c₁
    rw [zero_div] at hq_div
    refine hq_div.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    have h_fub := (realLaplaceTransform_tail_integral hint hf0 hs).2
    rw [hc₀_eq, LaplaceTransform.realLaplaceTransform_def] at h_fub
    dsimp only [Pi.sub_apply, F]
    rw [h_fub, mul_one, show -ρ = d - 1 by dsimp only [ρ]; ring, Real.rpow_sub hs, Real.rpow_one]
    field_simp [hs.ne', hc₁.ne', (Real.rpow_pos_of_pos hs d).ne']
  have hL : IsSlowlyVarying (fun _ : ℝ ↦ (1 : ℝ)) := isSlowlyVarying_const zero_lt_one
  have hF_int := hL.isEquivalent_integral_of_isEquivalent_laplace hρ.le hc₁ hF_loc
    (fun s hs ↦ (realLaplaceTransform_tail_integral hint hf0 hs).1) hF_nn hF_lap_eq
  have hΓρ1 : 0 < Real.Gamma (ρ + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hF_asymp := hL.isEquivalent_of_integral_isEquivalent_of_monotone (div_pos hc₁ hΓρ1) hρ
    (Or.inr hF_anti) hF_loc hF_int
  have hF_clean : F ~[atTop] fun t ↦ (c₁ / Real.Gamma (1 - d)) * t ^ (-d) := by
    refine hF_asymp.trans (EventuallyEq.isEquivalent (Eventually.of_forall fun t ↦ ?_))
    have hγ : Real.Gamma (ρ + 1) = ρ * Real.Gamma ρ := Real.Gamma_add_one hρ.ne'
    dsimp only
    rw [mul_one, hγ, show ρ - 1 = -d by dsimp only [ρ]; ring]
    dsimp only [ρ]
    field_simp [hρ.ne', (Real.Gamma_pos_of_pos hρ).ne']
  have hA_pos : 0 < c₁ / Real.Gamma (1 - d) := div_pos hc₁ (Real.Gamma_pos_of_pos hρ)
  refine (isEquivalent_of_tail_integral_isEquivalent_of_antitone hA_pos hd0 hint hanti
    hF_clean).trans (EventuallyEq.isEquivalent (Eventually.of_forall fun t ↦ ?_))
  have hγ_neg : Real.Gamma (1 - d) = -d * Real.Gamma (-d) := by
    simpa only [show -d + 1 = 1 - d by ring] using Real.Gamma_add_one (neg_ne_zero.mpr hd0.ne')
  have hΓneg_ne : Real.Gamma (-d) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hγ_neg; exact (Real.Gamma_pos_of_pos hρ).ne' hγ_neg
  dsimp only [c₁]
  rw [hγ_neg]
  field_simp [hd0.ne', hΓneg_ne]

end Papers.arxiv_2408_06369
