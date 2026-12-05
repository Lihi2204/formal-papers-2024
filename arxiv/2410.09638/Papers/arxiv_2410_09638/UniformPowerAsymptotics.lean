module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El-Mahdi El-Mhamdi, Lê-Nguyên Hoang, "On
   Goodhart's law, with an application to value alignment", arXiv:2410.09638 (v1),
   https://arxiv.org/abs/2410.09638. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09638.Model
public import Papers.arxiv_2410_09638.ParetoIntegrals
public import Papers.arxiv_2410_09638.UniformPowerMoments
public import TauCeti.Probability.Distributions.Pareto.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.IntermediateValue

/-!
# Bounded Goal and Power-Law Discrepancy: Small-Quantile Asymptotics

This module formalizes the small-quantile ($\alpha \to 0^+$) regime of the bounded-goal,
power-law-discrepancy model $M = G + \xi$ ($G \sim \mathrm{Uniform}(0, 1)$,
$\xi \sim \mathrm{Pareto}(\eta, \beta - 1)$ with $\eta > 0$ and $\beta > 3$) in Section 3.3
(`results.tex`, lines 66–69, `\label{th:uniform_power}`) and Appendix D (`appendix.tex`, lines
466–656, `\label{app:uniform_power}`, Lemmas 20–22) of El-Mahdi El-Mhamdi and Lê-Nguyên Hoang,
*"On Goodhart's law, with an application to value alignment"* (`arXiv:2410.09638v1`).

## Main declarations

* `Papers.«arxiv-2410.09638».tendsto_uniformPower_threshold`,
  `Papers.«arxiv-2410.09638».tendsto_uniformPower_threshold_div`: quantile threshold divergence and
  asymptotic scaling $m_\alpha \sim \eta \alpha^{-1/(\beta - 1)}$ as $\alpha \to 0^+$ (Lemma 20).
* `Papers.«arxiv-2410.09638».uniformPower_moments_asymptotic`: asymptotic expansions of conditioned
  first, second, and cross moments as $m \to +\infty$ and $\alpha \to 0^+$ (Lemma 21).
* `Papers.«arxiv-2410.09638».uniformPower_var_cov_asymptotic`: asymptotic expansions of conditioned
  variances and covariances as $\alpha \to 0^+$ (Lemma 22).
* `Papers.«arxiv-2410.09638».theorem_uniform_power_general`,
  `Papers.«arxiv-2410.09638».theorem_uniform_power`,
  `Papers.«arxiv-2410.09638».theorem_uniform_power_calibrated`: asymptotic decay of the conditioned
  correlation $\rho_\alpha$ as $\alpha \to 0^+$ (Theorem 3, `\label{th:uniform_power}`).

## Source correspondence

* Section 3.3 (`results.tex`, lines 66–69,
`\label{th:uniform_power}`):
  `theorem_uniform_power_general`, `theorem_uniform_power`, `theorem_uniform_power_calibrated`.
* Appendix D (`appendix.tex`, `\label{app:uniform_power}`, lines
  466–656): Lemma 20 (`tendsto_uniformPower_threshold`), Lemma 21
  (`uniformPower_moments_asymptotic`, correcting the intermediate print slip $m_\alpha^{\beta - 3}$
  for $m_\alpha^{3 - \beta}$ on line 584), Lemma 22 (`uniformPower_var_cov_asymptotic`), and
  proof of Theorem 3.

## Formalization notes

* **Exponent typo in Appendix D (`appendix.tex`, line 539, `arXiv:2410.09638v1`)**:
  The intermediate upper bound $b = 1 + (\eta^{\beta - 1} / ((\beta - 1)\alpha))^{1 / (\beta - 2)}$
  writes $(\beta - 2)^{-1}$ instead of $(\beta - 1)^{-1}$. Using the true exponent $(\beta -
  1)^{-1}$ (`tendsto_uniformPower_threshold`) restores the bound and its asymptotic scaling.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Asymptotics
open scoped Topology Interval ENNReal

namespace Papers.arxiv_2410_09638


/-! ### 4. Small-Quantile Asymptotics ($\alpha \to 0^+$, Lemmas 20–22 & Theorem 3) -/

section SmallAlphaAsymptotics

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {G ξ : Ω → ℝ} {η β : ℝ}

private def shiftDiff (γ m : ℝ) : ℝ :=
  ((m - 1) ^ (-γ) - m ^ (-γ)) / γ

private lemma shiftDiff_pos {γ m : ℝ} (hγ : 0 < γ) (hm : 1 < m) : 0 < shiftDiff γ m :=
  div_pos (sub_pos.mpr (Real.rpow_lt_rpow_of_neg (by linarith) (by linarith) (by linarith))) hγ

private lemma shiftDiff_sub_rpow_eq {γ m : ℝ} (hγ : γ ≠ 0) :
    (m - 1) ^ (-γ) = m ^ (-γ) + γ * shiftDiff γ m := by
  unfold shiftDiff
  field_simp [hγ]
  ring

private lemma shiftDiff_gt_rpow {γ b : ℝ} (hγ : 0 < γ) (hb : 1 < b) :
    b ^ (-γ - 1) < shiftDiff γ b := by
  have hcont : ContinuousOn (fun t : ℝ ↦ -t ^ (-γ) / γ) (Set.Icc (b - 1) b) :=
    ((continuousOn_id.rpow_const fun t ht ↦ Or.inl (show id t ≠ 0 by simp; linarith
    [ht.1])).neg).div_const γ
  have hderiv :
      ∀ t ∈ Set.Ioo (b - 1) b, HasDerivAt (fun t : ℝ ↦ -t ^ (-γ) / γ) (t ^ (-γ - 1)) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hd := ((hasDerivAt_id t).rpow_const (p := -γ) (Or.inl ht0)).neg.div_const γ
    convert hd using 1
    · ext y; simp [neg_div]
    · simp only [id_eq]; field_simp [hγ.ne']
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun t : ℝ ↦ -t ^ (-γ) / γ) (by linarith)
    hcont (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt)
  rw [(hderiv c hc).deriv] at hslope
  have hslope_eq : (-b ^ (-γ) / γ - -(b - 1) ^ (-γ) / γ) / (b - (b - 1)) = shiftDiff γ b := by
    unfold shiftDiff
    ring
  rw [hslope_eq] at hslope
  rw [← hslope]
  exact Real.rpow_lt_rpow_of_neg (by linarith [hc.1]) hc.2 (by linarith)

private lemma rpow_mul_shiftDiff_asymptotic {β γ : ℝ} (hγ : γ ≠ 0) :
    (fun m : ℝ ↦ m ^ (β - 1) * shiftDiff γ m -
      (m ^ (β - 2 - γ) + ((γ + 1) / 2) * m ^ (β - 3 - γ) +
        ((γ + 1) * (γ + 2) / 6) * m ^ (β - 4 - γ)))
      =O[atTop] (fun m : ℝ ↦ m ^ (β - 5 - γ)) := by
  have h := (isBigO_refl (fun m : ℝ ↦ m ^ (β - 1)) atTop).mul (rpow_sub_one_asymptotic hγ)
  refine h.congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
    have hc (k : ℝ) : m ^ (β - 1) * m ^ (-γ - k) = m ^ (β - 1 - k - γ) := by
      rw [← Real.rpow_add hm]
      congr 1
      ring
    have h1 := hc 1
    have h2 := hc 2
    have h3 := hc 3
    calc
      m ^ (β - 1) * (shiftDiff γ m -
          (m ^ (-γ - 1) + ((γ + 1) / 2) * m ^ (-γ - 2) +
            ((γ + 1) * (γ + 2) / 6) * m ^ (-γ - 3)))
          = m ^ (β - 1) * shiftDiff γ m -
              ((m ^ (β - 1) * m ^ (-γ - 1)) + ((γ + 1) / 2) * (m ^ (β - 1) * m ^ (-γ - 2)) +
                ((γ + 1) * (γ + 2) / 6) * (m ^ (β - 1) * m ^ (-γ - 3))) := by ring
      _ = m ^ (β - 1) * shiftDiff γ m -
            (m ^ (β - 2 - γ) + ((γ + 1) / 2) * m ^ (β - 3 - γ) +
              ((γ + 1) * (γ + 2) / 6) * m ^ (β - 4 - γ)) := by
            rw [h1, h2, h3, show β - 1 - 1 - γ = β - 2 - γ by ring,
              show β - 1 - 2 - γ = β - 3 - γ by ring, show β - 1 - 3 - γ = β - 4 - γ by ring]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
    rw [← Real.rpow_add hm]
    congr 1
    ring

private lemma tendsto_rpow_mul_shiftDiff_one {β : ℝ} (hβ : 2 < β) :
    Tendsto (fun m : ℝ ↦ m ^ (β - 1) * shiftDiff (β - 2) m) atTop (𝓝 1) := by
  have hγ : β - 2 ≠ 0 := by linarith
  have hbig := rpow_mul_shiftDiff_asymptotic (β := β) hγ
  have h0 : Tendsto (fun m : ℝ ↦ m ^ (β - 5 - (β - 2))) atTop (𝓝 0) := by
    have heq : (fun m : ℝ ↦ m ^ (β - 5 - (β - 2))) = (fun m : ℝ ↦ m ^ (-3 : ℝ)) := by
      ext m; congr 1; ring
    rw [heq]
    exact tendsto_rpow_neg_atTop (by norm_num)
  have hsub := hbig.trans_tendsto h0
  have hpoly : Tendsto (fun m : ℝ ↦ m ^ (β - 2 - (β - 2)) +
      (((β - 2) + 1) / 2) * m ^ (β - 3 - (β - 2)) +
      (((β - 2) + 1) * ((β - 2) + 2) / 6) * m ^ (β - 4 - (β - 2))) atTop (𝓝 1) := by
    have he1 : Tendsto (fun m : ℝ ↦ m ^ (β - 3 - (β - 2))) atTop (𝓝 0) := by
      have h : (fun m : ℝ ↦ m ^ (β - 3 - (β - 2))) = (fun m : ℝ ↦ m ^ (-1 : ℝ)) := by
        ext m; congr 1; ring
      rw [h]
      exact tendsto_rpow_neg_atTop zero_lt_one
    have he2 : Tendsto (fun m : ℝ ↦ m ^ (β - 4 - (β - 2))) atTop (𝓝 0) := by
      have h : (fun m : ℝ ↦ m ^ (β - 4 - (β - 2))) = (fun m : ℝ ↦ m ^ (-2 : ℝ)) := by
        ext m; congr 1; ring
      rw [h]
      exact tendsto_rpow_neg_atTop zero_lt_two
    simp_rw [show β - 2 - (β - 2) = (0 : ℝ) by ring, Real.rpow_zero]
    simpa using (tendsto_const_nhds.add (he1.const_mul _)).add (he2.const_mul _)
  simpa using hsub.add hpoly

/-- **Divergence of top-$\alpha$ quantile threshold**: as $\alpha \to 0^+$, the top-$\alpha$
threshold $m_\alpha$ of $M = G + \xi$ diverges to $+\infty$. -/
theorem tendsto_uniformPower_threshold (hη : 0 < η) (hβ : 3 < β)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P) (hIndep : IndepFun G ξ P)
    (m : ℝ → ℝ) (hα_thresh : ∀ᶠ α in 𝓝[>] 0, IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α (m α)) :
    Tendsto m (𝓝[>] 0) atTop := by
  have _ : IsProbabilityMeasure P := hG.isProbabilityMeasure
  let b : ℝ → ℝ := fun α ↦ (η ^ (β - 1) / α) ^ (1 / (β - 1))
  have hb_tendsto : Tendsto b (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun α : ℝ ↦ η ^ (β - 1) / α) (𝓝[>] 0) atTop := by
      simpa only [div_eq_mul_inv] using
        Tendsto.const_mul_atTop (Real.rpow_pos_of_pos hη _) tendsto_inv_nhdsGT_zero
    exact (tendsto_rpow_atTop (div_pos zero_lt_one (by linarith : 0 < β - 1))).comp h1
  refine tendsto_atTop_mono' _ ?_ hb_tendsto
  filter_upwards [eventually_mem_nhdsWithin, hα_thresh, hb_tendsto.eventually_ge_atTop (1 + η)]
    with α (hα_pos : 0 < α) hα hb
  by_contra hlt
  push Not at hlt
  have h1b : 1 < b α := by linarith
  have hgt := shiftDiff_gt_rpow (by linarith : 0 < β - 2) h1b
  have hpow : (b α) ^ (-(β - 2) - 1) = α / η ^ (β - 1) := by
    dsimp only [b]
    rw [← Real.rpow_mul (div_nonneg (Real.rpow_nonneg hη.le _) hα_pos.le)]
    have hexp : 1 / (β - 1) * (-(β - 2) - 1) = (-1 : ℝ) := by
      have hne : β - 1 ≠ 0 := by linarith
      field_simp [hne]
      ring
    rw [hexp, Real.rpow_neg_one, inv_div]
  have htail_b : P.real {ω | b α ≤ G ω + ξ ω} = η ^ (β - 1) * shiftDiff (β - 2) (b α) := by
    rw [uniformPower_tail_ge_eq hη hβ hb hG hξ hIndep]
    unfold shiftDiff
    have heq : 2 - β = -(β - 2) := by ring
    rw [heq, mul_div_assoc]
  have hstrict : α < P.real {ω | b α ≤ G ω + ξ ω} := by
    rw [htail_b]
    calc
      α = η ^ (β - 1) * (α / η ^ (β - 1)) := by
            field_simp [(Real.rpow_pos_of_pos hη _).ne']
      _ = η ^ (β - 1) * (b α) ^ (-(β - 2) - 1) := by rw [hpow]
      _ < η ^ (β - 1) * shiftDiff (β - 2) (b α) :=
            mul_lt_mul_of_pos_left hgt (Real.rpow_pos_of_pos hη _)
  have hmono : P.real {ω | b α ≤ G ω + ξ ω} ≤ P.real {ω | m α ≤ G ω + ξ ω} :=
    measureReal_mono (fun ω hω ↦ hlt.le.trans hω) (measure_ne_top P _)
  rw [isTopQuantileThreshold_iff] at hα
  linarith

/-- **Asymptotic equivalence of the threshold (Lemma 20)**:
$m_\alpha / (\eta \alpha^{-1/(\beta - 1)}) \to 1$ as $\alpha \to 0^+$. -/
theorem tendsto_uniformPower_threshold_div (hη : 0 < η) (hβ : 3 < β)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P) (hIndep : IndepFun G ξ P)
    (m : ℝ → ℝ) (hα_thresh : ∀ᶠ α in 𝓝[>] 0, IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α (m α)) :
    Tendsto (fun α ↦ m α / (η * α ^ (-(1 / (β - 1))))) (𝓝[>] 0) (𝓝 1) := by
  have hm_top := tendsto_uniformPower_threshold hη hβ hG hξ hIndep m hα_thresh
  have hprod : Tendsto (fun α ↦ α * (m α) ^ (β - 1)) (𝓝[>] 0) (𝓝 (η ^ (β - 1))) := by
    have hcomp := (tendsto_rpow_mul_shiftDiff_one (by linarith : 2 < β)).comp hm_top
    have hconst := hcomp.const_mul (η ^ (β - 1))
    rw [mul_one] at hconst
    refine hconst.congr' ?_
    filter_upwards [hα_thresh, hm_top.eventually_ge_atTop (1 + η)] with α hα hm
    have htail := uniformPower_tail_ge_eq hη hβ hm hG hξ hIndep
    rw [isTopQuantileThreshold_iff] at hα
    calc
      η ^ (β - 1) * ((fun m ↦ m ^ (β - 1) * shiftDiff (β - 2) m) ∘ m) α
          = (η ^ (β - 1) * ((m α - 1) ^ (2 - β) - m α ^ (2 - β)) / (β - 2)) *
              (m α) ^ (β - 1) := by
            dsimp only [Function.comp_apply, shiftDiff]
            rw [show 2 - β = -(β - 2) by ring]
            ring
      _ = α * (m α) ^ (β - 1) := by rw [← htail, hα]
  have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (1 / (β - 1))) (η ^ (β - 1)) :=
    Real.continuousAt_rpow_const _ _ (Or.inl (Real.rpow_pos_of_pos hη _).ne')
  have hrpow := hcont.tendsto.comp hprod
  have hη_eq : (η ^ (β - 1)) ^ (1 / (β - 1)) = η := by
    rw [← Real.rpow_mul hη.le, mul_one_div_cancel (by linarith), Real.rpow_one]
  rw [hη_eq] at hrpow
  have hdiv := hrpow.div_const η
  rw [div_self hη.ne'] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin, hm_top.eventually_gt_atTop 0]
    with α (hα_pos : 0 < α) hm0
  dsimp only [Function.comp_apply]
  rw [Real.mul_rpow hα_pos.le (Real.rpow_nonneg hm0.le _), ← Real.rpow_mul hm0.le,
    mul_one_div_cancel (by linarith), Real.rpow_one, Real.rpow_neg hα_pos.le]
  field_simp [hη.ne', (Real.rpow_pos_of_pos hα_pos _).ne']

private lemma isBigO_rpow_neg_of_le {a b : ℝ} (hab : a ≤ b) :
    (fun m : ℝ ↦ m ^ a) =O[atTop] (fun m : ℝ ↦ m ^ b) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with m hm
  have hm0 : 0 < m := by linarith
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hm0.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hm0.le _)]
  exact Real.rpow_le_rpow_of_exponent_le hm hab

private lemma isBigO_mul_rpow_neg_one {F : ℝ → ℝ} (hF : F =O[atTop] (fun m : ℝ ↦ m ^ (-2 : ℝ))) :
    (fun m : ℝ ↦ m * F m) =O[atTop] (fun m : ℝ ↦ m ^ (-1 : ℝ)) := by
  have h := (isBigO_refl (fun m : ℝ ↦ m) atTop).mul hF
  refine h.congr' EventuallyEq.rfl ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
  have hm1 : m * m ^ (-2 : ℝ) = m ^ (1 : ℝ) * m ^ (-2 : ℝ) := by rw [Real.rpow_one]
  rw [hm1, ← Real.rpow_add hm]
  norm_num

private lemma tendsto_div_Q_zero {F Q : ℝ → ℝ}
    (hF : F =O[atTop] (fun m : ℝ ↦ m ^ (-1 : ℝ))) (hQ : Tendsto Q atTop (𝓝 1)) :
    Tendsto (fun m : ℝ ↦ F m / Q m) atTop (𝓝 0) := by
  have hF0 : Tendsto F atTop (𝓝 0) := hF.trans_tendsto (tendsto_rpow_neg_atTop zero_lt_one)
  have h := hF0.div hQ one_ne_zero
  rw [zero_div] at h
  exact h

private lemma tendsto_linear_div_Q {N Q : ℝ → ℝ} {q₁ q₂ a₁ a₀ : ℝ}
    (hQ : (fun x : ℝ ↦ Q x - (1 + q₁ * x ^ (-1 : ℝ) + q₂ * x ^ (-2 : ℝ)))
      =O[atTop] (fun x : ℝ ↦ x ^ (-3 : ℝ)))
    (hN : (fun x : ℝ ↦ N x - (a₁ * x + a₀)) =O[atTop] (fun x : ℝ ↦ x ^ (-1 : ℝ)))
    (hQ_lim : Tendsto Q atTop (𝓝 1)) :
    Tendsto (fun x : ℝ ↦ N x / Q x - (a₁ * x + (a₀ - a₁ * q₁))) atTop (𝓝 0) := by
  let b₀ : ℝ := a₀ - a₁ * q₁
  have hQ_1 : (fun x : ℝ ↦ Q x - (1 + q₁ * x ^ (-1 : ℝ) + q₂ * x ^ (-2 : ℝ)))
      =O[atTop] (fun x : ℝ ↦ x ^ (-1 : ℝ)) :=
    hQ.trans (isBigO_rpow_neg_of_le (by norm_num))
  have hxQ : (fun x : ℝ ↦ x * (Q x - (1 + q₁ * x ^ (-1 : ℝ) + q₂ * x ^ (-2 : ℝ))))
      =O[atTop] (fun x : ℝ ↦ x ^ (-1 : ℝ)) :=
    isBigO_mul_rpow_neg_one (hQ.trans (isBigO_rpow_neg_of_le (by norm_num)))
  have h_inv : (fun x : ℝ ↦ x ^ (-1 : ℝ)) =O[atTop] (fun x : ℝ ↦ x ^ (-1 : ℝ)) := isBigO_refl _ _
  have h_inv2 : (fun x : ℝ ↦ x ^ (-2 : ℝ)) =O[atTop] (fun x : ℝ ↦ x ^ (-1 : ℝ)) :=
    isBigO_rpow_neg_of_le (by norm_num)
  have hF : (fun x : ℝ ↦ N x - (a₁ * x + b₀) * Q x) =O[atTop] (fun x : ℝ ↦ x ^ (-1 : ℝ)) := by
    have hcomb := (hN.sub (hxQ.const_mul_left a₁)).sub (hQ_1.const_mul_left b₀)
    have hrem := (h_inv.const_mul_left (b₀ * q₁ + a₁ * q₂)).add (h_inv2.const_mul_left (b₀ * q₂))
    refine (hcomb.sub hrem).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hx1 : x * x ^ (-1 : ℝ) = 1 := by
      rw [Real.rpow_neg_one, mul_inv_cancel₀ hx.ne']
    have hx2 : x * x ^ (-2 : ℝ) = x ^ (-1 : ℝ) := by
      have hm1 : x * x ^ (-2 : ℝ) = x ^ (1 : ℝ) * x ^ (-2 : ℝ) := by rw [Real.rpow_one]
      rw [hm1, ← Real.rpow_add hx]
      norm_num
    dsimp only [b₀]
    calc
      N x - (a₁ * x + a₀) -
          a₁ * (x * (Q x - (1 + q₁ * x ^ (-1 : ℝ) + q₂ * x ^ (-2 : ℝ)))) -
          (a₀ - a₁ * q₁) * (Q x - (1 + q₁ * x ^ (-1 : ℝ) + q₂ * x ^ (-2 : ℝ))) -
          (((a₀ - a₁ * q₁) * q₁ + a₁ * q₂) * x ^ (-1 : ℝ) + ((a₀ - a₁ * q₁) * q₂) * x ^ (-2 : ℝ))
          = N x - (a₁ * x + (a₀ - a₁ * q₁)) * Q x +
              (a₁ * q₁) * (x * x ^ (-1 : ℝ) - 1) +
              (a₁ * q₂) * (x * x ^ (-2 : ℝ) - x ^ (-1 : ℝ)) := by ring
      _ = N x - (a₁ * x + (a₀ - a₁ * q₁)) * Q x := by rw [hx1, hx2]; ring
  refine (tendsto_div_Q_zero hF hQ_lim).congr' ?_
  filter_upwards [hQ_lim.eventually_ne one_ne_zero] with x hxQ0
  dsimp only [b₀]
  field_simp [hxQ0]

/-- **Asymptotic conditioned moments as $\alpha \to 0^+$ (Lemma 21)**:
the five first and second conditioned moments of $\xi$ and $G$ given $G + \xi \ge m_\alpha$
satisfy the asymptotic expansions of Lemma 21 (`appendix.tex`, lines 548–557). -/
theorem uniformPower_moments_asymptotic (hη : 0 < η) (hβ : 3 < β) (hβ4 : β ≠ 4)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P) (hIndep : IndepFun G ξ P)
    (m : ℝ → ℝ) (hα_thresh : ∀ᶠ α in 𝓝[>] 0, IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α (m α)) :
    let M : Ω → ℝ := fun ω ↦ G ω + ξ ω
    Tendsto (fun α ↦ condExpAbove ξ M P (m α) -
        (((β - 1) / (β - 2)) * m α - (β - 1) / (2 * (β - 2)))) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun α ↦ (condExpAbove (fun ω ↦ ξ ω ^ 2) M P (m α) -
        ((β - 1) / (β - 3)) * m α ^ 2) / m α ^ 2) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun α ↦ (condExpAbove G M P (m α) -
        (1 / 2 + ((β - 1) / 12) * (m α)⁻¹)) / (m α)⁻¹) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun α ↦ condExpAbove (fun ω ↦ G ω ^ 2) M P (m α) - 1 / 3) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun α ↦ condExpAbove (fun ω ↦ G ω * ξ ω) M P (m α) -
        (((β - 1) / (2 * (β - 2))) * m α + (β - 1) * (β - 5) / (12 * (β - 2)))) (𝓝[>] 0) (𝓝 0) := by
  have hm_top := tendsto_uniformPower_threshold hη hβ hG hξ hIndep m hα_thresh
  have hQ_lim := tendsto_rpow_mul_shiftDiff_one (by linarith : 2 < β)
  let Q : ℝ → ℝ := fun m ↦ m ^ (β - 1) * shiftDiff (β - 2) m
  let P1 : ℝ → ℝ := fun m ↦ m ^ (β - 1) * shiftDiff (β - 3) m
  let P2 : ℝ → ℝ := fun m ↦ m ^ (β - 1) * shiftDiff (β - 4) m
  have hβ₂ : β - 2 ≠ 0 := by linarith
  have hβ₃ : β - 3 ≠ 0 := by linarith
  have hβ₄ : β - 4 ≠ 0 := sub_ne_zero.mpr hβ4
  have hR0 : (fun m : ℝ ↦ Q m - (1 + ((β - 1) / 2) * m ^ (-1 : ℝ) +
      ((β - 1) * β / 6) * m ^ (-2 : ℝ))) =O[atTop] (fun m : ℝ ↦ m ^ (-3 : ℝ)) := by
    refine (rpow_mul_shiftDiff_asymptotic (β := β) hβ₂).congr' ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
      have he0 : x ^ (β - 2 - (β - 2)) = 1 := by
        rw [show β - 2 - (β - 2) = (0 : ℝ) by ring, Real.rpow_zero]
      have he1 : x ^ (β - 3 - (β - 2)) = x ^ (-1 : ℝ) := by congr 1; ring
      have he2 : x ^ (β - 4 - (β - 2)) = x ^ (-2 : ℝ) := by congr 1; ring
      dsimp only [Q]
      rw [he0, he1, he2]
      ring_nf
    · filter_upwards with x; congr 1; ring
  have hR1 : (fun m : ℝ ↦ P1 m - (m + (β - 2) / 2 +
      ((β - 2) * (β - 1) / 6) * m ^ (-1 : ℝ))) =O[atTop] (fun m : ℝ ↦ m ^ (-2 : ℝ)) := by
    refine (rpow_mul_shiftDiff_asymptotic (β := β) hβ₃).congr' ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
      have he0 : x ^ (β - 2 - (β - 3)) = x := by
        rw [show β - 2 - (β - 3) = (1 : ℝ) by ring, Real.rpow_one]
      have he1 : x ^ (β - 3 - (β - 3)) = 1 := by
        rw [show β - 3 - (β - 3) = (0 : ℝ) by ring, Real.rpow_zero]
      have he2 : x ^ (β - 4 - (β - 3)) = x ^ (-1 : ℝ) := by congr 1; ring
      dsimp only [P1]
      rw [he0, he1, he2]
      ring_nf
    · filter_upwards with x; congr 1; ring
  have hR2 : (fun m : ℝ ↦ P2 m - (m ^ 2 + ((β - 3) / 2) * m +
      (β - 3) * (β - 2) / 6)) =O[atTop] (fun m : ℝ ↦ m ^ (-1 : ℝ)) := by
    refine (rpow_mul_shiftDiff_asymptotic (β := β) hβ₄).congr' ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
      have he0 : x ^ (β - 2 - (β - 4)) = x ^ 2 := by
        rw [show β - 2 - (β - 4) = (2 : ℕ) by ring, Real.rpow_natCast]
      have he1 : x ^ (β - 3 - (β - 4)) = x := by
        rw [show β - 3 - (β - 4) = (1 : ℝ) by ring, Real.rpow_one]
      have he2 : x ^ (β - 4 - (β - 4)) = 1 := by
        rw [show β - 4 - (β - 4) = (0 : ℝ) by ring, Real.rpow_zero]
      dsimp only [P2]
      rw [he0, he1, he2]
      ring_nf
    · filter_upwards with x; congr 1; ring
  have hR0_1 := hR0.trans (isBigO_rpow_neg_of_le (by norm_num : (-3 : ℝ) ≤ -1))
  have hR1_1 := hR1.trans (isBigO_rpow_neg_of_le (by norm_num : (-2 : ℝ) ≤ -1))
  have hmR0 := isBigO_mul_rpow_neg_one (hR0.trans (isBigO_rpow_neg_of_le (by norm_num)))
  have hmR1 := isBigO_mul_rpow_neg_one hR1
  have h_inv : (fun m : ℝ ↦ m ^ (-1 : ℝ)) =O[atTop] (fun m : ℝ ↦ m ^ (-1 : ℝ)) := isBigO_refl _ _
  have h_inv2 : (fun m : ℝ ↦ m ^ (-2 : ℝ)) =O[atTop] (fun m : ℝ ↦ m ^ (-1 : ℝ)) :=
    isBigO_rpow_neg_of_le (by norm_num)
  have h_x_inv : ∀ᶠ x : ℝ in atTop, x * x ^ (-1 : ℝ) = 1 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.rpow_neg_one, mul_inv_cancel₀ hx.ne']
  have h_x_inv2 : ∀ᶠ x : ℝ in atTop, x * x ^ (-2 : ℝ) = x ^ (-1 : ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hm1 : x * x ^ (-2 : ℝ) = x ^ (1 : ℝ) * x ^ (-2 : ℝ) := by rw [Real.rpow_one]
    rw [hm1, ← Real.rpow_add hx]
    norm_num
  have hsub2_eq : ∀ᶠ x : ℝ in atTop, x ^ (β - 1) * (x - 1) ^ (2 - β) = x + (β - 2) * Q x := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have h := shiftDiff_sub_rpow_eq (m := x) hβ₂
    rw [show -(β - 2) = 2 - β by ring] at h
    rw [h, mul_add]
    have hx1' : x ^ (β - 1) * x ^ (2 - β) = x := by
      rw [← Real.rpow_add hx, show β - 1 + (2 - β) = (1 : ℝ) by ring, Real.rpow_one]
    rw [hx1']
    dsimp only [Q]
    ring
  have hsub3_eq : ∀ᶠ x : ℝ in atTop, x ^ (β - 1) * (x - 1) ^ (3 - β) = x ^ 2 + (β - 3) * P1 x := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have h := shiftDiff_sub_rpow_eq (m := x) hβ₃
    rw [show -(β - 3) = 3 - β by ring] at h
    rw [h, mul_add]
    have hx2' : x ^ (β - 1) * x ^ (3 - β) = x ^ 2 := by
      rw [← Real.rpow_add hx, show β - 1 + (3 - β) = (2 : ℕ) by ring, Real.rpow_natCast]
    rw [hx2']
    dsimp only [P1]
    ring
  have h1_atTop :
      Tendsto (fun x : ℝ ↦ ((β - 1) / (β - 2)) * (shiftDiff (β - 3) x / shiftDiff (β - 2) x) -
        (((β - 1) / (β - 2)) * x - (β - 1) / (2 * (β - 2)))) atTop (𝓝 0) := by
    have hN : (fun x : ℝ ↦ (((β - 1) / (β - 2)) * P1 x) -
        (((β - 1) / (β - 2)) * x + (β - 1) / 2)) =O[atTop] (fun x : ℝ ↦ x ^ (-1 : ℝ)) := by
      refine ((hR1_1.const_mul_left ((β - 1) / (β - 2))).add
        (h_inv.const_mul_left (((β - 1) / (β - 2)) * ((β - 2) * (β - 1) / 6)))).congr'
        ?_ EventuallyEq.rfl
      filter_upwards with x
      field_simp [hβ₂]
      ring
    have hlin := tendsto_linear_div_Q hR0 hN hQ_lim
    have hconst : (β - 1) / 2 - ((β - 1) / (β - 2)) * ((β - 1) / 2) =
        -((β - 1) / (2 * (β - 2))) := by
      have : 2 * (β - 2) ≠ 0 := by linarith
      field_simp [hβ₂, this]; ring
    rw [hconst] at hlin
    refine hlin.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hxp : x ^ (β - 1) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
    have hsd : shiftDiff (β - 2) x ≠ 0 := (shiftDiff_pos (by linarith) hx).ne'
    dsimp only [P1, Q]
    field_simp [hxp, hsd, hβ₂]
    ring
  have h2_atTop :
      Tendsto (fun x : ℝ ↦ (((β - 1) / (β - 3)) * (shiftDiff (β - 4) x / shiftDiff (β - 2) x) -
        ((β - 1) / (β - 3)) * x ^ 2) / x ^ 2) atTop (𝓝 0) := by
    have hP2_div : Tendsto (fun x : ℝ ↦ P2 x / x ^ 2) atTop (𝓝 1) := by
      have h0 : Tendsto (fun x : ℝ ↦ (P2 x - (x ^ 2 + ((β - 3) / 2) * x +
          (β - 3) * (β - 2) / 6)) * (x⁻¹) ^ 2) atTop (𝓝 0) := by
        simpa only [zero_pow (by norm_num : 2 ≠ 0), mul_zero] using
          (hR2.trans_tendsto (tendsto_rpow_neg_atTop zero_lt_one)).mul
            (tendsto_inv_atTop_zero.pow 2)
      have h1 : Tendsto (fun x : ℝ ↦ ((β - 3) / 2) * x⁻¹) atTop (𝓝 0) := by
        simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul ((β - 3) / 2)
      have h2 : Tendsto (fun x : ℝ ↦ ((β - 3) * (β - 2) / 6) * (x⁻¹) ^ 2) atTop (𝓝 0) := by
        simpa only [zero_pow (by norm_num : 2 ≠ 0), mul_zero] using
          (tendsto_inv_atTop_zero.pow 2).const_mul ((β - 3) * (β - 2) / 6)
      have hsum := ((h0.add h1).add h2).add (tendsto_const_nhds (x := (1 : ℝ)))
      simp only [zero_add] at hsum
      refine hsum.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      field_simp [hx.ne']
      ring
    have hlim : Tendsto (fun x : ℝ ↦ ((β - 1) / (β - 3)) * (P2 x / x ^ 2 / Q x - 1))
        atTop (𝓝 0) := by
      have hsub : Tendsto (fun x : ℝ ↦ P2 x / x ^ 2 / Q x - 1) atTop (𝓝 0) := by
        have h0 := (hP2_div.div hQ_lim one_ne_zero).sub (tendsto_const_nhds (x := (1 : ℝ)))
        rw [div_one, sub_self] at h0
        exact h0
      simpa only [mul_zero] using hsub.const_mul ((β - 1) / (β - 3))
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hxp : x ^ (β - 1) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
    have hsd : shiftDiff (β - 2) x ≠ 0 := (shiftDiff_pos (by linarith) hx).ne'
    dsimp only [P2, Q]
    field_simp [hx0.ne', hxp, hsd, hβ₃]
  have h3_atTop :
      Tendsto (fun x : ℝ ↦ ((1 / (β - 2)) *
        (((x - 1) ^ (2 - β) - shiftDiff (β - 3) x) / shiftDiff (β - 2) x) -
        (1 / 2 + ((β - 1) / 12) * x⁻¹)) / x⁻¹) atTop (𝓝 0) := by
    let N3 : ℝ → ℝ := fun x ↦ (1 / (β - 2)) *
      (x * (x ^ (β - 1) * ((x - 1) ^ (2 - β) - shiftDiff (β - 3) x)))
    have hN : (fun x : ℝ ↦ N3 x - ((1 / 2) * x + (β - 1) / 3))
        =O[atTop] (fun x : ℝ ↦ x ^ (-1 : ℝ)) := by
      have hcomb := (hmR0.sub (hmR1.const_mul_left (1 / (β - 2)))).add
        (h_inv.const_mul_left ((β - 1) * β / 6))
      refine hcomb.congr' ?_ EventuallyEq.rfl
      filter_upwards [hsub2_eq, h_x_inv, h_x_inv2] with x hsub2 hx1 hx2
      have hN3_eq : N3 x = (1 / (β - 2)) * (x ^ 2 + (β - 2) * (x * Q x) - x * P1 x) := by
        dsimp only [N3, P1]
        rw [mul_sub, hsub2]
        ring
      have hq_exp :
          x * (Q x - (1 + (β - 1) / 2 * x ^ (-1 : ℝ) + (β - 1) * β / 6 * x ^ (-2 : ℝ))) =
            x * Q x - x - (β - 1) / 2 - (β - 1) * β / 6 * x ^ (-1 : ℝ) := by
        linear_combination -((β - 1) / 2) * hx1 - ((β - 1) * β / 6) * hx2
      have hp1_exp :
          x * (P1 x - (x + (β - 2) / 2 + (β - 2) * (β - 1) / 6 * x ^ (-1 : ℝ))) =
            x * P1 x - x ^ 2 - (β - 2) / 2 * x - (β - 2) * (β - 1) / 6 := by
        linear_combination -((β - 2) * (β - 1) / 6) * hx1
      rw [hq_exp, hp1_exp, hN3_eq]
      field_simp [hβ₂]
      ring
    have hlin := tendsto_linear_div_Q hR0 hN hQ_lim
    have hconst : (β - 1) / 3 - (1 / 2) * ((β - 1) / 2) = (β - 1) / 12 := by ring
    rw [hconst] at hlin
    refine hlin.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hxp : x ^ (β - 1) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
    have hsd : shiftDiff (β - 2) x ≠ 0 := (shiftDiff_pos (by linarith) hx).ne'
    dsimp only [N3, Q]
    field_simp [hx0.ne', hxp, hsd, hβ₂]
  have h4_atTop :
      Tendsto (fun x : ℝ ↦ (1 / (β - 2)) *
        (((x - 1) ^ (2 - β) - 2 * (x - 1) ^ (3 - β) / (β - 3) +
          2 * shiftDiff (β - 4) x / (β - 3)) / shiftDiff (β - 2) x) - 1 / 3) atTop (𝓝 0) := by
    let N4 : ℝ → ℝ := fun x ↦ (1 / (β - 2)) * (x ^ (β - 1) *
      ((x - 1) ^ (2 - β) - 2 * (x - 1) ^ (3 - β) / (β - 3) + 2 * shiftDiff (β - 4) x / (β - 3)))
    have hN : (fun x : ℝ ↦ N4 x - (0 * x + 1 / 3)) =O[atTop] (fun x : ℝ ↦ x ^ (-1 : ℝ)) := by
      have hcomb := ((hR0_1.sub (hR1_1.const_mul_left (2 / (β - 2)))).add
        (hR2.const_mul_left (2 / ((β - 2) * (β - 3))))).add
        ((h_inv.const_mul_left ((β - 1) / 2 - (β - 1) / 3)).add
          (h_inv2.const_mul_left ((β - 1) * β / 6)))
      refine hcomb.congr' ?_ EventuallyEq.rfl
      filter_upwards [hsub2_eq, hsub3_eq] with x hsub2 hsub3
      have hN4_eq : N4 x = (1 / (β - 2)) *
          (x + (β - 2) * Q x - 2 * (x ^ 2 + (β - 3) * P1 x) / (β - 3) + 2 * P2 x / (β - 3)) := by
        dsimp only [N4, P2]
        have hd : x ^ (β - 1) * ((x - 1) ^ (2 - β) - 2 * (x - 1) ^ (3 - β) / (β - 3) +
            2 * shiftDiff (β - 4) x / (β - 3)) =
            x ^ (β - 1) * (x - 1) ^ (2 - β) -
              2 * (x ^ (β - 1) * (x - 1) ^ (3 - β)) / (β - 3) +
              2 * (x ^ (β - 1) * shiftDiff (β - 4) x) / (β - 3) := by ring
        rw [hd, hsub2, hsub3]
      rw [hN4_eq]
      field_simp [hβ₂, hβ₃]
      ring
    have hlin := tendsto_linear_div_Q hR0 hN hQ_lim
    simp only [zero_mul, sub_zero, zero_add] at hlin
    refine hlin.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hxp : x ^ (β - 1) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
    have hsd : shiftDiff (β - 2) x ≠ 0 := (shiftDiff_pos (by linarith) hx).ne'
    dsimp only [N4, Q]
    field_simp [hxp, hsd, hβ₂, hβ₃]
  have h5_atTop :
      Tendsto (fun x : ℝ ↦ ((β - 1) / (β - 2)) *
        (((x - 1) ^ (3 - β) / (β - 3) - shiftDiff (β - 4) x / (β - 3)) / shiftDiff (β - 2) x) -
        (((β - 1) / (2 * (β - 2))) * x + (β - 1) * (β - 5) / (12 * (β - 2)))) atTop (𝓝 0) := by
    let N5 : ℝ → ℝ := fun x ↦ ((β - 1) / (β - 2)) * (x ^ (β - 1) *
      ((x - 1) ^ (3 - β) / (β - 3) - shiftDiff (β - 4) x / (β - 3)))
    have hN : (fun x : ℝ ↦ N5 x - (((β - 1) / (2 * (β - 2))) * x + (β - 1) / 3))
        =O[atTop] (fun x : ℝ ↦ x ^ (-1 : ℝ)) := by
      have hcomb := ((hR1_1.const_mul_left ((β - 1) / (β - 2))).sub
        (hR2.const_mul_left ((β - 1) / ((β - 2) * (β - 3))))).add
        (h_inv.const_mul_left ((β - 1) ^ 2 / 6))
      refine hcomb.congr' ?_ EventuallyEq.rfl
      filter_upwards [hsub3_eq] with x hsub3
      have hN5_eq : N5 x = ((β - 1) / (β - 2)) *
          ((x ^ 2 + (β - 3) * P1 x) / (β - 3) - P2 x / (β - 3)) := by
        dsimp only [N5, P2]
        have hd : x ^ (β - 1) * ((x - 1) ^ (3 - β) / (β - 3) - shiftDiff (β - 4) x / (β - 3)) =
            (x ^ (β - 1) * (x - 1) ^ (3 - β)) / (β - 3) -
              (x ^ (β - 1) * shiftDiff (β - 4) x) / (β - 3) := by ring
        rw [hd, hsub3]
      rw [hN5_eq]
      have h2β : 2 * (β - 2) ≠ 0 := by linarith
      field_simp [hβ₂, hβ₃, h2β]
      ring
    have hlin := tendsto_linear_div_Q hR0 hN hQ_lim
    have hconst : (β - 1) / 3 - ((β - 1) / (2 * (β - 2))) * ((β - 1) / 2) =
        (β - 1) * (β - 5) / (12 * (β - 2)) := by
      have h2β : 2 * (β - 2) ≠ 0 := by linarith
      have h12β : 12 * (β - 2) ≠ 0 := by linarith
      field_simp [hβ₂, h2β, h12β]; ring
    rw [hconst] at hlin
    refine hlin.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hxp : x ^ (β - 1) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
    have hsd : shiftDiff (β - 2) x ≠ 0 := (shiftDiff_pos (by linarith) hx).ne'
    dsimp only [N5, Q]
    field_simp [hxp, hsd, hβ₂, hβ₃]
  have hev : ∀ᶠ α in 𝓝[>] 0,
      condExpAbove ξ (fun ω ↦ G ω + ξ ω) P (m α) =
        ((β - 1) / (β - 2)) * (shiftDiff (β - 3) (m α) / shiftDiff (β - 2) (m α)) ∧
      condExpAbove (fun ω ↦ ξ ω ^ 2) (fun ω ↦ G ω + ξ ω) P (m α) =
        ((β - 1) / (β - 3)) * (shiftDiff (β - 4) (m α) / shiftDiff (β - 2) (m α)) ∧
      condExpAbove G (fun ω ↦ G ω + ξ ω) P (m α) =
        (1 / (β - 2)) * (((m α - 1) ^ (2 - β) - shiftDiff (β - 3) (m α)) /
          shiftDiff (β - 2) (m α)) ∧
      condExpAbove (fun ω ↦ G ω ^ 2) (fun ω ↦ G ω + ξ ω) P (m α) =
        (1 / (β - 2)) * (((m α - 1) ^ (2 - β) - 2 * (m α - 1) ^ (3 - β) / (β - 3) +
          2 * shiftDiff (β - 4) (m α) / (β - 3)) / shiftDiff (β - 2) (m α)) ∧
      condExpAbove (fun ω ↦ G ω * ξ ω) (fun ω ↦ G ω + ξ ω) P (m α) =
        ((β - 1) / (β - 2)) * (((m α - 1) ^ (3 - β) / (β - 3) -
          shiftDiff (β - 4) (m α) / (β - 3)) / shiftDiff (β - 2) (m α)) := by
    filter_upwards [eventually_mem_nhdsWithin, hα_thresh, hm_top.eventually_ge_atTop (1 + η)]
      with α (hα_pos : 0 < α) hα hm
    have h1m : 1 < m α := by linarith
    have hηp : η ^ (β - 1) ≠ 0 := (Real.rpow_pos_of_pos hη _).ne'
    have hsd : shiftDiff (β - 2) (m α) ≠ 0 := (shiftDiff_pos (by linarith) h1m).ne'
    have htail : η ^ (β - 1) * shiftDiff (β - 2) (m α) = α := by
      have h := uniformPower_tail_ge_eq hη hβ hm hG hξ hIndep
      rw [isTopQuantileThreshold_iff] at hα
      rw [hα] at h
      unfold shiftDiff
      rw [show 2 - β = -(β - 2) by ring, mul_div_assoc] at h
      exact h.symm
    have hα_div : η ^ (β - 1) / α = (shiftDiff (β - 2) (m α))⁻¹ := by
      conv_lhs => rw [← htail]
      rw [div_mul_cancel_left₀ hηp]
    have hα_div2 : η ^ (β - 1) / (α * (β - 2)) = (shiftDiff (β - 2) (m α) * (β - 2))⁻¹ := by
      conv_lhs => rw [← htail]
      field_simp [hηp, hsd, hβ₂]
    have hge := condExpAbove_uniformPower_ge hη hβ hβ4 hm hα_pos hα hG hξ hIndep
    rcases hge with ⟨hξ1, hξ2, hG1, hG2, hGξ⟩
    have hd3 : ((m α - 1) ^ (3 - β) - (m α) ^ (3 - β)) / (β - 3) = shiftDiff (β - 3) (m α) := by
      unfold shiftDiff; rw [show 3 - β = -(β - 3) by ring]
    have hd4 : ((m α - 1) ^ (4 - β) - (m α) ^ (4 - β)) / (β - 4) = shiftDiff (β - 4) (m α) := by
      unfold shiftDiff; rw [show 4 - β = -(β - 4) by ring]
    have hm3 : (m α - 1) ^ (3 - β) - (m α) ^ (3 - β) = (β - 3) * shiftDiff (β - 3) (m α) := by
      rw [← hd3]; field_simp [hβ₃]
    have hm4 : (m α - 1) ^ (4 - β) - (m α) ^ (4 - β) = (β - 4) * shiftDiff (β - 4) (m α) := by
      rw [← hd4]; field_simp [hβ₄]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hξ1, hm3, hα_div]
      field_simp [hsd, hβ₂, hβ₃]
    · rw [hξ2, hm4, hα_div]
      field_simp [hsd, hβ₃, hβ₄]
    · rw [hG1, hd3, hα_div2]
      field_simp [hsd, hβ₂]
    · rw [hG2, hm4, hα_div2]
      field_simp [hsd, hβ₂, hβ₃, hβ₄]
    · rw [hGξ, hm4, hα_div]
      field_simp [hsd, hβ₂, hβ₃, hβ₄]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (h1_atTop.comp hm_top).congr' (hev.mono fun α h ↦ by dsimp; rw [h.1])
  · exact (h2_atTop.comp hm_top).congr' (hev.mono fun α h ↦ by dsimp; rw [h.2.1])
  · exact (h3_atTop.comp hm_top).congr' (hev.mono fun α h ↦ by dsimp; rw [h.2.2.1])
  · exact (h4_atTop.comp hm_top).congr' (hev.mono fun α h ↦ by dsimp; rw [h.2.2.2.1])
  · exact (h5_atTop.comp hm_top).congr' (hev.mono fun α h ↦ by dsimp; rw [h.2.2.2.2])

/-- **Asymptotic conditioned variances and covariances as $\alpha \to 0^+$ (Lemma 22)**:
$\mathrm{Var}_\alpha(G) \to 1/12$, $\mathrm{Cov}_\alpha(G, \xi) \to -\frac{\beta - 1}{12(\beta -
2)}$,
$\mathrm{Cov}_\alpha(G, M) \to -\frac{1}{12(\beta - 2)}$,
$\mathrm{Var}_\alpha(\xi) / m_\alpha^2 \to \frac{\beta - 1}{(\beta - 2)^2 (\beta - 3)}$, and
$\mathrm{Var}_\alpha(M) / m_\alpha^2 \to \frac{\beta - 1}{(\beta - 2)^2 (\beta - 3)}$. -/
theorem uniformPower_var_cov_asymptotic (hη : 0 < η) (hβ : 3 < β) (hβ4 : β ≠ 4)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P) (hIndep : IndepFun G ξ P)
    (m : ℝ → ℝ) (hα_thresh : ∀ᶠ α in 𝓝[>] 0, IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α (m α)) :
    let M : Ω → ℝ := fun ω ↦ G ω + ξ ω
    Tendsto (fun α ↦ condVarAbove G M P (m α)) (𝓝[>] 0) (𝓝 (1 / 12)) ∧
      Tendsto (fun α ↦ condCovAbove G ξ M P (m α)) (𝓝[>] 0) (𝓝 (-((β - 1) / (12 * (β - 2))))) ∧
      Tendsto (fun α ↦ condCovAbove G M M P (m α)) (𝓝[>] 0) (𝓝 (-(1 / (12 * (β - 2))))) ∧
      Tendsto (fun α ↦ condVarAbove ξ M P (m α) / m α ^ 2) (𝓝[>] 0)
        (𝓝 ((β - 1) / ((β - 2) ^ 2 * (β - 3)))) ∧
      Tendsto (fun α ↦ condVarAbove M M P (m α) / m α ^ 2) (𝓝[>] 0)
        (𝓝 ((β - 1) / ((β - 2) ^ 2 * (β - 3)))) := by
  have _ : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have hG_mem : MemLp G 2 P := memLp_two_of_hasLaw_uniformMeasure hG
  have hξ_mem : MemLp ξ 2 P := memLp_two_of_hasLaw_paretoMeasure hη hβ hξ
  have hm_top := tendsto_uniformPower_threshold hη hβ hG hξ hIndep m hα_thresh
  obtain ⟨hξ1, hξ2, hG1, hG2, hGξ⟩ :=
    uniformPower_moments_asymptotic hη hβ hβ4 hG hξ hIndep m hα_thresh
  have hminv_0 : Tendsto (fun α ↦ (m α)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hm_top
  have hG_lim : Tendsto (fun α ↦ condExpAbove G (fun ω ↦ G ω + ξ ω) P (m α)) (𝓝[>] 0) (𝓝 (1 / 2))
  := by
    have hmul : Tendsto (fun α ↦ ((condExpAbove G (fun ω ↦ G ω + ξ ω) P (m α) -
        (1 / 2 + ((β - 1) / 12) * (m α)⁻¹)) / (m α)⁻¹) * (m α)⁻¹) (𝓝[>] 0) (𝓝 (0 * 0)) :=
      hG1.mul hminv_0
    rw [zero_mul] at hmul
    have hdiff : Tendsto (fun α ↦ condExpAbove G (fun ω ↦ G ω + ξ ω) P (m α) -
        (1 / 2 + ((β - 1) / 12) * (m α)⁻¹)) (𝓝[>] 0) (𝓝 0) := by
      refine hmul.congr' ?_
      filter_upwards [hm_top.eventually_gt_atTop 0] with α hm0
      rw [div_mul_cancel₀ _ (inv_ne_zero hm0.ne')]
    have hlin : Tendsto (fun α ↦ 1 / 2 + ((β - 1) / 12) * (m α)⁻¹) (𝓝[>] 0) (𝓝 (1 / 2)) := by
      simpa using tendsto_const_nhds.add (hminv_0.const_mul ((β - 1) / 12))
    simpa using hdiff.add hlin
  have hG2_lim :
      Tendsto (fun α ↦ condExpAbove (fun ω ↦ G ω ^ 2) (fun ω ↦ G ω + ξ ω) P (m α))
        (𝓝[>] 0) (𝓝 (1 / 3)) := by
    simpa using hG2.add (tendsto_const_nhds (x := (1 : ℝ) / 3))
  have hvarG : Tendsto (fun α ↦ condVarAbove G (fun ω ↦ G ω + ξ ω) P (m α)) (𝓝[>] 0) (𝓝 (1 / 12))
  := by
    have h := hG2_lim.sub (hG_lim.pow 2)
    have hval : (1 : ℝ) / 3 - (1 / 2) ^ 2 = 1 / 12 := by norm_num
    rw [hval] at h
    refine h.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin, hα_thresh] with α (hα_pos : 0 < α) hα
    exact (condVarAbove_eq_sub (hα.measure_ne_zero hα_pos) hG_mem).symm
  have hcovGξ :
      Tendsto (fun α ↦ condCovAbove G ξ (fun ω ↦ G ω + ξ ω) P (m α))
        (𝓝[>] 0) (𝓝 (-((β - 1) / (12 * (β - 2))))) := by
    let dG : ℝ → ℝ := fun α ↦ condExpAbove G (fun ω ↦ G ω + ξ ω) P (m α) -
      (1 / 2 + ((β - 1) / 12) * (m α)⁻¹)
    let dξ : ℝ → ℝ := fun α ↦ condExpAbove ξ (fun ω ↦ G ω + ξ ω) P (m α) -
      (((β - 1) / (β - 2)) * m α - (β - 1) / (2 * (β - 2)))
    have hdG_lim : Tendsto dG (𝓝[>] 0) (𝓝 0) := by
      have h := hG_lim.sub ((tendsto_const_nhds (x := (1 : ℝ) / 2)).add
        (hminv_0.const_mul ((β - 1) / 12)))
      simpa only [dG, mul_zero, add_zero, sub_self] using h
    have hprod_diff :
        Tendsto (fun α ↦ condExpAbove G (fun ω ↦ G ω + ξ ω) P (m α) *
          condExpAbove ξ (fun ω ↦ G ω + ξ ω) P (m α) -
          (((β - 1) / (2 * (β - 2))) * m α + (β - 1) * (β - 4) / (12 * (β - 2))))
          (𝓝[>] 0) (𝓝 0) := by
      have hterm1 := hξ1.const_mul (1 / 2 : ℝ)
      have hterm2 := hG1.const_mul ((β - 1) / (β - 2))
      have hterm3 := hdG_lim.const_mul ((β - 1) / (2 * (β - 2)))
      have hterm4 := (hminv_0.const_mul ((β - 1) / 12)).mul hξ1
      have hterm5 := hdG_lim.mul hξ1
      have hterm6 := hminv_0.const_mul ((β - 1) ^ 2 / (24 * (β - 2)))
      have hsum := (((((hterm1.add hterm2).sub hterm3).add hterm4).add hterm5).sub hterm6)
      simp only [mul_zero, add_zero, sub_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards [hm_top.eventually_gt_atTop 0] with α hm0
      have hm_ne : m α ≠ 0 := hm0.ne'
      have hβ₂ : β - 2 ≠ 0 := by linarith
      dsimp only [dG, dξ]
      have h1 : (condExpAbove G (fun ω ↦ G ω + ξ ω) P (m α) -
          (1 / 2 + ((β - 1) / 12) * (m α)⁻¹)) / (m α)⁻¹ =
          (condExpAbove G (fun ω ↦ G ω + ξ ω) P (m α) -
            (1 / 2 + ((β - 1) / 12) * (m α)⁻¹)) * m α := by
        rw [div_inv_eq_mul]
      rw [h1]
      field_simp [hm_ne, hβ₂]
      ring
    have h := (hGξ.sub hprod_diff).add_const (-((β - 1) / (12 * (β - 2))))
    simp only [sub_zero, zero_add] at h
    refine h.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin, hα_thresh] with α (hα_pos : 0 < α) hα
    rw [condCovAbove_eq_sub (hα.measure_ne_zero hα_pos) hG_mem hξ_mem]
    have hβ₂ : β - 2 ≠ 0 := by linarith
    field_simp [hβ₂]
    ring
  have hcovGM :
      Tendsto (fun α ↦ condCovAbove G (fun ω ↦ G ω + ξ ω) (fun ω ↦ G ω + ξ ω) P (m α))
        (𝓝[>] 0) (𝓝 (-(1 / (12 * (β - 2))))) := by
    have h := hvarG.add hcovGξ
    have hval : (1 : ℝ) / 12 + -((β - 1) / (12 * (β - 2))) = -(1 / (12 * (β - 2))) := by
      have hβ₂ : β - 2 ≠ 0 := by linarith
      field_simp [hβ₂]; ring
    rw [hval] at h
    refine h.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin, hα_thresh] with α (hα_pos : 0 < α) hα
    have _ : IsProbabilityMeasure (condMeasureAbove (fun ω ↦ G ω + ξ ω) P (m α)) :=
      isProbabilityMeasure_condMeasureAbove_of_threshold hα_pos hα
    have hGα := memLp_condMeasureAbove (M := fun ω ↦ G ω + ξ ω) (m := m α) hG_mem
    have hξα := memLp_condMeasureAbove (M := fun ω ↦ G ω + ξ ω) (m := m α) hξ_mem
    rw [condVarAbove_def, condCovAbove_def, condCovAbove_def]
    change Var[G; condMeasureAbove (fun ω ↦ G ω + ξ ω) P (m α)] +
        cov[G, ξ; condMeasureAbove (fun ω ↦ G ω + ξ ω) P (m α)] =
      cov[G, G + ξ; condMeasureAbove (fun ω ↦ G ω + ξ ω) P (m α)]
    rw [covariance_add_right hGα hGα hξα, covariance_self hGα.aemeasurable]
  have hξ_div : Tendsto (fun α ↦ condExpAbove ξ (fun ω ↦ G ω + ξ ω) P (m α) / m α)
      (𝓝[>] 0) (𝓝 ((β - 1) / (β - 2))) := by
    have h := (hξ1.mul hminv_0).add
      ((hminv_0.const_mul (-((β - 1) / (2 * (β - 2))))).add
        (tendsto_const_nhds (x := (β - 1) / (β - 2))))
    simp only [mul_zero, zero_add] at h
    refine h.congr' ?_
    filter_upwards [hm_top.eventually_gt_atTop 0] with α hm0
    have hm_ne : m α ≠ 0 := hm0.ne'
    have hβ₂ : β - 2 ≠ 0 := by linarith
    field_simp [hm_ne, hβ₂]
    ring
  have hξ2_div :
      Tendsto (fun α ↦ condExpAbove (fun ω ↦ ξ ω ^ 2) (fun ω ↦ G ω + ξ ω) P (m α) / m α ^ 2)
        (𝓝[>] 0) (𝓝 ((β - 1) / (β - 3))) := by
    have h0 := hξ2.add_const ((β - 1) / (β - 3))
    rw [zero_add] at h0
    refine h0.congr' ?_
    filter_upwards [hm_top.eventually_gt_atTop 0] with α hm0
    have hm_ne : m α ≠ 0 := hm0.ne'
    field_simp [hm_ne]
    ring
  have hvarξ :
      Tendsto (fun α ↦ condVarAbove ξ (fun ω ↦ G ω + ξ ω) P (m α) / m α ^ 2)
        (𝓝[>] 0) (𝓝 ((β - 1) / ((β - 2) ^ 2 * (β - 3)))) := by
    have h := hξ2_div.sub (hξ_div.pow 2)
    have hval : (β - 1) / (β - 3) - ((β - 1) / (β - 2)) ^ 2 =
        (β - 1) / ((β - 2) ^ 2 * (β - 3)) := by
      have hβ₂ : β - 2 ≠ 0 := by linarith
      have hβ₃ : β - 3 ≠ 0 := by linarith
      field_simp [hβ₂, hβ₃]; ring
    rw [hval] at h
    refine h.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin, hα_thresh, hm_top.eventually_gt_atTop 0]
      with α (hα_pos : 0 < α) hα hm0
    rw [condVarAbove_eq_sub (hα.measure_ne_zero hα_pos) hξ_mem]
    field_simp [hm0.ne']
  have hvarM :
      Tendsto (fun α ↦ condVarAbove (fun ω ↦ G ω + ξ ω) (fun ω ↦ G ω + ξ ω) P (m α) / m α ^ 2)
        (𝓝[>] 0) (𝓝 ((β - 1) / ((β - 2) ^ 2 * (β - 3)))) := by
    have h0_1 : Tendsto (fun α ↦ condVarAbove G (fun ω ↦ G ω + ξ ω) P (m α) / m α ^ 2)
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [div_eq_mul_inv, inv_pow, zero_pow (by norm_num : 2 ≠ 0), mul_zero] using
        hvarG.mul (hminv_0.pow 2)
    have h0_2 : Tendsto (fun α ↦ 2 * (condCovAbove G ξ (fun ω ↦ G ω + ξ ω) P (m α) / m α ^ 2))
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [div_eq_mul_inv, inv_pow, zero_pow (by norm_num : 2 ≠ 0), mul_zero] using
        (hcovGξ.mul (hminv_0.pow 2)).const_mul 2
    have h := (h0_1.add hvarξ).add h0_2
    simpa only [zero_add, add_zero] using h.congr' (by
      filter_upwards [eventually_mem_nhdsWithin, hα_thresh, hm_top.eventually_gt_atTop 0]
        with α (hα_pos : 0 < α) hα hm0
      have _ : IsProbabilityMeasure (condMeasureAbove (fun ω ↦ G ω + ξ ω) P (m α)) :=
        isProbabilityMeasure_condMeasureAbove_of_threshold hα_pos hα
      have hGα := memLp_condMeasureAbove (M := fun ω ↦ G ω + ξ ω) (m := m α) hG_mem
      have hξα := memLp_condMeasureAbove (M := fun ω ↦ G ω + ξ ω) (m := m α) hξ_mem
      have hv : Var[fun ω ↦ G ω + ξ ω; condMeasureAbove (fun ω ↦ G ω + ξ ω) P (m α)] =
          Var[G; condMeasureAbove (fun ω ↦ G ω + ξ ω) P (m α)] +
            Var[ξ; condMeasureAbove (fun ω ↦ G ω + ξ ω) P (m α)] +
            2 * cov[G, ξ; condMeasureAbove (fun ω ↦ G ω + ξ ω) P (m α)] := by
        change Var[G + ξ; condMeasureAbove (fun ω ↦ G ω + ξ ω) P (m α)] = _
        rw [variance_add hGα hξα]; ring
      rw [condVarAbove_def, condVarAbove_def, condVarAbove_def, condCovAbove_def, hv]
      field_simp [hm0.ne'])
  exact ⟨hvarG, hcovGξ, hcovGM, hvarξ, hvarM⟩

/-- **Goodhart correlation decay for uniform goal and power-law discrepancy (general scale)**:
as $\alpha \to 0^+$, $\rho_\alpha / \big(-\sqrt{\frac{\beta - 3}{12(\beta - 1)}} \eta^{-1}
\alpha^{\frac{1}{\beta - 1}}\big) \to 1$. -/
theorem theorem_uniform_power_general (hη : 0 < η) (hβ : 3 < β) (hβ4 : β ≠ 4)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (paretoMeasure η (β - 1)) P) (hIndep : IndepFun G ξ P)
    (m : ℝ → ℝ) (hα_thresh : ∀ᶠ α in 𝓝[>] 0, IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α (m α)) :
    Tendsto (fun α ↦ condCorrAbove G (fun ω ↦ G ω + ξ ω) P (m α) /
      (-√((β - 3) / (12 * (β - 1))) * η⁻¹ * α ^ (1 / (β - 1)))) (𝓝[>] 0) (𝓝 1) := by
  have _ : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have hm_top := tendsto_uniformPower_threshold hη hβ hG hξ hIndep m hα_thresh
  have hm_div := tendsto_uniformPower_threshold_div hη hβ hG hξ hIndep m hα_thresh
  obtain ⟨hvarG, _, hcovGM, _, hvarM⟩ :=
    uniformPower_var_cov_asymptotic hη hβ hβ4 hG hξ hIndep m hα_thresh
  have hβ₁ : 0 < β - 1 := by linarith
  have hβ₂ : 0 < β - 2 := by linarith
  have hβ₃ : 0 < β - 3 := by linarith
  have hsqrtG := (Real.continuous_sqrt.tendsto (1 / 12)).comp hvarG
  have hsqrtM := (Real.continuous_sqrt.tendsto ((β - 1) / ((β - 2) ^ 2 * (β - 3)))).comp hvarM
  have hdenom_pos : 0 < √(1 / 12) * √((β - 1) / ((β - 2) ^ 2 * (β - 3))) :=
    mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr (by positivity))
  have hratio_m :
      Tendsto (fun α ↦ condCorrAbove G (fun ω ↦ G ω + ξ ω) P (m α) * m α)
        (𝓝[>] 0) (𝓝 (-√((β - 3) / (12 * (β - 1))))) := by
    have hdiv := hcovGM.div (hsqrtG.mul hsqrtM) hdenom_pos.ne'
    have hval : -(1 / (12 * (β - 2))) /
        (√(1 / 12) * √((β - 1) / ((β - 2) ^ 2 * (β - 3)))) =
        -√((β - 3) / (12 * (β - 1))) := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_div hβ₁.le,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hβ₂.le, Real.sqrt_div hβ₃.le,
        Real.sqrt_mul (by norm_num)]
      have h12 : √12 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have h1 : √(β - 1) ≠ 0 := (Real.sqrt_pos.mpr hβ₁).ne'
      have h3 : √(β - 3) ≠ 0 := (Real.sqrt_pos.mpr hβ₃).ne'
      field_simp [hβ₂.ne', h12, h1, h3]
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)]
    rw [hval] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hm_top.eventually_gt_atTop 0] with α hm0
    simp only [Pi.div_apply, Function.comp_apply, condCorrAbove_eq, condVarAbove_def,
      Real.sqrt_div (variance_nonneg _ _), Real.sqrt_sq hm0.le]
    field_simp [hm0.ne']
  have hcomb := hratio_m.div hm_div one_ne_zero
  rw [div_one] at hcomb
  have hc_ne : -√((β - 3) / (12 * (β - 1))) ≠ 0 :=
    neg_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hfinal := hcomb.div_const (-√((β - 3) / (12 * (β - 1))))
  rw [div_self hc_ne] at hfinal
  refine hfinal.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin, hm_top.eventually_gt_atTop 0]
    with α (hα_pos : 0 < α) hm0
  simp only [Pi.div_apply]
  rw [Real.rpow_neg hα_pos.le]
  field_simp [hc_ne, hη.ne', hm0.ne', (Real.rpow_pos_of_pos hα_pos _).ne']

/-- **Theorem 3 (`\label{th:uniform_power}`, `results.tex`, line 67)**:
for $\eta = (\beta - 2) \sqrt{\frac{\beta - 3}{\beta - 1}} \varepsilon$ ($\varepsilon > 0$,
$\beta > 3$, $\beta \neq 4$), $\rho_\alpha / \big(-\frac{\alpha^{1/(\beta - 1)}}{\sqrt{12}
(\beta - 2) \varepsilon}\big) \to 1$ as $\alpha \to 0^+$. -/
theorem theorem_uniform_power {ε : ℝ} (hε : 0 < ε) (hβ : 3 < β) (hβ4 : β ≠ 4)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (paretoMeasure ((β - 2) * √((β - 3) / (β - 1)) * ε) (β - 1)) P)
    (hIndep : IndepFun G ξ P)
    (m : ℝ → ℝ) (hα_thresh : ∀ᶠ α in 𝓝[>] 0, IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α (m α)) :
    Tendsto (fun α ↦ condCorrAbove G (fun ω ↦ G ω + ξ ω) P (m α) /
      (-(α ^ (1 / (β - 1)) / (√12 * (β - 2) * ε)))) (𝓝[>] 0) (𝓝 1) := by
  have hβ₁ : 0 < β - 1 := by linarith
  have hβ₂ : 0 < β - 2 := by linarith
  have hβ₃ : 0 < β - 3 := by linarith
  have hη : 0 < (β - 2) * √((β - 3) / (β - 1)) * ε := by positivity
  refine (theorem_uniform_power_general hη hβ hβ4 hG hξ hIndep m hα_thresh).congr' ?_
  filter_upwards with α
  have h12 : √12 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs1 : √(β - 1) ≠ 0 := (Real.sqrt_pos.mpr hβ₁).ne'
  have hs3 : √(β - 3) ≠ 0 := (Real.sqrt_pos.mpr hβ₃).ne'
  congr 1
  rw [Real.sqrt_div hβ₃.le, Real.sqrt_div hβ₃.le, Real.sqrt_mul (by norm_num)]
  field_simp [hβ₂.ne', hε.ne', h12, hs1, hs3]

/-- **Theorem 3 under exact variance calibration** ($\mathrm{noiseToSignalSq}(G, \xi, P) =
\varepsilon^2$, i.e. $\eta = (\beta - 2) \sqrt{\frac{\beta - 3}{\beta - 1}} \frac{\varepsilon}
{\sqrt{12}}$): $\rho_\alpha / \big(-\frac{\alpha^{1/(\beta - 1)}}{(\beta - 2) \varepsilon}\big)
\to 1$ as $\alpha \to 0^+$. -/
theorem theorem_uniform_power_calibrated {ε : ℝ} (hε : 0 < ε) (hβ : 3 < β) (hβ4 : β ≠ 4)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (paretoMeasure ((β - 2) * √((β - 3) / (β - 1)) * (ε / √12)) (β - 1)) P)
    (hIndep : IndepFun G ξ P)
    (m : ℝ → ℝ) (hα_thresh : ∀ᶠ α in 𝓝[>] 0, IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α (m α)) :
    Tendsto (fun α ↦ condCorrAbove G (fun ω ↦ G ω + ξ ω) P (m α) /
      (-(α ^ (1 / (β - 1)) / ((β - 2) * ε)))) (𝓝[>] 0) (𝓝 1) := by
  have hβ₁ : 0 < β - 1 := by linarith
  have hβ₂ : 0 < β - 2 := by linarith
  have hβ₃ : 0 < β - 3 := by linarith
  have hη : 0 < (β - 2) * √((β - 3) / (β - 1)) * (ε / √12) := by positivity
  refine (theorem_uniform_power_general hη hβ hβ4 hG hξ hIndep m hα_thresh).congr' ?_
  filter_upwards with α
  have h12 : √12 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs1 : √(β - 1) ≠ 0 := (Real.sqrt_pos.mpr hβ₁).ne'
  have hs3 : √(β - 3) ≠ 0 := (Real.sqrt_pos.mpr hβ₃).ne'
  congr 1
  rw [Real.sqrt_div hβ₃.le, Real.sqrt_div hβ₃.le, Real.sqrt_mul (by norm_num)]
  field_simp [hβ₂.ne', hε.ne', h12, hs1, hs3]

end SmallAlphaAsymptotics


end Papers.arxiv_2410_09638
