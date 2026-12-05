/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umut Şimşekli, Mert Gürbüzbalaban, Sinan
   Yıldırım, Lingjiong Zhu, "Privacy of SGD under Gaussian or Heavy-Tailed Noise: Guarantees
   without Gradient Clipping", arXiv:2403.02051 (v1), https://arxiv.org/abs/2403.02051. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Papers.arxiv_2403_02051.Assumptions

import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# KL-to-$V$-Norm Bound, Markov Chain Perturbation, and Dissipative Minimizers

This module formalizes the core perturbation and technical bounds for the privacy analysis of
noisy GD and minibatch SGD in `arXiv:2403.02051v1` (`main.tex`):
1. **Durmus–Moulines KL-to-$V$-norm inequality** (`lem_vnorm_kl`, Lemma 21, lines 1631–1637).
2. **Rudolf–Schweizer Markov chain perturbation theorem** (`integrable_iterLaw_of_drift`,
   `lem_perturb_new_with_integrability`, `lem_perturb_new`, Lemma 6, lines 285–307).
3. **Zhu et al. dissipative ERM stationary-point bound** (`norm_le_of_ermGrad_eq_zero`,
   `lem_nonconvex_minimizer`, Lemma 22, lines 1639–1648).

## Formalization notes

* `lem_vnorm_kl` explicitly assumes `klDiv μ ν ≠ ⊤` alongside `V^2`-integrability under `μ` and
  `ν`: in Lean `(⊤ : ℝ≥0∞).toReal = 0`, which would collapse the right-hand side to `0` if omitted.
* `lem_perturb_new` makes explicit the $V$-integrability hypotheses on `p₀`, `phat₀`, `P θ`, and
  `Phat θ` left implicit in the paper's $V$-norm notation.
-/

public section

noncomputable section

open InformationTheory MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2403_02051

/-! ### 1. KL-to-$V$-Norm Bound (Lemma 21) -/

section KLToWeightedTV

private lemma integrable_of_integrable_sq_of_one_le {S : Type*} [MeasurableSpace S]
    {μ : Measure S} {V : S → ℝ} (hV : Measurable V) (hV1 : ∀ x, 1 ≤ V x)
    (hV2 : Integrable (fun x ↦ V x ^ 2) μ) : Integrable V μ := by
  refine hV2.mono' hV.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hx1 := hV1 x; rw [Real.norm_of_nonneg (by linarith)]; nlinarith

/-- Durmus–Moulines KL-to-$V$-norm inequality (Lemma 21): for probability measures
$\mu, \nu$ with finite $\mathrm{KL}(\mu \mid \nu)$ and measurable weight $V \ge 1$ square-integrable
under both $\mu$ and $\nu$,
$\|\mu - \nu\|_V \le \sqrt{2} \sqrt{\nu(V^2) + \mu(V^2)} \sqrt{\mathrm{KL}(\mu \mid \nu)}$.
The guard `klDiv μ ν ≠ ⊤` is required because `(⊤ : ℝ≥0∞).toReal = 0` in Lean. -/
theorem lem_vnorm_kl {S : Type*} [MeasurableSpace S]
    {μ ν : Measure S} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {V : S → ℝ} (hV : Measurable V) (hV1 : ∀ x, 1 ≤ V x)
    (hV2μ : Integrable (fun x ↦ V x ^ 2) μ) (hV2ν : Integrable (fun x ↦ V x ^ 2) ν)
    (hkl : klDiv μ ν ≠ ⊤) :
    weightedTVDist V μ ν ≤
      Real.sqrt 2 * Real.sqrt (∫ x, V x ^ 2 ∂ν + ∫ x, V x ^ 2 ∂μ) *
        Real.sqrt (klDiv μ ν).toReal := by
  have hVμ := integrable_of_integrable_sq_of_one_le hV hV1 hV2μ
  have hVν := integrable_of_integrable_sq_of_one_le hV hV1 hV2ν
  set R := Real.sqrt 2 * Real.sqrt (∫ x, V x ^ 2 ∂ν + ∫ x, V x ^ 2 ∂μ) *
    Real.sqrt (klDiv μ ν).toReal
  refine (weightedTVDist_le_iff hVμ hVν (by positivity)).mpr fun h hm hle ↦ ?_
  set ρ : Measure S := μ + ν
  set p : S → ℝ := fun x ↦ (μ.rnDeriv ρ x).toReal
  set q : S → ℝ := fun x ↦ (ν.rnDeriv ρ x).toReal
  have hp_m : Measurable p := (μ.measurable_rnDeriv ρ).ennreal_toReal
  have hq_m : Measurable q := (ν.measurable_rnDeriv ρ).ennreal_toReal
  have hμρ : μ ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right ν
  have hνρ : ν ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right' μ
  have hp := (integrable_toReal_rnDeriv_mul_iff hμρ).mpr
    (hVμ.mono' hm.aestronglyMeasurable (ae_of_all _ hle))
  have hq := (integrable_toReal_rnDeriv_mul_iff hνρ).mpr
    (hVν.mono' hm.aestronglyMeasurable (ae_of_all _ hle))
  have hpV := (integrable_toReal_rnDeriv_mul_iff hμρ).mpr hVμ
  have hqV := (integrable_toReal_rnDeriv_mul_iff hνρ).mpr hVν
  have hpV2 := (integrable_toReal_rnDeriv_mul_iff hμρ).mpr hV2μ
  have hqV2 := (integrable_toReal_rnDeriv_mul_iff hνρ).mpr hV2ν
  have hV_abs_int : Integrable (fun x ↦ V x * |p x - q x|) ρ := by
    refine (hpV.add hqV).mono'
      (hV.mul (continuous_abs.measurable.comp (hp_m.sub hq_m))).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    have hV0 : 0 ≤ V x := le_trans zero_le_one (hV1 x)
    have hp0 : 0 ≤ p x := ENNReal.toReal_nonneg
    have hq0 : 0 ≤ q x := ENNReal.toReal_nonneg
    change ‖V x * |p x - q x|‖ ≤ p x * V x + q x * V x
    rw [Real.norm_of_nonneg (mul_nonneg hV0 (abs_nonneg _))]
    have habs : |p x - q x| ≤ p x + q x := by rw [abs_le]; constructor <;> linarith
    nlinarith
  have hsub_int : Integrable (fun x ↦ (p x - q x) * h x) ρ :=
    (hp.sub hq).congr (ae_of_all _ fun x ↦ by change p x * h x - q x * h x = _; ring)
  have hdiff_le : |∫ x, h x ∂μ - ∫ x, h x ∂ν| ≤ ∫ x, V x * |p x - q x| ∂ρ := by
    have hdiff : ∫ x, h x ∂μ - ∫ x, h x ∂ν = ∫ x, (p x - q x) * h x ∂ρ := by
      rw [← integral_toReal_rnDeriv_mul hμρ, ← integral_toReal_rnDeriv_mul hνρ,
        ← integral_sub hp hq]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; ring)
    rw [hdiff]
    refine abs_integral_le_integral_abs.trans (integral_mono hsub_int.norm hV_abs_int fun x ↦ ?_)
    rw [abs_mul, mul_comm (V x)]; exact mul_le_mul_of_nonneg_left (hle x) (abs_nonneg _)
  let f : S → ℝ := fun x ↦ |√(p x) - √(q x)|
  let g : S → ℝ := fun x ↦ V x * (√(p x) + √(q x))
  have hf_m : Measurable f := continuous_abs.measurable.comp (hp_m.sqrt.sub hq_m.sqrt)
  have hg_m : Measurable g := hV.mul (hp_m.sqrt.add hq_m.sqrt)
  have hsqrt_add_sq : ∀ x, (√(p x) + √(q x)) ^ 2 ≤ 2 * (p x + q x) := fun x ↦ by
    have hp0 : 0 ≤ p x := ENNReal.toReal_nonneg; have hq0 : 0 ≤ q x := ENNReal.toReal_nonneg
    nlinarith [sq_nonneg (√(p x) - √(q x)), Real.sq_sqrt hp0, Real.sq_sqrt hq0]
  have hf2_int : Integrable (fun x ↦ f x ^ 2) ρ := by
    refine (((Measure.integrable_toReal_rnDeriv (μ := μ) (ν := ρ)).add
      (Measure.integrable_toReal_rnDeriv (μ := ν) (ν := ρ))).const_mul 2).mono'
      (hf_m.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have hp0 : 0 ≤ p x := ENNReal.toReal_nonneg; have hq0 : 0 ≤ q x := ENNReal.toReal_nonneg
    change ‖f x ^ 2‖ ≤ 2 * (p x + q x)
    rw [Real.norm_of_nonneg (sq_nonneg _), show f x ^ 2 = (√(p x) - √(q x)) ^ 2 from sq_abs _]
    nlinarith [sq_nonneg (√(p x) + √(q x)), Real.sq_sqrt hp0, Real.sq_sqrt hq0]
  have hg2_int : Integrable (fun x ↦ g x ^ 2) ρ := by
    refine ((hpV2.add hqV2).const_mul 2).mono' (hg_m.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    change ‖g x ^ 2‖ ≤ 2 * (p x * V x ^ 2 + q x * V x ^ 2)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [g]; rw [mul_pow]
    nlinarith [hsqrt_add_sq x, sq_nonneg (V x)]
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    ((memLp_two_iff_integrable_sq hf_m.aestronglyMeasurable).mpr hf2_int)
    ((memLp_two_iff_integrable_sq hg_m.aestronglyMeasurable).mpr hg2_int)
  have hfg_eq : (fun x ↦ f x * g x) = fun x ↦ V x * |p x - q x| := by
    ext x
    have hp0 : 0 ≤ p x := ENNReal.toReal_nonneg; have hq0 : 0 ≤ q x := ENNReal.toReal_nonneg
    have hdiff : p x - q x = (√(p x) - √(q x)) * (√(p x) + √(q x)) := by
      linarith [Real.sq_sqrt hp0, Real.sq_sqrt hq0,
        show (√(p x) - √(q x)) * (√(p x) + √(q x)) = √(p x) ^ 2 - √(q x) ^ 2 by ring]
    dsimp only [f, g]
    rw [hdiff, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]; ring
  have hf2_eq : ∫ x, f x ^ 2 ∂ρ = hellingerSq μ ν := by
    rw [hellingerSq_def]; exact integral_congr_ae (ae_of_all _ fun x ↦ sq_abs _)
  have hhell_le := (ENNReal.ofReal_le_iff_le_toReal hkl).mp (ofReal_hellingerSq_le_klDiv μ ν)
  have hg2_le : ∫ x, g x ^ 2 ∂ρ ≤ 2 * (∫ x, V x ^ 2 ∂ν + ∫ x, V x ^ 2 ∂μ) := by
    calc ∫ x, g x ^ 2 ∂ρ
        ≤ ∫ x, 2 * (p x * V x ^ 2 + q x * V x ^ 2) ∂ρ :=
          integral_mono hg2_int ((hpV2.add hqV2).const_mul 2) fun x ↦ by
            dsimp only [g]; rw [mul_pow]; nlinarith [hsqrt_add_sq x, sq_nonneg (V x)]
      _ = 2 * (∫ x, V x ^ 2 ∂ν + ∫ x, V x ^ 2 ∂μ) := by
          rw [integral_const_mul, integral_add hpV2 hqV2, integral_toReal_rnDeriv_mul hμρ,
            integral_toReal_rnDeriv_mul hνρ, add_comm]
  have hprod_le : (∫ x, V x * |p x - q x| ∂ρ) ^ 2 ≤ R ^ 2 := by
    rw [← hfg_eq]
    have hV2_nn : 0 ≤ ∫ x, V x ^ 2 ∂ν + ∫ x, V x ^ 2 ∂μ :=
      add_nonneg (integral_nonneg fun x ↦ sq_nonneg (V x))
        (integral_nonneg fun x ↦ sq_nonneg (V x))
    have hR_sq : R ^ 2 = (klDiv μ ν).toReal * (2 * (∫ x, V x ^ 2 ∂ν + ∫ x, V x ^ 2 ∂μ)) := by
      dsimp only [R]; rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hV2_nn,
        Real.sq_sqrt ENNReal.toReal_nonneg]; ring
    rw [hR_sq]
    exact hcs.trans (mul_le_mul (hf2_eq ▸ hhell_le) hg2_le
      (integral_nonneg fun _ ↦ sq_nonneg _) ENNReal.toReal_nonneg)
  exact hdiff_le.trans (le_of_sq_le_sq hprod_le (by positivity))

end KLToWeightedTV

/-! ### 2. Markov Chain Perturbation (`lem:perturb_new`) -/

section MarkovPerturbation

private lemma integral_comp_measure {S : Type*} [MeasurableSpace S]
    {κ : Kernel S S} {μ : Measure S} {f : S → ℝ} (hf : Integrable f (κ ∘ₘ μ)) :
    ∫ z, f z ∂(κ ∘ₘ μ) = ∫ x, ∫ y, f y ∂κ x ∂μ := by
  rw [Measure.comp_eq_comp_const_apply] at hf ⊢
  simpa only [Kernel.const_apply] using Kernel.integral_comp hf

private lemma integrable_integral_comp_measure {S : Type*} [MeasurableSpace S]
    {κ : Kernel S S} {μ : Measure S} {f : S → ℝ} (hf : Integrable f (κ ∘ₘ μ)) :
    Integrable (fun x ↦ ∫ y, f y ∂κ x) μ := by
  have h' : Integrable f ((κ ∘ₖ Kernel.const Unit μ) ()) := by
    rwa [← Measure.comp_eq_comp_const_apply]
  simpa [Kernel.const_apply] using h'.integral_comp

private lemma integrable_comp_of_drift {S : Type*} [MeasurableSpace S] {κ : Kernel S S}
    {W : S → ℝ} (hW : Measurable W) (hW0 : ∀ θ, 0 ≤ W θ) {β H : ℝ}
    (hDrift : ∀ θ, Integrable W (κ θ) ∧ ∫ y, W y ∂(κ θ) ≤ β * W θ + H)
    {μ : Measure S} [IsFiniteMeasure μ] (hWμ : Integrable W μ) :
    Integrable W (κ ∘ₘ μ) := by
  refine (Measure.integrable_comp_iff hW.aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun θ ↦ (hDrift θ).1, ?_⟩
  refine ((hWμ.const_mul β).add (integrable_const H)).mono'
    hW.norm.stronglyMeasurable.integral_kernel.aestronglyMeasurable (ae_of_all _ fun θ ↦ ?_)
  have hnorm_eq : (∫ y, ‖W y‖ ∂κ θ) = ∫ y, W y ∂κ θ :=
    integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [Real.norm_of_nonneg (hW0 y)])
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hnorm_eq]; exact (hDrift θ).2

/-- Preservation of `W`-integrability and uniform Foster–Lyapunov moment bound along `iterLaw`:
if $W \ge 0$ is measurable, integrable under $\mu_0$, and satisfies
$\int W \, d\kappa(\theta, \cdot) \le \beta W(\theta) + H$ with $\beta \in [0, 1)$, then
$W$ is integrable under `iterLaw κ μ₀ k` with expectation at most
$\max(\mu_0(W), H / (1 - \beta))$ for every $k \in \mathbb{N}$. -/
theorem integrable_iterLaw_of_drift {S : Type*} [MeasurableSpace S]
    {κ : Kernel S S} [IsMarkovKernel κ] {μ₀ : Measure S} [IsProbabilityMeasure μ₀]
    {W : S → ℝ} (hW : Measurable W) (hW0 : ∀ θ, 0 ≤ W θ)
    {β H : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hDrift : ∀ θ, Integrable W (κ θ) ∧ ∫ y, W y ∂(κ θ) ≤ β * W θ + H)
    (hWμ₀ : Integrable W μ₀) (k : ℕ) :
    Integrable W (iterLaw κ μ₀ k) ∧
      ∫ θ, W θ ∂(iterLaw κ μ₀ k) ≤ max (∫ θ, W θ ∂μ₀) (H / (1 - β)) := by
  set M : ℝ := max (∫ θ, W θ ∂μ₀) (H / (1 - β))
  have hH_le : H ≤ (1 - β) * M := by
    linarith [(div_le_iff₀ (sub_pos.mpr hβ1)).mp (le_max_right (∫ θ, W θ ∂μ₀) (H / (1 - β)))]
  induction k with
  | zero => rw [iterLaw_zero]; exact ⟨hWμ₀, le_max_left _ _⟩
  | succ k ih =>
    rw [iterLaw_succ]
    have hint := integrable_comp_of_drift hW hW0 hDrift ih.1
    refine ⟨hint, ?_⟩
    rw [integral_comp_measure hint]
    have hdom : Integrable (fun θ ↦ β * W θ + H) (iterLaw κ μ₀ k) :=
      (ih.1.const_mul β).add (integrable_const H)
    have hle := integral_mono (integrable_integral_comp_measure hint) hdom fun θ ↦ (hDrift θ).2
    rw [integral_add (ih.1.const_mul β) (integrable_const H), integral_const_mul,
      integral_const, smul_eq_mul, probReal_univ, one_mul] at hle
    linarith [mul_le_mul_of_nonneg_left ih.2 hβ0]

private lemma integrable_pow_comp_of_ergodic {S : Type*} [MeasurableSpace S]
    {P : Kernel S S} {π : Measure S} {V : S → ℝ} {C ρ : ℝ}
    (hErg : IsVUniformlyErgodic P π V C ρ) {μ : Measure S} [IsProbabilityMeasure μ]
    (hVμ : Integrable V μ) (j : ℕ) :
    Integrable V ((P ^ j : Kernel S S) ∘ₘ μ) := by
  obtain ⟨_, _, hVm, hV1, hVπ, hVPj, hC0, hρ0, _, hbd⟩ :=
    (isVUniformlyErgodic_iff P π V C ρ).mp hErg
  have hV0 : ∀ x, 0 ≤ V x := fun x ↦ le_trans zero_le_one (hV1 x)
  refine (Measure.integrable_comp_iff hVm.aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun x ↦ hVPj x j, ?_⟩
  have hsm : AEStronglyMeasurable (fun x ↦ ∫ y, ‖V y‖ ∂((P ^ j) x)) μ :=
    hVm.norm.stronglyMeasurable.integral_kernel.aestronglyMeasurable
  refine ((integrable_const (∫ y, V y ∂π)).add (hVμ.const_mul (C * ρ ^ j))).mono' hsm
    (ae_of_all _ fun x ↦ ?_)
  have hnorm_eq : (∫ y, ‖V y‖ ∂((P ^ j) x)) = ∫ y, V y ∂((P ^ j) x) :=
    integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [Real.norm_of_nonneg (hV0 y)])
  have hdiff := (abs_integral_sub_le_weightedTVDist (hVPj x j) hVπ hVm fun y ↦
    by rw [abs_of_nonneg (hV0 y)]).trans (hbd x j)
  have hCρ : 0 ≤ C * ρ ^ j := mul_nonneg hC0.le (pow_nonneg hρ0 j)
  change ‖∫ y, ‖V y‖ ∂((P ^ j) x)‖ ≤ ∫ y, V y ∂π + C * ρ ^ j * V x
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hnorm_eq]
  linarith [(le_abs_self _).trans hdiff]

private lemma weightedTVDist_pow_comp_le {S : Type*} [MeasurableSpace S]
    {P : Kernel S S} {π : Measure S} {V : S → ℝ} {C ρ : ℝ}
    (hErg : IsVUniformlyErgodic P π V C ρ)
    {μ₁ μ₂ : Measure S} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hV1 : Integrable V μ₁) (hV2 : Integrable V μ₂) (j : ℕ) :
    weightedTVDist V ((P ^ j : Kernel S S) ∘ₘ μ₁) ((P ^ j : Kernel S S) ∘ₘ μ₂) ≤
      C * ρ ^ j * weightedTVDist V μ₁ μ₂ := by
  obtain ⟨_, _, _, _, hVπ, hVPj, hC0, hρ0, _, hbd⟩ :=
    (isVUniformlyErgodic_iff P π V C ρ).mp hErg
  have hV_comp1 := integrable_pow_comp_of_ergodic hErg hV1 j
  have hV_comp2 := integrable_pow_comp_of_ergodic hErg hV2 j
  have hcoeff_nn : 0 ≤ C * ρ ^ j := mul_nonneg hC0.le (pow_nonneg hρ0 j)
  refine (weightedTVDist_le_iff hV_comp1 hV_comp2
    (mul_nonneg hcoeff_nn (weightedTVDist_nonneg V μ₁ μ₂))).mpr fun h hm hle ↦ ?_
  have hh1 := hV_comp1.mono' hm.aestronglyMeasurable (ae_of_all _ hle)
  have hh2 := hV_comp2.mono' hm.aestronglyMeasurable (ae_of_all _ hle)
  let g : S → ℝ := fun y ↦ ∫ z, h z ∂((P ^ j) y) - ∫ z, h z ∂π
  have hgm : Measurable g := hm.stronglyMeasurable.integral_kernel.measurable.sub measurable_const
  have hg_le : ∀ y, |g y| ≤ (C * ρ ^ j) * V y := fun y ↦
    ((abs_integral_sub_le_weightedTVDist (hVPj y j) hVπ hm hle).trans (hbd y j)).trans_eq (by ring)
  have hmean : ∀ {μ : Measure S} [IsProbabilityMeasure μ],
      Integrable h ((P ^ j : Kernel S S) ∘ₘ μ) →
      ∫ z, h z ∂((P ^ j : Kernel S S) ∘ₘ μ) - ∫ z, h z ∂π = ∫ y, g y ∂μ := fun hhμ ↦ by
    rw [integral_comp_measure hhμ,
      integral_sub (integrable_integral_comp_measure hhμ) (integrable_const _),
      integral_const, smul_eq_mul, probReal_univ, one_mul]
  rw [show ∫ z, h z ∂((P ^ j : Kernel S S) ∘ₘ μ₁) - ∫ z, h z ∂((P ^ j : Kernel S S) ∘ₘ μ₂) =
      ∫ y, g y ∂μ₁ - ∫ y, g y ∂μ₂ by linarith [hmean hh1, hmean hh2]]
  have hW_bound := abs_integral_sub_le_weightedTVDist (hV1.const_mul (C * ρ ^ j))
    (hV2.const_mul (C * ρ ^ j)) hgm hg_le
  rwa [weightedTVDist_const_mul hcoeff_nn hV1 hV2] at hW_bound

private lemma integrable_V_comp_Phat {S : Type*} [MeasurableSpace S]
    {P Phat : Kernel S S} {π : Measure S} {V Vhat : S → ℝ} {C ρ γ : ℝ}
    (hErg : IsVUniformlyErgodic P π V C ρ)
    (hVP : ∀ θ, Integrable V (P θ)) (hVPhat : ∀ θ, Integrable V (Phat θ))
    (hGamma : ∀ θ, weightedTVDist V (P θ) (Phat θ) ≤ γ * Vhat θ)
    {ν : Measure S} [IsProbabilityMeasure ν]
    (hVν : Integrable V ν) (hVhatν : Integrable Vhat ν) :
    Integrable V (Phat ∘ₘ ν) := by
  obtain ⟨_, _, hVm, hV1, hVπ, _, _, _, _, hbd⟩ :=
    (isVUniformlyErgodic_iff P π V C ρ).mp hErg
  have hV0 : ∀ x, 0 ≤ V x := fun x ↦ le_trans zero_le_one (hV1 x)
  refine (Measure.integrable_comp_iff hVm.aestronglyMeasurable).mpr ⟨ae_of_all _ hVPhat, ?_⟩
  have hdom : Integrable (fun θ ↦ ∫ y, V y ∂π + C * ρ * V θ + γ * Vhat θ) ν :=
    ((integrable_const _).add (hVν.const_mul _)).add (hVhatν.const_mul γ)
  refine hdom.mono' hVm.norm.stronglyMeasurable.integral_kernel.aestronglyMeasurable
    (ae_of_all _ fun θ ↦ ?_)
  have hnorm_eq : (∫ y, ‖V y‖ ∂(Phat θ)) = ∫ y, V y ∂(Phat θ) :=
    integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [Real.norm_of_nonneg (hV0 y)])
  have hP_Phat : ∫ y, V y ∂(Phat θ) - ∫ y, V y ∂(P θ) ≤ γ * Vhat θ := by
    have hsub := abs_integral_sub_le_weightedTVDist (hVP θ) (hVPhat θ) hVm fun y ↦ by
      rw [abs_of_nonneg (hV0 y)]
    rw [abs_sub_comm] at hsub; exact (le_abs_self _).trans (hsub.trans (hGamma θ))
  have hP_π : ∫ y, V y ∂(P θ) - ∫ y, V y ∂π ≤ C * ρ * V θ := by
    have hsub := abs_integral_sub_le_weightedTVDist (hVP θ) hVπ hVm fun y ↦ by
      rw [abs_of_nonneg (hV0 y)]
    have herg1 := hbd θ 1; rw [pow_one] at herg1
    linarith [(le_abs_self _).trans (hsub.trans herg1)]
  change ‖∫ y, ‖V y‖ ∂(Phat θ)‖ ≤ ∫ y, V y ∂π + C * ρ * V θ + γ * Vhat θ
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hnorm_eq]; linarith

private lemma weightedTVDist_one_step_comp_le {S : Type*} [MeasurableSpace S]
    {P Phat : Kernel S S} {V Vhat : S → ℝ} {γ : ℝ}
    (hVP : ∀ θ, Integrable V (P θ)) (hVPhat : ∀ θ, Integrable V (Phat θ))
    (hγ0 : 0 ≤ γ) (hGamma : ∀ θ, weightedTVDist V (P θ) (Phat θ) ≤ γ * Vhat θ)
    (hVhat0 : ∀ θ, 0 ≤ Vhat θ) {ν : Measure S}
    (hVPν : Integrable V (P ∘ₘ ν)) (hVPhatν : Integrable V (Phat ∘ₘ ν))
    (hVhatν : Integrable Vhat ν) :
    weightedTVDist V (P ∘ₘ ν) (Phat ∘ₘ ν) ≤ γ * ∫ θ, Vhat θ ∂ν := by
  refine (weightedTVDist_le_iff hVPν hVPhatν
    (mul_nonneg hγ0 (integral_nonneg hVhat0))).mpr fun h hm hle ↦ ?_
  have hh1 := hVPν.mono' hm.aestronglyMeasurable (ae_of_all _ hle)
  have hh2 := hVPhatν.mono' hm.aestronglyMeasurable (ae_of_all _ hle)
  have hg1 := integrable_integral_comp_measure hh1
  have hg2 := integrable_integral_comp_measure hh2
  rw [integral_comp_measure hh1, integral_comp_measure hh2, ← integral_sub hg1 hg2]
  calc |∫ θ, (∫ y, h y ∂(P θ) - ∫ y, h y ∂(Phat θ)) ∂ν|
      ≤ ∫ θ, |∫ y, h y ∂(P θ) - ∫ y, h y ∂(Phat θ)| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ θ, γ * Vhat θ ∂ν :=
        integral_mono (hg1.sub hg2).norm (hVhatν.const_mul γ) fun θ ↦
          (abs_integral_sub_le_weightedTVDist (hVP θ) (hVPhat θ) hm hle).trans (hGamma θ)
    _ = γ * ∫ θ, Vhat θ ∂ν := integral_const_mul γ _

private lemma iterLaw_succ_left {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) (ν : Measure S) (k : ℕ) :
    iterLaw κ ν (k + 1) = iterLaw κ (κ ∘ₘ ν) k := by
  rw [iterLaw_def, iterLaw_def, Kernel.pow_add, pow_one]; exact Measure.comp_assoc.symm

private lemma perturb_same_init {S : Type*} [MeasurableSpace S]
    {P Phat : Kernel S S} [IsMarkovKernel P] [IsMarkovKernel Phat]
    {π : Measure S} {V Vhat : S → ℝ} {C ρ β H γ : ℝ}
    (hErg : IsVUniformlyErgodic P π V C ρ)
    (hVhat_meas : Measurable Vhat) (hVhat_ge : ∀ θ, 1 ≤ Vhat θ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hH : 0 < H)
    (hDrift : ∀ θ, Integrable Vhat (Phat θ) ∧ ∫ y, Vhat y ∂(Phat θ) ≤ β * Vhat θ + H)
    (hVP : ∀ θ, Integrable V (P θ)) (hVPhat : ∀ θ, Integrable V (Phat θ))
    (hγ0 : 0 ≤ γ) (hGamma : ∀ θ, weightedTVDist V (P θ) (Phat θ) ≤ γ * Vhat θ) :
    ∀ k : ℕ, ∀ (ν : Measure S) [IsProbabilityMeasure ν],
      Integrable V ν → Integrable Vhat ν →
      Integrable V (iterLaw P ν k) ∧ Integrable V (iterLaw Phat ν k) ∧
        Integrable Vhat (iterLaw Phat ν k) ∧
        weightedTVDist V (iterLaw P ν k) (iterLaw Phat ν k) ≤
          C * (1 - ρ ^ k) * (γ * max (∫ θ, Vhat θ ∂ν) (H / (1 - β)) / (1 - ρ)) := by
  obtain ⟨_, _, _, _, _, _, hC0, hρ0, hρ1, _⟩ := (isVUniformlyErgodic_iff P π V C ρ).mp hErg
  have hVhat0 : ∀ θ, 0 ≤ Vhat θ := fun θ ↦ le_trans zero_le_one (hVhat_ge θ)
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1; have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  intro k; induction k with
  | zero =>
    intro ν _ hVν hVhatν
    rw [iterLaw_zero, iterLaw_zero, weightedTVDist_self, pow_zero, sub_self, mul_zero, zero_mul]
    exact ⟨hVν, hVν, hVhatν, le_rfl⟩
  | succ k ih =>
    intro ν _ hVν hVhatν
    have hV_Pν : Integrable V (P ∘ₘ ν) := by
      simpa only [pow_one] using integrable_pow_comp_of_ergodic hErg hVν 1
    have hV_Phatν := integrable_V_comp_Phat hErg hVP hVPhat hGamma hVν hVhatν
    have ihPhat := ih (Phat ∘ₘ ν) hV_Phatν
      (integrable_comp_of_drift hVhat_meas hVhat0 hDrift hVhatν)
    have hV_P_Pν : Integrable V (iterLaw P (P ∘ₘ ν) k) := by
      rw [iterLaw_def]; exact integrable_pow_comp_of_ergodic hErg hV_Pν k
    rw [iterLaw_succ_left P ν k, iterLaw_succ_left Phat ν k]
    refine ⟨hV_P_Pν, ihPhat.2.1, ihPhat.2.2.1, ?_⟩
    have htri := weightedTVDist_triangle hV_P_Pν ihPhat.1 ihPhat.2.1
    have h1 : weightedTVDist V (iterLaw P (P ∘ₘ ν) k) (iterLaw P (Phat ∘ₘ ν) k) ≤
        C * ρ ^ k * weightedTVDist V (P ∘ₘ ν) (Phat ∘ₘ ν) := by
      rw [iterLaw_def, iterLaw_def]; exact weightedTVDist_pow_comp_le hErg hV_Pν hV_Phatν k
    have hstep1 := weightedTVDist_one_step_comp_le hVP hVPhat hγ0 hGamma hVhat0
      hV_Pν hV_Phatν hVhatν
    set M : ℝ := max (∫ θ, Vhat θ ∂ν) (H / (1 - β))
    have hdrift_one : ∫ θ, Vhat θ ∂(Phat ∘ₘ ν) ≤ M := by
      simpa only [iterLaw_succ, iterLaw_zero] using
        (integrable_iterLaw_of_drift hVhat_meas hVhat0 hβ0.le hβ1 hDrift hVhatν 1).2
    have hM_le : max (∫ θ, Vhat θ ∂(Phat ∘ₘ ν)) (H / (1 - β)) ≤ M :=
      max_le hdrift_one (le_max_right _ _)
    have hterm1 : weightedTVDist V (iterLaw P (P ∘ₘ ν) k) (iterLaw P (Phat ∘ₘ ν) k) ≤
        C * ρ ^ k * (γ * M) :=
      h1.trans (mul_le_mul_of_nonneg_left
        (hstep1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hγ0))
        (mul_nonneg hC0.le (pow_nonneg hρ0 k)))
    have hterm2 : weightedTVDist V (iterLaw P (Phat ∘ₘ ν) k) (iterLaw Phat (Phat ∘ₘ ν) k) ≤
        C * (1 - ρ ^ k) * (γ * M / (1 - ρ)) :=
      ihPhat.2.2.2.trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM_le hγ0) h1ρ.le)
        (mul_nonneg hC0.le (sub_nonneg.mpr (pow_le_one₀ hρ0 hρ1.le))))
    have halg : C * ρ ^ k * (γ * M) + C * (1 - ρ ^ k) * (γ * M / (1 - ρ)) =
        C * (1 - ρ ^ (k + 1)) * (γ * M / (1 - ρ)) := by
      rw [pow_succ']; field_simp [h1ρ.ne']; ring
    have hγM0 : 0 ≤ γ * M :=
      mul_nonneg hγ0 (le_trans (div_nonneg hH.le h1β.le) (le_max_right _ _))
    exact (by linarith [htri, hterm1, hterm2, hγM0] :
      weightedTVDist V (iterLaw P (P ∘ₘ ν) k) (iterLaw Phat (Phat ∘ₘ ν) k) ≤
        C * ρ ^ k * (γ * M) + C * (1 - ρ ^ k) * (γ * M / (1 - ρ))).trans_eq halg

/-- Rudolf–Schweizer $V$-norm Markov chain perturbation bound with `iterLaw` integrability
guarantees (Lemma 6). -/
theorem lem_perturb_new_with_integrability {S : Type*} [MeasurableSpace S]
    {P Phat : Kernel S S} [IsMarkovKernel P] [IsMarkovKernel Phat]
    {p₀ phat₀ π : Measure S} [IsProbabilityMeasure p₀] [IsProbabilityMeasure phat₀]
    {V Vhat : S → ℝ} {C ρ β H γ : ℝ}
    (hErg : IsVUniformlyErgodic P π V C ρ)
    (hVhat_meas : Measurable Vhat) (hVhat_ge : ∀ θ, 1 ≤ Vhat θ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hH : 0 < H)
    (hDrift : ∀ θ, Integrable Vhat (Phat θ) ∧ ∫ y, Vhat y ∂(Phat θ) ≤ β * Vhat θ + H)
    (hVp₀ : Integrable V p₀) (hVphat₀ : Integrable V phat₀)
    (hVhat_phat₀ : Integrable Vhat phat₀)
    (hVP : ∀ θ, Integrable V (P θ)) (hVPhat : ∀ θ, Integrable V (Phat θ))
    (hγ0 : 0 ≤ γ) (hGamma : ∀ θ, weightedTVDist V (P θ) (Phat θ) ≤ γ * Vhat θ) :
    ∀ k : ℕ,
      Integrable V (iterLaw P p₀ k) ∧ Integrable V (iterLaw Phat phat₀ k) ∧
        Integrable Vhat (iterLaw Phat phat₀ k) ∧
        weightedTVDist V (iterLaw P p₀ k) (iterLaw Phat phat₀ k) ≤
          C * (ρ ^ k * weightedTVDist V p₀ phat₀ +
            (1 - ρ ^ k) * (γ * max (∫ θ, Vhat θ ∂phat₀) (H / (1 - β)) / (1 - ρ))) := by
  intro k
  have hsame := perturb_same_init hErg hVhat_meas hVhat_ge hβ0 hβ1 hH hDrift hVP hVPhat hγ0 hGamma
    k phat₀ hVphat₀ hVhat_phat₀
  have hVp : Integrable V (iterLaw P p₀ k) := by
    rw [iterLaw_def]; exact integrable_pow_comp_of_ergodic hErg hVp₀ k
  have htri := weightedTVDist_triangle hVp hsame.1 hsame.2.1
  have hinit : weightedTVDist V (iterLaw P p₀ k) (iterLaw P phat₀ k) ≤
      C * ρ ^ k * weightedTVDist V p₀ phat₀ := by
    rw [iterLaw_def, iterLaw_def]; exact weightedTVDist_pow_comp_le hErg hVp₀ hVphat₀ k
  exact ⟨hVp, hsame.2.1, hsame.2.2.1,
    (htri.trans (add_le_add hinit hsame.2.2.2)).trans_eq (by ring)⟩

/-- Rudolf–Schweizer Markov chain perturbation bound (Lemma 6): under
$V$-uniform ergodicity of $P$, geometric Foster–Lyapunov drift of $\hat{P}$ on $\hat{V} \ge 1$,
and one-step kernel discrepancy $\|P(\theta, \cdot) - \hat{P}(\theta, \cdot)\|_V \le
\gamma \hat{V}(\theta)$,
$\|p_k - \hat{p}_k\|_V \le C \bigl(\rho^k \|p_0 - \hat{p}_0\|_V + (1 - \rho^k) \gamma \kappa /
(1 - \rho)\bigr)$ with $\kappa = \max\{\hat{p}_0(\hat{V}), H / (1 - \beta)\}$. -/
theorem lem_perturb_new {S : Type*} [MeasurableSpace S]
    {P Phat : Kernel S S} [IsMarkovKernel P] [IsMarkovKernel Phat]
    {p₀ phat₀ π : Measure S} [IsProbabilityMeasure p₀] [IsProbabilityMeasure phat₀]
    {V Vhat : S → ℝ} {C ρ β H γ : ℝ}
    (hErg : IsVUniformlyErgodic P π V C ρ)
    (hVhat_meas : Measurable Vhat) (hVhat_ge : ∀ θ, 1 ≤ Vhat θ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hH : 0 < H)
    (hDrift : ∀ θ, Integrable Vhat (Phat θ) ∧ ∫ y, Vhat y ∂(Phat θ) ≤ β * Vhat θ + H)
    (hVp₀ : Integrable V p₀) (hVphat₀ : Integrable V phat₀)
    (hVhat_phat₀ : Integrable Vhat phat₀)
    (hVP : ∀ θ, Integrable V (P θ)) (hVPhat : ∀ θ, Integrable V (Phat θ))
    (hγ0 : 0 ≤ γ) (hGamma : ∀ θ, weightedTVDist V (P θ) (Phat θ) ≤ γ * Vhat θ)
    (k : ℕ) :
    weightedTVDist V (iterLaw P p₀ k) (iterLaw Phat phat₀ k) ≤
      C * (ρ ^ k * weightedTVDist V p₀ phat₀ +
        (1 - ρ ^ k) * (γ * max (∫ θ, Vhat θ ∂phat₀) (H / (1 - β)) / (1 - ρ))) :=
  (lem_perturb_new_with_integrability hErg hVhat_meas hVhat_ge hβ0 hβ1 hH hDrift
    hVp₀ hVphat₀ hVhat_phat₀ hVP hVPhat hγ0 hGamma k).2.2.2

end MarkovPerturbation

/-! ### 3. Stationary-Point Norm Bound under Dissipativity (`lem:nonconvex:minimizer`) -/

section NonconvexMinimizer

/-- Under `IsDissipativeLoss f B m K` and $n \ge 1$, any parameter $\vartheta_\star$ satisfying
`ermGrad f θstar X_n = 0` obeys $\|\vartheta_\star\| \le (B + \sqrt{B^2 + 4 m K}) / (2 m)$. -/
theorem norm_le_of_ermGrad_eq_zero {X : Type*} {n d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → X → ℝ} {B m K : ℝ}
    {θstar : EuclideanSpace ℝ (Fin d)} {X_n : Fin n → X}
    (hn : 1 ≤ n) (hf : IsDissipativeLoss f B m K) (hgrad : ermGrad f θstar X_n = 0) :
    ‖θstar‖ ≤ (B + Real.sqrt (B ^ 2 + 4 * m * K)) / (2 * m) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : 0 < m := hf.m_pos
  have hnorm0 : ‖ermGrad f 0 X_n‖ ≤ B := by
    rw [ermGrad_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, gradient (fun w ↦ f w (X_n i)) 0‖
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (fun w ↦ f w (X_n i)) 0‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
      _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, B :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ hf.norm_gradient_zero_le (X_n i))
            (inv_nonneg.mpr hn_pos.le)
      _ = B := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hn_pos.ne']
  have hupper : ⟪ermGrad f θstar X_n - ermGrad f 0 X_n, θstar⟫ ≤ B * ‖θstar‖ := by
    calc ⟪ermGrad f θstar X_n - ermGrad f 0 X_n, θstar⟫
        = ⟪-ermGrad f 0 X_n, θstar⟫ := by rw [hgrad, zero_sub]
      _ ≤ ‖-ermGrad f 0 X_n‖ * ‖θstar‖ := real_inner_le_norm _ _
      _ ≤ B * ‖θstar‖ := by
          rw [norm_neg]; exact mul_le_mul_of_nonneg_right hnorm0 (norm_nonneg _)
  have hlower : m * ‖θstar‖ ^ 2 - K ≤ ⟪ermGrad f θstar X_n - ermGrad f 0 X_n, θstar⟫ := by
    rw [ermGrad_def, ermGrad_def, ← smul_sub, ← Finset.sum_sub_distrib,
      real_inner_smul_left, sum_inner]
    calc m * ‖θstar‖ ^ 2 - K
        = (n : ℝ)⁻¹ * ∑ _i : Fin n, (m * ‖θstar‖ ^ 2 - K) := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hn_pos.ne']
      _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
          ⟪gradient (fun w ↦ f w (X_n i)) θstar - gradient (fun w ↦ f w (X_n i)) 0, θstar⟫ :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ by simpa only [sub_zero] using hf.dissipative θstar 0 _)
            (inv_nonneg.mpr hn_pos.le)
  have hcomp_sq : (2 * m * ‖θstar‖ - B) ^ 2 ≤ B ^ 2 + 4 * m * K := by
    have h4m := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 4 * m)
      (by linarith : m * ‖θstar‖ ^ 2 - B * ‖θstar‖ - K ≤ 0)
    linarith [show (2 * m * ‖θstar‖ - B) ^ 2 =
      4 * m * (m * ‖θstar‖ ^ 2 - B * ‖θstar‖ - K) + (B ^ 2 + 4 * m * K) by ring]
  have hsqrt : 2 * m * ‖θstar‖ - B ≤ Real.sqrt (B ^ 2 + 4 * m * K) :=
    (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm ▸ Real.sqrt_le_sqrt hcomp_sq)
  exact (le_div_iff₀ (by positivity)).mpr (by linarith)

/-- Zhu et al. stationary-point norm bound (Lemma 22): under
`IsDissipativeLoss f B m K` and $n \ge 1$, any stationary points $\vartheta_\star$ and
$\hat{\vartheta}_\star$ of $\theta \mapsto F(\theta, X_n)$ and
$\theta \mapsto F(\theta, \hat{X}_n)$ satisfy
$\|\vartheta_\star\| \le (B + \sqrt{B^2 + 4 m K}) / (2 m)$ and
$\|\hat{\vartheta}_\star\| \le (B + \sqrt{B^2 + 4 m K}) / (2 m)$. -/
theorem lem_nonconvex_minimizer {X : Type*} {n d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → X → ℝ} {B m K : ℝ}
    {θstar θhatstar : EuclideanSpace ℝ (Fin d)} {X_n Xhat_n : Fin n → X}
    (hn : 1 ≤ n) (hf : IsDissipativeLoss f B m K)
    (hθ : gradient (fun θ ↦ ermLoss f θ X_n) θstar = 0)
    (hθhat : gradient (fun θ ↦ ermLoss f θ Xhat_n) θhatstar = 0) :
    ‖θstar‖ ≤ (B + Real.sqrt (B ^ 2 + 4 * m * K)) / (2 * m) ∧
      ‖θhatstar‖ ≤ (B + Real.sqrt (B ^ 2 + 4 * m * K)) / (2 * m) := by
  rw [gradient_ermLoss hf.differentiable] at hθ hθhat
  exact ⟨norm_le_of_ermGrad_eq_zero hn hf hθ, norm_le_of_ermGrad_eq_zero hn hf hθhat⟩

end NonconvexMinimizer

end Papers.arxiv_2403_02051

end
