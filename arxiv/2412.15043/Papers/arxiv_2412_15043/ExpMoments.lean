/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ion Grama, Michael Nussbaum, "A functional
   Hungarian construction for sums of independent random variables", arXiv:2412.15043,
   https://arxiv.org/abs/2412.15043. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_15043/README.md.
-/

public import Papers.arxiv_2412_15043.MainConstructionProps
public import Papers.arxiv_2412_15043.QuantileWrappers

import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Exponential Moment Bounds and Appendix Tail Lemmas

Formalization of the Appendix exponential moment inequalities, the coupled error processes
`\widetilde{S}_0^m` (`mainCoupledBlockErr`) and
`\widetilde{S}_{k,j}^m` (`mainCoupledDiffErr`), and the Section 6.1 block tail bound
(`\label{L P1}`; `\label{Lemma-exp-bound}` is formalized in `ExpBasicBound.lean`).

## Main declarations

* `Papers.arxiv_2412_15043.integrable_exp_mul_of_hasSakhanenkoCond`,
  `Papers.arxiv_2412_15043.mgf_le_exp_of_hasSakhanenkoCond`,
  `Papers.arxiv_2412_15043.lemma_L_A1`, `Papers.arxiv_2412_15043.lemma_L_A1_sum`,
  `Papers.arxiv_2412_15043.lemma_L_A1_abs_sum`, `Papers.arxiv_2412_15043.lemma_L_A2`,
  `Papers.arxiv_2412_15043.lemma_L_A3`: Appendix Sakhanenko and subexponential MGF wrappers.
* `Papers.arxiv_2412_15043.mainCoupledBlockErr`,
  `Papers.arxiv_2412_15043.mainCoupledBlockErr_def`,
  `Papers.arxiv_2412_15043.measurable_mainCoupledBlockErr`,
  `Papers.arxiv_2412_15043.mainCoupledDiffErr`,
  `Papers.arxiv_2412_15043.mainCoupledDiffErr_def`,
  `Papers.arxiv_2412_15043.measurable_mainCoupledDiffErr`: coupled error abbreviations and
  measurability.
* `Papers.arxiv_2412_15043.gaussianReal_abs_exp_moment_le`,
  `Papers.arxiv_2412_15043.mainCoupledBlock_exp_moment_le`,
  `Papers.arxiv_2412_15043.mainCoupledBlock_abs_exp_moment_le`: Gaussian and dyadic block
  exponential moment bounds.
* `Papers.arxiv_2412_15043.lemma_L_P1`: Section 6.1 dyadic block deviation probability estimate.

## Source correspondence

* `main.tex`: Section 6.1 (`\eqref{Aux-st-1}`, lines 1473–1540:
  Lemma `\label{L P1}`), and Appendix (lines 2135–2279: Lemma `\label{L A1}`, Lemma `\label{L A2}`,
  Lemma `\label{L A3}`).

## Formalization Notes

* `main.tex:1478`: writes $k = 0, \dots, m$ for $\widetilde{S}_{k,j}^m$, whereas
  $\widetilde{T}_{k,j}^m$ and $V_{k,j}^m$ are defined over $k = 0, \dots, m - 1$ (`k < m`).
* `main.tex:1516, 1521, 1531, 1536`: omits the tilde in $Y_{k,j}^m$, prints
  $E(\cdot)$ for $P(\cdot)$, and applies Lemma `\label{L A1}` up to $|t| \le \lambda / 3$
  without noting that the smoothed Gaussian variables $W_i^m$ require
  $\lambda' \le \min\{\lambda, (8 \sqrt{C_{\max}})^{-1}\}$ (using $\lambda_n \le 1$).
* `main.tex:2182`: prints $\lambda \ge 0$ instead of $\lambda > 0$.
* `main.tex:2252, 2273`: writes $S_n^* > \sqrt{x}$ and $(S_n^*)^2 / B_n$ in the
  proof for $S_n^* / B_n > \sqrt{x}$ and $(S_n^*)^2 / B_n^2$.
-/

public section

namespace Papers.arxiv_2412_15043

open ProbabilityTheory Filter Function MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal

/-! ### Private Helpers -/

section Helpers

private lemma integrable_exp_abs_and_integral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : Measurable Z) {t M : ℝ}
    (hpos : Integrable (fun ω ↦ Real.exp (t * Z ω)) P)
    (hneg : Integrable (fun ω ↦ Real.exp ((-t) * Z ω)) P)
    (hm_pos : ∫ ω, Real.exp (t * Z ω) ∂P ≤ M)
    (hm_neg : ∫ ω, Real.exp ((-t) * Z ω) ∂P ≤ M) :
    Integrable (fun ω ↦ Real.exp (t * |Z ω|)) P ∧
      ∫ ω, Real.exp (t * |Z ω|) ∂P ≤ 2 * M := by
  have hpt : ∀ ω, Real.exp (t * |Z ω|) ≤ Real.exp (t * Z ω) + Real.exp ((-t) * Z ω) := by
    intro ω
    rcases le_total 0 (Z ω) with h | h
    · rw [abs_of_nonneg h]; linarith [Real.exp_pos ((-t) * Z ω)]
    · rw [abs_of_nonpos h, show t * -Z ω = (-t) * Z ω by ring]
      linarith [Real.exp_pos (t * Z ω)]
  have hint : Integrable (fun ω ↦ Real.exp (t * |Z ω|)) P :=
    (hpos.add hneg).mono' (by fun_prop) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hpt ω)
  have hint_le : ∫ ω, Real.exp (t * |Z ω|) ∂P ≤ 2 * M := by
    have hm := integral_mono hint (hpos.add hneg) hpt
    dsimp only [Pi.add_apply] at hm
    rw [integral_add hpos hneg] at hm
    linarith
  exact ⟨hint, hint_le⟩

end Helpers

/-! ### Appendix Moment Wrappers -/

section AppendixWrappers

/-- Exponential integrability for a single Sakhanenko random variable up to `|t| ≤ lam`. -/
theorem integrable_exp_mul_of_hasSakhanenkoCond {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Ω → ℝ} {lam : ℝ} (hξ : Measurable ξ) (hsakh : HasSakhanenkoCond (P.map ξ) lam)
    {t : ℝ} (ht : |t| ≤ lam) :
    Integrable (fun ω ↦ Real.exp (t * ξ ω)) P :=
  (integrable_map_measure (by fun_prop) hξ.aemeasurable).mp (hsakh.integrable_exp_mul ht)

/-- Quadratic MGF bound for a single Sakhanenko random variable on the full range `|t| ≤ lam`. -/
theorem mgf_le_exp_of_hasSakhanenkoCond {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Ω → ℝ} {lam : ℝ} (hξ : Measurable ξ) (hsakh : HasSakhanenkoCond (P.map ξ) lam)
    {t : ℝ} (ht : |t| ≤ lam) :
    Integrable (fun ω ↦ Real.exp (t * ξ ω)) P ∧
      ∫ ω, Real.exp (t * ξ ω) ∂P ≤ Real.exp (t ^ 2 * ∫ ω, ξ ω ^ 2 ∂P) := by
  refine ⟨integrable_exp_mul_of_hasSakhanenkoCond hξ hsakh ht, ?_⟩
  have hmgf := hsakh.mgf_le_exp ht
  rwa [integral_map hξ.aemeasurable (by fun_prop),
    integral_map hξ.aemeasurable (by fun_prop)] at hmgf

/-- **Lemma A.1**: quadratic MGF bound for a Sakhanenko random variable on
`|t| ≤ lam / 3`. -/
theorem lemma_L_A1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Ω → ℝ} {lam : ℝ}
    (hξ : Measurable ξ) (hsakh : HasSakhanenkoCond (P.map ξ) lam) {t : ℝ} (ht : |t| ≤ lam / 3) :
    Integrable (fun ω ↦ Real.exp (t * ξ ω)) P ∧
      ∫ ω, Real.exp (t * ξ ω) ∂P ≤ Real.exp (t ^ 2 * ∫ ω, ξ ω ^ 2 ∂P) :=
  mgf_le_exp_of_hasSakhanenkoCond hξ hsakh (ht.trans (by linarith [hsakh.lam_pos]))

private lemma mgf_sum_le_exp_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {ξ : Fin m → Ω → ℝ} {lam : ℝ}
    (hξ : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ P)
    (hsakh : ∀ i, HasSakhanenkoCond (P.map (ξ i)) lam) {t : ℝ} (ht : |t| ≤ lam) :
    Integrable (fun ω ↦ Real.exp (t * ∑ i, ξ i ω)) P ∧
      ∫ ω, Real.exp (t * ∑ i, ξ i ω) ∂P ≤ Real.exp (t ^ 2 * ∑ i, ∫ ω, ξ i ω ^ 2 ∂P) := by
  have hprod : (fun ω ↦ Real.exp (t * ∑ i, ξ i ω)) =
      fun ω ↦ ∏ i : Fin m, Real.exp (t * ξ i ω) := by
    ext ω; simp [Finset.mul_sum, Real.exp_sum]
  have hint : Integrable (fun ω ↦ Real.exp (t * ∑ i, ξ i ω)) P := by
    have hpi : P.map (fun ω i ↦ ξ i ω) = Measure.pi (fun i ↦ P.map (ξ i)) :=
      hind.map_fun_eq_pi_map fun i ↦ (hξ i).aemeasurable
    have hvec : Measurable (fun ω (i : Fin m) ↦ ξ i ω) := measurable_pi_iff.mpr hξ
    have _ (i : Fin m) : IsProbabilityMeasure (P.map (ξ i)) :=
      (Measure.isProbabilityMeasure_map_iff (hξ i).aemeasurable).mpr inferInstance
    have hint_pi : Integrable (fun z : Fin m → ℝ ↦ ∏ i, Real.exp (t * z i))
        (Measure.pi fun i ↦ P.map (ξ i)) :=
      Integrable.fintype_prod fun i ↦ (hsakh i).integrable_exp_mul ht
    have hm_prod : Measurable (fun z : Fin m → ℝ ↦ ∏ i, Real.exp (t * z i)) :=
      Finset.measurable_prod _ fun i _ ↦
        Real.measurable_exp.comp (measurable_const.mul (measurable_pi_apply i))
    rw [← hpi, integrable_map_measure hm_prod.aestronglyMeasurable hvec.aemeasurable] at hint_pi
    simpa only [Function.comp_def, ← hprod] using hint_pi
  refine ⟨hint, ?_⟩
  have hind_exp : iIndepFun (fun i ω ↦ Real.exp (t * ξ i ω)) P :=
    hind.comp (fun _ u ↦ Real.exp (t * u)) fun _ ↦ by fun_prop
  have hint_i (i : Fin m) : Integrable (fun ω ↦ Real.exp (t * ξ i ω)) P :=
    integrable_exp_mul_of_hasSakhanenkoCond (hξ i) (hsakh i) ht
  rw [hprod, hind_exp.integral_fun_prod_eq_prod_integral fun i ↦
    (hint_i i).aestronglyMeasurable]
  calc ∏ i : Fin m, ∫ ω, Real.exp (t * ξ i ω) ∂P
      ≤ ∏ i : Fin m, Real.exp (t ^ 2 * ∫ ω, ξ i ω ^ 2 ∂P) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
          fun i _ ↦ (mgf_le_exp_of_hasSakhanenkoCond (hξ i) (hsakh i) ht).2
    _ = Real.exp (∑ i : Fin m, t ^ 2 * ∫ ω, ξ i ω ^ 2 ∂P) := (Real.exp_sum _ _).symm
    _ = Real.exp (t ^ 2 * ∑ i : Fin m, ∫ ω, ξ i ω ^ 2 ∂P) := by rw [Finset.mul_sum]

/-- Quadratic MGF bound for a sum of independent Sakhanenko random variables on
`|t| ≤ lam / 3`. -/
theorem lemma_L_A1_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} {ξ : Fin m → Ω → ℝ} {lam : ℝ} (hξ : ∀ i, Measurable (ξ i))
    (hind : iIndepFun ξ P) (hsakh : ∀ i, HasSakhanenkoCond (P.map (ξ i)) lam)
    {t : ℝ} (ht : |t| ≤ lam / 3) :
    Integrable (fun ω ↦ Real.exp (t * ∑ i, ξ i ω)) P ∧
      ∫ ω, Real.exp (t * ∑ i, ξ i ω) ∂P ≤ Real.exp (t ^ 2 * ∑ i, ∫ ω, ξ i ω ^ 2 ∂P) :=
  mgf_sum_le_exp_of_iIndepFun hξ hind hsakh (ht.trans (by linarith [abs_nonneg t]))

/-- Symmetric exponential moment bound for `|∑ i, ξ i|` under Sakhanenko summands on
`0 ≤ t ≤ lam / 3`. -/
theorem lemma_L_A1_abs_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {ξ : Fin m → Ω → ℝ} {lam : ℝ}
    (hξ : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ P)
    (hsakh : ∀ i, HasSakhanenkoCond (P.map (ξ i)) lam) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ lam / 3) :
    Integrable (fun ω ↦ Real.exp (t * |∑ i, ξ i ω|)) P ∧
      ∫ ω, Real.exp (t * |∑ i, ξ i ω|) ∂P ≤ 2 * Real.exp (t ^ 2 * ∑ i, ∫ ω, ξ i ω ^ 2 ∂P) := by
  have hpos := lemma_L_A1_sum hξ hind hsakh (by rwa [abs_of_nonneg ht0])
  have hneg := lemma_L_A1_sum hξ hind hsakh (by rwa [abs_neg, abs_of_nonneg ht0])
  rw [neg_sq] at hneg
  exact integrable_exp_abs_and_integral_le (Finset.measurable_sum _ fun i _ ↦ hξ i)
    hpos.1 hneg.1 hpos.2 hneg.2

/-- **Lemma A.2**: subexponential quadratic MGF bound for a centered random
variable satisfying `∫ exp (lam * |ξ|) ≤ c₁` with `0 < lam`. -/
theorem lemma_L_A2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → ℝ} {lam c₁ : ℝ} (hξ : Measurable ξ) (hlam : 0 < lam)
    (hmean : ∫ ω, ξ ω ∂P = 0) (hexp : Integrable (fun ω ↦ Real.exp (lam * |ξ ω|)) P)
    (hc₁ : ∫ ω, Real.exp (lam * |ξ ω|) ∂P ≤ c₁) {t : ℝ} (ht : |t| ≤ lam / 2) :
    Integrable (fun ω ↦ Real.exp (t * ξ ω)) P ∧
      ∫ ω, Real.exp (t * ξ ω) ∂P ≤ Real.exp ((4 * c₁ / lam ^ 2) * t ^ 2) := by
  have hint : Integrable (fun ω ↦ Real.exp (t * ξ ω)) P :=
    hexp.mono' (by fun_prop) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr <| calc
        t * ξ ω ≤ |t * ξ ω| := le_abs_self _
        _ = |t| * |ξ ω| := abs_mul t (ξ ω)
        _ ≤ lam * |ξ ω| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  refine ⟨hint, ?_⟩
  have hmean_map : ∫ x, x ∂(P.map ξ) = 0 := by
    change ∫ x : ℝ, id x ∂(P.map ξ) = 0
    rw [integral_map hξ.aemeasurable measurable_id.aestronglyMeasurable]; exact hmean
  have hexp_map : Integrable (fun x : ℝ ↦ Real.exp (lam * |x|)) (P.map ξ) :=
    (integrable_map_measure (by fun_prop) hξ.aemeasurable).mpr hexp
  have hc₁_map : ∫ x, Real.exp (lam * |x|) ∂(P.map ξ) ≤ c₁ := by
    rw [integral_map hξ.aemeasurable (by fun_prop)]; exact hc₁
  have hbound := mgf_le_exp_of_integrable_exp_abs hmean_map hlam hexp_map hc₁_map ht
  rwa [integral_map hξ.aemeasurable (by fun_prop)] at hbound

/-- **Lemma A.3**: uniform exponential moment bound on the truncated quadratic
statistic `(S_n^* / B_n)^2` for independent Sakhanenko summands. -/
theorem lemma_L_A3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} {lam : ℝ} (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hsakh : ∀ i, HasSakhanenkoCond (P.map (X i)) lam) :
    let S : Ω → ℝ := fun ω ↦ ∑ i : Fin n, X i ω
    let Bsq : ℝ := ∫ ω, S ω ^ 2 ∂P
    let Sstar : Ω → ℝ := fun ω ↦ if |S ω| ≤ Bsq then S ω else 0
    let c₁ : ℝ := (1 / 4 : ℝ) * min (lam / 3) (1 / 2)
    Integrable (fun ω ↦ Real.exp (c₁ * (Sstar ω ^ 2 / Bsq))) P ∧
      ∫ ω, Real.exp (c₁ * (Sstar ω ^ 2 / Bsq)) ∂P ≤ 1 + 2 / c₁ :=
  truncSq_exp_moment_le hn hX hind hsakh

end AppendixWrappers

/-! ### Coupled Error Processes (`\eqref{Aux-st-1}`) -/

section CoupledErrors

/-- Root block coupling error `S̃_0^m = Ỹ_{0,0}^m - W_{0,0}^m` (`\eqref{Aux-st-1}`). -/
noncomputable def mainCoupledBlockErr {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P' : Measure Ω') (P : Measure Ω) [IsFiniteMeasure P'] [IsFiniteMeasure P]
    (n M : ℕ) (v : ℕ → ℝ) (X : ℕ → Ω' → ℝ) (N : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  mainCoupledBlock P' P n M v X N m 0 0 ω - mainGaussBlock P' P n M v X N m 0 0 ω

/-- Unfolding lemma for `mainCoupledBlockErr`. -/
lemma mainCoupledBlockErr_def {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P' : Measure Ω') (P : Measure Ω) [IsFiniteMeasure P'] [IsFiniteMeasure P]
    (n M : ℕ) (v : ℕ → ℝ) (X : ℕ → Ω' → ℝ) (N : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) :
    mainCoupledBlockErr P' P n M v X N m ω =
      mainCoupledBlock P' P n M v X N m 0 0 ω - mainGaussBlock P' P n M v X N m 0 0 ω := by rfl

/-- Dyadic difference coupling error `S̃_{k,j}^m = T̃_{k,j}^m - V_{k,j}^m`
(`\eqref{Aux-st-1}`). -/
noncomputable def mainCoupledDiffErr {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P' : Measure Ω') (P : Measure Ω) [IsFiniteMeasure P'] [IsFiniteMeasure P]
    (n M : ℕ) (v : ℕ → ℝ) (X : ℕ → Ω' → ℝ) (N : ℕ → Ω → ℝ) (m k j : ℕ) (ω : Ω) : ℝ :=
  mainCoupledDiff P' P n M v X N m k j ω - mainGaussDiff P' P n M v X N m k j ω

/-- Unfolding lemma for `mainCoupledDiffErr`. -/
lemma mainCoupledDiffErr_def {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P' : Measure Ω') (P : Measure Ω) [IsFiniteMeasure P'] [IsFiniteMeasure P]
    (n M : ℕ) (v : ℕ → ℝ) (X : ℕ → Ω' → ℝ) (N : ℕ → Ω → ℝ) (m k j : ℕ) (ω : Ω) :
    mainCoupledDiffErr P' P n M v X N m k j ω =
      mainCoupledDiff P' P n M v X N m k j ω - mainGaussDiff P' P n M v X N m k j ω := by rfl

section Measurability
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P' : Measure Ω'} [IsProbabilityMeasure P'] {P : Measure Ω} [IsProbabilityMeasure P]
  {n nMin M : ℕ} {Cmin Cmax r : ℝ} {v : ℕ → ℝ} {X : ℕ → Ω' → ℝ} {N : ℕ → Ω → ℝ}
  (hCmin : 0 < Cmin) (hC : Cmin ≤ Cmax) (hr : 0 < r) (hnMin : 2 * Cmax / Cmin < (nMin : ℝ))
  (hn : nMin ≤ n) (hM : M = blockMaxLevel n nMin)
  (hvl : ∀ i ∈ Finset.Icc 1 n, r ^ 2 * Cmin ≤ v i)
  (hvu : ∀ i ∈ Finset.Icc 1 n, v i ≤ r ^ 2 * Cmax)
  (hX_indep : iIndepFun (fun k : ↥(Finset.Icc 1 n) ↦ X k.1) P')
  (hX_meas : ∀ k ∈ Finset.Icc 1 n, Measurable (X k))
  (hN_indep : iIndepFun (fun k : ↥(Finset.Icc 1 n) ↦ N k.1) P)
  (hN_meas : ∀ k ∈ Finset.Icc 1 n, Measurable (N k))
  (hN_law : ∀ k ∈ Finset.Icc 1 n, HasLaw (N k) (gaussianReal 0 (v k).toNNReal) P)
include hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas hN_indep hN_meas hN_law

private lemma measurable_mainCoupledBlock_aux {m k j : ℕ} (hm : m ≤ M) (hk : k ≤ m) :
    Measurable (mainCoupledBlock P' P n M v X N m k j) := by
  have hW := (lemma_CNSTR hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas hN_indep hN_meas
    hN_law hm).1.1
  have hv := mainLeafVar_pos hCmin hC hr hnMin hn hM hm hvl hvu
  rw [show mainCoupledBlock P' P n M v X N m k j =
      mainStepBlock P' P n M m v X (mainGaussElem P' P n M v X N m) k j from
    funext fun ω ↦ mainCoupledBlock_def P' P n M v X N m k j ω]
  exact measurable_mainStepBlock P' P hv hW hk

private lemma measurable_mainCoupledDiff_aux {m k j : ℕ} (hm : m ≤ M) (hk : k < m)
    (hj : j < 2 ^ k) : Measurable (mainCoupledDiff P' P n M v X N m k j) := by
  have hW := (lemma_CNSTR hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas hN_indep hN_meas
    hN_law hm).1.1
  have hv := mainLeafVar_pos hCmin hC hr hnMin hn hM hm hvl hvu
  rw [show mainCoupledDiff P' P n M v X N m k j =
      mainStepDiff P' P n M m v X (mainGaussElem P' P n M v X N m) k j from
    funext fun ω ↦ mainCoupledDiff_def P' P n M v X N m k j ω]
  exact measurable_mainStepDiff P' P hv hW hk hj

private lemma measurable_mainGaussDiff_aux {m k j : ℕ} (hm : m ≤ M) :
    Measurable (mainGaussDiff P' P n M v X N m k j) := by
  have hW := (lemma_CNSTR hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas hN_indep hN_meas
    hN_law hm).1.1
  rw [show mainGaussDiff P' P n M v X N m k j =
      mainStepGaussDiff n M m v (mainGaussElem P' P n M v X N m) k j from
    funext fun ω ↦ mainGaussDiff_def P' P n M v X N m k j ω]
  exact measurable_mainStepGaussDiff hW

/-- Measurability of the root coupling error `mainCoupledBlockErr P' P n M v X N m` for
`m ≤ M`. -/
lemma measurable_mainCoupledBlockErr {m : ℕ} (hm : m ≤ M) :
    Measurable (mainCoupledBlockErr P' P n M v X N m) := by
  have hW := (lemma_CNSTR hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas hN_indep hN_meas
    hN_law hm).1.1
  have hG : Measurable (mainGaussBlock P' P n M v X N m 0 0) := by
    rw [show mainGaussBlock P' P n M v X N m 0 0 =
        mainGaussBlockSum n M m (mainGaussElem P' P n M v X N m) v 0 0 from
      funext fun ω ↦ mainGaussBlock_def P' P n M v X N m 0 0 ω]
    exact measurable_mainGaussBlockSum hW
  rw [show mainCoupledBlockErr P' P n M v X N m = fun ω ↦
      mainCoupledBlock P' P n M v X N m 0 0 ω - mainGaussBlock P' P n M v X N m 0 0 ω from
    funext fun ω ↦ mainCoupledBlockErr_def P' P n M v X N m ω]
  exact (measurable_mainCoupledBlock_aux hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas
    hN_indep hN_meas hN_law hm (Nat.zero_le m)).sub hG

/-- Measurability of the dyadic difference error `mainCoupledDiffErr P' P n M v X N m k j` for
`m ≤ M`, `k < m`, and `j < 2 ^ k`. -/
lemma measurable_mainCoupledDiffErr {m k j : ℕ} (hm : m ≤ M) (hk : k < m) (hj : j < 2 ^ k) :
    Measurable (mainCoupledDiffErr P' P n M v X N m k j) := by
  rw [show mainCoupledDiffErr P' P n M v X N m k j = fun ω ↦
      mainCoupledDiff P' P n M v X N m k j ω - mainGaussDiff P' P n M v X N m k j ω from
    funext fun ω ↦ mainCoupledDiffErr_def P' P n M v X N m k j ω]
  exact (measurable_mainCoupledDiff_aux hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas
    hN_indep hN_meas hN_law hm hk hj).sub
    (measurable_mainGaussDiff_aux hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas hN_indep
      hN_meas hN_law hm)

end Measurability

end CoupledErrors

/-! ### Gaussian and Dyadic Block Exponential Moment Bounds -/

section ExpMomentHelpers

/-- Symmetric exponential moment bound `E exp(t |N|) ≤ 2 * exp(t^2 v₀ / 2)` for a centered
Gaussian random variable `N ~ gaussianReal 0 v₀`. -/
theorem gaussianReal_abs_exp_moment_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → ℝ} {v₀ : ℝ≥0} (hN : HasLaw N (gaussianReal 0 v₀) P) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * |N ω|)) P ∧
      ∫ ω, Real.exp (t * |N ω|) ∂P ≤ 2 * Real.exp (t ^ 2 * (v₀ : ℝ) / 2) := by
  have hstep (s : ℝ) : Integrable (fun ω ↦ Real.exp (s * N ω)) P ∧
      ∫ ω, Real.exp (s * N ω) ∂P = Real.exp (s ^ 2 * (v₀ : ℝ) / 2) := by
    have hint : Integrable (fun ω ↦ Real.exp (s * N ω)) P :=
      (integrable_map_measure (g := fun x : ℝ ↦ Real.exp (s * x)) (by fun_prop)
        hN.aemeasurable).mp
        (hN.map_eq ▸ integrable_exp_mul_gaussianReal (μ := (0 : ℝ)) (v := v₀) s)
    refine ⟨hint, ?_⟩
    rw [← integral_map (f := fun x : ℝ ↦ Real.exp (s * x)) hN.aemeasurable (by fun_prop),
      hN.map_eq]
    have hmgf := congrFun (mgf_id_gaussianReal (μ := (0 : ℝ)) (v := v₀)) s
    simpa only [mgf, id_eq, zero_mul, zero_add, mul_comm (v₀ : ℝ) (s ^ 2)] using hmgf
  have hpos := hstep t
  have hneg := hstep (-t)
  rw [neg_sq] at hneg
  have hpt : ∀ ω, Real.exp (t * |N ω|) ≤ Real.exp (t * N ω) + Real.exp ((-t) * N ω) := fun ω ↦ by
    rcases le_total 0 (N ω) with h | h
    · rw [abs_of_nonneg h]; linarith [Real.exp_pos ((-t) * N ω)]
    · rw [abs_of_nonpos h, show t * -N ω = (-t) * N ω by ring]; linarith [Real.exp_pos (t * N ω)]
  have hint : Integrable (fun ω ↦ Real.exp (t * |N ω|)) P :=
    (hpos.1.add hneg.1).mono'
      (((Real.continuous_exp.comp
        (continuous_const.mul continuous_abs)).measurable.comp_aemeasurable
        hN.aemeasurable).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hpt ω)
  have hint_le : ∫ ω, Real.exp (t * |N ω|) ∂P ≤ 2 * Real.exp (t ^ 2 * (v₀ : ℝ) / 2) := by
    have hm := integral_mono hint (hpos.1.add hneg.1) hpt
    dsimp only [Pi.add_apply] at hm
    rw [integral_add hpos.1 hneg.1, hpos.2, hneg.2] at hm
    linarith
  exact ⟨hint, hint_le⟩

private lemma mgf_le_exp_finsetSumLaw {m : ℕ} {μ : Fin m → Measure ℝ} {lam t : ℝ}
    (hs : IsSakhanenkoSum μ lam) (ht : |t| ≤ lam) :
    ∫ x, Real.exp (t * x) ∂finsetSumLaw μ ≤ Real.exp (t ^ 2 * ∫ x, x ^ 2 ∂finsetSumLaw μ) := by
  have _ := hs.isProbabilityMeasure_coord
  let Q : Measure (Fin m → ℝ) := Measure.pi μ
  have _ : IsProbabilityMeasure Q := inferInstance
  let Z (i : Fin m) (z : Fin m → ℝ) : ℝ := z i
  have hZm : ∀ i, Measurable (Z i) := measurable_pi_apply
  have hZi : iIndepFun Z Q := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hZs : ∀ i, HasSakhanenkoCond (Q.map (Z i)) lam := fun i ↦
    (measurePreserving_eval μ i).map_eq.symm ▸ hs.cond i
  have hbound := (mgf_sum_le_exp_of_iIndepFun hZm hZi hZs ht).2
  have hsum_m : Measurable (fun z : Fin m → ℝ ↦ ∑ i : Fin m, z i) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  have hvar : ∑ i, ∫ ω, Z i ω ^ 2 ∂Q = ∫ x, x ^ 2 ∂finsetSumLaw μ := by
    rw [hs.integral_sq_finsetSumLaw]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← (measurePreserving_eval μ i).map_eq, integral_map (hZm i).aemeasurable (by fun_prop)]
  rw [hvar] at hbound
  conv_lhs => rw [finsetSumLaw_def]
  change ∫ x, (fun y : ℝ ↦ Real.exp (t * y)) x ∂Measure.map (fun x ↦ ∑ i, x i) (Measure.pi μ) ≤
    _
  rw [integral_map hsum_m.aemeasurable (by fun_prop)]
  exact hbound

/-- Quadratic MGF bound `E exp(t * Ỹ_{k,j}^m) ≤ exp(t^2 * B_{k,j}^m)` for all `|t| ≤ lam'`
where `lam' = min lam (1 / (8 * √Cmax))`. -/
theorem mainCoupledBlock_exp_moment_le {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {P : Measure Ω} [IsProbabilityMeasure P]
    {n nMin M : ℕ} {Cmin Cmax r lam : ℝ} {v : ℕ → ℝ} {X : ℕ → Ω' → ℝ} {N : ℕ → Ω → ℝ}
    (hCmin : 0 < Cmin) (hC : Cmin ≤ Cmax) (hr : 0 < r) (hr1 : r ≤ 1)
    (hnMin : 2 * Cmax / Cmin < (nMin : ℝ)) (hn : nMin ≤ n) (hM : M = blockMaxLevel n nMin)
    (hvl : ∀ i ∈ Finset.Icc 1 n, r ^ 2 * Cmin ≤ v i)
    (hvu : ∀ i ∈ Finset.Icc 1 n, v i ≤ r ^ 2 * Cmax)
    (hv_eq : ∀ i ∈ Finset.Icc 1 n, v i = ∫ ω', X i ω' ^ 2 ∂P')
    (hX_indep : iIndepFun (fun k : ↥(Finset.Icc 1 n) ↦ X k.1) P')
    (hX_meas : ∀ k ∈ Finset.Icc 1 n, Measurable (X k))
    (hlam : 0 < lam) (hX_sak : ∀ i ∈ Finset.Icc 1 n, HasSakhanenkoCond (P'.map (X i)) lam)
    (hN_indep : iIndepFun (fun k : ↥(Finset.Icc 1 n) ↦ N k.1) P)
    (hN_meas : ∀ k ∈ Finset.Icc 1 n, Measurable (N k))
    (hN_law : ∀ k ∈ Finset.Icc 1 n, HasLaw (N k) (gaussianReal 0 (v k).toNNReal) P)
    {m k j : ℕ} (hm : m ≤ M) (hk : k ≤ m) (hj : j < 2 ^ k) {t : ℝ}
    (ht : |t| ≤ min lam (1 / (8 * Real.sqrt Cmax))) :
    Integrable (fun ω ↦ Real.exp (t * mainCoupledBlock P' P n M v X N m k j ω)) P ∧
      ∫ ω, Real.exp (t * mainCoupledBlock P' P n M v X N m k j ω) ∂P ≤
        Real.exp (t ^ 2 * blockVarSum n M m k j v) := by
  let lam' : ℝ := min lam (1 / (8 * Real.sqrt Cmax))
  have hCmax_pos : 0 < Cmax := lt_of_lt_of_le hCmin hC
  have hsCmax_pos : 0 < Real.sqrt Cmax := Real.sqrt_pos.mpr hCmax_pos
  have hlam'_pos : 0 < lam' := lt_min hlam (div_pos one_pos (mul_pos (by norm_num) hsCmax_pos))
  let S := dyadicBlockIdx n M m k j v
  let e := S.orderIsoOfFin rfl
  let μ : Fin S.card → Measure ℝ :=
    fun s ↦ (P'.prod P).map (mainSmoothedElem P' P n M v X N m (e s).1)
  have hlaw_cb := mainCoupledBlock_hasLaw hCmin hC hr hnMin hn hM hm hvl hvu hX_indep hX_meas
    hN_indep hN_meas hN_law hk hj
  have hlaw_src := mainSourceBlock_hasLaw_finsetSumLaw hCmin hC hr hnMin hn hM hm hvl hvu
    hX_indep hX_meas hN_indep hN_meas hN_law k j
  have hlaw : HasLaw (mainCoupledBlock P' P n M v X N m k j) (finsetSumLaw μ) P :=
    ⟨hlaw_cb.aemeasurable, hlaw_cb.map_eq.trans hlaw_src.map_eq⟩
  have hcard : 0 < S.card := Nat.lt_of_lt_of_le (by norm_num)
    (prop_IMKJ hCmin hC hr hnMin hn hM hm hk hj
      (fun _ hi ↦ hvl _ (mem_Icc_of_mem_blockIndices hi))
      (fun _ hi ↦ hvu _ (mem_Icc_of_mem_blockIndices hi)))
  have hsakh_μ : ∀ s : Fin S.card, HasSakhanenkoCond (μ s) lam' := fun s ↦ by
    have hi_J : (e s).1 ∈ blockIndices n M m :=
      dyadicBlockIdx_subset_blockIndices _ _ _ _ _ _ (e s).2
    have hi_Icc : (e s).1 * 2 ^ (M - m) ∈ Finset.Icc 1 n := mem_Icc_of_mem_blockIndices hi_J
    have hmap := map_mainSmoothedElem_eq hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas
      hN_indep hN_meas hN_law hm hi_J
    change (P'.prod P).map (mainSmoothedElem P' P n M v X N m (e s).1) = _ at hmap
    dsimp only [μ]; rw [hmap]
    by_cases hodd : (e s).1 ∈ blockOddIndices n M m
    · simp only [hodd, ↓reduceIte]
      exact (hX_sak _ hi_Icc).mono hlam'_pos (min_le_left _ _)
    · simp only [hodd, ↓reduceIte]
      have hv_pos : 0 < v ((e s).1 * 2 ^ (M - m)) :=
        (mul_pos (sq_pos_of_pos hr) hCmin).trans_le (hvl _ hi_Icc)
      have hv_nn : ((v ((e s).1 * 2 ^ (M - m))).toNNReal : ℝ) = v ((e s).1 * 2 ^ (M - m)) :=
        Real.coe_toNNReal _ hv_pos.le
      refine hasSakhanenkoCond_gaussianReal (by rw [hv_nn]; exact hv_pos) hlam'_pos ?_
      rw [hv_nn]
      have hsq_le : Real.sqrt (v ((e s).1 * 2 ^ (M - m))) ≤ Real.sqrt Cmax := by
        calc Real.sqrt (v ((e s).1 * 2 ^ (M - m)))
            ≤ Real.sqrt (r ^ 2 * Cmax) := Real.sqrt_le_sqrt (hvu _ hi_Icc)
          _ = r * Real.sqrt Cmax := by rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
          _ ≤ 1 * Real.sqrt Cmax := mul_le_mul_of_nonneg_right hr1 hsCmax_pos.le
          _ = Real.sqrt Cmax := one_mul _
      calc lam' * Real.sqrt (v ((e s).1 * 2 ^ (M - m)))
          ≤ lam' * Real.sqrt Cmax := mul_le_mul_of_nonneg_left hsq_le hlam'_pos.le
        _ ≤ (1 / (8 * Real.sqrt Cmax)) * Real.sqrt Cmax :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hsCmax_pos.le
        _ = 1 / 8 := by field_simp [hsCmax_pos.ne']
  have hsum_sak : IsSakhanenkoSum μ lam' := ⟨hlam'_pos, hcard, hsakh_μ⟩
  have hvar_eq : ∫ x, x ^ 2 ∂finsetSumLaw μ = blockVarSum n M m k j v := by
    rw [hsum_sak.integral_sq_finsetSumLaw]
    have hterm (s : Fin S.card) : ∫ x, x ^ 2 ∂(μ s) = v ((e s).1 * 2 ^ (M - m)) := by
      have hi_J : (e s).1 ∈ blockIndices n M m :=
        dyadicBlockIdx_subset_blockIndices _ _ _ _ _ _ (e s).2
      have hi_Icc : (e s).1 * 2 ^ (M - m) ∈ Finset.Icc 1 n := mem_Icc_of_mem_blockIndices hi_J
      have hmap := map_mainSmoothedElem_eq hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas
        hN_indep hN_meas hN_law hm hi_J
      dsimp only [μ]; rw [hmap]
      by_cases hodd : (e s).1 ∈ blockOddIndices n M m
      · simp only [hodd, ↓reduceIte]
        rw [integral_map (hX_meas _ hi_Icc).aemeasurable (by fun_prop), hv_eq _ hi_Icc]
      · simp only [hodd, ↓reduceIte, TauCeti.Probability.integral_sq_gaussianReal]
        have hv_pos : 0 < v ((e s).1 * 2 ^ (M - m)) :=
          (mul_pos (sq_pos_of_pos hr) hCmin).trans_le (hvl _ hi_Icc)
        rw [Real.coe_toNNReal _ hv_pos.le]; ring
    simp_rw [hterm]
    rw [blockVarSum_def]
    exact (Fintype.sum_equiv e.toEquiv _ (fun i : ↥S ↦ v (i.1 * 2 ^ (M - m))) fun _ ↦ rfl).trans
      (Finset.sum_coe_sort S fun i ↦ v (i * 2 ^ (M - m)))
  have hint : Integrable (fun ω ↦ (fun x : ℝ ↦ Real.exp (t * x))
      (mainCoupledBlock P' P n M v X N m k j ω)) P :=
    (integrable_map_measure (g := fun x : ℝ ↦ Real.exp (t * x)) (by fun_prop)
      hlaw.aemeasurable).mp (hlaw.map_eq ▸ hsum_sak.integrable_exp_mul_finsetSumLaw ht)
  refine ⟨hint, ?_⟩
  rw [← integral_map (f := fun x : ℝ ↦ Real.exp (t * x)) hlaw.aemeasurable (by fun_prop),
    hlaw.map_eq, ← hvar_eq]
  exact mgf_le_exp_finsetSumLaw hsum_sak ht

/-- Symmetric exponential moment bound `E exp(t |Ỹ_{k,j}^m|) ≤ 2 * exp(t^2 * B_{k,j}^m)` for
`0 ≤ t ≤ lam'`. -/
theorem mainCoupledBlock_abs_exp_moment_le {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {P : Measure Ω} [IsProbabilityMeasure P]
    {n nMin M : ℕ} {Cmin Cmax r lam : ℝ} {v : ℕ → ℝ} {X : ℕ → Ω' → ℝ} {N : ℕ → Ω → ℝ}
    (hCmin : 0 < Cmin) (hC : Cmin ≤ Cmax) (hr : 0 < r) (hr1 : r ≤ 1)
    (hnMin : 2 * Cmax / Cmin < (nMin : ℝ)) (hn : nMin ≤ n) (hM : M = blockMaxLevel n nMin)
    (hvl : ∀ i ∈ Finset.Icc 1 n, r ^ 2 * Cmin ≤ v i)
    (hvu : ∀ i ∈ Finset.Icc 1 n, v i ≤ r ^ 2 * Cmax)
    (hv_eq : ∀ i ∈ Finset.Icc 1 n, v i = ∫ ω', X i ω' ^ 2 ∂P')
    (hX_indep : iIndepFun (fun k : ↥(Finset.Icc 1 n) ↦ X k.1) P')
    (hX_meas : ∀ k ∈ Finset.Icc 1 n, Measurable (X k))
    (hlam : 0 < lam) (hX_sak : ∀ i ∈ Finset.Icc 1 n, HasSakhanenkoCond (P'.map (X i)) lam)
    (hN_indep : iIndepFun (fun k : ↥(Finset.Icc 1 n) ↦ N k.1) P)
    (hN_meas : ∀ k ∈ Finset.Icc 1 n, Measurable (N k))
    (hN_law : ∀ k ∈ Finset.Icc 1 n, HasLaw (N k) (gaussianReal 0 (v k).toNNReal) P)
    {m k j : ℕ} (hm : m ≤ M) (hk : k ≤ m) (hj : j < 2 ^ k) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t ≤ min lam (1 / (8 * Real.sqrt Cmax))) :
    Integrable (fun ω ↦ Real.exp (t * |mainCoupledBlock P' P n M v X N m k j ω|)) P ∧
      ∫ ω, Real.exp (t * |mainCoupledBlock P' P n M v X N m k j ω|) ∂P ≤
        2 * Real.exp (t ^ 2 * blockVarSum n M m k j v) := by
  have hpos := mainCoupledBlock_exp_moment_le hCmin hC hr hr1 hnMin hn hM hvl hvu hv_eq hX_indep
    hX_meas hlam hX_sak hN_indep hN_meas hN_law hm hk hj (by rwa [abs_of_nonneg ht0])
  have hneg := mainCoupledBlock_exp_moment_le hCmin hC hr hr1 hnMin hn hM hvl hvu hv_eq hX_indep
    hX_meas hlam hX_sak hN_indep hN_meas hN_law hm hk hj (by rwa [abs_neg, abs_of_nonneg ht0])
  rw [neg_sq] at hneg
  exact integrable_exp_abs_and_integral_le
    (measurable_mainCoupledBlock_aux hCmin hC hr hnMin hn hM hvl hvu hX_indep hX_meas hN_indep
      hN_meas hN_law hm hk) hpos.1 hneg.1 hpos.2 hneg.2

end ExpMomentHelpers

/-! ### Section 6.1 Exponential Tail Bound -/

section Section61Bounds

/-- **Lemma P.1**: exponential tail bound
`P(|Ỹ_{k,j}^m| > ε * B_{k,j}^m) ≤ 2 * exp(-c * B_{k,j}^m)` uniformly in `m ≤ M`, `k ≤ m`,
`j < 2 ^ k`, and `r ≤ 1`. -/
theorem lemma_L_P1 {Cmin Cmax lam ε : ℝ} (hCmin : 0 < Cmin) (hC : Cmin ≤ Cmax) (hlam : 0 < lam)
    (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
        {P' : Measure Ω'} [IsProbabilityMeasure P'] {P : Measure Ω} [IsProbabilityMeasure P]
        {n nMin M : ℕ} {r : ℝ} {v : ℕ → ℝ} {X : ℕ → Ω' → ℝ} {N : ℕ → Ω → ℝ},
        0 < r → r ≤ 1 → 2 * Cmax / Cmin < (nMin : ℝ) → nMin ≤ n → M = blockMaxLevel n nMin →
        (∀ i ∈ Finset.Icc 1 n, r ^ 2 * Cmin ≤ v i) →
        (∀ i ∈ Finset.Icc 1 n, v i ≤ r ^ 2 * Cmax) →
        (∀ i ∈ Finset.Icc 1 n, v i = ∫ ω', X i ω' ^ 2 ∂P') →
        iIndepFun (fun k : ↥(Finset.Icc 1 n) ↦ X k.1) P' →
        (∀ k ∈ Finset.Icc 1 n, Measurable (X k)) →
        (∀ i ∈ Finset.Icc 1 n, HasSakhanenkoCond (P'.map (X i)) lam) →
        iIndepFun (fun k : ↥(Finset.Icc 1 n) ↦ N k.1) P →
        (∀ k ∈ Finset.Icc 1 n, Measurable (N k)) →
        (∀ k ∈ Finset.Icc 1 n, HasLaw (N k) (gaussianReal 0 (v k).toNNReal) P) →
        ∀ {m k j : ℕ}, m ≤ M → k ≤ m → j < 2 ^ k →
          P.real {ω | ε * blockVarSum n M m k j v < |mainCoupledBlock P' P n M v X N m k j ω|} ≤
            2 * Real.exp (-c * blockVarSum n M m k j v) := by
  let lam' : ℝ := min lam (1 / (8 * Real.sqrt Cmax))
  have hsCmax_pos : 0 < Real.sqrt Cmax := Real.sqrt_pos.mpr (lt_of_lt_of_le hCmin hC)
  have hlam'_pos : 0 < lam' := lt_min hlam (div_pos one_pos (mul_pos (by norm_num) hsCmax_pos))
  let t : ℝ := min (ε / 2) lam'
  have ht_pos : 0 < t := lt_min (half_pos hε) hlam'_pos
  refine ⟨t * (ε / 2), mul_pos ht_pos (half_pos hε), ?_⟩
  intro Ω Ω' _ _ P' _ P _ n nMin M r v X N hr hr1 hnMin hn hM hvl hvu hv_eq hX_indep hX_meas
    hX_sak hN_indep hN_meas hN_law m k j hm hk hj
  have hmgf := mainCoupledBlock_abs_exp_moment_le hCmin hC hr hr1 hnMin hn hM hvl hvu hv_eq
    hX_indep hX_meas hlam hX_sak hN_indep hN_meas hN_law hm hk hj ht_pos.le (min_le_right _ _)
  set B : ℝ := blockVarSum n M m k j v
  have hB_pos : 0 < B := blockVarSum_pos hCmin hC hr hnMin hn hM hm hk hj
    (fun _ hi ↦ hvl _ (mem_Icc_of_mem_blockIndices hi))
    (fun _ hi ↦ hvu _ (mem_Icc_of_mem_blockIndices hi))
  have hsub : {ω | ε * B < |mainCoupledBlock P' P n M v X N m k j ω|} ⊆
      {ω | Real.exp (t * (ε * B)) ≤ Real.exp (t * |mainCoupledBlock P' P n M v X N m k j ω|)} :=
    fun ω hω ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω.le ht_pos.le)
  have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hmgf.1
    (Real.exp (t * (ε * B)))
  have hprob_le : Real.exp (t * (ε * B)) *
      P.real {ω | ε * B < |mainCoupledBlock P' P n M v X N m k j ω|} ≤
      2 * Real.exp (t ^ 2 * B) :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans
      (hmk.trans hmgf.2)
  have hexp_le : -t * (ε * B) + t ^ 2 * B ≤ -(t * (ε / 2)) * B := by
    have ht_half : t ≤ ε / 2 := min_le_left _ _
    have h1 : -t * ε + t ^ 2 ≤ -(t * (ε / 2)) := by nlinarith [ht_pos]
    nlinarith [hB_pos]
  calc P.real {ω | ε * B < |mainCoupledBlock P' P n M v X N m k j ω|}
      = Real.exp (-t * (ε * B)) * (Real.exp (t * (ε * B)) *
          P.real {ω | ε * B < |mainCoupledBlock P' P n M v X N m k j ω|}) := by
        rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-t * (ε * B)) * (2 * Real.exp (t ^ 2 * B)) :=
        mul_le_mul_of_nonneg_left hprob_le (Real.exp_pos _).le
    _ = 2 * Real.exp (-t * (ε * B) + t ^ 2 * B) := by rw [← mul_left_comm, ← Real.exp_add]
    _ ≤ 2 * Real.exp (-(t * (ε / 2)) * B) := by gcongr

end Section61Bounds

end Papers.arxiv_2412_15043
