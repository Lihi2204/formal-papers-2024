module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hrad Ghoukasian, Shahab Asoodeh,
   "Differentially Private Fair Binary Classifications", arXiv:2402.15603 (v2),
   https://arxiv.org/abs/2402.15603v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15603.AlgorithmDefs

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Laplace Concentration, First-Moment Bounds, and Product Lifting Helpers

Formalizes the Laplace tail and two-parameter concentration bounds (Appendix A, lines 1096–1104,
which feed into Equation (7) `\label{eq:laplace_upper_bound}`, lines 1114–1115, formalized with
empirical terms in `EmpiricalConcentration.probLe_sample_and_laplace_error_sum`) and exact first
absolute moments (Equation (10) `\label{eq: Expected Laplace}`, lines 1209–1212) of Hrad
Ghoukasian and Shahab Asoodeh, *Differentially Private Fair Binary Classifications*
(`arXiv:2402.15603v2`), together with Fubini-style product lifting lemmas for `ProbLe` and
expectations:

1. **Laplace tail and quantile bounds**:
   - Two-sided tail probability $\mathbb{P}_{L \sim \mathrm{Lap}(b)}(|L| > t) \le e^{-t / b}$
     (`measureReal_abs_gt_laplaceMeasure_le`) and ball lower bound
     (`one_sub_exp_le_measureReal_abs_le_laplaceMeasure`).
   - Single-coordinate quantile inequality $|L| \le_\eta \log(1 / \eta) b$
     (`probLe_abs_laplaceMeasure`, Appendix A lines 1096–1104).
   - **Two-parameter Laplace concentration** (Appendix A, lines 1096–1104, feeding into Equation
     (7) `\label{eq:laplace_upper_bound}`, lines 1114–1115; see
     `EmpiricalConcentration.probLe_sample_and_laplace_error_sum` for the full four-term bound
     with empirical terms): for $(L_0, L_1) \sim
     \mathrm{Lap}\bigl(\frac{1}{n_0 \varepsilon_2}\bigr) \otimes
     \mathrm{Lap}\bigl(\frac{1}{n_1 \varepsilon_3}\bigr)$ and $\eta_0, \eta_1 \in (0, 1]$,
     $|L_0| + |L_1| \le_{\eta_0 + \eta_1} \mathrm{laplaceNoiseQuantile}\,n_0\,n_1\,\varepsilon_2\,
     \varepsilon_3\,\eta_0\,\eta_1$ (`probLe_abs_add_abs_laplacePairMeasure`).
2. **Exact first absolute moments** (Appendix A, Equation (10) `\label{eq: Expected Laplace}`,
   lines 1209–1212):
   - $\mathbb{E}_{L \sim \mathrm{Lap}(b)}[|L|] = b$ (`integral_abs_laplaceMeasure`) and
     $\mathbb{E}_{(L_0, L_1)}[|L_0| + |L_1|] = \frac{1}{n_0 \varepsilon_2} +
     \frac{1}{n_1 \varepsilon_3}$ (`integral_abs_add_abs_laplacePairMeasure`).
3. **Product-space lifting helpers**:
   - Fiberwise `ProbLe` and integral inequalities on product probability spaces
     (`probLe_prod_of_forall`, `integral_prod_le_of_forall`).

## Main declarations

- `Papers.arxiv_2402_15603.measureReal_abs_gt_laplaceMeasure_le`,
  `Papers.arxiv_2402_15603.one_sub_exp_le_measureReal_abs_le_laplaceMeasure`,
  `Papers.arxiv_2402_15603.probLe_abs_laplaceMeasure`,
  `Papers.arxiv_2402_15603.probLe_abs_add_abs_laplacePairMeasure`: Laplace tail and two-parameter
  concentration bounds (lines 1096–1104) feeding into Appendix A Equation (7).
- `Papers.arxiv_2402_15603.integral_abs_laplaceMeasure`,
  `Papers.arxiv_2402_15603.integrable_abs_laplaceMeasure`,
  `Papers.arxiv_2402_15603.integrable_abs_add_abs_laplacePairMeasure`,
  `Papers.arxiv_2402_15603.integral_abs_add_abs_laplacePairMeasure`: first-moment evaluations
  for centered Laplace laws and `laplacePairMeasure` (Equation (10)
  `\label{eq: Expected Laplace}`).
- `Papers.arxiv_2402_15603.probLe_prod_of_forall`,
  `Papers.arxiv_2402_15603.integral_prod_le_of_forall`: Fubini lifting helpers for product
  probability laws.

## Source correspondence

- `second_version_arXiv_new_template.tex`:
  - Appendix A, Laplace concentration bounds (lines 1096–1104, feeding into Equation (7)
    `\label{eq:laplace_upper_bound}`, lines 1114–1115, combined with empirical terms in
    `EmpiricalConcentration.probLe_sample_and_laplace_error_sum`):
    `probLe_abs_laplaceMeasure`, `probLe_abs_add_abs_laplacePairMeasure`.
  - Appendix A, proof of Proposition 4, Equation (10) (`\label{eq: Expected Laplace}`,
    lines 1209–1212): `integral_abs_laplaceMeasure`, `integral_abs_add_abs_laplacePairMeasure`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2402_15603

section LaplaceBounds

/-- Two-sided tail probability bound for a centered Laplace law $\mathrm{Lap}(b)$ with $b > 0$:
for every $t \ge 0$, $\mathbb{P}_{L \sim \mathrm{Lap}(b)}(|L| > t) \le e^{-t / b}$. -/
theorem measureReal_abs_gt_laplaceMeasure_le {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) :
    (TauCeti.Probability.laplaceMeasure 0 b).real {x : ℝ | t < |x|} ≤ Real.exp (-t / b) := by
  let ν := TauCeti.Probability.laplaceMeasure 0 b
  have _ : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb 0
  have hsub : {x : ℝ | t < |x|} ⊆ Set.Iic (-t) ∪ Set.Ioi t := by
    intro x hx
    rw [Set.mem_ofPred_eq, lt_abs] at hx
    rcases hx with hpos | hneg
    · exact Or.inr hpos
    · exact Or.inl (Set.mem_Iic.mpr (by linarith))
  have hle₁ : ν.real {x : ℝ | t < |x|} ≤ ν.real (Set.Iic (-t)) + ν.real (Set.Ioi t) :=
    (measureReal_mono (μ := ν) hsub).trans
      (measureReal_union_le (μ := ν) (Set.Iic (-t)) (Set.Ioi t))
  rw [TauCeti.Probability.measureReal_Iic_laplaceMeasure_of_le hb (by linarith),
    TauCeti.Probability.measureReal_Ioi_laplaceMeasure hb ht] at hle₁
  have hEq : Real.exp ((-t - 0) / b) / 2 + Real.exp (-(t - 0) / b) / 2 = Real.exp (-t / b) := by
    rw [sub_zero, sub_zero]
    ring
  exact hle₁.trans_eq hEq

/-- Lower bound on the non-strict ball $\{x : \mathbb{R} \mid |x| \le t\}$ under a centered Laplace
law $\mathrm{Lap}(b)$ with $b > 0$ and $t \ge 0$:
$\mathbb{P}_{L \sim \mathrm{Lap}(b)}(|L| \le t) \ge 1 - e^{-t / b}$. -/
theorem one_sub_exp_le_measureReal_abs_le_laplaceMeasure {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) :
    1 - Real.exp (-t / b) ≤ (TauCeti.Probability.laplaceMeasure 0 b).real {x : ℝ | |x| ≤ t} := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 b) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb 0
  have hcompl : {x : ℝ | |x| ≤ t} = {x : ℝ | t < |x|}ᶜ := by
    ext x
    simp [not_lt]
  have hmeas : MeasurableSet {x : ℝ | t < |x|} :=
    measurableSet_lt measurable_const measurable_norm
  rw [hcompl, measureReal_compl hmeas, probReal_univ]
  linarith [measureReal_abs_gt_laplaceMeasure_le hb ht]

/-- Single-coordinate Laplace quantile inequality (Appendix A, lines 1096–1104): for
$L \sim \mathrm{Lap}(b)$ with $b > 0$ and $\eta \in (0, 1]$,
$|L| \le_\eta \log(1 / \eta) \cdot b$. -/
theorem probLe_abs_laplaceMeasure {b η : ℝ} (hb : 0 < b) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ProbLe (TauCeti.Probability.laplaceMeasure 0 b) η (fun x : ℝ ↦ |x|)
      (fun _ ↦ Real.log (1 / η) * b) := by
  rw [probLe_iff]
  have hlog : 0 ≤ Real.log (1 / η) := Real.log_nonneg (one_le_one_div hη0 hη1)
  have ht : 0 ≤ Real.log (1 / η) * b := mul_nonneg hlog hb.le
  have hle := measureReal_abs_gt_laplaceMeasure_le hb ht
  have hexp : Real.exp (-(Real.log (1 / η) * b) / b) = η := by
    have hdiv : -(Real.log (1 / η) * b) / b = -Real.log (1 / η) := by field_simp [hb.ne']
    rw [hdiv, one_div, Real.log_inv, neg_neg, Real.exp_log hη0]
  exact hle.trans_eq hexp

private lemma inv_nat_mul_pos {n : ℕ} [NeZero n] {ε : ℝ} (hε : 0 < ε) :
    0 < 1 / ((n : ℝ) * ε) :=
  one_div_pos.mpr (mul_pos (Nat.cast_pos.mpr (NeZero.pos n)) hε)

private lemma isProbabilityMeasure_laplace_inv_nat_mul (n : ℕ) [NeZero n] {ε : ℝ} (hε : 0 < ε) :
    IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 (1 / ((n : ℝ) * ε))) :=
  TauCeti.Probability.isProbabilityMeasure_laplaceMeasure (inv_nat_mul_pos hε) 0

/-- **Two-parameter Laplace concentration bound** (Appendix A, lines 1096–1104, feeding into
Equation (7) `\label{eq:laplace_upper_bound}`, lines 1114–1115; see
`EmpiricalConcentration.probLe_sample_and_laplace_error_sum` for the full four-term bound with
empirical terms): under
$(L_0, L_1) \sim \mathrm{Lap}\bigl(\frac{1}{n_0 \varepsilon_2}\bigr) \otimes
\mathrm{Lap}\bigl(\frac{1}{n_1 \varepsilon_3}\bigr)$, for all $\eta_0, \eta_1 \in (0, 1]$,
with probability at least $(1 - \eta_0)(1 - \eta_1) \ge 1 - (\eta_0 + \eta_1)$ we have
$|L_0| + |L_1| \le \frac{\log(1 / \eta_0)}{n_0 \varepsilon_2} +
\frac{\log(1 / \eta_1)}{n_1 \varepsilon_3}$, i.e.,
$$|L_0| + |L_1| \le_{\eta_0 + \eta_1}
  \frac{\log(1 / \eta_0)}{n_0 \varepsilon_2} + \frac{\log(1 / \eta_1)}{n_1 \varepsilon_3}.$$ -/
theorem probLe_abs_add_abs_laplacePairMeasure {n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁]
    {ε₂ ε₃ η₀ η₁ : ℝ} (hε₂ : 0 < ε₂) (hε₃ : 0 < ε₃)
    (hη₀0 : 0 < η₀) (hη₀1 : η₀ ≤ 1) (hη₁0 : 0 < η₁) (hη₁1 : η₁ ≤ 1) :
    ProbLe (laplacePairMeasure n₀ n₁ ε₂ ε₃) (η₀ + η₁) (fun l : ℝ × ℝ ↦ |l.1| + |l.2|)
      (fun _ ↦ laplaceNoiseQuantile n₀ n₁ ε₂ ε₃ η₀ η₁) := by
  have _ : IsProbabilityMeasure (laplacePairMeasure n₀ n₁ ε₂ ε₃) :=
    isProbabilityMeasure_laplacePairMeasure hε₂ hε₃
  let b₀ := 1 / ((n₀ : ℝ) * ε₂)
  let b₁ := 1 / ((n₁ : ℝ) * ε₃)
  have hb₀ : 0 < b₀ := inv_nat_mul_pos hε₂
  have hb₁ : 0 < b₁ := inv_nat_mul_pos hε₃
  have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 (1 / ((n₀ : ℝ) * ε₂))) :=
    isProbabilityMeasure_laplace_inv_nat_mul n₀ hε₂
  have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 (1 / ((n₁ : ℝ) * ε₃))) :=
    isProbabilityMeasure_laplace_inv_nat_mul n₁ hε₃
  let r₀ := Real.log (1 / η₀)
  let r₁ := Real.log (1 / η₁)
  have hr₀ : 0 ≤ r₀ := Real.log_nonneg (one_le_one_div hη₀0 hη₀1)
  have hr₁ : 0 ≤ r₁ := Real.log_nonneg (one_le_one_div hη₁0 hη₁1)
  let t₀ := r₀ * b₀
  let t₁ := r₁ * b₁
  have ht₀ : 0 ≤ t₀ := mul_nonneg hr₀ hb₀.le
  have ht₁ : 0 ≤ t₁ := mul_nonneg hr₁ hb₁.le
  let A₀ : Set ℝ := {x : ℝ | |x| ≤ t₀}
  let A₁ : Set ℝ := {x : ℝ | |x| ≤ t₁}
  have hA₀_meas : MeasurableSet A₀ := measurableSet_le measurable_norm measurable_const
  have hA₁_meas : MeasurableSet A₁ := measurableSet_le measurable_norm measurable_const
  have hA₀_prob : 1 - η₀ ≤ (TauCeti.Probability.laplaceMeasure 0 b₀).real A₀ := by
    have h1 := one_sub_exp_le_measureReal_abs_le_laplaceMeasure hb₀ ht₀
    have hexp : Real.exp (-t₀ / b₀) = η₀ := by
      have hdiv : -t₀ / b₀ = -r₀ := by dsimp [t₀]; field_simp [hb₀.ne']
      rw [hdiv]; dsimp [r₀]; rw [one_div, Real.log_inv, neg_neg, Real.exp_log hη₀0]
    rwa [hexp] at h1
  have hA₁_prob : 1 - η₁ ≤ (TauCeti.Probability.laplaceMeasure 0 b₁).real A₁ := by
    have h1 := one_sub_exp_le_measureReal_abs_le_laplaceMeasure hb₁ ht₁
    have hexp : Real.exp (-t₁ / b₁) = η₁ := by
      have hdiv : -t₁ / b₁ = -r₁ := by dsimp [t₁]; field_simp [hb₁.ne']
      rw [hdiv]; dsimp [r₁]; rw [one_div, Real.log_inv, neg_neg, Real.exp_log hη₁0]
    rwa [hexp] at h1
  have hprod_prob :
      (1 - η₀) * (1 - η₁) ≤ (laplacePairMeasure n₀ n₁ ε₂ ε₃).real (A₀ ×ˢ A₁) := by
    have hprod_eq :
        (laplacePairMeasure n₀ n₁ ε₂ ε₃).real (A₀ ×ˢ A₁) =
          (TauCeti.Probability.laplaceMeasure 0 b₀).real A₀ *
            (TauCeti.Probability.laplaceMeasure 0 b₁).real A₁ := by
      rw [laplacePairMeasure_def, MeasureTheory.measureReal_def, Measure.prod_prod,
        ENNReal.toReal_mul, ← MeasureTheory.measureReal_def, ← MeasureTheory.measureReal_def]
    rw [hprod_eq]
    exact mul_le_mul hA₀_prob hA₁_prob (sub_nonneg.mpr hη₁1)
      ((sub_nonneg.mpr hη₀1).trans hA₀_prob)
  have hbernoulli : 1 - (η₀ + η₁) ≤ (1 - η₀) * (1 - η₁) := by nlinarith
  have hsub :
      {l : ℝ × ℝ | laplaceNoiseQuantile n₀ n₁ ε₂ ε₃ η₀ η₁ < |l.1| + |l.2|} ⊆ (A₀ ×ˢ A₁)ᶜ := by
    intro l hl
    rw [Set.mem_ofPred_eq] at hl
    rw [Set.mem_compl_iff, Set.mem_prod]
    rintro ⟨h0, h1⟩
    rw [Set.mem_ofPred_eq] at h0 h1
    have hsum : t₀ + t₁ = laplaceNoiseQuantile n₀ n₁ ε₂ ε₃ η₀ η₁ := by
      rw [laplaceNoiseQuantile_def]
      dsimp [t₀, t₁, r₀, r₁, b₀, b₁]
      ring
    linarith
  rw [probLe_iff]
  calc
    (laplacePairMeasure n₀ n₁ ε₂ ε₃).real
        {l : ℝ × ℝ | laplaceNoiseQuantile n₀ n₁ ε₂ ε₃ η₀ η₁ < |l.1| + |l.2|}
      ≤ (laplacePairMeasure n₀ n₁ ε₂ ε₃).real (A₀ ×ˢ A₁)ᶜ :=
        measureReal_mono (μ := laplacePairMeasure n₀ n₁ ε₂ ε₃) hsub
    _ = 1 - (laplacePairMeasure n₀ n₁ ε₂ ε₃).real (A₀ ×ˢ A₁) := by
      rw [measureReal_compl (hA₀_meas.prod hA₁_meas), probReal_univ]
    _ ≤ 1 - (1 - η₀) * (1 - η₁) := by linarith
    _ ≤ η₀ + η₁ := by linarith

/-- Exact first absolute moment of a centered Laplace variable $L \sim \mathrm{Lap}(b)$ with
$b > 0$: $\mathbb{E}[|L|] = b$ (Appendix A, line 1209). -/
theorem integral_abs_laplaceMeasure {b : ℝ} (hb : 0 < b) :
    ∫ x, |x| ∂(TauCeti.Probability.laplaceMeasure 0 b) = b := by
  have h := TauCeti.Probability.integral_pow_abs_sub_laplaceMeasure hb 0 1
  simpa using h

/-- Integrability of $x \mapsto |x|$ under a centered Laplace measure $\mathrm{Lap}(b)$. -/
theorem integrable_abs_laplaceMeasure (b : ℝ) :
    Integrable (fun x : ℝ ↦ |x|) (TauCeti.Probability.laplaceMeasure 0 b) := by
  have h := TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := b) 0 1
  simpa using h

/-- Integrability of $(l_0, l_1) \mapsto |l_0| + |l_1|$ under `laplacePairMeasure`. -/
theorem integrable_abs_add_abs_laplacePairMeasure {n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁]
    {ε₂ ε₃ : ℝ} (hε₂ : 0 < ε₂) (hε₃ : 0 < ε₃) :
    Integrable (fun l : ℝ × ℝ ↦ |l.1| + |l.2|) (laplacePairMeasure n₀ n₁ ε₂ ε₃) := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 (1 / ((n₀ : ℝ) * ε₂))) :=
    isProbabilityMeasure_laplace_inv_nat_mul n₀ hε₂
  have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 (1 / ((n₁ : ℝ) * ε₃))) :=
    isProbabilityMeasure_laplace_inv_nat_mul n₁ hε₃
  rw [laplacePairMeasure_def]
  exact ((integrable_abs_laplaceMeasure _).comp_fst
    (TauCeti.Probability.laplaceMeasure 0 (1 / ((n₁ : ℝ) * ε₃)))).add
    ((integrable_abs_laplaceMeasure _).comp_snd
      (TauCeti.Probability.laplaceMeasure 0 (1 / ((n₀ : ℝ) * ε₂))))

/-- Exact expectation of $|L_0| + |L_1|$ under `laplacePairMeasure n₀ n₁ ε₂ ε₃` (Appendix A,
proof of Proposition 4, Equation (10) `\label{eq: Expected Laplace}`, lines 1209–1212):
$$\mathbb{E}_{(L_0, L_1)}[|L_0| + |L_1|] =
  \frac{1}{n_0 \varepsilon_2} + \frac{1}{n_1 \varepsilon_3}.$$ -/
theorem integral_abs_add_abs_laplacePairMeasure {n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁]
    {ε₂ ε₃ : ℝ} (hε₂ : 0 < ε₂) (hε₃ : 0 < ε₃) :
    ∫ l, (|l.1| + |l.2|) ∂(laplacePairMeasure n₀ n₁ ε₂ ε₃) =
      laplaceNoiseMean n₀ n₁ ε₂ ε₃ := by
  have hb₀ : 0 < 1 / ((n₀ : ℝ) * ε₂) := inv_nat_mul_pos hε₂
  have hb₁ : 0 < 1 / ((n₁ : ℝ) * ε₃) := inv_nat_mul_pos hε₃
  have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 (1 / ((n₀ : ℝ) * ε₂))) :=
    isProbabilityMeasure_laplace_inv_nat_mul n₀ hε₂
  have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 (1 / ((n₁ : ℝ) * ε₃))) :=
    isProbabilityMeasure_laplace_inv_nat_mul n₁ hε₃
  let μ₀L := TauCeti.Probability.laplaceMeasure 0 (1 / ((n₀ : ℝ) * ε₂))
  let μ₁L := TauCeti.Probability.laplaceMeasure 0 (1 / ((n₁ : ℝ) * ε₃))
  have hint₀ : Integrable (fun l : ℝ × ℝ ↦ |l.1|) (μ₀L.prod μ₁L) :=
    (integrable_abs_laplaceMeasure _).comp_fst μ₁L
  have hint₁ : Integrable (fun l : ℝ × ℝ ↦ |l.2|) (μ₀L.prod μ₁L) :=
    (integrable_abs_laplaceMeasure _).comp_snd μ₀L
  rw [laplacePairMeasure_def]
  change ∫ l, (|l.1| + |l.2|) ∂(μ₀L.prod μ₁L) = laplaceNoiseMean n₀ n₁ ε₂ ε₃
  rw [integral_add hint₀ hint₁]
  have h0 : ∫ l : ℝ × ℝ, |l.1| ∂(μ₀L.prod μ₁L) = 1 / ((n₀ : ℝ) * ε₂) := by
    have hmap :=
      (integral_map measurable_fst.aemeasurable (f := fun x : ℝ ↦ |x|)
        (continuous_abs.measurable.aestronglyMeasurable) (μ := μ₀L.prod μ₁L)).symm
    rw [hmap]
    change ∫ x, |x| ∂(μ₀L.prod μ₁L).fst = 1 / ((n₀ : ℝ) * ε₂)
    rw [Measure.fst_prod, integral_abs_laplaceMeasure hb₀]
  have h1 : ∫ l : ℝ × ℝ, |l.2| ∂(μ₀L.prod μ₁L) = 1 / ((n₁ : ℝ) * ε₃) := by
    have hmap :=
      (integral_map measurable_snd.aemeasurable (f := fun x : ℝ ↦ |x|)
        (continuous_abs.measurable.aestronglyMeasurable) (μ := μ₀L.prod μ₁L)).symm
    rw [hmap]
    change ∫ x, |x| ∂(μ₀L.prod μ₁L).snd = 1 / ((n₁ : ℝ) * ε₃)
    rw [Measure.snd_prod, integral_abs_laplaceMeasure hb₁]
  rw [h0, h1, laplaceNoiseMean_def]

end LaplaceBounds

section ProductLifting

/-- Fiberwise lifting of `ProbLe` from the second factor `P₂` to a product probability measure
`P₁.prod P₂`. -/
theorem probLe_prod_of_forall {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P₁ : Measure α) [IsProbabilityMeasure P₁]
    (P₂ : Measure β) [IsProbabilityMeasure P₂]
    {η : ℝ} {f g : α × β → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (h : ∀ x : α, ProbLe P₂ η (fun y ↦ f (x, y)) (fun y ↦ g (x, y))) :
    ProbLe (P₁.prod P₂) η f g := by
  have hne : Nonempty α := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h1 : P₁ Set.univ = 1 := measure_univ
    rw [Set.univ_eq_empty_iff.mpr hne, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨x₀⟩ := hne
  have hη : 0 ≤ η := by
    have h0 := h x₀
    rw [probLe_iff] at h0
    exact measureReal_nonneg.trans h0
  have hS : MeasurableSet {p : α × β | g p < f p} := measurableSet_lt hg hf
  rw [probLe_iff, MeasureTheory.measureReal_def, Measure.prod_apply hS]
  have hle_enn : ∫⁻ x, P₂ (Prod.mk x ⁻¹' {p : α × β | g p < f p}) ∂P₁ ≤ ENNReal.ofReal η := by
    calc
      ∫⁻ x, P₂ (Prod.mk x ⁻¹' {p : α × β | g p < f p}) ∂P₁
        ≤ ∫⁻ _ : α, ENNReal.ofReal η ∂P₁ := by
          refine lintegral_mono fun x ↦ ?_
          have hx := h x
          rw [probLe_iff] at hx
          have hof := ENNReal.ofReal_le_ofReal hx
          rwa [ofReal_measureReal] at hof
      _ = ENNReal.ofReal η := by rw [lintegral_const, measure_univ, mul_one]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans_eq (ENNReal.toReal_ofReal hη)

/-- Fiberwise lifting of expectation inequalities from `P₂` to a product probability measure
`P₁.prod P₂` via Fubini's theorem (`MeasureTheory.integral_prod`). -/
theorem integral_prod_le_of_forall {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P₁ : Measure α) [IsProbabilityMeasure P₁]
    (P₂ : Measure β) [IsProbabilityMeasure P₂]
    {f g : α × β → ℝ}
    (hf : Integrable f (P₁.prod P₂)) (hg : Integrable g (P₁.prod P₂))
    (h : ∀ x : α, ∫ y, f (x, y) ∂P₂ ≤ ∫ y, g (x, y) ∂P₂) :
    ∫ p, f p ∂(P₁.prod P₂) ≤ ∫ p, g p ∂(P₁.prod P₂) := by
  rw [MeasureTheory.integral_prod f hf, MeasureTheory.integral_prod g hg]
  exact integral_mono hf.integral_prod_left hg.integral_prod_left h

end ProductLifting

end Papers.arxiv_2402_15603
