module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Hsueh Fang, Chia-Yen Lee,
   "Predictability Analysis of Regression Problems via Conditional Entropy Estimations",
   arXiv:2406.03824 (v1), https://arxiv.org/abs/2406.03824v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03824.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# Information-Theoretic Bounds and LMC Conditional Entropy Gap Theorems

Formalizes the information-theoretic identities and inequalities in Section 2.2 and the
conditional entropy lower-bound theory in Section 3 (including Theorems 1 and 2) of Fang and Lee
(2024) on top of `InformationTheory.densityDiffEntropy` and `InformationTheory.densityRelEntropy`
(`PaperLib.InformationTheory.JaynesEntropy.Basic`), under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2406_03824.densityMutualInfo`: mutual information $I(X; Y)$ of continuous
  densities with respect to a product reference measure $\mu \otimes \nu$ (`CondEntropy.tex:153`).

## Main results

- `Papers.arxiv_2406_03824.knifeMarginalPDF_pos`,
  `Papers.arxiv_2406_03824.integral_knifeMarginalPDF_eq_one`,
  `Papers.arxiv_2406_03824.knifeConditionalPDF_pos`,
  `Papers.arxiv_2406_03824.integral_knifeConditionalPDF_eq_one`: positivity and unit-integral
  normalization of KNIFE Gaussian mixture density estimators (`CondEntropy.tex:197, 202`).
- `Papers.arxiv_2406_03824.densityMutualInfo_eq_sub_condEntropy`: chain rule
  $I(X; Y) = H(Y) - H(Y|X)$ (`CondEntropy.tex:162`).
- `Papers.arxiv_2406_03824.densityCrossEntropy_eq_entropy_add_kl`,
  `Papers.arxiv_2406_03824.densityEntropy_le_crossEntropy`,
  `Papers.arxiv_2406_03824.densityEntropy_eq_crossEntropy_iff`,
  `Papers.arxiv_2406_03824.discrete_entropy_le_crossEntropy`,
  `Papers.arxiv_2406_03824.densityEntropy_le_knifeCrossEntropy`: Gibbs' cross-entropy
  inequalities and KNIFE upper bound (`CondEntropy.tex:184-186`).
- `Papers.arxiv_2406_03824.sub_clubMutualInfo_eq`,
  `Papers.arxiv_2406_03824.condEntropy_ge_sub_clubMutualInfo`: CLUB conditional entropy lower
  bound (`CondEntropy.tex:224-226`).
- `Papers.arxiv_2406_03824.lmjCondEntropy_eq_lmcCondEntropy`: equivalence of LMJ and LMC
  functionals when $q_\theta(x, y) = p(x)\,q_\theta(y|x)$ (`CondEntropy.tex:259`).
- `Papers.arxiv_2406_03824.lmcGap_eq_kl_sub`: three-KL decomposition of the general gap
  $\Delta_{\mathrm{LMC}}$ (`CondEntropy.tex:268-272`).
- `Papers.arxiv_2406_03824.theorem_generalGap`,
  `Papers.arxiv_2406_03824.theorem_generalGap_le`: Theorem 1 establishing
  $H_{\mathrm{LMC}}(Y|X;\theta) < H(Y|X)$ (`CondEntropy.tex:278-281`).
- `Papers.arxiv_2406_03824.theorem_optGap`,
  `Papers.arxiv_2406_03824.optLmcGap_nonneg`,
  `Papers.arxiv_2406_03824.theorem_optGap_le`,
  `Papers.arxiv_2406_03824.theorem_optGap_eq_iff`: Theorem 2 showing
  $\Delta^*_{\mathrm{LMC}} = \mathrm{KL}(p(x)p(y) \parallel p(x,y)) \ge 0$ with equality if and
  only if $X$ and $Y$ are independent (`CondEntropy.tex:303-308`).

## Source correspondence

- `CondEntropy.tex:153, 162` (Section 2.2): `densityMutualInfo`,
  `densityMutualInfo_eq_sub_condEntropy`.
- `CondEntropy.tex:184-186` (Section 2.2): `densityCrossEntropy_eq_entropy_add_kl`,
  `densityEntropy_le_crossEntropy`, `densityEntropy_eq_crossEntropy_iff`,
  `discrete_entropy_le_crossEntropy`, `densityEntropy_le_knifeCrossEntropy`.
- `CondEntropy.tex:197, 202` (Section 2.2): `knifeMarginalPDF_pos`,
  `integral_knifeMarginalPDF_eq_one`, `knifeConditionalPDF_pos`,
  `integral_knifeConditionalPDF_eq_one`.
- `CondEntropy.tex:224-226` (Section 3): `sub_clubMutualInfo_eq`,
  `condEntropy_ge_sub_clubMutualInfo`.
- `CondEntropy.tex:259` (Section 3.1): `lmjCondEntropy_eq_lmcCondEntropy`.
- `CondEntropy.tex:268-272` (Section 3.2): `lmcGap_eq_kl_sub`.
- `CondEntropy.tex:278-281` (Section 3.2, Theorem 1): `theorem_generalGap`,
  `theorem_generalGap_le`.
- `CondEntropy.tex:303-308` (Section 3.2, Theorem 2): `theorem_optGap`, `optLmcGap_nonneg`,
  `theorem_optGap_le`, `theorem_optGap_eq_iff`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace Papers.arxiv_2406_03824

/-! ### Section 2.2: KNIFE Gaussian Mixture Validity -/

/-- The marginal KNIFE Gaussian mixture density is strictly positive everywhere when the
component count $K$, mixture weights $w_k$, and variances $v_k = \sigma_k^2$ are positive
(`CondEntropy.tex:197`). -/
theorem knifeMarginalPDF_pos {K : ℕ} {w : Fin K → ℝ} {μ : Fin K → ℝ} {v : Fin K → ℝ≥0}
    (hK : 0 < K) (hw : ∀ k, 0 < w k) (hv : ∀ k, v k ≠ 0) (y : ℝ) :
    0 < knifeMarginalPDF w μ v y := by
  rw [knifeMarginalPDF_def]
  obtain ⟨k₀⟩ := Fin.pos_iff_nonempty.mp hK
  exact Finset.sum_pos
    (fun k _ ↦ mul_pos (hw k) (gaussianPDFReal_pos (μ k) (v k) y (hv k)))
    ⟨k₀, Finset.mem_univ k₀⟩

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  suffices h : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ from h.2
  induction s using Finset.cons_induction_on with
  | empty => exact ⟨integrable_zero _ _ _, by simp⟩
  | cons a s ha ih =>
    obtain ⟨hint_s, heq_s⟩ := ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have hint_a : Integrable (f a) μ := hf a (Finset.mem_cons_self a s)
    refine ⟨?_, ?_⟩
    · simp_rw [Finset.sum_cons]
      exact hint_a.add hint_s
    · simp only [Finset.sum_cons]
      rw [integral_add hint_a hint_s, heq_s]

/-- The marginal KNIFE Gaussian mixture density integrates to $1$ over $\mathbb{R}$ whenever the
mixture weights sum to $1$ and all component variances are nonzero (`CondEntropy.tex:197`). -/
theorem integral_knifeMarginalPDF_eq_one {K : ℕ} {w : Fin K → ℝ} {μ : Fin K → ℝ}
    {v : Fin K → ℝ≥0} (hw : ∑ k, w k = 1) (hv : ∀ k, v k ≠ 0) :
    ∫ y, knifeMarginalPDF w μ v y = 1 := by
  simp_rw [knifeMarginalPDF_def]
  rw [integral_finset_sum_real _ fun k _ ↦ (integrable_gaussianPDFReal (μ k) (v k)).const_mul (w k)]
  simp_rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ (hv _), mul_one]
  exact hw

/-- For each conditioning point $x$, the conditional KNIFE Gaussian mixture density is strictly
positive everywhere when $K > 0$, $w_k(x) > 0$, and $v_k(x) \neq 0$ (`CondEntropy.tex:202`). -/
theorem knifeConditionalPDF_pos {α : Type*} {K : ℕ} {w : α → Fin K → ℝ}
    {μ : α → Fin K → ℝ} {v : α → Fin K → ℝ≥0} (hK : 0 < K)
    (hw : ∀ x k, 0 < w x k) (hv : ∀ x k, v x k ≠ 0) (x : α) (y : ℝ) :
    0 < knifeConditionalPDF w μ v x y := by
  rw [knifeConditionalPDF_def]
  obtain ⟨k₀⟩ := Fin.pos_iff_nonempty.mp hK
  exact Finset.sum_pos
    (fun k _ ↦ mul_pos (hw x k) (gaussianPDFReal_pos (μ x k) (v x k) y (hv x k)))
    ⟨k₀, Finset.mem_univ k₀⟩

/-- For each conditioning point $x$, the conditional KNIFE Gaussian mixture density integrates
to $1$ over $\mathbb{R}$ when $\sum_k w_k(x) = 1$ and $v_k(x) \neq 0$ (`CondEntropy.tex:202`). -/
theorem integral_knifeConditionalPDF_eq_one {α : Type*} {K : ℕ} {w : α → Fin K → ℝ}
    {μ : α → Fin K → ℝ} {v : α → Fin K → ℝ≥0}
    (hw : ∀ x, ∑ k, w x k = 1) (hv : ∀ x k, v x k ≠ 0) (x : α) :
    ∫ y, knifeConditionalPDF w μ v x y = 1 := by
  simp_rw [knifeConditionalPDF_def]
  rw [integral_finset_sum_real _ fun k _ ↦
      (integrable_gaussianPDFReal (μ x k) (v x k)).const_mul (w x k)]
  simp_rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ (hv x _), mul_one]
  exact hw x

/-! ### Section 2.2: Mutual Information Chain Rule -/

/-- Mutual information $I(X; Y) = \mathbb{E}_{p(x,y)}[\log(p(x,y)/(p(x)p(y)))]$ of densities
with respect to $\mu \otimes \nu$ (`CondEntropy.tex:153`). -/
@[expose] noncomputable def densityMutualInfo {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (pXY : α × β → ℝ) (pX : α → ℝ) (pY : β → ℝ) : ℝ :=
  ∫ z, pXY z * Real.log (pXY z / (pX z.1 * pY z.2)) ∂(μ.prod ν)

/-- Definitional unfolding of `densityMutualInfo`. -/
@[simp] theorem densityMutualInfo_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (pXY : α × β → ℝ) (pX : α → ℝ) (pY : β → ℝ) :
    densityMutualInfo μ ν pXY pX pY =
      ∫ z, pXY z * Real.log (pXY z / (pX z.1 * pY z.2)) ∂(μ.prod ν) := rfl

/-- Chain rule $I(X; Y) = H(Y) - H(Y|X)$ relating density mutual information, marginal entropy,
and conditional entropy (`CondEntropy.tex:162`). -/
theorem densityMutualInfo_eq_sub_condEntropy {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {pXY : α × β → ℝ} {pX : α → ℝ} {pY : β → ℝ}
    {pYGivenX : α → β → ℝ}
    (hpXY0 : ∀ z, 0 ≤ pXY z) (hpXpos : ∀ x, 0 < pX x) (hpYpos : ∀ y, 0 < pY y)
    (hpYGivenXpos : ∀ x y, 0 < pYGivenX x y)
    (hchain : ∀ z, 0 < pXY z → pXY z = pX z.1 * pYGivenX z.1 z.2)
    (hmargY : ∫ z, pXY z * Real.log (pY z.2) ∂(μ.prod ν) = ∫ y, pY y * Real.log (pY y) ∂ν)
    (hintCond : Integrable (fun z ↦ pXY z * Real.log (pYGivenX z.1 z.2)) (μ.prod ν))
    (hintMarg : Integrable (fun z ↦ pXY z * Real.log (pY z.2)) (μ.prod ν)) :
    densityMutualInfo μ ν pXY pX pY =
      InformationTheory.densityDiffEntropy ν pY - densityCondEntropy μ ν pXY pYGivenX := by
  have hpt : ∀ z, pXY z * Real.log (pXY z / (pX z.1 * pY z.2)) =
      pXY z * Real.log (pYGivenX z.1 z.2) - pXY z * Real.log (pY z.2) := by
    intro z
    rcases (hpXY0 z).eq_or_lt with hz0 | hzpos
    · simp [← hz0]
    · rw [hchain z hzpos, mul_div_mul_left _ _ (hpXpos z.1).ne',
        Real.log_div (hpYGivenXpos z.1 z.2).ne' (hpYpos z.2).ne', mul_sub]
  simp_rw [densityMutualInfo_def, hpt]
  rw [integral_sub hintCond hintMarg, hmargY, InformationTheory.densityDiffEntropy_def,
    densityCondEntropy_def]
  ring

/-! ### Section 2.2: Gibbs' Cross-Entropy Inequalities and KNIFE Upper Bound -/

/-- Decomposition of cross-entropy into differential entropy plus KL divergence:
$H(p, q) = H(p) + \mathrm{KL}(p \parallel q)$ (`CondEntropy.tex:184`). -/
theorem densityCrossEntropy_eq_entropy_add_kl {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p q : α → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hqpos : ∀ x, 0 < q x)
    (hint_p : Integrable (fun x ↦ p x * Real.log (p x)) μ)
    (hint_q : Integrable (fun x ↦ p x * Real.log (q x)) μ) :
    densityCrossEntropy μ p q =
      InformationTheory.densityDiffEntropy μ p + InformationTheory.densityRelEntropy μ p q := by
  have hpt : ∀ x, p x * Real.log (p x / q x) = p x * Real.log (p x) - p x * Real.log (q x) := by
    intro x
    rcases (hp0 x).eq_or_lt with hx0 | hxpos
    · simp [← hx0]
    · rw [Real.log_div hxpos.ne' (hqpos x).ne', mul_sub]
  simp_rw [densityCrossEntropy_def, InformationTheory.densityDiffEntropy_def,
    InformationTheory.densityRelEntropy_def, hpt]
  rw [integral_sub hint_p hint_q]
  ring

private lemma integrable_densityRelEntropy_of_logs {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p q : α → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hqpos : ∀ x, 0 < q x)
    (hint_p : Integrable (fun x ↦ p x * Real.log (p x)) μ)
    (hint_q : Integrable (fun x ↦ p x * Real.log (q x)) μ) :
    Integrable (fun x ↦ p x * Real.log (p x / q x)) μ := by
  refine (hint_p.sub hint_q).congr (ae_of_all μ fun x ↦ ?_)
  dsimp only [Pi.sub_apply]
  rcases (hp0 x).eq_or_lt with hx0 | hxpos
  · simp [← hx0]
  · rw [Real.log_div hxpos.ne' (hqpos x).ne', mul_sub]

private lemma integrable_of_integral_eq_one {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : α → ℝ} (hp1 : ∫ x, p x ∂μ = 1) :
    Integrable p μ := by
  by_contra hni
  rw [integral_undef hni] at hp1
  norm_num at hp1

/-- Gibbs' inequality for continuous densities via `InformationTheory.densityRelEntropy_nonneg`:
differential entropy is bounded above by cross-entropy, $H(p) \le H(p, q)$
(`CondEntropy.tex:184`). -/
theorem densityEntropy_le_crossEntropy {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p q : α → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hqpos : ∀ x, 0 < q x)
    (hp1 : ∫ x, p x ∂μ = 1) (hq1 : ∫ x, q x ∂μ = 1)
    (hint_p : Integrable (fun x ↦ p x * Real.log (p x)) μ)
    (hint_q : Integrable (fun x ↦ p x * Real.log (q x)) μ) :
    InformationTheory.densityDiffEntropy μ p ≤ densityCrossEntropy μ p q := by
  rw [densityCrossEntropy_eq_entropy_add_kl hp0 hqpos hint_p hint_q]
  have hnonneg := InformationTheory.densityRelEntropy_nonneg
    (ae_of_all μ hp0) (ae_of_all μ fun x ↦ (hqpos x).le)
    (ae_of_all μ fun x hqx0 ↦ absurd hqx0 (hqpos x).ne')
    (integrable_of_integral_eq_one hp1) (integrable_of_integral_eq_one hq1)
    (hp1.trans hq1.symm)
    (integrable_densityRelEntropy_of_logs hp0 hqpos hint_p hint_q)
  linarith

/-- Equality holds in Gibbs' cross-entropy inequality $H(p) = H(p, q)$ if and only if
$p = q$ almost everywhere with respect to $\mu$, via
`InformationTheory.densityRelEntropy_eq_zero_iff` (`CondEntropy.tex:186`). -/
theorem densityEntropy_eq_crossEntropy_iff {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p q : α → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hqpos : ∀ x, 0 < q x)
    (hp1 : ∫ x, p x ∂μ = 1) (hq1 : ∫ x, q x ∂μ = 1)
    (hint_p : Integrable (fun x ↦ p x * Real.log (p x)) μ)
    (hint_q : Integrable (fun x ↦ p x * Real.log (q x)) μ) :
    InformationTheory.densityDiffEntropy μ p = densityCrossEntropy μ p q ↔ p =ᵐ[μ] q := by
  rw [densityCrossEntropy_eq_entropy_add_kl hp0 hqpos hint_p hint_q, left_eq_add]
  exact InformationTheory.densityRelEntropy_eq_zero_iff
    (ae_of_all μ hp0) (ae_of_all μ fun x ↦ (hqpos x).le)
    (ae_of_all μ fun x hqx0 ↦ absurd hqx0 (hqpos x).ne')
    (integrable_of_integral_eq_one hp1) (integrable_of_integral_eq_one hq1)
    (hp1.trans hq1.symm)
    (integrable_densityRelEntropy_of_logs hp0 hqpos hint_p hint_q)

/-- Finite-sum Gibbs cross-entropy inequality:
$-\sum_{x \in \iota} p(x)\log p(x) \le -\sum_{x \in \iota} p(x)\log q(x)$ (`CondEntropy.tex:184`,
Equation 7). -/
theorem discrete_entropy_le_crossEntropy {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x)
    (hp1 : ∑ x, p x = 1) (hq1 : ∑ x, q x = 1) :
    -∑ x, p x * Real.log (p x) ≤ -∑ x, p x * Real.log (q x) := by
  have hterm : ∀ x ∈ (Finset.univ : Finset ι),
      p x * Real.log (q x) - p x * Real.log (p x) ≤ q x - p x := by
    intro x _
    have hlog := Real.log_le_sub_one_of_pos (div_pos (hq x) (hp x))
    rw [Real.log_div (hq x).ne' (hp x).ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (hp x).le
    have hsimp : p x * (q x / p x - 1) = q x - p x := by
      rw [mul_sub, mul_one, mul_div_cancel₀ _ (hp x).ne']
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hp1, hq1, sub_self] at hsum
  linarith

/-- KNIFE cross-entropy upper bound: the differential entropy $H(p)$ is bounded above by the
cross-entropy against any valid KNIFE Gaussian mixture density (`CondEntropy.tex:184, 197`). -/
theorem densityEntropy_le_knifeCrossEntropy {K : ℕ} {p : ℝ → ℝ}
    {w : Fin K → ℝ} {μ : Fin K → ℝ} {v : Fin K → ℝ≥0}
    (hK : 0 < K) (hw_pos : ∀ k, 0 < w k) (hw_sum : ∑ k, w k = 1) (hv : ∀ k, v k ≠ 0)
    (hp0 : ∀ y, 0 ≤ p y) (hp1 : ∫ y, p y = 1)
    (hint_p : Integrable (fun y ↦ p y * Real.log (p y)))
    (hint_q : Integrable (fun y ↦ p y * Real.log (knifeMarginalPDF w μ v y))) :
    InformationTheory.densityDiffEntropy volume p ≤
      densityCrossEntropy volume p (knifeMarginalPDF w μ v) :=
  densityEntropy_le_crossEntropy hp0 (knifeMarginalPDF_pos hK hw_pos hv)
    hp1 (integral_knifeMarginalPDF_eq_one hw_sum hv) hint_p hint_q

/-! ### Section 3: CLUB Conditional Entropy Lower Bound -/

/-- Expansion of $H(Y) - I_{\mathrm{CLUB}}(X; Y)$ in terms of marginal and conditional log-density
expectations (`CondEntropy.tex:224`). -/
theorem sub_clubMutualInfo_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (pXY : α × β → ℝ) (pX : α → ℝ) (pY : β → ℝ)
    (qYGivenX : α → β → ℝ) :
    InformationTheory.densityDiffEntropy ν pY - clubMutualInfo μ ν pXY pX pY qYGivenX =
      (-∫ y, pY y * Real.log (pY y) ∂ν) -
        (∫ z, pXY z * Real.log (qYGivenX z.1 z.2) ∂(μ.prod ν)) +
        (∫ z, (pX z.1 * pY z.2) * Real.log (qYGivenX z.1 z.2) ∂(μ.prod ν)) := by
  rw [InformationTheory.densityDiffEntropy_def, clubMutualInfo_def]
  ring

/-- Whenever $I_{\mathrm{CLUB}}(X; Y) \ge I(X; Y)$, the difference $H(Y) - I_{\mathrm{CLUB}}(X; Y)$
is a lower bound on the true conditional entropy $H(Y|X)$ (`CondEntropy.tex:226`). -/
theorem condEntropy_ge_sub_clubMutualInfo {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {pXY : α × β → ℝ} {pX : α → ℝ} {pY : β → ℝ}
    {pYGivenX qYGivenX : α → β → ℝ}
    (hpXY0 : ∀ z, 0 ≤ pXY z) (hpXpos : ∀ x, 0 < pX x) (hpYpos : ∀ y, 0 < pY y)
    (hpYGivenXpos : ∀ x y, 0 < pYGivenX x y)
    (hchain : ∀ z, 0 < pXY z → pXY z = pX z.1 * pYGivenX z.1 z.2)
    (hmargY : ∫ z, pXY z * Real.log (pY z.2) ∂(μ.prod ν) = ∫ y, pY y * Real.log (pY y) ∂ν)
    (hintCond : Integrable (fun z ↦ pXY z * Real.log (pYGivenX z.1 z.2)) (μ.prod ν))
    (hintMarg : Integrable (fun z ↦ pXY z * Real.log (pY z.2)) (μ.prod ν))
    (hclub : densityMutualInfo μ ν pXY pX pY ≤ clubMutualInfo μ ν pXY pX pY qYGivenX) :
    InformationTheory.densityDiffEntropy ν pY - clubMutualInfo μ ν pXY pX pY qYGivenX ≤
      densityCondEntropy μ ν pXY pYGivenX := by
  have hmi := densityMutualInfo_eq_sub_condEntropy hpXY0 hpXpos hpYpos hpYGivenXpos
    hchain hmargY hintCond hintMarg
  linarith

/-! ### Section 3.1: Equivalence of LMJ and LMC Functionals -/

/-- When $q_\theta(x, y) = p(x)\,q_\theta(y|x)$ with positive densities and matching $X$-marginals,
$H_{\mathrm{LMJ}}(Y|X;\theta) = H_{\mathrm{LMC}}(Y|X;\theta)$ (`CondEntropy.tex:259`). -/
theorem lmjCondEntropy_eq_lmcCondEntropy {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {pXY : α × β → ℝ} {pX : α → ℝ} {pY : β → ℝ}
    {qY : β → ℝ} {qYGivenX : α → β → ℝ} {qXY : α × β → ℝ}
    (hpXpos : ∀ x, 0 < pX x) (hqpos : ∀ x y, 0 < qYGivenX x y)
    (hqXY : ∀ z, qXY z = pX z.1 * qYGivenX z.1 z.2)
    (hmargX : ∫ z, pXY z * Real.log (pX z.1) ∂(μ.prod ν) =
      ∫ z, (pX z.1 * pY z.2) * Real.log (pX z.1) ∂(μ.prod ν))
    (hint1 : Integrable (fun z ↦ pXY z * Real.log (pX z.1)) (μ.prod ν))
    (hint2 : Integrable (fun z ↦ pXY z * Real.log (qYGivenX z.1 z.2)) (μ.prod ν))
    (hint3 : Integrable (fun z ↦ (pX z.1 * pY z.2) * Real.log (pX z.1)) (μ.prod ν))
    (hint4 : Integrable (fun z ↦ (pX z.1 * pY z.2) * Real.log (qYGivenX z.1 z.2)) (μ.prod ν)) :
    lmjCondEntropy μ ν pXY pX pY qY qXY = lmcCondEntropy μ ν pXY pX pY qY qYGivenX := by
  have hlog : ∀ z : α × β, Real.log (qXY z) = Real.log (pX z.1) + Real.log (qYGivenX z.1 z.2) :=
    fun z ↦ by rw [hqXY z, Real.log_mul (hpXpos z.1).ne' (hqpos z.1 z.2).ne']
  have hpt1 : ∀ z, pXY z * Real.log (qXY z) =
      pXY z * Real.log (pX z.1) + pXY z * Real.log (qYGivenX z.1 z.2) :=
    fun z ↦ by rw [hlog z, mul_add]
  have hpt2 : ∀ z, (pX z.1 * pY z.2) * Real.log (qXY z) =
      (pX z.1 * pY z.2) * Real.log (pX z.1) + (pX z.1 * pY z.2) * Real.log (qYGivenX z.1 z.2) :=
    fun z ↦ by rw [hlog z, mul_add]
  simp_rw [lmjCondEntropy_def, lmcCondEntropy_def, hpt1, hpt2]
  rw [integral_add hint1 hint2, integral_add hint3 hint4, hmargX]
  ring

/-! ### Section 3.2: Gap Decomposition and Theorems 1 and 2 -/

/-- Exact decomposition of the general LMC gap $\Delta_{\mathrm{LMC}} = H(Y|X) -
H_{\mathrm{LMC}}(Y|X;\theta)$ into three Kullback-Leibler divergences (`CondEntropy.tex:268-272`).
-/
theorem lmcGap_eq_kl_sub {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {pXY : α × β → ℝ} {pX : α → ℝ} {pY : β → ℝ}
    {pYGivenX : α → β → ℝ} {qY : β → ℝ} {qYGivenX : α → β → ℝ}
    (hpXpos : ∀ x, 0 < pX x) (hpYpos : ∀ y, 0 < pY y)
    (hpYGivenXpos : ∀ x y, 0 < pYGivenX x y)
    (hqYpos : ∀ y, 0 < qY y) (hqYGivenXpos : ∀ x y, 0 < qYGivenX x y)
    (hmargProd : ∫ z, (pX z.1 * pY z.2) * Real.log (pY z.2) ∂(μ.prod ν) =
      ∫ y, pY y * Real.log (pY y) ∂ν)
    (hint_prod_pY : Integrable (fun z ↦ (pX z.1 * pY z.2) * Real.log (pY z.2)) (μ.prod ν))
    (hint_prod_qC : Integrable (fun z ↦ (pX z.1 * pY z.2) * Real.log (qYGivenX z.1 z.2))
      (μ.prod ν))
    (hint_joint_pC : Integrable (fun z ↦ pXY z * Real.log (pYGivenX z.1 z.2)) (μ.prod ν))
    (hint_joint_qC : Integrable (fun z ↦ pXY z * Real.log (qYGivenX z.1 z.2)) (μ.prod ν))
    (hint_marg_pY : Integrable (fun y ↦ pY y * Real.log (pY y)) ν)
    (hint_marg_qY : Integrable (fun y ↦ pY y * Real.log (qY y)) ν) :
    lmcGap μ ν pXY pX pY pYGivenX qY qYGivenX =
      InformationTheory.densityRelEntropy (μ.prod ν)
          (fun z ↦ pX z.1 * pY z.2) (fun z ↦ pX z.1 * qYGivenX z.1 z.2) -
        (condDensityKL μ ν pXY pYGivenX qYGivenX +
          InformationTheory.densityRelEntropy ν pY qY) := by
  have h1 : ∀ z : α × β,
      (pX z.1 * pY z.2) * Real.log ((pX z.1 * pY z.2) / (pX z.1 * qYGivenX z.1 z.2)) =
        (pX z.1 * pY z.2) * Real.log (pY z.2) -
          (pX z.1 * pY z.2) * Real.log (qYGivenX z.1 z.2) := fun z ↦ by
    rw [mul_div_mul_left _ _ (hpXpos z.1).ne',
      Real.log_div (hpYpos z.2).ne' (hqYGivenXpos z.1 z.2).ne', mul_sub]
  have h2 : ∀ z : α × β,
      pXY z * Real.log (pYGivenX z.1 z.2 / qYGivenX z.1 z.2) =
        pXY z * Real.log (pYGivenX z.1 z.2) - pXY z * Real.log (qYGivenX z.1 z.2) := fun z ↦ by
    rw [Real.log_div (hpYGivenXpos z.1 z.2).ne' (hqYGivenXpos z.1 z.2).ne', mul_sub]
  have h3 : ∀ y : β,
      pY y * Real.log (pY y / qY y) = pY y * Real.log (pY y) - pY y * Real.log (qY y) := fun y ↦ by
    rw [Real.log_div (hpYpos y).ne' (hqYpos y).ne', mul_sub]
  simp_rw [lmcGap_def, densityCondEntropy_def, lmcCondEntropy_def,
    InformationTheory.densityRelEntropy_def, condDensityKL_def, h1, h2, h3]
  rw [integral_sub hint_prod_pY hint_prod_qC, integral_sub hint_joint_pC hint_joint_qC,
    integral_sub hint_marg_pY hint_marg_qY, hmargProd]
  ring

/-- **Theorem 1** (`\label{Theorem:GeneralGap}`, `CondEntropy.tex:278-281`):
$H_{\mathrm{LMC}}(Y|X;\theta)$ is a strict lower bound on the conditional differential entropy
$H(Y|X)$ whenever
$\mathrm{KL}(p(x)p(y) \parallel q_\theta(y|x)p(x)) > \mathrm{KL}(p(y|x) \parallel q_\theta(y|x)) +
\mathrm{KL}(p(y) \parallel q_\theta(y))$. -/
theorem theorem_generalGap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {pXY : α × β → ℝ} {pX : α → ℝ} {pY : β → ℝ}
    {pYGivenX : α → β → ℝ} {qY : β → ℝ} {qYGivenX : α → β → ℝ}
    (hpXpos : ∀ x, 0 < pX x) (hpYpos : ∀ y, 0 < pY y)
    (hpYGivenXpos : ∀ x y, 0 < pYGivenX x y)
    (hqYpos : ∀ y, 0 < qY y) (hqYGivenXpos : ∀ x y, 0 < qYGivenX x y)
    (hmargProd : ∫ z, (pX z.1 * pY z.2) * Real.log (pY z.2) ∂(μ.prod ν) =
      ∫ y, pY y * Real.log (pY y) ∂ν)
    (hint_prod_pY : Integrable (fun z ↦ (pX z.1 * pY z.2) * Real.log (pY z.2)) (μ.prod ν))
    (hint_prod_qC : Integrable (fun z ↦ (pX z.1 * pY z.2) * Real.log (qYGivenX z.1 z.2))
      (μ.prod ν))
    (hint_joint_pC : Integrable (fun z ↦ pXY z * Real.log (pYGivenX z.1 z.2)) (μ.prod ν))
    (hint_joint_qC : Integrable (fun z ↦ pXY z * Real.log (qYGivenX z.1 z.2)) (μ.prod ν))
    (hint_marg_pY : Integrable (fun y ↦ pY y * Real.log (pY y)) ν)
    (hint_marg_qY : Integrable (fun y ↦ pY y * Real.log (qY y)) ν)
    (hkl : condDensityKL μ ν pXY pYGivenX qYGivenX +
        InformationTheory.densityRelEntropy ν pY qY <
      InformationTheory.densityRelEntropy (μ.prod ν)
        (fun z ↦ pX z.1 * pY z.2) (fun z ↦ pX z.1 * qYGivenX z.1 z.2)) :
    lmcCondEntropy μ ν pXY pX pY qY qYGivenX < densityCondEntropy μ ν pXY pYGivenX := by
  have hgap := lmcGap_eq_kl_sub hpXpos hpYpos hpYGivenXpos hqYpos hqYGivenXpos hmargProd
    hint_prod_pY hint_prod_qC hint_joint_pC hint_joint_qC hint_marg_pY hint_marg_qY
  rw [lmcGap_def] at hgap
  linarith

/-- Weak-inequality counterpart to Theorem 1:
$H_{\mathrm{LMC}}(Y|X;\theta) \le H(Y|X)$ when
$\mathrm{KL}(p(x)p(y) \parallel q_\theta(y|x)p(x)) \ge \mathrm{KL}(p(y|x) \parallel q_\theta(y|x)) +
\mathrm{KL}(p(y) \parallel q_\theta(y))$ (`CondEntropy.tex:278-281`). -/
theorem theorem_generalGap_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {pXY : α × β → ℝ} {pX : α → ℝ} {pY : β → ℝ}
    {pYGivenX : α → β → ℝ} {qY : β → ℝ} {qYGivenX : α → β → ℝ}
    (hpXpos : ∀ x, 0 < pX x) (hpYpos : ∀ y, 0 < pY y)
    (hpYGivenXpos : ∀ x y, 0 < pYGivenX x y)
    (hqYpos : ∀ y, 0 < qY y) (hqYGivenXpos : ∀ x y, 0 < qYGivenX x y)
    (hmargProd : ∫ z, (pX z.1 * pY z.2) * Real.log (pY z.2) ∂(μ.prod ν) =
      ∫ y, pY y * Real.log (pY y) ∂ν)
    (hint_prod_pY : Integrable (fun z ↦ (pX z.1 * pY z.2) * Real.log (pY z.2)) (μ.prod ν))
    (hint_prod_qC : Integrable (fun z ↦ (pX z.1 * pY z.2) * Real.log (qYGivenX z.1 z.2))
      (μ.prod ν))
    (hint_joint_pC : Integrable (fun z ↦ pXY z * Real.log (pYGivenX z.1 z.2)) (μ.prod ν))
    (hint_joint_qC : Integrable (fun z ↦ pXY z * Real.log (qYGivenX z.1 z.2)) (μ.prod ν))
    (hint_marg_pY : Integrable (fun y ↦ pY y * Real.log (pY y)) ν)
    (hint_marg_qY : Integrable (fun y ↦ pY y * Real.log (qY y)) ν)
    (hkl : condDensityKL μ ν pXY pYGivenX qYGivenX +
        InformationTheory.densityRelEntropy ν pY qY ≤
      InformationTheory.densityRelEntropy (μ.prod ν)
        (fun z ↦ pX z.1 * pY z.2) (fun z ↦ pX z.1 * qYGivenX z.1 z.2)) :
    lmcCondEntropy μ ν pXY pX pY qY qYGivenX ≤ densityCondEntropy μ ν pXY pYGivenX := by
  have hgap := lmcGap_eq_kl_sub hpXpos hpYpos hpYGivenXpos hqYpos hqYGivenXpos hmargProd
    hint_prod_pY hint_prod_qC hint_joint_pC hint_joint_qC hint_marg_pY hint_marg_qY
  rw [lmcGap_def] at hgap
  linarith

/-- **Theorem 2, Gap Identity** (`\label{Theorem:OptGap}`, `CondEntropy.tex:303-308`):
when $q_\theta(y|x) = p(y|x)$ and $q_\theta(y) = p(y)$ with $p(x, y) = p(x)\,p(y|x)$, the optimal
LMC gap equals the mutual-information KL divergence
$\Delta^*_{\mathrm{LMC}} = \mathrm{KL}(p(x)p(y) \parallel p(x,y))$. -/
theorem theorem_optGap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {pXY : α × β → ℝ} {pX : α → ℝ} {pY : β → ℝ}
    {pYGivenX : α → β → ℝ}
    (hpXpos : ∀ x, 0 < pX x) (hpYpos : ∀ y, 0 < pY y)
    (hpYGivenXpos : ∀ x y, 0 < pYGivenX x y)
    (hchain : ∀ z, pXY z = pX z.1 * pYGivenX z.1 z.2)
    (hmargProd : ∫ z, (pX z.1 * pY z.2) * Real.log (pY z.2) ∂(μ.prod ν) =
      ∫ y, pY y * Real.log (pY y) ∂ν)
    (hint_prod_pY : Integrable (fun z ↦ (pX z.1 * pY z.2) * Real.log (pY z.2)) (μ.prod ν))
    (hint_prod_pC : Integrable (fun z ↦ (pX z.1 * pY z.2) * Real.log (pYGivenX z.1 z.2))
      (μ.prod ν))
    (hint_joint_pC : Integrable (fun z ↦ pXY z * Real.log (pYGivenX z.1 z.2)) (μ.prod ν))
    (hint_marg_pY : Integrable (fun y ↦ pY y * Real.log (pY y)) ν) :
    optLmcGap μ ν pXY pX pY pYGivenX =
      InformationTheory.densityRelEntropy (μ.prod ν) (fun z ↦ pX z.1 * pY z.2) pXY := by
  have hcond_zero : condDensityKL μ ν pXY pYGivenX pYGivenX = 0 := by
    simp [condDensityKL_def, fun x y ↦ (hpYGivenXpos x y).ne']
  have hmarg_zero : InformationTheory.densityRelEntropy ν pY pY = 0 :=
    InformationTheory.densityRelEntropy_self ν pY
  have hprod_eq : (fun z : α × β ↦ pX z.1 * pYGivenX z.1 z.2) = pXY :=
    funext fun z ↦ (hchain z).symm
  rw [optLmcGap_def, optLmcCondEntropy_def, ← lmcGap_def,
    lmcGap_eq_kl_sub hpXpos hpYpos hpYGivenXpos hpYpos hpYGivenXpos hmargProd
      hint_prod_pY hint_prod_pC hint_joint_pC hint_joint_pC hint_marg_pY hint_marg_pY,
    hcond_zero, hmarg_zero, hprod_eq, add_zero, sub_zero]

private lemma integrable_optGap_kl {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {pXY : α × β → ℝ} {pX : α → ℝ} {pY : β → ℝ}
    {pYGivenX : α → β → ℝ}
    (hpXpos : ∀ x, 0 < pX x) (hpYpos : ∀ y, 0 < pY y)
    (hpYGivenXpos : ∀ x y, 0 < pYGivenX x y)
    (hchain : ∀ z, pXY z = pX z.1 * pYGivenX z.1 z.2)
    (hint_prod_pY : Integrable (fun z ↦ (pX z.1 * pY z.2) * Real.log (pY z.2)) (μ.prod ν))
    (hint_prod_pC : Integrable (fun z ↦ (pX z.1 * pY z.2) * Real.log (pYGivenX z.1 z.2))
      (μ.prod ν)) :
    Integrable (fun z ↦ (pX z.1 * pY z.2) * Real.log ((pX z.1 * pY z.2) / pXY z))
      (μ.prod ν) := by
  refine (hint_prod_pY.sub hint_prod_pC).congr (ae_of_all (μ.prod ν) fun z ↦ ?_)
  dsimp only [Pi.sub_apply]
  rw [hchain z, mul_div_mul_left _ _ (hpXpos z.1).ne',
    Real.log_div (hpYpos z.2).ne' (hpYGivenXpos z.1 z.2).ne', mul_sub]

/-- **Theorem 2, Nonnegativity** (`\label{Theorem:OptGap}`, `CondEntropy.tex:301`):
$\Delta^*_{\mathrm{LMC}} \ge 0$ via `InformationTheory.densityRelEntropy_nonneg`. -/
theorem optLmcGap_nonneg {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {pXY : α × β → ℝ} {pX : α → ℝ} {pY : β → ℝ}
    {pYGivenX : α → β → ℝ}
    (hpXpos : ∀ x, 0 < pX x) (hpYpos : ∀ y, 0 < pY y)
    (hpYGivenXpos : ∀ x y, 0 < pYGivenX x y)
    (hchain : ∀ z, pXY z = pX z.1 * pYGivenX z.1 z.2)
    (hprod1 : ∫ z, pX z.1 * pY z.2 ∂(μ.prod ν) = 1)
    (hpXY1 : ∫ z, pXY z ∂(μ.prod ν) = 1)
    (hmargProd : ∫ z, (pX z.1 * pY z.2) * Real.log (pY z.2) ∂(μ.prod ν) =
      ∫ y, pY y * Real.log (pY y) ∂ν)
    (hint_prod_pY : Integrable (fun z ↦ (pX z.1 * pY z.2) * Real.log (pY z.2)) (μ.prod ν))
    (hint_prod_pC : Integrable (fun z ↦ (pX z.1 * pY z.2) * Real.log (pYGivenX z.1 z.2))
      (μ.prod ν))
    (hint_joint_pC : Integrable (fun z ↦ pXY z * Real.log (pYGivenX z.1 z.2)) (μ.prod ν))
    (hint_marg_pY : Integrable (fun y ↦ pY y * Real.log (pY y)) ν) :
    0 ≤ optLmcGap μ ν pXY pX pY pYGivenX := by
  rw [theorem_optGap hpXpos hpYpos hpYGivenXpos hchain hmargProd
    hint_prod_pY hint_prod_pC hint_joint_pC hint_marg_pY]
  have hpXYpos : ∀ z, 0 < pXY z := fun z ↦ by
    rw [hchain z]
    exact mul_pos (hpXpos z.1) (hpYGivenXpos z.1 z.2)
  exact InformationTheory.densityRelEntropy_nonneg
    (ae_of_all (μ.prod ν) fun z ↦ mul_nonneg (hpXpos z.1).le (hpYpos z.2).le)
    (ae_of_all (μ.prod ν) fun z ↦ (hpXYpos z).le)
    (ae_of_all (μ.prod ν) fun z hz0 ↦ absurd hz0 (hpXYpos z).ne')
    (integrable_of_integral_eq_one hprod1) (integrable_of_integral_eq_one hpXY1)
    (hprod1.trans hpXY1.symm)
    (integrable_optGap_kl hpXpos hpYpos hpYGivenXpos hchain hint_prod_pY hint_prod_pC)

/-- **Theorem 2, Lower-Bound Inequality** (`\label{Theorem:OptGap}`, `CondEntropy.tex:303-308`):
$H^*_{\mathrm{LMC}}(Y|X) \le H(Y|X)$. -/
theorem theorem_optGap_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {pXY : α × β → ℝ} {pX : α → ℝ} {pY : β → ℝ}
    {pYGivenX : α → β → ℝ}
    (hpXpos : ∀ x, 0 < pX x) (hpYpos : ∀ y, 0 < pY y)
    (hpYGivenXpos : ∀ x y, 0 < pYGivenX x y)
    (hchain : ∀ z, pXY z = pX z.1 * pYGivenX z.1 z.2)
    (hprod1 : ∫ z, pX z.1 * pY z.2 ∂(μ.prod ν) = 1)
    (hpXY1 : ∫ z, pXY z ∂(μ.prod ν) = 1)
    (hmargProd : ∫ z, (pX z.1 * pY z.2) * Real.log (pY z.2) ∂(μ.prod ν) =
      ∫ y, pY y * Real.log (pY y) ∂ν)
    (hint_prod_pY : Integrable (fun z ↦ (pX z.1 * pY z.2) * Real.log (pY z.2)) (μ.prod ν))
    (hint_prod_pC : Integrable (fun z ↦ (pX z.1 * pY z.2) * Real.log (pYGivenX z.1 z.2))
      (μ.prod ν))
    (hint_joint_pC : Integrable (fun z ↦ pXY z * Real.log (pYGivenX z.1 z.2)) (μ.prod ν))
    (hint_marg_pY : Integrable (fun y ↦ pY y * Real.log (pY y)) ν) :
    optLmcCondEntropy μ ν pXY pX pY pYGivenX ≤ densityCondEntropy μ ν pXY pYGivenX := by
  have hnonneg := optLmcGap_nonneg hpXpos hpYpos hpYGivenXpos hchain hprod1 hpXY1 hmargProd
    hint_prod_pY hint_prod_pC hint_joint_pC hint_marg_pY
  rw [optLmcGap_def] at hnonneg
  linarith

/-- **Theorem 2, Equality Characterization** (`\label{Theorem:OptGap}`, `CondEntropy.tex:302`):
the optimal gap $\Delta^*_{\mathrm{LMC}}$ vanishes if and only if $p(x)\,p(y) = p(x, y)$
almost everywhere under $\mu \otimes \nu$, i.e. $X$ and $Y$ are independent, proved via
`InformationTheory.densityRelEntropy_eq_zero_iff`. -/
theorem theorem_optGap_eq_iff {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {pXY : α × β → ℝ} {pX : α → ℝ} {pY : β → ℝ}
    {pYGivenX : α → β → ℝ}
    (hpXpos : ∀ x, 0 < pX x) (hpYpos : ∀ y, 0 < pY y)
    (hpYGivenXpos : ∀ x y, 0 < pYGivenX x y)
    (hchain : ∀ z, pXY z = pX z.1 * pYGivenX z.1 z.2)
    (hprod1 : ∫ z, pX z.1 * pY z.2 ∂(μ.prod ν) = 1)
    (hpXY1 : ∫ z, pXY z ∂(μ.prod ν) = 1)
    (hmargProd : ∫ z, (pX z.1 * pY z.2) * Real.log (pY z.2) ∂(μ.prod ν) =
      ∫ y, pY y * Real.log (pY y) ∂ν)
    (hint_prod_pY : Integrable (fun z ↦ (pX z.1 * pY z.2) * Real.log (pY z.2)) (μ.prod ν))
    (hint_prod_pC : Integrable (fun z ↦ (pX z.1 * pY z.2) * Real.log (pYGivenX z.1 z.2))
      (μ.prod ν))
    (hint_joint_pC : Integrable (fun z ↦ pXY z * Real.log (pYGivenX z.1 z.2)) (μ.prod ν))
    (hint_marg_pY : Integrable (fun y ↦ pY y * Real.log (pY y)) ν) :
    optLmcGap μ ν pXY pX pY pYGivenX = 0 ↔
      ∀ᵐ z ∂(μ.prod ν), pX z.1 * pY z.2 = pXY z := by
  have hpXYpos : ∀ z, 0 < pXY z := fun z ↦ by
    rw [hchain z]
    exact mul_pos (hpXpos z.1) (hpYGivenXpos z.1 z.2)
  rw [theorem_optGap hpXpos hpYpos hpYGivenXpos hchain hmargProd
    hint_prod_pY hint_prod_pC hint_joint_pC hint_marg_pY]
  exact InformationTheory.densityRelEntropy_eq_zero_iff
    (ae_of_all (μ.prod ν) fun z ↦ mul_nonneg (hpXpos z.1).le (hpYpos z.2).le)
    (ae_of_all (μ.prod ν) fun z ↦ (hpXYpos z).le)
    (ae_of_all (μ.prod ν) fun z hz0 ↦ absurd hz0 (hpXYpos z).ne')
    (integrable_of_integral_eq_one hprod1) (integrable_of_integral_eq_one hpXY1)
    (hprod1.trans hpXY1.symm)
    (integrable_optGap_kl hpXpos hpYpos hpYGivenXpos hchain hint_prod_pY hint_prod_pC)

end Papers.arxiv_2406_03824
