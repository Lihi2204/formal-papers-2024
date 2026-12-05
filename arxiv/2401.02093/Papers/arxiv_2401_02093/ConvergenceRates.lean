module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minh-Phuong Tran, Thanh-Nhan Nguyen,
   Thai-Hung Nguyen, Tan-Phuc Nguyen, Tien-Khai Nguyen, Cong-Duy-Nguyen Nguyen, and
   Trung-Hieu Huynh, "A new approach to convergence analysis of iterative models with
   optimal error bounds", arXiv:2401.02093 (v1), https://arxiv.org/abs/2401.02093v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02093.IshikawaOEB
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Papers.arxiv_2401_02093.SeriesLemmas

/-!
# Convergence Theorems, Rate Estimates, and Speed Comparisons via Optimal Error Bounds

This module formalizes Section 4 of Minh-Phuong Tran et al., *"A new approach to convergence
analysis of iterative models with optimal error bounds"* (`arXiv:2401.02093v1`), deriving
sufficient and necessary-and-sufficient convergence criteria, logarithmic convergence-rate
equivalences, and faster-convergence comparison theorems for the Ishikawa (`\label{xn-I}`) and
modified Ishikawa (`\label{xn-IM}`) iterative processes.

## Main declarations

- **Ishikawa convergence & rate (`\label{coro-I}`, `\label{Rmk-theo-1}`)**:
  - `tendsto_ishikawa_of_lt_one`, `tendsto_ishikawa_of_eq_one` (sufficient conditions (i) and (ii)),
  - `convRatio_ishikawa_between_oleb_oueb` (`\label{Ra-LU}`, with $x_0 \neq x^*$),
  - `tendsto_ishikawa_iff_not_summable` (`\label{R-coro-I}`, repaired with $x_0 \neq x^*$),
  - `seqEquiv_log_inv_convRatio_ishikawa` (`\label{Rate-I}`, repaired with $x_0 \neq x^*$),
  - `seqEquiv_log_inv_convRatio_ishikawa_of_le` (`\label{Rmk-theo-1}`, with $x_0 \neq x^*$).
- **Modified Ishikawa convergence & rate (`\label{coro-IM}`)**:
  - `tendsto_modifiedIshikawa_of_not_summable` (`\label{coro-IM-1}`),
  - `convRatio_modifiedIshikawa_between_oleb_oueb` (`\label{Ra-LU-IM}`, with $x_0 \neq x^*$),
  - `tendsto_modifiedIshikawa_iff_not_summable` (`\label{coro-IM-2}`, repaired with $x_0 \neq x^*$),
  - `seqEquiv_log_inv_convRatio_modifiedIshikawa` (`\label{Rate-IM}`, repaired with $x_0 \neq x^*$).
- **Comparison between Ishikawa and modified Ishikawa (`\label{theo:I-IM}`)**:
  - `tendsto_ishikawa_and_modifiedIshikawa_iff` (`\label{cond:I-IM-b}`, repaired with $x_0 \neq x^*$
    and `\label{A-theo-IB}`),
  - `tendsto_modifiedIshikawa_of_tendsto_ishikawa` (`\label{IMfasterI}`, repaired with
    $x_0 \neq x^*$ and `\label{A-theo-IB}`),
  - `convergesFaster_modifiedIshikawa_ishikawa` (`\label{cond:I-IM-a}`).

## Source correspondence

- `\label{coro-I}` (`\label{R-coro-I}`, `\label{Rate-I}`, `\label{Ra-LU}`):
  `tendsto_ishikawa_of_lt_one`, `tendsto_ishikawa_of_eq_one`,
  `convRatio_ishikawa_between_oleb_oueb`, `tendsto_ishikawa_iff_not_summable`,
  `seqEquiv_log_inv_convRatio_ishikawa`.
- `\label{Rmk-theo-1}`: `seqEquiv_log_inv_convRatio_ishikawa_of_le`.
- `\label{coro-IM}` (`\label{coro-IM-1}`, `\label{coro-IM-2}`, `\label{Rate-IM}`,
  `\label{Ra-LU-IM}`): `tendsto_modifiedIshikawa_of_not_summable`,
  `convRatio_modifiedIshikawa_between_oleb_oueb`, `tendsto_modifiedIshikawa_iff_not_summable`,
  `seqEquiv_log_inv_convRatio_modifiedIshikawa`.
- `\label{theo:I-IM}` (`\label{cond:I-IM-b}`, `\label{IMfasterI}`, `\label{cond:I-IM-a}`):
  `tendsto_ishikawa_and_modifiedIshikawa_iff`, `tendsto_modifiedIshikawa_of_tendsto_ishikawa`,
  `convergesFaster_modifiedIshikawa_ishikawa`.

## Formalization notes

- Necessary conditions and logarithmic rate estimates in Theorem 4.1 and Theorem 4.3 require
  $x_0 \neq x^*$.
- In Theorem 4.4, the simultaneous convergence equivalence and its intermediate implication
  additionally require the Ishikawa OLEB positivity condition of Theorem 3.3 together with
  $x_0 \neq x^*$; the faster-convergence theorem holds unconditionally.
- The comparison ratio inequality in the proof of Theorem 4.4 has an index shift ($x_n$ vs
  $x_{n+1}$). See `ExamplesAndErrata` and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2401_02093.FixedPoint.OptimalErrorBounds

open Filter Topology

section IshikawaConvergence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Sufficient convergence criterion (i) for Ishikawa iteration (`\label{coro-I}`): for any convex
$\Omega$ in a real normed space, $\alpha_2 < 1$, $(a_n), (b_n) \subseteq [0, 1]$,
$T_1 \in \mathbf{Ne}_{\alpha_1}(\Omega)$, $T_2 \in \mathbf{Ne}_{\alpha_2}(\Omega)$ with
$x^* \in \mathcal{F}(T_1, T_2)$, if $\sum_{k=0}^\infty b_k = +\infty$, then the Ishikawa iterates
from $x_0 \in \Omega$ converge to $x^*$. -/
theorem tendsto_ishikawa_of_lt_one {Ω : Set X} (hΩconv : Convex ℝ Ω) {α₁ α₂ : ℝ}
    (hα₂lt : α₂ < 1) {a b : ℕ → ℝ} (ha : ∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ k : ℕ, b k ∈ Set.Icc (0 : ℝ) 1) {T₁ T₂ : X → X}
    (hT₁ : IsNonexpansiveWithOn Ω α₁ T₁) (hT₂ : IsNonexpansiveWithOn Ω α₂ T₂)
    {x₀ : X} (hx₀ : x₀ ∈ Ω) {xStar : X} (hxStar : xStar ∈ commonFixedPointsOn Ω T₁ T₂)
    (hsum : ¬ Summable b) :
    Tendsto (iterSeq (ishikawaStep a b) T₁ T₂ x₀) atTop (𝓝 xStar) := by
  have hU := isOptimalUpperErrorBoundOn_ishikawa ⟨x₀, hx₀⟩ hΩconv hT₁.const_mem hT₂.const_mem
    ha hb
  have hU₀ := tendsto_ouebIshikawa_zero_of_lt_one_of_not_summable hT₁.const_mem hT₂.const_mem
    hα₂lt ha hb hsum
  exact hU.1.tendsto_of_tendsto_zero hU₀ hT₁ hT₂ hx₀ hxStar

/-- Sufficient convergence criterion (ii) for Ishikawa iteration (`\label{coro-I}`): for any
convex $\Omega$ in a real normed space, $\alpha_1 < 1$, $(a_n), (b_n) \subseteq [0, 1]$,
$T_1 \in \mathbf{Ne}_{\alpha_1}(\Omega)$, $T_2 \in \mathbf{Ne}_1(\Omega)$ with
$x^* \in \mathcal{F}(T_1, T_2)$, if $\sum_{k=0}^\infty a_k b_k = +\infty$, then the Ishikawa
iterates from $x_0 \in \Omega$ converge to $x^*$. -/
theorem tendsto_ishikawa_of_eq_one {Ω : Set X} (hΩconv : Convex ℝ Ω) {α₁ : ℝ}
    (hα₁lt : α₁ < 1) {a b : ℕ → ℝ} (ha : ∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ k : ℕ, b k ∈ Set.Icc (0 : ℝ) 1) {T₁ T₂ : X → X}
    (hT₁ : IsNonexpansiveWithOn Ω α₁ T₁) (hT₂ : IsNonexpansiveWithOn Ω 1 T₂)
    {x₀ : X} (hx₀ : x₀ ∈ Ω) {xStar : X} (hxStar : xStar ∈ commonFixedPointsOn Ω T₁ T₂)
    (hsum : ¬ Summable (fun k ↦ a k * b k)) :
    Tendsto (iterSeq (ishikawaStep a b) T₁ T₂ x₀) atTop (𝓝 xStar) := by
  have hU := isOptimalUpperErrorBoundOn_ishikawa ⟨x₀, hx₀⟩ hΩconv hT₁.const_mem hT₂.const_mem
    ha hb
  have hU₀ := tendsto_ouebIshikawa_zero_of_eq_one_of_not_summable hT₁.const_mem hα₁lt ha hb hsum
  exact hU.1.tendsto_of_tendsto_zero hU₀ hT₁ hT₂ hx₀ hxStar

/-- Two-sided error-ratio bound (`\label{Ra-LU}`, with $x_0 \neq x^*$): under
`\label{A-theo-IB}` and $x_0 \neq x^*$,
$\mathcal{L}_n^{\mathrm{I}} \le \mathcal{R}(x_{n+1}, x_0, x^*) \le \mathcal{U}_n^{\mathrm{I}}$
for every $n \in \mathbb{N}$. -/
theorem convRatio_ishikawa_between_oleb_oueb {Ω : Set X} (hΩconv : Convex ℝ Ω) {α₁ α₂ : ℝ}
    {a b : ℕ → ℝ} (ha : ∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ k : ℕ, b k ∈ Set.Icc (0 : ℝ) 1) {T₁ T₂ : X → X}
    (hT₁ : IsNonexpansiveWithOn Ω α₁ T₁) (hT₂ : IsNonexpansiveWithOn Ω α₂ T₂)
    {x₀ : X} (hx₀ : x₀ ∈ Ω) {xStar : X} (hxStar : xStar ∈ commonFixedPointsOn Ω T₁ T₂)
    (hne : x₀ ≠ xStar) (hpos : ∀ k : ℕ, 0 < olebIshikawaFactor α₁ α₂ a b k) (n : ℕ) :
    olebIshikawa α₁ α₂ a b n ≤
      convRatio (iterSeq (ishikawaStep a b) T₁ T₂ x₀ (n + 1)) x₀ xStar ∧
    convRatio (iterSeq (ishikawaStep a b) T₁ T₂ x₀ (n + 1)) x₀ xStar ≤
      ouebIshikawa α₁ α₂ a b n := by
  have hU := isOptimalUpperErrorBoundOn_ishikawa ⟨x₀, hx₀⟩ hΩconv hT₁.const_mem hT₂.const_mem
    ha hb
  have hL := isOptimalLowerErrorBoundOn_ishikawa ⟨x₀, hx₀⟩ hΩconv hT₁.const_mem hT₂.const_mem
    ha hb hpos
  have hnorm_pos : 0 < ‖x₀ - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [convRatio_of_ne hne]
  exact ⟨(le_div_iff₀ hnorm_pos).mpr (hL.1.2 T₁ T₂ hT₁ hT₂ x₀ hx₀ xStar hxStar n),
    (div_le_iff₀ hnorm_pos).mpr (hU.1.2 T₁ T₂ hT₁ hT₂ x₀ hx₀ xStar hxStar n)⟩

/-- Necessary and sufficient convergence criterion for Ishikawa iteration (`\label{R-coro-I}`):
when $\alpha_2 < 1$, `\label{A-theo-IB}` holds, and $x_0 \neq x^*$,
$\lim_{n \to \infty} x_n = x^* \iff \sum_{k=0}^\infty b_k = +\infty$. -/
theorem tendsto_ishikawa_iff_not_summable {Ω : Set X} (hΩconv : Convex ℝ Ω) {α₁ α₂ : ℝ}
    (hα₂lt : α₂ < 1) {a b : ℕ → ℝ} (ha : ∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ k : ℕ, b k ∈ Set.Icc (0 : ℝ) 1) {T₁ T₂ : X → X}
    (hT₁ : IsNonexpansiveWithOn Ω α₁ T₁) (hT₂ : IsNonexpansiveWithOn Ω α₂ T₂)
    {x₀ : X} (hx₀ : x₀ ∈ Ω) {xStar : X} (hxStar : xStar ∈ commonFixedPointsOn Ω T₁ T₂)
    (hne : x₀ ≠ xStar) (hpos : ∀ k : ℕ, 0 < olebIshikawaFactor α₁ α₂ a b k) :
    Tendsto (iterSeq (ishikawaStep a b) T₁ T₂ x₀) atTop (𝓝 xStar) ↔ ¬ Summable b := by
  constructor
  · intro htend
    have hL := isOptimalLowerErrorBoundOn_ishikawa ⟨x₀, hx₀⟩ hΩconv hT₁.const_mem hT₂.const_mem
      ha hb hpos
    have hL₀ := hL.1.tendsto_zero_of_tendsto hT₁ hT₂ hx₀ hxStar hne htend
    exact (tendsto_olebIshikawa_zero_iff hT₁.const_mem hT₂.const_mem ha hb hpos).mp hL₀
  · exact tendsto_ishikawa_of_lt_one hΩconv hα₂lt ha hb hT₁ hT₂ hx₀ hxStar

private lemma cond_Ra_1_implies_pos {α₁ α₂ ε : ℝ} (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1)
    (hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1) {a b : ℕ → ℝ} (ha : ∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1)
    (hb_le : ∀ k : ℕ, b k ≤ (1 - ε) / (1 + α₂ * (1 - a k + α₁ * a k))) (k : ℕ) :
    ε ≤ olebIshikawaFactor α₁ α₂ a b k := by
  have h1 : 0 ≤ 1 - a k + α₁ * a k := by linarith [(ha k).2, mul_nonneg hα₁.1 (ha k).1]
  have hden : 0 < 1 + α₂ * (1 - a k + α₁ * a k) := by linarith [mul_nonneg hα₂.1 h1]
  have hmul := (le_div_iff₀ hden).mp (hb_le k)
  rw [olebIshikawaFactor_apply]
  linarith

/-- Logarithmic convergence-rate equivalence for Ishikawa iteration (`\label{Rate-I}`): under
$\alpha_2 < 1$, `\label{cond-Ra-1}` for $\varepsilon \in (0, 1)$, and $x_0 \neq x^*$ (without
requiring $\sum b_k = +\infty$),
$\log \mathcal{R}^{-1}(x_{n+1}, x_0, x^*) \approx \sum_{k=0}^n b_k$. -/
theorem seqEquiv_log_inv_convRatio_ishikawa {Ω : Set X} (hΩconv : Convex ℝ Ω) {α₁ α₂ ε : ℝ}
    (hα₂lt : α₂ < 1) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {a b : ℕ → ℝ}
    (ha : ∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ k : ℕ, b k ∈ Set.Icc (0 : ℝ) 1)
    (hb_le : ∀ k : ℕ, b k ≤ (1 - ε) / (1 + α₂ * (1 - a k + α₁ * a k)))
    {T₁ T₂ : X → X} (hT₁ : IsNonexpansiveWithOn Ω α₁ T₁) (hT₂ : IsNonexpansiveWithOn Ω α₂ T₂)
    {x₀ : X} (hx₀ : x₀ ∈ Ω) {xStar : X} (hxStar : xStar ∈ commonFixedPointsOn Ω T₁ T₂)
    (hne : x₀ ≠ xStar) :
    SeqEquiv
      (fun n ↦ Real.log (convRatio (iterSeq (ishikawaStep a b) T₁ T₂ x₀ (n + 1)) x₀ xStar)⁻¹)
      (fun n ↦ ∑ k ∈ Finset.range (n + 1), b k) := by
  have hα₁ := hT₁.const_mem
  have hα₂ := hT₂.const_mem
  have hposL : ∀ k : ℕ, 0 < olebIshikawaFactor α₁ α₂ a b k := fun k ↦
    lt_of_lt_of_le hε.1 (cond_Ra_1_implies_pos hα₁ hα₂ ha hb_le k)
  have hposU : ∀ k : ℕ, 0 < ouebIshikawaFactor α₁ α₂ a b k := fun k ↦ by
    have hL := hposL k
    have hnonneg : 0 ≤ α₂ * b k * (1 - a k + α₁ * a k) := by
      have : 0 ≤ 1 - a k + α₁ * a k := by linarith [(ha k).2, mul_nonneg hα₁.1 (ha k).1]
      exact mul_nonneg (mul_nonneg hα₂.1 (hb k).1) this
    rw [olebIshikawaFactor_apply] at hL
    rw [ouebIshikawaFactor_apply]
    linarith
  refine SeqEquiv.symm ⟨1 - α₂, sub_pos.mpr hα₂lt, (1 + α₂) / ε,
    div_pos (by linarith [hα₂.1]) hε.1, fun n ↦ ?_⟩
  have hbounds := convRatio_ishikawa_between_oleb_oueb hΩconv ha hb hT₁ hT₂ hx₀ hxStar hne hposL n
  have hL_pos : 0 < olebIshikawa α₁ α₂ a b n := olebIshikawa_pos hposL n
  have hR_pos : 0 < convRatio (iterSeq (ishikawaStep a b) T₁ T₂ x₀ (n + 1)) x₀ xStar :=
    lt_of_lt_of_le hL_pos hbounds.1
  have hU_pos : 0 < ouebIshikawa α₁ α₂ a b n := Finset.prod_pos fun k _ ↦ hposU k
  have hlog_lo : -Real.log (ouebIshikawa α₁ α₂ a b n) ≤
      Real.log (convRatio (iterSeq (ishikawaStep a b) T₁ T₂ x₀ (n + 1)) x₀ xStar)⁻¹ := by
    rw [Real.log_inv, neg_le_neg_iff]
    exact Real.log_le_log hR_pos hbounds.2
  have hlog_hi : Real.log (convRatio (iterSeq (ishikawaStep a b) T₁ T₂ x₀ (n + 1)) x₀ xStar)⁻¹ ≤
      -Real.log (olebIshikawa α₁ α₂ a b n) := by
    rw [Real.log_inv, neg_le_neg_iff]
    exact Real.log_le_log hL_pos hbounds.1
  have hsum_lo : (1 - α₂) * ∑ k ∈ Finset.range (n + 1), b k ≤
      -Real.log (ouebIshikawa α₁ α₂ a b n) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun k _ ↦ ?_).trans
      (sum_one_sub_le_neg_log_prod_range hposU n)
    rw [ouebIshikawaFactor_apply]
    have hterm : 0 ≤ α₂ * b k * (1 - α₁) * a k :=
      mul_nonneg (mul_nonneg (mul_nonneg hα₂.1 (hb k).1) (sub_nonneg.mpr hα₁.2)) (ha k).1
    linarith
  have hsum_hi : -Real.log (olebIshikawa α₁ α₂ a b n) ≤
      (1 + α₂) / ε * ∑ k ∈ Finset.range (n + 1), b k := by
    refine (neg_log_prod_range_le_sum_div hposL n).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hnum_le : 1 - olebIshikawaFactor α₁ α₂ a b k ≤ (1 + α₂) * b k := by
      rw [olebIshikawaFactor_apply]
      have h1 : 1 - a k + α₁ * a k ≤ 1 := by nlinarith [(ha k).1, hα₁.2]
      have : α₂ * b k * (1 - a k + α₁ * a k) ≤ α₂ * b k * 1 := by
        gcongr; exact mul_nonneg hα₂.1 (hb k).1
      linarith
    have hden_ge : ε ≤ olebIshikawaFactor α₁ α₂ a b k :=
      cond_Ra_1_implies_pos hα₁ hα₂ ha hb_le k
    calc (1 - olebIshikawaFactor α₁ α₂ a b k) / olebIshikawaFactor α₁ α₂ a b k
        ≤ ((1 + α₂) * b k) / ε :=
          div_le_div₀ (mul_nonneg (by linarith [hα₂.1]) (hb k).1) hnum_le hε.1 hden_ge
      _ = (1 + α₂) / ε * b k := by ring
  exact ⟨hsum_lo.trans hlog_lo, hlog_hi.trans hsum_hi⟩

/-- Uniform-bound variant of the Ishikawa logarithmic rate equivalence (`\label{Rmk-theo-1}`,
with $x_0 \neq x^*$): if $\alpha_2 < 1$ and $b_k \le \delta$ for some
$\delta \in (0, \frac{1}{1+\alpha_2})$, then `\label{Rate-I}` holds. -/
theorem seqEquiv_log_inv_convRatio_ishikawa_of_le {Ω : Set X} (hΩconv : Convex ℝ Ω)
    {α₁ α₂ δ : ℝ} (hα₂lt : α₂ < 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / (1 + α₂))) {a b : ℕ → ℝ}
    (ha : ∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ k : ℕ, b k ∈ Set.Icc (0 : ℝ) 1)
    (hb_le : ∀ k : ℕ, b k ≤ δ) {T₁ T₂ : X → X}
    (hT₁ : IsNonexpansiveWithOn Ω α₁ T₁) (hT₂ : IsNonexpansiveWithOn Ω α₂ T₂)
    {x₀ : X} (hx₀ : x₀ ∈ Ω) {xStar : X} (hxStar : xStar ∈ commonFixedPointsOn Ω T₁ T₂)
    (hne : x₀ ≠ xStar) :
    SeqEquiv
      (fun n ↦ Real.log (convRatio (iterSeq (ishikawaStep a b) T₁ T₂ x₀ (n + 1)) x₀ xStar)⁻¹)
      (fun n ↦ ∑ k ∈ Finset.range (n + 1), b k) := by
  have hα₁ := hT₁.const_mem
  have hα₂ := hT₂.const_mem
  have h12_pos : 0 < 1 + α₂ := by linarith [hα₂.1]
  set ε : ℝ := 1 - (1 + α₂) * δ
  have hε : ε ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · have : (1 + α₂) * δ < 1 := (lt_div_iff₀' h12_pos).mp hδ.2
      dsimp [ε]; linarith
    · have : 0 < (1 + α₂) * δ := mul_pos h12_pos hδ.1
      dsimp [ε]; linarith
  refine seqEquiv_log_inv_convRatio_ishikawa hΩconv hα₂lt hε ha hb (fun k ↦ ?_) hT₁ hT₂ hx₀
    hxStar hne
  have h1 : 1 - a k + α₁ * a k ≤ 1 := by nlinarith [(ha k).1, hα₁.2]
  have h0 : 0 ≤ 1 - a k + α₁ * a k := by linarith [(ha k).2, mul_nonneg hα₁.1 (ha k).1]
  have hden_pos : 0 < 1 + α₂ * (1 - a k + α₁ * a k) := by linarith [mul_nonneg hα₂.1 h0]
  have hden_le : 1 + α₂ * (1 - a k + α₁ * a k) ≤ 1 + α₂ := by nlinarith [hα₂.1, h1]
  calc b k ≤ δ := hb_le k
    _ = (1 - ε) / (1 + α₂) := by dsimp [ε]; field_simp [h12_pos.ne']; ring
    _ ≤ (1 - ε) / (1 + α₂ * (1 - a k + α₁ * a k)) := by
        gcongr; exact sub_nonneg.mpr hε.2.le

end IshikawaConvergence

section ModIshikawaConvergence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Sufficient convergence criterion for modified Ishikawa iteration (`\label{coro-IM-1}`): for
any convex $\Omega$ in a real normed space, $\alpha_1, \alpha_2 < 1$,
$(a_n), (b_n) \subseteq [0, 1]$, $T_1 \in \mathbf{Ne}_{\alpha_1}(\Omega)$,
$T_2 \in \mathbf{Ne}_{\alpha_2}(\Omega)$ with $x^* \in \mathcal{F}(T_1, T_2)$, if
$\sum_{k=0}^\infty (a_k + b_k) = +\infty$, then the modified Ishikawa iterates converge to $x^*$.
-/
theorem tendsto_modifiedIshikawa_of_not_summable {Ω : Set X} (hΩconv : Convex ℝ Ω) {α₁ α₂ : ℝ}
    (hα₁lt : α₁ < 1) (hα₂lt : α₂ < 1) {a b : ℕ → ℝ}
    (ha : ∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ k : ℕ, b k ∈ Set.Icc (0 : ℝ) 1)
    {T₁ T₂ : X → X} (hT₁ : IsNonexpansiveWithOn Ω α₁ T₁) (hT₂ : IsNonexpansiveWithOn Ω α₂ T₂)
    {x₀ : X} (hx₀ : x₀ ∈ Ω) {xStar : X} (hxStar : xStar ∈ commonFixedPointsOn Ω T₁ T₂)
    (hsum : ¬ Summable (fun k ↦ a k + b k)) :
    Tendsto (iterSeq (modifiedIshikawaStep a b) T₁ T₂ x₀) atTop (𝓝 xStar) := by
  have hU := isOptimalUpperErrorBoundOn_modifiedIshikawa ⟨x₀, hx₀⟩ hΩconv hT₁.const_mem
    hT₂.const_mem ha hb
  have hm_pos : 0 < min (1 - α₁) (1 - α₂) := lt_min (sub_pos.mpr hα₁lt) (sub_pos.mpr hα₂lt)
  have hsum_w : ¬ Summable (fun k ↦ (1 - α₁) * a k + (1 - α₂) * b k) := by
    intro hs
    apply hsum
    refine (summable_mul_left_iff hm_pos.ne').mp ?_
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg hm_pos.le (add_nonneg (ha k).1 (hb k).1)) (fun k ↦ ?_) hs
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (ha k).1)
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (hb k).1)
  have hU₀ := tendsto_ouebModIshikawa_zero_of_not_summable hT₁.const_mem hT₂.const_mem ha hb hsum_w
  exact hU.1.tendsto_of_tendsto_zero hU₀ hT₁ hT₂ hx₀ hxStar

/-- Two-sided error-ratio bound (`\label{Ra-LU-IM}`, with $x_0 \neq x^*$): under `\label{A-IM-B}`
and $x_0 \neq x^*$,
$\mathcal{L}_n^{\mathrm{IM}} \le \mathcal{R}(x_{n+1}, x_0, x^*) \le \mathcal{U}_n^{\mathrm{IM}}$
for every $n \in \mathbb{N}$. -/
theorem convRatio_modifiedIshikawa_between_oleb_oueb {Ω : Set X} (hΩconv : Convex ℝ Ω)
    {α₁ α₂ : ℝ} {a b : ℕ → ℝ} (ha : ∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ k : ℕ, b k ∈ Set.Icc (0 : ℝ) 1) {T₁ T₂ : X → X}
    (hT₁ : IsNonexpansiveWithOn Ω α₁ T₁) (hT₂ : IsNonexpansiveWithOn Ω α₂ T₂)
    {x₀ : X} (hx₀ : x₀ ∈ Ω) {xStar : X} (hxStar : xStar ∈ commonFixedPointsOn Ω T₁ T₂)
    (hne : x₀ ≠ xStar) (hpos : ∀ k : ℕ, 0 < 1 - a k - α₁ * a k ∧ 0 < 1 - b k - α₂ * b k)
    (n : ℕ) :
    olebModIshikawa α₁ α₂ a b n ≤
      convRatio (iterSeq (modifiedIshikawaStep a b) T₁ T₂ x₀ (n + 1)) x₀ xStar ∧
    convRatio (iterSeq (modifiedIshikawaStep a b) T₁ T₂ x₀ (n + 1)) x₀ xStar ≤
      ouebModIshikawa α₁ α₂ a b n := by
  have hU := isOptimalUpperErrorBoundOn_modifiedIshikawa ⟨x₀, hx₀⟩ hΩconv hT₁.const_mem
    hT₂.const_mem ha hb
  have hL := isOptimalLowerErrorBoundOn_modifiedIshikawa ⟨x₀, hx₀⟩ hΩconv hT₁.const_mem
    hT₂.const_mem ha hb hpos
  have hnorm_pos : 0 < ‖x₀ - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [convRatio_of_ne hne]
  exact ⟨(le_div_iff₀ hnorm_pos).mpr (hL.1.2 T₁ T₂ hT₁ hT₂ x₀ hx₀ xStar hxStar n),
    (div_le_iff₀ hnorm_pos).mpr (hU.1.2 T₁ T₂ hT₁ hT₂ x₀ hx₀ xStar hxStar n)⟩

/-- Necessary and sufficient convergence criterion for modified Ishikawa iteration
(`\label{coro-IM-2}`): under $\alpha_1, \alpha_2 < 1$, `\label{A-IM-B}`, and $x_0 \neq x^*$,
$\sum_{k=0}^\infty (a_k + b_k) = +\infty \iff \lim_{n \to \infty} x_n = x^*$. -/
theorem tendsto_modifiedIshikawa_iff_not_summable {Ω : Set X} (hΩconv : Convex ℝ Ω) {α₁ α₂ : ℝ}
    (hα₁lt : α₁ < 1) (hα₂lt : α₂ < 1) {a b : ℕ → ℝ}
    (ha : ∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ k : ℕ, b k ∈ Set.Icc (0 : ℝ) 1)
    {T₁ T₂ : X → X} (hT₁ : IsNonexpansiveWithOn Ω α₁ T₁) (hT₂ : IsNonexpansiveWithOn Ω α₂ T₂)
    {x₀ : X} (hx₀ : x₀ ∈ Ω) {xStar : X} (hxStar : xStar ∈ commonFixedPointsOn Ω T₁ T₂)
    (hne : x₀ ≠ xStar) (hpos : ∀ k : ℕ, 0 < 1 - a k - α₁ * a k ∧ 0 < 1 - b k - α₂ * b k) :
    ¬ Summable (fun k ↦ a k + b k) ↔
      Tendsto (iterSeq (modifiedIshikawaStep a b) T₁ T₂ x₀) atTop (𝓝 xStar) := by
  constructor
  · exact tendsto_modifiedIshikawa_of_not_summable hΩconv hα₁lt hα₂lt ha hb hT₁ hT₂ hx₀ hxStar
  · intro htend
    have hL := isOptimalLowerErrorBoundOn_modifiedIshikawa ⟨x₀, hx₀⟩ hΩconv hT₁.const_mem
      hT₂.const_mem ha hb hpos
    have hL₀ := hL.1.tendsto_zero_of_tendsto hT₁ hT₂ hx₀ hxStar hne htend
    exact (tendsto_olebModIshikawa_zero_iff hT₁.const_mem hT₂.const_mem ha hb hpos).mp hL₀

/-- Logarithmic convergence-rate equivalence for modified Ishikawa iteration (`\label{Rate-IM}`):
under $\alpha_1, \alpha_2 < 1$, `\label{cond-Ra-IM}` for $\varepsilon \in (0, 1)$, and
$x_0 \neq x^*$,
$\log \mathcal{R}^{-1}(x_{n+1}, x_0, x^*) \approx \sum_{k=0}^n (a_k + b_k)$. -/
theorem seqEquiv_log_inv_convRatio_modifiedIshikawa {Ω : Set X} (hΩconv : Convex ℝ Ω)
    {α₁ α₂ ε : ℝ} (hα₁lt : α₁ < 1) (hα₂lt : α₂ < 1) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {a b : ℕ → ℝ} (ha : ∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ k : ℕ, b k ∈ Set.Icc (0 : ℝ) 1)
    (ha_le : ∀ k : ℕ, a k ≤ (1 - ε) / (1 + α₁)) (hb_le : ∀ k : ℕ, b k ≤ (1 - ε) / (1 + α₂))
    {T₁ T₂ : X → X} (hT₁ : IsNonexpansiveWithOn Ω α₁ T₁) (hT₂ : IsNonexpansiveWithOn Ω α₂ T₂)
    {x₀ : X} (hx₀ : x₀ ∈ Ω) {xStar : X} (hxStar : xStar ∈ commonFixedPointsOn Ω T₁ T₂)
    (hne : x₀ ≠ xStar) :
    SeqEquiv
      (fun n ↦
        Real.log (convRatio (iterSeq (modifiedIshikawaStep a b) T₁ T₂ x₀ (n + 1)) x₀ xStar)⁻¹)
      (fun n ↦ ∑ k ∈ Finset.range (n + 1), (a k + b k)) := by
  have hα₁ := hT₁.const_mem
  have hα₂ := hT₂.const_mem
  have hpos_eps : ∀ {α t : ℝ}, 0 ≤ α → t ≤ (1 - ε) / (1 + α) → ε ≤ 1 - t - α * t := by
    intro α t hα ht
    have hden : 0 < 1 + α := by linarith
    have hmul := (le_div_iff₀ hden).mp ht
    linarith
  have hposL : ∀ k : ℕ, 0 < 1 - a k - α₁ * a k ∧ 0 < 1 - b k - α₂ * b k := fun k ↦
    ⟨lt_of_lt_of_le hε.1 (hpos_eps hα₁.1 (ha_le k)),
      lt_of_lt_of_le hε.1 (hpos_eps hα₂.1 (hb_le k))⟩
  have hposU : ∀ k : ℕ, 0 < 1 - a k + α₁ * a k ∧ 0 < 1 - b k + α₂ * b k := fun k ↦
    ⟨lt_of_lt_of_le (hposL k).1 (by linarith [mul_nonneg hα₁.1 (ha k).1]),
      lt_of_lt_of_le (hposL k).2 (by linarith [mul_nonneg hα₂.1 (hb k).1])⟩
  have hm_pos : 0 < min (1 - α₁) (1 - α₂) := lt_min (sub_pos.mpr hα₁lt) (sub_pos.mpr hα₂lt)
  have hM_pos : 0 < max (1 + α₁) (1 + α₂) / ε :=
    div_pos (lt_of_lt_of_le (by linarith [hα₁.1]) (le_max_left _ _)) hε.1
  refine SeqEquiv.symm ⟨min (1 - α₁) (1 - α₂), hm_pos, max (1 + α₁) (1 + α₂) / ε, hM_pos,
    fun n ↦ ?_⟩
  have hbounds := convRatio_modifiedIshikawa_between_oleb_oueb hΩconv ha hb hT₁ hT₂ hx₀ hxStar hne
    hposL n
  have hL_pos : 0 < olebModIshikawa α₁ α₂ a b n := olebModIshikawa_pos hposL n
  have hR_pos : 0 < convRatio (iterSeq (modifiedIshikawaStep a b) T₁ T₂ x₀ (n + 1)) x₀ xStar :=
    lt_of_lt_of_le hL_pos hbounds.1
  have hU_pos : 0 < ouebModIshikawa α₁ α₂ a b n :=
    Finset.prod_pos fun k _ ↦ mul_pos (hposU k).1 (hposU k).2
  have hlog_lo : -Real.log (ouebModIshikawa α₁ α₂ a b n) ≤
      Real.log (convRatio (iterSeq (modifiedIshikawaStep a b) T₁ T₂ x₀ (n + 1)) x₀ xStar)⁻¹ := by
    rw [Real.log_inv, neg_le_neg_iff]
    exact Real.log_le_log hR_pos hbounds.2
  have hlog_hi :
      Real.log (convRatio (iterSeq (modifiedIshikawaStep a b) T₁ T₂ x₀ (n + 1)) x₀ xStar)⁻¹ ≤
        -Real.log (olebModIshikawa α₁ α₂ a b n) := by
    rw [Real.log_inv, neg_le_neg_iff]
    exact Real.log_le_log hL_pos hbounds.1
  have hsum_lo : min (1 - α₁) (1 - α₂) * ∑ k ∈ Finset.range (n + 1), (a k + b k) ≤
      -Real.log (ouebModIshikawa α₁ α₂ a b n) := by
    have hsplit : ouebModIshikawa α₁ α₂ a b n =
        (∏ k ∈ Finset.range (n + 1), (1 - a k + α₁ * a k)) *
          (∏ k ∈ Finset.range (n + 1), (1 - b k + α₂ * b k)) := by
      rw [ouebModIshikawa_apply, ← Finset.prod_mul_distrib]
      rfl
    have hpa : 0 < ∏ k ∈ Finset.range (n + 1), (1 - a k + α₁ * a k) :=
      Finset.prod_pos fun k _ ↦ (hposU k).1
    have hpb : 0 < ∏ k ∈ Finset.range (n + 1), (1 - b k + α₂ * b k) :=
      Finset.prod_pos fun k _ ↦ (hposU k).2
    rw [hsplit, Real.log_mul hpa.ne' hpb.ne', neg_add]
    have ha_sum := sum_one_sub_le_neg_log_prod_range (fun k ↦ (hposU k).1) n
    have hb_sum := sum_one_sub_le_neg_log_prod_range (fun k ↦ (hposU k).2) n
    calc min (1 - α₁) (1 - α₂) * ∑ k ∈ Finset.range (n + 1), (a k + b k)
        = ∑ k ∈ Finset.range (n + 1),
            (min (1 - α₁) (1 - α₂) * a k + min (1 - α₁) (1 - α₂) * b k) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ ∑ k ∈ Finset.range (n + 1),
            ((1 - (1 - a k + α₁ * a k)) + (1 - (1 - b k + α₂ * b k))) := by
          refine Finset.sum_le_sum fun k _ ↦ add_le_add ?_ ?_
          · have : 1 - (1 - a k + α₁ * a k) = (1 - α₁) * a k := by ring
            rw [this]; exact mul_le_mul_of_nonneg_right (min_le_left _ _) (ha k).1
          · have : 1 - (1 - b k + α₂ * b k) = (1 - α₂) * b k := by ring
            rw [this]; exact mul_le_mul_of_nonneg_right (min_le_right _ _) (hb k).1
      _ = ∑ k ∈ Finset.range (n + 1), (1 - (1 - a k + α₁ * a k)) +
            ∑ k ∈ Finset.range (n + 1), (1 - (1 - b k + α₂ * b k)) := Finset.sum_add_distrib
      _ ≤ -Real.log (∏ k ∈ Finset.range (n + 1), (1 - a k + α₁ * a k)) +
            -Real.log (∏ k ∈ Finset.range (n + 1), (1 - b k + α₂ * b k)) :=
          add_le_add ha_sum hb_sum
  have hsum_hi : -Real.log (olebModIshikawa α₁ α₂ a b n) ≤
      max (1 + α₁) (1 + α₂) / ε * ∑ k ∈ Finset.range (n + 1), (a k + b k) := by
    have hsplit : olebModIshikawa α₁ α₂ a b n =
        (∏ k ∈ Finset.range (n + 1), (1 - a k - α₁ * a k)) *
          (∏ k ∈ Finset.range (n + 1), (1 - b k - α₂ * b k)) := by
      rw [olebModIshikawa_apply, ← Finset.prod_mul_distrib]
      rfl
    have hpa : 0 < ∏ k ∈ Finset.range (n + 1), (1 - a k - α₁ * a k) :=
      Finset.prod_pos fun k _ ↦ (hposL k).1
    have hpb : 0 < ∏ k ∈ Finset.range (n + 1), (1 - b k - α₂ * b k) :=
      Finset.prod_pos fun k _ ↦ (hposL k).2
    rw [hsplit, Real.log_mul hpa.ne' hpb.ne', neg_add]
    have ha_sum := neg_log_prod_range_le_sum_div (fun k ↦ (hposL k).1) n
    have hb_sum := neg_log_prod_range_le_sum_div (fun k ↦ (hposL k).2) n
    calc -Real.log (∏ k ∈ Finset.range (n + 1), (1 - a k - α₁ * a k)) +
          -Real.log (∏ k ∈ Finset.range (n + 1), (1 - b k - α₂ * b k))
        ≤ ∑ k ∈ Finset.range (n + 1), ((1 - (1 - a k - α₁ * a k)) / (1 - a k - α₁ * a k)) +
            ∑ k ∈ Finset.range (n + 1), ((1 - (1 - b k - α₂ * b k)) / (1 - b k - α₂ * b k)) :=
          add_le_add ha_sum hb_sum
      _ = ∑ k ∈ Finset.range (n + 1),
            ((1 + α₁) * a k / (1 - a k - α₁ * a k) +
              (1 + α₂) * b k / (1 - b k - α₂ * b k)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by ring_nf
      _ ≤ ∑ k ∈ Finset.range (n + 1),
            (max (1 + α₁) (1 + α₂) / ε * a k + max (1 + α₁) (1 + α₂) / ε * b k) := by
          refine Finset.sum_le_sum fun k _ ↦ add_le_add ?_ ?_
          · calc (1 + α₁) * a k / (1 - a k - α₁ * a k)
                ≤ (max (1 + α₁) (1 + α₂) * a k) / ε :=
                  div_le_div₀
                    (mul_nonneg (le_trans (by linarith [hα₁.1]) (le_max_left _ _)) (ha k).1)
                    (mul_le_mul_of_nonneg_right (le_max_left _ _) (ha k).1) hε.1
                    (hpos_eps hα₁.1 (ha_le k))
              _ = max (1 + α₁) (1 + α₂) / ε * a k := by ring
          · calc (1 + α₂) * b k / (1 - b k - α₂ * b k)
                ≤ (max (1 + α₁) (1 + α₂) * b k) / ε :=
                  div_le_div₀
                    (mul_nonneg (le_trans (by linarith [hα₂.1]) (le_max_right _ _)) (hb k).1)
                    (mul_le_mul_of_nonneg_right (le_max_right _ _) (hb k).1) hε.1
                    (hpos_eps hα₂.1 (hb_le k))
              _ = max (1 + α₁) (1 + α₂) / ε * b k := by ring
      _ = max (1 + α₁) (1 + α₂) / ε * ∑ k ∈ Finset.range (n + 1), (a k + b k) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  exact ⟨hsum_lo.trans hlog_lo, hlog_hi.trans hsum_hi⟩

end ModIshikawaConvergence

section Comparison

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma ouebModIshikawaFactor_le_ouebIshikawaFactor {α₁ α₂ : ℝ}
    (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1) {a b : ℕ → ℝ} (ha : ∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ k : ℕ, b k ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    ouebModIshikawaFactor α₁ α₂ a b k ≤ ouebIshikawaFactor α₁ α₂ a b k := by
  rw [ouebModIshikawaFactor_apply, ouebIshikawaFactor_apply]
  have h1 : 1 - a k + α₁ * a k ≤ 1 := by nlinarith [(ha k).1, hα₁.2]
  have hb_sub : 0 ≤ 1 - b k := sub_nonneg.mpr (hb k).2
  nlinarith

private lemma tendsto_modifiedIshikawa_of_lt_one_not_summable {Ω : Set X} (hΩconv : Convex ℝ Ω)
    {α₁ α₂ : ℝ} (hα₂lt : α₂ < 1) {a b : ℕ → ℝ}
    (ha : ∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ k : ℕ, b k ∈ Set.Icc (0 : ℝ) 1)
    {T₁ T₂ : X → X} (hT₁ : IsNonexpansiveWithOn Ω α₁ T₁) (hT₂ : IsNonexpansiveWithOn Ω α₂ T₂)
    {x₀ : X} (hx₀ : x₀ ∈ Ω) {xStar : X} (hxStar : xStar ∈ commonFixedPointsOn Ω T₁ T₂)
    (hsum : ¬ Summable b) :
    Tendsto (iterSeq (modifiedIshikawaStep a b) T₁ T₂ x₀) atTop (𝓝 xStar) := by
  have hU_mod := isOptimalUpperErrorBoundOn_modifiedIshikawa ⟨x₀, hx₀⟩ hΩconv hT₁.const_mem
    hT₂.const_mem ha hb
  have hU_ish_zero := tendsto_ouebIshikawa_zero_of_lt_one_of_not_summable hT₁.const_mem
    hT₂.const_mem hα₂lt ha hb hsum
  have hle : ∀ n : ℕ, ouebModIshikawa α₁ α₂ a b n ≤ ouebIshikawa α₁ α₂ a b n := fun n ↦ by
    rw [ouebModIshikawa_apply, ouebIshikawa_apply]
    refine Finset.prod_le_prod₀ (fun k _ ↦ (ouebModIshikawaFactor_mem hT₁.const_mem
      hT₂.const_mem ha hb k).1)
      (fun k _ ↦ ouebModIshikawaFactor_le_ouebIshikawaFactor hT₁.const_mem ha hb k)
  have hU_mod_zero : Tendsto (ouebModIshikawa α₁ α₂ a b) atTop (𝓝 0) :=
    squeeze_zero hU_mod.1.1 hle hU_ish_zero
  exact hU_mod.1.tendsto_of_tendsto_zero hU_mod_zero hT₁ hT₂ hx₀ hxStar

/-- Simultaneous convergence characterization for Ishikawa and modified Ishikawa iterations
(`\label{cond:I-IM-b}`): under $\alpha_2 < 1$, `\label{A-theo-IB}`, and $x_0 \neq x^*$, both
iterations converge to $x^*$ if and only if $\sum_{k=0}^\infty b_k = +\infty$. -/
theorem tendsto_ishikawa_and_modifiedIshikawa_iff {Ω : Set X} (hΩconv : Convex ℝ Ω) {α₁ α₂ : ℝ}
    (hα₂lt : α₂ < 1) {a b : ℕ → ℝ} (ha : ∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ k : ℕ, b k ∈ Set.Icc (0 : ℝ) 1) {T₁ T₂ : X → X}
    (hT₁ : IsNonexpansiveWithOn Ω α₁ T₁) (hT₂ : IsNonexpansiveWithOn Ω α₂ T₂)
    {x₀ : X} (hx₀ : x₀ ∈ Ω) {xStar : X} (hxStar : xStar ∈ commonFixedPointsOn Ω T₁ T₂)
    (hne : x₀ ≠ xStar) (hpos : ∀ k : ℕ, 0 < olebIshikawaFactor α₁ α₂ a b k) :
    (Tendsto (iterSeq (ishikawaStep a b) T₁ T₂ x₀) atTop (𝓝 xStar) ∧
      Tendsto (iterSeq (modifiedIshikawaStep a b) T₁ T₂ x₀) atTop (𝓝 xStar)) ↔
        ¬ Summable b := by
  constructor
  · rintro ⟨hI, _⟩
    exact (tendsto_ishikawa_iff_not_summable hΩconv hα₂lt ha hb hT₁ hT₂ hx₀ hxStar hne
      hpos).mp hI
  · intro hsum
    exact ⟨tendsto_ishikawa_of_lt_one hΩconv hα₂lt ha hb hT₁ hT₂ hx₀ hxStar hsum,
      tendsto_modifiedIshikawa_of_lt_one_not_summable hΩconv hα₂lt ha hb hT₁ hT₂ hx₀ hxStar hsum⟩

/-- Repaired implication (`\label{IMfasterI}`): under $\alpha_2 < 1$, `\label{A-theo-IB}`, and
$x_0 \neq x^*$, convergence of the Ishikawa process to $x^*$ implies convergence of the modified
Ishikawa process to $x^*$. -/
theorem tendsto_modifiedIshikawa_of_tendsto_ishikawa {Ω : Set X} (hΩconv : Convex ℝ Ω)
    {α₁ α₂ : ℝ} (hα₂lt : α₂ < 1) {a b : ℕ → ℝ} (ha : ∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ k : ℕ, b k ∈ Set.Icc (0 : ℝ) 1) {T₁ T₂ : X → X}
    (hT₁ : IsNonexpansiveWithOn Ω α₁ T₁) (hT₂ : IsNonexpansiveWithOn Ω α₂ T₂)
    {x₀ : X} (hx₀ : x₀ ∈ Ω) {xStar : X} (hxStar : xStar ∈ commonFixedPointsOn Ω T₁ T₂)
    (hne : x₀ ≠ xStar) (hpos : ∀ k : ℕ, 0 < olebIshikawaFactor α₁ α₂ a b k)
    (hI : Tendsto (iterSeq (ishikawaStep a b) T₁ T₂ x₀) atTop (𝓝 xStar)) :
    Tendsto (iterSeq (modifiedIshikawaStep a b) T₁ T₂ x₀) atTop (𝓝 xStar) :=
  ((tendsto_ishikawa_and_modifiedIshikawa_iff hΩconv hα₂lt ha hb hT₁ hT₂ hx₀ hxStar hne
    hpos).mpr ((tendsto_ishikawa_iff_not_summable hΩconv hα₂lt ha hb hT₁ hT₂ hx₀ hxStar hne
      hpos).mp hI)).2

/-- Faster-convergence comparison between modified Ishikawa and Ishikawa iterations
(`\label{cond:I-IM-a}`): whenever $\alpha_2 < 1$, $\sum_{k=0}^\infty b_k = +\infty$, and
$b_k \le \frac{(1 - \alpha_1) a_k}{1 + \alpha_2 (1 - a_k + \alpha_1 a_k)}$ for all $k$, the
modified Ishikawa iteration converges to $x^*$ faster than the Ishikawa iteration. -/
theorem convergesFaster_modifiedIshikawa_ishikawa {Ω : Set X} (hΩconv : Convex ℝ Ω) {α₁ α₂ : ℝ}
    (hα₂lt : α₂ < 1) {a b : ℕ → ℝ} (ha : ∀ k : ℕ, a k ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ k : ℕ, b k ∈ Set.Icc (0 : ℝ) 1)
    (hsum : ¬ Summable b)
    (hle : ∀ k : ℕ, b k ≤ (1 - α₁) * a k / (1 + α₂ * (1 - a k + α₁ * a k)))
    {T₁ T₂ : X → X} (hT₁ : IsNonexpansiveWithOn Ω α₁ T₁) (hT₂ : IsNonexpansiveWithOn Ω α₂ T₂)
    {x₀ : X} (hx₀ : x₀ ∈ Ω) {xStar : X} (hxStar : xStar ∈ commonFixedPointsOn Ω T₁ T₂) :
    ConvergesFaster (iterSeq (modifiedIshikawaStep a b) T₁ T₂ x₀)
      (iterSeq (ishikawaStep a b) T₁ T₂ x₀) xStar := by
  have hα₁ := hT₁.const_mem
  have hα₂ := hT₂.const_mem
  refine ⟨tendsto_modifiedIshikawa_of_lt_one_not_summable hΩconv hα₂lt ha hb hT₁ hT₂ hx₀ hxStar
      hsum,
    tendsto_ishikawa_of_lt_one hΩconv hα₂lt ha hb hT₁ hT₂ hx₀ hxStar hsum, ?_⟩
  rw [← tendsto_add_atTop_iff_nat 1]
  by_cases hxeq : x₀ = xStar
  · subst hxeq
    have hfp := (mem_commonFixedPointsOn_iff.mp hxStar).2
    have hconst : ∀ n : ℕ,
        convRatio (iterSeq (modifiedIshikawaStep a b) T₁ T₂ x₀ (n + 1))
          (iterSeq (ishikawaStep a b) T₁ T₂ x₀ (n + 1)) x₀ = 0 := fun n ↦ by
      rw [iterSeq_fixedPt (fun k ↦ isFixedPt_modifiedIshikawaStep hfp.1 hfp.2 a b k),
        convRatio_self_left]
    simp_rw [hconst]
    exact tendsto_const_nhds
  · have hstep_le : ∀ k : ℕ, 1 - a k + α₁ * a k ≤ olebIshikawaFactor α₁ α₂ a b k := by
      intro k
      have h1 : 0 ≤ 1 - a k + α₁ * a k := by linarith [(ha k).2, mul_nonneg hα₁.1 (ha k).1]
      have hden : 0 < 1 + α₂ * (1 - a k + α₁ * a k) := by linarith [mul_nonneg hα₂.1 h1]
      have hmul := (le_div_iff₀ hden).mp (hle k)
      rw [olebIshikawaFactor_apply]
      linarith
    have hU_mod := isOptimalUpperErrorBoundOn_modifiedIshikawa ⟨x₀, hx₀⟩ hΩconv hα₁ hα₂ ha hb
    by_cases hvan : ∃ k₀ : ℕ, olebIshikawaFactor α₁ α₂ a b k₀ = 0
    · rcases hvan with ⟨k₀, hk₀⟩
      have ha_k₀ : 1 - a k₀ + α₁ * a k₀ = 0 := by
        have h1 : 0 ≤ 1 - a k₀ + α₁ * a k₀ := by linarith [(ha k₀).2, mul_nonneg hα₁.1 (ha k₀).1]
        have h2 := hstep_le k₀
        linarith
      have hfac_zero : ouebModIshikawaFactor α₁ α₂ a b k₀ = 0 := by
        rw [ouebModIshikawaFactor_apply, ha_k₀, zero_mul]
      refine tendsto_atTop_of_eventually_const (i₀ := k₀) fun n hn ↦ ?_
      have hprod_zero : ouebModIshikawa α₁ α₂ a b n = 0 := by
        rw [ouebModIshikawa_apply]
        exact Finset.prod_eq_zero (i := k₀) (Finset.mem_range.mpr (by omega)) hfac_zero
      have hnorm_zero : ‖iterSeq (modifiedIshikawaStep a b) T₁ T₂ x₀ (n + 1) - xStar‖ ≤ 0 := by
        have hbnd := hU_mod.1.2 T₁ T₂ hT₁ hT₂ x₀ hx₀ xStar hxStar n
        rwa [hprod_zero, zero_mul] at hbnd
      have heq_fp : iterSeq (modifiedIshikawaStep a b) T₁ T₂ x₀ (n + 1) = xStar :=
        sub_eq_zero.mp (norm_le_zero_iff.mp hnorm_zero)
      rw [heq_fp, convRatio_self_left]
    · push Not at hvan
      have hpos : ∀ k : ℕ, 0 < olebIshikawaFactor α₁ α₂ a b k := fun k ↦
        lt_of_le_of_ne
          (le_trans (by linarith [(ha k).2, mul_nonneg hα₁.1 (ha k).1]) (hstep_le k))
          (hvan k).symm
      have hL_ish := isOptimalLowerErrorBoundOn_ishikawa ⟨x₀, hx₀⟩ hΩconv hα₁ hα₂ ha hb hpos
      let d : ℕ → ℝ := fun k ↦ (1 - α₂) * b k
      have hd : ∀ k : ℕ, d k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
        ⟨mul_nonneg (sub_nonneg.mpr hα₂.2) (hb k).1,
          (mul_le_mul (by linarith [hα₂.1]) (hb k).2 (hb k).1 zero_le_one).trans_eq (one_mul 1)⟩
      have hd_nsum : ¬ Summable d := by
        simpa [d, summable_mul_left_iff (sub_pos.mpr hα₂lt).ne'] using hsum
      have hprod_zero :
          Tendsto (fun n ↦ ∏ k ∈ Finset.range (n + 1), (1 - d k)) atTop (𝓝 0) :=
        tendsto_prod_range_one_sub_zero_of_not_summable hd hd_nsum
      refine squeeze_zero (fun n ↦ convRatio_nonneg _ _ _) (fun n ↦ ?_) hprod_zero
      have hL_pos : 0 < olebIshikawa α₁ α₂ a b n := olebIshikawa_pos hpos n
      have hnorm_x₀ : 0 < ‖x₀ - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxeq)
      have hlower_n : olebIshikawa α₁ α₂ a b n * ‖x₀ - xStar‖ ≤
          ‖iterSeq (ishikawaStep a b) T₁ T₂ x₀ (n + 1) - xStar‖ :=
        hL_ish.1.2 T₁ T₂ hT₁ hT₂ x₀ hx₀ xStar hxStar n
      have hne_ish : iterSeq (ishikawaStep a b) T₁ T₂ x₀ (n + 1) ≠ xStar := by
        intro heq
        have hpos_mul : 0 < olebIshikawa α₁ α₂ a b n * ‖x₀ - xStar‖ :=
          mul_pos hL_pos hnorm_x₀
        rw [heq, sub_self, norm_zero] at hlower_n
        linarith
      have hratio_le :
          convRatio (iterSeq (modifiedIshikawaStep a b) T₁ T₂ x₀ (n + 1))
            (iterSeq (ishikawaStep a b) T₁ T₂ x₀ (n + 1)) xStar ≤
            ouebModIshikawa α₁ α₂ a b n / olebIshikawa α₁ α₂ a b n := by
        calc convRatio (iterSeq (modifiedIshikawaStep a b) T₁ T₂ x₀ (n + 1))
              (iterSeq (ishikawaStep a b) T₁ T₂ x₀ (n + 1)) xStar
            ≤ (ouebModIshikawa α₁ α₂ a b n * ‖x₀ - xStar‖) /
                (olebIshikawa α₁ α₂ a b n * ‖x₀ - xStar‖) :=
              convRatio_le_div_of_bounds hne_ish (mul_pos hL_pos hnorm_x₀)
                (hU_mod.1.2 T₁ T₂ hT₁ hT₂ x₀ hx₀ xStar hxStar n) hlower_n
          _ = ouebModIshikawa α₁ α₂ a b n / olebIshikawa α₁ α₂ a b n :=
              mul_div_mul_right _ _ hnorm_x₀.ne'
      refine hratio_le.trans ?_
      rw [ouebModIshikawa_apply, olebIshikawa_apply, ← Finset.prod_div_distrib]
      refine Finset.prod_le_prod₀ (fun k _ ↦ ?_) (fun k _ ↦ ?_)
      · exact div_nonneg (ouebModIshikawaFactor_mem hα₁ hα₂ ha hb k).1 (hpos k).le
      · rw [ouebModIshikawaFactor_apply, mul_div_right_comm]
        have hratio_one :
            (1 - a k + α₁ * a k) / olebIshikawaFactor α₁ α₂ a b k ≤ 1 :=
          (div_le_one (hpos k)).mpr (hstep_le k)
        have hb_nn : 0 ≤ 1 - b k + α₂ * b k := by
          linarith [(hb k).2, mul_nonneg hα₂.1 (hb k).1]
        calc (1 - a k + α₁ * a k) / olebIshikawaFactor α₁ α₂ a b k * (1 - b k + α₂ * b k)
            ≤ 1 * (1 - b k + α₂ * b k) := mul_le_mul_of_nonneg_right hratio_one hb_nn
          _ = 1 - d k := by dsimp [d]; ring

end Comparison

end Papers.arxiv_2401_02093.FixedPoint.OptimalErrorBounds
