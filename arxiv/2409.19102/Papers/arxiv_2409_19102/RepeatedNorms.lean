module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Yong, "Weighted Orlicz-Poincaré
   inequalities in product spaces", arXiv:2409.19102v2, https://arxiv.org/abs/2409.19102v2, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129680. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.MixedOrlicz
public import Papers.arxiv_2409_19102.Defs

/-!
# Product-Space vs. Repeated Orlicz Gauge Norm Inequalities

This module formalizes Section 3 (`\label{lemma:invert_norm_inequality}`,
`\label{lemma:invert_norm_inequality_second_var}`, Remark 3, and
`\label{lemma:invert_norm_inequality_first_var}`) of Lucas Yong, *"Weighted Orlicz-Poincaré
inequalities in product spaces"* (`arXiv:2409.19102`,
`main.tex`), specialized to product measures on closed rectangles
`I × J = [a, b] × [c, d]`:

* `Papers.«arxiv-2409.19102».box_eLuxemburgNorm_le_repeated` and
  `Papers.«arxiv-2409.19102».box_eLuxemburgNorm_le_repeated_swap`:
  product Luxemburg norm domination by iterated `(Φ, Φ)` mixed Orlicz norms when `Φ` is
  submultiplicative.
* `Papers.«arxiv-2409.19102».box_eLuxemburgNorm_snd_only`: two-sided comparison
  `Φ⁻¹(μ₁(I)) ‖g‖_{L^Φ_{μ₂}(J)} ≤ ‖g ∘ Prod.snd‖_{L^Φ_μ(I × J)} ≤`
  `[Φ⁻¹(1/μ₁(I))]⁻¹ ‖g‖_{L^Φ_{μ₂}(J)}` for functions depending only on `x₂`.
* `Papers.«arxiv-2409.19102».box_eLuxemburgNorm_fst_only`: symmetric two-sided comparison for
  functions `g(x₁)` depending only on `x₁`.
* `Papers.«arxiv-2409.19102».box_eLuxemburgNorm_snd_only_powerYoung` and
  `Papers.«arxiv-2409.19102».box_eLuxemburgNorm_fst_only_powerYoung`: exact equality when
  `Φ(t) = |t|^q` (`1 ≤ q`, Remark 3).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.19102`, Section 3):
* `\label{lemma:invert_norm_inequality}` (L218–254):
  `Papers.«arxiv-2409.19102».box_eLuxemburgNorm_le_repeated`,
  `Papers.«arxiv-2409.19102».box_eLuxemburgNorm_le_repeated_swap`.
* `\label{lemma:invert_norm_inequality_second_var}` (L256–326):
  `Papers.«arxiv-2409.19102».box_eLuxemburgNorm_snd_only`.
* Remark 3 (L267–269):
  `Papers.«arxiv-2409.19102».box_eLuxemburgNorm_snd_only_powerYoung`,
  `Papers.«arxiv-2409.19102».box_eLuxemburgNorm_fst_only_powerYoung`.
* `\label{lemma:invert_norm_inequality_first_var}` (L328–341):
  `Papers.«arxiv-2409.19102».box_eLuxemburgNorm_fst_only`.
-/

public noncomputable section

namespace Papers.arxiv_2409_19102

open MeasureTheory Set
open scoped ENNReal NNReal

section ProductVsRepeated

/-- **Product vs. repeated Luxemburg norm (`\label{lemma:invert_norm_inequality}`, L218–254)**:
if `Φ` is a submultiplicative Young function, then for every measurable `F` on
`I × J = [a, b] × [c, d]`, `‖F‖_{L^Φ_{μ₁ × μ₂}(I × J)} ≤ ‖ ‖F‖_{L^Φ_{μ₁}(I)} ‖_{L^Φ_{μ₂}(J)}`. -/
theorem box_eLuxemburgNorm_le_repeated {μ₁ μ₂ : Measure ℝ} [SFinite μ₁] [SFinite μ₂]
    {a b c d : ℝ} {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    (hsub : IsSubmultiplicativeYoung Φ) {F : ℝ × ℝ → ℝ}
    (hF : AEStronglyMeasurable F ((μ₁.restrict (Icc a b)).prod (μ₂.restrict (Icc c d)))) :
    eLuxemburgNorm Φ F ((μ₁.restrict (Icc a b)).prod (μ₂.restrict (Icc c d))) ≤
      eMixedOrliczNorm Φ Φ F (μ₁.restrict (Icc a b)) (μ₂.restrict (Icc c d)) :=
  eLuxemburgNorm_prod_le_eMixedOrliczNorm hΦ hsub hF

/-- **Swapped product vs. repeated Luxemburg norm**: symmetric version of
`box_eLuxemburgNorm_le_repeated` integrating in `x₂ ∈ J` first and `x₁ ∈ I` second. -/
theorem box_eLuxemburgNorm_le_repeated_swap {μ₁ μ₂ : Measure ℝ} [SFinite μ₁] [SFinite μ₂]
    {a b c d : ℝ} {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    (hsub : IsSubmultiplicativeYoung Φ) {F : ℝ × ℝ → ℝ}
    (hF : AEStronglyMeasurable F ((μ₁.restrict (Icc a b)).prod (μ₂.restrict (Icc c d)))) :
    eLuxemburgNorm Φ F ((μ₁.restrict (Icc a b)).prod (μ₂.restrict (Icc c d))) ≤
      eMixedOrliczNormSwap Φ Φ F (μ₁.restrict (Icc a b)) (μ₂.restrict (Icc c d)) :=
  eLuxemburgNorm_prod_le_eMixedOrliczNormSwap hΦ hsub hF

end ProductVsRepeated

section SingleVariableFactors

/-- **Two-sided Luxemburg norm bound for functions of the second variable
(`\label{lemma:invert_norm_inequality_second_var}`, L256–326)**:
if `Φ` is invertible and submultiplicative and `F(x₁, x₂) = g(x₂)`, then
`Φ⁻¹(μ₁(I)) ‖g‖_{L^Φ_{μ₂}(J)} ≤ ‖F‖_{L^Φ_μ(I × J)} ≤ [Φ⁻¹(1/μ₁(I))]⁻¹ ‖g‖_{L^Φ_{μ₂}(J)}`. -/
theorem box_eLuxemburgNorm_snd_only {μ₁ μ₂ : Measure ℝ} [SFinite μ₁] [SFinite μ₂]
    {a b c d : ℝ} {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ)
    (hsub : IsSubmultiplicativeYoung Φ) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (μ₂.restrict (Icc c d))) :
    youngInvENN Φ (μ₁ (Icc a b)) * eLuxemburgNorm Φ g (μ₂.restrict (Icc c d)) ≤
      eLuxemburgNorm Φ (fun p : ℝ × ℝ ↦ g p.2)
        ((μ₁.restrict (Icc a b)).prod (μ₂.restrict (Icc c d))) ∧
    eLuxemburgNorm Φ (fun p : ℝ × ℝ ↦ g p.2)
        ((μ₁.restrict (Icc a b)).prod (μ₂.restrict (Icc c d))) ≤
      (youngInvENN Φ (μ₁ (Icc a b))⁻¹)⁻¹ * eLuxemburgNorm Φ g (μ₂.restrict (Icc c d)) := by
  have hlo := youngInvENN_mul_eLuxemburgNorm_le_prod_snd
    (μ := μ₁.restrict (Icc a b)) (ν := μ₂.restrict (Icc c d)) hΦ hsub hg
  have hhi := eLuxemburgNorm_prod_snd_le_inv_youngInvENN_mul
    (μ := μ₁.restrict (Icc a b)) (ν := μ₂.restrict (Icc c d)) hΦ hsub hg
  rw [Measure.restrict_apply_univ] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- **Two-sided Luxemburg norm bound for functions of the first variable
(`\label{lemma:invert_norm_inequality_first_var}`, L328–341)**:
if `Φ` is invertible and submultiplicative and `F(x₁, x₂) = g(x₁)`, then
`Φ⁻¹(μ₂(J)) ‖g‖_{L^Φ_{μ₁}(I)} ≤ ‖F‖_{L^Φ_μ(I × J)} ≤ [Φ⁻¹(1/μ₂(J))]⁻¹ ‖g‖_{L^Φ_{μ₁}(I)}`. -/
theorem box_eLuxemburgNorm_fst_only {μ₁ μ₂ : Measure ℝ} [SFinite μ₁] [SFinite μ₂]
    {a b c d : ℝ} {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ)
    (hsub : IsSubmultiplicativeYoung Φ) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (μ₁.restrict (Icc a b))) :
    youngInvENN Φ (μ₂ (Icc c d)) * eLuxemburgNorm Φ g (μ₁.restrict (Icc a b)) ≤
      eLuxemburgNorm Φ (fun p : ℝ × ℝ ↦ g p.1)
        ((μ₁.restrict (Icc a b)).prod (μ₂.restrict (Icc c d))) ∧
    eLuxemburgNorm Φ (fun p : ℝ × ℝ ↦ g p.1)
        ((μ₁.restrict (Icc a b)).prod (μ₂.restrict (Icc c d))) ≤
      (youngInvENN Φ (μ₂ (Icc c d))⁻¹)⁻¹ * eLuxemburgNorm Φ g (μ₁.restrict (Icc a b)) := by
  have hlo := youngInvENN_mul_eLuxemburgNorm_le_prod_fst
    (μ := μ₁.restrict (Icc a b)) (ν := μ₂.restrict (Icc c d)) hΦ hsub hg
  have hhi := eLuxemburgNorm_prod_fst_le_inv_youngInvENN_mul
    (μ := μ₁.restrict (Icc a b)) (ν := μ₂.restrict (Icc c d)) hΦ hsub hg
  rw [Measure.restrict_apply_univ] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- **Remark 3 (second variable, power Young functions)**: when `Φ(t) = |t|^q` (`1 ≤ q`),
`‖g ∘ Prod.snd‖_{L^q_μ(I × J)} = μ₁(I)^{1/q} ‖g‖_{L^q_{μ₂}(J)}`. -/
theorem box_eLuxemburgNorm_snd_only_powerYoung {μ₁ μ₂ : Measure ℝ} [SFinite μ₁] [SFinite μ₂]
    {a b c d : ℝ} {q : ℝ} (hq : 1 ≤ q) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (μ₂.restrict (Icc c d))) :
    eLuxemburgNorm (powerYoung q) (fun p : ℝ × ℝ ↦ g p.2)
        ((μ₁.restrict (Icc a b)).prod (μ₂.restrict (Icc c d))) =
      (μ₁ (Icc a b)) ^ (1 / q) * eLpNorm g (ENNReal.ofReal q) (μ₂.restrict (Icc c d)) := by
  simpa only [Measure.restrict_apply_univ] using
    eLuxemburgNorm_prod_snd_powerYoung
      (μ := μ₁.restrict (Icc a b)) (ν := μ₂.restrict (Icc c d)) hq hg

/-- **Remark 3 (first variable, power Young functions)**: when `Φ(t) = |t|^q` (`1 ≤ q`),
`‖g ∘ Prod.fst‖_{L^q_μ(I × J)} = μ₂(J)^{1/q} ‖g‖_{L^q_{μ₁}(I)}`. -/
theorem box_eLuxemburgNorm_fst_only_powerYoung {μ₁ μ₂ : Measure ℝ} [SFinite μ₁] [SFinite μ₂]
    {a b c d : ℝ} {q : ℝ} (hq : 1 ≤ q) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (μ₁.restrict (Icc a b))) :
    eLuxemburgNorm (powerYoung q) (fun p : ℝ × ℝ ↦ g p.1)
        ((μ₁.restrict (Icc a b)).prod (μ₂.restrict (Icc c d))) =
      (μ₂ (Icc c d)) ^ (1 / q) * eLpNorm g (ENNReal.ofReal q) (μ₁.restrict (Icc a b)) := by
  simpa only [Measure.restrict_apply_univ] using
    eLuxemburgNorm_prod_fst_powerYoung
      (μ := μ₁.restrict (Icc a b)) (ν := μ₂.restrict (Icc c d)) hq hg

end SingleVariableFactors

end Papers.arxiv_2409_19102
