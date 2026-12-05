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

public import PaperLib.Analysis.Sobolev.WeightedOrliczPoincare.Necessity
public import PaperLib.Analysis.Sobolev.WeightedOrliczPoincare.Sufficiency
public import Papers.arxiv_2409_19102.Constants
public import Papers.arxiv_2409_19102.RepeatedNorms

import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Main Two-Dimensional Weighted Orlicz–Poincaré Theorems

This module formalizes the two main theorems of Lucas Yong, *"Weighted Orlicz-Poincaré
inequalities in product spaces"* (`arXiv:2409.19102`,
`main.tex`, Section 1 & Section 3):

* `Papers.«arxiv-2409.19102».two_dim_sufficiency`: **Theorem 1
  (`\label{thm:two_dim_sufficiency}`)**:
  for an invertible submultiplicative Young function `Φ` such that `t ↦ Φ(t^{1/pᵢ})` is convex on
  `[0, ∞)` and finite one-dimensional Muckenhoupt–Hardy constants `K_{pᵢ,Φ}(μᵢ, νᵢ, wᵢ) < ∞`
  (`i = 1, 2`), the two-dimensional weighted Orlicz–Poincaré inequality holds on
  `I × J = [a, b] × [c, d]` for every function `f` Lipschitz on `I × J`, with admissible factor
  constants `Cᵢ = K_{1,Φ}(μᵢ, νᵢ, wᵢ)` (`pᵢ = 1`) and `Cᵢ = C₀(Φ) · K_{pᵢ,Φ}(μᵢ, νᵢ, wᵢ)`
  (`pᵢ > 1`), and corrected second-term prefactor `2 [Φ⁻¹(1/μ₁(I))]⁻¹ / ν₁(I)^{1/s₁}`.
* `Papers.«arxiv-2409.19102».two_dim_bestConst1_le` and
  `Papers.«arxiv-2409.19102».two_dim_bestConst2_le`: upper bounds on the optimal constants `C₁, C₂`
  matching `main.tex:102-109`.
* `Papers.«arxiv-2409.19102».two_dim_necessity_first_var`,
  `Papers.«arxiv-2409.19102».two_dim_necessity_second_var`, and
  `Papers.«arxiv-2409.19102».two_dim_necessity`: **Theorem 2 (`\label{thm:two_dim_necessity}`)**:
  if the two-dimensional weighted Orlicz–Poincaré inequality holds for all Lipschitz functions with
  finite constants `C₁, C₂`, then `\widetilde{K}_{pᵢ,Φ}(μᵢ, νᵢ, wᵢ) < ∞` for `i = 1, 2`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.19102`):
* `\label{thm:two_dim_sufficiency}` (L92–110, proof L344–401):
  `Papers.«arxiv-2409.19102».two_dim_sufficiency`,
  `Papers.«arxiv-2409.19102».two_dim_bestConst1_le`,
  `Papers.«arxiv-2409.19102».two_dim_bestConst2_le`.
* `\label{thm:two_dim_necessity}` (L111–128, proof L403–439):
  `Papers.«arxiv-2409.19102».two_dim_necessity_first_var_one`,
  `Papers.«arxiv-2409.19102».two_dim_necessity_first_var_one_lt`,
  `Papers.«arxiv-2409.19102».two_dim_necessity_second_var_one`,
  `Papers.«arxiv-2409.19102».two_dim_necessity_second_var_one_lt`,
  `Papers.«arxiv-2409.19102».two_dim_necessity`.
-/

public noncomputable section

namespace Papers.arxiv_2409_19102

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

section Sufficiency

private lemma mk_mem_boxSet {a b c d x y : ℝ} (hxa : a ≤ x) (hxb : x ≤ b)
    (hyc : c ≤ y) (hyd : y ≤ d) : (x, y) ∈ boxSet a b c d :=
  mem_boxSet.2 ⟨hxa, hxb, hyc, hyd⟩

private lemma aestronglyMeasurable_of_continuousOn_box {μ₁ μ₂ : Measure ℝ}
    [SFinite μ₁] [SFinite μ₂] {a b c d : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (boxSet a b c d)) :
    AEStronglyMeasurable f ((μ₁.restrict (Icc a b)).prod (μ₂.restrict (Icc c d))) := by
  rw [prod_restrict_boxSet]
  exact hf.aestronglyMeasurable (measurableSet_boxSet a b c d)

private lemma aestronglyMeasurable_of_continuousOn_Icc {μ : Measure ℝ}
    {a b : ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) :
    AEStronglyMeasurable g (μ.restrict (Icc a b)) :=
  hg.aestronglyMeasurable measurableSet_Icc

private lemma integrableOn_of_lipschitzOn_box {ν₁ ν₂ : Measure ℝ} [SFinite ν₁] [SFinite ν₂]
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hν₁ : ν₁ (Icc a b) ≠ ⊤) (hν₂ : ν₂ (Icc c d) ≠ ⊤)
    {Klip : ℝ≥0} {f : ℝ × ℝ → ℝ} (hf : LipschitzOnWith Klip f (boxSet a b c d)) :
    IntegrableOn f (boxSet a b c d) (ν₁.prod ν₂) := by
  rw [IntegrableOn, ← prod_restrict_boxSet]
  have : IsFiniteMeasure (ν₁.restrict (Icc a b)) := ⟨by simpa [lt_top_iff_ne_top] using hν₁⟩
  have : IsFiniteMeasure (ν₂.restrict (Icc c d)) := ⟨by simpa [lt_top_iff_ne_top] using hν₂⟩
  have hae : ∀ᵐ p ∂((ν₁.restrict (Icc a b)).prod (ν₂.restrict (Icc c d))),
      ‖f p‖ ≤ ‖f (a, c)‖ + (Klip : ℝ) * (|b - a| + |d - c|) := by
    rw [prod_restrict_boxSet]
    filter_upwards [ae_restrict_mem (measurableSet_boxSet a b c d)] with p hp
    have hac : (a, c) ∈ boxSet a b c d := mk_mem_boxSet le_rfl hab le_rfl hcd
    have hdist : dist (f p) (f (a, c)) ≤ (Klip : ℝ) * dist p (a, c) :=
      hf.dist_le_mul p hp (a, c) hac
    rw [Real.dist_eq] at hdist
    have hp_mem := mem_boxSet.1 hp
    have hpdist : dist p (a, c) ≤ |b - a| + |d - c| := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      refine max_le ?_ ?_
      · have h1 : |p.1 - a| ≤ |b - a| := by
          rw [abs_of_nonneg (sub_nonneg.2 hp_mem.1), abs_of_nonneg (sub_nonneg.2 hab)]
          linarith [hp_mem.2.1]
        linarith [abs_nonneg (d - c)]
      · have h2 : |p.2 - c| ≤ |d - c| := by
          rw [abs_of_nonneg (sub_nonneg.2 hp_mem.2.2.1), abs_of_nonneg (sub_nonneg.2 hcd)]
          linarith [hp_mem.2.2.2]
        linarith [abs_nonneg (b - a)]
    have habs_le : |f p| - |f (a, c)| ≤ |f p - f (a, c)| := abs_sub_abs_le_abs_sub _ _
    have hmul : (Klip : ℝ) * dist p (a, c) ≤ (Klip : ℝ) * (|b - a| + |d - c|) :=
      mul_le_mul_of_nonneg_left hpdist Klip.coe_nonneg
    simp only [Real.norm_eq_abs]
    linarith
  exact (integrable_const _).mono' (aestronglyMeasurable_of_continuousOn_box hf.continuousOn) hae

private lemma integrableOn_fst_slice_of_lipschitzOn {ν₁ : Measure ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hν₁ : ν₁ (Icc a b) ≠ ⊤) {Klip : ℝ≥0} {f : ℝ × ℝ → ℝ}
    (hf : LipschitzOnWith Klip f (boxSet a b c d)) {x₂ : ℝ} (hx₂ : x₂ ∈ Icc c d) :
    IntegrableOn (fun y₁ ↦ f (y₁, x₂)) (Icc a b) ν₁ := by
  have : IsFiniteMeasure (ν₁.restrict (Icc a b)) := ⟨by simpa [lt_top_iff_ne_top] using hν₁⟩
  have hlip1 : LipschitzOnWith Klip (fun y₁ ↦ f (y₁, x₂)) (Icc a b) :=
    LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₁' hy₁' ↦ by
      have h := hf.dist_le_mul (y₁, x₂) (mk_mem_boxSet hy₁.1 hy₁.2 hx₂.1 hx₂.2)
        (y₁', x₂) (mk_mem_boxSet hy₁'.1 hy₁'.2 hx₂.1 hx₂.2)
      simpa [Prod.dist_eq] using h
  refine (integrable_const (‖f (a, x₂)‖ + (Klip : ℝ) * |b - a|)).mono'
    (aestronglyMeasurable_of_continuousOn_Icc hlip1.continuousOn) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y₁ hy₁
  have hd := hlip1.dist_le_mul y₁ hy₁ a ⟨le_rfl, hab⟩
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hy₁.1)] at hd
  rw [abs_of_nonneg (sub_nonneg.2 hab)]
  have habs : |f (y₁, x₂)| - |f (a, x₂)| ≤ |f (y₁, x₂) - f (a, x₂)| := abs_sub_abs_le_abs_sub _ _
  have hmul : (Klip : ℝ) * (y₁ - a) ≤ (Klip : ℝ) * (b - a) :=
    mul_le_mul_of_nonneg_left (by linarith [hy₁.2]) Klip.coe_nonneg
  simp only [Real.norm_eq_abs]
  linarith

private lemma integrableOn_snd_slice_of_lipschitzOn {ν₂ : Measure ℝ} {a b c d : ℝ}
    (hcd : c ≤ d) (hν₂ : ν₂ (Icc c d) ≠ ⊤) {Klip : ℝ≥0} {f : ℝ × ℝ → ℝ}
    (hf : LipschitzOnWith Klip f (boxSet a b c d)) {y₁ : ℝ} (hy₁ : y₁ ∈ Icc a b) :
    IntegrableOn (fun y₂ ↦ f (y₁, y₂)) (Icc c d) ν₂ := by
  have : IsFiniteMeasure (ν₂.restrict (Icc c d)) := ⟨by simpa [lt_top_iff_ne_top] using hν₂⟩
  have hlip2 : LipschitzOnWith Klip (fun y₂ ↦ f (y₁, y₂)) (Icc c d) :=
    LipschitzOnWith.of_dist_le_mul fun y₂ hy₂ y₂' hy₂' ↦ by
      have h := hf.dist_le_mul (y₁, y₂) (mk_mem_boxSet hy₁.1 hy₁.2 hy₂.1 hy₂.2)
        (y₁, y₂') (mk_mem_boxSet hy₁.1 hy₁.2 hy₂'.1 hy₂'.2)
      simpa [Prod.dist_eq] using h
  refine (integrable_const (‖f (y₁, c)‖ + (Klip : ℝ) * |d - c|)).mono'
    (aestronglyMeasurable_of_continuousOn_Icc hlip2.continuousOn) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y₂ hy₂
  have hd := hlip2.dist_le_mul y₂ hy₂ c ⟨le_rfl, hcd⟩
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hy₂.1)] at hd
  rw [abs_of_nonneg (sub_nonneg.2 hcd)]
  have habs : |f (y₁, y₂)| - |f (y₁, c)| ≤ |f (y₁, y₂) - f (y₁, c)| := abs_sub_abs_le_abs_sub _ _
  have hmul : (Klip : ℝ) * (y₂ - c) ≤ (Klip : ℝ) * (d - c) :=
    mul_le_mul_of_nonneg_left (by linarith [hy₂.2]) Klip.coe_nonneg
  simp only [Real.norm_eq_abs]
  linarith

private lemma partialAverageX1_continuousOn {ν₁ : Measure ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hν₁ : ν₁ (Icc a b) ≠ ⊤) {Klip : ℝ≥0} {f : ℝ × ℝ → ℝ}
    (hf : LipschitzOnWith Klip f (boxSet a b c d)) :
    ContinuousOn (fun x₂ : ℝ ↦ (ν₁.real (Icc a b))⁻¹ * ∫ y₁ in Icc a b, f (y₁, x₂) ∂ν₁)
      (Icc c d) := by
  have : IsFiniteMeasure (ν₁.restrict (Icc a b)) := ⟨by simpa [lt_top_iff_ne_top] using hν₁⟩
  refine continuousOn_const.mul (Metric.continuousOn_iff.2 fun x₂ hx₂ ε hε ↦ ?_)
  let M : ℝ := |(ν₁.real (Icc a b))| + 1
  have hM : 0 < M := by positivity
  refine ⟨ε / ((Klip : ℝ) * M + 1), div_pos hε (by positivity), fun x₂' hx₂' hdist ↦ ?_⟩
  rw [Real.dist_eq, ← integral_sub (integrableOn_fst_slice_of_lipschitzOn hab hν₁ hf hx₂')
    (integrableOn_fst_slice_of_lipschitzOn hab hν₁ hf hx₂)]
  have hpt : ∀ y₁ ∈ Icc a b, ‖f (y₁, x₂') - f (y₁, x₂)‖ ≤ (Klip : ℝ) * dist x₂' x₂ := by
    intro y₁ hy₁
    have hd := hf.dist_le_mul (y₁, x₂') (mk_mem_boxSet hy₁.1 hy₁.2 hx₂'.1 hx₂'.2)
      (y₁, x₂) (mk_mem_boxSet hy₁.1 hy₁.2 hx₂.1 hx₂.2)
    simpa [Prod.dist_eq, Real.dist_eq] using hd
  have hint_le : ‖∫ y₁ in Icc a b, (f (y₁, x₂') - f (y₁, x₂)) ∂ν₁‖ ≤
      ((Klip : ℝ) * dist x₂' x₂) * ν₁.real (Icc a b) := by
    simpa [measureReal_def] using
      norm_setIntegral_le_of_norm_le_const (C := (Klip : ℝ) * dist x₂' x₂)
        (by simpa [lt_top_iff_ne_top] using hν₁) hpt
  rw [Real.norm_eq_abs] at hint_le
  have hbound : ((Klip : ℝ) * dist x₂' x₂) * ν₁.real (Icc a b) ≤
      ((Klip : ℝ) * M + 1) * dist x₂' x₂ := by
    have h1 : ν₁.real (Icc a b) ≤ M := (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
    calc ((Klip : ℝ) * dist x₂' x₂) * ν₁.real (Icc a b)
        = ((Klip : ℝ) * ν₁.real (Icc a b)) * dist x₂' x₂ := by ring
      _ ≤ ((Klip : ℝ) * M + 1) * dist x₂' x₂ :=
          mul_le_mul_of_nonneg_right
            (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left h1 Klip.coe_nonneg) zero_le_one)
            dist_nonneg
  have hlt : ((Klip : ℝ) * M + 1) * dist x₂' x₂ < ε := by
    rw [mul_comm]
    exact (lt_div_iff₀ (by positivity)).1 hdist
  linarith

private lemma partialAverageX2_continuousOn {ν₂ : Measure ℝ} {a b c d : ℝ}
    (hcd : c ≤ d) (hν₂ : ν₂ (Icc c d) ≠ ⊤) {Klip : ℝ≥0} {f : ℝ × ℝ → ℝ}
    (hf : LipschitzOnWith Klip f (boxSet a b c d)) :
    ContinuousOn (fun y₁ : ℝ ↦ (ν₂.real (Icc c d))⁻¹ * ∫ y₂ in Icc c d, f (y₁, y₂) ∂ν₂)
      (Icc a b) := by
  have : IsFiniteMeasure (ν₂.restrict (Icc c d)) := ⟨by simpa [lt_top_iff_ne_top] using hν₂⟩
  refine continuousOn_const.mul (Metric.continuousOn_iff.2 fun y₁ hy₁ ε hε ↦ ?_)
  let M : ℝ := |(ν₂.real (Icc c d))| + 1
  have hM : 0 < M := by positivity
  refine ⟨ε / ((Klip : ℝ) * M + 1), div_pos hε (by positivity), fun y₁' hy₁' hdist ↦ ?_⟩
  rw [Real.dist_eq, ← integral_sub (integrableOn_snd_slice_of_lipschitzOn hcd hν₂ hf hy₁')
    (integrableOn_snd_slice_of_lipschitzOn hcd hν₂ hf hy₁)]
  have hpt : ∀ y₂ ∈ Icc c d, ‖f (y₁', y₂) - f (y₁, y₂)‖ ≤ (Klip : ℝ) * dist y₁' y₁ := by
    intro y₂ hy₂
    have hd := hf.dist_le_mul (y₁', y₂) (mk_mem_boxSet hy₁'.1 hy₁'.2 hy₂.1 hy₂.2)
      (y₁, y₂) (mk_mem_boxSet hy₁.1 hy₁.2 hy₂.1 hy₂.2)
    simpa [Prod.dist_eq, Real.dist_eq] using hd
  have hint_le : ‖∫ y₂ in Icc c d, (f (y₁', y₂) - f (y₁, y₂)) ∂ν₂‖ ≤
      ((Klip : ℝ) * dist y₁' y₁) * ν₂.real (Icc c d) := by
    simpa [measureReal_def] using
      norm_setIntegral_le_of_norm_le_const (C := (Klip : ℝ) * dist y₁' y₁)
        (by simpa [lt_top_iff_ne_top] using hν₂) hpt
  rw [Real.norm_eq_abs] at hint_le
  have hbound : ((Klip : ℝ) * dist y₁' y₁) * ν₂.real (Icc c d) ≤
      ((Klip : ℝ) * M + 1) * dist y₁' y₁ := by
    have h1 : ν₂.real (Icc c d) ≤ M := (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
    calc ((Klip : ℝ) * dist y₁' y₁) * ν₂.real (Icc c d)
        = ((Klip : ℝ) * ν₂.real (Icc c d)) * dist y₁' y₁ := by ring
      _ ≤ ((Klip : ℝ) * M + 1) * dist y₁' y₁ :=
          mul_le_mul_of_nonneg_right
            (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left h1 Klip.coe_nonneg) zero_le_one)
            dist_nonneg
  have hlt : ((Klip : ℝ) * M + 1) * dist y₁' y₁ < ε := by
    rw [mul_comm]
    exact (lt_div_iff₀ (by positivity)).1 hdist
  linarith

private lemma lintegral_rpow_one_le_rpow_mul {ν : Measure ℝ} {s : ℝ} (hs : 1 ≤ s)
    {S : Set ℝ} (hνS : ν S ≠ ⊤) {φ : ℝ → ℝ≥0∞} (hφ : AEMeasurable φ (ν.restrict S)) :
    ∫⁻ y in S, φ y ∂ν ≤ (∫⁻ y in S, φ y ^ s ∂ν) ^ (1 / s) * (ν S) ^ (1 - 1 / s) := by
  have : IsFiniteMeasure (ν.restrict S) := ⟨by simpa [lt_top_iff_ne_top] using hνS⟩
  rcases eq_or_lt_of_le hs with rfl | hs1
  · simp
  · let q : ℝ := s / (s - 1)
    have hpq : s.HolderConjugate q := by
      refine Real.holderConjugate_iff.2 ⟨hs1, ?_⟩
      simp only [q]; field_simp [(sub_pos.2 hs1).ne']; ring
    have h1q : 1 / q = 1 - 1 / s := by
      have hinv := hpq.inv_add_inv_eq_one
      simp only [← one_div] at hinv
      linarith
    have hmul : ∫⁻ y in S, φ y ∂ν = ∫⁻ y in S, φ y * (1 : ℝ≥0∞) ∂ν := by simp
    rw [hmul, ← h1q]
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (ν.restrict S) hpq hφ
      (aemeasurable_const (b := (1 : ℝ≥0∞)))
    dsimp only [Pi.mul_apply] at hhold
    simp only [mul_one, ENNReal.one_rpow, lintegral_const,
      Measure.restrict_apply_univ, one_mul] at hhold
    simpa only [mul_one] using hhold

private lemma inv_mul_rpow_one_sub_one_div {m s : ℝ≥0∞} {r : ℝ} (hr : 1 ≤ r)
    (hm0 : 0 < m) (hm : m ≠ ⊤) :
    m⁻¹ * (s * m ^ (1 - 1 / r)) = (m ^ (1 / r))⁻¹ * s := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have h1 : m⁻¹ * m ^ (1 - 1 / r) = (m ^ (1 / r))⁻¹ := by
    rw [← ENNReal.rpow_neg_one, ← ENNReal.rpow_add _ _ hm0.ne' hm,
      show (-1 : ℝ) + (1 - 1 / r) = -(1 / r) by ring, ENNReal.rpow_neg]
  calc m⁻¹ * (s * m ^ (1 - 1 / r))
      = (m⁻¹ * m ^ (1 - 1 / r)) * s := by ring
    _ = (m ^ (1 / r))⁻¹ * s := by rw [h1]

/-- **Two-dimensional weighted Orlicz–Poincaré sufficiency (`\label{thm:two_dim_sufficiency}`,
`main.tex:92-110`)**:
for an invertible submultiplicative Young function `Φ` such that `t ↦ Φ(t^{1/pᵢ})` is convex on
`[0, ∞)` (`i = 1, 2`) and finite one-dimensional Muckenhoupt–Hardy constants
`K_{pᵢ,Φ}(μᵢ, νᵢ, wᵢ) < ∞`, every function `f` Lipschitz on `I × J = [a, b] × [c, d]` satisfies
```
‖f - rectAverage ν₁ ν₂ a b c d f‖_{L^Φ_{μ₁ × μ₂}(I × J)}
  ≤ C₁ ‖∂f/∂x₁‖_{L^{(p₁, Φ)}_{w₁ × μ₂}(I × J)}
    + (2 [Φ⁻¹(1/μ₁(I))]⁻¹ / ν₁(I)^{1/s₁}) C₂ ‖∂f/∂x₂‖_{L^{(\widehat{s₁, p₂})}_{ν₁ × w₂}(I × J)}
```
with `Cᵢ = K_{1,Φ}(μᵢ, νᵢ, wᵢ)` if `pᵢ = 1` and `Cᵢ = C₀(Φ) K_{pᵢ,Φ}(μᵢ, νᵢ, wᵢ)` if `pᵢ > 1`. -/
theorem two_dim_sufficiency {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ)
    (hsub : IsSubmultiplicativeYoung Φ)
    {μ₁ μ₂ ν₁ ν₂ : Measure ℝ} [SFinite μ₁] [SFinite μ₂] [SFinite ν₁] [SFinite ν₂]
    {w₁ w₂ : ℝ → ℝ≥0∞} {p₁ p₂ s₁ a b c d : ℝ}
    (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hs₁ : 1 ≤ s₁)
    (hconv₁ : ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ (Φ (Real.toNNReal (t ^ (1 / p₁)))).toReal))
    (hconv₂ : ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ (Φ (Real.toNNReal (t ^ (1 / p₂)))).toReal))
    (hab : a < b) (hcd : c < d)
    (hμ₁ : μ₁ (Icc a b) ≠ ⊤) (hμ₂ : μ₂ (Icc c d) ≠ ⊤)
    (hν₁0 : 0 < ν₁ (Icc a b)) (hν₁ : ν₁ (Icc a b) ≠ ⊤)
    (hν₂0 : 0 < ν₂ (Icc c d)) (hν₂ : ν₂ (Icc c d) ≠ ⊤)
    (hw₁_meas : AEMeasurable w₁ (volume.restrict (Ioo a b)))
    (hw₁_fin : ∀ᵐ x₁ ∂volume.restrict (Ioo a b), w₁ x₁ ≠ ⊤)
    (hw₂_meas : AEMeasurable w₂ (volume.restrict (Ioo c d)))
    (hw₂_fin : ∀ᵐ x₂ ∂volume.restrict (Ioo c d), w₂ x₂ ≠ ⊤)
    (hK₁ : poincareConst Φ μ₁ ν₁ w₁ p₁ a b ≠ ⊤)
    (hK₂ : poincareConst Φ μ₂ ν₂ w₂ p₂ c d ≠ ⊤)
    {Klip : ℝ≥0} {f : ℝ × ℝ → ℝ} (hf : LipschitzOnWith Klip f (boxSet a b c d)) :
    eLuxemburgNorm Φ (fun p : ℝ × ℝ ↦ f p - rectAverage ν₁ ν₂ a b c d f)
        ((μ₁.restrict (Icc a b)).prod (μ₂.restrict (Icc c d))) ≤
      twoDimSufficiencyConst Φ μ₁ ν₁ w₁ p₁ a b *
        eMixedOrliczNorm (powerYoung p₁) Φ (partialDerivX1 f)
          ((volume.restrict (Ioo a b)).withDensity w₁) (μ₂.restrict (Icc c d)) +
      twoDimSecondTermFactor Φ μ₁ ν₁ s₁ a b *
        twoDimSufficiencyConst Φ μ₂ ν₂ w₂ p₂ c d *
        eMixedOrliczNormSwap (powerYoung s₁) (powerYoung p₂) (partialDerivX2 f)
          (ν₁.restrict (Icc a b)) ((volume.restrict (Ioo c d)).withDensity w₂) := by
  let ρμ₁ := μ₁.restrict (Icc a b)
  let ρμ₂ := μ₂.restrict (Icc c d)
  let ρν₁ := ν₁.restrict (Icc a b)
  let ρν₂ := ν₂.restrict (Icc c d)
  let ρw₁ := (volume.restrict (Ioo a b)).withDensity w₁
  let ρw₂ := (volume.restrict (Ioo c d)).withDensity w₂
  have : IsFiniteMeasure ρμ₁ := ⟨by simpa [ρμ₁, lt_top_iff_ne_top] using hμ₁⟩
  have : IsFiniteMeasure ρμ₂ := ⟨by simpa [ρμ₂, lt_top_iff_ne_top] using hμ₂⟩
  have : IsFiniteMeasure ρν₁ := ⟨by simpa [ρν₁, lt_top_iff_ne_top] using hν₁⟩
  have : IsFiniteMeasure ρν₂ := ⟨by simpa [ρν₂, lt_top_iff_ne_top] using hν₂⟩
  let fAvg1 : ℝ × ℝ → ℝ := fun p ↦ (ν₁.real (Icc a b))⁻¹ * ∫ y₁ in Icc a b, f (y₁, p.2) ∂ν₁
  let favg : ℝ := rectAverage ν₁ ν₂ a b c d f
  have h_eq_sum : (fun p : ℝ × ℝ ↦ f p - favg) =
      (fun p ↦ f p - fAvg1 p) + (fun p ↦ fAvg1 p - favg) := by
    ext p; dsimp only [Pi.add_apply]; ring
  have hf_aem : AEStronglyMeasurable f (ρμ₁.prod ρμ₂) :=
    aestronglyMeasurable_of_continuousOn_box hf.continuousOn
  have hfAvg1_cont : ContinuousOn fAvg1 (boxSet a b c d) :=
    (partialAverageX1_continuousOn hab.le hν₁ hf).comp continuousOn_snd
      fun p hp ↦ (mem_boxSet.1 hp).2.2
  have hfAvg1_aem : AEStronglyMeasurable fAvg1 (ρμ₁.prod ρμ₂) :=
    aestronglyMeasurable_of_continuousOn_box hfAvg1_cont
  -- Step 1: Triangle inequality `‖f - f_{ν,av}‖ ≤ S + T` (`main.tex:351-360`).
  have h_tri : eLuxemburgNorm Φ (fun p : ℝ × ℝ ↦ f p - favg) (ρμ₁.prod ρμ₂) ≤
      eLuxemburgNorm Φ (fun p ↦ f p - fAvg1 p) (ρμ₁.prod ρμ₂) +
        eLuxemburgNorm Φ (fun p ↦ fAvg1 p - favg) (ρμ₁.prod ρμ₂) := by
    rw [h_eq_sum]
    exact eLuxemburgNorm_add_le hΦ.isYoungFunction (hf_aem.sub hfAvg1_aem)
      (hfAvg1_aem.sub aestronglyMeasurable_const)
  -- Step 2: Estimate `S` via `lemma:invert_norm_inequality` and 1D sufficiency
  -- (`main.tex:362-380`).
  have hS : eLuxemburgNorm Φ (fun p ↦ f p - fAvg1 p) (ρμ₁.prod ρμ₂) ≤
      twoDimSufficiencyConst Φ μ₁ ν₁ w₁ p₁ a b *
        eMixedOrliczNorm (powerYoung p₁) Φ (partialDerivX1 f) ρw₁ ρμ₂ := by
    refine (box_eLuxemburgNorm_le_repeated hΦ.isYoungFunction hsub
      (hf_aem.sub hfAvg1_aem)).trans ?_
    rw [eMixedOrliczNorm_def, repeated_norm_lp_phi_eq hp₁ Φ
      (aestronglyMeasurable_partialDerivX1_of_lipschitzOn hab hcd.le hf w₁ μ₂),
      ← eLuxemburgNormENN_const_mul hΦ.isYoungFunction]
    · refine eLuxemburgNormENN_mono_ae hΦ.isYoungFunction ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x₂ hx₂
      have hlip_x₂ : LipschitzOnWith Klip (fun x₁ ↦ f (x₁, x₂)) (Icc a b) :=
        LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₁' hx₁' ↦ by
          have hd := hf.dist_le_mul (x₁, x₂) (mk_mem_boxSet hx₁.1 hx₁.2 hx₂.1 hx₂.2)
            (x₁', x₂) (mk_mem_boxSet hx₁'.1 hx₁'.2 hx₂.1 hx₂.2)
          simpa [Prod.dist_eq] using hd
      have h1d := poincare_of_one_le_lipschitzOn hΦ hsub hp₁ hconv₁ hab hμ₁ hν₁0 hν₁
        hw₁_meas hw₁_fin hK₁ hlip_x₂
      simpa only [fAvg1, Pi.sub_apply, twoDimSufficiencyConst_def, partialDerivX1_apply] using h1d
    · have hpa := aestronglyMeasurable_partialDerivX1_of_lipschitzOn hab hcd.le hf w₁ μ₂
      have h1 := aemeasurable_eLuxemburgNorm_prod_left (isYoungFunction_powerYoung hp₁) hpa
      refine h1.congr ?_
      filter_upwards [hpa.prodMk_right] with y hpy
      exact eLuxemburgNorm_powerYoung hp₁ hpy
  -- Step 3: Estimate `T` via `lemma:invert_norm_inequality_second_var`, generalized Minkowski,
  -- 1D sufficiency, and Hölder's inequality (`main.tex:382-400`).
  have hT : eLuxemburgNorm Φ (fun p ↦ fAvg1 p - favg) (ρμ₁.prod ρμ₂) ≤
      twoDimSecondTermFactor Φ μ₁ ν₁ s₁ a b *
        twoDimSufficiencyConst Φ μ₂ ν₂ w₂ p₂ c d *
        eMixedOrliczNormSwap (powerYoung s₁) (powerYoung p₂) (partialDerivX2 f) ρν₁ ρw₂ := by
    have hf_int_box := integrableOn_of_lipschitzOn_box hab.le hcd.le hν₁ hν₂ hf
    have hfavg_it := rectAverage_eq_iterated hν₁ hν₂ hf_int_box
    let H : ℝ × ℝ → ℝ := fun q ↦
      f (q.2, q.1) - (ν₂.real (Icc c d))⁻¹ * ∫ y₂ in Icc c d, f (q.2, y₂) ∂ν₂
    let g : ℝ → ℝ := fun x₂ ↦ (ν₁.real (Icc a b))⁻¹ * ∫ y₁ in Icc a b, H (x₂, y₁) ∂ν₁
    have hH_cont : ContinuousOn H (boxSet c d a b) := by
      have h1 : ContinuousOn (fun q : ℝ × ℝ ↦ f (q.2, q.1)) (boxSet c d a b) :=
        hf.continuousOn.comp continuous_swap.continuousOn fun q hq ↦ by
          have hq' := mem_boxSet.1 hq
          exact mk_mem_boxSet hq'.2.2.1 hq'.2.2.2 hq'.1 hq'.2.1
      have h2 : ContinuousOn
          (fun q : ℝ × ℝ ↦ (ν₂.real (Icc c d))⁻¹ * ∫ y₂ in Icc c d, f (q.2, y₂) ∂ν₂)
          (boxSet c d a b) :=
        (partialAverageX2_continuousOn hcd.le hν₂ hf).comp continuousOn_snd fun _ hq ↦
          (mem_boxSet.1 hq).2.2
      exact h1.sub h2
    have hH_aem : AEStronglyMeasurable H (ρμ₂.prod ρν₁) :=
      aestronglyMeasurable_of_continuousOn_box hH_cont
    have hg_cont : ContinuousOn g (Icc c d) := by
      have h1 := partialAverageX1_continuousOn hab.le hν₁ hf
      have h2 : ContinuousOn
          (fun _ : ℝ ↦ (ν₁.real (Icc a b))⁻¹ *
            ∫ y₁ in Icc a b, ((ν₂.real (Icc c d))⁻¹ * ∫ y₂ in Icc c d, f (y₁, y₂) ∂ν₂) ∂ν₁)
          (Icc c d) := continuousOn_const
      refine (h1.sub h2).congr fun x₂ hx₂ ↦ ?_
      have h_avg2_int : IntegrableOn
          (fun y₁ ↦ (ν₂.real (Icc c d))⁻¹ * ∫ y₂ in Icc c d, f (y₁, y₂) ∂ν₂) (Icc a b) ν₁ := by
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (partialAverageX2_continuousOn hcd.le hν₂ hf)
        exact (integrable_const C).mono'
          (aestronglyMeasurable_of_continuousOn_Icc (partialAverageX2_continuousOn hcd.le hν₂ hf))
          ((ae_restrict_mem measurableSet_Icc).mono hC)
      rw [Pi.sub_apply]
      dsimp only [g, H]
      rw [integral_sub (integrableOn_fst_slice_of_lipschitzOn hab.le hν₁ hf hx₂) h_avg2_int,
        mul_sub]
    have hg_aem : AEStronglyMeasurable g ρμ₂ := aestronglyMeasurable_of_continuousOn_Icc hg_cont
    have hae_fg : (fun p : ℝ × ℝ ↦ fAvg1 p - favg) =ᵐ[ρμ₁.prod ρμ₂] fun p ↦ g p.2 := by
      have hmem : ∀ᵐ p ∂(ρμ₁.prod ρμ₂), p ∈ boxSet a b c d := by
        rw [prod_restrict_boxSet]
        exact ae_restrict_mem (measurableSet_boxSet a b c d)
      refine hmem.mono fun p hp ↦ ?_
      have hx₂ : p.2 ∈ Icc c d := (mem_boxSet.1 hp).2.2
      have h_avg2_int : IntegrableOn
          (fun y₁ ↦ (ν₂.real (Icc c d))⁻¹ * ∫ y₂ in Icc c d, f (y₁, y₂) ∂ν₂) (Icc a b) ν₁ := by
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (partialAverageX2_continuousOn hcd.le hν₂ hf)
        exact (integrable_const C).mono'
          (aestronglyMeasurable_of_continuousOn_Icc (partialAverageX2_continuousOn hcd.le hν₂ hf))
          ((ae_restrict_mem measurableSet_Icc).mono hC)
      dsimp only [fAvg1, favg, g, H]
      rw [hfavg_it, integral_sub (integrableOn_fst_slice_of_lipschitzOn hab.le hν₁ hf hx₂)
        h_avg2_int, mul_sub]
    rw [eLuxemburgNorm_congr_ae hae_fg]
    refine (box_eLuxemburgNorm_snd_only hΦ hsub hg_aem).2.trans ?_
    have hg_smul : g = (ν₁.real (Icc a b))⁻¹ • fun x₂ ↦ ∫ y₁, H (x₂, y₁) ∂ρν₁ := rfl
    rw [hg_smul, eLuxemburgNorm_const_smul hΦ.isYoungFunction]
    have hν₁_enorm : ‖(ν₁.real (Icc a b))⁻¹‖ₑ = (ν₁ (Icc a b))⁻¹ := by
      have hν₁_pos : 0 < ν₁.real (Icc a b) := ENNReal.toReal_pos hν₁0.ne' hν₁
      rw [Real.eNorm_eq_ofReal (inv_nonneg.2 hν₁_pos.le), ENNReal.ofReal_inv_of_pos hν₁_pos,
        measureReal_def, ENNReal.ofReal_toReal hν₁]
    rw [hν₁_enorm]
    have h_mink := generalized_minkowski_two_mul hΦ.isYoungFunction hH_aem
    have hC2_top : twoDimSufficiencyConst Φ μ₂ ν₂ w₂ p₂ c d ≠ ⊤ := by
      rw [twoDimSufficiencyConst_def]
      split_ifs
      · simpa using hK₂
      · exact ENNReal.mul_ne_top (poincareC0_lt_top hΦ).ne hK₂
    have h_int_y₁ :
        ∫⁻ y₁, eLuxemburgNorm Φ (fun x₂ ↦ H (x₂, y₁)) ρμ₂ ∂ρν₁ ≤
          twoDimSufficiencyConst Φ μ₂ ν₂ w₂ p₂ c d *
            ∫⁻ y₁ in Icc a b,
              eLpNorm (fun x₂ ↦ partialDerivX2 f (y₁, x₂)) (ENNReal.ofReal p₂) ρw₂ ∂ν₁ := by
      rw [← lintegral_const_mul' _ _ hC2_top]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y₁ hy₁
      have hlip_y₁ : LipschitzOnWith Klip (fun x₂ ↦ f (y₁, x₂)) (Icc c d) :=
        LipschitzOnWith.of_dist_le_mul fun x₂ hx₂ x₂' hx₂' ↦ by
          have hd := hf.dist_le_mul (y₁, x₂) (mk_mem_boxSet hy₁.1 hy₁.2 hx₂.1 hx₂.2)
            (y₁, x₂') (mk_mem_boxSet hy₁.1 hy₁.2 hx₂'.1 hx₂'.2)
          simpa [Prod.dist_eq] using hd
      have h1d := poincare_of_one_le_lipschitzOn hΦ hsub hp₂ hconv₂ hcd hμ₂ hν₂0 hν₂
        hw₂_meas hw₂_fin hK₂ hlip_y₁
      simpa only [H, twoDimSufficiencyConst_def, partialDerivX2_apply] using h1d
    have hpa2 := aestronglyMeasurable_partialDerivX2_of_lipschitzOn hab.le hcd hf ν₁ w₂
    have hφ_aem : AEMeasurable
        (fun y₁ ↦ eLpNorm (fun x₂ ↦ partialDerivX2 f (y₁, x₂)) (ENNReal.ofReal p₂) ρw₂) ρν₁ := by
      have h1 := aemeasurable_eLuxemburgNorm_prod_left
        (isYoungFunction_powerYoung hp₂) hpa2.prod_swap
      refine h1.congr ?_
      filter_upwards [hpa2.prod_swap.prodMk_right] with y₁ hy₁
      exact eLuxemburgNorm_powerYoung hp₂ hy₁
    have h_hold := lintegral_rpow_one_le_rpow_mul hs₁ hν₁ hφ_aem
    have h_swap_eq := repeated_norm_swap_lp_eq hs₁ hp₂ hpa2
    calc (youngInvENN Φ (μ₁ (Icc a b))⁻¹)⁻¹ *
          ((ν₁ (Icc a b))⁻¹ * eLuxemburgNorm Φ (fun x₂ ↦ ∫ y₁, H (x₂, y₁) ∂ρν₁) ρμ₂)
        ≤ (youngInvENN Φ (μ₁ (Icc a b))⁻¹)⁻¹ *
            ((ν₁ (Icc a b))⁻¹ *
              (2 * ∫⁻ y₁, eLuxemburgNorm Φ (fun x₂ ↦ H (x₂, y₁)) ρμ₂ ∂ρν₁)) := by
          gcongr
      _ ≤ (youngInvENN Φ (μ₁ (Icc a b))⁻¹)⁻¹ *
            ((ν₁ (Icc a b))⁻¹ *
              (2 * (twoDimSufficiencyConst Φ μ₂ ν₂ w₂ p₂ c d *
                ∫⁻ y₁ in Icc a b,
                  eLpNorm (fun x₂ ↦ partialDerivX2 f (y₁, x₂)) (ENNReal.ofReal p₂) ρw₂ ∂ν₁))) := by
          gcongr
      _ ≤ (youngInvENN Φ (μ₁ (Icc a b))⁻¹)⁻¹ *
            ((ν₁ (Icc a b))⁻¹ *
              (2 * (twoDimSufficiencyConst Φ μ₂ ν₂ w₂ p₂ c d *
                ((∫⁻ y₁ in Icc a b,
                    (eLpNorm (fun x₂ ↦ partialDerivX2 f (y₁, x₂)) (ENNReal.ofReal p₂) ρw₂) ^ s₁
                    ∂ν₁) ^ (1 / s₁) * (ν₁ (Icc a b)) ^ (1 - 1 / s₁))))) := by
          gcongr
      _ = twoDimSecondTermFactor Φ μ₁ ν₁ s₁ a b *
            twoDimSufficiencyConst Φ μ₂ ν₂ w₂ p₂ c d *
            eMixedOrliczNormSwap (powerYoung s₁) (powerYoung p₂) (partialDerivX2 f) ρν₁ ρw₂ := by
          rw [← h_swap_eq, twoDimSecondTermFactor_def, div_eq_mul_inv]
          set M := eMixedOrliczNormSwap (powerYoung s₁) (powerYoung p₂) (partialDerivX2 f) ρν₁ ρw₂
          have h_cancel := inv_mul_rpow_one_sub_one_div hs₁ hν₁0 hν₁ (s := M)
          calc (youngInvENN Φ (μ₁ (Icc a b))⁻¹)⁻¹ *
                ((ν₁ (Icc a b))⁻¹ *
                  (2 * (twoDimSufficiencyConst Φ μ₂ ν₂ w₂ p₂ c d *
                    (M * ν₁ (Icc a b) ^ (1 - 1 / s₁)))))
              = 2 * (youngInvENN Φ (μ₁ (Icc a b))⁻¹)⁻¹ *
                  twoDimSufficiencyConst Φ μ₂ ν₂ w₂ p₂ c d *
                  ((ν₁ (Icc a b))⁻¹ * (M * ν₁ (Icc a b) ^ (1 - 1 / s₁))) := by ring
            _ = 2 * (youngInvENN Φ (μ₁ (Icc a b))⁻¹)⁻¹ *
                  twoDimSufficiencyConst Φ μ₂ ν₂ w₂ p₂ c d *
                  ((ν₁ (Icc a b) ^ (1 / s₁))⁻¹ * M) := by rw [h_cancel]
            _ = 2 * (youngInvENN Φ (μ₁ (Icc a b))⁻¹)⁻¹ * (ν₁ (Icc a b) ^ (1 / s₁))⁻¹ *
                  twoDimSufficiencyConst Φ μ₂ ν₂ w₂ p₂ c d * M := by ring
  exact h_tri.trans (add_le_add hS hT)

/-- Predicate stating that `(C₁, C₂)` are admissible constants in the two-dimensional weighted
Orlicz–Poincaré inequality on `boxSet a b c d` for all functions `f : ℝ × ℝ → ℝ` Lipschitz on
`boxSet a b c d` (`main.tex:95-102`). -/
def HoldsTwoDimPoincare (Φ : ℝ≥0 → ℝ≥0∞) (μ₁ μ₂ ν₁ ν₂ : Measure ℝ) (w₁ w₂ : ℝ → ℝ≥0∞)
    (p₁ p₂ s₁ a b c d : ℝ) (C₁ C₂ : ℝ≥0∞) : Prop :=
  ∀ (Klip : ℝ≥0) (f : ℝ × ℝ → ℝ), LipschitzOnWith Klip f (boxSet a b c d) →
    eLuxemburgNorm Φ (fun p : ℝ × ℝ ↦ f p - rectAverage ν₁ ν₂ a b c d f)
        ((μ₁.restrict (Icc a b)).prod (μ₂.restrict (Icc c d))) ≤
      C₁ * eMixedOrliczNorm (powerYoung p₁) Φ (partialDerivX1 f)
          ((volume.restrict (Ioo a b)).withDensity w₁) (μ₂.restrict (Icc c d)) +
      twoDimSecondTermFactor Φ μ₁ ν₁ s₁ a b * C₂ *
        eMixedOrliczNormSwap (powerYoung s₁) (powerYoung p₂) (partialDerivX2 f)
          (ν₁.restrict (Icc a b)) ((volume.restrict (Ioo c d)).withDensity w₂)

/-- Definitional unfolding of `Papers.«arxiv-2409.19102».HoldsTwoDimPoincare`. -/
theorem holdsTwoDimPoincare_def (Φ : ℝ≥0 → ℝ≥0∞) (μ₁ μ₂ ν₁ ν₂ : Measure ℝ) (w₁ w₂ : ℝ → ℝ≥0∞)
    (p₁ p₂ s₁ a b c d : ℝ) (C₁ C₂ : ℝ≥0∞) :
    HoldsTwoDimPoincare Φ μ₁ μ₂ ν₁ ν₂ w₁ w₂ p₁ p₂ s₁ a b c d C₁ C₂ ↔
      ∀ (Klip : ℝ≥0) (f : ℝ × ℝ → ℝ), LipschitzOnWith Klip f (boxSet a b c d) →
        eLuxemburgNorm Φ (fun p : ℝ × ℝ ↦ f p - rectAverage ν₁ ν₂ a b c d f)
            ((μ₁.restrict (Icc a b)).prod (μ₂.restrict (Icc c d))) ≤
          C₁ * eMixedOrliczNorm (powerYoung p₁) Φ (partialDerivX1 f)
              ((volume.restrict (Ioo a b)).withDensity w₁) (μ₂.restrict (Icc c d)) +
          twoDimSecondTermFactor Φ μ₁ ν₁ s₁ a b * C₂ *
            eMixedOrliczNormSwap (powerYoung s₁) (powerYoung p₂) (partialDerivX2 f)
              (ν₁.restrict (Icc a b)) ((volume.restrict (Ioo c d)).withDensity w₂) :=
  Iff.rfl

/-- Predicate stating that `(C₁, C₂)` satisfy Equation (1) (`\label{eqn:sufficiencythm}`,
`main.tex:114-126`) with the printed prefactor `twoDimSecondTermFactorPrinted` (`ν₁(I)^{s₁}`). -/
def HoldsTwoDimPoincarePrinted (Φ : ℝ≥0 → ℝ≥0∞) (μ₁ μ₂ ν₁ ν₂ : Measure ℝ) (w₁ w₂ : ℝ → ℝ≥0∞)
    (p₁ p₂ s₁ a b c d : ℝ) (C₁ C₂ : ℝ≥0∞) : Prop :=
  ∀ (Klip : ℝ≥0) (f : ℝ × ℝ → ℝ), LipschitzOnWith Klip f (boxSet a b c d) →
    eLuxemburgNorm Φ (fun p : ℝ × ℝ ↦ f p - rectAverage ν₁ ν₂ a b c d f)
        ((μ₁.restrict (Icc a b)).prod (μ₂.restrict (Icc c d))) ≤
      C₁ * eMixedOrliczNorm (powerYoung p₁) Φ (partialDerivX1 f)
          ((volume.restrict (Ioo a b)).withDensity w₁) (μ₂.restrict (Icc c d)) +
      twoDimSecondTermFactorPrinted Φ μ₁ ν₁ s₁ a b * C₂ *
        eMixedOrliczNormSwap (powerYoung s₁) (powerYoung p₂) (partialDerivX2 f)
          (ν₁.restrict (Icc a b)) ((volume.restrict (Ioo c d)).withDensity w₂)

/-- Definitional unfolding of `Papers.«arxiv-2409.19102».HoldsTwoDimPoincarePrinted`. -/
theorem holdsTwoDimPoincarePrinted_def (Φ : ℝ≥0 → ℝ≥0∞) (μ₁ μ₂ ν₁ ν₂ : Measure ℝ)
    (w₁ w₂ : ℝ → ℝ≥0∞) (p₁ p₂ s₁ a b c d : ℝ) (C₁ C₂ : ℝ≥0∞) :
    HoldsTwoDimPoincarePrinted Φ μ₁ μ₂ ν₁ ν₂ w₁ w₂ p₁ p₂ s₁ a b c d C₁ C₂ ↔
      ∀ (Klip : ℝ≥0) (f : ℝ × ℝ → ℝ), LipschitzOnWith Klip f (boxSet a b c d) →
        eLuxemburgNorm Φ (fun p : ℝ × ℝ ↦ f p - rectAverage ν₁ ν₂ a b c d f)
            ((μ₁.restrict (Icc a b)).prod (μ₂.restrict (Icc c d))) ≤
          C₁ * eMixedOrliczNorm (powerYoung p₁) Φ (partialDerivX1 f)
              ((volume.restrict (Ioo a b)).withDensity w₁) (μ₂.restrict (Icc c d)) +
          twoDimSecondTermFactorPrinted Φ μ₁ ν₁ s₁ a b * C₂ *
            eMixedOrliczNormSwap (powerYoung s₁) (powerYoung p₂) (partialDerivX2 f)
              (ν₁.restrict (Icc a b)) ((volume.restrict (Ioo c d)).withDensity w₂) :=
  Iff.rfl

/-- When `0 < ν₁(I) < ∞`, Equation (1) with the printed factor `twoDimSecondTermFactorPrinted`
implies `HoldsTwoDimPoincare` with rescaled finite second constant
`C₂ * (ν₁(I)^{1/s₁} / ν₁(I)^{s₁})`. -/
theorem holdsTwoDimPoincare_of_printed {Φ : ℝ≥0 → ℝ≥0∞} {μ₁ μ₂ ν₁ ν₂ : Measure ℝ}
    {w₁ w₂ : ℝ → ℝ≥0∞} {p₁ p₂ s₁ a b c d : ℝ} {C₁ C₂ : ℝ≥0∞}
    (hs₁ : 1 ≤ s₁) (hν₁0 : 0 < ν₁ (Icc a b)) (hν₁ : ν₁ (Icc a b) ≠ ⊤)
    (h2d : HoldsTwoDimPoincarePrinted Φ μ₁ μ₂ ν₁ ν₂ w₁ w₂ p₁ p₂ s₁ a b c d C₁ C₂) :
    HoldsTwoDimPoincare Φ μ₁ μ₂ ν₁ ν₂ w₁ w₂ p₁ p₂ s₁ a b c d C₁
      (C₂ * ((ν₁ (Icc a b)) ^ (1 / s₁) / (ν₁ (Icc a b)) ^ s₁)) := by
  intro Klip f hf
  have hs₁_pos : 0 < s₁ := zero_lt_one.trans_le hs₁
  have hA0 : (ν₁ (Icc a b)) ^ (1 / s₁) ≠ 0 := (ENNReal.rpow_pos hν₁0 hν₁).ne'
  have hAtop : (ν₁ (Icc a b)) ^ (1 / s₁) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hν₁
  have hB0 : (ν₁ (Icc a b)) ^ s₁ ≠ 0 := (ENNReal.rpow_pos hν₁0 hν₁).ne'
  have hBtop : (ν₁ (Icc a b)) ^ s₁ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hs₁_pos.le hν₁
  have hfac :
      twoDimSecondTermFactor Φ μ₁ ν₁ s₁ a b *
          (C₂ * ((ν₁ (Icc a b)) ^ (1 / s₁) / (ν₁ (Icc a b)) ^ s₁)) =
        twoDimSecondTermFactorPrinted Φ μ₁ ν₁ s₁ a b * C₂ := by
    rw [twoDimSecondTermFactor_def, twoDimSecondTermFactorPrinted_def]
    set P := 2 * (youngInvENN Φ (μ₁ (Icc a b))⁻¹)⁻¹
    set A := (ν₁ (Icc a b)) ^ (1 / s₁)
    set B := (ν₁ (Icc a b)) ^ s₁
    calc (P / A) * (C₂ * (A / B))
        = (P * A⁻¹) * (C₂ * (A * B⁻¹)) := by simp only [div_eq_mul_inv]
      _ = (P * (A⁻¹ * A)) * (C₂ * B⁻¹) := by ring
      _ = P * (C₂ * B⁻¹) := by rw [ENNReal.inv_mul_cancel hA0 hAtop, mul_one]
      _ = (P / B) * C₂ := by simp only [div_eq_mul_inv]; ring
  simpa only [hfac] using h2d Klip f hf

/-- **Optimal constant bound for `C₁` (`main.tex:102-109`)**: under the sufficiency hypotheses, the
infimum of admissible constants `C₁` is at most `twoDimSufficiencyConst Φ μ₁ ν₁ w₁ p₁ a b` (note
that `main.tex:105` claims equality at `p₁ = 1`, which can fail; see `Errata.lean`). -/
theorem two_dim_bestConst1_le {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ)
    (hsub : IsSubmultiplicativeYoung Φ)
    {μ₁ μ₂ ν₁ ν₂ : Measure ℝ} [SFinite μ₁] [SFinite μ₂] [SFinite ν₁] [SFinite ν₂]
    {w₁ w₂ : ℝ → ℝ≥0∞} {p₁ p₂ s₁ a b c d : ℝ}
    (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hs₁ : 1 ≤ s₁)
    (hconv₁ : ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ (Φ (Real.toNNReal (t ^ (1 / p₁)))).toReal))
    (hconv₂ : ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ (Φ (Real.toNNReal (t ^ (1 / p₂)))).toReal))
    (hab : a < b) (hcd : c < d)
    (hμ₁ : μ₁ (Icc a b) ≠ ⊤) (hμ₂ : μ₂ (Icc c d) ≠ ⊤)
    (hν₁0 : 0 < ν₁ (Icc a b)) (hν₁ : ν₁ (Icc a b) ≠ ⊤)
    (hν₂0 : 0 < ν₂ (Icc c d)) (hν₂ : ν₂ (Icc c d) ≠ ⊤)
    (hw₁_meas : AEMeasurable w₁ (volume.restrict (Ioo a b)))
    (hw₁_fin : ∀ᵐ x₁ ∂volume.restrict (Ioo a b), w₁ x₁ ≠ ⊤)
    (hw₂_meas : AEMeasurable w₂ (volume.restrict (Ioo c d)))
    (hw₂_fin : ∀ᵐ x₂ ∂volume.restrict (Ioo c d), w₂ x₂ ≠ ⊤)
    (hK₁ : poincareConst Φ μ₁ ν₁ w₁ p₁ a b ≠ ⊤)
    (hK₂ : poincareConst Φ μ₂ ν₂ w₂ p₂ c d ≠ ⊤) :
    sInf {C₁ : ℝ≥0∞ | ∃ C₂, HoldsTwoDimPoincare Φ μ₁ μ₂ ν₁ ν₂ w₁ w₂ p₁ p₂ s₁ a b c d C₁ C₂} ≤
      twoDimSufficiencyConst Φ μ₁ ν₁ w₁ p₁ a b :=
  sInf_le ⟨twoDimSufficiencyConst Φ μ₂ ν₂ w₂ p₂ c d, fun _ _ hf ↦
    two_dim_sufficiency hΦ hsub hp₁ hp₂ hs₁ hconv₁ hconv₂ hab hcd hμ₁ hμ₂ hν₁0 hν₁ hν₂0 hν₂
      hw₁_meas hw₁_fin hw₂_meas hw₂_fin hK₁ hK₂ hf⟩

/-- **Optimal constant bound for `C₂` (`main.tex:102-109`)**: under the sufficiency hypotheses, the
infimum of admissible constants `C₂` is at most `twoDimSufficiencyConst Φ μ₂ ν₂ w₂ p₂ c d` (note
that `main.tex:105` claims equality at `p₂ = 1`, which can fail; see `Errata.lean`). -/
theorem two_dim_bestConst2_le {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ)
    (hsub : IsSubmultiplicativeYoung Φ)
    {μ₁ μ₂ ν₁ ν₂ : Measure ℝ} [SFinite μ₁] [SFinite μ₂] [SFinite ν₁] [SFinite ν₂]
    {w₁ w₂ : ℝ → ℝ≥0∞} {p₁ p₂ s₁ a b c d : ℝ}
    (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hs₁ : 1 ≤ s₁)
    (hconv₁ : ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ (Φ (Real.toNNReal (t ^ (1 / p₁)))).toReal))
    (hconv₂ : ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ (Φ (Real.toNNReal (t ^ (1 / p₂)))).toReal))
    (hab : a < b) (hcd : c < d)
    (hμ₁ : μ₁ (Icc a b) ≠ ⊤) (hμ₂ : μ₂ (Icc c d) ≠ ⊤)
    (hν₁0 : 0 < ν₁ (Icc a b)) (hν₁ : ν₁ (Icc a b) ≠ ⊤)
    (hν₂0 : 0 < ν₂ (Icc c d)) (hν₂ : ν₂ (Icc c d) ≠ ⊤)
    (hw₁_meas : AEMeasurable w₁ (volume.restrict (Ioo a b)))
    (hw₁_fin : ∀ᵐ x₁ ∂volume.restrict (Ioo a b), w₁ x₁ ≠ ⊤)
    (hw₂_meas : AEMeasurable w₂ (volume.restrict (Ioo c d)))
    (hw₂_fin : ∀ᵐ x₂ ∂volume.restrict (Ioo c d), w₂ x₂ ≠ ⊤)
    (hK₁ : poincareConst Φ μ₁ ν₁ w₁ p₁ a b ≠ ⊤)
    (hK₂ : poincareConst Φ μ₂ ν₂ w₂ p₂ c d ≠ ⊤) :
    sInf {C₂ : ℝ≥0∞ | ∃ C₁, HoldsTwoDimPoincare Φ μ₁ μ₂ ν₁ ν₂ w₁ w₂ p₁ p₂ s₁ a b c d C₁ C₂} ≤
      twoDimSufficiencyConst Φ μ₂ ν₂ w₂ p₂ c d :=
  sInf_le ⟨twoDimSufficiencyConst Φ μ₁ ν₁ w₁ p₁ a b, fun _ _ hf ↦
    two_dim_sufficiency hΦ hsub hp₁ hp₂ hs₁ hconv₁ hconv₂ hab hcd hμ₁ hμ₂ hν₁0 hν₁ hν₂0 hν₂
      hw₁_meas hw₁_fin hw₂_meas hw₂_fin hK₁ hK₂ hf⟩

end Sufficiency

section Necessity

private lemma min_one_mul_eLuxemburgNorm_le_prod_snd {μ ν : Measure ℝ} [SFinite μ] [SFinite ν]
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) (hμ_fin : μ univ ≠ ⊤)
    {g : ℝ → ℝ} (hg : AEStronglyMeasurable g ν) :
    min 1 (μ univ) * eLuxemburgNorm Φ g ν ≤
      eLuxemburgNorm Φ (fun p : ℝ × ℝ ↦ g p.2) (μ.prod ν) := by
  rcases eq_or_ne (μ univ) 0 with hμ0 | hμ0
  · simp [hμ0]
  let m : ℝ≥0 := min 1 (μ univ).toNNReal
  have hm0 : 0 < m := lt_min zero_lt_one (ENNReal.toNNReal_pos hμ0 hμ_fin)
  have hm1 : m ≤ 1 := min_le_left _ _
  have hm_eq : (m : ℝ≥0∞) = min 1 (μ univ) := by
    rw [ENNReal.coe_min, ENNReal.coe_one, ENNReal.coe_toNNReal hμ_fin]
  rw [← hm_eq]
  nth_rw 2 [eLuxemburgNorm_def]
  refine le_iInf₂ fun c hc ↦ le_iInf fun hint ↦ ?_
  have hprod_meas : AEMeasurable (fun p : ℝ × ℝ ↦ Φ (‖g p.2‖₊ / c)) (μ.prod ν) :=
    hΦ.measurable.comp_aemeasurable (hg.comp_snd.nnNorm.aemeasurable.div_const c)
  have hm : AEMeasurable (fun y ↦ Φ (‖g y‖₊ / c)) ν :=
    hΦ.measurable.comp_aemeasurable (hg.nnNorm.aemeasurable.div_const c)
  rw [lintegral_prod_symm _ hprod_meas] at hint
  have hinner : (fun y ↦ ∫⁻ _ : ℝ, Φ (‖g y‖₊ / c) ∂μ) = fun y ↦ Φ (‖g y‖₊ / c) * μ univ := by
    ext y; rw [lintegral_const]
  rw [hinner, lintegral_mul_const'' (μ univ) hm] at hint
  have hint_div : ∫⁻ y, Φ (‖g y‖₊ / c) ∂ν ≤ (μ univ)⁻¹ := by
    rwa [← one_div, ENNReal.le_div_iff_mul_le (Or.inl hμ0) (Or.inl hμ_fin)]
  have hle_div : eLuxemburgNorm Φ g ν ≤ ((c / m : ℝ≥0) : ℝ≥0∞) := by
    rw [eLuxemburgNorm_le_coe_iff hΦ hg (div_pos hc hm0)]
    have hpt : ∀ y, Φ (‖g y‖₊ / (c / m)) ≤ (m : ℝ≥0∞) * Φ (‖g y‖₊ / c) := fun y ↦ by
      rw [show ‖g y‖₊ / (c / m) = m * (‖g y‖₊ / c) by
        rw [div_div_eq_mul_div, mul_comm _ m, mul_div_assoc]]
      exact hΦ.map_mul_le hm1 (‖g y‖₊ / c)
    calc ∫⁻ y, Φ (‖g y‖₊ / (c / m)) ∂ν
        ≤ ∫⁻ y, (m : ℝ≥0∞) * Φ (‖g y‖₊ / c) ∂ν := lintegral_mono hpt
      _ = (m : ℝ≥0∞) * ∫⁻ y, Φ (‖g y‖₊ / c) ∂ν := lintegral_const_mul'' _ hm
      _ ≤ μ univ * (μ univ)⁻¹ :=
          mul_le_mul' (hm_eq.trans_le (min_le_right _ _)) hint_div
      _ = 1 := ENNReal.mul_inv_cancel hμ0 hμ_fin
  calc (m : ℝ≥0∞) * eLuxemburgNorm Φ g ν
      ≤ (m : ℝ≥0∞) * ((c / m : ℝ≥0) : ℝ≥0∞) := mul_le_mul_of_nonneg_left hle_div zero_le
    _ = (c : ℝ≥0∞) := by rw [← ENNReal.coe_mul, mul_div_cancel₀ _ hm0.ne']

private lemma min_one_mul_eLuxemburgNorm_le_prod_fst {μ ν : Measure ℝ} [SFinite μ] [SFinite ν]
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) (hν_fin : ν univ ≠ ⊤)
    {g : ℝ → ℝ} (hg : AEStronglyMeasurable g μ) :
    min 1 (ν univ) * eLuxemburgNorm Φ g μ ≤
      eLuxemburgNorm Φ (fun p : ℝ × ℝ ↦ g p.1) (μ.prod ν) := by
  rw [← eLuxemburgNorm_comp_measurePreserving Measure.measurePreserving_swap hΦ hg.comp_fst]
  exact min_one_mul_eLuxemburgNorm_le_prod_snd hΦ hν_fin hg

private lemma oneDimPoincare_snd_of_twoDim {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ)
    {μ₁ μ₂ ν₁ ν₂ : Measure ℝ} [SFinite μ₁] [SFinite μ₂] [SFinite ν₁] [SFinite ν₂]
    {w₁ w₂ : ℝ → ℝ≥0∞} {p₁ p₂ s₁ a b c d : ℝ}
    (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hs₁ : 1 ≤ s₁)
    (hcd : c ≤ d)
    (hμ₁0 : 0 < μ₁ (Icc a b)) (hμ₁ : μ₁ (Icc a b) ≠ ⊤)
    (hν₁0 : 0 < ν₁ (Icc a b)) (hν₁ : ν₁ (Icc a b) ≠ ⊤) (hν₂ : ν₂ (Icc c d) ≠ ⊤)
    {C₁ C₂ : ℝ≥0∞} (hC₂ : C₂ ≠ ⊤)
    (h2d : HoldsTwoDimPoincare Φ μ₁ μ₂ ν₁ ν₂ w₁ w₂ p₁ p₂ s₁ a b c d C₁ C₂) :
    ∃ C'₂ : ℝ≥0∞, C'₂ ≠ ⊤ ∧
      ∀ (K : ℝ≥0) (g : ℝ → ℝ), LipschitzWith K g →
        eLuxemburgNorm Φ (fun y₂ ↦ g y₂ - (ν₂.real (Icc c d))⁻¹ * ∫ z in Icc c d, g z ∂ν₂)
          (μ₂.restrict (Icc c d)) ≤
          C'₂ * eLpNorm (deriv g) (ENNReal.ofReal p₂)
            ((volume.restrict (Ioo c d)).withDensity w₂) := by
  let m₁ : ℝ≥0∞ := min 1 (μ₁ (Icc a b))
  have hm₁0 : m₁ ≠ 0 := (lt_min zero_lt_one hμ₁0).ne'
  have hm₁_top : m₁ ≠ ⊤ := ((min_le_left _ _).trans_lt ENNReal.one_lt_top).ne
  let C'₂ : ℝ≥0∞ := m₁⁻¹ * (2 * (youngInvENN Φ (μ₁ (Icc a b))⁻¹)⁻¹ * C₂)
  have hC'₂ : C'₂ ≠ ⊤ := by
    have h2 : (youngInvENN Φ (μ₁ (Icc a b))⁻¹)⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.2
        (hΦ.youngInvENN_pos (pos_iff_ne_zero.2 (ENNReal.inv_ne_zero.2 hμ₁))).ne'
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hm₁0)
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top h2) hC₂)
  refine ⟨C'₂, hC'₂, fun K g hg ↦ ?_⟩
  let f : ℝ × ℝ → ℝ := fun p ↦ g p.2
  have hf_lip : LipschitzWith K f := by
    change LipschitzWith K (g ∘ Prod.snd)
    simpa only [mul_one] using hg.comp LipschitzWith.prod_snd
  have hg_int : IntegrableOn g (Icc c d) ν₂ :=
    integrableOn_snd_slice_of_lipschitzOn hcd hν₂
      hf_lip.lipschitzOnWith (y₁ := a) ⟨le_rfl, le_rfl⟩
  have havg : rectAverage ν₁ ν₂ a b c d f =
      (ν₂.real (Icc c d))⁻¹ * ∫ y₂ in Icc c d, g y₂ ∂ν₂ :=
    rectAverage_snd_only hν₁0 hν₁ hν₂ hg_int
  have hdx1 : partialDerivX1 f = 0 := funext fun p ↦ partialDerivX1_snd_only g p
  have hdx2 : partialDerivX2 f = fun p ↦ deriv g p.2 := funext fun p ↦ partialDerivX2_apply f p
  have h2d_f := h2d K f hf_lip.lipschitzOnWith
  rw [havg, hdx1, eMixedOrliczNorm_zero (isYoungFunction_powerYoung hp₁).map_zero
      hΦ.isYoungFunction.map_zero ((volume.restrict (Ioo a b)).withDensity w₁)
      (μ₂.restrict (Icc c d)), mul_zero, zero_add, hdx2] at h2d_f
  have hμ₁_res : (μ₁.restrict (Icc a b)) univ ≠ ⊤ := by
    rwa [Measure.restrict_apply_univ]
  have hlo := min_one_mul_eLuxemburgNorm_le_prod_snd
    (μ := μ₁.restrict (Icc a b)) (ν := μ₂.restrict (Icc c d)) hΦ.isYoungFunction hμ₁_res
    (g := fun y₂ ↦ g y₂ - (ν₂.real (Icc c d))⁻¹ * ∫ z in Icc c d, g z ∂ν₂)
    (hg.continuous.sub continuous_const).aestronglyMeasurable
  rw [Measure.restrict_apply_univ] at hlo
  let ρw₂ := (volume.restrict (Ioo c d)).withDensity w₂
  have hab : a ≤ b := by
    by_contra h
    rw [not_le] at h
    simp [Icc_eq_empty_of_lt h] at hν₁0
  have hpa2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ deriv g p.2)
      ((ν₁.restrict (Icc a b)).prod ρw₂) := by
    rcases eq_or_lt_of_le hcd with rfl | hcd_lt
    · simp [ρw₂]
    · rw [← hdx2]
      exact aestronglyMeasurable_partialDerivX2_of_lipschitzOn hab hcd_lt
        hf_lip.lipschitzOnWith ν₁ w₂
  have h_norm2 : eMixedOrliczNormSwap (powerYoung s₁) (powerYoung p₂)
      (fun p : ℝ × ℝ ↦ deriv g p.2) (ν₁.restrict (Icc a b)) ρw₂ =
      (ν₁ (Icc a b)) ^ (1 / s₁) * eLpNorm (deriv g) (ENNReal.ofReal p₂) ρw₂ := by
    rw [repeated_norm_swap_lp_eq hs₁ hp₂ hpa2]
    dsimp only
    rw [lintegral_const, Measure.restrict_apply_univ,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel (zero_lt_one.trans_le hs₁).ne', ENNReal.rpow_one, mul_comm]
  rw [h_norm2] at h2d_f
  have h_pref : twoDimSecondTermFactor Φ μ₁ ν₁ s₁ a b * C₂ *
      ((ν₁ (Icc a b)) ^ (1 / s₁) * eLpNorm (deriv g) (ENNReal.ofReal p₂) ρw₂) =
      2 * (youngInvENN Φ (μ₁ (Icc a b))⁻¹)⁻¹ * C₂ *
        eLpNorm (deriv g) (ENNReal.ofReal p₂) ρw₂ := by
    rw [twoDimSecondTermFactor_def]
    have hpow_ne0 : (ν₁ (Icc a b)) ^ (1 / s₁) ≠ 0 :=
      (ENNReal.rpow_pos hν₁0 hν₁).ne'
    have hpow_top : (ν₁ (Icc a b)) ^ (1 / s₁) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) hν₁
    calc (2 * (youngInvENN Φ (μ₁ (Icc a b))⁻¹)⁻¹ / (ν₁ (Icc a b)) ^ (1 / s₁)) * C₂ *
          ((ν₁ (Icc a b)) ^ (1 / s₁) * eLpNorm (deriv g) (ENNReal.ofReal p₂) ρw₂)
        = ((2 * (youngInvENN Φ (μ₁ (Icc a b))⁻¹)⁻¹ / (ν₁ (Icc a b)) ^ (1 / s₁)) *
            (ν₁ (Icc a b)) ^ (1 / s₁)) * (C₂ * eLpNorm (deriv g) (ENNReal.ofReal p₂) ρw₂) := by
          ring
      _ = (2 * (youngInvENN Φ (μ₁ (Icc a b))⁻¹)⁻¹) *
            (C₂ * eLpNorm (deriv g) (ENNReal.ofReal p₂) ρw₂) := by
          rw [ENNReal.div_mul_cancel hpow_ne0 hpow_top]
      _ = 2 * (youngInvENN Φ (μ₁ (Icc a b))⁻¹)⁻¹ * C₂ *
            eLpNorm (deriv g) (ENNReal.ofReal p₂) ρw₂ := by ring
  rw [h_pref] at h2d_f
  rw [← ENNReal.mul_le_mul_iff_right hm₁0 hm₁_top]
  calc m₁ * eLuxemburgNorm Φ (fun y₂ ↦ g y₂ - (ν₂.real (Icc c d))⁻¹ * ∫ z in Icc c d, g z ∂ν₂)
          (μ₂.restrict (Icc c d))
      ≤ eLuxemburgNorm Φ (fun p : ℝ × ℝ ↦ g p.2 - (ν₂.real (Icc c d))⁻¹ * ∫ z in Icc c d, g z ∂ν₂)
          ((μ₁.restrict (Icc a b)).prod (μ₂.restrict (Icc c d))) := hlo
    _ ≤ 2 * (youngInvENN Φ (μ₁ (Icc a b))⁻¹)⁻¹ * C₂ *
          eLpNorm (deriv g) (ENNReal.ofReal p₂) ρw₂ := h2d_f
    _ = m₁ * (C'₂ * eLpNorm (deriv g) (ENNReal.ofReal p₂) ρw₂) := by
          dsimp only [C'₂]
          rw [← mul_assoc m₁, ← mul_assoc m₁, ENNReal.mul_inv_cancel hm₁0 hm₁_top, one_mul]

private lemma oneDimPoincare_fst_of_twoDim {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ)
    {μ₁ μ₂ ν₁ ν₂ : Measure ℝ} [SFinite μ₁] [SFinite μ₂] [SFinite ν₁] [SFinite ν₂]
    {w₁ w₂ : ℝ → ℝ≥0∞} {p₁ p₂ s₁ a b c d : ℝ}
    (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hs₁ : 1 ≤ s₁) (hab : a ≤ b)
    (hμ₂0 : 0 < μ₂ (Icc c d)) (hμ₂ : μ₂ (Icc c d) ≠ ⊤)
    (hν₁ : ν₁ (Icc a b) ≠ ⊤) (hν₂0 : 0 < ν₂ (Icc c d)) (hν₂ : ν₂ (Icc c d) ≠ ⊤)
    {C₁ C₂ : ℝ≥0∞} (hC₁ : C₁ ≠ ⊤)
    (h2d : HoldsTwoDimPoincare Φ μ₁ μ₂ ν₁ ν₂ w₁ w₂ p₁ p₂ s₁ a b c d C₁ C₂) :
    ∃ C'₁ : ℝ≥0∞, C'₁ ≠ ⊤ ∧
      ∀ (K : ℝ≥0) (g : ℝ → ℝ), LipschitzWith K g →
        eLuxemburgNorm Φ (fun y₁ ↦ g y₁ - (ν₁.real (Icc a b))⁻¹ * ∫ z in Icc a b, g z ∂ν₁)
          (μ₁.restrict (Icc a b)) ≤
          C'₁ * eLpNorm (deriv g) (ENNReal.ofReal p₁)
            ((volume.restrict (Ioo a b)).withDensity w₁) := by
  let m₂ : ℝ≥0∞ := min 1 (μ₂ (Icc c d))
  have hm₂0 : m₂ ≠ 0 := (lt_min zero_lt_one hμ₂0).ne'
  have hm₂_top : m₂ ≠ ⊤ := ((min_le_left _ _).trans_lt ENNReal.one_lt_top).ne
  let C'₁ : ℝ≥0∞ := m₂⁻¹ * (C₁ * (youngInvENN Φ (μ₂ (Icc c d))⁻¹)⁻¹)
  have hC'₁ : C'₁ ≠ ⊤ := by
    have h2 : (youngInvENN Φ (μ₂ (Icc c d))⁻¹)⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.2
        (hΦ.youngInvENN_pos (pos_iff_ne_zero.2 (ENNReal.inv_ne_zero.2 hμ₂))).ne'
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hm₂0) (ENNReal.mul_ne_top hC₁ h2)
  refine ⟨C'₁, hC'₁, fun K g hg ↦ ?_⟩
  let f : ℝ × ℝ → ℝ := fun p ↦ g p.1
  have hf_lip : LipschitzWith K f := by
    change LipschitzWith K (g ∘ Prod.fst)
    simpa only [mul_one] using hg.comp LipschitzWith.prod_fst
  have hg_int : IntegrableOn g (Icc a b) ν₁ :=
    integrableOn_fst_slice_of_lipschitzOn hab hν₁
      hf_lip.lipschitzOnWith (x₂ := c) ⟨le_rfl, le_rfl⟩
  have havg : rectAverage ν₁ ν₂ a b c d f =
      (ν₁.real (Icc a b))⁻¹ * ∫ y₁ in Icc a b, g y₁ ∂ν₁ :=
    rectAverage_fst_only hν₁ hν₂0 hν₂ hg_int
  have hdx2 : partialDerivX2 f = 0 := funext fun p ↦ partialDerivX2_fst_only g p
  have hdx1 : partialDerivX1 f = fun p ↦ deriv g p.1 := funext fun p ↦ partialDerivX1_apply f p
  have h2d_f := h2d K f hf_lip.lipschitzOnWith
  rw [havg, hdx2, eMixedOrliczNormSwap_zero (isYoungFunction_powerYoung hs₁).map_zero
      (isYoungFunction_powerYoung hp₂).map_zero (ν₁.restrict (Icc a b))
      ((volume.restrict (Ioo c d)).withDensity w₂), mul_zero, add_zero, hdx1] at h2d_f
  have hμ₂_res : (μ₂.restrict (Icc c d)) univ ≠ ⊤ := by
    rwa [Measure.restrict_apply_univ]
  have hlo := min_one_mul_eLuxemburgNorm_le_prod_fst
    (μ := μ₁.restrict (Icc a b)) (ν := μ₂.restrict (Icc c d)) hΦ.isYoungFunction hμ₂_res
    (g := fun y₁ ↦ g y₁ - (ν₁.real (Icc a b))⁻¹ * ∫ z in Icc a b, g z ∂ν₁)
    (hg.continuous.sub continuous_const).aestronglyMeasurable
  rw [Measure.restrict_apply_univ] at hlo
  let ρw₁ := (volume.restrict (Ioo a b)).withDensity w₁
  have hcd : c ≤ d := by
    by_contra h
    rw [not_le] at h
    simp [Icc_eq_empty_of_lt h] at hν₂0
  have hpa1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ deriv g p.1)
      (ρw₁.prod (μ₂.restrict (Icc c d))) := by
    rcases eq_or_lt_of_le hab with rfl | hab_lt
    · simp [ρw₁]
    · rw [← hdx1]
      exact aestronglyMeasurable_partialDerivX1_of_lipschitzOn hab_lt hcd
        hf_lip.lipschitzOnWith w₁ μ₂
  have h_norm1 : eMixedOrliczNorm (powerYoung p₁) Φ
      (fun p : ℝ × ℝ ↦ deriv g p.1) ρw₁ (μ₂.restrict (Icc c d)) =
      (youngInvENN Φ (μ₂ (Icc c d))⁻¹)⁻¹ * eLpNorm (deriv g) (ENNReal.ofReal p₁) ρw₁ := by
    rw [repeated_norm_lp_phi_eq hp₁ Φ hpa1]
    have hconst : (fun _ : ℝ ↦ eLpNorm (deriv g) (ENNReal.ofReal p₁) ρw₁) =
        fun _ : ℝ ↦ eLpNorm (deriv g) (ENNReal.ofReal p₁) ρw₁ * ‖(1 : ℝ)‖ₑ := by
      ext _; simp
    rw [hconst, eLuxemburgNormENN_const_mul hΦ.isYoungFunction _ aemeasurable_const,
      eLuxemburgNormENN_enorm_eq, eLuxemburgNorm_const_one hΦ, Measure.restrict_apply_univ,
      mul_comm]
  rw [h_norm1] at h2d_f
  rw [← ENNReal.mul_le_mul_iff_right hm₂0 hm₂_top]
  calc m₂ * eLuxemburgNorm Φ (fun y₁ ↦ g y₁ - (ν₁.real (Icc a b))⁻¹ * ∫ z in Icc a b, g z ∂ν₁)
          (μ₁.restrict (Icc a b))
      ≤ eLuxemburgNorm Φ (fun p : ℝ × ℝ ↦ g p.1 - (ν₁.real (Icc a b))⁻¹ * ∫ z in Icc a b, g z ∂ν₁)
          ((μ₁.restrict (Icc a b)).prod (μ₂.restrict (Icc c d))) := hlo
    _ ≤ C₁ * ((youngInvENN Φ (μ₂ (Icc c d))⁻¹)⁻¹ *
          eLpNorm (deriv g) (ENNReal.ofReal p₁) ρw₁) := h2d_f
    _ = m₂ * (C'₁ * eLpNorm (deriv g) (ENNReal.ofReal p₁) ρw₁) := by
          dsimp only [C'₁]
          rw [← mul_assoc m₂, ← mul_assoc m₂, ENNReal.mul_inv_cancel hm₂0 hm₂_top, one_mul,
            mul_assoc]

/-- **Two-dimensional necessity for the first factor (`p₁ = 1`, general measurable weights,
`\label{thm:two_dim_necessity}`)**: for any invertible Young function `Φ` and any `1 ≤ p₂`, if the
two-dimensional weighted Orlicz–Poincaré inequality holds with `C₁ < ∞`, then the essential-supremum
constant `poincareConstOneEss Φ μ₁ ν₁ w₁ a b < ∞`. -/
theorem two_dim_necessity_first_var_one_ess {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ)
    {μ₁ μ₂ ν₁ ν₂ : Measure ℝ} [SFinite μ₁] [SFinite μ₂] [SFinite ν₁] [SFinite ν₂]
    {w₁ w₂ : ℝ → ℝ≥0∞} {p₂ s₁ a b c d : ℝ}
    (hp₂ : 1 ≤ p₂) (hs₁ : 1 ≤ s₁) (hab : a < b)
    (hμ₁ : μ₁ (Icc a b) ≠ ⊤) (hμ₂0 : 0 < μ₂ (Icc c d)) (hμ₂ : μ₂ (Icc c d) ≠ ⊤)
    (hν₁0 : 0 < ν₁ (Icc a b)) (hν₁ : ν₁ (Icc a b) ≠ ⊤)
    (hν₂0 : 0 < ν₂ (Icc c d)) (hν₂ : ν₂ (Icc c d) ≠ ⊤)
    (hw₁_meas : AEMeasurable w₁ (volume.restrict (Ioo a b)))
    {C₁ C₂ : ℝ≥0∞} (hC₁ : C₁ ≠ ⊤)
    (h2d : HoldsTwoDimPoincare Φ μ₁ μ₂ ν₁ ν₂ w₁ w₂ 1 p₂ s₁ a b c d C₁ C₂) :
    poincareConstOneEss Φ μ₁ ν₁ w₁ a b < ⊤ := by
  obtain ⟨C'₁, hC'₁, h1d⟩ := oneDimPoincare_fst_of_twoDim hΦ le_rfl hp₂ hs₁ hab.le
    hμ₂0 hμ₂ hν₁ hν₂0 hν₂ hC₁ h2d
  refine (poincareConstOneEss_le_of_poincare hΦ.isYoungFunction hab hμ₁ hν₁0 hν₁
    hw₁_meas ?_).trans_lt hC'₁.lt_top
  intro K g hg
  simpa only [ENNReal.ofReal_one] using h1d K g hg

/-- **Two-dimensional necessity for the first factor (`p₁ = 1`, continuous nonvanishing weights,
`\label{thm:two_dim_necessity}`)**: when `ν₁` is atomless on `[a, b]` and `w₁` is continuous and
nonvanishing on `(a, b)`, `\widetilde{K}_{1,Φ}(μ₁, ν₁, w₁) < ∞` holds for every `1 ≤ p₂`. -/
theorem two_dim_necessity_first_var_one {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ)
    {μ₁ μ₂ ν₁ ν₂ : Measure ℝ} [SFinite μ₁] [SFinite μ₂] [SFinite ν₁] [SFinite ν₂]
    {w₁ w₂ : ℝ → ℝ≥0∞} {p₂ s₁ a b c d : ℝ}
    (hp₂ : 1 ≤ p₂) (hs₁ : 1 ≤ s₁) (hab : a < b)
    (hμ₁ : μ₁ (Icc a b) ≠ ⊤) (hμ₂0 : 0 < μ₂ (Icc c d)) (hμ₂ : μ₂ (Icc c d) ≠ ⊤)
    (hν₁0 : 0 < ν₁ (Icc a b)) (hν₁ : ν₁ (Icc a b) ≠ ⊤)
    (hν₂0 : 0 < ν₂ (Icc c d)) (hν₂ : ν₂ (Icc c d) ≠ ⊤)
    [NullSingletonClass (ν₁.restrict (Icc a b))]
    (hw₁_cont : ContinuousOn w₁ (Ioo a b)) (hw₁_ne : ∀ x₁ ∈ Ioo a b, w₁ x₁ ≠ 0)
    {C₁ C₂ : ℝ≥0∞} (hC₁ : C₁ ≠ ⊤)
    (h2d : HoldsTwoDimPoincare Φ μ₁ μ₂ ν₁ ν₂ w₁ w₂ 1 p₂ s₁ a b c d C₁ C₂) :
    poincareTildeConst Φ μ₁ ν₁ w₁ 1 a b < ⊤ := by
  rw [poincareTildeConst_one,
    poincareConstOne_eq_poincareConstOneEss_of_continuousOn hΦ.isYoungFunction hν₁ hw₁_cont hw₁_ne]
  exact two_dim_necessity_first_var_one_ess hΦ hp₂ hs₁ hab hμ₁ hμ₂0 hμ₂ hν₁0 hν₁ hν₂0 hν₂
    (hw₁_cont.aemeasurable measurableSet_Ioo) hC₁ h2d

/-- **Two-dimensional necessity for the first factor (`1 < p₁`, `\label{thm:two_dim_necessity}`)**:
if the two-dimensional weighted Orlicz–Poincaré inequality holds with `C₁ < ∞`, then
`\widetilde{K}_{p₁,Φ}(μ₁, ν₁, w₁) < ∞`. -/
theorem two_dim_necessity_first_var_one_lt {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ)
    {μ₁ μ₂ ν₁ ν₂ : Measure ℝ} [SFinite μ₁] [SFinite μ₂] [SFinite ν₁] [SFinite ν₂]
    {w₁ w₂ : ℝ → ℝ≥0∞} {p₁ p₂ s₁ a b c d : ℝ}
    (hp₁ : 1 < p₁) (hp₂ : 1 ≤ p₂) (hs₁ : 1 ≤ s₁) (hab : a < b)
    (hμ₁ : μ₁ (Icc a b) ≠ ⊤) (hμ₂0 : 0 < μ₂ (Icc c d)) (hμ₂ : μ₂ (Icc c d) ≠ ⊤)
    (hν₁0 : 0 < ν₁ (Icc a b)) (hν₁ : ν₁ (Icc a b) ≠ ⊤)
    (hν₂0 : 0 < ν₂ (Icc c d)) (hν₂ : ν₂ (Icc c d) ≠ ⊤)
    (hw₁_meas : AEMeasurable w₁ (volume.restrict (Ioo a b)))
    {C₁ C₂ : ℝ≥0∞} (hC₁ : C₁ ≠ ⊤)
    (h2d : HoldsTwoDimPoincare Φ μ₁ μ₂ ν₁ ν₂ w₁ w₂ p₁ p₂ s₁ a b c d C₁ C₂) :
    poincareTildeConst Φ μ₁ ν₁ w₁ p₁ a b < ⊤ := by
  obtain ⟨C'₁, hC'₁, h1d⟩ := oneDimPoincare_fst_of_twoDim hΦ hp₁.le hp₂ hs₁ hab.le
    hμ₂0 hμ₂ hν₁ hν₂0 hν₂ hC₁ h2d
  exact poincareTildeConst_lt_top_of_one_lt hΦ hp₁ hab hμ₁ hν₁0 hν₁ hw₁_meas hC'₁ h1d

/-- **Two-dimensional necessity for the second factor (`p₂ = 1`, general measurable weights,
`\label{thm:two_dim_necessity}`)**: for any invertible Young function `Φ` and any `1 ≤ p₁`, if the
two-dimensional weighted Orlicz–Poincaré inequality holds with `C₂ < ∞`, then the essential-supremum
constant `poincareConstOneEss Φ μ₂ ν₂ w₂ c d < ∞`. -/
theorem two_dim_necessity_second_var_one_ess {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ)
    {μ₁ μ₂ ν₁ ν₂ : Measure ℝ} [SFinite μ₁] [SFinite μ₂] [SFinite ν₁] [SFinite ν₂]
    {w₁ w₂ : ℝ → ℝ≥0∞} {p₁ s₁ a b c d : ℝ}
    (hp₁ : 1 ≤ p₁) (hs₁ : 1 ≤ s₁) (hcd : c < d)
    (hμ₁0 : 0 < μ₁ (Icc a b)) (hμ₁ : μ₁ (Icc a b) ≠ ⊤) (hμ₂ : μ₂ (Icc c d) ≠ ⊤)
    (hν₁0 : 0 < ν₁ (Icc a b)) (hν₁ : ν₁ (Icc a b) ≠ ⊤)
    (hν₂0 : 0 < ν₂ (Icc c d)) (hν₂ : ν₂ (Icc c d) ≠ ⊤)
    (hw₂_meas : AEMeasurable w₂ (volume.restrict (Ioo c d)))
    {C₁ C₂ : ℝ≥0∞} (hC₂ : C₂ ≠ ⊤)
    (h2d : HoldsTwoDimPoincare Φ μ₁ μ₂ ν₁ ν₂ w₁ w₂ p₁ 1 s₁ a b c d C₁ C₂) :
    poincareConstOneEss Φ μ₂ ν₂ w₂ c d < ⊤ := by
  obtain ⟨C'₂, hC'₂, h1d⟩ := oneDimPoincare_snd_of_twoDim hΦ hp₁ le_rfl hs₁ hcd.le
    hμ₁0 hμ₁ hν₁0 hν₁ hν₂ hC₂ h2d
  refine (poincareConstOneEss_le_of_poincare hΦ.isYoungFunction hcd hμ₂ hν₂0 hν₂
    hw₂_meas ?_).trans_lt hC'₂.lt_top
  intro K g hg
  simpa only [ENNReal.ofReal_one] using h1d K g hg

/-- **Two-dimensional necessity for the second factor (`p₂ = 1`, continuous nonvanishing weights,
`\label{thm:two_dim_necessity}`)**: when `ν₂` is atomless on `[c, d]` and `w₂` is continuous and
nonvanishing on `(c, d)`, `\widetilde{K}_{1,Φ}(μ₂, ν₂, w₂) < ∞` holds for every `1 ≤ p₁`. -/
theorem two_dim_necessity_second_var_one {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ)
    {μ₁ μ₂ ν₁ ν₂ : Measure ℝ} [SFinite μ₁] [SFinite μ₂] [SFinite ν₁] [SFinite ν₂]
    {w₁ w₂ : ℝ → ℝ≥0∞} {p₁ s₁ a b c d : ℝ}
    (hp₁ : 1 ≤ p₁) (hs₁ : 1 ≤ s₁) (hcd : c < d)
    (hμ₁0 : 0 < μ₁ (Icc a b)) (hμ₁ : μ₁ (Icc a b) ≠ ⊤) (hμ₂ : μ₂ (Icc c d) ≠ ⊤)
    (hν₁0 : 0 < ν₁ (Icc a b)) (hν₁ : ν₁ (Icc a b) ≠ ⊤)
    (hν₂0 : 0 < ν₂ (Icc c d)) (hν₂ : ν₂ (Icc c d) ≠ ⊤)
    [NullSingletonClass (ν₂.restrict (Icc c d))]
    (hw₂_cont : ContinuousOn w₂ (Ioo c d)) (hw₂_ne : ∀ x₂ ∈ Ioo c d, w₂ x₂ ≠ 0)
    {C₁ C₂ : ℝ≥0∞} (hC₂ : C₂ ≠ ⊤)
    (h2d : HoldsTwoDimPoincare Φ μ₁ μ₂ ν₁ ν₂ w₁ w₂ p₁ 1 s₁ a b c d C₁ C₂) :
    poincareTildeConst Φ μ₂ ν₂ w₂ 1 c d < ⊤ := by
  rw [poincareTildeConst_one,
    poincareConstOne_eq_poincareConstOneEss_of_continuousOn hΦ.isYoungFunction hν₂ hw₂_cont hw₂_ne]
  exact two_dim_necessity_second_var_one_ess hΦ hp₁ hs₁ hcd hμ₁0 hμ₁ hμ₂ hν₁0 hν₁ hν₂0 hν₂
    (hw₂_cont.aemeasurable measurableSet_Ioo) hC₂ h2d

/-- **Two-dimensional necessity for the second factor (`1 < p₂`, `\label{thm:two_dim_necessity}`)**:
if the two-dimensional weighted Orlicz–Poincaré inequality holds with `C₂ < ∞`, then
`\widetilde{K}_{p₂,Φ}(μ₂, ν₂, w₂) < ∞`. -/
theorem two_dim_necessity_second_var_one_lt {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ)
    {μ₁ μ₂ ν₁ ν₂ : Measure ℝ} [SFinite μ₁] [SFinite μ₂] [SFinite ν₁] [SFinite ν₂]
    {w₁ w₂ : ℝ → ℝ≥0∞} {p₁ p₂ s₁ a b c d : ℝ}
    (hp₁ : 1 ≤ p₁) (hp₂ : 1 < p₂) (hs₁ : 1 ≤ s₁) (hcd : c < d)
    (hμ₁0 : 0 < μ₁ (Icc a b)) (hμ₁ : μ₁ (Icc a b) ≠ ⊤) (hμ₂ : μ₂ (Icc c d) ≠ ⊤)
    (hν₁0 : 0 < ν₁ (Icc a b)) (hν₁ : ν₁ (Icc a b) ≠ ⊤)
    (hν₂0 : 0 < ν₂ (Icc c d)) (hν₂ : ν₂ (Icc c d) ≠ ⊤)
    (hw₂_meas : AEMeasurable w₂ (volume.restrict (Ioo c d)))
    {C₁ C₂ : ℝ≥0∞} (hC₂ : C₂ ≠ ⊤)
    (h2d : HoldsTwoDimPoincare Φ μ₁ μ₂ ν₁ ν₂ w₁ w₂ p₁ p₂ s₁ a b c d C₁ C₂) :
    poincareTildeConst Φ μ₂ ν₂ w₂ p₂ c d < ⊤ := by
  obtain ⟨C'₂, hC'₂, h1d⟩ := oneDimPoincare_snd_of_twoDim hΦ hp₁ hp₂.le hs₁ hcd.le
    hμ₁0 hμ₁ hν₁0 hν₁ hν₂ hC₂ h2d
  exact poincareTildeConst_lt_top_of_one_lt hΦ hp₂ hcd hμ₂ hν₂0 hν₂ hw₂_meas hC'₂ h1d

/-- **Unified two-dimensional weighted Orlicz–Poincaré necessity (`\label{thm:two_dim_necessity}`,
`main.tex:111-128`)**:
for any invertible Young function `Φ` (without assuming submultiplicativity) and all exponents
`1 ≤ p₁, p₂`, if the two-dimensional weighted Orlicz–Poincaré inequality holds on
`I × J = [a, b] × [c, d]` for all Lipschitz functions with finite constants `C₁, C₂ < ∞`, then
both one-dimensional necessity constants (`poincareConstOneEss` when `pᵢ = 1`, and
`poincareTildeConst` when `1 < pᵢ`) are finite. -/
theorem two_dim_necessity {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ)
    {μ₁ μ₂ ν₁ ν₂ : Measure ℝ} [SFinite μ₁] [SFinite μ₂] [SFinite ν₁] [SFinite ν₂]
    {w₁ w₂ : ℝ → ℝ≥0∞} {p₁ p₂ s₁ a b c d : ℝ}
    (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hs₁ : 1 ≤ s₁) (hab : a < b) (hcd : c < d)
    (hμ₁0 : 0 < μ₁ (Icc a b)) (hμ₁ : μ₁ (Icc a b) ≠ ⊤)
    (hμ₂0 : 0 < μ₂ (Icc c d)) (hμ₂ : μ₂ (Icc c d) ≠ ⊤)
    (hν₁0 : 0 < ν₁ (Icc a b)) (hν₁ : ν₁ (Icc a b) ≠ ⊤)
    (hν₂0 : 0 < ν₂ (Icc c d)) (hν₂ : ν₂ (Icc c d) ≠ ⊤)
    (hw₁_meas : AEMeasurable w₁ (volume.restrict (Ioo a b)))
    (hw₂_meas : AEMeasurable w₂ (volume.restrict (Ioo c d)))
    {C₁ C₂ : ℝ≥0∞} (hC₁ : C₁ ≠ ⊤) (hC₂ : C₂ ≠ ⊤)
    (h2d : HoldsTwoDimPoincare Φ μ₁ μ₂ ν₁ ν₂ w₁ w₂ p₁ p₂ s₁ a b c d C₁ C₂) :
    (if p₁ = 1 then poincareConstOneEss Φ μ₁ ν₁ w₁ a b
      else poincareTildeConst Φ μ₁ ν₁ w₁ p₁ a b) < ⊤ ∧
    (if p₂ = 1 then poincareConstOneEss Φ μ₂ ν₂ w₂ c d
      else poincareTildeConst Φ μ₂ ν₂ w₂ p₂ c d) < ⊤ := by
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le hp₁ with rfl | hp₁_lt
    · simp only [↓reduceIte]
      exact two_dim_necessity_first_var_one_ess hΦ hp₂ hs₁ hab hμ₁ hμ₂0 hμ₂ hν₁0 hν₁ hν₂0 hν₂
        hw₁_meas hC₁ h2d
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp₁_lt.ne']
      exact two_dim_necessity_first_var_one_lt hΦ hp₁_lt hp₂ hs₁ hab hμ₁ hμ₂0 hμ₂ hν₁0 hν₁ hν₂0 hν₂
        hw₁_meas hC₁ h2d
  · rcases eq_or_lt_of_le hp₂ with rfl | hp₂_lt
    · simp only [↓reduceIte]
      exact two_dim_necessity_second_var_one_ess hΦ hp₁ hs₁ hcd hμ₁0 hμ₁ hμ₂ hν₁0 hν₁ hν₂0 hν₂
        hw₂_meas hC₂ h2d
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp₂_lt.ne']
      exact two_dim_necessity_second_var_one_lt hΦ hp₁ hp₂_lt hs₁ hcd hμ₁0 hμ₁ hμ₂ hν₁0 hν₁ hν₂0 hν₂
        hw₂_meas hC₂ h2d

/-- **Two-dimensional necessity for `1 < p₁, p₂`**: specialization of `two_dim_necessity` when both
exponents satisfy `1 < p₁` and `1 < p₂`. -/
theorem two_dim_necessity_of_one_lt {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ)
    {μ₁ μ₂ ν₁ ν₂ : Measure ℝ} [SFinite μ₁] [SFinite μ₂] [SFinite ν₁] [SFinite ν₂]
    {w₁ w₂ : ℝ → ℝ≥0∞} {p₁ p₂ s₁ a b c d : ℝ}
    (hp₁ : 1 < p₁) (hp₂ : 1 < p₂) (hs₁ : 1 ≤ s₁) (hab : a < b) (hcd : c < d)
    (hμ₁0 : 0 < μ₁ (Icc a b)) (hμ₁ : μ₁ (Icc a b) ≠ ⊤)
    (hμ₂0 : 0 < μ₂ (Icc c d)) (hμ₂ : μ₂ (Icc c d) ≠ ⊤)
    (hν₁0 : 0 < ν₁ (Icc a b)) (hν₁ : ν₁ (Icc a b) ≠ ⊤)
    (hν₂0 : 0 < ν₂ (Icc c d)) (hν₂ : ν₂ (Icc c d) ≠ ⊤)
    (hw₁_meas : AEMeasurable w₁ (volume.restrict (Ioo a b)))
    (hw₂_meas : AEMeasurable w₂ (volume.restrict (Ioo c d)))
    {C₁ C₂ : ℝ≥0∞} (hC₁ : C₁ ≠ ⊤) (hC₂ : C₂ ≠ ⊤)
    (h2d : HoldsTwoDimPoincare Φ μ₁ μ₂ ν₁ ν₂ w₁ w₂ p₁ p₂ s₁ a b c d C₁ C₂) :
    poincareTildeConst Φ μ₁ ν₁ w₁ p₁ a b < ⊤ ∧
      poincareTildeConst Φ μ₂ ν₂ w₂ p₂ c d < ⊤ :=
  ⟨two_dim_necessity_first_var_one_lt hΦ hp₁ hp₂.le hs₁ hab hμ₁ hμ₂0 hμ₂ hν₁0 hν₁ hν₂0 hν₂
      hw₁_meas hC₁ h2d,
    two_dim_necessity_second_var_one_lt hΦ hp₁.le hp₂ hs₁ hcd hμ₁0 hμ₁ hμ₂ hν₁0 hν₁ hν₂0 hν₂
      hw₂_meas hC₂ h2d⟩

/-- **Theorem 2 under the literal printed Equation (1) (`\label{eqn:sufficiencythm}`,
`main.tex:111-128`)**: if Equation (1) holds with the printed prefactor
`twoDimSecondTermFactorPrinted` and finite constants `C₁, C₂ < ∞`, then both one-dimensional
necessity constants are finite. -/
theorem two_dim_necessity_printed {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ)
    {μ₁ μ₂ ν₁ ν₂ : Measure ℝ} [SFinite μ₁] [SFinite μ₂] [SFinite ν₁] [SFinite ν₂]
    {w₁ w₂ : ℝ → ℝ≥0∞} {p₁ p₂ s₁ a b c d : ℝ}
    (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂) (hs₁ : 1 ≤ s₁) (hab : a < b) (hcd : c < d)
    (hμ₁0 : 0 < μ₁ (Icc a b)) (hμ₁ : μ₁ (Icc a b) ≠ ⊤)
    (hμ₂0 : 0 < μ₂ (Icc c d)) (hμ₂ : μ₂ (Icc c d) ≠ ⊤)
    (hν₁0 : 0 < ν₁ (Icc a b)) (hν₁ : ν₁ (Icc a b) ≠ ⊤)
    (hν₂0 : 0 < ν₂ (Icc c d)) (hν₂ : ν₂ (Icc c d) ≠ ⊤)
    (hw₁_meas : AEMeasurable w₁ (volume.restrict (Ioo a b)))
    (hw₂_meas : AEMeasurable w₂ (volume.restrict (Ioo c d)))
    {C₁ C₂ : ℝ≥0∞} (hC₁ : C₁ ≠ ⊤) (hC₂ : C₂ ≠ ⊤)
    (h2d : HoldsTwoDimPoincarePrinted Φ μ₁ μ₂ ν₁ ν₂ w₁ w₂ p₁ p₂ s₁ a b c d C₁ C₂) :
    (if p₁ = 1 then poincareConstOneEss Φ μ₁ ν₁ w₁ a b
      else poincareTildeConst Φ μ₁ ν₁ w₁ p₁ a b) < ⊤ ∧
    (if p₂ = 1 then poincareConstOneEss Φ μ₂ ν₂ w₂ c d
      else poincareTildeConst Φ μ₂ ν₂ w₂ p₂ c d) < ⊤ := by
  have hs₁_pos : 0 < s₁ := zero_lt_one.trans_le hs₁
  have hB0 : (ν₁ (Icc a b)) ^ s₁ ≠ 0 := (ENNReal.rpow_pos hν₁0 hν₁).ne'
  have hAtop : (ν₁ (Icc a b)) ^ (1 / s₁) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hν₁
  have hC'₂ : C₂ * ((ν₁ (Icc a b)) ^ (1 / s₁) / (ν₁ (Icc a b)) ^ s₁) ≠ ⊤ :=
    ENNReal.mul_ne_top hC₂ (ENNReal.div_ne_top hAtop hB0)
  exact two_dim_necessity hΦ hp₁ hp₂ hs₁ hab hcd hμ₁0 hμ₁ hμ₂0 hμ₂ hν₁0 hν₁ hν₂0 hν₂
    hw₁_meas hw₂_meas hC₁ hC'₂ (holdsTwoDimPoincare_of_printed hs₁ hν₁0 hν₁ h2d)

end Necessity

end Papers.arxiv_2409_19102
