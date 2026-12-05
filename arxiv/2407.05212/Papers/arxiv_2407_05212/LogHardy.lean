module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fritz Gesztesy, Michael M. H. Pang, and Jonathan Stanfill,
"Logarithmic Refinements of a Power Weighted Hardy--Rellich-Type Inequality",
arXiv:2407.05212 (v1, 2024-07-06 preprint), https://arxiv.org/abs/2407.05212v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Sobolev.HalfLineRellich.LogHardy

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Weighted Logarithmic Hardy Inequality on Bounded Intervals

This module specializes the weighted logarithmic Hardy factorization identity and inequality on
$(0, R)$ from `PaperLib.Analysis.HalfLineRellich.LogHardy` to the explicit iterated-logarithm
product weights $\sum_{k=1}^N \prod_{p=1}^k (\ln_p(\eta / r))^{-2}$, for both $C^1$ functions with
compact support in $(0, R)$ and smooth test functions $\mathcal{D}((0, R))$.

## Main declarations

* `Papers.arxiv_2407_05212.logHardy_factor_equality_Ioo`: exact remainder identity relating the
  squared norm
  of `iteratedLogHardyFactor N α η f` to the weighted logarithmic Hardy remainder.
* `Papers.arxiv_2407_05212.logHardy_inequality_Ioo`: weighted logarithmic Hardy inequality on $(0,
  R)$ with
  iterated-logarithm product weights.
* `Papers.arxiv_2407_05212.logHardy_factor_equality_testFunction`,
  `Papers.arxiv_2407_05212.logHardy_inequality_testFunction`: test-function specializations on
  `𝓓(⟨Ioo (0 : ℝ) R, isOpen_Ioo⟩, 𝕜)`.
* `Papers.arxiv_2407_05212.exists_strict_pos_logHardy_Ioo`: concrete non-vacuity witness in the
  critical case
  $\alpha = 1$, $N = 1$ with strictly positive logarithmic remainder integral.

## Source correspondence

* `main.tex` (`arXiv:2407.05212v1`, Section 2):
  * `\label{l2.1}` / `\label{2.1a}`: `Papers.arxiv_2407_05212.logHardy_inequality_Ioo`,
    `Papers.arxiv_2407_05212.logHardy_inequality_testFunction`.
  * Factorization identity `(2.4)`–`(2.5)` in proof of `\label{l2.1}`:
    `Papers.arxiv_2407_05212.logHardy_factor_equality_Ioo`,
    `Papers.arxiv_2407_05212.logHardy_factor_equality_testFunction`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff Distributions

namespace Papers.arxiv_2407_05212

open MeasureTheory PaperLib.MeasureTheory

section LogHardyBounded

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Weighted logarithmic Hardy remainder equality on $(0, R)$ in explicit iterated-logarithm
product form: for $R > 0$, $\alpha \in \mathbb{R}$, $N \in \mathbb{N}$,
$\eta \ge \exp^{(N)}(0)\,R$, and any $C^1$ function $f \colon \mathbb{R} \to \mathbb{K}$ with
compact support contained in $(0, R)$, all four integrands are integrable on $(0, R)$ and
$\int_0^R \|T_{N,\alpha,\eta} f(r)\|^2\,d r =
\int_0^R r^{\alpha}\|f'(r)\|^2\,d r -
\frac{(1 - \alpha)^2}{4}\int_0^R r^{\alpha - 2}\|f(r)\|^2\,d r -
\frac{1}{4}\int_0^R r^{\alpha - 2}\bigl(\sum_{k=1}^N \prod_{p=1}^k
(\ln_p(\eta / r))^{-2}\bigr)\|f(r)\|^2\,d r$. -/
theorem logHardy_factor_equality_Ioo (N : ℕ) (α : ℝ) {R η : ℝ} (hR : 0 < R)
    (hη : Real.iteratedExp N 0 * R ≤ η) {f : ℝ → 𝕜} (hf : ContDiff ℝ 1 f)
    (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ Ioo (0 : ℝ) R) :
    IntegrableOn (fun r ↦ ‖iteratedLogHardyFactor N α η f r‖ ^ 2) (Ioo 0 R) ∧
    IntegrableOn (fun r ↦ r ^ α * ‖deriv f r‖ ^ 2) (Ioo 0 R) ∧
    IntegrableOn (fun r ↦ r ^ (α - 2) * ‖f r‖ ^ 2) (Ioo 0 R) ∧
    IntegrableOn (fun r ↦ r ^ (α - 2) *
      (∑ k ∈ Finset.Icc 1 N, ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / r))⁻¹ ^ 2) *
        ‖f r‖ ^ 2) (Ioo 0 R) ∧
    ∫ r in Ioo (0 : ℝ) R, ‖iteratedLogHardyFactor N α η f r‖ ^ 2 =
      (∫ r in Ioo (0 : ℝ) R, r ^ α * ‖deriv f r‖ ^ 2) -
        ((1 - α) ^ 2 / 4) * (∫ r in Ioo (0 : ℝ) R, r ^ (α - 2) * ‖f r‖ ^ 2) -
        (1 / 4) * (∫ r in Ioo (0 : ℝ) R, r ^ (α - 2) *
          (∑ k ∈ Finset.Icc 1 N, ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / r))⁻¹ ^ 2) *
            ‖f r‖ ^ 2) := by
  simpa only [← iteratedLogRecipSqSum_eq_sum_prod] using
    weighted_iteratedLog_hardy_equality_Ioo N α hR hη hf hsupp ht

/-- Weighted logarithmic Hardy inequality on $(0, R)$ in explicit iterated-logarithm product form:
for $R > 0$, $\alpha \in \mathbb{R}$, $N \in \mathbb{N}$, $\eta \ge \exp^{(N)}(0)\,R$, and any
$C^1$ function $f \colon \mathbb{R} \to \mathbb{K}$ with compact support contained in $(0, R)$,
$\frac{(1 - \alpha)^2}{4}\int_0^R r^{\alpha - 2}\|f(r)\|^2\,d r +
\frac{1}{4}\int_0^R r^{\alpha - 2}\bigl(\sum_{k=1}^N \prod_{p=1}^k
(\ln_p(\eta / r))^{-2}\bigr)\|f(r)\|^2\,d r \le
\int_0^R r^{\alpha}\|f'(r)\|^2\,d r$. -/
theorem logHardy_inequality_Ioo (N : ℕ) (α : ℝ) {R η : ℝ} (hR : 0 < R)
    (hη : Real.iteratedExp N 0 * R ≤ η) {f : ℝ → 𝕜} (hf : ContDiff ℝ 1 f)
    (hsupp : HasCompactSupport f) (ht : tsupport f ⊆ Ioo (0 : ℝ) R) :
    ((1 - α) ^ 2 / 4) * (∫ r in Ioo (0 : ℝ) R, r ^ (α - 2) * ‖f r‖ ^ 2) +
      (1 / 4) * (∫ r in Ioo (0 : ℝ) R, r ^ (α - 2) *
        (∑ k ∈ Finset.Icc 1 N, ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / r))⁻¹ ^ 2) *
          ‖f r‖ ^ 2) ≤
      ∫ r in Ioo (0 : ℝ) R, r ^ α * ‖deriv f r‖ ^ 2 := by
  simpa only [← iteratedLogRecipSqSum_eq_sum_prod] using
    weighted_iteratedLog_hardy_Ioo N α hR hη hf hsupp ht

/-- Test-function specialization of `logHardy_factor_equality_Ioo` on
`𝓓(⟨Ioo (0 : ℝ) R, isOpen_Ioo⟩, 𝕜)`. -/
theorem logHardy_factor_equality_testFunction (N : ℕ) (α : ℝ) {R η : ℝ} (hR : 0 < R)
    (hη : Real.iteratedExp N 0 * R ≤ η) (f : 𝓓(⟨Ioo (0 : ℝ) R, isOpen_Ioo⟩, 𝕜)) :
    IntegrableOn (fun r ↦ ‖iteratedLogHardyFactor N α η f r‖ ^ 2) (Ioo 0 R) ∧
    IntegrableOn (fun r ↦ r ^ α * ‖deriv f r‖ ^ 2) (Ioo 0 R) ∧
    IntegrableOn (fun r ↦ r ^ (α - 2) * ‖f r‖ ^ 2) (Ioo 0 R) ∧
    IntegrableOn (fun r ↦ r ^ (α - 2) *
      (∑ k ∈ Finset.Icc 1 N, ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / r))⁻¹ ^ 2) *
        ‖f r‖ ^ 2) (Ioo 0 R) ∧
    ∫ r in Ioo (0 : ℝ) R, ‖iteratedLogHardyFactor N α η f r‖ ^ 2 =
      (∫ r in Ioo (0 : ℝ) R, r ^ α * ‖deriv f r‖ ^ 2) -
        ((1 - α) ^ 2 / 4) * (∫ r in Ioo (0 : ℝ) R, r ^ (α - 2) * ‖f r‖ ^ 2) -
        (1 / 4) * (∫ r in Ioo (0 : ℝ) R, r ^ (α - 2) *
          (∑ k ∈ Finset.Icc 1 N, ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / r))⁻¹ ^ 2) *
            ‖f r‖ ^ 2) :=
  logHardy_factor_equality_Ioo N α hR hη (f.contDiff.of_le (by simp))
    f.hasCompactSupport f.tsupport_subset

/-- Test-function specialization of `logHardy_inequality_Ioo` on
`𝓓(⟨Ioo (0 : ℝ) R, isOpen_Ioo⟩, 𝕜)`. -/
theorem logHardy_inequality_testFunction (N : ℕ) (α : ℝ) {R η : ℝ} (hR : 0 < R)
    (hη : Real.iteratedExp N 0 * R ≤ η) (f : 𝓓(⟨Ioo (0 : ℝ) R, isOpen_Ioo⟩, 𝕜)) :
    ((1 - α) ^ 2 / 4) * (∫ r in Ioo (0 : ℝ) R, r ^ (α - 2) * ‖f r‖ ^ 2) +
      (1 / 4) * (∫ r in Ioo (0 : ℝ) R, r ^ (α - 2) *
        (∑ k ∈ Finset.Icc 1 N, ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / r))⁻¹ ^ 2) *
          ‖f r‖ ^ 2) ≤
      ∫ r in Ioo (0 : ℝ) R, r ^ α * ‖deriv f r‖ ^ 2 :=
  logHardy_inequality_Ioo N α hR hη (f.contDiff.of_le (by simp))
    f.hasCompactSupport f.tsupport_subset

end LogHardyBounded

section Witnesses

/-- Non-vacuity witness in the critical Hardy case $\alpha = 1$, $N = 1$ (where the classical
Hardy term vanishes): for every $R > 0$ and $\eta \ge \exp^{(1)}(0)\,R = R$, there exists
$f \in C_0^\infty((0, R))$ with strictly positive logarithmic remainder integral satisfying the
weighted logarithmic Hardy inequality. -/
theorem exists_strict_pos_logHardy_Ioo {R η : ℝ} (hR : 0 < R)
    (hη : Real.iteratedExp 1 0 * R ≤ η) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ioo (0 : ℝ) R ∧
      0 < (1 / 4 : ℝ) * (∫ r in Ioo (0 : ℝ) R, r ^ ((1 : ℝ) - 2) *
        (∑ k ∈ Finset.Icc 1 1, ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / r))⁻¹ ^ 2) *
          ‖f r‖ ^ 2) ∧
      ((1 - (1 : ℝ)) ^ 2 / 4) * (∫ r in Ioo (0 : ℝ) R, r ^ ((1 : ℝ) - 2) * ‖f r‖ ^ 2) +
        (1 / 4) * (∫ r in Ioo (0 : ℝ) R, r ^ ((1 : ℝ) - 2) *
          (∑ k ∈ Finset.Icc 1 1, ∏ p ∈ Finset.Icc 1 k, (Real.iteratedLog p (η / r))⁻¹ ^ 2) *
            ‖f r‖ ^ 2) ≤
        ∫ r in Ioo (0 : ℝ) R, r ^ (1 : ℝ) * ‖deriv f r‖ ^ 2 := by
  simp only [← iteratedLogRecipSqSum_eq_sum_prod]
  let b : ContDiffBump (R / 2) := ⟨R / 8, R / 4, by linarith, by linarith⟩
  have hb_smooth : ContDiff ℝ ∞ (b : ℝ → ℝ) := b.contDiff
  have hb_supp : tsupport (b : ℝ → ℝ) ⊆ Ioo (0 : ℝ) R := by
    rw [b.tsupport_eq]
    intro r hr
    rw [Metric.mem_closedBall, Real.dist_eq] at hr
    have hbounds := abs_le.mp hr
    dsimp only [b] at hbounds
    exact ⟨by linarith, by linarith⟩
  have hb_c1 : ContDiff ℝ 1 (b : ℝ → ℝ) := hb_smooth.of_le (by simp)
  have heq :=
    weighted_iteratedLog_hardy_equality_Ioo 1 1 hR hη hb_c1 b.hasCompactSupport hb_supp
  have hineq :=
    weighted_iteratedLog_hardy_Ioo 1 1 hR hη hb_c1 b.hasCompactSupport hb_supp
  refine ⟨b, hb_smooth, b.hasCompactSupport, hb_supp, ?_, hineq⟩
  refine mul_pos (by norm_num) ?_
  let ψ : ℝ → ℝ := fun r ↦ r ^ ((1 : ℝ) - 2) * iteratedLogRecipSqSum 1 η r * ‖(b : ℝ → ℝ) r‖ ^ 2
  have hae : ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) R), 0 ≤ ψ r :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hr.out.1.le _) (iteratedLogRecipSqSum_nonneg 1 η r))
        (sq_nonneg _)
  refine (setIntegral_pos_iff_support_of_nonneg_ae hae heq.2.2.2.1).mpr ?_
  have hmid : R / 2 ∈ Ioo (0 : ℝ) R := ⟨by linarith, by linarith⟩
  have hQ_cont : ContinuousAt (iteratedLogRecipSqSum 1 η) (R / 2) :=
    (continuousOn_iteratedLogRecipSqSum hR hη).continuousAt (isOpen_Ioo.mem_nhds hmid)
  have hψ_cont : ContinuousAt ψ (R / 2) :=
    ((Real.continuousAt_rpow_const (R / 2) ((1 : ℝ) - 2) (Or.inl hmid.1.ne')).mul hQ_cont).mul
      (hb_smooth.continuous.norm.pow 2).continuousAt
  have hQ_pos : 0 < iteratedLogRecipSqSum 1 η (R / 2) := by
    have h1_pos : 0 < iteratedLogRecipProd 1 η (R / 2) ^ 2 :=
      pow_pos (iteratedLogRecipProd_pos hR hη hmid le_rfl) 2
    have h1_le : iteratedLogRecipProd 1 η (R / 2) ^ 2 ≤ iteratedLogRecipSqSum 1 η (R / 2) := by
      rw [iteratedLogRecipSqSum_def]
      exact Finset.single_le_sum (f := fun k ↦ iteratedLogRecipProd k η (R / 2) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
    exact lt_of_lt_of_le h1_pos h1_le
  have hb_mid : (b : ℝ → ℝ) (R / 2) = 1 :=
    b.one_of_mem_closedBall (by dsimp only [b]; simp; linarith)
  have hψ_pos : 0 < ψ (R / 2) := by
    dsimp only [ψ]
    rw [hb_mid, norm_one, one_pow, mul_one]
    exact mul_pos (Real.rpow_pos_of_pos hmid.1 _) hQ_pos
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.eventually_nhds_iff.mp (hψ_cont.eventually (Ioi_mem_nhds hψ_pos))
  set δ' := min δ (R / 4)
  have hδ'_pos : 0 < δ' := lt_min hδ (by linarith)
  have hsub : Metric.ball (R / 2) δ' ⊆ Function.support ψ ∩ Ioo (0 : ℝ) R := by
    intro r hr
    rw [Metric.mem_ball, Real.dist_eq] at hr
    refine ⟨ne_of_gt (hball (lt_of_lt_of_le hr (min_le_left _ _))), ?_⟩
    have hbounds := abs_lt.mp (lt_of_lt_of_le hr (min_le_right _ _))
    exact ⟨by linarith, by linarith⟩
  exact lt_of_lt_of_le (Metric.measure_ball_pos volume (R / 2) hδ'_pos) (measure_mono hsub)

end Witnesses

end Papers.arxiv_2407_05212
