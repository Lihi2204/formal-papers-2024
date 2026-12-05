/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elias Zikkos, Gajath Gunatillake,
   "Hereditary completeness of Exponential systems $\{e^{\lambda_n t}\}_{n=1}^{\infty}$ in their
   closed span in $L^2 (a, b)$ and Spectral Synthesis", arXiv:2401.01132,
   https://arxiv.org/abs/2401.01132. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2401_01132.SynthesisOperator

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Explicit Fourier-Type Representation of the Adjoint Operator $T^*$

This module formalizes Lemma 4.4 of Elias Zikkos and Gajath Gunatillake,
*"Hereditary completeness of Exponential systems $\{e^{\lambda_n t}\}_{n=1}^{\infty}$ in their
closed span in $L^2 (a, b)$ and Spectral Synthesis"* (`arXiv:2401.01132`):
1. Analytic half-plane continuation `expDualAnalyticFun` ($r_n(z) = \sum_{m=0}^\infty \langle
   r_n, r_m\rangle e^{\lambda_m z}$) on $\{\mathrm{Re}\,z < b\}$ and uniform compact bounds
   (`expDualAnalyticFun_isHalfPlaneDirichletSeries`, `norm_expDualAnalyticFun_le`).
2. The adjoint Fourier-type series `adjointSeriesFun` ($g_f(z) = \sum_{n=0}^\infty \langle f,
   e_n\rangle \overline{u_n} r_n(z)$), analyticity and uniform convergence on compacta of
   $\{\mathrm{Re}\,z < b\}$ (`adjointSeriesFun_isHalfPlaneDirichlet`).
3. $L^2(a, b)$ series convergence inside $\mathcal{H}_\Lambda(a, b)$ (`hasSum_adjoint_series`),
   adjoint inner-product identity (`inner_synthesisOp_eq_inner_adjoint`), and almost-everywhere
   identification on $(a, b)$ (`adjoint_ae_eq_adjointSeriesFun`).

## Main declarations

* `Papers.arxiv_2401_01132.expDualAnalyticFun`,
  `Papers.arxiv_2401_01132.expDualAnalyticFun_isHalfPlaneDirichletSeries`
* `Papers.arxiv_2401_01132.adjointSeriesFun`,
  `Papers.arxiv_2401_01132.adjointSeriesFun_isHalfPlaneDirichlet`,
  `Papers.arxiv_2401_01132.hasSum_adjoint_series`,
  `Papers.arxiv_2401_01132.inner_synthesisOp_eq_inner_adjoint`,
  `Papers.arxiv_2401_01132.adjoint_ae_eq_adjointSeriesFun`

## Source correspondence (`main.tex`, `arXiv:2401.01132`)

* Subsections 4.1--4.2, Lemma 4.4:
  - Part (I): `expDualAnalyticFun`, `expDualAnalyticFun_isHalfPlaneDirichletSeries`,
    `adjointSeriesFun`, `adjointSeriesFun_isHalfPlaneDirichlet`
  - Parts (II)--(III): `hasSum_adjoint_series`, `inner_synthesisOp_eq_inner_adjoint`,
    `adjoint_ae_eq_adjointSeriesFun`

## Formalization Notes

In `main.tex` lines 684 and 712, the proof of Lemma 4.4 uses `‖e_n‖_{L²(a,b)} ≤ e^{λ_n b}`, which
fails when `0 < λ_n < 1/2` on wide intervals (see `not_expVec_norm_lt_exp_small_lambda` in `Defs`
and `README.md#formalization-notes`). Using `expVec_norm_le` (`‖e_n‖ ≤ √(b - a) * e^{λ_n b}`)
proves Lemma 4.4 unconditionally with the same conclusion.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2401_01132

open ContinuousLinearMap Filter MeasureTheory Set Topology
open scoped InnerProductSpace

/-! ### Lemma 4.4: Explicit Fourier-Type Representation of the Adjoint $T^*$ -/

section AdjointRepresentation

/-- Analytic extension `r_n(z) = ∑' m, ⟨r_n, r_m⟩ * exp (Λ m * z)` of the `n`-th dual vector
`expDualVec a b Λ n` on `{z : ℂ | z.re < b}`. -/
def expDualAnalyticFun (a b : ℝ) (Λ : ℕ → ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  ∑' m : ℕ, paperInner (expDualVec a b Λ n) (expDualVec a b Λ m) * Complex.exp ((Λ m : ℂ) * z)

/-- Definitional unfolding of `expDualAnalyticFun`. -/
theorem expDualAnalyticFun_def (a b : ℝ) (Λ : ℕ → ℝ) (n : ℕ) (z : ℂ) :
    expDualAnalyticFun a b Λ n z =
      ∑' m : ℕ, paperInner (expDualVec a b Λ n) (expDualVec a b Λ m) *
        Complex.exp ((Λ m : ℂ) * z) := rfl

/-- `expDualAnalyticFun a b Λ n` realizes the half-plane Dirichlet series representation of
`expDualVec a b Λ n` on `{z : ℂ | z.re < b}` and agrees a.e. with `expDualVec a b Λ n` on
`(a, b)`. -/
theorem expDualAnalyticFun_isHalfPlaneDirichletSeries {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ}
    (hΛ : lkCondition Λ) (n : ℕ) :
    IsHalfPlaneDirichletSeries b Λ
      (fun m : ℕ ↦ paperInner (expDualVec a b Λ n) (expDualVec a b Λ m))
      (expDualAnalyticFun a b Λ n) ∧
    (expDualVec a b Λ n : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo a b)]
      fun t : ℝ ↦ expDualAnalyticFun a b Λ n (t : ℂ) := by
  obtain ⟨g, hg_series, hrg⟩ :=
    fourierTypeDirichletRep hab hΛ (expDualVec_mem_expClosedSpan a b Λ n)
  have heq : ∀ z : ℂ, z.re < b → expDualAnalyticFun a b Λ n z = g z := fun z hz ↦ by
    have hε : 0 < (b - z.re) / 2 := by linarith
    obtain ⟨M, _, hbd⟩ := expDualVec_norm_le hab hΛ hε
    have hsum_m : Summable (fun m : ℕ ↦
        paperInner (expDualVec a b Λ n) (expDualVec a b Λ m) * Complex.exp ((Λ m : ℂ) * z)) := by
      have hu : Summable (fun m : ℕ ↦
          (‖expDualVec a b Λ n‖ * M) * Real.exp (-((b - z.re) / 2) * Λ m)) :=
        (hΛ.summable_exp_neg_mul hε).mul_left (‖expDualVec a b Λ n‖ * M)
      refine Summable.of_norm_bounded hu fun m ↦ ?_
      rw [norm_mul, paperInner_apply]
      have h1 : ‖⟪expDualVec a b Λ m, expDualVec a b Λ n⟫_ℂ‖ ≤
          M * Real.exp ((-b + (b - z.re) / 2) * Λ m) * ‖expDualVec a b Λ n‖ :=
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hbd m) (norm_nonneg _))
      have h2 : ‖Complex.exp ((Λ m : ℂ) * z)‖ = Real.exp (Λ m * z.re) := by
        rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re]
      rw [h2]
      calc ‖⟪expDualVec a b Λ m, expDualVec a b Λ n⟫_ℂ‖ * Real.exp (Λ m * z.re)
          ≤ (M * Real.exp ((-b + (b - z.re) / 2) * Λ m) * ‖expDualVec a b Λ n‖) *
              Real.exp (Λ m * z.re) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = (‖expDualVec a b Λ n‖ * M) *
              (Real.exp ((-b + (b - z.re) / 2) * Λ m) * Real.exp (Λ m * z.re)) := by ring
        _ = (‖expDualVec a b Λ n‖ * M) * Real.exp (-((b - z.re) / 2) * Λ m) := by
            rw [← Real.exp_add]
            congr 2; ring
    have hg_pt : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N,
        paperInner (expDualVec a b Λ n) (expDualVec a b Λ m) * Complex.exp ((Λ m : ℂ) * z))
        atTop (𝓝 (g z)) := by
      have hu := Metric.tendstoUniformlyOn_iff.mp
        (hg_series.2 {z} isCompact_singleton (by simpa [Set.singleton_subset_iff] using hz))
      rw [Metric.tendsto_nhds]
      intro ε hε
      exact (hu ε hε).mono fun N hN ↦ by
        rw [dist_comm]
        exact hN z (Set.mem_singleton z)
    exact tendsto_nhds_unique hsum_m.hasSum.tendsto_sum_nat hg_pt
  have hopen : IsOpen {z : ℂ | z.re < b} := isOpen_lt Complex.continuous_re continuous_const
  have han : AnalyticOnNhd ℂ (expDualAnalyticFun a b Λ n) {z : ℂ | z.re < b} := by
    have hdiff : DifferentiableOn ℂ (expDualAnalyticFun a b Λ n) {z : ℂ | z.re < b} :=
      hg_series.1.differentiableOn.congr (fun z hz ↦ heq z hz)
    exact hdiff.analyticOnNhd hopen
  have hunif : ∀ K : Set ℂ, IsCompact K → K ⊆ {z : ℂ | z.re < b} →
      TendstoUniformlyOn
        (fun N : ℕ ↦ fun z : ℂ ↦ ∑ m ∈ Finset.range N,
          paperInner (expDualVec a b Λ n) (expDualVec a b Λ m) * Complex.exp ((Λ m : ℂ) * z))
        (expDualAnalyticFun a b Λ n) atTop K := fun K hK hKb ↦ by
    refine (hg_series.2 K hK hKb).congr_right ?_
    intro z hz
    exact (heq z (hKb hz)).symm
  refine ⟨⟨han, hunif⟩, ?_⟩
  filter_upwards [hrg, ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
  rw [ht, heq (t : ℂ) (by simp only [Complex.ofReal_re]; exact ht_mem.2)]

private lemma norm_expDualAnalyticFun_le {a b A ε : ℝ} (hab : a < b) {Λ : ℕ → ℝ}
    (hΛ : lkCondition Λ) (hε : 0 < ε) (hεA : ε < b - A) :
    ∃ C > 0, ∀ (n : ℕ) (z : ℂ), z.re ≤ A →
      ‖expDualAnalyticFun a b Λ n z‖ ≤ C * Real.exp ((-b + ε) * Λ n) := by
  obtain ⟨M, _, hbd⟩ := expDualVec_norm_le hab hΛ hε
  have hgap : 0 < b - ε - A := by linarith
  have hsum_P : Summable (fun m : ℕ ↦ Real.exp (-(b - ε - A) * Λ m)) :=
    hΛ.summable_exp_neg_mul hgap
  let P : ℝ := ∑' m : ℕ, Real.exp (-(b - ε - A) * Λ m)
  have hP_pos : 0 < P :=
    lt_of_lt_of_le (Real.exp_pos _) (hsum_P.le_tsum 0 fun _ _ ↦ (Real.exp_pos _).le)
  refine ⟨M ^ 2 * P, by positivity, fun n z hz ↦ ?_⟩
  have hterm_bd : ∀ m : ℕ,
      ‖paperInner (expDualVec a b Λ n) (expDualVec a b Λ m) * Complex.exp ((Λ m : ℂ) * z)‖ ≤
        (M ^ 2 * Real.exp ((-b + ε) * Λ n)) * Real.exp (-(b - ε - A) * Λ m) := fun m ↦ by
    rw [norm_mul, paperInner_apply]
    have hinner : ‖⟪expDualVec a b Λ m, expDualVec a b Λ n⟫_ℂ‖ ≤
        (M * Real.exp ((-b + ε) * Λ m)) * (M * Real.exp ((-b + ε) * Λ n)) :=
      (norm_inner_le_norm _ _).trans (mul_le_mul (hbd m) (hbd n) (norm_nonneg _) (by positivity))
    have hexp : ‖Complex.exp ((Λ m : ℂ) * z)‖ ≤ Real.exp (A * Λ m) := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      have hre : ((Λ m : ℂ) * z).re = Λ m * z.re := by simp [Complex.mul_re]
      rw [hre, mul_comm A (Λ m)]
      exact mul_le_mul_of_nonneg_left hz (hΛ.pos m).le
    calc ‖⟪expDualVec a b Λ m, expDualVec a b Λ n⟫_ℂ‖ * ‖Complex.exp ((Λ m : ℂ) * z)‖
        ≤ (M * Real.exp ((-b + ε) * Λ m) * (M * Real.exp ((-b + ε) * Λ n))) *
            Real.exp (A * Λ m) :=
          mul_le_mul hinner hexp (norm_nonneg _) (by positivity)
      _ = (M ^ 2 * Real.exp ((-b + ε) * Λ n)) *
            (Real.exp ((-b + ε) * Λ m) * Real.exp (A * Λ m)) := by ring
      _ = (M ^ 2 * Real.exp ((-b + ε) * Λ n)) * Real.exp (-(b - ε - A) * Λ m) := by
          rw [← Real.exp_add]
          congr 2; ring
  have hsum_terms : Summable (fun m : ℕ ↦
      ‖paperInner (expDualVec a b Λ n) (expDualVec a b Λ m) * Complex.exp ((Λ m : ℂ) * z)‖) :=
    (hsum_P.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd
  rw [expDualAnalyticFun_def]
  calc ‖∑' m : ℕ, paperInner (expDualVec a b Λ n) (expDualVec a b Λ m) *
          Complex.exp ((Λ m : ℂ) * z)‖
      ≤ ∑' m : ℕ, ‖paperInner (expDualVec a b Λ n) (expDualVec a b Λ m) *
          Complex.exp ((Λ m : ℂ) * z)‖ :=
        norm_tsum_le_tsum_norm hsum_terms
    _ ≤ ∑' m : ℕ, (M ^ 2 * Real.exp ((-b + ε) * Λ n)) * Real.exp (-(b - ε - A) * Λ m) :=
        hsum_terms.tsum_le_tsum hterm_bd (hsum_P.mul_left _)
    _ = (M ^ 2 * Real.exp ((-b + ε) * Λ n)) * P := tsum_mul_left
    _ = (M ^ 2 * P) * Real.exp ((-b + ε) * Λ n) := by ring

/-- Fourier-type series representation `g_f(z) = ∑' n, ⟨f, e_n⟩ * star (u n) * r_n(z)` for the
adjoint `(synthesisOp a b Λ u).adjoint f` (equation `\label{seriesgf}`). -/
def adjointSeriesFun (a b : ℝ) (Λ : ℕ → ℝ) (u : ℕ → ℂ) (f : expClosedSpan a b Λ) (z : ℂ) : ℂ :=
  ∑' n : ℕ,
    paperInner (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) (expVec a b Λ n) * star (u n) *
      expDualAnalyticFun a b Λ n z

/-- Definitional unfolding of `adjointSeriesFun`. -/
theorem adjointSeriesFun_def (a b : ℝ) (Λ : ℕ → ℝ) (u : ℕ → ℂ)
    (f : expClosedSpan a b Λ) (z : ℂ) :
    adjointSeriesFun a b Λ u f z =
      ∑' n : ℕ,
        paperInner (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) (expVec a b Λ n) * star (u n) *
          expDualAnalyticFun a b Λ n z := rfl

/-- **Lemma 4.4 (I)**: `adjointSeriesFun a b Λ u f` is analytic on `{z : ℂ | z.re < b}` and its
partial sums converge uniformly on every compact subset of `{z : ℂ | z.re < b}`. -/
theorem adjointSeriesFun_isHalfPlaneDirichlet {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ}
    (hΛ : lkCondition Λ) {δ : ℝ} (hδ : 0 < δ) {u : ℕ → ℂ}
    (hu_bd : ∀ n : ℕ, ‖u n‖ ≤ Real.exp (-δ * Λ n)) (f : expClosedSpan a b Λ) :
    AnalyticOnNhd ℂ (adjointSeriesFun a b Λ u f) {z : ℂ | z.re < b} ∧
      ∀ K : Set ℂ, IsCompact K → K ⊆ {z : ℂ | z.re < b} →
        TendstoUniformlyOn
          (fun N : ℕ ↦ fun z : ℂ ↦
            ∑ n ∈ Finset.range N,
              paperInner (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) (expVec a b Λ n) *
                star (u n) * expDualAnalyticFun a b Λ n z)
          (adjointSeriesFun a b Λ u f) atTop K := by
  let F : ℕ → ℂ → ℂ := fun N z ↦
    ∑ n ∈ Finset.range N,
      paperInner (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) (expVec a b Λ n) * star (u n) *
        expDualAnalyticFun a b Λ n z
  have hunif : ∀ K : Set ℂ, IsCompact K → K ⊆ {z : ℂ | z.re < b} →
      TendstoUniformlyOn F (adjointSeriesFun a b Λ u f) atTop K := fun K hK hKb ↦ by
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact tendstoUniformlyOn_empty
    · obtain ⟨z₀, hz₀K, hz₀max⟩ := hK.exists_isMaxOn hKne Complex.continuous_re.continuousOn
      have hAb : z₀.re < b := hKb hz₀K
      let ε : ℝ := min (b - z₀.re) δ / 2
      have hε : 0 < ε := half_pos (lt_min (sub_pos.mpr hAb) hδ)
      have hεA : ε < b - z₀.re := by
        dsimp only [ε]
        linarith [min_le_left (b - z₀.re) δ, sub_pos.mpr hAb]
      have hεδ : ε < δ := by
        dsimp only [ε]
        linarith [min_le_right (b - z₀.re) δ]
      obtain ⟨C, _, hCbd⟩ := norm_expDualAnalyticFun_le hab hΛ hε hεA
      have hgap : 0 < δ - ε := sub_pos.mpr hεδ
      have hu_sum : Summable (fun n : ℕ ↦ (‖f‖ * Real.sqrt (b - a) * C) *
          Real.exp (-(δ - ε) * Λ n)) :=
        (hΛ.summable_exp_neg_mul hgap).mul_left (‖f‖ * Real.sqrt (b - a) * C)
      refine tendstoUniformlyOn_tsum_nat hu_sum fun n z hzK ↦ ?_
      have he_bd : ‖expVec a b Λ n‖ ≤ Real.sqrt (b - a) * Real.exp (Λ n * b) :=
        expVec_norm_le hab.le (hΛ.pos n).le
      have hinner_bd : ‖paperInner (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b)))
          (expVec a b Λ n)‖ ≤ ‖f‖ * Real.sqrt (b - a) * Real.exp (Λ n * b) := by
        rw [paperInner_apply]
        calc ‖⟪expVec a b Λ n, (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b)))⟫_ℂ‖
            ≤ ‖expVec a b Λ n‖ * ‖f‖ := norm_inner_le_norm _ _
          _ ≤ (Real.sqrt (b - a) * Real.exp (Λ n * b)) * ‖f‖ :=
              mul_le_mul_of_nonneg_right he_bd (norm_nonneg _)
          _ = ‖f‖ * Real.sqrt (b - a) * Real.exp (Λ n * b) := by ring
      have hu_star : ‖star (u n)‖ ≤ Real.exp (-δ * Λ n) := by
        rw [norm_star]
        exact hu_bd n
      have hdual_bd : ‖expDualAnalyticFun a b Λ n z‖ ≤ C * Real.exp ((-b + ε) * Λ n) :=
        hCbd n z (hz₀max hzK)
      rw [norm_mul, norm_mul]
      calc ‖paperInner (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) (expVec a b Λ n)‖ *
            ‖star (u n)‖ * ‖expDualAnalyticFun a b Λ n z‖
          ≤ (‖f‖ * Real.sqrt (b - a) * Real.exp (Λ n * b)) * Real.exp (-δ * Λ n) *
              (C * Real.exp ((-b + ε) * Λ n)) := by
            refine mul_le_mul (mul_le_mul hinner_bd hu_star (norm_nonneg _) (by positivity))
              hdual_bd (norm_nonneg _) (by positivity)
        _ = (‖f‖ * Real.sqrt (b - a) * C) *
              (Real.exp (Λ n * b) * Real.exp (-δ * Λ n) * Real.exp ((-b + ε) * Λ n)) := by ring
        _ = (‖f‖ * Real.sqrt (b - a) * C) * Real.exp (-(δ - ε) * Λ n) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 2; ring
  have hopen : IsOpen {z : ℂ | z.re < b} := isOpen_lt Complex.continuous_re continuous_const
  have hloc : TendstoLocallyUniformlyOn F (adjointSeriesFun a b Λ u f) atTop
      {z : ℂ | z.re < b} :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hopen).mpr fun K hKb hK ↦ hunif K hK hKb
  have hFdiff : ∀ᶠ N in atTop, DifferentiableOn ℂ (F N) {z : ℂ | z.re < b} :=
    Eventually.of_forall fun N ↦ by
      dsimp only [F]
      refine DifferentiableOn.fun_sum fun n _ ↦ ?_
      have hrn : DifferentiableOn ℂ (expDualAnalyticFun a b Λ n) {z : ℂ | z.re < b} :=
        (expDualAnalyticFun_isHalfPlaneDirichletSeries hab hΛ n).1.1.differentiableOn
      exact hrn.const_mul _
  have hdiff : DifferentiableOn ℂ (adjointSeriesFun a b Λ u f) {z : ℂ | z.re < b} :=
    hloc.differentiableOn hFdiff hopen
  exact ⟨hdiff.analyticOnNhd hopen, hunif⟩

/-- **Lemma 4.4 (II & III)**: the series `∑ n, (⟨f, e_n⟩ * star (u n)) • r_n` converges in
`L²(a, b)` inside `expClosedSpan a b Λ` to `(synthesisOp a b Λ u).adjoint f`. -/
theorem hasSum_adjoint_series {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ} (hΛ : lkCondition Λ)
    {δ : ℝ} (hδ : 0 < δ) {u : ℕ → ℂ} (hu_bd : ∀ n : ℕ, ‖u n‖ ≤ Real.exp (-δ * Λ n))
    (f : expClosedSpan a b Λ) :
    HasSum
      (fun n : ℕ ↦
        (paperInner (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) (expVec a b Λ n) * star (u n)) •
          expClosedSpanDualVec a b Λ n)
      ((synthesisOp a b Λ u).adjoint f) := by
  let V : ℕ → expClosedSpan a b Λ := fun n ↦
    (paperInner (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) (expVec a b Λ n) * star (u n)) •
      expClosedSpanDualVec a b Λ n
  obtain ⟨M, _, hMbd⟩ := expDualVec_norm_le hab hΛ (half_pos hδ)
  have hnorm_sum : Summable (fun n : ℕ ↦ ‖V n‖) := by
    have hbd : ∀ n : ℕ, ‖V n‖ ≤ (‖f‖ * Real.sqrt (b - a) * M) * Real.exp (-(δ / 2) * Λ n) :=
      fun n ↦ by
      dsimp only [V]
      rw [norm_smul, norm_mul, paperInner_apply]
      have hinner : ‖⟪expVec a b Λ n, (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b)))⟫_ℂ‖ ≤
          Real.sqrt (b - a) * Real.exp (Λ n * b) * ‖f‖ :=
        (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (expVec_norm_le hab.le (hΛ.pos n).le) (norm_nonneg _))
      have hu_star : ‖star (u n)‖ ≤ Real.exp (-δ * Λ n) := by
        rw [norm_star]; exact hu_bd n
      have hdual : ‖expClosedSpanDualVec a b Λ n‖ ≤ M * Real.exp ((-b + δ / 2) * Λ n) := by
        change ‖expDualVec a b Λ n‖ ≤ _; exact hMbd n
      calc ‖⟪expVec a b Λ n, (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b)))⟫_ℂ‖ * ‖star (u n)‖ *
            ‖expClosedSpanDualVec a b Λ n‖
          ≤ (Real.sqrt (b - a) * Real.exp (Λ n * b) * ‖f‖) * Real.exp (-δ * Λ n) *
              (M * Real.exp ((-b + δ / 2) * Λ n)) :=
            mul_le_mul (mul_le_mul hinner hu_star (norm_nonneg _) (by positivity))
              hdual (norm_nonneg _) (by positivity)
        _ = (‖f‖ * Real.sqrt (b - a) * M) *
              (Real.exp (Λ n * b) * Real.exp (-δ * Λ n) * Real.exp ((-b + δ / 2) * Λ n)) := by ring
        _ = (‖f‖ * Real.sqrt (b - a) * M) * Real.exp (-(δ / 2) * Λ n) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
    have hu : Summable (fun n : ℕ ↦ (‖f‖ * Real.sqrt (b - a) * M) * Real.exp (-(δ / 2) * Λ n)) :=
      (hΛ.summable_exp_neg_mul (half_pos hδ)).mul_left _
    exact hu.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd
  have hsumV : Summable V := Summable.of_norm hnorm_sum
  let g_f : expClosedSpan a b Λ := ∑' n : ℕ, V n
  have hinner_eq : ∀ h : expClosedSpan a b Λ, ⟪h, g_f⟫_ℂ = ⟪h, (synthesisOp a b Λ u).adjoint f⟫_ℂ :=
    fun h ↦ by
    have hTh := hasSum_synthesisOp_apply hab hΛ hδ hu_bd h
    have hsum1 : HasSum
        (fun n : ℕ ↦
          ⟪(paperInner (h : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) (expDualVec a b Λ n) * u n) •
              expClosedSpanVec a b Λ n, f⟫_ℂ)
        ⟪synthesisOp a b Λ u h, f⟫_ℂ :=
      (innerSLFlip ℂ f).hasSum hTh
    have hsum2 : HasSum
        (fun n : ℕ ↦ ⟪h, V n⟫_ℂ)
        ⟪h, g_f⟫_ℂ :=
      (innerSL ℂ h).hasSum hsumV.hasSum
    have hterm_eq : (fun n : ℕ ↦
        ⟪(paperInner (h : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) (expDualVec a b Λ n) * u n) •
            expClosedSpanVec a b Λ n, f⟫_ℂ) =
        fun n : ℕ ↦ ⟪h, V n⟫_ℂ := by
      ext n
      dsimp only [V]
      rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_mul, paperInner_apply,
        paperInner_apply]
      have hconj : star ⟪expDualVec a b Λ n, (h : Lp ℂ 2 (volume.restrict (Set.Ioo a b)))⟫_ℂ =
          ⟪h, expClosedSpanDualVec a b Λ n⟫_ℂ := by
        change star ⟪(expClosedSpanDualVec a b Λ n : Lp ℂ 2 (volume.restrict (Set.Ioo a b))),
          (h : Lp ℂ 2 (volume.restrict (Set.Ioo a b)))⟫_ℂ = _
        rw [← starRingEnd_apply, inner_conj_symm]
        rfl
      have hconj2 : ⟪expClosedSpanVec a b Λ n, f⟫_ℂ =
          ⟪expVec a b Λ n, (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b)))⟫_ℂ := rfl
      rw [hconj, hconj2]
      ring
    rw [hterm_eq] at hsum1
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact (hsum2.unique hsum1).trans rfl
  have heq : g_f = (synthesisOp a b Λ u).adjoint f := by
    have h0 : ⟪g_f - (synthesisOp a b Λ u).adjoint f,
        g_f - (synthesisOp a b Λ u).adjoint f⟫_ℂ = 0 := by
      rw [inner_sub_right, hinner_eq, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  rw [← heq]
  exact hsumV.hasSum

/-- **Lemma 4.4 (III)**: `⟪synthesisOp a b Λ u h, f⟫_ℂ = ⟪h, (synthesisOp a b Λ u).adjoint f⟫_ℂ`
and equivalently in first-slot-linear `paperInner` notation. -/
theorem inner_synthesisOp_eq_inner_adjoint (a b : ℝ) (Λ : ℕ → ℝ) (u : ℕ → ℂ)
    (h f : expClosedSpan a b Λ) :
    paperInner ((synthesisOp a b Λ u h : expClosedSpan a b Λ) :
        Lp ℂ 2 (volume.restrict (Set.Ioo a b))) (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) =
      paperInner (h : Lp ℂ 2 (volume.restrict (Set.Ioo a b)))
        (((synthesisOp a b Λ u).adjoint f : expClosedSpan a b Λ) :
          Lp ℂ 2 (volume.restrict (Set.Ioo a b))) := by
  rw [paperInner_apply, paperInner_apply]
  change ⟪f, synthesisOp a b Λ u h⟫_ℂ = ⟪(synthesisOp a b Λ u).adjoint f, h⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_left]

private lemma adjoint_partial_sum_ae_subinterval {a b b' : ℝ} (hab : a < b) (hb'b : b' < b)
    {Λ : ℕ → ℝ} (hΛ : lkCondition Λ) (c : ℕ → ℂ) (N : ℕ) :
    ((∑ n ∈ Finset.range N, c n • expDualVec a b Λ n :
        Lp ℂ 2 (volume.restrict (Set.Ioo a b))) : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo a b')]
      fun t : ℝ ↦ ∑ n ∈ Finset.range N, c n * expDualAnalyticFun a b Λ n (t : ℂ) := by
  induction N with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right hb'b.le)
        (Lp.coeFn_zero ℂ 2 (volume.restrict (Set.Ioo a b)))
  | @succ N ih =>
      let SN : ℕ → Lp ℂ 2 (volume.restrict (Set.Ioo a b)) := fun k ↦
        ∑ n ∈ Finset.range k, c n • expDualVec a b Λ n
      have hadd : (SN (N + 1) : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo a b)]
          fun t : ℝ ↦ (SN N : ℝ → ℂ) t + c N * (expDualVec a b Λ N : ℝ → ℂ) t := by
        filter_upwards [Lp.coeFn_add (SN N) (c N • expDualVec a b Λ N),
          Lp.coeFn_smul (c N) (expDualVec a b Λ N)] with t hadd' hsmul'
        change ((∑ n ∈ Finset.range (N + 1), c n • expDualVec a b Λ n :
            Lp ℂ 2 (volume.restrict (Set.Ioo a b))) : ℝ → ℂ) t = _
        rw [Finset.sum_range_succ, hadd', Pi.add_apply, hsmul', Pi.smul_apply, smul_eq_mul]
      have hadd_sub := ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right hb'b.le) hadd
      have hdual_sub := ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right hb'b.le)
        (expDualAnalyticFun_isHalfPlaneDirichletSeries hab hΛ N).2
      filter_upwards [hadd_sub, ih, hdual_sub] with t ht hih hdt
      change (SN (N + 1) : ℝ → ℂ) t = _ at ht
      rw [ht, hih, hdt, Finset.sum_range_succ]

private lemma adjoint_subinterval_norm_sub_le {a b b' : ℝ} (hb'b : b' < b)
    (g Lp_adj SN : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) :
    g = Lp_adj →
      ∫ t : ℝ in Set.Ioo a b', ‖(g : ℝ → ℂ) t - (SN : ℝ → ℂ) t‖ ^ 2 ≤ ‖g - SN‖ ^ 2 := by
  rintro rfl
  have hfull_int : IntegrableOn (fun t : ℝ ↦ ‖(g : ℝ → ℂ) t - (SN : ℝ → ℂ) t‖ ^ 2)
      (Set.Ioo a b) volume := by
    have hm := (Lp.memLp g).sub (Lp.memLp SN)
    exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hmono := setIntegral_mono_set hfull_int (.of_forall fun _ ↦ sq_nonneg _)
    (Eventually.of_forall (Set.Ioo_subset_Ioo_right hb'b.le))
  have hnorm_eq : ∫ t : ℝ in Set.Ioo a b, ‖(g : ℝ → ℂ) t - (SN : ℝ → ℂ) t‖ ^ 2 = ‖g - SN‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
    have hae : (fun t : ℝ ↦ ⟪(g - SN) t, (g - SN) t⟫_ℂ) =ᵐ[volume.restrict (Set.Ioo a b)]
        fun t : ℝ ↦ ((‖(g : ℝ → ℂ) t - (SN : ℝ → ℂ) t‖ ^ 2 : ℝ) : ℂ) := by
      filter_upwards [Lp.coeFn_sub g SN] with t ht
      rw [ht, Pi.sub_apply, inner_self_eq_norm_sq_to_K]
      simp
    rw [integral_congr_ae hae, RCLike.re_to_complex, integral_complex_ofReal, Complex.ofReal_re]
  exact hmono.trans_eq hnorm_eq

private lemma adjoint_ae_eq_subinterval {a b b' : ℝ} (hab : a < b) (hab' : a < b') (hb'b : b' < b)
    {Λ : ℕ → ℝ} (hΛ : lkCondition Λ) {δ : ℝ} (hδ : 0 < δ) {u : ℕ → ℂ}
    (hu_bd : ∀ n : ℕ, ‖u n‖ ≤ Real.exp (-δ * Λ n)) (f : expClosedSpan a b Λ) :
    (((synthesisOp a b Λ u).adjoint f : expClosedSpan a b Λ) : ℝ → ℂ) =ᵐ[
        volume.restrict (Set.Ioo a b')]
      fun t : ℝ ↦ adjointSeriesFun a b Λ u f (t : ℂ) := by
  have han := adjointSeriesFun_isHalfPlaneDirichlet hab hΛ hδ hu_bd f
  let K : Set ℂ := (fun t : ℝ ↦ (t : ℂ)) '' Set.Icc a b'
  have hK_comp : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hK_sub : K ⊆ {z : ℂ | z.re < b} := by
    rintro _ ⟨t, ht, rfl⟩
    simp only [Set.mem_ofPred_eq, Complex.ofReal_re]
    exact ht.2.trans_lt hb'b
  have hcont_g : ContinuousOn (fun t : ℝ ↦ adjointSeriesFun a b Λ u f (t : ℂ)) (Set.Icc a b') :=
    han.1.continuousOn.comp Complex.continuous_ofReal.continuousOn fun t ht ↦ hK_sub ⟨t, ht, rfl⟩
  have hg_mem : MemLp (fun t : ℝ ↦ adjointSeriesFun a b Λ u f (t : ℂ)) 2
      (volume.restrict (Set.Ioo a b')) := by
    have hae : AEStronglyMeasurable (fun t : ℝ ↦ adjointSeriesFun a b Λ u f (t : ℂ))
        (volume.restrict (Set.Ioo a b')) :=
      (hcont_g.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
    rw [memLp_two_iff_integrable_sq_norm hae]
    exact ((hcont_g.norm.pow 2).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  let c : ℕ → ℂ := fun n ↦
    paperInner (f : Lp ℂ 2 (volume.restrict (Set.Ioo a b))) (expVec a b Λ n) * star (u n)
  let SN_full : ℕ → Lp ℂ 2 (volume.restrict (Set.Ioo a b)) := fun N ↦
    ∑ n ∈ Finset.range N, c n • expDualVec a b Λ n
  let adjLp : Lp ℂ 2 (volume.restrict (Set.Ioo a b)) := (synthesisOp a b Λ u).adjoint f
  have hSN_full_tend : Tendsto SN_full atTop (𝓝 adjLp) := by
    have hsum := ((expClosedSpan a b Λ).subtypeL).hasSum
      (hasSum_adjoint_series hab hΛ hδ hu_bd f)
    simpa [SN_full, adjLp, c, coe_expClosedSpanDualVec] using hsum.tendsto_sum_nat
  have hf_mem : MemLp (adjLp : ℝ → ℂ) 2 (volume.restrict (Set.Ioo a b')) :=
    (Lp.memLp adjLp).mono_measure
      (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hb'b.le) (le_refl _))
  have hfg_int : IntegrableOn (fun t : ℝ ↦
        ‖(adjLp : ℝ → ℂ) t - adjointSeriesFun a b Λ u f (t : ℂ)‖ ^ 2)
      (Set.Ioo a b') volume :=
    (memLp_two_iff_integrable_sq_norm (hf_mem.sub hg_mem).aestronglyMeasurable).mp
      (hf_mem.sub hg_mem)
  have hint0 : ∫ t : ℝ in Set.Ioo a b',
      ‖(adjLp : ℝ → ℂ) t - adjointSeriesFun a b Λ u f (t : ℂ)‖ ^ 2 = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun _ ↦ sq_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    let η₁ : ℝ := Real.sqrt (ε / 4)
    have hη₁ : 0 < η₁ := Real.sqrt_pos.mpr (by positivity)
    let η₂ : ℝ := Real.sqrt (ε / (4 * (b' - a)))
    have hη₂ : 0 < η₂ := Real.sqrt_pos.mpr (div_pos hε (by linarith [sub_pos.mpr hab']))
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_nhds.mp hSN_full_tend η₁ hη₁).exists_forall_of_atTop
    obtain ⟨N₂, hN₂⟩ :=
      (Metric.tendstoUniformlyOn_iff.mp (han.2 K hK_comp hK_sub) η₂ hη₂).exists_forall_of_atTop
    let N : ℕ := max N₁ N₂
    have h1 : ‖adjLp - SN_full N‖ < η₁ := by
      simpa [dist_eq_norm, norm_sub_rev] using hN₁ N (le_max_left _ _)
    have h2 : ∀ t ∈ Set.Ioo a b',
        ‖(∑ n ∈ Finset.range N, c n * expDualAnalyticFun a b Λ n (t : ℂ)) -
          adjointSeriesFun a b Λ u f (t : ℂ)‖ < η₂ := fun t ht ↦ by
      have hmemK : (t : ℂ) ∈ K := ⟨t, Set.Ioo_subset_Icc_self ht, rfl⟩
      have hd := hN₂ N (le_max_right _ _) (t : ℂ) hmemK
      rwa [Complex.dist_eq, norm_sub_rev] at hd
    have hSN_mem : MemLp (SN_full N : ℝ → ℂ) 2 (volume.restrict (Set.Ioo a b')) :=
      (Lp.memLp (SN_full N)).mono_measure
        (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hb'b.le) (le_refl _))
    have hfSN_int : IntegrableOn (fun t : ℝ ↦ ‖(adjLp : ℝ → ℂ) t - SN_full N t‖ ^ 2)
        (Set.Ioo a b') volume :=
      (memLp_two_iff_integrable_sq_norm (hf_mem.sub hSN_mem).aestronglyMeasurable).mp
        (hf_mem.sub hSN_mem)
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ 2 * η₂ ^ 2) (Set.Ioo a b') volume :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    have hae_le : (fun t : ℝ ↦ ‖(adjLp : ℝ → ℂ) t - adjointSeriesFun a b Λ u f (t : ℂ)‖ ^ 2) ≤ᵐ[
        volume.restrict (Set.Ioo a b')]
        fun t : ℝ ↦ 2 * ‖(adjLp : ℝ → ℂ) t - SN_full N t‖ ^ 2 + 2 * η₂ ^ 2 := by
      filter_upwards [adjoint_partial_sum_ae_subinterval hab hb'b hΛ c N,
        ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
      have htri : ‖(adjLp : ℝ → ℂ) t - adjointSeriesFun a b Λ u f (t : ℂ)‖ ≤
          ‖(adjLp : ℝ → ℂ) t - SN_full N t‖ + η₂ := by
        have hsplit : (adjLp : ℝ → ℂ) t - adjointSeriesFun a b Λ u f (t : ℂ) =
            ((adjLp : ℝ → ℂ) t - SN_full N t) +
              ((∑ n ∈ Finset.range N, c n * expDualAnalyticFun a b Λ n (t : ℂ)) -
                adjointSeriesFun a b Λ u f (t : ℂ)) := by
          rw [← ht]
          ring
        rw [hsplit]
        exact (norm_add_le _ _).trans (add_le_add le_rfl (h2 t ht_mem).le)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖(adjLp : ℝ → ℂ) t - SN_full N t‖ - η₂)]
    have hint_le := integral_mono_ae hfg_int ((hfSN_int.const_mul 2).add hconst_int) hae_le
    dsimp only [Pi.add_apply] at hint_le
    have hconst_eval : ∫ _t : ℝ in Set.Ioo a b', 2 * η₂ ^ 2 = (b' - a) * (2 * η₂ ^ 2) := by
      rw [setIntegral_const, Real.volume_real_Ioo_of_le hab'.le, smul_eq_mul]
    rw [integral_add (hfSN_int.const_mul 2) hconst_int, integral_const_mul, hconst_eval] at hint_le
    have h1sq : ‖adjLp - SN_full N‖ ^ 2 ≤ ε / 4 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h1.le 2
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have h2sq : (b' - a) * (2 * η₂ ^ 2) = ε / 2 := by
      rw [Real.sq_sqrt (div_pos hε (by linarith [sub_pos.mpr hab'])).le]
      have hba : b' - a ≠ 0 := (sub_pos.mpr hab').ne'
      field_simp; ring
    have hnorm_sub := adjoint_subinterval_norm_sub_le hb'b adjLp adjLp (SN_full N) rfl
    calc ∫ t : ℝ in Set.Ioo a b', ‖(adjLp : ℝ → ℂ) t - adjointSeriesFun a b Λ u f (t : ℂ)‖ ^ 2
        ≤ (2 * ∫ t : ℝ in Set.Ioo a b', ‖(adjLp : ℝ → ℂ) t - SN_full N t‖ ^ 2) +
            (b' - a) * (2 * η₂ ^ 2) := hint_le
      _ ≤ 2 * (ε / 4) + ε / 2 := by
          rw [h2sq]
          gcongr
          exact hnorm_sub.trans h1sq
      _ = ε := by ring
  have hae_sq : (fun t : ℝ ↦ ‖(adjLp : ℝ → ℂ) t - adjointSeriesFun a b Λ u f (t : ℂ)‖ ^ 2) =ᵐ[
      volume.restrict (Set.Ioo a b')] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) hfg_int).mp hint0
  filter_upwards [hae_sq] with t ht
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ht))

/-- `(synthesisOp a b Λ u).adjoint f` agrees almost everywhere on `(a, b)` with
`t ↦ adjointSeriesFun a b Λ u f (t : ℂ)`. -/
theorem adjoint_ae_eq_adjointSeriesFun {a b : ℝ} (hab : a < b) {Λ : ℕ → ℝ} (hΛ : lkCondition Λ)
    {δ : ℝ} (hδ : 0 < δ) {u : ℕ → ℂ} (hu_bd : ∀ n : ℕ, ‖u n‖ ≤ Real.exp (-δ * Λ n))
    (f : expClosedSpan a b Λ) :
    (((synthesisOp a b Λ u).adjoint f : expClosedSpan a b Λ) :
        Lp ℂ 2 (volume.restrict (Set.Ioo a b))) =ᵐ[volume.restrict (Set.Ioo a b)]
      fun t : ℝ ↦ adjointSeriesFun a b Λ u f (t : ℂ) := by
  let bseq : ℕ → ℝ := fun m ↦ b - (b - a) / ((m : ℝ) + 2)
  have hsub_ae : ∀ m : ℕ,
      (((synthesisOp a b Λ u).adjoint f : expClosedSpan a b Λ) : ℝ → ℂ)
        =ᵐ[volume.restrict (Set.Ioo a (bseq m))]
        fun t : ℝ ↦ adjointSeriesFun a b Λ u f (t : ℂ) := fun m ↦ by
    have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have habm : a < bseq m := by
      dsimp only [bseq]
      have hdiv : (b - a) / ((m : ℝ) + 2) < b - a :=
        div_lt_self (sub_pos.mpr hab) (by linarith [Nat.cast_nonneg (α := ℝ) m])
      linarith
    have hbmb : bseq m < b := by
      dsimp only [bseq]
      linarith [div_pos (sub_pos.mpr hab) hm_pos]
    exact adjoint_ae_eq_subinterval hab habm hbmb hΛ hδ hu_bd f
  have hunion : (⋃ m : ℕ, Set.Ioo a (bseq m)) = Set.Ioo a b := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_Ioo]
    constructor
    · rintro ⟨m, hta, htb⟩
      have hdiv_pos : 0 < (b - a) / ((m : ℝ) + 2) := div_pos (sub_pos.mpr hab) (by positivity)
      exact ⟨hta, by linarith⟩
    · rintro ⟨hta, htb⟩
      obtain ⟨m, hm⟩ := exists_nat_gt ((b - a) / (b - t))
      refine ⟨m, hta, ?_⟩
      have hbt : 0 < b - t := sub_pos.mpr htb
      have hm2 : (b - a) / (b - t) < (m : ℝ) + 2 := lt_trans hm (by linarith)
      have hdiv : (b - a) / ((m : ℝ) + 2) < b - t := (div_lt_comm₀ hbt (by positivity)).mp hm2
      dsimp only [bseq]
      linarith
  have hev : ∀ᵐ t ∂volume.restrict (⋃ m : ℕ, Set.Ioo a (bseq m)),
      (((synthesisOp a b Λ u).adjoint f : expClosedSpan a b Λ) : ℝ → ℂ) t =
        adjointSeriesFun a b Λ u f (t : ℂ) :=
    (ae_restrict_iUnion_iff (fun m ↦ Set.Ioo a (bseq m))
      (fun t ↦ (((synthesisOp a b Λ u).adjoint f : expClosedSpan a b Λ) : ℝ → ℂ) t =
        adjointSeriesFun a b Λ u f (t : ℂ))).mpr hsub_ae
  rwa [hunion] at hev

end AdjointRepresentation

end Papers.arxiv_2401_01132
