module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liejun Shen, Marco Squassina, Xiaoyu Zeng,
   "Infinitely many solutions for a class of fractional Schrodinger equations coupled with
   neutral scalar field", arXiv:2402.12006, https://arxiv.org/abs/2402.12006. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_12006.Reduction

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Euler–Lagrange Functional `φ`, Weak Continuity of `G` and `G'`, and Definition 2.1

This module completes the variational setup for Shen, Squassina, and Zeng (`arXiv:2402.12006`,
Section 2.1, lines 570–605):

1. Weak sequential continuity of `nonlinFunctional` (`G`) and operator-norm convergence of
   `nonlinDerivCLM` (`G'(u_n) → G'(u₀)`) along weakly convergent sequences `u_n ⇀ u₀` in
   `H^s(ℝ³)`, established via a 3-way decomposition of `g ∈ L^{q₀}(ℝ³)` into spatial tail,
   large-value truncation, and a bounded compactly supported core controlled by local Rellich
   compactness (`PaperLib.RealFracSobolev.tendsto_setIntegral_abs_sub_rpow_zero_of_weak`).
2. The full Euler–Lagrange functional `φ` (`energyFunctional`), its derivative `φ'`
   (`energyDeriv`, `energyDerivCLM`), `C¹` Fréchet smoothness, evenness, the scaling identity
   `φ(u) - (1/2) φ'(u)[u] = (1/4) Ψ(u) + (1/2 - 1/q) ∫ g(x)|u|^q dx`, weak sequential
   continuity of `φ'(·)[ψ]`, and weak upper semicontinuity of `-(1/2) ‖Pu‖_X²`.
3. Definition 2.1 (`IsWeakSolutionEq1`, `IsWeakSolutionSystem`, together with the faithful
   literal form `IsWeakSolutionEq1Literal` recording the `+ K(x) φ_u u v` sign typo in the
   source) and equivalence with critical points `fderiv ℝ φ u = 0`.

## Main declarations

* `Papers.arxiv_2402_12006.tendsto_nonlinFunctional_of_weak`: weak sequential continuity of `G`.
* `Papers.arxiv_2402_12006.tendsto_norm_nonlinDerivCLM_sub_zero_of_weak`,
  `Papers.arxiv_2402_12006.tendsto_fderiv_nonlinFunctional_of_weak`,
  `Papers.arxiv_2402_12006.tendsto_nonlinDeriv_of_weak`,
  `Papers.arxiv_2402_12006.tendsto_nonlinDeriv_sub_test_zero_of_weak`: weak-to-norm and
  test-sequence convergence of `G'`.
* `Papers.arxiv_2402_12006.energyFunctional`, `Papers.arxiv_2402_12006.energyDeriv`,
  `Papers.arxiv_2402_12006.energyDerivCLM`: full Euler–Lagrange functional `φ` and `φ'`.
* `Papers.arxiv_2402_12006.hasFDerivAt_energyFunctional`,
  `Papers.arxiv_2402_12006.contDiff_energyFunctional`,
  `Papers.arxiv_2402_12006.energyFunctional_even`,
  `Papers.arxiv_2402_12006.energyFunctional_sub_half_energyDeriv_self`,
  `Papers.arxiv_2402_12006.tendsto_energyDeriv_of_weak`,
  `Papers.arxiv_2402_12006.le_neg_half_specNorm_sq_of_weak`: variational properties of `φ`.
* `Papers.arxiv_2402_12006.IsWeakSolutionEq1`,
  `Papers.arxiv_2402_12006.IsWeakSolutionEq1Literal`,
  `Papers.arxiv_2402_12006.IsWeakSolutionSystem`,
  `Papers.arxiv_2402_12006.isWeakSolutionSystem_iff_fderiv_eq_zero`: Definition 2.1 and its
  critical-point characterization.

## Source correspondence

* `LMX24.tex` (`\subsection{Formulation of problem}`,
  lines 570–605):
  * Functional Eq. (13) (lines 575–577): `energyFunctional`.
  * Derivative formula `φ'(u)[v]` (lines 583–585): `energyDeriv`, `hasFDerivAt_energyFunctional`.
  * Definition 2.1 (lines 588–599): `IsWeakSolutionEq1`, `IsWeakSolutionEq1Literal`,
    `IsWeakSolutionSystem`.

## Formalization Notes

* Definition 2.1(2) (`LMX24.tex:596`) prints `+ K(x) φ_u u v` instead of `- K(x) φ_u u v`, which
  is inconsistent with Eq. (1), Eq. (12), and `φ'(u)[v]`
  (`LMX24.tex:583-584`). Both `IsWeakSolutionEq1` (the intended `- K(x) φ_u u v` equation) and
  `IsWeakSolutionEq1Literal` (the literal `+ K(x) φ_u u v` formula) are defined here.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped BesselPotentialSpace ENNReal InnerProductSpace Real Topology

namespace Papers.arxiv_2402_12006

/-! ### Weak Sequential Continuity of `G` and `G'` -/

section WeakContinuityNonlinearity

private lemma memLp_critExp_hs' {s : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (u : Hs s) :
    MemLp u.toLp (ENNReal.ofReal (critExp s)) volume := by
  have hs_pos : 0 < s := by linarith
  have hN : 2 * s < Module.finrank ℝ R3 := by
    rw [finrank_euclideanSpace_fin]; norm_num; linarith
  rw [critExp_eq, ← PaperLib.RealFracSobolev.critExpENN_def]
  exact PaperLib.RealFracSobolev.memLp_critExp hs_pos hN u

private lemma exists_eLpNorm_critExp_le_mul_norm' {s : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Hs s,
      (eLpNorm u.toLp (ENNReal.ofReal (critExp s)) volume).toReal ≤ C * ‖u‖ := by
  have hs_pos : 0 < s := by linarith
  have hN : 2 * s < Module.finrank ℝ R3 := by
    rw [finrank_euclideanSpace_fin]; norm_num; linarith
  obtain ⟨C, hC_pos, hC⟩ := PaperLib.RealFracSobolev.exists_eLpNorm_le_mul_norm (E := R3)
    hs_pos hN (by linarith [two_lt_critExp hs₀ hs₁] : (2 : ℝ) ≤ critExp s) le_rfl
  refine ⟨C, hC_pos, fun u ↦ ?_⟩
  have h' := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (hC u)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_pos.le,
    ENNReal.toReal_ofReal (norm_nonneg u)] at h'

private lemma memLp_abs' {μ : Measure R3} {f : R3 → ℝ} {p : ℝ≥0∞} (hf : MemLp f p μ) :
    MemLp (fun x ↦ |f x|) p μ := by
  simpa only [← Real.norm_eq_abs] using hf.norm

private lemma eLpNorm_abs_eq' {μ : Measure R3} (f : R3 → ℝ) (p : ℝ≥0∞)
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun x ↦ |f x|) p μ = eLpNorm f p μ := by
  simpa only [← Real.norm_eq_abs] using eLpNorm_norm f hf

private lemma abs_integral_mul_le_of_holder' {μ : Measure R3} {p₁ p₂ : ℝ≥0∞}
    [ENNReal.HolderConjugate p₁ p₂] {f F : R3 → ℝ} (hf : MemLp f p₁ μ) (hF : MemLp F p₂ μ) :
    Integrable (fun x : R3 ↦ f x * F x) μ ∧
      |∫ x : R3, f x * F x ∂μ| ≤ (eLpNorm f p₁ μ).toReal * (eLpNorm F p₂ μ).toReal := by
  have hint : Integrable (fun x : R3 ↦ f x * F x) μ := hf.integrable_mul hF
  refine ⟨hint, ?_⟩
  have hmul_le : eLpNorm (fun x : R3 ↦ f x * F x) 1 μ ≤ eLpNorm f p₁ μ * eLpNorm F p₂ μ :=
    eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := f) (f := F) one_pos
  have h_eq_norm : ∫ x : R3, ‖f x * F x‖ ∂μ =
      (eLpNorm (fun x : R3 ↦ f x * F x) 1 μ).toReal := by
    rw [integral_norm_eq_lintegral_eNorm hint.aestronglyMeasurable,
      ← eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable]
  have htop := ENNReal.mul_ne_top hf.eLpNorm_lt_top.ne hF.eLpNorm_lt_top.ne
  calc |∫ x : R3, f x * F x ∂μ|
      = ‖∫ x : R3, f x * F x ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x : R3, ‖f x * F x‖ ∂μ := norm_integral_le_integral_norm _
    _ = (eLpNorm (fun x : R3 ↦ f x * F x) 1 μ).toReal := h_eq_norm
    _ ≤ (eLpNorm f p₁ μ * eLpNorm F p₂ μ).toReal := ENNReal.toReal_mono htop hmul_le
    _ = (eLpNorm f p₁ μ).toReal * (eLpNorm F p₂ μ).toReal := ENNReal.toReal_mul

private lemma tendsto_eLpNorm_indicator_zero {p : ℝ} (hp : 0 < p) {g : R3 → ℝ}
    (hg : MemLp g (ENNReal.ofReal p) volume) {S : ℕ → Set R3}
    (hS : ∀ m : ℕ, MeasurableSet (S m))
    (hvan : ∀ x : R3, ∃ N : ℕ, ∀ m : ℕ, N ≤ m → x ∉ S m) :
    Tendsto (fun m : ℕ ↦ (eLpNorm ((S m).indicator g) (ENNReal.ofReal p) volume).toReal)
      atTop (𝓝 0) := by
  let F : ℕ → R3 → ℝ := fun m x ↦ |(S m).indicator g x| ^ p
  have hp0' : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hint_g : Integrable (fun x : R3 ↦ |g x| ^ p) volume := by
    have h := hg.integrable_norm_rpow hp0' ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hp.le] at h
  have hgm : ∀ m : ℕ, MemLp ((S m).indicator g) (ENNReal.ofReal p) volume := fun m ↦
    hg.indicator (hS m).nullMeasurableSet
  have hFm_int : ∀ m : ℕ, Integrable (F m) volume := fun m ↦ by
    have h := (hgm m).integrable_norm_rpow hp0' ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hp.le] at h
  have hF_int : Tendsto (fun m : ℕ ↦ ∫ x : R3, F m x) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : R3, (0 : ℝ) from by simp]
    refine tendsto_integral_of_dominated_convergence (fun x : R3 ↦ |g x| ^ p)
      (fun m ↦ (hFm_int m).aestronglyMeasurable) hint_g
      (fun m ↦ .of_forall fun x ↦ by
        dsimp only [F]
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp.le
        by_cases hx : x ∈ S m <;> simp [Set.indicator, hx, abs_nonneg])
      (.of_forall fun x ↦ by
        dsimp only [F]
        obtain ⟨N, hN⟩ := hvan x
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
        simp [Set.indicator_of_notMem (hN m hm), Real.zero_rpow hp.ne'])
  have hpow : Tendsto (fun m : ℕ ↦ (∫ x : R3, F m x) ^ (1 / p)) atTop (𝓝 0) := by
    have h1p : 0 < 1 / p := by positivity
    simpa only [Function.comp_def, Real.zero_rpow h1p.ne'] using
      (Real.continuous_rpow_const h1p.le).continuousAt.tendsto.comp hF_int
  refine hpow.congr fun m ↦ ?_
  rw [show ∫ x : R3, F m x = ∫ x : R3, ‖(S m).indicator g x‖ ^ p by simp only [F, Real.norm_eq_abs]]
  exact (integral_rpow_inv_eq_eLpNorm_toReal hp (.of_forall fun _ ↦ norm_nonneg _)
    (hgm m).norm).trans (by rw [eLpNorm_norm _ (hgm m).aestronglyMeasurable])

private lemma exists_three_way_split_lt {s q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    {g : R3 → ℝ} (hq : HasSubcritNonlinWeight s q g) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m M₀ : ℕ) (g_far g_big g_core : R3 → ℝ),
      g = g_far + g_big + g_core ∧
      HasSubcritNonlinWeight s q g_far ∧
      HasSubcritNonlinWeight s q g_big ∧
      HasSubcritNonlinWeight s q g_core ∧
      (eLpNorm g_far (ENNReal.ofReal (nonlinExp s q)) volume).toReal < δ ∧
      (eLpNorm g_big (ENNReal.ofReal (nonlinExp s q)) volume).toReal < δ ∧
      (∀ x : R3, x ∉ ball (0 : R3) (m : ℝ) → g_core x = 0) ∧
      (∀ᵐ x ∂volume, |g_core x| ≤ (ball (0 : R3) (m : ℝ)).indicator (fun _ ↦ (M₀ : ℝ)) x) := by
  have hq0_pos : 0 < nonlinExp s q := by linarith [one_lt_nonlinExp hs₀ hs₁ hq.1 hq.2.1]
  have hfar_tend := tendsto_eLpNorm_indicator_zero hq0_pos hq.2.2
    (fun m ↦ isOpen_ball.measurableSet.compl) fun x ↦ by
      obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
      refine ⟨N, fun m hm ↦ ?_⟩
      rw [Set.notMem_compl_iff, mem_ball, dist_zero_right]
      exact hN.trans_le (Nat.cast_le.mpr hm)
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp hfar_tend δ hδ
  have hm_far : (eLpNorm ((ball (0 : R3) (m : ℝ))ᶜ.indicator g)
      (ENNReal.ofReal (nonlinExp s q)) volume).toReal < δ := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] using hm m le_rfl
  let g₀ := hq.2.2.aestronglyMeasurable.mk g
  have hS_meas : ∀ M₀ : ℕ, MeasurableSet {x : R3 | (M₀ : ℝ) < |g₀ x|} := fun M₀ ↦
    measurableSet_lt measurable_const
      (continuous_abs.measurable.comp hq.2.2.aestronglyMeasurable.stronglyMeasurable_mk.measurable)
  have hbig_tend := tendsto_eLpNorm_indicator_zero hq0_pos hq.2.2 hS_meas fun x ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt |g₀ x|
    exact ⟨N, fun M₀ hM₀ ↦ not_lt.mpr (hN.le.trans (Nat.cast_le.mpr hM₀))⟩
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hbig_tend δ hδ
  have hM₀_big : (eLpNorm ({x : R3 | (M₀ : ℝ) < |g₀ x|}.indicator g)
      (ENNReal.ofReal (nonlinExp s q)) volume).toReal < δ := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] using hM₀ M₀ le_rfl
  let B := ball (0 : R3) (m : ℝ)
  let S := {x : R3 | (M₀ : ℝ) < |g₀ x|}
  have hB : MeasurableSet B := isOpen_ball.measurableSet
  have hS : MeasurableSet S := hS_meas M₀
  let g_far := Bᶜ.indicator g
  let g_big := (B ∩ S).indicator g
  let g_core := (B ∩ Sᶜ).indicator g
  have hbig_w : HasSubcritNonlinWeight s q g_big :=
    ⟨hq.1, hq.2.1, hq.2.2.indicator (hB.inter hS).nullMeasurableSet⟩
  have hle_big : eLpNorm g_big (ENNReal.ofReal (nonlinExp s q)) volume ≤
      eLpNorm (S.indicator g) (ENNReal.ofReal (nonlinExp s q)) volume := by
    refine eLpNorm_mono hbig_w.2.2.aestronglyMeasurable fun x ↦ ?_
    by_cases hxB : x ∈ B <;> by_cases hxS : x ∈ S <;>
      simp [g_big, Set.indicator, hxB, hxS]
  have hbig_lt : (eLpNorm g_big (ENNReal.ofReal (nonlinExp s q)) volume).toReal < δ :=
    (ENNReal.toReal_mono (hq.2.2.indicator hS.nullMeasurableSet).eLpNorm_lt_top.ne
      hle_big).trans_lt hM₀_big
  refine ⟨m, M₀, g_far, g_big, g_core, ?_,
    ⟨hq.1, hq.2.1, hq.2.2.indicator hB.compl.nullMeasurableSet⟩, hbig_w,
    ⟨hq.1, hq.2.1, hq.2.2.indicator (hB.inter hS.compl).nullMeasurableSet⟩,
    hm_far, hbig_lt, fun x hxB ↦ ?_, ?_⟩
  · ext x
    by_cases hxB : x ∈ B <;> by_cases hxS : x ∈ S <;>
      simp [g_far, g_big, g_core, Set.indicator, hxB, hxS]
  · dsimp only [g_core]
    exact Set.indicator_of_notMem (fun (h : x ∈ B ∩ Sᶜ) ↦ hxB h.1) g
  · filter_upwards [hq.2.2.aestronglyMeasurable.ae_eq_mk] with x hxg
    dsimp only [g_core]
    by_cases hxB : x ∈ B
    · rw [Set.indicator_of_mem hxB]
      by_cases hxS : x ∈ S
      · rw [Set.indicator_of_notMem (fun (h : x ∈ B ∩ Sᶜ) ↦ h.2 hxS), abs_zero]
        exact Nat.cast_nonneg _
      · rw [Set.indicator_of_mem (⟨hxB, hxS⟩ : x ∈ B ∩ Sᶜ), hxg]
        exact not_lt.mp hxS
    · rw [Set.indicator_of_notMem (fun (h : x ∈ B ∩ Sᶜ) ↦ hxB h.1),
        Set.indicator_of_notMem hxB, abs_zero]

private lemma eLpNorm_toReal_eq_setIntegral_rpow {p : ℝ} (hp : 0 < p) {B : Set R3}
    (hB : MeasurableSet B) {f : R3 → ℝ} (hf : MemLp f (ENNReal.ofReal p) (volume.restrict B)) :
    (eLpNorm f (ENNReal.ofReal p) (volume.restrict B)).toReal =
      (∫ x in B, |f x| ^ p) ^ (1 / p) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hint : Integrable (fun x : R3 ↦ |f x| ^ p) (volume.restrict B) := by
    simpa only [hp_toReal, Real.norm_eq_abs] using
      hf.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
  have heq : eLpNorm f (ENNReal.ofReal p) (volume.restrict B) ^ p =
      ∫⁻ x : R3, ENNReal.ofReal (|f x| ^ p) ∂(volume.restrict B) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
      hp_toReal, one_div, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  have hint_eq : (∫ x in B, |f x| ^ p) =
      (eLpNorm f (ENNReal.ofReal p) (volume.restrict B)).toReal ^ p := by
    rw [ENNReal.toReal_rpow, heq,
      ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ by positivity),
      ENNReal.toReal_ofReal (setIntegral_nonneg hB fun _ _ ↦ by positivity)]
  rw [hint_eq, ← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hp.ne', Real.rpow_one]

private lemma memLp_sub_ball_of_le_critExp {s p : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (hp₂ : 2 ≤ p) (hps : p ≤ critExp s) (B : Set R3) (u v : Hs s) :
    MemLp (fun x : R3 ↦ u.toLp x - v.toLp x) (ENNReal.ofReal p) (volume.restrict B) := by
  have hs_pos : 0 < s := by linarith
  have hN : 2 * s < Module.finrank ℝ R3 := by
    rw [finrank_euclideanSpace_fin]; norm_num; linarith
  refine ((PaperLib.RealFracSobolev.memLp_of_le_critExp hs_pos hN hp₂ hps (u - v)).restrict
    B).ae_eq (ae_restrict_of_ae ?_)
  filter_upwards [Lp.coeFn_sub u.toLp v.toLp] with x hx
  rw [PaperLib.RealFracSobolev.toLp_sub, hx, Pi.sub_apply]

private lemma memLp_sub_ball_of_lt_critExp {s p : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (hp₁ : 1 ≤ p) (hps : p < critExp s) (m : ℕ) (u v : Hs s) :
    MemLp (fun x : R3 ↦ u.toLp x - v.toLp x) (ENNReal.ofReal p)
      (volume.restrict (ball (0 : R3) (m : ℝ))) := by
  rcases le_or_gt 2 p with hp₂ | hp_lt2
  · exact memLp_sub_ball_of_le_critExp hs₀ hs₁ hp₂ hps.le _ u v
  · have hmem := memLp_sub_ball_of_le_critExp hs₀ hs₁ le_rfl (two_lt_critExp hs₀ hs₁).le
      (ball (0 : R3) (m : ℝ)) u v
    have hμ_fin : volume.restrict (ball (0 : R3) (m : ℝ)) Set.univ < ⊤ := by
      simpa [Measure.restrict_apply_univ] using
        MeasureTheory.measure_ball_lt_top (μ := (volume : Measure R3)) (x := (0 : R3))
          (r := (m : ℝ))
    have hcmp := MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (μ := volume.restrict (ball (0 : R3) (m : ℝ))) (f := fun x : R3 ↦ u.toLp x - v.toLp x)
      (p := ENNReal.ofReal p) (q := ENNReal.ofReal 2)
      (ENNReal.ofReal_le_ofReal hp_lt2.le) hmem.aestronglyMeasurable
    refine hcmp.trans_lt (ENNReal.mul_lt_top hmem.eLpNorm_lt_top ?_)
    rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by norm_num)]
    exact ENNReal.rpow_lt_top_of_nonneg (by
      have : 1 / 2 ≤ 1 / p := one_div_le_one_div_of_le (by linarith) hp_lt2.le
      linarith) hμ_fin.ne

private lemma tendsto_eLpNorm_ball_sub_zero_of_weak {s p : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (hp₁ : 1 ≤ p) (hps : p < critExp s) (m : ℕ) {u : ℕ → Hs s} {u₀ : Hs s}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (Hs s) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (Hs s) u₀))) :
    Tendsto (fun n ↦
      (eLpNorm (fun x : R3 ↦ (u n).toLp x - u₀.toLp x) (ENNReal.ofReal p)
        (volume.restrict (ball (0 : R3) (m : ℝ)))).toReal) atTop (𝓝 0) := by
  have hs_pos : 0 < s := by linarith
  have hN : 2 * s < Module.finrank ℝ R3 := by
    rw [finrank_euclideanSpace_fin]; norm_num; linarith
  have hball_meas : MeasurableSet (ball (0 : R3) (m : ℝ)) := isOpen_ball.measurableSet
  set μ := volume.restrict (ball (0 : R3) (m : ℝ))
  let d : ℕ → R3 → ℝ := fun n x ↦ (u n).toLp x - u₀.toLp x
  rcases le_or_gt 2 p with hp₂ | hp_lt₂
  · have hp_pos : 0 < p := by linarith
    have hint_tend := PaperLib.RealFracSobolev.tendsto_setIntegral_abs_sub_rpow_zero_of_weak
      hs_pos hN hp₂ hps (m : ℝ) hw
    have hpow : Tendsto (fun n : ℕ ↦ (∫ x in ball (0 : R3) (m : ℝ), |d n x| ^ p) ^ (1 / p))
        atTop (𝓝 0) := by
      have h1p : 0 < 1 / p := by positivity
      simpa only [Function.comp_def, Real.zero_rpow h1p.ne'] using
        (Real.continuous_rpow_const h1p.le).continuousAt.tendsto.comp hint_tend
    refine hpow.congr fun n ↦ ?_
    exact (eLpNorm_toReal_eq_setIntegral_rpow hp_pos hball_meas
      (memLp_sub_ball_of_le_critExp hs₀ hs₁ hp₂ hps.le _ (u n) u₀)).symm
  · have h2_crit : (2 : ℝ) < critExp s := two_lt_critExp hs₀ hs₁
    have h2_tend : Tendsto (fun n : ℕ ↦ (eLpNorm (d n) (ENNReal.ofReal 2) μ).toReal)
        atTop (𝓝 0) := by
      have hint2 := PaperLib.RealFracSobolev.tendsto_setIntegral_abs_sub_rpow_zero_of_weak
        hs_pos hN le_rfl h2_crit (m : ℝ) hw
      have hpow : Tendsto (fun n : ℕ ↦
          (∫ x in ball (0 : R3) (m : ℝ), |d n x| ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
          (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt.tendsto.comp
            hint2
      refine hpow.congr fun n ↦ ?_
      exact (eLpNorm_toReal_eq_setIntegral_rpow zero_lt_two hball_meas
        (memLp_sub_ball_of_le_critExp hs₀ hs₁ le_rfl h2_crit.le _ (u n) u₀)).symm
    let Cμ : ℝ := (μ Set.univ ^ (1 / p - 1 / 2)).toReal
    have hμ_fin : μ Set.univ < ⊤ := by
      simpa [μ, Measure.restrict_apply_univ] using
        MeasureTheory.measure_ball_lt_top (μ := (volume : Measure R3)) (x := (0 : R3))
          (r := (m : ℝ))
    have hCμ_ne : μ Set.univ ^ (1 / p - 1 / 2) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by
        have : 1 / 2 ≤ 1 / p := one_div_le_one_div_of_le (by linarith) hp_lt₂.le
        linarith) hμ_fin.ne
    have hbd : ∀ n : ℕ, (eLpNorm (d n) (ENNReal.ofReal p) μ).toReal ≤
        (eLpNorm (d n) (ENNReal.ofReal 2) μ).toReal * Cμ := fun n ↦ by
      have hmem2 := memLp_sub_ball_of_le_critExp hs₀ hs₁ le_rfl h2_crit.le
        (ball (0 : R3) (m : ℝ)) (u n) u₀
      have hcmp := MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (μ := μ) (f := d n) (p := ENNReal.ofReal p) (q := ENNReal.ofReal 2)
        (ENNReal.ofReal_le_ofReal hp_lt₂.le) hmem2.aestronglyMeasurable
      rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by norm_num)] at hcmp
      have htop : eLpNorm (d n) (ENNReal.ofReal 2) μ * μ Set.univ ^ (1 / p - 1 / 2) ≠ ⊤ :=
        ENNReal.mul_ne_top hmem2.eLpNorm_ne_top hCμ_ne
      have hreal := ENNReal.toReal_mono htop hcmp
      rwa [ENNReal.toReal_mul] at hreal
    exact squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) hbd
      (by simpa only [zero_mul] using h2_tend.mul_const Cμ)

private lemma eLpNorm_sum_abs_rpow_ball_le {s r p : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (hr : 0 < r) (hexp : (ENNReal.ofReal p)⁻¹ = ENNReal.ofReal r * (ENNReal.ofReal (critExp s))⁻¹)
    {C_crit M : ℝ} (hC_pos : 0 < C_crit)
    (hC_crit : ∀ u : Hs s,
      (eLpNorm u.toLp (ENNReal.ofReal (critExp s)) volume).toReal ≤ C_crit * ‖u‖)
    {u₁ u₂ : Hs s} (hu₁ : ‖u₁‖ ≤ M) (B : Set R3) :
    MemLp (fun x : R3 ↦ (|u₁.toLp x| + |u₂.toLp x|) ^ r) (ENNReal.ofReal p) (volume.restrict B) ∧
      (eLpNorm (fun x : R3 ↦ (|u₁.toLp x| + |u₂.toLp x|) ^ r) (ENNReal.ofReal p)
        (volume.restrict B)).toReal ≤ (C_crit * (M + ‖u₂‖)) ^ r := by
  let a : R3 → ℝ := fun x ↦ |u₁.toLp x| + |u₂.toLp x|
  have ha1 := memLp_abs' (memLp_critExp_hs' hs₀ hs₁ u₁)
  have ha2 := memLp_abs' (memLp_critExp_hs' hs₀ hs₁ u₂)
  have ha_mem : MemLp a (ENNReal.ofReal (critExp s)) (volume.restrict B) := (ha1.add ha2).restrict B
  have hmeas_f : AEStronglyMeasurable (fun x : R3 ↦ a x ^ r) (volume.restrict B) :=
    (Real.continuous_rpow_const hr.le).comp_aestronglyMeasurable ha_mem.aestronglyMeasurable
  have hnorm := TauCeti.eLpNorm_le_eLpNorm_rpow (E := ℝ) (F := ℝ) (f := a) hr.le hmeas_f hexp
    (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
        abs_of_nonneg (by positivity)])
  refine ⟨hnorm.trans_lt (ENNReal.rpow_lt_top_of_nonneg hr.le ha_mem.eLpNorm_lt_top.ne), ?_⟩
  have ha_norm : (eLpNorm a (ENNReal.ofReal (critExp s)) (volume.restrict B)).toReal ≤
      C_crit * (M + ‖u₂‖) := by
    have h1 : eLpNorm a (ENNReal.ofReal (critExp s)) (volume.restrict B) ≤
        eLpNorm u₁.toLp (ENNReal.ofReal (critExp s)) volume +
          eLpNorm u₂.toLp (ENNReal.ofReal (critExp s)) volume := by
      refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
      refine (eLpNorm_add_le (μ := (volume : Measure R3))
        (ENNReal.one_le_ofReal.mpr (by linarith [four_lt_critExp hs₀ hs₁]))).trans ?_
      rw [eLpNorm_abs_eq' _ _ (Lp.aestronglyMeasurable u₁.toLp),
        eLpNorm_abs_eq' _ _ (Lp.aestronglyMeasurable u₂.toLp)]
    have htop := ENNReal.add_ne_top.mpr ⟨(memLp_critExp_hs' hs₀ hs₁ u₁).eLpNorm_lt_top.ne,
      (memLp_critExp_hs' hs₀ hs₁ u₂).eLpNorm_lt_top.ne⟩
    have h2 := ENNReal.toReal_mono htop h1
    rw [ENNReal.toReal_add (memLp_critExp_hs' hs₀ hs₁ u₁).eLpNorm_lt_top.ne
      (memLp_critExp_hs' hs₀ hs₁ u₂).eLpNorm_lt_top.ne] at h2
    have hbd1 := (hC_crit u₁).trans (mul_le_mul_of_nonneg_left hu₁ hC_pos.le)
    linarith [hC_crit u₂]
  have htop_rpow : eLpNorm a (ENNReal.ofReal (critExp s)) (volume.restrict B) ^ r ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg hr.le ha_mem.eLpNorm_lt_top.ne).ne
  have h3 := ENNReal.toReal_mono htop_rpow hnorm
  rw [← ENNReal.toReal_rpow] at h3
  exact h3.trans (Real.rpow_le_rpow ENNReal.toReal_nonneg ha_norm hr.le)

private lemma nonlinFunctional_add_weight {s q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    {g₁ g₂ : R3 → ℝ} (hq₁ : HasSubcritNonlinWeight s q g₁) (hq₂ : HasSubcritNonlinWeight s q g₂)
    (u : Hs s) :
    nonlinFunctional q (g₁ + g₂) u = nonlinFunctional q g₁ u + nonlinFunctional q g₂ u := by
  simp only [nonlinFunctional_def, Pi.add_apply]
  have heq : (fun x : R3 ↦ (g₁ x + g₂ x) * |u.toLp x| ^ q) =
      fun x : R3 ↦ g₁ x * |u.toLp x| ^ q + g₂ x * |u.toLp x| ^ q := by ext x; ring
  rw [heq, integral_add (integrable_nonlinFunctional hs₀ hs₁ hq₁ u)
    (integrable_nonlinFunctional hs₀ hs₁ hq₂ u), mul_add]

private lemma nonlinDeriv_add_weight {s q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    {g₁ g₂ : R3 → ℝ} (hq₁ : HasSubcritNonlinWeight s q g₁) (hq₂ : HasSubcritNonlinWeight s q g₂)
    (u v : Hs s) :
    nonlinDeriv q (g₁ + g₂) u v = nonlinDeriv q g₁ u v + nonlinDeriv q g₂ u v := by
  simp only [nonlinDeriv_def, Pi.add_apply]
  have heq : (fun x : R3 ↦ (g₁ x + g₂ x) * (|u.toLp x| ^ (q - 2) * u.toLp x * v.toLp x)) =
      fun x : R3 ↦ g₁ x * (|u.toLp x| ^ (q - 2) * u.toLp x * v.toLp x) +
        g₂ x * (|u.toLp x| ^ (q - 2) * u.toLp x * v.toLp x) := by ext x; ring
  rw [heq, integral_add (integrable_nonlinDeriv hs₀ hs₁ hq₁ u v)
    (integrable_nonlinDeriv hs₀ hs₁ hq₂ u v)]

private lemma p_d_gt_one_lt_critExp {s q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (hq₁ : 1 < q) (hqs : q < critExp s) :
    1 < critExp s / (critExp s - q + 1) ∧ critExp s / (critExp s - q + 1) < critExp s := by
  have hcrit_pos : 0 < critExp s := by linarith [four_lt_critExp hs₀ hs₁]
  refine ⟨(one_lt_div (by linarith)).mpr (by linarith), ?_⟩
  rw [div_lt_iff₀ (by linarith)]
  exact lt_mul_of_one_lt_right hcrit_pos (by linarith)

private lemma holderConjugate_critExp_conj {s : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) :
    1 < critExp s / (critExp s - 1) ∧ critExp s / (critExp s - 1) < 4 / 3 ∧
      ENNReal.HolderConjugate (ENNReal.ofReal (critExp s / (critExp s - 1)))
        (ENNReal.ofReal (critExp s)) := by
  have h4 := four_lt_critExp hs₀ hs₁
  have hcrit_pos : 0 < critExp s := by linarith
  have hgt1 : 1 < critExp s / (critExp s - 1) := (one_lt_div (by linarith)).mpr (by linarith)
  have hlt43 : critExp s / (critExp s - 1) < 4 / 3 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  refine ⟨hgt1, hlt43, (Real.holderConjugate_iff.mpr ⟨hgt1, ?_⟩).ennrealOfReal⟩
  rw [inv_div]; field_simp; ring

private lemma nonlinFunctional_tail_bound {s q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    {g' : R3 → ℝ} (hq' : HasSubcritNonlinWeight s q g') {C_crit M : ℝ} (hC_pos : 0 < C_crit)
    (hC_crit : ∀ u : Hs s,
      (eLpNorm u.toLp (ENNReal.ofReal (critExp s)) volume).toReal ≤ C_crit * ‖u‖)
    {u u₀ : Hs s} (hu : ‖u‖ ≤ M) :
    |nonlinFunctional q g' u - nonlinFunctional q g' u₀| ≤
      (eLpNorm g' (ENNReal.ofReal (nonlinExp s q)) volume).toReal *
        ((1 / q) * ((C_crit * M) ^ q + (C_crit * ‖u₀‖) ^ q) + 1) := by
  have hq_pos : 0 < q := by linarith [hq'.1]
  have h1 := abs_nonlinFunctional_le_mul_eLpNorm hs₀ hs₁ hq' u
  have h2 := abs_nonlinFunctional_le_mul_eLpNorm hs₀ hs₁ hq' u₀
  have hu_bd := (hC_crit u).trans (mul_le_mul_of_nonneg_left hu hC_pos.le)
  have hp1 : (eLpNorm u.toLp (ENNReal.ofReal (critExp s)) volume).toReal ^ q ≤
      (C_crit * M) ^ q := Real.rpow_le_rpow ENNReal.toReal_nonneg hu_bd hq_pos.le
  have hp2 : (eLpNorm u₀.toLp (ENNReal.ofReal (critExp s)) volume).toReal ^ q ≤
      (C_crit * ‖u₀‖) ^ q := Real.rpow_le_rpow ENNReal.toReal_nonneg (hC_crit u₀) hq_pos.le
  have hq_nn : 0 ≤ (1 / q) * (eLpNorm g' (ENNReal.ofReal (nonlinExp s q)) volume).toReal :=
    mul_nonneg (by positivity) ENNReal.toReal_nonneg
  calc |nonlinFunctional q g' u - nonlinFunctional q g' u₀|
      ≤ |nonlinFunctional q g' u| + |nonlinFunctional q g' u₀| := abs_sub _ _
    _ ≤ (1 / q) * (eLpNorm g' (ENNReal.ofReal (nonlinExp s q)) volume).toReal * (C_crit * M) ^ q +
        (1 / q) * (eLpNorm g' (ENNReal.ofReal (nonlinExp s q)) volume).toReal *
          (C_crit * ‖u₀‖) ^ q :=
        add_le_add (h1.trans (mul_le_mul_of_nonneg_left hp1 hq_nn))
          (h2.trans (mul_le_mul_of_nonneg_left hp2 hq_nn))
    _ = (eLpNorm g' (ENNReal.ofReal (nonlinExp s q)) volume).toReal *
          ((1 / q) * ((C_crit * M) ^ q + (C_crit * ‖u₀‖) ^ q)) := by ring
    _ ≤ (eLpNorm g' (ENNReal.ofReal (nonlinExp s q)) volume).toReal *
          ((1 / q) * ((C_crit * M) ^ q + (C_crit * ‖u₀‖) ^ q) + 1) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ENNReal.toReal_nonneg

private lemma nonlinFunctional_core_bound {s q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    {m M₀ : ℕ} {g_core : R3 → ℝ} (hcore_w : HasSubcritNonlinWeight s q g_core)
    (hcore_out : ∀ x : R3, x ∉ ball (0 : R3) (m : ℝ) → g_core x = 0)
    (hcore_bd : ∀ᵐ x ∂volume,
      |g_core x| ≤ (ball (0 : R3) (m : ℝ)).indicator (fun _ ↦ (M₀ : ℝ)) x)
    {C_crit M : ℝ} (hC_pos : 0 < C_crit)
    (hC_crit : ∀ u : Hs s,
      (eLpNorm u.toLp (ENNReal.ofReal (critExp s)) volume).toReal ≤ C_crit * ‖u‖)
    {u u₀ : Hs s} (hu : ‖u‖ ≤ M) :
    |nonlinFunctional q g_core u - nonlinFunctional q g_core u₀| ≤
      ((M₀ : ℝ) * (C_crit * (M + ‖u₀‖)) ^ (q - 1) + 1) *
        (eLpNorm (fun x : R3 ↦ u.toLp x - u₀.toLp x)
          (ENNReal.ofReal (critExp s / (critExp s - q + 1)))
          (volume.restrict (ball (0 : R3) (m : ℝ)))).toReal := by
  have hcrit_pos : 0 < critExp s := by linarith [four_lt_critExp hs₀ hs₁]
  set B := ball (0 : R3) (m : ℝ)
  have hB : MeasurableSet B := isOpen_ball.measurableSet
  let p₁ : ℝ := critExp s / (critExp s - q + 1)
  obtain ⟨hp₁_gt1, hp₁_lt⟩ := p_d_gt_one_lt_critExp hs₀ hs₁ hcore_w.1 hcore_w.2.1
  let p₂ : ℝ := critExp s / (q - 1)
  have hp₂_gt1 : 1 < p₂ := by rw [one_lt_div (by linarith [hcore_w.1])]; linarith [hcore_w.2.1]
  have hconj_real : p₂.HolderConjugate p₁ := by
    refine Real.holderConjugate_iff.mpr ⟨hp₂_gt1, ?_⟩
    dsimp only [p₁, p₂]; rw [inv_div, inv_div]; field_simp; ring
  let _ : ENNReal.HolderConjugate (ENNReal.ofReal p₂) (ENNReal.ofReal p₁) :=
    hconj_real.ennrealOfReal
  have hin1 := (integrable_nonlinFunctional hs₀ hs₁ hcore_w u).const_mul (1 / q)
  have hin2 := (integrable_nonlinFunctional hs₀ hs₁ hcore_w u₀).const_mul (1 / q)
  have hdiff_eq : nonlinFunctional q g_core u - nonlinFunctional q g_core u₀ =
      ∫ x in B, g_core x * ((1 / q) * |u.toLp x| ^ q - (1 / q) * |u₀.toLp x| ^ q) := by
    rw [nonlinFunctional_def, nonlinFunctional_def, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub hin1 hin2]
    have hcongr : (fun x : R3 ↦ (1 / q) * (g_core x * |u.toLp x| ^ q) -
        (1 / q) * (g_core x * |u₀.toLp x| ^ q)) =
        B.indicator (fun x : R3 ↦ g_core x *
          ((1 / q) * |u.toLp x| ^ q - (1 / q) * |u₀.toLp x| ^ q)) := by
      ext x
      by_cases hxB : x ∈ B
      · simp only [Set.indicator_of_mem hxB]; ring
      · simp [Set.indicator_of_notMem hxB, hcore_out x hxB]
    rw [hcongr, integral_indicator hB]
  have hexp : (ENNReal.ofReal p₂)⁻¹ = ENNReal.ofReal (q - 1) * (ENNReal.ofReal (critExp s))⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos (by linarith), ← ENNReal.ofReal_inv_of_pos hcrit_pos,
      ← ENNReal.ofReal_mul (by linarith [hcore_w.1])]
    congr 1; dsimp only [p₂]; rw [inv_div]; ring
  have hF_sum := eLpNorm_sum_abs_rpow_ball_le hs₀ hs₁ (by linarith [hcore_w.1] : 0 < q - 1) hexp
    hC_pos hC_crit hu B (u₂ := u₀)
  have hd_mem := memLp_sub_ball_of_lt_critExp hs₀ hs₁ hp₁_gt1.le hp₁_lt m u u₀
  obtain ⟨hint_hold, hhold⟩ := abs_integral_mul_le_of_holder' hF_sum.1 (memLp_abs' hd_mem)
  rw [eLpNorm_abs_eq' _ _ hd_mem.aestronglyMeasurable] at hhold
  have hint_core : Integrable (fun x : R3 ↦ g_core x *
      ((1 / q) * |u.toLp x| ^ q - (1 / q) * |u₀.toLp x| ^ q)) (volume.restrict B) :=
    (hin1.sub hin2).integrableOn.congr_fun (fun x _ ↦ by simp only [Pi.sub_apply]; ring) hB
  have hmono : |∫ x in B, g_core x * ((1 / q) * |u.toLp x| ^ q - (1 / q) * |u₀.toLp x| ^ q)| ≤
      (M₀ : ℝ) * ∫ x in B, (|u.toLp x| + |u₀.toLp x|) ^ (q - 1) * |u.toLp x - u₀.toLp x| := by
    rw [← Real.norm_eq_abs, ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono_ae hint_core.norm (hint_hold.const_mul (M₀ : ℝ)) ?_)
    filter_upwards [ae_restrict_of_ae hcore_bd, ae_restrict_mem hB] with x hbdx hxB
    rw [Real.norm_eq_abs, abs_mul]
    rw [Set.indicator_of_mem hxB] at hbdx
    exact mul_le_mul hbdx (abs_div_rpow_sub_le hcore_w.1 (u.toLp x) (u₀.toLp x))
      (abs_nonneg _) (by positivity)
  rw [hdiff_eq]
  calc |∫ x in B, g_core x * ((1 / q) * |u.toLp x| ^ q - (1 / q) * |u₀.toLp x| ^ q)|
      ≤ (M₀ : ℝ) * ∫ x in B, (|u.toLp x| + |u₀.toLp x|) ^ (q - 1) * |u.toLp x - u₀.toLp x| :=
        hmono
    _ ≤ (M₀ : ℝ) *
          |(∫ x in B, (|u.toLp x| + |u₀.toLp x|) ^ (q - 1) * |u.toLp x - u₀.toLp x|)| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    _ ≤ (M₀ : ℝ) * ((C_crit * (M + ‖u₀‖)) ^ (q - 1) *
          (eLpNorm (fun x : R3 ↦ u.toLp x - u₀.toLp x) (ENNReal.ofReal p₁)
            (volume.restrict B)).toReal) :=
        mul_le_mul_of_nonneg_left (hhold.trans (mul_le_mul_of_nonneg_right hF_sum.2
          ENNReal.toReal_nonneg)) (by positivity)
    _ ≤ ((M₀ : ℝ) * (C_crit * (M + ‖u₀‖)) ^ (q - 1) + 1) *
          (eLpNorm (fun x : R3 ↦ u.toLp x - u₀.toLp x) (ENNReal.ofReal p₁)
            (volume.restrict B)).toReal := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
          ENNReal.toReal_nonneg

/-- Weak sequential continuity of the subcritical nonlinearity functional `G`: if `u_n ⇀ u₀` in
`H^s(ℝ³)`, then `nonlinFunctional q g (u_n) → nonlinFunctional q g u₀`. -/
theorem tendsto_nonlinFunctional_of_weak {s q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    {g : R3 → ℝ} (hq : HasSubcritNonlinWeight s q g) {u : ℕ → Hs s} {u₀ : Hs s}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (Hs s) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (Hs s) u₀))) :
    Tendsto (fun n ↦ nonlinFunctional q g (u n)) atTop (𝓝 (nonlinFunctional q g u₀)) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hw.isBounded_range_of_toWeakSpace
  obtain ⟨C_crit, hC_pos, hC_crit⟩ := exists_eLpNorm_critExp_le_mul_norm' hs₀ hs₁
  have hM_nn : 0 ≤ M := (norm_nonneg (u 0)).trans (hM (u 0) (mem_range_self 0))
  have hq_pos : 0 < q := by linarith [hq.1]
  set B_tail : ℝ := (1 / q) * ((C_crit * M) ^ q + (C_crit * ‖u₀‖) ^ q) + 1
  have hB_pos : 0 < B_tail := by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, M₀, g_far, g_big, g_core, hsplit, hfar_w, hbig_w, hcore_w,
      hfar_lt, hbig_lt, hcore_out, hcore_bd⟩ :=
    exists_three_way_split_lt hs₀ hs₁ hq (δ := ε / (4 * B_tail)) (by positivity)
  set B := ball (0 : R3) (m : ℝ)
  let p₁ : ℝ := critExp s / (critExp s - q + 1)
  obtain ⟨hp₁_gt1, hp₁_lt⟩ := p_d_gt_one_lt_critExp hs₀ hs₁ hq.1 hq.2.1
  set C_core : ℝ := (M₀ : ℝ) * (C_crit * (M + ‖u₀‖)) ^ (q - 1) + 1
  have hC_core_pos : 0 < C_core := by positivity
  have hcore_tend : Tendsto (fun n : ℕ ↦
      C_core * (eLpNorm (fun x : R3 ↦ (u n).toLp x - u₀.toLp x) (ENNReal.ofReal p₁)
        (volume.restrict B)).toReal) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_eLpNorm_ball_sub_zero_of_weak hs₀ hs₁ hp₁_gt1.le hp₁_lt m hw).const_mul C_core
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hcore_tend (ε / 4) (by positivity)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hfb : HasSubcritNonlinWeight s q (g_far + g_big) :=
    ⟨hq.1, hq.2.1, hfar_w.2.2.add hbig_w.2.2⟩
  have hsplit_fn : ∀ w : Hs s, nonlinFunctional q g w =
      nonlinFunctional q g_far w + nonlinFunctional q g_big w + nonlinFunctional q g_core w :=
    fun w ↦ by
      rw [hsplit, nonlinFunctional_add_weight hs₀ hs₁ hfb hcore_w,
        nonlinFunctional_add_weight hs₀ hs₁ hfar_w hbig_w]
  have hcancel : ε / (4 * B_tail) * B_tail = ε / 4 := by
    have hB0 : B_tail ≠ 0 := hB_pos.ne'
    field_simp
  have hbd_far : |nonlinFunctional q g_far (u n) - nonlinFunctional q g_far u₀| < ε / 4 :=
    (nonlinFunctional_tail_bound hs₀ hs₁ hfar_w hC_pos hC_crit (hM _ (mem_range_self n))).trans_lt
      ((mul_lt_mul_of_pos_right hfar_lt hB_pos).trans_eq hcancel)
  have hbd_big : |nonlinFunctional q g_big (u n) - nonlinFunctional q g_big u₀| < ε / 4 :=
    (nonlinFunctional_tail_bound hs₀ hs₁ hbig_w hC_pos hC_crit (hM _ (mem_range_self n))).trans_lt
      ((mul_lt_mul_of_pos_right hbig_lt hB_pos).trans_eq hcancel)
  have hbd_core := nonlinFunctional_core_bound (u := u n) (u₀ := u₀)
    hs₀ hs₁ hcore_w hcore_out hcore_bd hC_pos hC_crit (hM _ (mem_range_self n))
  have hcore_lt : C_core * (eLpNorm (fun x : R3 ↦ (u n).toLp x - u₀.toLp x)
      (ENNReal.ofReal p₁) (volume.restrict B)).toReal < ε / 4 := by
    have hnn := mul_nonneg hC_core_pos.le (ENNReal.toReal_nonneg (a := eLpNorm
      (fun x : R3 ↦ (u n).toLp x - u₀.toLp x) (ENNReal.ofReal p₁) (volume.restrict B)))
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnn] using hN₀ n hn
  rw [Real.dist_eq, hsplit_fn (u n), hsplit_fn u₀, show
    nonlinFunctional q g_far (u n) + nonlinFunctional q g_big (u n) +
        nonlinFunctional q g_core (u n) -
      (nonlinFunctional q g_far u₀ + nonlinFunctional q g_big u₀ +
        nonlinFunctional q g_core u₀) =
    (nonlinFunctional q g_far (u n) - nonlinFunctional q g_far u₀) +
      (nonlinFunctional q g_big (u n) - nonlinFunctional q g_big u₀) +
      (nonlinFunctional q g_core (u n) - nonlinFunctional q g_core u₀) by ring]
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans_lt
    (by linarith [hbd_far, hbd_big, hbd_core, hcore_lt])

private lemma nonlinDeriv_tail_bound {s q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    {g' : R3 → ℝ} (hq' : HasSubcritNonlinWeight s q g') {C_crit M : ℝ} (hC_pos : 0 < C_crit)
    (hC_crit : ∀ u : Hs s,
      (eLpNorm u.toLp (ENNReal.ofReal (critExp s)) volume).toReal ≤ C_crit * ‖u‖)
    {u u₀ : Hs s} (hu : ‖u‖ ≤ M) (w : Hs s) :
    |nonlinDeriv q g' u w - nonlinDeriv q g' u₀ w| ≤
      (eLpNorm g' (ENNReal.ofReal (nonlinExp s q)) volume).toReal *
        (C_crit * ((C_crit * M) ^ (q - 1) + (C_crit * ‖u₀‖) ^ (q - 1)) + 1) * ‖w‖ := by
  have hM_nn : 0 ≤ M := (norm_nonneg u).trans hu
  have h1 := abs_nonlinDeriv_le_mul_eLpNorm hs₀ hs₁ hq' u w
  have h2 := abs_nonlinDeriv_le_mul_eLpNorm hs₀ hs₁ hq' u₀ w
  have hu_bd := (hC_crit u).trans (mul_le_mul_of_nonneg_left hu hC_pos.le)
  have hp1 : (eLpNorm u.toLp (ENNReal.ofReal (critExp s)) volume).toReal ^ (q - 1) ≤
      (C_crit * M) ^ (q - 1) :=
    Real.rpow_le_rpow ENNReal.toReal_nonneg hu_bd (by linarith [hq'.1])
  have hp2 : (eLpNorm u₀.toLp (ENNReal.ofReal (critExp s)) volume).toReal ^ (q - 1) ≤
      (C_crit * ‖u₀‖) ^ (q - 1) :=
    Real.rpow_le_rpow ENNReal.toReal_nonneg (hC_crit u₀) (by linarith [hq'.1])
  have hle1 : (eLpNorm g' (ENNReal.ofReal (nonlinExp s q)) volume).toReal *
      (eLpNorm u.toLp (ENNReal.ofReal (critExp s)) volume).toReal ^ (q - 1) *
      (eLpNorm w.toLp (ENNReal.ofReal (critExp s)) volume).toReal ≤
      (eLpNorm g' (ENNReal.ofReal (nonlinExp s q)) volume).toReal * (C_crit * M) ^ (q - 1) *
        (C_crit * ‖w‖) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hp1 ENNReal.toReal_nonneg) (hC_crit w)
      ENNReal.toReal_nonneg (by positivity)
  have hle2 : (eLpNorm g' (ENNReal.ofReal (nonlinExp s q)) volume).toReal *
      (eLpNorm u₀.toLp (ENNReal.ofReal (critExp s)) volume).toReal ^ (q - 1) *
      (eLpNorm w.toLp (ENNReal.ofReal (critExp s)) volume).toReal ≤
      (eLpNorm g' (ENNReal.ofReal (nonlinExp s q)) volume).toReal * (C_crit * ‖u₀‖) ^ (q - 1) *
        (C_crit * ‖w‖) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hp2 ENNReal.toReal_nonneg) (hC_crit w)
      ENNReal.toReal_nonneg (by positivity)
  calc |nonlinDeriv q g' u w - nonlinDeriv q g' u₀ w|
      ≤ |nonlinDeriv q g' u w| + |nonlinDeriv q g' u₀ w| := abs_sub _ _
    _ ≤ (eLpNorm g' (ENNReal.ofReal (nonlinExp s q)) volume).toReal *
          (C_crit * ((C_crit * M) ^ (q - 1) + (C_crit * ‖u₀‖) ^ (q - 1))) * ‖w‖ := by
        linarith [h1, h2, hle1, hle2]
    _ ≤ (eLpNorm g' (ENNReal.ofReal (nonlinExp s q)) volume).toReal *
          (C_crit * ((C_crit * M) ^ (q - 1) + (C_crit * ‖u₀‖) ^ (q - 1)) + 1) * ‖w‖ := by
        gcongr; exact le_add_of_nonneg_right zero_le_one

private lemma nonlinDeriv_core_holder_le {s q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    {m M₀ : ℕ} {g_core : R3 → ℝ} (hcore_w : HasSubcritNonlinWeight s q g_core)
    (hcore_out : ∀ x : R3, x ∉ ball (0 : R3) (m : ℝ) → g_core x = 0)
    (hcore_bd : ∀ᵐ x ∂volume,
      |g_core x| ≤ (ball (0 : R3) (m : ℝ)).indicator (fun _ ↦ (M₀ : ℝ)) x)
    {C_crit : ℝ}
    (hC_crit : ∀ u : Hs s,
      (eLpNorm u.toLp (ENNReal.ofReal (critExp s)) volume).toReal ≤ C_crit * ‖u‖)
    {u u₀ w : Hs s} {F : R3 → ℝ} {c₀ R : ℝ} (hc₀ : 0 ≤ c₀) (hR : 0 ≤ R)
    (hF_mem : MemLp F (ENNReal.ofReal (critExp s / (critExp s - 1)))
      (volume.restrict (ball (0 : R3) (m : ℝ))))
    (hF_le : (eLpNorm F (ENNReal.ofReal (critExp s / (critExp s - 1)))
      (volume.restrict (ball (0 : R3) (m : ℝ)))).toReal ≤ R)
    (hpt : ∀ x : R3, |pDeriv q (u.toLp x) - pDeriv q (u₀.toLp x)| ≤ c₀ * F x) :
    |nonlinDeriv q g_core u w - nonlinDeriv q g_core u₀ w| ≤
      (c₀ * (M₀ : ℝ) * R * C_crit) * ‖w‖ := by
  set B := ball (0 : R3) (m : ℝ)
  have hB : MeasurableSet B := isOpen_ball.measurableSet
  let _ := (holderConjugate_critExp_conj hs₀ hs₁).2.2
  have hw_mem : MemLp w.toLp (ENNReal.ofReal (critExp s)) (volume.restrict B) :=
    (memLp_critExp_hs' hs₀ hs₁ w).restrict B
  obtain ⟨hint_hold, hhold⟩ := abs_integral_mul_le_of_holder' hF_mem (memLp_abs' hw_mem)
  rw [eLpNorm_abs_eq' _ _ hw_mem.aestronglyMeasurable] at hhold
  have hw_toReal : (eLpNorm w.toLp (ENNReal.ofReal (critExp s)) (volume.restrict B)).toReal ≤
      C_crit * ‖w‖ :=
    (ENNReal.toReal_mono (memLp_critExp_hs' hs₀ hs₁ w).eLpNorm_lt_top.ne
      (eLpNorm_mono_measure _ Measure.restrict_le_self)).trans (hC_crit w)
  have hint_c : Integrable (fun x : R3 ↦
      g_core x * ((pDeriv q (u.toLp x) - pDeriv q (u₀.toLp x)) * w.toLp x))
      (volume.restrict B) :=
    ((integrable_nonlinDeriv hs₀ hs₁ hcore_w u w).sub
      (integrable_nonlinDeriv hs₀ hs₁ hcore_w u₀ w)).integrableOn.congr_fun
      (fun x _ ↦ by simp only [Pi.sub_apply, pDeriv_def]; ring) hB
  have heq_c : nonlinDeriv q g_core u w - nonlinDeriv q g_core u₀ w =
      ∫ x in B, g_core x * ((pDeriv q (u.toLp x) - pDeriv q (u₀.toLp x)) * w.toLp x) := by
    rw [nonlinDeriv_def, nonlinDeriv_def, ← integral_sub
      (integrable_nonlinDeriv hs₀ hs₁ hcore_w u w) (integrable_nonlinDeriv hs₀ hs₁ hcore_w u₀ w)]
    have hcongr : (fun x : R3 ↦ g_core x * (|u.toLp x| ^ (q - 2) * u.toLp x * w.toLp x) -
        g_core x * (|u₀.toLp x| ^ (q - 2) * u₀.toLp x * w.toLp x)) =
        B.indicator (fun x : R3 ↦ g_core x *
          ((pDeriv q (u.toLp x) - pDeriv q (u₀.toLp x)) * w.toLp x)) := by
      ext x
      by_cases hxB : x ∈ B
      · simp only [Set.indicator_of_mem hxB, pDeriv_def]; ring
      · simp [Set.indicator_of_notMem hxB, hcore_out x hxB]
    rw [hcongr, integral_indicator hB]
  have hmono : |∫ x in B, g_core x * ((pDeriv q (u.toLp x) - pDeriv q (u₀.toLp x)) *
      w.toLp x)| ≤ (c₀ * (M₀ : ℝ)) * ∫ x in B, F x * |w.toLp x| := by
    rw [← Real.norm_eq_abs, ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono_ae hint_c.norm (hint_hold.const_mul (c₀ * (M₀ : ℝ))) ?_)
    filter_upwards [ae_restrict_of_ae hcore_bd, ae_restrict_mem hB] with x hbdx hxB
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    rw [Set.indicator_of_mem hxB] at hbdx
    have hFnn : 0 ≤ c₀ * F x := (abs_nonneg _).trans (hpt x)
    calc |g_core x| * (|pDeriv q (u.toLp x) - pDeriv q (u₀.toLp x)| * |w.toLp x|)
        ≤ (M₀ : ℝ) * ((c₀ * F x) * |w.toLp x|) :=
          mul_le_mul hbdx (mul_le_mul_of_nonneg_right (hpt x) (abs_nonneg _))
            (by positivity) (by positivity)
      _ = (c₀ * (M₀ : ℝ)) * (F x * |w.toLp x|) := by ring
  rw [heq_c]
  calc |∫ x in B, g_core x * ((pDeriv q (u.toLp x) - pDeriv q (u₀.toLp x)) * w.toLp x)|
      ≤ (c₀ * (M₀ : ℝ)) * ∫ x in B, F x * |w.toLp x| := hmono
    _ ≤ (c₀ * (M₀ : ℝ)) * |(∫ x in B, F x * |w.toLp x|)| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    _ ≤ (c₀ * (M₀ : ℝ)) * (R * (C_crit * ‖w‖)) :=
        mul_le_mul_of_nonneg_left (hhold.trans (mul_le_mul hF_le hw_toReal
          ENNReal.toReal_nonneg hR)) (by positivity)
    _ = (c₀ * (M₀ : ℝ) * R * C_crit) * ‖w‖ := by ring

private lemma nonlinDeriv_core_op_bound_le_two {s q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (hq₂ : q ≤ 2) {m M₀ : ℕ} {g_core : R3 → ℝ} (hcore_w : HasSubcritNonlinWeight s q g_core)
    (hcore_out : ∀ x : R3, x ∉ ball (0 : R3) (m : ℝ) → g_core x = 0)
    (hcore_bd : ∀ᵐ x ∂volume,
      |g_core x| ≤ (ball (0 : R3) (m : ℝ)).indicator (fun _ ↦ (M₀ : ℝ)) x)
    {C_crit : ℝ} (hC_pos : 0 < C_crit)
    (hC_crit : ∀ u : Hs s,
      (eLpNorm u.toLp (ENNReal.ofReal (critExp s)) volume).toReal ≤ C_crit * ‖u‖)
    {u : ℕ → Hs s} {u₀ : Hs s}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (Hs s) (u n)) atTop (𝓝 (toWeakSpace ℝ (Hs s) u₀))) :
    ∃ Kseq : ℕ → ℝ, (∀ n : ℕ, 0 ≤ Kseq n) ∧ Tendsto Kseq atTop (𝓝 0) ∧
      ∀ (n : ℕ) (w : Hs s),
        |nonlinDeriv q g_core (u n) w - nonlinDeriv q g_core u₀ w| ≤ Kseq n * ‖w‖ := by
  set B := ball (0 : R3) (m : ℝ)
  let p_conj : ℝ := critExp s / (critExp s - 1)
  obtain ⟨hp_conj_gt1, hp_lt43, _⟩ := holderConjugate_critExp_conj hs₀ hs₁
  have hμ_fin : volume.restrict B Set.univ < ⊤ := by
    simpa [Measure.restrict_apply_univ] using
      MeasureTheory.measure_ball_lt_top (μ := (volume : Measure R3)) (x := (0 : R3))
        (r := (m : ℝ))
  let r₁ : ℝ := q - 1
  have hr₁_pos : 0 < r₁ := by linarith [hcore_w.1]
  let p₂ : ℝ := 2 / r₁
  have hp_conj_lt : p_conj ≤ p₂ := by
    have hp2_ge2 : 2 ≤ p₂ := by dsimp only [p₂]; rw [le_div_iff₀ hr₁_pos]; linarith
    linarith
  let Cμ : ℝ := (volume.restrict B Set.univ ^ (1 / p_conj - 1 / p₂)).toReal
  have hCμ_ne : volume.restrict B Set.univ ^ (1 / p_conj - 1 / p₂) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by
      have : 1 / p₂ ≤ 1 / p_conj := one_div_le_one_div_of_le (by linarith) hp_conj_lt
      linarith) hμ_fin.ne
  let C_mul : ℝ := 2 * (M₀ : ℝ) * Cμ * C_crit
  refine ⟨fun n ↦ C_mul * (eLpNorm (fun x : R3 ↦ (u n).toLp x - u₀.toLp x)
      (ENNReal.ofReal 2) (volume.restrict B)).toReal ^ r₁,
    fun _ ↦ by positivity, ?_, fun n w ↦ ?_⟩
  · have h2_tend := tendsto_eLpNorm_ball_sub_zero_of_weak hs₀ hs₁ (by norm_num)
      (two_lt_critExp hs₀ hs₁) m hw
    have hr_tend : Tendsto (fun n : ℕ ↦
        (eLpNorm (fun x : R3 ↦ (u n).toLp x - u₀.toLp x) (ENNReal.ofReal 2)
          (volume.restrict B)).toReal ^ r₁) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.zero_rpow hr₁_pos.ne'] using
        (Real.continuous_rpow_const hr₁_pos.le).continuousAt.tendsto.comp h2_tend
    simpa only [mul_zero] using hr_tend.const_mul C_mul
  · let d : R3 → ℝ := fun x ↦ (u n).toLp x - u₀.toLp x
    let f : R3 → ℝ := fun x ↦ |d x| ^ r₁
    have hd2 : MemLp d (ENNReal.ofReal 2) (volume.restrict B) :=
      memLp_sub_ball_of_le_critExp hs₀ hs₁ le_rfl (two_lt_critExp hs₀ hs₁).le B (u n) u₀
    have hf_meas : AEStronglyMeasurable f (volume.restrict B) :=
      ((Real.continuous_rpow_const hr₁_pos.le).comp continuous_abs).comp_aestronglyMeasurable
        hd2.aestronglyMeasurable
    have hexp2 : (ENNReal.ofReal p₂)⁻¹ = ENNReal.ofReal r₁ * (ENNReal.ofReal 2)⁻¹ := by
      rw [← ENNReal.ofReal_inv_of_pos (by linarith : 0 < p₂),
        ← ENNReal.ofReal_inv_of_pos zero_lt_two, ← ENNReal.ofReal_mul hr₁_pos.le]
      congr 1; dsimp only [p₂]; rw [inv_div]; ring
    have hf_p2 := TauCeti.eLpNorm_le_eLpNorm_rpow (E := ℝ) (F := ℝ) (f := d)
      hr₁_pos.le hf_meas hexp2 (.of_forall fun x ↦ by
        simp only [f, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), le_rfl])
    have hf_p2_lt : eLpNorm f (ENNReal.ofReal p₂) (volume.restrict B) < ⊤ :=
      hf_p2.trans_lt (ENNReal.rpow_lt_top_of_nonneg hr₁_pos.le hd2.eLpNorm_lt_top.ne)
    have hf_cmp := MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (μ := volume.restrict B) (f := f) (p := ENNReal.ofReal p_conj) (q := ENNReal.ofReal p₂)
      (ENNReal.ofReal_le_ofReal hp_conj_lt) hf_meas
    rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)] at hf_cmp
    have hf_mem : MemLp f (ENNReal.ofReal p_conj) (volume.restrict B) :=
      hf_cmp.trans_lt (ENNReal.mul_lt_top hf_p2_lt hCμ_ne.lt_top)
    have hf_toReal : (eLpNorm f (ENNReal.ofReal p_conj) (volume.restrict B)).toReal ≤
        (eLpNorm d (ENNReal.ofReal 2) (volume.restrict B)).toReal ^ r₁ * Cμ := by
      have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top hf_p2_lt.ne hCμ_ne) hf_cmp
      rw [ENNReal.toReal_mul] at h1
      have h2 := ENNReal.toReal_mono
        (ENNReal.rpow_lt_top_of_nonneg hr₁_pos.le hd2.eLpNorm_lt_top.ne).ne hf_p2
      rw [← ENNReal.toReal_rpow] at h2
      exact h1.trans (mul_le_mul_of_nonneg_right h2 ENNReal.toReal_nonneg)
    have hbd := nonlinDeriv_core_holder_le (u := u n) (u₀ := u₀) (w := w)
      hs₀ hs₁ hcore_w hcore_out hcore_bd hC_crit
      (by norm_num : (0 : ℝ) ≤ 2) (by positivity) hf_mem hf_toReal
      (fun x ↦ abs_pDeriv_sub_pDeriv_le_of_le_two hcore_w.1 hq₂ ((u n).toLp x) (u₀.toLp x))
    refine hbd.trans_eq ?_
    dsimp only [C_mul, d]; ring

private lemma nonlinDeriv_core_op_bound_two_lt {s q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (hq₂ : 2 < q) {m M₀ : ℕ} {g_core : R3 → ℝ} (hcore_w : HasSubcritNonlinWeight s q g_core)
    (hcore_out : ∀ x : R3, x ∉ ball (0 : R3) (m : ℝ) → g_core x = 0)
    (hcore_bd : ∀ᵐ x ∂volume,
      |g_core x| ≤ (ball (0 : R3) (m : ℝ)).indicator (fun _ ↦ (M₀ : ℝ)) x)
    {C_crit M : ℝ} (hC_pos : 0 < C_crit)
    (hC_crit : ∀ u : Hs s,
      (eLpNorm u.toLp (ENNReal.ofReal (critExp s)) volume).toReal ≤ C_crit * ‖u‖)
    {u : ℕ → Hs s} {u₀ : Hs s} (hM : ∀ n : ℕ, ‖u n‖ ≤ M)
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (Hs s) (u n)) atTop (𝓝 (toWeakSpace ℝ (Hs s) u₀))) :
    ∃ Kseq : ℕ → ℝ, (∀ n : ℕ, 0 ≤ Kseq n) ∧ Tendsto Kseq atTop (𝓝 0) ∧
      ∀ (n : ℕ) (w : Hs s),
        |nonlinDeriv q g_core (u n) w - nonlinDeriv q g_core u₀ w| ≤ Kseq n * ‖w‖ := by
  have hcrit_pos : 0 < critExp s := by linarith [four_lt_critExp hs₀ hs₁]
  have hq1_pos : 0 < q - 1 := by linarith
  have hM_nn : 0 ≤ M := (norm_nonneg (u 0)).trans (hM 0)
  set B := ball (0 : R3) (m : ℝ)
  let p_conj : ℝ := critExp s / (critExp s - 1)
  obtain ⟨hp_conj_gt1, _, _⟩ := holderConjugate_critExp_conj hs₀ hs₁
  have hp_conj_pos : 0 < p_conj := by linarith
  let p_a : ℝ := critExp s / (q - 2)
  let p_d : ℝ := critExp s / (critExp s - q + 1)
  have hp_a_pos : 0 < p_a := div_pos hcrit_pos (by linarith)
  obtain ⟨hp_d_gt1, hp_d_lt⟩ := p_d_gt_one_lt_critExp hs₀ hs₁ hcore_w.1 hcore_w.2.1
  have hp_d_pos : 0 < p_d := by linarith
  let _ : ENNReal.HolderTriple (ENNReal.ofReal p_a) (ENNReal.ofReal p_d)
      (ENNReal.ofReal p_conj) := by
    refine ⟨?_⟩
    rw [← ENNReal.ofReal_inv_of_pos hp_a_pos, ← ENNReal.ofReal_inv_of_pos hp_d_pos,
      ← ENNReal.ofReal_inv_of_pos hp_conj_pos, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; dsimp only [p_a, p_d, p_conj]; rw [inv_div, inv_div, inv_div]; field_simp; ring
  let C_mul : ℝ := (q - 1) * (M₀ : ℝ) * (C_crit * (M + ‖u₀‖)) ^ (q - 2) * C_crit
  refine ⟨fun n ↦ C_mul * (eLpNorm (fun x : R3 ↦ (u n).toLp x - u₀.toLp x)
      (ENNReal.ofReal p_d) (volume.restrict B)).toReal,
    fun _ ↦ by positivity, ?_, fun n w ↦ ?_⟩
  · simpa only [mul_zero] using
      (tendsto_eLpNorm_ball_sub_zero_of_weak hs₀ hs₁ hp_d_gt1.le hp_d_lt m hw).const_mul C_mul
  · have hexp_a : (ENNReal.ofReal p_a)⁻¹ =
        ENNReal.ofReal (q - 2) * (ENNReal.ofReal (critExp s))⁻¹ := by
      rw [← ENNReal.ofReal_inv_of_pos hp_a_pos, ← ENNReal.ofReal_inv_of_pos hcrit_pos,
        ← ENNReal.ofReal_mul (by linarith)]
      congr 1; dsimp only [p_a]; rw [inv_div]; ring
    have ha_q2 := eLpNorm_sum_abs_rpow_ball_le hs₀ hs₁ (by linarith : 0 < q - 2) hexp_a
      hC_pos hC_crit (hM n) B (u₂ := u₀)
    have hd_mem := memLp_sub_ball_of_lt_critExp hs₀ hs₁ hp_d_gt1.le hp_d_lt m (u n) u₀
    let F : R3 → ℝ := fun x ↦ (|(u n).toLp x| + |u₀.toLp x|) ^ (q - 2) * |(u n).toLp x - u₀.toLp x|
    have hF_norm : eLpNorm F (ENNReal.ofReal p_conj) (volume.restrict B) ≤
        eLpNorm (fun x : R3 ↦ (|(u n).toLp x| + |u₀.toLp x|) ^ (q - 2))
          (ENNReal.ofReal p_a) (volume.restrict B) *
        eLpNorm (fun x : R3 ↦ |(u n).toLp x - u₀.toLp x|)
          (ENNReal.ofReal p_d) (volume.restrict B) :=
      eLpNorm_smul_le_mul_eLpNorm_of_pos (μ := volume.restrict B)
        (φ := fun x : R3 ↦ (|(u n).toLp x| + |u₀.toLp x|) ^ (q - 2))
        (f := fun x : R3 ↦ |(u n).toLp x - u₀.toLp x|) (ENNReal.ofReal_pos.mpr hp_conj_pos)
    have hF_mem : MemLp F (ENNReal.ofReal p_conj) (volume.restrict B) :=
      ha_q2.1.mul (memLp_abs' hd_mem)
    have hF_toReal : (eLpNorm F (ENNReal.ofReal p_conj) (volume.restrict B)).toReal ≤
        (C_crit * (M + ‖u₀‖)) ^ (q - 2) *
          (eLpNorm (fun x : R3 ↦ (u n).toLp x - u₀.toLp x) (ENNReal.ofReal p_d)
            (volume.restrict B)).toReal := by
      have htop := ENNReal.mul_ne_top ha_q2.1.eLpNorm_lt_top.ne
        (memLp_abs' hd_mem).eLpNorm_lt_top.ne
      have h1 := ENNReal.toReal_mono htop hF_norm
      rw [ENNReal.toReal_mul, eLpNorm_abs_eq' _ _ hd_mem.aestronglyMeasurable] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right ha_q2.2 ENNReal.toReal_nonneg)
    have hbd := nonlinDeriv_core_holder_le (u := u n) (u₀ := u₀) (w := w)
      hs₀ hs₁ hcore_w hcore_out hcore_bd hC_crit
      hq1_pos.le (by positivity) hF_mem hF_toReal
      (fun x ↦ (abs_pDeriv_sub_pDeriv_le_of_two_le hq₂.le ((u n).toLp x) (u₀.toLp x)).trans_eq
        (mul_assoc _ _ _))
    refine hbd.trans_eq ?_
    dsimp only [C_mul]; ring

/-- Operator-norm convergence `‖nonlinDerivCLM (u_n) - nonlinDerivCLM u₀‖ → 0` when `u_n ⇀ u₀`
weakly in `H^s(ℝ³)`. -/
theorem tendsto_norm_nonlinDerivCLM_sub_zero_of_weak {s q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    {g : R3 → ℝ} (hq : HasSubcritNonlinWeight s q g) {u : ℕ → Hs s} {u₀ : Hs s}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (Hs s) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (Hs s) u₀))) :
    Tendsto (fun n ↦ ‖nonlinDerivCLM hs₀ hs₁ hq (u n) - nonlinDerivCLM hs₀ hs₁ hq u₀‖)
      atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hw.isBounded_range_of_toWeakSpace
  obtain ⟨C_crit, hC_pos, hC_crit⟩ := exists_eLpNorm_critExp_le_mul_norm' hs₀ hs₁
  have hM_nn : 0 ≤ M := (norm_nonneg (u 0)).trans (hM (u 0) (mem_range_self 0))
  set B_tail : ℝ := C_crit * ((C_crit * M) ^ (q - 1) + (C_crit * ‖u₀‖) ^ (q - 1)) + 1
  have hB_pos : 0 < B_tail := by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, M₀, g_far, g_big, g_core, hsplit, hfar_w, hbig_w, hcore_w,
      hfar_lt, hbig_lt, hcore_out, hcore_bd⟩ :=
    exists_three_way_split_lt hs₀ hs₁ hq (δ := ε / (4 * B_tail)) (by positivity)
  have hcore_op_tend : ∃ Kseq : ℕ → ℝ, (∀ n : ℕ, 0 ≤ Kseq n) ∧ Tendsto Kseq atTop (𝓝 0) ∧
      ∀ (n : ℕ) (w : Hs s),
        |nonlinDeriv q g_core (u n) w - nonlinDeriv q g_core u₀ w| ≤ Kseq n * ‖w‖ := by
    rcases le_or_gt q 2 with hq₂ | hq₂
    · exact nonlinDeriv_core_op_bound_le_two hs₀ hs₁ hq₂ hcore_w hcore_out hcore_bd
        hC_pos hC_crit hw
    · exact nonlinDeriv_core_op_bound_two_lt hs₀ hs₁ hq₂ hcore_w hcore_out hcore_bd
        hC_pos hC_crit (fun n ↦ hM (u n) (mem_range_self n)) hw
  obtain ⟨Kseq, hK_nn, hK_tend, hK_bd⟩ := hcore_op_tend
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hK_tend (ε / 4) (by positivity)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hK_lt : Kseq n < ε / 4 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (hK_nn n)] using hN₀ n hn
  have hcancel : ε / (4 * B_tail) * B_tail = ε / 4 := by
    have hB0 : B_tail ≠ 0 := hB_pos.ne'
    field_simp
  have hle_op : ‖nonlinDerivCLM hs₀ hs₁ hq (u n) - nonlinDerivCLM hs₀ hs₁ hq u₀‖ ≤
      (3 / 4 : ℝ) * ε := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    rw [sub_apply, nonlinDerivCLM_apply, nonlinDerivCLM_apply, Real.norm_eq_abs]
    have hfb : HasSubcritNonlinWeight s q (g_far + g_big) :=
      ⟨hq.1, hq.2.1, hfar_w.2.2.add hbig_w.2.2⟩
    have hsplit_d : ∀ v : Hs s, nonlinDeriv q g v w =
        nonlinDeriv q g_far v w + nonlinDeriv q g_big v w + nonlinDeriv q g_core v w := fun v ↦ by
      rw [hsplit, nonlinDeriv_add_weight hs₀ hs₁ hfb hcore_w,
        nonlinDeriv_add_weight hs₀ hs₁ hfar_w hbig_w]
    have hbd_far : |nonlinDeriv q g_far (u n) w - nonlinDeriv q g_far u₀ w| ≤ (ε / 4) * ‖w‖ :=
      (nonlinDeriv_tail_bound hs₀ hs₁ hfar_w hC_pos hC_crit (hM _ (mem_range_self n)) w).trans
        (mul_le_mul_of_nonneg_right ((mul_lt_mul_of_pos_right hfar_lt hB_pos).le.trans_eq hcancel)
          (norm_nonneg w))
    have hbd_big : |nonlinDeriv q g_big (u n) w - nonlinDeriv q g_big u₀ w| ≤ (ε / 4) * ‖w‖ :=
      (nonlinDeriv_tail_bound hs₀ hs₁ hbig_w hC_pos hC_crit (hM _ (mem_range_self n)) w).trans
        (mul_le_mul_of_nonneg_right ((mul_lt_mul_of_pos_right hbig_lt hB_pos).le.trans_eq hcancel)
          (norm_nonneg w))
    have hbd_core : |nonlinDeriv q g_core (u n) w - nonlinDeriv q g_core u₀ w| ≤ (ε / 4) * ‖w‖ :=
      (hK_bd n w).trans (mul_le_mul_of_nonneg_right hK_lt.le (norm_nonneg w))
    rw [hsplit_d (u n), hsplit_d u₀, show
      nonlinDeriv q g_far (u n) w + nonlinDeriv q g_big (u n) w + nonlinDeriv q g_core (u n) w -
        (nonlinDeriv q g_far u₀ w + nonlinDeriv q g_big u₀ w + nonlinDeriv q g_core u₀ w) =
      (nonlinDeriv q g_far (u n) w - nonlinDeriv q g_far u₀ w) +
        (nonlinDeriv q g_big (u n) w - nonlinDeriv q g_big u₀ w) +
        (nonlinDeriv q g_core (u n) w - nonlinDeriv q g_core u₀ w) by ring]
    exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by
      linarith [hbd_far, hbd_big, hbd_core])
  linarith

/-- Norm convergence `fderiv ℝ G (u_n) → fderiv ℝ G u₀` in `(H^s(ℝ³))^*` along weakly
convergent sequences `u_n ⇀ u₀` in `H^s(ℝ³)`. -/
theorem tendsto_fderiv_nonlinFunctional_of_weak {s q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    {g : R3 → ℝ} (hq : HasSubcritNonlinWeight s q g) {u : ℕ → Hs s} {u₀ : Hs s}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (Hs s) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (Hs s) u₀))) :
    Tendsto (fun n ↦ fderiv ℝ (nonlinFunctional (s := s) q g) (u n)) atTop
      (𝓝 (fderiv ℝ (nonlinFunctional (s := s) q g) u₀)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hfun : (fun n : ℕ ↦ ‖fderiv ℝ (nonlinFunctional (s := s) q g) (u n) -
      fderiv ℝ (nonlinFunctional (s := s) q g) u₀‖) =
      fun n ↦ ‖nonlinDerivCLM hs₀ hs₁ hq (u n) - nonlinDerivCLM hs₀ hs₁ hq u₀‖ := by
    ext n
    rw [(hasFDerivAt_nonlinFunctional hs₀ hs₁ hq (u n)).fderiv,
      (hasFDerivAt_nonlinFunctional hs₀ hs₁ hq u₀).fderiv]
  rw [hfun]
  exact tendsto_norm_nonlinDerivCLM_sub_zero_of_weak hs₀ hs₁ hq hw

/-- Weak sequential continuity of directional derivatives `G'(u_n)[ψ] → G'(u₀)[ψ]` for every
fixed `ψ ∈ H^s(ℝ³)`. -/
theorem tendsto_nonlinDeriv_of_weak {s q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    {g : R3 → ℝ} (hq : HasSubcritNonlinWeight s q g) {u : ℕ → Hs s} {u₀ : Hs s}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (Hs s) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (Hs s) u₀))) (ψ : Hs s) :
    Tendsto (fun n ↦ nonlinDeriv q g (u n) ψ) atTop (𝓝 (nonlinDeriv q g u₀ ψ)) := by
  have heval := ((ContinuousLinearMap.apply ℝ ℝ ψ).continuous.tendsto
    (nonlinDerivCLM hs₀ hs₁ hq u₀)).comp (tendsto_iff_norm_sub_tendsto_zero.mpr
      (tendsto_norm_nonlinDerivCLM_sub_zero_of_weak hs₀ hs₁ hq hw))
  simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, nonlinDerivCLM_apply] using heval

/-- Strong convergence `G'(u_n)[v_n] - G'(u₀)[v_n] → 0` for any weakly convergent sequence
`u_n ⇀ u₀` and norm-bounded test sequence `v : ℕ → Hs s`. -/
theorem tendsto_nonlinDeriv_sub_test_zero_of_weak {s q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    {g : R3 → ℝ} (hq : HasSubcritNonlinWeight s q g) {u : ℕ → Hs s} {u₀ : Hs s}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (Hs s) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (Hs s) u₀)))
    {v : ℕ → Hs s} (hv : ∃ M : ℝ, ∀ n : ℕ, ‖v n‖ ≤ M) :
    Tendsto (fun n ↦ nonlinDeriv q g (u n) (v n) - nonlinDeriv q g u₀ (v n)) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hv
  have hzero : Tendsto (fun n : ℕ ↦
      ‖nonlinDerivCLM hs₀ hs₁ hq (u n) - nonlinDerivCLM hs₀ hs₁ hq u₀‖ * M) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_norm_nonlinDerivCLM_sub_zero_of_weak hs₀ hs₁ hq hw).mul_const M
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hzero
  rw [Real.norm_eq_abs, ← nonlinDerivCLM_apply hs₀ hs₁ hq (u n),
    ← nonlinDerivCLM_apply hs₀ hs₁ hq u₀, ← sub_apply]
  have hop := ContinuousLinearMap.le_opNorm
    (nonlinDerivCLM hs₀ hs₁ hq (u n) - nonlinDerivCLM hs₀ hs₁ hq u₀) (v n)
  rw [Real.norm_eq_abs] at hop
  exact hop.trans (mul_le_mul_of_nonneg_left (hM n) (norm_nonneg _))

end WeakContinuityNonlinearity

/-! ### Full Euler–Lagrange Functional `φ`, Smoothness, and Weak Upper Semicontinuity -/

section EnergyFunctional

/-- Euler identity `Ψ'(u)[u] = 4 Ψ(u)` for the nonlocal quartic functional. -/
theorem nonlocalDeriv_self {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (ht₀ : 0 < t)
    {K : R3 → ℝ} (hK : HasCouplingWeight s K) (u : Hs s) :
    nonlocalDeriv hs₀ hs₁ ht₀ hK u u = 4 * nonlocalFunctional hs₀ hs₁ ht₀ hK u := by
  rw [nonlocalDeriv_def, nonlocalFunctional_def]
  congr 1
  exact integral_congr_ae (.of_forall fun x ↦ by ring)

/-- The full Euler–Lagrange energy functional Eq. (13):
`φ(u) = (1/2) ‖Qu‖_X² - (1/2) ‖Pu‖_X² - (1/4) Ψ(u) - G(u)`. -/
@[nolint defsWithUnderscore]
def energyFunctional {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (ht₀ : 0 < t)
    (V : R3 → ℝ) {K : R3 → ℝ} (hK : HasCouplingWeight s K)
    (q : ℝ) (g : R3 → ℝ) (u : Hs s) : ℝ :=
  (1 / 2 : ℝ) * specNorm s V (posProj s V u) ^ 2 -
    (1 / 2 : ℝ) * specNorm s V (negProj s V u) ^ 2 -
    (1 / 4 : ℝ) * nonlocalFunctional hs₀ hs₁ ht₀ hK u -
    nonlinFunctional q g u

/-- Definitional formula for `energyFunctional`. -/
theorem energyFunctional_def {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (ht₀ : 0 < t)
    (V : R3 → ℝ) {K : R3 → ℝ} (hK : HasCouplingWeight s K)
    (q : ℝ) (g : R3 → ℝ) (u : Hs s) :
    energyFunctional hs₀ hs₁ ht₀ V hK q g u =
      (1 / 2 : ℝ) * specNorm s V (posProj s V u) ^ 2 -
        (1 / 2 : ℝ) * specNorm s V (negProj s V u) ^ 2 -
        (1 / 4 : ℝ) * nonlocalFunctional hs₀ hs₁ ht₀ hK u -
        nonlinFunctional q g u := by rfl

/-- Expression for `energyFunctional` in terms of `formBilin s V u u`. -/
theorem energyFunctional_eq {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (ht₀ : 0 < t)
    {V K : R3 → ℝ} (hV : HasSpectralGapPotential s V) (hK : HasCouplingWeight s K)
    (q : ℝ) (g : R3 → ℝ) (u : Hs s) :
    energyFunctional hs₀ hs₁ ht₀ V hK q g u =
      (1 / 2 : ℝ) * formBilin s V u u -
        (1 / 4 : ℝ) * nonlocalFunctional hs₀ hs₁ ht₀ hK u -
        nonlinFunctional q g u := by
  rw [energyFunctional_def, ← mul_sub, ← formBilin_self_eq_specNorm_sq_sub hV u]

/-- Evaluation `φ(0) = 0` for `q > 0`. -/
@[simp]
theorem energyFunctional_zero {s t q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (ht₀ : 0 < t)
    (V : R3 → ℝ) {K : R3 → ℝ} (hK : HasCouplingWeight s K)
    (hq : 0 < q) (g : R3 → ℝ) :
    energyFunctional hs₀ hs₁ ht₀ V hK q g 0 = 0 := by
  have hpsi0 : nonlocalFunctional hs₀ hs₁ ht₀ hK 0 = 0 := by
    have hsm := nonlocalFunctional_smul hs₀ hs₁ ht₀ hK 0 (0 : Hs s)
    simpa only [zero_smul, zero_pow (by decide : 4 ≠ 0), zero_mul] using hsm
  simp only [energyFunctional_def, map_zero, specNorm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, sub_zero, hpsi0, nonlinFunctional_zero hq]

/-- Evenness `φ(-u) = φ(u)` of the Euler–Lagrange functional `energyFunctional`. -/
theorem energyFunctional_even {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (ht₀ : 0 < t)
    (V : R3 → ℝ) {K : R3 → ℝ} (hK : HasCouplingWeight s K)
    (q : ℝ) (g : R3 → ℝ) (u : Hs s) :
    energyFunctional hs₀ hs₁ ht₀ V hK q g (-u) = energyFunctional hs₀ hs₁ ht₀ V hK q g u := by
  have hpsi_neg : nonlocalFunctional hs₀ hs₁ ht₀ hK (-u) =
      nonlocalFunctional hs₀ hs₁ ht₀ hK u := by
    rw [← neg_one_smul ℝ u, nonlocalFunctional_smul]
    norm_num
  simp only [energyFunctional_def, map_neg, specNorm_neg, hpsi_neg, nonlinFunctional_neg]

/-- The directional derivative `φ'(u)[v] = B_{s,V}(u, v) - (1/4) Ψ'(u)[v] - G'(u)[v]`. -/
@[nolint defsWithUnderscore]
def energyDeriv {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (ht₀ : 0 < t)
    (V : R3 → ℝ) {K : R3 → ℝ} (hK : HasCouplingWeight s K)
    (q : ℝ) (g : R3 → ℝ) (u v : Hs s) : ℝ :=
  formBilin s V u v - (1 / 4 : ℝ) * nonlocalDeriv hs₀ hs₁ ht₀ hK u v - nonlinDeriv q g u v

/-- Definitional formula for `energyDeriv`. -/
theorem energyDeriv_def {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (ht₀ : 0 < t)
    (V : R3 → ℝ) {K : R3 → ℝ} (hK : HasCouplingWeight s K)
    (q : ℝ) (g : R3 → ℝ) (u v : Hs s) :
    energyDeriv hs₀ hs₁ ht₀ V hK q g u v =
      formBilin s V u v - (1 / 4 : ℝ) * nonlocalDeriv hs₀ hs₁ ht₀ hK u v -
        nonlinDeriv q g u v := by rfl

private def quadFormBilin (s : ℝ) (V : R3 → ℝ) : Hs s →L[ℝ] Hs s →L[ℝ] ℝ :=
  ((InnerProductSpace.toDual ℝ (Hs s)).toContinuousLinearEquiv.toContinuousLinearMap).comp
    (formOperator s V)

private lemma quadFormBilin_apply (s : ℝ) (V : R3 → ℝ) (u v : Hs s) :
    quadFormBilin s V u v = ⟪formOperator s V u, v⟫_ℝ := rfl

/-- Continuous linear functional representation of `φ'(u)` in `(H^s(ℝ³))^*`. -/
@[nolint defsWithUnderscore]
def energyDerivCLM {s t q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (ht₀ : 0 < t)
    (V : R3 → ℝ) {K g : R3 → ℝ} (hK : HasCouplingWeight s K)
    (hq : HasSubcritNonlinWeight s q g) (u : Hs s) : StrongDual ℝ (Hs s) :=
  InnerProductSpace.toDual ℝ (Hs s) (formOperator s V u) -
    (1 / 4 : ℝ) • nonlocalDerivCLM hs₀ hs₁ ht₀ hK u -
    nonlinDerivCLM hs₀ hs₁ hq u

/-- Evaluation formula `energyDerivCLM ... u v = energyDeriv ... u v`. -/
theorem energyDerivCLM_apply {s t q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (ht₀ : 0 < t)
    {V K g : R3 → ℝ} (hV : MemLp V ⊤ volume) (hK : HasCouplingWeight s K)
    (hq : HasSubcritNonlinWeight s q g) (u v : Hs s) :
    energyDerivCLM hs₀ hs₁ ht₀ V hK hq u v = energyDeriv hs₀ hs₁ ht₀ V hK q g u v := by
  simp only [energyDerivCLM, energyDeriv_def, sub_apply, smul_apply, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, inner_formOperator hV u v,
    nonlocalDerivCLM_apply, nonlinDerivCLM_apply]

private lemma energyFunctional_eq_quadFormBilin {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (ht₀ : 0 < t) {V K : R3 → ℝ} (hV : HasSpectralGapPotential s V) (hK : HasCouplingWeight s K)
    (q : ℝ) (g : R3 → ℝ) :
    energyFunctional hs₀ hs₁ ht₀ V hK q g = fun w : Hs s ↦
      (1 / 2 : ℝ) * quadFormBilin s V w w -
        (1 / 4 : ℝ) * nonlocalFunctional hs₀ hs₁ ht₀ hK w - nonlinFunctional q g w := by
  ext w
  rw [energyFunctional_eq hs₀ hs₁ ht₀ hV hK, quadFormBilin_apply, inner_formOperator hV.1.2 w w]

/-- Fréchet differentiability `HasFDerivAt φ (energyDerivCLM u) u` of `energyFunctional`. -/
theorem hasFDerivAt_energyFunctional {s t q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (ht₀ : 0 < t)
    {V K g : R3 → ℝ} (hV : HasSpectralGapPotential s V) (hK : HasCouplingWeight s K)
    (hq : HasSubcritNonlinWeight s q g) (u : Hs s) :
    HasFDerivAt (energyFunctional hs₀ hs₁ ht₀ V hK q g)
      (energyDerivCLM hs₀ hs₁ ht₀ V hK hq u) u := by
  rw [energyFunctional_eq_quadFormBilin hs₀ hs₁ ht₀ hV hK]
  have hflip : (quadFormBilin s V).flip u = quadFormBilin s V u := by
    ext v
    simp only [ContinuousLinearMap.flip_apply, quadFormBilin_apply]
    have hsym := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (isSelfAdjoint_formOperator s V)) v u
    change ⟪formOperator s V v, u⟫_ℝ = ⟪v, formOperator s V u⟫_ℝ at hsym
    rw [hsym, real_inner_comm]
  have hquad_half : HasFDerivAt (fun w : Hs s ↦ (1 / 2 : ℝ) * quadFormBilin s V w w)
      (InnerProductSpace.toDual ℝ (Hs s) (formOperator s V u)) u := by
    refine (((quadFormBilin s V).hasFDerivAt_apply_self u).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, add_apply, hflip, quadFormBilin_apply,
      InnerProductSpace.toDual_apply_apply]
    ring
  exact (hquad_half.sub ((hasFDerivAt_nonlocalFunctional hs₀ hs₁ ht₀ hK u).const_mul
    (1 / 4 : ℝ))).sub (hasFDerivAt_nonlinFunctional hs₀ hs₁ hq u)

/-- Continuous Fréchet differentiability `φ ∈ C¹(H^s(ℝ³), ℝ)` of `energyFunctional`. -/
theorem contDiff_energyFunctional {s t q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (ht₀ : 0 < t)
    {V K g : R3 → ℝ} (hV : HasSpectralGapPotential s V) (hK : HasCouplingWeight s K)
    (hq : HasSubcritNonlinWeight s q g) :
    ContDiff ℝ 1 (energyFunctional hs₀ hs₁ ht₀ V hK q g) := by
  rw [energyFunctional_eq_quadFormBilin hs₀ hs₁ ht₀ hV hK]
  exact ((contDiff_const.mul ((quadFormBilin s V).contDiff_apply_self (n := 1))).sub
    (contDiff_const.mul (contDiff_nonlocalFunctional hs₀ hs₁ ht₀ hK))).sub
    (contDiff_nonlinFunctional hs₀ hs₁ hq)

/-- Diagonal pairing `φ'(u)[u] = ‖Qu‖_X² - ‖Pu‖_X² - Ψ(u) - q G(u)` for `1 < q`. -/
theorem energyDeriv_self_eq {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (ht₀ : 0 < t)
    {V K : R3 → ℝ} (hV : HasSpectralGapPotential s V) (hK : HasCouplingWeight s K)
    {q : ℝ} (hq : 1 < q) (g : R3 → ℝ) (u : Hs s) :
    energyDeriv hs₀ hs₁ ht₀ V hK q g u u =
      specNorm s V (posProj s V u) ^ 2 - specNorm s V (negProj s V u) ^ 2 -
        nonlocalFunctional hs₀ hs₁ ht₀ hK u - q * nonlinFunctional q g u := by
  rw [energyDeriv_def, formBilin_self_eq_specNorm_sq_sub hV u,
    nonlocalDeriv_self hs₀ hs₁ ht₀ hK u, nonlinDeriv_self hq g u]
  ring

/-- Identity `φ(u) - (1/2) φ'(u)[u] = (1/4) Ψ(u) + (q / 2 - 1) G(u)` for `1 < q`. -/
theorem energyFunctional_sub_half_energyDeriv_self_eq_nonlinFunctional {s t q : ℝ}
    (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (ht₀ : 0 < t) {V K : R3 → ℝ}
    (hV : HasSpectralGapPotential s V) (hK : HasCouplingWeight s K) (hq : 1 < q)
    (g : R3 → ℝ) (u : Hs s) :
    energyFunctional hs₀ hs₁ ht₀ V hK q g u -
        (1 / 2 : ℝ) * energyDeriv hs₀ hs₁ ht₀ V hK q g u u =
      (1 / 4 : ℝ) * nonlocalFunctional hs₀ hs₁ ht₀ hK u +
        (q / 2 - 1) * nonlinFunctional q g u := by
  rw [energyFunctional_def, energyDeriv_self_eq hs₀ hs₁ ht₀ hV hK hq g u]
  ring

/-- Identity Eq. (14): `φ(u) - (1/2) φ'(u)[u] = (1/4) Ψ(u) + (1/2 - 1/q) ∫ g(x) |u|^q dx`
for `1 < q`. -/
theorem energyFunctional_sub_half_energyDeriv_self {s t q : ℝ}
    (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (ht₀ : 0 < t) {V K : R3 → ℝ}
    (hV : HasSpectralGapPotential s V) (hK : HasCouplingWeight s K) (hq : 1 < q)
    (g : R3 → ℝ) (u : Hs s) :
    energyFunctional hs₀ hs₁ ht₀ V hK q g u -
        (1 / 2 : ℝ) * energyDeriv hs₀ hs₁ ht₀ V hK q g u u =
      (1 / 4 : ℝ) * nonlocalFunctional hs₀ hs₁ ht₀ hK u +
        (1 / 2 - 1 / q) * ∫ x : R3, g x * |u.toLp x| ^ q := by
  rw [energyFunctional_sub_half_energyDeriv_self_eq_nonlinFunctional hs₀ hs₁ ht₀ hV hK hq g u,
    nonlinFunctional_def, ← mul_assoc]
  have hq0 : q ≠ 0 := by linarith
  have hcoef : (q / 2 - 1) * (1 / q) = 1 / 2 - 1 / q := by field_simp
  rw [hcoef]

/-- Weak sequential continuity of directional derivatives `φ'(u_n)[ψ] → φ'(u₀)[ψ]` for every
fixed `ψ ∈ H^s(ℝ³)`. -/
theorem tendsto_energyDeriv_of_weak {s t q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (ht₀ : 0 < t)
    {V K g : R3 → ℝ} (hV : MemLp V ⊤ volume) (hK : HasCouplingWeight s K)
    (hq : HasSubcritNonlinWeight s q g) {u : ℕ → Hs s} {u₀ : Hs s}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (Hs s) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (Hs s) u₀))) (ψ : Hs s) :
    Tendsto (fun n ↦ energyDeriv hs₀ hs₁ ht₀ V hK q g (u n) ψ) atTop
      (𝓝 (energyDeriv hs₀ hs₁ ht₀ V hK q g u₀ ψ)) := by
  have hquad : Tendsto (fun n ↦ formBilin s V (u n) ψ) atTop (𝓝 (formBilin s V u₀ ψ)) := by
    rw [tendsto_toWeakSpace_iff_forall_eval_tendsto] at hw
    have hlin : Tendsto (fun n ↦ (innerSL ℝ (formOperator s V ψ)) (u n)) atTop
        (𝓝 ((innerSL ℝ (formOperator s V ψ)) u₀)) := hw _
    have hsym_eq : ∀ x : Hs s, (innerSL ℝ (formOperator s V ψ)) x = formBilin s V x ψ := fun x ↦ by
      simp only [innerSL_apply_apply]
      have hsym := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
        (isSelfAdjoint_formOperator s V)) x ψ
      change ⟪formOperator s V x, ψ⟫_ℝ = ⟪x, formOperator s V ψ⟫_ℝ at hsym
      rw [real_inner_comm, ← hsym, inner_formOperator hV x ψ]
    rw [hsym_eq u₀] at hlin
    exact hlin.congr fun n ↦ hsym_eq (u n)
  have hpsi := (tendsto_nonlocalDeriv_of_weak hs₀ hs₁ ht₀ hK hw ψ).const_mul (1 / 4 : ℝ)
  have hg := tendsto_nonlinDeriv_of_weak hs₀ hs₁ hq hw ψ
  simpa only [energyDeriv_def] using (hquad.sub hpsi).sub hg

/-- Weak upper semicontinuity helper for the negative spectral norm squared: if `u_n ⇀ u₀` weakly
in `H^s(ℝ³)` and `M ≤ -(1/2) ‖P u_n‖_X²` for all `n`, then `M ≤ -(1/2) ‖P u₀‖_X²`. -/
theorem le_neg_half_specNorm_sq_of_weak {s : ℝ} (V : R3 → ℝ) {u : ℕ → Hs s} {u₀ : Hs s}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (Hs s) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (Hs s) u₀)))
    {M : ℝ} (hM : ∀ n : ℕ, M ≤ -(1 / 2 : ℝ) * specNorm s V (negProj s V (u n)) ^ 2) :
    M ≤ -(1 / 2 : ℝ) * specNorm s V (negProj s V u₀) ^ 2 := by
  let T : Hs s →L[ℝ] Hs s := (sqrtAbsFormOperator s V).comp (negProj s V)
  rw [tendsto_toWeakSpace_iff_forall_eval_tendsto] at hw
  have hinner : Tendsto (fun n : ℕ ↦ ⟪T u₀, T (u n)⟫_ℝ) atTop (𝓝 ⟪T u₀, T u₀⟫_ℝ) := by
    simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] using
      hw ((innerSL ℝ (T u₀)).comp T)
  have hrhs_tend : Tendsto (fun n : ℕ ↦
      -(1 / 2 : ℝ) * (2 * ⟪T u₀, T (u n)⟫_ℝ - ‖T u₀‖ ^ 2)) atTop
      (𝓝 (-(1 / 2 : ℝ) * specNorm s V (negProj s V u₀) ^ 2)) := by
    have hlim := ((hinner.const_mul 2).sub_const (‖T u₀‖ ^ 2)).const_mul (-(1 / 2 : ℝ))
    have hrhs : -(1 / 2 : ℝ) * (2 * ⟪T u₀, T u₀⟫_ℝ - ‖T u₀‖ ^ 2) =
        -(1 / 2 : ℝ) * specNorm s V (negProj s V u₀) ^ 2 := by
      rw [real_inner_self_eq_norm_sq, specNorm_def]
      change -(1 / 2 : ℝ) * (2 * ‖T u₀‖ ^ 2 - ‖T u₀‖ ^ 2) = -(1 / 2 : ℝ) * ‖T u₀‖ ^ 2
      ring
    rwa [hrhs] at hlim
  refine ge_of_tendsto hrhs_tend (.of_forall fun n ↦ ?_)
  have hsq : 0 ≤ ‖T u₀ - T (u n)‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real] at hsq
  have hle : 2 * ⟪T u₀, T (u n)⟫_ℝ - ‖T u₀‖ ^ 2 ≤ specNorm s V (negProj s V (u n)) ^ 2 := by
    rw [specNorm_def]
    change 2 * ⟪T u₀, T (u n)⟫_ℝ - ‖T u₀‖ ^ 2 ≤ ‖T (u n)‖ ^ 2
    linarith
  linarith [hM n, hle]

end EnergyFunctional

/-! ### Definition 2.1: Weak Solutions and Critical Points -/

section WeakSolutions

/-- Intended weak solution predicate for the reduced equation Eq. (12)
(Definition 2.1(2), with the corrected `- K(x) φ_u u v` coupling sign). -/
@[nolint defsWithUnderscore]
def IsWeakSolutionEq1 {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (ht₀ : 0 < t)
    (V : R3 → ℝ) {K : R3 → ℝ} (hK : HasCouplingWeight s K) (q : ℝ) (g : R3 → ℝ)
    (u : Hs s) : Prop :=
  ∀ v : Hs s,
    u.fracDirichletForm v +
      ∫ x : R3, (V x * (u.toLp x * v.toLp x) -
        K x * ((phiOf hs₀ hs₁ ht₀ hK u).toLp x * u.toLp x * v.toLp x) -
        g x * (|u.toLp x| ^ (q - 2) * u.toLp x * v.toLp x)) = 0

/-- Definitional unfolding of `IsWeakSolutionEq1`. -/
theorem isWeakSolutionEq1_def {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (ht₀ : 0 < t)
    (V : R3 → ℝ) {K : R3 → ℝ} (hK : HasCouplingWeight s K) (q : ℝ) (g : R3 → ℝ)
    (u : Hs s) :
    IsWeakSolutionEq1 hs₀ hs₁ ht₀ V hK q g u ↔
      ∀ v : Hs s,
        u.fracDirichletForm v +
          ∫ x : R3, (V x * (u.toLp x * v.toLp x) -
            K x * ((phiOf hs₀ hs₁ ht₀ hK u).toLp x * u.toLp x * v.toLp x) -
            g x * (|u.toLp x| ^ (q - 2) * u.toLp x * v.toLp x)) = 0 := Iff.rfl

/-- Literal weak solution predicate from `LMX24.tex:596`, faithfully recording the printed
`+ K(x) φ_u u v` sign typo in Definition 2.1(2). -/
@[nolint defsWithUnderscore]
def IsWeakSolutionEq1Literal {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (ht₀ : 0 < t)
    (V : R3 → ℝ) {K : R3 → ℝ} (hK : HasCouplingWeight s K) (q : ℝ) (g : R3 → ℝ)
    (u : Hs s) : Prop :=
  ∀ v : Hs s,
    u.fracDirichletForm v +
      ∫ x : R3, (V x * (u.toLp x * v.toLp x) +
        K x * ((phiOf hs₀ hs₁ ht₀ hK u).toLp x * u.toLp x * v.toLp x) -
        g x * (|u.toLp x| ^ (q - 2) * u.toLp x * v.toLp x)) = 0

/-- Definitional unfolding of `IsWeakSolutionEq1Literal`. -/
theorem isWeakSolutionEq1Literal_def {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (ht₀ : 0 < t)
    (V : R3 → ℝ) {K : R3 → ℝ} (hK : HasCouplingWeight s K) (q : ℝ) (g : R3 → ℝ)
    (u : Hs s) :
    IsWeakSolutionEq1Literal hs₀ hs₁ ht₀ V hK q g u ↔
      ∀ v : Hs s,
        u.fracDirichletForm v +
          ∫ x : R3, (V x * (u.toLp x * v.toLp x) +
            K x * ((phiOf hs₀ hs₁ ht₀ hK u).toLp x * u.toLp x * v.toLp x) -
            g x * (|u.toLp x| ^ (q - 2) * u.toLp x * v.toLp x)) = 0 := Iff.rfl

/-- Weak solution predicate for the coupled fractional Schrödinger–Bessel system
Eq. (1) on `H^s(ℝ³) × L^{t,2}(ℝ³)` (Definition 2.1(1)). -/
@[nolint defsWithUnderscore]
def IsWeakSolutionSystem {s t : ℝ} (V K : R3 → ℝ) (q : ℝ) (g : R3 → ℝ)
    (u : Hs s) (φ : Lt2 t) : Prop :=
  (∀ ψ : Lt2 t, besselInner φ ψ = ∫ x : R3, K x * (u.toLp x ^ 2 * ψ.toLp x)) ∧
    ∀ v : Hs s,
      u.fracDirichletForm v +
        ∫ x : R3, (V x * (u.toLp x * v.toLp x) -
          K x * (φ.toLp x * u.toLp x * v.toLp x) -
          g x * (|u.toLp x| ^ (q - 2) * u.toLp x * v.toLp x)) = 0

/-- Definitional unfolding of `IsWeakSolutionSystem`. -/
theorem isWeakSolutionSystem_def {s t : ℝ} (V K : R3 → ℝ) (q : ℝ) (g : R3 → ℝ)
    (u : Hs s) (φ : Lt2 t) :
    IsWeakSolutionSystem V K q g u φ ↔
      (∀ ψ : Lt2 t, besselInner φ ψ = ∫ x : R3, K x * (u.toLp x ^ 2 * ψ.toLp x)) ∧
        ∀ v : Hs s,
          u.fracDirichletForm v +
            ∫ x : R3, (V x * (u.toLp x * v.toLp x) -
              K x * (φ.toLp x * u.toLp x * v.toLp x) -
              g x * (|u.toLp x| ^ (q - 2) * u.toLp x * v.toLp x)) = 0 := Iff.rfl

/-- Uniqueness of the Bessel equation solution: any `φ ∈ L^{t,2}(ℝ³)` solving
`(φ, ψ)_{L^{t,2}} = ∫ K u² ψ` for all `ψ ∈ L^{t,2}(ℝ³)` equals `phiOf u`. -/
theorem eq_phiOf_of_besselInner_eq {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (ht₀ : 0 < t)
    {K : R3 → ℝ} (hK : HasCouplingWeight s K) {u : Hs s} {φ : Lt2 t}
    (hφ : ∀ ψ : Lt2 t, besselInner φ ψ = ∫ x : R3, K x * (u.toLp x ^ 2 * ψ.toLp x)) :
    φ = phiOf hs₀ hs₁ ht₀ hK u := by
  let d : Lt2 t := φ - phiOf hs₀ hs₁ ht₀ hK u
  have hd_in : besselInner d d = 0 := by
    have hsub : besselInner d d = besselInner φ d - besselInner (phiOf hs₀ hs₁ ht₀ hK u) d := by
      dsimp only [d]
      rw [sub_eq_add_neg, besselInner_add_left, ← neg_one_smul ℝ, besselInner_smul_left]
      ring
    rw [hsub, hφ d, besselInner_phiOf hs₀ hs₁ ht₀ hK u d, sub_self]
  rw [besselInner_self, sq_eq_zero_iff] at hd_in
  exact sub_eq_zero.mp (eq_zero_of_besselNorm_eq_zero hd_in)

private lemma integrable_pot_mul' {s : ℝ} {V : R3 → ℝ} (hV : MemLp V ⊤ volume) (u v : Hs s) :
    Integrable (fun x : R3 ↦ V x * (u.toLp x * v.toLp x)) volume := by
  have huv : Integrable (fun x : R3 ↦ u.toLp x * v.toLp x) volume :=
    (Lp.memLp u.toLp).integrable_mul (Lp.memLp v.toLp)
  have hV_bd : ∀ᵐ x ∂volume, |V x| ≤ (eLpNorm V ⊤ volume).toReal := by
    have hlt : eLpNorm V ⊤ volume < ⊤ := hV.eLpNorm_lt_top
    rw [eLpNorm_exponent_top] at hlt ⊢
    · filter_upwards [ae_le_eLpNormEssSup (f := V) (μ := volume)] with x hx
      simpa [Real.norm_eq_abs] using ENNReal.toReal_mono hlt.ne hx
    · exact hV.aestronglyMeasurable
    · exact hV.aestronglyMeasurable
  exact huv.bdd_mul hV.aestronglyMeasurable hV_bd

private lemma integrable_nonlocal_term' {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1) (ht₀ : 0 < t)
    {K : R3 → ℝ} (hK : HasCouplingWeight s K) (u v : Hs s) :
    Integrable (fun x : R3 ↦ K x * ((phiOf hs₀ hs₁ ht₀ hK u).toLp x * u.toLp x * v.toLp x))
      volume := by
  have hK_inf : ∀ᵐ x ∂volume, |K x| ≤ (eLpNorm K ⊤ volume).toReal := by
    have hlt : eLpNorm K ⊤ volume < ⊤ := hK.2.1.eLpNorm_lt_top
    rw [eLpNorm_exponent_top] at hlt ⊢
    · filter_upwards [ae_le_eLpNormEssSup (f := K) (μ := volume)] with x hx
      simpa [Real.norm_eq_abs] using ENNReal.toReal_mono hlt.ne hx
    · exact hK.2.1.aestronglyMeasurable
    · exact hK.2.1.aestronglyMeasurable
  have hint_u := (integral_weight_mul_pow_four_le hs₀ hs₁ hK.1
    (hK.2.2.mono fun _ h ↦ h.le) u).1
  have hint_v := (integral_weight_mul_pow_four_le hs₀ hs₁ hK.1
    (hK.2.2.mono fun _ h ↦ h.le) v).1
  have hmeas : AEStronglyMeasurable (fun x : R3 ↦ K x * (u.toLp x * v.toLp x)) volume :=
    hK.2.1.aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable u.toLp).mul (Lp.aestronglyMeasurable v.toLp))
  have hmem2 : MemLp (fun x : R3 ↦ K x * (u.toLp x * v.toLp x)) 2 volume := by
    rw [memLp_two_iff_integrable_sq hmeas]
    refine (((hint_u.add hint_v).const_mul (1 / 2 : ℝ)).const_mul
        (eLpNorm K ⊤ volume).toReal).mono' (hmeas.pow 2) ?_
    filter_upwards [hK_inf, hK.2.2] with x hinf hKp
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hsq : u.toLp x ^ 2 * v.toLp x ^ 2 ≤ (1 / 2 : ℝ) * (u.toLp x ^ 4 + v.toLp x ^ 4) := by
      linarith [sq_nonneg (u.toLp x ^ 2 - v.toLp x ^ 2)]
    calc (K x * (u.toLp x * v.toLp x)) ^ 2
        = K x * (K x * (u.toLp x ^ 2 * v.toLp x ^ 2)) := by ring
      _ ≤ |K x| * (K x * (u.toLp x ^ 2 * v.toLp x ^ 2)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hKp.le (by positivity))
      _ ≤ (eLpNorm K ⊤ volume).toReal * (K x * (u.toLp x ^ 2 * v.toLp x ^ 2)) :=
          mul_le_mul_of_nonneg_right hinf (mul_nonneg hKp.le (by positivity))
      _ ≤ (eLpNorm K ⊤ volume).toReal *
            (K x * ((1 / 2 : ℝ) * (u.toLp x ^ 4 + v.toLp x ^ 4))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hKp.le) ENNReal.toReal_nonneg
      _ = (eLpNorm K ⊤ volume).toReal *
            ((1 / 2 : ℝ) * (K x * u.toLp x ^ 4 + K x * v.toLp x ^ 4)) := by ring
  refine ((Lp.memLp (phiOf hs₀ hs₁ ht₀ hK u).toLp).integrable_mul hmem2).congr ?_
  filter_upwards with x
  simp only [Pi.mul_apply]
  ring

/-- Equivalence between `IsWeakSolutionEq1` and vanishing of `energyDeriv` on all test vectors. -/
theorem isWeakSolutionEq1_iff_energyDeriv_eq_zero {s t q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (ht₀ : 0 < t) {V K g : R3 → ℝ} (hV : MemLp V ⊤ volume)
    (hK : HasCouplingWeight s K) (hq : HasSubcritNonlinWeight s q g) (u : Hs s) :
    IsWeakSolutionEq1 hs₀ hs₁ ht₀ V hK q g u ↔
      ∀ v : Hs s, energyDeriv hs₀ hs₁ ht₀ V hK q g u v = 0 := by
  refine forall_congr' fun v ↦ ?_
  have iV := integrable_pot_mul' hV u v
  have iK := integrable_nonlocal_term' hs₀ hs₁ ht₀ hK u v
  have ig := integrable_nonlinDeriv hs₀ hs₁ hq u v
  have hsplit : (∫ x : R3, (V x * (u.toLp x * v.toLp x) -
        K x * ((phiOf hs₀ hs₁ ht₀ hK u).toLp x * u.toLp x * v.toLp x) -
        g x * (|u.toLp x| ^ (q - 2) * u.toLp x * v.toLp x))) =
      (∫ x : R3, V x * (u.toLp x * v.toLp x)) -
        (1 / 4 : ℝ) * nonlocalDeriv hs₀ hs₁ ht₀ hK u v - nonlinDeriv q g u v := by
    have hsub1 := integral_sub (iV.sub iK) ig
    have hsub2 := integral_sub iV iK
    simp only [Pi.sub_apply] at hsub1 hsub2
    rw [hsub1, hsub2, nonlocalDeriv_def, nonlinDeriv_def]
    simp only [mul_assoc]
    ring
  rw [energyDeriv_def, formBilin_def, hsplit]
  constructor <;> intro h <;> linarith

/-- Equivalence between `IsWeakSolutionEq1` and criticality `fderiv ℝ φ u = 0` of
`energyFunctional`. -/
theorem isWeakSolutionEq1_iff_fderiv_eq_zero {s t q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (ht₀ : 0 < t) {V K g : R3 → ℝ} (hV : HasSpectralGapPotential s V)
    (hK : HasCouplingWeight s K) (hq : HasSubcritNonlinWeight s q g) (u : Hs s) :
    IsWeakSolutionEq1 hs₀ hs₁ ht₀ V hK q g u ↔
      fderiv ℝ (energyFunctional hs₀ hs₁ ht₀ V hK q g) u = 0 := by
  rw [isWeakSolutionEq1_iff_energyDeriv_eq_zero hs₀ hs₁ ht₀ hV.1.2 hK hq u,
    (hasFDerivAt_energyFunctional hs₀ hs₁ ht₀ hV hK hq u).fderiv,
    ContinuousLinearMap.ext_iff]
  simp only [energyDerivCLM_apply hs₀ hs₁ ht₀ hV.1.2 hK hq u, zero_apply]

/-- Equivalence between weak solutions `(u, φ)` of the coupled system Eq. (1) and
pairs `(u, phiOf u)` where `u` solves the reduced equation Eq. (12). -/
theorem isWeakSolutionSystem_iff_eq1_and_phiOf {s t : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (ht₀ : 0 < t) (V : R3 → ℝ) {K : R3 → ℝ} (hK : HasCouplingWeight s K)
    (q : ℝ) (g : R3 → ℝ) (u : Hs s) (φ : Lt2 t) :
    IsWeakSolutionSystem V K q g u φ ↔
      IsWeakSolutionEq1 hs₀ hs₁ ht₀ V hK q g u ∧ φ = phiOf hs₀ hs₁ ht₀ hK u := by
  constructor
  · rintro ⟨h1, h2⟩
    have hphi : φ = phiOf hs₀ hs₁ ht₀ hK u := eq_phiOf_of_besselInner_eq hs₀ hs₁ ht₀ hK h1
    refine ⟨?_, hphi⟩
    intro v
    simpa only [hphi] using h2 v
  · rintro ⟨heq1, rfl⟩
    exact ⟨besselInner_phiOf hs₀ hs₁ ht₀ hK u, heq1⟩

/-- Equivalence between weak solutions `(u, φ)` of the coupled system Eq. (1) and
critical points `fderiv ℝ φ_EL u = 0` paired with `φ = phiOf u`. -/
theorem isWeakSolutionSystem_iff_fderiv_eq_zero {s t q : ℝ} (hs₀ : 3 / 4 < s) (hs₁ : s < 1)
    (ht₀ : 0 < t) {V K g : R3 → ℝ} (hV : HasSpectralGapPotential s V)
    (hK : HasCouplingWeight s K) (hq : HasSubcritNonlinWeight s q g) (u : Hs s) (φ : Lt2 t) :
    IsWeakSolutionSystem V K q g u φ ↔
      fderiv ℝ (energyFunctional hs₀ hs₁ ht₀ V hK q g) u = 0 ∧
        φ = phiOf hs₀ hs₁ ht₀ hK u := by
  rw [isWeakSolutionSystem_iff_eq1_and_phiOf hs₀ hs₁ ht₀ V hK q g u φ,
    isWeakSolutionEq1_iff_fderiv_eq_zero hs₀ hs₁ ht₀ hV hK hq u]

end WeakSolutions

end Papers.arxiv_2402_12006
