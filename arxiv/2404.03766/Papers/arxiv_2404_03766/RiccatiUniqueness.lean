module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ala' Alalabi and Kirsten Morris, "Finite-time Linear-Quadratic optimal control of partial
differential-algebraic equations", arXiv:2404.03766 (v1), https://arxiv.org/abs/2404.03766.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2404_03766.RiccatiDRE

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Semigroups.Generator.IteratedDomain
import TauCeti.Analysis.Semigroups.Resolvent.Identity

/-!
# Uniqueness of Solutions to the Weak Differential Riccati Equation on `X₁`

This module completes the formalization of Lemma 4.5 of Ala'
Alalabi and Kirsten Morris,
*Finite-time Linear-Quadratic optimal control of partial differential-algebraic equations*
(`arXiv:2404.03766v1`), proving uniqueness of solutions to the weak/bilinear differential Riccati
equation (`IsWeakDRE`) on `[t₀, t_f]`.

## Proof strategy

For any strongly continuous self-adjoint family `P : ℝ → X₁ →L[ℝ] X₁` satisfying `IsWeakDRE` on
`[t₀, t_f]`, uniform operator norm boundedness on `[t₀, t_f]` follows from `banach_steinhaus`.
To differentiate `τ ↦ ⟨y(τ), P(τ) y(τ)⟩` along an arbitrary mild trajectory
`y(τ) = state1 x₁ u s τ` without assuming `P(τ) D(A₁) ⊂ D(A₁*)`, we apply the Yosida resolvent
smoothing `J_λ := λ • T.resolvent hb λ hlam` (`J_λ y(τ) ∈ D(T.generator)` is `C¹` with derivative
`T.generator (J_λ y(τ)) + J_λ B̃₁ u(τ)`), differentiate `τ ↦ ⟨J_λ y(τ), P(τ) (J_λ y(τ))⟩` via the
weak DRE identity (canceling the two unbounded generator pairings), integrate over `[s, t_f]`, and
pass to `λ → +∞` using `λ R(λ) → I` strongly (`tendsto_smul_resolventFun_apply`).

Completion of squares gives the Curtain–Zwart fundamental identity
$$J_1(x_1, u; s, t_f) = \langle x_1, P(s) x_1\rangle + \int_s^{t_f}
  \bigl\langle u(\tau) + \tilde{R}^{-1}\tilde{B}_1^\dagger P(\tau) x_1(\tau),
    \tilde{R}\bigl(u(\tau) + \tilde{R}^{-1}\tilde{B}_1^\dagger P(\tau) x_1(\tau)\bigr)
  \bigr\rangle\,d\tau,$$
showing `⟨x₁, P(s) x₁⟩ ≤ ⟨x₁, Π₁(s) x₁⟩` (by taking `u = u^{opt}`), while a weighted-norm Banach
fixed point for the closed-loop Volterra equation driven by `-B̃₁ R̃⁻¹ B̃₁† P(τ)` yields a
continuous control realizing equality and hence `⟨x₁, Π₁(s) x₁⟩ ≤ ⟨x₁, P(s) x₁⟩`. Polarization
concludes `P(s) = Π₁(s; t_f)` for every `s ∈ [t₀, t_f]`.

## Main declarations

* `Papers.arxiv_2404_03766.RadialPDAE.QuadraticWeights.continuousOn_IsWeakDRE`: joint
  continuity of `τ ↦ P τ (z τ)` on `[t₀, t_f]` for strongly continuous `P` and continuous `z`.
* `Papers.arxiv_2404_03766.RadialPDAE.QuadraticWeights.reducedCost_eq_inner_IsWeakDRE`:
  completion-of-squares identity for any `IsWeakDRE` solution along continuous controls on
  `[s, t_f]`.
* `Papers.arxiv_2404_03766.RadialPDAE.QuadraticWeights.Pi1_eq_of_isWeakDRE` (Lemma 4.5
  uniqueness): any `P` satisfying `IsWeakDRE` agrees with `Π₁(s; t_f)` for all `s ∈ [t₀, t_f]`.

## Source correspondence

Corresponds to `ex_article.tex` (`arXiv:2404.03766v1`):
* `\label{lemma-self-adjoint-pi1}` (Lemma 4.5, uniqueness): `Pi1_eq_of_isWeakDRE`.

## Formalization Notes

None (weak-form uniqueness avoids any domain hypothesis `P(t) D(A₁) ⊂ D(A₁*)`; see
`README.md#formalization-notes`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups
open scoped Topology NNReal RealInnerProductSpace

namespace Papers.arxiv_2404_03766

namespace RadialPDAE

namespace QuadraticWeights

variable {X Z U : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {sys : RadialPDAE X Z U}

/-! ### 1. Uniform Bounds, Strong Continuity Evaluation, and Product Differentiation -/

private lemma exists_bound_of_strongly_continuous {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {P : ℝ → Y →L[ℝ] Y} {t0 tf : ℝ} (_ht : t0 ≤ tf)
    (hP : ∀ y : Y, ContinuousOn (fun t ↦ P t y) (Icc t0 tf)) :
    ∃ CP : ℝ, 0 ≤ CP ∧ ∀ t ∈ Icc t0 tf, ‖P t‖ ≤ CP := by
  have hpt : ∀ y : Y, ∃ C, ∀ t : Icc t0 tf, ‖P t y‖ ≤ C := fun y ↦ by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hP y)
    exact ⟨B, fun ⟨t, ht'⟩ ↦ hB t ht'⟩
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun t : Icc t0 tf ↦ P t) hpt
  refine ⟨max C 0, le_max_right _ _, fun t ht' ↦ (hC ⟨t, ht'⟩).trans (le_max_left _ _)⟩

/-- Joint continuity of `t ↦ P t (z t)` on `[a, b]` when `P` is strongly continuous on `[t₀, t_f]`
and `z` is continuous on `[a, b]`. -/
theorem continuousOn_IsWeakDRE {P : ℝ → sys.X1 →L[ℝ] sys.X1} {t0 tf a b : ℝ}
    (ha : t0 ≤ a) (hab : a ≤ b) (hb : b ≤ tf)
    (hP_cont : ∀ x1 : sys.X1, ContinuousOn (fun t ↦ P t x1) (Icc t0 tf))
    {z : ℝ → sys.X1} (hz : ContinuousOn z (Icc a b)) :
    ContinuousOn (fun t ↦ P t (z t)) (Icc a b) := by
  obtain ⟨CP, _, hCP⟩ := exists_bound_of_strongly_continuous (ha.trans (hab.trans hb)) hP_cont
  intro r hr
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hPr := (hP_cont (z r)).mono (Icc_subset_Icc ha hb) r hr
  have hzr := hz r hr
  obtain ⟨δP, hδP, hPd⟩ := Metric.continuousWithinAt_iff.mp hPr (ε / 2) (half_pos hε)
  obtain ⟨δz, hδz, hzd⟩ := Metric.continuousWithinAt_iff.mp hzr
    (ε / (2 * (CP + 1))) (by positivity)
  refine ⟨min δP δz, lt_min hδP hδz, fun t ht htd ↦ ?_⟩
  have hP_lt := hPd ht (htd.trans_le (min_le_left _ _))
  have hz_lt := hzd ht (htd.trans_le (min_le_right _ _))
  have hPt : ‖P t‖ ≤ CP := hCP t ⟨ha.trans ht.1, ht.2.trans hb⟩
  have hsp : P t (z t) - P r (z r) = P t (z t - z r) + (P t (z r) - P r (z r)) := by
    rw [map_sub]; abel
  rw [dist_eq_norm, hsp]
  have h1 : ‖P t (z t - z r)‖ < ε / 2 := by
    calc ‖P t (z t - z r)‖ ≤ ‖P t‖ * ‖z t - z r‖ := (P t).le_opNorm _
      _ ≤ (CP + 1) * ‖z t - z r‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (CP + 1) * (ε / (2 * (CP + 1))) :=
          mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hz_lt) (by positivity)
      _ = ε / 2 := by field_simp
  have h2 : ‖P t (z r) - P r (z r)‖ < ε / 2 := by simpa [dist_eq_norm] using hP_lt
  exact (norm_add_le _ _).trans_lt (by linarith)

private lemma hasDerivWithinAt_inner_IsWeakDRE (w : QuadraticWeights sys)
    {P : ℝ → sys.X1 →L[ℝ] sys.X1} {t0 tf s : ℝ} (hs : t0 ≤ s) (htf : s < tf)
    (hP : w.IsWeakDRE P t0 tf)
    {y y' : ℝ → sys.X1} (hy_dom : ∀ t ∈ Icc s tf, y t ∈ sys.T.domain)
    (hy_der : ∀ t ∈ Icc s tf, HasDerivWithinAt y (y' t) (Icc s tf) t)
    {r : ℝ} (hr : r ∈ Icc s tf) :
    HasDerivWithinAt (fun t ↦ ⟪y t, P t (y t)⟫)
      (2 * ⟪y' r, P r (y r)⟫
        - 2 * ⟪y r, P r (sys.T.generator ⟨y r, sys.T.generator_domain.symm ▸ hy_dom r hr⟩)⟫
        + ⟪P r (y r), sys.B1Tilde (w.RTildeInv (sys.B1Tilde.adjoint (P r (y r))))⟫
        - ⟪y r, w.Q1 (y r)⟫)
      (Icc s tf) r := by
  obtain ⟨_, hP_cont, hP_sa, _, hP_dre⟩ := hP
  obtain ⟨CP, _, hCP⟩ := exists_bound_of_strongly_continuous (hs.trans htf.le) hP_cont
  have hy_cont : ContinuousOn y (Icc s tf) := fun t ht ↦ (hy_der t ht).continuousWithinAt
  have hr_full : r ∈ Icc t0 tf := ⟨hs.trans hr.1, hr.2⟩
  have hPyy_cont : ContinuousWithinAt (fun t ↦ P t (y t)) (Icc s tf) r :=
    continuousOn_IsWeakDRE hs htf.le le_rfl hP_cont hy_cont r hr
  let yr := y r
  let Ay : sys.X1 := sys.T.generator ⟨yr, sys.T.generator_domain.symm ▸ hy_dom r hr⟩
  let Bop : sys.X1 →L[ℝ] sys.X1 := sys.B1Tilde.comp (w.RTildeInv.comp sys.B1Tilde.adjoint)
  let LP : ℝ := -2 * ⟪yr, P r Ay⟫ + ⟪P r yr, Bop (P r yr)⟫ - ⟪yr, w.Q1 yr⟫
  have hd_P : HasDerivWithinAt (fun t ↦ ⟪yr, P t yr⟫) LP (Icc s tf) r := by
    have h0 := (hP_dre (hy_dom r hr) (hy_dom r hr) hr_full).mono (Icc_subset_Icc_left hs)
    have hsym : ⟪Ay, P r yr⟫ = ⟪yr, P r Ay⟫ := by
      have hsa := hP_sa r hr_full
      rw [real_inner_comm]
      exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa yr Ay
    convert h0 using 1
    change -2 * ⟪yr, P r Ay⟫ + ⟪P r yr, Bop (P r yr)⟫ - ⟪yr, w.Q1 yr⟫ =
      -⟪yr, P r Ay⟫ - ⟪Ay, P r yr⟫ + ⟪P r yr, Bop (P r yr)⟫ - ⟪yr, w.Q1 yr⟫
    rw [hsym]
    ring
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have h1_t : Tendsto (fun t ↦ ⟪slope y r t, P t (y t)⟫)
      (𝓝[Icc s tf \ {r}] r) (𝓝 ⟪y' r, P r yr⟫) :=
    ((hasDerivWithinAt_iff_tendsto_slope.mp (hy_der r hr)).inner
      (hPyy_cont.tendsto.mono_left (nhdsWithin_mono _ Set.sdiff_subset)))
  obtain ⟨δ1, hδ1, h1⟩ := Metric.tendsto_nhdsWithin_nhds.mp h1_t (ε / 4) (by positivity)
  obtain ⟨δ2, hδ2, h2⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hasDerivWithinAt_iff_tendsto_slope.mp hd_P) (ε / 4) (by positivity)
  have h3_t : Tendsto (fun t ↦ ⟪slope y r t, P r yr⟫)
      (𝓝[Icc s tf \ {r}] r) (𝓝 ⟪y' r, P r yr⟫) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp (hy_der r hr)).inner tendsto_const_nhds
  obtain ⟨δ3, hδ3, h3⟩ := Metric.tendsto_nhdsWithin_nhds.mp h3_t (ε / 4) (by positivity)
  have htend_P :
      Tendsto (fun t ↦ ⟪P t (slope y r t) - P r (slope y r t), yr⟫)
        (𝓝[Icc s tf \ {r}] r) (𝓝 0) := by
    have hlim_P : Tendsto (fun t ↦ P t (slope y r t) - P r (slope y r t))
        (𝓝[Icc s tf \ {r}] r) (𝓝 0) := by
      have hPt_r : Tendsto (fun t ↦ P t (y' r) - P r (y' r)) (𝓝[Icc s tf \ {r}] r) (𝓝 0) := by
        have hPr_c := (hP_cont (y' r)).mono (Icc_subset_Icc_left hs) r hr
        have hsub0 : Tendsto (fun t ↦ P t (y' r) - P r (y' r)) (𝓝[Icc s tf] r)
            (𝓝 (P r (y' r) - P r (y' r))) := hPr_c.tendsto.sub tendsto_const_nhds
        rw [sub_self] at hsub0
        exact hsub0.mono_left (nhdsWithin_mono _ Set.sdiff_subset)
      have hdiff_s : Tendsto (fun t ↦ (P t - P r) (slope y r t - y' r))
          (𝓝[Icc s tf \ {r}] r) (𝓝 0) := by
        rw [Metric.tendsto_nhdsWithin_nhds]
        intro η hη
        obtain ⟨δs, hδs, hs_d⟩ := Metric.tendsto_nhdsWithin_nhds.mp
          (hasDerivWithinAt_iff_tendsto_slope.mp (hy_der r hr))
          (η / (2 * (CP + 1))) (by positivity)
        refine ⟨δs, hδs, fun t ht htd ↦ ?_⟩
        have hPt : ‖P t‖ ≤ CP := hCP t ⟨hs.trans ht.1.1, ht.1.2⟩
        have hPr : ‖P r‖ ≤ CP := hCP r hr_full
        have hsl_lt := hs_d ht htd
        rw [dist_eq_norm] at hsl_lt ⊢
        rw [sub_zero]
        calc ‖(P t - P r) (slope y r t - y' r)‖
            ≤ ‖P t - P r‖ * ‖slope y r t - y' r‖ := (P t - P r).le_opNorm _
          _ ≤ (2 * (CP + 1)) * ‖slope y r t - y' r‖ := by
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              calc ‖P t - P r‖ ≤ ‖P t‖ + ‖P r‖ := norm_sub_le _ _
                _ ≤ CP + CP := add_le_add hPt hPr
                _ ≤ 2 * (CP + 1) := by linarith
          _ < (2 * (CP + 1)) * (η / (2 * (CP + 1))) :=
              mul_lt_mul_of_pos_left hsl_lt (by positivity)
          _ = η := by field_simp
      have heq_fn : (fun t ↦ (P t - P r) (slope y r t - y' r) + (P t (y' r) - P r (y' r))) =
          (fun t ↦ P t (slope y r t) - P r (slope y r t)) := by
        ext t
        simp only [sub_apply, map_sub]
        abel_nf
      simpa only [heq_fn, add_zero] using hdiff_s.add hPt_r
    simpa only [inner_zero_left] using hlim_P.inner tendsto_const_nhds
  obtain ⟨δ4, hδ4, h4⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend_P (ε / 4) (by positivity)
  refine ⟨min (min δ1 δ2) (min δ3 δ4), lt_min (lt_min hδ1 hδ2) (lt_min hδ3 hδ4), fun t ht htd ↦ ?_⟩
  have h1' := h1 ht (htd.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have h2' := h2 ht (htd.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have h3' := h3 ht (htd.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have h4' := h4 ht (htd.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have ht_full : t ∈ Icc t0 tf := ⟨hs.trans ht.1.1, ht.1.2⟩
  have hsa_t : IsSelfAdjoint (P t) := hP_sa t ht_full
  have hsa_r : IsSelfAdjoint (P r) := hP_sa r hr_full
  have hsym_tr : ⟪P t (y t - yr), yr⟫ = ⟪y t - yr, P t yr⟫ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa_t (y t - yr) yr
  have hsym_rr : ⟪P r (y t - yr), yr⟫ = ⟪y t - yr, P r yr⟫ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa_r (y t - yr) yr
  have hnum :
      ⟪y t, P t (y t)⟫ - ⟪yr, P r yr⟫ =
      ⟪y t - yr, P t (y t)⟫ + (⟪yr, P t yr⟫ - ⟪yr, P r yr⟫) +
        ⟪y t - yr, P r yr⟫ + ⟪P t (y t - yr) - P r (y t - yr), yr⟫ := by
    have ha : ⟪y t, P t (y t)⟫ = ⟪y t - yr, P t (y t)⟫ + ⟪yr, P t (y t)⟫ := by
      rw [← inner_add_left, sub_add_cancel]
    have hb : ⟪yr, P t (y t)⟫ = ⟪yr, P t yr⟫ + ⟪yr, P t (y t - yr)⟫ := by
      rw [← inner_add_right, ← map_add, add_sub_cancel]
    have hc : ⟪yr, P t (y t - yr)⟫ = ⟪y t - yr, P t yr⟫ := by
      rw [real_inner_comm]
      exact hsym_tr
    have hd : ⟪P t (y t - yr) - P r (y t - yr), yr⟫ =
        ⟪y t - yr, P t yr⟫ - ⟪y t - yr, P r yr⟫ := by
      rw [inner_sub_left, hsym_tr, hsym_rr]
    rw [ha, hb, hc, hd]
    ring
  have hslope_split :
      slope (fun τ ↦ ⟪y τ, P τ (y τ)⟫) r t - (2 * ⟪y' r, P r yr⟫ + LP) =
      (⟪slope y r t, P t (y t)⟫ - ⟪y' r, P r yr⟫) +
      (slope (fun τ ↦ ⟪yr, P τ yr⟫) r t - LP) +
      (⟪slope y r t, P r yr⟫ - ⟪y' r, P r yr⟫) +
      ⟪P t (slope y r t) - P r (slope y r t), yr⟫ := by
    have hnum' :
        (t - r)⁻¹ * (⟪y t, P t (y t)⟫ - ⟪yr, P r yr⟫) =
        (t - r)⁻¹ * ⟪y t - yr, P t (y t)⟫ + (t - r)⁻¹ * (⟪yr, P t yr⟫ - ⟪yr, P r yr⟫) +
          (t - r)⁻¹ * ⟪y t - yr, P r yr⟫ +
          (t - r)⁻¹ * ⟪P t (y t - yr) - P r (y t - yr), yr⟫ := by
      rw [hnum]; ring
    have hs1 : ⟪(t - r)⁻¹ • (y t - yr), P t (y t)⟫ =
        (t - r)⁻¹ * ⟪y t - yr, P t (y t)⟫ := real_inner_smul_left _ _ _
    have hs2 : ⟪(t - r)⁻¹ • (y t - yr), P r yr⟫ =
        (t - r)⁻¹ * ⟪y t - yr, P r yr⟫ := real_inner_smul_left _ _ _
    have hs3 : ⟪P t ((t - r)⁻¹ • (y t - yr)) - P r ((t - r)⁻¹ • (y t - yr)), yr⟫ =
        (t - r)⁻¹ * ⟪P t (y t - yr) - P r (y t - yr), yr⟫ := by
      rw [map_smul, map_smul, ← smul_sub, real_inner_smul_left]
    have hsl_y : slope y r t = (t - r)⁻¹ • (y t - yr) :=
      slope_def_module y r t
    have hsl_p : slope (fun τ ↦ ⟪yr, P τ yr⟫) r t =
        (t - r)⁻¹ * (⟪yr, P t yr⟫ - ⟪yr, P r yr⟫) := by
      rw [slope_def_field]; ring
    have hsl_all :
        slope (fun τ ↦ ⟪y τ, P τ (y τ)⟫) r t =
        (t - r)⁻¹ * (⟪y t, P t (y t)⟫ - ⟪yr, P r yr⟫) := by
      rw [slope_def_field]; dsimp only [yr]; ring
    rw [hsl_all, hsl_p, hsl_y, hs1, hs2, hs3, hnum']
    ring
  rw [Real.dist_eq] at h1' h2' h3' h4' ⊢
  have hL_eq :
      2 * ⟪y' r, P r (y r)⟫
        - 2 * ⟪y r, P r (sys.T.generator ⟨y r, sys.T.generator_domain.symm ▸ hy_dom r hr⟩)⟫
        + ⟪P r (y r), sys.B1Tilde (w.RTildeInv (sys.B1Tilde.adjoint (P r (y r))))⟫
        - ⟪y r, w.Q1 (y r)⟫ = 2 * ⟪y' r, P r yr⟫ + LP := by
    change _ = 2 * ⟪y' r, P r yr⟫ + (-2 * ⟪yr, P r Ay⟫ + ⟪P r yr, Bop (P r yr)⟫ - ⟪yr, w.Q1 yr⟫)
    simp only [yr, Ay, Bop, ContinuousLinearMap.comp_apply]
    ring
  rw [hL_eq, hslope_split]
  have ha1 := abs_add_le
    ((⟪slope y r t, P t (y t)⟫ - ⟪y' r, P r yr⟫) +
      (slope (fun τ ↦ ⟪yr, P τ yr⟫) r t - LP) +
      (⟪slope y r t, P r yr⟫ - ⟪y' r, P r yr⟫))
    ⟪P t (slope y r t) - P r (slope y r t), yr⟫
  have ha2 := abs_add_le
    ((⟪slope y r t, P t (y t)⟫ - ⟪y' r, P r yr⟫) +
      (slope (fun τ ↦ ⟪yr, P τ yr⟫) r t - LP))
    (⟪slope y r t, P r yr⟫ - ⟪y' r, P r yr⟫)
  have ha3 := abs_add_le
    (⟪slope y r t, P t (y t)⟫ - ⟪y' r, P r yr⟫)
    (slope (fun τ ↦ ⟪yr, P τ yr⟫) r t - LP)
  simp only [sub_zero] at h4'
  linarith

/-! ### 2. Yosida Resolvent Smoothing of Mild Trajectories and Completion of Squares -/

private lemma yosida_smooth_classical (sys : RadialPDAE X Z U) (x1 : sys.X1) {u : ℝ → U}
    {s tf : ℝ} (hsf : s < tf) (hu : ContinuousOn u (Icc s tf))
    {ω M lam : ℝ} (hb : sys.T.HasGrowthBound ω M) (hlam : ω < lam) :
    let J := lam • sys.T.resolvent hb lam hlam
    let y : ℝ → sys.X1 := fun τ ↦ J (sys.state1 x1 u s τ)
    ∃ hy : (∀ τ : ℝ, y τ ∈ sys.T.domain),
      (∀ τ ∈ Icc s tf,
        HasDerivWithinAt y
          (sys.T.generator ⟨y τ, sys.T.generator_domain.symm ▸ hy τ⟩ +
            J (sys.B1Tilde (u τ)))
          (Icc s tf) τ) ∧
      ContinuousOn
        (fun τ ↦
          sys.T.generator ⟨y τ, sys.T.generator_domain.symm ▸ hy τ⟩ + J (sys.B1Tilde (u τ)))
        (Icc s tf) := by
  intro J y
  have hmem : ∀ τ : ℝ, y τ ∈ sys.T.domain := fun τ ↦
    Submodule.smul_mem _ _ (sys.T.resolvent_mem_domain hb lam hlam _)
  let uExt : ℝ → U := fun r ↦ u (min (s + r) tf)
  have huExt : ContinuousOn uExt (Ici 0) :=
    hu.comp ((continuous_const.add continuous_id).min continuous_const).continuousOn
      fun r hr ↦ ⟨le_min (by linarith [mem_Ici.mp hr]) hsf.le, min_le_right _ _⟩
  let f : ℝ → sys.X1 := fun r ↦ J (sys.B1Tilde (uExt r))
  have hf_cont : ContinuousOn f (Ici 0) :=
    J.continuous.comp_continuousOn (sys.B1Tilde.continuous.comp_continuousOn huExt)
  have hf_dom : ∃ g : ℝ → sys.X1, ContinuousOn g (Ici 0) ∧
      ∀ r : ℝ, 0 ≤ r → ∃ hr : f r ∈ sys.T.domain,
        sys.T.generator ⟨f r, sys.T.generator_domain.symm ▸ hr⟩ = g r := by
    let AJ : sys.X1 → sys.X1 := fun z ↦ lam • (J z - z)
    have hAJ : ∀ z : sys.X1, ∃ hz : J z ∈ sys.T.domain,
        sys.T.generator ⟨J z, sys.T.generator_domain.symm ▸ hz⟩ = AJ z := fun z ↦ by
      have hz := Submodule.smul_mem sys.T.domain lam (sys.T.resolvent_mem_domain hb lam hlam z)
      refine ⟨hz, ?_⟩
      have hcomm :
          (⟨J z, sys.T.generator_domain.symm ▸ hz⟩ : sys.T.generator.domain) =
          lam • ⟨sys.T.resolvent hb lam hlam z,
            sys.T.generator_domain.symm ▸ sys.T.resolvent_mem_domain hb lam hlam z⟩ :=
        Subtype.ext rfl
      rw [hcomm, sys.T.generator.map_smul]
      have hri := sys.T.resolventRightInv hb lam hlam z
      have hgen : (sys.T.generator
            ⟨sys.T.resolvent hb lam hlam z,
              sys.T.generator_domain.symm ▸ sys.T.resolvent_mem_domain hb lam hlam z⟩ : sys.X1) =
          lam • sys.T.resolvent hb lam hlam z - z := by
        have heq := eq_add_of_sub_eq' hri
        exact (sub_eq_iff_eq_add.mpr (by rw [← heq])).symm
      change lam • (sys.T.generator
            ⟨sys.T.resolvent hb lam hlam z,
              sys.T.generator_domain.symm ▸ sys.T.resolvent_mem_domain hb lam hlam z⟩ : sys.X1) =
        AJ z
      rw [hgen]
      rfl
    let g : ℝ → sys.X1 := fun r ↦ AJ (sys.B1Tilde (uExt r))
    have hg_cont : ContinuousOn g (Ici 0) := by
      have hAJ_cont : Continuous AJ := by fun_prop
      exact hAJ_cont.comp_continuousOn (sys.B1Tilde.continuous.comp_continuousOn huExt)
    exact ⟨g, hg_cont, fun r _ ↦ hAJ (sys.B1Tilde (uExt r))⟩
  have hcl := sys.T.isInhomogeneousClassicalSolution_duhamel
    (Submodule.smul_mem sys.T.domain lam (sys.T.resolvent_mem_domain hb lam hlam x1))
    hf_cont hf_dom
  have hy_eq : ∀ τ ∈ Icc s tf, y τ = sys.T.duhamel f (J x1) (τ - s) := fun τ hτ ↦ by
    change J (sys.state1 x1 u s τ) = _
    rw [sys.state1_eq_duhamel x1 u hτ.1]
    have h0 : 0 ≤ τ - s := sub_nonneg.mpr hτ.1
    rw [sys.T.duhamel_eq_add_intervalIntegral _ x1 h0,
      sys.T.duhamel_eq_add_intervalIntegral _ (J x1) h0]
    have hint : IntervalIntegrable
        (fun r ↦ sys.T.realOperator (τ - s - r) (sys.B1Tilde (u (s + r))))
        volume 0 (τ - s) := by
      have hcont : ContinuousOn
          (fun r ↦ sys.T.realOperator (τ - s - r) (sys.B1Tilde (u (s + r)))) (Icc 0 (τ - s)) :=
        sys.T.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
          (sys.B1Tilde.continuous.comp_continuousOn <|
            hu.comp (continuous_const.add continuous_id).continuousOn fun r hr ↦
              ⟨by linarith [hr.1], by linarith [hr.2, hτ.2]⟩)
      exact (uIcc_of_le h0 ▸ hcont).intervalIntegrable
    have hcomm_J : ∀ t : ℝ, 0 ≤ t → ∀ z : sys.X1,
        J (sys.T.realOperator t z) = sys.T.realOperator t (J z) := fun t ht z ↦ by
      have hcomm_r : sys.T.resolvent hb lam hlam (sys.T.realOperator t z) =
          sys.T.realOperator t (sys.T.resolvent hb lam hlam z) := by
        rw [sys.T.resolvent_apply, sys.T.resolvent_apply,
          ← (sys.T.realOperator t).integral_comp_comm
            (sys.T.integrableOn_resolvent_integrand hb lam hlam z).integrable]
        refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
        rw [ContinuousLinearMap.map_smul,
          ← sys.T.realOperator_add_apply t r ht hr.le, add_comm t r,
          sys.T.realOperator_add_apply r t hr.le ht]
      change lam • sys.T.resolvent hb lam hlam (sys.T.realOperator t z) =
        sys.T.realOperator t (lam • sys.T.resolvent hb lam hlam z)
      rw [hcomm_r, map_smul]
    change J (sys.T.realOperator (τ - s) x1 +
        ∫ r in (0 : ℝ)..(τ - s), sys.T.realOperator (τ - s - r) (sys.B1Tilde (u (s + r)))) =
      sys.T.realOperator (τ - s) (J x1) +
        ∫ r in (0 : ℝ)..(τ - s), sys.T.realOperator (τ - s - r) (f r)
    rw [map_add, hcomm_J (τ - s) h0 x1, ← J.intervalIntegral_comp_comm hint]
    congr 1
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le h0] at hr
    have hmin : min (s + r) tf = s + r := min_eq_left (by linarith [hr.2, hτ.2])
    simp only [f, uExt, hmin]
    exact hcomm_J (τ - s - r) (sub_nonneg.mpr hr.2) _
  refine ⟨hmem, fun τ hτ ↦ ?_, ?_⟩
  · have h0 : 0 ≤ τ - s := sub_nonneg.mpr hτ.1
    have hd_sub : HasDerivWithinAt (fun t : ℝ ↦ t - s) 1 (Icc s tf) τ :=
      (hasDerivWithinAt_id τ (Icc s tf)).sub_const s
    have hmaps : MapsTo (fun t : ℝ ↦ t - s) (Icc s tf) (Ici 0) :=
      fun _ ht ↦ sub_nonneg.mpr ht.1
    have hd_sh := (hcl.hasDerivWithinAt h0).scomp τ hd_sub hmaps
    rw [one_smul] at hd_sh
    have hyτ : y τ = sys.T.duhamel f (J x1) (τ - s) := hy_eq τ hτ
    have hmin : min (s + (τ - s)) tf = τ := by rw [add_sub_cancel]; exact min_eq_left hτ.2
    have heq_rhs :
        sys.T.generator ⟨sys.T.duhamel f (J x1) (τ - s),
          sys.T.generator_domain.symm ▸ hcl.mem_domain h0⟩ + f (τ - s) =
        sys.T.generator ⟨y τ, sys.T.generator_domain.symm ▸ hmem τ⟩ + J (sys.B1Tilde (u τ)) := by
      have hsub : (⟨sys.T.duhamel f (J x1) (τ - s),
            sys.T.generator_domain.symm ▸ hcl.mem_domain h0⟩ :
            sys.T.generator.domain) =
          ⟨y τ, sys.T.generator_domain.symm ▸ hmem τ⟩ := Subtype.ext hyτ.symm
      rw [hsub]
      simp only [f, uExt, hmin]
    exact (hd_sh.congr_deriv heq_rhs).congr (fun t ht ↦ hy_eq t ht) hyτ
  · obtain ⟨_, u', hu'_cont, hu'_der⟩ := isInhomogeneousClassicalSolution_iff.mp hcl
    have hgen_du := hu'_cont.comp (continuous_id.sub continuous_const).continuousOn
      (fun _ (ht : _ ∈ Icc s tf) ↦ mem_Ici.mpr (sub_nonneg.mpr ht.1))
    refine hgen_du.congr fun τ hτ ↦ ?_
    have h0 : 0 ≤ τ - s := sub_nonneg.mpr hτ.1
    obtain ⟨hut, _, heq⟩ := hu'_der (τ - s) h0
    have hyτ := hy_eq τ hτ
    have hsub : (⟨sys.T.duhamel f (J x1) (τ - s), hut⟩ : sys.T.generator.domain) =
        ⟨y τ, sys.T.generator_domain.symm ▸ hmem τ⟩ := Subtype.ext hyτ.symm
    have hmin : min (s + (τ - s)) tf = τ := by rw [add_sub_cancel]; exact min_eq_left hτ.2
    change _ = u' (τ - s)
    rw [heq]
    congr 1
    · exact congrArg sys.T.generator hsub.symm
    · simp only [f, uExt, hmin]

/-- **Curtain–Zwart Completion-of-Squares Identity** for any `IsWeakDRE` solution `P`:
for every `s ∈ [t₀, t_f]`, `x₁ ∈ X₁`, and continuous control `u` on `[s, t_f]`,
$$J_1(x_1, u; s, t_f) = \langle x_1, P(s) x_1\rangle + \int_s^{t_f}
  \bigl\langle u(\tau) + \tilde{R}^{-1}\tilde{B}_1^\dagger P(\tau) x_1(\tau),
    \tilde{R}\bigl(u(\tau) + \tilde{R}^{-1}\tilde{B}_1^\dagger P(\tau) x_1(\tau)\bigr)
  \bigr\rangle\,d\tau.$$ -/
theorem reducedCost_eq_inner_IsWeakDRE (w : QuadraticWeights sys)
    {P : ℝ → sys.X1 →L[ℝ] sys.X1} {t0 tf s : ℝ} (hs : t0 ≤ s) (htf : s ≤ tf)
    (hP : w.IsWeakDRE P t0 tf) (x1 : sys.X1) {u : ℝ → U} (hu : ContinuousOn u (Icc s tf)) :
    w.reducedCost x1 u s tf =
      ⟪x1, P s x1⟫ +
        ∫ τ in s..tf,
          ⟪u τ + w.RTildeInv (sys.B1Tilde.adjoint (P τ (sys.state1 x1 u s τ))),
            w.RTilde (u τ + w.RTildeInv (sys.B1Tilde.adjoint (P τ (sys.state1 x1 u s τ))))⟫ := by
  have hP' := hP
  obtain ⟨_, hP_cont, hP_sa, hP_tf, _⟩ := hP
  rcases eq_or_lt_of_le htf with rfl | hsf
  · rw [reducedCost_def, state1_self, intervalIntegral.integral_same, add_zero,
      intervalIntegral.integral_same, add_zero, hP_tf, w.inner_G1]
  have hx_cont : ContinuousOn (fun τ ↦ sys.state1 x1 u s τ) (Icc s tf) :=
    sys.continuousOn_state1 x1 hsf.le hu
  have hPx_cont : ContinuousOn (fun τ ↦ P τ (sys.state1 x1 u s τ)) (Icc s tf) :=
    continuousOn_IsWeakDRE hs hsf.le le_rfl hP_cont hx_cont
  let K : ℝ → U := fun τ ↦ w.RTildeInv (sys.B1Tilde.adjoint (P τ (sys.state1 x1 u s τ)))
  have hQ_cont : ContinuousOn (fun τ ↦ ⟪sys.state1 x1 u s τ, w.Q1 (sys.state1 x1 u s τ)⟫)
      (Icc s tf) :=
    hx_cont.inner (w.Q1.continuous.comp_continuousOn hx_cont)
  have hR_cont : ContinuousOn (fun τ ↦ ⟪u τ, w.RTilde (u τ)⟫) (Icc s tf) :=
    hu.inner (w.RTilde.continuous.comp_continuousOn hu)
  obtain ⟨ω, M, hb⟩ := sys.T.existsGrowthBound
  let lamFun : ℝ → sys.X1 →L[ℝ] sys.X1 := fun lam ↦ lam • sys.T.resolventFun hb lam
  have hftc_lam : ∀ (lam : ℝ) (hlam : ω < lam),
      let J := lam • sys.T.resolvent hb lam hlam
      ⟪J (sys.state1 x1 u s tf), P tf (J (sys.state1 x1 u s tf))⟫ - ⟪J x1, P s (J x1)⟫ =
        ∫ τ in s..tf,
          (2 * ⟪J (sys.B1Tilde (u τ)), P τ (J (sys.state1 x1 u s τ))⟫
            + ⟪P τ (J (sys.state1 x1 u s τ)),
                sys.B1Tilde (w.RTildeInv (sys.B1Tilde.adjoint (P τ (J (sys.state1 x1 u s τ)))))⟫
            - ⟪J (sys.state1 x1 u s τ), w.Q1 (J (sys.state1 x1 u s τ))⟫) := by
    intro lam hlam
    dsimp only
    let J := lam • sys.T.resolvent hb lam hlam
    let y : ℝ → sys.X1 := fun τ ↦ J (sys.state1 x1 u s τ)
    obtain ⟨hy_dom, hy_der, _⟩ := yosida_smooth_classical sys x1 hsf hu hb hlam
    let y' : ℝ → sys.X1 := fun τ ↦
      sys.T.generator ⟨y τ, sys.T.generator_domain.symm ▸ hy_dom τ⟩ + J (sys.B1Tilde (u τ))
    have hder : ∀ τ ∈ Icc s tf,
        HasDerivWithinAt (fun t ↦ ⟪y t, P t (y t)⟫)
          (2 * ⟪J (sys.B1Tilde (u τ)), P τ (y τ)⟫
            + ⟪P τ (y τ), sys.B1Tilde (w.RTildeInv (sys.B1Tilde.adjoint (P τ (y τ))))⟫
            - ⟪y τ, w.Q1 (y τ)⟫)
          (Icc s tf) τ := fun τ hτ ↦ by
      have h1 := hasDerivWithinAt_inner_IsWeakDRE w hs hsf hP' (fun r _ ↦ hy_dom r) hy_der hτ
      have hsym_τ :
          ⟪sys.T.generator ⟨y τ, sys.T.generator_domain.symm ▸ hy_dom τ⟩, P τ (y τ)⟫ =
          ⟪y τ, P τ (sys.T.generator ⟨y τ, sys.T.generator_domain.symm ▸ hy_dom τ⟩)⟫ := by
        rw [real_inner_comm]
        exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
          (hP_sa τ ⟨hs.trans hτ.1, hτ.2⟩) (y τ) _
      have heq_d :
          2 * ⟪y' τ, P τ (y τ)⟫ -
              2 * ⟪y τ, P τ (sys.T.generator ⟨y τ, sys.T.generator_domain.symm ▸ hy_dom τ⟩)⟫ +
              ⟪P τ (y τ), sys.B1Tilde (w.RTildeInv (sys.B1Tilde.adjoint (P τ (y τ))))⟫ -
              ⟪y τ, w.Q1 (y τ)⟫ =
          2 * ⟪J (sys.B1Tilde (u τ)), P τ (y τ)⟫ +
              ⟪P τ (y τ), sys.B1Tilde (w.RTildeInv (sys.B1Tilde.adjoint (P τ (y τ))))⟫ -
              ⟪y τ, w.Q1 (y τ)⟫ := by
        dsimp only [y']
        rw [inner_add_left, mul_add, hsym_τ]
        ring
      exact heq_d ▸ h1
    have hy_c : ContinuousOn y (Icc s tf) := J.continuous.comp_continuousOn hx_cont
    have hPyy_c : ContinuousOn (fun τ ↦ P τ (y τ)) (Icc s tf) :=
      continuousOn_IsWeakDRE hs hsf.le le_rfl hP_cont hy_c
    have hcont_rhs : ContinuousOn
        (fun τ ↦ 2 * ⟪J (sys.B1Tilde (u τ)), P τ (y τ)⟫
          + ⟪P τ (y τ), sys.B1Tilde (w.RTildeInv (sys.B1Tilde.adjoint (P τ (y τ))))⟫
          - ⟪y τ, w.Q1 (y τ)⟫) (Icc s tf) :=
      ((continuousOn_const.mul ((J.continuous.comp_continuousOn
          (sys.B1Tilde.continuous.comp_continuousOn hu)).inner hPyy_c)).add
        (hPyy_c.inner (sys.B1Tilde.continuous.comp_continuousOn
          (w.RTildeInv.continuous.comp_continuousOn
            (sys.B1Tilde.adjoint.continuous.comp_continuousOn hPyy_c))))).sub
        (hy_c.inner (w.Q1.continuous.comp_continuousOn hy_c))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hsf.le
      (hy_c.inner hPyy_c)
      (fun τ hτ ↦ (hder τ (mem_Icc_of_Ioo hτ)).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2))
      ((uIcc_of_le hsf.le ▸ hcont_rhs).intervalIntegrable)
    have hys : y s = J x1 := by simp [y]
    rw [hys] at hftc
    exact hftc.symm
  obtain ⟨CP, hCP0, hCP⟩ := exists_bound_of_strongly_continuous (hs.trans hsf.le) hP_cont
  have hJ_bound : ∀ᶠ lam : ℝ in atTop, ‖lamFun lam‖ ≤ 2 * M := by
    filter_upwards [eventually_ge_atTop (2 * |ω| + 1)] with lam hlam
    have hlt : ω < lam := by linarith [le_abs_self ω, abs_nonneg ω]
    have hpos : 0 < lam := by linarith [abs_nonneg ω]
    have hd : 0 < lam - ω := by linarith
    have hhalf : lam ≤ 2 * (lam - ω) := by linarith [le_abs_self ω, abs_nonneg ω]
    rw [show lamFun lam = lam • sys.T.resolventFun hb lam by rfl,
      norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
    calc lam * ‖sys.T.resolventFun hb lam‖
        ≤ lam * (M / (lam - ω)) :=
          mul_le_mul_of_nonneg_left (sys.T.resolventFun_norm_le hb hlt) hpos.le
      _ ≤ 2 * M := by
          rw [mul_div_assoc', div_le_iff₀ hd]
          nlinarith [mul_le_mul_of_nonneg_right hhalf (zero_le_one.trans hb.one_le)]
  have hlim_rhs :
      ⟪sys.state1 x1 u s tf, P tf (sys.state1 x1 u s tf)⟫ - ⟪x1, P s x1⟫ =
      ∫ τ in s..tf,
        (2 * ⟪sys.B1Tilde (u τ), P τ (sys.state1 x1 u s τ)⟫
          + ⟪P τ (sys.state1 x1 u s τ),
              sys.B1Tilde (w.RTildeInv (sys.B1Tilde.adjoint (P τ (sys.state1 x1 u s τ))))⟫
          - ⟪sys.state1 x1 u s τ, w.Q1 (sys.state1 x1 u s τ)⟫) := by
    let LHS : ℝ → ℝ := fun lam ↦
      ⟪lamFun lam (sys.state1 x1 u s tf), P tf (lamFun lam (sys.state1 x1 u s tf))⟫ -
        ⟪lamFun lam x1, P s (lamFun lam x1)⟫
    let RHS : ℝ → ℝ := fun lam ↦
      ∫ τ in s..tf,
        (2 * ⟪lamFun lam (sys.B1Tilde (u τ)), P τ (lamFun lam (sys.state1 x1 u s τ))⟫
          + ⟪P τ (lamFun lam (sys.state1 x1 u s τ)),
              sys.B1Tilde (w.RTildeInv
                (sys.B1Tilde.adjoint (P τ (lamFun lam (sys.state1 x1 u s τ)))))⟫
          - ⟪lamFun lam (sys.state1 x1 u s τ), w.Q1 (lamFun lam (sys.state1 x1 u s τ))⟫)
    have hev : LHS =ᶠ[atTop] RHS := by
      filter_upwards [eventually_gt_atTop ω] with lam hlt
      have hlam_eq : lamFun lam = lam • sys.T.resolvent hb lam hlt := by
        simp only [lamFun, sys.T.resolventFun_of_lt hb hlt]
      simpa only [LHS, RHS, hlam_eq] using hftc_lam lam hlt
    have hLHS_lim : Tendsto LHS atTop
        (nhds (⟪sys.state1 x1 u s tf, P tf (sys.state1 x1 u s tf)⟫ - ⟪x1, P s x1⟫)) := by
      have h1 := sys.T.tendsto_smul_resolventFun_apply hb (sys.state1 x1 u s tf)
      have h2 := sys.T.tendsto_smul_resolventFun_apply hb x1
      exact ((h1.inner ((P tf).continuous.continuousAt.tendsto.comp h1)).sub
        (h2.inner ((P s).continuous.continuousAt.tendsto.comp h2)))
    have hRHS_lim : Tendsto RHS atTop
        (nhds (∫ τ in s..tf,
          (2 * ⟪sys.B1Tilde (u τ), P τ (sys.state1 x1 u s τ)⟫
            + ⟪P τ (sys.state1 x1 u s τ),
                sys.B1Tilde (w.RTildeInv (sys.B1Tilde.adjoint (P τ (sys.state1 x1 u s τ))))⟫
            - ⟪sys.state1 x1 u s τ, w.Q1 (sys.state1 x1 u s τ)⟫))) := by
      obtain ⟨Bu, hBu⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (sys.B1Tilde.continuous.comp_continuousOn hu)
      obtain ⟨Bx, hBx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
      let B0 := 2 * (2 * M * max Bu 0) * (CP * (2 * M * max Bx 0)) +
        (CP * (2 * M * max Bx 0)) *
          (‖sys.B1Tilde‖ * ‖w.RTildeInv‖ * ‖sys.B1Tilde.adjoint‖ * (CP * (2 * M * max Bx 0))) +
        (2 * M * max Bx 0) * (‖w.Q1‖ * (2 * M * max Bx 0))
      have hRHS_meas : ∀ lam : ℝ, AEStronglyMeasurable
          (fun τ ↦
            2 * ⟪lamFun lam (sys.B1Tilde (u τ)), P τ (lamFun lam (sys.state1 x1 u s τ))⟫
              + ⟪P τ (lamFun lam (sys.state1 x1 u s τ)),
                  sys.B1Tilde (w.RTildeInv
                    (sys.B1Tilde.adjoint (P τ (lamFun lam (sys.state1 x1 u s τ)))))⟫
              - ⟪lamFun lam (sys.state1 x1 u s τ), w.Q1 (lamFun lam (sys.state1 x1 u s τ))⟫)
          (volume.restrict (uIoc s tf)) := fun lam ↦ by
        have hcont_f : ContinuousOn
            (fun τ ↦
              2 * ⟪lamFun lam (sys.B1Tilde (u τ)), P τ (lamFun lam (sys.state1 x1 u s τ))⟫
                + ⟪P τ (lamFun lam (sys.state1 x1 u s τ)),
                    sys.B1Tilde (w.RTildeInv
                      (sys.B1Tilde.adjoint (P τ (lamFun lam (sys.state1 x1 u s τ)))))⟫
                - ⟪lamFun lam (sys.state1 x1 u s τ), w.Q1 (lamFun lam (sys.state1 x1 u s τ))⟫)
            (Icc s tf) := by
          have hy_c := (lamFun lam).continuous.comp_continuousOn hx_cont
          have hPy_c := continuousOn_IsWeakDRE hs hsf.le le_rfl hP_cont hy_c
          exact ((continuousOn_const.mul
              (((lamFun lam).continuous.comp_continuousOn
                (sys.B1Tilde.continuous.comp_continuousOn hu)).inner hPy_c)).add
            (hPy_c.inner (sys.B1Tilde.continuous.comp_continuousOn
              (w.RTildeInv.continuous.comp_continuousOn
                (sys.B1Tilde.adjoint.continuous.comp_continuousOn hPy_c))))).sub
            (hy_c.inner (w.Q1.continuous.comp_continuousOn hy_c))
        rw [uIoc_of_le hsf.le]
        exact (hcont_f.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      have hM0 : 0 ≤ M := zero_le_one.trans hb.one_le
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ B0) (Eventually.of_forall hRHS_meas) ?_ intervalIntegrable_const ?_
      · filter_upwards [hJ_bound] with lam hlam_b
        filter_upwards with τ hτ
        rw [uIoc_of_le hsf.le] at hτ
        have hτc : τ ∈ Icc s tf := ⟨hτ.1.le, hτ.2⟩
        have hPτ : ‖P τ‖ ≤ CP := hCP τ ⟨hs.trans hτc.1, hτc.2⟩
        have hu_le : ‖sys.B1Tilde (u τ)‖ ≤ max Bu 0 := (hBu τ hτc).trans (le_max_left _ _)
        have hx_le : ‖sys.state1 x1 u s τ‖ ≤ max Bx 0 := (hBx τ hτc).trans (le_max_left _ _)
        have hJu : ‖lamFun lam (sys.B1Tilde (u τ))‖ ≤ 2 * M * max Bu 0 :=
          ((lamFun lam).le_opNorm _).trans (mul_le_mul hlam_b hu_le (norm_nonneg _) (by positivity))
        have hJx : ‖lamFun lam (sys.state1 x1 u s τ)‖ ≤ 2 * M * max Bx 0 :=
          ((lamFun lam).le_opNorm _).trans (mul_le_mul hlam_b hx_le (norm_nonneg _) (by positivity))
        have hPJx : ‖P τ (lamFun lam (sys.state1 x1 u s τ))‖ ≤ CP * (2 * M * max Bx 0) :=
          ((P τ).le_opNorm _).trans (mul_le_mul hPτ hJx (norm_nonneg _) hCP0)
        have hBop :
            ‖sys.B1Tilde (w.RTildeInv (sys.B1Tilde.adjoint
                (P τ (lamFun lam (sys.state1 x1 u s τ)))))‖ ≤
              ‖sys.B1Tilde‖ * ‖w.RTildeInv‖ * ‖sys.B1Tilde.adjoint‖ *
                (CP * (2 * M * max Bx 0)) := by
          calc ‖sys.B1Tilde (w.RTildeInv (sys.B1Tilde.adjoint
                  (P τ (lamFun lam (sys.state1 x1 u s τ)))))‖
              ≤ ‖sys.B1Tilde‖ * ‖w.RTildeInv (sys.B1Tilde.adjoint
                  (P τ (lamFun lam (sys.state1 x1 u s τ))))‖ := sys.B1Tilde.le_opNorm _
            _ ≤ ‖sys.B1Tilde‖ * (‖w.RTildeInv‖ * ‖sys.B1Tilde.adjoint
                  (P τ (lamFun lam (sys.state1 x1 u s τ)))‖) :=
                mul_le_mul_of_nonneg_left (w.RTildeInv.le_opNorm _) (norm_nonneg _)
            _ ≤ ‖sys.B1Tilde‖ * (‖w.RTildeInv‖ * (‖sys.B1Tilde.adjoint‖ *
                  ‖P τ (lamFun lam (sys.state1 x1 u s τ))‖)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (sys.B1Tilde.adjoint.le_opNorm _) (norm_nonneg _)) (norm_nonneg _)
            _ ≤ _ := by
                calc ‖sys.B1Tilde‖ * (‖w.RTildeInv‖ * (‖sys.B1Tilde.adjoint‖ *
                        ‖P τ (lamFun lam (sys.state1 x1 u s τ))‖))
                    ≤ ‖sys.B1Tilde‖ * (‖w.RTildeInv‖ * (‖sys.B1Tilde.adjoint‖ *
                        (CP * (2 * M * max Bx 0)))) := by gcongr
                  _ = _ := by ring
        have ht1 : |2 * ⟪lamFun lam (sys.B1Tilde (u τ)), P τ (lamFun lam (sys.state1 x1 u s τ))⟫| ≤
            2 * (2 * M * max Bu 0) * (CP * (2 * M * max Bx 0)) := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul hJu hPJx (norm_nonneg _) (by positivity))
        have ht2 : |⟪P τ (lamFun lam (sys.state1 x1 u s τ)),
              sys.B1Tilde (w.RTildeInv (sys.B1Tilde.adjoint
                (P τ (lamFun lam (sys.state1 x1 u s τ)))))⟫| ≤
            (CP * (2 * M * max Bx 0)) *
              (‖sys.B1Tilde‖ * ‖w.RTildeInv‖ * ‖sys.B1Tilde.adjoint‖ *
                (CP * (2 * M * max Bx 0))) :=
          (abs_real_inner_le_norm _ _).trans (mul_le_mul hPJx hBop (norm_nonneg _) (by positivity))
        have ht3 :
            |⟪lamFun lam (sys.state1 x1 u s τ), w.Q1 (lamFun lam (sys.state1 x1 u s τ))⟫| ≤
              (2 * M * max Bx 0) * (‖w.Q1‖ * (2 * M * max Bx 0)) :=
          (abs_real_inner_le_norm _ _).trans
            (mul_le_mul hJx ((w.Q1.le_opNorm _).trans
              (mul_le_mul_of_nonneg_left hJx (norm_nonneg _))) (norm_nonneg _) (by positivity))
        rw [Real.norm_eq_abs]
        exact ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
          (add_le_add (add_le_add ht1 ht2) ht3)
      · filter_upwards with τ _
        have h1 := sys.T.tendsto_smul_resolventFun_apply hb (sys.B1Tilde (u τ))
        have h2 := sys.T.tendsto_smul_resolventFun_apply hb (sys.state1 x1 u s τ)
        have h3 := (P τ).continuous.continuousAt.tendsto.comp h2
        let Bop : sys.X1 →L[ℝ] sys.X1 := sys.B1Tilde.comp (w.RTildeInv.comp sys.B1Tilde.adjoint)
        have h4 := Bop.continuous.continuousAt.tendsto.comp h3
        exact ((tendsto_const_nhds.mul (h1.inner h3)).add (h3.inner h4)).sub
          (h2.inner (w.Q1.continuous.continuousAt.tendsto.comp h2))
    exact tendsto_nhds_unique hLHS_lim (hRHS_lim.congr' hev.symm)
  have hsq_eq :
      (∫ τ in s..tf,
        (⟪sys.state1 x1 u s τ, w.Q1 (sys.state1 x1 u s τ)⟫ + ⟪u τ, w.RTilde (u τ)⟫)) +
      (⟪sys.state1 x1 u s tf, P tf (sys.state1 x1 u s tf)⟫ - ⟪x1, P s x1⟫) =
      ∫ τ in s..tf, ⟪u τ + K τ, w.RTilde (u τ + K τ)⟫ := by
    rw [hlim_rhs,
      ← intervalIntegral.integral_add
        ((uIcc_of_le hsf.le ▸ hQ_cont.add hR_cont).intervalIntegrable)]
    · refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      have hK_symm : ⟪u τ, w.RTilde (K τ)⟫ = ⟪sys.B1Tilde (u τ), P τ (sys.state1 x1 u s τ)⟫ := by
        simp only [K, w.RTilde_RTildeInv_apply]
        exact ContinuousLinearMap.adjoint_inner_right sys.B1Tilde _ _
      have hK_comm : ⟪K τ, w.RTilde (u τ)⟫ = ⟪u τ, w.RTilde (K τ)⟫ := by
        rw [real_inner_comm]
        exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp w.isSelfAdjoint_RTilde _ _
      have hK_sq : ⟪K τ, w.RTilde (K τ)⟫ =
          ⟪P τ (sys.state1 x1 u s τ),
            sys.B1Tilde (w.RTildeInv (sys.B1Tilde.adjoint (P τ (sys.state1 x1 u s τ))))⟫ := by
        simp only [K, w.RTilde_RTildeInv_apply]
        calc ⟪w.RTildeInv (sys.B1Tilde.adjoint (P τ (sys.state1 x1 u s τ))),
                sys.B1Tilde.adjoint (P τ (sys.state1 x1 u s τ))⟫
            = ⟪sys.B1Tilde.adjoint (P τ (sys.state1 x1 u s τ)),
                w.RTildeInv.adjoint (sys.B1Tilde.adjoint (P τ (sys.state1 x1 u s τ)))⟫ :=
              (ContinuousLinearMap.adjoint_inner_right w.RTildeInv _ _).symm
          _ = ⟪sys.B1Tilde.adjoint (P τ (sys.state1 x1 u s τ)),
                w.RTildeInv (sys.B1Tilde.adjoint (P τ (sys.state1 x1 u s τ)))⟫ := by
              rw [← ContinuousLinearMap.star_eq_adjoint, w.isSelfAdjoint_RTildeInv.star_eq]
          _ = ⟪P τ (sys.state1 x1 u s τ),
                sys.B1Tilde (w.RTildeInv (sys.B1Tilde.adjoint (P τ (sys.state1 x1 u s τ))))⟫ :=
              ContinuousLinearMap.adjoint_inner_left sys.B1Tilde _ _
      have h_exp : ⟪u τ + K τ, w.RTilde (u τ + K τ)⟫ =
          ⟪u τ, w.RTilde (u τ)⟫ + 2 * ⟪u τ, w.RTilde (K τ)⟫ + ⟪K τ, w.RTilde (K τ)⟫ := by
        simp only [map_add, inner_add_left, inner_add_right, hK_comm]
        ring
      rw [h_exp, hK_symm, hK_sq]
      ring
    · have h1 : ContinuousOn
          (fun τ ↦ 2 * ⟪sys.B1Tilde (u τ), P τ (sys.state1 x1 u s τ)⟫
            + ⟪P τ (sys.state1 x1 u s τ),
                sys.B1Tilde (w.RTildeInv (sys.B1Tilde.adjoint (P τ (sys.state1 x1 u s τ))))⟫
            - ⟪sys.state1 x1 u s τ, w.Q1 (sys.state1 x1 u s τ)⟫) (Icc s tf) :=
        ((continuousOn_const.mul ((sys.B1Tilde.continuous.comp_continuousOn hu).inner hPx_cont)).add
          (hPx_cont.inner (sys.B1Tilde.continuous.comp_continuousOn
            (w.RTildeInv.continuous.comp_continuousOn
              (sys.B1Tilde.adjoint.continuous.comp_continuousOn hPx_cont))))).sub hQ_cont
      exact (uIcc_of_le hsf.le ▸ h1).intervalIntegrable
  rw [reducedCost_def]
  rw [hP_tf, w.inner_G1] at hsq_eq
  change _ = ⟪x1, P s x1⟫ + ∫ τ in s..tf, ⟪u τ + K τ, w.RTilde (u τ + K τ)⟫
  have hG_inner : ⟪(sys.state1 x1 u s tf : X), w.G (sys.state1 x1 u s tf : X)⟫ =
      ⟪sys.state1 x1 u s tf, w.G1 (sys.state1 x1 u s tf)⟫ := (w.inner_G1 _ _).symm
  linarith [hsq_eq, hG_inner]

/-! ### 3. Closed-Loop Fixed Point Existence and Uniqueness `P = Π₁` -/

private lemma exists_closedLoop_trajectory (w : QuadraticWeights sys)
    {P : ℝ → sys.X1 →L[ℝ] sys.X1} {t0 tf s : ℝ} (hs : t0 ≤ s) (htf : s ≤ tf)
    (hP_cont : ∀ x1 : sys.X1, ContinuousOn (fun t ↦ P t x1) (Icc t0 tf))
    (x1 : sys.X1) :
    ∃ z : ℝ → sys.X1, ContinuousOn z (Icc s tf) ∧
      ∀ τ ∈ Icc s tf,
        z τ = sys.state1 x1
          (fun r ↦ -(w.RTildeInv (sys.B1Tilde.adjoint (P r (z r))))) s τ := by
  obtain ⟨CP, hCP0, hCP⟩ := exists_bound_of_strongly_continuous (hs.trans htf) hP_cont
  obtain ⟨ω, M, hb⟩ := sys.T.existsGrowthBound
  have hM0 : 0 ≤ M := zero_le_one.trans hb.one_le
  let C : ℝ := M * Real.exp (max ω 0 * (tf - s))
  have hC0 : 0 ≤ C := mul_nonneg hM0 (Real.exp_pos _).le
  have hT_le : ∀ r ∈ Icc (0 : ℝ) (tf - s), ‖sys.T.realOperator r‖ ≤ C := fun r hr ↦
    hb.norm_le_mul_exp_max_zero_mul_of_le hr.1 hr.2
  let K : ℝ := C * ‖sys.B1Tilde‖ * ‖w.RTildeInv‖ * ‖sys.B1Tilde.adjoint‖ * CP
  have hK0 : 0 ≤ K := by positivity
  let α : ℝ := 2 * K + 1
  have hα : 0 < α := by positivity
  let clamp : ℝ → ↥(Icc s tf) := fun r ↦
    ⟨min (max r s) tf, ⟨le_min (le_max_right _ _) htf, min_le_right _ _⟩⟩
  have hclamp_cont : Continuous clamp :=
    Continuous.subtype_mk ((continuous_id.max continuous_const).min continuous_const) _
  let F_fun (g : C(↥(Icc s tf), sys.X1)) : ↥(Icc s tf) → sys.X1 := fun τ ↦
    sys.T.realOperator ((τ : ℝ) - s) x1 -
      ∫ r in s..(τ : ℝ), sys.T.realOperator ((τ : ℝ) - r)
        (sys.B1Tilde (w.RTildeInv (sys.B1Tilde.adjoint (P r (g (clamp r))))))
  have hF_cont : ∀ g : C(↥(Icc s tf), sys.X1), Continuous (F_fun g) := fun g ↦ by
    let g_ext : ℝ → sys.X1 := fun r ↦ g (clamp r)
    have hg_ext_c : ContinuousOn g_ext (Icc s tf) := (g.continuous.comp hclamp_cont).continuousOn
    have hPg : ContinuousOn (fun r ↦ P r (g_ext r)) (Icc s tf) :=
      continuousOn_IsWeakDRE hs htf le_rfl hP_cont hg_ext_c
    let u_ext : ℝ → U := fun r ↦ -(w.RTildeInv (sys.B1Tilde.adjoint (P r (g_ext r))))
    have hu_ext : ContinuousOn u_ext (Icc s tf) :=
      (w.RTildeInv.continuous.comp_continuousOn
        (sys.B1Tilde.adjoint.continuous.comp_continuousOn hPg)).neg
    have hstate_c : ContinuousOn (fun τ ↦ sys.state1 x1 u_ext s τ) (Icc s tf) :=
      sys.continuousOn_state1 x1 htf hu_ext
    have heq : ∀ τ : ↥(Icc s tf), F_fun g τ = sys.state1 x1 u_ext s (τ : ℝ) := fun τ ↦ by
      rw [state1_def]
      dsimp only [F_fun, u_ext]
      have hsub : (∫ r in s..(τ : ℝ),
          sys.T.realOperator ((τ : ℝ) - r)
            (sys.B1Tilde (-(w.RTildeInv (sys.B1Tilde.adjoint (P r (g_ext r))))))) =
          -(∫ r in s..(τ : ℝ),
            sys.T.realOperator ((τ : ℝ) - r)
              (sys.B1Tilde (w.RTildeInv (sys.B1Tilde.adjoint (P r (g_ext r)))))) := by
        simp only [map_neg]
        exact intervalIntegral.integral_neg
      rw [hsub, sub_eq_add_neg]
    have hc_sub : Continuous (fun τ : ↥(Icc s tf) ↦ sys.state1 x1 u_ext s (τ : ℝ)) :=
      hstate_c.comp_continuous continuous_subtype_val (fun τ ↦ τ.2)
    exact hc_sub.congr (fun τ ↦ (heq τ).symm)
  let wt (τ : ↥(Icc s tf)) : ℝ := Real.exp (-α * ((τ : ℝ) - s))
  let wtInv (τ : ↥(Icc s tf)) : ℝ := Real.exp (α * ((τ : ℝ) - s))
  have hwt_cont : Continuous wt := by fun_prop
  have hwtInv_cont : Continuous wtInv := by fun_prop
  let Phi : C(↥(Icc s tf), sys.X1) → C(↥(Icc s tf), sys.X1) := fun h ↦
    ⟨fun τ ↦ wt τ • F_fun ⟨fun r ↦ wtInv r • h r, hwtInv_cont.smul h.continuous⟩ τ,
      hwt_cont.smul (hF_cont _)⟩
  have hPhi_contr : ContractingWith (1 / 2 : ℝ≥0) Phi := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun h1 h2 ↦ ?_⟩
    rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, dist_eq_norm]
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun τ ↦ ?_
    let g1 : C(↥(Icc s tf), sys.X1) := ⟨fun r ↦ wtInv r • h1 r, hwtInv_cont.smul h1.continuous⟩
    let g2 : C(↥(Icc s tf), sys.X1) := ⟨fun r ↦ wtInv r • h2 r, hwtInv_cont.smul h2.continuous⟩
    have hdiff_F :
        (Phi h1 - Phi h2) τ =
        wt τ • ∫ r in s..(τ : ℝ),
          sys.T.realOperator ((τ : ℝ) - r)
            (sys.B1Tilde (w.RTildeInv (sys.B1Tilde.adjoint
              (P r (g2 (clamp r) - g1 (clamp r)))))) := by
      dsimp only [Phi, ContinuousMap.coe_sub, Pi.sub_apply, ContinuousMap.coe_mk]
      rw [← smul_sub]
      congr 1
      have hi : ∀ g : C(↥(Icc s tf), sys.X1),
          IntervalIntegrable
            (fun r ↦ sys.T.realOperator ((τ : ℝ) - r)
              (sys.B1Tilde (w.RTildeInv (sys.B1Tilde.adjoint (P r (g (clamp r)))))))
            volume s (τ : ℝ) := fun g ↦ by
        have hcont : ContinuousOn
            (fun r ↦ sys.T.realOperator ((τ : ℝ) - r)
              (sys.B1Tilde (w.RTildeInv (sys.B1Tilde.adjoint (P r (g (clamp r)))))))
            (Icc s (τ : ℝ)) :=
          sys.T.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
            (sys.B1Tilde.continuous.comp_continuousOn
              (w.RTildeInv.continuous.comp_continuousOn
                (sys.B1Tilde.adjoint.continuous.comp_continuousOn
                  (continuousOn_IsWeakDRE hs τ.2.1 τ.2.2 hP_cont
                    (g.continuous.comp hclamp_cont).continuousOn))))
        exact (uIcc_of_le τ.2.1 ▸ hcont).intervalIntegrable
      dsimp only [F_fun]
      rw [sub_sub_sub_cancel_left, ← intervalIntegral.integral_sub (hi g2) (hi g1)]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      simp only [map_sub]
    rw [hdiff_F, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hcont_norm : ContinuousOn
        (fun r ↦ K * Real.exp (α * (r - s)) * dist h1 h2) (Icc s (τ : ℝ)) := by
      fun_prop
    have hpt_le : ∀ r ∈ Icc s (τ : ℝ),
        ‖sys.T.realOperator ((τ : ℝ) - r)
          (sys.B1Tilde (w.RTildeInv (sys.B1Tilde.adjoint
            (P r (g2 (clamp r) - g1 (clamp r))))))‖ ≤
        K * Real.exp (α * (r - s)) * dist h1 h2 := fun r hr ↦ by
      have hmin : min (max r s) tf = r := by
        rw [max_eq_left hr.1, min_eq_left (hr.2.trans τ.2.2)]
      let r' : ↥(Icc s tf) := ⟨r, ⟨hr.1, hr.2.trans τ.2.2⟩⟩
      have hid_pt : clamp r = r' := Subtype.ext hmin
      have heq_sub : g2 (clamp r) - g1 (clamp r) = Real.exp (α * (r - s)) • (h2 r' - h1 r') := by
        rw [hid_pt]
        dsimp only [g1, g2, ContinuousMap.coe_mk, wtInv]
        rw [smul_sub]
      rw [heq_sub]
      have hT : ‖sys.T.realOperator ((τ : ℝ) - r)‖ ≤ C :=
        hT_le ((τ : ℝ) - r) ⟨sub_nonneg.mpr hr.2, by linarith [hr.1, τ.2.2]⟩
      have hPr : ‖P r‖ ≤ CP := hCP r ⟨hs.trans hr.1, hr.2.trans τ.2.2⟩
      have hdist : ‖h2 r' - h1 r'‖ ≤ dist h1 h2 := by
        rw [← dist_eq_norm, dist_comm]
        exact ContinuousMap.dist_apply_le_dist r'
      let vec : sys.X1 := Real.exp (α * (r - s)) • (h2 r' - h1 r')
      calc ‖sys.T.realOperator ((τ : ℝ) - r)
              (sys.B1Tilde (w.RTildeInv (sys.B1Tilde.adjoint (P r vec))))‖
          ≤ ‖sys.T.realOperator ((τ : ℝ) - r)‖ *
              (‖sys.B1Tilde‖ * (‖w.RTildeInv‖ * (‖sys.B1Tilde.adjoint‖ * (‖P r‖ * ‖vec‖)))) := by
            refine ((sys.T.realOperator ((τ : ℝ) - r)).le_opNorm _).trans
              (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
            refine (sys.B1Tilde.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
            refine (w.RTildeInv.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
            refine (sys.B1Tilde.adjoint.le_opNorm _).trans
              (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
            exact (P r).le_opNorm vec
        _ ≤ C * (‖sys.B1Tilde‖ * ‖w.RTildeInv‖ * ‖sys.B1Tilde.adjoint‖ *
              (CP * (Real.exp (α * (r - s)) * ‖h2 r' - h1 r'‖))) := by
            have hvec : ‖vec‖ = Real.exp (α * (r - s)) * ‖h2 r' - h1 r'‖ := by
              dsimp only [vec]
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            rw [hvec]
            have h1 : ‖sys.T.realOperator ((τ : ℝ) - r)‖ *
                  (‖sys.B1Tilde‖ * (‖w.RTildeInv‖ * (‖sys.B1Tilde.adjoint‖ *
                    (‖P r‖ * (Real.exp (α * (r - s)) * ‖h2 r' - h1 r'‖))))) ≤
                C * (‖sys.B1Tilde‖ * (‖w.RTildeInv‖ * (‖sys.B1Tilde.adjoint‖ *
                  (CP * (Real.exp (α * (r - s)) * ‖h2 r' - h1 r'‖))))) := by
              gcongr
            linarith
        _ ≤ K * Real.exp (α * (r - s)) * dist h1 h2 := by
            have hKmul : K * Real.exp (α * (r - s)) * dist h1 h2 =
                C * (‖sys.B1Tilde‖ * ‖w.RTildeInv‖ * ‖sys.B1Tilde.adjoint‖ *
                  (CP * (Real.exp (α * (r - s)) * dist h1 h2))) := by
              simp only [K]; ring
            rw [hKmul]
            gcongr
    have hnorm_int :
        ‖∫ r in s..(τ : ℝ),
          sys.T.realOperator ((τ : ℝ) - r)
            (sys.B1Tilde (w.RTildeInv (sys.B1Tilde.adjoint
              (P r (g2 (clamp r) - g1 (clamp r))))))‖ ≤
        ∫ r in s..(τ : ℝ), K * Real.exp (α * (r - s)) * dist h1 h2 := by
      have hi1 : ContinuousOn
          (fun r ↦ sys.T.realOperator ((τ : ℝ) - r)
            (sys.B1Tilde (w.RTildeInv (sys.B1Tilde.adjoint
              (P r (g2 (clamp r) - g1 (clamp r)))))))
          (Icc s (τ : ℝ)) :=
        sys.T.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
          (sys.B1Tilde.continuous.comp_continuousOn
            (w.RTildeInv.continuous.comp_continuousOn
              (sys.B1Tilde.adjoint.continuous.comp_continuousOn
                (continuousOn_IsWeakDRE hs τ.2.1 τ.2.2 hP_cont
                  (((g2.continuous.sub g1.continuous).comp hclamp_cont)).continuousOn))))
      exact (intervalIntegral.norm_integral_le_integral_norm τ.2.1).trans
        (intervalIntegral.integral_mono_on τ.2.1
          ((uIcc_of_le τ.2.1 ▸ hi1).norm.intervalIntegrable)
          ((uIcc_of_le τ.2.1 ▸ hcont_norm).intervalIntegrable) hpt_le)
    have hint_eval :
        (∫ r in s..(τ : ℝ), K * Real.exp (α * (r - s)) * dist h1 h2) =
        (K * dist h1 h2) * ((Real.exp (α * ((τ : ℝ) - s)) - 1) / α) := by
      have hre : (fun r ↦ K * Real.exp (α * (r - s)) * dist h1 h2) =
          fun r ↦ (K * dist h1 h2) * Real.exp (α * (r - s)) := by
        ext r; ring
      rw [hre, intervalIntegral.integral_const_mul]
      congr 1
      have hcomp := intervalIntegral.integral_comp_sub_right
        (fun u ↦ Real.exp (α * u)) s (a := s) (b := (τ : ℝ))
      rw [sub_self] at hcomp
      rw [hcomp]
      have hder : ∀ u ∈ uIcc (0 : ℝ) ((τ : ℝ) - s),
          HasDerivAt (fun x ↦ α⁻¹ * Real.exp (α * x)) (Real.exp (α * u)) u := fun u _ ↦ by
        have hd := (Real.hasDerivAt_exp (α * u)).comp u
          (by simpa using (hasDerivAt_id u).const_mul α)
        have hd' := hd.const_mul α⁻¹
        have hring : α⁻¹ * (Real.exp (α * u) * α) = Real.exp (α * u) := by
          rw [mul_comm (Real.exp _), ← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
        exact hring ▸ hd'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
        (by fun_prop : Continuous fun u ↦ Real.exp (α * u)).continuousOn.intervalIntegrable]
      simp only [mul_zero, Real.exp_zero]
      ring
    rw [hint_eval] at hnorm_int
    calc wt τ * ‖∫ r in s..(τ : ℝ), _‖
        ≤ wt τ * ((K * dist h1 h2) * ((Real.exp (α * ((τ : ℝ) - s)) - 1) / α)) :=
          mul_le_mul_of_nonneg_left hnorm_int (Real.exp_pos _).le
      _ ≤ (K / α) * dist h1 h2 := by
          have hexp_le : wt τ * (Real.exp (α * ((τ : ℝ) - s)) - 1) ≤ 1 := by
            have hid : wt τ * Real.exp (α * ((τ : ℝ) - s)) = 1 := by
              dsimp only [wt]
              rw [← Real.exp_add]
              simp
            nlinarith [Real.exp_pos (-α * ((τ : ℝ) - s))]
          have heq_rw :
              wt τ * ((K * dist h1 h2) * ((Real.exp (α * ((τ : ℝ) - s)) - 1) / α)) =
              (K / α) * (wt τ * (Real.exp (α * ((τ : ℝ) - s)) - 1)) * dist h1 h2 := by ring
          rw [heq_rw]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp_le (by positivity) |>.trans_eq (mul_one _))
            dist_nonneg
      _ ≤ (1 / 2 : ℝ) * ‖h1 - h2‖ := by
          rw [← dist_eq_norm]
          refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
          rw [div_le_div_iff₀ hα (by norm_num : (0 : ℝ) < 2)]
          simp only [α]; linarith
      _ = (1 / 2 : ℝ) * dist h1 h2 := by rw [dist_eq_norm]
  have hfix : ∃ h : C(↥(Icc s tf), sys.X1), Phi h = h := by
    let h0 : C(↥(Icc s tf), sys.X1) := 0
    obtain ⟨h, hfp, _⟩ := hPhi_contr.exists_fixedPoint h0 (edist_ne_top h0 (Phi h0))
    exact ⟨h, hfp⟩
  obtain ⟨hstar, hstar_eq⟩ := hfix
  let gstar : ℝ → sys.X1 := fun r ↦ wtInv (clamp r) • hstar (clamp r)
  refine ⟨gstar, ?_, fun τ hτ ↦ ?_⟩
  · exact ((hwtInv_cont.comp hclamp_cont).smul (hstar.continuous.comp hclamp_cont)).continuousOn
  · let τ' : ↥(Icc s tf) := ⟨τ, hτ⟩
    have hpt := DFunLike.congr_fun hstar_eq τ'
    dsimp only [Phi, ContinuousMap.coe_mk] at hpt
    have hcl_eq : clamp τ = τ' :=
      Subtype.ext (by dsimp only [clamp]; rw [max_eq_left hτ.1, min_eq_left hτ.2])
    have hsm : gstar τ = wtInv τ' • hstar τ' := by simp only [gstar, hcl_eq]
    have hinv_cancel : wtInv τ' * wt τ' = 1 := by
      dsimp only [wtInv, wt]
      rw [← Real.exp_add]
      simp
    have hgτ : gstar τ =
        F_fun ⟨fun r ↦ wtInv r • hstar r, hwtInv_cont.smul hstar.continuous⟩ τ' := by
      calc gstar τ = wtInv τ' • hstar τ' := hsm
        _ = wtInv τ' • (wt τ' • F_fun ⟨fun r ↦ wtInv r • hstar r, _⟩ τ') := by rw [← hpt]
        _ = (wtInv τ' * wt τ') • F_fun _ τ' := smul_smul _ _ _
        _ = _ := by rw [hinv_cancel, one_smul]
    rw [hgτ, state1_def]
    dsimp only [F_fun]
    have hsub :
        (∫ r in s..τ, sys.T.realOperator (τ - r)
          (sys.B1Tilde (-(w.RTildeInv (sys.B1Tilde.adjoint (P r (gstar r))))))) =
        -(∫ r in s..τ, sys.T.realOperator (τ - r)
          (sys.B1Tilde (w.RTildeInv (sys.B1Tilde.adjoint
            (P r (wtInv (clamp r) • hstar (clamp r))))))) := by
      simp only [map_neg, gstar]
      exact intervalIntegral.integral_neg
    rw [hsub, sub_eq_add_neg]
    rfl

/-- **Lemma 4.5 (Uniqueness of the solution to the weak DRE on `X₁`)**:
Any strongly continuous, self-adjoint operator family `P : ℝ → X₁ →L[ℝ] X₁` on `[t₀, t_f]`
satisfying the weak/bilinear differential Riccati equation `IsWeakDRE` agrees with `Π₁(·; t_f)`
at every `t ∈ [t₀, t_f]`. -/
theorem Pi1_eq_of_isWeakDRE (w : QuadraticWeights sys)
    {P : ℝ → sys.X1 →L[ℝ] sys.X1} {t0 tf : ℝ}
    (hP : w.IsWeakDRE P t0 tf) {t : ℝ} (ht : t ∈ Icc t0 tf) :
    P t = w.Pi1 t tf := by
  have hform : ∀ x1 : sys.X1, ⟪x1, P t x1⟫ = ⟪x1, w.Pi1 t tf x1⟫ := fun x1 ↦ by
    have h_opt := w.reducedCost_eq_inner_IsWeakDRE ht.1 ht.2 hP x1
      (w.continuousOn_optControl (x1 : X) ht.2)
    have h_j1 : w.reducedCost x1 (w.optControl (x1 : X) t tf) t tf = ⟪x1, w.Pi1 t tf x1⟫ := by
      have hc := w.cost_optControl_eq_Pi1 (x1 : X) ht.2
      rw [w.cost_eq_reducedCost, sys.projX1_coe] at hc
      exact hc
    have h_int_nonneg :
        0 ≤ ∫ τ in t..tf,
          ⟪w.optControl (x1 : X) t tf τ +
              w.RTildeInv (sys.B1Tilde.adjoint
                (P τ (sys.state1 x1 (w.optControl (x1 : X) t tf) t τ))),
            w.RTilde (w.optControl (x1 : X) t tf τ +
              w.RTildeInv (sys.B1Tilde.adjoint
                (P τ (sys.state1 x1 (w.optControl (x1 : X) t tf) t τ))))⟫ := by
      refine intervalIntegral.integral_nonneg ht.2 fun τ _ ↦ ?_
      exact (mul_nonneg w.eps_pos.le (sq_nonneg _)).trans (w.RTilde_coercive _)
    have h_le : ⟪x1, P t x1⟫ ≤ ⟪x1, w.Pi1 t tf x1⟫ := by linarith
    obtain ⟨z, hz_cont, hz_eq⟩ := exists_closedLoop_trajectory w ht.1 ht.2 hP.2.1 x1
    let uP : ℝ → U := fun r ↦ -(w.RTildeInv (sys.B1Tilde.adjoint (P r (z r))))
    have hPz : ContinuousOn (fun r ↦ P r (z r)) (Icc t tf) :=
      continuousOn_IsWeakDRE ht.1 ht.2 le_rfl hP.2.1 hz_cont
    have huP_cont : ContinuousOn uP (Icc t tf) :=
      (w.RTildeInv.continuous.comp_continuousOn
        (sys.B1Tilde.adjoint.continuous.comp_continuousOn hPz)).neg
    have h_cl := w.reducedCost_eq_inner_IsWeakDRE ht.1 ht.2 hP x1 huP_cont
    have hz_st : ∀ τ ∈ Icc t tf, sys.state1 x1 uP t τ = z τ := fun τ hτ ↦ (hz_eq τ hτ).symm
    have h_int_zero :
        (∫ τ in t..tf,
          ⟪uP τ + w.RTildeInv (sys.B1Tilde.adjoint (P τ (sys.state1 x1 uP t τ))),
            w.RTilde
              (uP τ + w.RTildeInv (sys.B1Tilde.adjoint (P τ (sys.state1 x1 uP t τ))))⟫) = 0 := by
      calc (∫ τ in t..tf, _) = ∫ _ in t..tf, (0 : ℝ) := by
            refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
            rw [uIcc_of_le ht.2] at hτ
            rw [hz_st τ hτ]
            simp [uP]
        _ = 0 := intervalIntegral.integral_zero
    have h_j2 : w.reducedCost x1 uP t tf = ⟪x1, P t x1⟫ := by linarith
    have h_ge : ⟪x1, w.Pi1 t tf x1⟫ ≤ ⟪x1, P t x1⟫ := by
      have hopt_le := w.cost_optControl_le (x1 : X) ht.2 huP_cont
      rw [w.cost_eq_reducedCost, w.cost_eq_reducedCost, sys.projX1_coe] at hopt_le
      linarith
    exact le_antisymm h_le h_ge
  have hbil : ∀ x1 y1 : sys.X1, ⟪x1, P t y1⟫ = ⟪x1, w.Pi1 t tf y1⟫ := fun x1 y1 ↦ by
    have hplus := hform (x1 + y1)
    have hminus := hform (x1 - y1)
    have hPt_sym : ⟪P t x1, y1⟫ = ⟪x1, P t y1⟫ :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hP.2.2.1 t ht) x1 y1
    have hPi_sym : ⟪w.Pi1 t tf x1, y1⟫ = ⟪x1, w.Pi1 t tf y1⟫ :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (w.isSelfAdjoint_Pi1 ht.2) x1 y1
    simp only [inner_add_left, inner_add_right, map_add, inner_sub_left, inner_sub_right, map_sub]
      at hplus hminus
    have h1 : ⟪y1, P t x1⟫ = ⟪x1, P t y1⟫ := by rw [real_inner_comm, hPt_sym]
    have h2 : ⟪y1, w.Pi1 t tf x1⟫ = ⟪x1, w.Pi1 t tf y1⟫ := by rw [real_inner_comm, hPi_sym]
    linarith
  ext y1
  have hvec : P t y1 = w.Pi1 t tf y1 :=
    ext_inner_left ℝ fun x1 : sys.X1 ↦ hbil x1 y1
  exact congrArg Subtype.val hvec

end QuadraticWeights

end RadialPDAE

end Papers.arxiv_2404_03766
