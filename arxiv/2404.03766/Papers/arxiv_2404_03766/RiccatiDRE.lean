module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ala' Alalabi and Kirsten Morris, "Finite-time Linear-Quadratic optimal control of partial
differential-algebraic equations", arXiv:2404.03766 (v1), https://arxiv.org/abs/2404.03766.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2404_03766.ReducedRiccati

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Reduced Differential Riccati Equation on `X₁`

This module formalizes the strong continuity and differential Riccati equation (DRE) parts of
Lemma 4.5 of Ala' Alalabi and Kirsten Morris,
*Finite-time Linear-Quadratic optimal control of partial differential-algebraic equations*
(`arXiv:2404.03766v1`).

Specifically, we prove:
* Strong continuity of `t ↦ Π₁(t) x₁` on `[0, t_f]` (`continuousOn_Pi1_apply`) and backward
  joint continuity in `(t, s)` of the closed-loop mild evolution operator `U(t, s) x₁`.
* Differentiability of `t ↦ ⟨x₁^a, Π₁(t) x₁^b⟩_{X₁}` on `[0, t_f]` for all `x₁^a, x₁^b ∈ D(A₁)`
  and verification of the weak/bilinear differential Riccati equation (DRE, equation (4.17)) with
  terminal condition `Π₁(t_f) = G₁`.
* Domain invariance and the strong DRE when `Π₁(t) x₁ ∈ D(A₁*)` (`Pi1_hasDerivWithinAt_dre_strong`
  and `IsWeakDRE` / `Pi1_isWeakDRE`); uniqueness among `IsWeakDRE` solutions is proved in
  `RiccatiUniqueness.lean`.

## Main declarations

* `RadialPDAE.QuadraticWeights.continuousOn_Pi1_apply`: strong continuity of
  `t ↦ Π₁(t) x₁` on `[0, t_f]` for every `x₁ ∈ X₁`.
* `RadialPDAE.QuadraticWeights.Pi1_hasDerivWithinAt_dre` (Lemma 4.5,
  equation (4.17)): differentiability and bilinear DRE identity for `⟨x₁^a, Π₁(t) x₁^b⟩_{X₁}`
  on `[0, t_f]` for all `x₁^a, x₁^b ∈ D(A₁)`.
* `RadialPDAE.QuadraticWeights.Pi1_hasDerivWithinAt_dre_strong` (Lemma 4.5,
  strong DRE when `Π₁(r) z₁ ∈ D(A₁*)`).
* `RadialPDAE.QuadraticWeights.IsWeakDRE`: predicate capturing strongly continuous,
  self-adjoint solutions to the bilinear DRE on `[t₀, t_f]` with `P(t_f) = G₁`.
* `RadialPDAE.QuadraticWeights.Pi1_isWeakDRE`: `Π₁` satisfies `IsWeakDRE`.

## Source correspondence

Corresponds to `ex_article.tex` (`arXiv:2404.03766v1`):
* `\label{lemma-self-adjoint-pi1}` (Lemma 4.5, equations (4.17)–(4.18), strong continuity and
  weak/strong DRE): `continuousOn_Pi1_apply`, `Pi1_hasDerivWithinAt_dre`,
  `Pi1_hasDerivWithinAt_dre_strong`, `IsWeakDRE`, `Pi1_isWeakDRE`.

## Formalization Notes

None (formalizes both the weak DRE on `D(E₁⁻¹ A₁)` and the strong DRE when `Π₁(t)` maps `D(A₁)`
into `D(A₁*)`).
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

private lemma exists_semigroup_bound_ric (sys : RadialPDAE X Z U) {t0 tf : ℝ} (ht : t0 ≤ tf) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s ∈ Icc (0 : ℝ) (tf - t0), ‖sys.T.realOperator s‖ ≤ C := by
  obtain ⟨ω, M, hb⟩ := sys.T.existsGrowthBound
  refine ⟨M * Real.exp (max ω 0 * (tf - t0)), ?_, fun s hs ↦ ?_⟩
  · have hM : 1 ≤ M := hb.one_le
    have hexp : 1 ≤ Real.exp (max ω 0 * (tf - t0)) :=
      Real.one_le_exp (mul_nonneg (le_max_right _ _) (sub_nonneg.mpr ht))
    nlinarith
  · exact (hb.bound s hs.1).trans <|
      mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_max_left _ _) hs.1).trans
          (mul_le_mul_of_nonneg_left hs.2 (le_max_right _ _))))
        (by linarith [hb.one_le])

/-! ### 1. Right Continuity of `s ↦ U(t, s) x₁` and Strong Continuity of `Π₁(t)` -/

/-- Uniform bound for `‖U(r, s)‖` over `t₀ ≤ s ≤ r ≤ t_f`. -/
private lemma norm_closedLoopEvol_le (w : QuadraticWeights sys) {t0 tf M : ℝ}
    (hM0 : 0 ≤ M)
    (hM : ∀ t ∈ Icc t0 tf, ∀ s ∈ Icc t tf, ∀ x1 : sys.X1,
      ‖w.optState1 (x1 : X) t tf s‖ ≤ M * ‖x1‖)
    {s r : ℝ} (hs : t0 ≤ s) (hsr : s ≤ r) (hr : r ≤ tf) :
    ‖w.closedLoopEvol r s tf‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM0 fun z ↦ ?_
  rw [w.closedLoopEvol_apply hsr hr z]
  exact hM s ⟨hs, hsr.trans hr⟩ r ⟨hsr, hr⟩ z

/-- Perturbation estimate `‖U(s₂, s₁) y₁ - T(s₂ - s₁) y₁‖ ≤ K * (s₂ - s₁) * ‖y₁‖`. -/
private lemma norm_closedLoopEvol_sub_realOperator_le (w : QuadraticWeights sys)
    {t0 tf C M CP : ℝ} (hC0 : 0 ≤ C) (hCP0 : 0 ≤ CP)
    (hT : ∀ s ∈ Icc (0 : ℝ) (tf - t0), ‖sys.T.realOperator s‖ ≤ C)
    (hM : ∀ t ∈ Icc t0 tf, ∀ s ∈ Icc t tf, ∀ x1 : sys.X1,
      ‖w.optState1 (x1 : X) t tf s‖ ≤ M * ‖x1‖)
    (hPi : ∀ t ∈ Icc t0 tf, ‖w.Pi1 t tf‖ ≤ CP)
    {s1 s2 : ℝ} (hs1 : t0 ≤ s1) (hs12 : s1 ≤ s2) (hs2 : s2 ≤ tf) (y1 : sys.X1) :
    ‖w.closedLoopEvol s2 s1 tf y1 - sys.T.realOperator (s2 - s1) y1‖ ≤
      (C * ‖sys.B1Tilde‖ * ‖w.RTildeInv‖ * ‖sys.B1Tilde.adjoint‖ * CP * M) *
        (s2 - s1) * ‖y1‖ := by
  have hduh :
      w.closedLoopEvol s2 s1 tf y1 - sys.T.realOperator (s2 - s1) y1 =
      -∫ τ in s1..s2,
        sys.T.realOperator (s2 - τ)
          (sys.B1Tilde
            (w.RTildeInv (sys.B1Tilde.adjoint (w.Pi1 τ tf (w.closedLoopEvol τ s1 tf y1))))) := by
    rw [w.closedLoopEvol_eq_duhamel hs12 hs2 y1]
    abel
  have hcont_int : ContinuousOn
      (fun τ ↦ sys.T.realOperator (s2 - τ)
        (sys.B1Tilde
          (w.RTildeInv (sys.B1Tilde.adjoint (w.Pi1 τ tf (w.closedLoopEvol τ s1 tf y1))))))
      (Icc s1 s2) := by
    have hsub : ContinuousOn
        (fun τ ↦ w.RTildeInv (sys.B1Tilde.adjoint
          (w.Pi1 τ tf (w.closedLoopEvol τ s1 tf y1)))) (Icc s1 s2) := by
      have huc : ContinuousOn (w.optControl (y1 : X) s1 tf) (Icc s1 s2) :=
        (w.continuousOn_optControl (y1 : X) (hs12.trans hs2)).mono (Icc_subset_Icc_right hs2)
      refine huc.neg.congr fun τ hτ ↦ ?_
      have hfb := w.optControl_eq_Pi1_feedback (y1 : X) hτ.1 (hτ.2.trans hs2)
      rw [w.closedLoopEvol_apply hτ.1 (hτ.2.trans hs2) y1]
      exact (congrArg Neg.neg hfb).trans (neg_neg _) |>.symm
    exact sys.T.continuousOn_realOperator_apply
      (continuous_const.sub continuous_id).continuousOn
      (sys.B1Tilde.continuous.comp_continuousOn hsub)
  rw [hduh, norm_neg]
  calc ‖∫ τ in s1..s2, sys.T.realOperator (s2 - τ) (sys.B1Tilde (w.RTildeInv
          (sys.B1Tilde.adjoint (w.Pi1 τ tf (w.closedLoopEvol τ s1 tf y1)))))‖
      ≤ ∫ τ in s1..s2, ‖sys.T.realOperator (s2 - τ) (sys.B1Tilde (w.RTildeInv
          (sys.B1Tilde.adjoint (w.Pi1 τ tf (w.closedLoopEvol τ s1 tf y1)))))‖ :=
        intervalIntegral.norm_integral_le_integral_norm hs12
    _ ≤ ∫ _ in s1..s2,
          C * ‖sys.B1Tilde‖ * ‖w.RTildeInv‖ * ‖sys.B1Tilde.adjoint‖ * CP * M * ‖y1‖ := by
        refine intervalIntegral.integral_mono_on hs12
          ((uIcc_of_le hs12 ▸ hcont_int).norm.intervalIntegrable)
          intervalIntegrable_const fun τ hτ ↦ ?_
        have h1 := (sys.T.realOperator (s2 - τ)).le_opNorm
          (sys.B1Tilde (w.RTildeInv
            (sys.B1Tilde.adjoint (w.Pi1 τ tf (w.closedLoopEvol τ s1 tf y1)))))
        have hTτ : ‖sys.T.realOperator (s2 - τ)‖ ≤ C :=
          hT (s2 - τ) ⟨sub_nonneg.mpr hτ.2, by linarith [hs1, hτ.1, hs2]⟩
        have hB1 := sys.B1Tilde.le_opNorm (w.RTildeInv
          (sys.B1Tilde.adjoint (w.Pi1 τ tf (w.closedLoopEvol τ s1 tf y1))))
        have hRi := w.RTildeInv.le_opNorm
          (sys.B1Tilde.adjoint (w.Pi1 τ tf (w.closedLoopEvol τ s1 tf y1)))
        have hBa := sys.B1Tilde.adjoint.le_opNorm
          (w.Pi1 τ tf (w.closedLoopEvol τ s1 tf y1))
        have hP := (w.Pi1 τ tf).le_opNorm (w.closedLoopEvol τ s1 tf y1)
        have hPτ : ‖w.Pi1 τ tf‖ ≤ CP :=
          hPi τ ⟨hs1.trans hτ.1, hτ.2.trans hs2⟩
        have hUτ : ‖w.closedLoopEvol τ s1 tf y1‖ ≤ M * ‖y1‖ := by
          rw [w.closedLoopEvol_apply hτ.1 (hτ.2.trans hs2) y1]
          exact hM s1 ⟨hs1, hs12.trans hs2⟩ τ ⟨hτ.1, hτ.2.trans hs2⟩ y1
        calc ‖sys.T.realOperator (s2 - τ) (sys.B1Tilde (w.RTildeInv
                (sys.B1Tilde.adjoint (w.Pi1 τ tf (w.closedLoopEvol τ s1 tf y1)))))‖
            ≤ C * (‖sys.B1Tilde‖ * (‖w.RTildeInv‖ * (‖sys.B1Tilde.adjoint‖ *
                (CP * (M * ‖y1‖))))) := by
              refine h1.trans (mul_le_mul hTτ ?_ (norm_nonneg _) hC0)
              refine hB1.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
              refine hRi.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
              refine hBa.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
              exact hP.trans (mul_le_mul hPτ hUτ (norm_nonneg _) hCP0)
          _ = C * ‖sys.B1Tilde‖ * ‖w.RTildeInv‖ * ‖sys.B1Tilde.adjoint‖ * CP * M * ‖y1‖ := by
              ring
    _ = (C * ‖sys.B1Tilde‖ * ‖w.RTildeInv‖ * ‖sys.B1Tilde.adjoint‖ * CP * M) *
          (s2 - s1) * ‖y1‖ := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- Backward-time strong continuity of `s ↦ U(r, s) x₁` on `[t₀, r]` for fixed `r ≤ t_f`. -/
theorem continuousOn_closedLoopEvol_snd (w : QuadraticWeights sys) {t0 r tf : ℝ}
    (ht0 : t0 ≤ r) (hrf : r ≤ tf) (x1 : sys.X1) :
    ContinuousOn (fun s ↦ w.closedLoopEvol r s tf x1) (Icc t0 r) := by
  obtain ⟨C, hC1, hT⟩ := exists_semigroup_bound_ric sys (ht0.trans hrf)
  have hC0 : 0 ≤ C := by linarith
  obtain ⟨M, hM0, hM⟩ := w.exists_optState1_bound (ht0.trans hrf)
  obtain ⟨CP, hCP0, hPi⟩ := w.exists_Pi1_bound (ht0.trans hrf)
  let K0 : ℝ := C * ‖sys.B1Tilde‖ * ‖w.RTildeInv‖ * ‖sys.B1Tilde.adjoint‖ * CP * M
  have hK0 : 0 ≤ K0 := by positivity
  have hpair : ∀ s1 s2, s1 ∈ Icc t0 r → s2 ∈ Icc t0 r → s1 ≤ s2 →
      ‖w.closedLoopEvol r s2 tf x1 - w.closedLoopEvol r s1 tf x1‖ ≤
        M * K0 * (s2 - s1) * ‖x1‖ + M * ‖sys.T.realOperator (s2 - s1) x1 - x1‖ := by
    intro s1 s2 hs1 hs2 hs12
    have hcoc : w.closedLoopEvol r s1 tf x1 =
        w.closedLoopEvol r s2 tf (w.closedLoopEvol s2 s1 tf x1) :=
      (w.closedLoopEvol_cocycle hs12 hs2.2 hrf x1).symm
    have hU2 : ‖w.closedLoopEvol r s2 tf‖ ≤ M :=
      norm_closedLoopEvol_le w hM0 hM hs2.1 hs2.2 hrf
    have h1 := norm_closedLoopEvol_sub_realOperator_le w hC0 hCP0 hT hM hPi
      hs1.1 hs12 (hs2.2.trans hrf) x1
    have hsub_eq :
        w.closedLoopEvol r s2 tf x1 - w.closedLoopEvol r s1 tf x1 =
        -(w.closedLoopEvol r s2 tf (w.closedLoopEvol s2 s1 tf x1 -
            sys.T.realOperator (s2 - s1) x1)) -
          w.closedLoopEvol r s2 tf (sys.T.realOperator (s2 - s1) x1 - x1) := by
      rw [hcoc, map_sub, map_sub]
      abel
    rw [hsub_eq]
    have ha :
        ‖-(w.closedLoopEvol r s2 tf (w.closedLoopEvol s2 s1 tf x1 -
            sys.T.realOperator (s2 - s1) x1))‖ ≤
        M * K0 * (s2 - s1) * ‖x1‖ := by
      rw [norm_neg]
      calc ‖w.closedLoopEvol r s2 tf
              (w.closedLoopEvol s2 s1 tf x1 - sys.T.realOperator (s2 - s1) x1)‖
          ≤ ‖w.closedLoopEvol r s2 tf‖ *
              ‖w.closedLoopEvol s2 s1 tf x1 - sys.T.realOperator (s2 - s1) x1‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * (K0 * (s2 - s1) * ‖x1‖) :=
            mul_le_mul hU2 h1 (norm_nonneg _) hM0
        _ = M * K0 * (s2 - s1) * ‖x1‖ := by ring
    have hb :
        ‖w.closedLoopEvol r s2 tf (sys.T.realOperator (s2 - s1) x1 - x1)‖ ≤
        M * ‖sys.T.realOperator (s2 - s1) x1 - x1‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hU2 (norm_nonneg _))
    linarith [norm_sub_le
      (-(w.closedLoopEvol r s2 tf (w.closedLoopEvol s2 s1 tf x1 - sys.T.realOperator (s2 - s1) x1)))
      (w.closedLoopEvol r s2 tf (sys.T.realOperator (s2 - s1) x1 - x1))]
  have htend_rhs : Tendsto (fun δ : ℝ ↦ M * K0 * δ * ‖x1‖ + M * ‖sys.T.realOperator δ x1 - x1‖)
      (𝓝[≥] 0) (𝓝 0) := by
    have h1 : Tendsto (fun δ : ℝ ↦ M * K0 * δ * ‖x1‖) (𝓝[≥] 0) (𝓝 0) := by
      have hc : Continuous (fun δ : ℝ ↦ M * K0 * δ * ‖x1‖) := by fun_prop
      have h0 : M * K0 * (0 : ℝ) * ‖x1‖ = 0 := by ring
      have ht0' : Tendsto (fun δ : ℝ ↦ M * K0 * δ * ‖x1‖) (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa only [h0] using (hc.continuousAt (x := (0 : ℝ))).tendsto
      exact ht0'.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun δ : ℝ ↦ M * ‖sys.T.realOperator δ x1 - x1‖) (𝓝[≥] 0) (𝓝 0) := by
      have hc :=
        ((sys.T.continuous_realOperator_apply x1).sub
          (continuous_const : Continuous (fun _ : ℝ ↦ x1))).norm
      have hc' : Tendsto (fun δ : ℝ ↦ M * ‖sys.T.realOperator δ x1 - x1‖) (𝓝 0) (𝓝 0) := by
        simpa [sys.T.realOperator_zero_apply] using
          (tendsto_const_nhds (x := M)).mul (hc.continuousAt (x := (0 : ℝ))).tendsto
      exact hc'.mono_left nhdsWithin_le_nhds
    simpa using h1.add h2
  intro s hs
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ0, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend_rhs ε hε
  refine ⟨δ, hδ0, fun s' hs' hs'd ↦ ?_⟩
  rw [dist_eq_norm]
  rw [Real.dist_eq] at hs'd
  rcases le_or_gt s s' with hle | hlt
  · have hsub_mem : s' - s ∈ Ici (0 : ℝ) := sub_nonneg.mpr hle
    have hsub_d : dist (s' - s) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact (abs_lt.mp hs'd).2
    have hval := hδ hsub_mem hsub_d
    rw [Real.dist_eq, sub_zero] at hval
    have hnn : 0 ≤ M * K0 * (s' - s) * ‖x1‖ + M * ‖sys.T.realOperator (s' - s) x1 - x1‖ := by
      positivity
    rw [abs_of_nonneg hnn] at hval
    have hdiff := hpair s s' hs hs' hle
    exact hdiff.trans_lt hval
  · have hle : s' ≤ s := hlt.le
    have hsub_mem : s - s' ∈ Ici (0 : ℝ) := sub_nonneg.mpr hle
    have hsub_d : dist (s - s') 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr hle)]
      linarith [(abs_lt.mp hs'd).1]
    have hval := hδ hsub_mem hsub_d
    rw [Real.dist_eq, sub_zero] at hval
    have hnn : 0 ≤ M * K0 * (s - s') * ‖x1‖ + M * ‖sys.T.realOperator (s - s') x1 - x1‖ := by
      positivity
    rw [abs_of_nonneg hnn] at hval
    have hdiff := hpair s' s hs' hs hle
    rw [norm_sub_rev]
    exact hdiff.trans_lt hval

/-- **Strong continuity of `Π₁(t)` on `[t₀, t_f]`** (Lemma 4.5):
for every `x₁ ∈ X₁`, the map `t ↦ Π₁(t) x₁` is continuous on `[t₀, t_f]`. -/
theorem continuousOn_Pi1_apply (w : QuadraticWeights sys) {t0 tf : ℝ} (ht0 : t0 ≤ tf)
    (x1 : sys.X1) :
    ContinuousOn (fun t ↦ w.Pi1 t tf x1) (Icc t0 tf) := by
  obtain ⟨C, hC1, hT⟩ := exists_semigroup_bound_ric sys ht0
  have hC0 : 0 ≤ C := by linarith
  obtain ⟨M, hM0, hM⟩ := w.exists_optState1_bound ht0
  have hcont1 : ContinuousOn
      (fun t ↦ sys.TAdj.realOperator (tf - t) (w.G1 (w.closedLoopEvol tf t tf x1)))
      (Icc t0 tf) :=
    sys.TAdj.continuousOn_realOperator_apply
      (continuous_const.sub continuous_id).continuousOn
      (w.G1.continuous.comp_continuousOn (w.continuousOn_closedLoopEvol_snd ht0 le_rfl x1))
  let F : ℝ → ℝ → sys.X1 := fun t r ↦
    if t ≤ r then sys.TAdj.realOperator (r - t) (w.Q1 (w.closedLoopEvol r t tf x1)) else 0
  have hF_meas : ∀ t ∈ Icc t0 tf, AEStronglyMeasurable (F t) (volume.restrict (Ioc t0 tf)) := by
    intro t ht
    have hsplit : Ioc t0 tf = Ioc t0 t ∪ Ioc t tf := (Ioc_union_Ioc_eq_Ioc ht.1 ht.2).symm
    have hleft : IntegrableOn (F t) (Ioc t0 t) volume := by
      rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact integrableOn_zero.congr_fun (fun r hr ↦ by simp [F, not_le.mpr hr.2]) measurableSet_Ioo
    have hright : IntegrableOn (F t) (Ioc t tf) volume := by
      have hc : ContinuousOn
          (fun r ↦ sys.TAdj.realOperator (r - t) (w.Q1 (w.closedLoopEvol r t tf x1)))
          (Icc t tf) :=
        sys.TAdj.continuousOn_realOperator_apply
          (continuous_id.sub continuous_const).continuousOn
          (w.Q1.continuous.comp_continuousOn (w.continuousOn_closedLoopEvol_fst ht.2 x1))
      have hi : IntegrableOn
          (fun r ↦ sys.TAdj.realOperator (r - t) (w.Q1 (w.closedLoopEvol r t tf x1)))
          (Ioc t tf) volume :=
        (hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
      exact hi.congr_fun (fun r hr ↦ by simp [F, hr.1.le]) measurableSet_Ioc
    exact (hsplit ▸ (hleft.union hright)).aestronglyMeasurable
  have hF_bd : ∀ t ∈ Icc t0 tf, ∀ᵐ r ∂(volume.restrict (Ioc t0 tf)),
      ‖F t r‖ ≤ C * ‖w.Q1‖ * M * ‖x1‖ := by
    intro t ht
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    by_cases htr : t ≤ r
    · simp only [F, htr, ↓reduceIte]
      have h1 := (sys.TAdj.realOperator (r - t)).le_opNorm (w.Q1 (w.closedLoopEvol r t tf x1))
      have hTAdj : ‖sys.TAdj.realOperator (r - t)‖ ≤ C := by
        rw [TAdj_realOperator, LinearIsometryEquiv.norm_map]
        exact hT (r - t) ⟨sub_nonneg.mpr htr, by linarith [ht.1, hr.2]⟩
      have h2 := w.Q1.le_opNorm (w.closedLoopEvol r t tf x1)
      have h3 : ‖w.closedLoopEvol r t tf x1‖ ≤ M * ‖x1‖ := by
        rw [w.closedLoopEvol_apply htr hr.2 x1]
        exact hM t ht r ⟨htr, hr.2⟩ x1
      calc ‖sys.TAdj.realOperator (r - t) (w.Q1 (w.closedLoopEvol r t tf x1))‖
          ≤ C * (‖w.Q1‖ * (M * ‖x1‖)) :=
            h1.trans (mul_le_mul hTAdj (h2.trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)))
              (norm_nonneg _) hC0)
        _ = C * ‖w.Q1‖ * M * ‖x1‖ := by ring
    · simp only [F, htr, ↓reduceIte, norm_zero]
      positivity
  have hcont2 : ContinuousOn
      (fun t ↦ ∫ r in t..tf, sys.TAdj.realOperator (r - t) (w.Q1 (w.closedLoopEvol r t tf x1)))
      (Icc t0 tf) := by
    intro t ht
    rw [ContinuousWithinAt]
    have hint_eq : ∀ s ∈ Icc t0 tf,
        (∫ r in s..tf, sys.TAdj.realOperator (r - s) (w.Q1 (w.closedLoopEvol r s tf x1))) =
        ∫ r in Ioc t0 tf, F s r := fun s hs ↦ by
      rw [intervalIntegral.integral_of_le hs.2]
      have hsplit : Ioc t0 tf = Ioc t0 s ∪ Ioc s tf := (Ioc_union_Ioc_eq_Ioc hs.1 hs.2).symm
      have hdisj : Disjoint (Ioc t0 s) (Ioc s tf) := Ioc_disjoint_Ioc_of_le le_rfl
      have hleft : IntegrableOn (F s) (Ioc t0 s) volume := by
        rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        exact integrableOn_zero.congr_fun
          (fun r hr ↦ by simp [F, not_le.mpr hr.2]) measurableSet_Ioo
      have hright : IntegrableOn (F s) (Ioc s tf) volume := by
        have hc : ContinuousOn
            (fun r ↦ sys.TAdj.realOperator (r - s) (w.Q1 (w.closedLoopEvol r s tf x1)))
            (Icc s tf) :=
          sys.TAdj.continuousOn_realOperator_apply
            (continuous_id.sub continuous_const).continuousOn
            (w.Q1.continuous.comp_continuousOn (w.continuousOn_closedLoopEvol_fst hs.2 x1))
        exact ((hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self).congr_fun
          (fun r hr ↦ by simp [F, hr.1.le]) measurableSet_Ioc
      rw [hsplit, setIntegral_union hdisj measurableSet_Ioc hleft hright]
      have hz : ∫ r in Ioc t0 s, F s r = 0 := by
        rw [integral_Ioc_eq_integral_Ioo]
        exact setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ by simp [F, not_le.mpr hr.2]
      rw [hz, zero_add]
      exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by simp [F, hr.1.le]
    have hdom : Tendsto (fun s ↦ ∫ r in Ioc t0 tf, F s r) (𝓝[Icc t0 tf] t)
        (𝓝 (∫ r in Ioc t0 tf, F t r)) := by
      have : IsFiniteMeasure (volume.restrict (Ioc t0 tf)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ C * ‖w.Q1‖ * M * ‖x1‖)
        (Eventually.mono self_mem_nhdsWithin fun s hs ↦ hF_meas s hs)
        (Eventually.mono self_mem_nhdsWithin fun s hs ↦ hF_bd s hs)
        (integrable_const _) ?_
      have hne : ∀ᵐ r ∂(volume.restrict (Ioc t0 tf)), r ≠ t := by
        rw [ae_iff]
        have hsub : {r : ℝ | ¬ r ≠ t} = {t} := by ext r; simp
        rw [hsub]
        have hle0 : (volume.restrict (Ioc t0 tf)) {t} ≤ 0 :=
          (Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton
        exact le_antisymm hle0 bot_le
      filter_upwards [hne, ae_restrict_mem measurableSet_Ioc] with r hrt hr
      rcases lt_or_gt_of_ne hrt with hlt | hgt
      · have hev : ∀ᶠ s in 𝓝[Icc t0 tf] t, F s r = 0 := by
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hlt)] with s hs
          simp [F, not_le.mpr hs]
        simpa [F, not_le.mpr hlt] using (tendsto_const_nhds (x := (0 : sys.X1))).congr'
          (hev.mono fun _ h ↦ h.symm)
      · have hev : ∀ᶠ s in 𝓝[Icc t0 tf] t, F s r =
            sys.TAdj.realOperator (r - s) (w.Q1 (w.closedLoopEvol r s tf x1)) := by
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hgt)] with s hs
          simp [F, hs.le]
        have hc_snd := w.continuousOn_closedLoopEvol_snd (ht.1.trans hgt.le) hr.2 x1 t
          ⟨ht.1, hgt.le⟩
        have hc_nhds : Tendsto (fun s ↦ w.closedLoopEvol r s tf x1) (𝓝[Icc t0 tf] t)
            (𝓝 (w.closedLoopEvol r t tf x1)) := by
          refine hc_snd.tendsto.mono_left ?_
          rw [nhdsWithin_le_iff]
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hgt)] with s hs1 hs2
          exact ⟨hs1.1, hs2.le⟩
        have hc_op : Tendsto
            (fun s ↦ sys.TAdj.realOperator (r - s) (w.Q1 (w.closedLoopEvol r s tf x1)))
            (𝓝[Icc t0 tf] t)
            (𝓝 (sys.TAdj.realOperator (r - t) (w.Q1 (w.closedLoopEvol r t tf x1)))) :=
          sys.TAdj.tendsto_realOperator_apply
            ((continuous_const.sub continuous_id).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds)
            (w.Q1.continuous.continuousAt.tendsto.comp hc_nhds)
        simpa [F, hgt.le] using hc_op.congr' (hev.mono fun _ h ↦ h.symm)
    rw [hint_eq t ht]
    exact hdom.congr' (Eventually.mono self_mem_nhdsWithin fun s hs ↦ (hint_eq s hs).symm)
  exact (hcont1.add hcont2).congr fun t ht ↦ by
    simp only [Pi.add_apply]
    rw [w.Pi1_apply ht.2 x1, w.closedLoopEvol_apply ht.2 le_rfl x1]
    congr 1
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le ht.2] at hr
    rw [w.closedLoopEvol_apply hr.1 hr.2 x1]

/-! ### 2. Weak and Strong Differential Riccati Equation on `X₁` (Lemma 4.5) -/

/-- Exact Bellman decomposition of `⟪y₁, Π₁(s) z₁⟫ - ⟪U(t, s) y₁, Π₁(t) U(t, s) z₁⟫`
for `s ≤ t ≤ t_f`. -/
private lemma inner_Pi1_sub_inner_closedLoopEvol_eq (w : QuadraticWeights sys)
    {s t tf : ℝ} (hst : s ≤ t) (htf : t ≤ tf) (y1 z1 : sys.X1) :
    ⟪y1, w.Pi1 s tf z1⟫ - ⟪w.closedLoopEvol t s tf y1, w.Pi1 t tf (w.closedLoopEvol t s tf z1)⟫ =
      ∫ τ in s..t,
        (⟪w.closedLoopEvol τ s tf y1, w.Q1 (w.closedLoopEvol τ s tf z1)⟫ +
          ⟪w.optControl (y1 : X) s tf τ, w.RTilde (w.optControl (z1 : X) s tf τ)⟫) := by
  have hsf : s ≤ tf := hst.trans htf
  have hy_cont : ContinuousOn (w.optControl (y1 : X) s tf) (Icc s tf) :=
    w.continuousOn_optControl (y1 : X) hsf
  have hz_cont : ContinuousOn (w.optControl (z1 : X) s tf) (Icc s tf) :=
    w.continuousOn_optControl (z1 : X) hsf
  have hy_st : ContinuousOn (fun τ ↦ w.closedLoopEvol τ s tf y1) (Icc s tf) :=
    w.continuousOn_closedLoopEvol_fst hsf y1
  have hz_st : ContinuousOn (fun τ ↦ w.closedLoopEvol τ s tf z1) (Icc s tf) :=
    w.continuousOn_closedLoopEvol_fst hsf z1
  have hint_full_cont : ContinuousOn
      (fun τ ↦ ⟪w.closedLoopEvol τ s tf y1, w.Q1 (w.closedLoopEvol τ s tf z1)⟫ +
        ⟪w.optControl (y1 : X) s tf τ, w.RTilde (w.optControl (z1 : X) s tf τ)⟫) (Icc s tf) :=
    (hy_st.inner (w.Q1.continuous.comp_continuousOn hz_st)).add
      (hy_cont.inner (w.RTilde.continuous.comp_continuousOn hz_cont))
  have hint_full : IntervalIntegrable
      (fun τ ↦ ⟪w.closedLoopEvol τ s tf y1, w.Q1 (w.closedLoopEvol τ s tf z1)⟫ +
        ⟪w.optControl (y1 : X) s tf τ, w.RTilde (w.optControl (z1 : X) s tf τ)⟫)
      volume s tf := by
    rw [← uIcc_of_le hsf] at hint_full_cont
    exact hint_full_cont.intervalIntegrable
  have hint_left : IntervalIntegrable
      (fun τ ↦ ⟪w.closedLoopEvol τ s tf y1, w.Q1 (w.closedLoopEvol τ s tf z1)⟫ +
        ⟪w.optControl (y1 : X) s tf τ, w.RTilde (w.optControl (z1 : X) s tf τ)⟫)
      volume s t :=
    hint_full.mono_set (by rw [uIcc_of_le hsf, uIcc_of_le hst]; exact Icc_subset_Icc_right htf)
  have hint_right : IntervalIntegrable
      (fun τ ↦ ⟪w.closedLoopEvol τ s tf y1, w.Q1 (w.closedLoopEvol τ s tf z1)⟫ +
        ⟪w.optControl (y1 : X) s tf τ, w.RTilde (w.optControl (z1 : X) s tf τ)⟫)
      volume t tf :=
    hint_full.mono_set (by rw [uIcc_of_le hsf, uIcc_of_le htf]; exact Icc_subset_Icc_left hst)
  have hs_eq := w.inner_Pi1_eq_bilinear_cost hsf y1 z1
  have ht_eq := w.inner_Pi1_eq_bilinear_cost htf (w.closedLoopEvol t s tf y1)
    (w.closedLoopEvol t s tf z1)
  have hu_tail : ∀ x1 : sys.X1, ∀ τ ∈ Icc t tf,
      w.optControl ((w.closedLoopEvol t s tf x1 : sys.X1) : X) t tf τ =
        w.optControl (x1 : X) s tf τ := fun x1 τ hτ ↦ by
    rw [w.optControl_eq_Pi1_feedback ((w.closedLoopEvol t s tf x1 : sys.X1) : X)
        hτ.1 hτ.2,
      w.optControl_eq_Pi1_feedback (x1 : X) (hst.trans hτ.1) hτ.2]
    congr 3
    rw [← w.closedLoopEvol_apply hτ.1 hτ.2 (w.closedLoopEvol t s tf x1),
      w.closedLoopEvol_cocycle hst hτ.1 hτ.2 x1,
      w.closedLoopEvol_apply (hst.trans hτ.1) hτ.2 x1]
  have hs_term : ⟪w.optState1 (y1 : X) s tf tf, w.G1 (w.optState1 (z1 : X) s tf tf)⟫ =
      ⟪w.optState1 ((w.closedLoopEvol t s tf y1 : sys.X1) : X) t tf tf,
        w.G1 (w.optState1 ((w.closedLoopEvol t s tf z1 : sys.X1) : X) t tf tf)⟫ := by
    rw [← w.closedLoopEvol_apply hsf le_rfl y1, ← w.closedLoopEvol_apply hsf le_rfl z1,
      ← w.closedLoopEvol_apply htf le_rfl (w.closedLoopEvol t s tf y1),
      ← w.closedLoopEvol_apply htf le_rfl (w.closedLoopEvol t s tf z1),
      w.closedLoopEvol_cocycle hst htf le_rfl y1, w.closedLoopEvol_cocycle hst htf le_rfl z1]
  have hs_int :
      (∫ τ in s..tf,
        (⟪w.optState1 (y1 : X) s tf τ, w.Q1 (w.optState1 (z1 : X) s tf τ)⟫ +
          ⟪w.optControl (y1 : X) s tf τ, w.RTilde (w.optControl (z1 : X) s tf τ)⟫)) =
      (∫ τ in s..t,
        (⟪w.closedLoopEvol τ s tf y1, w.Q1 (w.closedLoopEvol τ s tf z1)⟫ +
          ⟪w.optControl (y1 : X) s tf τ, w.RTilde (w.optControl (z1 : X) s tf τ)⟫)) +
      ∫ τ in t..tf,
        (⟪w.optState1 ((w.closedLoopEvol t s tf y1 : sys.X1) : X) t tf τ,
            w.Q1 (w.optState1 ((w.closedLoopEvol t s tf z1 : sys.X1) : X) t tf τ)⟫ +
          ⟪w.optControl ((w.closedLoopEvol t s tf y1 : sys.X1) : X) t tf τ,
            w.RTilde (w.optControl ((w.closedLoopEvol t s tf z1 : sys.X1) : X) t tf τ)⟫) := by
    have hlhs_congr :
        (∫ τ in s..tf,
          (⟪w.optState1 (y1 : X) s tf τ, w.Q1 (w.optState1 (z1 : X) s tf τ)⟫ +
            ⟪w.optControl (y1 : X) s tf τ, w.RTilde (w.optControl (z1 : X) s tf τ)⟫)) =
        ∫ τ in s..tf,
          (⟪w.closedLoopEvol τ s tf y1, w.Q1 (w.closedLoopEvol τ s tf z1)⟫ +
            ⟪w.optControl (y1 : X) s tf τ, w.RTilde (w.optControl (z1 : X) s tf τ)⟫) := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le hsf] at hτ
      rw [w.closedLoopEvol_apply hτ.1 hτ.2 y1, w.closedLoopEvol_apply hτ.1 hτ.2 z1]
    have hrhs_congr :
        (∫ τ in t..tf,
          (⟪w.closedLoopEvol τ s tf y1, w.Q1 (w.closedLoopEvol τ s tf z1)⟫ +
            ⟪w.optControl (y1 : X) s tf τ, w.RTilde (w.optControl (z1 : X) s tf τ)⟫)) =
        ∫ τ in t..tf,
          (⟪w.optState1 ((w.closedLoopEvol t s tf y1 : sys.X1) : X) t tf τ,
              w.Q1 (w.optState1 ((w.closedLoopEvol t s tf z1 : sys.X1) : X) t tf τ)⟫ +
            ⟪w.optControl ((w.closedLoopEvol t s tf y1 : sys.X1) : X) t tf τ,
              w.RTilde (w.optControl ((w.closedLoopEvol t s tf z1 : sys.X1) : X) t tf τ)⟫) := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le htf] at hτ
      rw [← w.closedLoopEvol_cocycle hst hτ.1 hτ.2 y1,
        ← w.closedLoopEvol_cocycle hst hτ.1 hτ.2 z1,
        w.closedLoopEvol_apply hτ.1 hτ.2, w.closedLoopEvol_apply hτ.1 hτ.2,
        hu_tail y1 τ hτ, hu_tail z1 τ hτ]
    rw [hlhs_congr, ← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right,
      hrhs_congr]
  linarith [hs_eq, ht_eq, hs_term, hs_int]

/-- Uniform smallness of `‖U(τ, s) x₁ - x₁‖` on shrinking subintervals `[s, t]` around `r`. -/
private lemma eventually_norm_closedLoopEvol_sub_lt (w : QuadraticWeights sys) {t0 tf : ℝ}
    (ht0 : t0 ≤ tf) (x1 : sys.X1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s t τ : ℝ,
      t0 ≤ s → s ≤ τ → τ ≤ t → t ≤ tf → t - s < δ →
      ‖w.closedLoopEvol τ s tf x1 - x1‖ < ε := by
  obtain ⟨C, hC1, hT⟩ := exists_semigroup_bound_ric sys ht0
  have hC0 : 0 ≤ C := by linarith
  obtain ⟨M, hM0, hM⟩ := w.exists_optState1_bound ht0
  obtain ⟨CP, hCP0, hPi⟩ := w.exists_Pi1_bound ht0
  let K : ℝ := C * ‖sys.B1Tilde‖ * ‖w.RTildeInv‖ * ‖sys.B1Tilde.adjoint‖ * CP * M
  have hK0 : 0 ≤ K := by positivity
  have htend : Tendsto (fun h : ℝ ↦ ‖sys.T.realOperator h x1 - x1‖) (𝓝[≥] 0) (𝓝 0) := by
    have hc :=
      ((sys.T.continuous_realOperator_apply x1).sub
        (continuous_const : Continuous (fun _ : ℝ ↦ x1))).norm
    have hc0 : Tendsto (fun h : ℝ ↦ ‖sys.T.realOperator h x1 - x1‖) (𝓝 0) (𝓝 0) := by
      simpa [sys.T.realOperator_zero_apply] using (hc.continuousAt (x := (0 : ℝ))).tendsto
    exact hc0.mono_left nhdsWithin_le_nhds
  obtain ⟨δ1, hδ1, hT_sm⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend (ε / 2) (half_pos hε)
  let δ := min δ1 (ε / (2 * (K * ‖x1‖ + 1)))
  have hδ : 0 < δ := lt_min hδ1 (by positivity)
  refine ⟨δ, hδ, fun s t τ hs hsτ hτt ht hts ↦ ?_⟩
  have hτs_ge : 0 ≤ τ - s := sub_nonneg.mpr hsτ
  have hτs_lt1 : τ - s < δ1 := (by linarith [min_le_left δ1 (ε / (2 * (K * ‖x1‖ + 1)))])
  have h1 : ‖sys.T.realOperator (τ - s) x1 - x1‖ < ε / 2 := by
    have hval := hT_sm hτs_ge (by rwa [Real.dist_eq, sub_zero, abs_of_nonneg hτs_ge])
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hval
    exact hval
  have h2 := norm_closedLoopEvol_sub_realOperator_le w hC0 hCP0 hT hM hPi hs hsτ (hτt.trans ht) x1
  have h3 : K * (τ - s) * ‖x1‖ < ε / 2 := by
    have hτs_lt2 : τ - s < ε / (2 * (K * ‖x1‖ + 1)) := by
      linarith [min_le_right δ1 (ε / (2 * (K * ‖x1‖ + 1)))]
    calc K * (τ - s) * ‖x1‖ = (K * ‖x1‖) * (τ - s) := by ring
      _ ≤ (K * ‖x1‖ + 1) * (τ - s) := by gcongr; linarith
      _ < (K * ‖x1‖ + 1) * (ε / (2 * (K * ‖x1‖ + 1))) := by gcongr
      _ = ε / 2 := by field_simp
  have htri := norm_add_le
    (sys.T.realOperator (τ - s) x1 - x1)
    (w.closedLoopEvol τ s tf x1 - sys.T.realOperator (τ - s) x1)
  have heq : (sys.T.realOperator (τ - s) x1 - x1) +
      (w.closedLoopEvol τ s tf x1 - sys.T.realOperator (τ - s) x1) =
      w.closedLoopEvol τ s tf x1 - x1 := by abel
  rw [heq] at htri
  linarith

/-- Uniform approximation for the difference quotient of `U(t, s) x₁` around `r ∈ [t₀, t_f]`
when `x₁ ∈ D(T.generator)`. -/
private lemma eventually_norm_inv_smul_closedLoopEvol_sub_lt (w : QuadraticWeights sys)
    {t0 tf : ℝ} (ht0 : t0 ≤ tf) {r : ℝ} (hr : r ∈ Icc t0 tf)
    {x1 : sys.X1} (hx1 : x1 ∈ sys.T.domain) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℝ,
      t0 ≤ s → s < t → t ≤ tf → r ∈ Icc s t → t - s < δ →
      ‖(t - s)⁻¹ • (w.closedLoopEvol t s tf x1 - x1) -
        (sys.T.generator ⟨x1, sys.T.generator_domain.symm ▸ hx1⟩ -
          sys.B1Tilde (w.RTildeInv (sys.B1Tilde.adjoint (w.Pi1 r tf x1))))‖ < ε := by
  obtain ⟨C, hC1, hT⟩ := exists_semigroup_bound_ric sys ht0
  have hC0 : 0 ≤ C := by linarith
  obtain ⟨CP, hCP0, hPi⟩ := w.exists_Pi1_bound ht0
  let Bop : sys.X1 →L[ℝ] sys.X1 := sys.B1Tilde.comp (w.RTildeInv.comp sys.B1Tilde.adjoint)
  let g0 : sys.X1 := Bop (w.Pi1 r tf x1)
  let Ax1 : sys.X1 := sys.T.generator ⟨x1, sys.T.generator_domain.symm ▸ hx1⟩
  have htend_gen : Tendsto (fun h : ℝ ↦ h⁻¹ • (sys.T.realOperator h x1 - x1))
      (𝓝[>] 0) (𝓝 Ax1) := by
    simpa [one_div] using sys.T.generator_tendsto ⟨x1, hx1⟩
  obtain ⟨δ1, hδ1, hgen_d⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp htend_gen (ε / 2) (half_pos hε)
  have htend_Tg : Tendsto (fun h : ℝ ↦ ‖sys.T.realOperator h g0 - g0‖) (𝓝[≥] 0) (𝓝 0) := by
    have hc :=
      ((sys.T.continuous_realOperator_apply g0).sub
        (continuous_const : Continuous (fun _ : ℝ ↦ g0))).norm
    have hc0 : Tendsto (fun h : ℝ ↦ ‖sys.T.realOperator h g0 - g0‖) (𝓝 0) (𝓝 0) := by
      simpa [sys.T.realOperator_zero_apply] using (hc.continuousAt (x := (0 : ℝ))).tendsto
    exact hc0.mono_left nhdsWithin_le_nhds
  obtain ⟨δ2, hδ2, hTg_d⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp htend_Tg (ε / 4) (by positivity)
  have hcPi := (w.continuousOn_Pi1_apply ht0 x1 r hr).tendsto
  obtain ⟨δ3, hδ3, hPi_d⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hcPi (ε / (8 * (C * (‖Bop‖ + 1) + 1))) (by positivity)
  have hden_U : 0 < C * (‖Bop‖ + 1) * (CP + 1) + 1 := by positivity
  obtain ⟨δ4, hδ4, hU_d⟩ := w.eventually_norm_closedLoopEvol_sub_lt ht0 x1
    (ε := ε / (8 * (C * (‖Bop‖ + 1) * (CP + 1) + 1))) (by positivity)
  let δ := min (min δ1 δ2) (min δ3 δ4)
  have hδ : 0 < δ := lt_min (lt_min hδ1 hδ2) (lt_min hδ3 hδ4)
  refine ⟨δ, hδ, fun s t hs hst ht hrs hts ↦ ?_⟩
  have hts_pos : 0 < t - s := sub_pos.mpr hst
  have h1 : ‖(t - s)⁻¹ • (sys.T.realOperator (t - s) x1 - x1) - Ax1‖ < ε / 2 := by
    have hd1 : t - s < δ1 := by
      linarith [min_le_left (min δ1 δ2) (min δ3 δ4), min_le_left δ1 δ2]
    have hval := hgen_d hts_pos (by rwa [Real.dist_eq, sub_zero, abs_of_pos hts_pos])
    rwa [dist_eq_norm] at hval
  have hcont_int : ContinuousOn
      (fun τ ↦ sys.T.realOperator (t - τ) (Bop (w.Pi1 τ tf (w.closedLoopEvol τ s tf x1))))
      (Icc s t) := by
    have huc : ContinuousOn (w.optControl (x1 : X) s tf) (Icc s t) :=
      (w.continuousOn_optControl (x1 : X) (hst.le.trans ht)).mono (Icc_subset_Icc_right ht)
    have hsub : ContinuousOn
        (fun τ ↦ Bop (w.Pi1 τ tf (w.closedLoopEvol τ s tf x1))) (Icc s t) := by
      refine (sys.B1Tilde.continuous.comp_continuousOn huc.neg).congr fun τ hτ ↦ ?_
      have hfb := w.optControl_eq_Pi1_feedback (x1 : X) hτ.1 (hτ.2.trans ht)
      rw [w.closedLoopEvol_apply hτ.1 (hτ.2.trans ht) x1]
      exact congrArg sys.B1Tilde ((congrArg Neg.neg hfb).trans (neg_neg _)).symm
    exact sys.T.continuousOn_realOperator_apply
      (continuous_const.sub continuous_id).continuousOn hsub
  have hint_const : (∫ _ in s..t, g0) = (t - s) • g0 := by
    rw [intervalIntegral.integral_const]
  have hpt_bd : ∀ τ ∈ Icc s t,
      ‖sys.T.realOperator (t - τ) (Bop (w.Pi1 τ tf (w.closedLoopEvol τ s tf x1))) - g0‖ ≤
        ε / 2 := by
    intro τ hτ
    have hdiff_split :
        sys.T.realOperator (t - τ) (Bop (w.Pi1 τ tf (w.closedLoopEvol τ s tf x1))) - g0 =
        sys.T.realOperator (t - τ) (Bop (w.Pi1 τ tf (w.closedLoopEvol τ s tf x1 - x1))) +
          sys.T.realOperator (t - τ) (Bop (w.Pi1 τ tf x1 - w.Pi1 r tf x1)) +
          (sys.T.realOperator (t - τ) g0 - g0) := by
      simp only [map_sub, g0]; abel
    have hTtτ : ‖sys.T.realOperator (t - τ)‖ ≤ C :=
      hT (t - τ) ⟨sub_nonneg.mpr hτ.2, by linarith [hs, hτ.1, ht]⟩
    have hPτ : ‖w.Pi1 τ tf‖ ≤ CP := hPi τ ⟨hs.trans hτ.1, hτ.2.trans ht⟩
    have hUτ : ‖w.closedLoopEvol τ s tf x1 - x1‖ <
        ε / (8 * (C * (‖Bop‖ + 1) * (CP + 1) + 1)) := by
      refine hU_d s t τ hs hτ.1 hτ.2 ht ?_
      linarith [min_le_right (min δ1 δ2) (min δ3 δ4), min_le_right δ3 δ4]
    have ht1 : ‖sys.T.realOperator (t - τ) (Bop (w.Pi1 τ tf (w.closedLoopEvol τ s tf x1 - x1)))‖
        < ε / 8 := by
      calc ‖sys.T.realOperator (t - τ) (Bop (w.Pi1 τ tf (w.closedLoopEvol τ s tf x1 - x1)))‖
          ≤ C * (‖Bop‖ * (CP * ‖w.closedLoopEvol τ s tf x1 - x1‖)) := by
            refine ((sys.T.realOperator (t - τ)).le_opNorm _).trans (mul_le_mul hTtτ ?_
              (norm_nonneg _) hC0)
            refine (Bop.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
            exact ((w.Pi1 τ tf).le_opNorm _).trans (mul_le_mul hPτ le_rfl (norm_nonneg _) hCP0)
        _ = C * ‖Bop‖ * CP * ‖w.closedLoopEvol τ s tf x1 - x1‖ := by ring
        _ ≤ (C * (‖Bop‖ + 1) * (CP + 1) + 1) * ‖w.closedLoopEvol τ s tf x1 - x1‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            nlinarith [norm_nonneg Bop]
        _ < (C * (‖Bop‖ + 1) * (CP + 1) + 1) * (ε / (8 * (C * (‖Bop‖ + 1) * (CP + 1) + 1))) :=
            mul_lt_mul_of_pos_left hUτ hden_U
        _ = ε / 8 := by field_simp
    have ht2 : ‖sys.T.realOperator (t - τ) (Bop (w.Pi1 τ tf x1 - w.Pi1 r tf x1))‖ < ε / 8 := by
      have hτr_mem : τ ∈ Icc t0 tf := ⟨hs.trans hτ.1, hτ.2.trans ht⟩
      have hτr_dist : dist τ r < δ3 := by
        rw [Real.dist_eq, abs_lt]
        have hd3 : t - s < δ3 := by
          linarith [min_le_right (min δ1 δ2) (min δ3 δ4), min_le_left δ3 δ4]
        constructor <;> linarith [hτ.1, hτ.2, hrs.1, hrs.2]
      have hval := hPi_d hτr_mem hτr_dist
      rw [dist_eq_norm] at hval
      calc ‖sys.T.realOperator (t - τ) (Bop (w.Pi1 τ tf x1 - w.Pi1 r tf x1))‖
          ≤ C * (‖Bop‖ * ‖w.Pi1 τ tf x1 - w.Pi1 r tf x1‖) := by
            refine ((sys.T.realOperator (t - τ)).le_opNorm _).trans (mul_le_mul hTtτ ?_
              (norm_nonneg _) hC0)
            exact (Bop.le_opNorm _).trans (mul_le_mul_of_nonneg_left le_rfl (norm_nonneg _))
        _ = (C * ‖Bop‖) * ‖w.Pi1 τ tf x1 - w.Pi1 r tf x1‖ := by ring
        _ ≤ (C * (‖Bop‖ + 1) + 1) * ‖w.Pi1 τ tf x1 - w.Pi1 r tf x1‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            nlinarith [norm_nonneg Bop]
        _ < (C * (‖Bop‖ + 1) + 1) * (ε / (8 * (C * (‖Bop‖ + 1) + 1))) := by
            gcongr
        _ = ε / 8 := by field_simp
    have ht3 : ‖sys.T.realOperator (t - τ) g0 - g0‖ < ε / 4 := by
      have htτ_ge : 0 ≤ t - τ := sub_nonneg.mpr hτ.2
      have hd2 : t - s < δ2 := by
        linarith [min_le_left (min δ1 δ2) (min δ3 δ4), min_le_right δ1 δ2]
      have htτ_dist : dist (t - τ) 0 < δ2 := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg htτ_ge]
        linarith [hτ.1]
      have hval := hTg_d htτ_ge htτ_dist
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hval
    rw [hdiff_split]
    have htri := norm_add_le
      (sys.T.realOperator (t - τ) (Bop (w.Pi1 τ tf (w.closedLoopEvol τ s tf x1 - x1))) +
        sys.T.realOperator (t - τ) (Bop (w.Pi1 τ tf x1 - w.Pi1 r tf x1)))
      (sys.T.realOperator (t - τ) g0 - g0)
    have htri2 := norm_add_le
      (sys.T.realOperator (t - τ) (Bop (w.Pi1 τ tf (w.closedLoopEvol τ s tf x1 - x1))))
      (sys.T.realOperator (t - τ) (Bop (w.Pi1 τ tf x1 - w.Pi1 r tf x1)))
    linarith
  have hint_bd :
      ‖(t - s)⁻¹ • (∫ τ in s..t,
          sys.T.realOperator (t - τ) (Bop (w.Pi1 τ tf (w.closedLoopEvol τ s tf x1)))) - g0‖ ≤
        ε / 2 := by
    have hsub_int :
        (t - s)⁻¹ • (∫ τ in s..t,
            sys.T.realOperator (t - τ) (Bop (w.Pi1 τ tf (w.closedLoopEvol τ s tf x1)))) - g0 =
        (t - s)⁻¹ • ∫ τ in s..t,
          (sys.T.realOperator (t - τ) (Bop (w.Pi1 τ tf (w.closedLoopEvol τ s tf x1))) - g0) := by
      rw [intervalIntegral.integral_sub ((uIcc_of_le hst.le ▸ hcont_int).intervalIntegrable)
          intervalIntegrable_const,
        hint_const, smul_sub, smul_smul, inv_mul_cancel₀ hts_pos.ne', one_smul]
    rw [hsub_int, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hts_pos)]
    have hnorm_le :
        ‖∫ τ in s..t,
          (sys.T.realOperator (t - τ) (Bop (w.Pi1 τ tf (w.closedLoopEvol τ s tf x1))) - g0)‖ ≤
        (t - s) * (ε / 2) := by
      calc ‖∫ τ in s..t,
              (sys.T.realOperator (t - τ) (Bop (w.Pi1 τ tf (w.closedLoopEvol τ s tf x1))) - g0)‖
          ≤ ∫ τ in s..t,
              ‖sys.T.realOperator (t - τ) (Bop (w.Pi1 τ tf (w.closedLoopEvol τ s tf x1))) - g0‖ :=
            intervalIntegral.norm_integral_le_integral_norm hst.le
        _ ≤ ∫ _ in s..t, ε / 2 := by
            refine intervalIntegral.integral_mono_on hst.le
              (((uIcc_of_le hst.le ▸ hcont_int).sub continuousOn_const).norm.intervalIntegrable)
              intervalIntegrable_const fun τ hτ ↦ hpt_bd τ hτ
        _ = (t - s) * (ε / 2) := by rw [intervalIntegral.integral_const, smul_eq_mul]
    calc (t - s)⁻¹ *
            ‖∫ τ in s..t,
              (sys.T.realOperator (t - τ) (Bop (w.Pi1 τ tf (w.closedLoopEvol τ s tf x1))) - g0)‖
        ≤ (t - s)⁻¹ * ((t - s) * (ε / 2)) := mul_le_mul_of_nonneg_left hnorm_le (by positivity)
      _ = ε / 2 := by field_simp
  have hU_eq :
      (t - s)⁻¹ • (w.closedLoopEvol t s tf x1 - x1) - (Ax1 - g0) =
      ((t - s)⁻¹ • (sys.T.realOperator (t - s) x1 - x1) - Ax1) -
        ((t - s)⁻¹ • (∫ τ in s..t,
            sys.T.realOperator (t - τ) (Bop (w.Pi1 τ tf (w.closedLoopEvol τ s tf x1)))) - g0) := by
    have hduh := w.closedLoopEvol_eq_duhamel hst.le ht x1
    change w.closedLoopEvol t s tf x1 =
      sys.T.realOperator (t - s) x1 -
        ∫ τ in s..t, sys.T.realOperator (t - τ) (Bop (w.Pi1 τ tf (w.closedLoopEvol τ s tf x1)))
      at hduh
    rw [hduh]
    simp only [smul_sub]
    abel
  have hf_eq :
      ‖(t - s)⁻¹ • (w.closedLoopEvol t s tf x1 - x1) - (Ax1 - g0)‖ ≤
      ‖(t - s)⁻¹ • (sys.T.realOperator (t - s) x1 - x1) - Ax1‖ +
        ‖(t - s)⁻¹ • (∫ τ in s..t,
            sys.T.realOperator (t - τ) (Bop (w.Pi1 τ tf (w.closedLoopEvol τ s tf x1)))) - g0‖ := by
    rw [hU_eq]
    exact norm_sub_le _ _
  change ‖(t - s)⁻¹ • (w.closedLoopEvol t s tf x1 - x1) - (Ax1 - g0)‖ < ε
  linarith

/-- Uniform approximation of the normalized running-cost integral on `[s, t]` around `r`. -/
private lemma eventually_norm_inv_mul_integral_cost_sub_lt (w : QuadraticWeights sys)
    {t0 tf : ℝ} (ht0 : t0 ≤ tf) {r : ℝ} (hr : r ∈ Icc t0 tf)
    (y1 z1 : sys.X1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℝ,
      t0 ≤ s → s < t → t ≤ tf → r ∈ Icc s t → t - s < δ →
      ‖(t - s)⁻¹ * (∫ τ in s..t,
          (⟪w.closedLoopEvol τ s tf y1, w.Q1 (w.closedLoopEvol τ s tf z1)⟫ +
            ⟪w.optControl (y1 : X) s tf τ, w.RTilde (w.optControl (z1 : X) s tf τ)⟫)) -
        (⟪y1, w.Q1 z1⟫ +
          ⟪w.Pi1 r tf y1,
            sys.B1Tilde (w.RTildeInv (sys.B1Tilde.adjoint (w.Pi1 r tf z1)))⟫)‖ < ε := by
  obtain ⟨M, hM0, hM⟩ := w.exists_optState1_bound ht0
  obtain ⟨CP, hCP0, hPi⟩ := w.exists_Pi1_bound ht0
  let Bop : sys.X1 →L[ℝ] sys.X1 := sys.B1Tilde.comp (w.RTildeInv.comp sys.B1Tilde.adjoint)
  let ηQ : ℝ := ε / (6 * (M * ‖z1‖ * (‖w.Q1‖ + 1) + ‖y1‖ * (‖w.Q1‖ + 1) + 1))
  have hηQ : 0 < ηQ := by positivity
  obtain ⟨δyQ, hδyQ, hyQ⟩ := w.eventually_norm_closedLoopEvol_sub_lt ht0 y1 hηQ
  obtain ⟨δzQ, hδzQ, hzQ⟩ := w.eventually_norm_closedLoopEvol_sub_lt ht0 z1 hηQ
  let ηP : ℝ := ε / (6 * (‖Bop‖ * (CP * (M * ‖z1‖ + ‖y1‖) + 1) + 1))
  have hηP : 0 < ηP := by positivity
  obtain ⟨δyP, hδyP, hyP⟩ := w.eventually_norm_closedLoopEvol_sub_lt ht0 y1
    (ε := ηP / (2 * (CP + 1))) (by positivity)
  obtain ⟨δzP, hδzP, hzP⟩ := w.eventually_norm_closedLoopEvol_sub_lt ht0 z1
    (ε := ηP / (2 * (CP + 1))) (by positivity)
  have hPiy := (w.continuousOn_Pi1_apply ht0 y1 r hr).tendsto
  have hPiz := (w.continuousOn_Pi1_apply ht0 z1 r hr).tendsto
  obtain ⟨δPy, hδPy, hPy_d⟩ := Metric.tendsto_nhdsWithin_nhds.mp hPiy (ηP / 2) (half_pos hηP)
  obtain ⟨δPz, hδPz, hPz_d⟩ := Metric.tendsto_nhdsWithin_nhds.mp hPiz (ηP / 2) (half_pos hηP)
  let δ := min (min (min δyQ δzQ) (min δyP δzP)) (min δPy δPz)
  have hδ : 0 < δ := lt_min (lt_min (lt_min hδyQ hδzQ) (lt_min hδyP hδzP)) (lt_min hδPy hδPz)
  refine ⟨δ, hδ, fun s t hs hst ht hrs hts ↦ ?_⟩
  have hts_pos : 0 < t - s := sub_pos.mpr hst
  have hpt : ∀ τ ∈ Icc s t,
      |(⟪w.closedLoopEvol τ s tf y1, w.Q1 (w.closedLoopEvol τ s tf z1)⟫ +
          ⟪w.optControl (y1 : X) s tf τ, w.RTilde (w.optControl (z1 : X) s tf τ)⟫) -
        (⟪y1, w.Q1 z1⟫ + ⟪w.Pi1 r tf y1, Bop (w.Pi1 r tf z1)⟫)| ≤ 2 * ε / 3 := by
    intro τ hτ
    have hQy : ‖w.closedLoopEvol τ s tf y1 - y1‖ < ηQ :=
      hyQ s t τ hs hτ.1 hτ.2 ht
        (by linarith [min_le_left (min (min δyQ δzQ) (min δyP δzP)) (min δPy δPz),
          min_le_left (min δyQ δzQ) (min δyP δzP), min_le_left δyQ δzQ])
    have hQz : ‖w.closedLoopEvol τ s tf z1 - z1‖ < ηQ :=
      hzQ s t τ hs hτ.1 hτ.2 ht
        (by linarith [min_le_left (min (min δyQ δzQ) (min δyP δzP)) (min δPy δPz),
          min_le_left (min δyQ δzQ) (min δyP δzP), min_le_right δyQ δzQ])
    have hPyU : ‖w.closedLoopEvol τ s tf y1 - y1‖ < ηP / (2 * (CP + 1)) :=
      hyP s t τ hs hτ.1 hτ.2 ht
        (by linarith [min_le_left (min (min δyQ δzQ) (min δyP δzP)) (min δPy δPz),
          min_le_right (min δyQ δzQ) (min δyP δzP), min_le_left δyP δzP])
    have hPzU : ‖w.closedLoopEvol τ s tf z1 - z1‖ < ηP / (2 * (CP + 1)) :=
      hzP s t τ hs hτ.1 hτ.2 ht
        (by linarith [min_le_left (min (min δyQ δzQ) (min δyP δzP)) (min δPy δPz),
          min_le_right (min δyQ δzQ) (min δyP δzP), min_le_right δyP δzP])
    have hτr_mem : τ ∈ Icc t0 tf := ⟨hs.trans hτ.1, hτ.2.trans ht⟩
    have hP_dist_y : ‖w.Pi1 τ tf y1 - w.Pi1 r tf y1‖ < ηP / 2 := by
      have hd : dist τ r < δPy := by
        rw [Real.dist_eq, abs_lt]
        have h1 : t - s < δPy := by
          linarith [min_le_right (min (min δyQ δzQ) (min δyP δzP)) (min δPy δPz),
            min_le_left δPy δPz]
        constructor <;> linarith [hτ.1, hτ.2, hrs.1, hrs.2]
      simpa [dist_eq_norm] using hPy_d hτr_mem hd
    have hP_dist_z : ‖w.Pi1 τ tf z1 - w.Pi1 r tf z1‖ < ηP / 2 := by
      have hd : dist τ r < δPz := by
        rw [Real.dist_eq, abs_lt]
        have h1 : t - s < δPz := by
          linarith [min_le_right (min (min δyQ δzQ) (min δyP δzP)) (min δPy δPz),
            min_le_right δPy δPz]
        constructor <;> linarith [hτ.1, hτ.2, hrs.1, hrs.2]
      simpa [dist_eq_norm] using hPz_d hτr_mem hd
    have hPτ : ‖w.Pi1 τ tf‖ ≤ CP := hPi τ hτr_mem
    have hUz : ‖w.closedLoopEvol τ s tf z1‖ ≤ M * ‖z1‖ := by
      rw [w.closedLoopEvol_apply hτ.1 (hτ.2.trans ht) z1]
      exact hM s ⟨hs, hst.le.trans ht⟩ τ ⟨hτ.1, hτ.2.trans ht⟩ z1
    have hQ_term :
        |⟪w.closedLoopEvol τ s tf y1, w.Q1 (w.closedLoopEvol τ s tf z1)⟫ - ⟪y1, w.Q1 z1⟫| <
        ε / 3 := by
      have hsp :
          ⟪w.closedLoopEvol τ s tf y1, w.Q1 (w.closedLoopEvol τ s tf z1)⟫ - ⟪y1, w.Q1 z1⟫ =
          ⟪w.closedLoopEvol τ s tf y1 - y1, w.Q1 (w.closedLoopEvol τ s tf z1)⟫ +
            ⟪y1, w.Q1 (w.closedLoopEvol τ s tf z1 - z1)⟫ := by
        simp only [inner_sub_left, inner_sub_right, map_sub]; ring
      rw [hsp]
      have ha :
          |⟪w.closedLoopEvol τ s tf y1 - y1, w.Q1 (w.closedLoopEvol τ s tf z1)⟫| ≤
          ‖w.closedLoopEvol τ s tf y1 - y1‖ * (‖w.Q1‖ * (M * ‖z1‖)) := by
        refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        exact (w.Q1.le_opNorm _).trans (mul_le_mul_of_nonneg_left hUz (norm_nonneg _))
      have hb :
          |⟪y1, w.Q1 (w.closedLoopEvol τ s tf z1 - z1)⟫| ≤
          ‖y1‖ * (‖w.Q1‖ * ‖w.closedLoopEvol τ s tf z1 - z1‖) := by
        refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        exact w.Q1.le_opNorm _
      have hden_Q : 0 < M * ‖z1‖ * (‖w.Q1‖ + 1) + ‖y1‖ * (‖w.Q1‖ + 1) + 1 := by positivity
      calc |⟪w.closedLoopEvol τ s tf y1 - y1, w.Q1 (w.closedLoopEvol τ s tf z1)⟫ +
              ⟪y1, w.Q1 (w.closedLoopEvol τ s tf z1 - z1)⟫|
          ≤ |⟪w.closedLoopEvol τ s tf y1 - y1, w.Q1 (w.closedLoopEvol τ s tf z1)⟫| +
              |⟪y1, w.Q1 (w.closedLoopEvol τ s tf z1 - z1)⟫| := abs_add_le _ _
        _ ≤ ‖w.closedLoopEvol τ s tf y1 - y1‖ * (‖w.Q1‖ * (M * ‖z1‖)) +
              ‖y1‖ * (‖w.Q1‖ * ‖w.closedLoopEvol τ s tf z1 - z1‖) := add_le_add ha hb
        _ ≤ ηQ * (‖w.Q1‖ * (M * ‖z1‖)) + ‖y1‖ * (‖w.Q1‖ * ηQ) := by gcongr
        _ < (M * ‖z1‖ * (‖w.Q1‖ + 1) + ‖y1‖ * (‖w.Q1‖ + 1) + 1) * ηQ := by
            nlinarith [norm_nonneg w.Q1, norm_nonneg y1, norm_nonneg z1]
        _ = ε / 6 := by simp only [ηQ]; field_simp
        _ < ε / 3 := by linarith
    have hR_eq :
        ⟪w.optControl (y1 : X) s tf τ, w.RTilde (w.optControl (z1 : X) s tf τ)⟫ =
        ⟪w.Pi1 τ tf (w.closedLoopEvol τ s tf y1),
          Bop (w.Pi1 τ tf (w.closedLoopEvol τ s tf z1))⟫ := by
      have hy_fb := w.optControl_eq_Pi1_feedback (y1 : X) hτ.1 (hτ.2.trans ht)
      have hz_fb := w.optControl_eq_Pi1_feedback (z1 : X) hτ.1 (hτ.2.trans ht)
      rw [hy_fb, hz_fb, ← w.closedLoopEvol_apply hτ.1 (hτ.2.trans ht) y1,
        ← w.closedLoopEvol_apply hτ.1 (hτ.2.trans ht) z1]
      simp only [map_neg, inner_neg_left, inner_neg_right, neg_neg, w.RTilde_RTildeInv_apply,
        Bop, ContinuousLinearMap.comp_apply]
      calc ⟪w.RTildeInv (sys.B1Tilde.adjoint (w.Pi1 τ tf (w.closedLoopEvol τ s tf y1))),
              sys.B1Tilde.adjoint (w.Pi1 τ tf (w.closedLoopEvol τ s tf z1))⟫
          = ⟪sys.B1Tilde.adjoint (w.Pi1 τ tf (w.closedLoopEvol τ s tf y1)),
              w.RTildeInv.adjoint
                (sys.B1Tilde.adjoint (w.Pi1 τ tf (w.closedLoopEvol τ s tf z1)))⟫ :=
            (ContinuousLinearMap.adjoint_inner_right w.RTildeInv _ _).symm
        _ = ⟪sys.B1Tilde.adjoint (w.Pi1 τ tf (w.closedLoopEvol τ s tf y1)),
              w.RTildeInv (sys.B1Tilde.adjoint (w.Pi1 τ tf (w.closedLoopEvol τ s tf z1)))⟫ := by
            rw [← ContinuousLinearMap.star_eq_adjoint, w.isSelfAdjoint_RTildeInv.star_eq]
        _ = ⟪w.Pi1 τ tf (w.closedLoopEvol τ s tf y1),
              sys.B1Tilde (w.RTildeInv
                (sys.B1Tilde.adjoint (w.Pi1 τ tf (w.closedLoopEvol τ s tf z1))))⟫ :=
            ContinuousLinearMap.adjoint_inner_left sys.B1Tilde _ _
    have hR_term :
        |⟪w.optControl (y1 : X) s tf τ, w.RTilde (w.optControl (z1 : X) s tf τ)⟫ -
          ⟪w.Pi1 r tf y1, Bop (w.Pi1 r tf z1)⟫| < ε / 3 := by
      rw [hR_eq]
      have hPy_tot : ‖w.Pi1 τ tf (w.closedLoopEvol τ s tf y1) - w.Pi1 r tf y1‖ < ηP := by
        have hsp : w.Pi1 τ tf (w.closedLoopEvol τ s tf y1) - w.Pi1 r tf y1 =
            w.Pi1 τ tf (w.closedLoopEvol τ s tf y1 - y1) + (w.Pi1 τ tf y1 - w.Pi1 r tf y1) := by
          rw [map_sub]; abel
        rw [hsp]
        have ha : ‖w.Pi1 τ tf (w.closedLoopEvol τ s tf y1 - y1)‖ < ηP / 2 := by
          calc ‖w.Pi1 τ tf (w.closedLoopEvol τ s tf y1 - y1)‖
              ≤ CP * ‖w.closedLoopEvol τ s tf y1 - y1‖ :=
                ((w.Pi1 τ tf).le_opNorm _).trans (mul_le_mul_of_nonneg_right hPτ (norm_nonneg _))
            _ ≤ (CP + 1) * ‖w.closedLoopEvol τ s tf y1 - y1‖ :=
                mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
            _ < (CP + 1) * (ηP / (2 * (CP + 1))) := mul_lt_mul_of_pos_left hPyU (by positivity)
            _ = ηP / 2 := by field_simp
        exact (norm_add_le _ _).trans_lt (by linarith)
      have hPz_tot : ‖w.Pi1 τ tf (w.closedLoopEvol τ s tf z1) - w.Pi1 r tf z1‖ < ηP := by
        have hsp : w.Pi1 τ tf (w.closedLoopEvol τ s tf z1) - w.Pi1 r tf z1 =
            w.Pi1 τ tf (w.closedLoopEvol τ s tf z1 - z1) + (w.Pi1 τ tf z1 - w.Pi1 r tf z1) := by
          rw [map_sub]; abel
        rw [hsp]
        have ha : ‖w.Pi1 τ tf (w.closedLoopEvol τ s tf z1 - z1)‖ < ηP / 2 := by
          calc ‖w.Pi1 τ tf (w.closedLoopEvol τ s tf z1 - z1)‖
              ≤ CP * ‖w.closedLoopEvol τ s tf z1 - z1‖ :=
                ((w.Pi1 τ tf).le_opNorm _).trans (mul_le_mul_of_nonneg_right hPτ (norm_nonneg _))
            _ ≤ (CP + 1) * ‖w.closedLoopEvol τ s tf z1 - z1‖ :=
                mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
            _ < (CP + 1) * (ηP / (2 * (CP + 1))) := mul_lt_mul_of_pos_left hPzU (by positivity)
            _ = ηP / 2 := by field_simp
        exact (norm_add_le _ _).trans_lt (by linarith)
      have hPz_bd : ‖w.Pi1 τ tf (w.closedLoopEvol τ s tf z1)‖ ≤ CP * (M * ‖z1‖) :=
        ((w.Pi1 τ tf).le_opNorm _).trans (mul_le_mul hPτ hUz (norm_nonneg _) hCP0)
      have hPr_bd : ‖w.Pi1 r tf y1‖ ≤ CP * ‖y1‖ :=
        ((w.Pi1 r tf).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hPi r hr) (norm_nonneg _))
      have hsp :
          ⟪w.Pi1 τ tf (w.closedLoopEvol τ s tf y1), Bop (w.Pi1 τ tf (w.closedLoopEvol τ s tf z1))⟫ -
            ⟪w.Pi1 r tf y1, Bop (w.Pi1 r tf z1)⟫ =
          ⟪w.Pi1 τ tf (w.closedLoopEvol τ s tf y1) - w.Pi1 r tf y1,
              Bop (w.Pi1 τ tf (w.closedLoopEvol τ s tf z1))⟫ +
            ⟪w.Pi1 r tf y1,
              Bop (w.Pi1 τ tf (w.closedLoopEvol τ s tf z1) - w.Pi1 r tf z1)⟫ := by
        simp only [inner_sub_left, inner_sub_right, map_sub]; ring
      rw [hsp]
      have ha :
          |⟪w.Pi1 τ tf (w.closedLoopEvol τ s tf y1) - w.Pi1 r tf y1,
              Bop (w.Pi1 τ tf (w.closedLoopEvol τ s tf z1))⟫| ≤
          ηP * (‖Bop‖ * (CP * (M * ‖z1‖))) := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        refine mul_le_mul hPy_tot.le ((Bop.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left hPz_bd (norm_nonneg _))) (norm_nonneg _) (by positivity)
      have hb :
          |⟪w.Pi1 r tf y1, Bop (w.Pi1 τ tf (w.closedLoopEvol τ s tf z1) - w.Pi1 r tf z1)⟫| ≤
          (CP * ‖y1‖) * (‖Bop‖ * ηP) := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        refine mul_le_mul hPr_bd ((Bop.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left hPz_tot.le (norm_nonneg _))) (norm_nonneg _) (by positivity)
      have hden_P : 0 < ‖Bop‖ * (CP * (M * ‖z1‖ + ‖y1‖) + 1) + 1 := by positivity
      calc |⟪w.Pi1 τ tf (w.closedLoopEvol τ s tf y1) - w.Pi1 r tf y1,
                Bop (w.Pi1 τ tf (w.closedLoopEvol τ s tf z1))⟫ +
              ⟪w.Pi1 r tf y1,
                Bop (w.Pi1 τ tf (w.closedLoopEvol τ s tf z1) - w.Pi1 r tf z1)⟫|
          ≤ _ := abs_add_le _ _
        _ ≤ ηP * (‖Bop‖ * (CP * (M * ‖z1‖))) + (CP * ‖y1‖) * (‖Bop‖ * ηP) := add_le_add ha hb
        _ < (‖Bop‖ * (CP * (M * ‖z1‖ + ‖y1‖) + 1) + 1) * ηP := by
            nlinarith [norm_nonneg Bop]
        _ = ε / 6 := by simp only [ηP]; field_simp
        _ < ε / 3 := by linarith
    have hsp_all :
        (⟪w.closedLoopEvol τ s tf y1, w.Q1 (w.closedLoopEvol τ s tf z1)⟫ +
            ⟪w.optControl (y1 : X) s tf τ, w.RTilde (w.optControl (z1 : X) s tf τ)⟫) -
          (⟪y1, w.Q1 z1⟫ + ⟪w.Pi1 r tf y1, Bop (w.Pi1 r tf z1)⟫) =
        (⟪w.closedLoopEvol τ s tf y1, w.Q1 (w.closedLoopEvol τ s tf z1)⟫ - ⟪y1, w.Q1 z1⟫) +
          (⟪w.optControl (y1 : X) s tf τ, w.RTilde (w.optControl (z1 : X) s tf τ)⟫ -
            ⟪w.Pi1 r tf y1, Bop (w.Pi1 r tf z1)⟫) := by ring
    rw [hsp_all]
    exact ((abs_add_le _ _).trans (add_le_add hQ_term.le hR_term.le)).trans (by linarith)
  have hcont_int : ContinuousOn
      (fun τ ↦ ⟪w.closedLoopEvol τ s tf y1, w.Q1 (w.closedLoopEvol τ s tf z1)⟫ +
        ⟪w.optControl (y1 : X) s tf τ, w.RTilde (w.optControl (z1 : X) s tf τ)⟫) (Icc s t) :=
    (((w.continuousOn_closedLoopEvol_fst (hst.le.trans ht) y1).mono
        (Icc_subset_Icc_right ht)).inner
      (w.Q1.continuous.comp_continuousOn
        ((w.continuousOn_closedLoopEvol_fst (hst.le.trans ht) z1).mono
          (Icc_subset_Icc_right ht)))).add
      (((w.continuousOn_optControl (y1 : X) (hst.le.trans ht)).mono (Icc_subset_Icc_right ht)).inner
        (w.RTilde.continuous.comp_continuousOn
          ((w.continuousOn_optControl (z1 : X) (hst.le.trans ht)).mono
            (Icc_subset_Icc_right ht))))
  have hdiff_int :
      (t - s)⁻¹ * (∫ τ in s..t,
        (⟪w.closedLoopEvol τ s tf y1, w.Q1 (w.closedLoopEvol τ s tf z1)⟫ +
          ⟪w.optControl (y1 : X) s tf τ, w.RTilde (w.optControl (z1 : X) s tf τ)⟫)) -
        (⟪y1, w.Q1 z1⟫ + ⟪w.Pi1 r tf y1, Bop (w.Pi1 r tf z1)⟫) =
      (t - s)⁻¹ * ∫ τ in s..t,
        ((⟪w.closedLoopEvol τ s tf y1, w.Q1 (w.closedLoopEvol τ s tf z1)⟫ +
            ⟪w.optControl (y1 : X) s tf τ, w.RTilde (w.optControl (z1 : X) s tf τ)⟫) -
          (⟪y1, w.Q1 z1⟫ + ⟪w.Pi1 r tf y1, Bop (w.Pi1 r tf z1)⟫)) := by
    rw [intervalIntegral.integral_sub ((uIcc_of_le hst.le ▸ hcont_int).intervalIntegrable)
        intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, mul_sub]
    field_simp
  change ‖(t - s)⁻¹ * (∫ τ in s..t,
      (⟪w.closedLoopEvol τ s tf y1, w.Q1 (w.closedLoopEvol τ s tf z1)⟫ +
        ⟪w.optControl (y1 : X) s tf τ, w.RTilde (w.optControl (z1 : X) s tf τ)⟫)) -
      (⟪y1, w.Q1 z1⟫ + ⟪w.Pi1 r tf y1, Bop (w.Pi1 r tf z1)⟫)‖ < ε
  rw [hdiff_int, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hts_pos)]
  have hnorm_le :
      |∫ τ in s..t,
        ((⟪w.closedLoopEvol τ s tf y1, w.Q1 (w.closedLoopEvol τ s tf z1)⟫ +
            ⟪w.optControl (y1 : X) s tf τ, w.RTilde (w.optControl (z1 : X) s tf τ)⟫) -
          (⟪y1, w.Q1 z1⟫ + ⟪w.Pi1 r tf y1, Bop (w.Pi1 r tf z1)⟫))| ≤
      (t - s) * (2 * ε / 3) := by
    calc |∫ τ in s..t,
            ((⟪w.closedLoopEvol τ s tf y1, w.Q1 (w.closedLoopEvol τ s tf z1)⟫ +
                ⟪w.optControl (y1 : X) s tf τ, w.RTilde (w.optControl (z1 : X) s tf τ)⟫) -
              (⟪y1, w.Q1 z1⟫ + ⟪w.Pi1 r tf y1, Bop (w.Pi1 r tf z1)⟫))|
        ≤ ∫ τ in s..t,
            |(⟪w.closedLoopEvol τ s tf y1, w.Q1 (w.closedLoopEvol τ s tf z1)⟫ +
                ⟪w.optControl (y1 : X) s tf τ, w.RTilde (w.optControl (z1 : X) s tf τ)⟫) -
              (⟪y1, w.Q1 z1⟫ + ⟪w.Pi1 r tf y1, Bop (w.Pi1 r tf z1)⟫)| :=
          intervalIntegral.abs_integral_le_integral_abs hst.le
      _ ≤ ∫ _ in s..t, 2 * ε / 3 := by
          refine intervalIntegral.integral_mono_on hst.le
            (((uIcc_of_le hst.le ▸ hcont_int).sub continuousOn_const).norm.intervalIntegrable)
            intervalIntegrable_const fun τ hτ ↦ hpt τ hτ
      _ = (t - s) * (2 * ε / 3) := by rw [intervalIntegral.integral_const, smul_eq_mul]
  calc (t - s)⁻¹ * |∫ τ in s..t, _|
      ≤ (t - s)⁻¹ * ((t - s) * (2 * ε / 3)) := mul_le_mul_of_nonneg_left hnorm_le (by positivity)
    _ = 2 * ε / 3 := by field_simp
    _ < ε := by linarith

/-- Helper estimate for `(t - s)⁻¹ * ⟪U(t, s) a₁ - a₁, Π₁(t) (U(t, s) b₁)⟫` around `r`. -/
private lemma eventually_norm_inv_mul_inner_closedLoopEvol_sub_lt (w : QuadraticWeights sys)
    {t0 tf : ℝ} (ht0 : t0 ≤ tf) {r : ℝ} (hr : r ∈ Icc t0 tf)
    {a1 : sys.X1} (ha1 : a1 ∈ sys.T.domain) (b1 : sys.X1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℝ,
      t0 ≤ s → s < t → t ≤ tf → r ∈ Icc s t → t - s < δ →
      |(t - s)⁻¹ * ⟪w.closedLoopEvol t s tf a1 - a1, w.Pi1 t tf (w.closedLoopEvol t s tf b1)⟫ -
        ⟪sys.T.generator ⟨a1, sys.T.generator_domain.symm ▸ ha1⟩ -
            sys.B1Tilde (w.RTildeInv (sys.B1Tilde.adjoint (w.Pi1 r tf a1))),
          w.Pi1 r tf b1⟫| < ε := by
  obtain ⟨M, hM0, hM⟩ := w.exists_optState1_bound ht0
  obtain ⟨CP, hCP0, hPi⟩ := w.exists_Pi1_bound ht0
  let Bop : sys.X1 →L[ℝ] sys.X1 := sys.B1Tilde.comp (w.RTildeInv.comp sys.B1Tilde.adjoint)
  let va : sys.X1 := sys.T.generator ⟨a1, sys.T.generator_domain.symm ▸ ha1⟩ - Bop (w.Pi1 r tf a1)
  obtain ⟨δa, hδa, ha_dq⟩ := w.eventually_norm_inv_smul_closedLoopEvol_sub_lt ht0 hr ha1
    (ε := ε / (3 * (CP * M * ‖b1‖ + 1))) (by positivity)
  obtain ⟨δb, hδb, hb_sm⟩ := w.eventually_norm_closedLoopEvol_sub_lt ht0 b1
    (ε := ε / (3 * (CP * (‖va‖ + 1) + 1))) (by positivity)
  have hcb := (w.continuousOn_Pi1_apply ht0 b1 r hr).tendsto
  obtain ⟨δP, hδP, hP_d⟩ := Metric.tendsto_nhdsWithin_nhds.mp hcb
    (ε / (3 * (‖va‖ + 1))) (by positivity)
  let δ := min δa (min δb δP)
  have hδ : 0 < δ := lt_min hδa (lt_min hδb hδP)
  refine ⟨δ, hδ, fun s t hs hst ht hrs hts ↦ ?_⟩
  rw [← real_inner_smul_left]
  let u := w.closedLoopEvol t s tf
  have hsp :
      ⟪(t - s)⁻¹ • (u a1 - a1), w.Pi1 t tf (u b1)⟫ - ⟪va, w.Pi1 r tf b1⟫ =
      ⟪(t - s)⁻¹ • (u a1 - a1) - va, w.Pi1 t tf (u b1)⟫ +
        ⟪va, w.Pi1 t tf (u b1 - b1)⟫ +
        ⟪va, w.Pi1 t tf b1 - w.Pi1 r tf b1⟫ := by
    simp only [inner_sub_left, inner_sub_right, map_sub]; ring
  change |⟪(t - s)⁻¹ • (u a1 - a1), w.Pi1 t tf (u b1)⟫ - ⟪va, w.Pi1 r tf b1⟫| < ε
  rw [hsp]
  have hPt : ‖w.Pi1 t tf‖ ≤ CP := hPi t ⟨hs.trans hst.le, ht⟩
  have hUb : ‖u b1‖ ≤ M * ‖b1‖ := by
    change ‖w.closedLoopEvol t s tf b1‖ ≤ M * ‖b1‖
    rw [w.closedLoopEvol_apply hst.le ht b1]
    exact hM s ⟨hs, hst.le.trans ht⟩ t ⟨hst.le, ht⟩ b1
  have hPtUb : ‖w.Pi1 t tf (u b1)‖ ≤ CP * (M * ‖b1‖) :=
    ((w.Pi1 t tf).le_opNorm _).trans (mul_le_mul hPt hUb (norm_nonneg _) hCP0)
  have hdqa := ha_dq s t hs hst ht hrs (by linarith [min_le_left δa (min δb δP)])
  have ht1 : |⟪(t - s)⁻¹ • (u a1 - a1) - va, w.Pi1 t tf (u b1)⟫| < ε / 3 := by
    calc |⟪(t - s)⁻¹ • (u a1 - a1) - va, w.Pi1 t tf (u b1)⟫|
        ≤ ‖(t - s)⁻¹ • (u a1 - a1) - va‖ * ‖w.Pi1 t tf (u b1)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖(t - s)⁻¹ • (u a1 - a1) - va‖ * (CP * M * ‖b1‖ + 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          linarith [show CP * (M * ‖b1‖) = CP * M * ‖b1‖ by ring]
      _ < (ε / (3 * (CP * M * ‖b1‖ + 1))) * (CP * M * ‖b1‖ + 1) :=
          mul_lt_mul_of_pos_right hdqa (by positivity)
      _ = ε / 3 := by field_simp
  have hsm_b := hb_sm s t t hs hst.le le_rfl ht
    (by linarith [min_le_right δa (min δb δP), min_le_left δb δP])
  have ht2 : |⟪va, w.Pi1 t tf (u b1 - b1)⟫| < ε / 3 := by
    calc |⟪va, w.Pi1 t tf (u b1 - b1)⟫|
        ≤ ‖va‖ * (CP * ‖u b1 - b1‖) :=
          (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
            (((w.Pi1 t tf).le_opNorm _).trans (mul_le_mul_of_nonneg_right hPt (norm_nonneg _)))
            (norm_nonneg _))
      _ ≤ (CP * (‖va‖ + 1) + 1) * ‖u b1 - b1‖ := by
          have : ‖va‖ * (CP * ‖u b1 - b1‖) = (CP * ‖va‖) * ‖u b1 - b1‖ := by ring
          rw [this]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          nlinarith
      _ < (CP * (‖va‖ + 1) + 1) * (ε / (3 * (CP * (‖va‖ + 1) + 1))) :=
          mul_lt_mul_of_pos_left hsm_b (by positivity)
      _ = ε / 3 := by field_simp
  have ht3 : |⟪va, w.Pi1 t tf b1 - w.Pi1 r tf b1⟫| < ε / 3 := by
    have hd : dist t r < δP := by
      rw [Real.dist_eq, abs_lt]
      have h1 : t - s < δP := by linarith [min_le_right δa (min δb δP), min_le_right δb δP]
      constructor <;> linarith [hrs.1, hrs.2]
    have hval := hP_d ⟨hs.trans hst.le, ht⟩ hd
    rw [dist_eq_norm] at hval
    calc |⟪va, w.Pi1 t tf b1 - w.Pi1 r tf b1⟫|
        ≤ ‖va‖ * ‖w.Pi1 t tf b1 - w.Pi1 r tf b1‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖va‖ + 1) * ‖w.Pi1 t tf b1 - w.Pi1 r tf b1‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (‖va‖ + 1) * (ε / (3 * (‖va‖ + 1))) :=
          mul_lt_mul_of_pos_left hval (by positivity)
      _ = ε / 3 := by field_simp
  have htri := abs_add_three
    ⟪(t - s)⁻¹ • (u a1 - a1) - va, w.Pi1 t tf (u b1)⟫
    ⟪va, w.Pi1 t tf (u b1 - b1)⟫
    ⟪va, w.Pi1 t tf b1 - w.Pi1 r tf b1⟫
  linarith

/-- Symmetric helper estimate for `(t - s)⁻¹ * ⟪a₁, Π₁(t) (U(t, s) b₁ - b₁)⟫` around `r`. -/
private lemma eventually_norm_inv_mul_inner_self_closedLoopEvol_sub_lt (w : QuadraticWeights sys)
    {t0 tf : ℝ} (ht0 : t0 ≤ tf) {r : ℝ} (hr : r ∈ Icc t0 tf)
    (a1 : sys.X1) {b1 : sys.X1} (hb1 : b1 ∈ sys.T.domain) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℝ,
      t0 ≤ s → s < t → t ≤ tf → r ∈ Icc s t → t - s < δ →
      |(t - s)⁻¹ * ⟪a1, w.Pi1 t tf (w.closedLoopEvol t s tf b1 - b1)⟫ -
        ⟪w.Pi1 r tf a1,
          sys.T.generator ⟨b1, sys.T.generator_domain.symm ▸ hb1⟩ -
            sys.B1Tilde (w.RTildeInv (sys.B1Tilde.adjoint (w.Pi1 r tf b1)))⟫| < ε := by
  obtain ⟨CP, hCP0, hPi⟩ := w.exists_Pi1_bound ht0
  let Bop : sys.X1 →L[ℝ] sys.X1 := sys.B1Tilde.comp (w.RTildeInv.comp sys.B1Tilde.adjoint)
  let vb : sys.X1 := sys.T.generator ⟨b1, sys.T.generator_domain.symm ▸ hb1⟩ - Bop (w.Pi1 r tf b1)
  obtain ⟨δb, hδb, hb_dq⟩ := w.eventually_norm_inv_smul_closedLoopEvol_sub_lt ht0 hr hb1
    (ε := ε / (2 * (CP * ‖a1‖ + 1))) (by positivity)
  have hca := (w.continuousOn_Pi1_apply ht0 a1 r hr).tendsto
  obtain ⟨δP, hδP, hP_d⟩ := Metric.tendsto_nhdsWithin_nhds.mp hca
    (ε / (2 * (‖vb‖ + 1))) (by positivity)
  let δ := min δb δP
  refine ⟨δ, lt_min hδb hδP, fun s t hs hst ht hrs hts ↦ ?_⟩
  have hts_pos : 0 < t - s := sub_pos.mpr hst
  have hself_t := w.isSelfAdjoint_Pi1 ht
  have hsym : ⟪a1, w.Pi1 t tf (w.closedLoopEvol t s tf b1 - b1)⟫ =
      ⟪w.Pi1 t tf a1, w.closedLoopEvol t s tf b1 - b1⟫ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hself_t a1 _).symm
  rw [hsym, ← inner_smul_right]
  have hsp :
      ⟪w.Pi1 t tf a1, (t - s)⁻¹ • (w.closedLoopEvol t s tf b1 - b1)⟫ - ⟪w.Pi1 r tf a1, vb⟫ =
      ⟪w.Pi1 t tf a1, (t - s)⁻¹ • (w.closedLoopEvol t s tf b1 - b1) - vb⟫ +
        ⟪w.Pi1 t tf a1 - w.Pi1 r tf a1, vb⟫ := by
    simp only [inner_sub_left, inner_sub_right]; ring
  change |⟪w.Pi1 t tf a1, (t - s)⁻¹ • (w.closedLoopEvol t s tf b1 - b1)⟫ -
      ⟪w.Pi1 r tf a1, vb⟫| < ε
  rw [hsp]
  have hPt : ‖w.Pi1 t tf‖ ≤ CP := hPi t ⟨hs.trans hst.le, ht⟩
  have hPa : ‖w.Pi1 t tf a1‖ ≤ CP * ‖a1‖ :=
    ((w.Pi1 t tf).le_opNorm _).trans (mul_le_mul_of_nonneg_right hPt (norm_nonneg _))
  have hdqb := hb_dq s t hs hst ht hrs (by linarith [min_le_left δb δP])
  have ht1 : |⟪w.Pi1 t tf a1, (t - s)⁻¹ • (w.closedLoopEvol t s tf b1 - b1) - vb⟫| < ε / 2 := by
    calc |⟪w.Pi1 t tf a1, (t - s)⁻¹ • (w.closedLoopEvol t s tf b1 - b1) - vb⟫|
        ≤ ‖w.Pi1 t tf a1‖ * ‖(t - s)⁻¹ • (w.closedLoopEvol t s tf b1 - b1) - vb‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (CP * ‖a1‖ + 1) * ‖(t - s)⁻¹ • (w.closedLoopEvol t s tf b1 - b1) - vb‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (CP * ‖a1‖ + 1) * (ε / (2 * (CP * ‖a1‖ + 1))) :=
          mul_lt_mul_of_pos_left hdqb (by positivity)
      _ = ε / 2 := by field_simp
  have ht2 : |⟪w.Pi1 t tf a1 - w.Pi1 r tf a1, vb⟫| < ε / 2 := by
    have hd : dist t r < δP := by
      rw [Real.dist_eq, abs_lt]
      have h1 : t - s < δP := by linarith [min_le_right δb δP]
      constructor <;> linarith [hrs.1, hrs.2]
    have hval := hP_d ⟨hs.trans hst.le, ht⟩ hd
    rw [dist_eq_norm] at hval
    calc |⟪w.Pi1 t tf a1 - w.Pi1 r tf a1, vb⟫|
        ≤ ‖w.Pi1 t tf a1 - w.Pi1 r tf a1‖ * ‖vb‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖w.Pi1 t tf a1 - w.Pi1 r tf a1‖ * (‖vb‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < (ε / (2 * (‖vb‖ + 1))) * (‖vb‖ + 1) :=
          mul_lt_mul_of_pos_right hval (by positivity)
      _ = ε / 2 := by field_simp
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- **Lemma 4.5 (Weak differential Riccati equation on `X₁`, equation (4.17))**:
For every `y₁, z₁ ∈ D(T.generator)` (equivalently `y₁, z₁ ∈ D(A₁)`) and every `r ∈ [t₀, t_f]`
(with `t₀ < t_f`), the scalar function `t ↦ ⟨y₁, Π₁(t) z₁⟩_{X₁}` is differentiable within
`[t₀, t_f]` at `r` with derivative
$$\frac{d}{dt}\langle y_1, \Pi_1(t) z_1\rangle\big|_{t=r}
  = -\langle y_1, \Pi_1(r) \tilde{A}_1 z_1\rangle - \langle \tilde{A}_1 y_1, \Pi_1(r) z_1\rangle
    + \langle \Pi_1(r) y_1, \tilde{B}_1 \tilde{R}^{-1} \tilde{B}_1^\dagger \Pi_1(r) z_1\rangle
    - \langle y_1, Q_1 z_1\rangle.$$ -/
theorem Pi1_hasDerivWithinAt_dre (w : QuadraticWeights sys) {t0 tf : ℝ} (ht0 : t0 < tf)
    {y1 z1 : sys.X1} (hy1 : y1 ∈ sys.T.domain) (hz1 : z1 ∈ sys.T.domain)
    {r : ℝ} (hr : r ∈ Icc t0 tf) :
    HasDerivWithinAt (fun t ↦ ⟪y1, w.Pi1 t tf z1⟫)
      (-⟪y1, w.Pi1 r tf (sys.T.generator ⟨z1, sys.T.generator_domain.symm ▸ hz1⟩)⟫
       - ⟪sys.T.generator ⟨y1, sys.T.generator_domain.symm ▸ hy1⟩, w.Pi1 r tf z1⟫
       + ⟪w.Pi1 r tf y1,
           sys.B1Tilde (w.RTildeInv (sys.B1Tilde.adjoint (w.Pi1 r tf z1)))⟫
       - ⟪y1, w.Q1 z1⟫)
      (Icc t0 tf) r := by
  let Ay1 : sys.X1 := sys.T.generator ⟨y1, sys.T.generator_domain.symm ▸ hy1⟩
  let Az1 : sys.X1 := sys.T.generator ⟨z1, sys.T.generator_domain.symm ▸ hz1⟩
  let Bop : sys.X1 →L[ℝ] sys.X1 := sys.B1Tilde.comp (w.RTildeInv.comp sys.B1Tilde.adjoint)
  let L : ℝ := -⟪y1, w.Pi1 r tf Az1⟫ - ⟪Ay1, w.Pi1 r tf z1⟫ +
    ⟪w.Pi1 r tf y1, Bop (w.Pi1 r tf z1)⟫ - ⟪y1, w.Q1 z1⟫
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ1, hδ1, h1_d⟩ :=
    w.eventually_norm_inv_mul_inner_closedLoopEvol_sub_lt ht0.le hr hy1 z1 (ε := ε / 3)
      (by positivity)
  obtain ⟨δ2, hδ2, h2_d⟩ :=
    w.eventually_norm_inv_mul_inner_self_closedLoopEvol_sub_lt ht0.le hr y1 hz1 (ε := ε / 3)
      (by positivity)
  obtain ⟨δ3, hδ3, h3_d⟩ :=
    w.eventually_norm_inv_mul_integral_cost_sub_lt ht0.le hr y1 z1 (ε := ε / 3) (by positivity)
  let δ := min δ1 (min δ2 δ3)
  refine ⟨δ, lt_min hδ1 (lt_min hδ2 hδ3), fun x hx hxd ↦ ?_⟩
  rw [Real.dist_eq] at hxd ⊢
  have hpair_eq : ∀ s t : ℝ, t0 ≤ s → s < t → t ≤ tf → r ∈ Icc s t → t - s < δ →
      |(t - s)⁻¹ * (⟪y1, w.Pi1 t tf z1⟫ - ⟪y1, w.Pi1 s tf z1⟫) - L| < ε := by
    intro s t hs hst ht hrs hts
    have hbell := w.inner_Pi1_sub_inner_closedLoopEvol_eq hst.le ht y1 z1
    let uy : sys.X1 := w.closedLoopEvol t s tf y1
    let uz : sys.X1 := w.closedLoopEvol t s tf z1
    have hsplit_num :
        ⟪y1, w.Pi1 t tf z1⟫ - ⟪y1, w.Pi1 s tf z1⟫ =
        -(⟪uy - y1, w.Pi1 t tf uz⟫ + ⟪y1, w.Pi1 t tf (uz - z1)⟫) -
          ∫ τ in s..t,
            (⟪w.closedLoopEvol τ s tf y1, w.Q1 (w.closedLoopEvol τ s tf z1)⟫ +
              ⟪w.optControl (y1 : X) s tf τ, w.RTilde (w.optControl (z1 : X) s tf τ)⟫) := by
      have hid1 : ⟪uy, w.Pi1 t tf uz⟫ - ⟪y1, w.Pi1 t tf z1⟫ =
          ⟪uy - y1, w.Pi1 t tf uz⟫ + ⟪y1, w.Pi1 t tf (uz - z1)⟫ := by
        simp only [inner_sub_left, inner_sub_right, map_sub]; ring
      linarith
    have hL_eq : L =
        -(⟪Ay1 - Bop (w.Pi1 r tf y1), w.Pi1 r tf z1⟫ +
          ⟪w.Pi1 r tf y1, Az1 - Bop (w.Pi1 r tf z1)⟫) -
          (⟪y1, w.Q1 z1⟫ + ⟪w.Pi1 r tf y1, Bop (w.Pi1 r tf z1)⟫) := by
      have hself_r := w.isSelfAdjoint_Pi1 hr.2
      have hsym : ⟪w.Pi1 r tf y1, Az1⟫ = ⟪y1, w.Pi1 r tf Az1⟫ :=
        ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hself_r y1 Az1
      have hsym_B : ⟪Bop (w.Pi1 r tf y1), w.Pi1 r tf z1⟫ =
          ⟪w.Pi1 r tf y1, Bop (w.Pi1 r tf z1)⟫ := by
        simp only [Bop, ContinuousLinearMap.comp_apply]
        rw [← ContinuousLinearMap.adjoint_inner_right sys.B1Tilde,
          ← ContinuousLinearMap.adjoint_inner_left sys.B1Tilde,
          ← ContinuousLinearMap.adjoint_inner_right w.RTildeInv,
          ← ContinuousLinearMap.star_eq_adjoint, w.isSelfAdjoint_RTildeInv.star_eq]
      simp only [inner_sub_left, inner_sub_right, L]
      linarith
    have hdiff_quot :
        (t - s)⁻¹ * (⟪y1, w.Pi1 t tf z1⟫ - ⟪y1, w.Pi1 s tf z1⟫) - L =
        -((t - s)⁻¹ * ⟪uy - y1, w.Pi1 t tf uz⟫ - ⟪Ay1 - Bop (w.Pi1 r tf y1), w.Pi1 r tf z1⟫) -
          ((t - s)⁻¹ * ⟪y1, w.Pi1 t tf (uz - z1)⟫ -
            ⟪w.Pi1 r tf y1, Az1 - Bop (w.Pi1 r tf z1)⟫) -
          ((t - s)⁻¹ * (∫ τ in s..t,
              (⟪w.closedLoopEvol τ s tf y1, w.Q1 (w.closedLoopEvol τ s tf z1)⟫ +
                ⟪w.optControl (y1 : X) s tf τ, w.RTilde (w.optControl (z1 : X) s tf τ)⟫)) -
            (⟪y1, w.Q1 z1⟫ + ⟪w.Pi1 r tf y1, Bop (w.Pi1 r tf z1)⟫)) := by
      rw [hsplit_num, hL_eq]
      ring
    have he1 :
        |(t - s)⁻¹ * ⟪uy - y1, w.Pi1 t tf uz⟫ -
          ⟪Ay1 - Bop (w.Pi1 r tf y1), w.Pi1 r tf z1⟫| < ε / 3 :=
      h1_d s t hs hst ht hrs (by linarith [min_le_left δ1 (min δ2 δ3)])
    have he2 :
        |(t - s)⁻¹ * ⟪y1, w.Pi1 t tf (uz - z1)⟫ -
          ⟪w.Pi1 r tf y1, Az1 - Bop (w.Pi1 r tf z1)⟫| < ε / 3 :=
      h2_d s t hs hst ht hrs
        (by linarith [min_le_right δ1 (min δ2 δ3), min_le_left δ2 δ3])
    have he3 :
        |(t - s)⁻¹ * (∫ τ in s..t,
            (⟪w.closedLoopEvol τ s tf y1, w.Q1 (w.closedLoopEvol τ s tf z1)⟫ +
              ⟪w.optControl (y1 : X) s tf τ, w.RTilde (w.optControl (z1 : X) s tf τ)⟫)) -
          (⟪y1, w.Q1 z1⟫ + ⟪w.Pi1 r tf y1, Bop (w.Pi1 r tf z1)⟫)| < ε / 3 := by
      have h3' := h3_d s t hs hst ht hrs
        (by linarith [min_le_right δ1 (min δ2 δ3), min_le_right δ2 δ3])
      rwa [Real.norm_eq_abs] at h3'
    rw [hdiff_quot]
    have htri := abs_sub_le
      (-((t - s)⁻¹ * ⟪uy - y1, w.Pi1 t tf uz⟫ - ⟪Ay1 - Bop (w.Pi1 r tf y1), w.Pi1 r tf z1⟫) -
        ((t - s)⁻¹ * ⟪y1, w.Pi1 t tf (uz - z1)⟫ - ⟪w.Pi1 r tf y1, Az1 - Bop (w.Pi1 r tf z1)⟫))
      0
      ((t - s)⁻¹ * (∫ τ in s..t,
          (⟪w.closedLoopEvol τ s tf y1, w.Q1 (w.closedLoopEvol τ s tf z1)⟫ +
            ⟪w.optControl (y1 : X) s tf τ, w.RTilde (w.optControl (z1 : X) s tf τ)⟫)) -
        (⟪y1, w.Q1 z1⟫ + ⟪w.Pi1 r tf y1, Bop (w.Pi1 r tf z1)⟫))
    have htri2 := abs_sub_le
      (-((t - s)⁻¹ * ⟪uy - y1, w.Pi1 t tf uz⟫ - ⟪Ay1 - Bop (w.Pi1 r tf y1), w.Pi1 r tf z1⟫))
      0
      ((t - s)⁻¹ * ⟪y1, w.Pi1 t tf (uz - z1)⟫ - ⟪w.Pi1 r tf y1, Az1 - Bop (w.Pi1 r tf z1)⟫)
    simp only [sub_zero, zero_sub, abs_neg] at htri htri2
    linarith
  rcases lt_trichotomy x r with hxr | rfl | hrx
  · have hslope : slope (fun t ↦ ⟪y1, w.Pi1 t tf z1⟫) r x =
        (r - x)⁻¹ * (⟪y1, w.Pi1 r tf z1⟫ - ⟪y1, w.Pi1 x tf z1⟫) := by
      rw [slope_def_field]
      have hne : x - r ≠ 0 := sub_ne_zero.mpr hxr.ne
      have hne2 : r - x ≠ 0 := sub_ne_zero.mpr hxr.ne'
      field_simp
      ring
    rw [hslope]
    exact hpair_eq x r hx.1.1 hxr hr.2 ⟨hxr.le, le_rfl⟩ (by linarith [(abs_lt.mp hxd).1])
  · exact absurd rfl hx.2
  · have hslope : slope (fun t ↦ ⟪y1, w.Pi1 t tf z1⟫) r x =
        (x - r)⁻¹ * (⟪y1, w.Pi1 x tf z1⟫ - ⟪y1, w.Pi1 r tf z1⟫) := by
      rw [slope_def_field, div_eq_inv_mul]
    rw [hslope]
    exact hpair_eq r x hr.1 hrx hx.1.2 ⟨le_rfl, hrx.le⟩ (by linarith [(abs_lt.mp hxd).2])

/-- **Strong DRE (Lemma 4.5)**:
When `Π₁(r) z₁ ∈ D(TAdj.generator)` (i.e., `Π₁(r) z₁ ∈ D(A₁*)`), the weak DRE derivative at `r`
writes `⟨T.generator y₁, Π₁(r) z₁⟩ = ⟨y₁, TAdj.generator (Π₁(r) z₁)⟩` (equation (4.17)). -/
theorem Pi1_hasDerivWithinAt_dre_strong (w : QuadraticWeights sys) {t0 tf : ℝ} (ht0 : t0 < tf)
    {y1 z1 : sys.X1} (hy1 : y1 ∈ sys.T.domain) (hz1 : z1 ∈ sys.T.domain)
    {r : ℝ} (hr : r ∈ Icc t0 tf) (hPi_dom : w.Pi1 r tf z1 ∈ sys.TAdj.domain) :
    HasDerivWithinAt (fun t ↦ ⟪y1, w.Pi1 t tf z1⟫)
      (-⟪y1, w.Pi1 r tf (sys.T.generator ⟨z1, sys.T.generator_domain.symm ▸ hz1⟩)⟫
       - ⟪y1, sys.TAdj.generator ⟨w.Pi1 r tf z1, sys.TAdj.generator_domain.symm ▸ hPi_dom⟩⟫
       + ⟪y1, w.Pi1 r tf
           (sys.B1Tilde (w.RTildeInv (sys.B1Tilde.adjoint (w.Pi1 r tf z1))))⟫
       - ⟪y1, w.Q1 z1⟫)
      (Icc t0 tf) r := by
  have hd := w.Pi1_hasDerivWithinAt_dre ht0 hy1 hz1 hr
  have h1 :
      ⟪sys.T.generator ⟨y1, sys.T.generator_domain.symm ▸ hy1⟩, w.Pi1 r tf z1⟫ =
      ⟪y1, sys.TAdj.generator ⟨w.Pi1 r tf z1, sys.TAdj.generator_domain.symm ▸ hPi_dom⟩⟫ :=
    sys.T.hilbertAdjoint_generator_inner hy1 hPi_dom
  have h2 :
      ⟪w.Pi1 r tf y1, sys.B1Tilde (w.RTildeInv (sys.B1Tilde.adjoint (w.Pi1 r tf z1)))⟫ =
      ⟪y1, w.Pi1 r tf (sys.B1Tilde (w.RTildeInv (sys.B1Tilde.adjoint (w.Pi1 r tf z1))))⟫ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (w.isSelfAdjoint_Pi1 hr.2) y1 _
  simpa only [h1, h2] using hd

/-- Solution predicate for the **weak/bilinear standard Differential Riccati Equation** on `X₁`
over `[t₀, t_f]` (Lemma 4.5, equations (4.17)–(4.18)):
`P : ℝ → X₁ →L[ℝ] X₁` is strongly continuous and self-adjoint on `[t₀, t_f]`,
satisfies `P(t_f) = G₁`, and for all `y₁, z₁ ∈ D(T.generator)` (`= D(A₁)`),
`t ↦ ⟨y₁, P(t) z₁⟩_{X₁}` has derivative within `[t₀, t_f]` equal to the Riccati RHS. -/
def IsWeakDRE (w : QuadraticWeights sys) (P : ℝ → sys.X1 →L[ℝ] sys.X1) (t0 tf : ℝ) : Prop :=
  t0 < tf ∧
  (∀ x1 : sys.X1, ContinuousOn (fun t ↦ P t x1) (Icc t0 tf)) ∧
  (∀ t ∈ Icc t0 tf, IsSelfAdjoint (P t)) ∧
  P tf = w.G1 ∧
  (∀ {y1 z1 : sys.X1} (hy1 : y1 ∈ sys.T.domain) (hz1 : z1 ∈ sys.T.domain) {r : ℝ},
    r ∈ Icc t0 tf →
    HasDerivWithinAt (fun t ↦ ⟪y1, P t z1⟫)
      (-⟪y1, P r (sys.T.generator ⟨z1, sys.T.generator_domain.symm ▸ hz1⟩)⟫
       - ⟪sys.T.generator ⟨y1, sys.T.generator_domain.symm ▸ hy1⟩, P r z1⟫
       + ⟪P r y1,
           sys.B1Tilde (w.RTildeInv (sys.B1Tilde.adjoint (P r z1)))⟫
       - ⟪y1, w.Q1 z1⟫)
      (Icc t0 tf) r)

theorem isWeakDRE_iff (w : QuadraticWeights sys) (P : ℝ → sys.X1 →L[ℝ] sys.X1) (t0 tf : ℝ) :
    w.IsWeakDRE P t0 tf ↔
      t0 < tf ∧
      (∀ x1 : sys.X1, ContinuousOn (fun t ↦ P t x1) (Icc t0 tf)) ∧
      (∀ t ∈ Icc t0 tf, IsSelfAdjoint (P t)) ∧
      P tf = w.G1 ∧
      (∀ {y1 z1 : sys.X1} (hy1 : y1 ∈ sys.T.domain) (hz1 : z1 ∈ sys.T.domain) {r : ℝ},
        r ∈ Icc t0 tf →
        HasDerivWithinAt (fun t ↦ ⟪y1, P t z1⟫)
          (-⟪y1, P r (sys.T.generator ⟨z1, sys.T.generator_domain.symm ▸ hz1⟩)⟫
           - ⟪sys.T.generator ⟨y1, sys.T.generator_domain.symm ▸ hy1⟩, P r z1⟫
           + ⟪P r y1,
               sys.B1Tilde (w.RTildeInv (sys.B1Tilde.adjoint (P r z1)))⟫
           - ⟪y1, w.Q1 z1⟫)
          (Icc t0 tf) r) := Iff.rfl

/-- `Π₁(·; t_f)` solves the weak DRE on `[t₀, t_f]` for any `t₀ < t_f`. -/
theorem Pi1_isWeakDRE (w : QuadraticWeights sys) {t0 tf : ℝ} (ht0 : t0 < tf) :
    w.IsWeakDRE (fun t ↦ w.Pi1 t tf) t0 tf :=
  ⟨ht0, fun x1 ↦ w.continuousOn_Pi1_apply ht0.le x1, fun _ ht ↦ w.isSelfAdjoint_Pi1 ht.2,
    w.Pi1_final tf, fun {_ _} hy1 hz1 {_} hr ↦ w.Pi1_hasDerivWithinAt_dre ht0 hy1 hz1 hr⟩

end QuadraticWeights

end RadialPDAE

end Papers.arxiv_2404_03766
