/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitesh Kumar Singh, Ion Necoara, "A
   stochastic moving ball approximation method for smooth convex constrained minimization",
   arXiv:2402.15016 (v2), https://arxiv.org/abs/2402.15016, DOI:
   https://doi.org/10.1007/s10589-024-00612-5. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15016.WeightedAveraging

/-!
# Convex-Objective SMBA Convergence Bounds

This module formalizes the convex-objective convergence analysis from Section 4.1 of the paper:
the one-step convex recurrence (`\label{lemma_vk_xkSMBA}`, `\eqref{eq:xk_vkSMBA}`) and global
optimality and repaired feasibility convergence bounds for weighted ergodic averages
(`\label{Th:convex_case2SMBA}`).

## Main declarations

- `lemma_vk_xkSMBA`, `lemma_vk_xkSMBA_of_pos`: convex-objective SMBA recurrence both
  for `x₀ ∈ Y` (`∀ k ≥ 0`) and unconditionally (`∀ k ≥ 1`).
- `th_convex_case2SMBA_opt`, `th_convex_case2SMBA_feas`, `th_convex_case2SMBA`:
  optimality and repaired feasibility convergence bounds for `\hat{x}_k` (`1 ≤ k`).

## Source correspondence

Anchored to `Revision3_Sept24.tex` (`arXiv:2402.15016v2`),
Section 4.1:

- Lemma `\label{lemma_vk_xkSMBA}` (`\eqref{eq:xk_vkSMBA}`): `lemma_vk_xkSMBA`,
  `lemma_vk_xkSMBA_of_pos`.
- Theorem `\label{Th:convex_case2SMBA}`: `th_convex_case2SMBA_opt`,
  `th_convex_case2SMBA_feas`, `th_convex_case2SMBA`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology ProbabilityTheory
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2402_15016

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma f_sub_f_hilbertProj_optSet_eq {X : Set E} {f : E → ℝ}
    (hneXStar : (optSet X f).Nonempty) (hclXStar : IsClosed (optSet X f))
    (hconvXStar : Convex ℝ (optSet X f)) (z : E) :
    f z - f (hilbertProj (optSet X f) hneXStar hclXStar hconvXStar z) = f z - optVal X f := by
  rw [f_eq_optVal_of_mem_optSet (hilbertProj_mem (optSet X f) hneXStar hclXStar hconvXStar z)]

private lemma sum_range_sub_succ (D : ℕ → ℝ) (k : ℕ) :
    ∑ t ∈ Finset.range k, (D t - D (t + 1)) = D 0 - D k := by
  induction k with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring

private lemma pathwise_vk_convex_bound {Y X : Set E} (hneY : Y.Nonempty) (hclY : IsClosed Y)
    (hconvY : Convex ℝ Y) {XStar : Set E} (hXStar_sub : XStar ⊆ X) (hneXStar : XStar.Nonempty)
    (hclXStar : IsClosed XStar) (hconvXStar : Convex ℝ XStar) {f : E → ℝ} {gf : E → E}
    (hsF : IsStrongSubgradOn Y 0 f gf) (hXY : X ⊆ Y) {α : ℝ} (hα : 0 ≤ α) {B_f : ℝ}
    {x : E} (hxY : x ∈ Y) (hgf : ‖gf x‖ ≤ B_f) :
    let v := smbaV Y hneY hclY hconvY gf α x
    let vBar := hilbertProj XStar hneXStar hclXStar hconvXStar v
    let xBar := hilbertProj XStar hneXStar hclXStar hconvXStar x
    ‖v - vBar‖ ^ 2 ≤ ‖x - xBar‖ ^ 2 - 2 * α * (f x - f xBar) + α ^ 2 * B_f ^ 2 := by
  intro v vBar xBar
  have hxBarX : xBar ∈ X := hXStar_sub (hilbertProj_mem XStar hneXStar hclXStar hconvXStar x)
  have hxBarY : xBar ∈ Y := hXY hxBarX
  have hv_bar : ‖v - vBar‖ ^ 2 ≤ ‖v - xBar‖ ^ 2 :=
    norm_sub_hilbertProj_sq_le hneXStar hclXStar hconvXStar v
      (hilbertProj_mem XStar hneXStar hclXStar hconvXStar x)
  have hv_u : ‖v - xBar‖ ^ 2 ≤ ‖(x - α • gf x) - xBar‖ ^ 2 := by
    dsimp only [v]
    rw [smbaV_def]
    simpa only [hilbertProj_eq_self hneY hclY hconvY hxBarY] using
      norm_hilbertProj_sub_hilbertProj_sq_le Y hneY hclY hconvY (x - α • gf x) xBar
  have hexp : ‖(x - α • gf x) - xBar‖ ^ 2 =
      ‖x - xBar‖ ^ 2 - 2 * α * ⟪gf x, x - xBar⟫ + α ^ 2 * ‖gf x‖ ^ 2 := by
    have hsplit : (x - α • gf x) - xBar = (x - xBar) - α • gf x := by abel
    rw [hsplit, norm_sub_sq_real, real_inner_smul_right, real_inner_comm (x - xBar) (gf x),
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have htan : f x + ⟪gf x, xBar - x⟫ ≤ f xBar := by
    simpa only [zero_div, zero_mul, add_zero] using hsF.tangent_le hxY hxBarY
  have hinn : f x - f xBar ≤ ⟪gf x, x - xBar⟫ := by
    have hneg : ⟪gf x, xBar - x⟫ = -⟪gf x, x - xBar⟫ := by
      rw [show xBar - x = -(x - xBar) by abel, inner_neg_right]
    linarith
  have hterm1 : -2 * α * ⟪gf x, x - xBar⟫ ≤ -2 * α * (f x - f xBar) := by
    have hmul := mul_le_mul_of_nonneg_left hinn (by linarith : 0 ≤ 2 * α)
    linarith
  have hgf_sq : ‖gf x‖ ^ 2 ≤ B_f ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hgf 2
  have hterm2 : α ^ 2 * ‖gf x‖ ^ 2 ≤ α ^ 2 * B_f ^ 2 :=
    mul_le_mul_of_nonneg_left hgf_sq (sq_nonneg _)
  linarith

variable {Ω S : Type*} [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace Ω] [MeasurableSpace S]

/-! ### Convex-objective SMBA recurrence -/

section ConvexRecurrence

private lemma lemma_vk_xkSMBA_of_mem {Y X : Set E} {hneX : X.Nonempty} {hclX : IsClosed X}
    {hconvX : Convex ℝ X} (hneY : Y.Nonempty) (hclY : IsClosed Y) (hconvY : Convex ℝ Y)
    {f : E → ℝ} (hneXStar : (optSet X f).Nonempty) {gf : E → E}
    (hsF : IsStrongSubgradOn Y 0 f gf) {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    {α : ℕ → ℝ} {β : ℝ} {x₀ : E} {ξ : ℕ → S → Ω} {P : Measure Ω} {μ : Measure S}
    (hξ : IsIIDSample ξ P μ) (hX : X = feasibleSet Y h) (hs : IsSmoothConstraint Y h gh L)
    (hh : ∀ η : Ω, ConvexOn ℝ Y (fun z ↦ h z η)) {c : ℝ} (hr : IsLinearRegular Y X P h c)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hα : ∀ t : ℕ, 0 < α t)
    (hm_f : Measurable f) (hm_gf : Measurable gf) (hm_h : Measurable (Function.uncurry h))
    (hm_gh : Measurable (Function.uncurry gh)) (hm_L : Measurable L)
    {B_f_bar B_f B_h M_h L_max : ℝ}
    (hb : IsBoundedSMBA Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β x₀ ξ
      B_f_bar B_f B_h M_h) (hL_max : ∀ η : Ω, L η ≤ L_max)
    (hBh_pos : 0 < smbaBhSq B_h M_h L_max) {k : ℕ}
    (hxk_mem : ∀ s : S, smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k ∈ Y) :
    ∫ s, ‖smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) (k + 1) -
        hilbertProj (optSet X f) hneXStar
          (isClosed_optSet_feasible hclX (hX ▸ feasibleSet_subset_left Y h) hsF hneXStar)
          (convex_optSet_feasible hconvY hconvX (hX ▸ feasibleSet_subset_left Y h) hsF)
          (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) (k + 1))‖ ^ 2 ∂μ ≤
      ∫ s, ‖smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k -
          hilbertProj (optSet X f) hneXStar
            (isClosed_optSet_feasible hclX (hX ▸ feasibleSet_subset_left Y h) hsF hneXStar)
            (convex_optSet_feasible hconvY hconvX (hX ▸ feasibleSet_subset_left Y h) hsF)
            (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k)‖ ^ 2 ∂μ -
        2 * α k * ∫ s, (f (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) -
          f (hilbertProj (optSet X f) hneXStar
            (isClosed_optSet_feasible hclX (hX ▸ feasibleSet_subset_left Y h) hsF hneXStar)
            (convex_optSet_feasible hconvY hconvX (hX ▸ feasibleSet_subset_left Y h) hsF)
            (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k))) ∂μ -
        (β * (1 - β) / (c * smbaBhSq B_h M_h L_max)) *
          ∫ s, Metric.infDist
            (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) X ^ 2 ∂μ +
        smbaConvConst c B_h M_h L_max β * B_f ^ 2 * (α k) ^ 2 := by
  let hXY : X ⊆ Y := hX ▸ feasibleSet_subset_left Y h
  let hclXStar : IsClosed (optSet X f) := isClosed_optSet_feasible hclX hXY hsF hneXStar
  let hconvXStar : Convex ℝ (optSet X f) := convex_optSet_feasible hconvY hconvX hXY hsF
  have : IsProbabilityMeasure μ := hξ.isProbabilityMeasure_left
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure_right
  have hXStar_sub : optSet X f ⊆ X := optSet_subset X f
  let φ : E × Ω → ℝ := fun p ↦
    ‖smbaX Y hneY hclY hconvY h gh L β p.1 p.2 -
      hilbertProj (optSet X f) hneXStar hclXStar hconvXStar
        (smbaX Y hneY hclY hconvY h gh L β p.1 p.2)‖ ^ 2
  have hm_x : Measurable (fun p : E × Ω ↦ smbaX Y hneY hclY hconvY h gh L β p.1 p.2) :=
    (measurable_hilbertProj Y hneY hclY hconvY).comp (measurable_smbaZ_uncurry hm_h hm_gh hm_L β)
  have hm_φ : Measurable φ :=
    measurable_norm_sub_hilbertProj_sq (optSet X f) hneXStar hclXStar hconvXStar hm_x
  have hx1_int := integrable_norm_smbaSeqX_sub_hilbertProj_sq hXStar_sub hneXStar hclXStar
    hconvXStar hξ hX hs hh hβ0.le hβ1.le hm_gf hm_h hm_gh hm_L hb (k + 1)
  have hcomp_eq : (fun s ↦ φ (smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k,
      ξ k s)) =
      fun s ↦ ‖smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) (k + 1) -
        hilbertProj (optSet X f) hneXStar hclXStar hconvXStar
          (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) (k + 1))‖ ^ 2 := by
    ext s
    rw [smbaSeqX_succ, smbaStep_def, smbaSeqV_def]
  have hce := condExp_smba_strictPrefixFiltration_ae_eq hξ k
    (measurable_strictPrefixFiltration_smbaSeqV Y hneY hclY hconvY hm_gf hm_h hm_gh hm_L α β x₀
      hξ.measurable k)
    hm_φ (by simpa only [hcomp_eq] using hx1_int)
  rw [hcomp_eq] at hce
  have hle_ae : μ[fun s ↦ ‖smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) (k + 1) -
        hilbertProj (optSet X f) hneXStar hclXStar hconvXStar
          (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) (k + 1))‖ ^ 2 |
        strictPrefixFiltration ξ hξ.measurable k] ≤ᵐ[μ]
      fun s ↦ ‖smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k -
          hilbertProj (optSet X f) hneXStar hclXStar hconvXStar
            (smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k)‖ ^ 2 -
        (β * (1 - β) / (c * smbaBhSq B_h M_h L_max)) *
          Metric.infDist
            (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) X ^ 2 +
        (2 * β * (1 - β) / (c * smbaBhSq B_h M_h L_max)) * (α k) ^ 2 * B_f ^ 2 := by
    filter_upwards [hce] with s hs_eq
    rw [hs_eq]
    have hmarg := lemma_main_reccSMBA_marginal
      (Y := Y) (X := X) hneY hclY hconvY hXStar_sub hneXStar hclXStar hconvXStar
      hm_h hm_gh hm_L hX hs hh hr hβ0 hβ1 hL_max hBh_pos (smbaSeqV_mem ..)
      (hb s k).2.2.1 (hb s k).2.2.2
    have hfeas := lemma_feasSMBA_of_mem hneY hclY hconvY α β x₀ (fun t ↦ ξ t s) (hb s) (hxk_mem s)
    have hcoeff_nn : 0 ≤ 2 * β * (1 - β) / (c * smbaBhSq B_h M_h L_max) :=
      div_nonneg (mul_pos (mul_pos two_pos hβ0) (sub_pos.mpr hβ1)).le
        (mul_pos hr.pos_c hBh_pos).le
    have hmul := mul_le_mul_of_nonneg_left hfeas hcoeff_nn
    dsimp only [φ]
    calc
      ∫ ω, ‖smbaX Y hneY hclY hconvY h gh L β
              (smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) ω -
            hilbertProj (optSet X f) hneXStar hclXStar hconvXStar
              (smbaX Y hneY hclY hconvY h gh L β
                (smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) ω)‖ ^ 2 ∂P
        ≤ ‖smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k -
            hilbertProj (optSet X f) hneXStar hclXStar hconvXStar
              (smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k)‖ ^ 2 -
          (2 * β * (1 - β) / (c * smbaBhSq B_h M_h L_max)) *
            Metric.infDist (smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) X ^
              2 := hmarg
      _ ≤ ‖smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k -
            hilbertProj (optSet X f) hneXStar hclXStar hconvXStar
              (smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k)‖ ^ 2 -
          (2 * β * (1 - β) / (c * smbaBhSq B_h M_h L_max)) *
            (1 / 2 * Metric.infDist
              (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) X ^ 2 -
            (α k) ^ 2 * B_f ^ 2) := sub_le_sub_left hmul _
      _ = ‖smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k -
            hilbertProj (optSet X f) hneXStar hclXStar hconvXStar
              (smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k)‖ ^ 2 -
          (β * (1 - β) / (c * smbaBhSq B_h M_h L_max)) *
            Metric.infDist
              (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) X ^ 2 +
          (2 * β * (1 - β) / (c * smbaBhSq B_h M_h L_max)) * (α k) ^ 2 * B_f ^ 2 := by ring
  have hv_int := integrable_norm_smbaSeqV_sub_hilbertProj_sq hXStar_sub hneXStar hclXStar
    hconvXStar hξ hX hs hh hβ0.le hβ1.le hm_gf hm_h hm_gh hm_L hb k
  have hd_int := integrable_infDist_sq_smbaSeqX hξ hX hs hh hβ0.le hβ1.le hm_gf hm_h hm_gh hm_L hb k
  set κ₁ : ℝ := β * (1 - β) / (c * smbaBhSq B_h M_h L_max)
  set κ₂ : ℝ := (2 * β * (1 - β) / (c * smbaBhSq B_h M_h L_max)) * (α k) ^ 2 * B_f ^ 2
  have h1 := integral_mono_ae integrable_condExp
    ((hv_int.sub (hd_int.const_mul κ₁)).add (integrable_const κ₂)) hle_ae
  rw [integral_condExp ((strictPrefixFiltration ξ hξ.measurable).le k)] at h1
  simp only [Pi.add_apply, Pi.sub_apply] at h1
  have h1_eq : ∫ s, (‖smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k -
        hilbertProj (optSet X f) hneXStar hclXStar hconvXStar
          (smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k)‖ ^ 2 -
      κ₁ * Metric.infDist (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) X ^ 2 +
      κ₂) ∂μ =
      ∫ s, ‖smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k -
        hilbertProj (optSet X f) hneXStar hclXStar hconvXStar
          (smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k)‖ ^ 2 ∂μ -
      κ₁ * ∫ s, Metric.infDist
        (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) X ^ 2 ∂μ + κ₂ := by
    have ha := integral_add (hv_int.sub (hd_int.const_mul κ₁)) (integrable_const κ₂)
    have hb' := integral_sub hv_int (hd_int.const_mul κ₁)
    simp only [Pi.sub_apply, integral_const_mul, integral_const, probReal_univ, one_smul] at ha hb'
    linarith
  have hpt : ∀ s : S,
      ‖smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k -
        hilbertProj (optSet X f) hneXStar hclXStar hconvXStar
          (smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k)‖ ^ 2 ≤
      ‖smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k -
        hilbertProj (optSet X f) hneXStar hclXStar hconvXStar
          (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k)‖ ^ 2 -
        2 * α k * (f (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) -
          f (hilbertProj (optSet X f) hneXStar hclXStar hconvXStar
            (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k))) +
        (α k) ^ 2 * B_f ^ 2 := fun s ↦
    pathwise_vk_convex_bound hneY hclY hconvY hXStar_sub hneXStar hclXStar hconvXStar hsF hXY
      (hα k).le (hxk_mem s) (hb s k).2.1
  have hx_int := integrable_norm_smbaSeqX_sub_hilbertProj_sq hXStar_sub hneXStar hclXStar
    hconvXStar hξ hX hs hh hβ0.le hβ1.le hm_gf hm_h hm_gh hm_L hb k
  have hf_int_raw := integrable_f_smbaSeqX_sub_optVal_of_mem hsF hneXStar hξ hX hs hh hβ0.le
    hβ1.le hm_f hm_gf hm_h hm_gh hm_L hb hxk_mem
  have hf_eq : (fun s ↦ f (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) -
      f (hilbertProj (optSet X f) hneXStar hclXStar hconvXStar
        (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k))) =
      fun s ↦ f (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) -
        optVal X f := funext fun s ↦ f_sub_f_hilbertProj_optSet_eq hneXStar hclXStar hconvXStar _
  have hf_int : Integrable (fun s ↦
      f (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) -
        f (hilbertProj (optSet X f) hneXStar hclXStar hconvXStar
          (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k))) μ := by
    simpa only [hf_eq] using hf_int_raw
  have hv_rhs_int : Integrable (fun s ↦
      ‖smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k -
        hilbertProj (optSet X f) hneXStar hclXStar hconvXStar
          (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k)‖ ^ 2 -
        2 * α k * (f (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) -
          f (hilbertProj (optSet X f) hneXStar hclXStar hconvXStar
            (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k))) +
        (α k) ^ 2 * B_f ^ 2) μ :=
    (hx_int.sub (hf_int.const_mul (2 * α k))).add (integrable_const _)
  have h2 := integral_mono hv_int hv_rhs_int hpt
  have h2_eq : ∫ s, (‖smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k -
        hilbertProj (optSet X f) hneXStar hclXStar hconvXStar
          (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k)‖ ^ 2 -
        2 * α k * (f (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) -
          f (hilbertProj (optSet X f) hneXStar hclXStar hconvXStar
            (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k))) +
        (α k) ^ 2 * B_f ^ 2) ∂μ =
      ∫ s, ‖smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k -
        hilbertProj (optSet X f) hneXStar hclXStar hconvXStar
          (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k)‖ ^ 2 ∂μ -
      2 * α k * ∫ s, (f (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) -
        f (hilbertProj (optSet X f) hneXStar hclXStar hconvXStar
          (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k))) ∂μ +
      (α k) ^ 2 * B_f ^ 2 := by
    have ha := integral_add (hx_int.sub (hf_int.const_mul (2 * α k)))
      (integrable_const ((α k) ^ 2 * B_f ^ 2))
    have hb' := integral_sub hx_int (hf_int.const_mul (2 * α k))
    simp only [Pi.sub_apply, integral_const_mul, integral_const, probReal_univ, one_smul] at ha hb'
    linarith
  have hC_eq :
      κ₂ + (α k) ^ 2 * B_f ^ 2 = smbaConvConst c B_h M_h L_max β * B_f ^ 2 * (α k) ^ 2 := by
    dsimp only [κ₂]
    rw [smbaConvConst_def]
    ring
  dsimp only [κ₁] at h1_eq
  linarith

/-- Convex-objective SMBA recurrence for `x₀ ∈ Y`:
`𝔼[‖x_{k+1} - x̄_{k+1}‖^2] ≤ 𝔼[‖x_k - x̄_k‖^2] - 2 α_k 𝔼[f(x_k) - f(x̄_k)] -`
`(β (1 - β) / (c B_h^2)) 𝔼[dist^2(x_k, X)] + C_{β, c, B_h} B_f^2 α_k^2` for all `k : ℕ`. -/
theorem lemma_vk_xkSMBA {Y X : Set E} {hneX : X.Nonempty} {hclX : IsClosed X}
    {hconvX : Convex ℝ X} (hneY : Y.Nonempty) (hclY : IsClosed Y) (hconvY : Convex ℝ Y)
    {f : E → ℝ} (hneXStar : (optSet X f).Nonempty) {gf : E → E}
    (hsF : IsStrongSubgradOn Y 0 f gf) {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    {α : ℕ → ℝ} {β : ℝ} {x₀ : E} (hx₀ : x₀ ∈ Y) {ξ : ℕ → S → Ω} {P : Measure Ω}
    {μ : Measure S} (hξ : IsIIDSample ξ P μ) (hX : X = feasibleSet Y h)
    (hs : IsSmoothConstraint Y h gh L) (hh : ∀ η : Ω, ConvexOn ℝ Y (fun z ↦ h z η))
    {c : ℝ} (hr : IsLinearRegular Y X P h c) (hβ0 : 0 < β) (hβ1 : β < 1) (hα : ∀ t : ℕ, 0 < α t)
    (hm_f : Measurable f) (hm_gf : Measurable gf) (hm_h : Measurable (Function.uncurry h))
    (hm_gh : Measurable (Function.uncurry gh)) (hm_L : Measurable L)
    {B_f_bar B_f B_h M_h L_max : ℝ}
    (hb : IsBoundedSMBA Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β x₀ ξ
      B_f_bar B_f B_h M_h) (hL_max : ∀ η : Ω, L η ≤ L_max)
    (hBh_pos : 0 < smbaBhSq B_h M_h L_max) (k : ℕ) :
    ∫ s, ‖smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) (k + 1) -
        hilbertProj (optSet X f) hneXStar
          (isClosed_optSet_feasible hclX (hX ▸ feasibleSet_subset_left Y h) hsF hneXStar)
          (convex_optSet_feasible hconvY hconvX (hX ▸ feasibleSet_subset_left Y h) hsF)
          (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) (k + 1))‖ ^ 2 ∂μ ≤
      ∫ s, ‖smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k -
          hilbertProj (optSet X f) hneXStar
            (isClosed_optSet_feasible hclX (hX ▸ feasibleSet_subset_left Y h) hsF hneXStar)
            (convex_optSet_feasible hconvY hconvX (hX ▸ feasibleSet_subset_left Y h) hsF)
            (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k)‖ ^ 2 ∂μ -
        2 * α k * ∫ s, (f (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) -
          f (hilbertProj (optSet X f) hneXStar
            (isClosed_optSet_feasible hclX (hX ▸ feasibleSet_subset_left Y h) hsF hneXStar)
            (convex_optSet_feasible hconvY hconvX (hX ▸ feasibleSet_subset_left Y h) hsF)
            (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k))) ∂μ -
        (β * (1 - β) / (c * smbaBhSq B_h M_h L_max)) *
          ∫ s, Metric.infDist
            (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) X ^ 2 ∂μ +
        smbaConvConst c B_h M_h L_max β * B_f ^ 2 * (α k) ^ 2 :=
  lemma_vk_xkSMBA_of_mem hneY hclY hconvY hneXStar hsF hξ hX hs hh hr hβ0 hβ1 hα hm_f hm_gf hm_h
    hm_gh hm_L hb hL_max hBh_pos fun s ↦
      smbaSeqX_mem Y hneY hclY hconvY gf h gh L α β hx₀ (fun t ↦ ξ t s) k

/-- Unconditional convex-objective SMBA recurrence valid for all `k ≥ 1` without `x₀ ∈ Y`. -/
theorem lemma_vk_xkSMBA_of_pos {Y X : Set E} {hneX : X.Nonempty} {hclX : IsClosed X}
    {hconvX : Convex ℝ X} (hneY : Y.Nonempty) (hclY : IsClosed Y) (hconvY : Convex ℝ Y)
    {f : E → ℝ} (hneXStar : (optSet X f).Nonempty) {gf : E → E}
    (hsF : IsStrongSubgradOn Y 0 f gf) {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    {α : ℕ → ℝ} {β : ℝ} (x₀ : E) {ξ : ℕ → S → Ω} {P : Measure Ω} {μ : Measure S}
    (hξ : IsIIDSample ξ P μ) (hX : X = feasibleSet Y h) (hs : IsSmoothConstraint Y h gh L)
    (hh : ∀ η : Ω, ConvexOn ℝ Y (fun z ↦ h z η)) {c : ℝ} (hr : IsLinearRegular Y X P h c)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hα : ∀ t : ℕ, 0 < α t)
    (hm_f : Measurable f) (hm_gf : Measurable gf) (hm_h : Measurable (Function.uncurry h))
    (hm_gh : Measurable (Function.uncurry gh)) (hm_L : Measurable L)
    {B_f_bar B_f B_h M_h L_max : ℝ}
    (hb : IsBoundedSMBA Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β x₀ ξ
      B_f_bar B_f B_h M_h) (hL_max : ∀ η : Ω, L η ≤ L_max)
    (hBh_pos : 0 < smbaBhSq B_h M_h L_max) {k : ℕ} (hk : 1 ≤ k) :
    ∫ s, ‖smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) (k + 1) -
        hilbertProj (optSet X f) hneXStar
          (isClosed_optSet_feasible hclX (hX ▸ feasibleSet_subset_left Y h) hsF hneXStar)
          (convex_optSet_feasible hconvY hconvX (hX ▸ feasibleSet_subset_left Y h) hsF)
          (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) (k + 1))‖ ^ 2 ∂μ ≤
      ∫ s, ‖smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k -
          hilbertProj (optSet X f) hneXStar
            (isClosed_optSet_feasible hclX (hX ▸ feasibleSet_subset_left Y h) hsF hneXStar)
            (convex_optSet_feasible hconvY hconvX (hX ▸ feasibleSet_subset_left Y h) hsF)
            (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k)‖ ^ 2 ∂μ -
        2 * α k * ∫ s, (f (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) -
          f (hilbertProj (optSet X f) hneXStar
            (isClosed_optSet_feasible hclX (hX ▸ feasibleSet_subset_left Y h) hsF hneXStar)
            (convex_optSet_feasible hconvY hconvX (hX ▸ feasibleSet_subset_left Y h) hsF)
            (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k))) ∂μ -
        (β * (1 - β) / (c * smbaBhSq B_h M_h L_max)) *
          ∫ s, Metric.infDist
            (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) X ^ 2 ∂μ +
        smbaConvConst c B_h M_h L_max β * B_f ^ 2 * (α k) ^ 2 :=
  lemma_vk_xkSMBA_of_mem hneY hclY hconvY hneXStar hsF hξ hX hs hh hr hβ0 hβ1 hα hm_f hm_gf hm_h
    hm_gh hm_L hb hL_max hBh_pos fun s ↦
      smbaSeqX_mem_of_pos Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) hk

end ConvexRecurrence

/-! ### Optimality and feasibility convergence bounds -/

section ConvexErgodicBounds

private lemma th_convex_sum_step_opt {Y X : Set E} {hneX : X.Nonempty} {hclX : IsClosed X}
    {hconvX : Convex ℝ X} (hneY : Y.Nonempty) (hclY : IsClosed Y) (hconvY : Convex ℝ Y)
    {f : E → ℝ} (hneXStar : (optSet X f).Nonempty) {gf : E → E}
    (hsF : IsStrongSubgradOn Y 0 f gf) {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    {α : ℕ → ℝ} {β : ℝ} {x₀ : E} (hx₀ : x₀ ∈ Y) {ξ : ℕ → S → Ω} {P : Measure Ω}
    {μ : Measure S} (hξ : IsIIDSample ξ P μ) (hX : X = feasibleSet Y h)
    (hs : IsSmoothConstraint Y h gh L) (hh : ∀ η : Ω, ConvexOn ℝ Y (fun z ↦ h z η))
    {c : ℝ} (hr : IsLinearRegular Y X P h c) (hβ0 : 0 < β) (hβ1 : β < 1) (hα : ∀ t : ℕ, 0 < α t)
    (hα_anti : Antitone α) (hm_f : Measurable f) (hm_gf : Measurable gf)
    (hm_h : Measurable (Function.uncurry h)) (hm_gh : Measurable (Function.uncurry gh))
    (hm_L : Measurable L) {B_f_bar B_f B_h M_h L_max : ℝ}
    (hb : IsBoundedSMBA Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β x₀ ξ
      B_f_bar B_f B_h M_h) (hL_max : ∀ η : Ω, L η ≤ L_max)
    (hBh_pos : 0 < smbaBhSq B_h M_h L_max) (k : ℕ) :
    2 * ∑ t ∈ Finset.range k, α t *
          ∫ s, (f (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) t) -
            optVal X f) ∂μ +
        (β * (1 - β) / (α 0 * c * smbaBhSq B_h M_h L_max)) *
          ∑ t ∈ Finset.range k, α t * ∫ s, Metric.infDist
            (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) t) X ^ 2 ∂μ ≤
      ‖x₀ - hilbertProj (optSet X f) hneXStar
          (isClosed_optSet_feasible hclX (hX ▸ feasibleSet_subset_left Y h) hsF hneXStar)
          (convex_optSet_feasible hconvY hconvX (hX ▸ feasibleSet_subset_left Y h) hsF) x₀‖ ^ 2 +
        smbaConvConst c B_h M_h L_max β * B_f ^ 2 * smbaWeightSqSum α k := by
  have : IsProbabilityMeasure μ := hξ.isProbabilityMeasure_left
  let xBar : E → E := hilbertProj (optSet X f) hneXStar
    (isClosed_optSet_feasible hclX (hX ▸ feasibleSet_subset_left Y h) hsF hneXStar)
    (convex_optSet_feasible hconvY hconvX (hX ▸ feasibleSet_subset_left Y h) hsF)
  let D : ℕ → ℝ := fun t ↦ ∫ s, ‖smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀
    (fun j ↦ ξ j s) t - xBar (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀
      (fun j ↦ ξ j s) t)‖ ^ 2 ∂μ
  let κ : ℝ := β * (1 - β) / (c * smbaBhSq B_h M_h L_max)
  have hstep : ∀ t : ℕ,
      2 * α t * ∫ s, (f (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) t) -
          optVal X f) ∂μ +
        (κ / α 0) * (α t * ∫ s, Metric.infDist
          (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) t) X ^ 2 ∂μ) ≤
        D t - D (t + 1) + smbaConvConst c B_h M_h L_max β * B_f ^ 2 * α t ^ 2 := fun t ↦ by
    have hlem := lemma_vk_xkSMBA hneY hclY hconvY hneXStar hsF hx₀ hξ hX hs hh hr hβ0 hβ1 hα
      hm_f hm_gf hm_h hm_gh hm_L hb hL_max hBh_pos t
    simp_rw [f_sub_f_hilbertProj_optSet_eq] at hlem
    have hd_nn : 0 ≤ ∫ s, Metric.infDist
        (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) t) X ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hκ_nn : 0 ≤ κ := div_nonneg (mul_pos hβ0 (sub_pos.mpr hβ1)).le
      (mul_pos hr.pos_c hBh_pos).le
    have hratio : α t / α 0 ≤ 1 := (div_le_one (hα 0)).mpr (hα_anti (Nat.zero_le t))
    have hmono : (κ / α 0) * (α t * ∫ s, Metric.infDist
        (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) t) X ^ 2 ∂μ) ≤
        κ * ∫ s, Metric.infDist
          (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) t) X ^ 2 ∂μ := by
      have heq : (κ / α 0) * (α t * ∫ s, Metric.infDist
          (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) t) X ^ 2 ∂μ) =
          (α t / α 0) * (κ * ∫ s, Metric.infDist
            (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) t) X ^ 2 ∂μ) := by
        ring
      rw [heq]
      exact mul_le_of_le_one_left (mul_nonneg hκ_nn hd_nn) hratio
    dsimp only [D, κ, xBar] at hlem hmono ⊢
    linarith
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range k) ↦ hstep t
  have hD0 : D 0 = ‖x₀ - hilbertProj (optSet X f) hneXStar
      (isClosed_optSet_feasible hclX (hX ▸ feasibleSet_subset_left Y h) hsF hneXStar)
      (convex_optSet_feasible hconvY hconvX (hX ▸ feasibleSet_subset_left Y h) hsF) x₀‖ ^ 2 := by
    simp only [D, xBar, smbaSeqX_zero, integral_const, probReal_univ, one_smul]
  have hDk_nn : 0 ≤ D k := integral_nonneg fun _ ↦ sq_nonneg _
  have hκ_eq : κ / α 0 = β * (1 - β) / (α 0 * c * smbaBhSq B_h M_h L_max) := by
    dsimp only [κ]
    ring
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_range_sub_succ D k, ← Finset.mul_sum,
    ← Finset.mul_sum, ← smbaWeightSqSum_def, hκ_eq] at hsum
  have hmul2 : ∑ t ∈ Finset.range k, 2 * α t * ∫ s,
        (f (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) t) - optVal X f) ∂μ =
      2 * ∑ t ∈ Finset.range k, α t * ∫ s,
        (f (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) t) - optVal X f) ∂μ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ by ring
  rw [hmul2] at hsum
  linarith

/-- Expected optimality convergence bound for the convex-objective SMBA average `\hat{x}_k`
(`1 ≤ k`):
`𝔼[f(\hat{x}_k) - f^*] ≤ ‖x₀ - x̄₀‖^2 / (2 S_k) +`
`C_{β, c, B_h} B_f^2 (∑_{t < k} α_t^2) / (2 S_k)`. -/
theorem th_convex_case2SMBA_opt {Y X : Set E} {hneX : X.Nonempty} {hclX : IsClosed X}
    {hconvX : Convex ℝ X} (hneY : Y.Nonempty) (hclY : IsClosed Y) (hconvY : Convex ℝ Y)
    {f : E → ℝ} (hneXStar : (optSet X f).Nonempty) {gf : E → E}
    (hsF : IsStrongSubgradOn Y 0 f gf) {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    {α : ℕ → ℝ} {β : ℝ} {x₀ : E} (hx₀ : x₀ ∈ Y) {ξ : ℕ → S → Ω} {P : Measure Ω}
    {μ : Measure S} (hξ : IsIIDSample ξ P μ) (hX : X = feasibleSet Y h)
    (hs : IsSmoothConstraint Y h gh L) (hh : ∀ η : Ω, ConvexOn ℝ Y (fun z ↦ h z η))
    {c : ℝ} (hr : IsLinearRegular Y X P h c) (hβ0 : 0 < β) (hβ1 : β < 1) (hα : ∀ t : ℕ, 0 < α t)
    (hα_anti : Antitone α) (hm_f : Measurable f) (hm_gf : Measurable gf)
    (hm_h : Measurable (Function.uncurry h)) (hm_gh : Measurable (Function.uncurry gh))
    (hm_L : Measurable L) {B_f_bar B_f B_h M_h L_max : ℝ}
    (hb : IsBoundedSMBA Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β x₀ ξ
      B_f_bar B_f B_h M_h) (hL_max : ∀ η : Ω, L η ≤ L_max)
    (hBh_pos : 0 < smbaBhSq B_h M_h L_max) {k : ℕ} (hk : 1 ≤ k) :
    ∫ s, (f (smbaWeightedAvgX Y hneY hclY hconvY gf h gh L α β α x₀ (fun t ↦ ξ t s) k) -
        optVal X f) ∂μ ≤
      ‖x₀ - hilbertProj (optSet X f) hneXStar
          (isClosed_optSet_feasible hclX (hX ▸ feasibleSet_subset_left Y h) hsF hneXStar)
          (convex_optSet_feasible hconvY hconvX (hX ▸ feasibleSet_subset_left Y h) hsF) x₀‖ ^ 2 /
          (2 * smbaWeightSum α k) +
        smbaConvConst c B_h M_h L_max β * B_f ^ 2 *
          (smbaWeightSqSum α k / (2 * smbaWeightSum α k)) := by
  have : IsProbabilityMeasure μ := hξ.isProbabilityMeasure_left
  have hSpos : 0 < smbaWeightSum α k := smbaWeightSum_pos_of_pos hα hk
  have hSnn : ∀ t < k, 0 ≤ α t := fun t _ ↦ (hα t).le
  have hsum := th_convex_sum_step_opt hneY hclY hconvY hneXStar hsF hx₀ hξ hX hs hh hr hβ0 hβ1 hα
    hα_anti hm_f hm_gf hm_h hm_gh hm_L hb hL_max hBh_pos k
  have hfeas_nn : 0 ≤ (β * (1 - β) / (α 0 * c * smbaBhSq B_h M_h L_max)) *
      ∑ t ∈ Finset.range k, α t * ∫ s, Metric.infDist
        (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) t) X ^ 2 ∂μ := by
    have hc1 : 0 ≤ β * (1 - β) / (α 0 * c * smbaBhSq B_h M_h L_max) :=
      div_nonneg (mul_pos hβ0 (sub_pos.mpr hβ1)).le
        (mul_pos (mul_pos (hα 0) hr.pos_c) hBh_pos).le
    have hsum_nn : 0 ≤ ∑ t ∈ Finset.range k, α t * ∫ s, Metric.infDist
        (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) t) X ^ 2 ∂μ :=
      Finset.sum_nonneg fun t _ ↦ mul_nonneg (hα t).le (integral_nonneg fun _ ↦ sq_nonneg _)
    exact mul_nonneg hc1 hsum_nn
  have havg_int := integrable_f_smbaWeightedAvgX_sub_optVal hsF hneXStar hx₀ hξ hX hs hh hβ0.le
    hβ1.le hm_f hm_gf hm_h hm_gh hm_L hb hSnn hSpos
  have hf_int : ∀ t ∈ Finset.range k, Integrable (fun s ↦
      α t * (f (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) t) -
        optVal X f)) μ := fun t _ ↦
    (integrable_f_smbaSeqX_sub_optVal_of_mem hsF hneXStar hξ hX hs hh hβ0.le hβ1.le hm_f hm_gf
      hm_h hm_gh hm_L hb fun s ↦ smbaSeqX_mem Y hneY hclY hconvY gf h gh L α β hx₀
        (fun j ↦ ξ j s) t).const_mul (α t)
  have hrhs_int : Integrable (fun s ↦ (smbaWeightSum α k)⁻¹ * ∑ t ∈ Finset.range k,
      α t * (f (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) t) -
        optVal X f)) μ :=
    (integrable_finsetSum (Finset.range k) hf_int).const_mul (smbaWeightSum α k)⁻¹
  have hj_int := integral_mono havg_int hrhs_int fun s ↦
    f_smbaWeightedAvgX_sub_optVal_le Y X hneY hclY hconvY hsF h gh L α β hx₀ (fun j ↦ ξ j s)
      hSnn hSpos
  have hrhs_eq : ∫ s, (smbaWeightSum α k)⁻¹ * ∑ t ∈ Finset.range k,
        α t * (f (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) t) -
          optVal X f) ∂μ =
      (smbaWeightSum α k)⁻¹ * ∑ t ∈ Finset.range k, α t *
        ∫ s, (f (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) t) -
          optVal X f) ∂μ := by
    rw [integral_const_mul, integral_finsetSum (Finset.range k) hf_int]
    congr 1
    exact Finset.sum_congr rfl fun t _ ↦ integral_const_mul _ _
  rw [hrhs_eq] at hj_int
  have h2_le : 2 * smbaWeightSum α k * ∫ s,
        (f (smbaWeightedAvgX Y hneY hclY hconvY gf h gh L α β α x₀ (fun t ↦ ξ t s) k) -
          optVal X f) ∂μ ≤
      ‖x₀ - hilbertProj (optSet X f) hneXStar
          (isClosed_optSet_feasible hclX (hX ▸ feasibleSet_subset_left Y h) hsF hneXStar)
          (convex_optSet_feasible hconvY hconvX (hX ▸ feasibleSet_subset_left Y h) hsF) x₀‖ ^ 2 +
        smbaConvConst c B_h M_h L_max β * B_f ^ 2 * smbaWeightSqSum α k := by
    have hmul := mul_le_mul_of_nonneg_left hj_int (by linarith : 0 ≤ 2 * smbaWeightSum α k)
    have heq : 2 * smbaWeightSum α k * ((smbaWeightSum α k)⁻¹ * ∑ t ∈ Finset.range k, α t *
        ∫ s, (f (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) t) -
          optVal X f) ∂μ) =
        2 * ∑ t ∈ Finset.range k, α t * ∫ s,
          (f (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) t) -
            optVal X f) ∂μ := by
      field_simp [hSpos.ne']
    linarith
  have hpos2S : 0 < 2 * smbaWeightSum α k := mul_pos two_pos hSpos
  rw [mul_comm (2 * smbaWeightSum α k) _] at h2_le
  have hdiv := (le_div_iff₀ hpos2S).mpr h2_le
  refine hdiv.trans_eq ?_
  ring

private lemma th_convex_step_feas {Y X : Set E} {hneX : X.Nonempty} {hclX : IsClosed X}
    {hconvX : Convex ℝ X} (hneY : Y.Nonempty) (hclY : IsClosed Y) (hconvY : Convex ℝ Y)
    {f : E → ℝ} (hneXStar : (optSet X f).Nonempty) {gf : E → E}
    (hsF : IsStrongSubgradOn Y 0 f gf) {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    {α : ℕ → ℝ} {β : ℝ} {x₀ : E} (hx₀ : x₀ ∈ Y) {ξ : ℕ → S → Ω} {P : Measure Ω}
    {μ : Measure S} (hξ : IsIIDSample ξ P μ) (hX : X = feasibleSet Y h)
    (hs : IsSmoothConstraint Y h gh L) (hh : ∀ η : Ω, ConvexOn ℝ Y (fun z ↦ h z η))
    {c : ℝ} (hr : IsLinearRegular Y X P h c) (hβ0 : 0 < β) (hβ1 : β < 1) (hα : ∀ t : ℕ, 0 < α t)
    (hm_f : Measurable f) (hm_gf : Measurable gf) (hm_h : Measurable (Function.uncurry h))
    (hm_gh : Measurable (Function.uncurry gh)) (hm_L : Measurable L)
    {B_f_bar B_f B_h M_h L_max : ℝ}
    (hb : IsBoundedSMBA Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β x₀ ξ
      B_f_bar B_f B_h M_h) (hL_max : ∀ η : Ω, L η ≤ L_max)
    (hBh_pos : 0 < smbaBhSq B_h M_h L_max) (t : ℕ) :
    ∫ s, ‖smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) (t + 1) -
        hilbertProj (optSet X f) hneXStar
          (isClosed_optSet_feasible hclX (hX ▸ feasibleSet_subset_left Y h) hsF hneXStar)
          (convex_optSet_feasible hconvY hconvX (hX ▸ feasibleSet_subset_left Y h) hsF)
          (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) (t + 1))‖ ^ 2 ∂μ ≤
      ∫ s, ‖smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) t -
          hilbertProj (optSet X f) hneXStar
            (isClosed_optSet_feasible hclX (hX ▸ feasibleSet_subset_left Y h) hsF hneXStar)
            (convex_optSet_feasible hconvY hconvX (hX ▸ feasibleSet_subset_left Y h) hsF)
            (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) t)‖ ^ 2 ∂μ -
        (β * (1 - β) / (2 * c * smbaBhSq B_h M_h L_max)) *
          ∫ s, Metric.infDist
            (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) t) X ^ 2 ∂μ +
        smbaHatConst c B_h M_h L_max B_f B_f_bar β * (α t) ^ 2 := by
  have hXY : X ⊆ Y := hX ▸ feasibleSet_subset_left Y h
  have hclXStar : IsClosed (optSet X f) := isClosed_optSet_feasible hclX hXY hsF hneXStar
  have hconvXStar : Convex ℝ (optSet X f) := convex_optSet_feasible hconvY hconvX hXY hsF
  have : IsProbabilityMeasure μ := hξ.isProbabilityMeasure_left
  have hlem := lemma_vk_xkSMBA hneY hclY hconvY hneXStar hsF hx₀ hξ hX hs hh hr hβ0 hβ1 hα
    hm_f hm_gf hm_h hm_gh hm_L hb hL_max hBh_pos t
  set η : ℝ := β * (1 - β) / (2 * c * smbaBhSq B_h M_h L_max)
  have hη : 0 < η := div_pos (mul_pos hβ0 (sub_pos.mpr hβ1))
    (mul_pos (mul_pos two_pos hr.pos_c) hBh_pos)
  have hpt : ∀ s : S,
      -2 * α t * (f (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) t) -
          f (hilbertProj (optSet X f) hneXStar hclXStar hconvXStar
            (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) t))) ≤
        (α t) ^ 2 * B_f_bar ^ 2 / η +
          η * Metric.infDist
            (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) t) X ^ 2 := fun s ↦ by
    set xt := smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) t
    set wt := hilbertProj X hneX hclX hconvX xt
    have hxtY : xt ∈ Y := smbaSeqX_mem Y hneY hclY hconvY gf h gh L α β hx₀ _ t
    have hwtX : wt ∈ X := hilbertProj_mem X hneX hclX hconvX xt
    have hwtY : wt ∈ Y := hXY hwtX
    have htan : f wt + ⟪gf wt, xt - wt⟫ ≤ f xt := by
      simpa only [zero_div, zero_mul, add_zero] using hsF.tangent_le hwtY hxtY
    have hopt_le : f (hilbertProj (optSet X f) hneXStar hclXStar hconvXStar xt) ≤ f wt := by
      rw [f_eq_optVal_of_mem_optSet (hilbertProj_mem (optSet X f) hneXStar hclXStar hconvXStar xt)]
      exact optVal_le_of_optSet_nonempty hneXStar hwtX
    have hcs : ⟪gf wt, wt - xt⟫ ≤ ‖gf wt‖ * ‖wt - xt‖ := real_inner_le_norm _ _
    have hinner : -⟪gf wt, xt - wt⟫ = ⟪gf wt, wt - xt⟫ := by
      rw [show xt - wt = -(wt - xt) by abel, inner_neg_right, neg_neg]
    have hgf : ‖gf wt‖ ≤ B_f_bar := (hb s t).1
    have hdist_eq : ‖wt - xt‖ = Metric.infDist xt X := by
      rw [norm_sub_rev, norm_sub_hilbertProj_eq_infDist]
    rw [hdist_eq] at hcs
    have hsub : f (hilbertProj (optSet X f) hneXStar hclXStar hconvXStar xt) - f xt ≤
        B_f_bar * Metric.infDist xt X := by
      have hmul : ‖gf wt‖ * Metric.infDist xt X ≤ B_f_bar * Metric.infDist xt X :=
        mul_le_mul_of_nonneg_right hgf Metric.infDist_nonneg
      linarith
    have h2 : -2 * α t * (f xt - f (hilbertProj (optSet X f) hneXStar hclXStar hconvXStar xt)) ≤
        2 * (α t * B_f_bar) * Metric.infDist xt X := by
      have hmul := mul_le_mul_of_nonneg_left hsub (by linarith [(hα t).le] : 0 ≤ 2 * α t)
      linarith
    have hyoung : 2 * (α t * B_f_bar) * Metric.infDist xt X ≤
        (α t) ^ 2 * B_f_bar ^ 2 / η + η * Metric.infDist xt X ^ 2 := by
      have hsq : 0 ≤ (α t * B_f_bar - η * Metric.infDist xt X) ^ 2 / η :=
        div_nonneg (sq_nonneg _) hη.le
      have hexp : (α t * B_f_bar - η * Metric.infDist xt X) ^ 2 / η =
          (α t) ^ 2 * B_f_bar ^ 2 / η - 2 * (α t * B_f_bar) * Metric.infDist xt X +
            η * Metric.infDist xt X ^ 2 := by
        field_simp [hη.ne']
        ring
      linarith
    linarith
  have hmemY : ∀ s : S, smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) t ∈ Y :=
    fun s ↦ smbaSeqX_mem Y hneY hclY hconvY gf h gh L α β hx₀ (fun j ↦ ξ j s) t
  have hf_int_raw := integrable_f_smbaSeqX_sub_optVal_of_mem hsF hneXStar hξ hX hs hh hβ0.le
    hβ1.le hm_f hm_gf hm_h hm_gh hm_L hb hmemY
  have hf_int : Integrable (fun s ↦ -2 * α t *
      (f (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) t) -
        f (hilbertProj (optSet X f) hneXStar hclXStar hconvXStar
          (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) t)))) μ := by
    simpa only [f_sub_f_hilbertProj_optSet_eq] using hf_int_raw.const_mul (-2 * α t)
  have hd_int := integrable_infDist_sq_smbaSeqX hξ hX hs hh hβ0.le hβ1.le hm_gf hm_h hm_gh hm_L hb t
  have hrhs_int : Integrable (fun s ↦ (α t) ^ 2 * B_f_bar ^ 2 / η + η * Metric.infDist
      (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) t) X ^ 2) μ :=
    (integrable_const _).add (hd_int.const_mul η)
  have hint := integral_mono hf_int hrhs_int hpt
  rw [integral_const_mul, integral_add (integrable_const _) (hd_int.const_mul η),
    integral_const, probReal_univ, one_smul, integral_const_mul] at hint
  simp_rw [f_sub_f_hilbertProj_optSet_eq] at hlem hint
  have hκ_eq : β * (1 - β) / (c * smbaBhSq B_h M_h L_max) = 2 * η := by
    dsimp only [η]
    ring
  rw [hκ_eq] at hlem
  have hhat_eq : (α t) ^ 2 * B_f_bar ^ 2 / η +
        smbaConvConst c B_h M_h L_max β * B_f ^ 2 * (α t) ^ 2 =
      smbaHatConst c B_h M_h L_max B_f B_f_bar β * (α t) ^ 2 := by
    dsimp only [η]
    rw [smbaHatConst_def]
    field_simp [hβ0.ne', (sub_pos.mpr hβ1).ne', hr.pos_c.ne', hBh_pos.ne']
  linarith

/-- Repaired expected feasibility convergence bound for the convex-objective SMBA average
`\hat{x}_k` (`1 ≤ k`):
`𝔼[dist^2(\hat{x}_k, X)] ≤ (2 α₀ c B_h^2 / (β (1 - β))) * (‖x₀ - x̄₀‖^2 / S_k +`
`\hat{C}_{β, B_f, B_h} (∑_{t < k} α_t^2) / S_k)`. -/
theorem th_convex_case2SMBA_feas {Y X : Set E} {hneX : X.Nonempty} {hclX : IsClosed X}
    {hconvX : Convex ℝ X} (hneY : Y.Nonempty) (hclY : IsClosed Y) (hconvY : Convex ℝ Y)
    {f : E → ℝ} (hneXStar : (optSet X f).Nonempty) {gf : E → E}
    (hsF : IsStrongSubgradOn Y 0 f gf) {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    {α : ℕ → ℝ} {β : ℝ} {x₀ : E} (hx₀ : x₀ ∈ Y) {ξ : ℕ → S → Ω} {P : Measure Ω}
    {μ : Measure S} (hξ : IsIIDSample ξ P μ) (hX : X = feasibleSet Y h)
    (hs : IsSmoothConstraint Y h gh L) (hh : ∀ η : Ω, ConvexOn ℝ Y (fun z ↦ h z η))
    {c : ℝ} (hr : IsLinearRegular Y X P h c) (hβ0 : 0 < β) (hβ1 : β < 1) (hα : ∀ t : ℕ, 0 < α t)
    (hα_anti : Antitone α) (hm_f : Measurable f) (hm_gf : Measurable gf)
    (hm_h : Measurable (Function.uncurry h)) (hm_gh : Measurable (Function.uncurry gh))
    (hm_L : Measurable L) {B_f_bar B_f B_h M_h L_max : ℝ}
    (hb : IsBoundedSMBA Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β x₀ ξ
      B_f_bar B_f B_h M_h) (hL_max : ∀ η : Ω, L η ≤ L_max)
    (hBh_pos : 0 < smbaBhSq B_h M_h L_max) {k : ℕ} (hk : 1 ≤ k) :
    ∫ s, Metric.infDist
        (smbaWeightedAvgX Y hneY hclY hconvY gf h gh L α β α x₀ (fun t ↦ ξ t s) k) X ^ 2 ∂μ ≤
      (2 * α 0 * c * smbaBhSq B_h M_h L_max / (β * (1 - β))) *
        (‖x₀ - hilbertProj (optSet X f) hneXStar
              (isClosed_optSet_feasible hclX (hX ▸ feasibleSet_subset_left Y h) hsF hneXStar)
              (convex_optSet_feasible hconvY hconvX (hX ▸ feasibleSet_subset_left Y h) hsF)
              x₀‖ ^ 2 /
            smbaWeightSum α k +
          smbaHatConst c B_h M_h L_max B_f B_f_bar β *
            (smbaWeightSqSum α k / smbaWeightSum α k)) := by
  have : IsProbabilityMeasure μ := hξ.isProbabilityMeasure_left
  have hSpos : 0 < smbaWeightSum α k := smbaWeightSum_pos_of_pos hα hk
  have hSnn : ∀ t < k, 0 ≤ α t := fun t _ ↦ (hα t).le
  let xBar : E → E := hilbertProj (optSet X f) hneXStar
    (isClosed_optSet_feasible hclX (hX ▸ feasibleSet_subset_left Y h) hsF hneXStar)
    (convex_optSet_feasible hconvY hconvX (hX ▸ feasibleSet_subset_left Y h) hsF)
  let D : ℕ → ℝ := fun t ↦ ∫ s, ‖smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀
    (fun j ↦ ξ j s) t - xBar (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀
      (fun j ↦ ξ j s) t)‖ ^ 2 ∂μ
  set η : ℝ := β * (1 - β) / (2 * c * smbaBhSq B_h M_h L_max)
  have hη : 0 < η := div_pos (mul_pos hβ0 (sub_pos.mpr hβ1))
    (mul_pos (mul_pos two_pos hr.pos_c) hBh_pos)
  have hstep : ∀ t : ℕ,
      (η / α 0) * (α t * ∫ s, Metric.infDist
          (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) t) X ^ 2 ∂μ) ≤
        D t - D (t + 1) + smbaHatConst c B_h M_h L_max B_f B_f_bar β * (α t) ^ 2 := fun t ↦ by
    have hstep_t := th_convex_step_feas hneY hclY hconvY hneXStar hsF hx₀ hξ hX hs hh hr hβ0 hβ1
      hα hm_f hm_gf hm_h hm_gh hm_L hb hL_max hBh_pos t
    have hd_nn : 0 ≤ ∫ s, Metric.infDist
        (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) t) X ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hratio : α t / α 0 ≤ 1 := (div_le_one (hα 0)).mpr (hα_anti (Nat.zero_le t))
    have hmono : (η / α 0) * (α t * ∫ s, Metric.infDist
          (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) t) X ^ 2 ∂μ) ≤
        η * ∫ s, Metric.infDist
          (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) t) X ^ 2 ∂μ := by
      have heq : (η / α 0) * (α t * ∫ s, Metric.infDist
            (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) t) X ^ 2 ∂μ) =
          (α t / α 0) * (η * ∫ s, Metric.infDist
            (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) t) X ^ 2 ∂μ) := by
        ring
      rw [heq]
      exact mul_le_of_le_one_left (mul_nonneg hη.le hd_nn) hratio
    dsimp only [D, η, xBar] at hstep_t hmono ⊢
    linarith
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range k) ↦ hstep t
  have hD0 : D 0 = ‖x₀ - xBar x₀‖ ^ 2 := by
    simp only [D, smbaSeqX_zero, integral_const, probReal_univ, one_smul]
  have hDk_nn : 0 ≤ D k := integral_nonneg fun _ ↦ sq_nonneg _
  rw [Finset.sum_add_distrib, sum_range_sub_succ D k, ← Finset.mul_sum, ← Finset.mul_sum,
    ← smbaWeightSqSum_def] at hsum
  have hbound_sum : (η / α 0) * ∑ t ∈ Finset.range k, α t * ∫ s, Metric.infDist
        (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) t) X ^ 2 ∂μ ≤
      ‖x₀ - xBar x₀‖ ^ 2 +
        smbaHatConst c B_h M_h L_max B_f B_f_bar β * smbaWeightSqSum α k := by
    linarith
  have hdist_int := integrable_infDist_sq_smbaWeightedAvgX hξ hX hs hh hβ0.le hβ1.le hm_gf hm_h
    hm_gh hm_L hb hSnn hSpos
  have hproj_int := integrable_norm_smbaWeightedAvgX_sub_proj_sq hξ hX hs hh hβ0.le hβ1.le hm_gf
    hm_h hm_gh hm_L hb hSnn hSpos
  have hd_int : ∀ t ∈ Finset.range k, Integrable (fun s ↦ α t * Metric.infDist
      (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) t) X ^ 2) μ := fun t _ ↦
    (integrable_infDist_sq_smbaSeqX hξ hX hs hh hβ0.le hβ1.le hm_gf hm_h hm_gh hm_L hb
      t).const_mul (α t)
  have hrhs_int : Integrable (fun s ↦ (smbaWeightSum α k)⁻¹ * ∑ t ∈ Finset.range k,
      α t * Metric.infDist
        (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) t) X ^ 2) μ :=
    (integrable_finsetSum (Finset.range k) hd_int).const_mul (smbaWeightSum α k)⁻¹
  have h1 := integral_mono hdist_int hproj_int fun s ↦
    infDist_sq_smbaWeightedAvgX_le Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β x₀
      (fun j ↦ ξ j s) hSnn hSpos
  have h2 := integral_mono hproj_int hrhs_int fun s ↦
    norm_smbaWeightedAvgX_sub_proj_sq_le Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β x₀
      (fun j ↦ ξ j s) hSnn hSpos
  have hrhs_eq : ∫ s, (smbaWeightSum α k)⁻¹ * ∑ t ∈ Finset.range k, α t * Metric.infDist
        (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) t) X ^ 2 ∂μ =
      (smbaWeightSum α k)⁻¹ * ∑ t ∈ Finset.range k, α t * ∫ s, Metric.infDist
        (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) t) X ^ 2 ∂μ := by
    rw [integral_const_mul, integral_finsetSum (Finset.range k) hd_int]
    congr 1
    exact Finset.sum_congr rfl fun t _ ↦ integral_const_mul _ _
  have h3 : ∫ s, Metric.infDist
        (smbaWeightedAvgX Y hneY hclY hconvY gf h gh L α β α x₀ (fun t ↦ ξ t s) k) X ^ 2 ∂μ ≤
      (smbaWeightSum α k)⁻¹ * ∑ t ∈ Finset.range k, α t * ∫ s, Metric.infDist
        (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) t) X ^ 2 ∂μ :=
    h1.trans (h2.trans_eq hrhs_eq)
  have hfactor : 0 ≤ α 0 / (η * smbaWeightSum α k) :=
    div_nonneg (hα 0).le (mul_pos hη hSpos).le
  have hmul_sum := mul_le_mul_of_nonneg_left hbound_sum hfactor
  have hleft_eq : α 0 / (η * smbaWeightSum α k) *
        ((η / α 0) * ∑ t ∈ Finset.range k, α t * ∫ s, Metric.infDist
          (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) t) X ^ 2 ∂μ) =
      (smbaWeightSum α k)⁻¹ * ∑ t ∈ Finset.range k, α t * ∫ s, Metric.infDist
        (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun j ↦ ξ j s) t) X ^ 2 ∂μ := by
    field_simp [(hα 0).ne', hη.ne', hSpos.ne']
  have hright_eq : α 0 / (η * smbaWeightSum α k) *
        (‖x₀ - xBar x₀‖ ^ 2 +
          smbaHatConst c B_h M_h L_max B_f B_f_bar β * smbaWeightSqSum α k) =
      (2 * α 0 * c * smbaBhSq B_h M_h L_max / (β * (1 - β))) *
        (‖x₀ - xBar x₀‖ ^ 2 / smbaWeightSum α k +
          smbaHatConst c B_h M_h L_max B_f B_f_bar β *
            (smbaWeightSqSum α k / smbaWeightSum α k)) := by
    dsimp only [η]
    field_simp [(hα 0).ne', hSpos.ne', hr.pos_c.ne', hBh_pos.ne', hβ0.ne',
      (sub_pos.mpr hβ1).ne']
  rw [hleft_eq] at hmul_sum
  dsimp only [xBar] at hmul_sum hright_eq
  linarith

/-- Combined expected optimality and repaired feasibility convergence bounds for the `α`-weighted
ergodic SMBA average `\hat{x}_k` (`1 ≤ k`). -/
theorem th_convex_case2SMBA {Y X : Set E} {hneX : X.Nonempty} {hclX : IsClosed X}
    {hconvX : Convex ℝ X} (hneY : Y.Nonempty) (hclY : IsClosed Y) (hconvY : Convex ℝ Y)
    {f : E → ℝ} (hneXStar : (optSet X f).Nonempty) {gf : E → E}
    (hsF : IsStrongSubgradOn Y 0 f gf) {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    {α : ℕ → ℝ} {β : ℝ} {x₀ : E} (hx₀ : x₀ ∈ Y) {ξ : ℕ → S → Ω} {P : Measure Ω}
    {μ : Measure S} (hξ : IsIIDSample ξ P μ) (hX : X = feasibleSet Y h)
    (hs : IsSmoothConstraint Y h gh L) (hh : ∀ η : Ω, ConvexOn ℝ Y (fun z ↦ h z η))
    {c : ℝ} (hr : IsLinearRegular Y X P h c) (hβ0 : 0 < β) (hβ1 : β < 1) (hα : ∀ t : ℕ, 0 < α t)
    (hα_anti : Antitone α) (hm_f : Measurable f) (hm_gf : Measurable gf)
    (hm_h : Measurable (Function.uncurry h)) (hm_gh : Measurable (Function.uncurry gh))
    (hm_L : Measurable L) {B_f_bar B_f B_h M_h L_max : ℝ}
    (hb : IsBoundedSMBA Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β x₀ ξ
      B_f_bar B_f B_h M_h) (hL_max : ∀ η : Ω, L η ≤ L_max)
    (hBh_pos : 0 < smbaBhSq B_h M_h L_max) {k : ℕ} (hk : 1 ≤ k) :
    ∫ s, (f (smbaWeightedAvgX Y hneY hclY hconvY gf h gh L α β α x₀ (fun t ↦ ξ t s) k) -
          optVal X f) ∂μ ≤
        ‖x₀ - hilbertProj (optSet X f) hneXStar
          (isClosed_optSet_feasible hclX (hX ▸ feasibleSet_subset_left Y h) hsF hneXStar)
          (convex_optSet_feasible hconvY hconvX (hX ▸ feasibleSet_subset_left Y h) hsF) x₀‖ ^ 2 /
            (2 * smbaWeightSum α k) +
          smbaConvConst c B_h M_h L_max β * B_f ^ 2 *
            (smbaWeightSqSum α k / (2 * smbaWeightSum α k)) ∧
      ∫ s, Metric.infDist
          (smbaWeightedAvgX Y hneY hclY hconvY gf h gh L α β α x₀ (fun t ↦ ξ t s) k) X ^ 2 ∂μ ≤
        (2 * α 0 * c * smbaBhSq B_h M_h L_max / (β * (1 - β))) *
          (‖x₀ - hilbertProj (optSet X f) hneXStar
              (isClosed_optSet_feasible hclX (hX ▸ feasibleSet_subset_left Y h) hsF hneXStar)
              (convex_optSet_feasible hconvY hconvX (hX ▸ feasibleSet_subset_left Y h) hsF)
              x₀‖ ^ 2 /
              smbaWeightSum α k +
            smbaHatConst c B_h M_h L_max B_f B_f_bar β *
              (smbaWeightSqSum α k / smbaWeightSum α k)) :=
  ⟨th_convex_case2SMBA_opt hneY hclY hconvY hneXStar hsF hx₀ hξ hX hs hh hr hβ0 hβ1 hα hα_anti
      hm_f hm_gf hm_h hm_gh hm_L hb hL_max hBh_pos hk,
    th_convex_case2SMBA_feas hneY hclY hconvY hneXStar hsF hx₀ hξ hX hs hh hr hβ0 hβ1 hα hα_anti
      hm_f hm_gf hm_h hm_gh hm_L hb hL_max hBh_pos hk⟩

end ConvexErgodicBounds

end Papers.arxiv_2402_15016

end
