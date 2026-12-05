module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Guillermo Garrido, Pedro Pérez-Aros,
   Emilio Vilches, "A Newton-Like Dynamical System for Nonsmooth and Nonconvex Optimization",
   arXiv:2412.05952, https://arxiv.org/abs/2412.05952. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05952.GlobalExistence
public import Papers.arxiv_2412_05952.MetricSubregularity
public import Papers.arxiv_2412_05952.KurdykaLojasiewicz
public import Papers.arxiv_2412_05952.Counterexamples

import Papers.arxiv_2412_05952.Tightness
import PaperLib.Analysis.ODE.LebesgueGronwall
import PaperLib.Analysis.Variational.HilbertCurveCalculus
import PaperLib.Optimization.VariationalAnalysis.LimitingCoincidence
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Main Well-Posedness Theorem, Literal `Uniq1` Disproof, and Joint Witnesses (`arXiv:2412.05952`)

Proves Theorem `main_theorem_prox_reg` (Claims 8 and 9 of Appendix B in
*A Newton-Like Dynamical System for Nonsmooth and Nonconvex Optimization*, `arXiv:2412.05952`),
along with:
- repaired `Uniq1` (`IsLinearMap ℝ F ∧ (∀ u v, ⟪F u, v⟫_ℝ = ⟪u, F v⟫_ℝ) ∧ φ₂ = 0`) and `Uniq2`
  (`IsC1PlusOn φ₁ Ω ∧ φ₂ = 0`);
- full-horizon disproof `disproof_uniq1_literal` (and non-vacuity `nonvacuity_uniq1_literal`)
  showing why literal `Uniq1` (`F` linear and `DF` `ρ`-lower-definite, without self-adjointness)
  fails in `ℝ³` even for convex Lipschitz `φ₁` and `φ₂ = 0`;
- unconditional non-degenerate joint-hypothesis witnesses for `main_theorem_prox_reg`,
  `rateundermetric_reg`, and `thm_KL`.

All declarations live in `namespace Papers.arxiv_2412_05952` and use strictly standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter MeasureTheory Metric Set Topology VariationalAnalysis
open scoped NNReal InnerProductSpace

namespace Papers.arxiv_2412_05952

section UniquenessAndMainTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma continuousOn_Ici_of_ac_main {x : ℝ → E}
    (hx_ac : ∀ b ≥ (0 : ℝ), ODE.IsAbsolutelyContinuousOn x 0 b) :
    ContinuousOn x (Ici (0 : ℝ)) := by
  intro t ht
  have hb : 0 ≤ t + 1 := by linarith [mem_Ici.1 ht]
  have hcwa : ContinuousWithinAt x (Icc 0 (t + 1)) t :=
    (hx_ac (t + 1) hb).continuousOn hb t ⟨mem_Ici.1 ht, by linarith⟩
  have hmem : Icc (0 : ℝ) (t + 1) ∈ 𝓝[Ici (0 : ℝ)] t :=
    Filter.mem_of_superset (inter_mem_nhdsWithin (Ici (0 : ℝ)) (Iio_mem_nhds (lt_add_one t)))
      fun _ ⟨hs0, hs1⟩ ↦ ⟨hs0, hs1.le⟩
  exact hcwa.mono_left (nhdsWithin_le_iff.2 hmem)

private lemma innerErealClarkeSubdiff_eq_singleton_of_isC1PlusAt_main
    {φ : E → ℝ} {z : E} (hφ : IsC1PlusAt φ z) :
    VariationalAnalysis.innerErealClarkeSubdiff (fun u ↦ (φ u : EReal)) z = {gradient φ z} := by
  obtain ⟨hdiff_nhds, _, U, hU, hLip⟩ := isC1PlusAt_iff.1 hφ
  have hgrad_cont : ContinuousAt (gradient φ) z :=
    hLip.continuousOn.continuousAt hU
  have hfd_nhds : ∀ᶠ y in 𝓝 z, HasFDerivAt φ (innerSL ℝ (gradient φ y)) y :=
    hdiff_nhds.mono fun y hy ↦ by
      have hg := hasGradientAt_iff_hasFDerivAt.1 hy.hasGradientAt
      convert hg using 1
      ext w; simp
  have hcont_dual : ContinuousAt (fun y ↦ innerSL ℝ (gradient φ y)) z :=
    (innerSL ℝ : E →L[ℝ] StrongDual ℝ E).continuous.continuousAt.comp hgrad_cont
  have hstrict : HasStrictFDerivAt φ (innerSL ℝ (gradient φ z)) z :=
    hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt hfd_nhds hcont_dual
  have hlip_z : VariationalAnalysis.IsLocallyLipschitzAt φ z := by
    obtain ⟨K, s, hs, hKs⟩ := hstrict.exists_lipschitzOnWith
    exact ⟨(K : ℝ),
      VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2 ⟨s, hs, hKs⟩⟩
  rw [VariationalAnalysis.innerErealClarkeSubdiff_coe_eq_clarkeGradSubdiff hlip_z]
  exact hstrict.clarkeGradSubdiff_eq_singleton

omit [FiniteDimensional ℝ E] in
/-- If `φ₁ =ᶠ[𝓝 z] ψ` and both are finite near `z`, their `horizonSubdiff`s at `z` agree. -/
private lemma horizonSubdiff_congr_nhds {φ₁ ψ : E → EReal} {z : E} (hfg : φ₁ =ᶠ[𝓝 z] ψ) :
    VariationalAnalysis.horizonSubdiff φ₁ z = VariationalAnalysis.horizonSubdiff ψ z := by
  suffices hsub : ∀ {a b : E → EReal}, a =ᶠ[𝓝 z] b →
      VariationalAnalysis.horizonSubdiff a z ⊆ VariationalAnalysis.horizonSubdiff b z from
    Subset.antisymm (hsub hfg) (hsub hfg.symm)
  intro a b hab ξ ⟨hbot, htop, u, η, t, ht_pos, ht0, hmem, hu, hval, htη⟩
  obtain ⟨s, hs_eq, hs_open, hzs⟩ := _root_.eventually_nhds_iff.1 hab
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (hs_open.mem_nhds hzs))
  have hz_eq : a z = b z := hs_eq z hzs
  refine ⟨hz_eq ▸ hbot, hz_eq ▸ htop, fun n ↦ u (n + N), fun n ↦ η (n + N),
    fun n ↦ t (n + N), fun n ↦ ht_pos (n + N), ht0.comp (tendsto_add_atTop_nat N),
    fun n ↦ ?_, hu.comp (tendsto_add_atTop_nat N), ?_, htη.comp (tendsto_add_atTop_nat N)⟩
  · have hev : a =ᶠ[𝓝 (u (n + N))] b :=
      _root_.eventually_nhds_iff.2 ⟨s, hs_eq, hs_open, hN (n + N) (Nat.le_add_left N n)⟩
    have hfre : VariationalAnalysis.frechetSubdiff a (u (n + N)) =
        VariationalAnalysis.frechetSubdiff b (u (n + N)) := by
      ext ζ
      simp only [VariationalAnalysis.mem_frechetSubdiff_iff, hev.eq_of_nhds]
      exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦
        eventually_congr (hev.mono fun _ hy ↦ by rw [hy])
    exact hfre ▸ hmem (n + N)
  · exact (hz_eq ▸ hval.comp (tendsto_add_atTop_nat N)).congr fun n ↦ by
      dsimp only [Function.comp_apply]; rw [hs_eq _ (hN (n + N) (Nat.le_add_left N n))]

/-- For `φ₁ : E → EReal` finite and `C^{1,+}` on `Ω` (meaning `fun z ↦ (φ₁ z).toReal` is `C^{1,+}`
on `Ω`), `∂φ₁(z) = {∇((φ₁ ·).toReal) z}` for every `z ∈ Ω`. -/
private lemma innerErealClarkeSubdiff_eq_singleton_of_isC1PlusOn_real
    {φ₁ : E → EReal} {Ω : Set E}
    (hbot : ∀ z, φ₁ z ≠ ⊥) (hlsc : LowerSemicontinuous φ₁)
    (hc1 : IsC1PlusOn (fun z ↦ (φ₁ z).toReal) Ω)
    (hΩ : IsOpen Ω)
    (hfin : ∀ z ∈ Ω, φ₁ z ≠ ⊤) {z : E} (hz : z ∈ Ω) :
    VariationalAnalysis.innerErealClarkeSubdiff φ₁ z =
      {gradient (fun u ↦ (φ₁ u).toReal) z} := by
  let g : E → ℝ := fun u ↦ (φ₁ u).toReal
  have hg_ev : φ₁ =ᶠ[𝓝 z] (fun u ↦ (g u : EReal)) :=
    Filter.eventually_of_mem (hΩ.mem_nhds hz) fun u hu ↦
      (EReal.coe_toReal (hfin u hu) (hbot u)).symm
  have hc1_at : IsC1PlusAt g z := isC1PlusOn_iff.1 hc1 z hz
  obtain ⟨hdiff_nhds, _, U, hU, hLip⟩ := isC1PlusAt_iff.1 hc1_at
  have hgrad_cont : ContinuousAt (gradient g) z := hLip.continuousOn.continuousAt hU
  have hfd_nhds : ∀ᶠ y in 𝓝 z, HasFDerivAt g (innerSL ℝ (gradient g y)) y :=
    hdiff_nhds.mono fun y hy ↦ by
      have hg := hasGradientAt_iff_hasFDerivAt.1 hy.hasGradientAt
      convert hg using 1; ext w; simp
  have hcont_dual : ContinuousAt (fun y ↦ innerSL ℝ (gradient g y)) z :=
    (innerSL ℝ : E →L[ℝ] StrongDual ℝ E).continuous.continuousAt.comp hgrad_cont
  have hstrict : HasStrictFDerivAt g (innerSL ℝ (gradient g z)) z :=
    hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt hfd_nhds hcont_dual
  have hlip_z : VariationalAnalysis.IsLocallyLipschitzAt g z := by
    obtain ⟨K, s, hs, hKs⟩ := hstrict.exists_lipschitzOnWith
    exact ⟨(K : ℝ),
      VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2 ⟨s, hs, hKs⟩⟩
  have hloc_φ : VariationalAnalysis.IsLocallyLowerSemicontinuousAt φ₁ z :=
    hlsc.isLocallyLowerSemicontinuousAt (hbot z) (hfin z hz)
  have hloc_g : VariationalAnalysis.IsLocallyLowerSemicontinuousAt (fun u ↦ (g u : EReal)) z :=
    hlip_z.isLocallyLowerSemicontinuousAt_coe
  have hlim_eq : VariationalAnalysis.innerLimitingSubdiff φ₁ z =
      VariationalAnalysis.innerLimitingSubdiff (fun u ↦ (g u : EReal)) z :=
    VariationalAnalysis.innerLimitingSubdiff_congr_nhds hg_ev
  have hhor_eq : VariationalAnalysis.innerHorizonSubdiff φ₁ z =
      VariationalAnalysis.innerHorizonSubdiff (fun u ↦ (g u : EReal)) z := by
    ext v
    simp only [VariationalAnalysis.mem_innerHorizonSubdiff_iff, horizonSubdiff_congr_nhds hg_ev]
  have hsub_eq : VariationalAnalysis.innerErealClarkeSubdiff φ₁ z =
      VariationalAnalysis.innerErealClarkeSubdiff (fun u ↦ (g u : EReal)) z := by
    rw [VariationalAnalysis.innerErealClarkeSubdiff_eq_closure_convexHull_add hloc_φ,
      VariationalAnalysis.innerErealClarkeSubdiff_eq_closure_convexHull_add hloc_g,
      hlim_eq, hhor_eq]
  rw [hsub_eq, VariationalAnalysis.innerErealClarkeSubdiff_coe_eq_clarkeGradSubdiff hlip_z]
  exact hstrict.clarkeGradSubdiff_eq_singleton

/-- Uniqueness under `Uniq2`: if `φ₁` is finite (`≠ ⊤`) on `Ω` and `C^{1,+}` on `Ω` (meaning
`(φ₁ ·).toReal` is `C^{1,+}` on `Ω`) and `φ₂ = 0`, any two Newton solutions staying in `Ω`
coincide everywhere on `[0, ∞)`. -/
theorem unique_of_uniq2 {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E} {x₀ : E} {Ω : Set E}
    {ρ : ℝ} (hstand : StandingAssumptions φ₁ φ₂ F x₀ Ω) (hρ : 0 < ρ)
    (hld : IsLowerDefiniteOn F Ω ρ)
    (hfin : ∀ z ∈ Ω, φ₁ z ≠ ⊤) (hc1 : IsC1PlusOn (fun z ↦ (φ₁ z).toReal) Ω) (hφ₂ : φ₂ = 0)
    {x₁ x₂ : ℝ → E}
    (hx₁ : IsNewtonSolution φ₁ φ₂ F x₀ x₁) (hx₁_mem : ∀ t ≥ (0 : ℝ), x₁ t ∈ Ω)
    (hx₂ : IsNewtonSolution φ₁ φ₂ F x₀ x₂) (hx₂_mem : ∀ t ≥ (0 : ℝ), x₂ t ∈ Ω) :
    ∀ t ≥ (0 : ℝ), x₁ t = x₂ t := by
  subst hφ₂
  obtain ⟨v₁, w₁, _, hv₁_ae, hF₁⟩ :=
    equivalence_prop_to_integral hstand.lipF hx₁ hx₁_mem
  obtain ⟨v₂, w₂, _, hv₂_ae, hF₂⟩ :=
    equivalence_prop_to_integral hstand.lipF hx₂ hx₂_mem
  let g : E → ℝ := fun z ↦ (φ₁ z).toReal
  have hx₁_ac := (isNewtonSolution_iff.1 hx₁).2.1
  have hx₂_ac := (isNewtonSolution_iff.1 hx₂).2.1
  have hx₁_cont := continuousOn_Ici_of_ac_main hx₁_ac
  have hx₂_cont := continuousOn_Ici_of_ac_main hx₂_ac
  have hx₁₀ : x₁ 0 = x₀ := (isNewtonSolution_iff.1 hx₁).1
  have hx₂₀ : x₂ 0 = x₀ := (isNewtonSolution_iff.1 hx₂).1
  have hv₁_eq : ∀ᵐ s ∂(volume.restrict (Ici (0 : ℝ))), v₁ s = gradient g (x₁ s) := by
    filter_upwards [hv₁_ae, ae_restrict_mem measurableSet_Ici] with s hs_sub hs_mem
    have hsing := innerErealClarkeSubdiff_eq_singleton_of_isC1PlusOn_real hstand.ne_bot
      hstand.lsc₁ hc1 hstand.isOpen_Ω hfin (hx₁_mem s hs_mem)
    have hs1 := hs_sub.1
    rw [hsing, mem_singleton_iff] at hs1
    exact hs1
  have hw₁_eq : ∀ᵐ s ∂(volume.restrict (Ici (0 : ℝ))), w₁ s = 0 :=
    hv₁_ae.mono fun s hs ↦ by
      have h0 := hs.2
      rwa [VariationalAnalysis.clarkeGradSubdiff_zero, mem_singleton_iff] at h0
  have hv₂_eq : ∀ᵐ s ∂(volume.restrict (Ici (0 : ℝ))), v₂ s = gradient g (x₂ s) := by
    filter_upwards [hv₂_ae, ae_restrict_mem measurableSet_Ici] with s hs_sub hs_mem
    have hsing := innerErealClarkeSubdiff_eq_singleton_of_isC1PlusOn_real hstand.ne_bot
      hstand.lsc₁ hc1 hstand.isOpen_Ω hfin (hx₂_mem s hs_mem)
    have hs1 := hs_sub.1
    rw [hsing, mem_singleton_iff] at hs1
    exact hs1
  have hw₂_eq : ∀ᵐ s ∂(volume.restrict (Ici (0 : ℝ))), w₂ s = 0 :=
    hv₂_ae.mono fun s hs ↦ by
      have h0 := hs.2
      rwa [VariationalAnalysis.clarkeGradSubdiff_zero, mem_singleton_iff] at h0
  have hF₁_g : ∀ t ≥ (0 : ℝ), F (x₁ t) = F x₀ - ∫ s in (0 : ℝ)..t, gradient g (x₁ s) := by
    intro t ht
    have h1 := hF₁ t ht
    have h2 : ∫ s in (0 : ℝ)..t, (v₁ s + w₁ s) = ∫ s in (0 : ℝ)..t, gradient g (x₁ s) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae := ae_restrict_of_ae_restrict_of_subset
        (fun s (hs : s ∈ Ioc (0 : ℝ) t) ↦ Set.mem_Ici.2 hs.1.le) (hv₁_eq.and hw₁_eq)
      rw [ae_restrict_iff' measurableSet_Ioc] at hae
      filter_upwards [hae] with s hs_imp hs_uIoc
      rw [uIoc_of_le ht] at hs_uIoc
      rcases hs_imp hs_uIoc with ⟨hv, hw⟩
      simp [hv, hw]
    rwa [h2] at h1
  have hF₂_g : ∀ t ≥ (0 : ℝ), F (x₂ t) = F x₀ - ∫ s in (0 : ℝ)..t, gradient g (x₂ s) := by
    intro t ht
    have h1 := hF₂ t ht
    have h2 : ∫ s in (0 : ℝ)..t, (v₂ s + w₂ s) = ∫ s in (0 : ℝ)..t, gradient g (x₂ s) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae := ae_restrict_of_ae_restrict_of_subset
        (fun s (hs : s ∈ Ioc (0 : ℝ) t) ↦ Set.mem_Ici.2 hs.1.le) (hv₂_eq.and hw₂_eq)
      rw [ae_restrict_iff' measurableSet_Ioc] at hae
      filter_upwards [hae] with s hs_imp hs_uIoc
      rw [uIoc_of_le ht] at hs_uIoc
      rcases hs_imp hs_uIoc with ⟨hv, hw⟩
      simp [hv, hw]
    rwa [h2] at h1
  by_contra hne
  push Not at hne
  obtain ⟨t₀, ht₀, hxt₀⟩ := hne
  let S : Set ℝ := {s ∈ Ici (0 : ℝ) | x₁ s ≠ x₂ s}
  have hS_ne : S.Nonempty := ⟨t₀, ht₀, hxt₀⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1⟩
  set T : ℝ := sInf S
  have hT_nn : 0 ≤ T := le_csInf hS_ne fun _ h ↦ h.1
  have h_eq_below : ∀ s ∈ Ico (0 : ℝ) T, x₁ s = x₂ s := fun s hs ↦ by
    by_contra hs_ne
    exact (not_lt_of_ge (csInf_le hS_bdd ⟨hs.1, hs_ne⟩)) hs.2
  have hxT_eq : x₁ T = x₂ T := by
    rcases eq_or_lt_of_le hT_nn with h0 | hT_pos
    · rw [← h0, hx₁₀, hx₂₀]
    · have hev : x₁ =ᶠ[𝓝[<] T] x₂ := by
        filter_upwards [Ioo_mem_nhdsLT hT_pos] with s hs
        exact h_eq_below s ⟨hs.1.le, hs.2⟩
      have h1 : Tendsto x₁ (𝓝[<] T) (𝓝 (x₁ T)) :=
        (hx₁_cont T hT_nn).tendsto.mono_left (le_inf nhdsWithin_le_nhds
          (le_principal_iff.2 (mem_of_superset (Ioo_mem_nhdsLT hT_pos) fun s hs ↦ hs.1.le)))
      have h2 : Tendsto x₂ (𝓝[<] T) (𝓝 (x₂ T)) :=
        (hx₂_cont T hT_nn).tendsto.mono_left (le_inf nhdsWithin_le_nhds
          (le_principal_iff.2 (mem_of_superset (Ioo_mem_nhdsLT hT_pos) fun s hs ↦ hs.1.le)))
      exact tendsto_nhds_unique h1 (h2.congr' hev.symm)
  set xBar : E := x₁ T
  have hxBar_mem : xBar ∈ Ω := hx₁_mem T hT_nn
  have hF_lip_bar : ∃ U ∈ 𝓝 xBar, IsLocallyLipschitzOn F U :=
    ⟨Ω, hstand.isOpen_Ω.mem_nhds hxBar_mem, hstand.lipF⟩
  have hF_ld_bar : ∃ V ∈ 𝓝 xBar, IsLowerDefiniteOn F V ρ :=
    ⟨Ω, hstand.isOpen_Ω.mem_nhds hxBar_mem, hld⟩
  have hg_at : IsC1PlusAt g xBar := isC1PlusOn_iff.1 hc1 xBar hxBar_mem
  obtain ⟨δ, hδ, z, hz0, _, _, _, _, hz_uniq⟩ :=
    lemma_local_solution hρ hF_lip_bar hF_ld_bar hg_at
  have hy1_rep : ∀ t ∈ Icc (0 : ℝ) δ,
      F (x₁ (T + t)) = F xBar - ∫ s in (0 : ℝ)..t, gradient g (x₁ (T + s)) := fun t ht ↦ by
    have hT_int := hF₁_g T hT_nn
    have hTt_int := hF₁_g (T + t) (by linarith [ht.1])
    have hi1 : IntervalIntegrable (fun s ↦ gradient g (x₁ s)) volume 0 T := by
      have hx₁_T : ContinuousOn (fun s ↦ gradient g (x₁ s)) (uIcc 0 T) := by
        rw [uIcc_of_le hT_nn]
        intro s hs
        have hloc := isC1PlusOn_iff.1 hc1 (x₁ s) (hx₁_mem s hs.1)
        obtain ⟨_, _, U, hU, hLip⟩ := isC1PlusAt_iff.1 hloc
        exact ((hLip.continuousOn.continuousAt hU).comp_continuousWithinAt
          ((hx₁_cont.mono Icc_subset_Ici_self) s hs))
      exact hx₁_T.intervalIntegrable
    have hi2 : IntervalIntegrable (fun s ↦ gradient g (x₁ s)) volume T (T + t) := by
      have hx₁_Tt : ContinuousOn (fun s ↦ gradient g (x₁ s)) (uIcc T (T + t)) := by
        rw [uIcc_of_le (by linarith [ht.1])]
        intro s hs
        have hs0 : 0 ≤ s := hT_nn.trans hs.1
        have hloc := isC1PlusOn_iff.1 hc1 (x₁ s) (hx₁_mem s hs0)
        obtain ⟨_, _, U, hU, hLip⟩ := isC1PlusAt_iff.1 hloc
        exact ((hLip.continuousOn.continuousAt hU).comp_continuousWithinAt
          ((hx₁_cont.mono (show Icc T (T + t) ⊆ Ici 0 from fun _ h ↦ hT_nn.trans h.1)) s hs))
      exact hx₁_Tt.intervalIntegrable
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have hshift : ∫ s in T..(T + t), gradient g (x₁ s) =
        ∫ s in (0 : ℝ)..t, gradient g (x₁ (T + s)) := by
      have hc := intervalIntegral.integral_comp_add_right (fun s ↦ gradient g (x₁ s)) T
        (a := 0) (b := t)
      rw [zero_add] at hc
      have hcomm : (∫ s in (0 : ℝ)..t, gradient g (x₁ (s + T))) =
          ∫ s in (0 : ℝ)..t, gradient g (x₁ (T + s)) :=
        intervalIntegral.integral_congr fun s _ ↦ by rw [add_comm]
      rw [← hcomm, hc, add_comm t T]
    rw [hTt_int, ← hsplit, hshift, hT_int]
    abel
  have hy2_rep : ∀ t ∈ Icc (0 : ℝ) δ,
      F (x₂ (T + t)) = F xBar - ∫ s in (0 : ℝ)..t, gradient g (x₂ (T + s)) := fun t ht ↦ by
    have hT_int : F xBar = F x₀ - ∫ s in (0 : ℝ)..T, gradient g (x₂ s) := by
      have h := hF₂_g T hT_nn
      rwa [← hxT_eq] at h
    have hTt_int := hF₂_g (T + t) (by linarith [ht.1])
    have hi1 : IntervalIntegrable (fun s ↦ gradient g (x₂ s)) volume 0 T := by
      have hx₂_T : ContinuousOn (fun s ↦ gradient g (x₂ s)) (uIcc 0 T) := by
        rw [uIcc_of_le hT_nn]
        intro s hs
        have hloc := isC1PlusOn_iff.1 hc1 (x₂ s) (hx₂_mem s hs.1)
        obtain ⟨_, _, U, hU, hLip⟩ := isC1PlusAt_iff.1 hloc
        exact ((hLip.continuousOn.continuousAt hU).comp_continuousWithinAt
          ((hx₂_cont.mono Icc_subset_Ici_self) s hs))
      exact hx₂_T.intervalIntegrable
    have hi2 : IntervalIntegrable (fun s ↦ gradient g (x₂ s)) volume T (T + t) := by
      have hx₂_Tt : ContinuousOn (fun s ↦ gradient g (x₂ s)) (uIcc T (T + t)) := by
        rw [uIcc_of_le (by linarith [ht.1])]
        intro s hs
        have hs0 : 0 ≤ s := hT_nn.trans hs.1
        have hloc := isC1PlusOn_iff.1 hc1 (x₂ s) (hx₂_mem s hs0)
        obtain ⟨_, _, U, hU, hLip⟩ := isC1PlusAt_iff.1 hloc
        exact ((hLip.continuousOn.continuousAt hU).comp_continuousWithinAt
          ((hx₂_cont.mono (show Icc T (T + t) ⊆ Ici 0 from fun _ h ↦ hT_nn.trans h.1)) s hs))
      exact hx₂_Tt.intervalIntegrable
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have hshift : ∫ s in T..(T + t), gradient g (x₂ s) =
        ∫ s in (0 : ℝ)..t, gradient g (x₂ (T + s)) := by
      have hc := intervalIntegral.integral_comp_add_right (fun s ↦ gradient g (x₂ s)) T
        (a := 0) (b := t)
      rw [zero_add] at hc
      have hcomm : (∫ s in (0 : ℝ)..t, gradient g (x₂ (s + T))) =
          ∫ s in (0 : ℝ)..t, gradient g (x₂ (T + s)) :=
        intervalIntegral.integral_congr fun s _ ↦ by rw [add_comm]
      rw [← hcomm, hc, add_comm t T]
    rw [hTt_int, ← hsplit, hshift, hT_int]
    abel
  have hy1_ac : ODE.IsAbsolutelyContinuousOn (fun t ↦ x₁ (T + t)) 0 δ := by
    obtain ⟨u, hu_int, hu_rep⟩ := hx₁_ac (T + δ) (by linarith)
    refine ⟨fun t ↦ u (T + t), ?_, fun t ht ↦ ?_⟩
    · have hi : IntervalIntegrable u volume T (T + δ) :=
        hu_int.mono_set (by rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
                            exact Icc_subset_Icc hT_nn le_rfl)
      have hc : IntervalIntegrable (fun t ↦ u (t + T)) volume 0 δ := by
        have h' := hi.comp_add_right T
        rwa [sub_self, add_sub_cancel_left] at h'
      exact IntervalIntegrable.congr_ae hc (Eventually.of_forall fun s ↦ congrArg u (add_comm s T))
    · have h1_int : IntervalIntegrable u volume 0 T :=
        hu_int.mono_set (uIcc_subset_uIcc_left (Set.mem_uIcc.2 (Or.inl ⟨hT_nn, by linarith⟩)))
      have h2_int : IntervalIntegrable u volume T (T + t) :=
        hu_int.mono_set (Set.uIcc_subset_uIcc
          (Set.mem_uIcc.2 (Or.inl ⟨hT_nn, by linarith⟩))
          (Set.mem_uIcc.2 (Or.inl ⟨by linarith [ht.1], by linarith [ht.2]⟩)))
      have hs1 := intervalIntegral.integral_add_adjacent_intervals h1_int h2_int
      have hsub := hu_rep (T + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hT_sub := hu_rep T ⟨hT_nn, by linarith⟩
      have hshift : ∫ s in T..(T + t), u s = ∫ s in (0 : ℝ)..t, u (T + s) := by
        have hc := intervalIntegral.integral_comp_add_right u T (a := 0) (b := t)
        rw [zero_add, add_comm t T] at hc
        rw [← hc]
        exact intervalIntegral.integral_congr fun s _ ↦ by rw [add_comm]
      change x₁ (T + t) = x₁ (T + 0) + ∫ s in (0 : ℝ)..t, u (T + s)
      rw [add_zero, ← hshift, hsub, hT_sub, ← hs1]
      abel
  have hy2_ac : ODE.IsAbsolutelyContinuousOn (fun t ↦ x₂ (T + t)) 0 δ := by
    obtain ⟨u, hu_int, hu_rep⟩ := hx₂_ac (T + δ) (by linarith)
    refine ⟨fun t ↦ u (T + t), ?_, fun t ht ↦ ?_⟩
    · have hi : IntervalIntegrable u volume T (T + δ) :=
        hu_int.mono_set (by rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
                            exact Icc_subset_Icc hT_nn le_rfl)
      have hc : IntervalIntegrable (fun t ↦ u (t + T)) volume 0 δ := by
        have h' := hi.comp_add_right T
        rwa [sub_self, add_sub_cancel_left] at h'
      exact IntervalIntegrable.congr_ae hc (Eventually.of_forall fun s ↦ congrArg u (add_comm s T))
    · have h1_int : IntervalIntegrable u volume 0 T :=
        hu_int.mono_set (uIcc_subset_uIcc_left (Set.mem_uIcc.2 (Or.inl ⟨hT_nn, by linarith⟩)))
      have h2_int : IntervalIntegrable u volume T (T + t) :=
        hu_int.mono_set (Set.uIcc_subset_uIcc
          (Set.mem_uIcc.2 (Or.inl ⟨hT_nn, by linarith⟩))
          (Set.mem_uIcc.2 (Or.inl ⟨by linarith [ht.1], by linarith [ht.2]⟩)))
      have hs1 := intervalIntegral.integral_add_adjacent_intervals h1_int h2_int
      have hsub := hu_rep (T + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hT_sub := hu_rep T ⟨hT_nn, by linarith⟩
      have hshift : ∫ s in T..(T + t), u s = ∫ s in (0 : ℝ)..t, u (T + s) := by
        have hc := intervalIntegral.integral_comp_add_right u T (a := 0) (b := t)
        rw [zero_add, add_comm t T] at hc
        rw [← hc]
        exact intervalIntegral.integral_congr fun s _ ↦ by rw [add_comm]
      change x₂ (T + t) = x₂ (T + 0) + ∫ s in (0 : ℝ)..t, u (T + s)
      rw [add_zero, ← hshift, hsub, hT_sub, ← hs1]
      abel
  have h1_z := hz_uniq (fun t ↦ x₁ (T + t)) (by simp [xBar]) hy1_ac hy1_rep
  have h2_z := hz_uniq (fun t ↦ x₂ (T + t)) (by simp [xBar, hxT_eq]) hy2_ac hy2_rep
  have h_eq_Icc : ∀ s ∈ Icc (0 : ℝ) (T + δ), x₁ s = x₂ s := fun s hs ↦ by
    rcases lt_or_ge s T with hlt | hge
    · exact h_eq_below s ⟨hs.1, hlt⟩
    · have ht_mem : s - T ∈ Icc (0 : ℝ) δ := ⟨sub_nonneg.2 hge, by linarith [hs.2]⟩
      have hs_eq : s = T + (s - T) := by ring
      rw [hs_eq, h1_z (s - T) ht_mem, h2_z (s - T) ht_mem]
  obtain ⟨r, hr_mem, hr_lt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right T hδ)
  exact hr_mem.2 (h_eq_Icc r ⟨hr_mem.1, hr_lt.le⟩)

/-- Uniqueness under repaired `Uniq1`: if `F` is linear and symmetric
(`∀ u v, ⟪F u, v⟫_ℝ = ⟪u, F v⟫_ℝ`), `DF` is `ρ`-lower-definite on `Ω` (`ρ > 0`), and `φ₂ = 0`,
then any two Newton solutions staying in `Ω` coincide everywhere on `[0, ∞)`. -/
theorem unique_of_uniq1 {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E} {x₀ : E} {Ω : Set E}
    {ρ : ℝ} (hstand : StandingAssumptions φ₁ φ₂ F x₀ Ω) (hρ : 0 < ρ)
    (hld : IsLowerDefiniteOn F Ω ρ)
    (hlin : IsLinearMap ℝ F) (hsym : ∀ u v : E, ⟪F u, v⟫_ℝ = ⟪u, F v⟫_ℝ)
    (hφ₂ : φ₂ = 0)
    {x₁ x₂ : ℝ → E}
    (hx₁ : IsNewtonSolution φ₁ φ₂ F x₀ x₁) (hx₁_mem : ∀ t ≥ (0 : ℝ), x₁ t ∈ Ω)
    (hx₂ : IsNewtonSolution φ₁ φ₂ F x₀ x₂) (hx₂_mem : ∀ t ≥ (0 : ℝ), x₂ t ∈ Ω) :
    ∀ t ≥ (0 : ℝ), x₁ t = x₂ t := by
  subst hφ₂
  obtain ⟨v₁, w₁, hv₁_lp, hv₁_ae, hF₁_raw⟩ :=
    equivalence_prop_to_integral hstand.lipF hx₁ hx₁_mem
  obtain ⟨v₂, w₂, hv₂_lp, hv₂_ae, hF₂_raw⟩ :=
    equivalence_prop_to_integral hstand.lipF hx₂ hx₂_mem
  have hF₁ : ∀ t ≥ (0 : ℝ), F (x₁ t) = F x₀ - ∫ s in (0 : ℝ)..t, v₁ s := fun t ht ↦ by
    have h := hF₁_raw t ht
    have hcongr : ∫ s in (0 : ℝ)..t, (v₁ s + w₁ s) = ∫ s in (0 : ℝ)..t, v₁ s := by
      refine intervalIntegral.integral_congr_ae ?_
      have hw_ae : ∀ᵐ s ∂(volume.restrict (Ici (0 : ℝ))), w₁ s = 0 :=
        hv₁_ae.mono fun s hs ↦ by
          have h0 := hs.2
          rwa [VariationalAnalysis.clarkeGradSubdiff_zero, mem_singleton_iff] at h0
      have hae := ae_restrict_of_ae_restrict_of_subset
        (fun s (hs : s ∈ Ioc (0 : ℝ) t) ↦ Set.mem_Ici.2 hs.1.le) hw_ae
      rw [ae_restrict_iff' measurableSet_Ioc] at hae
      filter_upwards [hae] with s hs_imp hs_uIoc
      rw [uIoc_of_le ht] at hs_uIoc
      simp [hs_imp hs_uIoc]
    rwa [hcongr] at h
  have hF₂ : ∀ t ≥ (0 : ℝ), F (x₂ t) = F x₀ - ∫ s in (0 : ℝ)..t, v₂ s := fun t ht ↦ by
    have h := hF₂_raw t ht
    have hcongr : ∫ s in (0 : ℝ)..t, (v₂ s + w₂ s) = ∫ s in (0 : ℝ)..t, v₂ s := by
      refine intervalIntegral.integral_congr_ae ?_
      have hw_ae : ∀ᵐ s ∂(volume.restrict (Ici (0 : ℝ))), w₂ s = 0 :=
        hv₂_ae.mono fun s hs ↦ by
          have h0 := hs.2
          rwa [VariationalAnalysis.clarkeGradSubdiff_zero, mem_singleton_iff] at h0
      have hae := ae_restrict_of_ae_restrict_of_subset
        (fun s (hs : s ∈ Ioc (0 : ℝ) t) ↦ Set.mem_Ici.2 hs.1.le) hw_ae
      rw [ae_restrict_iff' measurableSet_Ioc] at hae
      filter_upwards [hae] with s hs_imp hs_uIoc
      rw [uIoc_of_le ht] at hs_uIoc
      simp [hs_imp hs_uIoc]
    rwa [hcongr] at h
  have hx₁_ac := (isNewtonSolution_iff.1 hx₁).2.1
  have hx₂_ac := (isNewtonSolution_iff.1 hx₂).2.1
  have hx₁_cont := continuousOn_Ici_of_ac_main hx₁_ac
  have hx₂_cont := continuousOn_Ici_of_ac_main hx₂_ac
  have hx₁₀ : x₁ 0 = x₀ := (isNewtonSolution_iff.1 hx₁).1
  have hx₂₀ : x₂ 0 = x₀ := (isNewtonSolution_iff.1 hx₂).1
  let F_clm : E →L[ℝ] E := (hlin.mk' F).toContinuousLinearMap
  have hF_clm_fun : (F_clm : E → E) = F := rfl
  have hF_ld_all : ∀ v : E, ρ * ‖v‖ ^ 2 ≤ ⟪F v, v⟫_ℝ := fun v ↦ by
    have hl : HasDerivAt (fun t : ℝ ↦ x₀ + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x₀
    have hfl : HasDerivAt (F ∘ fun t : ℝ ↦ x₀ + t • v) (F v) 0 := by
      rw [← hF_clm_fun]
      convert (F_clm.hasFDerivAt (x := x₀ + (0 : ℝ) • v)).comp_hasDerivAt 0 hl using 1
    have hgd := graphicalDerivSingle_comp_hasDerivAt (F := F)
      ⟨‖F_clm‖₊, univ, univ_mem, F_clm.lipschitzWith.lipschitzOnWith⟩ hl hfl
    rw [zero_smul, add_zero] at hgd
    exact (isLowerDefiniteOn_iff.1 hld) x₀ hstand.x₀_mem v (F v)
      (by rw [graphicalDerivSingle_def, hgd]; exact mem_singleton _)
  by_contra hne
  push Not at hne
  obtain ⟨t₀, ht₀, hxt₀⟩ := hne
  let S : Set ℝ := {s ∈ Ici (0 : ℝ) | x₁ s ≠ x₂ s}
  have hS_ne : S.Nonempty := ⟨t₀, ht₀, hxt₀⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1⟩
  set T : ℝ := sInf S
  have hT_nn : 0 ≤ T := le_csInf hS_ne fun _ h ↦ h.1
  have h_eq_below : ∀ s ∈ Ico (0 : ℝ) T, x₁ s = x₂ s := fun s hs ↦ by
    by_contra hs_ne
    exact (not_lt_of_ge (csInf_le hS_bdd ⟨hs.1, hs_ne⟩)) hs.2
  have hxT_eq : x₁ T = x₂ T := by
    rcases eq_or_lt_of_le hT_nn with h0 | hT_pos
    · rw [← h0, hx₁₀, hx₂₀]
    · have hev : x₁ =ᶠ[𝓝[<] T] x₂ := by
        filter_upwards [Ioo_mem_nhdsLT hT_pos] with s hs
        exact h_eq_below s ⟨hs.1.le, hs.2⟩
      have h1 : Tendsto x₁ (𝓝[<] T) (𝓝 (x₁ T)) :=
        (hx₁_cont T hT_nn).tendsto.mono_left (le_inf nhdsWithin_le_nhds
          (le_principal_iff.2 (mem_of_superset (Ioo_mem_nhdsLT hT_pos) fun s hs ↦ hs.1.le)))
      have h2 : Tendsto x₂ (𝓝[<] T) (𝓝 (x₂ T)) :=
        (hx₂_cont T hT_nn).tendsto.mono_left (le_inf nhdsWithin_le_nhds
          (le_principal_iff.2 (mem_of_superset (Ioo_mem_nhdsLT hT_pos) fun s hs ↦ hs.1.le)))
      exact tendsto_nhds_unique h1 (h2.congr' hev.symm)
  set xBar : E := x₁ T
  have hxBar_mem : xBar ∈ Ω := hx₁_mem T hT_nn
  obtain ⟨c, hplrAt⟩ := isPlrAt_iff.1 ((isPlrOn_iff.1 hstand.plr₁) xBar hxBar_mem)
  obtain ⟨hc, ε, hε, _, _, hplrB⟩ := isPlrAtWith_iff.1 hplrAt
  have h1_ball : ∀ᶠ t in 𝓝[Ici T] T, x₁ t ∈ ball xBar ε := by
    have htend : Tendsto x₁ (𝓝[Ici T] T) (𝓝 xBar) :=
      (hx₁_cont T hT_nn).tendsto.mono_left (nhdsWithin_mono T (Ici_subset_Ici.2 hT_nn))
    exact htend.eventually (ball_mem_nhds xBar hε)
  have h2_ball : ∀ᶠ t in 𝓝[Ici T] T, x₂ t ∈ ball xBar ε := by
    have htend : Tendsto x₂ (𝓝[Ici T] T) (𝓝 xBar) := by
      have : x₂ T = xBar := hxT_eq.symm
      rw [← this]
      exact (hx₂_cont T hT_nn).tendsto.mono_left (nhdsWithin_mono T (Ici_subset_Ici.2 hT_nn))
    exact htend.eventually (ball_mem_nhds xBar hε)
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.1 (h1_ball.and h2_ball)
  have hball_Icc : ∀ s ∈ Icc T (T + δ / 2), x₁ s ∈ ball xBar ε ∧ x₂ s ∈ ball xBar ε :=
    fun s hs ↦ by
      refine hδ_sub ⟨?_, hs.1⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hs.1)]
      linarith [hs.2]
  have hF_ac1 : ODE.IsAbsolutelyContinuousOn (F ∘ x₁) T (T + δ / 2) := by
    refine isAbsolutelyContinuousOn_comp_of_locallyLipschitzOn hstand.lipF (by linarith)
      ((hx₁_ac (T + δ / 2) (by linarith)).mono hT_nn (by linarith) le_rfl)
      fun s hs ↦ hx₁_mem s (hT_nn.trans hs.1)
  have hF_ac2 : ODE.IsAbsolutelyContinuousOn (F ∘ x₂) T (T + δ / 2) := by
    refine isAbsolutelyContinuousOn_comp_of_locallyLipschitzOn hstand.lipF (by linarith)
      ((hx₂_ac (T + δ / 2) (by linarith)).mono hT_nn (by linarith) le_rfl)
      fun s hs ↦ hx₂_mem s (hT_nn.trans hs.1)
  let z : ℝ → E := fun t ↦ x₁ t - x₂ t
  let Fz : ℝ → E := fun t ↦ F (x₁ t) - F (x₂ t)
  have hz_ac : ODE.IsAbsolutelyContinuousOn z T (T + δ / 2) :=
    ODE.isAbsolutelyContinuousOn_sub
      ((hx₁_ac (T + δ / 2) (by linarith)).mono hT_nn (by linarith) le_rfl)
      ((hx₂_ac (T + δ / 2) (by linarith)).mono hT_nn (by linarith) le_rfl)
  have hFz_ac : ODE.IsAbsolutelyContinuousOn Fz T (T + δ / 2) :=
    ODE.isAbsolutelyContinuousOn_sub hF_ac1 hF_ac2
  let y : ℝ → ℝ := fun t ↦ ⟪Fz t, z t⟫_ℝ
  have hy_ac : ODE.IsAbsolutelyContinuousOn y T (T + δ / 2) :=
    ODE.isAbsolutelyContinuousOn_inner (by linarith) hFz_ac hz_ac
  have hy_deriv_inner : ∀ᵐ t ∂(volume.restrict (Icc T (T + δ / 2))),
      HasDerivAt y (⟪deriv Fz t, z t⟫_ℝ + ⟪Fz t, deriv z t⟫_ℝ) t :=
    ODE.ae_hasDerivAt_inner (by linarith) hFz_ac hz_ac
  have hFz_sym_deriv : ∀ᵐ t ∂(volume.restrict (Icc T (T + δ / 2))),
      ⟪Fz t, deriv z t⟫_ℝ = ⟪deriv Fz t, z t⟫_ℝ := by
    have h1 := hz_ac.ae_hasDerivAt_deriv (by linarith)
    filter_upwards [h1] with t ht_z
    have ht_Fz : HasDerivAt Fz (F (deriv z t)) t := by
      have hFz_eq : Fz = F ∘ z := by
        ext s; dsimp [Fz, z]; exact (hlin.map_sub (x₁ s) (x₂ s)).symm
      rw [hFz_eq, ← hF_clm_fun]
      exact (F_clm.hasFDerivAt (x := z t)).comp_hasDerivAt t ht_z
    rw [ht_Fz.deriv]
    have hFz_eval : Fz t = F (z t) := (hlin.map_sub (x₁ t) (x₂ t)).symm
    rw [hFz_eval, hsym (z t) (deriv z t), real_inner_comm (F (deriv z t)) (z t)]
  have hFz_neg_v : ∀ᵐ t ∂(volume.restrict (Icc T (T + δ / 2))),
      deriv Fz t = -(v₁ t - v₂ t) := by
    have hv1_int : IntervalIntegrable v₁ volume 0 (T + δ / 2) := by
      have : Fact (volume (Icc (0 : ℝ) (T + δ / 2)) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      exact ((hv₁_lp (T + δ / 2) (by linarith)).1.integrable (by norm_num)).mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
    have hv2_int : IntervalIntegrable v₂ volume 0 (T + δ / 2) := by
      have : Fact (volume (Icc (0 : ℝ) (T + δ / 2)) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      exact ((hv₂_lp (T + δ / 2) (by linarith)).1.integrable (by norm_num)).mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
    have hsum_int : IntervalIntegrable (fun s ↦ -(v₁ s - v₂ s)) volume T (T + δ / 2) := by
      refine (hv1_int.sub hv2_int).neg.mono_set ?_
      rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact Icc_subset_Icc hT_nn le_rfl
    have hrep : ∀ t ∈ Icc T (T + δ / 2),
        Fz t = Fz T + ∫ s in T..t, -(v₁ s - v₂ s) := fun t ht ↦ by
      have h1_T := hF₁ T hT_nn
      have h1_t := hF₁ t (hT_nn.trans ht.1)
      have h2_T := hF₂ T hT_nn
      have h2_t := hF₂ t (hT_nn.trans ht.1)
      have hsub1 : ∫ s in T..t, v₁ s = F (x₁ T) - F (x₁ t) := by
        have hsp := intervalIntegral.integral_add_adjacent_intervals
          (hv1_int.mono_set (uIcc_subset_uIcc_left (Set.mem_uIcc.2
            (Or.inl ⟨hT_nn, by linarith⟩))))
          (hv1_int.mono_set (Set.uIcc_subset_uIcc
            (Set.mem_uIcc.2 (Or.inl ⟨hT_nn, by linarith⟩))
            (Set.mem_uIcc.2 (Or.inl ⟨hT_nn.trans ht.1, ht.2⟩))))
        rw [h1_T, h1_t]
        have heq := eq_sub_of_add_eq' hsp
        simpa using heq
      have hsub2 : ∫ s in T..t, v₂ s = F (x₂ T) - F (x₂ t) := by
        have hsp := intervalIntegral.integral_add_adjacent_intervals
          (hv2_int.mono_set (uIcc_subset_uIcc_left (Set.mem_uIcc.2
            (Or.inl ⟨hT_nn, by linarith⟩))))
          (hv2_int.mono_set (Set.uIcc_subset_uIcc
            (Set.mem_uIcc.2 (Or.inl ⟨hT_nn, by linarith⟩))
            (Set.mem_uIcc.2 (Or.inl ⟨hT_nn.trans ht.1, ht.2⟩))))
        rw [h2_T, h2_t]
        have heq := eq_sub_of_add_eq' hsp
        simpa using heq
      have hi1_T := hv1_int.mono_set (Set.uIcc_subset_uIcc
        (Set.mem_uIcc.2 (Or.inl ⟨hT_nn, by linarith⟩))
        (Set.mem_uIcc.2 (Or.inl ⟨hT_nn.trans ht.1, ht.2⟩)))
      have hi2_T := hv2_int.mono_set (Set.uIcc_subset_uIcc
        (Set.mem_uIcc.2 (Or.inl ⟨hT_nn, by linarith⟩))
        (Set.mem_uIcc.2 (Or.inl ⟨hT_nn.trans ht.1, ht.2⟩)))
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_sub hi1_T hi2_T, hsub1, hsub2]
      dsimp [Fz]; abel
    have h_has := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt (by linarith) hsum_int hrep
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self h_has).mono fun _ h ↦ h.deriv
  let w : ℝ → ℝ := fun t ↦ (4 * c / ρ) * (1 + ‖v₁ t‖ + ‖v₂ t‖)
  have hw_int : IntegrableOn w (Ioo T (T + δ / 2)) volume := by
    have : Fact (volume (Icc (0 : ℝ) (T + δ / 2)) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
    have h1 : IntegrableOn (fun t ↦ ‖v₁ t‖) (Icc 0 (T + δ / 2)) volume :=
      ((hv₁_lp (T + δ / 2) (by linarith)).1.integrable (by norm_num)).norm
    have h2 : IntegrableOn (fun t ↦ ‖v₂ t‖) (Icc 0 (T + δ / 2)) volume :=
      ((hv₂_lp (T + δ / 2) (by linarith)).1.integrable (by norm_num)).norm
    have hsub : Ioo T (T + δ / 2) ⊆ Icc 0 (T + δ / 2) :=
      fun _ ht ↦ ⟨hT_nn.trans ht.1.le, ht.2.le⟩
    exact (((integrableOn_const (C := (1 : ℝ)) (hs := isCompact_Icc.measure_lt_top.ne)).add h1).add
      h2).const_mul (4 * c / ρ) |>.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hy_nn : ∀ t ∈ Icc T (T + δ / 2), 0 ≤ y t := fun t _ ↦ by
    dsimp [y, Fz, z]
    rw [← hlin.map_sub]
    exact (mul_nonneg hρ.le (sq_nonneg _)).trans (hF_ld_all (x₁ t - x₂ t))
  have hy_T : y T = 0 := by
    have hxT : x₁ T = x₂ T := hxT_eq
    simp [y, Fz, z, hxT]
  have hy_gronwall : ∀ᵐ t ∂(volume.restrict (Ioo T (T + δ / 2))),
      y t ≤ ∫ s in Ioo T t, w s * y s := by
    have h_ae_v1 := ae_restrict_of_ae_restrict_of_subset
      (show Icc T (T + δ / 2) ⊆ Ici 0 from fun _ hs ↦ hT_nn.trans hs.1) hv₁_ae
    have h_ae_v2 := ae_restrict_of_ae_restrict_of_subset
      (show Icc T (T + δ / 2) ⊆ Ici 0 from fun _ hs ↦ hT_nn.trans hs.1) hv₂_ae
    have h_ae_dy : ∀ᵐ s ∂(volume.restrict (Icc T (T + δ / 2))), deriv y s ≤ w s * y s := by
      filter_upwards [hy_deriv_inner, hFz_sym_deriv, hFz_neg_v, h_ae_v1, h_ae_v2,
        ae_restrict_mem measurableSet_Icc] with s hdy hsym_s hFz_s hv1_s hv2_s hs_mem
      have hdy_eq : deriv y s = -2 * ⟪v₁ s - v₂ s, x₁ s - x₂ s⟫_ℝ := by
        rw [hdy.deriv, hsym_s, hFz_s, inner_neg_left]
        dsimp [z]; ring
      have hballs := hball_Icc s hs_mem
      have h1 := hplrB (x₁ s) hballs.1 (v₁ s) hv1_s.1 (x₂ s) hballs.2
      have h2 := hplrB (x₂ s) hballs.2 (v₂ s) hv2_s.1 (x₁ s) hballs.1
      have hfin₁ := innerErealClarkeSubdiff_ne_top hv1_s.1
      have hfin₂ := innerErealClarkeSubdiff_ne_top hv2_s.1
      rw [← EReal.coe_toReal hfin₂ (hstand.ne_bot (x₂ s)), EReal.coe_le_coe_iff] at h1
      rw [← EReal.coe_toReal hfin₁ (hstand.ne_bot (x₁ s)), EReal.coe_le_coe_iff] at h2
      have hlin_in : ⟪v₁ s, x₂ s - x₁ s⟫_ℝ + ⟪v₂ s, x₁ s - x₂ s⟫_ℝ =
          -⟪v₁ s - v₂ s, x₁ s - x₂ s⟫_ℝ := by
        rw [inner_sub_left, ← neg_sub (x₁ s) (x₂ s), inner_neg_right]; ring
      rw [norm_sub_rev (x₂ s) (x₁ s)] at h1
      have hhypo_s : -⟪v₁ s - v₂ s, x₁ s - x₂ s⟫_ℝ ≤
          2 * c * (1 + ‖v₁ s‖ + ‖v₂ s‖) * ‖x₁ s - x₂ s‖ ^ 2 := by
        have hsum : 0 ≤ ⟪v₁ s - v₂ s, x₁ s - x₂ s⟫_ℝ +
            c * (2 + ‖v₁ s‖ + ‖v₂ s‖) * ‖x₁ s - x₂ s‖ ^ 2 := by linarith
        have hle : c * (2 + ‖v₁ s‖ + ‖v₂ s‖) * ‖x₁ s - x₂ s‖ ^ 2 ≤
            2 * c * (1 + ‖v₁ s‖ + ‖v₂ s‖) * ‖x₁ s - x₂ s‖ ^ 2 := by
          have hnn : 0 ≤ c * ‖x₁ s - x₂ s‖ ^ 2 := mul_nonneg hc (sq_nonneg _)
          nlinarith [norm_nonneg (v₁ s), norm_nonneg (v₂ s)]
        linarith
      have hy_lb : ρ * ‖x₁ s - x₂ s‖ ^ 2 ≤ y s := by
        dsimp [y, Fz, z]; rw [← hlin.map_sub]; exact hF_ld_all (x₁ s - x₂ s)
      have hnorm_y : ‖x₁ s - x₂ s‖ ^ 2 ≤ y s / ρ := (le_div_iff₀ hρ).2 (by linarith)
      have hcoeff_nn : 0 ≤ 4 * c * (1 + ‖v₁ s‖ + ‖v₂ s‖) := by positivity
      calc deriv y s = 2 * (-⟪v₁ s - v₂ s, x₁ s - x₂ s⟫_ℝ) := by rw [hdy_eq]; ring
        _ ≤ 4 * c * (1 + ‖v₁ s‖ + ‖v₂ s‖) * ‖x₁ s - x₂ s‖ ^ 2 := by linarith
        _ ≤ 4 * c * (1 + ‖v₁ s‖ + ‖v₂ s‖) * (y s / ρ) :=
            mul_le_mul_of_nonneg_left hnorm_y hcoeff_nn
        _ = w s * y s := by dsimp [w]; ring
    have hw_cont : ∃ M : ℝ, ∀ t ∈ Icc T (T + δ / 2), y t ≤ M := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hy_ac.continuousOn (by linarith))
      exact ⟨M, fun t ht ↦ (le_abs_self _).trans (hM t ht)⟩
    obtain ⟨M_y, hMy⟩ := hw_cont
    have hwy_int : IntervalIntegrable (fun s ↦ w s * y s) volume T (T + δ / 2) := by
      have hw_icc : IntegrableOn w (Icc T (T + δ / 2)) volume := by
        rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
        exact hw_int
      have hwy_on : IntegrableOn (fun s ↦ w s * y s) (Icc T (T + δ / 2)) volume := by
        refine (hw_icc.const_mul (max M_y 0)).mono' ?_ ?_
        · exact hw_icc.aestronglyMeasurable.mul
            ((hy_ac.continuousOn (by linarith)).aestronglyMeasurable measurableSet_Icc)
        · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          have hw_nn : 0 ≤ w s := by dsimp [w]; positivity
          rw [Real.norm_of_nonneg (mul_nonneg hw_nn (hy_nn s hs)), mul_comm (max M_y 0) (w s)]
          exact mul_le_mul_of_nonneg_left ((hMy s hs).trans (le_max_left _ _)) hw_nn
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2
        (hwy_on.mono_set Ioc_subset_Icc_self)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hle := (hy_ac.mono le_rfl ht.1.le ht.2.le).le_add_integral_of_ae_deriv_le ht.1.le
      (hwy_int.mono_set (by rw [uIcc_of_le ht.1.le, uIcc_of_le (by linarith)]
                            exact Icc_subset_Icc_right ht.2.le))
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2.le) h_ae_dy)
    rw [hy_T, zero_add, intervalIntegral.integral_of_le ht.1.le,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hle
    exact hle
  have hy_bdd : ∃ M : ℝ, ∀ᵐ t ∂(volume.restrict (Ioo T (T + δ / 2))), y t ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hy_ac.continuousOn (by linarith))
    exact ⟨M, ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦
      (le_abs_self _).trans (hM t (Ioo_subset_Icc_self ht))⟩
  have hy_zero_ae := MeasureTheory.ae_eq_zero_of_ae_le_setIntegral
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ hy_nn t (Ioo_subset_Icc_self ht))
    hy_bdd hw_int hy_gronwall
  have hy_zero : ∀ t ∈ Icc T (T + δ / 2), y t = 0 := fun t ht ↦ by
    have hcont : ContinuousOn y (Icc T (T + δ / 2)) := hy_ac.continuousOn (by linarith)
    by_contra hne0
    have hy_pos : 0 < y t := lt_of_le_of_ne (hy_nn t ht) (Ne.symm hne0)
    have h_open : ∀ᶠ s in 𝓝[Icc T (T + δ / 2)] t, 0 < y s :=
      (hcont t ht).eventually (Ioi_mem_nhds hy_pos)
    obtain ⟨ε₁, hε₁, hε₁_sub⟩ := Metric.mem_nhdsWithin_iff.1 h_open
    have hinter : (Ioo T (T + δ / 2) ∩ ball t ε₁).Nonempty := by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_gt
      · refine ⟨min (T + δ / 4) (T + ε₁ / 2), ⟨lt_min (by linarith [half_pos hδ])
            (by linarith [half_pos hε₁]), ?_⟩, ?_⟩
        · exact (min_le_left _ _).trans_lt (by linarith [half_pos hδ])
        · rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (le_min
            (by linarith [half_pos hδ]) (by linarith [half_pos hε₁])))]
          have : min (T + δ / 4) (T + ε₁ / 2) ≤ T + ε₁ / 2 := min_le_right _ _
          linarith [half_pos hε₁]
      · refine ⟨max T (t - min ((t - T) / 2) (ε₁ / 2)), ?_, ?_⟩
        · have h1 : T < t - min ((t - T) / 2) (ε₁ / 2) := by
            linarith [min_le_left ((t - T) / 2) (ε₁ / 2)]
          have h2 : t - min ((t - T) / 2) (ε₁ / 2) < T + δ / 2 := by
            have : 0 < min ((t - T) / 2) (ε₁ / 2) :=
              lt_min (half_pos (sub_pos.2 ht_gt)) (half_pos hε₁)
            linarith [ht.2]
          exact ⟨lt_max_of_lt_right h1, max_lt (by linarith [half_pos hδ]) h2⟩
        · rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos]
          · have hmin : min ((t - T) / 2) (ε₁ / 2) ≤ ε₁ / 2 := min_le_right _ _
            have hle : t - min ((t - T) / 2) (ε₁ / 2) ≤ max T (t - min ((t - T) / 2) (ε₁ / 2)) :=
              le_max_right _ _
            linarith
          · exact sub_nonpos.2 (max_le ht.1 (sub_le_self _ (le_min (half_pos (sub_pos.2 ht_gt)).le
              (half_pos hε₁).le)))
    have hpos_int : 0 < volume (Ioo T (T + δ / 2) ∩ ball t ε₁) :=
      (isOpen_Ioo.inter isOpen_ball).measure_pos volume hinter
    have h_ex : ∃ s ∈ Ioo T (T + δ / 2) ∩ ball t ε₁, y s = 0 := by
      have hne_z : (Ioo T (T + δ / 2) ∩ ball t ε₁ ∩ {s | y s = 0}).Nonempty := by
        by_contra he
        rw [Set.not_nonempty_iff_eq_empty] at he
        have h_ae_mem : ∀ᵐ s ∂volume, s ∉ Ioo T (T + δ / 2) ∩ ball t ε₁ := by
          rw [ae_restrict_iff' measurableSet_Ioo] at hy_zero_ae
          filter_upwards [hy_zero_ae] with s hs ⟨hs_oo, hs_ball⟩
          have hmem : s ∈ Ioo T (T + δ / 2) ∩ ball t ε₁ ∩ {u | y u = 0} :=
            ⟨⟨hs_oo, hs_ball⟩, hs hs_oo⟩
          rw [he] at hmem; exact hmem
        have hvol0 : volume (Ioo T (T + δ / 2) ∩ ball t ε₁) = 0 :=
          measure_eq_zero_iff_ae_notMem.2 h_ae_mem
        exact absurd hvol0 hpos_int.ne'
      obtain ⟨s, hs, hy_s⟩ := hne_z
      exact ⟨s, hs, hy_s⟩
    obtain ⟨s, ⟨hs_oo, hs_ball⟩, hys⟩ := h_ex
    have hpos_s : 0 < y s := hε₁_sub ⟨hs_ball, Ioo_subset_Icc_self hs_oo⟩
    linarith
  have h_eq_Icc : ∀ s ∈ Icc (0 : ℝ) (T + δ / 2), x₁ s = x₂ s := fun s hs ↦ by
    rcases lt_or_ge s T with hlt | hge
    · exact h_eq_below s ⟨hs.1, hlt⟩
    · have hy0 := hy_zero s ⟨hge, hs.2⟩
      have hlb : ρ * ‖x₁ s - x₂ s‖ ^ 2 ≤ 0 := by
        rw [← hy0]; dsimp [y, Fz, z]; rw [← hlin.map_sub]; exact hF_ld_all (x₁ s - x₂ s)
      have hsq0 : ‖x₁ s - x₂ s‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hlb hρ
      have hn0 : ‖x₁ s - x₂ s‖ = 0 := le_antisymm (by nlinarith [sq_nonneg ‖x₁ s - x₂ s‖])
        (norm_nonneg _)
      exact sub_eq_zero.1 (norm_eq_zero.1 hn0)
  obtain ⟨r, hr_mem, hr_lt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right T (half_pos hδ))
  exact hr_mem.2 (h_eq_Icc r ⟨hr_mem.1, hr_lt.le⟩)

/-- **Theorem `main_theorem_prox_reg`** (Section 3, Theorem 3.3 / Appendix B, Claims 8 & 9):
Under `StandingAssumptions`, `ρ`-lower-definiteness of `DF` (`ρ > 0`), and linear lower growth
of `φ` on `Ω`, there exists a global `ρ`-energetic solution `x` on `[0, ∞)` such that
`t ↦ φ(x(t))` is locally absolutely continuous. Moreover, `x` is unique among solutions staying
in `Ω` (in particular among all `ρ`-energetic solutions) under either:
- repaired `Uniq1`: `F` is linear and symmetric (`∀ u v, ⟪F u, v⟫_ℝ = ⟪u, F v⟫_ℝ`) and `φ₂ = 0`; or
- `Uniq2`: `φ₁` is finite and `C^{1,+}` on `Ω` and `φ₂ = 0`. -/
theorem main_theorem_prox_reg {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E} {x₀ : E} {Ω : Set E}
    {ρ : ℝ} (hstand : StandingAssumptions φ₁ φ₂ F x₀ Ω) (hρ : 0 < ρ)
    (hld : IsLowerDefiniteOn F Ω ρ)
    (hgrowth : ∃ α > (0 : ℝ), ∀ x ∈ Ω, ((-α * (‖x‖ + 1) : ℝ) : EReal) ≤ objFun φ₁ φ₂ x) :
    ∃ x : ℝ → E,
      IsEnergeticWith φ₁ φ₂ F x₀ ρ x ∧
      (∀ b ≥ (0 : ℝ), ODE.IsAbsolutelyContinuousOn (fun t ↦ (objFun φ₁ φ₂ (x t)).toReal) 0 b) ∧
      ((IsLinearMap ℝ F ∧ (∀ u v : E, ⟪F u, v⟫_ℝ = ⟪u, F v⟫_ℝ) ∧ φ₂ = 0) →
        ∀ y : ℝ → E, IsNewtonSolution φ₁ φ₂ F x₀ y → (∀ t ≥ (0 : ℝ), y t ∈ Ω) →
          ∀ t ≥ (0 : ℝ), y t = x t) ∧
      (((∀ z ∈ Ω, φ₁ z ≠ ⊤) ∧ IsC1PlusOn (fun z ↦ (φ₁ z).toReal) Ω ∧ φ₂ = 0) →
        ∀ y : ℝ → E, IsNewtonSolution φ₁ φ₂ F x₀ y → (∀ t ≥ (0 : ℝ), y t ∈ Ω) →
          ∀ t ≥ (0 : ℝ), y t = x t) := by
  obtain ⟨x, hx_en, hx_acV⟩ := exists_global_energetic_of_standing hstand hρ hld hgrowth
  have hx_mem : ∀ t ≥ (0 : ℝ), x t ∈ Ω := fun t ht ↦ hx_en.mem_Ω hstand ht
  refine ⟨x, hx_en, hx_acV, ?_, ?_⟩
  · rintro ⟨hlin, hsym, hφ₂⟩ y hy hy_mem t ht
    exact unique_of_uniq1 hstand hρ hld hlin hsym hφ₂ hy hy_mem (isEnergeticWith_iff.1 hx_en).1
      hx_mem t ht
  · rintro ⟨hfin, hc1, hφ₂⟩ y hy hy_mem t ht
    exact unique_of_uniq2 hstand hρ hld hfin hc1 hφ₂ hy hy_mem (isEnergeticWith_iff.1 hx_en).1
      hx_mem t ht

end UniquenessAndMainTheorem

section Uniq1LiteralDisproof

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma eq_of_energetic_extension_gluing
    {φ₁ : E → EReal} {F : E → E} {T : ℝ} {x_pre x_ext : ℝ → E}
    (hT : 0 < T) (hF_lip : IsLocallyLipschitzOn F Set.univ)
    (hx_0 : x_pre 0 = 0)
    (hx_ac : ODE.IsAbsolutelyContinuousOn x_pre 0 T)
    (hx_dx : MemLp (deriv x_pre) 2 (volume.restrict (Icc 0 T)))
    {v_pre : ℝ → E}
    (hv_lp : MemLp v_pre 2 (volume.restrict (Icc 0 T)))
    (hv_sub : ∀ t ∈ Icc (0 : ℝ) T,
      v_pre t ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ (x_pre t))
    (hgd : ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      -(v_pre t + 0) ∈ graphicalDerivSingle F (x_pre t) (deriv x_pre t))
    (h_en_pre : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      (((1 : ℝ) * (∫ τ in s..t, ‖deriv x_pre τ‖ ^ 2) : ℝ) : EReal) +
          objFun φ₁ (0 : E → ℝ) (x_pre t) ≤
        objFun φ₁ (0 : E → ℝ) (x_pre s))
    (hx_ext : IsEnergeticWith φ₁ (0 : E → ℝ) F (x_pre T) 1 x_ext)
    (hbot : ∀ z, φ₁ z ≠ ⊥) :
    ∃ x : ℝ → E, (∀ t ≤ T, x t = x_pre t) ∧ IsEnergeticWith φ₁ (0 : E → ℝ) F 0 1 x := by
  let x : ℝ → E := fun t ↦ if t ≤ T then x_pre t else x_ext (t - T)
  have hx_agree : ∀ t ≤ T, x t = x_pre t := fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h
  have hx_right : ∀ t > T, x t = x_ext (t - T) := fun t (ht : T < t) ↦
    ite_eq_right_iff.mpr fun h ↦ absurd ht (not_lt.2 h)
  have hx_ext_sol := (isEnergeticWith_iff.1 hx_ext).1
  have hx_ext_ac := (isNewtonSolution_iff.1 hx_ext_sol).2.1
  have hx_ext_0 : x_ext 0 = x_pre T := (isNewtonSolution_iff.1 hx_ext_sol).1
  have hx_ac_all : ∀ b ≥ (0 : ℝ), ODE.IsAbsolutelyContinuousOn x 0 b := fun b hb ↦ by
    rcases le_or_gt b T with hle | hgt
    · obtain ⟨u, hu_int, hu_rep⟩ := hx_ac.mono le_rfl hb hle
      refine ⟨u, hu_int, fun t ht ↦ ?_⟩
      rw [hx_agree t (ht.2.trans hle), hx_agree 0 (hb.trans hle)]
      exact hu_rep t ht
    · refine isAbsCont_piecewise_aux hT.le hgt.le hx_ac
        (hx_ext_ac (b - T) (sub_nonneg.2 hgt.le)) hx_ext_0
        (fun t ht ↦ hx_agree t ht.2.le) (fun t ht ↦ ?_)
      rcases eq_or_lt_of_le ht.1 with rfl | hgt_t
      · simp [hx_agree T le_rfl, hx_ext_0]
      · exact hx_right t hgt_t
  obtain ⟨v_ext, w_ext, hv_ext_lp, hv_ext_ae, hF_ext⟩ :=
    equivalence_prop_to_integral hF_lip hx_ext_sol fun _ _ ↦ mem_univ _
  have hF_ext' : ∀ t ≥ (0 : ℝ), F (x_ext t) = F (x_pre T) - ∫ s in (0 : ℝ)..t, v_ext s :=
    fun t ht ↦ by
      have h := hF_ext t ht
      have hcongr : ∫ s in (0 : ℝ)..t, (v_ext s + w_ext s) = ∫ s in (0 : ℝ)..t, v_ext s := by
        refine intervalIntegral.integral_congr_ae ?_
        have hw_ae : ∀ᵐ s ∂(volume.restrict (Ici (0 : ℝ))), w_ext s = 0 :=
          hv_ext_ae.mono fun s hs ↦ by
            have h0 := hs.2
            rwa [VariationalAnalysis.clarkeGradSubdiff_zero, mem_singleton_iff] at h0
        have hae := ae_restrict_of_ae_restrict_of_subset
          (fun s (hs : s ∈ Ioc (0 : ℝ) t) ↦ Set.mem_Ici.2 hs.1.le) hw_ae
        rw [ae_restrict_iff' measurableSet_Ioc] at hae
        filter_upwards [hae] with s hs_imp hs_uIoc
        rw [uIoc_of_le ht] at hs_uIoc
        simp [hs_imp hs_uIoc]
      rwa [hcongr] at h
  let v : ℝ → E := fun t ↦ if t < T then v_pre t else v_ext (t - T)
  have hv_lp_all : ∀ b ≥ (0 : ℝ), MemLp v 2 (volume.restrict (Icc 0 b)) := fun b _ ↦ by
    rcases le_or_gt b T with hle | hgt
    · refine (hv_lp.mono_measure (Measure.restrict_mono (Icc_subset_Icc_right hle) le_rfl)).ae_eq ?_
      have hne_T : ∀ᵐ t ∂(volume.restrict (Icc 0 b)), t ≠ T := by
        rw [ae_restrict_iff' measurableSet_Icc]
        filter_upwards [show ∀ᵐ t : ℝ, t ≠ T by simp [ae_iff, measure_singleton]] with t h _
        exact h
      filter_upwards [hne_T, ae_restrict_mem measurableSet_Icc] with t ht_ne ht_mem
      exact (ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_le_of_ne (ht_mem.2.trans hle) ht_ne) h).symm
    · exact memLp_piecewise_aux hv_lp (hv_ext_lp (b - T) (sub_nonneg.2 hgt.le)).1
        (fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h)
        (fun t ht ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.2 ht.1))
  have hv_sub_all : ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))),
      v t ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ (x t) ∧
      (0 : E) ∈ VariationalAnalysis.clarkeGradSubdiff (0 : E → ℝ) (x t) := by
    have hu_eq : Ico (0 : ℝ) T ∪ Ici T = Ici (0 : ℝ) := Ico_union_Ici_eq_Ici hT.le
    rw [← hu_eq, ae_restrict_union_iff]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
      have hvt : v t = v_pre t := ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h
      rw [hvt, hx_agree t ht.2.le, VariationalAnalysis.clarkeGradSubdiff_zero]
      exact ⟨hv_sub t ⟨ht.1, ht.2.le⟩, mem_singleton _⟩
    · have hpre : (fun t : ℝ ↦ t - T) ⁻¹' Ici 0 = Ici T := by
        ext t; simp
      have hmp : MeasurePreserving (fun t : ℝ ↦ t - T)
          (volume.restrict (Ici T)) (volume.restrict (Ici 0)) := by
        have h := (measurePreserving_sub_right volume T).restrict_preimage
          (measurableSet_Ici (a := (0 : ℝ)))
        rwa [hpre] at h
      have h_ae_ci := hmp.quasiMeasurePreserving.ae hv_ext_ae
      have hne_T : ∀ᵐ t ∂(volume.restrict (Ici T)), t ≠ T := by
        rw [ae_restrict_iff' measurableSet_Ici]
        filter_upwards [show ∀ᵐ t : ℝ, t ≠ T by simp [ae_iff, measure_singleton]] with t h _
        exact h
      filter_upwards [h_ae_ci, hne_T, ae_restrict_mem measurableSet_Ici] with t ht_sub ht_ne ht_mem
      have hgt : T < t := lt_of_le_of_ne ht_mem ht_ne.symm
      have hvt : v t = v_ext (t - T) := ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.2 hgt.le)
      rw [hvt, hx_right t hgt, VariationalAnalysis.clarkeGradSubdiff_zero]
      exact ⟨ht_sub.1, mem_singleton _⟩
  have hF_pre : ∀ t ∈ Icc (0 : ℝ) T, F (x_pre t) = F 0 - ∫ s in (0 : ℝ)..t, v_pre s := by
    intro t ht
    have hcot := lemma_cotingent_lips_Icc hF_lip hT.le hx_ac fun s _ ↦ mem_univ _
    have hder_ae : ∀ᵐ s ∂(volume.restrict (Icc 0 T)), deriv (F ∘ x_pre) s = -v_pre s := by
      filter_upwards [hgd, hcot] with s hs_gd hs_cot
      rw [add_zero, graphicalDerivSingle_def, hs_cot, mem_singleton_iff] at hs_gd
      exact hs_gd.symm
    have hFx_ac : ODE.IsAbsolutelyContinuousOn (F ∘ x_pre) 0 T :=
      isAbsolutelyContinuousOn_comp_of_locallyLipschitzOn hF_lip hT.le hx_ac
        fun _ _ ↦ mem_univ _
    have hFx_t : ODE.IsAbsolutelyContinuousOn (F ∘ x_pre) 0 t := hFx_ac.mono le_rfl ht.1 ht.2
    have hftc := hFx_t.integral_deriv_eq_sub ht.1
    simp only [Function.comp_apply, hx_0] at hftc
    have hcongr : ∫ s in (0 : ℝ)..t, deriv (F ∘ x_pre) s = ∫ s in (0 : ℝ)..t, -v_pre s := by
      refine intervalIntegral.integral_congr_ae ?_
      have hsub_ioc : Ioc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := fun s hs ↦ ⟨hs.1.le, hs.2.trans ht.2⟩
      have hae := ae_restrict_of_ae_restrict_of_subset hsub_ioc hder_ae
      rw [ae_restrict_iff' measurableSet_Ioc] at hae
      filter_upwards [hae] with s hs_imp hs_uIoc
      rw [uIoc_of_le ht.1] at hs_uIoc
      exact hs_imp hs_uIoc
    rw [hcongr, intervalIntegral.integral_neg] at hftc
    rw [sub_eq_add_neg, hftc, add_sub_cancel]
  have hF_all : ∀ t ≥ (0 : ℝ), F (x t) = F 0 - ∫ s in (0 : ℝ)..t, (v s + 0) := fun t ht ↦ by
    simp only [add_zero]
    rcases le_or_gt t T with hle | hgt
    · rw [hx_agree t hle, hF_pre t ⟨ht, hle⟩]
      congr 1
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ s : ℝ, s ≠ t := by simp [ae_iff, measure_singleton]
      filter_upwards [hne] with s hst hs_uIoc
      rw [uIoc_of_le ht] at hs_uIoc
      exact (ite_eq_left_iff.mpr fun h ↦
        absurd ((lt_of_le_of_ne hs_uIoc.2 hst).trans_le hle) h).symm
    · have : Fact (volume (Icc (0 : ℝ) t) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
      have hv_int : IntervalIntegrable v volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2
          (((hv_lp_all t ht).integrable (by norm_num)).mono_measure
            (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hv_int.mono_set (uIcc_subset_uIcc_left (Set.mem_uIcc.2 (Or.inl ⟨hT.le, hgt.le⟩))))
        (hv_int.mono_set (uIcc_subset_uIcc_right (Set.mem_uIcc.2 (Or.inl ⟨hT.le, hgt.le⟩))))
      have hl_int : ∫ s in (0 : ℝ)..T, v s = ∫ s in (0 : ℝ)..T, v_pre s := by
        refine intervalIntegral.integral_congr_ae ?_
        have hne : ∀ᵐ s : ℝ, s ≠ T := by simp [ae_iff, measure_singleton]
        filter_upwards [hne] with s hsT hs_uIoc
        rw [uIoc_of_le hT.le] at hs_uIoc
        exact ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_le_of_ne hs_uIoc.2 hsT) h
      have hr_int : ∫ s in T..t, v s = ∫ s in (0 : ℝ)..(t - T), v_ext s := by
        have hcongr : ∫ s in T..t, v s = ∫ s in T..t, v_ext (s - T) := by
          refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
          rw [uIoc_of_le hgt.le] at hs
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.2 hs.1.le)
        rw [hcongr, intervalIntegral.integral_comp_sub_right v_ext T, sub_self]
      have hFT := hF_pre T ⟨hT.le, le_rfl⟩
      have hFt := hF_ext' (t - T) (sub_nonneg.2 hgt.le)
      rw [hx_right t hgt, hFt, hFT, ← hsplit, hl_int, hr_int]
      abel
  have hx_sol : IsNewtonSolution φ₁ (0 : E → ℝ) F 0 x :=
    equivalence_prop_of_integral hF_lip (by simp [hx_agree 0 hT.le, hx_0]) hx_ac_all
      (fun _ _ ↦ mem_univ _) (fun b hb ↦ ⟨hv_lp_all b hb, memLp_const (0 : E)⟩)
      hv_sub_all hF_all
  have hdx_lp : ∀ b ≥ (0 : ℝ), MemLp (deriv x) 2 (volume.restrict (Icc 0 b)) := fun b _ ↦ by
    rcases le_or_gt b T with hle | hgt
    · refine (hx_dx.mono_measure (Measure.restrict_mono (Icc_subset_Icc_right hle) le_rfl)).ae_eq ?_
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hev : x_pre =ᶠ[𝓝 t] x :=
        Filter.eventually_of_mem (Iio_mem_nhds (ht.2.trans_le hle)) fun s hs ↦
          (hx_agree s (mem_Iio.1 hs).le).symm
      exact hev.deriv_eq
    · have hdx_ext := (isEnergeticWith_iff.1 hx_ext).2.2.1 (b - T) (sub_nonneg.2 hgt.le)
      let dx' : ℝ → E := fun t ↦ if t < T then deriv x_pre t else deriv x_ext (t - T)
      have hdx'_lp : MemLp dx' 2 (volume.restrict (Icc 0 b)) :=
        memLp_piecewise_aux hx_dx hdx_ext
          (fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h)
          (fun t ht ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.2 ht.1))
      refine hdx'_lp.ae_eq ?_
      have hu_eq : Ioo (0 : ℝ) T ∪ Ioo T b = Icc (0 : ℝ) b \ {0, T, b} := by
        ext t
        rw [mem_union, mem_Ioo, mem_Ioo, Set.mem_sdiff, mem_Icc, mem_insert_iff,
          mem_insert_iff, mem_singleton_iff]
        push Not
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨⟨h1.le, h2.le.trans hgt.le⟩, h1.ne', h2.ne, (h2.trans hgt).ne⟩
          · exact ⟨⟨hT.le.trans h1.le, h2.le⟩, (hT.trans h1).ne', h1.ne', h2.ne⟩
        · rintro ⟨⟨h1, h2⟩, hne0, hneT, hneb⟩
          rcases lt_or_gt_of_ne hneT with hlt | hgt'
          · exact Or.inl ⟨lt_of_le_of_ne h1 (Ne.symm hne0), hlt⟩
          · exact Or.inr ⟨hgt', lt_of_le_of_ne h2 hneb⟩
      have h_ae_diff : ∀ᵐ t ∂(volume.restrict (Icc 0 b)), t ∈ Ioo (0 : ℝ) T ∪ Ioo T b := by
        rw [hu_eq, ae_restrict_iff' measurableSet_Icc]
        have h0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
        have hT' : ∀ᵐ t : ℝ, t ≠ T := by simp [ae_iff, measure_singleton]
        have hb' : ∀ᵐ t : ℝ, t ≠ b := by simp [ae_iff, measure_singleton]
        filter_upwards [h0, hT', hb'] with t ht0 htT htb ht_icc
        exact ⟨ht_icc, by simp [ht0, htT, htb]⟩
      filter_upwards [h_ae_diff] with t ht
      rcases ht with htl | htr
      · have hev : x =ᶠ[𝓝 t] x_pre :=
          Filter.eventually_of_mem (Iio_mem_nhds htl.2) fun s hs ↦ hx_agree s (mem_Iio.1 hs).le
        have hd : dx' t = deriv x_pre t := ite_eq_left_iff.mpr fun h ↦ absurd htl.2 h
        rw [hd, hev.deriv_eq]
      · have hev : x =ᶠ[𝓝 t] fun s ↦ x_ext (s - T) :=
          Filter.eventually_of_mem (Ioi_mem_nhds htr.1) fun s hs ↦ hx_right s (mem_Ioi.1 hs)
        have hd : dx' t = deriv x_ext (t - T) :=
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.2 htr.1.le)
        rw [hd, hev.deriv_eq]
        simpa using (deriv_comp_sub_const (f := x_ext) T t).symm
  have hx_desc : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      ((1 * ∫ τ in s..t, ‖deriv x τ‖ ^ 2 : ℝ) : EReal) +
          objFun φ₁ (0 : E → ℝ) (x t) ≤
        objFun φ₁ (0 : E → ℝ) (x s) := by
    have h_l : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
        ((1 * ∫ τ in s..t, ‖deriv x τ‖ ^ 2 : ℝ) : EReal) +
            objFun φ₁ (0 : E → ℝ) (x t) ≤
          objFun φ₁ (0 : E → ℝ) (x s) := fun s t hs hst htT ↦ by
      have hint_eq : ∫ τ in s..t, ‖deriv x τ‖ ^ 2 = ∫ τ in s..t, ‖deriv x_pre τ‖ ^ 2 := by
        refine intervalIntegral.integral_congr_ae ?_
        have hne_s : ∀ᵐ τ : ℝ, τ ≠ s := by simp [ae_iff, measure_singleton]
        have hne_t : ∀ᵐ τ : ℝ, τ ≠ t := by simp [ae_iff, measure_singleton]
        filter_upwards [hne_s, hne_t] with τ hτs hτt hτ
        rw [uIoc_of_le hst] at hτ
        have hτ_lt : τ < T := (lt_of_le_of_ne hτ.2 hτt).trans_le htT
        have hev : x =ᶠ[𝓝 τ] x_pre :=
          Filter.eventually_of_mem (Iio_mem_nhds hτ_lt) fun u hu ↦ hx_agree u (mem_Iio.1 hu).le
        rw [hev.deriv_eq]
      rw [hx_agree s (hst.trans htT), hx_agree t htT, hint_eq]
      exact h_en_pre s t hs hst htT
    have h_r : ∀ s t : ℝ, T ≤ s → s ≤ t →
        ((1 * ∫ τ in s..t, ‖deriv x τ‖ ^ 2 : ℝ) : EReal) +
            objFun φ₁ (0 : E → ℝ) (x t) ≤
          objFun φ₁ (0 : E → ℝ) (x s) := fun s t hs hst ↦ by
      have hint_eq : ∫ τ in s..t, ‖deriv x τ‖ ^ 2 =
          ∫ τ in (s - T)..(t - T), ‖deriv x_ext τ‖ ^ 2 := by
        have hcongr : ∫ τ in s..t, ‖deriv x τ‖ ^ 2 = ∫ τ in s..t, ‖deriv x_ext (τ - T)‖ ^ 2 := by
          refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ ?_)
          rw [uIoc_of_le hst] at hτ
          have hτ_gt : T < τ := hs.trans_lt hτ.1
          have hev : x =ᶠ[𝓝 τ] fun u ↦ x_ext (u - T) :=
            Filter.eventually_of_mem (Ioi_mem_nhds hτ_gt) fun u hu ↦ hx_right u (mem_Ioi.1 hu)
          rw [hev.deriv_eq]
          congr 2
          simpa using (deriv_comp_sub_const (f := x_ext) T τ)
        rw [hcongr, intervalIntegral.integral_comp_sub_right (fun τ ↦ ‖deriv x_ext τ‖ ^ 2) T]
      have hxs : x s = x_ext (s - T) := by
        rcases eq_or_lt_of_le hs with rfl | hgt_s
        · simp [hx_agree T le_rfl, hx_ext_0]
        · exact hx_right s hgt_s
      have hxt : x t = x_ext (t - T) := by
        rcases eq_or_lt_of_le (hs.trans hst) with h0 | hgt_t
        · rw [← h0, hx_agree T le_rfl, sub_self, hx_ext_0]
        · exact hx_right t hgt_t
      rw [hxs, hxt, hint_eq]
      exact (isEnergeticWith_iff.1 hx_ext).2.2.2 (s - T) (t - T) (sub_nonneg.2 hs)
        (sub_le_sub_right hst T)
    intro s t hs hst
    rcases le_or_gt t T with hle_t | hgt_t
    · exact h_l s t hs hst hle_t
    · rcases le_or_gt s T with hle_s | hgt_s
      · have : Fact (volume (Icc (0 : ℝ) t) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
        have hdx_all : IntervalIntegrable (fun τ ↦ ‖deriv x τ‖ ^ 2) volume 0 t :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le (hs.trans hst)).2 <|
            (((hdx_lp t (hs.trans hst)).integrable_norm_rpow (by norm_num) (by norm_num)).congr
              (Eventually.of_forall fun _ ↦ by simp)).mono_measure
              (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
        have h1_int : IntervalIntegrable (fun τ ↦ ‖deriv x τ‖ ^ 2) volume s T :=
          hdx_all.mono_set (by
            rw [uIcc_of_le hle_s, uIcc_of_le (hs.trans hst)]
            exact Icc_subset_Icc hs hgt_t.le)
        have h2_int : IntervalIntegrable (fun τ ↦ ‖deriv x τ‖ ^ 2) volume T t :=
          hdx_all.mono_set (by
            rw [uIcc_of_le hgt_t.le, uIcc_of_le (hs.trans hst)]
            exact Icc_subset_Icc hT.le le_rfl)
        have hsplit := intervalIntegral.integral_add_adjacent_intervals h1_int h2_int
        have h1 := h_l s T hs hle_s le_rfl
        have h2 := h_r T t le_rfl hgt_t.le
        by_cases htop : objFun φ₁ (0 : E → ℝ) (x s) = ⊤
        · rw [htop]; exact le_top
        have hT_top : objFun φ₁ (0 : E → ℝ) (x T) ≠ ⊤ := by
          intro hTT
          have h1' := h1
          rw [hTT, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at h1'
          exact htop (top_le_iff.1 h1')
        have ht_top : objFun φ₁ (0 : E → ℝ) (x t) ≠ ⊤ := by
          intro htt
          have h2' := h2
          rw [htt, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at h2'
          exact hT_top (top_le_iff.1 h2')
        have hs_bot : objFun φ₁ (0 : E → ℝ) (x s) ≠ ⊥ := objFun_ne_bot (hbot _)
        have hT_bot : objFun φ₁ (0 : E → ℝ) (x T) ≠ ⊥ := objFun_ne_bot (hbot _)
        have ht_bot : objFun φ₁ (0 : E → ℝ) (x t) ≠ ⊥ := objFun_ne_bot (hbot _)
        rw [← EReal.coe_toReal hT_top hT_bot, ← EReal.coe_toReal htop hs_bot, ← EReal.coe_add,
          EReal.coe_le_coe_iff] at h1
        rw [← EReal.coe_toReal ht_top ht_bot, ← EReal.coe_toReal hT_top hT_bot, ← EReal.coe_add,
          EReal.coe_le_coe_iff] at h2
        rw [← EReal.coe_toReal ht_top ht_bot, ← EReal.coe_toReal htop hs_bot, ← EReal.coe_add,
          EReal.coe_le_coe_iff, ← hsplit, mul_add]
        linarith
      · exact h_r s t hgt_s.le hst
  exact ⟨x, hx_agree, isEnergeticWith_iff.2 ⟨hx_sol, one_pos, hdx_lp, hx_desc⟩⟩

/-- Non-vacuity of the literal `Uniq1` counterexample hypotheses (`StandingAssumptions`,
`IsLowerDefiniteOn`, linear lower growth, linear `F`, `φ₂ = 0`, and distinct global `1`-energetic
solutions starting from `0` in `ℝ³`). -/
theorem nonvacuity_uniq1_literal :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : FiniteDimensional ℝ E) (φ₁ : E → EReal) (φ₂ : E → ℝ) (F : E → E)
      (x₀ : E) (Ω : Set E) (ρ : ℝ),
      StandingAssumptions φ₁ φ₂ F x₀ Ω ∧
      0 < ρ ∧
      IsLowerDefiniteOn F Ω ρ ∧
      (∃ α > (0 : ℝ), ∀ x ∈ Ω, ((-α * (‖x‖ + 1) : ℝ) : EReal) ≤ objFun φ₁ φ₂ x) ∧
      IsLinearMap ℝ F ∧
      φ₂ = 0 ∧
      ∃ x₁ x₂ : ℝ → E,
        IsEnergeticWith φ₁ φ₂ F x₀ ρ x₁ ∧
        IsEnergeticWith φ₁ φ₂ F x₀ ρ x₂ ∧
        ∃ t ≥ (0 : ℝ), x₁ t ≠ x₂ t := by
  obtain ⟨φ₁, F, T, x₁_pre, x₂_pre, hT, hlin, hstand_all, hld, hgrowth,
    hx1_0, hx2_0, hx_ne, hx1_ac, hx2_ac, hx1_dx, hx2_dx, ⟨v₁, v₂, hv1_lp, hv2_lp,
      hv_sub, hgd⟩, henergy⟩ := uniq1_counterexample_prefix
  have hbot : ∀ z, φ₁ z ≠ ⊥ := (hstand_all 0).ne_bot
  have hF_lip : IsLocallyLipschitzOn F Set.univ := (hstand_all 0).lipF
  obtain ⟨x₁_ext, hx1_ext_en, _⟩ := exists_global_energetic_of_standing
    (hstand_all (x₁_pre T)) one_pos hld ⟨1, one_pos, fun z _ ↦ hgrowth z⟩
  obtain ⟨x₂_ext, hx2_ext_en, _⟩ := exists_global_energetic_of_standing
    (hstand_all (x₂_pre T)) one_pos hld ⟨1, one_pos, fun z _ ↦ hgrowth z⟩
  obtain ⟨x₁, hx1_agree, hx1_en⟩ := eq_of_energetic_extension_gluing hT hF_lip hx1_0 hx1_ac hx1_dx
    hv1_lp (fun t ht ↦ (hv_sub t ht).1) (hgd.mono fun _ h ↦ h.1)
    (fun s t hs hst ht ↦ (henergy s t hs hst ht).1) hx1_ext_en hbot
  obtain ⟨x₂, hx2_agree, hx2_en⟩ := eq_of_energetic_extension_gluing hT hF_lip hx2_0 hx2_ac hx2_dx
    hv2_lp (fun t ht ↦ (hv_sub t ht).2) (hgd.mono fun _ h ↦ h.2)
    (fun s t hs hst ht ↦ (henergy s t hs hst ht).2) hx2_ext_en hbot
  refine ⟨EuclideanSpace ℝ (Fin 3), inferInstance, inferInstance, inferInstance,
    φ₁, 0, F, 0, Set.univ, 1, hstand_all 0, one_pos, hld,
    ⟨1, one_pos, fun z _ ↦ hgrowth z⟩, hlin, rfl, x₁, x₂, hx1_en, hx2_en,
    T, hT.le, ?_⟩
  rw [hx1_agree T le_rfl, hx2_agree T le_rfl]
  exact hx_ne

/-- Full-horizon disproof of literal `Uniq1` (without symmetry `∀ u v, ⟪F u, v⟫ = ⟪u, F v⟫`):
even with convex Lipschitz `φ₁`, `φ₂ = 0`, `F` linear and `1`-lower-definite, and `Ω = univ`,
two distinct global `1`-energetic solutions starting from `0` exist in `ℝ³`. -/
theorem disproof_uniq1_literal :
    ¬ (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        (φ₁ : E → EReal) (φ₂ : E → ℝ) (F : E → E) (x₀ : E) (Ω : Set E) (ρ : ℝ),
        StandingAssumptions φ₁ φ₂ F x₀ Ω →
        0 < ρ →
        IsLowerDefiniteOn F Ω ρ →
        (∃ α > (0 : ℝ), ∀ x ∈ Ω, ((-α * (‖x‖ + 1) : ℝ) : EReal) ≤ objFun φ₁ φ₂ x) →
        IsLinearMap ℝ F →
        φ₂ = 0 →
        ∀ x₁ x₂ : ℝ → E,
          IsEnergeticWith φ₁ φ₂ F x₀ ρ x₁ →
          IsEnergeticWith φ₁ φ₂ F x₀ ρ x₂ →
          ∀ t ≥ (0 : ℝ), x₁ t = x₂ t) := by
  intro h
  obtain ⟨E, i1, i2, i3, φ₁, φ₂, F, x₀, Ω, ρ,
    hstand, hρ, hld, hgrowth, hlin, hφ₂, x₁, x₂, hx1, hx2, t, ht, hne⟩ :=
    nonvacuity_uniq1_literal
  let _ := i1
  let _ := i2
  let _ := i3
  exact hne (h E φ₁ φ₂ F x₀ Ω ρ hstand hρ hld hgrowth hlin hφ₂ x₁ x₂ hx1 hx2 t ht)

end Uniq1LiteralDisproof

section JointWitnesses

private lemma quadratic_c1plus_data :
    let φ₁ : ℝ → EReal := fun z ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)
    StandingAssumptions φ₁ (0 : ℝ → ℝ) id (1 : ℝ) Set.univ ∧
      IsLowerDefiniteOn (id : ℝ → ℝ) Set.univ 1 ∧
      (∃ α > (0 : ℝ), ∀ x ∈ (Set.univ : Set ℝ),
        ((-α * (‖x‖ + 1) : ℝ) : EReal) ≤ objFun φ₁ 0 x) ∧
      (IsLinearMap ℝ (id : ℝ → ℝ) ∧ (∀ u v : ℝ, ⟪id u, v⟫_ℝ = ⟪u, id v⟫_ℝ)) ∧
      ((∀ z ∈ (Set.univ : Set ℝ), φ₁ z ≠ ⊤) ∧
        IsC1PlusOn (fun z ↦ (φ₁ z).toReal) Set.univ) ∧
      (0 : ℝ) ∈ omegaLimitSet (fun t : ℝ ↦ Real.exp (-t) • (1 : ℝ)) ∧
      IsEnergeticWith φ₁ (0 : ℝ → ℝ) id (1 : ℝ) 1 (fun t : ℝ ↦ Real.exp (-t) • (1 : ℝ)) := by
  let φ : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  let φ₁ : ℝ → EReal := fun z ↦ (φ z : EReal)
  let x : ℝ → ℝ := fun t ↦ Real.exp (-t) • (1 : ℝ)
  have ht := remark_tightness_quadratic (E := ℝ) 1
  dsimp only at ht
  rcases ht with ⟨hx_en, _, hx_lim, _⟩
  have hgrad_φ : ∀ z : ℝ, HasGradientAt φ z z := fun z ↦ by
    have h1 := hasStrictFDerivAt_norm_sq z
    have hsq : HasFDerivAt (fun u : ℝ ↦ ‖u‖ ^ 2) ((2 : ℝ) • innerSL ℝ z) z := by
      convert h1.hasFDerivAt using 1
      ext
      simp
    have h2 : HasFDerivAt φ ((1 / 2 : ℝ) • ((2 : ℝ) • innerSL ℝ z)) z :=
      hsq.const_mul (1 / 2 : ℝ)
    rw [hasGradientAt_iff_hasFDerivAt]
    convert h2 using 1
    ext
    simp
  have hc1 : IsC1PlusOn φ Set.univ := isC1PlusOn_iff.2 fun z _ ↦ isC1PlusAt_iff.2
    ⟨Eventually.of_forall fun u ↦ (hgrad_φ u).differentiableAt,
      1, Set.univ, Filter.univ_mem, by
        rw [show gradient φ = id from funext fun z ↦ (hgrad_φ z).gradient]
        exact LipschitzWith.id.lipschitzOnWith⟩
  have hplr : IsPlrOn φ₁ Set.univ := isPlrOn_iff.2 fun z _ ↦ isPlrAt_iff.2
    ⟨0, isPlrAtWith_iff.2 ⟨le_rfl, 1, zero_lt_one, fun _ _ ↦ EReal.coe_ne_bot _,
      fun z _ ↦ (continuous_coe_real_ereal.comp
        (continuous_const.mul (continuous_norm.pow 2))).lowerSemicontinuous z,
      fun u _ ζ hζ y _ ↦ by
        have hconv : ConvexOn ℝ Set.univ φ := by
          refine ⟨convex_univ, fun a _ b _ u v hu hv huv ↦ ?_⟩
          simp only [φ, Real.norm_eq_abs, sq_abs, smul_eq_mul]
          have h1 : (u * a + v * b) ^ 2 ≤ u * a ^ 2 + v * b ^ 2 := by
            have : u * v * (a - b) ^ 2 ≥ 0 := mul_nonneg (mul_nonneg hu hv) (sq_nonneg _)
            nlinarith [sq_nonneg (a - b)]
          linarith
        have hcont : Continuous φ := continuous_const.mul (continuous_norm.pow 2)
        have hlip : VariationalAnalysis.IsLocallyLipschitzAt φ u :=
          VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt hconv
            hcont.continuousAt
        rw [VariationalAnalysis.innerErealClarkeSubdiff_coe_eq_clarkeGradSubdiff hlip,
          VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hconv
            hcont.continuousAt] at hζ
        have hy_ineq := hζ y
        simp only [φ₁, φ, EReal.toReal_coe, zero_mul, sub_zero, EReal.coe_le_coe_iff]
        exact hy_ineq⟩⟩
  have hstand : StandingAssumptions φ₁ (0 : ℝ → ℝ) id (1 : ℝ) Set.univ := by
    rw [standingAssumptions_iff]
    refine ⟨fun _ ↦ EReal.coe_ne_bot _, ?_, continuous_zero.lowerSemicontinuous,
      objFun_ne_top_iff.2 (EReal.coe_ne_top _), isOpen_univ, subset_univ _, hplr, ?_, ?_⟩
    · exact continuous_coe_real_ereal.comp
        (continuous_const.mul (continuous_norm.pow 2)) |>.lowerSemicontinuous
    · rw [isLocallyLipschitzOn_iff]; intro z _
      exact ⟨0, univ, univ_mem, (LipschitzWith.const 0).lipschitzOnWith⟩
    · rw [isLocallyLipschitzOn_iff]; intro z _
      exact ⟨1, univ, univ_mem, LipschitzWith.id.lipschitzOnWith⟩
  have hld : IsLowerDefiniteOn (id : ℝ → ℝ) Set.univ 1 := by
    rw [isLowerDefiniteOn_iff]
    intro z _ v d hd
    have hl : HasDerivAt (fun t : ℝ ↦ z + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
    have hfl : HasDerivAt ((id : ℝ → ℝ) ∘ fun t : ℝ ↦ z + t • v) (id v) 0 := hl
    have hgd := graphicalDerivSingle_comp_hasDerivAt (F := (id : ℝ → ℝ))
      ⟨1, univ, univ_mem, LipschitzWith.id.lipschitzOnWith⟩ hl hfl
    rw [zero_smul, add_zero] at hgd
    rw [graphicalDerivSingle_def, hgd, mem_singleton_iff] at hd
    subst hd
    rw [real_inner_self_eq_norm_sq, one_mul]
  have homega : (0 : ℝ) ∈ omegaLimitSet x := mem_omegaLimitSet_iff.2
    ⟨Nat.cast, fun n ↦ Nat.cast_nonneg n, tendsto_natCast_atTop_atTop,
      hx_lim.comp tendsto_natCast_atTop_atTop⟩
  have hc1_toReal : IsC1PlusOn (fun z ↦ (φ₁ z).toReal) Set.univ := by
    simpa [φ₁] using hc1
  refine ⟨hstand, hld, ⟨1, one_pos, fun z _ ↦ ?_⟩,
    ⟨LinearMap.id.isLinear, fun u v ↦ rfl⟩,
    ⟨fun _ _ ↦ EReal.coe_ne_top _, hc1_toReal⟩, homega, hx_en⟩
  rw [objFun_apply, Pi.zero_apply, EReal.coe_zero, add_zero, EReal.coe_le_coe_iff]
  have h0 : 0 ≤ φ z := by positivity
  nlinarith [norm_nonneg z]

private lemma quadratic_subdiff_eq_singleton (y : ℝ) :
    VariationalAnalysis.innerErealClarkeSubdiff
      (fun z : ℝ ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)) y = {y} := by
  let φ : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  have hgrad : HasStrictFDerivAt φ (innerSL ℝ y) y := by
    have h1 := hasStrictFDerivAt_norm_sq y
    have h2 := h1.const_mul (1 / 2 : ℝ)
    convert h2 using 1
    ext
    simp
  have hlip : VariationalAnalysis.IsLocallyLipschitzAt φ y := by
    obtain ⟨K, s, hs, hKs⟩ := hgrad.exists_lipschitzOnWith
    exact ⟨(K : ℝ),
      VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2 ⟨s, hs, hKs⟩⟩
  rw [show (fun z : ℝ ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)) = fun z ↦ (φ z : EReal) from rfl,
    VariationalAnalysis.innerErealClarkeSubdiff_coe_eq_clarkeGradSubdiff hlip]
  exact hgrad.clarkeGradSubdiff_eq_singleton

/-- Non-degenerate joint-hypothesis witness for `main_theorem_prox_reg` (all standing,
lower-definiteness, linear lower growth, repaired `Uniq1`, and `Uniq2` conditions satisfied on `ℝ`
with nontrivial initial point `x₀ = 1`). -/
theorem nonvacuity_main_theorem_prox_reg :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : FiniteDimensional ℝ E) (φ₁ : E → EReal) (φ₂ : E → ℝ) (F : E → E)
      (x₀ : E) (Ω : Set E) (ρ : ℝ),
      StandingAssumptions φ₁ φ₂ F x₀ Ω ∧
      0 < ρ ∧
      IsLowerDefiniteOn F Ω ρ ∧
      (∃ α > (0 : ℝ), ∀ x ∈ Ω, ((-α * (‖x‖ + 1) : ℝ) : EReal) ≤ objFun φ₁ φ₂ x) ∧
      (IsLinearMap ℝ F ∧ (∀ u v : E, ⟪F u, v⟫_ℝ = ⟪u, F v⟫_ℝ) ∧ φ₂ = 0) ∧
      ((∀ z ∈ Ω, φ₁ z ≠ ⊤) ∧ IsC1PlusOn (fun z ↦ (φ₁ z).toReal) Ω ∧ φ₂ = 0) :=
  let ⟨h1, h2, h3, h4, h5, _, _⟩ := quadratic_c1plus_data
  ⟨ℝ, inferInstance, inferInstance, inferInstance, _, 0, id, 1, Set.univ, 1,
    h1, one_pos, h2, h3, ⟨h4.1, h4.2, rfl⟩, ⟨h5.1, h5.2, rfl⟩⟩

/-- Non-degenerate joint-hypothesis witness for `rateundermetric_reg` (including case `(i)` with
`σ = 0 < κ⁻¹` and strong metric subregularity with modulus `κ = 1`). -/
theorem nonvacuity_rateundermetric_reg :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : FiniteDimensional ℝ E) (φ₁ : E → EReal) (φ₂ : E → ℝ) (F : E → E)
      (x₀ : E) (Ω : Set E) (ρ κ σ : ℝ) (x : ℝ → E) (xStar : E),
      StandingAssumptions φ₁ φ₂ F x₀ Ω ∧
      IsEnergeticWith φ₁ φ₂ F x₀ ρ x ∧
      xStar ∈ omegaLimitSet x ∧
      0 < κ ∧
      IsStronglyMetricallySubregularAtWith
        (fun y ↦ {v : E | ∃ v₁ ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ y,
          ∃ v₂ ∈ VariationalAnalysis.clarkeGradSubdiff φ₂ y, v = v₁ + v₂}) xStar 0 κ ∧
      σ < κ⁻¹ ∧
      IsWeaklyConvexAroundWith σ φ₁ xStar ∧
      φ₂ = 0 := by
  obtain ⟨hstand, _, _, _, _, homega, hx_en⟩ := quadratic_c1plus_data
  let φ : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  let φ₁ : ℝ → EReal := fun z ↦ (φ z : EReal)
  have hD_eq : ∀ y : ℝ, {v : ℝ | ∃ v₁ ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ y,
      ∃ v₂ ∈ VariationalAnalysis.clarkeGradSubdiff (0 : ℝ → ℝ) y, v = v₁ + v₂} = {y} := by
    intro y; ext v
    have hsub : VariationalAnalysis.innerErealClarkeSubdiff φ₁ y = {y} :=
      quadratic_subdiff_eq_singleton y
    simp [hsub, VariationalAnalysis.clarkeGradSubdiff_zero]
  have hsub : IsStronglyMetricallySubregularAtWith
      (fun y : ℝ ↦ {v : ℝ | ∃ v₁ ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ y,
        ∃ v₂ ∈ VariationalAnalysis.clarkeGradSubdiff (0 : ℝ → ℝ) y, v = v₁ + v₂}) 0 0 1 := by
    rw [isStronglyMetricallySubregularAtWith_iff]
    refine ⟨?_, zero_le_one, univ, univ_mem, univ, univ_mem, fun y _ v hv ↦ ?_⟩
    · rw [hD_eq 0]; exact mem_singleton 0
    · rw [hD_eq y] at hv
      obtain ⟨rfl, _⟩ := hv
      simp
  have hwc : IsWeaklyConvexAroundWith 0 φ₁ 0 := by
    rw [isWeaklyConvexAroundWith_iff]
    refine ⟨univ, univ_mem, convex_univ, fun a _ b _ t ht ↦ ?_⟩
    simp only [φ₁, φ, smul_eq_mul, Real.norm_eq_abs, sq_abs, zero_mul, EReal.coe_zero, add_zero]
    rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have h1 : (t * a + (1 - t) * b) ^ 2 ≤ t * a ^ 2 + (1 - t) * b ^ 2 := by
      have : t * (1 - t) * (a - b) ^ 2 ≥ 0 :=
        mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg _)
      nlinarith
    linarith
  exact ⟨ℝ, inferInstance, inferInstance, inferInstance, φ₁, 0, id, 1, Set.univ, 1, 1, 0,
    _, 0, hstand, hx_en, homega, one_pos, hsub, by norm_num, hwc, rfl⟩

/-- Non-degenerate joint-hypothesis witness for `thm_KL` (satisfied on `ℝ` with
`φ₁(z) = (1 / 2) * ‖z‖²`, `φ₂ = 0`, `F = id`, `x₀ = 1`, and desingularizing function
`ψ(t) = 2 * √t`). -/
theorem nonvacuity_thm_KL :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : FiniteDimensional ℝ E) (φ₁ : E → EReal) (φ₂ : E → ℝ) (F : E → E)
      (x₀ : E) (Ω : Set E) (x : ℝ → E) (xStar : E),
      StandingAssumptions φ₁ φ₂ F x₀ Ω ∧
      IsEnergetic φ₁ φ₂ F x₀ x ∧
      xStar ∈ omegaLimitSet x ∧
      IsStructuredKL φ₁ φ₂ xStar := by
  obtain ⟨hstand, _, _, _, _, homega, hx_en⟩ := quadratic_c1plus_data
  let φ : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  let φ₁ : ℝ → EReal := fun z ↦ (φ z : EReal)
  let ψ : ℝ → ℝ := fun t ↦ 2 * Real.sqrt t
  have hconc : ConcaveOn ℝ (Icc 0 1) ψ := by
    refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    dsimp [ψ]
    have hsqrt_le : a * Real.sqrt x + b * Real.sqrt y ≤ Real.sqrt (a * x + b * y) := by
      refine Real.le_sqrt_of_sq_le ?_
      have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.1
      have hsqy : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.1
      have hdiff : 0 ≤ a * b * (Real.sqrt x - Real.sqrt y) ^ 2 :=
        mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      have heq : (a * Real.sqrt x + b * Real.sqrt y) ^ 2 =
          a * Real.sqrt x ^ 2 + b * Real.sqrt y ^ 2 - a * b * (Real.sqrt x - Real.sqrt y) ^ 2 := by
        have hb_eq : b = 1 - a := by linarith
        rw [hb_eq]
        ring
      rw [heq, hsqx, hsqy]
      exact sub_le_self _ hdiff
    change a * (2 * Real.sqrt x) + b * (2 * Real.sqrt y) ≤ 2 * Real.sqrt (a * x + b * y)
    linarith
  have hKL : IsStructuredKL φ₁ (0 : ℝ → ℝ) 0 := by
    rw [isStructuredKL_iff]
    refine ⟨1, ψ, isStructuredKLWith_iff.2
      ⟨fun _ ↦ EReal.coe_ne_bot _, objFun_ne_top_iff.2 (EReal.coe_ne_top _), zero_lt_one,
        by simp [ψ], fun t _ ↦ by dsimp [ψ]; positivity,
        (continuous_const.mul Real.continuous_sqrt).continuousOn, hconc,
        fun t ht ↦ ?_, fun t ht ↦ ?_, fun z _ htop hlt1 hlt2 ↦ ?_⟩⟩
    · exact ((contDiffAt_id.sqrt ht.1.ne').const_smul (2 : ℝ)).contDiffWithinAt
    · have hd : HasDerivAt ψ (2 * ((2 * Real.sqrt t)⁻¹)) t := by
        simpa [ψ, one_div] using ((hasDerivAt_id t).sqrt ht.1.ne').const_mul 2
      rw [hd.deriv]
      have hsq : 0 < Real.sqrt t := Real.sqrt_pos.2 ht.1
      positivity
    · have hobj0 : (objFun φ₁ (0 : ℝ → ℝ) 0).toReal = 0 := by simp [φ₁, φ]
      have hobjz : (objFun φ₁ (0 : ℝ → ℝ) z).toReal = (1 / 2 : ℝ) * ‖z‖ ^ 2 := by
        simp only [objFun_apply, Pi.zero_apply, EReal.coe_zero, add_zero, φ₁, φ, EReal.toReal_coe]
      have hpos : 0 < ‖z‖ ^ 2 / 2 := by rw [hobj0, hobjz] at hlt1; linarith
      have hd : HasDerivAt ψ (2 * ((2 * Real.sqrt (‖z‖ ^ 2 / 2))⁻¹)) (‖z‖ ^ 2 / 2) := by
        simpa [ψ, one_div] using ((hasDerivAt_id _).sqrt hpos.ne').const_mul 2
      have hderiv_val : deriv ψ ((objFun φ₁ 0 z).toReal - (objFun φ₁ 0 0).toReal) =
          (Real.sqrt (‖z‖ ^ 2 / 2))⁻¹ := by
        rw [hobj0, hobjz, sub_zero, show (1 / 2 : ℝ) * ‖z‖ ^ 2 = ‖z‖ ^ 2 / 2 by ring, hd.deriv]
        have hsq_pos : 0 < Real.sqrt (‖z‖ ^ 2 / 2) := Real.sqrt_pos.2 hpos
        field_simp [hsq_pos.ne']
      have hdist_val : Metric.infDist (0 : ℝ) {v : ℝ |
          ∃ v₁ ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ z,
          ∃ v₂ ∈ VariationalAnalysis.clarkeGradSubdiff (0 : ℝ → ℝ) z, v = v₁ + v₂} = ‖z‖ := by
        have hset : {v : ℝ | ∃ v₁ ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ z,
            ∃ v₂ ∈ VariationalAnalysis.clarkeGradSubdiff (0 : ℝ → ℝ) z, v = v₁ + v₂} = {z} := by
          ext v
          have hsub : VariationalAnalysis.innerErealClarkeSubdiff φ₁ z = {z} :=
            quadratic_subdiff_eq_singleton z
          simp [hsub, VariationalAnalysis.clarkeGradSubdiff_zero]
        rw [hset, Metric.infDist_singleton, dist_zero_left]
      rw [hderiv_val, hdist_val]
      have hsq_pos : 0 < Real.sqrt (‖z‖ ^ 2 / 2) := Real.sqrt_pos.2 hpos
      rw [inv_mul_eq_div, one_le_div hsq_pos]
      calc Real.sqrt (‖z‖ ^ 2 / 2)
          ≤ Real.sqrt (‖z‖ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖z‖])
        _ = ‖z‖ := Real.sqrt_sq (norm_nonneg z)
  exact ⟨ℝ, inferInstance, inferInstance, inferInstance, φ₁, 0, id, 1, Set.univ, _, 0,
    hstand, hx_en.isEnergetic, homega, hKL⟩

end JointWitnesses

end Papers.arxiv_2412_05952
