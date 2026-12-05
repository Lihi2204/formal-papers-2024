module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Stańczy, Dorota Bors, "Dynamical
   system describing cloud of particles in relativistic and non-relativistic framework",
   arXiv:2412.20791 (v1), https://arxiv.org/abs/2412.20791. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2412_20791.Defs

import PaperLib.Analysis.ODE.CompactExit
import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Analysis.ODE.PiecewiseSmooth
import PaperLib.Analysis.ODE.PlanarSaddleManifold
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2412_20791.HeteroclinicBound
import Papers.arxiv_2412_20791.LyapunovAndStability

/-!
# Existence of Heteroclinic Trajectories for Cloud-of-Particles Planar Systems

Existence of global heteroclinic trajectories connecting `(0, 0)` at `-∞` to `(z, z)` at `+∞`
for the planar cloud dynamical system `cloudField a b`, established by combining the $C^1$
unstable saddle separatrix at `(0, 0)` (`ODE.exists_planarC1Field_separatrix_isIntegralCurve`),
forward roof and Lyapunov-level compact trapping
(`ODE.exists_globalForwardODESol_of_compact_trap`), and Barbalat's convergence criterion
(`ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivWithinAt`), followed by specializations
to all four astrophysical coefficient families.

## Main declarations

* `Papers.arxiv_2412_20791.exists_heteroclinicTrajectory`: general heteroclinic existence
  theorem under the repaired Section 7 structural, boundary, and potential-level hypotheses.
* `Papers.arxiv_2412_20791.exists_heteroclinicTrajectory_nonrel`: non-relativistic
  Smoluchowski--Poisson model connecting `(0, 0)` to `(2, 2)`.
* `Papers.arxiv_2412_20791.exists_heteroclinicTrajectory_rel`: stiff relativistic TOV model
  on `(-∞, 1)` connecting `(0, 0)` to `(1 / 2, 1 / 2)`.
* `Papers.arxiv_2412_20791.exists_heteroclinicTrajectory_rescaledRel`: `8π`-rescaled
  relativistic TOV model on `(-∞, 1 / (8π))` connecting `(0, 0)` to `(1 / (16π), 1 / (16π))`.
* `Papers.arxiv_2412_20791.exists_heteroclinicTrajectory_kappa`: linear equation-of-state TOV
  model on `(-∞, 1)` connecting `(0, 0)` to `(kappaZ κ, kappaZ κ)` for every `κ > 0`.

## Source correspondence

* `pde04-arxiv.tex` (`arXiv:2412.20791v1`), Section 3 (line 64),
  Section 6 (lines 95--129), Section 7 (lines 130--240), and Section 8 (lines 250--257).
-/

public section

namespace Papers.arxiv_2412_20791

open Filter Metric Set Topology

/-! ## 1. Backward Unstable-Manifold Branch and Forward Compact Trap -/

private lemma hasDerivWithinAt_cloud_fst {a b : ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt γ (cloudField a b (γ t)) s t) :
    HasDerivWithinAt (fun u ↦ (γ u).1) ((γ t).2 - (γ t).1) s t := by
  simpa only [ContinuousLinearMap.coe_fst', Function.comp_def, cloudField_fst] using
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t h

private lemma hasDerivWithinAt_cloud_snd {a b : ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt γ (cloudField a b (γ t)) s t) :
    HasDerivWithinAt (fun u ↦ (γ u).2)
      (a (γ t).1 * (γ t).2 - b (γ t).1 * (γ t).2 ^ 2) s t := by
  simpa only [ContinuousLinearMap.coe_snd', Function.comp_def, cloudField_snd] using
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t h

private lemma contDiffOn_cloudField {a b : ℝ → ℝ} {I : Set ℝ}
    (ha : ContDiffOn ℝ 1 a I) (hb : ContDiffOn ℝ 1 b I) :
    ContDiffOn ℝ 1 (cloudField a b) (I ×ˢ univ) := by
  rw [cloudField_def]
  have ha1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ a p.1) (I ×ˢ univ) :=
    ha.comp contDiffOn_fst fun _ hp ↦ hp.1
  have hb1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ b p.1) (I ×ˢ univ) :=
    hb.comp contDiffOn_fst fun _ hp ↦ hp.1
  exact (contDiffOn_snd.sub contDiffOn_fst).prodMk
    ((ha1.mul contDiffOn_snd).sub (hb1.mul (contDiffOn_snd.pow 2)))

private lemma exists_backward_separatrix_branch {a b : ℝ → ℝ} {I : Set ℝ} {w : ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (h0I : 0 ∈ I)
    (ha : ContDiffOn ℝ 1 a I) (hb : ContDiffOn ℝ 1 b I)
    (hb_nonneg : ∀ x ∈ I, 0 ≤ b x) (hw : 0 < w) (ha0 : 0 < a 0)
    (hbx : ∀ x ∈ Icc 0 w, a x - a 0 ≤ (a 0 + 1) * x * b x) :
    ∃ p₀ : ℝ × ℝ, ∃ γ_back : ℝ → ℝ × ℝ,
      0 < p₀.1 ∧ p₀.1 < w ∧ p₀.1 < p₀.2 ∧ p₀ ∈ roofSet (a 0) w ∧
      γ_back 0 = p₀ ∧
      IsIntegralCurveOn γ_back (fun _ ↦ cloudField a b) (Iic 0) ∧
      (∀ t ≤ 0, (γ_back t).1 ∈ I ∧ 0 < (γ_back t).1 ∧ (γ_back t).1 < w ∧
        (γ_back t).1 < (γ_back t).2) ∧
      Tendsto γ_back atBot (𝓝 (0, 0)) := by
  have hV_cd : ContDiffOn ℝ 1 (cloudField a b) (I ×ˢ univ) := contDiffOn_cloudField ha hb
  have hV_lip : LocallyLipschitzOn (I ×ˢ univ) (cloudField a b) :=
    hV_cd.locallyLipschitzOn (hI_conv.prod convex_univ)
  have hV_cd0 : ContDiffAt ℝ 1 (cloudField a b) (0, 0) :=
    hV_cd.contDiffAt ((hI_open.prod isOpen_univ).mem_nhds ⟨h0I, trivial⟩)
  have ha0_cont : ContinuousAt a 0 := (ha.contDiffAt (hI_open.mem_nhds h0I)).continuousAt
  have hb0_cont : ContinuousAt b 0 := (hb.contDiffAt (hI_open.mem_nhds h0I)).continuousAt
  have hdV : HasFDerivAt (cloudField a b)
      (((-1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + a 0 • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (0, 0) := by
    have hfd := hasFDerivAt_cloudField_origin ha0_cont hb0_cont
    rw [ODE.prodMatrixCLM_def] at hfd
    simpa [jacobianOrigin_apply] using hfd
  obtain ⟨y_sep, hy_cd, hy0, hy_deriv0, _, δ, hδ, hflow⟩ :=
    ODE.exists_planarC1Field_separatrix_isIntegralCurve hV_cd0 (cloudField_zero a b) hdV
      (by ring : (1 : ℝ) * (a 0 + 1) ^ 2 + (-1 - a 0) * (a 0 + 1) - 0 = 0)
      (by linarith : (-1 : ℝ) + 1 * (a 0 + 1) ≠ 0)
      (div_neg_of_neg_of_pos (by linarith) (by linarith : 0 < (-1 : ℝ) + 1 * (a 0 + 1)))
  have hy_sub_deriv : HasDerivAt (fun x ↦ y_sep x - x) (a 0) 0 := by
    have hyd : HasDerivAt y_sep (a 0 + 1) 0 :=
      (hy_cd.differentiableAt one_ne_zero).hasDerivAt.congr_deriv hy_deriv0
    exact (hyd.sub (hasDerivAt_id' 0)).congr_deriv (by ring)
  have hslope_pos : ∀ᶠ x in 𝓝[≠] (0 : ℝ), 0 < (y_sep x - x) / x := by
    have hlim : Tendsto (fun x ↦ (y_sep x - x) / x) (𝓝[≠] (0 : ℝ)) (𝓝 (a 0)) :=
      (hasDerivAt_iff_tendsto_slope.mp hy_sub_deriv).congr fun x ↦ by simp [slope_def_field, hy0]
    exact hlim.eventually (Ioi_mem_nhds ha0)
  obtain ⟨δ_s, hδ_s, hball_s⟩ := Metric.mem_nhdsWithin_iff.mp hslope_pos
  obtain ⟨δ_I, hδ_I, hball_I⟩ := Metric.mem_nhds_iff.mp (hI_open.mem_nhds h0I)
  let r₁ : ℝ := min (min δ w) (min δ_s δ_I) / 2
  have hr₁ : 0 < r₁ := half_pos (lt_min (lt_min hδ hw) (lt_min hδ_s hδ_I))
  have hr₁_δ : r₁ < δ :=
    (half_lt_self (lt_min (lt_min hδ hw) (lt_min hδ_s hδ_I))).trans_le
      ((min_le_left _ _).trans (min_le_left _ _))
  have hr₁_w : r₁ < w :=
    (half_lt_self (lt_min (lt_min hδ hw) (lt_min hδ_s hδ_I))).trans_le
      ((min_le_left _ _).trans (min_le_right _ _))
  have hr₁_s : r₁ < δ_s :=
    (half_lt_self (lt_min (lt_min hδ hw) (lt_min hδ_s hδ_I))).trans_le
      ((min_le_right _ _).trans (min_le_left _ _))
  have hr₁_I : r₁ < δ_I :=
    (half_lt_self (lt_min (lt_min hδ hw) (lt_min hδ_s hδ_I))).trans_le
      ((min_le_right _ _).trans (min_le_right _ _))
  have hIcc_sub_I : Icc 0 r₁ ⊆ I := fun x hx ↦ hball_I <| by
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2.trans_lt hr₁_I
  have hy_above : ∀ x ∈ Ioc 0 r₁, x < y_sep x := fun x hx ↦ by
    have hmem : x ∈ ball (0 : ℝ) δ_s := by
      rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hx.1]
      exact hx.2.trans_lt hr₁_s
    have hdiv : 0 < (y_sep x - x) / x := hball_s ⟨hmem, hx.1.ne'⟩
    linarith [(div_pos_iff_of_pos_right hx.1).mp hdiv]
  let x₀ : ℝ := r₁ / 2
  have hx₀_ball : x₀ ∈ ball (0 : ℝ) δ := by
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hr₁)]
    exact (half_lt_self hr₁).trans hr₁_δ
  obtain ⟨γ₀, hγ₀_ode, hγ₀_0, hγ₀_bot, hγ₀_graph⟩ :=
    (hflow x₀ hx₀_ball).2 (by linarith : 0 < (-1 : ℝ) + 1 * (a 0 + 1))
  have hγ₀_in_Ioo : ∀ t ≤ 0, (γ₀ t).1 ∈ Ioo 0 r₁ := fun t ht ↦ by
    by_contra hnot
    let S : Set ℝ := Icc t 0 ∩ {s | (γ₀ s).1 ∉ Ioo 0 r₁}
    have hcγ : ContinuousOn γ₀ (Icc t 0) :=
      (hγ₀_ode.mono Icc_subset_Iic_self).continuousOn
    have hS_cl : IsClosed S :=
      (continuous_fst.comp_continuousOn hcγ).preimage_isClosed_of_isClosed isClosed_Icc
        isOpen_Ioo.isClosed_compl
    let t_star : ℝ := sSup S
    have hS_ne : S.Nonempty := ⟨t, left_mem_Icc.mpr ht, hnot⟩
    have hS_bdd : BddAbove S := ⟨0, fun _ hs ↦ hs.1.2⟩
    have hts_mem : t_star ∈ S := hS_cl.csSup_mem hS_ne hS_bdd
    have hts_lt0 : t_star < 0 := lt_of_le_of_ne hts_mem.1.2 fun heq ↦ by
      have hnot0 : (γ₀ 0).1 ∉ Ioo 0 r₁ := heq ▸ hts_mem.2
      rw [hγ₀_0] at hnot0
      exact hnot0 ⟨half_pos hr₁, half_lt_self hr₁⟩
    have hIoc_in : ∀ s ∈ Ioc t_star 0, (γ₀ s).1 ∈ Ioo 0 r₁ := fun s hs ↦ by
      by_contra hnot_s
      exact hs.1.not_ge (le_csSup hS_bdd ⟨⟨hts_mem.1.1.trans hs.1.le, hs.2⟩, hnot_s⟩)
    have hcγ_ts : ContinuousOn γ₀ (Icc t_star 0) :=
      (hγ₀_ode.mono Icc_subset_Iic_self).continuousOn
    have hlim_fst : Tendsto (fun s ↦ (γ₀ s).1) (𝓝[Ioc t_star 0] t_star) (𝓝 (γ₀ t_star).1) :=
      (continuous_fst.comp_continuousOn hcγ_ts t_star (left_mem_Icc.mpr hts_lt0.le)).mono_left
        (nhdsWithin_mono t_star fun _ hs ↦ ⟨hs.1.le, hs.2⟩)
    have : (𝓝[Ioc t_star 0] t_star).NeBot := by
      rw [nhdsWithin_Ioc_eq_nhdsGT hts_lt0]; infer_instance
    have hts_ge0 : 0 ≤ (γ₀ t_star).1 := ge_of_tendsto hlim_fst
      (eventually_nhdsWithin_of_forall fun s hs ↦ (hIoc_in s hs).1.le)
    have hts_ler1 : (γ₀ t_star).1 ≤ r₁ := le_of_tendsto hlim_fst
      (eventually_nhdsWithin_of_forall fun s hs ↦ (hIoc_in s hs).2.le)
    have hall_Icc : ∀ s ∈ Icc t_star 0, (γ₀ s).1 ∈ Icc 0 r₁ := fun s hs ↦
      hs.1.eq_or_lt.elim (fun h ↦ h ▸ ⟨hts_ge0, hts_ler1⟩) fun h ↦
        Ioo_subset_Icc_self (hIoc_in s ⟨h, hs.2⟩)
    rcases eq_or_lt_of_le hts_ge0 with hzero | hpos
    · have hγ_ts_zero : γ₀ t_star = (0, 0) :=
        Prod.ext hzero.symm ((hγ₀_graph t_star hts_lt0.le).trans (by rw [← hzero, hy0]))
      let σ₁ : ℝ → ℝ × ℝ := fun s ↦ γ₀ (t_star + s)
      have hσ₁ : ODE.IsLocalForwardODESol (cloudField a b) (I ×ˢ univ) (0, 0) (-t_star) σ₁ := by
        refine ⟨neg_nonneg.mpr hts_lt0.le, by simp [σ₁, hγ_ts_zero], fun s hs ↦
          ⟨hIcc_sub_I (hall_Icc (t_star + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩), trivial⟩,
          fun s hs ↦ ?_⟩
        have hmaps : MapsTo (fun u : ℝ ↦ t_star + u) (Icc 0 (-t_star)) (Iic 0) := fun u hu ↦ by
          change t_star + u ≤ 0; linarith [hu.2]
        have hd_add : HasDerivWithinAt (fun u : ℝ ↦ t_star + u) 1 (Icc 0 (-t_star)) s := by
          simpa using ((hasDerivAt_id' s).const_add t_star).hasDerivWithinAt
        simpa [σ₁, Function.comp_def, one_smul] using
          (hγ₀_ode (t_star + s) (hmaps hs)).scomp s hd_add hmaps
      have hσ₂ : ODE.IsLocalForwardODESol (cloudField a b) (I ×ˢ univ) (0, 0) (-t_star)
          (fun _ ↦ (0, 0)) :=
        ⟨neg_nonneg.mpr hts_lt0.le, rfl, fun _ _ ↦ ⟨h0I, trivial⟩, fun s _ ↦ by
          rw [cloudField_zero]; exact hasDerivWithinAt_const s (Icc 0 (-t_star)) (0, 0)⟩
      have heq0 := ODE.eqOn_Icc_of_locallyLipschitzOn hV_lip hσ₁ hσ₂
        (right_mem_Icc.mpr (neg_nonneg.mpr hts_lt0.le))
      have hx0_zero : x₀ = 0 := by
        have h1 := congrArg Prod.fst heq0
        simpa [σ₁, hγ₀_0] using h1
      dsimp [x₀] at hx0_zero
      linarith [half_pos hr₁]
    · have hts_eq_r1 : (γ₀ t_star).1 = r₁ := le_antisymm hts_ler1 <| not_lt.mp fun hlt ↦
        hts_mem.2 ⟨hpos, hlt⟩
      have hmono_fst : StrictMonoOn (fun s ↦ (γ₀ s).1) (Icc t_star 0) := by
        refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun s ↦ (γ₀ s).2 - (γ₀ s).1)
          (convex_Icc t_star 0) (continuous_fst.comp_continuousOn hcγ_ts)
          (fun s hs ↦ ?_) fun s hs ↦ ?_
        · exact hasDerivWithinAt_cloud_fst
            ((hγ₀_ode s (interior_subset hs).2).mono (interior_subset.trans Icc_subset_Iic_self))
        · have hs_in : (γ₀ s).1 ∈ Ioc 0 r₁ := by
            have hs' := Ioo_subset_Ioc_self (by simpa [interior_Icc] using hs)
            exact ⟨(hIoc_in s hs').1, (hIoc_in s hs').2.le⟩
          exact sub_pos.mpr
            (by rw [hγ₀_graph s (interior_subset hs).2]; exact hy_above _ hs_in)
      have hlt_fst := hmono_fst (left_mem_Icc.mpr hts_lt0.le) (right_mem_Icc.mpr hts_lt0.le)
        hts_lt0
      dsimp only at hlt_fst
      rw [hts_eq_r1, hγ₀_0] at hlt_fst
      dsimp [x₀] at hlt_fst
      linarith [half_lt_self hr₁]
  have hγ₀_dom : ∀ t ≤ 0, (γ₀ t).1 ∈ I ∧ 0 < (γ₀ t).1 ∧ (γ₀ t).1 ≤ w ∧ 0 < (γ₀ t).2 :=
    fun t ht ↦ by
      have ht_in := hγ₀_in_Ioo t ht
      have hlt_snd : (γ₀ t).1 < (γ₀ t).2 := by
        rw [hγ₀_graph t ht]; exact hy_above _ ⟨ht_in.1, ht_in.2.le⟩
      exact ⟨hIcc_sub_I (Ioo_subset_Icc_self ht_in), ht_in.1, (ht_in.2.trans hr₁_w).le,
        ht_in.1.trans hlt_snd⟩
  have hroof := mem_roof_of_tendsto_atBot_Iic ha0 hb_nonneg hbx hγ₀_ode hγ₀_bot hγ₀_dom
  refine ⟨(x₀, y_sep x₀), γ₀, half_pos hr₁, (half_lt_self hr₁).trans hr₁_w,
    hy_above x₀ ⟨half_pos hr₁, (half_lt_self hr₁).le⟩, hγ₀_0 ▸ hroof 0 le_rfl, hγ₀_0, hγ₀_ode,
    fun t ht ↦ ?_, hγ₀_bot⟩
  have ht_in := hγ₀_in_Ioo t ht
  exact ⟨hIcc_sub_I (Ioo_subset_Icc_self ht_in), ht_in.1, ht_in.2.trans hr₁_w,
    by rw [hγ₀_graph t ht]; exact hy_above _ ⟨ht_in.1, ht_in.2.le⟩⟩

private lemma forward_below_z_lt_snd {a b r : ℝ → ℝ} {I : Set ℝ} {z T : ℝ} {p₀ : ℝ × ℝ}
    {γ_l : ℝ → ℝ × ℝ}
    (hr_pos : ∀ x ∈ I, x ≠ z → 0 < r x) (hb_nonneg : ∀ x ∈ I, 0 ≤ b x)
    (hrel : ∀ x ∈ I, z * b x - a x = -r x * (z - x))
    (hp0_pos : 0 < p₀.1) (hp0_lt : p₀.1 < p₀.2)
    (hγ_l : ODE.IsLocalForwardODESol (cloudField a b) (I ×ˢ Ioi 0) p₀ T γ_l)
    {t : ℝ} (htT : t ∈ Icc 0 T) (hlt_z : ∀ s ∈ Icc 0 t, (γ_l s).1 < z) :
    ∀ s ∈ Icc 0 t, p₀.1 ≤ (γ_l s).1 ∧ (γ_l s).1 < (γ_l s).2 := by
  let g : ℝ → ℝ := fun s ↦ (γ_l s).2 - (γ_l s).1
  have hcγ : ContinuousOn γ_l (Icc 0 t) := hγ_l.continuousOn.mono (Icc_subset_Icc_right htT.2)
  have hcg : ContinuousOn g (Icc 0 t) :=
    (continuous_snd.comp_continuousOn hcγ).sub (continuous_fst.comp_continuousOn hcγ)
  have hgt : ∀ s ∈ Icc 0 t, (γ_l s).1 < (γ_l s).2 := by
    by_contra hnot; push Not at hnot
    let S : Set ℝ := {s ∈ Icc 0 t | g s ≤ 0}
    have hS_cl : IsClosed S := hcg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hS_ne : S.Nonempty := by
      obtain ⟨s, hs, hle⟩ := hnot; exact ⟨s, hs, sub_nonpos.mpr hle⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
    let t_star : ℝ := sInf S
    have hts_mem : t_star ∈ S := hS_cl.csInf_mem hS_ne hS_bdd
    have hts_pos : 0 < t_star := lt_of_le_of_ne hts_mem.1.1 fun heq ↦ by
      have h0 : g 0 ≤ 0 := heq ▸ hts_mem.2
      dsimp [g] at h0; rw [hγ_l.apply_zero] at h0; linarith
    have hIco_pos : ∀ s ∈ Ico 0 t_star, 0 < g s := fun s hs ↦ by
      by_contra hle; push Not at hle
      exact hs.2.not_ge (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans hts_mem.1.2⟩, hle⟩)
    have hmono_x : StrictMonoOn (fun s ↦ (γ_l s).1) (Icc 0 t_star) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun s ↦ (γ_l s).2 - (γ_l s).1)
        (convex_Icc 0 t_star)
        (continuous_fst.comp_continuousOn (hcγ.mono (Icc_subset_Icc_right hts_mem.1.2)))
        (fun s hs ↦ ?_) fun s hs ↦ ?_
      · exact hasDerivWithinAt_cloud_fst
          ((hγ_l.hasDerivWithinAt ⟨(interior_subset hs).1,
            (interior_subset hs).2.trans (hts_mem.1.2.trans htT.2)⟩).mono
            (interior_subset.trans (Icc_subset_Icc_right (hts_mem.1.2.trans htT.2))))
      · have hs' : s ∈ Ico 0 t_star :=
          Ioo_subset_Ico_self (by simpa [interior_Icc] using hs)
        exact hIco_pos s hs'
    have hx_pos : 0 < (γ_l t_star).1 :=
      hp0_pos.trans (hγ_l.apply_zero ▸ hmono_x (left_mem_Icc.mpr hts_pos.le)
        (right_mem_Icc.mpr hts_pos.le) hts_pos)
    have hx_lt_z : (γ_l t_star).1 < z := hlt_z t_star hts_mem.1
    have hlim_g : Tendsto g (𝓝[Ico 0 t_star] t_star) (𝓝 (g t_star)) :=
      (hcg t_star hts_mem.1).mono_left
        (nhdsWithin_mono t_star fun _ hs ↦ ⟨hs.1, hs.2.le.trans hts_mem.1.2⟩)
    have : (𝓝[Ico 0 t_star] t_star).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT hts_pos]; infer_instance
    have hg_ge0 : 0 ≤ g t_star := ge_of_tendsto hlim_g
      (eventually_nhdsWithin_of_forall fun s hs ↦ (hIco_pos s hs).le)
    have hg_eq0 : g t_star = 0 := le_antisymm hts_mem.2 hg_ge0
    have hyx_eq : (γ_l t_star).2 = (γ_l t_star).1 := sub_eq_zero.mp hg_eq0
    have hts_in_T : t_star ∈ Icc 0 T := ⟨hts_mem.1.1, hts_mem.1.2.trans htT.2⟩
    have hxI : (γ_l t_star).1 ∈ I := (hγ_l.mem_domain hts_in_T).1
    have hg_deriv : HasDerivWithinAt g
        ((cloudField a b (γ_l t_star)).2 - (cloudField a b (γ_l t_star)).1) (Icc 0 T) t_star :=
      show HasDerivWithinAt (fun s ↦ (γ_l s).2 - (γ_l s).1) _ _ _ from
        ((hasDerivWithinAt_cloud_snd (hγ_l.hasDerivWithinAt hts_in_T)).sub
          (hasDerivWithinAt_cloud_fst (hγ_l.hasDerivWithinAt hts_in_T))).congr_deriv
          (by rw [cloudField_fst, cloudField_snd])
    have hdg_pos : 0 < (cloudField a b (γ_l t_star)).2 - (cloudField a b (γ_l t_star)).1 := by
      have hdiag := diagonal_field_nonneg hx_pos.le hx_lt_z.le (hb_nonneg _ hxI)
        (hr_pos _ hxI hx_lt_z.ne).le (hrel _ hxI)
      have hprod : γ_l t_star = ((γ_l t_star).1, (γ_l t_star).1) := Prod.ext rfl hyx_eq
      rw [hprod, hdiag.1, sub_zero, hdiag.2.1]
      exact mul_pos hx_pos (add_pos_of_pos_of_nonneg
        (mul_pos (hr_pos _ hxI hx_lt_z.ne) (sub_pos.mpr hx_lt_z))
        (mul_nonneg (hb_nonneg _ hxI) (sub_nonneg.mpr hx_lt_z.le)))
    have hmem_lt : Ioo 0 t_star ∈ 𝓝[<] t_star :=
      Filter.mem_of_superset (inter_mem_nhdsWithin (Iio t_star) (Ioi_mem_nhds hts_pos))
        fun _ hs ↦ ⟨hs.2, hs.1⟩
    have hle_nhds : 𝓝[<] t_star ≤ 𝓝[Icc 0 T \ {t_star}] t_star := nhdsWithin_le_iff.mpr
      (Filter.mem_of_superset hmem_lt fun _ hs ↦ ⟨⟨hs.1.le, hs.2.le.trans hts_in_T.2⟩, hs.2.ne⟩)
    have hdg_nonpos : (cloudField a b (γ_l t_star)).2 - (cloudField a b (γ_l t_star)).1 ≤ 0 := by
      refine le_of_tendsto
        ((hasDerivWithinAt_iff_tendsto_slope.mp hg_deriv).mono_left hle_nhds) ?_
      filter_upwards [hmem_lt] with s hs
      rw [slope_def_field, hg_eq0, sub_zero]
      exact div_nonpos_of_nonneg_of_nonpos
        (hIco_pos s ⟨hs.1.le, hs.2⟩).le (sub_nonpos.mpr hs.2.le)
    linarith
  have hmono : MonotoneOn (fun s ↦ (γ_l s).1) (Icc 0 t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s ↦ (γ_l s).2 - (γ_l s).1)
      (convex_Icc 0 t) (continuous_fst.comp_continuousOn hcγ) (fun s hs ↦ ?_) fun s hs ↦ ?_
    · exact hasDerivWithinAt_cloud_fst
        ((hγ_l.hasDerivWithinAt ⟨(interior_subset hs).1,
          (interior_subset hs).2.trans htT.2⟩).mono
          (interior_subset.trans (Icc_subset_Icc_right htT.2)))
    · exact (sub_pos.mpr (hgt s (interior_subset hs))).le
  exact fun s hs ↦ ⟨hγ_l.apply_zero ▸ hmono ⟨le_rfl, htT.1⟩ hs hs.1, hgt s hs⟩

private lemma log_penalty_mono_Ici {z y₁ y₂ : ℝ} (hz : 0 < z) (hy₁ : z ≤ y₁) (hy₁₂ : y₁ ≤ y₂) :
    y₁ - z - z * Real.log (y₁ / z) ≤ y₂ - z - z * Real.log (y₂ / z) := by
  have hy₁_pos : 0 < y₁ := hz.trans_le hy₁
  have hy₂_pos : 0 < y₂ := hy₁_pos.trans_le hy₁₂
  have hmul_z := mul_le_mul_of_nonneg_right hy₁ (Real.log_nonneg ((one_le_div hy₁_pos).mpr hy₁₂))
  have hmul_y₁ := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hy₂_pos hy₁_pos)) hy₁_pos.le
  have hdiv : y₁ * (y₂ / y₁ - 1) = y₂ - y₁ := by field_simp [hy₁_pos.ne']
  have hlog_diff : Real.log (y₂ / z) - Real.log (y₁ / z) = Real.log (y₂ / y₁) := by
    rw [← Real.log_div (div_pos hy₂_pos hz).ne' (div_pos hy₁_pos hz).ne']
    congr 1; field_simp [hz.ne', hy₁_pos.ne']
  nlinarith

private lemma log_penalty_bounds {z E M : ℝ} (hz : 0 < z) (hE : 0 < E) (hzM : z < M) :
    let y_min : ℝ := z * Real.exp (-(E / z + 1))
    0 < y_min ∧ y_min < z ∧
      (∀ y > 0, y - z - z * Real.log (y / z) ≤ E → y_min ≤ y) ∧
      (∀ y > 0, y - z - z * Real.log (y / z) ≤ M - z - z * Real.log (M / z) → y ≤ M) := by
  intro y_min
  have hy_pos : 0 < y_min := mul_pos hz (Real.exp_pos _)
  have hy_lt_z : y_min < z := by
    have hexp_lt : Real.exp (-(E / z + 1)) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith [div_pos hE hz])
    simpa [y_min] using mul_lt_of_lt_one_right hz hexp_lt
  refine ⟨hy_pos, hy_lt_z, fun y hy hle ↦ ?_, fun y hy hle ↦ ?_⟩
  · by_contra hlt; push Not at hlt
    have hq_lt : y / z < Real.exp (-(E / z + 1)) := by
      rw [div_lt_iff₀ hz]
      simpa [y_min, mul_comm] using hlt
    have hlog_lt : Real.log (y / z) < -(E / z + 1) := by
      simpa [Real.log_exp] using Real.log_lt_log (div_pos hy hz) hq_lt
    have hmul_gt : E + z < -z * Real.log (y / z) := by
      have := mul_lt_mul_of_neg_left hlog_lt (neg_lt_zero.mpr hz)
      have heq : -z * -(E / z + 1) = E + z := by field_simp [hz.ne']
      linarith
    linarith
  · by_contra hgt; push Not at hgt
    have hM_pos : 0 < M := hz.trans hzM
    have hlog_le : Real.log (y / M) ≤ y / M - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hy hM_pos)
    have hlog_eq : Real.log (y / z) - Real.log (M / z) = Real.log (y / M) := by
      rw [← Real.log_div (div_pos hy hz).ne' (div_pos hM_pos hz).ne']
      congr 1; field_simp [hz.ne', hM_pos.ne']
    have hmul1 : z * Real.log (y / M) ≤ (z / M) * (y - M) := by
      calc z * Real.log (y / M) ≤ z * (y / M - 1) := mul_le_mul_of_nonneg_left hlog_le hz.le
        _ = (z / M) * (y - M) := by field_simp [hM_pos.ne']
    have hmul2 : (z / M) * (y - M) < 1 * (y - M) :=
      mul_lt_mul_of_pos_right ((div_lt_one hM_pos).mpr hzM) (sub_pos.mpr hgt)
    rw [← hlog_eq, mul_sub] at hmul1
    linarith

private lemma hasDerivWithinAt_lyapunovFun_Ici {a b r A B : ℝ → ℝ} {I : Set ℝ} {z t : ℝ}
    {γ : ℝ → ℝ × ℝ} (hz : 0 < z) (hAB : ∀ x ∈ I, HasDerivAt A (a x) x ∧ HasDerivAt B (b x) x)
    (hrel : ∀ x ∈ I, z * b x - a x = -r x * (z - x)) (hxI : (γ t).1 ∈ I) (hy_pos : 0 < (γ t).2)
    (hγ : HasDerivWithinAt γ (cloudField a b (γ t)) (Ici 0) t) :
    HasDerivWithinAt (fun s ↦ lyapunovFun A B z (γ s))
      (-b (γ t).1 * ((γ t).2 - z) ^ 2 - r (γ t).1 * (z - (γ t).1) ^ 2) (Ici 0) t := by
  have hx := hasDerivWithinAt_cloud_fst hγ
  have hy := hasDerivWithinAt_cloud_snd hγ
  have hpot : HasDerivWithinAt (fun s ↦ z * B (γ s).1 - A (γ s).1)
      ((z * b (γ t).1 - a (γ t).1) * ((γ t).2 - (γ t).1)) (Ici 0) t := by
    simpa only [Function.comp_def, lyapunovPotential_apply] using
      (hasDerivAt_lyapunovPotential (z := z) (hAB _ hxI).1
        (hAB _ hxI).2).comp_hasDerivWithinAt t hx
  have hlog := ((hy.div_const z).log (div_pos hy_pos hz).ne').const_mul z
  rw [show (fun s ↦ lyapunovFun A B z (γ s)) =
      fun s ↦ (z * B (γ s).1 - A (γ s).1) + (γ s).2 - z - z * Real.log ((γ s).2 / z) from
    funext fun s ↦ lyapunovFun_apply A B z (γ s)]
  refine (((hpot.fun_add hy).sub_const z).fun_sub hlog).congr_deriv ?_
  have ha_eq : a (γ t).1 = z * b (γ t).1 + r (γ t).1 * (z - (γ t).1) := by
    linarith [hrel (γ t).1 hxI]
  field_simp [hz.ne', hy_pos.ne']; rw [ha_eq]; ring

private lemma exists_forward_trap_branch {a b r A B : ℝ → ℝ} {I : Set ℝ} {w z : ℝ} {p₀ : ℝ × ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (h0I : 0 ∈ I) (hzI : z ∈ I)
    (ha : ContDiffOn ℝ 1 a I) (hb : ContDiffOn ℝ 1 b I)
    (hb_nonneg : ∀ x ∈ I, 0 ≤ b x) (hr_cont : ContinuousOn r I)
    (hr_nonneg : ∀ x ∈ I, 0 ≤ r x) (hr_pos : ∀ x ∈ I, x ≠ z → 0 < r x)
    (hw : 0 < w) (hwz : w ≤ z) (hzw : z < (a 0 + 1) * w) (ha0 : 0 < a 0)
    (hrel : ∀ x ∈ I, z * b x - a x = -r x * (z - x)) (hw_eq : (a 0 + 1) * w * b w = a w)
    (hbx : ∀ x ∈ Icc 0 w, a x - a 0 ≤ (a 0 + 1) * x * b x)
    (hderiv : ∀ x ∈ Icc w z, ∀ y ∈ Icc z ((a 0 + 1) * w), deriv a x - deriv b x * y < 0)
    (hAz : A z = 0) (hBz : B z = 0) (hAB : ∀ x ∈ I, HasDerivAt A (a x) x ∧ HasDerivAt B (b x) x)
    (hX_exists : ∃ X ∈ I ∩ Ici z, lyapunovPotential A B z X = heteroclinicEnergy (a 0) w z)
    (hp0_pos : 0 < p₀.1) (hp0_w : p₀.1 < w) (hp0_lt : p₀.1 < p₀.2)
    (hp0_roof : p₀ ∈ roofSet (a 0) w) :
    ∃ γ_fwd : ℝ → ℝ × ℝ,
      ODE.IsGlobalForwardODESol (cloudField a b) (I ×ˢ Ioi 0) p₀ γ_fwd ∧
      Tendsto γ_fwd atTop (𝓝 (z, z)) := by
  have hz : 0 < z := hw.trans_le hwz
  have hE_pos : 0 < heteroclinicEnergy (a 0) w z := heteroclinicEnergy_pos hz hzw
  let E : ℝ := heteroclinicEnergy (a 0) w z
  let X : ℝ := heteroclinicUpperBound A B I (a 0) w z
  have hX_mem : X ∈ I ∩ Ici z := by
    rw [show X = heteroclinicUpperBound A B I (a 0) w z from rfl, heteroclinicUpperBound_def]
    exact Function.invFunOn_mem hX_exists
  have hX_eq : lyapunovPotential A B z X = E := by
    rw [show X = heteroclinicUpperBound A B I (a 0) w z from rfl, heteroclinicUpperBound_def]
    exact Function.invFunOn_eq hX_exists
  obtain ⟨hy_min_pos, hy_min_lt_z, hy_min_lo, hy_max_up⟩ :=
    log_penalty_bounds hz hE_pos hzw
  let y_min : ℝ := z * Real.exp (-(E / z + 1))
  let x_min : ℝ := min p₀.1 (y_min / 2)
  let y_lo : ℝ := min p₀.1 y_min
  have hx_min_pos : 0 < x_min := lt_min hp0_pos (half_pos hy_min_pos)
  have hy_lo_pos : 0 < y_lo := lt_min hp0_pos hy_min_pos
  let Ω : Set (ℝ × ℝ) := I ×ˢ Ioi 0
  let K : Set (ℝ × ℝ) := Icc x_min X ×ˢ Icc y_lo ((a 0 + 1) * w)
  have hΩ_open : IsOpen Ω := hI_open.prod isOpen_Ioi
  have hV_cd : ContDiffOn ℝ 1 (cloudField a b) (I ×ˢ univ) := contDiffOn_cloudField ha hb
  have hV_lip_Ω : LocallyLipschitzOn Ω (cloudField a b) :=
    (hV_cd.locallyLipschitzOn (hI_conv.prod convex_univ)).mono (prod_mono_right fun _ _ ↦ trivial)
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hIcc_0X_I : Icc 0 X ⊆ I := hI_conv.ordConnected.out h0I hX_mem.1
  have hIcc_xX_I : Icc x_min X ⊆ I :=
    (Icc_subset_Icc_left hx_min_pos.le).trans hIcc_0X_I
  have hKΩ : K ⊆ Ω := fun p hp ↦ ⟨hIcc_xX_I hp.1, hy_lo_pos.trans_le hp.2.1⟩
  have hp0_K : p₀ ∈ K := ⟨⟨min_le_left _ _, (hp0_w.le.trans hwz).trans hX_mem.2⟩,
    ⟨(min_le_left _ _).trans hp0_lt.le, (mem_roofSet_iff.mp hp0_roof).2.2.2⟩⟩
  have hH_strict : StrictMonoOn (lyapunovPotential A B z) (I ∩ Ici z) :=
    strictMonoOn_lyapunovPotential_Ici hI_conv hAB hrel fun x hxI hx_gt ↦
      hr_pos x hxI hx_gt.ne'
  have htrap : ∀ T ≥ 0, ∀ γ_l : ℝ → ℝ × ℝ,
      ODE.IsLocalForwardODESol (cloudField a b) Ω p₀ T γ_l →
      ∀ t ∈ Icc 0 T, γ_l t ∈ K := by
    intro T _ γ_l hγ_l t ht
    let S_z : Set ℝ := {s ∈ Icc 0 T | z ≤ (γ_l s).1}
    by_cases hSz : S_z.Nonempty
    · have hSz_cl : IsClosed S_z :=
        (continuous_fst.comp_continuousOn hγ_l.continuousOn).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Ici
      let t_z : ℝ := sInf S_z
      have htz_mem : t_z ∈ S_z := hSz_cl.csInf_mem hSz ⟨0, fun _ hs ↦ hs.1.1⟩
      have htz_pos : 0 < t_z := lt_of_le_of_ne htz_mem.1.1 fun heq ↦ by
        have h0 : z ≤ (γ_l 0).1 := heq ▸ htz_mem.2
        rw [hγ_l.apply_zero] at h0; linarith [hp0_w.trans_le hwz]
      have hlt_z_before : ∀ s ∈ Ico 0 t_z, (γ_l s).1 < z := fun s hs ↦ by
        by_contra hle; push Not at hle
        exact hs.2.not_ge (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans htz_mem.1.2⟩, hle⟩)
      have hlt_all : ∀ s ∈ Ico 0 t_z, p₀.1 ≤ (γ_l s).1 ∧ (γ_l s).1 < (γ_l s).2 := fun s hs ↦
        forward_below_z_lt_snd hr_pos hb_nonneg hrel hp0_pos hp0_lt hγ_l
          ⟨hs.1, hs.2.le.trans htz_mem.1.2⟩
          (fun u hu ↦ hlt_z_before u ⟨hu.1, hu.2.trans_lt hs.2⟩) s ⟨hs.1, le_rfl⟩
      have hlim_γ : Tendsto γ_l (𝓝[Ico 0 t_z] t_z) (𝓝 (γ_l t_z)) :=
        (hγ_l.continuousOn t_z htz_mem.1).mono_left
          (nhdsWithin_mono t_z fun _ hs ↦ ⟨hs.1, hs.2.le.trans htz_mem.1.2⟩)
      have : (𝓝[Ico 0 t_z] t_z).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT htz_pos]; infer_instance
      have hxz_le : (γ_l t_z).1 ≤ z := le_of_tendsto ((continuous_fst.tendsto _).comp hlim_γ)
        (eventually_nhdsWithin_of_forall fun s hs ↦ (hlt_z_before s hs).le)
      have hxz_eq : (γ_l t_z).1 = z := le_antisymm hxz_le htz_mem.2
      have hxp_tz : p₀.1 ≤ (γ_l t_z).1 := ge_of_tendsto ((continuous_fst.tendsto _).comp hlim_γ)
        (eventually_nhdsWithin_of_forall fun s hs ↦ (hlt_all s hs).1)
      have hyz_ge : z ≤ (γ_l t_z).2 := by
        have hd : Tendsto (fun s ↦ (γ_l s).2 - (γ_l s).1) (𝓝[Ico 0 t_z] t_z)
            (𝓝 ((γ_l t_z).2 - (γ_l t_z).1)) :=
          ((continuous_snd.sub continuous_fst).tendsto _).comp hlim_γ
        have h0 : 0 ≤ (γ_l t_z).2 - (γ_l t_z).1 := ge_of_tendsto hd
          (eventually_nhdsWithin_of_forall fun s hs ↦ sub_nonneg.mpr (hlt_all s hs).2.le)
        linarith
      have hroof_tz : γ_l t_z ∈ roofSet (a 0) w := by
        have hroof_Ico : ∀ s ∈ Ico 0 t_z, γ_l s ∈ roofSet (a 0) w := fun s hs ↦
          mem_roof_of_local_forward hI_open hI_conv h0I hzI ha hb hb_nonneg hr_nonneg hw hwz hzw
            ha0 hrel hw_eq hbx hderiv hs.1
            (fun u hu ↦
              (hγ_l.hasDerivWithinAt ⟨hu.1, hu.2.trans (hs.2.le.trans htz_mem.1.2)⟩).mono
                (Icc_subset_Icc_right (hs.2.le.trans htz_mem.1.2)))
            (fun u hu ↦ ⟨(hγ_l.mem_domain ⟨hu.1, hu.2.trans (hs.2.le.trans htz_mem.1.2)⟩).1,
              hp0_pos.trans_le (hlt_all u ⟨hu.1, hu.2.trans_lt hs.2⟩).1,
              (hγ_l.mem_domain ⟨hu.1, hu.2.trans (hs.2.le.trans htz_mem.1.2)⟩).2⟩)
            (hγ_l.apply_zero ▸ hp0_roof) s ⟨hs.1, le_rfl⟩
        rw [mem_roofSet_iff]
        refine ⟨(hxp_tz.trans' hp0_pos.le), hz.le.trans hyz_ge, ?_, ?_⟩
        · have hd : Tendsto (fun s ↦ (a 0 + 1) * (γ_l s).1 - (γ_l s).2) (𝓝[Ico 0 t_z] t_z)
              (𝓝 ((a 0 + 1) * (γ_l t_z).1 - (γ_l t_z).2)) :=
            (((continuous_fst.const_smul (a 0 + 1)).sub continuous_snd).tendsto _).comp hlim_γ
          have h0 : 0 ≤ (a 0 + 1) * (γ_l t_z).1 - (γ_l t_z).2 := ge_of_tendsto hd
            (eventually_nhdsWithin_of_forall fun s hs ↦
              sub_nonneg.mpr (mem_roofSet_iff.mp (hroof_Ico s hs)).2.2.1)
          linarith
        · exact le_of_tendsto ((continuous_snd.tendsto _).comp hlim_γ)
            (eventually_nhdsWithin_of_forall fun s hs ↦
              (mem_roofSet_iff.mp (hroof_Ico s hs)).2.2.2)
      rcases le_or_gt t t_z with htle | htgt
      · have h_mem_dom : ∀ s ∈ Icc 0 t_z, (γ_l s).1 ∈ I ∧ 0 < (γ_l s).1 ∧ 0 < (γ_l s).2 :=
          fun s hs ↦ ⟨(hγ_l.mem_domain ⟨hs.1, hs.2.trans htz_mem.1.2⟩).1,
            hs.2.eq_or_lt.elim (fun h ↦ by rw [h, hxz_eq]; exact hz)
              (fun h ↦ hp0_pos.trans_le (hlt_all s ⟨hs.1, h⟩).1),
            (hγ_l.mem_domain ⟨hs.1, hs.2.trans htz_mem.1.2⟩).2⟩
        have hroof_all := mem_roof_of_local_forward hI_open hI_conv h0I hzI ha hb hb_nonneg
          hr_nonneg hw hwz hzw ha0 hrel hw_eq hbx hderiv htz_pos.le
          (fun u hu ↦ (hγ_l.hasDerivWithinAt ⟨hu.1, hu.2.trans htz_mem.1.2⟩).mono
            (Icc_subset_Icc_right htz_mem.1.2))
          h_mem_dom (hγ_l.apply_zero ▸ hp0_roof) t ⟨ht.1, htle⟩
        have hx_le : (γ_l t).1 ≤ X := htle.eq_or_lt.elim
          (fun h ↦ by rw [h, hxz_eq]; exact hX_mem.2)
          (fun h ↦ (hlt_z_before t ⟨ht.1, h⟩).le.trans hX_mem.2)
        have hx_ge : p₀.1 ≤ (γ_l t).1 := htle.eq_or_lt.elim
          (fun h ↦ h ▸ hxp_tz) (fun h ↦ (hlt_all t ⟨ht.1, h⟩).1)
        have hy_ge : p₀.1 ≤ (γ_l t).2 := htle.eq_or_lt.elim
          (fun h ↦ by rw [h]; exact (hp0_w.le.trans hwz).trans hyz_ge)
          (fun h ↦ (hlt_all t ⟨ht.1, h⟩).1.trans (hlt_all t ⟨ht.1, h⟩).2.le)
        exact ⟨⟨(min_le_left _ _).trans hx_ge, hx_le⟩,
          ⟨(min_le_left _ _).trans hy_ge, (mem_roofSet_iff.mp hroof_all).2.2.2⟩⟩
      · have hV_tz : lyapunovFun A B z (γ_l t_z) ≤ E := by
          rw [lyapunovFun_apply, hxz_eq, hAz, hBz, mul_zero, sub_zero, zero_add]
          dsimp [E]; rw [heteroclinicEnergy_apply]
          exact log_penalty_mono_Ici hz hyz_ge (mem_roofSet_iff.mp hroof_tz).2.2.2
        have hV_anti : AntitoneOn (fun s ↦ lyapunovFun A B z (γ_l s)) (Icc 0 T) :=
          antitoneOn_lyapunovFun (convex_Icc 0 T) hz hAB hrel hb_nonneg hr_nonneg
            (fun s hs ↦ hγ_l.hasDerivWithinAt hs) (fun s hs ↦ hγ_l.mem_domain hs)
        have hV_le : ∀ s ∈ Icc t_z T, lyapunovFun A B z (γ_l s) ≤ E := fun s hs ↦
          (hV_anti htz_mem.1 ⟨htz_mem.1.1.trans hs.1, hs.2⟩ hs.1).trans hV_tz
        have hy_bounds : ∀ s ∈ Icc t_z T, y_min ≤ (γ_l s).2 ∧ (γ_l s).2 ≤ (a 0 + 1) * w :=
          fun s hs ↦ by
            have hsT : s ∈ Icc 0 T := ⟨htz_mem.1.1.trans hs.1, hs.2⟩
            have hpot_nn := lyapunovPotential_nonneg hI_conv hzI hAz hBz hAB hrel hr_nonneg
              (hγ_l.mem_domain hsT).1
            have hlog_le : (γ_l s).2 - z - z * Real.log ((γ_l s).2 / z) ≤ E := by
              have hle := hV_le s hs
              rw [lyapunovFun_apply] at hle
              rw [lyapunovPotential_apply] at hpot_nn
              linarith
            have hlog_le_M : (γ_l s).2 - z - z * Real.log ((γ_l s).2 / z) ≤
                (a 0 + 1) * w - z - z * Real.log ((a 0 + 1) * w / z) := by
              simpa [E, heteroclinicEnergy_apply] using hlog_le
            exact ⟨hy_min_lo _ (hγ_l.mem_domain hsT).2 hlog_le,
              hy_max_up _ (hγ_l.mem_domain hsT).2 hlog_le_M⟩
        have hx_le : (γ_l t).1 ≤ X := by
          rcases le_or_gt (γ_l t).1 z with hxz | hzx
          · exact hxz.trans hX_mem.2
          · have hpot_le : lyapunovPotential A B z (γ_l t).1 ≤ lyapunovPotential A B z X := by
              rw [hX_eq]
              have hlog_nn := sub_sub_mul_log_div_nonneg hz (hγ_l.mem_domain ht).2
              have hle := hV_le t ⟨htgt.le, ht.2⟩
              rw [lyapunovPotential_apply]; rw [lyapunovFun_apply] at hle; linarith
            by_contra hgt_X; push Not at hgt_X
            linarith [hH_strict hX_mem ⟨(hγ_l.mem_domain ht).1, hzx.le⟩ hgt_X]
        have hx_ge : x_min ≤ (γ_l t).1 := by
          have hnn := ODE.nonneg_of_hasDerivWithinAt_nonneg_when_neg_Icc
            (g := fun s ↦ (γ_l s).1 - x_min) (g' := fun s ↦ (γ_l s).2 - (γ_l s).1)
            (a := t_z) (b := T)
            ((continuous_fst.comp_continuousOn
              (hγ_l.continuousOn.mono (Icc_subset_Icc_left htz_mem.1.1))).sub continuousOn_const)
            (by rw [hxz_eq]; linarith [hy_min_lt_z, show x_min ≤ y_min / 2 from min_le_right _ _])
            (fun s hs ↦ (hasDerivWithinAt_cloud_fst
              (hγ_l.hasDerivWithinAt_Ici ⟨htz_mem.1.1.trans hs.1, hs.2⟩)).sub_const x_min)
            (fun s hs hlt ↦ by
              have hy_s := (hy_bounds s (Ico_subset_Icc_self hs)).1
              have hx_min_le : x_min ≤ y_min / 2 := min_le_right _ _
              linarith)
            t ⟨htgt.le, ht.2⟩
          linarith
        have hy_t := hy_bounds t ⟨htgt.le, ht.2⟩
        exact ⟨⟨hx_ge, hx_le⟩, ⟨(min_le_right _ _).trans hy_t.1, hy_t.2⟩⟩
    · have hlt_z : ∀ s ∈ Icc 0 T, (γ_l s).1 < z := fun s hs ↦ by
        by_contra hle; push Not at hle; exact hSz ⟨s, hs, hle⟩
      have h_all := forward_below_z_lt_snd hr_pos hb_nonneg hrel hp0_pos hp0_lt hγ_l
        ⟨ht.1.trans ht.2, le_rfl⟩ hlt_z
      have hroof := mem_roof_of_local_forward hI_open hI_conv h0I hzI ha hb hb_nonneg hr_nonneg
        hw hwz hzw ha0 hrel hw_eq hbx hderiv (ht.1.trans ht.2)
        (fun s hs ↦ hγ_l.hasDerivWithinAt hs)
        (fun s hs ↦ ⟨(hγ_l.mem_domain hs).1, hp0_pos.trans_le (h_all s hs).1,
          (hγ_l.mem_domain hs).2⟩)
        (hγ_l.apply_zero ▸ hp0_roof) t ht
      exact ⟨⟨(min_le_left _ _).trans (h_all t ht).1, (hlt_z t ht).le.trans hX_mem.2⟩,
        ⟨(min_le_left _ _).trans ((h_all t ht).1.trans (h_all t ht).2.le),
          (mem_roofSet_iff.mp hroof).2.2.2⟩⟩
  obtain ⟨γ_fwd, hγ_fwd, hγ_K⟩ :=
    ODE.exists_globalForwardODESol_of_compact_trap hΩ_open hV_lip_Ω hK_comp hKΩ hp0_K htrap
  have hV_cont_K : ContinuousOn (cloudField a b) K :=
    hV_cd.continuousOn.mono fun p hp ↦ ⟨(hKΩ hp).1, trivial⟩
  obtain ⟨M, hM⟩ := (hK_comp.image_of_continuousOn hV_cont_K).isBounded.exists_norm_le
  have hγ_lip : ∀ s ≥ 0, ∀ t ≥ 0, ‖γ_fwd t - γ_fwd s‖ ≤ M * |t - s| := fun s hs t ht ↦ by
    simpa only [Real.norm_eq_abs] using
      (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u hu ↦ hγ_fwd.hasDerivWithinAt hu)
        (fun u hu ↦ hM _ ⟨γ_fwd u, hγ_K u hu, rfl⟩) hs ht
  have hγ_uc : UniformContinuousOn γ_fwd (Ici 0) := Metric.uniformContinuousOn_iff.mpr fun ε hε ↦
    ⟨ε / (max M 1 + 1), div_pos hε (by positivity), fun s hs t ht hst ↦ by
      rw [dist_eq_norm]; rw [Real.dist_eq, abs_sub_comm] at hst
      have hm1 : 0 < max M 1 + 1 := by linarith [le_max_right M 1]
      calc ‖γ_fwd s - γ_fwd t‖ ≤ M * |s - t| := hγ_lip t ht s hs
        _ = M * |t - s| := by rw [abs_sub_comm]
        _ ≤ (max M 1 + 1) * |t - s| :=
            mul_le_mul_of_nonneg_right (by linarith [le_max_left M 1]) (abs_nonneg _)
        _ < (max M 1 + 1) * (ε / (max M 1 + 1)) := mul_lt_mul_of_pos_left hst hm1
        _ = ε := mul_div_cancel₀ ε hm1.ne'⟩
  let F : ℝ × ℝ → ℝ := fun p ↦ -b p.1 * (p.2 - z) ^ 2 - r p.1 * (z - p.1) ^ 2
  let Vγ : ℝ → ℝ := fun t ↦ lyapunovFun A B z (γ_fwd t)
  have hVγ_d0 : ∀ t ≥ 0, HasDerivWithinAt Vγ (F (γ_fwd t)) (Ici 0) t := fun t ht ↦
    hasDerivWithinAt_lyapunovFun_Ici hz hAB hrel (hγ_fwd.mem_domain ht).1
      (hγ_fwd.mem_domain ht).2 (hγ_fwd.hasDerivWithinAt ht)
  have hVγ_cont : ContinuousOn Vγ (Ici 0) := fun t ht ↦ (hVγ_d0 t ht).continuousWithinAt
  have hVγ_d : ∀ t ≥ 0, HasDerivWithinAt Vγ (F (γ_fwd t)) (Ici t) t := fun t ht ↦
    (hVγ_d0 t ht).mono (Ici_subset_Ici.mpr ht)
  have hVγ_anti : AntitoneOn Vγ (Ici 0) :=
    antitoneOn_lyapunovFun (convex_Ici 0) hz hAB hrel hb_nonneg hr_nonneg
      (fun t ht ↦ hγ_fwd.hasDerivWithinAt ht) fun t ht ↦ hγ_fwd.mem_domain ht
  have hVγ_bdd : BddBelow (Vγ '' Ici 0) := ⟨0, by
    rintro _ ⟨t, ht, rfl⟩
    exact lyapunovFun_nonneg hI_conv hzI hz hAz hBz hAB hrel hr_nonneg
      (hγ_fwd.mem_domain ht).1 (hγ_fwd.mem_domain ht).2⟩
  have hVγ_ne : (Vγ '' Ici 0).Nonempty := ⟨Vγ 0, 0, le_rfl, rfl⟩
  have hVγ_lim : Tendsto Vγ atTop (𝓝 (sInf (Vγ '' Ici 0))) := tendsto_order.mpr
    ⟨fun a ha ↦ (eventually_ge_atTop 0).mono fun t ht ↦
        ha.trans_le (csInf_le hVγ_bdd ⟨t, ht, rfl⟩),
      fun b hb ↦ by
        obtain ⟨_, ⟨t₁, ht₁, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hVγ_ne hb
        exact (eventually_ge_atTop t₁).mono fun t ht ↦
          (hVγ_anti ht₁ (ht₁.trans ht) ht).trans_lt hlt⟩
  have hF_cont : ContinuousOn F K :=
    (((hb.continuousOn.mono hIcc_xX_I).comp (continuousOn_fst (s := K))
        fun _ (hp : _ ∈ K) ↦ hp.1).neg.mul
      ((continuousOn_snd.sub continuousOn_const).pow 2)).sub
      (((hr_cont.mono hIcc_xX_I).comp (continuousOn_fst (s := K))
        fun _ (hp : _ ∈ K) ↦ hp.1).mul
        ((continuousOn_const.sub continuousOn_fst).pow 2))
  have hF_lim : Tendsto (F ∘ γ_fwd) atTop (𝓝 0) :=
    ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivWithinAt hVγ_cont hVγ_lim hVγ_d
      ((hK_comp.uniformContinuousOn_of_continuous hF_cont).comp hγ_uc hγ_K)
  have hr_sq_lim : Tendsto (fun t ↦ r (γ_fwd t).1 * (z - (γ_fwd t).1) ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hF_lim.neg)
      ((eventually_ge_atTop 0).mono fun t ht ↦
        mul_nonneg (hr_nonneg _ (hγ_fwd.mem_domain ht).1) (sq_nonneg _))
      ((eventually_ge_atTop 0).mono fun t ht ↦ by
        dsimp [F]
        nlinarith [hb_nonneg _ (hγ_fwd.mem_domain ht).1, sq_nonneg ((γ_fwd t).2 - z)])
  have hx_lim : Tendsto (fun t ↦ (γ_fwd t).1) atTop (𝓝 z) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    let Sε : Set ℝ := Icc x_min X ∩ {x | ε ≤ |x - z|}
    have hSε_comp : IsCompact Sε := isCompact_Icc.inter_right
      (isClosed_le continuous_const (continuous_id.sub continuous_const).abs)
    by_cases hSε_ne : Sε.Nonempty
    · let φ : ℝ → ℝ := fun x ↦ r x * (z - x) ^ 2
      have hφ_cont : ContinuousOn φ Sε :=
        ((hr_cont.mono hIcc_xX_I).mul ((continuousOn_const.sub continuousOn_id).pow 2)).mono
          inter_subset_left
      obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := hSε_comp.exists_isMinOn hSε_ne hφ_cont
      have hu₀_ne : u₀ ≠ z := fun heq ↦ by
        have hge : ε ≤ |u₀ - z| := hu₀_mem.2
        rw [heq, sub_self, abs_zero] at hge
        linarith
      have hu₀_pos : 0 < φ u₀ :=
        mul_pos (hr_pos u₀ (hIcc_xX_I hu₀_mem.1) hu₀_ne)
          (sq_pos_of_ne_zero (sub_ne_zero.mpr hu₀_ne.symm))
      obtain ⟨T, hT⟩ := eventually_atTop.mp (hr_sq_lim.eventually (Iio_mem_nhds hu₀_pos))
      refine ⟨max T 0, fun t ht ↦ ?_⟩
      by_contra hge; rw [Real.dist_eq, not_lt] at hge
      have hmem : (γ_fwd t).1 ∈ Sε := ⟨(hγ_K t ((le_max_right _ _).trans ht)).1, hge⟩
      have hmin : φ u₀ ≤ φ (γ_fwd t).1 := hu₀_min hmem
      dsimp [φ] at hmin
      linarith [hmin, hT t ((le_max_left _ _).trans ht)]
    · refine ⟨0, fun t ht ↦ ?_⟩
      by_contra hge; rw [Real.dist_eq, not_lt] at hge
      exact hSε_ne ⟨(γ_fwd t).1, ⟨(hγ_K t ht).1, hge⟩⟩
  have hdx_lim : Tendsto (fun t ↦ (γ_fwd t).2 - (γ_fwd t).1) atTop (𝓝 0) :=
    ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivWithinAt
      (continuous_fst.comp_continuousOn hγ_fwd.continuousOn) hx_lim
      (fun t ht ↦ hasDerivWithinAt_cloud_fst (hγ_fwd.hasDerivWithinAt_Ici ht))
      ((hK_comp.uniformContinuousOn_of_continuous
        (continuousOn_snd.sub continuousOn_fst)).comp hγ_uc hγ_K)
  have hy_lim : Tendsto (fun t ↦ (γ_fwd t).2) atTop (𝓝 z) := by
    simpa using hdx_lim.add hx_lim
  exact ⟨γ_fwd, hγ_fwd, hx_lim.prodMk_nhds hy_lim⟩

/-! ## 2. General Heteroclinic Trajectory Existence Theorem -/

/-- Under the repaired Section 7 structural, boundary, nullcline-monotonicity, and potential-level
hypotheses on an open convex interval `I` containing `0` and `z`, there exists a global
heteroclinic trajectory `γ` of `cloudField a b` in `I` connecting `(0, 0)` at `-∞` to `(z, z)`
at `+∞`. -/
theorem exists_heteroclinicTrajectory {a b r A B : ℝ → ℝ} {I : Set ℝ} {w z : ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (h0I : 0 ∈ I) (hzI : z ∈ I)
    (ha : ContDiffOn ℝ 1 a I) (hb : ContDiffOn ℝ 1 b I)
    (hb_nonneg : ∀ x ∈ I, 0 ≤ b x) (hr_cont : ContinuousOn r I)
    (hr_nonneg : ∀ x ∈ I, 0 ≤ r x) (hr_pos : ∀ x ∈ I, x ≠ z → 0 < r x)
    (hw : 0 < w) (hwz : w ≤ z) (hzw : z < (a 0 + 1) * w) (ha0 : 0 < a 0)
    (hrel : ∀ x ∈ I, z * b x - a x = -r x * (z - x)) (hw_eq : (a 0 + 1) * w * b w = a w)
    (hbx : ∀ x ∈ Icc 0 w, a x - a 0 ≤ (a 0 + 1) * x * b x)
    (hderiv : ∀ x ∈ Icc w z, ∀ y ∈ Icc z ((a 0 + 1) * w), deriv a x - deriv b x * y < 0)
    (hAz : A z = 0) (hBz : B z = 0) (hAB : ∀ x ∈ I, HasDerivAt A (a x) x ∧ HasDerivAt B (b x) x)
    (hX_exists : ∃ X ∈ I ∩ Ici z, lyapunovPotential A B z X = heteroclinicEnergy (a 0) w z) :
    ∃ γ : ℝ → ℝ × ℝ, IsHeteroclinicTrajectory a b I z γ := by
  obtain ⟨p₀, γ_back, hp0_pos, hp0_w, hp0_lt, hp0_roof,
      hback0, hback_ode, hback_dom, hback_bot⟩ :=
    exists_backward_separatrix_branch hI_open hI_conv h0I ha hb hb_nonneg hw ha0 hbx
  obtain ⟨γ_fwd, hfwd_ode, hfwd_top⟩ :=
    exists_forward_trap_branch hI_open hI_conv h0I hzI ha hb hb_nonneg hr_cont hr_nonneg hr_pos
      hw hwz hzw ha0 hrel hw_eq hbx hderiv hAz hBz hAB hX_exists hp0_pos hp0_w hp0_lt hp0_roof
  let γ : ℝ → ℝ × ℝ := fun t ↦ if 0 ≤ t then γ_fwd t else γ_back t
  refine ⟨γ, ?_⟩
  rw [isHeteroclinicTrajectory_iff]
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, ?_, ?_⟩
  · rcases lt_trichotomy 0 t with hlt | rfl | hgt
    · have heq : γ =ᶠ[𝓝 t] γ_fwd :=
        Filter.eventually_of_mem (Ioi_mem_nhds hlt) fun _ hs ↦ ite_eq_left (le_of_lt hs)
      simpa only [γ, ite_eq_left hlt.le] using (hfwd_ode.hasDerivAt hlt).congr_of_eventuallyEq heq
    · have hl : EqOn γ γ_back (Iic 0) := fun s (hs : s ≤ 0) ↦
        hs.eq_or_lt.elim (fun h_eq ↦ by subst h_eq; simp [γ, hback0, hfwd_ode.apply_zero])
          fun hlt ↦ ite_eq_right hlt.not_ge
      have hr : EqOn γ γ_fwd (Ici 0) := fun _ hs ↦ ite_eq_left hs
      have h0_back : HasDerivWithinAt γ (cloudField a b (γ 0)) (Iic 0) 0 := by
        have h1 := (hback_ode 0 (mem_Iic.mpr le_rfl)).congr hl (hl le_rfl)
        simpa [γ, hfwd_ode.apply_zero, hback0] using h1
      have h0_fwd : HasDerivWithinAt γ (cloudField a b (γ 0)) (Ici 0) 0 := by
        have h1 := (hfwd_ode.hasDerivWithinAt le_rfl).congr hr (hr le_rfl)
        simpa [γ, hfwd_ode.apply_zero] using h1
      have hu := h0_back.union h0_fwd
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hu
    · have heq : γ =ᶠ[𝓝 t] γ_back :=
        Filter.eventually_of_mem (Iio_mem_nhds hgt) fun _ hs ↦ ite_eq_right (not_le.mpr hs)
      have hbd : HasDerivAt γ_back (cloudField a b (γ_back t)) t :=
        (hback_ode t hgt.le).hasDerivAt (Iic_mem_nhds hgt)
      simpa only [γ, ite_eq_right hgt.not_ge] using hbd.congr_of_eventuallyEq heq
  · by_cases ht : 0 ≤ t
    · simpa [γ, ht] using (hfwd_ode.mem_domain ht).1
    · push Not at ht
      simpa [γ, ht.not_ge] using (hback_dom t ht.le).1
  · refine hback_bot.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
    exact (ite_eq_right ht.not_ge).symm
  · refine hfwd_top.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (ite_eq_left ht).symm

/-! ## 3. Existence of Heteroclinic Trajectories for Astrophysical Models -/

private lemma hasDerivAt_sub_div_one_sub (p q c x : ℝ) (hc : c ≠ 0) (hx : 1 - x ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ (p - q * u) / (c * (1 - u))) ((p - q) / (c * (1 - x) ^ 2)) x :=
  ((((hasDerivAt_const x p).fun_sub ((hasDerivAt_id' x).const_mul q)).fun_div
    (((hasDerivAt_const x 1).fun_sub (hasDerivAt_id' x)).const_mul c)
    (mul_ne_zero hc hx))).congr_deriv (by field_simp [hc, hx]; ring)

/-- Existence of a heteroclinic trajectory connecting `(0, 0)` to `(2, 2)` for the
non-relativistic Smoluchowski--Poisson system. -/
theorem exists_heteroclinicTrajectory_nonrel :
    ∃ γ, IsHeteroclinicTrajectory nonrelA nonrelB univ 2 γ := by
  have hprim := nonrel_primitives_and_structural
  have hderiv : ∀ x ∈ Icc (2 : ℝ) 2, ∀ y ∈ Icc (2 : ℝ) ((nonrelA 0 + 1) * 2),
      deriv nonrelA x - deriv nonrelB x * y < 0 := fun x _ y _ ↦ by
    have ha' : deriv nonrelA x = -1 := by
      rw [nonrelA_def]
      exact (((hasDerivAt_const x 2).fun_sub (hasDerivAt_id' x)).congr_deriv (by ring)).deriv
    have hb' : deriv nonrelB x = 0 := by
      rw [nonrelB_def]; exact (hasDerivAt_const x (0 : ℝ)).deriv
    rw [ha', hb']; norm_num
  have ha0 : nonrelA 0 = 2 := by norm_num [nonrelA_apply]
  let E : ℝ := heteroclinicEnergy (nonrelA 0) 2 2
  have hE_pos : 0 < E := heteroclinicEnergy_pos (by norm_num) (by rw [ha0]; norm_num)
  let X : ℝ := 2 + Real.sqrt (2 * E)
  have hX_ge : 2 ≤ X := by dsimp [X]; linarith [Real.sqrt_nonneg (2 * E)]
  have hX_eq : lyapunovPotential nonrelPrimA nonrelPrimB 2 X = E := by
    rw [lyapunovPotential_apply, nonrelPrimA_apply, nonrelPrimB_apply]
    have hsq : (Real.sqrt (2 * E)) ^ 2 = 2 * E := Real.sq_sqrt (by positivity)
    dsimp [X]
    linarith [show 0 - (2 * (2 + Real.sqrt (2 * E)) - (2 + Real.sqrt (2 * E)) ^ 2 / 2 - 2) =
      (Real.sqrt (2 * E)) ^ 2 / 2 by ring]
  exact exists_heteroclinicTrajectory (r := fun _ ↦ 1) (A := nonrelPrimA) (B := nonrelPrimB)
    (w := 2) isOpen_univ convex_univ (mem_univ 0) (mem_univ 2)
    (by rw [nonrelA_def]; exact (contDiff_const.sub contDiff_id).contDiffOn)
    (by rw [nonrelB_def]; exact contDiff_const.contDiffOn)
    (fun _ _ ↦ by norm_num [nonrelB_apply]) continuousOn_const
    (fun _ _ ↦ zero_le_one) (fun _ _ _ ↦ zero_lt_one)
    (by norm_num) le_rfl (by rw [ha0]; norm_num) (by rw [ha0]; norm_num)
    (fun x _ ↦ hprim.2.2.2 x) (by norm_num [nonrelA_apply, nonrelB_apply])
    (fun x hx ↦ by simp only [nonrelA_apply, nonrelB_apply]; linarith [hx.1])
    hderiv hprim.1 hprim.2.1 (fun x _ ↦ hprim.2.2.1 x) ⟨X, ⟨trivial, hX_ge⟩, hX_eq⟩

/-- Existence of a heteroclinic trajectory connecting `(0, 0)` to `(1 / 2, 1 / 2)` in `(-∞, 1)`
for the stiff relativistic TOV system. -/
theorem exists_heteroclinicTrajectory_rel :
    ∃ γ, IsHeteroclinicTrajectory relA relB (Iio 1) (1 / 2) γ := by
  have hprim := rel_primitives_and_structural
  have ha_cd : ContDiffOn ℝ 1 relA (Iio 1) := by
    rw [relA_def]
    exact (contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id)).div
      (contDiffOn_const.sub contDiffOn_id) fun x hx ↦ sub_ne_zero.mpr (ne_of_gt hx)
  have hb_cd : ContDiffOn ℝ 1 relB (Iio 1) := by
    rw [relB_def]
    exact contDiffOn_const.div (contDiffOn_const.sub contDiffOn_id)
      fun x hx ↦ sub_ne_zero.mpr (ne_of_gt hx)
  have hr_cont : ContinuousOn (fun x : ℝ ↦ 3 / (1 - x)) (Iio 1) :=
    continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      fun x hx ↦ sub_ne_zero.mpr (ne_of_gt hx)
  have ha0 : relA 0 = 2 := by norm_num [relA_apply]
  have hbx : ∀ x ∈ Icc (0 : ℝ) (1 / 3),
      relA x - relA 0 ≤ (relA 0 + 1) * x * relB x := fun x hx ↦ by
    have h1mx : 0 < 1 - x := by linarith [hx.2]
    have h1 : relA x - relA 0 ≤ 0 := by
      rw [ha0, relA_apply]
      have heq : (2 - 3 * x) / (1 - x) - 2 = -x / (1 - x) := by field_simp [h1mx.ne']; ring
      rw [heq]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx.1) h1mx.le
    have h2 : 0 ≤ (relA 0 + 1) * x * relB x := by
      rw [ha0, relB_apply]
      exact mul_nonneg (mul_nonneg (by norm_num) hx.1) (div_nonneg zero_le_one h1mx.le)
    linarith
  have hderiv : ∀ x ∈ Icc (1 / 3 : ℝ) (1 / 2), ∀ y ∈ Icc (1 / 2 : ℝ) ((relA 0 + 1) * (1 / 3)),
      deriv relA x - deriv relB x * y < 0 := fun x hx y hy ↦ by
    have hx_ne : x ≠ 1 := by linarith [hx.2]
    have h1mx : 1 - x ≠ 0 := sub_ne_zero.mpr hx_ne.symm
    obtain ⟨ha_d, hb_d, _, _⟩ := hasDerivAt_relA_and_relB hx_ne
    rw [ha_d.deriv, hb_d.deriv]
    have hy_pos : 0 < 1 + y := by linarith [hy.1]
    have hsq : 0 < (1 - x) ^ 2 := sq_pos_of_pos (by linarith [hx.2])
    have heq : -1 / (1 - x) ^ 2 - 1 / (1 - x) ^ 2 * y = -((1 + y) / (1 - x) ^ 2) := by
      field_simp [h1mx]; ring
    rw [heq]
    exact neg_lt_zero.mpr (div_pos hy_pos hsq)
  let E : ℝ := heteroclinicEnergy (relA 0) (1 / 3) (1 / 2)
  have hE_pos : 0 < E := heteroclinicEnergy_pos (by norm_num) (by rw [ha0]; norm_num)
  let K : ℝ := max 1 (E + 3)
  have hK_ge1 : 1 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := zero_lt_one.trans_le hK_ge1
  let x₁ : ℝ := 1 - (1 - 1 / 2 : ℝ) * Real.exp (-K)
  have hexp_lt : Real.exp (-K) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hexp_pos : 0 < Real.exp (-K) := Real.exp_pos (-K)
  have hx₁_ge : 1 / 2 ≤ x₁ := by dsimp [x₁]; nlinarith
  have hx₁_lt : x₁ < 1 := by dsimp [x₁]; nlinarith
  have hH_cont : ContinuousOn (lyapunovPotential relPrimA relPrimB (1 / 2)) (Icc (1 / 2) x₁) :=
    fun x hx ↦ ((hasDerivAt_lyapunovPotential (hprim.2.2.1 x (hx.2.trans_lt hx₁_lt)).1
      (hprim.2.2.1 x (hx.2.trans_lt hx₁_lt)).2).continuousAt.continuousWithinAt)
  have hH_lo : lyapunovPotential relPrimA relPrimB (1 / 2) (1 / 2) ≤ E := by
    rw [lyapunovPotential_apply, hprim.1, hprim.2.1]; linarith
  have hH_hi : E ≤ lyapunovPotential relPrimA relPrimB (1 / 2) x₁ := by
    have h1mx : 1 - x₁ = (1 / 2 : ℝ) * Real.exp (-K) := by dsimp [x₁]; ring
    have hlog_eq : Real.log (1 - x₁) = -Real.log 2 - K := by
      rw [h1mx, Real.log_mul (by norm_num) hexp_pos.ne', Real.log_exp,
        show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
      ring
    rw [lyapunovPotential_apply, relPrimA_apply, relPrimB_apply, hlog_eq]
    have hK_geE : E + 3 ≤ K := le_max_right _ _
    linarith
  obtain ⟨X, hX_Icc, hX_eq⟩ := intermediate_value_Icc hx₁_ge hH_cont ⟨hH_lo, hH_hi⟩
  exact exists_heteroclinicTrajectory (r := fun x : ℝ ↦ 3 / (1 - x))
    (A := relPrimA) (B := relPrimB) (w := 1 / 3)
    isOpen_Iio (convex_Iio 1) (mem_Iio.mpr zero_lt_one) (mem_Iio.mpr (by norm_num))
    ha_cd hb_cd (fun x hx ↦ by rw [relB_apply]; have := sub_pos.mpr hx; positivity) hr_cont
    (fun x hx ↦ by have := sub_pos.mpr hx; positivity)
    (fun x hx _ ↦ by have := sub_pos.mpr hx; positivity)
    (by norm_num) (by norm_num) (by rw [ha0]; norm_num) (by rw [ha0]; norm_num)
    (fun x hx ↦ (hprim.2.2.2 x hx).2) (by norm_num [relA_apply, relB_apply])
    hbx hderiv hprim.1 hprim.2.1 (fun x hx ↦ hprim.2.2.1 x hx)
    ⟨X, ⟨hX_Icc.2.trans_lt hx₁_lt, hX_Icc.1⟩, hX_eq⟩

/-- Existence of a heteroclinic trajectory connecting `(0, 0)` to `(1 / (16π), 1 / (16π))` in
`(-∞, 1 / (8π))` for the `8π`-rescaled relativistic TOV system. -/
theorem exists_heteroclinicTrajectory_rescaledRel :
    ∃ γ, IsHeteroclinicTrajectory rescaledRelA rescaledRelB (Iio (1 / (8 * Real.pi)))
      (1 / (16 * Real.pi)) γ := by
  obtain ⟨γ_rel, hγ_rel⟩ := exists_heteroclinicTrajectory_rel
  obtain ⟨hode, hmem, hbot, htop⟩ := isHeteroclinicTrajectory_iff.mp hγ_rel
  let c : ℝ := 8 * Real.pi
  have hc : 0 < c := by positivity
  let γ : ℝ → ℝ × ℝ := fun t ↦ ((γ_rel t).1 / c, (γ_rel t).2 / c)
  refine ⟨γ, ?_⟩
  rw [isHeteroclinicTrajectory_iff]
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun s ↦ (γ_rel s).1 / c)
        (((γ_rel t).2 - (γ_rel t).1) / c) t := by
      simpa only [ContinuousLinearMap.coe_fst', Function.comp_def, cloudField_fst] using
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hode t)).div_const c
    have h2 : HasDerivAt (fun s ↦ (γ_rel s).2 / c)
        ((relA (γ_rel t).1 * (γ_rel t).2 - relB (γ_rel t).1 * (γ_rel t).2 ^ 2) / c) t := by
      simpa only [ContinuousLinearMap.coe_snd', Function.comp_def, cloudField_snd] using
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hode t)).div_const c
    have hprod : HasDerivAt (fun s ↦ ((γ_rel s).1 / c, (γ_rel s).2 / c))
        (((γ_rel t).2 - (γ_rel t).1) / c,
          (relA (γ_rel t).1 * (γ_rel t).2 - relB (γ_rel t).1 * (γ_rel t).2 ^ 2) / c) t :=
      h1.prodMk h2
    refine hprod.congr_deriv ?_
    have hmem_t : (γ_rel t).1 < 1 := hmem t
    have hden1 : 1 - (γ_rel t).1 ≠ 0 := (sub_pos.mpr hmem_t).ne'
    have hden2 : 1 - 8 * Real.pi * ((γ_rel t).1 / c) ≠ 0 := by
      have : 8 * Real.pi * ((γ_rel t).1 / c) = (γ_rel t).1 := by
        dsimp [c]; field_simp [Real.pi_pos.ne']
      rwa [this]
    simp only [γ, cloudField_apply, relA_apply, relB_apply,
      rescaledRelA_apply, rescaledRelB_apply]
    ext
    · dsimp [c]; ring
    · dsimp [c]; field_simp [Real.pi_pos.ne', hden1, hden2]; ring
  · have hlt : (γ_rel t).1 < 1 := hmem t
    change (γ_rel t).1 / c < 1 / (8 * Real.pi)
    exact div_lt_div_of_pos_right hlt hc
  · have h1 : Tendsto (fun t ↦ (γ_rel t).1 / c) atBot (𝓝 (0 / c)) :=
      ((continuous_fst.tendsto (0, 0)).comp hbot).div_const c
    have h2 : Tendsto (fun t ↦ (γ_rel t).2 / c) atBot (𝓝 (0 / c)) :=
      ((continuous_snd.tendsto (0, 0)).comp hbot).div_const c
    simpa [γ, zero_div] using h1.prodMk_nhds h2
  · have h1 : Tendsto (fun t ↦ (γ_rel t).1 / c) atTop (𝓝 ((1 / 2) / c)) :=
      ((continuous_fst.tendsto (1 / 2, 1 / 2)).comp htop).div_const c
    have h2 : Tendsto (fun t ↦ (γ_rel t).2 / c) atTop (𝓝 ((1 / 2) / c)) :=
      ((continuous_snd.tendsto (1 / 2, 1 / 2)).comp htop).div_const c
    have hhalf : (1 / 2 : ℝ) / c = 1 / (16 * Real.pi) := by
      dsimp [c]; field_simp [Real.pi_pos.ne']; ring
    rw [← hhalf]
    exact h1.prodMk_nhds h2

/-- Existence of a heteroclinic trajectory connecting `(0, 0)` to `(kappaZ κ, kappaZ κ)` in
`(-∞, 1)` for the linear-EOS (`p = κ c² ϱ`) TOV system for every `κ > 0`. -/
theorem exists_heteroclinicTrajectory_kappa {κ : ℝ} (hκ : 0 < κ) :
    ∃ γ, IsHeteroclinicTrajectory (kappaA κ) (kappaB κ) (Iio 1) (kappaZ κ) γ := by
  have hprim := kappa_primitives_and_structural hκ
  obtain ⟨hz_pos, hz_lt⟩ := kappaZ_mem_Ioo hκ
  have ha_cd : ContDiffOn ℝ 1 (kappaA κ) (Iio 1) := by
    rw [funext (kappaA_apply κ)]
    exact (contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id)).div
      (contDiffOn_const.mul (contDiffOn_const.sub contDiffOn_id))
      fun x hx ↦ mul_ne_zero (by positivity) (sub_pos.mpr hx).ne'
  have hb_cd : ContDiffOn ℝ 1 (kappaB κ) (Iio 1) := by
    rw [funext (kappaB_apply κ)]
    exact contDiffOn_const.mul
      (contDiffOn_const.div (contDiffOn_const.sub contDiffOn_id)
        fun x hx ↦ sub_ne_zero.mpr (ne_of_gt hx))
  have hr_cont : ContinuousOn (fun x : ℝ ↦ (1 + 5 * κ) / (2 * κ * (1 - x))) (Iio 1) :=
    continuousOn_const.div (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
      fun x hx ↦ mul_ne_zero (by positivity) (sub_pos.mpr hx).ne'
  have hk0 : kappaA κ 0 = 2 := by
    simp only [kappaA_apply, mul_zero, sub_zero, mul_one]
    field_simp [hκ.ne']; norm_num
  have hden_w_pos : 0 < 3 * κ ^ 2 + 8 * κ + 1 := by positivity
  have hden_z_pos : 0 < (κ + 1) ^ 2 + 4 * κ := by positivity
  have hw_pos : 0 < kappaW κ := by rw [kappaW_apply]; exact div_pos (by positivity) hden_w_pos
  have hwz : kappaW κ ≤ kappaZ κ := by
    rw [kappaW_apply, kappaZ_apply, div_le_div_iff₀ hden_w_pos hden_z_pos]
    nlinarith [sq_nonneg κ]
  have hzw : kappaZ κ < (kappaA κ 0 + 1) * kappaW κ := by
    rw [hk0, kappaZ_apply, kappaW_apply, show (2 + 1 : ℝ) * (4 * κ / (3 * κ ^ 2 + 8 * κ + 1)) =
      (3 * (4 * κ)) / (3 * κ ^ 2 + 8 * κ + 1) by ring,
      div_lt_div_iff₀ hden_z_pos hden_w_pos]
    nlinarith
  have hw_lt : kappaW κ < 1 := hwz.trans_lt hz_lt
  have h1mw_ne : 1 - kappaW κ ≠ 0 := (sub_pos.mpr hw_lt).ne'
  have hw_eq : (kappaA κ 0 + 1) * kappaW κ * kappaB κ (kappaW κ) = kappaA κ (kappaW κ) := by
    rw [hk0, kappaB_apply, kappaA_apply]
    have h1mw' : 1 - 4 * κ / (3 * κ ^ 2 + 8 * κ + 1) ≠ 0 := by simpa [kappaW_apply] using h1mw_ne
    rw [kappaW_apply]
    field_simp [hκ.ne', hden_w_pos.ne', h1mw']
    ring
  have hbx : ∀ x ∈ Icc 0 (kappaW κ),
      kappaA κ x - kappaA κ 0 ≤ (kappaA κ 0 + 1) * x * kappaB κ x := fun x hx ↦ by
    have hx_lt : x < 1 := hx.2.trans_lt hw_lt
    have h1mx : 0 < 1 - x := sub_pos.mpr hx_lt
    have h1 : kappaA κ x - kappaA κ 0 ≤ 0 := by
      rw [hk0, kappaA_apply]
      have heq : (4 * κ - (1 + 5 * κ) * x) / (2 * κ * (1 - x)) - 2 =
          -((1 + κ) * x) / (2 * κ * (1 - x)) := by
        field_simp [hκ.ne', h1mx.ne']; ring
      rw [heq]
      exact div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (mul_nonneg (by positivity) hx.1)) (mul_nonneg (by positivity) h1mx.le)
    have h2 : 0 ≤ (kappaA κ 0 + 1) * x * kappaB κ x := by
      rw [hk0, kappaB_apply]
      exact mul_nonneg (mul_nonneg (by norm_num) hx.1)
        (mul_nonneg (by positivity) (div_nonneg zero_le_one h1mx.le))
    linarith
  have hderiv : ∀ x ∈ Icc (kappaW κ) (kappaZ κ),
      ∀ y ∈ Icc (kappaZ κ) ((kappaA κ 0 + 1) * kappaW κ),
      deriv (kappaA κ) x - deriv (kappaB κ) x * y < 0 := fun x hx y hy ↦ by
    have hx_lt : x < 1 := hx.2.trans_lt hz_lt
    have h1mx : 1 - x ≠ 0 := (sub_pos.mpr hx_lt).ne'
    have ha_d : HasDerivAt (kappaA κ) (-((1 + κ) / (2 * κ * (1 - x) ^ 2))) x := by
      rw [funext (kappaA_apply κ)]
      exact (hasDerivAt_sub_div_one_sub (4 * κ) (1 + 5 * κ) (2 * κ) x (by positivity)
        h1mx).congr_deriv (by field_simp [hκ.ne', h1mx]; ring)
    have hb_d : HasDerivAt (kappaB κ) (((1 + κ) / 2) / (1 - x) ^ 2) x := by
      rw [show kappaB κ = fun u ↦ ((1 + κ) / 2 - 0 * u) / (1 * (1 - u)) from
        funext fun u ↦ by simp only [kappaB_apply]; ring]
      exact (hasDerivAt_sub_div_one_sub ((1 + κ) / 2) 0 1 x one_ne_zero h1mx).congr_deriv
        (by ring)
    rw [ha_d.deriv, hb_d.deriv]
    have hy_pos : 0 < y := hz_pos.trans_le hy.1
    have hda_neg : -((1 + κ) / (2 * κ * (1 - x) ^ 2)) < 0 :=
      neg_lt_zero.mpr (div_pos (by positivity) (mul_pos (by positivity) (sq_pos_of_ne_zero h1mx)))
    have hdb_pos : 0 < ((1 + κ) / 2) / (1 - x) ^ 2 :=
      div_pos (by positivity) (sq_pos_of_ne_zero h1mx)
    linarith [mul_pos hdb_pos hy_pos]
  let E : ℝ := heteroclinicEnergy (kappaA κ 0) (kappaW κ) (kappaZ κ)
  have hE_pos : 0 < E := heteroclinicEnergy_pos hz_pos hzw
  let c : ℝ := kappaZ κ * ((1 + κ) / 2) + (1 + κ) / (2 * κ)
  have hc_pos : 0 < c := by positivity
  let M : ℝ := (1 + 5 * κ) / (2 * κ) + E
  let K : ℝ := max 1 (M / c)
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let x₁ : ℝ := 1 - (1 - kappaZ κ) * Real.exp (-K)
  have hexp_pos : 0 < Real.exp (-K) := Real.exp_pos (-K)
  have hexp_lt : Real.exp (-K) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hx₁_ge : kappaZ κ ≤ x₁ := by
    have h1mz : 0 < 1 - kappaZ κ := sub_pos.mpr hz_lt
    dsimp [x₁]; nlinarith
  have hx₁_lt : x₁ < 1 := by
    have h1mz : 0 < 1 - kappaZ κ := sub_pos.mpr hz_lt
    dsimp [x₁]; nlinarith
  have hH_cont : ContinuousOn (lyapunovPotential (kappaPrimA κ) (kappaPrimB κ) (kappaZ κ))
      (Icc (kappaZ κ) x₁) := fun x hx ↦
    ((hasDerivAt_lyapunovPotential (hprim.2.2.1 x (hx.2.trans_lt hx₁_lt)).1
      (hprim.2.2.1 x (hx.2.trans_lt hx₁_lt)).2).continuousAt.continuousWithinAt)
  have hH_lo : lyapunovPotential (kappaPrimA κ) (kappaPrimB κ) (kappaZ κ) (kappaZ κ) ≤ E := by
    rw [lyapunovPotential_apply, hprim.1, hprim.2.1]; linarith
  have hH_hi : E ≤ lyapunovPotential (kappaPrimA κ) (kappaPrimB κ) (kappaZ κ) x₁ := by
    have h1mz : 0 < 1 - kappaZ κ := sub_pos.mpr hz_lt
    have hlog_eq : Real.log (1 - x₁) - Real.log (1 - kappaZ κ) = -K := by
      rw [show 1 - x₁ = (1 - kappaZ κ) * Real.exp (-K) by dsimp [x₁]; ring,
        Real.log_mul h1mz.ne' hexp_pos.ne', Real.log_exp]
      ring
    rw [lyapunovPotential_apply, kappaPrimA_apply, kappaPrimB_apply]
    have hlin : kappaZ κ * (-((1 + κ) / 2) * (Real.log (1 - x₁) - Real.log (1 - kappaZ κ))) -
        (((1 + 5 * κ) / (2 * κ)) * (x₁ - kappaZ κ) +
          ((1 + κ) / (2 * κ)) * (Real.log (1 - x₁) - Real.log (1 - kappaZ κ))) =
        -((1 + 5 * κ) / (2 * κ)) * (x₁ - kappaZ κ) + c * K := by
      rw [hlog_eq]; dsimp [c]; ring
    rw [hlin]
    have hcK : M ≤ c * K := (div_le_iff₀' hc_pos).mp (le_max_right _ _)
    have hdiff_le : x₁ - kappaZ κ ≤ 1 := by linarith
    have hmul_le : ((1 + 5 * κ) / (2 * κ)) * (x₁ - kappaZ κ) ≤ (1 + 5 * κ) / (2 * κ) :=
      mul_le_of_le_one_right (by positivity) hdiff_le
    dsimp [M] at hcK
    linarith
  obtain ⟨X, hX_Icc, hX_eq⟩ := intermediate_value_Icc hx₁_ge hH_cont ⟨hH_lo, hH_hi⟩
  exact exists_heteroclinicTrajectory
    (r := fun x : ℝ ↦ (1 + 5 * κ) / (2 * κ * (1 - x)))
    (A := kappaPrimA κ) (B := kappaPrimB κ) (w := kappaW κ)
    isOpen_Iio (convex_Iio 1) (mem_Iio.mpr zero_lt_one) (mem_Iio.mpr hz_lt)
    ha_cd hb_cd (fun x hx ↦ by rw [kappaB_apply]; have := sub_pos.mpr hx; positivity) hr_cont
    (fun x hx ↦ by have := sub_pos.mpr hx; positivity)
    (fun x hx _ ↦ by have := sub_pos.mpr hx; positivity)
    hw_pos hwz hzw (by rw [hk0]; norm_num) hprim.2.2.2 hw_eq hbx hderiv hprim.1 hprim.2.1
    hprim.2.2.1 ⟨X, ⟨hX_Icc.2.trans_lt hx₁_lt, hX_Icc.1⟩, hX_eq⟩

end Papers.arxiv_2412_20791
