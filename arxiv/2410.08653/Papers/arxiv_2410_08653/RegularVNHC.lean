module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adan Moran-MacDonald, Manfredi Maggiore,
   Xingbo Wang, "From gymnastics to virtual nonholonomic constraints: energy injection,
   dissipation, and regulation for the acrobot", arXiv:2410.08653 (v1),
   https://arxiv.org/abs/2410.08653, DOI: https://doi.org/10.1109/TCST.2023.3294065. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import Papers.arxiv_2410_08653.Defs
public import Papers.arxiv_2410_08653.PhaseGeometry
public import Papers.arxiv_2410_08653.RegularVNHCController
public import Papers.arxiv_2410_08653.RegularVNHCExistence
public import Papers.arxiv_2410_08653.RegularVNHCExtension
public import Papers.arxiv_2410_08653.SimplyActuated
public import Papers.arxiv_2410_08653.VirtualConstraints
public import Papers.arxiv_2410_08653.VirtualConstraintsDecoupling

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Connected.Clopen

/-!
# Regularity Criterion, Stabilizing Controller, and Submanifold Geometry of VNHCs

Formalizes invariance of the constraint manifold under the feedback-linearizing controller,
Theorem 2 (`thm:vnhc-regularity`: `vnhc_regularity_iff`, `vnhc_regularity_iff_of_pa_indep`),
and embedded submanifold geometry of the constraint manifold $\Gamma$
(`IsRegularVNHC.isEmbeddedSubmanifold_vnhcManifold`) from Section 3.2 of Moran-MacDonald,
Maggiore, and Wang (`arXiv:2410.08653v1`), re-exporting `RegularVNHCController`,
`RegularVNHCExtension`, and `RegularVNHCExistence`.

## Main results

* `vnhc_regularity_iff`, `vnhc_regularity_iff_of_pa_indep`: Theorem 2 (`thm:vnhc-regularity`),
  characterizing regular VNHCs of order $k$ via $dh_{p_a} = 0$ on an open neighborhood $U \supseteq
  \Gamma$ and invertibility of the decoupling matrix $H(q, p)$ on $\Gamma$.
* `IsRegularVNHC.isEmbeddedSubmanifold_vnhcManifold`: $\Gamma$ is a $2(n - k)$-dimensional $C^1$
  embedded submanifold of the phase space.

## Formalization notes

In `main.tex:520-521` (`thm:vnhc-regularity`), the paper writes `dh_{p_a} = 0` for notational
brevity; vector relative degree $\{2, \dots, 2\}$ on $\Gamma$ requires `dh_{p_a} = 0` on an open
neighborhood $U \supseteq \Gamma$, matching `vnhc_regularity_iff` and Isidori. All proofs use
standard Lean axioms.

## References

* A. Moran-MacDonald, M. Maggiore, and X. Wang, *From gymnastics to virtual nonholonomic
  constraints: energy injection, dissipation, and regulation for the acrobot*, IEEE Transactions
  on Control Systems Technology 32 (2024), 47–60, `arXiv:2410.08653v1`,
  `doi:10.1109/TCST.2023.3294065`.
-/

public section

namespace Papers.arxiv_2410_08653

open Filter Function Set
open scoped ContDiff Manifold Matrix Topology

local instance instRVTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private lemma hasDerivAt_chart_comp_h_eq_zero {n k : ℕ} {isAngle : Fin n → Bool}
    {errAngle : Fin k → Bool} (S : MechanicalLagrangian n k isAngle)
    (hB : S.B = simplyActuatedInputMatrix S.hk)
    {h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle}
    (hh : ContMDiff (phaseModel isAngle) (configModel errAngle) 2 h)
    {q : ℝ → ConfigSpace isAngle} {p : ℝ → (Fin n → ℝ)}
    {u₀ r : ℝ} (hpa_r : dh_pa S.hk h (q r, p r) = 0)
    (hdrift_r : vnhcDriftDeriv S h (q r, p r) = 0)
    (hchart_r : ∀ i : Fin k, h (q r, p r) i ∈ (chartAt ℝ (h (q u₀, p u₀) i)).source)
    {qLift : ℝ → (Fin n → ℝ)} (hcov : ∀ᶠ t in 𝓝 r, configCover isAngle (qLift t) = q t)
    (hqd : HasDerivAt qLift (vecGrad (fun p' ↦ mechHamiltonianLift S (qLift r, p')) (p r)) r)
    (hpd : HasDerivAt p (-vecGrad (fun q' ↦ mechHamiltonianLift S (q', p r)) (qLift r) +
      S.B *ᵥ vnhcInvarianceController S h (q r, p r)) r) :
    HasDerivAt (fun t i ↦ chartAt ℝ (h (q u₀, p u₀) i) (h (q t, p t) i)) 0 r := by
  have hqt : configCover isAngle (qLift r) = q r := hcov.self_of_nhds
  have hzd : HasDerivAt (fun t ↦ (qLift t, p t))
      (simplyActuatedDrift S (qLift r, p r) +
        (0, S.B *ᵥ vnhcInvarianceController S h (q r, p r))) r := by
    have hq' := hqd; rw [vecGrad_mechHamiltonianLift_snd] at hq'
    refine (hq'.prodMk hpd).congr_deriv ?_
    ext c <;> simp [simplyActuatedDrift_apply]
  obtain ⟨V, htilde, hV_open, hzV, hcd, h_cover_eq, -, hmf_eq⟩ :=
    exists_localChartLift_configSpace (m := (2 : ℕ∞ω)) (by simp)
      (hh.comp (contMDiff_phaseCover isAngle)) (qLift r, p r)
  have hzd_mem : ∀ᶠ t in 𝓝 r, (qLift t, p t) ∈ V :=
    hzd.continuousAt.preimage_mem_nhds (hV_open.mem_nhds hzV)
  have hht_diff : DifferentiableAt ℝ htilde (qLift r, p r) :=
    ((hcd.contDiffAt (hV_open.mem_nhds hzV)).differentiableAt (by simp))
  have hchain_ht := hht_diff.hasFDerivAt.comp_hasDerivAt r hzd
  have hmf_zero : fderiv ℝ htilde (qLift r, p r)
      (simplyActuatedDrift S (qLift r, p r) +
        (0, S.B *ᵥ vnhcInvarianceController S h (q r, p r))) = 0 := by
    have hmd_hr : MDifferentiableAt (phaseModel isAngle) (configModel errAngle) h
        (phaseCover isAngle (qLift r, p r)) := by
      simpa [phaseCover_apply, hqt] using (hh (q r, p r)).mdifferentiableAt (by simp)
    let Lh : ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin k → ℝ) :=
      mfderiv (phaseModel isAngle) (configModel errAngle) h (q r, p r)
    have hmf_all : fderiv ℝ htilde (qLift r, p r)
        (simplyActuatedDrift S (qLift r, p r) +
          (0, S.B *ᵥ vnhcInvarianceController S h (q r, p r))) =
        Lh (simplyActuatedDrift S (qLift r, p r) +
          (0, S.B *ᵥ vnhcInvarianceController S h (q r, p r))) := by
      have h1 := DFunLike.congr_fun (hmf_eq (qLift r, p r) hzV).symm
        (simplyActuatedDrift S (qLift r, p r) +
          (0, S.B *ᵥ vnhcInvarianceController S h (q r, p r)))
      have h2 := mfderiv_comp_phaseCover_apply h (qLift r, p r)
        (simplyActuatedDrift S (qLift r, p r) +
          (0, S.B *ᵥ vnhcInvarianceController S h (q r, p r))) hmd_hr
      have hcov_pt : phaseCover isAngle (qLift r, p r) = (q r, p r) := by
        rw [phaseCover_apply, hqt]
      rw [hcov_pt] at h2
      exact h1.trans h2.symm
    have h0_in : Lh (0, S.B *ᵥ vnhcInvarianceController S h (q r, p r)) = 0 := by
      rw [prod_zero_mulVec_eq_sum, map_sum Lh]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [map_smul, show Lh (0, S.B *ᵥ Pi.single j 1) = 0 from
          (dh_pa_eq_zero_iff_mfderiv_input_eq_zero S hB h _).mp hpa_r j, smul_zero]
    have h0_dr : Lh (simplyActuatedDrift S (qLift r, p r)) = 0 := by
      have hcov_pt : phaseCover isAngle (qLift r, p r) = (q r, p r) := by
        rw [phaseCover_apply, hqt]
      have h1 := vnhcDriftDeriv_phaseCover_eq_mfderiv S h (qLift r, p r)
      rw [hcov_pt, hdrift_r] at h1
      exact h1.symm
    exact hmf_all.trans (by rw [map_add Lh, h0_dr, h0_in, add_zero])
  rw [hmf_zero] at hchain_ht
  rw [hasDerivAt_pi]
  intro i
  have hch_ev : (fun t ↦ chartAt ℝ (h (q u₀, p u₀) i) (h (q t, p t) i)) =ᶠ[𝓝 r]
      ((fun s ↦ chartAt ℝ (h (q u₀, p u₀) i) (coordProj (errAngle i) s)) ∘
        fun t ↦ htilde (qLift t, p t) i) := by
    filter_upwards [hcov, hzd_mem] with t hcov_t hVt
    have h_cov := congrFun (h_cover_eq (qLift t, p t) hVt) i
    simp only [configCover_apply, Function.comp_apply, phaseCover_apply, hcov_t] at h_cov
    simp only [Function.comp_apply, h_cov]
  have hch_d : HasDerivAt (fun s ↦ chartAt ℝ (h (q u₀, p u₀) i) (coordProj (errAngle i) s))
      1 (htilde (qLift r, p r) i) := by
    refine hasDerivAt_chartAt_comp_coordProj (errAngle i) (h (q u₀, p u₀) i) ?_
    have hcov_r : coordProj (errAngle i) (htilde (qLift r, p r) i) = h (q r, p r) i := by
      have := congrFun (h_cover_eq _ hzV) i
      simpa [configCover_apply, phaseCover_apply, hqt] using this
    rw [hcov_r]
    exact hchart_r i
  have hcomp_i : HasDerivAt (fun t ↦ htilde (qLift t, p t) i) 0 r :=
    hasDerivAt_pi.mp hchain_ht i
  have hd_i := (hch_d.comp r hcomp_i).congr_of_eventuallyEq hch_ev
  simpa [Pi.zero_apply] using hd_i

private theorem vnhc_invariance_of_pa_zero_and_isUnit {n k : ℕ} {isAngle : Fin n → Bool}
    {errAngle : Fin k → Bool} (S : MechanicalLagrangian n k isAngle)
    (hB : S.B = simplyActuatedInputMatrix S.hk)
    {h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle}
    (hh : ContMDiff (phaseModel isAngle) (configModel errAngle) 2 h)
    {U : Set (ConfigSpace isAngle × (Fin n → ℝ))} (hU : IsOpen U)
    (hG_U : vnhcManifold S h ⊆ U)
    (hpa : ∀ z ∈ U, dh_pa S.hk h z = 0)
    (hunit : ∀ z ∈ vnhcManifold S h, IsUnit (decouplingMatrix S h z))
    {τ : ConfigSpace isAngle × (Fin n → ℝ) → (Fin k → ℝ)}
    {V₀ : Set (ConfigSpace isAngle × (Fin n → ℝ))} (hV₀_open : IsOpen V₀)
    (hG_V₀ : vnhcManifold S h ⊆ V₀)
    (hτ_eq : ∀ z ∈ V₀, τ z = vnhcInvarianceController S h z)
    {J : Set ℝ} (hJ_open : IsOpen J) (hJ_conn : IsPreconnected J) (h0J : (0 : ℝ) ∈ J)
    {q : ℝ → ConfigSpace isAngle} {p : ℝ → (Fin n → ℝ)}
    (hcurve : IsMechHamiltonianCurveOn S J q p (fun t ↦ τ (q t, p t)))
    (h0 : (q 0, p 0) ∈ vnhcManifold S h) (t : ℝ) (htJ : t ∈ J) :
    (q t, p t) ∈ vnhcManifold S h := by
  let Sset : Set J := {s : J | (q s.1, p s.1) ∈ vnhcManifold S h}
  have hcontAt_J : ∀ s₀ ∈ J, ContinuousAt (fun s : ℝ ↦ (q s, p s)) s₀ := by
    intro s₀ hs₀J
    obtain ⟨qLift, hcov, hqd, hpd⟩ := (isMechHamiltonianCurveOn_def S J q p _).mp hcurve s₀ hs₀J
    have hcont_lift : ContinuousAt (fun s ↦ phaseCover isAngle (qLift s, p s)) s₀ :=
      ((contMDiff_phaseCover isAngle (m := 0)).continuous.continuousAt.comp
        (hqd.continuousAt.prodMk hpd.continuousAt))
    exact hcont_lift.congr (hcov.mono fun s hs ↦ by simp [phaseCover_apply, hs])
  have hcont_z : Continuous (fun s : J ↦ (q s.1, p s.1)) :=
    continuous_iff_continuousAt.mpr fun s₀ ↦
      (hcontAt_J s₀.1 s₀.2).comp continuous_subtype_val.continuousAt
  have hS_closed : IsClosed Sset := (isClosed_vnhcManifold S (hh.of_le one_le_two)).preimage hcont_z
  have hS_open : IsOpen Sset := by
    rw [isOpen_iff_forall_mem_open]
    rintro ⟨s₀, hs₀J⟩ hs₀
    let W : Set (ConfigSpace isAngle × (Fin n → ℝ)) :=
      U ∩ {z | IsUnit (decouplingMatrix S h z)} ∩ V₀
    have hW_open : IsOpen W := (hU.inter (isOpen_isUnit_decouplingMatrix S hh)).inter hV₀_open
    have hs₀W : (q s₀, p s₀) ∈ W := ⟨⟨hG_U hs₀, hunit _ hs₀⟩, hG_V₀ hs₀⟩
    have hnhds : (J ∩ (fun s : ℝ ↦ (q s, p s)) ⁻¹' W) ∈ 𝓝 s₀ :=
      inter_mem (hJ_open.mem_nhds hs₀J)
        ((hcontAt_J s₀ hs₀J).preimage_mem_nhds (hW_open.mem_nhds hs₀W))
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    refine ⟨Subtype.val ⁻¹' Metric.ball s₀ δ, ?_,
      Metric.isOpen_ball.preimage continuous_subtype_val, Metric.mem_ball_self hδ_pos⟩
    rintro ⟨s, hsJ⟩ hs
    have hd_drift : ∀ r ∈ Metric.ball s₀ δ,
        HasDerivAt (fun u ↦ vnhcDriftDeriv S h (q u, p u)) 0 r := fun r hr ↦ by
      have hdr := hasDerivAt_error_and_driftDeriv S hB hh hU hpa hcurve (hball hr).1
        (hball hr).2.1.1
      have hmul : decouplingMatrix S h (q r, p r) *ᵥ τ (q r, p r) =
          -vnhcSecondDriftDeriv S h (q r, p r) := by
        rw [hτ_eq _ (hball hr).2.2, vnhcInvarianceController_def, Matrix.neg_mulVec,
          Matrix.mulVec_neg, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hball hr).2.1.2),
          Matrix.one_mulVec]
      rw [hmul, add_neg_cancel] at hdr
      exact hdr
    have hs_eq_on_ball : ∀ u ∈ Metric.ball s₀ δ, vnhcDriftDeriv S h (q u, p u) = 0 := fun u hu ↦
      (Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball s₀ δ).isPreconnected
        (fun r hr ↦ (hd_drift r hr).differentiableAt.differentiableWithinAt)
        (fun r hr ↦ (hd_drift r hr).deriv) hu (Metric.mem_ball_self hδ_pos)).trans
        (mem_vnhcManifold_iff.mp hs₀).2
    have hdrift_zero : vnhcDriftDeriv S h (q s, p s) = 0 := hs_eq_on_ball s hs
    have hcont_ball : Continuous (fun u : Metric.ball s₀ δ ↦ (q u.1, p u.1)) :=
      continuous_iff_continuousAt.mpr fun u ↦
        (hcontAt_J u.1 (hball u.2).1).comp continuous_subtype_val.continuousAt
    have hsub_clopen : IsClopen {u : Metric.ball s₀ δ | h (q u.1, p u.1) = 0} := by
      refine ⟨(isClosed_singleton.preimage hh.continuous).preimage hcont_ball, ?_⟩
      rw [isOpen_iff_forall_mem_open]
      rintro ⟨u₀, hu₀⟩ hhu₀
      let gtilde : ℝ → (Fin k → ℝ) := fun t i ↦ chartAt ℝ (h (q u₀, p u₀) i) (h (q t, p t) i)
      let Vchart : Set ℝ :=
        Metric.ball s₀ δ ∩ ⋂ i : Fin k, (fun t ↦ h (q t, p t) i) ⁻¹'
          (chartAt ℝ (h (q u₀, p u₀) i)).source
      have hi_cont : ∀ i : Fin k, ContinuousOn (fun t ↦ h (q t, p t) i) (Metric.ball s₀ δ) :=
        fun i r hr ↦
          (((continuous_apply i).comp hh.continuous).continuousAt.comp
            (hcontAt_J r (hball hr).1)).continuousWithinAt
      have hVchart_nhds : ∀ u ∈ Vchart, Vchart ∈ 𝓝 u := fun u hu ↦ by
        refine inter_mem (Metric.isOpen_ball.mem_nhds hu.1) (Filter.iInter_mem.mpr fun i ↦ ?_)
        have hi_at : ContinuousAt (fun t ↦ h (q t, p t) i) u :=
          (hi_cont i u hu.1).continuousAt (Metric.isOpen_ball.mem_nhds hu.1)
        exact hi_at.preimage_mem_nhds
          ((chartAt ℝ (h (q u₀, p u₀) i)).open_source.mem_nhds (mem_iInter.mp hu.2 i))
      have hVchart_open : IsOpen Vchart := isOpen_iff_mem_nhds.mpr hVchart_nhds
      have hu₀Vchart : u₀ ∈ Vchart := ⟨hu₀, mem_iInter.mpr fun i ↦ mem_chart_source ℝ _⟩
      obtain ⟨η, hη_pos, hη_ball⟩ := Metric.isOpen_iff.mp hVchart_open u₀ hu₀Vchart
      have hgd : ∀ r ∈ Metric.ball u₀ η, HasDerivAt gtilde 0 r := fun r hr ↦ by
        have hrV : r ∈ Vchart := hη_ball hr
        obtain ⟨qLift, hcov, hqd, hpd⟩ :=
          (isMechHamiltonianCurveOn_def S J q p _).mp hcurve r (hball hrV.1).1
        have hpd' : HasDerivAt p (-vecGrad (fun q' ↦ mechHamiltonianLift S (q', p r)) (qLift r) +
            S.B *ᵥ vnhcInvarianceController S h (q r, p r)) r := by
          rw [hτ_eq _ (hball hrV.1).2.2] at hpd
          exact hpd
        exact hasDerivAt_chart_comp_h_eq_zero S hB hh (hpa _ (hball hrV.1).2.1.1)
          (hs_eq_on_ball r hrV.1) (mem_iInter.mp hrV.2) hcov hqd hpd'
      refine ⟨Subtype.val ⁻¹' Metric.ball u₀ η, ?_,
        Metric.isOpen_ball.preimage continuous_subtype_val, Metric.mem_ball_self hη_pos⟩
      rintro ⟨u, hu⟩ hbu
      have hconst_g := Metric.isOpen_ball.is_const_of_deriv_eq_zero
        (convex_ball u₀ η).isPreconnected
        (fun r hr ↦ (hgd r hr).differentiableAt.differentiableWithinAt)
        (fun r hr ↦ (hgd r hr).deriv) hbu (Metric.mem_ball_self hη_pos)
      have huV : u ∈ Vchart := hη_ball hbu
      have hgt_eq : h (q u, p u) = h (q u₀, p u₀) := funext fun i ↦
        (chartAt ℝ (h (q u₀, p u₀) i)).injOn (mem_iInter.mp huV.2 i)
          (mem_iInter.mp hu₀Vchart.2 i) (congrFun hconst_g i)
      exact hgt_eq.trans hhu₀
    have hmem_s : (⟨s, hs⟩ : Metric.ball s₀ δ) ∈ {u : Metric.ball s₀ δ | h (q u.1, p u.1) = 0} := by
      have hpre : PreconnectedSpace (Metric.ball s₀ δ) :=
        Subtype.preconnectedSpace (convex_ball s₀ δ).isPreconnected
      have heq_univ := hsub_clopen.eq_univ
        ⟨⟨s₀, Metric.mem_ball_self hδ_pos⟩, (mem_vnhcManifold_iff.mp hs₀).1⟩
      exact heq_univ ▸ mem_univ _
    exact mem_vnhcManifold_iff.mpr ⟨hmem_s, hdrift_zero⟩
  let : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp hJ_conn
  have hclopen : IsClopen Sset := ⟨hS_closed, hS_open⟩
  have huniv : Sset = Set.univ := hclopen.eq_univ ⟨⟨0, h0J⟩, h0⟩
  exact Set.ext_iff.mp huniv ⟨t, htJ⟩ |>.mpr (mem_univ _)

/-- **Theorem 2 (`thm:vnhc-regularity`)**: Under `S.B = simplyActuatedInputMatrix S.hk` and
the standing Definition 1 assumptions on `h` (`C^2` and `rank [dh_q, dh_p] = k` on `h ⁻¹' {0}`),
`h(q, p) = 0` is a regular VNHC of order `k` (`IsRegularVNHC S h`) **if and only if** there
exists an open neighborhood `U` of `Γ = vnhcManifold S h` on which `dh_{p_a} = 0` and at every
`z ∈ Γ`, `decouplingMatrix S h z` is invertible (`IsUnit`). -/
theorem vnhc_regularity_iff {n k : ℕ} {isAngle : Fin n → Bool} {errAngle : Fin k → Bool}
    (S : MechanicalLagrangian n k isAngle) (hB : S.B = simplyActuatedInputMatrix S.hk)
    {h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle}
    (hh : ContMDiff (phaseModel isAngle) (configModel errAngle) 2 h)
    (hrank : ∀ z, h z = 0 → (Matrix.fromCols (dh_q h z) (dh_p h z)).rank = k) :
    IsRegularVNHC S h ↔
      (∃ U, IsOpen U ∧ vnhcManifold S h ⊆ U ∧ ∀ z ∈ U, dh_pa S.hk h z = 0) ∧
      ∀ z ∈ vnhcManifold S h, IsUnit (decouplingMatrix S h z) := by
  rw [isRegularVNHC_iff, isVNHC_iff, hasVectorRelativeDegreeTwoOn_def]
  constructor
  · rintro ⟨_, U, hU, hG_U, -, hmf_zero, hunit⟩
    have hpa : ∀ z ∈ U, dh_pa S.hk h z = 0 := fun z hzU ↦
      (dh_pa_eq_zero_iff_mfderiv_input_eq_zero S hB h z).mpr (hmf_zero z hzU)
    refine ⟨⟨U, hU, hG_U, hpa⟩, fun z hz ↦ ?_⟩
    rw [← lieDecouplingMatrix_eq_decouplingMatrix S hB hh hU hpa (hG_U hz)]
    exact hunit z hz
  · rintro ⟨⟨U, hU, hG_U, hpa⟩, hunit⟩
    obtain ⟨τ, V₀, hτ_cont, hV₀_open, hG_V₀, -, hτ_eq⟩ :=
      exists_continuous_controller_eq_vnhcInvarianceController S hh hU hG_U hunit
    refine ⟨⟨hh, hrank, τ, hτ_cont,
        fun z₀ _ ↦ exists_local_mechHamiltonianCurveOn_of_continuous S τ hτ_cont z₀,
        fun J hJ_open hJ_conn h0J q p hcurve h0 t htJ ↦
          vnhc_invariance_of_pa_zero_and_isUnit S hB hh hU hG_U hpa hunit hV₀_open hG_V₀
            hτ_eq hJ_open hJ_conn h0J hcurve h0 t htJ⟩,
      U, hU, hG_U, hh.contMDiffOn,
      fun z hzU ↦ (dh_pa_eq_zero_iff_mfderiv_input_eq_zero S hB h z).mp (hpa z hzU),
      fun z hz ↦ ?_⟩
    rw [lieDecouplingMatrix_eq_decouplingMatrix S hB hh hU hpa (hG_U hz)]
    exact hunit z hz

/-- Specialization of **Theorem 2 (`thm:vnhc-regularity`)** to `p_a`-independent constraints
(`dh_{p_a} = 0` everywhere): regularity holds iff `decouplingMatrix S h z` is invertible on `Γ`. -/
theorem vnhc_regularity_iff_of_pa_indep {n k : ℕ} {isAngle : Fin n → Bool}
    {errAngle : Fin k → Bool} (S : MechanicalLagrangian n k isAngle)
    (hB : S.B = simplyActuatedInputMatrix S.hk)
    {h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle}
    (hh : ContMDiff (phaseModel isAngle) (configModel errAngle) 2 h)
    (hrank : ∀ z, h z = 0 → (Matrix.fromCols (dh_q h z) (dh_p h z)).rank = k)
    (hpa : ∀ z, dh_pa S.hk h z = 0) :
    IsRegularVNHC S h ↔ ∀ z ∈ vnhcManifold S h, IsUnit (decouplingMatrix S h z) := by
  rw [vnhc_regularity_iff S hB hh hrank]
  exact ⟨fun ⟨_, hu⟩ ↦ hu, fun hu ↦ ⟨⟨univ, isOpen_univ, subset_univ _, fun z _ ↦ hpa z⟩, hu⟩⟩

/-- **Embedded submanifold geometry (`main.tex:490`)**: when `h` is a regular VNHC of order `k`
for a simply actuated mechanical system, the constraint manifold `Γ = vnhcManifold S h` is a
`2(n - k)`-dimensional `C^1` embedded submanifold of `ConfigSpace isAngle × (Fin n → ℝ)`. -/
theorem IsRegularVNHC.isEmbeddedSubmanifold_vnhcManifold {n k : ℕ} {isAngle : Fin n → Bool}
    {errAngle : Fin k → Bool} {S : MechanicalLagrangian n k isAngle}
    (hB : S.B = simplyActuatedInputMatrix S.hk)
    {h : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle}
    (hreg : IsRegularVNHC S h) :
    Manifold.IsEmbeddedSubmanifold (phaseModel isAngle) 1 (2 * (n - k)) (vnhcManifold S h) := by
  rw [isRegularVNHC_iff, isVNHC_iff, hasVectorRelativeDegreeTwoOn_def] at hreg
  rcases hreg with ⟨⟨hh, hrank, -⟩, U, hU, hG_U, -, hmf_zero, hunit⟩
  have hpa : ∀ z ∈ U, dh_pa S.hk h z = 0 := fun z hzU ↦
    (dh_pa_eq_zero_iff_mfderiv_input_eq_zero S hB h z).mpr (hmf_zero z hzU)
  let Φ : ConfigSpace isAngle × (Fin n → ℝ) → ConfigSpace errAngle × (Fin k → ℝ) :=
    fun z ↦ (h z, vnhcDriftDeriv S h z)
  have h1p1 : (1 + 1 : ℕ∞ω) = 2 := by norm_num
  have hΦ_smooth : ContMDiff (phaseModel isAngle)
      ((configModel errAngle).prod 𝓘(ℝ, Fin k → ℝ)) 1 Φ :=
    (hh.of_le one_le_two).prodMk
      (contMDiff_vnhcDriftDeriv S (m := 1) (by simp) (by simpa [h1p1] using hh))
  have hpre : vnhcManifold S h = Φ ⁻¹' {(0, 0)} := by
    ext z; simp [Φ, vnhcManifold_def, Prod.ext_iff]
  have hreg_val : TauCeti.IsRegularValue (phaseModel isAngle)
      ((configModel errAngle).prod 𝓘(ℝ, Fin k → ℝ)) Φ (0, 0) := by
    rw [TauCeti.isRegularValue_iff]
    intro z hz
    have hzG : z ∈ vnhcManifold S h := by simpa [hpre] using hz
    have hu_H : IsUnit (decouplingMatrix S h z) := by
      rw [← lieDecouplingMatrix_eq_decouplingMatrix S hB hh hU hpa (hG_U hzG)]
      exact hunit z hzG
    let L₁ : ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin k → ℝ) :=
      mfderiv (phaseModel isAngle) (configModel errAngle) h z
    let L₂ : ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin k → ℝ) :=
      mfderiv (phaseModel isAngle) 𝓘(ℝ, Fin k → ℝ) (vnhcDriftDeriv S h) z
    have hsurj_1 : ∀ y : Fin k → ℝ, ∃ v : (Fin n → ℝ) × (Fin n → ℝ), L₁ v = y := fun y ↦ by
      have hr : (Matrix.fromCols (dh_q h z) (dh_p h z)).rank = k :=
        hrank z (mem_vnhcManifold_iff.mp hzG).1
      have hsurj_M : Surjective (Matrix.fromCols (dh_q h z) (dh_p h z)).mulVec :=
        Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using hr)
      obtain ⟨v, hv⟩ := hsurj_M y
      refine ⟨(fun r ↦ v (Sum.inl r), fun r ↦ v (Sum.inr r)), ?_⟩
      change (mfderiv (phaseModel isAngle) (configModel errAngle) h z
        (fun r ↦ v (Sum.inl r), fun r ↦ v (Sum.inr r)) : Fin k → ℝ) = y
      rw [mfderiv_constraint_eq_dh_q_add_dh_p, ← hv]
      funext i
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromCols_apply_inl,
        Matrix.fromCols_apply_inr]
    have hsurj_2 : ∀ w : Fin k → ℝ, ∃ c : Fin k → ℝ, L₂ (0, S.B *ᵥ c) = w := fun w ↦ by
      let c : Fin k → ℝ := (decouplingMatrix S h z)⁻¹ *ᵥ w
      refine ⟨c, ?_⟩
      rw [prod_zero_mulVec_eq_sum S.B c, map_sum]
      ext i
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
      have hlie := lieDecouplingMatrix_eq_decouplingMatrix S hB hh hU hpa (hG_U hzG)
      have heq : (∑ j : Fin k, c j * L₂ (0, S.B *ᵥ Pi.single j 1) i) =
          (decouplingMatrix S h z *ᵥ c) i := by
        simp only [Matrix.mulVec, dotProduct, ← hlie, lieDecouplingMatrix_apply, L₂]
        exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [heq, show decouplingMatrix S h z *ᵥ c = w by
        dsimp only [c]
        have hu' := (Matrix.isUnit_iff_isUnit_det _).mp hu_H
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu', Matrix.one_mulVec]]
    rw [TauCeti.isRegularPoint_iff]
    rintro ⟨w₁, w₂⟩
    obtain ⟨v₁, hv₁⟩ := hsurj_1 w₁
    have hmd1 : MDifferentiableAt (phaseModel isAngle) (configModel errAngle) h z :=
      (hh z).mdifferentiableAt (by simp)
    have hmd2 : MDifferentiableAt (phaseModel isAngle) 𝓘(ℝ, Fin k → ℝ) (vnhcDriftDeriv S h) z :=
      ((contMDiff_vnhcDriftDeriv S (m := 1) (by simp)
        (by simpa [h1p1] using hh)) z).mdifferentiableAt one_ne_zero
    let w₂' : Fin k → ℝ := L₂ v₁
    obtain ⟨c, hc⟩ := hsurj_2 (w₂ - w₂')
    let v : (Fin n → ℝ) × (Fin n → ℝ) := v₁ + (0, S.B *ᵥ c)
    refine ⟨v, ?_⟩
    let LΦ : ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] ((Fin k → ℝ) × (Fin k → ℝ)) :=
      mfderiv (phaseModel isAngle) ((configModel errAngle).prod 𝓘(ℝ, Fin k → ℝ)) Φ z
    have hprod_mf : LΦ = L₁.prod L₂ := (hmd1.hasMFDerivAt.prodMk hmd2.hasMFDerivAt).mfderiv
    change LΦ v = (w₁, w₂)
    rw [hprod_mf]
    simp only [ContinuousLinearMap.prod_apply, v, map_add]
    have hzero_1 : L₁ (0, S.B *ᵥ c) = 0 := by
      rw [prod_zero_mulVec_eq_sum S.B c, map_sum]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [map_smul]; exact smul_eq_zero.mpr (Or.inr (hmf_zero z (hG_U hzG) j))
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_add, hv₁, hzero_1, add_zero]
    · rw [Prod.snd_add, hc]
      exact add_sub_cancel w₂' w₂
  have hfin : 2 * (n - k) =
      Module.finrank ℝ ((Fin n → ℝ) × (Fin n → ℝ)) -
        Module.finrank ℝ ((Fin k → ℝ) × (Fin k → ℝ)) := by
    simp only [Module.finrank_prod, Module.finrank_fin_fun]
    have hk := S.hk; omega
  rw [hpre, hfin]
  exact Manifold.isEmbeddedSubmanifold_preimage_regularValue (r := (1 : ℕ∞ω)) le_rfl hΦ_smooth
    BoundarylessManifold.isInteriorPoint hreg_val (by
      simp only [Module.finrank_prod, Module.finrank_fin_fun]; have hk := S.hk; omega)

end Papers.arxiv_2410_08653
