module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Broderius, Alastair Fletcher, "An
   analogue of Green's Functions for Quasiregular Maps", arXiv:2408.11256v1,
   https://arxiv.org/abs/2408.11256v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11256.ConnectivityDichotomy

import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Compactification.OnePoint.Sphere
import TauCeti.Analysis.Complex.Conformal.Biholomorph
import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
import TauCeti.Analysis.Convex.SimplyConnected

/-!
# Spherical Superlevel Domains and Riemann–Hurwitz Connectivity Formula

Develops the spherical superlevel domains $U_{K,\theta,c}(t) \cup \{\infty\} \subseteq
\mathbb{C}_\infty$, proves that any equipotential Jordan curve $E_{K,\theta,c}(t)$ bounds a
simply connected spherical superlevel domain, establishes local power degrees along iterates
$H_{K,\theta,c}^m$ when $0$ is non-periodic, and derives the unified Riemann–Hurwitz connectivity
identity used in Lemmas 4.5–4.6 (`\label{lem:mandel}`, `\label{lem:notmandel}`) of Broderius and
Fletcher, *An analogue of Green's functions for quasiregular maps* (`arXiv:2408.11256`), under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2408_11256

open Set Filter Topology Metric OnePoint TauCeti
open scoped BigOperators

/-! ### 1. Spherical Superlevel Domains $U_{K,\theta,c}(t) \cup \{\infty\}$ -/

/-- The spherical superlevel domain $U_{K,\theta,c}(t) \cup \{\infty\} \subseteq \mathbb{C}_\infty$
(`BF_greens.tex` line 570). -/
@[expose] noncomputable def sphericalSuperlevelSet (K θ : ℝ) (c : ℂ) (t : ℝ) : Set (OnePoint ℂ) :=
  OnePoint.some '' superlevelSet K θ c t ∪ {∞}

lemma sphericalSuperlevelSet_def (K θ : ℝ) (c : ℂ) (t : ℝ) :
    sphericalSuperlevelSet K θ c t = OnePoint.some '' superlevelSet K θ c t ∪ {∞} := rfl

@[simp] lemma mem_sphericalSuperlevelSet_coe_iff {K θ : ℝ} {c : ℂ} {t : ℝ} {z : ℂ} :
    (z : OnePoint ℂ) ∈ sphericalSuperlevelSet K θ c t ↔ z ∈ superlevelSet K θ c t := by
  simp [sphericalSuperlevelSet]

@[simp] lemma infty_mem_sphericalSuperlevelSet (K θ : ℝ) (c : ℂ) (t : ℝ) :
    (∞ : OnePoint ℂ) ∈ sphericalSuperlevelSet K θ c t :=
  Or.inr rfl

lemma compl_sphericalSuperlevelSet_eq (K θ : ℝ) (c : ℂ) (t : ℝ) :
    (sphericalSuperlevelSet K θ c t)ᶜ = OnePoint.some '' (superlevelSet K θ c t)ᶜ := by
  ext x; induction x using OnePoint.rec <;> simp [sphericalSuperlevelSet]

/-- The spherical superlevel domain $U_{K,\theta,c}(t) \cup \{\infty\}$ is open in
$\mathbb{C}_\infty$. -/
theorem isOpen_sphericalSuperlevelSet {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) (t : ℝ) :
    IsOpen (sphericalSuperlevelSet K θ c t) := by
  rw [← isClosed_compl_iff, compl_sphericalSuperlevelSet_eq]
  obtain ⟨R, hR_pos, hR_sub⟩ := exists_radius_subset_superlevelSet hK θ c t
  have hsub_ball : (superlevelSet K θ c t)ᶜ ⊆ Metric.closedBall (0 : ℂ) R := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt
    exact hz (hR_sub hgt)
  have hcomp : IsCompact (superlevelSet K θ c t)ᶜ :=
    (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset
      (isOpen_superlevelSet hK θ c t).isClosed_compl hsub_ball
  exact (hcomp.image OnePoint.continuous_coe).isClosed

/-- For every $t > 0$, $U_{K,\theta,c}(t) \cup \{\infty\}$ is connected in $\mathbb{C}_\infty$. -/
theorem isConnected_sphericalSuperlevelSet {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) {t : ℝ}
    (ht : 0 < t) : IsConnected (sphericalSuperlevelSet K θ c t) := by
  have hU_conn : IsConnected (OnePoint.some '' superlevelSet K θ c t) :=
    (isConnected_superlevelSet hK θ c ht).image _ OnePoint.continuous_coe.continuousOn
  have hsub : OnePoint.some '' superlevelSet K θ c t ⊆ sphericalSuperlevelSet K θ c t :=
    subset_union_left
  have hcl : sphericalSuperlevelSet K θ c t ⊆
      closure (OnePoint.some '' superlevelSet K θ c t) := by
    rintro x (hx | rfl)
    · exact subset_closure hx
    · rw [_root_.mem_closure_iff]
      intro V hV_open hinf_V
      have hV_nhds : V ∈ 𝓝 (∞ : OnePoint ℂ) := hV_open.mem_nhds hinf_V
      rw [OnePoint.nhds_infty_eq, Filter.mem_sup] at hV_nhds
      have h1 := Filter.mem_map.mp hV_nhds.1
      rw [coclosedCompact_eq_cocompact, Filter.mem_cocompact] at h1
      obtain ⟨K_c, hKc_comp, hKc_sub⟩ := h1
      obtain ⟨R_c, hRc⟩ := hKc_comp.isBounded.subset_closedBall 0
      obtain ⟨R_t, hRt_pos, hRt_sub⟩ := exists_radius_subset_superlevelSet hK θ c t
      let R_big : ℝ := max (max R_c R_t) 0 + 1
      let z_big : ℂ := ((R_big : ℝ) : ℂ)
      have hz_norm : ‖z_big‖ = R_big := by
        dsimp [z_big]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hz_V : (z_big : OnePoint ℂ) ∈ V := by
        apply hKc_sub; intro hzK
        have hle := hRc hzK; rw [Metric.mem_closedBall, dist_zero_right, hz_norm] at hle
        dsimp [R_big] at hle; linarith [le_max_left R_c R_t, le_max_left (max R_c R_t) 0]
      have hz_U : z_big ∈ superlevelSet K θ c t := hRt_sub (by
        change R_t < ‖z_big‖; rw [hz_norm]; dsimp [R_big]
        linarith [le_max_right R_c R_t, le_max_left (max R_c R_t) 0])
      exact ⟨(z_big : OnePoint ℂ), hz_V, ⟨z_big, hz_U, rfl⟩⟩
  exact hU_conn.subset_closure hsub hcl

/-- When $E_{K,\theta,c}(t)$ is a Jordan curve, $U_{K,\theta,c}(t) = \mathrm{jordanOutside}\
E_{K,\theta,c}(t)$. -/
theorem superlevelSet_eq_jordanOutside_of_isJordanCurve {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ)
    {t : ℝ} (ht : 0 < t) (hE : IsJordanCurve (equipotentialSet K θ c t)) :
    superlevelSet K θ c t = jordanOutside (equipotentialSet K θ c t) := by
  let C : Set ℂ := equipotentialSet K θ c t
  let U : Set ℂ := superlevelSet K θ c t
  have hU_open : IsOpen U := isOpen_superlevelSet hK θ c t
  have hU_disj : Disjoint U C := disjoint_left.mpr fun z hzU hzC ↦ by
    change t < qrGreen K θ c z at hzU
    change qrGreen K θ c z = t at hzC
    linarith
  have hfrU : frontier U = C := frontier_superlevelSet_eq hK θ c ht
  have hconn_sub : ∀ S : Set ℂ, IsConnected S → Disjoint S C → (S ∩ U).Nonempty → S ⊆ U := by
    intro S hS hSC ⟨z₀, hz₀S, hz₀U⟩
    have hdisj_fr : Disjoint S (frontier U) := hfrU ▸ hSC
    have hS_decomp : S ⊆ U ∪ interior Uᶜ := fun x hxS ↦ by
      by_cases hxU : x ∈ U
      · exact Or.inl hxU
      · refine Or.inr ?_
        have hx_cl : x ∈ closure Uᶜ := subset_closure hxU
        have hx_not_fr : x ∉ frontier U := disjoint_left.mp hdisj_fr hxS
        rw [frontier_eq_closure_inter_closure, mem_inter_iff, not_and] at hx_not_fr
        have hx_not_clU : x ∉ closure U := fun h ↦ hx_not_fr h hx_cl
        rw [← compl_compl U, interior_compl, mem_compl_iff]
        intro hcl; rw [compl_compl] at hcl; exact hx_not_clU hcl
    by_contra hnot_sub
    obtain ⟨w, hwS, hw_notU⟩ := not_subset.mp hnot_sub
    have hw_int : w ∈ interior Uᶜ := (hS_decomp hwS).resolve_left hw_notU
    obtain ⟨y, _, hyU, hy_int⟩ := hS.isPreconnected U (interior Uᶜ) hU_open isOpen_interior
      hS_decomp ⟨z₀, hz₀S, hz₀U⟩ ⟨w, hwS, hw_int⟩
    exact interior_subset hy_int hyU
  obtain ⟨R_t, hR_t_pos, hR_sub⟩ := exists_radius_subset_superlevelSet hK θ c t
  obtain ⟨R_out, hR_out⟩ := hE.isCompact_filledHull.isBounded.subset_closedBall 0
  let R_big : ℝ := max (max R_t R_out) 0 + 1
  let z_big : ℂ := ((R_big : ℝ) : ℂ)
  have hz_big_norm : ‖z_big‖ = R_big := by
    simp [z_big, abs_of_pos (by positivity : 0 < R_big)]
  have hz_big_U : z_big ∈ U := hR_sub (by
    change R_t < ‖z_big‖; rw [hz_big_norm]; dsimp [R_big]
    linarith [le_max_left R_t R_out, le_max_left (max R_t R_out) 0])
  have hz_big_out : z_big ∈ jordanOutside C := by
    rw [TauCeti.jordanOutside_def, mem_compl_iff]; intro hmem
    have hle := hR_out hmem; rw [Metric.mem_closedBall, dist_zero_right, hz_big_norm] at hle
    linarith [le_max_right R_t R_out, le_max_left (max R_t R_out) 0]
  have hout_sub : jordanOutside C ⊆ U :=
    hconn_sub (jordanOutside C) hE.isConnected_jordanOutside
      (TauCeti.disjoint_self_jordanOutside C).symm ⟨z_big, hz_big_out, hz_big_U⟩
  refine Subset.antisymm (fun z hzU ↦ ?_) hout_sub
  have hz_compl : z ∈ Cᶜ := disjoint_left.mp hU_disj hzU
  rw [← TauCeti.jordanInside_union_jordanOutside] at hz_compl
  rcases hz_compl with hz_in | hz_out
  · exfalso
    have hdisj_in : Disjoint (jordanInside C) C := disjoint_left.mpr fun w hwIn hwC ↦ by
      have hw_u : w ∈ jordanInside C ∪ jordanOutside C := Or.inl hwIn
      rw [TauCeti.jordanInside_union_jordanOutside] at hw_u; exact hw_u hwC
    have hin_sub : jordanInside C ⊆ U :=
      hconn_sub (jordanInside C) hE.isConnected_jordanInside hdisj_in ⟨z, hz_in, hzU⟩
    have h_ge_t : ∀ x : ℂ, t ≤ qrGreen K θ c x := by
      intro x; by_contra hlt_x; push Not at hlt_x
      have hx_notU : x ∉ U := fun h ↦ by change t < qrGreen K θ c x at h; linarith
      have hxC : x ∈ C := by
        by_contra hx_notC
        have hx_c : x ∈ jordanInside C ∪ jordanOutside C := by
          rw [TauCeti.jordanInside_union_jordanOutside]; exact hx_notC
        exact hx_notU (hx_c.elim (fun h ↦ hin_sub h) (fun h ↦ hout_sub h))
      change qrGreen K θ c x = t at hxC; linarith
    obtain ⟨z_min, _, hz_min⟩ := (isCompact_closedBall (0 : ℂ) R_t).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self hR_t_pos.le⟩ (continuous_qrGreen hK θ c).continuousOn
    obtain ⟨heC⟩ := TauCeti.isJordanCurve_iff.mp hE
    let c₀ : ℂ := (heC.symm 1).1
    have hc₀C : c₀ ∈ C := (heC.symm 1).2
    have hmin_le_t : qrGreen K θ c z_min ≤ t := by
      have hc₀_ball : c₀ ∈ Metric.closedBall (0 : ℂ) R_t := by
        rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt; push Not at hgt
        have hc₀U : t < qrGreen K θ c c₀ := hR_sub hgt
        change qrGreen K θ c c₀ = t at hc₀C; linarith
      have hle := hz_min hc₀_ball
      change qrGreen K θ c z_min ≤ qrGreen K θ c c₀ at hle
      change qrGreen K θ c c₀ = t at hc₀C; linarith
    have hglobal_min : ∀ x : ℂ, qrGreen K θ c z_min ≤ qrGreen K θ c x := fun x ↦ by
      by_cases hx_ball : x ∈ Metric.closedBall (0 : ℂ) R_t
      · exact hz_min hx_ball
      · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx_ball
        have hxU : t < qrGreen K θ c x := hR_sub hx_ball; linarith
    obtain ⟨w_min, hw_min⟩ : ∃ w : ℂ, qrQuad K θ c w = z_min := by
      let u : ℂ := if z_min - c = 0 then 0 else Complex.exp (Complex.log (z_min - c) / 2)
      refine ⟨(stretchHomeomorph (zero_lt_one.trans hK) θ).symm u, ?_⟩
      rw [qrQuad_apply, quadPoly_apply, stretchHomeomorph_symm_apply,
        stretchMap_stretchMap_inv (zero_lt_one.trans hK).ne']
      by_cases hzc : z_min - c = 0
      · simp [u, sub_eq_zero.mp hzc]
      · simp only [u, hzc, ite_false]
        rw [← Complex.exp_nat_mul]
        have h2 : (2 : ℕ) * (Complex.log (z_min - c) / 2) = Complex.log (z_min - c) := by
          push_cast; ring
        rw [h2, Complex.exp_log hzc, sub_add_cancel]
    have hG_half : qrGreen K θ c z_min = 2 * qrGreen K θ c w_min := by
      rw [← hw_min, qrGreen_qrQuad hK θ c]
    have hmin_ge_t : t ≤ qrGreen K θ c z_min := h_ge_t z_min
    have hmin_le_w : qrGreen K θ c z_min ≤ qrGreen K θ c w_min := hglobal_min w_min
    linarith
  · exact hz_out

/-- When $E_{K,\theta,c}(t)$ is a Jordan curve, $U_{K,\theta,c}(t) \cup \{\infty\}$ is a
finite-Jordan-boundary domain of connectivity $1$. -/
theorem isFiniteJordanDomain_sphericalSuperlevelSet_of_isJordanCurve {K : ℝ} (hK : 1 < K) (θ : ℝ)
    (c : ℂ) {t : ℝ} (ht : 0 < t) (hE : IsJordanCurve (equipotentialSet K θ c t)) :
    Topology.IsFiniteJordanDomain (sphericalSuperlevelSet K θ c t) 1 := by
  have heq : sphericalSuperlevelSet K θ c t =
      (OnePoint.some '' filledHull (equipotentialSet K θ c t))ᶜ := by
    rw [← compl_compl (sphericalSuperlevelSet K θ c t), compl_sphericalSuperlevelSet_eq,
      superlevelSet_eq_jordanOutside_of_isJordanCurve hK θ c ht hE]
    congr 2; ext z; simp [TauCeti.jordanOutside_def]
  rw [heq]; exact Topology.isFiniteJordanDomain_compl_image_filledHull hE

/-- When $E_{K,\theta,c}(t)$ is a Jordan curve, $U_{K,\theta,c}(t) \cup \{\infty\}$ is simply
connected. -/
theorem simplyConnectedSpace_sphericalSuperlevelSet_of_isJordanCurve {K : ℝ} (hK : 1 < K) (θ : ℝ)
    (c : ℂ) {t : ℝ} (ht : 0 < t) (hE : IsJordanCurve (equipotentialSet K θ c t)) :
    SimplyConnectedSpace ↥(sphericalSuperlevelSet K θ c t) := by
  obtain ⟨e, _, _, he_cl⟩ := hE.exists_homeomorph_image_sphere
  let B_open : Set ℂ := Metric.ball (0 : ℂ) 1
  have hB_sc : SimplyConnectedSpace ↥B_open :=
    (convex_ball (0 : ℂ) 1).isSimplyConnected ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hU_eq : superlevelSet K θ c t = e '' (Metric.closedBall (0 : ℂ) 1)ᶜ := by
    rw [superlevelSet_eq_jordanOutside_of_isJordanCurve hK θ c ht hE,
      TauCeti.jordanOutside_def, ← he_cl, Set.image_compl_eq e.bijective]
  let g_raw : ℂ → OnePoint ℂ := fun z ↦ if z = 0 then ∞ else OnePoint.some (e z⁻¹)
  have hg_mem : ∀ z : ↥B_open, g_raw z.1 ∈ sphericalSuperlevelSet K θ c t := fun z ↦ by
    by_cases hz0 : z.1 = 0
    · simp [g_raw, hz0]
    · simp only [g_raw, hz0, ite_false, mem_sphericalSuperlevelSet_coe_iff, hU_eq]
      refine ⟨z.1⁻¹, ?_, rfl⟩
      rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, norm_inv, not_le]
      have hzB : ‖z.1‖ < 1 := by
        have h2 := z.2
        rw [Metric.mem_ball, dist_zero_right] at h2
        exact h2
      exact (one_lt_inv₀ (norm_pos_iff.mpr hz0)).mpr hzB
  have : DecidableEq (OnePoint ℂ) := Classical.decEq (OnePoint ℂ)
  let uncoe : OnePoint ℂ → ℂ := fun x ↦
    if h : x = ∞ then 0 else Classical.choose (OnePoint.ne_infty_iff_exists.mp h)
  have huncoe_coe : ∀ z : ℂ, uncoe (OnePoint.some z) = z := fun z ↦ by
    simp only [uncoe, OnePoint.coe_ne_infty, dite_false]
    exact OnePoint.coe_injective
      (Classical.choose_spec (OnePoint.ne_infty_iff_exists.mp (OnePoint.coe_ne_infty z)))
  let h_raw : OnePoint ℂ → ℂ := fun x ↦ if x = ∞ then 0 else (e.symm (uncoe x))⁻¹
  have hh_infty : h_raw ∞ = 0 := by simp [h_raw]
  have hh_coe : ∀ w : ℂ, h_raw (OnePoint.some w) = (e.symm w)⁻¹ := fun w ↦ by
    simp [h_raw, huncoe_coe]
  have hh_mem : ∀ x : ↥(sphericalSuperlevelSet K θ c t), h_raw x.1 ∈ B_open := fun x ↦ by
    rcases x with ⟨x', hx'⟩
    induction x' using OnePoint.rec with
    | infty => rw [hh_infty]; exact Metric.mem_ball_self zero_lt_one
    | coe w =>
      rw [mem_sphericalSuperlevelSet_coe_iff, hU_eq] at hx'
      obtain ⟨u, hu, rfl⟩ := hx'
      rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hu
      have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      change h_raw (OnePoint.some (e u)) ∈ Metric.ball (0 : ℂ) 1
      rw [hh_coe, e.symm_apply_apply, Metric.mem_ball, dist_zero_right, norm_inv]
      exact inv_lt_one_of_one_lt₀ hu
  have hleft : ∀ z : ↥B_open,
      (⟨h_raw (g_raw z.1), hh_mem ⟨g_raw z.1, hg_mem z⟩⟩ : ↥B_open) = z := by
    rintro ⟨z, hz⟩; ext
    by_cases hz0 : z = 0
    · subst hz0; simp [g_raw, hh_infty]
    · simp [g_raw, hh_coe, hz0]
  have hright : ∀ x : ↥(sphericalSuperlevelSet K θ c t),
      (⟨g_raw (h_raw x.1), hg_mem ⟨h_raw x.1, hh_mem x⟩⟩ :
        ↥(sphericalSuperlevelSet K θ c t)) = x := by
    rintro ⟨x', hx'⟩; ext
    induction x' using OnePoint.rec with
    | infty => simp [g_raw, hh_infty]
    | coe w =>
      rw [mem_sphericalSuperlevelSet_coe_iff, hU_eq] at hx'
      obtain ⟨u, hu, rfl⟩ := hx'
      rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hu
      have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      simp [g_raw, hh_coe, inv_ne_zero hu0]
  have hg_cont : Continuous g_raw := by
    rw [continuous_iff_continuousAt]; intro z
    by_cases hz0 : z = 0
    · subst hz0
      have hg0 : g_raw 0 = ∞ := by simp [g_raw]
      rw [ContinuousAt, hg0, OnePoint.nhds_infty_eq, Filter.tendsto_iff_forall_eventually_mem]
      intro S hS; rw [Filter.mem_sup] at hS
      have h1 := Filter.mem_map.mp hS.1
      rw [coclosedCompact_eq_cocompact, Filter.mem_cocompact] at h1
      obtain ⟨K_c, hKc_comp, hKc_sub⟩ := h1
      obtain ⟨R_c, hRc⟩ := (hKc_comp.image e.symm.continuous).isBounded.subset_closedBall 0
      let δ : ℝ := (max R_c 0 + 1)⁻¹
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by positivity : 0 < δ)] with w hw
      by_cases hw0 : w = 0
      · simp only [g_raw, hw0, ite_true]; exact hS.2
      · simp only [g_raw, hw0, ite_false]
        apply hKc_sub; intro hmem
        have hle := hRc ⟨e w⁻¹, hmem, e.symm_apply_apply w⁻¹⟩
        rw [Metric.mem_closedBall, dist_zero_right, norm_inv] at hle
        rw [Metric.mem_ball, dist_zero_right] at hw
        have hinv_gt : max R_c 0 + 1 < ‖w‖⁻¹ := by
          rw [lt_inv_comm₀ (by positivity) (norm_pos_iff.mpr hw0)]
          exact hw
        linarith [le_max_left R_c 0]
    · have hev : g_raw =ᶠ[𝓝 z] fun w : ℂ ↦ OnePoint.some (e w⁻¹) := by
        filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
        simp [g_raw, hw]
      refine ContinuousAt.congr_of_eventuallyEq ?_ hev
      exact OnePoint.continuous_coe.continuousAt.comp
        (e.continuous.continuousAt.comp (continuousAt_inv₀ hz0))
  have hh_cont : Continuous (fun x : ↥(sphericalSuperlevelSet K θ c t) ↦ h_raw x.1) := by
    rw [continuous_iff_continuousAt]; rintro ⟨x', hx'⟩
    induction x' using OnePoint.rec with
    | infty =>
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      let K_c : Set ℂ := e '' Metric.closedBall (0 : ℂ) ε⁻¹
      have hKc_comp : IsCompact K_c := (isCompact_closedBall 0 ε⁻¹).image e.continuous
      let V : Set (OnePoint ℂ) := ({∞} ∪ OnePoint.some '' K_cᶜ)
      have hV_open : IsOpen V := by
        rw [← isClosed_compl_iff]
        have hcompl : Vᶜ = OnePoint.some '' K_c := by
          ext y; induction y using OnePoint.rec <;> simp [V]
        rw [hcompl]; exact (hKc_comp.image OnePoint.continuous_coe).isClosed
      filter_upwards [continuousAt_subtype_val.preimage_mem_nhds
        (hV_open.mem_nhds (by simp [V]))] with y hy
      rcases y with ⟨y', hy'⟩
      induction y' using OnePoint.rec with
      | infty => simp [hh_infty, hε]
      | coe w =>
        have hw_not_Kc : w ∉ K_c := by simpa [V] using hy
        have hw_gt : ε⁻¹ < ‖e.symm w‖ := by
          by_contra hle; push Not at hle
          exact hw_not_Kc ⟨e.symm w, by simpa [dist_zero_right] using hle, e.apply_symm_apply w⟩
        have hw_pos : 0 < ‖e.symm w‖ := lt_trans (inv_pos.mpr hε) hw_gt
        change dist (h_raw (OnePoint.some w)) (h_raw ∞) < ε
        rw [hh_infty, hh_coe, dist_zero_right, norm_inv]
        exact (inv_lt_comm₀ hε hw_pos).mp hw_gt
    | coe w =>
      rw [mem_sphericalSuperlevelSet_coe_iff, hU_eq] at hx'
      obtain ⟨u, hu, rfl⟩ := hx'
      rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hu
      have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      let f_inv : ℂ → ℂ := fun z ↦ (e.symm z)⁻¹
      let pt : ↥(sphericalSuperlevelSet K θ c t) := ⟨OnePoint.some (e u), by simp [hU_eq, hu]⟩
      have hf_cont : ContinuousAt f_inv (uncoe pt.1) := by
        change ContinuousAt f_inv (uncoe (OnePoint.some (e u)))
        rw [huncoe_coe]
        exact (continuousAt_inv₀ (by rw [e.symm_apply_apply]; exact hu0)).comp
          e.symm.continuous.continuousAt
      have hev : (fun y : ↥(sphericalSuperlevelSet K θ c t) ↦ h_raw y.1) =ᶠ[𝓝 pt]
          fun y ↦ f_inv (uncoe y.1) := by
        filter_upwards [(continuousAt_subtype_val (x := pt)).preimage_mem_nhds
          (OnePoint.isOpen_range_coe.mem_nhds ⟨e u, rfl⟩)] with y hy
        rcases hy with ⟨z, hz⟩
        have hy_eq : y.1 = OnePoint.some z := hz.symm
        simp [hh_coe, f_inv, huncoe_coe, hy_eq]
      refine ContinuousAt.congr_of_eventuallyEq ?_ hev
      have hrec_cont : ContinuousAt uncoe pt.1 := by
        change ContinuousAt uncoe (OnePoint.some (e u))
        rw [ContinuousAt, ← OnePoint.isOpenEmbedding_coe.map_nhds_eq (e u), Filter.tendsto_map'_iff]
        exact continuousAt_id.congr (Filter.EventuallyEq.of_eq (funext fun z ↦ (huncoe_coe z).symm))
      have hsub_cont : ContinuousAt (Subtype.val : ↥(sphericalSuperlevelSet K θ c t) → OnePoint ℂ)
          pt := continuousAt_subtype_val
      exact ContinuousAt.comp (g := f_inv) (f := uncoe ∘ Subtype.val)
        hf_cont (hrec_cont.comp hsub_cont)
  let hD_homeo : ↥B_open ≃ₜ ↥(sphericalSuperlevelSet K θ c t) :=
    { toFun := fun z ↦ ⟨g_raw z.1, hg_mem z⟩,
      invFun := fun x ↦ ⟨h_raw x.1, hh_mem x⟩,
      left_inv := hleft, right_inv := hright,
      continuous_toFun := continuous_induced_rng.mpr (hg_cont.comp continuous_subtype_val),
      continuous_invFun := continuous_induced_rng.mpr hh_cont }
  exact hD_homeo.symm.toHomotopyEquiv.simplyConnectedSpace

/-! ### 2. Local Power Degrees Along Iterates and Unified Riemann–Hurwitz Formula -/

private lemma isLocalPowerAt_comp_openPartialHomeomorph' {W X Y : Type*}
    [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {e : ℕ} (χ' : OpenPartialHomeomorph W X) {w : W}
    (hw : w ∈ χ'.source) (hf : IsLocalPowerAt f (χ' w) e) :
    IsLocalPowerAt (f ∘ χ') w e := by
  rw [isLocalPowerAt_iff] at hf ⊢
  obtain ⟨φ, ψ, hxφ, hmaps, hφx, hψfx, hpow⟩ := hf
  refine ⟨χ'.trans φ, ψ, ⟨hw, hxφ⟩, fun _ ⟨_, hw'φ⟩ ↦ hmaps hw'φ, ?_, hψfx, ?_⟩
  · simp [OpenPartialHomeomorph.trans_apply, hφx]
  · intro u hu
    have hu_mem : u ∈ φ.target ∩ φ.symm ⁻¹' χ'.target := hu
    change ψ (f (χ' (χ'.symm (φ.symm u)))) = u ^ e
    rw [χ'.right_inv hu_mem.2]
    exact hpow u hu_mem.1

private lemma isLocalPowerAt_of_openPartialHomeomorph_comp' {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X → Y} {x : X} {e : ℕ} (hf : IsLocalPowerAt f x e)
    (χ : OpenPartialHomeomorph Y Z) (hy : f x ∈ χ.source) :
    IsLocalPowerAt (χ ∘ f) x e := by
  have he_ne : e ≠ 0 := IsLocalPowerAt.ne_zero hf
  rw [isLocalPowerAt_iff] at hf ⊢
  obtain ⟨φ, ψ, hxφ, hmaps, hφx, hψfx, hpow⟩ := hf
  have hf_eq : ∀ z ∈ φ.source, f z = ψ.symm ((φ z) ^ e) := fun z hz ↦ by
    have h1 := hpow (φ z) (φ.map_source hz)
    rw [φ.left_inv hz] at h1
    exact (ψ.left_inv (hmaps hz)).symm.trans (congrArg ψ.symm h1)
  let S_u : Set ℂ := {u : ℂ | u ^ e ∈ ψ.target ∩ ψ.symm ⁻¹' χ.source}
  have hopen_u : IsOpen S_u :=
    (ψ.symm.isOpen_inter_preimage χ.open_source).preimage (continuous_pow e)
  have h0_u : (0 : ℂ) ∈ S_u := by
    have he0 : 1 ≤ e := Nat.pos_of_ne_zero he_ne
    change (0 : ℂ) ^ e ∈ ψ.target ∩ ψ.symm ⁻¹' χ.source
    rw [zero_pow (Nat.ne_of_gt he0)]
    have hψ0 : (0 : ℂ) ∈ ψ.target := by rw [← hψfx]; exact ψ.map_source (hmaps hxφ)
    refine ⟨hψ0, ?_⟩
    change ψ.symm 0 ∈ χ.source
    rw [← hψfx, ψ.left_inv (hmaps hxφ)]
    exact hy
  let φ' : OpenPartialHomeomorph X ℂ :=
    { toFun := φ, invFun := φ.symm,
      source := φ.source ∩ φ ⁻¹' S_u,
      target := φ.target ∩ S_u,
      map_source' := fun z hz ↦ ⟨φ.map_source hz.1, hz.2⟩,
      map_target' := fun u hu ↦ ⟨φ.map_target hu.1, by
        change φ (φ.symm u) ∈ S_u; rw [φ.right_inv hu.1]; exact hu.2⟩,
      left_inv' := fun z hz ↦ φ.left_inv hz.1,
      right_inv' := fun u hu ↦ φ.right_inv hu.1,
      open_source := φ.isOpen_inter_preimage hopen_u,
      open_target := φ.open_target.inter hopen_u,
      continuousOn_toFun := φ.continuousOn.mono inter_subset_left,
      continuousOn_invFun := φ.continuousOn_symm.mono inter_subset_left }
  let ψ' : OpenPartialHomeomorph Z ℂ := χ.symm.trans ψ
  refine ⟨φ', ψ', ⟨hxφ, by simpa [φ', hφx] using h0_u⟩, fun z hz ↦ ?_, ?_, ?_, ?_⟩
  · have hz_u : (φ z) ^ e ∈ ψ.target ∩ ψ.symm ⁻¹' χ.source := hz.2
    have hfz_eq : f z = ψ.symm ((φ z) ^ e) := hf_eq z hz.1
    refine ⟨?_, ?_⟩
    · change χ (f z) ∈ χ.target
      rw [hfz_eq]
      exact χ.map_source hz_u.2
    · change χ.symm (χ (f z)) ∈ ψ.source
      rw [hfz_eq, χ.left_inv hz_u.2]
      exact ψ.map_target hz_u.1
  · simp [φ', hφx]
  · simp [ψ', OpenPartialHomeomorph.trans_apply, χ.left_inv hy, hψfx]
  · intro u hu
    obtain ⟨hu1, hu2⟩ := hu
    have hφu : φ.symm u ∈ φ.source := φ.map_target hu1
    have h1 := hpow u hu1
    have hf_u : f (φ.symm u) = ψ.symm (u ^ e) := by
      rw [← h1]; exact (ψ.left_inv (hmaps hφu)).symm
    change ψ (χ.symm (χ (f (φ.symm u)))) = u ^ e
    rw [hf_u, χ.left_inv hu2.2, ψ.right_inv hu2.1]

/-- Local power structure of `qrQuad K θ c` at every point of $\mathbb{C}$: degree $2$ at $0$ and
degree $1$ away from $0$. -/
theorem isLocalPowerAt_qrQuad_all {K : ℝ} (hK : 1 < K) (θ : ℝ) (c z : ℂ) :
    IsLocalPowerAt (qrQuad K θ c) z (if z = 0 then 2 else 1) := by
  by_cases hz : z = 0
  · subst hz; simp only [ite_true]
    rw [isLocalPowerAt_iff]
    refine ⟨(stretchHomeomorph (zero_lt_one.trans hK) θ).toOpenPartialHomeomorph,
      (Homeomorph.subRight c).toOpenPartialHomeomorph, trivial, fun _ _ ↦ trivial, ?_, ?_, ?_⟩
    · simp [stretchMap_apply]
    · simp [qrQuad_apply, quadPoly_apply, stretchMap_apply]
    · intro u _
      simp only [Homeomorph.toOpenPartialHomeomorph_apply,
        Homeomorph.toOpenPartialHomeomorph_symm_apply, Homeomorph.subRight_apply, qrQuad_apply,
        quadPoly_apply, stretchHomeomorph_symm_apply,
        stretchMap_stretchMap_inv (zero_lt_one.trans hK).ne', add_sub_cancel_right]
  · simp only [hz, ite_false]
    let u₀ : ℂ := stretchHomeomorph (zero_lt_one.trans hK) θ z
    have hu₀ : u₀ ≠ 0 := fun h0 ↦ hz <|
      (stretchHomeomorph (zero_lt_one.trans hK) θ).injective
        (by simpa [u₀, stretchMap_apply] using h0)
    let U : Set ℂ := {w : ℂ | 0 < (w / u₀).re}
    have hU_open : IsOpen U :=
      isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_id.div_const u₀))
    have hU_inj : InjOn (fun w : ℂ ↦ w ^ 2 + c) U := fun w₁ hw₁ w₂ hw₂ heq ↦ by
      have hsq : w₁ ^ 2 = w₂ ^ 2 := by linear_combination heq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h2
      · exact h1
      · exfalso
        have h1 : 0 < (w₁ / u₀).re := hw₁
        have h2' : 0 < (w₂ / u₀).re := hw₂
        rw [h2, neg_div, Complex.neg_re] at h1; linarith
    have hdiff : DifferentiableOn ℂ (fun w : ℂ ↦ w ^ 2 + c) U :=
      ((differentiable_pow 2).add_const c).differentiableOn
    have huU : u₀ ∈ U := by change 0 < (u₀ / u₀).re; simp [div_self hu₀]
    let ew : OpenPartialHomeomorph ℂ ℂ := hdiff.toOpenPartialHomeomorph hU_open hU_inj
    have hew_src : u₀ ∈ ew.source := by
      rw [hdiff.toOpenPartialHomeomorph_source hU_open hU_inj]; exact huU
    let φ₀ : OpenPartialHomeomorph ℂ ℂ :=
      (stretchHomeomorph (zero_lt_one.trans hK) θ).transOpenPartialHomeomorph ew
    let ψ : OpenPartialHomeomorph ℂ ℂ :=
      (Homeomorph.subRight (qrQuad K θ c z)).toOpenPartialHomeomorph
    rw [isLocalPowerAt_iff]
    refine ⟨φ₀.trans ψ, ψ, ⟨hew_src, trivial⟩, fun _ _ ↦ trivial, ?_, by simp [ψ], ?_⟩
    · have hφ₀z : φ₀ z = qrQuad K θ c z := by
        change ew u₀ = qrQuad K θ c z
        rw [hdiff.toOpenPartialHomeomorph_apply hU_open hU_inj]
        rfl
      simp [OpenPartialHomeomorph.trans_apply, ψ, hφ₀z]
    · intro v hv
      have hvt : v + qrQuad K θ c z ∈ ew.target := hv.2
      have hew_eq : ew (ew.symm (v + qrQuad K θ c z)) =
          (ew.symm (v + qrQuad K θ c z)) ^ 2 + c :=
        hdiff.toOpenPartialHomeomorph_apply hU_open hU_inj (ew.symm (v + qrQuad K θ c z))
      have hright : ew (ew.symm (v + qrQuad K θ c z)) = v + qrQuad K θ c z := ew.right_inv hvt
      change qrQuad K θ c ((stretchHomeomorph (zero_lt_one.trans hK) θ).symm
        (ew.symm (v + qrQuad K θ c z))) - qrQuad K θ c z = v ^ 1
      rw [qrQuad_apply, quadPoly_apply, stretchHomeomorph_symm_apply,
        stretchMap_stretchMap_inv (zero_lt_one.trans hK).ne', ← hew_eq, hright,
        add_sub_cancel_right, pow_one]

/-- Composition of two `IsLocalPowerAt` maps with exponents `1` and `e` (or `e` and `1`) has
exponent `e`. -/
private lemma isLocalPowerAt_comp_one {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : X → Y} {g : Y → Z} {x : X} {e : ℕ}
    (hf : IsLocalPowerAt f x 1) (hg : IsLocalPowerAt g (f x) e) :
    IsLocalPowerAt (g ∘ f) x e := by
  rw [isLocalPowerAt_iff] at hf
  obtain ⟨φ, ψ, hxφ, hmaps, hφx, hψfx, hpow⟩ := hf
  have hmodel : ∀ z ∈ φ.source, ψ (f z) = φ z := fun z hz ↦ by
    have h1 := hpow (φ z) (φ.map_source hz); rwa [φ.left_inv hz, pow_one] at h1
  let χ : OpenPartialHomeomorph X Y :=
    { toFun := f, invFun := fun y ↦ φ.symm (ψ y), source := φ.source,
      target := ψ.source ∩ ψ ⁻¹' φ.target,
      map_source' := fun z hz ↦ ⟨hmaps hz, by
        change ψ (f z) ∈ φ.target; rw [hmodel z hz]; exact φ.map_source hz⟩,
      map_target' := fun _ hy ↦ φ.map_target hy.2,
      left_inv' := fun z hz ↦ by rw [hmodel z hz, φ.left_inv hz],
      right_inv' := fun y hy ↦ by
        have hsrc : φ.symm (ψ y) ∈ φ.source := φ.map_target hy.2
        apply ψ.injOn (hmaps hsrc) hy.1
        rw [hmodel _ hsrc, φ.right_inv hy.2],
      open_source := φ.open_source,
      open_target := ψ.isOpen_inter_preimage φ.open_target,
      continuousOn_toFun := fun z hz ↦ by
        have hc := (ψ.continuousAt_symm (ψ.map_source (hmaps hz))).comp_of_eq
          (φ.continuousAt hz) (hmodel z hz).symm
        have heq : f =ᶠ[𝓝 z] fun z' ↦ ψ.symm (φ z') := by
          filter_upwards [φ.open_source.mem_nhds hz] with z' hz'
          exact (ψ.left_inv (hmaps hz')).symm.trans (congrArg ψ.symm (hmodel z' hz'))
        exact (hc.congr_of_eventuallyEq heq).continuousWithinAt,
      continuousOn_invFun := φ.symm.continuousOn.comp
        (ψ.continuousOn.mono inter_subset_left) fun _ hy ↦ hy.2 }
  have hχ_eq : (g ∘ f) = (g ∘ χ) := rfl
  rw [hχ_eq]
  exact isLocalPowerAt_comp_openPartialHomeomorph' χ hxφ hg

private lemma isLocalPowerAt_one_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : X → Y} {g : Y → Z} {x : X} {e : ℕ}
    (hf : IsLocalPowerAt f x e) (hg : IsLocalPowerAt g (f x) 1) :
    IsLocalPowerAt (g ∘ f) x e := by
  rw [isLocalPowerAt_iff] at hg
  obtain ⟨φ, ψ, hyφ, hmaps, hφy, hψgy, hpow⟩ := hg
  have hmodel : ∀ w ∈ φ.source, ψ (g w) = φ w := fun w hw ↦ by
    have h1 := hpow (φ w) (φ.map_source hw); rwa [φ.left_inv hw, pow_one] at h1
  let χ : OpenPartialHomeomorph Y Z :=
    { toFun := g, invFun := fun z ↦ φ.symm (ψ z), source := φ.source,
      target := ψ.source ∩ ψ ⁻¹' φ.target,
      map_source' := fun w hw ↦ ⟨hmaps hw, by
        change ψ (g w) ∈ φ.target; rw [hmodel w hw]; exact φ.map_source hw⟩,
      map_target' := fun _ hz ↦ φ.map_target hz.2,
      left_inv' := fun w hw ↦ by rw [hmodel w hw, φ.left_inv hw],
      right_inv' := fun z hz ↦ by
        have hsrc : φ.symm (ψ z) ∈ φ.source := φ.map_target hz.2
        apply ψ.injOn (hmaps hsrc) hz.1
        rw [hmodel _ hsrc, φ.right_inv hz.2],
      open_source := φ.open_source,
      open_target := ψ.isOpen_inter_preimage φ.open_target,
      continuousOn_toFun := fun w hw ↦ by
        have hc := (ψ.continuousAt_symm (ψ.map_source (hmaps hw))).comp_of_eq
          (φ.continuousAt hw) (hmodel w hw).symm
        have heq : g =ᶠ[𝓝 w] fun w' ↦ ψ.symm (φ w') := by
          filter_upwards [φ.open_source.mem_nhds hw] with w' hw'
          exact (ψ.left_inv (hmaps hw')).symm.trans (congrArg ψ.symm (hmodel w' hw'))
        exact (hc.congr_of_eventuallyEq heq).continuousWithinAt,
      continuousOn_invFun := φ.symm.continuousOn.comp
        (ψ.continuousOn.mono inter_subset_left) fun _ hz ↦ hz.2 }
  have hχ_eq : (g ∘ f) = (χ ∘ f) := rfl
  rw [hχ_eq]
  exact isLocalPowerAt_of_openPartialHomeomorph_comp' hf χ hyφ

/-- Local power structure of the $m$-fold iterate $(H_{K,\theta,c})^m$ at $z \in \mathbb{C}$:
- if $(H_{K,\theta,c})^j(z) \ne 0$ for all $j < m$, the local power exponent is $1$;
- if $(H_{K,\theta,c})^{j_0}(z) = 0$ for a unique $j_0 < m$ (automatic when $0$ is non-periodic,
  e.g. $c \notin \mathcal{M}_{K,\theta}$), the local power exponent is $2$. -/
theorem isLocalPowerAt_iterate_qrQuad {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) (m : ℕ) (z : ℂ) :
    ((∀ j < m, (qrQuad K θ c)^[j] z ≠ 0) → IsLocalPowerAt ((qrQuad K θ c)^[m]) z 1) ∧
    ((∀ k ≥ 1, (qrQuad K θ c)^[k] 0 ≠ 0) →
      (∃ j < m, (qrQuad K θ c)^[j] z = 0) → IsLocalPowerAt ((qrQuad K θ c)^[m]) z 2) := by
  have h_unbranched : ∀ (k : ℕ) (w : ℂ),
      (∀ j < k, (qrQuad K θ c)^[j] w ≠ 0) → IsLocalPowerAt ((qrQuad K θ c)^[k]) w 1 := by
    intro k
    induction k with
    | zero =>
      intro w _
      rw [Function.iterate_zero, isLocalPowerAt_iff]
      refine ⟨(Homeomorph.subRight w).toOpenPartialHomeomorph,
        (Homeomorph.subRight w).toOpenPartialHomeomorph,
        trivial, fun _ _ ↦ trivial, by simp, by simp, fun u _ ↦ by simp⟩
    | succ k ih =>
      intro w hw
      have hstep : (qrQuad K θ c)^[k + 1] = qrQuad K θ c ∘ (qrQuad K θ c)^[k] :=
        Function.iterate_succ' (qrQuad K θ c) k
      rw [hstep]
      have h1 : IsLocalPowerAt ((qrQuad K θ c)^[k]) w 1 :=
        ih w fun j hj ↦ hw j (Nat.lt_succ_of_lt hj)
      have h2_raw := isLocalPowerAt_qrQuad_all hK θ c ((qrQuad K θ c)^[k] w)
      simp only [hw k (Nat.lt_succ_self k), ite_false] at h2_raw
      exact isLocalPowerAt_comp_one h1 h2_raw
  refine ⟨h_unbranched m z, fun hnonper ⟨j₀, hj₀_lt, hj₀_eq⟩ ↦ ?_⟩
  have h_before : ∀ i < j₀, (qrQuad K θ c)^[i] z ≠ 0 := by
    intro i hi heq
    have hdiff : 1 ≤ j₀ - i := by omega
    have hper := hnonper (j₀ - i) hdiff
    rw [← heq, ← Function.iterate_add_apply, show j₀ - i + i = j₀ by omega] at hper
    exact hper (hj₀_eq.trans heq.symm)
  have h1 : IsLocalPowerAt ((qrQuad K θ c)^[j₀]) z 1 := h_unbranched j₀ z h_before
  have h2 : IsLocalPowerAt (qrQuad K θ c) ((qrQuad K θ c)^[j₀] z) 2 := by
    rw [hj₀_eq]
    have hraw := isLocalPowerAt_qrQuad_all hK θ c 0
    simpa using hraw
  let r : ℕ := m - 1 - j₀
  have hm_eq : m = r + (1 + j₀) := by omega
  have h3 : IsLocalPowerAt ((qrQuad K θ c)^[r]) (qrQuad K θ c ((qrQuad K θ c)^[j₀] z)) 1 := by
    refine h_unbranched r _ fun i hi heq ↦ ?_
    rw [← Function.iterate_succ_apply (qrQuad K θ c) i, hj₀_eq] at heq
    exact hnonper (i + 1) (by omega) heq
  have hcomp_eq : (qrQuad K θ c)^[m] =
      ((qrQuad K θ c)^[r]) ∘ (qrQuad K θ c ∘ ((qrQuad K θ c)^[j₀])) := by
    ext w
    rw [hm_eq, Function.iterate_add_apply, show 1 + j₀ = j₀ + 1 by omega,
      Function.iterate_succ_apply']
    rfl
  rw [hcomp_eq]
  exact isLocalPowerAt_one_comp (isLocalPowerAt_comp_one h1 h2) h3

end Papers.arxiv_2408_11256
