module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey V. Stasenko, Alexander N. Kirdin,
   "Preservation of dissipativity in dimensionality reduction", arXiv:2410.11889,
   https://arxiv.org/abs/2410.11889. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2410_11889.Defs
public import Papers.arxiv_2410_11889.LinearAndExtension

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Near-Equilibrium Asymptotics and One-Dimensional Projectors

This module formalizes Sections 3.3 and 3.4 of Stasenko and Kirdin (`arXiv:2410.11889`):

## Main declarations

* `fderiv_sub_shahshahaniInner_bound`: first-order Taylor expansion of $D_x H(z)$ around any
  basepoint $x_0 \in U$.
* `projector_eq_ortho_at_equilibrium`, `projector_near_equilibrium_asymptotic`: **Theorem 3**
  (`\label{Theo:NearEq}`, Eq. `\eqref{ProjEq}`).
* `oneDimProjector`, `oneDim_projector_preserves_dissipativity_iff`,
  `oneDim_curve_projector_coord`: **Theorem 4** (`\label{Theor1Dpro}`, Eq. `\eqref{1Dprojector}`).
-/

@[expose] public section

namespace Papers.arxiv_2410_11889

section TaylorBound

open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- First-order Fréchet Taylor expansion for $D_x H(z)$ near $x_0 \in U$: for every $\eta > 0$,
there exists $\delta > 0$ such that $B(x_0, \delta) \subseteq U$ and for all
$x \in B(x_0, \delta)$ and $z \in E$,
$|D_x H(z) - D_{x_0} H(z) - \langle x - x_0 \mid z \rangle_{x_0}| \le \eta \|x - x_0\| \|z\|$. -/
theorem fderiv_sub_shahshahaniInner_bound {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) {x₀ : E} (hx₀ : x₀ ∈ U) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, Metric.ball x₀ δ ⊆ U ∧
      ∀ x ∈ Metric.ball x₀ δ, ∀ z : E,
        |fderiv ℝ H x z - fderiv ℝ H x₀ z - shahshahaniInner H x₀ (x - x₀) z| ≤
          η * ‖x - x₀‖ * ‖z‖ := by
  have hH_c2 : ContDiffOn ℝ 2 H U := hH.contDiffOn
  have hFH_c1 : ContDiffOn ℝ 1 (fderiv ℝ H) U :=
    hH_c2.fderiv_of_isOpen hH.isOpen (by decide)
  have hFH_c1_at : ContDiffAt ℝ 1 (fderiv ℝ H) x₀ :=
    hFH_c1.contDiffAt (hH.isOpen.mem_nhds hx₀)
  have hD2_c0 : ContDiffOn ℝ 0 (fderiv ℝ (fderiv ℝ H)) U :=
    hFH_c1.fderiv_of_isOpen hH.isOpen (by decide)
  have hD2_cont : ContinuousAt (fderiv ℝ (fderiv ℝ H)) x₀ :=
    (hD2_c0.contDiffAt (hH.isOpen.mem_nhds hx₀)).continuousAt
  have hx₀_nhds : U ∈ 𝓝 x₀ := hH.isOpen.mem_nhds hx₀
  have hev_all : ∀ᶠ y in 𝓝 x₀,
      y ∈ U ∧ ContDiffAt ℝ 1 (fderiv ℝ H) y ∧
      ‖fderiv ℝ (fderiv ℝ H) y - fderiv ℝ (fderiv ℝ H) x₀‖ ≤ η := by
    refine Filter.Eventually.and hx₀_nhds ?_
    refine (hFH_c1_at.eventually (by decide)).and ?_
    have hnorm_cont : ContinuousAt
        (fun y ↦ ‖fderiv ℝ (fderiv ℝ H) y - fderiv ℝ (fderiv ℝ H) x₀‖) x₀ :=
      (hD2_cont.sub continuousAt_const).norm
    have hlt : ‖fderiv ℝ (fderiv ℝ H) x₀ - fderiv ℝ (fderiv ℝ H) x₀‖ < η := by
      simpa using hη
    exact (hnorm_cont.eventually_lt continuousAt_const hlt).mono fun _ hy ↦ hy.le
  rw [Metric.eventually_nhds_iff] at hev_all
  obtain ⟨δ, hδ_pos, hδ_prop⟩ := hev_all
  refine ⟨δ, hδ_pos, fun y hy ↦ (hδ_prop hy).1, fun x hx z ↦ ?_⟩
  let w : E := x - x₀
  let γ : ℝ → E := fun t ↦ x₀ + t • w
  let ψ : ℝ → ℝ := fun t ↦ fderiv ℝ H (γ t) z - fderiv ℝ H x₀ z - t * shahshahaniInner H x₀ w z
  have hγ_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.ball x₀ δ := by
    intro t ht
    rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
    have hsub : γ t - x₀ = t • w := by dsimp [γ]; module
    rw [hsub, norm_smul, Real.norm_of_nonneg ht.1]
    calc t * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      _ = ‖x - x₀‖ := one_mul _
      _ < δ := hx
  let ψ' : ℝ → ℝ := fun t ↦
    ((fderiv ℝ (fderiv ℝ H) (γ t) - fderiv ℝ (fderiv ℝ H) x₀) w) z
  have hψ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := by
    intro t ht
    have hγ_d : HasDerivAt γ w t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const w).const_add x₀
    have hFH_diff : DifferentiableAt ℝ (fderiv ℝ H) (γ t) :=
      (hδ_prop (hγ_ball t ht)).2.1.differentiableAt (by simp)
    have hcomp : HasFDerivAt (fun y ↦ fderiv ℝ H y z)
        ((ContinuousLinearMap.apply ℝ ℝ z).comp (fderiv ℝ (fderiv ℝ H) (γ t))) (γ t) :=
      HasFDerivAt.comp (γ t) (ContinuousLinearMap.apply ℝ ℝ z).hasFDerivAt hFH_diff.hasFDerivAt
    have hd1 : HasDerivAt (fun s ↦ fderiv ℝ H (γ s) z)
        ((fderiv ℝ (fderiv ℝ H) (γ t) w) z) t :=
      hcomp.comp_hasDerivAt t hγ_d
    have hd2 : HasDerivAt (fun s : ℝ ↦ s * shahshahaniInner H x₀ w z)
        (shahshahaniInner H x₀ w z) t := by
      simpa using (hasDerivAt_id t).mul_const (shahshahaniInner H x₀ w z)
    convert (hd1.sub (hasDerivAt_const t (fderiv ℝ H x₀ z))).sub hd2 using 1
    dsimp [ψ']
    rw [shahshahaniInner_def]
    simp [sub_zero]
  have hψ'_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖ψ' t‖ ≤ η * ‖x - x₀‖ * ‖z‖ := by
    intro t ht
    have hnorm_d2 := (hδ_prop (hγ_ball t ht)).2.2
    calc ‖((fderiv ℝ (fderiv ℝ H) (γ t) - fderiv ℝ (fderiv ℝ H) x₀) w) z‖
        ≤ ‖(fderiv ℝ (fderiv ℝ H) (γ t) - fderiv ℝ (fderiv ℝ H) x₀) w‖ * ‖z‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ H) (γ t) - fderiv ℝ (fderiv ℝ H) x₀‖ * ‖w‖) * ‖z‖ := by
          gcongr
          exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ (η * ‖x - x₀‖) * ‖z‖ := by
          gcongr
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hψ_deriv t ht).hasDerivWithinAt) hψ'_bound
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have hψ0 : ψ 0 = 0 := by simp [ψ, γ]
  have hψ1 : ψ 1 = fderiv ℝ H x z - fderiv ℝ H x₀ z - shahshahaniInner H x₀ (x - x₀) z := by
    have hγ1 : γ 1 = x := by dsimp [γ, w]; module
    simp [ψ, hγ1, w]
  rw [hψ0, hψ1, sub_zero, Real.norm_eq_abs, sub_zero, norm_one, mul_one] at hmvt
  exact hmvt

/-- If $x^{\mathrm{eq}} \in U$ is a global minimizer of $H$ on $U$, then
$D_{x^{\mathrm{eq}}} H = 0$. -/
theorem fderiv_eq_zero_of_isMinOn {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) {x_eq : E} (hx_eq : x_eq ∈ U)
    (hmin : ∀ x ∈ U, H x_eq ≤ H x) :
    fderiv ℝ H x_eq = 0 := by
  ext v
  simp only [zero_apply]
  by_contra hv_ne
  let w : E := if fderiv ℝ H x_eq v < 0 then v else -v
  have hw_neg : fderiv ℝ H x_eq w < 0 := by
    dsimp [w]
    split_ifs with hlt
    · exact hlt
    · rw [map_neg]
      have hgt : 0 < fderiv ℝ H x_eq v := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hv_ne)
      linarith
  have hw_ne : w ≠ 0 := by
    intro h0; rw [h0, map_zero] at hw_neg; exact lt_irrefl 0 hw_neg
  have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let u : E := ‖w‖⁻¹ • w
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_norm_pos.le),
      inv_mul_cancel₀ hw_norm_pos.ne']
  have hu_neg : fderiv ℝ H x_eq u < 0 := by
    dsimp [u]
    rw [map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hw_norm_pos) hw_neg
  set c : ℝ := -fderiv ℝ H x_eq u
  have hc_pos : 0 < c := neg_pos.mpr hu_neg
  have hdiff : HasFDerivAt H (fderiv ℝ H x_eq) x_eq :=
    ((hH.contDiffOn.contDiffAt (hH.isOpen.mem_nhds hx_eq)).differentiableAt (by simp)).hasFDerivAt
  have ho : ∀ᶠ y in 𝓝 x_eq, ‖H y - H x_eq - fderiv ℝ H x_eq (y - x_eq)‖ ≤ (c / 2) * ‖y - x_eq‖ :=
    hdiff.isLittleO.bound (half_pos hc_pos)
  have hU_nhds : U ∈ 𝓝 x_eq := hH.isOpen.mem_nhds hx_eq
  have hev : ∀ᶠ ε : ℝ in 𝓝 0,
      x_eq + ε • u ∈ U ∧
      ‖H (x_eq + ε • u) - H x_eq - fderiv ℝ H x_eq ((x_eq + ε • u) - x_eq)‖ ≤
        (c / 2) * ‖(x_eq + ε • u) - x_eq‖ :=
    (Continuous.tendsto' (continuous_const.add (continuous_id.smul continuous_const)) 0 x_eq
      (by simp)).eventually (Filter.Eventually.and hU_nhds ho)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ_prop⟩ := hev
  set ε : ℝ := δ / 2
  have hε_pos : 0 < ε := half_pos hδ_pos
  have hε_dist : dist ε 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact half_lt_self hδ_pos
  obtain ⟨hmemU, hbound⟩ := hδ_prop hε_dist
  have hsub : (x_eq + ε • u) - x_eq = ε • u := by module
  rw [hsub, map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg hε_pos.le, hu_norm,
    mul_one, Real.norm_eq_abs] at hbound
  have hupper := (abs_le.mp hbound).2
  have hle_min : 0 ≤ H (x_eq + ε • u) - H x_eq := sub_nonneg.mpr (hmin _ hmemU)
  have hfu : fderiv ℝ H x_eq u = -c := by dsimp [c]; ring
  rw [hfu] at hupper
  nlinarith

end TaylorBound

section NearEquilibrium

open scoped Topology

variable {P E : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Theorem 3 (`\label{Theo:NearEq}`, part 1)**: At the global minimizer $x^{\mathrm{eq}} =
F(p^{\mathrm{eq}}) \in U$, any differentiable dissipativity-preserving projector field
$\mathcal{P}_p$ along an immersed ansatz chart $F : B_m \to U$ must equal the Shahshahani
orthogonal projector $\mathcal{P}_{x^{\mathrm{eq}}}^\perp$ onto $T_{x^{\mathrm{eq}}} M$. -/
theorem projector_eq_ortho_at_equilibrium {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) (F : ImmersedAnsatzChart (P := P) U)
    {p_eq : P} (hp_eq : p_eq ∈ F.domain)
    (hmin : ∀ x ∈ U, H (F.map p_eq) ≤ H x)
    (proj : P → E →ₗ[ℝ] E)
    (hproj_c1 : ContDiffAt ℝ 1 (fun p ↦ (proj p).toContinuousLinearMap) p_eq)
    (hpres : PreservesDissipativityOnChart U H F proj) :
    proj p_eq = shahshahaniOrthoProj hH (F.mapsTo hp_eq) (chartTangentSpace F p_eq) := by
  set x_eq : E := F.map p_eq
  have hx_eq_U : x_eq ∈ U := F.mapsTo hp_eq
  set M₀ : Submodule ℝ E := chartTangentSpace F p_eq
  have hcrit : fderiv ℝ H x_eq = 0 := fderiv_eq_zero_of_isMinOn hH hx_eq_U hmin
  refine shahshahaniOrthoProj_unique hH hx_eq_U M₀
    (fun v ↦ (hpres p_eq hp_eq).1.apply_mem v) (fun v w hw ↦ ?_)
  have hker_zero : ∀ y : E, (∀ z ∈ M₀, shahshahaniInner H x_eq y z = 0) → proj p_eq y = 0 := by
    intro y hy_orth
    by_contra hPy_ne
    set w₀ : E := proj p_eq y
    have hw₀_mem : w₀ ∈ M₀ := (hpres p_eq hp_eq).1.apply_mem y
    rcases hw₀_mem with ⟨u₀, hu₀_eq⟩
    have hu₀_ne : u₀ ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hu₀_eq
      exact hPy_ne hu₀_eq.symm
    set c₀ : ℝ := shahshahaniInner H x_eq w₀ w₀
    have hc₀_pos : 0 < c₀ := shahshahaniInner_self_pos hH hx_eq_U hPy_ne
    obtain ⟨eΦ, hsrc, _, heΦ_apply, hsymm_c2⟩ := exists_tubular_chart F hp_eq
    have hsymm_x_eq : eΦ.symm x_eq = (p_eq, 0) := by
      have h0 : eΦ (p_eq, 0) = x_eq := by simp [x_eq, heΦ_apply]
      rw [← h0]
      exact eΦ.left_inv hsrc
    let P_ext : E → E →L[ℝ] E := fun x ↦ (proj (eΦ.symm x).1).toContinuousLinearMap
    have hP_ext_c1 : ContDiffAt ℝ 1 P_ext x_eq := by
      have hsymm_c1 : ContDiffAt ℝ 1 (eΦ.symm) x_eq := hsymm_c2.of_le (by decide)
      have h1 : ContDiffAt ℝ 1 (fun x : E ↦ (eΦ.symm x).1) x_eq := ContDiffAt.fst hsymm_c1
      have h1_x : (eΦ.symm x_eq).1 = p_eq := congrArg Prod.fst hsymm_x_eq
      have hproj_c1' : ContDiffAt ℝ 1 (fun p ↦ (proj p).toContinuousLinearMap)
          ((eΦ.symm x_eq).1) := h1_x.symm ▸ hproj_c1
      exact ContDiffAt.comp (g := fun p ↦ (proj p).toContinuousLinearMap) x_eq hproj_c1' h1
    let v_field : E → E := fun x ↦ P_ext x y - (2 : ℝ) • y
    let B₂ : E → E := fun x ↦ -((fderiv ℝ H x (v_field x)) • v_field x)
    have hH_c2 : ContDiffAt ℝ 2 H x_eq := hH.contDiffOn.contDiffAt (hH.isOpen.mem_nhds hx_eq_U)
    have hFH_c1 : ContDiffAt ℝ 1 (fderiv ℝ H) x_eq :=
      ContDiffAt.fderiv_right hH_c2 (m := (1 : WithTop ℕ∞)) le_rfl
    have hv_c1 : ContDiffAt ℝ 1 v_field x_eq :=
      (ContDiffAt.clm_apply hP_ext_c1 contDiffAt_const).sub contDiffAt_const
    have hB₂_c1 : ContDiffAt ℝ 1 B₂ x_eq :=
      ((ContDiffAt.clm_apply hFH_c1 hv_c1).smul hv_c1).neg
    have hev_x : ∀ᶠ x in 𝓝 x_eq, ContDiffAt ℝ 1 B₂ x ∧ x ∈ U :=
      (hB₂_c1.eventually (by decide)).and (hH.isOpen.mem_nhds hx_eq_U)
    rw [Metric.eventually_nhds_iff] at hev_x
    obtain ⟨r, hr_pos, hr_prop⟩ := hev_x
    have hB₂_diss : IsDissipativeOn (Metric.ball x_eq r) H B₂ := by
      intro x _
      dsimp [B₂]
      rw [map_neg, map_smul, smul_eq_mul]
      exact neg_nonpos.mpr (mul_self_nonneg _)
    obtain ⟨Q_ext, hQ_ext_c1, hQ_ext_diss, hQ_ext_eq⟩ :=
      extend_dissipative_vectorField hH (isCompact_closedBall x_eq (r / 2)) Metric.isOpen_ball
        (Metric.closedBall_subset_ball (half_lt_self hr_pos))
        (fun x hx ↦ (hr_prop hx).2)
        (fun x hx ↦ (hr_prop hx).1.contDiffWithinAt)
        hB₂_diss
    have hF_c2 : ContDiffAt ℝ 2 F.map p_eq :=
      F.contDiffOn.contDiffAt (F.domain_isOpen.mem_nhds hp_eq)
    have hF_diff : HasFDerivAt F.map (fderiv ℝ F.map p_eq) p_eq :=
      (hF_c2.differentiableAt (by simp)).hasFDerivAt
    have hF_cont : ContinuousAt F.map p_eq := hF_diff.continuousAt
    have hP_cont : ContinuousAt (fun p ↦ (proj p).toContinuousLinearMap) p_eq :=
      hproj_c1.continuousAt
    have hu₀_norm_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀_ne
    let M_op : ℝ := ‖(shahshahaniHessianOp H x_eq).toContinuousLinearMap‖
    have hM_op_nn : 0 ≤ M_op := norm_nonneg _
    let R_vec : ℝ := ‖w₀ - (2 : ℝ) • y‖ + ‖w₀‖ + 2
    have hR_vec_pos : 0 < R_vec := by dsimp [R_vec]; positivity
    let η : ℝ := c₀ / (8 * (‖w₀‖ + 1) * R_vec)
    have hη_pos : 0 < η := div_pos hc₀_pos (by positivity)
    obtain ⟨δ, hδ_pos, _, hTaylor⟩ := fderiv_sub_shahshahaniInner_bound hH hx_eq_U hη_pos
    let c_F : ℝ := min (1 / ‖u₀‖) (c₀ / (8 * ‖u₀‖ * (M_op * R_vec + 1)))
    have hc_F_pos : 0 < c_F := lt_min (by positivity) (div_pos hc₀_pos (by positivity))
    let c_P : ℝ := min 1 (c₀ / (8 * (M_op * (‖w₀‖ + 1) + 1)))
    have hc_P_pos : 0 < c_P := lt_min zero_lt_one (div_pos hc₀_pos (by positivity))
    have hF_o : ∀ᶠ p in 𝓝 p_eq,
        ‖F.map p - x_eq - fderiv ℝ F.map p_eq (p - p_eq)‖ ≤ c_F * ‖p - p_eq‖ :=
      hF_diff.isLittleO.bound hc_F_pos
    have hP_close : ∀ᶠ p in 𝓝 p_eq, ‖proj p y - w₀‖ ≤ c_P := by
      have hPy_cont : ContinuousAt (fun p ↦ proj p y) p_eq := hP_cont.clm_apply continuousAt_const
      exact (Metric.tendsto_nhds.mp hPy_cont _ hc_P_pos).mono fun p hp ↦ by
        rw [dist_eq_norm] at hp
        exact hp.le
    have hp_dom_nhds : F.domain ∈ 𝓝 p_eq := F.domain_isOpen.mem_nhds hp_eq
    have hsrc_nhds : eΦ.source ∈ 𝓝 (p_eq, (0 : (chartTangentSpace F p_eq)ᗮ)) :=
      eΦ.open_source.mem_nhds hsrc
    have hcb_nhds : Metric.closedBall x_eq (r / 2) ∈ 𝓝 x_eq :=
      Metric.closedBall_mem_nhds x_eq (half_pos hr_pos)
    have hball_nhds : Metric.ball x_eq δ ∈ 𝓝 x_eq := Metric.ball_mem_nhds x_eq hδ_pos
    have hev_p : ∀ᶠ p in 𝓝 p_eq,
        p ∈ F.domain ∧
        (p, (0 : (chartTangentSpace F p_eq)ᗮ)) ∈ eΦ.source ∧
        F.map p ∈ Metric.closedBall x_eq (r / 2) ∧
        F.map p ∈ Metric.ball x_eq δ ∧
        ‖F.map p - x_eq - fderiv ℝ F.map p_eq (p - p_eq)‖ ≤ c_F * ‖p - p_eq‖ ∧
        ‖proj p y - w₀‖ ≤ c_P := by
      refine Filter.Eventually.and hp_dom_nhds ?_
      refine ((continuous_id.prodMk continuous_const).continuousAt.eventually_mem hsrc_nhds).and ?_
      refine (hF_cont.eventually_mem hcb_nhds).and ?_
      refine (hF_cont.eventually_mem hball_nhds).and ?_
      exact hF_o.and hP_close
    have hcurve_tendsto : Filter.Tendsto (fun ε : ℝ ↦ p_eq + ε • u₀) (𝓝 0) (𝓝 p_eq) :=
      Continuous.tendsto' (continuous_const.add (continuous_id.smul continuous_const)) 0 p_eq
        (by simp)
    have hev_ε : ∀ᶠ ε : ℝ in 𝓝 0,
        let p := p_eq + ε • u₀
        p ∈ F.domain ∧
        (p, (0 : (chartTangentSpace F p_eq)ᗮ)) ∈ eΦ.source ∧
        F.map p ∈ Metric.closedBall x_eq (r / 2) ∧
        F.map p ∈ Metric.ball x_eq δ ∧
        ‖F.map p - x_eq - fderiv ℝ F.map p_eq (p - p_eq)‖ ≤ c_F * ‖p - p_eq‖ ∧
        ‖proj p y - w₀‖ ≤ c_P :=
      hcurve_tendsto.eventually hev_p
    rw [Metric.eventually_nhds_iff] at hev_ε
    obtain ⟨ε₀, hε₀_pos, hε₀_prop⟩ := hev_ε
    set ε : ℝ := ε₀ / 2
    have hε_pos : 0 < ε := half_pos hε₀_pos
    have hε_dist : dist ε 0 < ε₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      exact half_lt_self hε₀_pos
    obtain ⟨hp_dom, hp_src, hp_cb, hp_ball, hp_Fo, hp_Po⟩ := hε₀_prop hε_dist
    set p : P := p_eq + ε • u₀
    have hp_sub : p - p_eq = ε • u₀ := by dsimp [p]; module
    have hlin_w₀ : fderiv ℝ F.map p_eq (p - p_eq) = ε • w₀ := by
      rw [hp_sub, map_smul]
      exact congrArg (ε • ·) hu₀_eq
    have hnorm_p : ‖p - p_eq‖ = ε * ‖u₀‖ := by
      rw [hp_sub, norm_smul, Real.norm_of_nonneg hε_pos.le]
    have hrem_norm : ‖F.map p - x_eq - ε • w₀‖ ≤ (c_F * ‖u₀‖) * ε := by
      rw [← hlin_w₀]
      calc ‖F.map p - x_eq - fderiv ℝ F.map p_eq (p - p_eq)‖
          ≤ c_F * ‖p - p_eq‖ := hp_Fo
        _ = (c_F * ‖u₀‖) * ε := by rw [hnorm_p]; ring
    have hrem_le_eps : ‖F.map p - x_eq - ε • w₀‖ ≤ ε := by
      calc ‖F.map p - x_eq - ε • w₀‖ ≤ (c_F * ‖u₀‖) * ε := hrem_norm
        _ ≤ ((1 / ‖u₀‖) * ‖u₀‖) * ε := by gcongr; exact min_le_left _ _
        _ = ε := by field_simp [hu₀_norm_pos.ne']
    have hFx_norm : ‖F.map p - x_eq‖ ≤ ε * (‖w₀‖ + 1) := by
      calc ‖F.map p - x_eq‖
          = ‖ε • w₀ + (F.map p - x_eq - ε • w₀)‖ := by congr 1; abel
        _ ≤ ‖ε • w₀‖ + ‖F.map p - x_eq - ε • w₀‖ := norm_add_le _ _
        _ ≤ ε * ‖w₀‖ + ε := by
            rw [norm_smul, Real.norm_of_nonneg hε_pos.le]
            gcongr
        _ = ε * (‖w₀‖ + 1) := by ring
    have hv1_norm : ‖proj p y - (2 : ℝ) • y‖ ≤ R_vec := by
      calc ‖proj p y - (2 : ℝ) • y‖
          = ‖(w₀ - (2 : ℝ) • y) + (proj p y - w₀)‖ := by congr 1; abel
        _ ≤ ‖w₀ - (2 : ℝ) • y‖ + ‖proj p y - w₀‖ := norm_add_le _ _
        _ ≤ ‖w₀ - (2 : ℝ) • y‖ + 1 := by gcongr; exact le_trans hp_Po (min_le_left _ _)
        _ ≤ R_vec := by dsimp [R_vec]; linarith [norm_nonneg w₀]
    have hv2_norm : ‖proj p y‖ ≤ R_vec := by
      calc ‖proj p y‖
          = ‖w₀ + (proj p y - w₀)‖ := by congr 1; abel
        _ ≤ ‖w₀‖ + ‖proj p y - w₀‖ := norm_add_le _ _
        _ ≤ ‖w₀‖ + 1 := by gcongr; exact le_trans hp_Po (min_le_left _ _)
        _ ≤ R_vec := by dsimp [R_vec]; linarith [norm_nonneg (w₀ - (2 : ℝ) • y)]
    have herr_rem : ∀ z : E, ‖z‖ ≤ R_vec →
        |shahshahaniInner H x_eq (F.map p - x_eq - ε • w₀) z| ≤ (c₀ / 8) * ε := by
      intro z hz
      rw [← shahshahaniHessianOp_inner]
      calc |inner ℝ (shahshahaniHessianOp H x_eq (F.map p - x_eq - ε • w₀)) z|
          ≤ ‖shahshahaniHessianOp H x_eq (F.map p - x_eq - ε • w₀)‖ * ‖z‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (M_op * ‖F.map p - x_eq - ε • w₀‖) * R_vec := by
            gcongr
            exact (shahshahaniHessianOp H x_eq).toContinuousLinearMap.le_opNorm _
        _ ≤ (M_op * ((c_F * ‖u₀‖) * ε)) * R_vec := by gcongr
        _ ≤ (M_op * ((c₀ / (8 * ‖u₀‖ * (M_op * R_vec + 1))) * ‖u₀‖ * ε)) * R_vec := by
            gcongr; exact min_le_right _ _
        _ ≤ (c₀ / 8) * ε := by
            have hcancel : (c₀ / (8 * ‖u₀‖ * (M_op * R_vec + 1))) * ‖u₀‖ =
                c₀ / (8 * (M_op * R_vec + 1)) := by field_simp [hu₀_norm_pos.ne']
            rw [hcancel]
            have hle : M_op * R_vec ≤ M_op * R_vec + 1 := by linarith
            calc (M_op * (c₀ / (8 * (M_op * R_vec + 1)) * ε)) * R_vec
                = c₀ * (M_op * R_vec) / (8 * (M_op * R_vec + 1)) * ε := by ring
              _ ≤ c₀ * (M_op * R_vec + 1) / (8 * (M_op * R_vec + 1)) * ε := by gcongr
              _ = (c₀ / 8) * ε := by
                  have hden : M_op * R_vec + 1 ≠ 0 := by positivity
                  field_simp [hden]
    have herr_proj : |shahshahaniInner H x_eq (ε • w₀) (proj p y - w₀)| ≤ (c₀ / 8) * ε := by
      rw [← shahshahaniHessianOp_inner]
      calc |inner ℝ (shahshahaniHessianOp H x_eq (ε • w₀)) (proj p y - w₀)|
          ≤ ‖shahshahaniHessianOp H x_eq (ε • w₀)‖ * ‖proj p y - w₀‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (M_op * ‖ε • w₀‖) * c_P := by
            gcongr
            exact (shahshahaniHessianOp H x_eq).toContinuousLinearMap.le_opNorm _
        _ ≤ (M_op * (ε * ‖w₀‖)) * (c₀ / (8 * (M_op * (‖w₀‖ + 1) + 1))) := by
            rw [norm_smul, Real.norm_of_nonneg hε_pos.le]
            gcongr; exact min_le_right _ _
        _ ≤ (c₀ / 8) * ε := by
            have hle : M_op * ‖w₀‖ ≤ M_op * (‖w₀‖ + 1) + 1 := by nlinarith
            calc (M_op * (ε * ‖w₀‖)) * (c₀ / (8 * (M_op * (‖w₀‖ + 1) + 1)))
                = c₀ * (M_op * ‖w₀‖) / (8 * (M_op * (‖w₀‖ + 1) + 1)) * ε := by ring
              _ ≤ c₀ * (M_op * (‖w₀‖ + 1) + 1) / (8 * (M_op * (‖w₀‖ + 1) + 1)) * ε := by gcongr
              _ = (c₀ / 8) * ε := by
                  have hden : M_op * (‖w₀‖ + 1) + 1 ≠ 0 := by positivity
                  field_simp [hden]
    have herr_taylor : ∀ z : E, ‖z‖ ≤ R_vec →
        |fderiv ℝ H (F.map p) z - shahshahaniInner H x_eq (F.map p - x_eq) z| ≤ (c₀ / 8) * ε := by
      intro z hz
      have ht := hTaylor (F.map p) hp_ball z
      rw [hcrit, zero_apply, sub_zero] at ht
      calc |fderiv ℝ H (F.map p) z - shahshahaniInner H x_eq (F.map p - x_eq) z|
          ≤ η * ‖F.map p - x_eq‖ * ‖z‖ := ht
        _ ≤ (c₀ / (8 * (‖w₀‖ + 1) * R_vec)) * (ε * (‖w₀‖ + 1)) * R_vec := by gcongr
        _ = (c₀ / 8) * ε := by
            have hden1 : ‖w₀‖ + 1 ≠ 0 := by positivity
            have hden2 : R_vec ≠ 0 := by positivity
            field_simp [hden1, hden2]
    have h_ec₀_pos : 0 < ε * c₀ := mul_pos hε_pos hc₀_pos
    have h_comm : c₀ / 8 * ε = (1 / 8) * (ε * c₀) := by ring
    have hd1_pos : 0 < fderiv ℝ H (F.map p) (proj p y - (2 : ℝ) • y) := by
      have hdecomp : F.map p - x_eq = ε • w₀ + (F.map p - x_eq - ε • w₀) := by abel
      have hdecomp2 : proj p y - (2 : ℝ) • y = (w₀ - (2 : ℝ) • y) + (proj p y - w₀) := by abel
      have hsplit : shahshahaniInner H x_eq (F.map p - x_eq) (proj p y - (2 : ℝ) • y) =
          ε * c₀ +
          shahshahaniInner H x_eq (F.map p - x_eq - ε • w₀) (proj p y - (2 : ℝ) • y) +
          shahshahaniInner H x_eq (ε • w₀) (proj p y - w₀) := by
        conv_lhs => rw [hdecomp, hdecomp2]
        rw [shahshahaniInner_add_left, shahshahaniInner_add_right,
          shahshahaniInner_smul_left, shahshahaniInner_sub_right,
          shahshahaniInner_smul_right, shahshahaniInner_symm hH hx_eq_U w₀ y,
          hy_orth w₀ ((hpres p_eq hp_eq).1.apply_mem y), ← hdecomp2]
        dsimp [c₀]; ring
      have ht1 := (abs_le.mp (herr_taylor _ hv1_norm)).1
      rw [hsplit] at ht1
      have ht2 := (abs_le.mp (herr_rem _ hv1_norm)).1
      have ht3 := (abs_le.mp herr_proj).1
      rw [h_comm] at ht1 ht2 ht3
      linarith
    have hd2_pos : 0 < fderiv ℝ H (F.map p) (proj p y) := by
      have hdecomp : F.map p - x_eq = ε • w₀ + (F.map p - x_eq - ε • w₀) := by abel
      have hdecomp2 : proj p y = w₀ + (proj p y - w₀) := by abel
      have hsplit : shahshahaniInner H x_eq (F.map p - x_eq) (proj p y) =
          ε * c₀ +
          shahshahaniInner H x_eq (F.map p - x_eq - ε • w₀) (proj p y) +
          shahshahaniInner H x_eq (ε • w₀) (proj p y - w₀) := by
        conv_lhs => rw [hdecomp, hdecomp2]
        rw [shahshahaniInner_add_left, shahshahaniInner_add_right,
          shahshahaniInner_smul_left, ← hdecomp2]
        dsimp [c₀]; ring
      have ht1 := (abs_le.mp (herr_taylor _ hv2_norm)).1
      rw [hsplit] at ht1
      have ht2 := (abs_le.mp (herr_rem _ hv2_norm)).1
      have ht3 := (abs_le.mp herr_proj).1
      rw [h_comm] at ht1 ht2 ht3
      linarith
    have hsymm_Fp : eΦ.symm (F.map p) = (p, 0) := by
      have h0 : eΦ (p, 0) = F.map p := by simp [heΦ_apply]
      rw [← h0]
      exact eΦ.left_inv hp_src
    have hQ_Fp : Q_ext (F.map p) = B₂ (F.map p) := hQ_ext_eq _ hp_cb
    have hproj_B₂ : proj p (Q_ext (F.map p)) =
        fderiv ℝ H (F.map p) (proj p y - (2 : ℝ) • y) • proj p y := by
      rw [hQ_Fp]
      dsimp [B₂, v_field, P_ext]
      rw [hsymm_Fp]
      simp only [map_neg, map_smul, map_sub]
      rw [(hpres p hp_dom).1.apply_idem y]
      have hvec : proj p y - (2 : ℝ) • proj p y = -proj p y := by module
      rw [hvec, smul_neg, neg_neg]
    have hcontra : 0 < fderiv ℝ H (F.map p) (proj p (Q_ext (F.map p))) := by
      rw [hproj_B₂, map_smul, smul_eq_mul]
      exact mul_pos hd1_pos hd2_pos
    linarith [(hpres p hp_dom).2 Q_ext hQ_ext_c1 hQ_ext_diss]
  set P_orth := shahshahaniOrthoProj hH hx_eq_U M₀
  have hy_orth : ∀ z ∈ M₀, shahshahaniInner H x_eq (v - P_orth v) z = 0 :=
    fun z hz ↦ shahshahaniOrthoProj_inner_sub_eq_zero hH hx_eq_U M₀ v hz
  have hPy0 : proj p_eq (v - P_orth v) = 0 := hker_zero _ hy_orth
  have hP_fix : proj p_eq (P_orth v) = P_orth v :=
    (hpres p_eq hp_eq).1.apply_eq_self (shahshahaniOrthoProj_apply_mem hH hx_eq_U M₀ v)
  have hPv : proj p_eq v = P_orth v := by
    have hv : v = P_orth v + (v - P_orth v) := by abel
    conv_lhs => rw [hv]
    rw [map_add, hP_fix, hPy0, add_zero]
  rw [hPv]
  exact shahshahaniOrthoProj_inner_sub_eq_zero hH hx_eq_U M₀ v hw

/-- **Theorem 3 (`\label{Theo:NearEq}`, Eq. `\eqref{ProjEq}`)**: Under the assumptions of
`projector_eq_ortho_at_equilibrium`, if the orthogonal projector field $p \mapsto
\mathcal{P}_{F(p)}^\perp$ onto $T_{F(p)} M$ is $C^1$ at $p^{\mathrm{eq}}$, then
$\|\mathcal{P}_p - \mathcal{P}_{F(p)}^\perp\| = O(\|F(p) - F(p^{\mathrm{eq}})\|)$ near
$p^{\mathrm{eq}}$. -/
theorem projector_near_equilibrium_asymptotic {U : Set E} {H : E → ℝ}
    (hH : StronglyConvexLyapunov U H) (F : ImmersedAnsatzChart (P := P) U)
    {p_eq : P} (hp_eq : p_eq ∈ F.domain)
    (hmin : ∀ x ∈ U, H (F.map p_eq) ≤ H x)
    (proj orthProj : P → E →ₗ[ℝ] E)
    (horth_def : ∀ (p : P) (hp : p ∈ F.domain),
      orthProj p = shahshahaniOrthoProj hH (F.mapsTo hp) (chartTangentSpace F p))
    (hproj_c1 : ContDiffAt ℝ 1 (fun p ↦ (proj p).toContinuousLinearMap) p_eq)
    (horth_c1 : ContDiffAt ℝ 1 (fun p ↦ (orthProj p).toContinuousLinearMap) p_eq)
    (hpres : PreservesDissipativityOnChart U H F proj) :
    ∃ C ≥ 0, ∀ᶠ p in 𝓝 p_eq,
      ‖(proj p).toContinuousLinearMap - (orthProj p).toContinuousLinearMap‖ ≤
        C * ‖F.map p - F.map p_eq‖ := by
  have heq0 : (proj p_eq).toContinuousLinearMap = (orthProj p_eq).toContinuousLinearMap := by
    ext v
    have h0 := projector_eq_ortho_at_equilibrium hH F hp_eq hmin proj hproj_c1 hpres
    rw [horth_def p_eq hp_eq]
    exact DFunLike.congr_fun h0 v
  let Δ : P → E →L[ℝ] E :=
    fun p ↦ (proj p).toContinuousLinearMap - (orthProj p).toContinuousLinearMap
  have hΔ_c1 : ContDiffAt ℝ 1 Δ p_eq := ContDiffAt.sub hproj_c1 horth_c1
  have hΔ_diff : HasFDerivAt Δ (fderiv ℝ Δ p_eq) p_eq :=
    (hΔ_c1.differentiableAt (by simp)).hasFDerivAt
  have hΔ_o : ∀ᶠ p in 𝓝 p_eq,
      ‖Δ p - Δ p_eq - fderiv ℝ Δ p_eq (p - p_eq)‖ ≤ 1 * ‖p - p_eq‖ :=
    hΔ_diff.isLittleO.bound zero_lt_one
  let K_Δ : ℝ := ‖fderiv ℝ Δ p_eq‖ + 1
  have hK_Δ : ∀ᶠ p in 𝓝 p_eq, ‖Δ p‖ ≤ K_Δ * ‖p - p_eq‖ := by
    filter_upwards [hΔ_o] with p hp_o
    have hΔ0 : Δ p_eq = 0 := sub_eq_zero.mpr heq0
    rw [hΔ0, sub_zero] at hp_o
    have htri : ‖Δ p‖ ≤ ‖Δ p - fderiv ℝ Δ p_eq (p - p_eq)‖ + ‖fderiv ℝ Δ p_eq (p - p_eq)‖ := by
      calc ‖Δ p‖ = ‖(Δ p - fderiv ℝ Δ p_eq (p - p_eq)) + fderiv ℝ Δ p_eq (p - p_eq)‖ := by
            congr 1; abel
        _ ≤ ‖Δ p - fderiv ℝ Δ p_eq (p - p_eq)‖ + ‖fderiv ℝ Δ p_eq (p - p_eq)‖ := norm_add_le _ _
    have hop : ‖fderiv ℝ Δ p_eq (p - p_eq)‖ ≤ ‖fderiv ℝ Δ p_eq‖ * ‖p - p_eq‖ :=
      ContinuousLinearMap.le_opNorm _ _
    dsimp [K_Δ]
    nlinarith
  have hF_c2 : ContDiffAt ℝ 2 F.map p_eq := F.contDiffOn.contDiffAt (F.domain_isOpen.mem_nhds hp_eq)
  have hF_diff : HasFDerivAt F.map (fderiv ℝ F.map p_eq) p_eq :=
    (hF_c2.differentiableAt (by simp)).hasFDerivAt
  let eF := (LinearEquiv.ofInjective (fderiv ℝ F.map p_eq).toLinearMap
    (F.immersion p_eq hp_eq)).toContinuousLinearEquiv
  let M_inv : ℝ := ‖eF.symm.toContinuousLinearMap‖ + 1
  have hM_inv_pos : 0 < M_inv := by dsimp [M_inv]; positivity
  let c_F : ℝ := M_inv⁻¹
  have hc_F_pos : 0 < c_F := inv_pos.mpr hM_inv_pos
  have hc_F_bound : ∀ u : P, c_F * ‖u‖ ≤ ‖fderiv ℝ F.map p_eq u‖ := by
    intro u
    have hu_eq : eF.symm (eF u) = u := eF.symm_apply_apply u
    have hnorm_u : ‖u‖ ≤ M_inv * ‖fderiv ℝ F.map p_eq u‖ := by
      calc ‖u‖ = ‖eF.symm (eF u)‖ := by rw [hu_eq]
        _ ≤ ‖eF.symm.toContinuousLinearMap‖ * ‖eF u‖ :=
            eF.symm.toContinuousLinearMap.le_opNorm _
        _ = ‖eF.symm.toContinuousLinearMap‖ * ‖fderiv ℝ F.map p_eq u‖ := rfl
        _ ≤ M_inv * ‖fderiv ℝ F.map p_eq u‖ := by
            gcongr; dsimp [M_inv]; linarith
    calc c_F * ‖u‖ ≤ c_F * (M_inv * ‖fderiv ℝ F.map p_eq u‖) := by gcongr
      _ = (M_inv⁻¹ * M_inv) * ‖fderiv ℝ F.map p_eq u‖ := by dsimp [c_F]; ring
      _ = ‖fderiv ℝ F.map p_eq u‖ := by rw [inv_mul_cancel₀ hM_inv_pos.ne', one_mul]
  have hF_o : ∀ᶠ p in 𝓝 p_eq,
      ‖F.map p - F.map p_eq - fderiv ℝ F.map p_eq (p - p_eq)‖ ≤ (c_F / 2) * ‖p - p_eq‖ :=
    hF_diff.isLittleO.bound (half_pos hc_F_pos)
  refine ⟨K_Δ / (c_F / 2), by positivity, ?_⟩
  filter_upwards [hK_Δ, hF_o] with p hp_lip hp_fo
  have hF_lower : (c_F / 2) * ‖p - p_eq‖ ≤ ‖F.map p - F.map p_eq‖ := by
    have htri : ‖fderiv ℝ F.map p_eq (p - p_eq)‖ ≤
        ‖F.map p - F.map p_eq‖ + ‖F.map p - F.map p_eq - fderiv ℝ F.map p_eq (p - p_eq)‖ := by
      calc ‖fderiv ℝ F.map p_eq (p - p_eq)‖
          = ‖(F.map p - F.map p_eq) - (F.map p - F.map p_eq - fderiv ℝ F.map p_eq (p - p_eq))‖ := by
              congr 1; abel
        _ ≤ ‖F.map p - F.map p_eq‖ + ‖F.map p - F.map p_eq - fderiv ℝ F.map p_eq (p - p_eq)‖ :=
              norm_sub_le _ _
    linarith [hc_F_bound (p - p_eq)]
  calc ‖Δ p‖ ≤ K_Δ * ‖p - p_eq‖ := hp_lip
    _ = (K_Δ / (c_F / 2)) * ((c_F / 2) * ‖p - p_eq‖) := by
        field_simp [(half_pos hc_F_pos).ne']
    _ ≤ (K_Δ / (c_F / 2)) * ‖F.map p - F.map p_eq‖ := by gcongr

end NearEquilibrium

section OneDimensional

open scoped BigOperators Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Canonical one-dimensional dissipativity-preserving projector (`Section 3.4`, Eq.
`\eqref{1Dprojector}` / Theorem `\ref{Theor1Dpro}`):
$\mathcal{P}_x(Q) = \frac{D_x H(Q)}{D_x H(e)} e$. -/
noncomputable def oneDimProjector (H : E → ℝ) (x e : E) : E →ₗ[ℝ] E where
  toFun Q := (fderiv ℝ H x Q / fderiv ℝ H x e) • e
  map_add' Q₁ Q₂ := by simp [add_div, add_smul]
  map_smul' r Q := by simp [mul_div_assoc, smul_smul]

theorem oneDimProjector_isLinearProjectorOnto {H : E → ℝ} {x e : E}
    (hne : fderiv ℝ H x e ≠ 0) :
    IsLinearProjectorOnto (Submodule.span ℝ {e}) (oneDimProjector H x e) := by
  rw [isLinearProjectorOnto_iff]
  refine ⟨fun Q ↦ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)), ?_⟩
  intro w hw
  rw [Submodule.mem_span_singleton] at hw
  rcases hw with ⟨c, rfl⟩
  dsimp [oneDimProjector]
  rw [map_smul, smul_eq_mul, mul_div_cancel_right₀ _ hne]

theorem oneDimProjector_ker_eq {H : E → ℝ} {x e : E} (hne : fderiv ℝ H x e ≠ 0) :
    LinearMap.ker (oneDimProjector H x e) = LinearMap.ker (fderiv ℝ H x).toLinearMap := by
  ext Q
  simp only [LinearMap.mem_ker, oneDimProjector, LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousLinearMap.coe_coe]
  have he_ne : e ≠ 0 := by
    intro h0; rw [h0, map_zero] at hne; exact hne rfl
  rw [smul_eq_zero, div_eq_zero_iff]
  simp [hne, he_ne]

theorem oneDimProjector_preserves_fderiv {H : E → ℝ} {x e : E}
    (hne : fderiv ℝ H x e ≠ 0) (Q : E) :
    fderiv ℝ H x (oneDimProjector H x e Q) = fderiv ℝ H x Q := by
  dsimp [oneDimProjector]
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne]

theorem oneDimProjector_preserves_dissipativity {U : Set E} {H : E → ℝ} {x e : E}
    (hx : x ∈ U) (hne : fderiv ℝ H x e ≠ 0) :
    PreservesDissipativityAt U H (oneDimProjector H x e) x := by
  intro Q _ hQ_diss
  rw [oneDimProjector_preserves_fderiv hne (Q x)]
  exact hQ_diss x hx

/-- **Theorem 4 (`\label{Theor1Dpro}`, Eq. `\eqref{1Dprojector}`)**: For a one-dimensional
tangent subspace $T_x M = \mathbb{R} e$ with $D_x H(e) \ne 0$, a linear projector
$\mathcal{P}_x : E \to T_x M$ preserves dissipativity for all $C^1$ dissipative vector fields on
$U$ if and only if $\mathcal{P}_x(Q) = \frac{D_x H(Q)}{D_x H(e)} e$ (equivalently,
$\ker \mathcal{P}_x = \ker D_x H$). -/
theorem oneDim_projector_preserves_dissipativity_iff [FiniteDimensional ℝ E]
    {U : Set E} {H : E → ℝ} (hH : StronglyConvexLyapunov U H)
    {x : E} (hx : x ∈ U) {e : E} (hne : fderiv ℝ H x e ≠ 0)
    {P : E →ₗ[ℝ] E} (hP : IsLinearProjectorOnto (Submodule.span ℝ {e}) P) :
    PreservesDissipativityAt U H P x ↔ P = oneDimProjector H x e := by
  refine ⟨fun hpres ↦ ?_, fun hEq ↦ hEq ▸ oneDimProjector_preserves_dissipativity hx hne⟩
  have he_fix : P e = e := hP.apply_eq_self (Submodule.subset_span (Set.mem_singleton _))
  have hl_exists : ∀ Q : E, ∃ c : ℝ, P Q = c • e := by
    intro Q
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hP.apply_mem Q)
    exact ⟨c, hc.symm⟩
  choose l hl using hl_exists
  have hl_e : l e = 1 := by
    have he_ne : e ≠ 0 := by intro h0; rw [h0, map_zero] at hne; exact hne rfl
    have h1 := hl e
    rw [he_fix] at h1
    exact smul_left_injective ℝ he_ne (h1.symm.trans (one_smul ℝ e).symm)
  -- Helper: any vector w with fderiv ℝ H x w < 0 satisfies fderiv ℝ H x (P w) ≤ 0
  have hneg_imp : ∀ w : E, fderiv ℝ H x w < 0 → fderiv ℝ H x (P w) ≤ 0 := by
    intro w hw_neg
    have hH_c2 : ContDiffAt ℝ 2 H x := hH.contDiffOn.contDiffAt (hH.isOpen.mem_nhds hx)
    have hFH_cont : ContinuousAt (fderiv ℝ H) x :=
      (ContDiffAt.fderiv_right hH_c2 (m := (1 : WithTop ℕ∞)) le_rfl).continuousAt
    have hcont : ContinuousAt (fun y ↦ fderiv ℝ H y w) x := hFH_cont.clm_apply continuousAt_const
    have hx_nhds : U ∈ 𝓝 x := hH.isOpen.mem_nhds hx
    have hev : ∀ᶠ y in 𝓝 x, fderiv ℝ H y w < 0 ∧ y ∈ U :=
      (hcont.eventually_lt continuousAt_const hw_neg).and hx_nhds
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨r, hr_pos, hr_prop⟩ := hev
    obtain ⟨Q_ext, hQ_c1, hQ_diss, hQ_eq⟩ :=
      extend_dissipative_vectorField hH (isCompact_closedBall x (r / 2)) Metric.isOpen_ball
        (Metric.closedBall_subset_ball (half_lt_self hr_pos))
        (fun y hy ↦ (hr_prop hy).2)
        (fun _ _ ↦ contDiffWithinAt_const)
        (fun y hy ↦ (hr_prop hy).1.le)
    have hQx : Q_ext x = w := hQ_eq x (Metric.mem_closedBall_self (half_pos hr_pos).le)
    have hd := hpres Q_ext hQ_c1 hQ_diss
    rwa [hQx] at hd
  have hker_sub : ∀ v : E, fderiv ℝ H x v = 0 → l v = 0 := by
    intro v hv0
    rcases lt_or_gt_of_ne hne with hc_neg | hc_pos
    · have hforall : ∀ t : ℝ, fderiv ℝ H x e * (t * l v + 1) ≤ 0 := by
        intro t
        have hw : fderiv ℝ H x (t • v + e) < 0 := by
          rw [map_add, map_smul, smul_eq_mul, hv0, mul_zero, zero_add]
          exact hc_neg
        have hPw := hneg_imp (t • v + e) hw
        have hP_val : P (t • v + e) = (t * l v + 1) • e := by
          rw [map_add, map_smul, hl v, he_fix]
          module
        rw [hP_val, map_smul, smul_eq_mul, mul_comm] at hPw
        exact hPw
      by_contra hlv
      have h1 := hforall ((-2) / l v)
      rw [div_mul_cancel₀ _ hlv] at h1
      linarith [mul_pos_of_neg_of_neg hc_neg (show (-2 : ℝ) + 1 < 0 by norm_num)]
    · have hforall : ∀ t : ℝ, fderiv ℝ H x e * (t * l v - 1) ≤ 0 := by
        intro t
        have hw : fderiv ℝ H x (t • v - e) < 0 := by
          rw [map_sub, map_smul, smul_eq_mul, hv0, mul_zero, zero_sub]
          linarith
        have hPw := hneg_imp (t • v - e) hw
        have hP_val : P (t • v - e) = (t * l v - 1) • e := by
          rw [map_sub, map_smul, hl v, he_fix]
          module
        rw [hP_val, map_smul, smul_eq_mul, mul_comm] at hPw
        exact hPw
      by_contra hlv
      have h1 := hforall (2 / l v)
      rw [div_mul_cancel₀ _ hlv] at h1
      linarith [mul_pos hc_pos (show (0 : ℝ) < 2 - 1 by norm_num)]
  ext Q
  let α : ℝ := fderiv ℝ H x Q / fderiv ℝ H x e
  have hdiff_ker : fderiv ℝ H x (Q - α • e) = 0 := by
    rw [map_sub, map_smul, smul_eq_mul]
    dsimp [α]
    rw [div_mul_cancel₀ _ hne, sub_self]
  have hP_diff : P (Q - α • e) = 0 := by
    rw [hl (Q - α • e), hker_sub _ hdiff_ker, zero_smul]
  rw [map_sub, sub_eq_zero, map_smul, he_fix] at hP_diff
  exact hP_diff

/-- Coordinate formula for the one-dimensional curve projector (`Section 3.4`, Eqs. (331)–(337)):
for a curve $\gamma : \mathbb{R} \to \mathbb{R}^n$,
$(\mathcal{P}_{\gamma(p)} Q)_i = \dot{\gamma}_i(p)
  \frac{\sum_j \frac{\partial H}{\partial x_j} Q_j}
       {\sum_j \frac{\partial H}{\partial x_j} \dot{\gamma}_j(p)}$. -/
theorem oneDim_curve_projector_coord {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n))
    (p : ℝ) (Q : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    oneDimProjector H (γ p) (deriv γ p) Q i =
      deriv γ p i *
        ((∑ j : Fin n, fderiv ℝ H (γ p) (EuclideanSpace.single j 1) * Q j) /
         (∑ j : Fin n, fderiv ℝ H (γ p) (EuclideanSpace.single j 1) * deriv γ p j)) := by
  have hv_sum : ∀ v : EuclideanSpace ℝ (Fin n),
      v = ∑ j : Fin n, v j • EuclideanSpace.single j 1 := by
    intro v
    ext k
    simp [Pi.single_apply]
  have hcoord : ∀ v : EuclideanSpace ℝ (Fin n),
      fderiv ℝ H (γ p) v = ∑ j : Fin n, fderiv ℝ H (γ p) (EuclideanSpace.single j 1) * v j := by
    intro v
    conv_lhs => rw [hv_sum v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  simp only [oneDimProjector, LinearMap.coe_mk, AddHom.coe_mk, PiLp.smul_apply, smul_eq_mul,
    hcoord Q, hcoord (deriv γ p), mul_comm]

end OneDimensional


end Papers.arxiv_2410_11889
