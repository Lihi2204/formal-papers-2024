module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zecheng Gan, Xuanzhao Gao, Jiuyang Liang,
   Zhenli Xu, "Random Batch Ewald Method for Dielectrically Confined Coulomb Systems",
   arXiv:2405.06333 (v1), https://arxiv.org/abs/2405.06333. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06333.LangevinConvergence
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic

/-!
# Section 2.4 Batch Scaling, Non-Vacuity Witness, and Section 4 Benchmark Observables

This module establishes:
1. **Batch-Size Scaling Corollary (`cor_langevin_rbe2d_batch_rate`)** and **Joint Non-Vacuity of
   Theorem 2.4 (`langevin_rbe_convergence_nonvacuous`)**: constructs an explicit interacting
   $N = 2$ particle system on $[0, 1]$ with positive masses ($m_i = 1$), friction ($\gamma = 1$),
   temperature ($k_{\mathrm{B}} = 1, T = 1$), non-constant bounded Lipschitz inter-particle force,
   6-dimensional standard Gaussian Wiener increments, and RBE2D wavevector batch fluctuations
   sampled from `rbeWavevectorPMF` on a product probability space.
2. **Section 4 (`\label{sec::numerical}`, `new.tex:796--891`)**:
   - Purely repulsive shifted-truncated Weeks--Chandler--Andersen Lennard-Jones potential
     (`shiftedLennardJones_nonneg`, `shiftedLennardJones_at_cutoff`,
     `continuousOn_shiftedLennardJones`, Eq. 4.1);
   - Wasserstein-2 coupling characterization on `TauCeti.wassersteinEDist 2`
     (`wassersteinEDist_two_real_eq`, Eq. 4.2);
   - Parallel strong scaling efficiency (`strongScalingEfficiency_properties`, Eq. 4.3
     `\label{eq::etau}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_06333

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators Topology NNReal ENNReal RealInnerProductSpace

/-! ### 1. Batch-size scaling corollary and joint non-vacuity witness for Theorem 2.4 -/

/-- **Corollary (Section 2.4 & Section 3.4, `new.tex:461, 763--764`): $\mathcal{O}(\sqrt{\Delta t /
P})$ Strong Convergence Rate under Batch Scaling $\Lambda = \Lambda_0 / P$**:
When the step force-fluctuation variance satisfies $\mathbb{E}[\|\bm{\Xi}_{k, i}\|^2] \le
\Lambda_0 / P$ (established uniformly in $L_z$ by `thm_rbe_variance_le_slab_uniform` for
homogeneous RBE2D and by `thm_dielectric_rbe_unbiased_and_variance` for dielectrically confined
RBE2D), the strong root-mean-square error over $[0, t_{\mathrm{MD}}]$ scales as
$C(t_{\mathrm{MD}}) \sqrt{\Lambda_0 \Delta t / P}$. -/
theorem cor_langevin_rbe2d_batch_rate {N : ℕ} (hN : 0 < N) {tMD : ℝ} (htMD : 0 < tMD)
    {m : Fin N → ℝ} {m_min : ℝ} (hm_pos : 0 < m_min) (hm_le : ∀ i, m_min ≤ m i)
    {γ : ℝ} (hγ : 0 ≤ γ)
    {F : Fin N → (Fin N → EuclideanSpace ℝ (Fin 3)) → EuclideanSpace ℝ (Fin 3)}
    {M_F L_F : ℝ} (hF_bdd : ∀ i x, ‖F i x‖ ≤ M_F)
    (hF_lip : ∀ x y, ∑ i, ‖F i x - F i y‖ ^ 2 ≤ L_F ^ 2 * ∑ i, ‖x i - y i‖ ^ 2) :
    ∃ C > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {kB T : ℝ} {K P : ℕ} (_ : 1 ≤ K) {Λ₀ : ℝ}
      {W : Fin N → ℝ → Ω → EuclideanSpace ℝ (Fin 3)}
      {Ξ : Fin K → Fin N → Ω → EuclideanSpace ℝ (Fin 3)}
      {r v r_tilde v_tilde : ℝ → Ω → Fin N → EuclideanSpace ℝ (Fin 3)},
      let Δt := tMD / (K : ℝ)
      IsLangevinSolution tMD m γ kB T F W r v →
      IsRBELangevinSolution tMD K m γ kB T F W Ξ r v r_tilde v_tilde →
      (∀ k i, Integrable (Ξ k i) μ ∧ Integrable (fun ω ↦ ‖Ξ k i ω‖ ^ 2) μ ∧
        (∫ ω, Ξ k i ω ∂μ) = 0 ∧ (∫ ω, ‖Ξ k i ω‖ ^ 2 ∂μ) ≤ Λ₀ / (P : ℝ)) →
      (∀ (k : Fin K) (i : Fin N),
        (∫ ω, ⟪v ((k : ℝ) * Δt) ω i - v_tilde ((k : ℝ) * Δt) ω i, Ξ k i ω⟫ ∂μ) = 0) →
      ∀ t ∈ Icc 0 tMD,
        √((1 / (N : ℝ)) * ∑ i : Fin N,
          ∫ ω, (‖r t ω i - r_tilde t ω i‖ ^ 2 + ‖v t ω i - v_tilde t ω i‖ ^ 2) ∂μ) ≤
          C * √(Λ₀ * Δt / (P : ℝ)) := by
  obtain ⟨C, hC_pos, hconv⟩ :=
    thm_langevin_rbe_convergence hN htMD hm_pos hm_le hγ hF_bdd hF_lip
  refine ⟨C, hC_pos, ?_⟩
  intro Ω mΩ μ hprob kB T K P hK Λ₀ W Ξ r v r_tilde v_tilde Δt hSol hRBE hΞ hOrth t ht
  have hbound := (hconv hK hSol hRBE hΞ hOrth).1 t ht
  have heq : Λ₀ / (P : ℝ) * Δt = Λ₀ * Δt / (P : ℝ) := div_mul_eq_mul_div Λ₀ (P : ℝ) Δt
  rwa [heq] at hbound

private lemma measurable_vec3 {α : Type*} [MeasurableSpace α] {fx fy fz : α → ℝ}
    (hx : Measurable fx) (hy : Measurable fy) (hz : Measurable fz) :
    Measurable (fun a ↦ vec3 (fx a) (fy a) (fz a)) :=
  (continuous_vec3 continuous_fst (continuous_fst.comp continuous_snd)
    (continuous_snd.comp continuous_snd)).measurable.comp (hx.prodMk (hy.prodMk hz))

private lemma intervalIntegral_vec3 {fx fy fz : ℝ → ℝ} {s t : ℝ}
    (hfx : Continuous fx) (hfy : Continuous fy) (hfz : Continuous fz) :
    (∫ u in s..t, vec3 (fx u) (fy u) (fz u)) =
      vec3 (∫ u in s..t, fx u) (∫ u in s..t, fy u) (∫ u in s..t, fz u) := by
  let e0 : EuclideanSpace ℝ (Fin 3) := vec3 1 0 0
  let e1 : EuclideanSpace ℝ (Fin 3) := vec3 0 1 0
  let e2 : EuclideanSpace ℝ (Fin 3) := vec3 0 0 1
  have hdecomp : ∀ u, vec3 (fx u) (fy u) (fz u) = fx u • e0 + fy u • e1 + fz u • e2 := fun u ↦ by
    apply ext_coord <;> simp [e0, e1, e2]
  have hi0 : IntervalIntegrable (fun u ↦ fx u • e0) volume s t :=
    (hfx.smul (continuous_const : Continuous fun _ : ℝ ↦ e0)).intervalIntegrable (μ := volume) s t
  have hi1 : IntervalIntegrable (fun u ↦ fy u • e1) volume s t :=
    (hfy.smul (continuous_const : Continuous fun _ : ℝ ↦ e1)).intervalIntegrable (μ := volume) s t
  have hi2 : IntervalIntegrable (fun u ↦ fz u • e2) volume s t :=
    (hfz.smul (continuous_const : Continuous fun _ : ℝ ↦ e2)).intervalIntegrable (μ := volume) s t
  simp_rw [hdecomp]
  rw [intervalIntegral.integral_add (hi0.add hi1) hi2, intervalIntegral.integral_add hi0 hi1,
    intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const,
    intervalIntegral.integral_smul_const]
  apply ext_coord <;> simp [e0, e1, e2]

private def velConst (b t : ℝ) : ℝ := (1 - Real.exp (-t)) * b

private def posConst (r0 b t : ℝ) : ℝ := r0 + (t + Real.exp (-t) - 1) * b

private lemma velConst_posConst_props (r0 b : ℝ) :
    velConst b 0 = 0 ∧ posConst r0 b 0 = r0 ∧
    Continuous (velConst b) ∧ Continuous (posConst r0 b) ∧
    (∀ t, HasDerivAt (velConst b) (b - velConst b t) t) ∧
    (∀ t, HasDerivAt (posConst r0 b) (velConst b t) t) := by
  have hc_v : Continuous (velConst b) :=
    ((continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ)).sub
      (Real.continuous_exp.comp continuous_neg)).mul
      (continuous_const : Continuous fun _ : ℝ ↦ b)
  have hc_p : Continuous (posConst r0 b) :=
    (continuous_const : Continuous fun _ : ℝ ↦ r0).add
      (((continuous_id.add (Real.continuous_exp.comp continuous_neg)).sub
        (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ))).mul
        (continuous_const : Continuous fun _ : ℝ ↦ b))
  have hd_v : ∀ t, HasDerivAt (velConst b) (b - velConst b t) t := fun t ↦ by
    have h1 : HasDerivAt (fun u ↦ 1 - Real.exp (-u)) (0 - Real.exp (-t) * (-1)) t :=
      (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).neg.exp)
    exact (h1.mul_const b).congr_deriv (by dsimp [velConst]; ring)
  have hd_p : ∀ t, HasDerivAt (posConst r0 b) (velConst b t) t := fun t ↦ by
    have h1 : HasDerivAt (fun u ↦ u + Real.exp (-u) - 1) (1 + Real.exp (-t) * (-1) - 0) t :=
      ((hasDerivAt_id t).add ((hasDerivAt_id t).neg.exp)).sub (hasDerivAt_const t (1 : ℝ))
    exact ((h1.mul_const b).const_add r0).congr_deriv (by dsimp [velConst]; ring)
  exact ⟨by simp [velConst], by simp [posConst], hc_v, hc_p, hd_v, hd_p⟩

private def forceX (b0 b1 u : ℝ) : ℝ :=
  Real.sin (posConst 0 b0 u - posConst 1 b1 u)

private def velSin (b0 b1 t : ℝ) : ℝ :=
  Real.exp (-t) * ∫ u in (0 : ℝ)..t, Real.exp u * forceX b0 b1 u

private def posSin (b0 b1 t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, velSin b0 b1 u

private def velX (bx b0 b1 t : ℝ) : ℝ :=
  velSin b0 b1 t + velConst bx t

private def posX (x0 bx b0 b1 t : ℝ) : ℝ :=
  posSin b0 b1 t + posConst x0 bx t

private lemma velX_posX_props (x0 bx b0 b1 : ℝ) :
    velX bx b0 b1 0 = 0 ∧ posX x0 bx b0 b1 0 = x0 ∧
    Continuous (forceX b0 b1) ∧ Continuous (velX bx b0 b1) ∧ Continuous (posX x0 bx b0 b1) ∧
    (∀ t, HasDerivAt (velX bx b0 b1) (forceX b0 b1 t + bx - velX bx b0 b1 t) t) ∧
    (∀ t, HasDerivAt (posX x0 bx b0 b1) (velX bx b0 b1 t) t) := by
  have hc_f : Continuous (forceX b0 b1) :=
    Real.continuous_sin.comp
      ((velConst_posConst_props 0 b0).2.2.2.1.sub (velConst_posConst_props 1 b1).2.2.2.1)
  have hc_in : Continuous (fun u : ℝ ↦ Real.exp u * forceX b0 b1 u) :=
    Real.continuous_exp.mul hc_f
  have hd_vs : ∀ t, HasDerivAt (velSin b0 b1) (forceX b0 b1 t - velSin b0 b1 t) t := fun t ↦ by
    have hI := intervalIntegral.integral_hasDerivAt_right
      (hc_in.intervalIntegrable (μ := volume) 0 t)
      (hc_in.stronglyMeasurableAtFilter volume (𝓝 t)) hc_in.continuousAt
    have he : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    refine (he.mul hI).congr_deriv ?_
    dsimp [velSin]
    have hexp : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linear_combination forceX b0 b1 t * hexp
  have hc_vs : Continuous (velSin b0 b1) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hd_vs t).continuousAt
  have hd_ps : ∀ t, HasDerivAt (posSin b0 b1) (velSin b0 b1 t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hc_vs.intervalIntegrable (μ := volume) 0 t)
      (hc_vs.stronglyMeasurableAtFilter volume (𝓝 t)) hc_vs.continuousAt
  have hc_ps : Continuous (posSin b0 b1) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hd_ps t).continuousAt
  have hp_c := velConst_posConst_props x0 bx
  have hd_v : ∀ t, HasDerivAt (velX bx b0 b1) (forceX b0 b1 t + bx - velX bx b0 b1 t) t :=
    fun t ↦ ((hd_vs t).add (hp_c.2.2.2.2.1 t)).congr_deriv (by dsimp [velX]; ring)
  have hd_p : ∀ t, HasDerivAt (posX x0 bx b0 b1) (velX bx b0 b1 t) t :=
    fun t ↦ (hd_ps t).add (hp_c.2.2.2.2.2 t)
  exact ⟨by simp [velX, velSin, velConst], by simp [posX, posSin, posConst],
    hc_f, hc_vs.add hp_c.2.2.1, hc_ps.add hp_c.2.2.2.1, hd_v, hd_p⟩

private lemma continuous_velSin :
    Continuous (fun p : ℝ × (ℝ × ℝ) ↦ velSin p.2.1 p.2.2 p.1) := by
  have hc_p0 : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ posConst 0 q.1.1 q.2) :=
    (continuous_const : Continuous fun _ : (ℝ × ℝ) × ℝ ↦ (0 : ℝ)).add
      (((continuous_snd.add (Real.continuous_exp.comp continuous_snd.neg)).sub
        (continuous_const : Continuous fun _ : (ℝ × ℝ) × ℝ ↦ (1 : ℝ))).mul
        (continuous_fst.comp continuous_fst))
  have hc_p1 : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ posConst 1 q.1.2 q.2) :=
    (continuous_const : Continuous fun _ : (ℝ × ℝ) × ℝ ↦ (1 : ℝ)).add
      (((continuous_snd.add (Real.continuous_exp.comp continuous_snd.neg)).sub
        (continuous_const : Continuous fun _ : (ℝ × ℝ) × ℝ ↦ (1 : ℝ))).mul
        (continuous_snd.comp continuous_fst))
  have hc_in : Continuous (Function.uncurry fun (a : ℝ × ℝ) (u : ℝ) ↦
      Real.exp u * forceX a.1 a.2 u) :=
    (Real.continuous_exp.comp continuous_snd).mul (Real.continuous_sin.comp (hc_p0.sub hc_p1))
  have hI1 : Continuous (fun q : (ℝ × ℝ) × ℝ ↦
      ∫ u in (0 : ℝ)..q.2, Real.exp u * forceX q.1.1 q.1.2 u) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous hc_in
  exact (Real.continuous_exp.comp continuous_fst.neg).mul (hI1.comp continuous_swap)

private lemma continuous_posSin :
    Continuous (fun p : ℝ × (ℝ × ℝ) ↦ posSin p.2.1 p.2.2 p.1) := by
  have hc_vel_unc : Continuous (Function.uncurry fun (a : ℝ × ℝ) (u : ℝ) ↦ velSin a.1 a.2 u) :=
    continuous_velSin.comp continuous_swap
  have hI2 : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ ∫ u in (0 : ℝ)..q.2, velSin q.1.1 q.1.2 u) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous hc_vel_unc
  exact (hI2.comp continuous_swap).congr fun _ ↦ rfl

private lemma measurable_velX_posX {α : Type*} [MeasurableSpace α] (x0 : ℝ)
    {ft fbx fb0 fb1 : α → ℝ} (ht : Measurable ft) (hbx : Measurable fbx)
    (hb0 : Measurable fb0) (hb1 : Measurable fb1) :
    Measurable (fun a ↦ velX (fbx a) (fb0 a) (fb1 a) (ft a)) ∧
    Measurable (fun a ↦ posX x0 (fbx a) (fb0 a) (fb1 a) (ft a)) := by
  have hm_tup : Measurable (fun a : α ↦ (ft a, (fb0 a, fb1 a))) := ht.prodMk (hb0.prodMk hb1)
  have hm_vc : Measurable (fun a : α ↦ velConst (fbx a) (ft a)) :=
    ((measurable_const : Measurable fun _ : α ↦ (1 : ℝ)).sub
      (Real.measurable_exp.comp ht.neg)).mul hbx
  have hm_pc : Measurable (fun a : α ↦ posConst x0 (fbx a) (ft a)) :=
    (measurable_const : Measurable fun _ : α ↦ x0).add
      (((ht.add (Real.measurable_exp.comp ht.neg)).sub
        (measurable_const : Measurable fun _ : α ↦ (1 : ℝ))).mul hbx)
  exact ⟨(continuous_velSin.measurable.comp hm_tup).add hm_vc,
    (continuous_posSin.measurable.comp hm_tup).add hm_pc⟩

private lemma scalar_langevin_step {x0 bx b0 b1 y0 by_i z0 bz_i c_w wx wy wz s t : ℝ} :
    let v_vec := fun u ↦ vec3 (velX bx b0 b1 u) (velConst by_i u) (velConst bz_i u)
    let r_vec := fun u ↦ vec3 (posX x0 bx b0 b1 u) (posConst y0 by_i u) (posConst z0 bz_i u)
    r_vec t - r_vec s = (∫ u in s..t, v_vec u) ∧
    v_vec t - v_vec s =
      (∫ u in s..t, (vec3 (forceX b0 b1 u + (bx - c_w * wx)) (by_i - c_w * wy) (bz_i - c_w * wz) -
        (1 : ℝ) • v_vec u)) + c_w • (t • vec3 wx wy wz - s • vec3 wx wy wz) := by
  intro v_vec r_vec
  have hpx := velX_posX_props x0 bx b0 b1
  have hpy := velConst_posConst_props y0 by_i
  have hpz := velConst_posConst_props z0 bz_i
  refine ⟨?_, ?_⟩
  · dsimp [r_vec, v_vec]
    rw [intervalIntegral_vec3 hpx.2.2.2.1 hpy.2.2.1 hpz.2.2.1]
    have hx := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ hpx.2.2.2.2.2.2 u) (hpx.2.2.2.1.intervalIntegrable (μ := volume) s t)
    have hy := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ hpy.2.2.2.2.2 u) (hpy.2.2.1.intervalIntegrable (μ := volume) s t)
    have hz := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ hpz.2.2.2.2.2 u) (hpz.2.2.1.intervalIntegrable (μ := volume) s t)
    apply ext_coord <;> simp [hx, hy, hz]
  · have hvec_sub : ∀ u,
        vec3 (forceX b0 b1 u + (bx - c_w * wx)) (by_i - c_w * wy) (bz_i - c_w * wz) -
          (1 : ℝ) • v_vec u =
        vec3 ((forceX b0 b1 u + bx - velX bx b0 b1 u) - c_w * wx)
          ((by_i - velConst by_i u) - c_w * wy)
          ((bz_i - velConst bz_i u) - c_w * wz) := fun u ↦ by
      dsimp [v_vec]
      apply ext_coord <;> simp <;> ring
    simp_rw [hvec_sub]
    have hcx : Continuous (fun u ↦ (forceX b0 b1 u + bx - velX bx b0 b1 u) - c_w * wx) :=
      ((hpx.2.2.1.add (continuous_const : Continuous fun _ : ℝ ↦ bx)).sub hpx.2.2.2.1).sub
        (continuous_const : Continuous fun _ : ℝ ↦ c_w * wx)
    have hcy : Continuous (fun u ↦ (by_i - velConst by_i u) - c_w * wy) :=
      ((continuous_const : Continuous fun _ : ℝ ↦ by_i).sub hpy.2.2.1).sub
        (continuous_const : Continuous fun _ : ℝ ↦ c_w * wy)
    have hcz : Continuous (fun u ↦ (bz_i - velConst bz_i u) - c_w * wz) :=
      ((continuous_const : Continuous fun _ : ℝ ↦ bz_i).sub hpz.2.2.1).sub
        (continuous_const : Continuous fun _ : ℝ ↦ c_w * wz)
    rw [intervalIntegral_vec3 hcx hcy hcz]
    have hx : (∫ u in s..t, ((forceX b0 b1 u + bx - velX bx b0 b1 u) - c_w * wx)) =
        (velX bx b0 b1 t - velX bx b0 b1 s) - (t - s) * (c_w * wx) := by
      have hd1 : IntervalIntegrable (fun u ↦ forceX b0 b1 u + bx - velX bx b0 b1 u) volume s t :=
        ((hpx.2.2.1.add (continuous_const : Continuous fun _ : ℝ ↦ bx)).sub
          hpx.2.2.2.1).intervalIntegrable (μ := volume) s t
      rw [intervalIntegral.integral_sub hd1 (intervalIntegrable_const (c := c_w * wx)),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hpx.2.2.2.2.2.1 u) hd1,
        intervalIntegral.integral_const, smul_eq_mul]
    have hy : (∫ u in s..t, ((by_i - velConst by_i u) - c_w * wy)) =
        (velConst by_i t - velConst by_i s) - (t - s) * (c_w * wy) := by
      have hd1 : IntervalIntegrable (fun u ↦ by_i - velConst by_i u) volume s t :=
        ((continuous_const : Continuous fun _ : ℝ ↦ by_i).sub hpy.2.2.1).intervalIntegrable
          (μ := volume) s t
      rw [intervalIntegral.integral_sub hd1 (intervalIntegrable_const (c := c_w * wy)),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hpy.2.2.2.2.1 u) hd1,
        intervalIntegral.integral_const, smul_eq_mul]
    have hz : (∫ u in s..t, ((bz_i - velConst bz_i u) - c_w * wz)) =
        (velConst bz_i t - velConst bz_i s) - (t - s) * (c_w * wz) := by
      have hd1 : IntervalIntegrable (fun u ↦ bz_i - velConst bz_i u) volume s t :=
        ((continuous_const : Continuous fun _ : ℝ ↦ bz_i).sub hpz.2.2.1).intervalIntegrable
          (μ := volume) s t
      rw [intervalIntegral.integral_sub hd1 (intervalIntegrable_const (c := c_w * wz)),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hpz.2.2.2.2.1 u) hd1,
        intervalIntegral.integral_const, smul_eq_mul]
    dsimp [v_vec]
    apply ext_coord <;> simp [hx, hy, hz] <;> ring

/-- **Joint Non-Vacuity Witness for Theorem 2.4 (`thm_langevin_rbe_convergence`)**:
Constructs an explicit $N = 2$ particle system on $[0, 1]$ with positive masses ($m_i = 1$),
friction ($\gamma = 1$), temperature ($k_{\mathrm{B}} = 1, T = 1$), non-constant inter-particle
bounded Lipschitz force $F_i(\bm{x}) = (\sin(y_0 - y_1), 0, 0)$ ($M_F = 1, L_F = 2$), genuine
6-dimensional standard Gaussian Wiener increments, and genuine RBE2D wavevector batch force
fluctuation $\bm{\Xi}$ sampled from `rbeWavevectorPMF` on a product probability space `(Ω, μ)`. -/
theorem langevin_rbe_convergence_nonvacuous :
    let N : ℕ := 2
    let tMD : ℝ := 1
    let K : ℕ := 1
    let m : Fin N → ℝ := fun _ ↦ 1
    let γ : ℝ := 1
    let kB : ℝ := 1
    let T : ℝ := 1
    let F : Fin N → (Fin N → EuclideanSpace ℝ (Fin 3)) → EuclideanSpace ℝ (Fin 3) :=
      fun _ x ↦ vec3 (Real.sin (coordY (x 0) - coordY (x 1))) 0 0
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Λ : ℝ) (W : Fin N → ℝ → Ω → EuclideanSpace ℝ (Fin 3))
      (Ξ : Fin K → Fin N → Ω → EuclideanSpace ℝ (Fin 3))
      (r v r_tilde v_tilde : ℝ → Ω → Fin N → EuclideanSpace ℝ (Fin 3)),
      0 < Λ ∧
      (∀ i x, ‖F i x‖ ≤ 1) ∧
      (∀ x y, ∑ i, ‖F i x - F i y‖ ^ 2 ≤ (2 : ℝ) ^ 2 * ∑ i, ‖x i - y i‖ ^ 2) ∧
      IsLangevinSolution tMD m γ kB T F W r v ∧
      IsRBELangevinSolution tMD K m γ kB T F W Ξ r v r_tilde v_tilde ∧
      (∀ k i, Integrable (Ξ k i) μ ∧ Integrable (fun ω ↦ ‖Ξ k i ω‖ ^ 2) μ ∧
        (∫ ω, Ξ k i ω ∂μ) = 0 ∧ (∫ ω, ‖Ξ k i ω‖ ^ 2 ∂μ) ≤ Λ) ∧
      (∀ (k : Fin K) (i : Fin N),
        (∫ ω, ⟪v ((k : ℝ) * (tMD / (K : ℝ))) ω i -
          v_tilde ((k : ℝ) * (tMD / (K : ℝ))) ω i, Ξ k i ω⟫ ∂μ) = 0) := by
  intro N tMD K m γ kB T F
  have h2pi : 0 < (2 * π : ℝ) := by positivity
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  let Ω1 := (Fin 2 × Fin 3) → ℝ
  let Ω2 := Fin 1 → {n : ℤ × ℤ × ℤ // n ≠ 0}
  let μ1 : Measure Ω1 := Measure.pi (fun _ : Fin 2 × Fin 3 ↦ gaussianReal 0 1)
  let μ2 : Measure Ω2 := Measure.pi (fun _ : Fin 1 ↦ (rbeWavevectorPMF h2pi h2pi h2pi h1).toMeasure)
  let Ω := Ω1 × Ω2
  let μ : Measure Ω := μ1.prod μ2
  let q_ref : Fin 2 → ℝ := ![1, -1]
  let y0_ref : Fin 2 → ℝ := ![0, 1]
  let z0_ref : Fin 2 → ℝ := ![1 / 4, 3 / 4]
  let r_ref : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun i ↦ vec3 0 (y0_ref i) (z0_ref i)
  let W : Fin 2 → ℝ → Ω → EuclideanSpace ℝ (Fin 3) :=
    fun i t ω ↦ t • vec3 (ω.1 (i, 0)) (ω.1 (i, 1)) (ω.1 (i, 2))
  let Ξ : Fin 1 → Fin 2 → Ω → EuclideanSpace ℝ (Fin 3) := fun _ i ω ↦
    rbeForceFluctuation (2 * π) (2 * π) (2 * π) 1 (fun l ↦ ω.2 l) q_ref r_ref i
  let bx_ex : Fin 2 → Ω → ℝ := fun i ω ↦ √2 * ω.1 (i, 0)
  let by_ex : Fin 2 → Ω → ℝ := fun i ω ↦ √2 * ω.1 (i, 1)
  let bz_ex : Fin 2 → Ω → ℝ := fun i ω ↦ √2 * ω.1 (i, 2)
  let bx_rbe : Fin 2 → Ω → ℝ := fun i ω ↦ coordX (Ξ 0 i ω) + √2 * ω.1 (i, 0)
  let by_rbe : Fin 2 → Ω → ℝ := fun i ω ↦ coordY (Ξ 0 i ω) + √2 * ω.1 (i, 1)
  let bz_rbe : Fin 2 → Ω → ℝ := fun i ω ↦ coordZ (Ξ 0 i ω) + √2 * ω.1 (i, 2)
  let v : ℝ → Ω → Fin 2 → EuclideanSpace ℝ (Fin 3) := fun t ω i ↦
    vec3 (velX (bx_ex i ω) (by_ex 0 ω) (by_ex 1 ω) t)
      (velConst (by_ex i ω) t) (velConst (bz_ex i ω) t)
  let r : ℝ → Ω → Fin 2 → EuclideanSpace ℝ (Fin 3) := fun t ω i ↦
    vec3 (posX 0 (bx_ex i ω) (by_ex 0 ω) (by_ex 1 ω) t)
      (posConst (y0_ref i) (by_ex i ω) t) (posConst (z0_ref i) (bz_ex i ω) t)
  let v_tilde : ℝ → Ω → Fin 2 → EuclideanSpace ℝ (Fin 3) := fun t ω i ↦
    vec3 (velX (bx_rbe i ω) (by_rbe 0 ω) (by_rbe 1 ω) t)
      (velConst (by_rbe i ω) t) (velConst (bz_rbe i ω) t)
  let r_tilde : ℝ → Ω → Fin 2 → EuclideanSpace ℝ (Fin 3) := fun t ω i ↦
    vec3 (posX 0 (bx_rbe i ω) (by_rbe 0 ω) (by_rbe 1 ω) t)
      (posConst (y0_ref i) (by_rbe i ω) t) (posConst (z0_ref i) (bz_rbe i ω) t)
  let Λ : ℝ := max (∫ ω, ‖Ξ 0 0 ω‖ ^ 2 ∂μ) (∫ ω, ‖Ξ 0 1 ω‖ ^ 2 ∂μ) + 1
  have hΛ_pos : 0 < Λ := by
    have hnn : 0 ≤ ∫ ω, ‖Ξ 0 0 ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hle : (∫ ω, ‖Ξ 0 0 ω‖ ^ 2 ∂μ) ≤
        max (∫ ω, ‖Ξ 0 0 ω‖ ^ 2 ∂μ) (∫ ω, ‖Ξ 0 1 ω‖ ^ 2 ∂μ) := le_max_left _ _
    dsimp [Λ]; linarith
  have hF_bdd : ∀ i x, ‖F i x‖ ≤ 1 := fun i x ↦ by
    dsimp [F]
    have hsq : ‖vec3 (Real.sin (coordY (x 0) - coordY (x 1))) 0 0‖ ^ 2 ≤ 1 ^ 2 := by
      rw [norm_sq_vec3]
      have hs := Real.abs_sin_le_one (coordY (x 0) - coordY (x 1))
      have hs2 := pow_le_pow_left₀ (abs_nonneg _) hs 2
      rw [sq_abs] at hs2; linarith
    have hs := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq zero_le_one] at hs
  have hF_lip : ∀ x y, ∑ i, ‖F i x - F i y‖ ^ 2 ≤ (2 : ℝ) ^ 2 * ∑ i, ‖x i - y i‖ ^ 2 := by
    intro x y
    have hsin_lip : |Real.sin (coordY (x 0) - coordY (x 1)) -
        Real.sin (coordY (y 0) - coordY (y 1))| ≤ ‖x 0 - y 0‖ + ‖x 1 - y 1‖ := by
      have h1 := Real.abs_sin_sub_sin_le (coordY (x 0) - coordY (x 1))
        (coordY (y 0) - coordY (y 1))
      have h2 : |(coordY (x 0) - coordY (x 1)) - (coordY (y 0) - coordY (y 1))| ≤
          |coordY (x 0 - y 0)| + |coordY (x 1 - y 1)| := by
        rw [coordY_sub, coordY_sub]
        have hrew : (coordY (x 0) - coordY (x 1)) - (coordY (y 0) - coordY (y 1)) =
            (coordY (x 0) - coordY (y 0)) - (coordY (x 1) - coordY (y 1)) := by ring
        rw [hrew]; exact abs_sub _ _
      have hc_bound : ∀ z : EuclideanSpace ℝ (Fin 3), |coordY z| ≤ ‖z‖ := fun z ↦ by
        have hsq : |coordY z| ^ 2 ≤ ‖z‖ ^ 2 := by
          rw [sq_abs, norm_sq_eq_coord]
          nlinarith [sq_nonneg (coordX z), sq_nonneg (coordZ z)]
        have hs := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq (norm_nonneg z)] at hs
      linarith [hc_bound (x 0 - y 0), hc_bound (x 1 - y 1)]
    have hdiff_vec : ∀ i, ‖F i x - F i y‖ ^ 2 ≤ 2 * (‖x 0 - y 0‖ ^ 2 + ‖x 1 - y 1‖ ^ 2) :=
      fun i ↦ by
        dsimp [F]
        have hv : vec3 (Real.sin (coordY (x 0) - coordY (x 1))) 0 0 -
            vec3 (Real.sin (coordY (y 0) - coordY (y 1))) 0 0 =
            vec3 (Real.sin (coordY (x 0) - coordY (x 1)) -
              Real.sin (coordY (y 0) - coordY (y 1))) 0 0 := by
          apply ext_coord <;> simp
        rw [hv, norm_sq_vec3]
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hsin_lip 2
        rw [sq_abs] at hsq
        nlinarith [sq_nonneg (‖x 0 - y 0‖ - ‖x 1 - y 1‖)]
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    linarith [hdiff_vec 0, hdiff_vec 1]
  have hm_gauss : ∀ (i : Fin 2) (c : Fin 3), Measurable (fun ω : Ω ↦ ω.1 (i, c)) :=
    fun i c ↦ (measurable_pi_apply (i, c)).comp measurable_fst
  have hm_bx_ex : ∀ i, Measurable (bx_ex i) := fun i ↦ measurable_const.mul (hm_gauss i 0)
  have hm_by_ex : ∀ i, Measurable (by_ex i) := fun i ↦ measurable_const.mul (hm_gauss i 1)
  have hm_bz_ex : ∀ i, Measurable (bz_ex i) := fun i ↦ measurable_const.mul (hm_gauss i 2)
  have hm_Ξ_coord : ∀ (g : EuclideanSpace ℝ (Fin 3) → ℝ) (i : Fin 2),
      Measurable (fun ω : Ω ↦ g (Ξ 0 i ω)) := fun g i ↦
    (Measurable.of_discrete (f := fun b : Ω2 ↦
      g (rbeForceFluctuation (2 * π) (2 * π) (2 * π) 1 b q_ref r_ref i))).comp measurable_snd
  have hm_bx_rbe : ∀ i, Measurable (bx_rbe i) :=
    fun i ↦ (hm_Ξ_coord coordX i).add (measurable_const.mul (hm_gauss i 0))
  have hm_by_rbe : ∀ i, Measurable (by_rbe i) :=
    fun i ↦ (hm_Ξ_coord coordY i).add (measurable_const.mul (hm_gauss i 1))
  have hm_bz_rbe : ∀ i, Measurable (bz_rbe i) :=
    fun i ↦ (hm_Ξ_coord coordZ i).add (measurable_const.mul (hm_gauss i 2))
  have hm_velConst : ∀ {fb : Ω → ℝ} (hb : Measurable fb),
      Measurable (fun p : ℝ × Ω ↦ velConst (fb p.2) p.1) := fun hb ↦
    ((measurable_const : Measurable fun _ : ℝ × Ω ↦ (1 : ℝ)).sub
      (Real.measurable_exp.comp measurable_fst.neg)).mul (hb.comp measurable_snd)
  have hm_posConst : ∀ (r0 : ℝ) {fb : Ω → ℝ} (_ : Measurable fb),
      Measurable (fun p : ℝ × Ω ↦ posConst r0 (fb p.2) p.1) := fun r0 {_} hb ↦
    (measurable_const : Measurable fun _ : ℝ × Ω ↦ r0).add
      ((((measurable_fst : Measurable (Prod.fst : ℝ × Ω → ℝ)).add
        (Real.measurable_exp.comp (measurable_fst : Measurable (Prod.fst : ℝ × Ω → ℝ)).neg)).sub
        (measurable_const : Measurable fun _ : ℝ × Ω ↦ (1 : ℝ))).mul (hb.comp measurable_snd))
  have hSol : IsLangevinSolution tMD m γ kB T F W r v := by
    rw [isLangevinSolution_iff]
    refine ⟨fun i ↦ ?_, fun i ω ↦ ?_, fun s t _ _ _ i ω ↦ ?_⟩
    · have hmvp := measurable_velX_posX (α := ℝ × Ω) 0 measurable_fst
        ((hm_bx_ex i).comp measurable_snd) ((hm_by_ex 0).comp measurable_snd)
        ((hm_by_ex 1).comp measurable_snd)
      exact ⟨measurable_vec3 hmvp.2
          (hm_posConst (y0_ref i) (hm_by_ex i)) (hm_posConst (z0_ref i) (hm_bz_ex i)),
        measurable_vec3 hmvp.1 (hm_velConst (hm_by_ex i)) (hm_velConst (hm_bz_ex i))⟩
    · have hpx := velX_posX_props 0 (bx_ex i ω) (by_ex 0 ω) (by_ex 1 ω)
      have hpy := velConst_posConst_props (y0_ref i) (by_ex i ω)
      have hpz := velConst_posConst_props (z0_ref i) (bz_ex i ω)
      exact ⟨(continuous_vec3 hpx.2.2.2.2.1 hpy.2.2.2.1 hpz.2.2.2.1).continuousOn,
        (continuous_vec3 hpx.2.2.2.1 hpy.2.2.1 hpz.2.2.1).continuousOn⟩
    · have hstep := scalar_langevin_step (x0 := 0) (bx := bx_ex i ω) (b0 := by_ex 0 ω)
        (b1 := by_ex 1 ω) (y0 := y0_ref i) (by_i := by_ex i ω) (z0 := z0_ref i)
        (bz_i := bz_ex i ω) (c_w := √2) (wx := ω.1 (i, 0)) (wy := ω.1 (i, 1))
        (wz := ω.1 (i, 2)) (s := s) (t := t)
      refine ⟨hstep.1, ?_⟩
      dsimp [m, γ, kB, T, W]
      rw [one_smul, show √(2 * 1 * 1 * 1) = (√2 : ℝ) by norm_num]
      have hint_eq : (fun u ↦ F i (r u ω) - (1 : ℝ) • v u ω i) =
          fun u ↦ vec3 (forceX (by_ex 0 ω) (by_ex 1 ω) u + (bx_ex i ω - √2 * ω.1 (i, 0)))
            (by_ex i ω - √2 * ω.1 (i, 1)) (bz_ex i ω - √2 * ω.1 (i, 2)) - (1 : ℝ) • v u ω i := by
        ext u
        dsimp [F, r, forceX, y0_ref, bx_ex, by_ex, bz_ex]
        simp [sub_self]
      rw [hint_eq]
      exact hstep.2
  have hRBE : IsRBELangevinSolution tMD K m γ kB T F W Ξ r v r_tilde v_tilde := by
    rw [isRBELangevinSolution_iff]
    refine ⟨fun i ↦ ?_, fun i ω ↦ ?_, fun ω i ↦ ?_, fun k s t _ _ _ i ω ↦ ?_⟩
    · have hmvp := measurable_velX_posX (α := ℝ × Ω) 0 measurable_fst
        ((hm_bx_rbe i).comp measurable_snd) ((hm_by_rbe 0).comp measurable_snd)
        ((hm_by_rbe 1).comp measurable_snd)
      exact ⟨measurable_vec3 hmvp.2
          (hm_posConst (y0_ref i) (hm_by_rbe i)) (hm_posConst (z0_ref i) (hm_bz_rbe i)),
        measurable_vec3 hmvp.1 (hm_velConst (hm_by_rbe i)) (hm_velConst (hm_bz_rbe i))⟩
    · have hpx := velX_posX_props 0 (bx_rbe i ω) (by_rbe 0 ω) (by_rbe 1 ω)
      have hpy := velConst_posConst_props (y0_ref i) (by_rbe i ω)
      have hpz := velConst_posConst_props (z0_ref i) (bz_rbe i ω)
      exact ⟨(continuous_vec3 hpx.2.2.2.2.1 hpy.2.2.2.1 hpz.2.2.2.1).continuousOn,
        (continuous_vec3 hpx.2.2.2.1 hpy.2.2.1 hpz.2.2.1).continuousOn⟩
    · dsimp [r_tilde, r, v_tilde, v]
      exact ⟨by apply ext_coord <;> simp [posX, posSin, posConst],
        by apply ext_coord <;> simp [velX, velSin, velConst]⟩
    · fin_cases k
      have hstep := scalar_langevin_step (x0 := 0) (bx := bx_rbe i ω) (b0 := by_rbe 0 ω)
        (b1 := by_rbe 1 ω) (y0 := y0_ref i) (by_i := by_rbe i ω) (z0 := z0_ref i)
        (bz_i := bz_rbe i ω) (c_w := √2) (wx := ω.1 (i, 0)) (wy := ω.1 (i, 1))
        (wz := ω.1 (i, 2)) (s := s) (t := t)
      refine ⟨hstep.1, ?_⟩
      dsimp [m, γ, kB, T, W]
      rw [one_smul, show √(2 * 1 * 1 * 1) = (√2 : ℝ) by norm_num]
      have hint_eq : (fun u ↦ F i (r_tilde u ω) + Ξ 0 i ω - (1 : ℝ) • v_tilde u ω i) =
          fun u ↦ vec3 (forceX (by_rbe 0 ω) (by_rbe 1 ω) u + (bx_rbe i ω - √2 * ω.1 (i, 0)))
            (by_rbe i ω - √2 * ω.1 (i, 1)) (bz_rbe i ω - √2 * ω.1 (i, 2)) -
            (1 : ℝ) • v_tilde u ω i := by
        funext u
        congr 1
        dsimp [F, r_tilde, forceX, y0_ref, bx_rbe, by_rbe, bz_rbe]
        apply ext_coord <;> simp
      rw [hint_eq]
      exact hstep.2
  have hΞ_props : ∀ k i, Integrable (Ξ k i) μ ∧ Integrable (fun ω ↦ ‖Ξ k i ω‖ ^ 2) μ ∧
      (∫ ω, Ξ k i ω ∂μ) = 0 ∧ (∫ ω, ‖Ξ k i ω‖ ^ 2 ∂μ) ≤ Λ := by
    intro k i
    fin_cases k
    have hbatch2 := rbe_iid_batch_nonvacuous h2pi h2pi h2pi h1 1
    let batch : Fin 1 → Ω → {n : ℤ × ℤ × ℤ // n ≠ 0} := fun l ω ↦ ω.2 l
    have hmp2 : MeasurePreserving (Prod.snd : Ω → Ω2) μ μ2 := MeasureTheory.measurePreserving_snd
    have hindep : iIndepFun batch μ := by
      have hi2 : iIndepFun (fun (l : Fin 1) (b : Ω2) ↦ b l) μ2 := hbatch2.2.1
      rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hi2 ⊢
      intro S sets hsets
      have hpre : (⋂ l ∈ S, batch l ⁻¹' sets l) =
          Prod.snd ⁻¹' (⋂ l ∈ S, (fun b : Ω2 ↦ b l) ⁻¹' sets l) := by
        ext ω; simp [batch]
      have hm_inter : MeasurableSet (⋂ l ∈ S, (fun b : Ω2 ↦ b l) ⁻¹' sets l) :=
        MeasurableSet.biInter S.countable_toSet fun l hl ↦ (measurable_pi_apply l) (hsets l hl)
      rw [hpre, hmp2.measure_preimage hm_inter.nullMeasurableSet, hi2 S hsets]
      refine Finset.prod_congr rfl fun l hl ↦ ?_
      exact (hmp2.measure_preimage ((measurable_pi_apply l) (hsets l hl)).nullMeasurableSet).symm
    have hlaw : ∀ l : Fin 1, Measure.map (batch l) μ =
        (rbeWavevectorPMF h2pi h2pi h2pi h1).toMeasure := fun l ↦ by
      have hcomp : batch l = (fun b : Ω2 ↦ b l) ∘ Prod.snd := rfl
      rw [hcomp, ← Measure.map_map (measurable_pi_apply l) measurable_snd, hmp2.map_eq]
      exact hbatch2.2.2 l
    have hrbe := thm_rbe_unbiased_and_variance h2pi h2pi h2pi h1 le_rfl batch hindep hlaw
      q_ref r_ref i
    refine ⟨hrbe.1, hrbe.2.1, hrbe.2.2.1, ?_⟩
    fin_cases i
    · change (∫ ω, ‖Ξ 0 0 ω‖ ^ 2 ∂μ) ≤ Λ
      dsimp [Λ]
      linarith [le_max_left (∫ ω, ‖Ξ 0 0 ω‖ ^ 2 ∂μ) (∫ ω, ‖Ξ 0 1 ω‖ ^ 2 ∂μ)]
    · change (∫ ω, ‖Ξ 0 1 ω‖ ^ 2 ∂μ) ≤ Λ
      dsimp [Λ]
      linarith [le_max_right (∫ ω, ‖Ξ 0 0 ω‖ ^ 2 ∂μ) (∫ ω, ‖Ξ 0 1 ω‖ ^ 2 ∂μ)]
  have hOrth : ∀ (k : Fin K) (i : Fin N),
      (∫ ω, ⟪v ((k : ℝ) * (tMD / (K : ℝ))) ω i -
        v_tilde ((k : ℝ) * (tMD / (K : ℝ))) ω i, Ξ k i ω⟫ ∂μ) = 0 := by
    intro k i
    have hk0 : ((k : ℝ) * (tMD / (K : ℝ))) = 0 := by simp
    rw [hk0]
    have hv0 : ∀ ω, v 0 ω i - v_tilde 0 ω i = 0 := fun ω ↦ by
      apply ext_coord <;> simp [v, v_tilde, velX, velSin, velConst]
    simp_rw [hv0, inner_zero_left, integral_zero]
  exact ⟨Ω, inferInstance, μ, inferInstance, Λ, W, Ξ, r, v, r_tilde, v_tilde,
    hΛ_pos, hF_bdd, hF_lip, hSol, hRBE, hΞ_props, hOrth⟩

/-! ### 2. Section 4 benchmark observables: WCA Lennard-Jones, $W_2$, and strong scaling -/

/-- **Purely Repulsive Property of Shifted-Truncated Lennard-Jones Potential** (Eq. 4.1,
`new.tex:796--801`): for $\varepsilon_{\mathrm{LJ}} \ge 0$, $\sigma > 0$, and $r > 0$,
$U_{\mathrm{LJ}}(r) \ge 0$, vanishing identically at and beyond the Weeks--Chandler--Andersen
cutoff $r_{\mathrm{LJ}} = 2^{1/6} \sigma$. -/
theorem shiftedLennardJones_nonneg {εLJ : ℝ} (hε : 0 ≤ εLJ) (σ r : ℝ) :
    0 ≤ shiftedLennardJones εLJ σ r := by
  rw [shiftedLennardJones_def]
  split_ifs with hle
  · have hsq : ((σ / r) ^ 6 - 1 / 2) ^ 2 = (σ / r) ^ 12 - (σ / r) ^ 6 + 1 / 4 := by ring
    rw [← hsq]
    exact mul_nonneg (by positivity) (sq_nonneg _)
  · exact le_rfl

/-- At the WCA cutoff $r_{\mathrm{LJ}} = 2^{1/6} \sigma$ ($\sigma > 0$), `shiftedLennardJones`
vanishes continuously (`new.tex:796--802`). -/
theorem shiftedLennardJones_at_cutoff (εLJ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    shiftedLennardJones εLJ σ ((2 : ℝ) ^ (1 / 6 : ℝ) * σ) = 0 := by
  rw [shiftedLennardJones_def]
  simp only [le_refl, ↓reduceIte]
  have hr_pos : 0 < (2 : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos zero_lt_two _
  have hdiv : σ / ((2 : ℝ) ^ (1 / 6 : ℝ) * σ) = ((2 : ℝ) ^ (1 / 6 : ℝ))⁻¹ := by
    field_simp [hσ.ne', hr_pos.ne']
  have hpow6 : (((2 : ℝ) ^ (1 / 6 : ℝ))⁻¹) ^ 6 = (1 / 2 : ℝ) := by
    rw [inv_pow, ← Real.rpow_natCast]
    have h6 : ((2 : ℝ) ^ (1 / 6 : ℝ)) ^ ((6 : ℕ) : ℝ) = 2 := by
      rw [← Real.rpow_mul zero_le_two]
      norm_num
    rw [h6]; norm_num
  have hpow12 : (((2 : ℝ) ^ (1 / 6 : ℝ))⁻¹) ^ 12 = (1 / 4 : ℝ) := by
    have : (((2 : ℝ) ^ (1 / 6 : ℝ))⁻¹) ^ 12 = ((((2 : ℝ) ^ (1 / 6 : ℝ))⁻¹) ^ 6) ^ 2 := by ring
    rw [this, hpow6]; norm_num
  rw [hdiv, hpow12, hpow6]
  ring

/-- Continuity of `shiftedLennardJones εLJ σ` on `(0, ∞)` (`new.tex:796--801`). -/
theorem continuousOn_shiftedLennardJones (εLJ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ContinuousOn (shiftedLennardJones εLJ σ) (Ioi 0) := by
  let rLJ := (2 : ℝ) ^ (1 / 6 : ℝ) * σ
  have hrLJ_pos : 0 < rLJ := mul_pos (Real.rpow_pos_of_pos zero_lt_two _) hσ
  have hf1 : ContinuousOn (fun r : ℝ ↦ 4 * εLJ * ((σ / r) ^ 12 - (σ / r) ^ 6 + 1 / 4))
      (Ioi 0 ∩ Iic rLJ) := by
    refine (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ 4 * εLJ) _).mul
      ((((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ σ) _).div continuousOn_id ?_).pow 12 |>.sub
        (((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ σ) _).div continuousOn_id ?_).pow 6)).add
        (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 / 4 : ℝ)) _)) <;>
      exact fun r hr ↦ hr.1.ne'
  have h1 : ContinuousOn (shiftedLennardJones εLJ σ) (Ioi 0 ∩ Iic rLJ) :=
    hf1.congr fun r hr ↦ by
      rw [shiftedLennardJones_def]
      split_ifs with hle
      · rfl
      · exact absurd (mem_Iic.mp hr.2) hle
  have h2 : ContinuousOn (shiftedLennardJones εLJ σ) (Ici rLJ) :=
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Ici rLJ)).congr fun r hr ↦ by
      rcases eq_or_lt_of_le (mem_Ici.mp hr) with rfl | hlt
      · exact shiftedLennardJones_at_cutoff εLJ hσ
      · rw [shiftedLennardJones_def]
        split_ifs with hle
        · exact absurd hlt (not_lt_of_ge hle)
        · rfl
  intro r hr
  rcases lt_trichotomy r rLJ with hlt | rfl | hgt
  · exact (h1.continuousAt (Filter.mem_of_superset
      (IsOpen.mem_nhds (isOpen_Ioi.inter isOpen_Iio) ⟨hr, hlt⟩)
      (inter_subset_inter_right _ Iio_subset_Iic_self))).continuousWithinAt
  · have hleft : ContinuousWithinAt (shiftedLennardJones εLJ σ) (Iic rLJ) rLJ :=
      (h1 rLJ ⟨hrLJ_pos, le_rfl⟩).mono_of_mem_nhdsWithin (Filter.inter_mem
        (mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds hrLJ_pos)) self_mem_nhdsWithin)
    have hright : ContinuousWithinAt (shiftedLennardJones εLJ σ) (Ici rLJ) rLJ :=
      h2 rLJ (mem_Ici.mpr le_rfl)
    exact (continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩).continuousWithinAt
  · exact (h2.continuousAt (Filter.mem_of_superset
      (isOpen_Ioi.mem_nhds hgt) Ioi_subset_Ici_self)).continuousWithinAt

/-- **Wasserstein-2 Coupling Characterization on $\mathbb{R}$** (Eq. 4.2, `new.tex:822--825`):
relates `TauCeti.wassersteinEDist 2 μ ν` to the infimum over couplings
$\gamma \in \Pi(\mu, \nu)$ (`TauCeti.IsCoupling γ μ ν`) of $\int_{\mathbb{R} \times \mathbb{R}}
|x - y|^2 \, d\gamma$, together with the exact Dirac transport value $|x - y|$. -/
theorem wassersteinEDist_two_real_eq (μ ν : Measure ℝ) :
    TauCeti.wassersteinEDist 2 μ ν =
      (⨅ (γ : Measure (ℝ × ℝ)) (_ : TauCeti.IsCoupling γ μ ν),
        ∫⁻ p : ℝ × ℝ, edist p.1 p.2 ^ (2 : ℝ) ∂γ) ^ (1 / 2 : ℝ) ∧
    (∀ (γ : Measure (ℝ × ℝ)), Integrable (fun p : ℝ × ℝ ↦ |p.1 - p.2| ^ 2) γ →
      (∫⁻ p : ℝ × ℝ, edist p.1 p.2 ^ 2 ∂γ) =
        ENNReal.ofReal (∫ p : ℝ × ℝ, |p.1 - p.2| ^ 2 ∂γ)) ∧
    (∀ x y : ℝ, TauCeti.wassersteinEDist 2 (Measure.dirac x) (Measure.dirac y) =
      ENNReal.ofReal |x - y|) := by
  have hd : Measurable fun p : ℝ × ℝ ↦ edist p.1 p.2 := continuous_edist.measurable
  refine ⟨?_, ?_, ?_⟩
  · have h1 := TauCeti.wassersteinEDist_eq_transportCost_rpow hd (p := 2)
      two_ne_zero ENNReal.ofNat_ne_top μ ν
    simp only [ENNReal.toReal_ofNat] at h1
    rw [h1, TauCeti.transportCost_def]
  · intro γ hγ
    have hnorm : (fun p : ℝ × ℝ ↦ ‖p.1 - p.2‖ ^ 2) = fun p : ℝ × ℝ ↦ |p.1 - p.2| ^ 2 := by
      ext p; rw [Real.norm_eq_abs]
    rw [TauCeti.lintegral_edist_sq_eq_ofReal_integral (hnorm.symm ▸ hγ), hnorm]
  · intro x y
    rw [TauCeti.wassersteinEDist_dirac_dirac two_ne_zero x y, edist_dist, Real.dist_eq]

/-- **Strong Scaling Efficiency Normalization and Ideal Linear Speedup** (Eq. 4.3
`\label{eq::etau}`, `new.tex:888--891`): $\eta(N_{\min}) = 1$, and under ideal linear parallel
speedup $T(N_{\mathrm{cpu}}) = T_{\min} N_{\min} / N_{\mathrm{cpu}}$, $\eta(N_{\mathrm{cpu}}) = 1$.
-/
theorem strongScalingEfficiency_properties {Nmin Ncpu : ℕ} {Tmin : ℝ}
    (hNmin : 0 < Nmin) (hNcpu : 0 < Ncpu) (hTmin : 0 < Tmin) :
    strongScalingEfficiency Nmin Nmin Tmin Tmin = 1 ∧
      strongScalingEfficiency Nmin Ncpu Tmin (Tmin * (Nmin : ℝ) / (Ncpu : ℝ)) = 1 := by
  have h1 : (Nmin : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNmin.ne'
  have h2 : (Ncpu : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNcpu.ne'
  refine ⟨?_, ?_⟩
  · rw [strongScalingEfficiency_def]; field_simp [h1, hTmin.ne']
  · rw [strongScalingEfficiency_def]; field_simp [h1, h2, hTmin.ne']

end Papers.arxiv_2405_06333

end

end
