/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenguo Liang, Zhengce Zhang, "A priori
   estimates and Liouville-type theorems for the semilinear parabolic equations involving the
   nonlinear gradient source", arXiv:2408.02893, https://arxiv.org/abs/2408.02893, DOI:
   https://doi.org/10.1007/s00526-024-02907-1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2408_02893.Defs
public import Papers.arxiv_2408_02893.ParabolicCompactness
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Basic
import TauCeti.Topology.MetricSpace.Holder

/-!
# Blow-Up Subsequence Extraction and Classical PDE Limit for `arxiv-2408.02893`

This module implements the Section 4 compactness and classical `C^{2,1}` limit upgrade for
blow-up sequences (`main.tex:1145-1205`) via the Duhamel estimates from `ParabolicCompactness.lean`
and Arzelà–Ascoli diagonalization:

* `Papers.arxiv_2408_02893.exists_blowup_limit_subseq`: diagonal Arzelà–Ascoli extraction on
  compact cylinders yielding a strictly increasing subsequence `φ`, a `C¹`-in-space limit `v`,
  and locally uniform convergence of `v_{φ n}` and `∇_x v_{φ n}` together with uniform
  `C^{1/2}` spatial Hölder bounds.
* `Papers.arxiv_2408_02893.isClassicalC21On_of_duhamel_limit`: passes to the Duhamel limit
  under locally uniform convergence of `∂_t v_{φ n} - Δ v_{φ n} → F_lim` with locally
  `C^{1/2}`-in-space `F_lim` to obtain `IsClassicalC21On Set.univ Set.univ v` solving
  `∂_t v - Δ v = F_lim` everywhere on `ℝ^N × ℝ`.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ContDiff Gradient NNReal

namespace Papers.arxiv_2408_02893

section BlowupSubsequence

private lemma isClassicalC21On_duhamel_data_cont {N : ℕ} {a b : ℝ}
    {w : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hw : IsClassicalC21On Set.univ (Set.Ioo a b) w) :
    ContinuousOn (fun q : EuclideanSpace ℝ (Fin N) × ℝ ↦
        deriv (w q.1) q.2 - Δ (fun y ↦ w y q.2) q.1)
      (Set.univ ×ˢ Set.Ioo a b) := by
  let E := EuclideanSpace ℝ (Fin N)
  obtain ⟨-, -, -, -, _, _, hw_c2, hw_dt⟩ := isClassicalC21On_def.mp hw
  have hΔ : ContinuousOn (fun q : E × ℝ ↦ Δ (fun y ↦ w y q.2) q.1)
      (Set.univ ×ˢ Set.Ioo a b) := by
    rw [show (fun q : E × ℝ ↦ Δ (fun y ↦ w y q.2) q.1) = fun q ↦
        TauCeti.traceL (fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ w z q.2) y) q.1) from
      funext fun q ↦ TauCeti.laplacian_eq_traceL _ _]
    exact (TauCeti.traceL (E := E) (F := ℝ)).continuous.comp_continuousOn hw_c2
  exact hw_dt.sub hΔ

private lemma heatDuhamelPotential_congr_Icc {N : ℕ} {T τ : ℝ} (hT : 0 < T)
    (hτ0 : 0 ≤ τ) (hτT : τ ≤ T) (f : ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    TauCeti.heatDuhamelPotential f τ x =
      TauCeti.heatDuhamelPotential
        (fun r y ↦ f (Set.projIcc 0 T hT.le r : ℝ) y) τ x := by
  rcases hτ0.eq_or_lt with rfl | hτ_pos
  · simp [TauCeti.heatDuhamelPotential_zero]
  · rw [TauCeti.heatDuhamelPotential_def, TauCeti.heatDuhamelPotential_def]
    refine intervalIntegral.integral_congr_ae_restrict ?_
    rw [uIoc_of_le hτ0]; filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hmem : r ∈ Set.Icc 0 T := ⟨hr.1.le, hr.2.trans hτT⟩
    rw [show f r = fun y ↦ f (Set.projIcc 0 T hT.le r : ℝ) y from
      funext fun y ↦ by simp only [Set.projIcc_of_mem hT.le hmem]]

private lemma norm_fderiv_gradient_le_cutoff {N : ℕ}
    {χ : EuclideanSpace ℝ (Fin N) → ℝ} (hχ : ContDiff ℝ 2 χ)
    (x : EuclideanSpace ℝ (Fin N)) :
    ‖fderiv ℝ (fderiv ℝ χ) x‖ ≤ ‖fderiv ℝ (gradient χ) x‖ := by
  let E := EuclideanSpace ℝ (Fin N)
  have h1 : fderiv ℝ (fderiv ℝ χ) x =
      (InnerProductSpace.toDual ℝ E).toContinuousLinearMap.comp
        (fderiv ℝ (gradient χ) x) := by
    have hgrad : fderiv ℝ χ = (InnerProductSpace.toDual ℝ E) ∘ gradient χ := by
      ext z v; simp [gradient]
    rw [hgrad]
    have hdg : DifferentiableAt ℝ (gradient χ) x :=
      (((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.contDiff.comp
        (hχ.fderiv_right (m := 1) (by decide))).differentiable one_ne_zero x)
    exact ((InnerProductSpace.toDual ℝ E).toContinuousLinearMap.hasFDerivAt.comp x
      hdg.hasFDerivAt).fderiv
  rw [h1]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  rw [ContinuousLinearMap.comp_apply]
  change ‖(InnerProductSpace.toDual ℝ E) ((fderiv ℝ (gradient χ) x) v)‖ ≤ _
  rw [(InnerProductSpace.toDual ℝ E).norm_map]
  exact (fderiv ℝ (gradient χ) x).le_opNorm v

private lemma holder_from_duhamel_on_cylinder {N : ℕ} {R B₀ B₁ B_F : ℝ}
    (hR : 1 ≤ R) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB_F : 0 ≤ B_F) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ {v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ},
      IsClassicalC21On (Metric.ball 0 (R + 2)) (Set.Ioo (-(R + 3) ^ 2) ((R + 3) ^ 2)) v →
      (∀ x ∈ Metric.ball 0 (R + 2), ∀ t ∈ Set.Ioo (-(R + 3) ^ 2) ((R + 3) ^ 2), |v x t| ≤ B₀) →
      (∀ x ∈ Metric.ball 0 (R + 2), ∀ t ∈ Set.Ioo (-(R + 3) ^ 2) ((R + 3) ^ 2),
        ‖gradient (fun y ↦ v y t) x‖ ≤ B₁) →
      (∀ x ∈ Metric.ball 0 (R + 2), ∀ t ∈ Set.Ioo (-(R + 3) ^ 2) ((R + 3) ^ 2),
        |deriv (v x) t - Δ (fun y ↦ v y t) x| ≤ B_F) →
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R, ∀ t ∈ Set.Icc (-R ^ 2) (R ^ 2),
        ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R, ∀ s ∈ Set.Icc (-R ^ 2) (R ^ 2),
          |v x t - v y s| ≤ H * (‖x - y‖ ^ ((1 : ℝ) / 2) + |t - s| ^ ((1 : ℝ) / 4)) ∧
            ‖gradient (fun z ↦ v z t) x - gradient (fun z ↦ v z s) y‖ ≤
              H * (‖x - y‖ ^ ((1 : ℝ) / 2) + |t - s| ^ ((1 : ℝ) / 4)) := by
  let E := EuclideanSpace ℝ (Fin N)
  obtain ⟨c, hc0, hcut⟩ := TauCeti.exists_forall_contDiff_cutoff_closedBall (E := E)
  obtain ⟨χ, hχ_cd, hχ_rng, hχ_one, hχ_supp, hχ_g, hχ_f2⟩ :=
    hcut (0 : E) (r := R + 1 / 3) (R := R + 2 / 3) (by positivity) (by linarith)
  have hχ_rng' : ∀ x : E, 0 ≤ χ x ∧ χ x ≤ 1 := fun x ↦ hχ_rng ⟨x, rfl⟩
  have hχ_supp' : tsupport χ ⊆ Metric.ball (0 : E) (R + 1) :=
    hχ_supp.trans (Metric.closedBall_subset_ball (by linarith))
  have hχ_c2 : ContDiff ℝ 2 χ := hχ_cd.of_le (by simp)
  have hΔχ_bd : ∀ x : E, |Δ χ x| ≤ (N : ℝ) * (c / (1 / 3 : ℝ) ^ 2) := fun x ↦ by
    have h1 := TauCeti.norm_laplacian_le χ x
    rw [Real.norm_eq_abs, finrank_euclideanSpace_fin] at h1
    have h2 : ‖fderiv ℝ (fderiv ℝ χ) x‖ ≤ c / (1 / 3 : ℝ) ^ 2 :=
      (norm_fderiv_gradient_le_cutoff hχ_c2 x).trans (by
        have h := hχ_f2 x
        rw [show R + 2 / 3 - (R + 1 / 3) = (1 / 3 : ℝ) by ring] at h
        exact h)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg N))
  have h_grad_χ_bd : ∀ x : E, ‖gradient χ x‖ ≤ c / (1 / 3 : ℝ) := fun x ↦ by
    have h := hχ_g x
    rw [show R + 2 / 3 - (R + 1 / 3) = (1 / 3 : ℝ) by ring] at h
    exact h
  let t₀ : ℝ := -(R + 2) ^ 2
  let t₁ : ℝ := (R + 2) ^ 2
  let a : ℝ := -(R + 3) ^ 2
  let b : ℝ := (R + 3) ^ 2
  let T_slab : ℝ := t₁ - t₀
  have ha_lt : a < t₀ := by dsimp [a, t₀]; nlinarith
  have ht_lt : t₀ < t₁ := by dsimp [t₀, t₁]; nlinarith
  have hb_lt : t₁ < b := by dsimp [t₁, b]; nlinarith
  have hT_gt1 : 1 ≤ T_slab := by dsimp [T_slab, t₀, t₁]; nlinarith
  have hT_pos : 0 < T_slab := zero_lt_one.trans_le hT_gt1
  obtain ⟨C_C, hC_C, hCauchy⟩ := exists_cauchy_holder_bounds (N := N) one_pos hT_gt1
  obtain ⟨C_D, hC_D, hDuh⟩ := exists_duhamel_holder_bounds (N := N) hT_pos
  let M_F : ℝ := B_F + 2 * (c / (1 / 3 : ℝ)) * B₁ + B₀ * ((N : ℝ) * (c / (1 / 3 : ℝ) ^ 2))
  have hM_F_nn : 0 ≤ M_F := by positivity
  refine ⟨C_C * B₀ + C_D * M_F, by positivity, fun {v} hv hv₀ hv₁ hvF x hx t ht y hy s hs ↦ ?_⟩
  have hball_sub : Metric.ball (0 : E) (R + 1) ⊆ Metric.ball (0 : E) (R + 2) :=
    Metric.ball_subset_ball (by linarith)
  obtain ⟨hw_c21, hw_supp, hw_pde, hw_zero⟩ := cutoff_isClassicalC21On
    hχ_c2 hχ_supp' (hv.mono Metric.isOpen_ball isOpen_Ioo hball_sub subset_rfl)
  let w : E → ℝ → ℝ := fun z τ ↦ χ z * v z τ
  let pI : ℝ → ℝ := fun r ↦ t₀ + (Set.projIcc 0 T_slab hT_pos.le r : ℝ)
  let gc : ℝ → E → ℝ := fun r z ↦
    deriv (w z) (pI r) - Δ (fun q ↦ w q (pI r)) z
  have hpI_mem : ∀ r, pI r ∈ Set.Ioo a b := fun r ↦
    ⟨ha_lt.trans_le (by linarith [(Set.projIcc 0 T_slab hT_pos.le r).2.1]),
      (by linarith [(Set.projIcc 0 T_slab hT_pos.le r).2.2] : pI r ≤ t₁).trans_lt hb_lt⟩
  have hw_t₀ : Continuous (fun z ↦ w z t₀) :=
    continuousOn_univ.mp ((isClassicalC21On_def.mp hw_c21).2.2.2.2.1.comp
      (continuous_id.prodMk continuous_const).continuousOn
      fun z _ ↦ ⟨Set.mem_univ _, ⟨ha_lt, ht_lt.trans hb_lt⟩⟩)
  have hw_t₀_bd : ∀ z : E, |w z t₀| ≤ B₀ := fun z ↦ by
    by_cases hz : ‖z‖ < R + 1
    · have hz' : z ∈ Metric.ball (0 : E) (R + 2) :=
        Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith)
      calc |χ z * v z t₀| = χ z * |v z t₀| := by
            rw [abs_mul, abs_of_nonneg (hχ_rng' z).1]
        _ ≤ 1 * B₀ := mul_le_mul (hχ_rng' z).2
            (hv₀ z hz' t₀ ⟨ha_lt, ht_lt.trans hb_lt⟩) (abs_nonneg _) zero_le_one
        _ = B₀ := one_mul B₀
    · dsimp only [w]
      rw [show χ z * v z t₀ = 0 from hw_supp t₀ z (le_of_not_gt hz), abs_zero]
      exact hB₀
  have hgc_cont : Continuous (Function.uncurry gc) := by
    have hpI_c : Continuous pI := continuous_const.add
      (continuous_subtype_val.comp (continuous_projIcc (h := hT_pos.le)))
    exact continuousOn_univ.mp ((isClassicalC21On_duhamel_data_cont hw_c21).comp
      (continuous_snd.prodMk (hpI_c.comp continuous_fst)).continuousOn
      fun q _ ↦ ⟨Set.mem_univ _, hpI_mem q.1⟩)
  have hgc_bd : ∀ r ∈ Set.Icc 0 T_slab, ∀ z : E, |gc r z| ≤ M_F := fun r _ z ↦ by
    by_cases hz : z ∈ tsupport χ
    · have hzb : z ∈ Metric.ball (0 : E) (R + 1) := hχ_supp' hz
      have hzb2 : z ∈ Metric.ball (0 : E) (R + 2) := hball_sub hzb
      have hp_ab := hpI_mem r
      have hp_orig : pI r ∈ Set.Ioo (-(R + 3) ^ 2) ((R + 3) ^ 2) := hp_ab
      dsimp only [gc]; rw [hw_pde z hzb (pI r) hp_ab]
      have ht1 : |χ z * (deriv (v z) (pI r) - Δ (fun q ↦ v q (pI r)) z)| ≤ B_F := by
        rw [abs_mul, abs_of_nonneg (hχ_rng' z).1]
        exact (mul_le_mul (hχ_rng' z).2 (hvF z hzb2 (pI r) hp_orig) (abs_nonneg _) zero_le_one
          ).trans_eq (one_mul B_F)
      have ht2 : |2 * ⟪gradient χ z, gradient (fun q ↦ v q (pI r)) z⟫_ℝ| ≤
          2 * (c / (1 / 3 : ℝ)) * B₁ := by
        rw [abs_mul, abs_of_pos two_pos]
        calc 2 * |⟪gradient χ z, gradient (fun q ↦ v q (pI r)) z⟫_ℝ|
            ≤ 2 * (‖gradient χ z‖ * ‖gradient (fun q ↦ v q (pI r)) z‖) := by
              gcongr; exact abs_real_inner_le_norm _ _
          _ ≤ 2 * ((c / (1 / 3 : ℝ)) * B₁) := by
              gcongr <;> [exact h_grad_χ_bd z; exact hv₁ z hzb2 (pI r) hp_orig]
          _ = _ := by ring
      have ht3 : |v z (pI r) * Δ χ z| ≤ B₀ * ((N : ℝ) * (c / (1 / 3 : ℝ) ^ 2)) := by
        rw [abs_mul]
        exact mul_le_mul (hv₀ z hzb2 (pI r) hp_orig) (hΔχ_bd z) (abs_nonneg _) hB₀
      have h_sub1 := abs_sub (χ z * (deriv (v z) (pI r) - Δ (fun q ↦ v q (pI r)) z) -
        2 * ⟪gradient χ z, gradient (fun q ↦ v q (pI r)) z⟫_ℝ) (v z (pI r) * Δ χ z)
      have h_sub2 := abs_sub (χ z * (deriv (v z) (pI r) - Δ (fun q ↦ v q (pI r)) z))
        (2 * ⟪gradient χ z, gradient (fun q ↦ v q (pI r)) z⟫_ℝ)
      dsimp [M_F]; linarith [h_sub1, h_sub2]
    · dsimp only [gc]; rw [hw_zero z (pI r) (hpI_mem r) hz, abs_zero]; exact hM_F_nn
  obtain ⟨_, _, hC_hol, hC_ghol⟩ := hCauchy hw_t₀ hB₀ hw_t₀_bd
  obtain ⟨_, _, hD_hol, hD_ghol⟩ := hDuh hgc_cont hM_F_nn hgc_bd
  let U : ℝ → E → ℝ := fun τ z ↦ TauCeti.heatCauchyPotential (fun q ↦ w q t₀) τ z +
    TauCeti.heatDuhamelPotential gc τ z
  have hτ_mem : ∀ {r : ℝ}, r ∈ Set.Icc (-R ^ 2) (R ^ 2) → r - t₀ ∈ Set.Icc 1 T_slab :=
    fun {r} hr ↦ by
      have hr1 := hr.1; have hr2 := hr.2
      exact ⟨by dsimp [t₀]; nlinarith, by dsimp [T_slab, t₀, t₁]; nlinarith⟩
  have hU_eq : ∀ {r : ℝ}, r ∈ Set.Icc (-R ^ 2) (R ^ 2) → ∀ z : E, w z r = U (r - t₀) z :=
    fun {r} hr z ↦ by
      have hτ := hτ_mem hr
      have hτ0 : 0 < r - t₀ := zero_lt_one.trans_le hτ.1
      have hrep := duhamel_representation_of_compactSupport (R₀ := R + 1) ha_lt ht_lt hb_lt hw_c21
        (fun s _ q hq ↦ hw_supp s q hq) hτ0 (by linarith [hτ.2]) z
      rw [show t₀ + (r - t₀) = r by ring] at hrep
      have hd_eq : TauCeti.heatDuhamelPotential
            (fun r' q ↦ deriv (w q) (t₀ + r') - Δ (fun q' ↦ w q' (t₀ + r')) q) (r - t₀) z =
          TauCeti.heatDuhamelPotential gc (r - t₀) z := by
        simpa [gc, pI] using heatDuhamelPotential_congr_Icc hT_pos hτ0.le hτ.2
          (fun r' q ↦ deriv (w q) (t₀ + r') - Δ (fun q' ↦ w q' (t₀ + r')) q) z
      dsimp only [w, U]; rw [hrep, hd_eq]
  have hv_w_eq : ∀ {r : ℝ}, r ∈ Set.Icc (-R ^ 2) (R ^ 2) → ∀ z ∈ Metric.closedBall (0 : E) R,
      v z r = U (r - t₀) z ∧ gradient (fun q ↦ v q r) z = gradient (U (r - t₀)) z :=
    fun {r} hr z hz ↦ by
      have hzb : z ∈ Metric.ball (0 : E) (R + 1 / 3) :=
        Metric.mem_ball.mpr (by have := Metric.mem_closedBall.mp hz; linarith)
      have h1 : χ z = 1 := hχ_one (Metric.ball_subset_closedBall hzb)
      have hveq : v z r = w z r := by simp [w, h1]
      have hev : (fun q ↦ v q r) =ᶠ[𝓝 z] U (r - t₀) :=
        eventually_of_mem (Metric.isOpen_ball.mem_nhds hzb) fun q hq ↦ by
          have hq1 : χ q = 1 := hχ_one (Metric.ball_subset_closedBall hq)
          calc v q r = w q r := by simp [w, hq1]
            _ = U (r - t₀) q := hU_eq hr q
      refine ⟨hveq.trans (hU_eq hr z), ?_⟩
      rw [gradient, gradient, hev.fderiv_eq]
  have h1 : |v x t - v y s| ≤
      (C_C * B₀ + C_D * M_F) * (‖x - y‖ ^ ((1 : ℝ) / 2) + |t - s| ^ ((1 : ℝ) / 4)) := by
    rw [(hv_w_eq ht x hx).1, (hv_w_eq hs y hy).1]
    have hτt0' : t - t₀ ∈ Set.Icc 0 T_slab := ⟨zero_le_one.trans (hτ_mem ht).1, (hτ_mem ht).2⟩
    have hτs0' : s - t₀ ∈ Set.Icc 0 T_slab := ⟨zero_le_one.trans (hτ_mem hs).1, (hτ_mem hs).2⟩
    have hc := hC_hol (t - t₀) (hτ_mem ht) (s - t₀) (hτ_mem hs) x y
    have hd := hD_hol (t - t₀) hτt0' (s - t₀) hτs0' x y
    have ht_eq : |(t - t₀) - (s - t₀)| = |t - s| := by ring_nf
    rw [ht_eq] at hc hd
    calc |(TauCeti.heatCauchyPotential (fun q ↦ w q t₀) (t - t₀) x +
            TauCeti.heatDuhamelPotential gc (t - t₀) x) -
          (TauCeti.heatCauchyPotential (fun q ↦ w q t₀) (s - t₀) y +
            TauCeti.heatDuhamelPotential gc (s - t₀) y)|
        = |(TauCeti.heatCauchyPotential (fun q ↦ w q t₀) (t - t₀) x -
            TauCeti.heatCauchyPotential (fun q ↦ w q t₀) (s - t₀) y) +
          (TauCeti.heatDuhamelPotential gc (t - t₀) x -
            TauCeti.heatDuhamelPotential gc (s - t₀) y)| := by ring_nf
      _ ≤ |TauCeti.heatCauchyPotential (fun q ↦ w q t₀) (t - t₀) x -
            TauCeti.heatCauchyPotential (fun q ↦ w q t₀) (s - t₀) y| +
          |TauCeti.heatDuhamelPotential gc (t - t₀) x -
            TauCeti.heatDuhamelPotential gc (s - t₀) y| := abs_add_le _ _
      _ ≤ _ := by linarith
  have h2 : ‖gradient (fun z ↦ v z t) x - gradient (fun z ↦ v z s) y‖ ≤
      (C_C * B₀ + C_D * M_F) * (‖x - y‖ ^ ((1 : ℝ) / 2) + |t - s| ^ ((1 : ℝ) / 4)) := by
    rw [(hv_w_eq ht x hx).2, (hv_w_eq hs y hy).2]
    have hτt := hτ_mem ht; have hτs := hτ_mem hs
    have hτt' : t - t₀ ∈ Set.Icc 0 T_slab := ⟨zero_le_one.trans hτt.1, hτt.2⟩
    have hτs' : s - t₀ ∈ Set.Icc 0 T_slab := ⟨zero_le_one.trans hτs.1, hτs.2⟩
    have hc_f := hC_ghol (t - t₀) hτt (s - t₀) hτs x y
    have hd_f := hD_ghol (t - t₀) hτt' (s - t₀) hτs' x y
    have ht_eq : |(t - t₀) - (s - t₀)| = |t - s| := by ring_nf
    rw [ht_eq] at hc_f hd_f
    have hτt0 : 0 < t - t₀ := zero_lt_one.trans_le hτt.1
    have hτs0 : 0 < s - t₀ := zero_lt_one.trans_le hτs.1
    have hc_dt : DifferentiableAt ℝ (TauCeti.heatCauchyPotential (fun q ↦ w q t₀) (t - t₀)) x := by
      rw [TauCeti.heatCauchyPotential_eq_convolution_fun _ hτt0]
      exact ((TauCeti.contDiff_heatKernel_convolution hτt0
        (ae_of_all _ fun q ↦ by simpa [Real.norm_eq_abs] using hw_t₀_bd q)).of_le
        (by norm_num) : ContDiff ℝ 1 _).differentiable one_ne_zero x
    have hc_ds : DifferentiableAt ℝ (TauCeti.heatCauchyPotential (fun q ↦ w q t₀) (s - t₀)) y := by
      rw [TauCeti.heatCauchyPotential_eq_convolution_fun _ hτs0]
      exact ((TauCeti.contDiff_heatKernel_convolution hτs0
        (ae_of_all _ fun q ↦ by simpa [Real.norm_eq_abs] using hw_t₀_bd q)).of_le
        (by norm_num) : ContDiff ℝ 1 _).differentiable one_ne_zero y
    have hd_dt : DifferentiableAt ℝ (TauCeti.heatDuhamelPotential gc (t - t₀)) x :=
      (TauCeti.contDiff_heatDuhamelPotential hgc_cont.stronglyMeasurable
        ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun r hr ↦ ae_of_all _ fun q ↦ by
          simpa [Real.norm_eq_abs] using hgc_bd r ⟨hr.1.le, hr.2.le.trans hτt.2⟩ q)) hτt0
        ).differentiable one_ne_zero x
    have hd_ds : DifferentiableAt ℝ (TauCeti.heatDuhamelPotential gc (s - t₀)) y :=
      (TauCeti.contDiff_heatDuhamelPotential hgc_cont.stronglyMeasurable
        ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun r hr ↦ ae_of_all _ fun q ↦ by
          simpa [Real.norm_eq_abs] using hgc_bd r ⟨hr.1.le, hr.2.le.trans hτs.2⟩ q)) hτs0
        ).differentiable one_ne_zero y
    have heq_grad : ‖gradient (U (t - t₀)) x - gradient (U (s - t₀)) y‖ =
        ‖fderiv ℝ (U (t - t₀)) x - fderiv ℝ (U (s - t₀)) y‖ := by
      rw [gradient, gradient, ← map_sub]
      exact (InnerProductSpace.toDual ℝ E).symm.norm_map _
    rw [heq_grad]
    calc ‖fderiv ℝ (U (t - t₀)) x - fderiv ℝ (U (s - t₀)) y‖
        = ‖(fderiv ℝ (TauCeti.heatCauchyPotential (fun q ↦ w q t₀) (t - t₀)) x -
            fderiv ℝ (TauCeti.heatCauchyPotential (fun q ↦ w q t₀) (s - t₀)) y) +
          (fderiv ℝ (TauCeti.heatDuhamelPotential gc (t - t₀)) x -
            fderiv ℝ (TauCeti.heatDuhamelPotential gc (s - t₀)) y)‖ := by
          congr 1
          rw [show fderiv ℝ (U (t - t₀)) x = fderiv ℝ _ x + fderiv ℝ _ x from
            fderiv_add hc_dt hd_dt,
            show fderiv ℝ (U (s - t₀)) y = fderiv ℝ _ y + fderiv ℝ _ y from
            fderiv_add hc_ds hd_ds]
          abel
      _ ≤ ‖fderiv ℝ (TauCeti.heatCauchyPotential (fun q ↦ w q t₀) (t - t₀)) x -
            fderiv ℝ (TauCeti.heatCauchyPotential (fun q ↦ w q t₀) (s - t₀)) y‖ +
          ‖fderiv ℝ (TauCeti.heatDuhamelPotential gc (t - t₀)) x -
            fderiv ℝ (TauCeti.heatDuhamelPotential gc (s - t₀)) y‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  exact ⟨h1, h2⟩

private lemma arzela_ascoli_subseq_on_compact {N : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin N) × ℝ)} (hK : IsCompact K)
    {B₀ B₁ H : ℝ} (_hB₀ : 0 ≤ B₀) (_hB₁ : 0 ≤ B₁) (hH : 0 ≤ H) (K₀ : ℕ)
    {f : ℕ → EuclideanSpace ℝ (Fin N) × ℝ → ℝ × EuclideanSpace ℝ (Fin N)}
    (hf_cont : ∀ k ≥ K₀, ContinuousOn (f k) K)
    (hf_bdd : ∀ k ≥ K₀, ∀ p ∈ K, |(f k p).1| ≤ B₀ ∧ ‖(f k p).2‖ ≤ B₁)
    (hf_hol : ∀ k ≥ K₀, ∀ p ∈ K, ∀ q ∈ K,
      dist (f k p) (f k q) ≤ H * (‖p.1 - q.1‖ ^ ((1 : ℝ) / 2) + |p.2 - q.2| ^ ((1 : ℝ) / 4)))
    {ψ : ℕ → ℕ} (hψ_mono : StrictMono ψ) (hψ0 : K₀ ≤ ψ 0) :
    ∃ θ : ℕ → ℕ, StrictMono θ ∧
      ∀ ε > 0, ∃ N₀ : ℕ, ∀ i ≥ N₀, ∀ j ≥ N₀, ∀ p ∈ K,
        dist (f (ψ (θ i)) p) (f (ψ (θ j)) p) < ε := by
  let E := EuclideanSpace ℝ (Fin N)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hψ_ge : ∀ j, K₀ ≤ ψ j := fun j ↦ hψ0.trans (hψ_mono.monotone (Nat.zero_le j))
  let F : ℕ → (K →ᵇ ℝ × E) := fun j ↦ BoundedContinuousFunction.mkOfCompact
    ⟨fun p : K ↦ f (ψ j) p.1,
      continuousOn_iff_continuous_domRestrict.mp (hf_cont (ψ j) (hψ_ge j))⟩
  let S : Set (ℝ × E) := Metric.closedBall (0 : ℝ) B₀ ×ˢ Metric.closedBall (0 : E) B₁
  have hS : IsCompact S := (isCompact_closedBall 0 B₀).prod (isCompact_closedBall 0 B₁)
  have hin : ∀ g : K →ᵇ ℝ × E, ∀ p : K, g ∈ Set.range F → g p ∈ S := by
    rintro g p ⟨j, rfl⟩
    obtain ⟨h1, h2⟩ := hf_bdd (ψ j) (hψ_ge j) p.1 p.2
    exact ⟨Metric.mem_closedBall.mpr (by rw [Real.dist_eq, sub_zero]; exact h1),
      Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact h2)⟩
  have heq : Equicontinuous (fun i : Set.range F ↦ (i.1 : K → ℝ × E)) := by
    intro p
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    let a : ℝ := ε / (2 * (H + 1))
    have ha : 0 < a := by positivity
    refine ⟨min (a ^ 2) (a ^ 4), lt_min (pow_pos ha 2) (pow_pos ha 4), fun q hq i ↦ ?_⟩
    obtain ⟨g, ⟨j, rfl⟩⟩ := i
    have hq' : dist p.1 q.1 < min (a ^ 2) (a ^ 4) := by
      rw [dist_comm]; exact hq
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, Real.dist_eq] at hq'
    have hx_pow : ‖p.1.1 - q.1.1‖ ^ ((1 : ℝ) / 2) ≤ a := by
      have hlt : ‖p.1.1 - q.1.1‖ < a ^ 2 := hq'.1.trans_le (min_le_left _ _)
      refine (Real.rpow_le_rpow (norm_nonneg _) hlt.le (by positivity)).trans_eq ?_
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq ha.le]
    have ht_pow : |p.1.2 - q.1.2| ^ ((1 : ℝ) / 4) ≤ a := by
      have hlt : |p.1.2 - q.1.2| < a ^ 4 := hq'.2.trans_le (min_le_right _ _)
      refine (Real.rpow_le_rpow (abs_nonneg _) hlt.le (by positivity)).trans_eq ?_
      rw [← Real.rpow_natCast a 4, ← Real.rpow_mul ha.le]; norm_num
    have hhol := hf_hol (ψ j) (hψ_ge j) p.1 p.2 q.1 q.2
    have hbd : H * (‖p.1.1 - q.1.1‖ ^ ((1 : ℝ) / 2) + |p.1.2 - q.1.2| ^ ((1 : ℝ) / 4)) ≤
        H * (2 * a) := mul_le_mul_of_nonneg_left (by linarith) hH
    have hlt_ε : H * (2 * a) < ε := by
      dsimp [a]
      rw [show H * (2 * (ε / (2 * (H + 1)))) = (H / (H + 1)) * ε by
        field_simp [(show H + 1 ≠ 0 by linarith)]]
      exact mul_lt_of_lt_one_left hε ((div_lt_one (by linarith)).mpr (by linarith))
    exact hhol.trans_lt (hbd.trans_lt hlt_ε)
  have hcpt : IsCompact (closure (Set.range F)) :=
    BoundedContinuousFunction.arzela_ascoli S hS (Set.range F) hin heq
  obtain ⟨L, -, θ, hθ_mono, hθ_tend⟩ := hcpt.isSeqCompact (fun j ↦ subset_closure ⟨j, rfl⟩)
  refine ⟨θ, hθ_mono, fun ε hε ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hθ_tend.cauchySeq ε hε
  refine ⟨N₀, fun i hi j hj p hp ↦ ?_⟩
  have hdist :=
    BoundedContinuousFunction.dist_coe_le_dist (f := (F ∘ θ) i) (g := (F ∘ θ) j) ⟨p, hp⟩
  exact hdist.trans_lt (hN₀ i hi j hj)

/-- Diagonal Arzelà–Ascoli subsequence extraction for locally bounded `C^{2,1}` sequences with
uniform `∂_t v - Δ v` bounds (`main.tex:1175-1178`). -/
theorem exists_blowup_limit_subseq {N : ℕ} {R_k : ℕ → ℝ}
    {v_k : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ} {B₀ B₁ B_F : ℝ}
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB_F : 0 ≤ B_F)
    (hdom : ∀ R : ℝ, ∃ K₀ : ℕ, ∀ k ≥ K₀, R < R_k k ∧
      IsClassicalC21On (Metric.ball 0 (R_k k)) (Set.Ioo (-(R_k k) ^ 2) ((R_k k) ^ 2)) (v_k k))
    (hbds : ∀ k, ∀ x ∈ Metric.ball 0 (R_k k),
      ∀ t ∈ Set.Ioo (-(R_k k) ^ 2) ((R_k k) ^ 2),
        |v_k k x t| ≤ B₀ ∧ ‖gradient (fun y ↦ v_k k y t) x‖ ≤ B₁ ∧
          |deriv (v_k k x) t - Δ (fun y ↦ v_k k y t) x| ≤ B_F) :
    ∃ (φ : ℕ → ℕ) (v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ),
      StrictMono φ ∧
      (∀ x t, |v x t| ≤ B₀) ∧
      (∀ x t, ‖gradient (fun y ↦ v y t) x‖ ≤ B₁) ∧
      Continuous (Function.uncurry v) ∧
      (∀ t, ContDiff ℝ 1 (fun x ↦ v x t)) ∧
      (∀ R : ℝ, 0 < R → ∃ H : ℝ, 0 ≤ H ∧ ∀ t ∈ Set.Icc (-R ^ 2) (R ^ 2),
        ∀ x ∈ Metric.closedBall 0 R, ∀ y ∈ Metric.closedBall 0 R,
          ‖gradient (fun z ↦ v z t) x - gradient (fun z ↦ v z t) y‖ ≤
            H * ‖x - y‖ ^ ((1 : ℝ) / 2)) ∧
      (∀ K : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsCompact K →
        TendstoUniformlyOn (fun n z ↦ v_k (φ n) z.1 z.2) (Function.uncurry v) atTop K) ∧
      (∀ K : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsCompact K →
        TendstoUniformlyOn (fun n z ↦ gradient (fun y ↦ v_k (φ n) y z.2) z.1)
          (fun z ↦ gradient (fun y ↦ v y z.2) z.1) atTop K) := by
  let E := EuclideanSpace ℝ (Fin N)
  let R : ℕ → ℝ := fun m ↦ (m : ℝ) + 1
  let K_m : ℕ → Set (E × ℝ) := fun m ↦
    Metric.closedBall (0 : E) (R m) ×ˢ Set.Icc (-(R m) ^ 2) ((R m) ^ 2)
  let f : ℕ → E × ℝ → ℝ × E := fun k z ↦ (v_k k z.1 z.2, gradient (fun y ↦ v_k k y z.2) z.1)
  have hK_cpt : ∀ m, IsCompact (K_m m) := fun m ↦ (isCompact_closedBall 0 (R m)).prod isCompact_Icc
  have hm_data : ∀ m : ℕ, ∃ K₀ : ℕ, ∃ H : ℝ, 0 ≤ H ∧
      (∀ k ≥ K₀, ContinuousOn (f k) (K_m m)) ∧
      (∀ k ≥ K₀, ∀ p ∈ K_m m, |(f k p).1| ≤ B₀ ∧ ‖(f k p).2‖ ≤ B₁) ∧
      (∀ k ≥ K₀, ∀ p ∈ K_m m, ∀ q ∈ K_m m,
        dist (f k p) (f k q) ≤
          H * (‖p.1 - q.1‖ ^ ((1 : ℝ) / 2) + |p.2 - q.2| ^ ((1 : ℝ) / 4))) := by
    intro m
    have hRm : 1 ≤ R m := by dsimp [R]; linarith
    obtain ⟨K₀, hK₀⟩ := hdom (R m + 3)
    obtain ⟨H₀, hH₀, hduh⟩ := holder_from_duhamel_on_cylinder (N := N) hRm hB₀ hB₁ hB_F
    refine ⟨K₀, 2 * H₀, by positivity, ?_, ?_, ?_⟩
    · intro k hk
      obtain ⟨hRk, hvk⟩ := hK₀ k hk
      have hsub1 : Metric.closedBall (0 : E) (R m) ⊆ Metric.ball (0 : E) (R_k k) :=
        Metric.closedBall_subset_ball (by linarith)
      have hsub2 : Set.Icc (-(R m) ^ 2) ((R m) ^ 2) ⊆ Set.Ioo (-(R_k k) ^ 2) ((R_k k) ^ 2) :=
        fun t ht ↦ by
          have hlt : R m < R_k k := by linarith
          exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
      obtain ⟨-, -, -, -, hvc, hvg, _, _⟩ := isClassicalC21On_def.mp hvk
      exact (hvc.mono (Set.prod_mono hsub1 hsub2)).prodMk (hvg.mono (Set.prod_mono hsub1 hsub2))
    · intro k hk p hp
      obtain ⟨hRk, _⟩ := hK₀ k hk
      have hpx : p.1 ∈ Metric.ball (0 : E) (R_k k) :=
        Metric.closedBall_subset_ball (by linarith) hp.1
      have hpt : p.2 ∈ Set.Ioo (-(R_k k) ^ 2) ((R_k k) ^ 2) :=
        ⟨by nlinarith [hp.2.1], by nlinarith [hp.2.2]⟩
      exact ⟨(hbds k p.1 hpx p.2 hpt).1, (hbds k p.1 hpx p.2 hpt).2.1⟩
    · intro k hk p hp q hq
      obtain ⟨hRk, hvk⟩ := hK₀ k hk
      have hb_sub : Metric.ball (0 : E) (R m + 2) ⊆ Metric.ball (0 : E) (R_k k) :=
        Metric.ball_subset_ball (by linarith)
      have hi_sub : Set.Ioo (-(R m + 3) ^ 2) ((R m + 3) ^ 2) ⊆
          Set.Ioo (-(R_k k) ^ 2) ((R_k k) ^ 2) := fun t ht ↦
        ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
      have hhol := hduh (hvk.mono Metric.isOpen_ball isOpen_Ioo hb_sub hi_sub)
        (fun x hx t ht ↦ (hbds k x (hb_sub hx) t (hi_sub ht)).1)
        (fun x hx t ht ↦ (hbds k x (hb_sub hx) t (hi_sub ht)).2.1)
        (fun x hx t ht ↦ (hbds k x (hb_sub hx) t (hi_sub ht)).2.2)
        p.1 hp.1 p.2 hp.2 q.1 hq.1 q.2 hq.2
      rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]
      exact (max_le hhol.1 hhol.2).trans (by
        have : 0 ≤ H₀ * (‖p.1 - q.1‖ ^ ((1 : ℝ) / 2) + |p.2 - q.2| ^ ((1 : ℝ) / 4)) := by
          positivity
        linarith)
  choose K₀ H₀ hH₀_nn hf_cont hf_bdd hf_hol using hm_data
  let Good : ℕ → (ℕ → ℕ) → Prop := fun m g ↦
    StrictMono g ∧ K₀ m ≤ g 0 ∧
      ∀ ε > 0, ∃ N₀ : ℕ, ∀ i ≥ N₀, ∀ j ≥ N₀, ∀ p ∈ K_m m, dist (f (g i) p) (f (g j) p) < ε
  have hstep : ∀ m (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ g : ℕ → ℕ, Good m g ∧ ∀ j, ∃ k ≥ j, g j = ψ k := by
    intro m ψ hψ
    let ψ' : ℕ → ℕ := fun j ↦ ψ (j + K₀ m)
    have hψ' : StrictMono ψ' := hψ.comp (strictMono_id.add_const _)
    have hψ'0 : K₀ m ≤ ψ' 0 := by simpa [ψ'] using hψ.id_le (K₀ m)
    obtain ⟨θ, hθ_mono, hθ_cauchy⟩ := arzela_ascoli_subseq_on_compact (hK_cpt m) hB₀ hB₁
      (hH₀_nn m) (K₀ m) (hf_cont m) (hf_bdd m) (hf_hol m) hψ' hψ'0
    refine ⟨fun j ↦ ψ' (θ j),
      ⟨hψ'.comp hθ_mono, hψ'0.trans (hψ'.monotone (Nat.zero_le (θ 0))), hθ_cauchy⟩,
      fun j ↦ ⟨θ j + K₀ m, le_trans (hθ_mono.id_le j) (Nat.le_add_right _ _), rfl⟩⟩
  let S : ∀ m : ℕ, { g : ℕ → ℕ // Good m g } := Nat.rec
    ⟨Classical.choose (hstep 0 id strictMono_id),
      (Classical.choose_spec (hstep 0 id strictMono_id)).1⟩
    (fun m prev ↦ ⟨Classical.choose (hstep (m + 1) prev.1 prev.2.1),
      (Classical.choose_spec (hstep (m + 1) prev.1 prev.2.1)).1⟩)
  let s : ℕ → ℕ → ℕ := fun m ↦ (S m).1
  have hs_good : ∀ m, Good m (s m) := fun m ↦ (S m).2
  have hs_shift : ∀ m j, ∃ k ≥ j, s (m + 1) j = s m k := fun m j ↦
    (Classical.choose_spec (hstep (m + 1) (S m).1 (S m).2.1)).2 j
  have hs_iter : ∀ m d j, ∃ k ≥ j, s (m + d) j = s m k := by
    intro m d; induction d with
    | zero => intro j; exact ⟨j, le_rfl, rfl⟩
    | succ d ih =>
      intro j
      obtain ⟨k₁, hk₁, heq₁⟩ := hs_shift (m + d) j
      obtain ⟨k₂, hk₂, heq₂⟩ := ih k₁
      exact ⟨k₂, hk₁.trans hk₂, heq₁.trans heq₂⟩
  let φ : ℕ → ℕ := fun n ↦ s n n
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦ by
    obtain ⟨k, hk, heq⟩ := hs_shift n (n + 1)
    calc φ n = s n n := rfl
      _ < s n (n + 1) := (hs_good n).1 (Nat.lt_succ_self n)
      _ ≤ s n k := (hs_good n).1.monotone hk
      _ = φ (n + 1) := heq.symm
  have hs_ge_K₀ : ∀ m n, m ≤ n → K₀ m ≤ φ n := fun m n hmn ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    obtain ⟨k, _, heq⟩ := hs_iter m d (m + d)
    have : φ (m + d) = s m k := heq
    rw [this]; exact (hs_good m).2.1.trans ((hs_good m).1.monotone (Nat.zero_le k))
  have hφ_cauchy : ∀ m, ∀ ε > 0, ∃ N₁ : ℕ, ∀ i ≥ N₁, ∀ j ≥ N₁, ∀ p ∈ K_m m,
      dist (f (φ i) p) (f (φ j) p) < ε := fun m ε hε ↦ by
    obtain ⟨N₀, hN₀⟩ := (hs_good m).2.2 ε hε
    refine ⟨max m N₀, fun i hi j hj p hp ↦ ?_⟩
    obtain ⟨d₁, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (le_max_left _ _) hi)
    obtain ⟨d₂, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (le_max_left _ _) hj)
    obtain ⟨k₁, hk₁, heq₁⟩ := hs_iter m d₁ (m + d₁)
    obtain ⟨k₂, hk₂, heq₂⟩ := hs_iter m d₂ (m + d₂)
    rw [show φ (m + d₁) = s m k₁ from heq₁, show φ (m + d₂) = s m k₂ from heq₂]
    exact hN₀ k₁ ((le_max_right m N₀).trans hi |>.trans hk₁)
      k₂ ((le_max_right m N₀).trans hj |>.trans hk₂) p hp
  have hpt_cauchy : ∀ p : E × ℝ, CauchySeq (fun n ↦ f (φ n) p) := fun p ↦ by
    let m := Nat.ceil (max ‖p.1‖ (Real.sqrt |p.2|))
    have hp_mem : p ∈ K_m m := by
      have hm_ge : max ‖p.1‖ (Real.sqrt |p.2|) ≤ R m :=
        (Nat.le_ceil _).trans (by dsimp [R]; linarith)
      refine ⟨Metric.mem_closedBall.mpr
        (by rw [dist_zero_right]; exact (le_max_left _ _).trans hm_ge), abs_le.mp ?_⟩
      have hsq : Real.sqrt |p.2| ≤ R m := (le_max_right _ _).trans hm_ge
      nlinarith [Real.sqrt_nonneg |p.2|, Real.sq_sqrt (abs_nonneg p.2)]
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hφ_cauchy m ε hε
    exact ⟨N₁, fun i hi j hj ↦ hN₁ i hi j hj p hp_mem⟩
  let lim : E × ℝ → ℝ × E := fun p ↦ limUnder atTop (fun n ↦ f (φ n) p)
  have hlim_tend : ∀ p : E × ℝ, Tendsto (fun n ↦ f (φ n) p) atTop (𝓝 (lim p)) := fun p ↦
    (cauchySeq_tendsto_of_complete (hpt_cauchy p)).choose_spec |> fun h ↦ by
      exact tendsto_nhds_limUnder ⟨_, h⟩
  let v : E → ℝ → ℝ := fun x t ↦ (lim (x, t)).1
  let G : E × ℝ → E := fun p ↦ (lim p).2
  have hunif_m : ∀ m : ℕ, TendstoUniformlyOn (fun n p ↦ f (φ n) p) lim atTop (K_m m) := by
    intro m; rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hφ_cauchy m (ε / 2) (half_pos hε)
    rw [eventually_atTop]
    refine ⟨N₁, fun n hn p hp ↦ ?_⟩
    have hle : dist (f (φ n) p) (lim p) ≤ ε / 2 :=
      le_of_tendsto (tendsto_const_nhds.dist (hlim_tend p))
        (eventually_atTop.mpr ⟨N₁, fun j hj ↦ (hN₁ n hn j hj p hp).le⟩)
    rw [dist_comm]; exact hle.trans_lt (half_lt_self hε)
  have hcover : ∀ p : E × ℝ, ∃ m : ℕ,
      Metric.ball (0 : E) (R m) ×ˢ Set.Ioo (-(R m) ^ 2) ((R m) ^ 2) ∈ 𝓝 p ∧
      Metric.ball (0 : E) (R m) ×ˢ Set.Ioo (-(R m) ^ 2) ((R m) ^ 2) ⊆ K_m m := fun p ↦ by
    let m := Nat.ceil (max ‖p.1‖ (Real.sqrt |p.2|)) + 1
    have hlt : max ‖p.1‖ (Real.sqrt |p.2|) < R m := by
      have h1 : max ‖p.1‖ (Real.sqrt |p.2|) ≤ ↑(Nat.ceil (max ‖p.1‖ (Real.sqrt |p.2|))) :=
        Nat.le_ceil _
      have h2 : (↑(Nat.ceil (max ‖p.1‖ (Real.sqrt |p.2|))) : ℝ) + 1 < R m := by
        dsimp [R, m]; push_cast; linarith
      linarith
    have hxp : p.1 ∈ Metric.ball (0 : E) (R m) :=
      Metric.mem_ball.mpr (by rw [dist_zero_right]; exact (le_max_left _ _).trans_lt hlt)
    have htp : p.2 ∈ Set.Ioo (-(R m) ^ 2) ((R m) ^ 2) := abs_lt.mp (by
      have hsq : Real.sqrt |p.2| < R m := (le_max_right _ _).trans_lt hlt
      nlinarith [Real.sqrt_nonneg |p.2|, Real.sq_sqrt (abs_nonneg p.2)])
    exact ⟨m, (Metric.isOpen_ball.prod isOpen_Ioo).mem_nhds ⟨hxp, htp⟩,
      Set.prod_mono Metric.ball_subset_closedBall Set.Ioo_subset_Icc_self⟩
  have hlim_cont : Continuous lim := continuous_iff_continuousAt.mpr fun p ↦ by
    obtain ⟨m, hnhds, hsub⟩ := hcover p
    have hcon_m : ContinuousOn lim (K_m m) := (hunif_m m).continuousOn (eventually_atTop.mpr
      ⟨m, fun n hn ↦ hf_cont m (φ n) (hs_ge_K₀ m n hn)⟩).frequently
    exact (hcon_m.mono hsub).continuousAt hnhds
  have hv_cont : Continuous (Function.uncurry v) := continuous_fst.comp hlim_cont
  have hG_cont : Continuous G := continuous_snd.comp hlim_cont
  have h_compact_unif : ∀ K : Set (E × ℝ), IsCompact K →
      TendstoUniformlyOn (fun n p ↦ f (φ n) p) lim atTop K := fun K hK ↦ by
    obtain ⟨B, hB⟩ := hK.isBounded.subset_closedBall (0 : E × ℝ)
    let m := Nat.ceil (max B (B ^ 2)) + 1
    refine (hunif_m m).mono fun p hp ↦ ?_
    have hpB := Metric.mem_closedBall.mp (hB hp)
    rw [dist_zero_right, Prod.norm_def] at hpB
    have hBm : max B (B ^ 2) ≤ R m := by
      dsimp [R, m]; push_cast; linarith [Nat.le_ceil (max B (B ^ 2))]
    have hRm1 : 1 ≤ R m := by dsimp [R]; linarith
    have hx : ‖p.1‖ ≤ R m := ((le_max_left _ _).trans hpB).trans ((le_max_left _ _).trans hBm)
    have ht1 : |p.2| ≤ B := (le_max_right _ _).trans hpB
    have ht_sq : |p.2| ≤ (R m) ^ 2 := by
      have h1 : |p.2| ≤ max B (B ^ 2) := ht1.trans (le_max_left _ _)
      exact h1.trans (hBm.trans (le_self_pow₀ hRm1 two_ne_zero))
    exact ⟨Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hx), abs_le.mp ht_sq⟩
  have hgrad_eq : ∀ x t,
      HasFDerivAt (fun y ↦ v y t) (InnerProductSpace.toDual ℝ E (G (x, t))) x := by
    intro x t
    obtain ⟨m, -, _⟩ := hcover (x, t)
    let m' := Nat.ceil (max ‖x‖ (Real.sqrt |t|)) + 1
    have hxt_in : x ∈ Metric.ball (0 : E) (R m') := Metric.mem_ball.mpr (by
      rw [dist_zero_right]
      have : max ‖x‖ (Real.sqrt |t|) < R m' := by
        dsimp [R, m']; push_cast; linarith [Nat.le_ceil (max ‖x‖ (Real.sqrt |t|))]
      exact (le_max_left _ _).trans_lt this)
    have ht_in : t ∈ Set.Ioo (-(R m') ^ 2) ((R m') ^ 2) := abs_lt.mp (by
      have hsq : Real.sqrt |t| < R m' := (le_max_right _ _).trans_lt (by
        dsimp [R, m']; push_cast; linarith [Nat.le_ceil (max ‖x‖ (Real.sqrt |t|))])
      nlinarith [Real.sqrt_nonneg |t|, Real.sq_sqrt (abs_nonneg t)])
    obtain ⟨K₁, hK₁⟩ := hdom (R m' + 3)
    let shift : ℕ := max m' K₁
    have h_fderiv_unif : TendstoUniformlyOn
        (fun n (y : E) ↦ fderiv ℝ (fun z ↦ v_k (φ (n + shift)) z t) y)
        (fun y ↦ InnerProductSpace.toDual ℝ E (G (y, t))) atTop
        (Metric.ball (0 : E) (R m')) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp (hunif_m m') ε hε)
      refine eventually_atTop.mpr ⟨N₁, fun n hn y hy ↦ ?_⟩
      have hyK : (y, t) ∈ K_m m' :=
        ⟨Metric.ball_subset_closedBall hy, Set.Ioo_subset_Icc_self ht_in⟩
      have h1 := hN₁ (n + shift) (hn.trans (Nat.le_add_right _ _)) (y, t) hyK
      rw [Prod.dist_eq, max_lt_iff] at h1
      have heq : dist (InnerProductSpace.toDual ℝ E (G (y, t)))
            (fderiv ℝ (fun z ↦ v_k (φ (n + shift)) z t) y) =
          dist (G (y, t)) (gradient (fun z ↦ v_k (φ (n + shift)) z t) y) := by
        rw [dist_eq_norm, dist_eq_norm, ← _root_.toDual_gradient, ← map_sub]
        exact (InnerProductSpace.toDual ℝ E).norm_map _
      rw [heq]; exact h1.2
    have h_diff : ∀ n : ℕ, ∀ y ∈ Metric.ball (0 : E) (R m'),
        HasFDerivAt (fun z ↦ v_k (φ (n + shift)) z t)
          (fderiv ℝ (fun z ↦ v_k (φ (n + shift)) z t) y) y := fun n y hy ↦ by
      have hk_ge : K₁ ≤ φ (n + shift) :=
        (le_max_right m' K₁).trans ((Nat.le_add_left shift n).trans (hφ_mono.id_le (n + shift)))
      obtain ⟨hRk, hvk⟩ := hK₁ (φ (n + shift)) hk_ge
      have hRm'_pos : 0 < R m' := by dsimp [R]; positivity
      have hsp := (isClassicalC21On_def.mp hvk).2.2.1 t
        ⟨by nlinarith [ht_in.1, hRk, hRm'_pos], by nlinarith [ht_in.2, hRk, hRm'_pos]⟩
      exact (((hsp.contDiffAt (Metric.isOpen_ball.mem_nhds
        (Metric.ball_subset_ball (by linarith) hy))).differentiableAt (by decide))).hasFDerivAt
    have h_pt : ∀ y ∈ Metric.ball (0 : E) (R m'),
        Tendsto (fun n ↦ v_k (φ (n + shift)) y t) atTop (𝓝 (v y t)) := fun y _ ↦
      ((continuous_fst.continuousAt.tendsto.comp (hlim_tend (y, t))).comp
        (Filter.tendsto_add_atTop_nat shift))
    exact hasFDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball h_fderiv_unif h_diff h_pt hxt_in
  have hG_eq : ∀ x t, gradient (fun y ↦ v y t) x = G (x, t) := fun x t ↦ by
    rw [gradient, (hgrad_eq x t).fderiv]; simp
  have hv_bds : ∀ x t, |v x t| ≤ B₀ := fun x t ↦ by
    obtain ⟨m, hnhds, hsub⟩ := hcover (x, t)
    have hm_mem : (x, t) ∈ K_m m := hsub (mem_of_mem_nhds hnhds)
    exact le_of_tendsto ((continuous_fst.continuousAt.tendsto.comp (hlim_tend (x, t))).abs)
      (eventually_atTop.mpr
        ⟨m, fun n hn ↦ (hf_bdd m (φ n) (hs_ge_K₀ m n hn) (x, t) hm_mem).1⟩)
  have hG_bds : ∀ x t, ‖gradient (fun y ↦ v y t) x‖ ≤ B₁ := fun x t ↦ by
    rw [hG_eq x t]
    obtain ⟨m, hnhds, hsub⟩ := hcover (x, t)
    have hm_mem : (x, t) ∈ K_m m := hsub (mem_of_mem_nhds hnhds)
    exact le_of_tendsto ((continuous_snd.continuousAt.tendsto.comp (hlim_tend (x, t))).norm)
      (eventually_atTop.mpr
        ⟨m, fun n hn ↦ (hf_bdd m (φ n) (hs_ge_K₀ m n hn) (x, t) hm_mem).2⟩)
  have hv_cd1 : ∀ t, ContDiff ℝ 1 (fun x ↦ v x t) := fun t ↦ by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x ↦ (hgrad_eq x t).differentiableAt, ?_⟩
    rw [show fderiv ℝ (fun x ↦ v x t) = fun x ↦ InnerProductSpace.toDual ℝ E (G (x, t)) from
      funext fun x ↦ (hgrad_eq x t).fderiv]
    exact (InnerProductSpace.toDual ℝ E).continuous.comp
      (hG_cont.comp (continuous_id.prodMk continuous_const))
  have hG_hol : ∀ R₁ : ℝ, 0 < R₁ → ∃ H : ℝ, 0 ≤ H ∧ ∀ t ∈ Set.Icc (-R₁ ^ 2) (R₁ ^ 2),
      ∀ x ∈ Metric.closedBall (0 : E) R₁, ∀ y ∈ Metric.closedBall (0 : E) R₁,
        ‖gradient (fun z ↦ v z t) x - gradient (fun z ↦ v z t) y‖ ≤
          H * ‖x - y‖ ^ ((1 : ℝ) / 2) := fun R₁ hR₁ ↦ by
    let m := Nat.ceil R₁
    have hRm : R₁ ≤ R m := (Nat.le_ceil R₁).trans (by dsimp [R]; linarith)
    refine ⟨H₀ m, hH₀_nn m, fun t ht x hx y hy ↦ ?_⟩
    have hx' : (x, t) ∈ K_m m := ⟨Metric.closedBall_subset_closedBall hRm hx,
      ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩⟩
    have hy' : (y, t) ∈ K_m m := ⟨Metric.closedBall_subset_closedBall hRm hy,
      ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩⟩
    have hlim_diff : Tendsto (fun n ↦ dist (f (φ n) (x, t)) (f (φ n) (y, t))) atTop
        (𝓝 (dist (lim (x, t)) (lim (y, t)))) :=
      (hlim_tend (x, t)).dist (hlim_tend (y, t))
    have hbound : ∀ᶠ n in atTop,
        dist (f (φ n) (x, t)) (f (φ n) (y, t)) ≤ H₀ m * ‖x - y‖ ^ ((1 : ℝ) / 2) :=
      eventually_atTop.mpr ⟨m, fun n hn ↦ by
        have h1 := hf_hol m (φ n) (hs_ge_K₀ m n hn) (x, t) hx' (y, t) hy'
        simpa only [sub_self, abs_zero,
          Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0), add_zero] using h1⟩
    have hdist_le : dist (lim (x, t)) (lim (y, t)) ≤ H₀ m * ‖x - y‖ ^ ((1 : ℝ) / 2) :=
      le_of_tendsto hlim_diff hbound
    rw [Prod.dist_eq, dist_eq_norm] at hdist_le
    rw [hG_eq x t, hG_eq y t]
    exact (le_max_right _ _).trans hdist_le
  refine ⟨φ, v, hφ_mono, hv_bds, hG_bds, hv_cont, hv_cd1, hG_hol, ?_, ?_⟩
  · intro K hK
    have hu := h_compact_unif K hK
    rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
    intro ε hε
    filter_upwards [hu ε hε] with n hn p hp
    exact (le_max_left _ _).trans_lt (hn p hp)
  · intro K hK
    have hu := h_compact_unif K hK
    rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
    intro ε hε
    filter_upwards [hu ε hε] with n hn p hp
    rw [hG_eq p.1 p.2]
    exact (le_max_right _ _).trans_lt (hn p hp)

end BlowupSubsequence

section ClassicalLimit

private lemma holderWith_inner_cutoff {N : ℕ} {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] {R M_α H_α : ℝ} (_hR : 0 < R) (hM_α : 0 ≤ M_α) (hH_α : 0 ≤ H_α)
    {ψ : EuclideanSpace ℝ (Fin N) → G} (hψ_cd : ContDiff ℝ 1 ψ)
    (hψ_supp : tsupport ψ ⊆ Metric.closedBall 0 (R + 1)) :
    ∃ C : ℝ≥0, ∀ {α : EuclideanSpace ℝ (Fin N) → G},
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (R + 2), ‖α x‖ ≤ M_α) →
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (R + 2),
        ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (R + 2),
          ‖α x - α y‖ ≤ H_α * ‖x - y‖ ^ ((1 : ℝ) / 2)) →
      HolderWith C ((1 : ℝ≥0) / 2) (fun x ↦ ⟪α x, ψ x⟫_ℝ) := by
  let E := EuclideanSpace ℝ (Fin N)
  have hψ_cpt : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R + 1))
      ((subset_tsupport ψ).trans hψ_supp)
  obtain ⟨C_ψ, hψ_hol, hψ_bd⟩ := hψ_cd.exists_holderWith_and_norm_le_of_hasCompactSupport
    hψ_cpt (by norm_num : ((1 : ℝ≥0) / 2) ≤ 1)
  have hψ_diff : ∀ x y : E, ‖ψ x - ψ y‖ ≤ (C_ψ : ℝ) * ‖x - y‖ ^ ((1 : ℝ) / 2) := by
    intro x y
    have h1 := hψ_hol x y
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
      show (((1 : ℝ≥0) / 2 : ℝ≥0) : ℝ) = (1 : ℝ) / 2 by push_cast; norm_num,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity),
      ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul C_ψ.coe_nonneg] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  let K : ℝ := H_α * (C_ψ : ℝ) + M_α * (C_ψ : ℝ)
  refine ⟨K.toNNReal, fun {α} hα_bd hα_hol x y ↦ ?_⟩
  have hK_nn : 0 ≤ K := by positivity
  have hψ_zero : ∀ z : E, z ∉ Metric.closedBall (0 : E) (R + 1) → ψ z = 0 := fun z hz ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hz (hψ_supp h)
  have hdiff_le : |⟪α x, ψ x⟫_ℝ - ⟪α y, ψ y⟫_ℝ| ≤ K * ‖x - y‖ ^ ((1 : ℝ) / 2) := by
    have hone_pt : ∀ z ∈ Metric.closedBall (0 : E) (R + 2),
        ∀ w ∉ Metric.closedBall (0 : E) (R + 2),
          |⟪α z, ψ z⟫_ℝ - ⟪α w, ψ w⟫_ℝ| ≤ K * ‖z - w‖ ^ ((1 : ℝ) / 2) := fun z hz w hw ↦ by
      have hw1 : w ∉ Metric.closedBall (0 : E) (R + 1) :=
        fun h ↦ hw (Metric.closedBall_subset_closedBall (by linarith) h)
      rw [hψ_zero w hw1, inner_zero_right, sub_zero]
      by_cases hz1 : z ∈ Metric.closedBall (0 : E) (R + 1)
      · have hnz : ‖z‖ ≤ R + 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz1
        have hnw : R + 2 < ‖w‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
        have hzw : 1 ≤ ‖z - w‖ := by
          have := norm_sub_norm_le w z
          rw [norm_sub_rev] at this; linarith
        have hpow : 1 ≤ ‖z - w‖ ^ ((1 : ℝ) / 2) := Real.one_le_rpow hzw (by positivity)
        calc |⟪α z, ψ z⟫_ℝ| ≤ ‖α z‖ * ‖ψ z‖ := abs_real_inner_le_norm _ _
          _ ≤ M_α * (C_ψ : ℝ) := mul_le_mul (hα_bd z hz) (hψ_bd z) (norm_nonneg _) hM_α
          _ ≤ K * 1 := by dsimp [K]; linarith [mul_nonneg hH_α C_ψ.coe_nonneg]
          _ ≤ K * ‖z - w‖ ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_left hpow hK_nn
      · rw [hψ_zero z hz1, inner_zero_right, abs_zero]; positivity
    by_cases hx : x ∈ Metric.closedBall (0 : E) (R + 2) <;>
      by_cases hy : y ∈ Metric.closedBall (0 : E) (R + 2)
    · calc |⟪α x, ψ x⟫_ℝ - ⟪α y, ψ y⟫_ℝ|
          = |⟪α x - α y, ψ x⟫_ℝ + ⟪α y, ψ x - ψ y⟫_ℝ| := by
              congr 1; rw [inner_sub_left, inner_sub_right]; ring
        _ ≤ |⟪α x - α y, ψ x⟫_ℝ| + |⟪α y, ψ x - ψ y⟫_ℝ| := abs_add_le _ _
        _ ≤ ‖α x - α y‖ * ‖ψ x‖ + ‖α y‖ * ‖ψ x - ψ y‖ := add_le_add
            (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
        _ ≤ (H_α * ‖x - y‖ ^ ((1 : ℝ) / 2)) * (C_ψ : ℝ) +
              M_α * ((C_ψ : ℝ) * ‖x - y‖ ^ ((1 : ℝ) / 2)) := by
            gcongr <;>
              [exact hα_hol x hx y hy; exact hψ_bd x; exact hα_bd y hy; exact hψ_diff x y]
        _ = K * ‖x - y‖ ^ ((1 : ℝ) / 2) := by dsimp [K]; ring
    · exact hone_pt x hx y hy
    · rw [abs_sub_comm, norm_sub_rev]; exact hone_pt y hy x hx
    · have hx1 : x ∉ Metric.closedBall (0 : E) (R + 1) :=
        fun h ↦ hx (Metric.closedBall_subset_closedBall (by linarith) h)
      have hy1 : y ∉ Metric.closedBall (0 : E) (R + 1) :=
        fun h ↦ hy (Metric.closedBall_subset_closedBall (by linarith) h)
      rw [hψ_zero x hx1, hψ_zero y hy1, inner_zero_right, inner_zero_right, sub_zero, abs_zero]
      positivity
  rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm,
    show (((1 : ℝ≥0) / 2 : ℝ≥0) : ℝ) = (1 : ℝ) / 2 by push_cast; norm_num,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity),
    ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal K hK_nn,
    ← ENNReal.ofReal_mul hK_nn]
  exact ENNReal.ofReal_le_ofReal hdiff_le

/-- Passes a blow-up limit `v` to a global classical solution `IsClassicalC21On Set.univ Set.univ v`
satisfying `∂_t v - Δ v = F_lim` on `ℝ^N × ℝ`, via Duhamel representation and locally uniform
convergence of `v_{φ n}`, `∇_x v_{φ n}`, and `∂_t v_{φ n} - Δ v_{φ n} → F_lim`
(`main.tex:1175-1205`). -/
theorem isClassicalC21On_of_duhamel_limit {N : ℕ} {R_k : ℕ → ℝ}
    {v_k : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {φ : ℕ → ℕ} {v F_lim : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hφ_tend : Tendsto φ atTop atTop)
    (hdom : ∀ R : ℝ, ∃ K₀ : ℕ, ∀ k ≥ K₀, R < R_k k ∧
      IsClassicalC21On (Metric.ball 0 (R_k k)) (Set.Ioo (-(R_k k) ^ 2) ((R_k k) ^ 2)) (v_k k))
    (hv_cont : Continuous (Function.uncurry v))
    (hg_cont : Continuous (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ gradient (fun y ↦ v y z.2) z.1))
    (hF_cont : Continuous (Function.uncurry F_lim))
    (hhol : ∀ R : ℝ, 0 < R → ∃ H : ℝ, 0 ≤ H ∧ ∀ t ∈ Set.Icc (-R ^ 2) (R ^ 2),
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R,
        ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R,
          |v x t - v y t| ≤ H * ‖x - y‖ ^ ((1 : ℝ) / 2)) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R,
        ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R,
          ‖gradient (fun z ↦ v z t) x - gradient (fun z ↦ v z t) y‖ ≤
            H * ‖x - y‖ ^ ((1 : ℝ) / 2)) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R,
        ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R,
          |F_lim x t - F_lim y t| ≤ H * ‖x - y‖ ^ ((1 : ℝ) / 2)))
    (htend_v : ∀ K : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsCompact K →
      TendstoUniformlyOn (fun n z ↦ v_k (φ n) z.1 z.2) (Function.uncurry v) atTop K)
    (htend_g : ∀ K : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsCompact K →
      TendstoUniformlyOn (fun n z ↦ gradient (fun y ↦ v_k (φ n) y z.2) z.1)
        (fun z ↦ gradient (fun y ↦ v y z.2) z.1) atTop K)
    (htend_F : ∀ K : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsCompact K →
      TendstoUniformlyOn (fun n z ↦ deriv (v_k (φ n) z.1) z.2 - Δ (fun y ↦ v_k (φ n) y z.2) z.1)
        (Function.uncurry F_lim) atTop K) :
    IsClassicalC21On Set.univ Set.univ v ∧
      ∀ x t, deriv (v x) t - Δ (fun y ↦ v y t) x = F_lim x t := by
  let E := EuclideanSpace ℝ (Fin N)
  have h_loc : ∀ (x₀ : E) (t₀ : ℝ), ∃ (R a b : ℝ),
      0 < R ∧ a < t₀ ∧ t₀ < b ∧ x₀ ∈ Metric.ball 0 R ∧
      IsClassicalC21On (Metric.ball 0 R) (Set.Ioo a b) v ∧
      deriv (v x₀) t₀ - Δ (fun y ↦ v y t₀) x₀ = F_lim x₀ t₀ := by
    intro x₀ t₀
    let R : ℝ := max ‖x₀‖ (Real.sqrt |t₀|) + 1
    have hR : 1 ≤ R := by
      dsimp [R]; linarith [le_max_left ‖x₀‖ (Real.sqrt |t₀|), norm_nonneg x₀]
    have hR0 : 0 < R := by linarith
    have hx₀_ball : x₀ ∈ Metric.ball (0 : E) R := by
      rw [Metric.mem_ball, dist_zero_right]; dsimp [R]
      linarith [le_max_left ‖x₀‖ (Real.sqrt |t₀|)]
    let t_start : ℝ := -(R + 1) ^ 2
    let t_end : ℝ := (R + 1) ^ 2
    let a : ℝ := -(R + 2) ^ 2
    let b : ℝ := (R + 2) ^ 2
    let T_slab : ℝ := t_end - t_start
    have ha_lt : a < t_start := by dsimp [a, t_start]; nlinarith
    have ht_lt : t_start < t_end := by dsimp [t_start, t_end]; nlinarith
    have hb_lt : t_end < b := by dsimp [t_end, b]; nlinarith
    have hT_pos : 0 < T_slab := sub_pos.mpr ht_lt
    have ht₀_mem : t₀ ∈ Set.Ioo t_start t_end := abs_lt.mp (by
      have hsq : Real.sqrt |t₀| < R + 1 := by
        dsimp [R]; linarith [le_max_right ‖x₀‖ (Real.sqrt |t₀|)]
      nlinarith [Real.sqrt_nonneg |t₀|, Real.sq_sqrt (abs_nonneg t₀)])
    obtain ⟨c, _, hcut⟩ := TauCeti.exists_forall_contDiff_cutoff_closedBall (E := E)
    obtain ⟨χ, hχ_cd, hχ_rng, hχ_one, hχ_supp, _, _⟩ :=
      hcut (0 : E) (r := R) (R := R + 1 / 2) hR0.le (by linarith)
    have hχ_c3 : ContDiff ℝ 3 χ := hχ_cd.of_le (by simp)
    have hχ_c2 : ContDiff ℝ 2 χ := hχ_cd.of_le (by simp)
    have hχ_supp1 : tsupport χ ⊆ Metric.closedBall (0 : E) (R + 1) :=
      hχ_supp.trans (Metric.closedBall_subset_closedBall (by linarith))
    have hχ_supp_b : tsupport χ ⊆ Metric.ball (0 : E) (R + 2) :=
      hχ_supp.trans (Metric.closedBall_subset_ball (by linarith))
    have h_grad_χ_cd1 : ContDiff ℝ 1 (gradient χ) :=
      (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.contDiff.comp
        (hχ_c3.fderiv_right (m := 1) (by decide))
    have hΔχ_cd1 : ContDiff ℝ 1 (Δ χ) := hχ_c3.laplacian (m := 1) (by norm_num)
    have h_grad_χ_supp : tsupport (gradient χ) ⊆ Metric.closedBall (0 : E) (R + 1) := by
      refine (closure_minimal (fun y hy ↦ ?_) isClosed_closure).trans hχ_supp1
      by_contra hnot
      have hev := notMem_tsupport_iff_eventuallyEq.mp hnot
      exact hy (by simp [gradient, hev.fderiv_eq])
    have hΔχ_supp : tsupport (Δ χ) ⊆ Metric.closedBall (0 : E) (R + 1) :=
      (TauCeti.tsupport_laplacian_subset χ).trans hχ_supp1
    have hχ_cpt : HasCompactSupport χ :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R + 1))
        ((subset_tsupport χ).trans hχ_supp1)
    have h_grad_χ_cpt : HasCompactSupport (gradient χ) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R + 1))
        ((subset_tsupport (gradient χ)).trans h_grad_χ_supp)
    have hΔχ_cpt : HasCompactSupport (Δ χ) := hχ_cpt.laplacian
    obtain ⟨B_χ, hBχ_bd⟩ := hχ_cd.continuous.bounded_above_of_compact_support hχ_cpt
    obtain ⟨B_grad_χ, hB_grad_χ_bd⟩ :=
      h_grad_χ_cd1.continuous.norm.bounded_above_of_compact_support h_grad_χ_cpt.norm
    obtain ⟨B_Δχ, hBΔχ_bd⟩ := hΔχ_cd1.continuous.bounded_above_of_compact_support hΔχ_cpt
    let K_loc : Set (E × ℝ) :=
      Metric.closedBall (0 : E) (R + 2) ×ˢ Set.Icc (-(R + 2) ^ 2) ((R + 2) ^ 2)
    have hK_loc_cpt : IsCompact K_loc := (isCompact_closedBall 0 (R + 2)).prod isCompact_Icc
    have hK_sub : Metric.closedBall (0 : E) (R + 1) ×ˢ Set.Icc t_start t_end ⊆ K_loc :=
      Set.prod_mono (Metric.closedBall_subset_closedBall (by linarith))
        (fun s hs ↦ ⟨by linarith [hs.1, ha_lt], by linarith [hs.2, hb_lt]⟩)
    let w : E → ℝ → ℝ := fun y s ↦ χ y * v y s
    let g_lim : ℝ → E → ℝ := fun r y ↦
      χ y * F_lim y (t_start + r) - 2 * ⟪gradient χ y, gradient (fun z ↦ v z (t_start + r)) y⟫_ℝ -
        v y (t_start + r) * Δ χ y
    let g_lim_c : ℝ → E → ℝ := fun r y ↦ g_lim (Set.projIcc 0 T_slab hT_pos.le r : ℝ) y
    have hw_zero_c : ∀ y : E, ∀ s : ℝ, |w y s| ≤
        (max B_χ 0 + 1) * (|v y s| + 1) := fun y s ↦ by
      have h1 : |χ y| ≤ max B_χ 0 + 1 := by
        simpa [Real.norm_eq_abs] using (hBχ_bd y).trans (by linarith [le_max_left B_χ 0])
      calc |χ y * v y s| = |χ y| * |v y s| := abs_mul _ _
        _ ≤ (max B_χ 0 + 1) * (|v y s| + 1) := by gcongr; linarith
    have hw_t₀_cont : Continuous (fun z ↦ w z t_start) :=
      hχ_cd.continuous.mul (hv_cont.comp (continuous_id.prodMk continuous_const))
    have hw_t₀_cpt : HasCompactSupport (fun z ↦ w z t_start) := hχ_cpt.mul_right
    obtain ⟨M_w0, hMw0⟩ := hw_t₀_cont.bounded_above_of_compact_support hw_t₀_cpt
    have hMw0' : ∀ z, |w z t_start| ≤ M_w0 := fun z ↦ by
      simpa [Real.norm_eq_abs] using hMw0 z
    have hg_cont' : Continuous (Function.uncurry g_lim_c) := by
      let pI : ℝ → ℝ := fun r ↦ t_start + (Set.projIcc 0 T_slab hT_pos.le r : ℝ)
      have hpI_c : Continuous pI := continuous_const.add
        (continuous_subtype_val.comp (continuous_projIcc (h := hT_pos.le)))
      have hg_f : Continuous (fun z : ℝ × E ↦ χ z.2 * F_lim z.2 (pI z.1)) :=
        (hχ_cd.continuous.comp continuous_snd).mul
          (hF_cont.comp (continuous_snd.prodMk (hpI_c.comp continuous_fst)))
      have hg_gr : Continuous (fun z : ℝ × E ↦
          2 * ⟪gradient χ z.2, gradient (fun q ↦ v q (pI z.1)) z.2⟫_ℝ) :=
        continuous_const.mul ((h_grad_χ_cd1.continuous.comp continuous_snd).inner
          (hg_cont.comp (continuous_snd.prodMk (hpI_c.comp continuous_fst))))
      have hg_dl : Continuous (fun z : ℝ × E ↦ v z.2 (pI z.1) * Δ χ z.2) :=
        (hv_cont.comp (continuous_snd.prodMk (hpI_c.comp continuous_fst))).mul
          (hΔχ_cd1.continuous.comp continuous_snd)
      exact (hg_f.sub hg_gr).sub hg_dl
    have hg_bdd_K : ∃ M_g : ℝ, 0 ≤ M_g ∧ ∀ r ∈ Set.Icc 0 T_slab, ∀ y : E,
        |g_lim_c r y| ≤ M_g := by
      obtain ⟨M_g0, hMg0⟩ :=
        (isCompact_Icc.prod (isCompact_closedBall (0 : E) (R + 1))).exists_bound_of_continuousOn
          (hg_cont'.continuousOn.mono (Set.subset_univ _))
      refine ⟨max M_g0 0, le_max_right _ _, fun r hr y ↦ ?_⟩
      by_cases hy : y ∈ Metric.closedBall (0 : E) (R + 1)
      · have h := hMg0 (r, y) ⟨hr, hy⟩
        rw [Real.norm_eq_abs] at h
        exact h.trans (le_max_left _ _)
      · have hc0 : χ y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hy (hχ_supp1 h)
        have hg0 : gradient χ y = 0 :=
          image_eq_zero_of_notMem_tsupport fun h ↦ hy (h_grad_χ_supp h)
        have hd0 : Δ χ y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hy (hΔχ_supp h)
        dsimp only [g_lim_c, g_lim]; rw [hc0, hg0, hd0]
        simp only [zero_mul, inner_zero_left, mul_zero, sub_self, abs_zero]
        exact le_max_right _ _
    obtain ⟨M_g, _, hMg⟩ := hg_bdd_K
    obtain ⟨K₀, hK₀⟩ := hdom (R + 3)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hφ_tend (eventually_ge_atTop K₀))
    have hrep_lim : ∀ τ ∈ Set.Ioo 0 T_slab, ∀ y : E,
        w y (t_start + τ) =
          TauCeti.heatCauchyPotential (fun z ↦ w z t_start) τ y +
            TauCeti.heatDuhamelPotential g_lim_c τ y := fun τ hτ y ↦ by
      refine eq_of_forall_dist_le fun ε hε ↦ ?_
      let M_wt : ℝ := max (max (|B_χ| + 1) (2 * (max B_grad_χ 0 + 1))) (|B_Δχ| + 1)
      have hM_wt : 0 < M_wt := by positivity
      let δ : ℝ := ε / (3 * (T_slab + 1) * M_wt * 4)
      have hδ : 0 < δ := by positivity
      have htv := Metric.tendstoUniformlyOn_iff.mp (htend_v K_loc hK_loc_cpt) δ hδ
      have htg := Metric.tendstoUniformlyOn_iff.mp (htend_g K_loc hK_loc_cpt) δ hδ
      have htF := Metric.tendstoUniformlyOn_iff.mp (htend_F K_loc hK_loc_cpt) δ hδ
      obtain ⟨n, ⟨hn₀, hnv⟩, hng, hnF⟩ :=
        (((eventually_ge_atTop N₀).and htv).and (htg.and htF)).exists
      obtain ⟨hRk, hvk⟩ := hK₀ (φ n) (hN₀ n hn₀)
      have hb_sub : Metric.ball (0 : E) (R + 2) ⊆ Metric.ball (0 : E) (R_k (φ n)) :=
        Metric.ball_subset_ball (by linarith)
      have hi_sub : Set.Ioo a b ⊆ Set.Ioo (-(R_k (φ n)) ^ 2) ((R_k (φ n)) ^ 2) := fun s hs ↦
        ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
      obtain ⟨hw_c21, hw_supp, hw_pde, hw_zero⟩ :=
        cutoff_isClassicalC21On hχ_c2 hχ_supp_b
          (hvk.mono Metric.isOpen_ball isOpen_Ioo hb_sub hi_sub)
      let w_n : E → ℝ → ℝ := fun z s ↦ χ z * v_k (φ n) z s
      let pI : ℝ → ℝ := fun r ↦ t_start + (Set.projIcc 0 T_slab hT_pos.le r : ℝ)
      let f_n_c : ℝ → E → ℝ := fun r z ↦ deriv (w_n z) (pI r) - Δ (fun q ↦ w_n q (pI r)) z
      have hpI_c : Continuous pI := continuous_const.add
        (continuous_subtype_val.comp (continuous_projIcc (h := hT_pos.le)))
      have hpI_mem : ∀ r, pI r ∈ Set.Ioo a b := fun r ↦
        ⟨ha_lt.trans_le (by linarith [(Set.projIcc 0 T_slab hT_pos.le r).2.1]),
          (by linarith [(Set.projIcc 0 T_slab hT_pos.le r).2.2] : pI r ≤ t_end).trans_lt hb_lt⟩
      have hwn_t₀_cont : Continuous (fun z ↦ w_n z t_start) :=
        continuousOn_univ.mp ((isClassicalC21On_def.mp hw_c21).2.2.2.2.1.comp
          (continuous_id.prodMk continuous_const).continuousOn
          fun z _ ↦ ⟨Set.mem_univ _, ⟨ha_lt, ht_lt.trans hb_lt⟩⟩)
      have hfnc_cont : Continuous (Function.uncurry f_n_c) :=
        continuousOn_univ.mp ((isClassicalC21On_duhamel_data_cont hw_c21).comp
          (continuous_snd.prodMk (hpI_c.comp continuous_fst)).continuousOn
          fun q _ ↦ ⟨Set.mem_univ _, hpI_mem q.1⟩)
      have h_eq_n : w_n y (t_start + τ) =
          TauCeti.heatCauchyPotential (fun z ↦ w_n z t_start) τ y +
            TauCeti.heatDuhamelPotential f_n_c τ y := by
        have hrep := duhamel_representation_of_compactSupport ha_lt ht_lt hb_lt hw_c21
          (fun s _ z hz ↦ hw_supp s z (by linarith)) hτ.1 hτ.2.le y
        change w_n y (t_start + τ) =
            TauCeti.heatCauchyPotential (fun z ↦ w_n z t_start) τ y +
              TauCeti.heatDuhamelPotential
                (fun r z ↦ deriv (w_n z) (t_start + r) - Δ (fun q ↦ w_n q (t_start + r)) z) τ y
          at hrep
        have hc_eq := heatDuhamelPotential_congr_Icc hT_pos hτ.1.le hτ.2.le
          (fun r z ↦ deriv (w_n z) (t_start + r) - Δ (fun q ↦ w_n q (t_start + r)) z) y
        exact hrep.trans (congrArg (_ + ·) hc_eq)
      have h_start : ∀ z : E,
          |w_n z t_start - w z t_start| ≤ δ * (|B_χ| + 1) := fun z ↦ by
        by_cases hz : z ∈ Metric.closedBall (0 : E) (R + 1)
        · have hzK : (z, t_start) ∈ K_loc :=
            hK_sub ⟨hz, Set.left_mem_Icc.mpr ht_lt.le⟩
          have h1 := hnv (z, t_start) hzK
          rw [Real.dist_eq, abs_sub_comm] at h1
          have hb : |χ z| ≤ |B_χ| + 1 := by
            simpa [Real.norm_eq_abs] using (hBχ_bd z).trans (by linarith [le_abs_self B_χ])
          calc |χ z * v_k (φ n) z t_start - χ z * v z t_start|
              = |χ z| * |v_k (φ n) z t_start - v z t_start| := by rw [← mul_sub, abs_mul]
            _ ≤ (|B_χ| + 1) * δ := mul_le_mul hb h1.le (abs_nonneg _) (by positivity)
            _ = δ * (|B_χ| + 1) := mul_comm _ _
        · have h0 : χ z = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hz (hχ_supp1 h)
          simp only [w_n, w, h0, zero_mul, sub_self, abs_zero]; positivity
      have h_end : |w_n y (t_start + τ) - w y (t_start + τ)| ≤ δ * (|B_χ| + 1) := by
        by_cases hy : y ∈ Metric.closedBall (0 : E) (R + 1)
        · have hyK : (y, t_start + τ) ∈ K_loc :=
            hK_sub ⟨hy, ⟨by linarith [hτ.1], by linarith [hτ.2]⟩⟩
          have h1 := hnv (y, t_start + τ) hyK
          rw [Real.dist_eq, abs_sub_comm] at h1
          have hb : |χ y| ≤ |B_χ| + 1 := by
            simpa [Real.norm_eq_abs] using (hBχ_bd y).trans (by linarith [le_abs_self B_χ])
          calc |χ y * v_k (φ n) y (t_start + τ) - χ y * v y (t_start + τ)|
              = |χ y| * |v_k (φ n) y (t_start + τ) - v y (t_start + τ)| := by
                  rw [← mul_sub, abs_mul]
            _ ≤ (|B_χ| + 1) * δ := mul_le_mul hb h1.le (abs_nonneg _) (by positivity)
            _ = δ * (|B_χ| + 1) := mul_comm _ _
        · have h0 : χ y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hy (hχ_supp1 h)
          simp only [w_n, w, h0, zero_mul, sub_self, abs_zero]; positivity
      have h_rhs : ∀ r ∈ Set.Ioo 0 τ, ∀ z : E,
          |f_n_c r z - g_lim_c r z| ≤ 3 * M_wt * δ := fun r hr z ↦ by
        have hr_cc : r ∈ Set.Icc 0 T_slab := ⟨hr.1.le, hr.2.le.trans hτ.2.le⟩
        have hr_ab : t_start + r ∈ Set.Ioo a b :=
          ⟨ha_lt.trans_le (by linarith [hr.1]),
            (by linarith [hr.2, hτ.2] : t_start + r < t_end).trans hb_lt⟩
        have hpI_r : pI r = t_start + r := by
          dsimp only [pI]; rw [Set.projIcc_of_mem hT_pos.le hr_cc]
        have hg_eq : g_lim_c r z = g_lim r z := by
          dsimp only [g_lim_c]; rw [Set.projIcc_of_mem hT_pos.le hr_cc]
        have hf_eq : f_n_c r z =
            χ z * (deriv (v_k (φ n) z) (t_start + r) -
              Δ (fun q ↦ v_k (φ n) q (t_start + r)) z) -
            2 * ⟪gradient χ z, gradient (fun q ↦ v_k (φ n) q (t_start + r)) z⟫_ℝ -
            v_k (φ n) z (t_start + r) * Δ χ z := by
          dsimp only [f_n_c]; rw [hpI_r]
          by_cases hzt : z ∈ tsupport χ
          · exact hw_pde z (hχ_supp_b hzt) (t_start + r) hr_ab
          · have h1 := hw_zero z (t_start + r) hr_ab hzt
            have hc0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hzt
            have hg0 : gradient χ z = 0 := by
              have := notMem_tsupport_iff_eventuallyEq.mp hzt
              simp [gradient, this.fderiv_eq]
            have hd0 : Δ χ z = 0 := by
              have hzx : χ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hzt
              have hf1 : fderiv ℝ χ =ᶠ[𝓝 z] 0 :=
                hzx.eventually_nhds.mono fun q hq ↦ by rw [EventuallyEq.fderiv_eq hq]; simp
              rw [TauCeti.laplacian_eq_traceL, hf1.fderiv_eq]; simp
            rw [h1, hc0, hg0, hd0]; simp
        rw [hf_eq, hg_eq]
        by_cases hz : z ∈ Metric.closedBall (0 : E) (R + 1)
        · have hzK : (z, t_start + r) ∈ K_loc :=
            hK_sub ⟨hz, ⟨by linarith [hr.1], by linarith [hr.2, hτ.2]⟩⟩
          have hdv : |v_k (φ n) z (t_start + r) - v z (t_start + r)| ≤ δ := by
            have := hnv (z, t_start + r) hzK; rw [Real.dist_eq, abs_sub_comm] at this; exact this.le
          have hdg : ‖gradient (fun q ↦ v_k (φ n) q (t_start + r)) z -
              gradient (fun q ↦ v q (t_start + r)) z‖ ≤ δ := by
            have := hng (z, t_start + r) hzK; rw [dist_eq_norm, norm_sub_rev] at this; exact this.le
          have hdF : |(deriv (v_k (φ n) z) (t_start + r) -
                Δ (fun q ↦ v_k (φ n) q (t_start + r)) z) - F_lim z (t_start + r)| ≤ δ := by
            have := hnF (z, t_start + r) hzK; rw [Real.dist_eq, abs_sub_comm] at this; exact this.le
          have hb1 : |χ z| ≤ M_wt := by
            have h := hBχ_bd z
            rw [Real.norm_eq_abs] at h
            exact (h.trans (by linarith [le_abs_self B_χ])).trans
              ((le_max_left _ _).trans (le_max_left _ _))
          have hb2 : 2 * ‖gradient χ z‖ ≤ M_wt := by
            have h := hB_grad_χ_bd z
            rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
            exact (show 2 * ‖gradient χ z‖ ≤ 2 * (max B_grad_χ 0 + 1) by
              linarith [le_max_left B_grad_χ 0]).trans
              ((le_max_right _ _).trans (le_max_left _ _))
          have hb3 : |Δ χ z| ≤ M_wt := by
            have h := hBΔχ_bd z
            rw [Real.norm_eq_abs] at h
            exact (h.trans (by linarith [le_abs_self B_Δχ])).trans (le_max_right _ _)
          let tA : ℝ := χ z * ((deriv (v_k (φ n) z) (t_start + r) -
            Δ (fun q ↦ v_k (φ n) q (t_start + r)) z) - F_lim z (t_start + r))
          let tB : ℝ := 2 * ⟪gradient χ z, gradient (fun q ↦ v_k (φ n) q (t_start + r)) z -
            gradient (fun q ↦ v q (t_start + r)) z⟫_ℝ
          let tC : ℝ := (v_k (φ n) z (t_start + r) - v z (t_start + r)) * Δ χ z
          have hsplit : (χ z * (deriv (v_k (φ n) z) (t_start + r) -
                  Δ (fun q ↦ v_k (φ n) q (t_start + r)) z) -
                2 * ⟪gradient χ z, gradient (fun q ↦ v_k (φ n) q (t_start + r)) z⟫_ℝ -
                v_k (φ n) z (t_start + r) * Δ χ z) - g_lim r z =
              tA - tB - tC := by
            dsimp only [g_lim, tA, tB, tC]; rw [inner_sub_right]; ring
          have hI1 : |tA| ≤ M_wt * δ := by
            dsimp only [tA]; rw [abs_mul]; exact mul_le_mul hb1 hdF (abs_nonneg _) hM_wt.le
          have hI2 : |tB| ≤ M_wt * δ := by
            dsimp only [tB]; rw [abs_mul, abs_of_pos two_pos]
            calc 2 * |⟪gradient χ z, gradient (fun q ↦ v_k (φ n) q (t_start + r)) z -
                    gradient (fun q ↦ v q (t_start + r)) z⟫_ℝ|
                ≤ 2 * (‖gradient χ z‖ * ‖gradient (fun q ↦ v_k (φ n) q (t_start + r)) z -
                    gradient (fun q ↦ v q (t_start + r)) z‖) := by
                  gcongr; exact abs_real_inner_le_norm _ _
              _ = (2 * ‖gradient χ z‖) * ‖gradient (fun q ↦ v_k (φ n) q (t_start + r)) z -
                    gradient (fun q ↦ v q (t_start + r)) z‖ := by ring
              _ ≤ M_wt * δ := mul_le_mul hb2 hdg (norm_nonneg _) hM_wt.le
          have hI3 : |tC| ≤ M_wt * δ := by
            dsimp only [tC]; rw [abs_mul, mul_comm]
            exact mul_le_mul hb3 hdv (abs_nonneg _) hM_wt.le
          rw [hsplit]
          calc |tA - tB - tC| ≤ |tA - tB| + |tC| := abs_sub _ _
            _ ≤ (|tA| + |tB|) + |tC| := add_le_add (abs_sub _ _) le_rfl
            _ ≤ 3 * M_wt * δ := by linarith [hI1, hI2, hI3]
        · have hc0 : χ z = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hz (hχ_supp1 h)
          have hg0 : gradient χ z = 0 :=
            image_eq_zero_of_notMem_tsupport fun h ↦ hz (h_grad_χ_supp h)
          have hd0 : Δ χ z = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hz (hΔχ_supp h)
          dsimp only [g_lim]; rw [hc0, hg0, hd0]
          simp only [zero_mul, inner_zero_left, mul_zero, sub_self, abs_zero]; positivity
      have h_C_diff : |TauCeti.heatCauchyPotential (fun z ↦ w_n z t_start) τ y -
            TauCeti.heatCauchyPotential (fun z ↦ w z t_start) τ y| ≤ δ * (|B_χ| + 1) := by
        have hadd := TauCeti.heatCauchyPotential_add (hwn_t₀_cont.sub hw_t₀_cont)
          (fun z ↦ by simpa [Real.norm_eq_abs] using h_start z) hw_t₀_cont
          (fun z ↦ by simpa [Real.norm_eq_abs] using hMw0' z) τ y
        have hfun : ((fun z ↦ w_n z t_start) - fun z ↦ w z t_start) + (fun z ↦ w z t_start) =
            fun z ↦ w_n z t_start := sub_add_cancel _ _
        rw [hfun] at hadd
        have hC_eq : TauCeti.heatCauchyPotential (fun z ↦ w_n z t_start) τ y -
              TauCeti.heatCauchyPotential (fun z ↦ w z t_start) τ y =
            TauCeti.heatCauchyPotential (fun z ↦ w_n z t_start - w z t_start) τ y := by
          change _ = TauCeti.heatCauchyPotential
            ((fun z ↦ w_n z t_start) - fun z ↦ w z t_start) τ y
          rw [hadd, add_sub_cancel_right]
        rw [hC_eq, ← Real.norm_eq_abs]
        exact TauCeti.norm_heatCauchyPotential_le
          (fun z ↦ by simpa [Real.norm_eq_abs] using h_start z) τ y
      have h_D_diff : |TauCeti.heatDuhamelPotential f_n_c τ y -
            TauCeti.heatDuhamelPotential g_lim_c τ y| ≤ 3 * M_wt * δ * τ := by
        have hadd := TauCeti.heatDuhamelPotential_add
          (hfnc_cont.sub hg_cont').stronglyMeasurable
          ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun r hr ↦ ae_of_all _ fun z ↦ by
            simpa [Real.norm_eq_abs] using h_rhs r hr z))
          hg_cont'.stronglyMeasurable
          ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun r hr ↦ ae_of_all _ fun z ↦ by
            simpa [Real.norm_eq_abs] using hMg r ⟨hr.1.le, hr.2.le.trans hτ.2.le⟩ z))
          hτ.1.le y
        have hfun : (fun r z ↦ f_n_c r z - g_lim_c r z) + g_lim_c = f_n_c := by
          ext r z; exact sub_add_cancel _ _
        rw [hfun] at hadd
        have hD_eq : TauCeti.heatDuhamelPotential f_n_c τ y -
              TauCeti.heatDuhamelPotential g_lim_c τ y =
            TauCeti.heatDuhamelPotential (fun r z ↦ f_n_c r z - g_lim_c r z) τ y := by
          rw [hadd, add_sub_cancel_right]
        rw [hD_eq, ← Real.norm_eq_abs]
        refine TauCeti.norm_heatDuhamelPotential_le hτ.1.le ?_ y
        rw [ae_restrict_iff' measurableSet_Ioo]
        exact ae_of_all _ fun r hr ↦ ae_of_all _ fun z ↦ by
          simpa [Real.norm_eq_abs] using h_rhs r hr z
      have h1 : |w y (t_start + τ) -
            (TauCeti.heatCauchyPotential (fun z ↦ w z t_start) τ y +
              TauCeti.heatDuhamelPotential g_lim_c τ y)| ≤
          2 * (δ * (|B_χ| + 1)) + 3 * M_wt * δ * τ := by
        let t1 : ℝ := w y (t_start + τ) - w_n y (t_start + τ)
        let t2 : ℝ := TauCeti.heatCauchyPotential (fun z ↦ w_n z t_start) τ y -
          TauCeti.heatCauchyPotential (fun z ↦ w z t_start) τ y
        let t3 : ℝ := TauCeti.heatDuhamelPotential f_n_c τ y -
          TauCeti.heatDuhamelPotential g_lim_c τ y
        have htri : w y (t_start + τ) -
              (TauCeti.heatCauchyPotential (fun z ↦ w z t_start) τ y +
                TauCeti.heatDuhamelPotential g_lim_c τ y) = t1 + t2 + t3 := by
          dsimp only [t1, t2, t3]; rw [h_eq_n]; ring
        have h_end' : |t1| ≤ δ * (|B_χ| + 1) := by
          dsimp only [t1]; rw [abs_sub_comm]; exact h_end
        rw [htri]
        calc |t1 + t2 + t3| ≤ |t1 + t2| + |t3| := abs_add_le _ _
          _ ≤ (|t1| + |t2|) + |t3| := add_le_add (abs_add_le _ _) le_rfl
          _ ≤ 2 * (δ * (|B_χ| + 1)) + 3 * M_wt * δ * τ := by
              linarith [h_end', h_C_diff, h_D_diff]
      have h_eps : 2 * (δ * (|B_χ| + 1)) + 3 * M_wt * δ * τ ≤ ε := by
        have hB1 : |B_χ| + 1 ≤ M_wt := (le_max_left _ _).trans (le_max_left _ _)
        have hτT : τ ≤ T_slab + 1 := by linarith [hτ.2]
        have hsum : 2 * (δ * (|B_χ| + 1)) + 3 * M_wt * δ * τ ≤
            5 * M_wt * (T_slab + 1) * δ := by
          have h2 : 2 * (δ * (|B_χ| + 1)) ≤ 2 * (δ * M_wt) := by gcongr
          have h3 : 3 * M_wt * δ * τ ≤ 3 * M_wt * δ * (T_slab + 1) := by gcongr
          have hT1 : 1 ≤ T_slab + 1 := by linarith [hT_pos]
          nlinarith [mul_nonneg hM_wt.le hδ.le]
        have h5 : 5 * M_wt * (T_slab + 1) * δ = (5 / 12 : ℝ) * ε := by
          dsimp [δ]; field_simp [hM_wt.ne', (show 0 < T_slab + 1 by positivity).ne']; ring
        linarith
      simpa [Real.dist_eq] using h1.trans h_eps
    obtain ⟨H_loc, hH_loc_nn, hH_loc⟩ := hhol (R + 2) (by positivity)
    obtain ⟨M_v, hMv⟩ := hK_loc_cpt.exists_bound_of_continuousOn
      (hv_cont.continuousOn.mono (Set.subset_univ _))
    obtain ⟨M_g', hMg'⟩ := hK_loc_cpt.exists_bound_of_continuousOn
      (hg_cont.continuousOn.mono (Set.subset_univ _))
    obtain ⟨M_F, hMF⟩ := hK_loc_cpt.exists_bound_of_continuousOn
      (hF_cont.continuousOn.mono (Set.subset_univ _))
    let M_loc : ℝ := max (max (max M_v 0) (max M_g' 0)) (max M_F 0)
    have hM_loc_nn : 0 ≤ M_loc := by positivity
    obtain ⟨C₁, hC₁⟩ := holderWith_inner_cutoff (N := N) (G := ℝ) hR0 hM_loc_nn hH_loc_nn
      (hχ_cd.of_le (by simp)) hχ_supp1
    obtain ⟨C₂, hC₂⟩ := holderWith_inner_cutoff (N := N) (G := E) hR0 hM_loc_nn hH_loc_nn
      h_grad_χ_cd1 h_grad_χ_supp
    obtain ⟨C₃, hC₃⟩ := holderWith_inner_cutoff (N := N) (G := ℝ) hR0 hM_loc_nn hH_loc_nn
      hΔχ_cd1 hΔχ_supp
    have hg_hol : ∀ r ∈ Set.Icc 0 T_slab,
        HolderWith (C₁ + 2 * C₂ + C₃) ((1 : ℝ≥0) / 2) (g_lim_c r) := fun r _ ↦ by
      let tr : ℝ := t_start + (Set.projIcc 0 T_slab hT_pos.le r : ℝ)
      have htr_mem : tr ∈ Set.Icc (-(R + 2) ^ 2) ((R + 2) ^ 2) :=
        ⟨by linarith [(Set.projIcc 0 T_slab hT_pos.le r).2.1, ha_lt],
          by linarith [(Set.projIcc 0 T_slab hT_pos.le r).2.2, hb_lt]⟩
      have hh := hH_loc tr htr_mem
      have h1 : HolderWith C₁ ((1 : ℝ≥0) / 2) (fun y ↦ χ y * F_lim y tr) := by
        simpa [real_inner_comm] using hC₁ (α := fun y ↦ F_lim y tr)
          (fun y hy ↦ (hMF (y, tr) ⟨hy, htr_mem⟩).trans
            ((le_max_left _ _).trans (le_max_right _ _)))
          (fun x hx y hy ↦ hh.2.2 x hx y hy)
      have h2 : HolderWith (2 * C₂) ((1 : ℝ≥0) / 2)
          (fun y ↦ 2 * ⟪gradient χ y, gradient (fun q ↦ v q tr) y⟫_ℝ) := by
        have h2a := hC₂ (α := fun y ↦ gradient (fun q ↦ v q tr) y)
          (fun y hy ↦ (hMg' (y, tr) ⟨hy, htr_mem⟩).trans
            ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))))
          (fun x hx y hy ↦ hh.2.1 x hx y hy)
        have h2s : HolderWith (C₂ * ‖(2 : ℝ)‖₊) ((1 : ℝ≥0) / 2)
            ((2 : ℝ) • fun y ↦ ⟪gradient (fun q ↦ v q tr) y, gradient χ y⟫_ℝ) :=
          h2a.smul (2 : ℝ)
        have h2_eq : (fun y ↦ 2 * ⟪gradient χ y, gradient (fun q ↦ v q tr) y⟫_ℝ) =
            (2 : ℝ) • fun y ↦ ⟪gradient (fun q ↦ v q tr) y, gradient χ y⟫_ℝ :=
          funext fun y ↦ by rw [Pi.smul_apply, smul_eq_mul, real_inner_comm]
        rw [h2_eq, show (2 * C₂ : ℝ≥0) = C₂ * ‖(2 : ℝ)‖₊ by simp [mul_comm]]
        exact h2s
      have h3 : HolderWith C₃ ((1 : ℝ≥0) / 2) (fun y ↦ v y tr * Δ χ y) := by
        have h3_eq : (fun y ↦ v y tr * Δ χ y) = fun y ↦ ⟪v y tr, Δ χ y⟫_ℝ :=
          funext fun y ↦ by simp [mul_comm]
        rw [h3_eq]
        exact hC₃ (α := fun y ↦ v y tr)
          (fun y hy ↦ (hMv (y, tr) ⟨hy, htr_mem⟩).trans
            ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))))
          (fun x hx y hy ↦ hh.1 x hx y hy)
      exact holderOnWith_univ.mp
        (((h1.holderOnWith Set.univ).sub (h2.holderOnWith Set.univ)).sub
          (h3.holderOnWith Set.univ))
    obtain ⟨hc_c21, hc_pde⟩ := heatCauchyPotential_isClassicalC21On hw_t₀_cont hMw0'
    obtain ⟨hd_c21, hd_pde⟩ := heatDuhamelPotential_isClassicalC21On hT_pos hg_cont' hMg hg_hol
    let W : E → ℝ → ℝ := fun y τ ↦
      TauCeti.heatCauchyPotential (fun z ↦ w z t_start) τ y +
        TauCeti.heatDuhamelPotential g_lim_c τ y
    let W_shift : E → ℝ → ℝ := fun y s ↦ W y (s - t_start)
    have hW_c21 : IsClassicalC21On Set.univ (Set.Ioo 0 T_slab) W := by
      have hc_sub : IsClassicalC21On Set.univ (Set.Ioo 0 T_slab)
          (fun x t ↦ TauCeti.heatCauchyPotential (fun z ↦ w z t_start) t x) :=
        hc_c21.mono isOpen_univ isOpen_Ioo subset_rfl (fun _ h ↦ h.1)
      obtain ⟨_, _, hc_sp, hc_tm, hc_c, hc_g, hc_f2, hc_dt⟩ := isClassicalC21On_def.mp hc_sub
      obtain ⟨_, _, hd_sp, hd_tm, hd_c, hd_g, hd_f2, hd_dt⟩ := isClassicalC21On_def.mp hd_c21
      refine isClassicalC21On_def.mpr ⟨isOpen_univ, isOpen_Ioo,
        fun s hs ↦ (hc_sp s hs).add (hd_sp s hs),
        fun y hy ↦ (hc_tm y hy).add (hd_tm y hy),
        hc_c.add hd_c, ?_, ?_, ?_⟩
      · refine (hc_g.add hd_g).congr fun q hq ↦ ?_
        have h1 := ((hc_sp q.2 hq.2).contDiffAt
          (isOpen_univ.mem_nhds (Set.mem_univ q.1))).differentiableAt (by decide)
        have h2 := ((hd_sp q.2 hq.2).contDiffAt
          (isOpen_univ.mem_nhds (Set.mem_univ q.1))).differentiableAt (by decide)
        have hfd : fderiv ℝ (fun y ↦ W y q.2) q.1 =
            fderiv ℝ (fun y ↦ TauCeti.heatCauchyPotential (fun z ↦ w z t_start) q.2 y) q.1 +
              fderiv ℝ (fun y ↦ TauCeti.heatDuhamelPotential g_lim_c q.2 y) q.1 :=
          fderiv_add h1 h2
        change gradient (fun y ↦ W y q.2) q.1 =
          gradient (fun y ↦ TauCeti.heatCauchyPotential (fun z ↦ w z t_start) q.2 y) q.1 +
            gradient (fun y ↦ TauCeti.heatDuhamelPotential g_lim_c q.2 y) q.1
        rw [gradient, gradient, gradient, hfd, map_add]
      · refine (hc_f2.add hd_f2).congr fun q hq ↦ ?_
        have h_eq : fderiv ℝ (fun y ↦ W y q.2) =
            fderiv ℝ (fun z ↦ TauCeti.heatCauchyPotential (fun z' ↦ w z' t_start) q.2 z) +
              fderiv ℝ (fun z ↦ TauCeti.heatDuhamelPotential g_lim_c q.2 z) :=
          funext fun y ↦ by
            have h1 := ((hc_sp q.2 hq.2).contDiffAt
              (isOpen_univ.mem_nhds (Set.mem_univ y))).differentiableAt (by decide)
            have h2 := ((hd_sp q.2 hq.2).contDiffAt
              (isOpen_univ.mem_nhds (Set.mem_univ y))).differentiableAt (by decide)
            exact fderiv_add h1 h2
        have hd1 : DifferentiableAt ℝ
            (fderiv ℝ (fun z ↦ TauCeti.heatCauchyPotential (fun z' ↦ w z' t_start) q.2 z)) q.1 :=
          ((contDiffOn_univ.mp (hc_sp q.2 hq.2)).fderiv_right (m := 1) le_rfl).differentiable
            one_ne_zero q.1
        have hd2 : DifferentiableAt ℝ
            (fderiv ℝ (fun z ↦ TauCeti.heatDuhamelPotential g_lim_c q.2 z)) q.1 :=
          ((contDiffOn_univ.mp (hd_sp q.2 hq.2)).fderiv_right (m := 1) le_rfl).differentiable
            one_ne_zero q.1
        change fderiv ℝ (fderiv ℝ (fun y ↦ W y q.2)) q.1 =
          fderiv ℝ (fderiv ℝ (fun z ↦ TauCeti.heatCauchyPotential (fun z' ↦ w z' t_start) q.2 z))
            q.1 +
          fderiv ℝ (fderiv ℝ (fun z ↦ TauCeti.heatDuhamelPotential g_lim_c q.2 z)) q.1
        rw [h_eq, fderiv_add hd1 hd2]
      · refine (hc_dt.add hd_dt).congr fun q hq ↦ ?_
        have h1 : DifferentiableAt ℝ
            (fun τ ↦ TauCeti.heatCauchyPotential (fun z ↦ w z t_start) τ q.1) q.2 :=
          ((hc_tm q.1 (Set.mem_univ _)).differentiableOn one_ne_zero q.2 hq.2).differentiableAt
            (isOpen_Ioo.mem_nhds hq.2)
        have h2 : DifferentiableAt ℝ (fun τ ↦ TauCeti.heatDuhamelPotential g_lim_c τ q.1) q.2 :=
          ((hd_tm q.1 (Set.mem_univ _)).differentiableOn one_ne_zero q.2 hq.2).differentiableAt
            (isOpen_Ioo.mem_nhds hq.2)
        exact deriv_add h1 h2
    have hWs_c21 : IsClassicalC21On Set.univ (Set.Ioo t_start t_end) W_shift := by
      have heq_Ws :
          (fun y s ↦ (1 : ℝ) * W ((0 : E) + (1 : ℝ) • y) (-t_start + (1 : ℝ) * s)) = W_shift := by
        ext y s; simp [W_shift, sub_eq_neg_add]
      exact heq_Ws ▸ hW_c21.comp_affine isOpen_univ isOpen_Ioo
        (0 : E) one_ne_zero (-t_start) one_ne_zero 1
        (fun _ _ ↦ Set.mem_univ _) fun s hs ↦ by
        rw [Set.mem_Ioo] at hs ⊢; dsimp [T_slab]; constructor <;> linarith
    have hv_eq_Ws : ∀ y ∈ Metric.ball (0 : E) R, ∀ s ∈ Set.Ioo t_start t_end,
        v y s = W_shift y s := fun y hy s hs ↦ by
      have hχ1 : χ y = 1 := hχ_one (Metric.ball_subset_closedBall hy)
      have hτ : s - t_start ∈ Set.Ioo 0 T_slab :=
        ⟨sub_pos.mpr hs.1, by dsimp [T_slab]; linarith [hs.2]⟩
      have h := hrep_lim (s - t_start) hτ y
      dsimp only [w] at h
      rw [show t_start + (s - t_start) = s by ring, hχ1, one_mul] at h
      exact h
    have hv_loc_c21 : IsClassicalC21On (Metric.ball (0 : E) R) (Set.Ioo t_start t_end) v := by
      have hsub := hWs_c21.mono Metric.isOpen_ball isOpen_Ioo
        (Set.subset_univ (Metric.ball (0 : E) R)) subset_rfl
      obtain ⟨_, _, hsp, htm, hc, hg, hf2, hdt⟩ := isClassicalC21On_def.mp hsub
      refine isClassicalC21On_def.mpr ⟨Metric.isOpen_ball, isOpen_Ioo, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro s hs; exact (hsp s hs).congr fun y hy ↦ hv_eq_Ws y hy s hs
      · intro y hy; exact (htm y hy).congr fun s hs ↦ hv_eq_Ws y hy s hs
      · exact hc.congr fun q hq ↦ hv_eq_Ws q.1 hq.1 q.2 hq.2
      · exact hg.congr fun q hq ↦ by
          have hev : (fun y ↦ v y q.2) =ᶠ[𝓝 q.1] fun y ↦ W_shift y q.2 :=
            eventually_of_mem (Metric.isOpen_ball.mem_nhds hq.1) fun y hy ↦ hv_eq_Ws y hy q.2 hq.2
          exact congrArg (InnerProductSpace.toDual ℝ E).symm hev.fderiv_eq
      · exact hf2.congr fun q hq ↦ by
          have hev : fderiv ℝ (fun y ↦ v y q.2) =ᶠ[𝓝 q.1] fderiv ℝ (fun y ↦ W_shift y q.2) :=
            eventually_of_mem (Metric.isOpen_ball.mem_nhds hq.1) fun y hy ↦
              Filter.EventuallyEq.fderiv_eq (eventually_of_mem (Metric.isOpen_ball.mem_nhds hy)
                fun z hz ↦ hv_eq_Ws z hz q.2 hq.2)
          exact hev.fderiv_eq
      · exact hdt.congr fun q hq ↦ by
          have hev : v q.1 =ᶠ[𝓝 q.2] W_shift q.1 :=
            eventually_of_mem (isOpen_Ioo.mem_nhds hq.2) fun s hs ↦ hv_eq_Ws q.1 hq.1 s hs
          exact hev.deriv_eq
    have hpde_pt : deriv (v x₀) t₀ - Δ (fun y ↦ v y t₀) x₀ = F_lim x₀ t₀ := by
      have hτ₀ : t₀ - t_start ∈ Set.Ioo 0 T_slab :=
        ⟨sub_pos.mpr ht₀_mem.1, by dsimp [T_slab]; linarith [ht₀_mem.2]⟩
      have hev_t : v x₀ =ᶠ[𝓝 t₀] fun s ↦ W x₀ (s - t_start) :=
        eventually_of_mem (isOpen_Ioo.mem_nhds ht₀_mem) fun s hs ↦ hv_eq_Ws x₀ hx₀_ball s hs
      have hev_x : (fun y ↦ v y t₀) =ᶠ[𝓝 x₀] fun y ↦ W y (t₀ - t_start) :=
        eventually_of_mem (Metric.isOpen_ball.mem_nhds hx₀_ball)
          fun y hy ↦ hv_eq_Ws y hy t₀ ht₀_mem
      have hdt_v : deriv (v x₀) t₀ = deriv (fun τ ↦ W x₀ τ) (t₀ - t_start) := by
        rw [hev_t.deriv_eq]
        have hW_diff : DifferentiableAt ℝ (W x₀) (t₀ - t_start) :=
          ((isClassicalC21On_def.mp hW_c21).2.2.2.1 x₀ (Set.mem_univ _)).differentiableOn
            one_ne_zero _ hτ₀ |>.differentiableAt (isOpen_Ioo.mem_nhds hτ₀)
        exact ((hW_diff.hasDerivAt.comp t₀ ((hasDerivAt_id t₀).sub_const t_start)).congr_deriv
          (mul_one _)).deriv
      have hΔ_v : Δ (fun y ↦ v y t₀) x₀ = Δ (fun y ↦ W y (t₀ - t_start)) x₀ := by
        have hfd : fderiv ℝ (fun y ↦ v y t₀) =ᶠ[𝓝 x₀] fderiv ℝ (fun y ↦ W y (t₀ - t_start)) :=
          hev_x.eventually_nhds.mono fun y hy ↦ Filter.EventuallyEq.fderiv_eq hy
        rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, hfd.fderiv_eq]
      have hdt_W : deriv (fun τ ↦ W x₀ τ) (t₀ - t_start) =
          deriv (fun τ ↦ TauCeti.heatCauchyPotential (fun z ↦ w z t_start) τ x₀) (t₀ - t_start) +
            deriv (fun τ ↦ TauCeti.heatDuhamelPotential g_lim_c τ x₀) (t₀ - t_start) := by
        have h1 : DifferentiableAt ℝ
            (fun τ ↦ TauCeti.heatCauchyPotential (fun z ↦ w z t_start) τ x₀) (t₀ - t_start) :=
          ((isClassicalC21On_def.mp hc_c21).2.2.2.1 x₀ (Set.mem_univ _)).differentiableOn
            one_ne_zero _ hτ₀.1 |>.differentiableAt (isOpen_Ioi.mem_nhds hτ₀.1)
        have h2 : DifferentiableAt ℝ (fun τ ↦ TauCeti.heatDuhamelPotential g_lim_c τ x₀)
            (t₀ - t_start) :=
          ((isClassicalC21On_def.mp hd_c21).2.2.2.1 x₀ (Set.mem_univ _)).differentiableOn
            one_ne_zero _ hτ₀ |>.differentiableAt (isOpen_Ioo.mem_nhds hτ₀)
        exact deriv_add h1 h2
      have hΔ_W : Δ (fun y ↦ W y (t₀ - t_start)) x₀ =
          Δ (fun y ↦ TauCeti.heatCauchyPotential (fun z ↦ w z t_start) (t₀ - t_start) y) x₀ +
            Δ (fun y ↦ TauCeti.heatDuhamelPotential g_lim_c (t₀ - t_start) y) x₀ := by
        have h1 : ContDiffAt ℝ 2 (fun y ↦
            TauCeti.heatCauchyPotential (fun z ↦ w z t_start) (t₀ - t_start) y) x₀ :=
          ((isClassicalC21On_def.mp hc_c21).2.2.1 (t₀ - t_start) hτ₀.1).contDiffAt
            (isOpen_univ.mem_nhds (Set.mem_univ _))
        have h2 : ContDiffAt ℝ 2 (fun y ↦
            TauCeti.heatDuhamelPotential g_lim_c (t₀ - t_start) y) x₀ :=
          ((isClassicalC21On_def.mp hd_c21).2.2.1 (t₀ - t_start) hτ₀).contDiffAt
            (isOpen_univ.mem_nhds (Set.mem_univ _))
        exact h1.laplacian_add h2
      have h_ev_χ : χ =ᶠ[𝓝 x₀] 1 :=
        eventually_of_mem (Metric.isOpen_ball.mem_nhds hx₀_ball)
          fun y hy ↦ hχ_one (Metric.ball_subset_closedBall hy)
      have hg_val : g_lim_c (t₀ - t_start) x₀ = F_lim x₀ t₀ := by
        dsimp only [g_lim_c]
        rw [Set.projIcc_of_mem hT_pos.le (Set.Ioo_subset_Icc_self hτ₀)]
        dsimp only [g_lim]
        have hχx₀ : χ x₀ = 1 := h_ev_χ.eq_of_nhds
        have hgx₀ : gradient χ x₀ = 0 := by simp [gradient, h_ev_χ.fderiv_eq]
        have hΔx₀ : Δ χ x₀ = 0 := by
          have hf1 : fderiv ℝ χ =ᶠ[𝓝 x₀] fun _ ↦ 0 :=
            h_ev_χ.eventually_nhds.mono fun y hy ↦ by
              have hfd : fderiv ℝ χ y = fderiv ℝ (fun _ : E ↦ (1 : ℝ)) y :=
                Filter.EventuallyEq.fderiv_eq hy
              rw [hfd]
              exact (hasFDerivAt_const (1 : ℝ) y).fderiv
          rw [TauCeti.laplacian_eq_traceL, hf1.fderiv_eq]; simp
        rw [hχx₀, hgx₀, hΔx₀, show t_start + (t₀ - t_start) = t₀ by ring]; simp
      rw [hdt_v, hΔ_v, hdt_W, hΔ_W,
        show (deriv (fun τ ↦ TauCeti.heatCauchyPotential (fun z ↦ w z t_start) τ x₀)
              (t₀ - t_start) +
            deriv (fun τ ↦ TauCeti.heatDuhamelPotential g_lim_c τ x₀) (t₀ - t_start)) -
          (Δ (fun y ↦ TauCeti.heatCauchyPotential (fun z ↦ w z t_start) (t₀ - t_start) y) x₀ +
            Δ (fun y ↦ TauCeti.heatDuhamelPotential g_lim_c (t₀ - t_start) y) x₀) =
          (deriv (fun τ ↦ TauCeti.heatCauchyPotential (fun z ↦ w z t_start) τ x₀) (t₀ - t_start) -
            Δ (fun y ↦ TauCeti.heatCauchyPotential (fun z ↦ w z t_start) (t₀ - t_start) y) x₀) +
          (deriv (fun τ ↦ TauCeti.heatDuhamelPotential g_lim_c τ x₀) (t₀ - t_start) -
            Δ (fun y ↦ TauCeti.heatDuhamelPotential g_lim_c (t₀ - t_start) y) x₀) by ring,
        hc_pde x₀ (t₀ - t_start) hτ₀.1, sub_self, zero_add, hd_pde x₀ (t₀ - t_start) hτ₀, hg_val]
    exact ⟨R, t_start, t_end, hR0, ht₀_mem.1, ht₀_mem.2, hx₀_ball, hv_loc_c21, hpde_pt⟩
  refine ⟨isClassicalC21On_def.mpr ⟨isOpen_univ, isOpen_univ, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      fun x t ↦ (h_loc x t).choose_spec.choose_spec.choose_spec.2.2.2.2.2⟩
  · intro t _
    rw [contDiffOn_univ, contDiff_iff_contDiffAt]
    intro x
    obtain ⟨R, a, b, -, hat, htb, hx, hc21, -⟩ := h_loc x t
    exact ((isClassicalC21On_def.mp hc21).2.2.1 t ⟨hat, htb⟩).contDiffAt
      (Metric.isOpen_ball.mem_nhds hx)
  · intro x _
    rw [contDiffOn_univ, contDiff_iff_contDiffAt]
    intro t
    obtain ⟨R, a, b, -, hat, htb, hx, hc21, -⟩ := h_loc x t
    exact ((isClassicalC21On_def.mp hc21).2.2.2.1 x hx).contDiffAt
      (isOpen_Ioo.mem_nhds ⟨hat, htb⟩)
  · exact hv_cont.continuousOn
  · exact hg_cont.continuousOn
  · rw [Set.univ_prod_univ, continuousOn_univ, continuous_iff_continuousAt]
    rintro ⟨x, t⟩
    obtain ⟨R, a, b, -, hat, htb, hx, hc21, -⟩ := h_loc x t
    exact ((isClassicalC21On_def.mp hc21).2.2.2.2.2.2.1).continuousAt
      ((Metric.isOpen_ball.prod isOpen_Ioo).mem_nhds ⟨hx, ⟨hat, htb⟩⟩)
  · rw [Set.univ_prod_univ, continuousOn_univ, continuous_iff_continuousAt]
    rintro ⟨x, t⟩
    obtain ⟨R, a, b, -, hat, htb, hx, hc21, -⟩ := h_loc x t
    exact ((isClassicalC21On_def.mp hc21).2.2.2.2.2.2.2).continuousAt
      ((Metric.isOpen_ball.prod isOpen_Ioo).mem_nhds ⟨hx, ⟨hat, htb⟩⟩)

end ClassicalLimit

end Papers.arxiv_2408_02893
