module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng-Yi Liao, Lijun Ding, Yang Zheng,
   "Inexact Augmented Lagrangian Methods for Conic Programs: Quadratic Growth and Linear
   Convergence", arXiv:2410.22683v1, https://arxiv.org/abs/2410.22683v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22683.ALMPrimalBridge

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Primal Augmented Lagrangian Method Convergence and Witnesses

This module formalizes the asymptotic and linear convergence theorems and source-errata witnesses
for the primal Augmented Lagrangian Method (ALM) from Sections 4.1–4.2 and Appendix E.1–E.2
(`prop:asymptotic-conic-alm`, `prop:consequence-stopping-b`, and `prop:KKT-residual` / Theorem 3,
`main-SDP.tex`) of Liao–Ding–Zheng (`arXiv:2410.22683v1`), building on the primal ALM definitions,
Moreau-envelope identification, and PPM–ALM bridge in `ALMPrimalBridge`:

1. **Asymptotic convergence (`prop:asymptotic-conic-alm`)**: `primalALM_asymptotic_convergence`
   (Parts a/b/c via `isBounded_primalResidualSublevel_iff_isBounded_primalSolSet`).
2. **Step-length bound & Theorem 3 (`prop:consequence-stopping-b`, `prop:KKT-residual`)**:
   `primalALM_step_le_infDist` and `primalALM_linear_convergence` (Parts a/b).
3. **Source discrepancies & witnesses**: Section 4.1 (`main-SDP.tex:422`) prints `+⟪Z, X⟫`
instead of
   `-⟪Z, X⟫` (`primalLagrangian_printed_sign_counterexample`), and `prop:Moreau-envelope`
   (`main-SDP.tex:1382`) writes `min_X L_r(X, w)` in place of `inf_X L_r(X, w)`
   (`primalAugDual_unattained_witness`).
-/

@[expose] public section

namespace Papers.arxiv_2410_22683

open Filter Matrix Metric Set Topology
open ProperCone (psdCone)
open scoped BigOperators InnerProductSpace NNReal

/-! ### Private Helpers -/

section Helpers

private lemma eq_coe_of_ne_top_ne_bot {z : EReal} (htop : z ≠ ⊤) (hbot : z ≠ ⊥) :
    ∃ r : ℝ, z = r := ⟨z.toReal, (EReal.coe_toReal htop hbot).symm⟩

private lemma eq_top_of_forall_coe_lt {a : EReal} (h : ∀ M : ℝ, (M : EReal) < a) : a = ⊤ := by
  by_contra hne; rcases eq_or_ne a ⊥ with rfl | hbot
  · exact absurd (h 0) (not_lt_of_ge bot_le)
  · obtain ⟨r, rfl⟩ := eq_coe_of_ne_top_ne_bot hne hbot; exact absurd (h r) (lt_irrefl _)

private lemma norm_fst_le_prod {E G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup G]
    (w : WithLp 2 (E × G)) : ‖w.fst‖ ≤ ‖w‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  (by rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_right (sq_nonneg _))

private lemma norm_snd_le_prod {E G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup G]
    (w : WithLp 2 (E × G)) : ‖w.snd‖ ≤ ‖w‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  (by rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_left (sq_nonneg _))

private lemma eq_zero_of_mapClusterPt_tendsto_zero {E : Type*} [TopologicalSpace E]
    {f : E → ℝ} {X_inf : E} {X : ℕ → E} (hf : Continuous f) (hclust : MapClusterPt X_inf atTop X)
    (htend : Tendsto (fun k ↦ f (X k)) atTop (𝓝 0)) : f X_inf = 0 :=
  eq_of_nhds_neBot ((hclust.continuousAt_comp hf.continuousAt).clusterPt.mono htend)

private lemma tendsto_div_of_ge {f : ℕ → ℝ} {r : ℕ → ℝ≥0} {r_inf : ℝ≥0} (hr_pos : 0 < r_inf)
    (hr_lb : ∀ k, r_inf ≤ r k) (hf_nn : ∀ k, 0 ≤ f k) (hf_lim : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun k ↦ f k / (r k : ℝ)) atTop (𝓝 0) :=
  squeeze_zero (fun k ↦ div_nonneg (hf_nn k) (NNReal.coe_nonneg _)) (fun k ↦
    div_le_div_of_nonneg_left (hf_nn k) (NNReal.coe_pos.2 hr_pos) (NNReal.coe_le_coe.2 (hr_lb k)))
    (by simpa only [zero_div] using hf_lim.div_const (r_inf : ℝ))

end Helpers

/-! ### Asymptotic Convergence (`prop:asymptotic-conic-alm`) -/

section AsymptoticConvergence

private lemma primalALM_primal_psd_proj_mem {n F : Type*} [Fintype n] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {A : SymmFrobenius n →L[ℝ] F} {b : F}
    {r : ℕ → ℝ≥0} (hr : ∀ k, 0 < r k) {X : ℕ → SymmFrobenius n}
    {w : ℕ → WithLp 2 (F × SymmFrobenius n)} (hupd : SatisfiesPrimalALMUpdates A b r X w)
    (k : ℕ) : X (k + 1) + (r k : ℝ)⁻¹ • ((w (k + 1)).snd - (w k).snd) ∈ psdCone n := by
  have hr_pos : (0 : ℝ) < r k := NNReal.coe_pos.2 (hr k)
  let z := (r k : ℝ) • X (k + 1) - (w k).snd
  have hz := (psdCone n).add_polar_proj_eq_self z
  have hpol : (psdCone n).polar.proj z = -(w (k + 1)).snd := by
    rw [(psdCone n).polar_proj_eq_neg_innerDual_proj_neg z, ProperCone.innerDual_psdCone,
      hupd k, primalALMNextDual_snd]; congr 2; dsimp only [z]; abel
  rw [hpol] at hz
  have hmul : (r k : ℝ) • X (k + 1) + ((w (k + 1)).snd - (w k).snd) = (psdCone n).proj z := by
    calc _ = z + (w (k + 1)).snd := by dsimp only [z]; abel
      _ = ((psdCone n).proj z + -(w (k + 1)).snd) + (w (k + 1)).snd := by rw [hz]
      _ = _ := by abel
  have hsmul := (psdCone n).smul_mem ((psdCone n).proj_mem z) (inv_nonneg.2 hr_pos.le)
  rwa [← hmul, smul_add, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul] at hsmul

private lemma primalALM_primal_psd_dist_bound {n F : Type*} [Fintype n] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {A : SymmFrobenius n →L[ℝ] F} {b : F}
    {r : ℕ → ℝ≥0} (hr : ∀ k, 0 < r k) {X : ℕ → SymmFrobenius n}
    {w : ℕ → WithLp 2 (F × SymmFrobenius n)} (hupd : SatisfiesPrimalALMUpdates A b r X w)
    (k : ℕ) : Metric.infDist (X (k + 1)) (psdCone n : Set _) ≤
      ‖(w k).snd - (w (k + 1)).snd‖ / (r k : ℝ) := by
  have hle := Metric.infDist_le_dist_of_mem (x := X (k + 1))
    (primalALM_primal_psd_proj_mem hr hupd k)
  rwa [dist_eq_norm, show X (k + 1) - (X (k + 1) + (r k : ℝ)⁻¹ • ((w (k + 1)).snd - (w k).snd)) =
      (r k : ℝ)⁻¹ • ((w k).snd - (w (k + 1)).snd) by module, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 (NNReal.coe_pos.2 (hr k)).le), inv_mul_eq_div] at hle

private lemma primalALM_primal_affine_residual {n F : Type*} [Fintype n] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {A : SymmFrobenius n →L[ℝ] F} {b : F} {r : ℕ → ℝ≥0} (hr : ∀ k, 0 < r k)
    {X : ℕ → SymmFrobenius n} {w : ℕ → WithLp 2 (F × SymmFrobenius n)}
    (hupd : SatisfiesPrimalALMUpdates A b r X w) (k : ℕ) :
    ‖A (X (k + 1)) - b‖ = ‖(w k).fst - (w (k + 1)).fst‖ / (r k : ℝ) := by
  have hr_pos : (0 : ℝ) < r k := NNReal.coe_pos.2 (hr k)
  have hfst : (w k).fst - (w (k + 1)).fst = (r k : ℝ) • (A (X (k + 1)) - b) := by
    rw [hupd k, primalALMNextDual_fst]; module
  rw [hfst, norm_smul, Real.norm_of_nonneg hr_pos.le, mul_div_cancel_left₀ _ hr_pos.ne']

private lemma primalALM_cost_gap_bound {n F : Type*} [Fintype n] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {A : SymmFrobenius n →L[ℝ] F} {b : F}
    {C : SymmFrobenius n} (hsd : sdpStrongDuality A b C) (hD_ne : (dualSolSet A b C).Nonempty)
    {r : ℕ → ℝ≥0} (hr : ∀ k, 0 < r k) {X : ℕ → SymmFrobenius n}
    {w : ℕ → WithLp 2 (F × SymmFrobenius n)} (hupd : SatisfiesPrimalALMUpdates A b r X w)
    (k : ℕ) : inner ℝ C (X (k + 1)) - ((psdCone n).primalOptVal A b C).toReal ≤
      (primalAugLagrangian A b C (r k) (X (k + 1)) (w k) -
          (primalAugDualFun A b C (r k) (w k)).toReal) +
        (‖w k‖ ^ 2 - ‖w (k + 1)‖ ^ 2) / (2 * (r k : ℝ)) := by
  obtain ⟨wStar, hwStar⟩ := hD_ne; obtain ⟨_, _, hwVal⟩ := mem_dualSolSet_iff_val.mp hwStar
  have hp_eq : ((psdCone n).primalOptVal A b C).toReal = inner ℝ b wStar.fst := by
    rw [hsd, hwVal, EReal.toReal_coe]
  have hD_feas : ((psdCone n).dualFeasible A C).Nonempty := ⟨wStar.fst, hwStar.1.1⟩
  obtain ⟨henv, _, _, _⟩ := primalAugDualFun_eq_moreauEnvelope A b C hD_feas (hr k) (w k)
  have hmy : (-inner ℝ b wStar.fst : EReal) ≤
      TauCeti.moreauYosida (primalALMNegDualObj A b C) (r k) (w k) := by
    rw [TauCeti.moreauYosida_eq_iInf]; refine le_iInf fun u ↦ ?_
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div (hr k)]
    have hmin := (isMinOn_primalALMNegDualObj_iff_mem_dualSolSet hD_feas).2 hwStar (Set.mem_univ u)
    rw [primalALMNegDualObj_of_mem ⟨(mem_dualSolSet_iff_val.mp hwStar).1, hwStar.2⟩,
      inner_neg_left, EReal.coe_neg] at hmin
    exact hmin.trans (le_add_of_nonneg_right (EReal.coe_nonneg.2 (by positivity)))
  rw [← TauCeti.coe_moreauEnvelope_eq_moreauYosida (isProper_primalALMNegDualObj hD_feas)
    (convex_epigraph_primalALMNegDualObj A b C) (lowerSemicontinuous_primalALMNegDualObj A b C)
    (hr k) (w k), ← EReal.coe_neg, EReal.coe_le_coe_iff] at hmy
  have hg_le : (primalAugDualFun A b C (r k) (w k)).toReal ≤ inner ℝ b wStar.fst := by
    rw [henv, ← EReal.coe_neg, EReal.toReal_coe]; linarith
  have haug : primalAugLagrangian A b C (r k) (X (k + 1)) (w k) =
      inner ℝ C (X (k + 1)) - (‖w k‖ ^ 2 - ‖w (k + 1)‖ ^ 2) / (2 * (r k : ℝ)) := by
    rw [primalAugLagrangian_eq_add_norm_sq, hupd k]; ring
  linarith

/-- **Asymptotic convergence of primal ALM (`prop:asymptotic-conic-alm`)**: under strong duality,
`Ω_D ≠ ∅`, `0 < r_inf ≤ r_k`, updates `eq:alm-update-conic-primal-b/c`, and stopping `(A')`:
- `(a)` `{w_k}` converges to some `w_∞ ∈ Ω_D`;
- `(b)` primal feasibility residuals and cost-value gap converge to `0`;
- `(c)` if `Ω_P` is nonempty and bounded, `{X_k}` is bounded and every cluster point lies in `Ω_P`.
-/
theorem primalALM_asymptotic_convergence {n F : Type*} [Fintype n] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {A : SymmFrobenius n →L[ℝ] F} {b : F}
    {C : SymmFrobenius n} (hsd : sdpStrongDuality A b C) (hD_ne : (dualSolSet A b C).Nonempty)
    {r : ℕ → ℝ≥0} {r_inf : ℝ≥0} (hr_pos : 0 < r_inf) (hr_lb : ∀ k, r_inf ≤ r k)
    {X : ℕ → SymmFrobenius n} {w : ℕ → WithLp 2 (F × SymmFrobenius n)} {ε : ℕ → ℝ}
    (hupd : SatisfiesPrimalALMUpdates A b r X w)
    (hA : SatisfiesPrimalALMStoppingA A b C r X w ε) :
    (∃ w_inf ∈ dualSolSet A b C, Tendsto w atTop (𝓝 w_inf)) ∧
      ((∀ k, Metric.infDist (X (k + 1)) (psdCone n : Set _) ≤
          ‖(w k).snd - (w (k + 1)).snd‖ / (r k : ℝ)) ∧
        Tendsto (fun k ↦ ‖(w k).snd - (w (k + 1)).snd‖ / (r k : ℝ)) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ Metric.infDist (X (k + 1)) (psdCone n : Set _)) atTop (𝓝 0) ∧
        (∀ k, ‖A (X (k + 1)) - b‖ = ‖(w k).fst - (w (k + 1)).fst‖ / (r k : ℝ)) ∧
        Tendsto (fun k ↦ ‖(w k).fst - (w (k + 1)).fst‖ / (r k : ℝ)) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ ‖A (X (k + 1)) - b‖) atTop (𝓝 0) ∧
        (∀ k, inner ℝ C (X (k + 1)) - ((psdCone n).primalOptVal A b C).toReal ≤
          (primalAugLagrangian A b C (r k) (X (k + 1)) (w k) -
              (primalAugDualFun A b C (r k) (w k)).toReal) +
            (‖w k‖ ^ 2 - ‖w (k + 1)‖ ^ 2) / (2 * (r k : ℝ))) ∧
        Tendsto (fun k ↦ (primalAugLagrangian A b C (r k) (X (k + 1)) (w k) -
              (primalAugDualFun A b C (r k) (w k)).toReal) +
            (‖w k‖ ^ 2 - ‖w (k + 1)‖ ^ 2) / (2 * (r k : ℝ))) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ inner ℝ C (X (k + 1)) - ((psdCone n).primalOptVal A b C).toReal)
          atTop (𝓝 0)) ∧
      ((primalSolSet A b C).Nonempty → Bornology.IsBounded (primalSolSet A b C) →
        Bornology.IsBounded (Set.range X) ∧
          ∀ X_inf, MapClusterPt X_inf atTop X → X_inf ∈ primalSolSet A b C) := by
  have hr (k : ℕ) : 0 < r k := lt_of_lt_of_le hr_pos (hr_lb k)
  obtain ⟨wStar, hwStar⟩ := id hD_ne
  have hD_feas : ((psdCone n).dualFeasible A C).Nonempty := ⟨wStar.fst, hwStar.1.1⟩
  have hS_eq := argMin_primalALMNegDualObj_eq_dualSolSet (b := b) hD_feas
  obtain ⟨w_inf, hw_inf_min, hw_lim⟩ := inexactPPM_asymptotic_convergence
    (isProper_primalALMNegDualObj hD_feas) (convex_epigraph_primalALMNegDualObj A b C)
    (lowerSemicontinuous_primalALMNegDualObj A b C) (hS_eq ▸ ⟨wStar, hwStar⟩) hr_pos hr_lb
    (satisfiesPPMStoppingA_of_primalALM hD_feas hr hupd hA)
  have hw1 : Tendsto (fun k ↦ w (k + 1)) atTop (𝓝 w_inf) := hw_lim.comp (tendsto_add_atTop_nat 1)
  have hw_diff : Tendsto (fun k ↦ ‖w k - w (k + 1)‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.1 (by simpa only [sub_self] using hw_lim.sub hw1)
  have hsnd_lim : Tendsto (fun k ↦ ‖(w k).snd - (w (k + 1)).snd‖ / (r k : ℝ)) atTop (𝓝 0) :=
    tendsto_div_of_ge hr_pos hr_lb (fun _ ↦ norm_nonneg _)
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ norm_snd_le_prod (w k - w (k + 1))) hw_diff)
  have hfst_lim : Tendsto (fun k ↦ ‖(w k).fst - (w (k + 1)).fst‖ / (r k : ℝ)) atTop (𝓝 0) :=
    tendsto_div_of_ge hr_pos hr_lb (fun _ ↦ norm_nonneg _)
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ norm_fst_le_prod (w k - w (k + 1))) hw_diff)
  have hpsd_dist (k : ℕ) := primalALM_primal_psd_dist_bound hr hupd k
  have haff_res (k : ℕ) := primalALM_primal_affine_residual hr hupd k
  have hpsd_lim := squeeze_zero (fun _ ↦ Metric.infDist_nonneg) hpsd_dist hsnd_lim
  have haff_lim : Tendsto (fun k ↦ ‖A (X (k + 1)) - b‖) atTop (𝓝 0) := by
    simpa only [haff_res] using hfst_lim
  have hgap_bd (k : ℕ) := primalALM_cost_gap_bound hsd hD_ne hr hupd k
  have hgap_bounds (k : ℕ) := primalALM_augGap_bounds hD_feas (hr k) (X (k + 1)) (w k) (hA.2.2 k)
  have haug_gap_lim := squeeze_zero (fun k ↦ (hgap_bounds k).1) (fun k ↦ (hgap_bounds k).2)
    (tendsto_div_of_ge (by positivity : (0 : ℝ≥0) < 2 * r_inf)
      (fun k ↦ mul_le_mul_of_nonneg_left (hr_lb k) zero_le_two) (fun _ ↦ sq_nonneg _)
      (by simpa using hA.2.1.tendsto_atTop_zero.pow 2))
  have hwnorm_diff_lim :
      Tendsto (fun k ↦ (‖w k‖ ^ 2 - ‖w (k + 1)‖ ^ 2) / (2 * (r k : ℝ))) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 (by
      simpa only [Real.norm_eq_abs, abs_div, NNReal.coe_mul, NNReal.coe_ofNat,
        abs_of_pos (mul_pos two_pos (NNReal.coe_pos.2 (hr _)))] using
        tendsto_div_of_ge (by positivity : (0 : ℝ≥0) < 2 * r_inf)
          (fun k ↦ mul_le_mul_of_nonneg_left (hr_lb k) zero_le_two) (fun _ ↦ abs_nonneg _)
          (by simpa only [Real.norm_eq_abs, sub_self, abs_zero] using
            ((hw_lim.norm.pow 2).sub (hw1.norm.pow 2)).norm))
  have hrhs_lim := by simpa only [add_zero] using haug_gap_lim.add hwnorm_diff_lim
  have hcost_lb (k : ℕ) : -(‖wStar.fst‖ * ‖A (X (k + 1)) - b‖ +
        ‖wStar.snd‖ * (‖(w k).snd - (w (k + 1)).snd‖ / (r k : ℝ))) ≤
      inner ℝ C (X (k + 1)) - ((psdCone n).primalOptVal A b C).toReal := by
    obtain ⟨_, _, hwVal⟩ := mem_dualSolSet_iff_val.mp hwStar
    have hp_eq : ((psdCone n).primalOptVal A b C).toReal = inner ℝ b wStar.fst := by
      rw [hsd, hwVal, EReal.toReal_coe]
    have hsplit : inner ℝ C (X (k + 1)) - inner ℝ b wStar.fst =
        inner ℝ wStar.fst (A (X (k + 1)) - b) + inner ℝ wStar.snd (X (k + 1)) := by
      rw [← hwStar.2, inner_add_left, A.adjoint_inner_left, inner_sub_right,
        real_inner_comm wStar.fst b]; ring
    have h1 := (abs_le.1 (abs_real_inner_le_norm wStar.fst (A (X (k + 1)) - b))).1
    have hZ := ProperCone.inner_nonneg_of_mem_psdCone (mem_dualSolSet_iff_val.mp hwStar).1
      (primalALM_primal_psd_proj_mem hr hupd k)
    have hcs := (abs_le.1 (abs_real_inner_le_norm wStar.snd
      ((r k : ℝ)⁻¹ • ((w (k + 1)).snd - (w k).snd)))).2
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (NNReal.coe_pos.2 (hr k)).le),
      norm_sub_rev (w (k + 1)).snd (w k).snd, inv_mul_eq_div] at hcs
    rw [inner_add_right] at hZ; rw [hp_eq, hsplit]; linarith
  have hcost_lim : Tendsto (fun k ↦ inner ℝ C (X (k + 1)) -
      ((psdCone n).primalOptVal A b C).toReal) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [mul_zero, add_zero, neg_zero] using
      ((tendsto_const_nhds.mul haff_lim).add (tendsto_const_nhds.mul hsnd_lim)).neg)
      hrhs_lim hcost_lb hgap_bd
  refine ⟨⟨w_inf, hS_eq ▸ hw_inf_min, hw_lim⟩,
    ⟨hpsd_dist, hsnd_lim, hpsd_lim, haff_res, hfst_lim, haff_lim, hgap_bd, hrhs_lim, hcost_lim⟩,
    fun hP_ne hP_bdd ↦ ?_⟩
  obtain ⟨γ₁, hγ₁⟩ := hpsd_lim.bddAbove_range; obtain ⟨γ₂, hγ₂⟩ := haff_lim.bddAbove_range
  obtain ⟨γ₃, hγ₃⟩ := hcost_lim.bddAbove_range
  have hX_bdd : Bornology.IsBounded (Set.range X) := by
    have hrange : Set.range X = insert (X 0) (Set.range fun k ↦ X (k + 1)) := by
      ext Y; exact ⟨by rintro ⟨_ | k, rfl⟩; exacts [Or.inl rfl, Or.inr ⟨k, rfl⟩],
        by rintro (rfl | ⟨k, rfl⟩); exacts [⟨0, rfl⟩, ⟨k + 1, rfl⟩]⟩
    rw [hrange]; exact ((isBounded_primalResidualSublevel_iff_isBounded_primalSolSet hP_ne).mp
      hP_bdd γ₁ γ₂ γ₃ |>.subset (by rintro _ ⟨k, rfl⟩; exact ⟨hγ₁ ⟨k, rfl⟩, hγ₂ ⟨k, rfl⟩,
        hγ₃ ⟨k, rfl⟩⟩)).insert (X 0)
  refine ⟨hX_bdd, fun X_inf hclust ↦ ?_⟩
  have h1 := eq_zero_of_mapClusterPt_tendsto_zero (Metric.continuous_infDist_pt _) hclust
    ((tendsto_add_atTop_iff_nat 1).1 hpsd_lim)
  have h2 := eq_zero_of_mapClusterPt_tendsto_zero (A.continuous.sub continuous_const).norm hclust
    ((tendsto_add_atTop_iff_nat 1).1 haff_lim)
  have h3 := eq_zero_of_mapClusterPt_tendsto_zero
    ((continuous_const.inner continuous_id).sub continuous_const) hclust
    ((tendsto_add_atTop_iff_nat 1).1 hcost_lim)
  change inner ℝ C X_inf - ((psdCone n).primalOptVal A b C).toReal = 0 at h3
  obtain ⟨X₀, hX₀⟩ := hP_ne; obtain ⟨_, _, hX₀_val⟩ := mem_primalSolSet_iff_val.mp hX₀
  exact mem_primalSolSet_iff_val.mpr ⟨by
      rw [← SetLike.mem_coe, ← (psdCone n).isClosed.closure_eq]
      exact (Metric.mem_closure_iff_infDist_zero ⟨0, (psdCone n).zero_mem⟩).mpr h1,
    sub_eq_zero.1 (norm_eq_zero.1 h2), by
      have hp_real : ((psdCone n).primalOptVal A b C).toReal = inner ℝ C X₀ := by
        rw [hX₀_val, EReal.toReal_coe]
      rw [hX₀_val, EReal.coe_eq_coe_iff]; linarith⟩

end AsymptoticConvergence

/-! ### Step-Length Bound and Linear Convergence (`prop:consequence-stopping-b`, `Theorem 3`) -/

section LinearConvergence

/-- **Dual step-length bound (`prop:consequence-stopping-b`, Cui et al. Lemma 3)**:
under `Ω_D ≠ ∅`, `0 < r k`, `SatisfiesPrimalALMUpdates`, and `SatisfiesPrimalALMStoppingB` with
`δ k < 1`, `‖w (k + 1) - w k‖ ≤ (1 / (1 - δ k)) * Metric.infDist (w k) (dualSolSet A b C)`. -/
theorem primalALM_step_le_infDist {n F : Type*} [Fintype n] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {A : SymmFrobenius n →L[ℝ] F} {b : F}
    {C : SymmFrobenius n} (hD_ne : (dualSolSet A b C).Nonempty) {r : ℕ → ℝ≥0} (hr : ∀ k, 0 < r k)
    {X : ℕ → SymmFrobenius n} {w : ℕ → WithLp 2 (F × SymmFrobenius n)} {δ : ℕ → ℝ}
    (hupd : SatisfiesPrimalALMUpdates A b r X w)
    (hB : SatisfiesPrimalALMStoppingB A b C r X w δ) {k : ℕ} (hδ : δ k < 1) :
    ‖w (k + 1) - w k‖ ≤ (1 / (1 - δ k)) * Metric.infDist (w k) (dualSolSet A b C) := by
  obtain ⟨wStar, hwStar⟩ := hD_ne
  have hD_feas : ((psdCone n).dualFeasible A C).Nonempty := ⟨wStar.fst, hwStar.1.1⟩
  have hS_eq := argMin_primalALMNegDualObj_eq_dualSolSet (b := b) hD_feas
  simpa only [← hS_eq] using norm_sub_le_div_infDist_of_stoppingB (isProper_primalALMNegDualObj
    hD_feas) (convex_epigraph_primalALMNegDualObj A b C) (lowerSemicontinuous_primalALMNegDualObj
    A b C) (hS_eq ▸ ⟨wStar, hwStar⟩) hr (satisfiesPPMStoppingB_of_primalALM hD_feas hr hupd hB) hδ

/-- **Linear convergence of primal ALM (`Theorem 3`, `prop:KKT-residual`)**: under strong duality,
dual strict complementarity, positive lower-bounded penalty parameters `0 < r_inf ≤ r k`, and
stopping criteria `(A')` and `(B')`:
- `(a)` there exist `kHat > 0` and uniform constants `0 < μ < 1`, `0 < μ'`, `0 < μ''` such that for
  all `k ≥ kHat`, `dist(w_{k+1}, Ω_D) ≤ μ dist(w_k, Ω_D)`,
  `dist(X_{k+1}, S^n_+) ≤ μ' dist(w_k, Ω_D)`, `‖A X_{k+1} - b‖ ≤ μ' dist(w_k, Ω_D)`, and
  `⟪C, X_{k+1}⟫ - p★ ≤ μ'' dist(w_k, Ω_D)`;
- `(b)` if `Ω_P` is bounded, there exist `kHat > 0` and uniform `τ > 0` such that for all
  `k ≥ kHat`, `dist(X_{k+1}, Ω_P)^2 ≤ τ dist(w_k, Ω_D)`.
-/
theorem primalALM_linear_convergence {n F : Type*} [Fintype n] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {A : SymmFrobenius n →L[ℝ] F} {b : F}
    {C : SymmFrobenius n} (hsd : sdpStrongDuality A b C) (hSC : IsDualStrictComplementarity A b C)
    {r : ℕ → ℝ≥0} {r_inf : ℝ≥0} (hr_pos : 0 < r_inf) (hr_lb : ∀ k, r_inf ≤ r k)
    {X : ℕ → SymmFrobenius n} {w : ℕ → WithLp 2 (F × SymmFrobenius n)} {ε δ : ℕ → ℝ}
    (hupd : SatisfiesPrimalALMUpdates A b r X w)
    (hA : SatisfiesPrimalALMStoppingA A b C r X w ε)
    (hB : SatisfiesPrimalALMStoppingB A b C r X w δ) :
    (∃ kHat > 0, ∃ μ μ' μ'' : ℝ, 0 < μ ∧ μ < 1 ∧ 0 < μ' ∧ 0 < μ'' ∧ ∀ k ≥ kHat,
      Metric.infDist (w (k + 1)) (dualSolSet A b C) ≤
        μ * Metric.infDist (w k) (dualSolSet A b C) ∧
      Metric.infDist (X (k + 1)) (psdCone n : Set _) ≤
        μ' * Metric.infDist (w k) (dualSolSet A b C) ∧
      ‖A (X (k + 1)) - b‖ ≤ μ' * Metric.infDist (w k) (dualSolSet A b C) ∧
      inner ℝ C (X (k + 1)) - ((psdCone n).primalOptVal A b C).toReal ≤
        μ'' * Metric.infDist (w k) (dualSolSet A b C)) ∧
      (Bornology.IsBounded (primalSolSet A b C) → ∃ kHat > 0, ∃ τ > 0, ∀ k ≥ kHat,
        Metric.infDist (X (k + 1)) (primalSolSet A b C) ^ 2 ≤
          τ * Metric.infDist (w k) (dualSolSet A b C)) := by
  obtain ⟨Xbar, wbar, hSC_tup⟩ := id hSC
  have hP_ne : (primalSolSet A b C).Nonempty := ⟨Xbar, hSC_tup.1⟩
  have hD_ne : (dualSolSet A b C).Nonempty := ⟨wbar, hSC_tup.2.1⟩
  have hD_feas : ((psdCone n).dualFeasible A C).Nonempty := ⟨wbar.fst, hSC_tup.2.1.1.1⟩
  have hr (k : ℕ) : 0 < r k := lt_of_lt_of_le hr_pos (hr_lb k)
  obtain ⟨⟨w_inf, hw_inf, hw_lim⟩, hpart_b, hpart_c⟩ :=
    primalALM_asymptotic_convergence hsd hD_ne hr_pos hr_lb hupd hA
  obtain ⟨κ, hκ, _, _, hQG_ball, _⟩ :=
    dualPenalized_quadGrowth_ball_indicator hsd hSC hw_inf zero_lt_one
  have hS_eq := argMin_primalALMNegDualObj_eq_dualSolSet (b := b) hD_feas
  have hQG : HasQuadraticGrowthOn (primalALMNegDualObj A b C) (Metric.ball w_inf 1) (2 * κ) := by
    refine ⟨by positivity, fun z hz wStar hwStar ↦ ?_⟩
    rw [hS_eq] at hwStar
    have hwStar_val : inner ℝ b wStar.fst = inner ℝ b w_inf.fst := EReal.coe_injective
      ((mem_dualSolSet_iff_val.mp hwStar).2.2.symm.trans (mem_dualSolSet_iff_val.mp hw_inf).2.2)
    rw [primalALMNegDualObj_of_mem ⟨(mem_dualSolSet_iff_val.mp hwStar).1, hwStar.2⟩, hS_eq,
      inner_neg_left, hwStar_val]
    by_cases hz_feas : z.snd ∈ psdCone n ∧ A.adjoint z.fst + z.snd = C
    · rw [primalALMNegDualObj_of_mem hz_feas, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hbd := hQG_ball z hz_feas.1 (Metric.ball_subset_closedBall hz)
      rw [show C - A.adjoint z.fst - z.snd = 0 by rw [← hz_feas.2]; abel, norm_zero, mul_zero,
        add_zero] at hbd; linarith
    · rw [primalALMNegDualObj_of_notMem hz_feas]; exact le_top
  obtain ⟨k₁, hk₁_pos, hk₁⟩ := inexactPPM_linear_convergence_at_limit
    (isProper_primalALMNegDualObj hD_feas) (convex_epigraph_primalALMNegDualObj A b C)
    (lowerSemicontinuous_primalALMNegDualObj A b C) (hS_eq ▸ hD_ne) hr
    (satisfiesPPMStoppingA_of_primalALM hD_feas hr hupd hA)
    (satisfiesPPMStoppingB_of_primalALM hD_feas hr hupd hB) hw_lim
    (Metric.ball_mem_nhds w_inf zero_lt_one) hQG
  let θ₀ : ℝ := 1 / Real.sqrt ((r_inf : ℝ) * (2 * κ) + 1)
  have hr_inf_pos : (0 : ℝ) < r_inf := NNReal.coe_pos.2 hr_pos
  have hθ₀_pos : 0 < θ₀ := one_div_pos.2 (Real.sqrt_pos.2 (by nlinarith))
  have hθ₀_lt : θ₀ < 1 := by
    rw [div_lt_one (Real.sqrt_pos.2 (by nlinarith)), Real.lt_sqrt zero_le_one]; nlinarith
  let μ : ℝ := (θ₀ + 1) / 2
  have hμ_pos : 0 < μ := by dsimp only [μ]; linarith only [hθ₀_pos]
  have hμ_lt : μ < 1 := by dsimp only [μ]; linarith only [hθ₀_lt]
  have hθ₀_lt_μ : θ₀ < μ := by dsimp only [μ]; linarith only [hθ₀_lt]
  have hθ_lim : Tendsto (fun k ↦ (θ₀ + 2 * δ k) / (1 - δ k)) atTop (𝓝 θ₀) := by
    have hnum : Tendsto (fun k ↦ θ₀ + 2 * δ k) atTop (𝓝 (θ₀ + 2 * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hB.2.1.tendsto_atTop_zero)
    have hden : Tendsto (fun k ↦ 1 - δ k) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hB.2.1.tendsto_atTop_zero
    have hq : Tendsto (fun k ↦ (θ₀ + 2 * δ k) / (1 - δ k)) atTop (𝓝 ((θ₀ + 2 * 0) / (1 - 0))) :=
      hnum.div hden (by norm_num)
    simpa only [mul_zero, add_zero, sub_zero, div_one] using hq
  obtain ⟨k₂, hk₂⟩ := eventually_atTop.1 (hθ_lim.eventually (Iio_mem_nhds hθ₀_lt_μ))
  obtain ⟨k₃, hk₃⟩ := eventually_atTop.1
    (hB.2.1.tendsto_atTop_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let M : ℝ := ‖w_inf‖ + 1
  have hM_pos : 0 < M := by positivity
  obtain ⟨k₄, hk₄⟩ :=
    eventually_atTop.1 (hw_lim.norm.eventually (Iio_mem_nhds (lt_add_one ‖w_inf‖)))
  let kHat := max (max k₁ k₂) (max k₃ k₄)
  have hkHat_pos : 0 < kHat :=
    lt_of_lt_of_le hk₁_pos ((le_max_left k₁ k₂).trans (le_max_left _ _))
  let μ' : ℝ := 2 / (r_inf : ℝ)
  let μ'' : ℝ := (4 * M) / (r_inf : ℝ)
  have hμ'_pos : 0 < μ' := by positivity
  have hμ''_pos : 0 < μ'' := by positivity
  have hpart_a : ∀ k ≥ kHat,
      Metric.infDist (w (k + 1)) (dualSolSet A b C) ≤
        μ * Metric.infDist (w k) (dualSolSet A b C) ∧
      Metric.infDist (X (k + 1)) (psdCone n : Set _) ≤
        μ' * Metric.infDist (w k) (dualSolSet A b C) ∧
      ‖A (X (k + 1)) - b‖ ≤ μ' * Metric.infDist (w k) (dualSolSet A b C) ∧
      inner ℝ C (X (k + 1)) - ((psdCone n).primalOptVal A b C).toReal ≤
        μ'' * Metric.infDist (w k) (dualSolSet A b C) := by
    intro k hk
    have hk_1 : k₁ ≤ k := ((le_max_left k₁ k₂).trans (le_max_left _ _)).trans hk
    have hk_2 : k₂ ≤ k := ((le_max_right k₁ k₂).trans (le_max_left _ _)).trans hk
    have hk_3 : k₃ ≤ k := ((le_max_left k₃ k₄).trans (le_max_right _ _)).trans hk
    have hk_4 : k₄ ≤ k := ((le_max_right k₃ k₄).trans (le_max_right _ _)).trans hk
    obtain ⟨hδ_lt, hdist_w⟩ := hk₁ k hk_1; rw [hS_eq] at hdist_w
    have hδ_half : δ k < 1 / 2 := hk₃ k hk_3
    have hδ_nn : 0 ≤ δ k := hB.1 k
    have h1δ_pos : 0 < 1 - δ k := by linarith only [hδ_lt]
    have hwk_le : ‖w k‖ ≤ M := (hk₄ k hk_4).le
    have hwk1_le : ‖w (k + 1)‖ ≤ M := (hk₄ (k + 1) (hk_4.trans (Nat.le_succ k))).le
    have hrk_pos : (0 : ℝ) < r k := NNReal.coe_pos.2 (hr k)
    have hrk_ge : (r_inf : ℝ) ≤ r k := NNReal.coe_le_coe.2 (hr_lb k)
    have hθ_k_le : 1 / Real.sqrt ((r k : ℝ) * (2 * κ) + 1) ≤ θ₀ :=
      one_div_le_one_div_of_le (Real.sqrt_pos.2 (by nlinarith only [hr_inf_pos, hκ]))
        (Real.sqrt_le_sqrt (by nlinarith only [hrk_ge, hκ]))
    have hμ_k_le : (1 / Real.sqrt ((r k : ℝ) * (2 * κ) + 1) + 2 * δ k) / (1 - δ k) ≤ μ :=
      ((div_le_div_of_nonneg_right (by linarith only [hθ_k_le]) h1δ_pos.le).trans_lt
        (hk₂ k hk_2)).le
    have hdist_w' : Metric.infDist (w (k + 1)) (dualSolSet A b C) ≤
        μ * Metric.infDist (w k) (dualSolSet A b C) :=
      hdist_w.trans (mul_le_mul_of_nonneg_right hμ_k_le Metric.infDist_nonneg)
    have hstep := primalALM_step_le_infDist hD_ne hr hupd hB hδ_lt
    have hden_lb : (1 / 2) * (r_inf : ℝ) ≤ (1 - δ k) * (r k : ℝ) := by
      nlinarith only [hδ_half, hr_inf_pos, hrk_ge]
    have hμ'_k_le : 1 / ((1 - δ k) * (r k : ℝ)) ≤ μ' :=
      (one_div_le_one_div_of_le (by positivity) hden_lb).trans_eq
        (by dsimp only [μ']; field_simp)
    have hstep_r :
        ‖w (k + 1) - w k‖ / (r k : ℝ) ≤ μ' * Metric.infDist (w k) (dualSolSet A b C) := by
      have h1 : ‖w (k + 1) - w k‖ / (r k : ℝ) ≤
          (1 / ((1 - δ k) * (r k : ℝ))) * Metric.infDist (w k) (dualSolSet A b C) :=
        (div_le_div_of_nonneg_right hstep hrk_pos.le).trans_eq (by field_simp)
      exact h1.trans (mul_le_mul_of_nonneg_right hμ'_k_le Metric.infDist_nonneg)
    have hpsd_le := (hpart_b.1 k).trans ((div_le_div_of_nonneg_right (by
      rw [norm_sub_rev (w k).snd]; exact norm_snd_le_prod (w (k + 1) - w k)) hrk_pos.le).trans
      hstep_r)
    have haff_le := (hpart_b.2.2.2.1 k).le.trans ((div_le_div_of_nonneg_right (by
      rw [norm_sub_rev (w k).fst]; exact norm_fst_le_prod (w (k + 1) - w k)) hrk_pos.le).trans
      hstep_r)
    have hcost_le : inner ℝ C (X (k + 1)) - ((psdCone n).primalOptVal A b C).toReal ≤
        μ'' * Metric.infDist (w k) (dualSolSet A b C) := by
      have hstop_B := (primalALM_augGap_bounds hD_feas (hr k) (X (k + 1)) (w k) (hB.2.2 k)).2
      have hnorm_diff :
          ‖w k‖ ^ 2 - ‖w (k + 1)‖ ^ 2 ≤ (‖w k‖ + ‖w (k + 1)‖) * ‖w (k + 1) - w k‖ := by
        rw [show ‖w k‖ ^ 2 - ‖w (k + 1)‖ ^ 2 = (‖w k‖ + ‖w (k + 1)‖) * (‖w k‖ - ‖w (k + 1)‖)
          by ring]
        exact mul_le_mul_of_nonneg_left (by rw [norm_sub_rev]; exact norm_sub_norm_le _ _)
          (by positivity)
      have hdiff_2M : ‖w (k + 1) - w k‖ ≤ 2 * M :=
        (norm_sub_le _ _).trans (by linarith only [hwk_le, hwk1_le])
      have hδ_sq_le : δ k ^ 2 ≤ 1 := by nlinarith only [hδ_nn, hδ_half]
      have hfac_4M : δ k ^ 2 * ‖w (k + 1) - w k‖ + (‖w k‖ + ‖w (k + 1)‖) ≤ 4 * M := by
        have h1 : δ k ^ 2 * ‖w (k + 1) - w k‖ ≤ 1 * (2 * M) :=
          mul_le_mul hδ_sq_le hdiff_2M (norm_nonneg _) zero_le_one
        linarith only [h1, hwk_le, hwk1_le]
      have hnum_le : δ k ^ 2 * ‖w (k + 1) - w k‖ ^ 2 + (‖w k‖ ^ 2 - ‖w (k + 1)‖ ^ 2) ≤
          (4 * M) * ‖w (k + 1) - w k‖ := by
        have hmul := mul_le_mul_of_nonneg_right hfac_4M (norm_nonneg (w (k + 1) - w k))
        have hsplit : (δ k ^ 2 * ‖w (k + 1) - w k‖ + (‖w k‖ + ‖w (k + 1)‖)) * ‖w (k + 1) - w k‖ =
            δ k ^ 2 * ‖w (k + 1) - w k‖ ^ 2 + (‖w k‖ + ‖w (k + 1)‖) * ‖w (k + 1) - w k‖ := by ring
        linarith only [hnorm_diff, hmul, hsplit]
      have hstep_cost : (4 * M) * ‖w (k + 1) - w k‖ / (2 * (r k : ℝ)) ≤
          ((4 * M) / (2 * (r k : ℝ) * (1 - δ k))) * Metric.infDist (w k) (dualSolSet A b C) :=
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hstep (by positivity))
          (by positivity)).trans_eq (by field_simp)
      have hμ''_k_le : (4 * M) / (2 * (r k : ℝ) * (1 - δ k)) ≤ μ'' := by
        dsimp only [μ'']
        exact div_le_div_of_nonneg_left (by positivity) hr_inf_pos
          (by nlinarith only [hδ_half, hr_inf_pos, hrk_ge])
      exact (((hpart_b.2.2.2.2.2.2.1 k).trans
          (by rw [add_div]; exact add_le_add hstop_B le_rfl)).trans
        (div_le_div_of_nonneg_right hnum_le (by positivity))).trans
        (hstep_cost.trans (mul_le_mul_of_nonneg_right hμ''_k_le Metric.infDist_nonneg))
    exact ⟨hdist_w', hpsd_le, haff_le, hcost_le⟩
  refine ⟨⟨kHat, hkHat_pos, μ, μ', μ'', hμ_pos, hμ_lt, hμ'_pos, hμ''_pos, hpart_a⟩, fun hP_bdd ↦ ?_⟩
  obtain ⟨hX_bdd, _⟩ := hpart_c hP_ne hP_bdd
  obtain ⟨κ₁, hκ₁, γ₁, hγ₁, α₁, hα₁, _, _, hEB⟩ := primal_growth_and_errorBound_compact hsd
    hSC_tup (lt_add_one (wbar.snd.toMatrix.trace))
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure (hX_bdd.union hP_bdd).closure)
    (subset_closure (Or.inr hSC_tup.1)) hSC_tup.1
  have hXbar_inner : inner ℝ C Xbar = ((psdCone n).primalOptVal A b C).toReal := by
    rw [(mem_primalSolSet_iff_val.mp hSC_tup.1).2.2, EReal.toReal_coe]
  let τ : ℝ := (μ'' + (γ₁ + α₁) * μ') / κ₁
  refine ⟨kHat, hkHat_pos, τ, by positivity, fun k hk ↦ ?_⟩
  obtain ⟨_, hpsd_le, haff_le, hcost_le⟩ := hpart_a k hk
  have hEB_k := hEB (X (k + 1)) (subset_closure (Or.inl ⟨k + 1, rfl⟩)); rw [hXbar_inner] at hEB_k
  have hγ := mul_le_mul_of_nonneg_left haff_le hγ₁.le
  have hα := mul_le_mul_of_nonneg_left hpsd_le hα₁.le
  calc Metric.infDist (X (k + 1)) (primalSolSet A b C) ^ 2
      ≤ (μ'' * Metric.infDist (w k) (dualSolSet A b C) +
          γ₁ * (μ' * Metric.infDist (w k) (dualSolSet A b C)) +
          α₁ * (μ' * Metric.infDist (w k) (dualSolSet A b C))) / κ₁ :=
        (le_div_iff₀ hκ₁).2 (by linarith only [hEB_k, hcost_le, hγ, hα])
    _ = τ * Metric.infDist (w k) (dualSolSet A b C) := by dsimp only [τ]; ring

end LinearConvergence

/-! ### Erratum 3 & Unattained Augmented Dual Witnesses -/

section Witnesses

/-- **Erratum 3 witness (`main-SDP.tex:422`)**: on the `Fin 1` SDP `min X_{00} s.t. X_{00} = 1`,
`X ⪰ 0` (`A X = ⟪E₁, X⟫`, `b = 1`, `C = E₁`), the problem satisfies surjectivity, primal and dual
Slater conditions, and strong duality (`p★ = d★ = 1`), yet the printed Lagrangian sign
`L_0^{print}(X, y, Z) = ⟪C, X⟫ + ⟪y, b - A X⟫ + ⟪Z, X⟫` gives
`⨆ Z ∈ S^1_+, L_0^{print}(E₁, 1, Z) = ⊤` and `⨆ (y, Z ∈ S^1_+), ⨅ X, L_0^{print}(X, y, Z) = ⊤`,
failing to match `(D)`, whereas the repaired `primalLagrangian` matches `(D)`. -/
theorem primalLagrangian_printed_sign_counterexample :
    let E1 : SymmFrobenius (Fin 1) := SymmFrobenius.symmSingle 0 0
    let A : SymmFrobenius (Fin 1) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun X ↦ inner ℝ E1 X
        map_add' := fun _ _ ↦ inner_add_right _ _ _
        map_smul' := fun _ _ ↦ inner_smul_right _ _ _ }
    let b : ℝ := 1; let C : SymmFrobenius (Fin 1) := E1
    let printedL0 : SymmFrobenius (Fin 1) → ℝ → SymmFrobenius (Fin 1) → ℝ :=
      fun X y Z ↦ inner ℝ C X + inner ℝ y (b - A X) + inner ℝ Z X
    Function.Surjective A ∧ (psdCone (Fin 1)).HasPrimalSlater A b ∧
      (psdCone (Fin 1)).HasDualSlater A C ∧ sdpStrongDuality A b C ∧
      (psdCone (Fin 1)).dualOptVal A b C = (1 : EReal) ∧
      (⨆ Z : ↥(psdCone (Fin 1) : Set (SymmFrobenius (Fin 1))), (printedL0 E1 1 Z.1 : EReal)) = ⊤ ∧
      (⨆ w : {w : WithLp 2 (ℝ × SymmFrobenius (Fin 1)) // w.snd ∈ psdCone (Fin 1)},
        ⨅ X : SymmFrobenius (Fin 1), (printedL0 X w.1.fst w.1.snd : EReal)) = ⊤ ∧
      (primalDualFun A b C (WithLp.toLp 2 (1, 0)) = (1 : EReal) ∧
        ∀ w : WithLp 2 (ℝ × SymmFrobenius (Fin 1)), w.snd ∈ psdCone (Fin 1) →
          primalDualFun A b C w ≤ (psdCone (Fin 1)).dualOptVal A b C) := by
  intro E1 A b C printedL0
  have hE1_toMat : E1.toMatrix = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [show E1 = SymmFrobenius.symmSingle 0 0 from rfl, SymmFrobenius.toMatrix_symmSingle_self]
    ext i j; fin_cases i; fin_cases j; simp
  have hE1_pd : E1.toMatrix.PosDef := hE1_toMat ▸ Matrix.PosDef.one
  have hE1_psd : E1 ∈ psdCone (Fin 1) := ProperCone.symmSingle_self_mem_psdCone 0
  have hE1_inner : inner ℝ E1 E1 = 1 := by
    rw [show E1 = SymmFrobenius.symmSingle 0 0 from rfl,
      SymmFrobenius.inner_symmSingle_self_left, hE1_toMat]; rfl
  have hAE1 : A E1 = 1 := hE1_inner
  have hAdj (y : ℝ) : A.adjoint y = y • E1 := by
    apply ext_inner_left ℝ; intro X
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_smul_right]
    change inner ℝ (inner ℝ E1 X) y = y * inner ℝ X E1
    rw [RCLike.inner_apply, conj_trivial, real_inner_comm X E1, mul_comm]
  have hP_sl : (psdCone (Fin 1)).HasPrimalSlater A b :=
    ProperCone.hasPrimalSlater_psdCone_iff.mpr ⟨E1, hE1_pd, hAE1⟩
  have hD_sl : (psdCone (Fin 1)).HasDualSlater A C :=
    ProperCone.hasDualSlater_psdCone_iff.mpr ⟨0, by simpa [hAdj] using hE1_pd⟩
  have hkkt := (ProperCone.psdCone_isPrimalOptimal_and_isDualOptimal_and_eq_iff (A := A) (b := b)
    (C := C) (X := E1) (y := 1)).mpr ⟨hE1_pd.posSemidef, hAE1,
      by rw [hAdj, one_smul, sub_self, map_zero]; exact Matrix.PosSemidef.zero,
      by rw [hAdj, one_smul, sub_self, map_zero, Matrix.mul_zero]⟩
  refine ⟨fun y ↦ ⟨y • E1, by simp [map_smul, hAE1]⟩, hP_sl, hD_sl,
    (ProperCone.HasDualSlater.dualOptVal_eq_primalOptVal hD_sl).symm,
    by rw [(ProperCone.isDualOptimal_iff_dualOptVal_eq.mp hkkt.2.1).2]
       change (inner ℝ (1 : ℝ) (1 : ℝ) : EReal) = 1; simp,
    eq_top_of_forall_coe_lt fun M ↦ ?_, eq_top_of_forall_coe_lt fun M ↦ ?_,
    by rw [primalDualFun_of_eq (by simp [hAdj, C])]; simp [b], fun w hwZ ↦ ?_⟩
  · let t := max 0 M
    have hle := le_iSup (fun Z : ↥(psdCone (Fin 1) : Set _) ↦ (printedL0 E1 1 Z.1 : EReal))
      ⟨t • E1, (psdCone (Fin 1)).smul_mem hE1_psd (le_max_left _ _)⟩
    rw [show printedL0 E1 1 (t • E1) = 1 + t by dsimp only [printedL0]; rw [show inner ℝ C E1 = 1
      from hE1_inner, hAE1, sub_self, inner_zero_right, add_zero, real_inner_smul_left, hE1_inner,
      mul_one]] at hle
    exact (EReal.coe_lt_coe_iff.2 (by dsimp only [t]; linarith [le_max_right (0 : ℝ) M])).trans_le
      hle
  · let t := max 0 M
    let wt : WithLp 2 (ℝ × SymmFrobenius (Fin 1)) := WithLp.toLp 2 (1 + t, t • E1)
    have hval (X : SymmFrobenius (Fin 1)) : printedL0 X wt.fst wt.snd = 1 + t := by
      dsimp only [printedL0, wt]; change inner ℝ E1 X + inner ℝ (1 + t) (1 - inner ℝ E1 X) +
        inner ℝ (t • E1) X = 1 + t
      rw [real_inner_smul_left, show inner ℝ (1 + t) (1 - inner ℝ E1 X) =
        (1 + t) * (1 - inner ℝ E1 X) from by simp [RCLike.inner_apply, mul_comm]]; ring
    have hle := le_iSup (fun w : {w : WithLp 2 (ℝ × SymmFrobenius (Fin 1)) //
        w.snd ∈ psdCone (Fin 1)} ↦ ⨅ X, (printedL0 X w.1.fst w.1.snd : EReal))
      ⟨wt, (psdCone (Fin 1)).smul_mem hE1_psd (le_max_left _ _)⟩
    simp only [hval, iInf_const] at hle
    exact (EReal.coe_lt_coe_iff.2 (by dsimp only [t]; linarith [le_max_right (0 : ℝ) M])).trans_le
      hle
  · by_cases heq : A.adjoint w.fst + w.snd = C
    · rw [primalDualFun_of_eq heq]; exact ProperCone.le_dualOptVal_of_mem
        (ProperCone.mem_dualFeasible_psdCone_iff.2 (ProperCone.mem_psdCone_iff.1
          (by rwa [sub_eq_of_eq_add' heq.symm])))
    · rw [primalDualFun_of_ne heq]; exact bot_le

/-- **Unattained augmented Lagrangian infimum witness (`prop:Moreau-envelope`, Rockafellar 1973
Thm 3.2)**: on the `Fin 2` SDP with `A X = X_{01}`, `b = 1`, `C = E_{11}`, and
`w = (0, E_{11})`, surjectivity, primal Slater, strong duality (`p★ = d★ = 0`), and `w ∈ Ω_D`
hold, yet `g_1(w) = ⨅_X L_1(X, w) = 0` is strictly unattained (`∀ X, 0 < L_1(X, w)`), demonstrating
that `prop:Moreau-envelope` (`main-SDP.tex:1382`) holds with `inf_X` rather than `min_X` without
additional dual Slater regularity. -/
theorem primalAugDual_unattained_witness :
    let E01 : SymmFrobenius (Fin 2) := SymmFrobenius.symmSingle 0 1
    let E11 : SymmFrobenius (Fin 2) := SymmFrobenius.symmSingle 1 1
    let A : SymmFrobenius (Fin 2) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun X ↦ inner ℝ ((1 / 2 : ℝ) • E01) X
        map_add' := fun _ _ ↦ inner_add_right _ _ _
        map_smul' := fun _ _ ↦ inner_smul_right _ _ _ }
    let b : ℝ := 1; let C : SymmFrobenius (Fin 2) := E11
    let w : WithLp 2 (ℝ × SymmFrobenius (Fin 2)) := WithLp.toLp 2 (0, E11)
    Function.Surjective A ∧ (psdCone (Fin 2)).HasPrimalSlater A b ∧ sdpStrongDuality A b C ∧
      w ∈ dualSolSet A b C ∧ primalAugDualFun A b C 1 w = (0 : EReal) ∧
      ∀ X : SymmFrobenius (Fin 2), 0 < primalAugLagrangian A b C 1 X w := by
  intro E01 E11 A b C w
  have hA_apply (X : SymmFrobenius (Fin 2)) : A X = X.toMatrix 0 1 := by
    change inner ℝ ((1 / 2 : ℝ) • E01) X = X.toMatrix 0 1; rw [real_inner_smul_left,
      SymmFrobenius.inner_symmSingle_left_of_ne (by decide : (0 : Fin 2) ≠ 1)]; ring
  have hAdj (y : ℝ) : A.adjoint y = (y / 2) • E01 := by
    apply ext_inner_left ℝ; intro X
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_smul_right]
    change inner ℝ (inner ℝ ((1 / 2 : ℝ) • E01) X) y = (y / 2) * inner ℝ X E01
    rw [RCLike.inner_apply, conj_trivial, real_inner_smul_left, real_inner_comm X E01]; ring
  let X_sl := SymmFrobenius.ofIsSymm !![2, 1; 1, 2]
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
  have hX_sl_mat : X_sl.toMatrix = !![2, 1; 1, 2] := SymmFrobenius.toMatrix_ofIsSymm _ _
  have hX_sl_pd : X_sl.toMatrix.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr X_sl.isSymm_toMatrix) fun x hx ↦ by
    have hval : star x ⬝ᵥ X_sl.toMatrix.mulVec x = (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
      rw [hX_sl_mat]; simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
    rw [hval]; have hx01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h0; push Not at h0; apply hx; ext i; fin_cases i <;> simp [h0]
    rcases hx01 with h0 | h1
    · linarith [sq_pos_of_ne_zero h0, sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
    · linarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]
  have hP_sl : (psdCone (Fin 2)).HasPrimalSlater A b := ProperCone.hasPrimalSlater_psdCone_iff.mpr
    ⟨X_sl, hX_sl_pd, by rw [hA_apply, hX_sl_mat]; simp [b]⟩
  have hC_psd : C ∈ psdCone (Fin 2) := ProperCone.symmSingle_self_mem_psdCone 1
  have hdual_feas_unique (y : ℝ) (hy : y ∈ (psdCone (Fin 2)).dualFeasible A C) : y = 0 := by
    rw [ProperCone.mem_dualFeasible_psdCone_iff, hAdj] at hy
    have hq := hy.dotProduct_mulVec_nonneg ![2, y]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, map_sub, map_smul,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, C, E01, E11,
      SymmFrobenius.toMatrix_symmSingle_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hq; norm_num at hq; nlinarith [sq_nonneg y]
  have hC_inner (X : SymmFrobenius (Fin 2)) : inner ℝ C X = X.toMatrix 1 1 := by
    rw [show C = SymmFrobenius.symmSingle 1 1 from rfl, SymmFrobenius.inner_symmSingle_self_left]
  have hL_pos (X : SymmFrobenius (Fin 2)) : 0 < primalAugLagrangian A b C 1 X w := by
    have hm := (primalAugLagrangian_moreau_identity A b C zero_lt_one X w w hC_psd
      (by simp [w, hAdj, C])).2
    have hw_fst : w.fst = 0 := rfl
    rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_div, add_zero, hw_fst, inner_zero_right,
      sub_zero] at hm
    have hL_nn : 0 ≤ primalAugLagrangian A b C 1 X w := le_trans (by positivity) hm
    by_contra hnot; push Not at hnot; rw [le_antisymm hnot hL_nn] at hm
    have hsq : ‖w - primalALMNextDual A b 1 X w‖ ^ 2 ≤ 0 := by
      have h2 := mul_le_mul_of_nonneg_left hm zero_le_two
      rwa [NNReal.coe_one, mul_one, mul_div_cancel₀ _ two_ne_zero, mul_zero] at h2
    have hw_eq : primalALMNextDual A b 1 X w = w :=
      (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))).symm
    have hAX : A X = 1 := by
      have hfst := congrArg WithLp.fst hw_eq
      rw [primalALMNextDual_fst, hw_fst, zero_add, NNReal.coe_one, one_smul] at hfst; linarith
    have hproj := ProperCone.eq_proj_iff.mp (show C = (psdCone (Fin 2)).proj (C - X)
      from (congrArg WithLp.snd hw_eq).symm.trans (by simp [primalALMNextDual_snd, w, C]))
    have hX_psd : X ∈ psdCone (Fin 2) := by
      have hpol := hproj.2.2
      rwa [show C - X - C = -X by abel, ProperCone.mem_polar_psdCone_iff, neg_neg] at hpol
    have hX11 : X.toMatrix 1 1 = 0 := by
      have h0 := hproj.2.1; rwa [show C - X - C = -X by abel, inner_neg_left, neg_eq_zero,
        real_inner_comm, hC_inner] at h0
    have hq := (ProperCone.mem_psdCone_iff.mp hX_psd).dotProduct_mulVec_nonneg
      ![1, -(X.toMatrix 0 0 + 1) / 2]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, show X.toMatrix 0 1 = 1 by rw [← hA_apply, hAX],
      X.toMatrix_apply_comm 1 0, hX11] at hq; linarith
  have hge : (0 : EReal) ≤ primalAugDualFun A b C 1 w :=
    primalAugDualFun_def A b C 1 w ▸ le_iInf fun X ↦ EReal.coe_le_coe_iff.2 (hL_pos X).le
  have hle_eps : ∀ ε : ℝ, 0 < ε → primalAugDualFun A b C 1 w ≤ (ε : EReal) := fun ε hε ↦ by
    let t := max 1 (1 / ε); have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let v : EuclideanSpace ℝ (Fin 2) := !₂[Real.sqrt t, 1 / Real.sqrt t]
    let Xt := SymmFrobenius.outerSelf v
    have hAXt : A Xt = 1 := by
      rw [hA_apply, SymmFrobenius.toMatrix_outerSelf_apply]; simp only [v, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact mul_one_div_cancel (Real.sqrt_pos.mpr ht_pos).ne'
    have hCXt : inner ℝ C Xt = 1 / t := by
      rw [hC_inner, SymmFrobenius.toMatrix_outerSelf_apply]; simp only [v, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, div_mul_div_comm, one_mul, Real.mul_self_sqrt ht_pos.le]
    have hproj_le : ‖(psdCone (Fin 2)).proj (C - Xt)‖ ≤ ‖C‖ := by
      let P := (psdCone (Fin 2)).proj (C - Xt)
      have hP_sq : ‖P‖ ^ 2 = inner ℝ C P - inner ℝ Xt P := by
        rw [← real_inner_self_eq_norm_sq, ← sub_eq_zero,
          show inner ℝ P P - (inner ℝ C P - inner ℝ Xt P) = -inner ℝ (C - Xt - P) P by
            rw [inner_sub_left, inner_sub_left]; ring,
          (psdCone (Fin 2)).inner_sub_proj_self (C - Xt), neg_zero]
      have hXP_nn := ProperCone.inner_nonneg_of_mem_psdCone
        (ProperCone.outerSelf_mem_psdCone v) ((psdCone (Fin 2)).proj_mem (C - Xt))
      have hcs := (abs_le.1 (abs_real_inner_le_norm C P)).2
      rcases eq_or_lt_of_le (norm_nonneg P) with hP0 | hP_pos
      · rw [← hP0]; exact norm_nonneg C
      · rw [sq] at hP_sq; exact le_of_mul_le_mul_right (by nlinarith) hP_pos
    have h1t_le : 1 / t ≤ ε := (div_le_iff₀ ht_pos).2 (by
      simpa only [mul_one_div_cancel hε.ne'] using
        mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) (1 / ε)) hε.le)
    have hL_le : primalAugLagrangian A b C 1 Xt w ≤ ε := by
      rw [primalAugLagrangian_def, hCXt, hAXt]
      change 1 / t + (1 / (2 * (1 : ℝ))) * (‖(0 : ℝ) + (1 : ℝ) • (1 - 1)‖ ^ 2 +
        ‖(psdCone (Fin 2)).proj (C - (1 : ℝ) • Xt)‖ ^ 2 - ‖(0 : ℝ)‖ ^ 2 - ‖C‖ ^ 2) ≤ ε
      have hsq : ‖(psdCone (Fin 2)).proj (C - (1 : ℝ) • Xt)‖ ^ 2 ≤ ‖C‖ ^ 2 := by
        rw [one_smul]; exact pow_le_pow_left₀ (norm_nonneg _) hproj_le 2
      simp only [sub_self, smul_zero, add_zero, norm_zero, zero_pow two_ne_zero]; linarith
    exact (primalAugDualFun_le A b C 1 Xt w).trans (EReal.coe_le_coe_iff.2 hL_le)
  obtain ⟨gval, hgval⟩ := eq_coe_of_ne_top_ne_bot (z := primalAugDualFun A b C 1 w) (fun h ↦ by
      have h1 := hle_eps 1 zero_lt_one; rw [h, top_le_iff] at h1; exact EReal.coe_ne_top _ h1)
    (fun h ↦ by rw [h] at hge; simp at hge)
  refine ⟨fun y ↦ ⟨y • E01, by rw [hA_apply, map_smul, Matrix.smul_apply, smul_eq_mul,
      SymmFrobenius.toMatrix_symmSingle_apply_left, mul_one]⟩,
    hP_sl, (ProperCone.HasPrimalSlater.dualOptVal_eq_primalOptVal hP_sl).symm,
    ⟨⟨by rw [ProperCone.mem_dualFeasible_psdCone_iff, show w.fst = 0 from rfl, map_zero, sub_zero]
         exact hC_psd, fun y' hy' ↦ by rw [hdual_feas_unique y' hy', show w.fst = 0 from rfl]⟩,
      by simp [w, hAdj, C]⟩, ?_, hL_pos⟩
  rw [hgval, ← EReal.coe_zero, EReal.coe_eq_coe_iff]
  exact le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by
    have := hle_eps ε hε; rw [hgval, EReal.coe_le_coe_iff] at this; linarith)
    (by rw [hgval, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hge; exact hge)

end Witnesses

end Papers.arxiv_2410_22683
