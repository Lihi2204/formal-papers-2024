/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renyongkang Zhang, Ge Guo, Zeng-di Zhou,
   "Corrigendum to "Balance of Communication and Convergence: Predefined-time Distributed
   Optimization Based on Zero-Gradient-Sum"", arXiv:2412.16163 (v2),
   https://arxiv.org/abs/2412.16163, DOI: https://doi.org/10.1109/TCYB.2024.3498323. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_16163.PrelimLemmas

import PaperLib.Analysis.ODE.SqrtDissipation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Predefined-Time Distributed Time-Varying Zero-Gradient-Sum Optimization

Formalizes the predefined-time distributed time-varying optimization theory of Zhang, Guo, and
Zhou (`arXiv:2412.16163v2`) under standard Lean axioms: identical-Hessian time-varying cost
calculus, global optimizer uniqueness and Lipschitz continuity, the classical-to-Filippov solution
bridge, sliding-manifold convergence and zero-gradient-sum invariance, the sharp repaired
convergence theorem (`kappaFactor` and `\sqrt{n}` dimension scaling), and the `\ell_2`
gradient-drift variant. The four-robot target encirclement non-vacuity witness lives in
`TargetEncirclement.lean`.

## Source correspondence

* Section 4.2 (`bare_jrnl_Final_Revised_SGN.tex`, L677, L930–1038):
  `\label{assumption_cost_time-varying}`, and eqs. (944–1008).
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2412_16163

/-! ### 1. Time-Varying Cost Calculus, Optimizer Continuity, and Classical-to-Filippov Bridge
(`bare_jrnl_Final_Revised_SGN.tex`, L677, L932–953) -/

section TimeVaryingCalculus
local notation "Euc" n:arg => EuclideanSpace ℝ (Fin n)
variable {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {f : Fin N → Euc n → ℝ → ℝ}
  {g gt : Fin N → Euc n → ℝ → Euc n} {H : ℝ → Euc n →L[ℝ] Euc n} {ψ Ψ : Fin N → ℝ}
  {ω η p Tm c μ : ℝ}

private lemma isStronglyConvexSmoothCost_of_timeVarying
    (hf : IsIdenticalHessianTimeVaryingCost f g gt H ψ Ψ ω) {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    IsStronglyConvexSmoothCost (fun z ↦ f i z t) (fun z ↦ g i z t) (ψ i) (Ψ i) := by
  obtain ⟨_, hpos, hcost⟩ := isIdenticalHessianTimeVaryingCost_iff.mp hf
  obtain ⟨hf2, hconv, hlip, _, _, _⟩ := hcost t ht i
  exact isStronglyConvexSmoothCost_iff.mpr ⟨(hpos i).1, (hpos i).2, hf2, hconv, hlip⟩

private lemma hasFDerivAt_timeVaryingGrad (hf : IsIdenticalHessianTimeVaryingCost f g gt H ψ Ψ ω)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin N) (z : Euc n) : HasFDerivAt (fun w ↦ g i w t) (H t) z :=
  (((isIdenticalHessianTimeVaryingCost_iff.mp hf).2.2 t ht i).2.2.2.1 z) ▸
    (differentiable_grad_of_isStronglyConvexSmoothCost
      (isStronglyConvexSmoothCost_of_timeVarying hf ht i) z).hasFDerivAt

/-- Under identical spatial Hessian `H(t)`, each local gradient `w ↦ g_i(w, t)` is affine with
linear part `H(t)`: `g_i(w, t) - g_i(z, t) = H(t)(w - z)` for all `t ≥ 0`. -/
theorem timeVaryingGrad_sub_eq (hf : IsIdenticalHessianTimeVaryingCost f g gt H ψ Ψ ω)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin N) (w z : Euc n) : g i w t - g i z t = H t (w - z) := by
  let φ : Euc n → Euc n := fun u ↦ g i u t - g i z t - H t (u - z)
  have hφ : ∀ u : Euc n, HasFDerivAt φ 0 u := fun u ↦
    (((hasFDerivAt_timeVaryingGrad hf ht i u).sub_const (g i z t)).sub
      ((H t).hasFDerivAt.comp u ((hasFDerivAt_id u).sub_const z))).congr_fderiv (sub_self _)
  have hconst := is_const_of_fderiv_eq_zero (fun u ↦ (hφ u).differentiableAt)
    (fun u ↦ (hφ u).fderiv) w z
  dsimp only [φ] at hconst; rw [sub_self (g i z t), sub_self z, map_zero, sub_zero] at hconst
  exact sub_eq_zero.mp hconst

private lemma norm_timeVaryingGrad_time_sub_le
    (hf : IsIdenticalHessianTimeVaryingCost f g gt H ψ Ψ ω) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁)
    (ht₂ : 0 ≤ t₂) (i : Fin N) (z : Euc n) :
    ‖g i z t₂ - g i z t₁‖ ≤ Real.sqrt n * ω * |t₂ - t₁| := by
  obtain ⟨hω, _, hcost⟩ := isIdenticalHessianTimeVaryingCost_iff.mp hf
  simpa only [Real.norm_eq_abs] using
    (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ hτ ↦ ((hcost τ hτ i).2.2.2.2.1 z).hasDerivWithinAt)
      (fun τ hτ ↦ norm_le_sqrt_mul_linf (gt i z τ) hω ((hcost τ hτ i).2.2.2.2.2 z)) ht₁ ht₂

/-- The common spatial Hessian trajectory `t ↦ H(t)` is continuous on `[0, \infty)` in operator
norm whenever `N ≥ 1`. -/
theorem continuousOn_hessian_timeVarying (hN : 1 ≤ N)
    (hf : IsIdenticalHessianTimeVaryingCost f g gt H ψ Ψ ω) : ContinuousOn H (Ici 0) := by
  let i₀ : Fin N := ⟨0, by omega⟩
  have hω : 0 ≤ ω := (isIdenticalHessianTimeVaryingCost_iff.mp hf).1
  set L : ℝ := 2 * (n : ℝ) * Real.sqrt n * ω; have hL_nn : 0 ≤ L := by positivity
  have hlip : ∀ t₁ ∈ Ici (0 : ℝ), ∀ t₂ ∈ Ici (0 : ℝ), ‖H t₂ - H t₁‖ ≤ L * |t₂ - t₁| :=
    fun t₁ ht₁ t₂ ht₂ ↦ ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hL_nn (abs_nonneg _))
      fun u ↦ by
        have hu_sum : u = ∑ k : Fin n, u k • EuclideanSpace.single k (1 : ℝ) := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        have hvec : ∀ v : Euc n, ‖(H t₂ - H t₁) v‖ ≤ 2 * Real.sqrt n * ω * |t₂ - t₁| :=
          fun v ↦ by
            have hv₂ := timeVaryingGrad_sub_eq hf ht₂ i₀ v 0
            have hv₁ := timeVaryingGrad_sub_eq hf ht₁ i₀ v 0
            rw [sub_zero] at hv₁ hv₂
            rw [sub_apply, ← hv₂, ← hv₁, show (g i₀ v t₂ - g i₀ 0 t₂) - (g i₀ v t₁ - g i₀ 0 t₁) =
              (g i₀ v t₂ - g i₀ v t₁) - (g i₀ 0 t₂ - g i₀ 0 t₁) by abel]
            linarith [norm_sub_le (g i₀ v t₂ - g i₀ v t₁) (g i₀ 0 t₂ - g i₀ 0 t₁),
              norm_timeVaryingGrad_time_sub_le hf ht₁ ht₂ i₀ v,
              norm_timeVaryingGrad_time_sub_le hf ht₁ ht₂ i₀ 0]
        calc ‖(H t₂ - H t₁) u‖
            = ‖∑ k : Fin n, u k • (H t₂ - H t₁) (EuclideanSpace.single k (1 : ℝ))‖ := by
              conv_lhs => rw [hu_sum, map_sum]
              exact congrArg norm (Finset.sum_congr rfl fun k _ ↦ map_smul _ (u k) _)
          _ ≤ ∑ k : Fin n, ‖u k • (H t₂ - H t₁) (EuclideanSpace.single k (1 : ℝ))‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _k : Fin n, ‖u‖ * (2 * Real.sqrt n * ω * |t₂ - t₁|) :=
              Finset.sum_le_sum fun k _ ↦ by
                rw [norm_smul, Real.norm_eq_abs]
                exact mul_le_mul (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u k)
                  (hvec _) (norm_nonneg _) (norm_nonneg _)
          _ = L * |t₂ - t₁| * ‖u‖ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              dsimp [L]; ring
  exact (LipschitzOnWith.of_dist_le_mul (K := L.toNNReal) fun t₁ ht₁ t₂ ht₂ ↦ by
    simpa [dist_eq_norm, Real.norm_eq_abs, Real.coe_toNNReal L hL_nn] using
      hlip t₂ ht₂ t₁ ht₁).continuousOn

/-- Pointwise existence, uniqueness, and zero-gradient-sum characterization of `x^*(t)`. -/
theorem existsUnique_timeVaryingMinimizer (hN : 1 ≤ N)
    (hf : IsIdenticalHessianTimeVaryingCost f g gt H ψ Ψ ω) :
    (∀ t ≥ (0 : ℝ), ∃! z : Euc n, IsMinOn (fun w ↦ ∑ i : Fin N, f i w t) univ z) ∧
      ∀ xStar : ℝ → Euc n, IsGlobalOptTimeVarying f xStar ↔
        ∀ t ≥ (0 : ℝ), ∑ i : Fin N, g i (xStar t) t = 0 := by
  have hN0 : 0 < N := by omega
  refine ⟨fun t ht ↦ by simpa only [isGlobalOptTimeInvariant_def] using
    (existsUnique_globalMinimizer hN0 fun i ↦ isStronglyConvexSmoothCost_of_timeVarying hf ht i).1,
    fun xStar ↦ ?_⟩
  rw [isGlobalOptTimeVarying_def]; refine forall₂_congr fun t ht ↦ ?_
  simpa only [isGlobalOptTimeInvariant_def] using isGlobalOptTimeInvariant_iff_sum_grad_eq_zero
    hN0 (fun i ↦ isStronglyConvexSmoothCost_of_timeVarying hf ht i) (xStar t)

/-- Lipschitz bound and continuity on `[0, \infty)` of any global minimizer trajectory `x^*(t)`. -/
theorem continuousOn_globalOptTimeVarying (hN : 1 ≤ N) {xStar : ℝ → Euc n}
    (hf : IsIdenticalHessianTimeVaryingCost f g gt H ψ Ψ ω)
    (hopt : IsGlobalOptTimeVarying f xStar) :
    (∀ t₁ ≥ (0 : ℝ), ∀ t₂ ≥ (0 : ℝ),
      ‖xStar t₂ - xStar t₁‖ ≤ ((N : ℝ) * Real.sqrt n * ω / ∑ i : Fin N, ψ i) * |t₂ - t₁|) ∧
    ContinuousOn xStar (Ici 0) := by
  obtain ⟨hω, hpos, hcost⟩ := isIdenticalHessianTimeVaryingCost_iff.mp hf
  have hsumψ_pos : 0 < ∑ i : Fin N, ψ i := Finset.sum_pos (fun i _ ↦ (hpos i).1)
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega)))
  have hgrad0 := ((existsUnique_timeVaryingMinimizer hN hf).2 xStar).mp hopt
  set K : ℝ := (N : ℝ) * Real.sqrt n * ω / ∑ i : Fin N, ψ i; have hK_nn : 0 ≤ K := by positivity
  have hlip : ∀ t₁ ≥ (0 : ℝ), ∀ t₂ ≥ (0 : ℝ), ‖xStar t₂ - xStar t₁‖ ≤ K * |t₂ - t₁| :=
    fun t₁ ht₁ t₂ ht₂ ↦ by
      set v : Euc n := xStar t₂ - xStar t₁
      by_cases hv : v = 0
      · rw [hv, norm_zero]; positivity
      · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        have hcoerc : (∑ i : Fin N, ψ i) * ‖v‖ ^ 2 ≤
            ⟪v, ∑ i : Fin N, (g i (xStar t₂) t₂ - g i (xStar t₁) t₂)⟫ := by
          rw [Finset.sum_mul, inner_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
          have hlow := (hessian_isSymmetric_and_bounds
            (isStronglyConvexSmoothCost_of_timeVarying hf ht₂ i) 0).2.1 v
          rwa [(hcost t₂ ht₂ i).2.2.2.1 0, ← timeVaryingGrad_sub_eq hf ht₂ i _ _] at hlow
        have hsum_eq : ∑ i : Fin N, (g i (xStar t₂) t₂ - g i (xStar t₁) t₂) =
            ∑ i : Fin N, (g i (xStar t₁) t₁ - g i (xStar t₁) t₂) := by
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hgrad0 t₂ ht₂, hgrad0 t₁ ht₁]
        have hnorm_rhs : ‖∑ i : Fin N, (g i (xStar t₁) t₁ - g i (xStar t₁) t₂)‖ ≤
            (N : ℝ) * Real.sqrt n * ω * |t₂ - t₁| := by
          calc ‖∑ i : Fin N, (g i (xStar t₁) t₁ - g i (xStar t₁) t₂)‖
              ≤ ∑ i : Fin N, ‖g i (xStar t₁) t₁ - g i (xStar t₁) t₂‖ := norm_sum_le _ _
            _ ≤ ∑ _i : Fin N, Real.sqrt n * ω * |t₂ - t₁| :=
                Finset.sum_le_sum fun i _ ↦ by
                  rw [norm_sub_rev]; exact norm_timeVaryingGrad_time_sub_le hf ht₁ ht₂ i _
            _ = (N : ℝ) * Real.sqrt n * ω * |t₂ - t₁| := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        rw [hsum_eq] at hcoerc
        have hcs := hcoerc.trans ((real_inner_le_norm v _).trans
          (mul_le_mul_of_nonneg_left hnorm_rhs hv_pos.le))
        dsimp only [K]; rw [div_mul_eq_mul_div, le_div_iff₀ hsumψ_pos]; nlinarith
  exact ⟨hlip, (LipschitzOnWith.of_dist_le_mul (K := K.toNNReal) fun t₁ ht₁ t₂ ht₂ ↦ by
    simpa [dist_eq_norm, Real.norm_eq_abs, Real.coe_toNNReal K hK_nn] using
      hlip t₂ ht₂ t₁ ht₁).continuousOn⟩

/-- Absolute continuity of `τ ↦ g_i(x_i(τ), τ)` on `[0, T]` along an AC trajectory `x_i`. -/
theorem absolutelyContinuousOnInterval_timeVaryingGrad_comp
    (hf : IsIdenticalHessianTimeVaryingCost f g gt H ψ Ψ ω) {x : ℝ → Euc n} {T : ℝ} (hT : 0 < T)
    (i : Fin N) (hx : AbsolutelyContinuousOnInterval x 0 T) :
    AbsolutelyContinuousOnInterval (fun τ ↦ g i (x τ) τ) 0 T := by
  obtain ⟨hω, hpos, _⟩ := isIdenticalHessianTimeVaryingCost_iff.mp hf
  set K : ℝ := Ψ i + Real.sqrt n * ω
  have hK_nn : 0 ≤ K := add_nonneg (hpos i).2.le (by positivity)
  have hlip_g : LipschitzOnWith K.toNNReal (fun p : Euc n × ℝ ↦ g i p.1 p.2)
      (univ ×ˢ Ici (0 : ℝ)) := LipschitzOnWith.of_dist_le_mul fun p₁ hp₁ p₂ hp₂ ↦ by
    rw [Real.coe_toNNReal K hK_nn, dist_eq_norm]
    have h1 : ‖g i p₁.1 p₁.2 - g i p₂.1 p₁.2‖ ≤ Ψ i * dist p₁ p₂ := by
      have hl := (isStronglyConvexSmoothCost_iff.mp
        (isStronglyConvexSmoothCost_of_timeVarying hf hp₁.2 i)).2.2.2.2.lipschitz p₁.1 p₂.1
      rw [← dist_eq_norm] at hl
      exact hl.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (hpos i).2.le)
    have h2 : ‖g i p₂.1 p₁.2 - g i p₂.1 p₂.2‖ ≤ Real.sqrt n * ω * dist p₁ p₂ := by
      have ht := norm_timeVaryingGrad_time_sub_le hf hp₂.2 hp₁.2 i p₂.1
      rw [← Real.dist_eq] at ht
      exact ht.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
    rw [show g i p₁.1 p₁.2 - g i p₂.1 p₂.2 =
      (g i p₁.1 p₁.2 - g i p₂.1 p₁.2) + (g i p₂.1 p₁.2 - g i p₂.1 p₂.2) by abel]
    linarith [norm_add_le (g i p₁.1 p₁.2 - g i p₂.1 p₁.2) (g i p₂.1 p₁.2 - g i p₂.1 p₂.2)]
  have hpair : AbsolutelyContinuousOnInterval (fun τ ↦ (x τ, τ)) 0 T :=
    (((ContinuousLinearMap.inl ℝ (Euc n) ℝ).lipschitzWith.comp_absolutelyContinuousOnInterval
      hx).add ((ContinuousLinearMap.inr ℝ (Euc n) ℝ).lipschitzWith.lipschitzOnWith
      |>.absolutelyContinuousOnInterval)).congr fun τ _ ↦ Prod.ext (add_zero _) (zero_add τ)
  exact (hlip_g.comp_absolutelyContinuousOnInterval
    (fun τ hτ ↦ ⟨trivial, (uIcc_of_le hT.le ▸ hτ).1⟩) hpair).congr fun _ _ ↦ rfl

/-- Pointwise chain rule for `τ ↦ g_i(x_i(τ), τ)` at `t > 0` under `HasDerivAt x dx t`. -/
theorem hasDerivAt_timeVaryingGrad_comp (hN : 1 ≤ N)
    (hf : IsIdenticalHessianTimeVaryingCost f g gt H ψ Ψ ω) {x : ℝ → Euc n} {dx : Euc n} {t : ℝ}
    (ht : 0 < t) (i : Fin N) (hdx : HasDerivAt x dx t) :
    HasDerivAt (fun τ ↦ g i (x τ) τ) (H t dx + gt i (x t) t) t := by
  have ht_part := ((isIdenticalHessianTimeVaryingCost_iff.mp hf).2.2 t ht.le i).2.2.2.2.1 (x t)
  have hH_cont := (continuousOn_hessian_timeVarying hN hf).continuousAt (Ici_mem_nhds ht)
  let u : ℝ → Euc n := fun τ ↦ x τ - x t; have hu : HasDerivAt u dx t := hdx.sub_const (x t)
  have hrem : HasDerivAt (fun τ ↦ (H τ - H t) (u τ)) 0 t := by
    rw [hasDerivAt_iff_tendsto_slope, tendsto_zero_iff_norm_tendsto_zero]
    have hslope : Tendsto (fun τ ↦ ‖(τ - t)⁻¹ • (u τ - u t)‖) (𝓝[≠] t) (𝓝 ‖dx‖) :=
      continuous_norm.continuousAt.tendsto.comp (hasDerivAt_iff_tendsto_slope.mp hu)
    have hnormH : Tendsto (fun τ ↦ ‖H τ - H t‖) (𝓝[≠] t) (𝓝 0) := by
      have hc : ContinuousAt (fun τ ↦ ‖H τ - H t‖) t := (hH_cont.sub continuousAt_const).norm
      simpa only [sub_self, norm_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun τ ↦ ?_)
      (by simpa only [zero_mul] using hnormH.mul hslope)
    simp only [slope_def_module, show u t = 0 from sub_self (x t), map_zero, sub_zero, norm_smul,
      Real.norm_eq_abs, abs_inv]
    exact (mul_le_mul_of_nonneg_left ((H τ - H t).le_opNorm (u τ)) (by positivity)).trans_eq
      (by ring)
  have hH_u : HasDerivAt (fun τ ↦ H τ (u τ)) (H t dx) t :=
    ((((H t).hasFDerivAt.comp_hasDerivAt t hu).add hrem).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ by
        simp only [Pi.add_apply, Function.comp_apply, sub_apply, add_sub_cancel]))
      |>.congr_deriv (add_zero _)
  refine (hH_u.add ht_part).congr_of_eventuallyEq ?_
  filter_upwards [Ici_mem_nhds ht] with τ hτ
  simp only [Pi.add_apply, u]; rw [← timeVaryingGrad_sub_eq hf hτ i (x τ) (x t), sub_add_cancel]

/-- Continuity of the sliding-mode feedback map `algSlidingTerm η p Tm` for `0 < p < 1/2`. -/
theorem continuous_algSlidingTerm (η p Tm : ℝ) (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    Continuous (algSlidingTerm (n := n) η p Tm) := by
  rw [show algSlidingTerm (n := n) η p Tm = fun s ↦
      (1 / (2 * p * η * Tm) * Real.exp (‖s‖ ^ (2 * p))) • sigVec (1 - 2 * p) s from
    funext (algSlidingTerm_def η p Tm)]
  exact (continuous_const.mul (Real.continuous_exp.comp
    (continuous_norm.rpow_const fun _ ↦ Or.inr (by linarith)))).smul
    (continuous_sigVec (by linarith))

private lemma continuousOn_alg2SigCoupling (A : Matrix (Fin N) (Fin N) ℝ) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1 / 2) {x : Fin N → ℝ → Euc n} {S : Set ℝ} (hx : ∀ j : Fin N, ContinuousOn (x j) S)
    (i : Fin N) : ContinuousOn (fun τ ↦ alg2SigCoupling A p (fun j ↦ x j τ) i) S := by
  rw [show (fun τ ↦ alg2SigCoupling A p (fun j ↦ x j τ) i) = fun τ ↦
      ∑ j : Fin N, (Real.exp ((A i j * ‖x i τ - x j τ‖ ^ 2) ^ p) * A i j ^ (1 - p)) •
        sigNorm (1 - 2 * p) (x i τ - x j τ) from
    funext fun τ ↦ alg2SigCoupling_def A p (fun j ↦ x j τ) i]
  refine continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
  have hdiff : ContinuousOn (fun τ ↦ x i τ - x j τ) S := (hx i).sub (hx j)
  exact ((Real.continuous_exp.comp_continuousOn ((continuousOn_const.mul
    ((continuous_pow 2).comp_continuousOn hdiff.norm)).rpow_const fun _ _ ↦ Or.inr hp0.le)).mul
    continuousOn_const).smul ((continuous_sigNorm (by linarith)).comp_continuousOn hdiff)

/-- Every classical solution `IsAlg2ClassicalSol` satisfies `IsAlg2FilippovSol` via the canonical
selection `\xi_{ij}(t) = \mathrm{SGN}(x_i(t) - x_j(t))`. -/
theorem IsAlg2ClassicalSol.toFilippov {x s : Fin N → ℝ → Euc n}
    (hf : IsIdenticalHessianTimeVaryingCost f g gt H ψ Ψ ω) (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hsol : IsAlg2ClassicalSol A g gt H η p Tm c μ x s) :
    IsAlg2FilippovSol A g gt H η p Tm c μ x s := by
  obtain ⟨hx_cont, hs_cont, hsgn_int, hs_eq, hode⟩ :=
    (isAlg2ClassicalSol_def A g gt H η p Tm c μ x s) ▸ hsol
  obtain ⟨hω, hpos, hcost⟩ := isIdenticalHessianTimeVaryingCost_iff.mp hf
  rw [isAlg2FilippovSol_def]
  refine ⟨fun i j t ↦ sgnNorm (x i t - x j t), fun i j t _ ↦ ⟨sgnNorm_mem_unitBallSgn _,
      by dsimp only; rw [← neg_sub (x i t) (x j t), sgnNorm_neg]⟩, fun i T hT ↦ ?_,
    fun i T hT ↦ by simpa only [alg2SgnCoupling_def] using hsgn_int i T hT,
    fun i t ht ↦ by simpa only [alg2SgnCoupling_def] using hs_eq i t ht, fun i T hT ↦ ?_⟩
  · have hIcc_sub : Icc (0 : ℝ) T ⊆ Ici 0 := fun _ ht ↦ ht.1
    obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (((continuous_algSlidingTerm η p Tm hp0 hp1).comp_continuousOn
        ((hs_cont i).mono hIcc_sub)).add
        ((continuousOn_const : ContinuousOn
            (fun _ : ℝ ↦ 2 * c / (p * (1 - η) * Tm)) (Icc 0 T)).smul
          (continuousOn_alg2SigCoupling A hp0 hp1 (fun j ↦ (hx_cont j).mono hIcc_sub) i)))
    set M : ℝ := max M₁ 0 + |μ| * (∑ j : Fin N, |A i j|) + Real.sqrt n * ω
    set K : ℝ := M / ψ i; have hψi : 0 < ψ i := (hpos i).1
    have hK_nn : 0 ≤ K := div_nonneg (add_nonneg (add_nonneg (le_max_right _ _) (by positivity))
      (by positivity)) hψi.le
    have hderiv_bd : ∀ t ∈ Ioc (0 : ℝ) T, DifferentiableAt ℝ (x i) t ∧ ‖deriv (x i) t‖ ≤ K :=
      fun t ht ↦ by
        obtain ⟨dx, hdx, hHdx⟩ := hode i t ht.1
        refine ⟨hdx.differentiableAt, ?_⟩; rw [hdx.deriv]
        have hlb := (hessian_isSymmetric_and_bounds
          (isStronglyConvexSmoothCost_of_timeVarying hf ht.1.le i) 0).2.2.2.2 dx
        rw [(hcost t ht.1.le i).2.2.2.1 0, hHdx, norm_neg] at hlb
        have hsgn_bd : ‖μ • alg2SgnCoupling A (fun j ↦ x j t) i‖ ≤ |μ| * ∑ j : Fin N, |A i j| := by
          rw [alg2SgnCoupling_def, norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_of_le_one_right (abs_nonneg _) (norm_sgnNorm_le_one _))) (abs_nonneg μ)
        have hgt_bd : ‖gt i (x i t) t‖ ≤ Real.sqrt n * ω :=
          norm_le_sqrt_mul_linf _ hω ((hcost t ht.1.le i).2.2.2.2.2 (x i t))
        have hM₁_t : ‖algSlidingTerm η p Tm (s i t) + (2 * c / (p * (1 - η) * Tm)) •
            alg2SigCoupling A p (fun j ↦ x j t) i‖ ≤ max M₁ 0 :=
          (hM₁ t (Ioc_subset_Icc_self ht)).trans (le_max_left M₁ 0)
        have hrhs_bd : ‖algSlidingTerm η p Tm (s i t) + (2 * c / (p * (1 - η) * Tm)) •
            alg2SigCoupling A p (fun j ↦ x j t) i + μ • alg2SgnCoupling A (fun j ↦ x j t) i +
            gt i (x i t) t‖ ≤ M := by
          dsimp only [M]; linarith [norm_add_le (algSlidingTerm η p Tm (s i t) +
              (2 * c / (p * (1 - η) * Tm)) • alg2SigCoupling A p (fun j ↦ x j t) i +
              μ • alg2SgnCoupling A (fun j ↦ x j t) i) (gt i (x i t) t),
            norm_add_le (algSlidingTerm η p Tm (s i t) + (2 * c / (p * (1 - η) * Tm)) •
              alg2SigCoupling A p (fun j ↦ x j t) i) (μ • alg2SgnCoupling A (fun j ↦ x j t) i)]
        dsimp only [K]; rw [le_div_iff₀ hψi, mul_comm]; exact hlb.trans hrhs_bd
    have hlip_Ioc : ∀ a ∈ Ioc (0 : ℝ) T, ∀ b ∈ Ioc (0 : ℝ) T, dist (x i a) (x i b) ≤ K * dist a b :=
      fun a ha b hb ↦ by
        simpa only [dist_eq_norm] using
          Convex.norm_image_sub_le_of_norm_deriv_le (fun t ht ↦ (hderiv_bd t ht).1)
            (fun t ht ↦ (hderiv_bd t ht).2) (convex_Ioc (0 : ℝ) T) hb ha
    refine (LipschitzOnWith.of_dist_le_mul (K := K.toNNReal) fun a ha b hb ↦ ?_)
      |>.absolutelyContinuousOnInterval
    rw [uIcc_of_le hT.le] at ha hb; rw [Real.coe_toNNReal K hK_nn]
    wlog hab : a ≤ b generalizing a b
    · rw [dist_comm (x i a), dist_comm a]; exact this b hb a ha (le_of_not_ge hab)
    rcases hab.eq_or_lt with rfl | hlt
    · simp
    · rcases ha.1.eq_or_lt with rfl | ha_pos
      · refine le_of_tendsto_of_tendsto (((hx_cont i 0 (le_rfl : (0 : ℝ) ∈ Ici 0)).mono
          Ioi_subset_Ici_self).tendsto.dist tendsto_const_nhds)
          (((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).dist tendsto_const_nhds).const_mul K) ?_
        filter_upwards [Ioo_mem_nhdsGT hlt] with τ hτ
        exact hlip_Ioc τ ⟨hτ.1, hτ.2.le.trans hb.2⟩ b ⟨hlt, hb.2⟩
      · exact hlip_Ioc a ⟨ha_pos, ha.2⟩ b ⟨ha_pos.trans hlt, hb.2⟩
  · rw [ae_restrict_iff' measurableSet_Ioc]; refine Eventually.of_forall fun t ht ↦ ?_
    obtain ⟨dx, hdx, hHdx⟩ := hode i t ht.1; rw [hdx.deriv]
    simpa only [alg2SgnCoupling_def] using hHdx

end TimeVaryingCalculus

/-! ### 2. Sliding-Manifold Convergence and Zero-Gradient-Sum Invariance (Step 1)
(`bare_jrnl_Final_Revised_SGN.tex`, L960–976) -/

section Step1SlidingManifold
local notation "Euc" n:arg => EuclideanSpace ℝ (Fin n)
variable {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {f : Fin N → Euc n → ℝ → ℝ}
  {g gt : Fin N → Euc n → ℝ → Euc n} {H : ℝ → Euc n →L[ℝ] Euc n} {ψ Ψ : Fin N → ℝ}
  {ω η p Tm c μ : ℝ} {x s : Fin N → ℝ → Euc n}

private lemma intervalIntegrable_sum_finset {α E : Type*} [NormedAddCommGroup E] (u : Finset α)
    {f : α → ℝ → E} {a b : ℝ} (hf : ∀ i ∈ u, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun τ ↦ ∑ i ∈ u, f i τ) volume a b := by
  induction u using Finset.cons_induction with
  | empty => simp
  | cons i u _ ih =>
    simpa only [Finset.sum_cons] using (hf i (Finset.mem_cons_self i u)).add
      (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

private lemma intervalIntegral_sum_finset {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : Finset α) {f : α → ℝ → E} {a b : ℝ} (hf : ∀ i ∈ u, IntervalIntegrable (f i) volume a b) :
    ∑ i ∈ u, (∫ τ in a..b, f i τ) = ∫ τ in a..b, ∑ i ∈ u, f i τ := by
  induction u using Finset.cons_induction with
  | empty => simp
  | cons i u _ ih =>
    have hsub : ∀ j ∈ u, IntervalIntegrable (f j) volume a b :=
      fun j hj ↦ hf j (Finset.mem_cons_of_mem hj)
    simp_rw [Finset.sum_cons]
    rw [ih hsub, ← intervalIntegral.integral_add (hf i (Finset.mem_cons_self i u))
      (intervalIntegrable_sum_finset u hsub)]

private lemma alg2_sliding_ac_and_ae_deriv (hN : 1 ≤ N)
    (hf : IsIdenticalHessianTimeVaryingCost f g gt H ψ Ψ ω) (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hsol : IsAlg2FilippovSol A g gt H η p Tm c μ x s) (i : Fin N) {T : ℝ} (hT : 0 < T) :
    AbsolutelyContinuousOnInterval (s i) 0 T ∧
      ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), HasDerivAt (s i) (-algSlidingTerm η p Tm (s i t)) t := by
  obtain ⟨ξ, _, hx_ac, hξ_int, hs_eq, hode⟩ :=
    (isAlg2FilippovSol_def A g gt H η p Tm c μ x s) ▸ hsol
  set kc : ℝ := 2 * c / (p * (1 - η) * Tm)
  let F : ℝ → Euc n := fun τ ↦
    μ • (∑ j : Fin N, A i j • ξ i j τ) + kc • alg2SigCoupling A p (fun j ↦ x j τ) i
  have hsig_cont := continuousOn_alg2SigCoupling A hp0 hp1 (fun j ↦ (hx_ac j T hT).continuousOn) i
  have hF_int : IntervalIntegrable F volume 0 T :=
    ((hξ_int i T hT).smul μ).add (hsig_cont.intervalIntegrable.smul kc)
  let IntF : ℝ → Euc n := fun t ↦ ∫ τ in (0 : ℝ)..t, F τ
  have hIntF_ac : AbsolutelyContinuousOnInterval IntF 0 T :=
    (ODE.isAbsolutelyContinuousOn_iff.mpr ⟨F, hF_int, fun t _ ↦ by simp [IntF]⟩)
      |>.absolutelyContinuousOnInterval hT.le
  have hg_ac := absolutelyContinuousOnInterval_timeVaryingGrad_comp hf hT i (hx_ac i T hT)
  refine ⟨(hg_ac.add hIntF_ac).congr fun t ht ↦ (hs_eq i t (uIcc_of_le hT.le ▸ ht).1).symm, ?_⟩
  obtain ⟨vx, hvx_int, hvx_rep⟩ :=
    ODE.isAbsolutelyContinuousOn_of_absolutelyContinuousOnInterval hT.le (hx_ac i T hT)
  have hae_x := ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self
    (ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le hvx_int hvx_rep)
  have hae_IntF := ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self
    (ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le hF_int
      (fun t _ ↦ by simp [IntF] : ∀ t ∈ Icc 0 T, IntF t = IntF 0 + ∫ τ in (0 : ℝ)..t, F τ))
  filter_upwards [hae_x, hae_IntF, hode i T hT, ae_restrict_mem measurableSet_Ioc] with
    t hdx hInt_d hode_t ht_mem
  have hg_d : HasDerivAt (fun τ ↦ g i (x i τ) τ) (H t (deriv (x i) t) + gt i (x i t) t) t := by
    rw [hdx.deriv]; exact hasDerivAt_timeVaryingGrad_comp hN hf ht_mem.1 i hdx
  refine ((hg_d.add hInt_d).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ici_mem_nhds ht_mem.1] with τ hτ; exact hs_eq i τ hτ
  · rw [hode_t]; dsimp only [F, kc]; abel

/-- Predefined-time convergence of an AC sliding-mode trajectory satisfying
`\dot s_i = -\mathrm{algSlidingTerm}(\eta, p, T_m, s_i)` a.e. -/
theorem sliding_ode_eq_zero_of_ae_hasDerivAt {n : ℕ} {η p Tm : ℝ}
    (hη0 : 0 < η) (hp0 : 0 < p) (hp1 : p < 1 / 2) (hTm : 0 < Tm) {si : ℝ → Euc n}
    (hsi_ac : ∀ T > (0 : ℝ), AbsolutelyContinuousOnInterval si 0 T)
    (hsi_deriv : ∀ T > (0 : ℝ), ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
      HasDerivAt si (-algSlidingTerm η p Tm (si t)) t) :
    (∀ t ≥ η * Tm, si t = 0) ∧ Tendsto si (𝓝 (η * Tm)) (𝓝 0) := by
  have hΦ := isTimeScaleFunc_gammaExp (α := 1) (p := p) (β := 1) (q := 1 - p)
    zero_lt_one hp0 (by linarith)
  have hTc : 0 < η * Tm := mul_pos hη0 hTm
  let v : ℝ → ℝ := fun t ↦ ‖si t‖ ^ 2
  have hv_ac : ∀ T > (0 : ℝ), AbsolutelyContinuousOnInterval v 0 T := fun T hT ↦
    (ODE.isAbsolutelyContinuousOn_norm_sq hT.le
      (ODE.isAbsolutelyContinuousOn_of_absolutelyContinuousOnInterval hT.le (hsi_ac T hT)))
      |>.absolutelyContinuousOnInterval hT.le
  have hv_deriv : ∀ T > (0 : ℝ), ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), 0 < v t → deriv v t ≤
      -(1 / (η * Tm)) * ODE.timeScalePsi (gammaExpTimeScale 1 p 1 (1 - p)) (v t) := fun T hT ↦ by
    filter_upwards [hsi_deriv T hT] with t hsd hvt
    have hv_d : HasDerivAt v (2 * ⟪si t, -algSlidingTerm η p Tm (si t)⟫) t := by
      rw [show v = fun τ ↦ ⟪si τ, si τ⟫ from funext fun _ ↦ (real_inner_self_eq_norm_sq _).symm]
      exact (hsd.inner ℝ hsd).congr_deriv
        (by rw [real_inner_comm (-algSlidingTerm η p Tm (si t)) (si t)]; ring)
    rw [hv_d.deriv, algSlidingTerm_def, inner_neg_right, real_inner_smul_right,
      inner_sigVec (by linarith : 0 < 1 - 2 * p), show (1 - 2 * p) + 1 = 2 - 2 * p by ring]
    have hpow_sum : (v t) ^ (1 - p) ≤ ∑ k : Fin n, |si t k| ^ (2 - 2 * p) := by
      have hv_eq : v t = ∑ k : Fin n, |si t k| ^ 2 := by
        dsimp only [v]; rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs]
      rw [hv_eq]
      refine (sum_rpow_ge_rpow_sum Finset.univ (fun _ _ ↦ sq_nonneg _)
        (by linarith) (by linarith)).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [← Real.rpow_two |si t k|, ← Real.rpow_mul (abs_nonneg _)]; congr 1; ring
    have hexp_eq : ‖si t‖ ^ (2 * p) = (v t) ^ p := by
      dsimp only [v]; rw [← Real.rpow_two ‖si t‖, ← Real.rpow_mul (norm_nonneg _)]
    have hpsi_eq : -(1 / (η * Tm)) * ODE.timeScalePsi (gammaExpTimeScale 1 p 1 (1 - p)) (v t) =
        -(1 / (p * η * Tm)) * Real.exp ((v t) ^ p) * (v t) ^ (1 - p) := by
      rw [ODE.timeScalePsi_of_pos hvt, gammaExpTimeScale_def,
        show (1 - 1 * (1 - p)) / p = 1 by field_simp [hp0.ne']; ring, Real.one_rpow,
        Real.Gamma_one, mul_one, div_one, show -1 * (v t) ^ p = -((v t) ^ p) by ring, Real.exp_neg,
        Real.rpow_neg hvt.le]
      field_simp [hp0.ne', hη0.ne', hTm.ne', (Real.exp_pos _).ne', (Real.rpow_pos_of_pos hvt _).ne']
    rw [hexp_eq, hpsi_eq]
    have hmul := mul_le_mul_of_nonneg_left hpow_sum
      (show 0 ≤ 1 / (p * η * Tm) * Real.exp ((v t) ^ p) by positivity)
    linarith [show 2 * -(1 / (2 * p * η * Tm) * Real.exp ((v t) ^ p) *
      ∑ k : Fin n, |si t k| ^ (2 - 2 * p)) = -(1 / (p * η * Tm) * Real.exp ((v t) ^ p) *
        ∑ k : Fin n, |si t k| ^ (2 - 2 * p)) by ring]
  have hdec := (predefinedTime_scalar_decay_of_ac hΦ hTc hv_ac (fun _ _ ↦ sq_nonneg _) hv_deriv).2.2
  have hzero : ∀ t ≥ η * Tm, si t = 0 := fun t ht ↦
    norm_eq_zero.mp (sq_eq_zero_iff.mp (hdec t (by linarith)))
  refine ⟨hzero, ?_⟩
  have hT : 0 < η * Tm + 1 := by linarith
  have hs_cont := (hsi_ac (η * Tm + 1) hT).continuousOn; rw [uIcc_of_le hT.le] at hs_cont
  simpa only [hzero (η * Tm) le_rfl] using
    (hs_cont.continuousAt (Icc_mem_nhds hTc (by linarith))).tendsto

/-- Independently of the gains `c` and `\mu`, every Filippov solution of the time-varying
distributed dynamics drives each sliding variable `s_i(t)` to zero by `t = \eta T_m` and maintains
`s_i(t) = 0` for all `t \ge \eta T_m`. -/
theorem alg2_sliding_eq_zero (hN : 1 ≤ N) (hf : IsIdenticalHessianTimeVaryingCost f g gt H ψ Ψ ω)
    (hη0 : 0 < η) (hp0 : 0 < p) (hp1 : p < 1 / 2) (hTm : 0 < Tm)
    (hsol : IsAlg2FilippovSol A g gt H η p Tm c μ x s) :
    (∀ i : Fin N, ∀ t ≥ η * Tm, s i t = 0) ∧ (∀ i : Fin N, Tendsto (s i) (𝓝 (η * Tm)) (𝓝 0)) := by
  have hall : ∀ i : Fin N, (∀ t ≥ η * Tm, s i t = 0) ∧ Tendsto (s i) (𝓝 (η * Tm)) (𝓝 0) := fun i ↦
    sliding_ode_eq_zero_of_ae_hasDerivAt hη0 hp0 hp1 hTm
      (fun T hT ↦ (alg2_sliding_ac_and_ae_deriv hN hf hp0 hp1 hsol i hT).1)
      (fun T hT ↦ (alg2_sliding_ac_and_ae_deriv hN hf hp0 hp1 hsol i hT).2)
  exact ⟨fun i ↦ (hall i).1, fun i ↦ (hall i).2⟩

/-- On any undirected communication graph, antisymmetry of the `\mathrm{SGN}` selection and
`\mathrm{SIG}^{1-2p}` coupling yields `\sum_i g_i(x_i(t), t) = \sum_i s_i(t)` for all `t \ge 0`. -/
theorem alg2_sum_grad_eq_sum_sliding (hA : IsUndirectedConnectedWeight A)
    (hp0 : 0 < p) (hp1 : p < 1 / 2) (hsol : IsAlg2FilippovSol A g gt H η p Tm c μ x s) :
    ∀ t ≥ (0 : ℝ), ∑ i : Fin N, g i (x i t) t = ∑ i : Fin N, s i t := by
  obtain ⟨ξ, hξ_anti, hx_ac, hξ_int, hs_eq, _⟩ :=
    (isAlg2FilippovSol_def A g gt H η p Tm c μ x s) ▸ hsol
  have hsymm : A.IsSymm := (isUndirectedConnectedWeight_iff.mp hA).2.2.1
  intro t ht; set kc : ℝ := 2 * c / (p * (1 - η) * Tm)
  let F : Fin N → ℝ → Euc n := fun i τ ↦
    μ • (∑ j : Fin N, A i j • ξ i j τ) + kc • alg2SigCoupling A p (fun j ↦ x j τ) i
  have hsum_s : ∑ i : Fin N, s i t =
      (∑ i : Fin N, g i (x i t) t) + ∑ i : Fin N, ∫ τ in (0 : ℝ)..t, F i τ := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ hs_eq i t ht
  have hint_zero : ∑ i : Fin N, (∫ τ in (0 : ℝ)..t, F i τ) = 0 := by
    rcases ht.eq_or_lt with rfl | ht_pos
    · simp
    · have hF_int : ∀ i ∈ (Finset.univ : Finset (Fin N)),
          IntervalIntegrable (F i) volume 0 t := fun i _ ↦
        ((hξ_int i t ht_pos).smul μ).add ((continuousOn_alg2SigCoupling A hp0 hp1
          (fun j ↦ (hx_ac j t ht_pos).continuousOn) i).intervalIntegrable.smul kc)
      rw [intervalIntegral_sum_finset Finset.univ hF_int]
      have hzero_on : ∀ τ ∈ uIoc (0 : ℝ) t, ∑ i : Fin N, F i τ = 0 := fun τ hτ ↦ by
        have hτ0 : 0 ≤ τ := (uIoc_of_le ht_pos.le ▸ hτ).1.le
        dsimp only [F]; rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
        have h1 : ∑ i : Fin N, ∑ j : Fin N, A i j • ξ i j τ = 0 :=
          sum_odd_coupling_eq_zero fun i j ↦ by
            rw [hsymm.apply j i, (hξ_anti i j τ hτ0).2, smul_neg]
        have h2 : ∑ i : Fin N, alg2SigCoupling A p (fun j ↦ x j τ) i = 0 := by
          simp_rw [alg2SigCoupling_def]
          exact sum_odd_coupling_eq_zero fun i j ↦ by
            rw [hsymm.apply j i, norm_sub_rev (x j τ) (x i τ), ← neg_sub (x i τ) (x j τ),
              sigNorm_neg, smul_neg]
        rw [h1, h2, smul_zero, smul_zero, add_zero]
      rw [intervalIntegral.integral_congr_ae (Eventually.of_forall hzero_on),
        intervalIntegral.integral_zero]
  rw [hsum_s, hint_zero, add_zero]

/-- Zero-gradient-sum manifold invariance: `\sum_i g_i(x_i(t), t) = 0` for all `t \ge \eta T_m`. -/
theorem alg2_zero_gradient_sum (hN : 1 ≤ N) (hA : IsUndirectedConnectedWeight A)
    (hf : IsIdenticalHessianTimeVaryingCost f g gt H ψ Ψ ω) (hη0 : 0 < η) (hp0 : 0 < p)
    (hp1 : p < 1 / 2) (hTm : 0 < Tm) (hsol : IsAlg2FilippovSol A g gt H η p Tm c μ x s) :
    ∀ t ≥ η * Tm, ∑ i : Fin N, g i (x i t) t = 0 := by
  have hs0 := (alg2_sliding_eq_zero hN hf hη0 hp0 hp1 hTm hsol).1
  have hsum := alg2_sum_grad_eq_sum_sliding hA hp0 hp1 hsol
  intro t ht; rw [hsum t ((mul_pos hη0 hTm).le.trans ht)]
  exact Finset.sum_eq_zero fun i _ ↦ hs0 i t ht

end Step1SlidingManifold

/-! ### 3. Consensus Lyapunov Analysis and Repaired Predefined-Time Convergence (Step 2)
(`bare_jrnl_Final_Revised_SGN.tex`, L955–1009) -/

section Step2Convergence
local notation "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- Consensus disagreement Lyapunov function
`W(x) = \frac{1}{2} \sum_{i=1}^N ‖x_i - \frac{1}{N} \sum_{k=1}^N x_k‖^2`. -/
def alg2ConsensusLyapunov {N n : ℕ} (x : Fin N → Euc n) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin N, ‖x i - (N : ℝ)⁻¹ • ∑ k : Fin N, x k‖ ^ 2

/-- Defining formula for `alg2ConsensusLyapunov`. -/
theorem alg2ConsensusLyapunov_def {N n : ℕ} (x : Fin N → Euc n) : alg2ConsensusLyapunov x =
    (1 / 2 : ℝ) * ∑ i : Fin N, ‖x i - (N : ℝ)⁻¹ • ∑ k : Fin N, x k‖ ^ 2 := by rfl

private lemma minParam_pos {N : ℕ} (hN : 1 ≤ N) {ψ : Fin N → ℝ} (hψ : ∀ i : Fin N, 0 < ψ i) :
    0 < minParam ψ := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨j, hj⟩ := (Set.finite_range ψ).isClosed.csInf_mem (Set.range_nonempty ψ)
    (Set.finite_range ψ).bddBelow
  rw [minParam_def, ← hj]; exact hψ j

private lemma double_sum_eq_two_mul_undirected_edges {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : IsUndirectedConnectedWeight A) (Eset : Finset (Fin N × Fin N))
    (hE : ∀ e, e ∈ Eset ↔ e.1 < e.2 ∧ 0 < A e.1 e.2) {φ : Fin N → Fin N → ℝ}
    (hφ_symm : ∀ i j : Fin N, φ j i = φ i j) (hφ_zero : ∀ i j : Fin N, A i j = 0 → φ i j = 0) :
    ∑ i : Fin N, ∑ j : Fin N, φ i j = 2 * ∑ e ∈ Eset, φ e.1 e.2 := by
  classical
  obtain ⟨hdiag, hnn, hsymm, _⟩ := isUndirectedConnectedWeight_iff.mp hA
  let Eminus := Finset.univ.filter fun e : Fin N × Fin N ↦ e.2 < e.1 ∧ 0 < A e.1 e.2
  have hdisj : Disjoint Eset Eminus := Finset.disjoint_left.mpr fun e h1 h2 ↦
    lt_asymm ((hE e).mp h1).1 (Finset.mem_filter.mp h2).2.1
  have hall : ∑ i : Fin N, ∑ j : Fin N, φ i j = ∑ e ∈ Eset ∪ Eminus, φ e.1 e.2 := by
    rw [← Fintype.sum_prod_type (fun e : Fin N × Fin N ↦ φ e.1 e.2)]
    refine (Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_).symm
    simp only [Finset.mem_union, hE e, Finset.mem_filter, Finset.mem_univ, true_and, Eminus,
      not_or, not_and] at he
    refine hφ_zero e.1 e.2 (le_antisymm ?_ (hnn e.1 e.2))
    rcases lt_trichotomy e.1 e.2 with hlt | heq | hgt
    · exact le_of_not_gt (he.1 hlt)
    · rw [heq, hdiag e.2]
    · exact le_of_not_gt (he.2 hgt)
  have hswap : ∑ e ∈ Eminus, φ e.1 e.2 = ∑ e ∈ Eset, φ e.1 e.2 :=
    Finset.sum_bij (fun e _ ↦ (e.2, e.1))
      (fun e he ↦ (hE (e.2, e.1)).mpr ⟨(Finset.mem_filter.mp he).2.1,
        by dsimp only; rw [← hsymm.apply e.2 e.1]; exact (Finset.mem_filter.mp he).2.2⟩)
      (fun _ _ _ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
      (fun e he ↦ ⟨(e.2, e.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((hE e).mp he).1,
        by dsimp only; rw [← hsymm.apply e.2 e.1]; exact ((hE e).mp he).2⟩, rfl⟩)
      (fun e _ ↦ hφ_symm e.2 e.1)
  rw [hall, Finset.sum_union hdisj, hswap, two_mul]

private lemma alg2_finset_sum_ac {α E : Type*} [NormedAddCommGroup E]
    (s : Finset α) {f : α → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, AbsolutelyContinuousOnInterval (f i) a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ ∑ i ∈ s, f i t) a b := by
  induction s using Finset.cons_induction with
  | empty =>
    simpa using (LipschitzWith.const (0 : E)).lipschitzOnWith.absolutelyContinuousOnInterval
  | cons i s _ ih =>
    exact ((hf i (Finset.mem_cons_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))).congr fun _ _ ↦ by simp [Finset.sum_cons]

/-- Absolute continuity of `alg2ConsensusLyapunov` along AC agent trajectories. -/
theorem alg2ConsensusLyapunov_ac {N n : ℕ} {x : Fin N → ℝ → Euc n} {a b : ℝ} (hab : a ≤ b)
    (hx : ∀ i : Fin N, AbsolutelyContinuousOnInterval (x i) a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ alg2ConsensusLyapunov (fun i ↦ x i t)) a b := by
  have hxBar : AbsolutelyContinuousOnInterval (fun t ↦ (N : ℝ)⁻¹ • ∑ k : Fin N, x k t) a b :=
    (alg2_finset_sum_ac Finset.univ fun k _ ↦ hx k).const_smul (N : ℝ)⁻¹
  have hsq : ∀ i ∈ (Finset.univ : Finset (Fin N)), AbsolutelyContinuousOnInterval
      (fun t ↦ (1 / 2 : ℝ) * ‖x i t - (N : ℝ)⁻¹ • ∑ k : Fin N, x k t‖ ^ 2) a b := fun i _ ↦
    (ODE.isAbsolutelyContinuousOn_half_norm_sq hab
      (ODE.isAbsolutelyContinuousOn_of_absolutelyContinuousOnInterval hab
        ((hx i).sub hxBar))).absolutelyContinuousOnInterval hab
  exact (alg2_finset_sum_ac Finset.univ hsq).congr fun _ _ ↦ by
    simp [alg2ConsensusLyapunov_def, Finset.mul_sum]

/-- Pointwise derivative of `alg2ConsensusLyapunov` along differentiable agent trajectories. -/
theorem hasDerivAt_alg2ConsensusLyapunov {N n : ℕ} (hN : 1 ≤ N)
    {x : Fin N → ℝ → Euc n} {dx : Fin N → Euc n} {t : ℝ}
    (hdx : ∀ i : Fin N, HasDerivAt (x i) (dx i) t) :
    HasDerivAt (fun τ ↦ alg2ConsensusLyapunov (fun i ↦ x i τ))
      (∑ i : Fin N, ⟪x i t - (N : ℝ)⁻¹ • ∑ k : Fin N, x k t, dx i⟫) t := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let xBar : ℝ → Euc n := fun τ ↦ (N : ℝ)⁻¹ • ∑ k : Fin N, x k τ
  let xTilde : Fin N → ℝ → Euc n := fun i τ ↦ x i τ - xBar τ
  have hxTilde_sum : ∑ i : Fin N, xTilde i t = 0 := by
    simp only [xTilde, xBar, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hN_ne, one_smul,
      sub_self]
  have hxBar_d : HasDerivAt xBar ((N : ℝ)⁻¹ • ∑ k : Fin N, dx k) t :=
    (HasDerivAt.fun_sum fun k _ ↦ hdx k).const_smul (N : ℝ)⁻¹
  have hterm_d : ∀ i ∈ (Finset.univ : Finset (Fin N)), HasDerivAt
      (fun τ ↦ (1 / 2 : ℝ) * ‖xTilde i τ‖ ^ 2)
      ⟪xTilde i t, dx i - (N : ℝ)⁻¹ • ∑ k : Fin N, dx k⟫ t := fun i _ ↦ by
    have hti : HasDerivAt (xTilde i) (dx i - (N : ℝ)⁻¹ • ∑ k : Fin N, dx k) t :=
      (hdx i).sub hxBar_d
    rw [show (fun τ ↦ (1 / 2 : ℝ) * ‖xTilde i τ‖ ^ 2) =
      fun τ ↦ (1 / 2 : ℝ) * ⟪xTilde i τ, xTilde i τ⟫ from
        funext fun _ ↦ by rw [real_inner_self_eq_norm_sq]]
    exact ((hti.inner ℝ hti).const_mul (1 / 2 : ℝ)).congr_deriv
      (by rw [real_inner_comm _ (xTilde i t)]; ring)
  rw [show (fun τ ↦ alg2ConsensusLyapunov (fun i ↦ x i τ)) =
    fun τ ↦ ∑ i : Fin N, (1 / 2 : ℝ) * ‖xTilde i τ‖ ^ 2 from
      funext fun _ ↦ by simp [alg2ConsensusLyapunov_def, xTilde, xBar, Finset.mul_sum]]
  refine (HasDerivAt.fun_sum hterm_d).congr_deriv ?_
  simp only [inner_sub_right, Finset.sum_sub_distrib, ← sum_inner, hxTilde_sum, inner_zero_left,
    sub_zero, xTilde, xBar]

/-- Signum-coupling dominance over gradient time-drift under the sharp gain bound
`\mu \ge (N - 1) \omega_2 \bar{\Psi} / (a_{\min} \underline{\psi})`. -/
theorem alg2_sgn_drift_le_zero {N n : ℕ} (hN : 2 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsUndirectedConnectedWeight A)
    {invH : Euc n →L[ℝ] Euc n} {maxΨ minψ ω₂ μ : ℝ}
    (hmaxΨ : 0 < maxΨ) (hminψ : 0 < minψ) (hω₂ : 0 ≤ ω₂)
    (hinvH_norm : ∀ v : Euc n, ‖invH v‖ ≤ (1 / minψ) * ‖v‖)
    (hinvH_coerc : ∀ v : Euc n, (1 / maxΨ) * ‖v‖ ^ 2 ≤ ⟪v, invH v⟫)
    (hμ : ((N - 1 : ℕ) : ℝ) * ω₂ * maxΨ / (minPosWeight A * minψ) ≤ μ)
    (x : Fin N → Euc n) {ξ : Fin N → Fin N → Euc n}
    (hξ : ∀ i j : Fin N, ξ i j ∈ ODE.unitBallSgn (x i - x j) ∧ ξ j i = -ξ i j)
    {gt_vec : Fin N → Euc n} (hgt : ∀ i : Fin N, ‖gt_vec i‖ ≤ ω₂) :
    (-μ * ∑ i : Fin N, ∑ j : Fin N,
        ⟪x i - (N : ℝ)⁻¹ • ∑ k : Fin N, x k, invH (A i j • ξ i j)⟫) +
      (-∑ i : Fin N, ⟪x i - (N : ℝ)⁻¹ • ∑ k : Fin N, x k, invH (gt_vec i)⟫) ≤ 0 := by
  obtain ⟨_, hnn, hsymm, _⟩ := isUndirectedConnectedWeight_iff.mp hA
  have hamin_pos : 0 < minPosWeight A := minPosWeight_pos hN hA
  have hμ_nn : 0 ≤ μ := le_trans (by positivity) hμ
  let xTilde : Fin N → Euc n := fun i ↦ x i - (N : ℝ)⁻¹ • ∑ k : Fin N, x k
  have hsgn_symm := sum_inner_odd_coupling_eq_half xTilde (F := fun i j ↦ invH (A i j • ξ i j))
    fun i j ↦ by rw [hsymm.apply j i, (hξ i j).2, smul_neg, map_neg]
  have hsgn_lb : (1 / maxΨ) * ∑ i : Fin N, ∑ j : Fin N, A i j * ‖x i - x j‖ ≤
      ∑ i : Fin N, ∑ j : Fin N, ⟪xTilde i - xTilde j, invH (A i j • ξ i j)⟫ := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [sub_sub_sub_cancel_right, map_smul, real_inner_smul_right]
    have hcolin : (1 / maxΨ) * ‖x i - x j‖ ≤ ⟪x i - x j, invH (ξ i j)⟫ := by
      by_cases hij : x i - x j = 0
      · simp [hij]
      · have hmem := (hξ i j).1
        rw [ODE.unitBallSgn_of_ne_zero hij, mem_singleton_iff] at hmem
        rw [hmem, map_smul, real_inner_smul_right]
        have h1 := mul_le_mul_of_nonneg_left (hinvH_coerc (x i - x j))
          (inv_nonneg.mpr (norm_nonneg (x i - x j)))
        have hn0 : ‖x i - x j‖ ≠ 0 := norm_ne_zero_iff.mpr hij
        exact (by field_simp [hn0] : (1 / maxΨ) * ‖x i - x j‖ =
          ‖x i - x j‖⁻¹ * ((1 / maxΨ) * ‖x i - x j‖ ^ 2)).trans_le h1
    have hm := mul_le_mul_of_nonneg_left hcolin (hnn i j)
    linarith [show (1 / maxΨ) * (A i j * ‖x i - x j‖) = A i j * ((1 / maxΨ) * ‖x i - x j‖) by ring]
  have hgt_ub : -∑ i : Fin N, ⟪xTilde i, invH (gt_vec i)⟫ ≤
      (ω₂ / minψ) * ∑ i : Fin N, ‖xTilde i‖ := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 := (neg_le_abs _).trans (abs_real_inner_le_norm (xTilde i) (invH (gt_vec i)))
    have h2 : ‖invH (gt_vec i)‖ ≤ ω₂ / minψ := (hinvH_norm (gt_vec i)).trans
      ((mul_le_mul_of_nonneg_left (hgt i) (by positivity)).trans_eq (by ring))
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans_eq (mul_comm _ _))
  set D₁ : ℝ := ∑ i : Fin N, ∑ j : Fin N, A i j * ‖x i - x j‖
  have hD₁_nn : 0 ≤ D₁ := Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hnn i j) (norm_nonneg _)
  have htree : (ω₂ / minψ) * ∑ i : Fin N, ‖xTilde i‖ ≤
      ((ω₂ / minψ) * (((N - 1 : ℕ) : ℝ) / (2 * minPosWeight A))) * D₁ := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (sum_norm_centered_le_spanning_tree hN hA x)
      (div_nonneg hω₂ hminψ.le)
  have hcoeff : (ω₂ / minψ) * (((N - 1 : ℕ) : ℝ) / (2 * minPosWeight A)) ≤ μ / (2 * maxΨ) := by
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [(div_le_iff₀ (mul_pos hamin_pos hminψ)).mp hμ]
  have hd_le := hgt_ub.trans (htree.trans (mul_le_mul_of_nonneg_right hcoeff hD₁_nn))
  have hsgn_ub : -μ * ∑ i : Fin N, ∑ j : Fin N, ⟪xTilde i, invH (A i j • ξ i j)⟫ ≤
      -(μ / (2 * maxΨ)) * D₁ := by
    rw [hsgn_symm]
    have hm := mul_le_mul_of_nonneg_left hsgn_lb (mul_nonneg hμ_nn (by norm_num : (0 : ℝ) ≤ 1 / 2))
    linarith [show μ * (1 / 2) * ((1 / maxΨ) * D₁) = (μ / (2 * maxΨ)) * D₁ by ring,
      show μ * (1 / 2) * ∑ i : Fin N, ∑ j : Fin N, ⟪xTilde i - xTilde j, invH (A i j • ξ i j)⟫ =
        μ * ((1 / 2) * ∑ i : Fin N, ∑ j : Fin N, ⟪xTilde i - xTilde j, invH (A i j • ξ i j)⟫)
        by ring]
  exact (add_le_add hsgn_ub hd_le).trans_eq (by ring)

private lemma alg2_sig_dissipation_le {N n : ℕ} (hN : 2 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsUndirectedConnectedWeight A)
    {invH : Euc n →L[ℝ] Euc n} {maxΨ p T_c c : ℝ}
    (hmaxΨ : 0 < maxΨ) (hp0 : 0 < p) (hp1 : p < 1 / 2) (hTc : 0 < T_c)
    (hinvH_coerc : ∀ v : Euc n, (1 / maxΨ) * ‖v‖ ^ 2 ≤ ⟪v, invH v⟫)
    (hc : kappaFactor (undirectedEdgeCount A) p * (maxΨ / (4 * A.algebraicConnectivity)) ≤ c)
    {x : Fin N → Euc n} (hW_pos : 0 < alg2ConsensusLyapunov x) :
    -(2 * c / (p * T_c)) * ∑ i : Fin N,
        ⟪x i - (N : ℝ)⁻¹ • ∑ k : Fin N, x k, invH (alg2SigCoupling A p x i)⟫ ≤
      -(1 / T_c) * ODE.timeScalePsi
        (repairedExpPowTimeScale (undirectedEdgeCount A) (4 * A.algebraicConnectivity) p)
        (alg2ConsensusLyapunov x) := by
  classical
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  obtain ⟨_, hnn, hsymm, hconn⟩ := isUndirectedConnectedWeight_iff.mp hA
  have halg_pos : 0 < A.algebraicConnectivity :=
    hsymm.algebraicConnectivity_pos_of_connected hnn hconn
  have hc_pos : 0 < c := lt_of_lt_of_le
    (mul_pos (kappaFactor_pos _ hp0) (div_pos hmaxΨ (by positivity))) hc
  let xTilde : Fin N → Euc n := fun i ↦ x i - (N : ℝ)⁻¹ • ∑ k : Fin N, x k
  let u : Fin N → Fin N → ℝ := fun i j ↦ A i j * ‖x i - x j‖ ^ 2
  have hsig_symm : ∑ i : Fin N, ⟪xTilde i, invH (alg2SigCoupling A p x i)⟫ =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, Real.exp ((u i j) ^ p) * A i j ^ (1 - p) *
        ⟪x i - x j, invH (sigNorm (1 - 2 * p) (x i - x j))⟫ := by
    simp_rw [alg2SigCoupling_def, map_sum, inner_sum]
    rw [sum_inner_odd_coupling_eq_half xTilde fun i j ↦ by
      rw [hsymm.apply j i, norm_sub_rev (x j) (x i), ← neg_sub (x i) (x j), sigNorm_neg, smul_neg,
        map_neg]]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sub_sub_sub_cancel_right, map_smul, real_inner_smul_right]
  have hsig_coerc : (1 / maxΨ) * ∑ i : Fin N, ∑ j : Fin N,
        Real.exp ((u i j) ^ p) * (u i j) ^ (1 - p) ≤
      ∑ i : Fin N, ∑ j : Fin N, Real.exp ((u i j) ^ p) * A i j ^ (1 - p) *
        ⟪x i - x j, invH (sigNorm (1 - 2 * p) (x i - x j))⟫ := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    have hcolin : (1 / maxΨ) * ‖x i - x j‖ ^ (2 - 2 * p) ≤
        ⟪x i - x j, invH (sigNorm (1 - 2 * p) (x i - x j))⟫ := by
      by_cases hij : x i - x j = 0
      · simp [hij, Real.zero_rpow (by linarith : (2 - 2 * p) ≠ 0)]
      · have hn_pos : 0 < ‖x i - x j‖ := norm_pos_iff.mpr hij
        rw [sigNorm_eq_rpow_sub_one_smul _ hij, map_smul, real_inner_smul_right]
        have heq_pow : (1 / maxΨ) * ‖x i - x j‖ ^ (2 - 2 * p) =
            ‖x i - x j‖ ^ (1 - 2 * p - 1) * ((1 / maxΨ) * ‖x i - x j‖ ^ 2) := by
          rw [show ‖x i - x j‖ ^ (1 - 2 * p - 1) * ((1 / maxΨ) * ‖x i - x j‖ ^ 2) =
              (1 / maxΨ) * (‖x i - x j‖ ^ (1 - 2 * p - 1) * ‖x i - x j‖ ^ 2) by ring,
            ← Real.rpow_two ‖x i - x j‖, ← Real.rpow_add hn_pos]; congr 2; ring
        exact heq_pow.trans_le (mul_le_mul_of_nonneg_left (hinvH_coerc (x i - x j))
          (Real.rpow_nonneg hn_pos.le _))
    have hpow_u : A i j ^ (1 - p) * ‖x i - x j‖ ^ (2 - 2 * p) = (u i j) ^ (1 - p) := by
      dsimp only [u]; rw [Real.mul_rpow (hnn i j) (sq_nonneg _), ← Real.rpow_two ‖x i - x j‖,
        ← Real.rpow_mul (norm_nonneg _)]; congr 2; ring
    have hm := mul_le_mul_of_nonneg_left hcolin
      (mul_nonneg (Real.exp_pos ((u i j) ^ p)).le (Real.rpow_nonneg (hnn i j) (1 - p)))
    exact (by rw [← hpow_u]; ring : (1 / maxΨ) * (Real.exp ((u i j) ^ p) * (u i j) ^ (1 - p)) =
      Real.exp ((u i j) ^ p) * A i j ^ (1 - p) *
        ((1 / maxΨ) * ‖x i - x j‖ ^ (2 - 2 * p))).trans_le hm
  let Eset := Finset.univ.filter fun e : Fin N × Fin N ↦ e.1 < e.2 ∧ 0 < A e.1 e.2
  have hE_mem : ∀ e, e ∈ Eset ↔ e.1 < e.2 ∧ 0 < A e.1 e.2 := fun e ↦ by simp [Eset]
  have hcardE : Eset.card = undirectedEdgeCount A := (undirectedEdgeCount_def A).symm
  have hE_ge1 : 1 ≤ undirectedEdgeCount A := undirectedEdgeCount_pos hN hA
  have hE_nonempty : Eset.Nonempty := Finset.card_pos.mp (by rw [hcardE]; omega)
  have hu_symm : ∀ i j : Fin N, u j i = u i j := fun i j ↦ by
    dsimp only [u]; rw [hsymm.apply j i, norm_sub_rev]
  have hdbl_u : ∑ i : Fin N, ∑ j : Fin N, u i j = 2 * ∑ e ∈ Eset, u e.1 e.2 :=
    double_sum_eq_two_mul_undirected_edges hA Eset hE_mem hu_symm fun i j hij ↦ by simp [u, hij]
  have hdbl_exp : ∑ i : Fin N, ∑ j : Fin N, Real.exp ((u i j) ^ p) * (u i j) ^ (1 - p) =
      2 * ∑ e ∈ Eset, Real.exp ((u e.1 e.2) ^ p) * (u e.1 e.2) ^ (1 - p) :=
    double_sum_eq_two_mul_undirected_edges hA Eset hE_mem (fun i j ↦ by rw [hu_symm j i])
      fun i j hij ↦ by simp [u, hij, Real.zero_rpow (by linarith : (1 - p) ≠ 0)]
  set γ : ℝ := 4 * A.algebraicConnectivity; have hγ_pos : 0 < γ := by positivity
  set Wval : ℝ := alg2ConsensusLyapunov x; set S_edge : ℝ := ∑ e ∈ Eset, u e.1 e.2
  have hγW_le : (γ / 2) * Wval ≤ S_edge := by
    have hray := sum_weight_norm_sub_sq_ge_two_mul_algConn hnn x
    have hW2 : ∑ i : Fin N, ‖x i - (N : ℝ)⁻¹ • ∑ k : Fin N, x k‖ ^ 2 = 2 * Wval := by
      dsimp only [Wval]; rw [alg2ConsensusLyapunov_def]; ring
    rw [hW2] at hray
    change 2 * A.algebraicConnectivity * (2 * Wval) ≤ ∑ i : Fin N, ∑ j : Fin N, u i j at hray
    rw [hdbl_u] at hray; dsimp only [γ, S_edge] at hray ⊢; linarith
  have hseries := sum_exp_rpow_mul_rpow_ge Eset hE_nonempty (u := fun e ↦ u e.1 e.2)
    (fun e _ ↦ mul_nonneg (hnn e.1 e.2) (sq_nonneg ‖x e.1 - x e.2‖)) hp0 (by linarith)
  rw [hcardE] at hseries
  set Ereal : ℝ := (undirectedEdgeCount A : ℝ)
  have hE_pos : 0 < Ereal := Nat.cast_pos.mpr (by omega)
  have hγW_pos : 0 < (γ / 2) * Wval := mul_pos (half_pos hγ_pos) hW_pos
  set B : ℝ := Wval ^ (1 - p) * (1 + Ereal ^ p * (Real.exp ((γ * Wval / (2 * Ereal)) ^ p) - 1))
  have hge1 : 1 ≤ Real.exp ((γ * Wval / (2 * Ereal)) ^ p) :=
    Real.one_le_exp (Real.rpow_nonneg (by positivity) p)
  have hB_pos : 0 < B := mul_pos (Real.rpow_pos_of_pos hW_pos _)
    (by linarith [mul_nonneg (Real.rpow_nonneg hE_pos.le p) (sub_nonneg.mpr hge1)])
  have hmono : (γ / 2) ^ (1 - p) * B ≤
      S_edge ^ (1 - p) * (1 + Ereal ^ p * (Real.exp ((S_edge / Ereal) ^ p) - 1)) := by
    rw [show (γ / 2) ^ (1 - p) * B = ((γ / 2) * Wval) ^ (1 - p) *
        (1 + Ereal ^ p * (Real.exp ((γ * Wval / (2 * Ereal)) ^ p) - 1)) by
      dsimp only [B]; rw [Real.mul_rpow (half_pos hγ_pos).le hW_pos.le]; ring]
    have h1 := Real.rpow_le_rpow hγW_pos.le hγW_le (by linarith : 0 ≤ 1 - p)
    have hdiv_le : γ * Wval / (2 * Ereal) ≤ S_edge / Ereal := by
      rw [show γ * Wval / (2 * Ereal) = ((γ / 2) * Wval) / Ereal by ring]
      exact div_le_div_of_nonneg_right hγW_le hE_pos.le
    have h2 : 1 + Ereal ^ p * (Real.exp ((γ * Wval / (2 * Ereal)) ^ p) - 1) ≤
        1 + Ereal ^ p * (Real.exp ((S_edge / Ereal) ^ p) - 1) := by
      have hexp := Real.exp_le_exp.mpr (Real.rpow_le_rpow (by positivity) hdiv_le hp0.le)
      linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right hexp 1) (Real.rpow_nonneg hE_pos.le p)]
    have h2_nn : 0 ≤ 1 + Ereal ^ p * (Real.exp ((γ * Wval / (2 * Ereal)) ^ p) - 1) := by
      linarith [mul_nonneg (Real.rpow_nonneg hE_pos.le p) (sub_nonneg.mpr hge1)]
    exact mul_le_mul h1 h2 h2_nn (Real.rpow_nonneg (hγW_pos.le.trans hγW_le) _)
  have hinner_ge : (1 / maxΨ) * ((γ / 2) ^ (1 - p) * B) ≤
      ∑ i : Fin N, ⟪xTilde i, invH (alg2SigCoupling A p x i)⟫ := by
    rw [hsig_symm]
    have h1 : 2 * ((γ / 2) ^ (1 - p) * B) ≤
        ∑ i : Fin N, ∑ j : Fin N, Real.exp ((u i j) ^ p) * (u i j) ^ (1 - p) := by
      rw [hdbl_exp]; exact mul_le_mul_of_nonneg_left (hmono.trans hseries) zero_le_two
    have h2 := (mul_le_mul_of_nonneg_left h1 (one_div_nonneg.mpr hmaxΨ.le)).trans hsig_coerc
    linarith [mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hpsi_eq : (1 / T_c) * ODE.timeScalePsi
      (repairedExpPowTimeScale (undirectedEdgeCount A) γ p) Wval =
      (kappaFactor (undirectedEdgeCount A) p / (p * T_c * (γ / 2) ^ p)) * B := by
    rw [ODE.timeScalePsi_of_pos hW_pos, repairedExpPowTimeScale_def]
    have hk_ne := (kappaFactor_pos (undirectedEdgeCount A) hp0).ne'
    have hgp_ne := (Real.rpow_pos_of_pos (half_pos hγ_pos) p).ne'
    dsimp only [B, Ereal]; field_simp [hTc.ne', hk_ne, hp0.ne', hgp_ne, hB_pos.ne']
  have hcoeff_ge : kappaFactor (undirectedEdgeCount A) p / (p * T_c * (γ / 2) ^ p) ≤
      (2 * c / (p * T_c * maxΨ)) * (γ / 2) ^ (1 - p) := by
    have hc' : kappaFactor (undirectedEdgeCount A) p / (2 * (γ / 2)) ≤ c / maxΨ := by
      rw [show 2 * (γ / 2) = γ by ring, div_le_div_iff₀ hγ_pos hmaxΨ]
      linarith [(div_le_iff₀ hγ_pos).mp ((mul_div_assoc' _ _ _).symm.trans_le hc)]
    have hpow_id : (γ / 2) ^ (1 - p) / (γ / 2) = ((γ / 2) ^ p)⁻¹ := by
      nth_rw 2 [← Real.rpow_one (γ / 2)]
      rw [← Real.rpow_sub (half_pos hγ_pos), show (1 - p) - 1 = -p by ring,
        Real.rpow_neg (half_pos hγ_pos).le]
    calc kappaFactor (undirectedEdgeCount A) p / (p * T_c * (γ / 2) ^ p)
        = (2 / (p * T_c)) * (kappaFactor (undirectedEdgeCount A) p / (2 * (γ / 2))) *
            (γ / 2) ^ (1 - p) := by
          rw [show (2 / (p * T_c)) * (kappaFactor (undirectedEdgeCount A) p / (2 * (γ / 2))) *
            (γ / 2) ^ (1 - p) = (kappaFactor (undirectedEdgeCount A) p / (p * T_c)) *
              ((γ / 2) ^ (1 - p) / (γ / 2)) by ring, hpow_id]; ring
      _ ≤ (2 / (p * T_c)) * (c / maxΨ) * (γ / 2) ^ (1 - p) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc' (by positivity))
            (Real.rpow_nonneg (half_pos hγ_pos).le _)
      _ = (2 * c / (p * T_c * maxΨ)) * (γ / 2) ^ (1 - p) := by ring
  have hmul1 := mul_le_mul_of_nonneg_left hinner_ge (show 0 ≤ 2 * c / (p * T_c) by positivity)
  have hmul2 := mul_le_mul_of_nonneg_right hcoeff_ge hB_pos.le
  rw [neg_mul, neg_mul, hpsi_eq]
  have hrew : (2 * c / (p * T_c)) * ((1 / maxΨ) * ((γ / 2) ^ (1 - p) * B)) =
      (2 * c / (p * T_c * maxΨ)) * (γ / 2) ^ (1 - p) * B := by ring
  exact neg_le_neg (hmul2.trans (hrew.symm.trans_le hmul1))

private lemma step2_core_convergence {N n : ℕ} (hN : 2 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : IsUndirectedConnectedWeight A)
    {f : Fin N → Euc n → ℝ → ℝ} {g gt : Fin N → Euc n → ℝ → Euc n}
    {H : ℝ → Euc n →L[ℝ] Euc n} {ψ Ψ : Fin N → ℝ} {ω ω₂ : ℝ}
    {xStar : ℝ → Euc n} {η p Tm c μ : ℝ} {x s : Fin N → ℝ → Euc n}
    (hf : IsIdenticalHessianTimeVaryingCost f g gt H ψ Ψ ω) (hω₂ : 0 ≤ ω₂)
    (hgt_norm : ∀ t ≥ (0 : ℝ), ∀ i : Fin N, ∀ z : Euc n, ‖gt i z t‖ ≤ ω₂)
    (hopt : IsGlobalOptTimeVarying f xStar)
    (hη0 : 0 < η) (hη1 : η < 1) (hp0 : 0 < p) (hp1 : p < 1 / 2) (hTm : 0 < Tm)
    (hc : kappaFactor (undirectedEdgeCount A) p * (maxParam Ψ / (4 * A.algebraicConnectivity)) ≤ c)
    (hμ : ((N - 1 : ℕ) : ℝ) * ω₂ * maxParam Ψ / (minPosWeight A * minParam ψ) ≤ μ)
    (hsol : IsAlg2FilippovSol A g gt H η p Tm c μ x s) :
    (∀ i : Fin N, ∀ t ≥ Tm, x i t = xStar t) ∧ AchievesPredefinedTimeOpt x xStar Tm := by
  have : NeZero N := ⟨by omega⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  obtain ⟨_, hnn, hsymm, hconn⟩ := isUndirectedConnectedWeight_iff.mp hA
  have hpos := (isIdenticalHessianTimeVaryingCost_iff.mp hf).2.1
  let i₀ : Fin N := ⟨0, by omega⟩
  have halg_pos : 0 < A.algebraicConnectivity :=
    hsymm.algebraicConnectivity_pos_of_connected hnn hconn
  have hmaxΨ_pos : 0 < maxParam Ψ := lt_of_lt_of_le (hpos i₀).2 (le_maxParam Ψ i₀)
  have hminψ_pos : 0 < minParam ψ := minParam_pos (by omega) fun j ↦ (hpos j).1
  set t₀ : ℝ := η * Tm; set T_c : ℝ := (1 - η) * Tm
  have ht₀_pos : 0 < t₀ := mul_pos hη0 hTm; have hTc_pos : 0 < T_c := mul_pos (sub_pos.mpr hη1) hTm
  have hs0 := (alg2_sliding_eq_zero (by omega) hf hη0 hp0 hp1 hTm hsol).1
  have hzgs := alg2_zero_gradient_sum (by omega) hA hf hη0 hp0 hp1 hTm hsol
  obtain ⟨ξ, hξ, hx_ac, _, _, hode⟩ := (isAlg2FilippovSol_def A g gt H η p Tm c μ x s) ▸ hsol
  let W : ℝ → ℝ := fun t ↦ alg2ConsensusLyapunov (fun i ↦ x i t)
  have hW_ac : ∀ T > t₀, AbsolutelyContinuousOnInterval W t₀ T := fun T hT ↦
    alg2ConsensusLyapunov_ac hT.le fun i ↦ (hx_ac i T (ht₀_pos.trans hT)).mono <| by
      rw [uIcc_of_le hT.le, uIcc_of_le (ht₀_pos.trans hT).le]; exact Icc_subset_Icc_left ht₀_pos.le
  have hW_deriv : ∀ T > t₀, ∀ᵐ t ∂(volume.restrict (Ioc t₀ T)), 0 < W t → deriv W t ≤
      -(1 / T_c) * ODE.timeScalePsi
        (repairedExpPowTimeScale (undirectedEdgeCount A) (4 * A.algebraicConnectivity) p)
        (W t) := fun T hT ↦ by
    have hT0 : 0 < T := ht₀_pos.trans hT
    have hae_dx : ∀ᵐ t ∂(volume.restrict (Ioc t₀ T)),
        ∀ i : Fin N, HasDerivAt (x i) (deriv (x i) t) t := by
      rw [ae_all_iff]; intro i
      obtain ⟨vx, hvx_int, hvx_rep⟩ :=
        ODE.isAbsolutelyContinuousOn_of_absolutelyContinuousOnInterval hT0.le (hx_ac i T hT0)
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        ((Ioc_subset_Ioc_left ht₀_pos.le).trans Ioc_subset_Icc_self)
        (ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT0.le hvx_int hvx_rep)] with t hdx
      rwa [hdx.deriv]
    have hae_ode : ∀ᵐ t ∂(volume.restrict (Ioc t₀ T)), ∀ i : Fin N, H t (deriv (x i) t) =
        -(algSlidingTerm η p Tm (s i t) +
          (2 * c / (p * (1 - η) * Tm)) • alg2SigCoupling A p (fun j ↦ x j t) i +
          μ • (∑ j : Fin N, A i j • ξ i j t) + gt i (x i t) t) :=
      ae_all_iff.mpr fun i ↦
        ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_left ht₀_pos.le) (hode i T hT0)
    filter_upwards [hae_dx, hae_ode, ae_restrict_mem measurableSet_Ioc] with
      t hdx hode_t ht_mem hWt_pos
    have ht_ge_t0 : t₀ ≤ t := ht_mem.1.le; have ht_nn : 0 ≤ t := ht₀_pos.le.trans ht_ge_t0
    rw [(hasDerivAt_alg2ConsensusLyapunov (by omega) hdx).deriv]
    have hsc0 := isStronglyConvexSmoothCost_of_timeVarying hf ht_nn i₀
    let invH : Euc n →L[ℝ] Euc n := (hessianEquiv hsc0 0).symm.toContinuousLinearMap
    have hinvH_H : ∀ v : Euc n, invH (H t v) = v := fun v ↦ by
      rw [← ((isIdenticalHessianTimeVaryingCost_iff.mp hf).2.2 t ht_nn i₀).2.2.2.1 0,
        ← hessianEquiv_apply hsc0 0 v]; exact (hessianEquiv hsc0 0).symm_apply_apply v
    have hinvH_norm : ∀ v : Euc n, ‖invH v‖ ≤ (1 / minParam ψ) * ‖v‖ := fun v ↦
      (hessianEquiv_symm_norm_le hsc0 0 v).trans
        (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hminψ_pos (minParam_le ψ i₀))
          (norm_nonneg v))
    have hinvH_coerc : ∀ v : Euc n, (1 / maxParam Ψ) * ‖v‖ ^ 2 ≤ ⟪v, invH v⟫ := fun v ↦
      (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (hpos i₀).2 (le_maxParam Ψ i₀))
        (sq_nonneg ‖v‖)).trans (hessianEquiv_symm_inner_ge hsc0 0 v)
    have hdx_eq : ∀ i : Fin N, deriv (x i) t =
        -(invH ((2 * c / (p * T_c)) • alg2SigCoupling A p (fun j ↦ x j t) i) +
          invH (μ • ∑ j : Fin N, A i j • ξ i j t) + invH (gt i (x i t) t)) := fun i ↦ by
      have h1 := congrArg invH (hode_t i)
      rwa [hinvH_H, hs0 i t ht_ge_t0, algSlidingTerm_zero, zero_add,
        show p * (1 - η) * Tm = p * T_c by dsimp only [T_c]; ring, map_neg, map_add, map_add] at h1
    have hsplit : ∑ i : Fin N, ⟪x i t - (N : ℝ)⁻¹ • ∑ k : Fin N, x k t, deriv (x i) t⟫ =
        (-(2 * c / (p * T_c)) * ∑ i : Fin N, ⟪x i t - (N : ℝ)⁻¹ • ∑ k : Fin N, x k t,
            invH (alg2SigCoupling A p (fun j ↦ x j t) i)⟫) +
        ((-μ * ∑ i : Fin N, ∑ j : Fin N,
            ⟪x i t - (N : ℝ)⁻¹ • ∑ k : Fin N, x k t, invH (A i j • ξ i j t)⟫) +
          (-∑ i : Fin N, ⟪x i t - (N : ℝ)⁻¹ • ∑ k : Fin N, x k t, invH (gt i (x i t) t)⟫)) := by
      trans ∑ i : Fin N, (-((2 * c / (p * T_c)) * ⟪x i t - (N : ℝ)⁻¹ • ∑ k : Fin N, x k t,
            invH (alg2SigCoupling A p (fun j ↦ x j t) i)⟫) +
          (-(μ * ∑ j : Fin N, ⟪x i t - (N : ℝ)⁻¹ • ∑ k : Fin N, x k t, invH (A i j • ξ i j t)⟫) +
            -⟪x i t - (N : ℝ)⁻¹ • ∑ k : Fin N, x k t, invH (gt i (x i t) t)⟫))
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hdx_eq i, map_smul, map_smul, map_sum, inner_neg_right, inner_add_right,
          inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_sum]; ring
      · simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
    rw [hsplit]
    exact add_le_of_le_of_nonpos
      (alg2_sig_dissipation_le hN hA hmaxΨ_pos hp0 hp1 hTc_pos hinvH_coerc hc hWt_pos)
      (alg2_sgn_drift_le_zero hN hA hmaxΨ_pos hminψ_pos hω₂ hinvH_norm hinvH_coerc hμ
        (fun i ↦ x i t) (fun i j ↦ hξ i j t ht_nn) (fun i ↦ hgt_norm t ht_nn i (x i t)))
  have hW_zero : ∀ t ≥ Tm, W t = 0 := fun t ht ↦
    (predefinedTime_scalar_decay_of_ac
      (isTimeScaleFunc_repairedExpPow (undirectedEdgeCount_pos hN hA) (by positivity) hp0) hTc_pos
      hW_ac (fun _ _ ↦ mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      hW_deriv).2.2 t (by dsimp only [t₀, T_c]; linarith)
  have hx_eq_opt : ∀ i : Fin N, ∀ t ≥ Tm, x i t = xStar t := fun i t ht ↦ by
    have hWt0 := hW_zero t ht
    simp only [W, alg2ConsensusLyapunov_def, mul_eq_zero, one_div, inv_eq_zero,
      OfNat.ofNat_ne_zero, false_or] at hWt0
    let xBar_t : Euc n := (N : ℝ)⁻¹ • ∑ k : Fin N, x k t
    have hall_eq : ∀ j : Fin N, x j t = xBar_t := fun j ↦
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hWt0 j (Finset.mem_univ j))))
    have ht_ge_t0 : t ≥ t₀ := by dsimp only [t₀]; nlinarith
    have ht_nn : 0 ≤ t := ht₀_pos.le.trans ht_ge_t0
    have hgrad_bar : ∑ j : Fin N, g j xBar_t t = 0 :=
      (hzgs t ht_ge_t0) ▸ Finset.sum_congr rfl fun j _ ↦ by rw [hall_eq j]
    have hmin_bar : IsMinOn (fun w ↦ ∑ j : Fin N, f j w t) univ xBar_t :=
      isGlobalOptTimeInvariant_def (fun j w ↦ f j w t) xBar_t ▸
        (isGlobalOptTimeInvariant_iff_sum_grad_eq_zero (by omega)
          (fun j ↦ isStronglyConvexSmoothCost_of_timeVarying hf ht_nn j) xBar_t).mpr hgrad_bar
    obtain ⟨_, _, hz_uniq⟩ := (existsUnique_timeVaryingMinimizer (by omega) hf).1 t ht_nn
    rw [hall_eq i, hz_uniq xBar_t hmin_bar,
      ← hz_uniq (xStar t) ((isGlobalOptTimeVarying_def f xStar ▸ hopt) t ht_nn)]
  refine ⟨hx_eq_opt, achievesPredefinedTimeOpt_iff.mpr fun i ↦ ⟨?_, fun t ht ↦ ?_⟩⟩
  · have hT1 : 0 < Tm + 1 := by linarith
    have hx_cont_on := (hx_ac i (Tm + 1) hT1).continuousOn
    rw [uIcc_of_le hT1.le] at hx_cont_on
    have hx_cat := hx_cont_on.continuousAt (Icc_mem_nhds hTm (by linarith))
    have hstar_cat :=
      (continuousOn_globalOptTimeVarying (by omega) hf hopt).2.continuousAt (Ici_mem_nhds hTm)
    simpa only [Pi.sub_apply, hx_eq_opt i Tm le_rfl, sub_self, norm_zero] using
      ((hx_cat.sub hstar_cat).norm).tendsto
  · rw [hx_eq_opt i t ht.le, sub_self, norm_zero]

section MainTheorems
variable {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {f : Fin N → Euc n → ℝ → ℝ}
  {g gt : Fin N → Euc n → ℝ → Euc n} {H : ℝ → Euc n →L[ℝ] Euc n} {ψ Ψ : Fin N → ℝ}
  {ω : ℝ} {xStar : ℝ → Euc n} {η p Tm c μ : ℝ} {x s : Fin N → ℝ → Euc n}

/-- Sharp repaired predefined-time convergence of the time-varying distributed dynamics for
Filippov trajectories: under undirected connected communication, identical spatial Hessians,
`\ell_\infty` gradient-drift bound `\omega`, consensus gain
`c \ge \kappa(E, p) \bar{\Psi} / (4 \lambda_2)`, and sliding gain
`\mu \ge (N - 1) \sqrt{n} \omega \bar{\Psi} / (\underline{a} \underline{\psi})`, every agent
reaches `x^*(t)` by `T_m` and tracks `x^*(t)` identically for all `t \ge T_m`. -/
theorem theorem_PT_Algorithm_time_varying_filippov_repaired (hN : 2 ≤ N)
    (hA : IsUndirectedConnectedWeight A) (hf : IsIdenticalHessianTimeVaryingCost f g gt H ψ Ψ ω)
    (hopt : IsGlobalOptTimeVarying f xStar) (hη0 : 0 < η) (hη1 : η < 1) (hp0 : 0 < p)
    (hp1 : p < 1 / 2) (hTm : 0 < Tm)
    (hc : kappaFactor (undirectedEdgeCount A) p * (maxParam Ψ / (4 * A.algebraicConnectivity)) ≤ c)
    (hμ : ((N - 1 : ℕ) : ℝ) * Real.sqrt n * ω * maxParam Ψ / (minPosWeight A * minParam ψ) ≤ μ)
    (hsol : IsAlg2FilippovSol A g gt H η p Tm c μ x s) :
    (∀ i : Fin N, ∀ t ≥ Tm, x i t = xStar t) ∧ AchievesPredefinedTimeOpt x xStar Tm := by
  obtain ⟨hω, _, hcost⟩ := isIdenticalHessianTimeVaryingCost_iff.mp hf
  exact step2_core_convergence hN hA hf (by positivity)
    (fun t ht i z ↦ norm_le_sqrt_mul_linf _ hω ((hcost t ht i).2.2.2.2.2 z))
    hopt hη0 hη1 hp0 hp1 hTm hc (by rwa [mul_assoc ((N - 1 : ℕ) : ℝ)] at hμ) hsol

/-- Classical-solution corollary of `theorem_PT_Algorithm_time_varying_filippov_repaired`. -/
theorem theorem_PT_Algorithm_time_varying_classical_repaired (hN : 2 ≤ N)
    (hA : IsUndirectedConnectedWeight A) (hf : IsIdenticalHessianTimeVaryingCost f g gt H ψ Ψ ω)
    (hopt : IsGlobalOptTimeVarying f xStar) (hη0 : 0 < η) (hη1 : η < 1) (hp0 : 0 < p)
    (hp1 : p < 1 / 2) (hTm : 0 < Tm)
    (hc : kappaFactor (undirectedEdgeCount A) p * (maxParam Ψ / (4 * A.algebraicConnectivity)) ≤ c)
    (hμ : ((N - 1 : ℕ) : ℝ) * Real.sqrt n * ω * maxParam Ψ / (minPosWeight A * minParam ψ) ≤ μ)
    (hsol : IsAlg2ClassicalSol A g gt H η p Tm c μ x s) :
    (∀ i : Fin N, ∀ t ≥ Tm, x i t = xStar t) ∧ AchievesPredefinedTimeOpt x xStar Tm :=
  theorem_PT_Algorithm_time_varying_filippov_repaired hN hA hf hopt hη0 hη1 hp0 hp1 hTm hc hμ
    (hsol.toFilippov hf hp0 hp1)

/-- Repaired predefined-time convergence under the `2 N \sqrt{n}`-scaled sliding gain
`\mu \ge 2 N \sqrt{n} \omega \bar{\Psi} / (\underline{a} \underline{\psi})`. -/
theorem theorem_PT_Algorithm_time_varying_paper_scaled_gain (hN : 2 ≤ N)
    (hA : IsUndirectedConnectedWeight A) (hf : IsIdenticalHessianTimeVaryingCost f g gt H ψ Ψ ω)
    (hopt : IsGlobalOptTimeVarying f xStar) (hη0 : 0 < η) (hη1 : η < 1) (hp0 : 0 < p)
    (hp1 : p < 1 / 2) (hTm : 0 < Tm)
    (hc : kappaFactor (undirectedEdgeCount A) p * (maxParam Ψ / (4 * A.algebraicConnectivity)) ≤ c)
    (hμ : 2 * (N : ℝ) * Real.sqrt n * ω * maxParam Ψ / (minPosWeight A * minParam ψ) ≤ μ)
    (hsol : IsAlg2FilippovSol A g gt H η p Tm c μ x s) :
    (∀ i : Fin N, ∀ t ≥ Tm, x i t = xStar t) ∧ AchievesPredefinedTimeOpt x xStar Tm := by
  obtain ⟨hω, hpos, _⟩ := isIdenticalHessianTimeVaryingCost_iff.mp hf
  have hmaxΨ_nn : 0 ≤ maxParam Ψ := (hpos ⟨0, by omega⟩).2.le.trans (le_maxParam Ψ _)
  have hminψ_pos : 0 < minParam ψ := minParam_pos (by omega) fun j ↦ (hpos j).1
  have hN_le : ((N - 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
    linarith [show ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) by exact_mod_cast Nat.sub_le N 1,
      Nat.cast_nonneg (α := ℝ) N]
  exact theorem_PT_Algorithm_time_varying_filippov_repaired hN hA hf hopt hη0 hη1 hp0 hp1 hTm hc
    (le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hN_le (Real.sqrt_nonneg n)) hω) hmaxΨ_nn)
      (mul_pos (minPosWeight_pos hN hA) hminψ_pos).le) hμ) hsol

/-- Euclidean-norm (`\ell_2`) time-varying cost regularity with `‖gt_i(z, t)‖ \le \omega`. -/
def IsIdenticalHessianTimeVaryingCostL2 {N n : ℕ} (f : Fin N → Euc n → ℝ → ℝ)
    (g gt : Fin N → Euc n → ℝ → Euc n) (H : ℝ → Euc n →L[ℝ] Euc n) (ψ Ψ : Fin N → ℝ) (ω : ℝ) :
    Prop :=
  0 ≤ ω ∧ (∀ i : Fin N, 0 < ψ i ∧ 0 < Ψ i) ∧ ∀ t ≥ (0 : ℝ), ∀ i : Fin N,
    ContDiff ℝ 2 (fun z ↦ f i z t) ∧ StrongConvexOn Set.univ (ψ i) (fun z ↦ f i z t) ∧
    TauCeti.HasLipschitzGrad (Ψ i) (fun z ↦ f i z t) (fun z ↦ g i z t) ∧
    (∀ z : Euc n, fderiv ℝ (fun w ↦ g i w t) z = H t) ∧
    (∀ z : Euc n, HasDerivAt (fun τ ↦ g i z τ) (gt i z t) t) ∧ ∀ z : Euc n, ‖gt i z t‖ ≤ ω

/-- Defining condition of `IsIdenticalHessianTimeVaryingCostL2`. -/
theorem isIdenticalHessianTimeVaryingCostL2_def (f : Fin N → Euc n → ℝ → ℝ)
    (g gt : Fin N → Euc n → ℝ → Euc n) (H : ℝ → Euc n →L[ℝ] Euc n) (ψ Ψ : Fin N → ℝ) (ω : ℝ) :
    IsIdenticalHessianTimeVaryingCostL2 f g gt H ψ Ψ ω =
      (0 ≤ ω ∧ (∀ i : Fin N, 0 < ψ i ∧ 0 < Ψ i) ∧ ∀ t ≥ (0 : ℝ), ∀ i : Fin N,
        ContDiff ℝ 2 (fun z ↦ f i z t) ∧ StrongConvexOn Set.univ (ψ i) (fun z ↦ f i z t) ∧
        TauCeti.HasLipschitzGrad (Ψ i) (fun z ↦ f i z t) (fun z ↦ g i z t) ∧
        (∀ z : Euc n, fderiv ℝ (fun w ↦ g i w t) z = H t) ∧
        (∀ z : Euc n, HasDerivAt (fun τ ↦ g i z τ) (gt i z t) t) ∧
        ∀ z : Euc n, ‖gt i z t‖ ≤ ω) := by rfl

/-- Characterization of `IsIdenticalHessianTimeVaryingCostL2`. -/
@[simp] theorem isIdenticalHessianTimeVaryingCostL2_iff :
    IsIdenticalHessianTimeVaryingCostL2 f g gt H ψ Ψ ω ↔
      0 ≤ ω ∧ (∀ i : Fin N, 0 < ψ i ∧ 0 < Ψ i) ∧ ∀ t ≥ (0 : ℝ), ∀ i : Fin N,
        ContDiff ℝ 2 (fun z ↦ f i z t) ∧ StrongConvexOn Set.univ (ψ i) (fun z ↦ f i z t) ∧
        TauCeti.HasLipschitzGrad (Ψ i) (fun z ↦ f i z t) (fun z ↦ g i z t) ∧
        (∀ z : Euc n, fderiv ℝ (fun w ↦ g i w t) z = H t) ∧
        (∀ z : Euc n, HasDerivAt (fun τ ↦ g i z τ) (gt i z t) t) ∧
        ∀ z : Euc n, ‖gt i z t‖ ≤ ω := by exact Iff.rfl

/-- Every `\ell_2`-bounded identical-Hessian cost satisfies `IsIdenticalHessianTimeVaryingCost`. -/
theorem IsIdenticalHessianTimeVaryingCostL2.toLinf
    (hf : IsIdenticalHessianTimeVaryingCostL2 f g gt H ψ Ψ ω) :
    IsIdenticalHessianTimeVaryingCost f g gt H ψ Ψ ω := by
  obtain ⟨hω, hpos, hcost⟩ := isIdenticalHessianTimeVaryingCostL2_iff.mp hf
  refine isIdenticalHessianTimeVaryingCost_iff.mpr ⟨hω, hpos, fun t ht i ↦ ?_⟩
  obtain ⟨hf2, hconv, hlip, hfd, hdt, hnorm⟩ := hcost t ht i
  exact ⟨hf2, hconv, hlip, hfd, hdt, fun z k ↦ (show |gt i z t k| ≤ ‖gt i z t‖ by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (gt i z t) k).trans (hnorm z)⟩

/-- Dimension-free predefined-time convergence under `IsIdenticalHessianTimeVaryingCostL2`:
when `‖\partial_t \nabla f_i(z, t)‖ \le \omega`, the sliding gain threshold
`\mu \ge (N - 1) \omega \bar{\Psi} / (\underline{a} \underline{\psi})` needs no `\sqrt{n}` term. -/
theorem theorem_PT_Algorithm_time_varying_l2_repaired (hN : 2 ≤ N)
    (hA : IsUndirectedConnectedWeight A) (hf : IsIdenticalHessianTimeVaryingCostL2 f g gt H ψ Ψ ω)
    (hopt : IsGlobalOptTimeVarying f xStar) (hη0 : 0 < η) (hη1 : η < 1) (hp0 : 0 < p)
    (hp1 : p < 1 / 2) (hTm : 0 < Tm)
    (hc : kappaFactor (undirectedEdgeCount A) p * (maxParam Ψ / (4 * A.algebraicConnectivity)) ≤ c)
    (hμ : ((N - 1 : ℕ) : ℝ) * ω * maxParam Ψ / (minPosWeight A * minParam ψ) ≤ μ)
    (hsol : IsAlg2FilippovSol A g gt H η p Tm c μ x s) :
    (∀ i : Fin N, ∀ t ≥ Tm, x i t = xStar t) ∧ AchievesPredefinedTimeOpt x xStar Tm := by
  obtain ⟨hω, _, hcost⟩ := isIdenticalHessianTimeVaryingCostL2_iff.mp hf
  exact step2_core_convergence hN hA hf.toLinf hω (fun t ht i z ↦ (hcost t ht i).2.2.2.2.2 z)
    hopt hη0 hη1 hp0 hp1 hTm hc hμ hsol

end MainTheorems
end Step2Convergence


end Papers.arxiv_2412_16163
