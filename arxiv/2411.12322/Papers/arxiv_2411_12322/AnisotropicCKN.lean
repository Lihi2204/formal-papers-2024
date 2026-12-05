module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xia Huang, Dong Ye, "On Sharp Anisotropic
   Hardy Inequalities", arXiv:2411.12322, https://arxiv.org/abs/2411.12322, DOI:
   https://doi.org/10.1093/imrn/rnaf110. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_12322.AnisotropicCalculus
public import Papers.arxiv_2411_12322.OptimalParameters

import PaperLib.MeasureTheory.Integral.CylindricalSpherical
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Calculus.Gradient

/-!
# Anisotropic $L^p$-Caffarelli–Kohn–Nirenberg Inequalities

This module formalizes the anisotropic $L^p$-Caffarelli–Kohn–Nirenberg inequalities of Theorem 1.3
(including the general-$k$ extension in Section 5 and the `eLpNorm` formulation `\label{speCKN}`)
and Remark 4.1 on `C_c^1(ℝⁿ \ {0})` (both integral and `eLpNorm` forms) from Xia Huang and
Dong Ye, *On sharp anisotropic Hardy inequalities* (`arXiv:2411.12322`, IMRN 2025,
DOI `10.1093/imrn/rnaf110`). Sharpness for Theorem 1.3 is proved in
`Papers/arxiv_2411_12322/AnisotropicCKNOptimality.lean` and sharpness for both regimes of
Remark 4.1 is proved in `Papers/arxiv_2411_12322/AnisotropicDFLLOptimality.lean`.

## Main declarations

* `anisotropic_ckn_inequality_general`, `anisotropic_ckn_inequality`, `anisotropic_ckn_eLpNorm`:
  anisotropic $L^p$-Caffarelli–Kohn–Nirenberg inequalities (Theorem 1.3 part 1,
  and the general-$k$ extension in Section 5).
* `remark_4_1_dfll_inequality`, `remark_4_1_dfll_eLpNorm`: anisotropic Do–Flynn–Lam–Lu
  $L^p$-CKN inequality on `C_c^1(ℝⁿ \ {0})` (Remark 4.1 part 1, integral and `eLpNorm` forms).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2411_12322

/-! ### 1. Divergence–Hölder Engine and Regularized Weight Convergence -/

section DivergenceHolderEngine

/-- Abstract divergence–Hölder inequality on an open set `Ω ⊆ ℝⁿ`: if `G` is `C¹` on `Ω` with
`‖G x‖ ≤ A x * B x ^ (p - 1)` for continuous nonnegative weights `A, B` on `Ω`, then every
`u ∈ C_c¹(Ω)` satisfies
`(1 / p) * |∫_Ω |u|^p div G| ≤ (∫_Ω A^p ‖∇u‖^p)^{1/p} (∫_Ω B^p |u|^p)^{(p-1)/p}`. -/
private lemma abs_setIntegral_euclideanDiv_ckn_le {n : ℕ} {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hG : ContDiffOn ℝ 1 G Ω)
    {A B : EuclideanSpace ℝ (Fin n) → ℝ} (hA_cont : ContinuousOn A Ω) (hB_cont : ContinuousOn B Ω)
    (hA_nn : ∀ x ∈ Ω, 0 ≤ A x) (hB_nn : ∀ x ∈ Ω, 0 ≤ B x)
    (hG_le : ∀ x ∈ Ω, ‖G x‖ ≤ A x * B x ^ (p - 1))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u)
    (hsub : tsupport u ⊆ Ω) :
    (1 / p) * |∫ x in Ω, |u x| ^ p * euclideanDiv G x| ≤
      (∫ x in Ω, A x ^ p * ‖gradient u x‖ ^ p) ^ (1 / p) *
        (∫ x in Ω, B x ^ p * |u x| ^ p) ^ ((p - 1) / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq_conj : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp
  have h1q : 1 / (p / (p - 1)) = (p - 1) / p := by field_simp [hp0.ne', hp1.ne']
  have hup_supp : HasCompactSupport (fun x ↦ |u x| ^ p) :=
    hsupp.comp_left (g := fun t : ℝ ↦ |t| ^ p) (by simp [Real.zero_rpow hp0.ne'])
  have hup_sub : tsupport (fun x ↦ |u x| ^ p) ⊆ Ω :=
    (tsupport_comp_subset (g := fun t : ℝ ↦ |t| ^ p) (by simp [Real.zero_rpow hp0.ne']) u).trans
      hsub
  have hibp := setIntegral_euclideanDiv_mul_eq_neg_setIntegral_inner_gradient (μ := volume)
    hΩ hG (contDiff_abs_rpow_comp hp hu) hup_supp hup_sub
  let f₁ : EuclideanSpace ℝ (Fin n) → ℝ := Ω.indicator (fun x ↦ A x * ‖gradient u x‖)
  let f₂ : EuclideanSpace ℝ (Fin n) → ℝ := Ω.indicator (fun x ↦ (B x * |u x|) ^ (p - 1))
  have hcont_ind : ∀ {h : EuclideanSpace ℝ (Fin n) → ℝ}, ContinuousOn h Ω →
      (∀ x, x ∉ tsupport u → h x = 0) → Continuous (Ω.indicator h) := by
    intro h hh h0
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ Ω
    · exact (hh.continuousAt (hΩ.mem_nhds hx)).congr
        (Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy ↦ (Set.indicator_of_mem hy h).symm)
    · have hnot : x ∉ tsupport u := fun hm ↦ hx (hsub hm)
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [(isClosed_tsupport u).isOpen_compl.mem_nhds hnot] with y hy
      by_cases hyΩ : y ∈ Ω
      · rw [Set.indicator_of_mem hyΩ, h0 y hy]
      · rw [Set.indicator_of_notMem hyΩ]
  have hf₁_cont : Continuous f₁ :=
    hcont_ind (hA_cont.mul (hu.continuous_gradient one_ne_zero).continuousOn.norm) fun x hx ↦ by
      have hg0 : gradient u x = 0 := by rw [gradient, fderiv_of_notMem_tsupport ℝ hx]; simp
      simp [hg0]
  have hf₂_cont : Continuous f₂ :=
    hcont_ind ((hB_cont.mul hu.continuous.abs.continuousOn).rpow_const fun _ _ ↦ Or.inr hp1.le)
      fun x hx ↦ by rw [image_eq_zero_of_notMem_tsupport hx]; simp [Real.zero_rpow hp1.ne']
  have hf₁_supp : HasCompactSupport f₁ :=
    hsupp.mono_of_forall_gradient fun x _ hg ↦ by
      by_cases hx : x ∈ Ω <;> simp [f₁, hx, hg]
  have hf₂_supp : HasCompactSupport f₂ :=
    hsupp.mono fun x hx ↦ by
      simp only [f₂, Function.mem_support, ne_eq] at hx ⊢
      intro hux; apply hx
      by_cases hxΩ : x ∈ Ω <;> simp [hxΩ, hux, Real.zero_rpow hp1.ne']
  have hinner_cont : Continuous (Ω.indicator (fun x ↦ |⟪gradient (fun y ↦ |u y| ^ p) x, G x⟫_ℝ|)) :=
    hcont_ind (((contDiff_abs_rpow_comp hp hu).continuous_gradient one_ne_zero).continuousOn.inner
      hG.continuousOn).abs fun x hx ↦ by
        have hnot : x ∉ tsupport (fun y ↦ |u y| ^ p) := fun hm ↦
          hx (tsupport_comp_subset (g := fun t : ℝ ↦ |t| ^ p)
            (by simp [Real.zero_rpow hp0.ne']) u hm)
        have hg0 : gradient (fun y ↦ |u y| ^ p) x = 0 := by
          rw [gradient, fderiv_of_notMem_tsupport ℝ hnot]; simp
        simp [hg0]
  have hinner_supp : HasCompactSupport
      (Ω.indicator (fun x ↦ |⟪gradient (fun y ↦ |u y| ^ p) x, G x⟫_ℝ|)) :=
    hup_supp.mono_of_forall_gradient fun x _ hg ↦ by
      by_cases hx : x ∈ Ω
      · simp only [Set.indicator_of_mem hx, hg, inner_zero_left, abs_zero]
      · simp [Set.indicator_of_notMem hx]
  have hint_abs : Integrable (Ω.indicator (fun x ↦ |⟪gradient (fun y ↦ |u y| ^ p) x, G x⟫_ℝ|)) :=
    hinner_cont.integrable_of_hasCompactSupport hinner_supp
  have hint_rhs : Integrable (fun x ↦ p * (f₁ x * f₂ x)) :=
    (continuous_const.mul (hf₁_cont.mul hf₂_cont)).integrable_of_hasCompactSupport
      (hf₁_supp.mul_right.mul_left)
  have hpt : ∫ x, Ω.indicator (fun x ↦ |⟪gradient (fun y ↦ |u y| ^ p) x, G x⟫_ℝ|) x ≤
      ∫ x, p * (f₁ x * f₂ x) := by
    refine integral_mono hint_abs hint_rhs fun x ↦ ?_
    by_cases hx : x ∈ Ω
    · simp only [Set.indicator_of_mem hx, f₁, f₂]
      rw [(hasGradientAt_abs_rpow hp (hu.differentiable one_ne_zero x)).gradient]
      by_cases hux : u x = 0
      · rw [hux, mul_zero, zero_smul, inner_zero_left, abs_zero, mul_zero,
          Real.zero_rpow hp1.ne', mul_zero, mul_zero]
      · have habs : 0 < |u x| := abs_pos.mpr hux
        have hpow_u : |u x| ^ (p - 2) * |u x| = |u x| ^ (p - 1) := by
          rw [← Real.rpow_add_one habs.ne']; congr 1; ring
        rw [real_inner_smul_left, abs_mul, abs_mul, abs_mul, abs_of_pos hp0,
          abs_of_nonneg (Real.rpow_nonneg habs.le _)]
        calc p * |u x| ^ (p - 2) * |u x| * |⟪gradient u x, G x⟫_ℝ|
            ≤ p * |u x| ^ (p - 2) * |u x| * (‖gradient u x‖ * ‖G x‖) := by
              gcongr; exact abs_real_inner_le_norm _ _
          _ ≤ p * |u x| ^ (p - 2) * |u x| * (‖gradient u x‖ * (A x * B x ^ (p - 1))) := by
              gcongr; exact hG_le x hx
          _ = p * ((A x * ‖gradient u x‖) * (B x ^ (p - 1) * (|u x| ^ (p - 2) * |u x|))) := by ring
          _ = p * ((A x * ‖gradient u x‖) * (B x * |u x|) ^ (p - 1)) := by
              rw [hpow_u, Real.mul_rpow (hB_nn x hx) habs.le]
    · simp [Set.indicator_of_notMem hx, f₁, f₂]
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) hq_conj
    (Filter.Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ Ω
      · simp only [f₁, Set.indicator_of_mem hx]; exact mul_nonneg (hA_nn x hx) (norm_nonneg _)
      · simp [f₁, Set.indicator_of_notMem hx])
    (Filter.Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ Ω
      · simp only [f₂, Set.indicator_of_mem hx]
        exact Real.rpow_nonneg (mul_nonneg (hB_nn x hx) (abs_nonneg _)) _
      · simp [f₂, Set.indicator_of_notMem hx])
    (hf₁_cont.memLp_of_hasCompactSupport hf₁_supp)
    (hf₂_cont.memLp_of_hasCompactSupport hf₂_supp)
  have hf₁_eq : ∫ x, f₁ x ^ p = ∫ x in Ω, A x ^ p * ‖gradient u x‖ ^ p := by
    rw [← integral_indicator hΩ.measurableSet]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Ω
    · simp only [f₁, Set.indicator_of_mem hx]
      exact Real.mul_rpow (hA_nn x hx) (norm_nonneg _)
    · simp [f₁, Set.indicator_of_notMem hx, Real.zero_rpow hp0.ne']
  have hf₂_eq : ∫ x, f₂ x ^ (p / (p - 1)) = ∫ x in Ω, B x ^ p * |u x| ^ p := by
    rw [← integral_indicator hΩ.measurableSet]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Ω
    · simp only [f₂, Set.indicator_of_mem hx]
      rw [← Real.rpow_mul (mul_nonneg (hB_nn x hx) (abs_nonneg _)), mul_div_cancel₀ p hp1.ne']
      exact Real.mul_rpow (hB_nn x hx) (abs_nonneg _)
    · simp [f₂, Set.indicator_of_notMem hx, Real.zero_rpow (div_ne_zero hp0.ne' hp1.ne')]
  rw [hf₁_eq, hf₂_eq, h1q] at hholder
  rw [hibp, abs_neg]
  have habs_int : |∫ x in Ω, ⟪gradient (fun y ↦ |u y| ^ p) x, G x⟫_ℝ| ≤
      ∫ x, Ω.indicator (fun x ↦ |⟪gradient (fun y ↦ |u y| ^ p) x, G x⟫_ℝ|) x := by
    rw [integral_indicator hΩ.measurableSet]
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (μ := volume.restrict Ω)
        (fun x ↦ ⟪gradient (fun y ↦ |u y| ^ p) x, G x⟫_ℝ)
  have hmul : |∫ x in Ω, ⟪gradient (fun y ↦ |u y| ^ p) x, G x⟫_ℝ| ≤
      p * ((∫ x in Ω, A x ^ p * ‖gradient u x‖ ^ p) ^ (1 / p) *
        (∫ x in Ω, B x ^ p * |u x| ^ p) ^ ((p - 1) / p)) := by
    calc |∫ x in Ω, ⟪gradient (fun y ↦ |u y| ^ p) x, G x⟫_ℝ|
        ≤ ∫ x, Ω.indicator (fun x ↦ |⟪gradient (fun y ↦ |u y| ^ p) x, G x⟫_ℝ|) x := habs_int
      _ ≤ ∫ x, p * (f₁ x * f₂ x) := hpt
      _ = p * ∫ x, f₁ x * f₂ x := integral_const_mul p _
      _ ≤ _ := mul_le_mul_of_nonneg_left hholder hp0.le
  calc (1 / p) * |∫ x in Ω, ⟪gradient (fun y ↦ |u y| ^ p) x, G x⟫_ℝ|
      ≤ (1 / p) * (p * _) := mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = _ := by field_simp [hp0.ne']

private lemma tendsto_regNormProjSub_rpow {n k : ℕ} {a : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : projSub n k x ≠ 0) :
    Tendsto (fun ε : ℝ ↦ regNormProjSub n k ε x ^ a) (𝓝[>] 0) (𝓝 (‖projSub n k x‖ ^ a)) := by
  have hbase : Tendsto (fun ε : ℝ ↦ Real.sqrt (‖projSub n k x‖ ^ 2 + ε ^ 2))
      (𝓝[>] 0) (𝓝 ‖projSub n k x‖) := by
    have hsq : Tendsto (fun ε : ℝ ↦ ‖projSub n k x‖ ^ 2 + ε ^ 2)
        (𝓝[>] 0) (𝓝 (‖projSub n k x‖ ^ 2 + (0 : ℝ) ^ 2)) :=
      tendsto_const_nhds.add ((continuous_pow 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
  exact hbase.rpow_const (Or.inl (norm_pos_iff.mpr hx).ne')

private lemma tendsto_regNorm_rpow {n : ℕ} {b : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    Tendsto (fun ε : ℝ ↦ regNorm n ε x ^ b) (𝓝[>] 0) (𝓝 (‖x‖ ^ b)) := by
  have hbase : Tendsto (fun ε : ℝ ↦ Real.sqrt (‖x‖ ^ 2 + ε ^ 2)) (𝓝[>] 0) (𝓝 ‖x‖) := by
    have hsq : Tendsto (fun ε : ℝ ↦ ‖x‖ ^ 2 + ε ^ 2)
        (𝓝[>] 0) (𝓝 (‖x‖ ^ 2 + (0 : ℝ) ^ 2)) :=
      tendsto_const_nhds.add ((continuous_pow 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
  exact hbase.rpow_const (Or.inl (norm_pos_iff.mpr hx).ne')

private lemma tendsto_sq_div_sq_add_sq {r : ℝ} (hr : 0 < r) :
    Tendsto (fun ε : ℝ ↦ r ^ 2 / (r ^ 2 + ε ^ 2)) (𝓝[>] 0) (𝓝 1) := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hden : Tendsto (fun ε : ℝ ↦ r ^ 2 + ε ^ 2) (𝓝[>] 0) (𝓝 (r ^ 2)) := by
    have h0 : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ 2)) :=
      ((continuous_pow 2 : Continuous fun ε : ℝ ↦ ε ^ 2).continuousAt
        (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := r ^ 2)).add h0
  have hdiv : Tendsto (fun ε : ℝ ↦ r ^ 2 / (r ^ 2 + ε ^ 2)) (𝓝[>] 0) (𝓝 (r ^ 2 / r ^ 2)) :=
    (tendsto_const_nhds (x := r ^ 2)).div hden hr2.ne'
  rwa [div_self hr2.ne'] at hdiv

private lemma abs_sq_div_sq_add_sq_le_one {r ε : ℝ} (hε : 0 < ε) :
    |r ^ 2 / (r ^ 2 + ε ^ 2)| ≤ 1 := by
  have hden : 0 < r ^ 2 + ε ^ 2 := by positivity
  rw [abs_of_nonneg (div_nonneg (sq_nonneg r) hden.le)]
  exact (div_le_one hden).mpr (by linarith [sq_nonneg ε])

/-- Dominated-convergence limit as `ε → 0⁺` for globally smooth regularized anisotropic weights
multiplied by a uniformly bounded varying prefactor `c ε` and a compactly supported continuous
function `g`. -/
private lemma tendsto_integral_regWeight_mul {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {a b C : ℝ} (ha : -(k : ℝ) < a) (hab : -(n : ℝ) < a + b) (hC : 0 ≤ C)
    {c : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {c₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hc_cont : ∀ ε ∈ Ioc (0 : ℝ) 1, Continuous (c ε))
    (hc_bound : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x, |c ε x| ≤ C)
    (hc_lim : ∀ x, projSub n k x ≠ 0 → Tendsto (fun ε ↦ c ε x) (𝓝[>] 0) (𝓝 (c₀ x)))
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
    Tendsto
      (fun ε : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin n),
        c ε x * (regNormProjSub n k ε x ^ a * regNorm n ε x ^ b) * g x)
      (𝓝[>] 0)
      (𝓝 (∫ x : EuclideanSpace ℝ (Fin n),
        c₀ x * (‖projSub n k x‖ ^ a * ‖x‖ ^ b) * g x)) := by
  obtain ⟨R₀, hR₀⟩ := hg_supp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  set R : ℝ := max 1 (R₀ + 1)
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨M₀, hM₀⟩ := hg_supp.exists_bound_of_continuous hg_cont
  set M : ℝ := max 0 M₀
  have hM : 0 ≤ M := le_max_left _ _
  obtain ⟨dom, hdom_int, hdom_le⟩ := exists_integrable_dominator_regWeight hk1 hkn ha hab hR
  have hbound_int : Integrable ((Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator
      (fun x ↦ C * M * dom x)) :=
    (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr (hdom_int.const_mul (C * M))
  have hae : ∀ᵐ x : EuclideanSpace ℝ (Fin n), projSub n k x ≠ 0 := by
    rw [ae_iff]; simpa using volume_projSub_eq_zero hk1 hkn.le
  refine tendsto_integral_filter_of_dominated_convergence
    ((Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator (fun x ↦ C * M * dom x))
    ?_ ?_ hbound_int ?_
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
    exact (((hc_cont ε hε).mul
      ((contDiff_regNormProjSub_rpow hε.1 a (m := 0)).continuous.mul
        (contDiff_regNorm_rpow hε.1 b (m := 0)).continuous)).mul hg_cont).aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε
    filter_upwards [hae] with x hx0
    by_cases hxB : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R
    · have hw_nn : 0 ≤ regNormProjSub n k ε x ^ a * regNorm n ε x ^ b :=
        mul_nonneg (Real.rpow_nonneg (regNormProjSub_pos hε.1 x).le _)
          (Real.rpow_nonneg (regNorm_pos hε.1 x).le _)
      rw [Set.indicator_of_mem hxB, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hw_nn]
      have hgx : |g x| ≤ M := (Real.norm_eq_abs _).symm.trans_le ((hM₀ x).trans (le_max_right _ _))
      calc |c ε x| * (regNormProjSub n k ε x ^ a * regNorm n ε x ^ b) * |g x|
          = (|c ε x| * |g x|) * (regNormProjSub n k ε x ^ a * regNorm n ε x ^ b) := by ring
        _ ≤ (C * M) * dom x :=
            mul_le_mul (mul_le_mul (hc_bound ε hε x) hgx (abs_nonneg _) hC)
              (hdom_le ε hε x hxB hx0) hw_nn (mul_nonneg hC hM)
    · have hg0 : g x = 0 := by
        by_contra hne
        have hmem := hR₀ (subset_tsupport g hne)
        rw [Metric.mem_closedBall] at hmem
        exact hxB (Metric.mem_ball.mpr (lt_of_le_of_lt hmem
          (lt_of_lt_of_le (lt_add_one R₀) (le_max_right _ _))))
      rw [Set.indicator_of_notMem hxB, hg0, mul_zero, norm_zero]
  · filter_upwards [hae] with x hx0
    exact ((hc_lim x hx0).mul ((tendsto_regNormProjSub_rpow hx0).mul
      (tendsto_regNorm_rpow (ne_zero_of_mem_anisotropicOpen hx0)))).mul tendsto_const_nhds

end DivergenceHolderEngine

/-! ### 2. Theorem 1.3 Part 1: Anisotropic $L^p$-CKN Inequality -/

section CKNInequality

/-- Equality-case anisotropic $L^p$-CKN inequality for general splitting `1 ≤ k < n`. -/
private lemma anisotropic_ckn_inequality_eq {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {p α' β μ γ₁' γ₂ γ₃ : ℝ} (hp : 1 < p)
    (hα' : 0 < (k : ℝ) + p * α') (hβ : 0 < (k : ℝ) + p * β) (hμ : 0 < (k : ℝ) + p * μ)
    (hsum1 : -(n : ℝ) < p * (α' + γ₁')) (hsum2 : -(n : ℝ) < p * (μ + γ₂))
    (hsum3 : -(n : ℝ) < p * (β + γ₃))
    (hα'p : α' * p = β * (p - 1) + μ) (hγ₁'p : γ₁' * p = γ₃ * (p - 1) + γ₂ - 1)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u) :
    (((n : ℝ) + p * (α' + γ₁')) / p) *
        (∫ x, ‖x‖ ^ (p * γ₁') * ‖projSub n k x‖ ^ (p * α') * |u x| ^ p) ≤
      (∫ x, ‖x‖ ^ (p * γ₂) * ‖projSub n k x‖ ^ (p * μ) * ‖gradient u x‖ ^ p) ^ (1 / p) *
        (∫ x, ‖x‖ ^ (p * γ₃) * ‖projSub n k x‖ ^ (p * β) * |u x| ^ p) ^ ((p - 1) / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hup_cont : Continuous (fun x ↦ |u x| ^ p) := (contDiff_abs_rpow_comp hp hu).continuous
  have hup_supp : HasCompactSupport (fun x ↦ |u x| ^ p) :=
    hsupp.comp_left (g := fun t : ℝ ↦ |t| ^ p) (by simp [Real.zero_rpow hp0.ne'])
  have hgp_cont : Continuous (fun x ↦ ‖gradient u x‖ ^ p) :=
    (hu.continuous_gradient one_ne_zero).norm.rpow_const fun _ ↦ Or.inr hp0.le
  have hgp_supp : HasCompactSupport (fun x ↦ ‖gradient u x‖ ^ p) :=
    hsupp.mono_of_forall_gradient fun _ _ hg ↦ by simp [hg, Real.zero_rpow hp0.ne']
  let c : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun ε x ↦
    (n : ℝ) + (p * α') * (‖projSub n k x‖ ^ 2 / (‖projSub n k x‖ ^ 2 + ε ^ 2)) +
      (p * γ₁') * (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2))
  have hstep : ∀ ε ∈ Ioc (0 : ℝ) 1,
      (1 / p) * (∫ x, c ε x *
          (regNormProjSub n k ε x ^ (p * α') * regNorm n ε x ^ (p * γ₁')) * |u x| ^ p) ≤
        (∫ x, (1 : ℝ) * (regNormProjSub n k ε x ^ (p * μ) * regNorm n ε x ^ (p * γ₂)) *
            ‖gradient u x‖ ^ p) ^ (1 / p) *
          (∫ x, (1 : ℝ) * (regNormProjSub n k ε x ^ (p * β) * regNorm n ε x ^ (p * γ₃)) *
            |u x| ^ p) ^ ((p - 1) / p) := by
    intro ε hε
    let G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦
      (regNormProjSub n k ε y ^ (p * α') * regNorm n ε y ^ (p * γ₁')) • y
    let A : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
      regNormProjSub n k ε y ^ μ * regNorm n ε y ^ γ₂
    let B : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
      regNormProjSub n k ε y ^ β * regNorm n ε y ^ γ₃
    have hckn := abs_setIntegral_euclideanDiv_ckn_le hp isOpen_univ
      (G := G)
      (((contDiff_regNormProjSub_rpow hε.1 (p * α')).mul
        (contDiff_regNorm_rpow hε.1 (p * γ₁'))).smul contDiff_id).contDiffOn
      (A := A) (B := B)
      ((contDiff_regNormProjSub_rpow hε.1 μ (m := 0)).continuous.mul
        (contDiff_regNorm_rpow hε.1 γ₂ (m := 0)).continuous).continuousOn
      ((contDiff_regNormProjSub_rpow hε.1 β (m := 0)).continuous.mul
        (contDiff_regNorm_rpow hε.1 γ₃ (m := 0)).continuous).continuousOn
      (fun x _ ↦ mul_nonneg (Real.rpow_nonneg (regNormProjSub_pos hε.1 x).le _)
        (Real.rpow_nonneg (regNorm_pos hε.1 x).le _))
      (fun x _ ↦ mul_nonneg (Real.rpow_nonneg (regNormProjSub_pos hε.1 x).le _)
        (Real.rpow_nonneg (regNorm_pos hε.1 x).le _))
      (fun x _ ↦ by
        have hs : 0 < regNormProjSub n k ε x := regNormProjSub_pos hε.1 x
        have hr : 0 < regNorm n ε x := regNorm_pos hε.1 x
        have hs_sp : regNormProjSub n k ε x ^ (p * α') =
            regNormProjSub n k ε x ^ μ * (regNormProjSub n k ε x ^ β) ^ (p - 1) := by
          rw [← Real.rpow_mul hs.le, ← Real.rpow_add hs]; congr 1; linarith
        have hr_sp : regNorm n ε x ^ (p * γ₁' + 1) =
            regNorm n ε x ^ γ₂ * (regNorm n ε x ^ γ₃) ^ (p - 1) := by
          rw [← Real.rpow_mul hr.le, ← Real.rpow_add hr]; congr 1; linarith
        dsimp only [G, A, B]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos (Real.rpow_pos_of_pos hs _)
          (Real.rpow_pos_of_pos hr _)), Real.mul_rpow (Real.rpow_nonneg hs.le _)
          (Real.rpow_nonneg hr.le _)]
        calc regNormProjSub n k ε x ^ (p * α') * regNorm n ε x ^ (p * γ₁') * ‖x‖
            ≤ regNormProjSub n k ε x ^ (p * α') * (regNorm n ε x ^ (p * γ₁') * regNorm n ε x) := by
              rw [mul_assoc]; gcongr; exact norm_le_regNorm n ε x
          _ = regNormProjSub n k ε x ^ (p * α') * regNorm n ε x ^ (p * γ₁' + 1) := by
              rw [Real.rpow_add_one hr.ne']
          _ = _ := by rw [hs_sp, hr_sp]; ring)
      hu hsupp (subset_univ _)
    simp only [Measure.restrict_univ] at hckn
    have hL : ∫ x, c ε x * (regNormProjSub n k ε x ^ (p * α') * regNorm n ε x ^ (p * γ₁')) *
          |u x| ^ p = ∫ x, |u x| ^ p * euclideanDiv G x :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        dsimp only [c, G]; rw [euclideanDiv_regWeight_id_smul hε.1 (p * α') (p * γ₁') x]; ring)
    have hR1 : ∫ x, A x ^ p * ‖gradient u x‖ ^ p =
        ∫ x, (1 : ℝ) * (regNormProjSub n k ε x ^ (p * μ) * regNorm n ε x ^ (p * γ₂)) *
          ‖gradient u x‖ ^ p :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        have hs := (regNormProjSub_pos (n := n) (k := k) hε.1 x).le
        have hr := (regNorm_pos (n := n) hε.1 x).le
        dsimp only [A]; rw [one_mul, Real.mul_rpow (Real.rpow_nonneg hs _) (Real.rpow_nonneg hr _),
          ← Real.rpow_mul hs, ← Real.rpow_mul hr, mul_comm μ p, mul_comm γ₂ p])
    have hR2 : ∫ x, B x ^ p * |u x| ^ p =
        ∫ x, (1 : ℝ) * (regNormProjSub n k ε x ^ (p * β) * regNorm n ε x ^ (p * γ₃)) *
          |u x| ^ p :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        have hs := (regNormProjSub_pos (n := n) (k := k) hε.1 x).le
        have hr := (regNorm_pos (n := n) hε.1 x).le
        dsimp only [B]; rw [one_mul, Real.mul_rpow (Real.rpow_nonneg hs _) (Real.rpow_nonneg hr _),
          ← Real.rpow_mul hs, ← Real.rpow_mul hr, mul_comm β p, mul_comm γ₃ p])
    rw [hL]
    calc (1 / p) * ∫ x, |u x| ^ p * euclideanDiv G x
        ≤ (1 / p) * |∫ x, |u x| ^ p * euclideanDiv G x| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      _ ≤ _ := by rw [← hR1, ← hR2]; exact hckn
  have hlhs_lim : Tendsto
      (fun ε : ℝ ↦ (1 / p) * ∫ x, c ε x *
        (regNormProjSub n k ε x ^ (p * α') * regNorm n ε x ^ (p * γ₁')) * |u x| ^ p)
      (𝓝[>] 0)
      (𝓝 ((1 / p) * ∫ x, ((n : ℝ) + p * (α' + γ₁')) *
        (‖projSub n k x‖ ^ (p * α') * ‖x‖ ^ (p * γ₁')) * |u x| ^ p)) := by
    refine (tendsto_integral_regWeight_mul hk1 hkn (a := p * α') (b := p * γ₁')
      (C := (n : ℝ) + |p * α'| + |p * γ₁'|) (by linarith) (by linarith) (by positivity)
      (c := c) (c₀ := fun _ ↦ (n : ℝ) + p * (α' + γ₁')) ?_ ?_ ?_ hup_cont hup_supp).const_mul _
    · intro ε hε
      refine (continuous_const.add (continuous_const.mul
        (((continuous_norm.comp (projSub n k).continuous).pow 2).div
          (((continuous_norm.comp (projSub n k).continuous).pow 2).add continuous_const)
          fun _ ↦ (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε.1)).ne'))).add
        (continuous_const.mul ((continuous_norm.pow 2).div
          ((continuous_norm.pow 2).add continuous_const)
          fun _ ↦ (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε.1)).ne'))
    · intro ε hε x
      have hq1 := abs_sq_div_sq_add_sq_le_one (r := ‖projSub n k x‖) hε.1
      have hq2 := abs_sq_div_sq_add_sq_le_one (r := ‖x‖) hε.1
      dsimp only [c]
      have h1 := abs_add_le ((n : ℝ) + p * α' * (‖projSub n k x‖ ^ 2 /
        (‖projSub n k x‖ ^ 2 + ε ^ 2))) (p * γ₁' * (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)))
      have h2 := abs_add_le (n : ℝ)
        (p * α' * (‖projSub n k x‖ ^ 2 / (‖projSub n k x‖ ^ 2 + ε ^ 2)))
      have hna : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
      rw [hna, abs_mul] at h2
      rw [abs_mul] at h1
      nlinarith [abs_nonneg (p * α'), abs_nonneg (p * γ₁')]
    · intro x hx0
      have hlim := ((tendsto_const_nhds (x := (n : ℝ))).add ((tendsto_sq_div_sq_add_sq
        (norm_pos_iff.mpr hx0)).const_mul (p * α'))).add
        ((tendsto_sq_div_sq_add_sq (norm_pos_of_projSub_ne_zero hx0)).const_mul (p * γ₁'))
      convert hlim using 2; ring
  have hrhs1_lim := tendsto_integral_regWeight_mul hk1 hkn (a := p * μ) (b := p * γ₂)
    (c := fun _ _ ↦ (1 : ℝ)) (c₀ := fun _ ↦ (1 : ℝ))
    (by linarith) (by linarith) zero_le_one
    (fun _ _ ↦ continuous_const) (fun _ _ _ ↦ by norm_num) (fun _ _ ↦ tendsto_const_nhds)
    hgp_cont hgp_supp
  have hrhs2_lim := tendsto_integral_regWeight_mul hk1 hkn (a := p * β) (b := p * γ₃)
    (c := fun _ _ ↦ (1 : ℝ)) (c₀ := fun _ ↦ (1 : ℝ))
    (by linarith) (by linarith) zero_le_one
    (fun _ _ ↦ continuous_const) (fun _ _ _ ↦ by norm_num) (fun _ _ ↦ tendsto_const_nhds)
    hup_cont hup_supp
  have hrhs_lim := (hrhs1_lim.rpow_const (p := 1 / p) (Or.inr (by positivity))).mul
    (hrhs2_lim.rpow_const (p := (p - 1) / p) (Or.inr (by positivity)))
  have hle := le_of_tendsto_of_tendsto hlhs_lim hrhs_lim
    (Filter.eventually_of_mem (Ioc_mem_nhdsGT zero_lt_one) hstep)
  have hL_eq : (1 / p) * ∫ x, ((n : ℝ) + p * (α' + γ₁')) *
        (‖projSub n k x‖ ^ (p * α') * ‖x‖ ^ (p * γ₁')) * |u x| ^ p =
      (((n : ℝ) + p * (α' + γ₁')) / p) *
        ∫ x, ‖x‖ ^ (p * γ₁') * ‖projSub n k x‖ ^ (p * α') * |u x| ^ p := by
    rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ ((n : ℝ) + p * (α' + γ₁')) *
          (‖projSub n k x‖ ^ (p * α') * ‖x‖ ^ (p * γ₁')) * |u x| ^ p) =
        fun x ↦ ((n : ℝ) + p * (α' + γ₁')) *
          (‖x‖ ^ (p * γ₁') * ‖projSub n k x‖ ^ (p * α') * |u x| ^ p) by ext x; ring,
      integral_const_mul]; ring
  have hR1_eq : (∫ x, (1 : ℝ) * (‖projSub n k x‖ ^ (p * μ) * ‖x‖ ^ (p * γ₂)) *
        ‖gradient u x‖ ^ p) =
      ∫ x, ‖x‖ ^ (p * γ₂) * ‖projSub n k x‖ ^ (p * μ) * ‖gradient u x‖ ^ p :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  have hR2_eq : (∫ x, (1 : ℝ) * (‖projSub n k x‖ ^ (p * β) * ‖x‖ ^ (p * γ₃)) * |u x| ^ p) =
      ∫ x, ‖x‖ ^ (p * γ₃) * ‖projSub n k x‖ ^ (p * β) * |u x| ^ p :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  rw [hL_eq, hR1_eq, hR2_eq] at hle
  exact hle

/-- General-codimension anisotropic $L^p$-Caffarelli–Kohn–Nirenberg inequality for `1 ≤ k < n`
and `1 < p` on `C_c^1(ℝⁿ)`. -/
theorem anisotropic_ckn_inequality_general {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {p α β μ γ₁ γ₂ γ₃ : ℝ} (hp : 1 < p)
    (hαβμ : -(k : ℝ) / p < min α (min β μ))
    (hsum : -(n : ℝ) / p < min (α + γ₁) (min (μ + γ₂) (β + γ₃)))
    (hscale : α + γ₁ = (μ + γ₂ - 1) / p + (p - 1) * (β + γ₃) / p)
    (hineq : γ₁ ≤ (γ₂ - 1) / p + (p - 1) * γ₃ / p)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u) :
    (((n : ℝ) + p * (α + γ₁)) / p) *
        (∫ x, ‖x‖ ^ (p * γ₁) * ‖projSub n k x‖ ^ (p * α) * |u x| ^ p) ≤
      (∫ x, ‖x‖ ^ (p * γ₂) * ‖projSub n k x‖ ^ (p * μ) * ‖gradient u x‖ ^ p) ^ (1 / p) *
        (∫ x, ‖x‖ ^ (p * γ₃) * ‖projSub n k x‖ ^ (p * β) * |u x| ^ p) ^ ((p - 1) / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [lt_min_iff, lt_min_iff] at hαβμ hsum
  simp only [div_lt_iff₀' hp0] at hαβμ hsum
  obtain ⟨δ, α', γ₁', hδ, hα'_eq, hγ₁'_eq, hα'p, hγ₁'p, hsum_eq, hpos_α'⟩ :=
    ckn_exponent_reduction hp hscale hineq
  have hα'_pos : 0 < (k : ℝ) + p * α' :=
    hpos_α' k (by linarith [hαβμ.2.2]) (by linarith [hαβμ.2.1])
  have hbase := anisotropic_ckn_inequality_eq hk1 hkn hp hα'_pos
    (by linarith [hαβμ.2.1]) (by linarith [hαβμ.2.2])
    (by rw [hsum_eq]; linarith [hsum.1]) (by linarith [hsum.2.1]) (by linarith [hsum.2.2])
    hα'p hγ₁'p hu hsupp
  rw [hsum_eq] at hbase
  have hcoeff_nn : 0 ≤ ((n : ℝ) + p * (α + γ₁)) / p := by
    have : 0 < (n : ℝ) + p * (α + γ₁) := by linarith [hsum.1]
    positivity
  have hup_cont : Continuous (fun x ↦ |u x| ^ p) := (contDiff_abs_rpow_comp hp hu).continuous
  have hup_supp : HasCompactSupport (fun x ↦ |u x| ^ p) :=
    hsupp.comp_left (g := fun t : ℝ ↦ |t| ^ p) (by simp [Real.zero_rpow hp0.ne'])
  have hint_orig : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖x‖ ^ (p * γ₁) * ‖projSub n k x‖ ^ (p * α) * |u x| ^ p) :=
    (integrable_anisotropic_weight_mul_of_hasCompactSupport hk1 hkn (a := p * α) (b := p * γ₁)
      (by linarith [hαβμ.1]) (by linarith [hsum.1]) hup_cont hup_supp).congr
      (Filter.Eventually.of_forall fun x ↦ by ring)
  have hint_red : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖x‖ ^ (p * γ₁') * ‖projSub n k x‖ ^ (p * α') * |u x| ^ p) :=
    (integrable_anisotropic_weight_mul_of_hasCompactSupport hk1 hkn (a := p * α') (b := p * γ₁')
      (by linarith [hα'_pos]) (by
        have : p * α' + p * γ₁' = p * (α + γ₁) := by rw [← mul_add, hsum_eq]
        linarith [hsum.1]) hup_cont hup_supp).congr
      (Filter.Eventually.of_forall fun x ↦ by ring)
  have hae : ∀ᵐ x : EuclideanSpace ℝ (Fin n), projSub n k x ≠ 0 := by
    rw [ae_iff]; simpa using volume_projSub_eq_zero hk1 hkn.le
  have hint_le : (∫ x, ‖x‖ ^ (p * γ₁) * ‖projSub n k x‖ ^ (p * α) * |u x| ^ p) ≤
      ∫ x, ‖x‖ ^ (p * γ₁') * ‖projSub n k x‖ ^ (p * α') * |u x| ^ p := by
    refine integral_mono_ae hint_orig hint_red ?_
    filter_upwards [hae] with x hx0
    have hs : 0 < ‖projSub n k x‖ := norm_pos_iff.mpr hx0
    have hr : 0 < ‖x‖ := norm_pos_of_projSub_ne_zero hx0
    have hsplit_s : ‖projSub n k x‖ ^ (p * α) =
        ‖projSub n k x‖ ^ (p * α') * ‖projSub n k x‖ ^ (p * δ) := by
      rw [← Real.rpow_add hs]; congr 1; rw [hα'_eq]; ring
    have hsplit_r : ‖x‖ ^ (p * γ₁') = ‖x‖ ^ (p * γ₁) * ‖x‖ ^ (p * δ) := by
      rw [← Real.rpow_add hr]; congr 1; rw [hγ₁'_eq]; ring
    have hpow_le : ‖projSub n k x‖ ^ (p * δ) ≤ ‖x‖ ^ (p * δ) :=
      Real.rpow_le_rpow hs.le (norm_projSub_le n k x) (by positivity)
    rw [hsplit_s, hsplit_r]
    calc ‖x‖ ^ (p * γ₁) * (‖projSub n k x‖ ^ (p * α') * ‖projSub n k x‖ ^ (p * δ)) * |u x| ^ p
        = (‖x‖ ^ (p * γ₁) * ‖projSub n k x‖ ^ (p * α') * |u x| ^ p) *
            ‖projSub n k x‖ ^ (p * δ) := by ring
      _ ≤ (‖x‖ ^ (p * γ₁) * ‖projSub n k x‖ ^ (p * α') * |u x| ^ p) * ‖x‖ ^ (p * δ) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = ‖x‖ ^ (p * γ₁) * ‖x‖ ^ (p * δ) * ‖projSub n k x‖ ^ (p * α') * |u x| ^ p := by ring
  exact (mul_le_mul_of_nonneg_left hint_le hcoeff_nn).trans hbase

/-- Anisotropic $L^p$-Caffarelli–Kohn–Nirenberg inequality in the codimension-one setting
`projPrime n` on `C_c^1(ℝⁿ)`. -/
theorem anisotropic_ckn_inequality {n : ℕ} (hn : 2 ≤ n)
    {p α β μ γ₁ γ₂ γ₃ : ℝ} (hp : 1 < p)
    (hαβμ : (1 - (n : ℝ)) / p < min α (min β μ))
    (hsum : -(n : ℝ) / p < min (α + γ₁) (min (μ + γ₂) (β + γ₃)))
    (hscale : α + γ₁ = (μ + γ₂ - 1) / p + (p - 1) * (β + γ₃) / p)
    (hineq : γ₁ ≤ (γ₂ - 1) / p + (p - 1) * γ₃ / p)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u) :
    (((n : ℝ) + p * (α + γ₁)) / p) *
        (∫ x, ‖x‖ ^ (p * γ₁) * ‖projPrime n x‖ ^ (p * α) * |u x| ^ p) ≤
      (∫ x, ‖x‖ ^ (p * γ₂) * ‖projPrime n x‖ ^ (p * μ) * ‖gradient u x‖ ^ p) ^ (1 / p) *
        (∫ x, ‖x‖ ^ (p * γ₃) * ‖projPrime n x‖ ^ (p * β) * |u x| ^ p) ^ ((p - 1) / p) := by
  have hk1 : 1 ≤ n - 1 := by omega
  have hkn : n - 1 < n := by omega
  have hcast : -((n - 1 : ℕ) : ℝ) / p = (1 - (n : ℝ)) / p := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
  rw [projPrime_def]
  exact anisotropic_ckn_inequality_general hk1 hkn hp (hcast.symm ▸ hαβμ) hsum hscale hineq hu hsupp

/-- Shared continuity and compact-support properties of `|u|^p` and `‖∇u‖^p` for `u ∈ C_c^1(ℝⁿ)`
and `1 < p`. -/
private lemma ckn_cont_supp_powers {n : ℕ} {p : ℝ} (hp : 1 < p)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u) :
    Continuous (fun x ↦ |u x| ^ p) ∧ HasCompactSupport (fun x ↦ |u x| ^ p) ∧
    Continuous (fun x ↦ ‖gradient u x‖ ^ p) ∧ HasCompactSupport (fun x ↦ ‖gradient u x‖ ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  refine ⟨(contDiff_abs_rpow_comp hp hu).continuous,
    hsupp.comp_left (g := fun t : ℝ ↦ |t| ^ p) (by simp [Real.zero_rpow hp0.ne']),
    (hu.continuous_gradient one_ne_zero).norm.rpow_const fun _ ↦ Or.inr hp0.le,
    hsupp.mono_of_forall_gradient fun _ _ hg ↦ by simp [hg, Real.zero_rpow hp0.ne']⟩

/-- Shared dimension and exponent setup for codimension-one $L^p$-CKN inequalities (`2 ≤ n`,
`1 < p`). -/
private lemma ckn_dim_exp_setup {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p) :
    0 < p ∧ 0 < p - 1 ∧ 1 ≤ n - 1 ∧ n - 1 < n ∧ ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 :=
  ⟨zero_lt_one.trans hp, sub_pos.mpr hp, by omega, by omega, by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]⟩

/-- `eLpNorm` formulation of the codimension-one anisotropic $L^p$-Caffarelli–Kohn–Nirenberg
inequality on `C_c^1(ℝⁿ)`. -/
theorem anisotropic_ckn_eLpNorm {n : ℕ} (hn : 2 ≤ n)
    {p α β μ γ₁ γ₂ γ₃ : ℝ} (hp : 1 < p)
    (hαβμ : (1 - (n : ℝ)) / p < min α (min β μ))
    (hsum : -(n : ℝ) / p < min (α + γ₁) (min (μ + γ₂) (β + γ₃)))
    (hscale : α + γ₁ = (μ + γ₂ - 1) / p + (p - 1) * (β + γ₃) / p)
    (hineq : γ₁ ≤ (γ₂ - 1) / p + (p - 1) * γ₃ / p)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u) :
    ENNReal.ofReal (((n : ℝ) + p * (α + γ₁)) / p) *
        eLpNorm (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ γ₁ * ‖projPrime n x‖ ^ α * u x)
          (ENNReal.ofReal p) volume ^ p ≤
      eLpNorm (fun x : EuclideanSpace ℝ (Fin n) ↦
          (‖x‖ ^ γ₂ * ‖projPrime n x‖ ^ μ) • gradient u x)
        (ENNReal.ofReal p) volume *
        eLpNorm (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ γ₃ * ‖projPrime n x‖ ^ β * u x)
          (ENNReal.ofReal p) volume ^ (p - 1) := by
  obtain ⟨hp0, hp1, hk1, hkn, hcast⟩ := ckn_dim_exp_setup hn hp
  have hαβμ' := hαβμ
  have hsum' := hsum
  rw [lt_min_iff, lt_min_iff] at hαβμ' hsum'
  simp only [div_lt_iff₀' hp0] at hαβμ' hsum'
  obtain ⟨hup_cont, hup_supp, hgp_cont, hgp_supp⟩ := ckn_cont_supp_powers hp hu hsupp
  have hpow_smul : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (γ a : ℝ) (v : F) (x : EuclideanSpace ℝ (Fin n)),
      ‖(‖x‖ ^ γ * ‖projPrime n x‖ ^ a) • v‖ ^ p =
        ‖x‖ ^ (p * γ) * ‖projPrime n x‖ ^ (p * a) * ‖v‖ ^ p := fun γ a v x ↦ by
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _)),
      Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _)) (norm_nonneg _),
      Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
      mul_comm γ p, mul_comm a p]
  have hnorm_sc : ∀ (γ a : ℝ) (x : EuclideanSpace ℝ (Fin n)),
      ‖‖x‖ ^ γ * ‖projPrime n x‖ ^ a * u x‖ ^ p =
        ‖x‖ ^ (p * γ) * ‖projPrime n x‖ ^ (p * a) * |u x| ^ p := fun γ a x ↦ by
    simpa only [smul_eq_mul, Real.norm_eq_abs] using hpow_smul (F := ℝ) γ a (u x) x
  have hf1_m : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ γ₁ * ‖projPrime n x‖ ^ α * u x) volume :=
    (((continuous_norm.measurable.pow_const _).mul
      ((continuous_norm.comp (projPrime n).continuous).measurable.pow_const _)).mul
      hu.continuous.measurable).aestronglyMeasurable
  have hf2_m : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin n) ↦ (‖x‖ ^ γ₂ * ‖projPrime n x‖ ^ μ) • gradient u x)
      volume :=
    (((continuous_norm.measurable.pow_const _).mul
      ((continuous_norm.comp (projPrime n).continuous).measurable.pow_const _)).smul
      (hu.continuous_gradient one_ne_zero).measurable).aestronglyMeasurable
  have hf3_m : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ γ₃ * ‖projPrime n x‖ ^ β * u x) volume :=
    (((continuous_norm.measurable.pow_const _).mul
      ((continuous_norm.comp (projPrime n).continuous).measurable.pow_const _)).mul
      hu.continuous.measurable).aestronglyMeasurable
  have hf1_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖‖x‖ ^ γ₁ * ‖projPrime n x‖ ^ α * u x‖ ^ p) volume :=
    (integrable_anisotropic_weight_mul_of_hasCompactSupport hk1 hkn (a := p * α) (b := p * γ₁)
      (by linarith [hαβμ'.1, hcast]) (by linarith [hsum'.1]) hup_cont hup_supp).congr
      (Filter.Eventually.of_forall fun x ↦ by
        dsimp only; rw [hnorm_sc γ₁ α x, projPrime_def]; ring)
  have hf2_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖(‖x‖ ^ γ₂ * ‖projPrime n x‖ ^ μ) • gradient u x‖ ^ p) volume :=
    (integrable_anisotropic_weight_mul_of_hasCompactSupport hk1 hkn (a := p * μ) (b := p * γ₂)
      (by linarith [hαβμ'.2.2, hcast]) (by linarith [hsum'.2.1]) hgp_cont hgp_supp).congr
      (Filter.Eventually.of_forall fun x ↦ by
        dsimp only; rw [hpow_smul γ₂ μ (gradient u x) x, projPrime_def]; ring)
  have hf3_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖‖x‖ ^ γ₃ * ‖projPrime n x‖ ^ β * u x‖ ^ p) volume :=
    (integrable_anisotropic_weight_mul_of_hasCompactSupport hk1 hkn (a := p * β) (b := p * γ₃)
      (by linarith [hαβμ'.2.1, hcast]) (by linarith [hsum'.2.2]) hup_cont hup_supp).congr
      (Filter.Eventually.of_forall fun x ↦ by
        dsimp only; rw [hnorm_sc γ₃ β x, projPrime_def]; ring)
  rw [eLpNorm_rpow_eq_ofReal_integral hp0 hf1_m hf1_int,
    eLpNorm_rpow_eq_ofReal_integral hp0 hf2_m hf2_int,
    eLpNorm_rpow_eq_ofReal_integral hp0 hf3_m hf3_int]
  simp_rw [hnorm_sc, hpow_smul]
  have hI0 : 0 ≤ ∫ x, ‖x‖ ^ (p * γ₁) * ‖projPrime n x‖ ^ (p * α) * |u x| ^ p :=
    integral_nonneg fun x ↦ by positivity
  have hI1 : 0 ≤ ∫ x, ‖x‖ ^ (p * γ₂) * ‖projPrime n x‖ ^ (p * μ) * ‖gradient u x‖ ^ p :=
    integral_nonneg fun x ↦ by positivity
  have hI2 : 0 ≤ ∫ x, ‖x‖ ^ (p * γ₃) * ‖projPrime n x‖ ^ (p * β) * |u x| ^ p :=
    integral_nonneg fun x ↦ by positivity
  have hcoeff : 0 ≤ ((n : ℝ) + p * (α + γ₁)) / p := by
    have : 0 < (n : ℝ) + p * (α + γ₁) := by linarith [hsum'.1]
    positivity
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hI0 _) hp0.le,
    ← Real.rpow_mul hI0, one_div_mul_cancel hp0.ne', Real.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hI2 _) hp1.le,
    ← Real.rpow_mul hI2, one_div_mul_eq_div,
    ← ENNReal.ofReal_mul hcoeff,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hI1 _)]
  exact ENNReal.ofReal_le_ofReal (anisotropic_ckn_inequality hn hp hαβμ hsum hscale hineq hu hsupp)

end CKNInequality

/-! ### 3. Remark 4.1 Part 1: Anisotropic Do–Flynn–Lam–Lu Inequality on `C_c^1(ℝⁿ \ {0})` -/

section Remark41Inequality

/-- Euclidean divergence of `(regNormProjSub n k ε ^ A * ‖·‖ ^ B) • id` on `{x | x ≠ 0}`. -/
private lemma euclideanDiv_regProjSub_norm_id_smul {n k : ℕ} {ε : ℝ} (hε : 0 < ε) (A B : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    euclideanDiv (fun y ↦ (regNormProjSub n k ε y ^ A * ‖y‖ ^ B) • y) x =
      ((n : ℝ) + A * (‖projSub n k x‖ ^ 2 / (‖projSub n k x‖ ^ 2 + ε ^ 2)) + B) *
        regNormProjSub n k ε x ^ A * ‖x‖ ^ B := by
  have hg1 := hasGradientAt_regNormProjSub_rpow (n := n) (k := k) hε A x
  have hg2 := hasGradientAt_norm_rpow (b := B) hx
  have hg : HasGradientAt (fun y ↦ regNormProjSub n k ε y ^ A * ‖y‖ ^ B)
      ((A * regNormProjSub n k ε x ^ A / (‖projSub n k x‖ ^ 2 + ε ^ 2) * ‖x‖ ^ B) •
          projSub n k x +
        (B * regNormProjSub n k ε x ^ A * ‖x‖ ^ (B - 2)) • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt] at hg1 hg2 ⊢
    refine (hg1.mul hg2).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, inner_add_left, real_inner_smul_left]
    ring
  change euclideanDiv (fun y ↦ (regNormProjSub n k ε y ^ A * ‖y‖ ^ B) • id y) x = _
  rw [euclideanDiv_smul_fun hg.differentiableAt differentiableAt_id, hg.gradient,
    show euclideanDiv (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x = (n : ℝ) by
      rw [euclideanDiv_id_eq_finrank, finrank_euclideanSpace_fin],
    inner_add_left, real_inner_smul_left, real_inner_smul_left, id_eq, inner_projSub_self,
    real_inner_self_eq_norm_sq]
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hB : ‖x‖ ^ (B - 2) * ‖x‖ ^ 2 = ‖x‖ ^ B := by
    rw [← Real.rpow_two, ← Real.rpow_add hr]; congr 1; ring
  calc A * regNormProjSub n k ε x ^ A / (‖projSub n k x‖ ^ 2 + ε ^ 2) * ‖x‖ ^ B *
          ‖projSub n k x‖ ^ 2 +
        B * regNormProjSub n k ε x ^ A * ‖x‖ ^ (B - 2) * ‖x‖ ^ 2 +
        regNormProjSub n k ε x ^ A * ‖x‖ ^ B * (n : ℝ)
      = A * regNormProjSub n k ε x ^ A / (‖projSub n k x‖ ^ 2 + ε ^ 2) * ‖x‖ ^ B *
          ‖projSub n k x‖ ^ 2 +
        B * regNormProjSub n k ε x ^ A * (‖x‖ ^ (B - 2) * ‖x‖ ^ 2) +
        regNormProjSub n k ε x ^ A * ‖x‖ ^ B * (n : ℝ) := by ring
    _ = ((n : ℝ) + A * (‖projSub n k x‖ ^ 2 / (‖projSub n k x‖ ^ 2 + ε ^ 2)) + B) *
          regNormProjSub n k ε x ^ A * ‖x‖ ^ B := by rw [hB]; ring

/-- Continuity on `ℝⁿ` of `x ↦ ‖x‖ ^ b * g x` when `g` is continuous and `tsupport g ⊆ {x ≠ 0}`. -/
private lemma continuous_norm_rpow_mul_of_tsupport_ne_zero {n : ℕ} (b : ℝ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_cont : Continuous g)
    (hg_sub : tsupport g ⊆ {x | x ≠ 0}) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ b * g x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    have hnot : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport g := fun h ↦ hg_sub h rfl
    have hev : (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ b * g y) =ᶠ[𝓝 0] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hnot] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
    exact continuousAt_const.congr hev.symm
  · exact ((continuous_norm.continuousAt.rpow_const (Or.inl (norm_pos_iff.mpr hx).ne'))).mul
      hg_cont.continuousAt

/-- Anisotropic generalization of the Do–Flynn–Lam–Lu $L^p$-CKN inequality on
`C_c^1(ℝⁿ \ {0})`. -/
theorem remark_4_1_dfll_inequality {n : ℕ} (hn : 2 ≤ n)
    {p α γ₁ γ₂ γ₃ : ℝ} (hp : 1 < p)
    (hα : 1 - (n : ℝ) < p * α) (hγ : γ₁ * p = γ₃ * (p - 1) + γ₂ - 1)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u)
    (hsub : tsupport u ⊆ {x | x ≠ 0}) :
    (|(n : ℝ) + p * (α + γ₁)| / p) *
        (∫ x, ‖x‖ ^ (p * γ₁) * ‖projPrime n x‖ ^ (p * α) * |u x| ^ p) ≤
      (∫ x, ‖x‖ ^ (p * γ₂) * ‖projPrime n x‖ ^ (p * α) * ‖gradient u x‖ ^ p) ^ (1 / p) *
        (∫ x, ‖x‖ ^ (p * γ₃) * ‖projPrime n x‖ ^ (p * α) * |u x| ^ p) ^ ((p - 1) / p) := by
  obtain ⟨hp0, hp1, hk1, hkn, hcast⟩ := ckn_dim_exp_setup hn hp
  obtain ⟨hup_cont, hup_supp, hgp_cont, hgp_supp⟩ := ckn_cont_supp_powers hp hu hsupp
  have hup_sub : tsupport (fun x ↦ |u x| ^ p) ⊆ {x | x ≠ 0} :=
    (tsupport_comp_subset (g := fun t : ℝ ↦ |t| ^ p) (by simp [Real.zero_rpow hp0.ne']) u).trans
      hsub
  have hgp_sub : tsupport (fun x ↦ ‖gradient u x‖ ^ p) ⊆ {x | x ≠ 0} :=
    (closure_minimal (fun x hx ↦ by
      by_contra hnot
      have hg0 : gradient u x = 0 := by rw [gradient, fderiv_of_notMem_tsupport ℝ hnot]; simp
      exact hx (by simp [hg0, Real.zero_rpow hp0.ne'])) (isClosed_tsupport u)).trans hsub
  let c : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun ε x ↦
    (n : ℝ) + (p * α) * (‖projSub n (n - 1) x‖ ^ 2 / (‖projSub n (n - 1) x‖ ^ 2 + ε ^ 2)) + p * γ₁
  have hstep : ∀ ε ∈ Ioc (0 : ℝ) 1,
      (1 / p) * |∫ x, c ε x * (regNormProjSub n (n - 1) ε x ^ (p * α) * regNorm n ε x ^ (0 : ℝ)) *
          (‖x‖ ^ (p * γ₁) * |u x| ^ p)| ≤
        (∫ x, (1 : ℝ) * (regNormProjSub n (n - 1) ε x ^ (p * α) * regNorm n ε x ^ (0 : ℝ)) *
            (‖x‖ ^ (p * γ₂) * ‖gradient u x‖ ^ p)) ^ (1 / p) *
          (∫ x, (1 : ℝ) * (regNormProjSub n (n - 1) ε x ^ (p * α) * regNorm n ε x ^ (0 : ℝ)) *
            (‖x‖ ^ (p * γ₃) * |u x| ^ p)) ^ ((p - 1) / p) := by
    intro ε hε
    let Ω : Set (EuclideanSpace ℝ (Fin n)) := {x | x ≠ 0}
    let G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦
      (regNormProjSub n (n - 1) ε y ^ (p * α) * ‖y‖ ^ (p * γ₁)) • y
    let A : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ regNormProjSub n (n - 1) ε y ^ α * ‖y‖ ^ γ₂
    let B : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ regNormProjSub n (n - 1) ε y ^ α * ‖y‖ ^ γ₃
    have hckn := abs_setIntegral_euclideanDiv_ckn_le hp isOpen_ne
      (G := G)
      (((contDiff_regNormProjSub_rpow hε.1 (p * α)).contDiffOn.mul
        ((contDiffOn_id.norm ℝ fun _ hx ↦ hx).rpow_const_of_ne
          fun _ hx ↦ norm_ne_zero_iff.mpr hx)).smul contDiffOn_id)
      (A := A) (B := B)
      ((contDiff_regNormProjSub_rpow hε.1 α (m := 0)).continuous.continuousOn.mul
        (continuousOn_id.norm.rpow_const fun _ hx ↦ Or.inl (norm_ne_zero_iff.mpr hx)))
      ((contDiff_regNormProjSub_rpow hε.1 α (m := 0)).continuous.continuousOn.mul
        (continuousOn_id.norm.rpow_const fun _ hx ↦ Or.inl (norm_ne_zero_iff.mpr hx)))
      (fun x _ ↦ mul_nonneg (Real.rpow_nonneg (regNormProjSub_pos hε.1 x).le _)
        (Real.rpow_nonneg (norm_nonneg _) _))
      (fun x _ ↦ mul_nonneg (Real.rpow_nonneg (regNormProjSub_pos hε.1 x).le _)
        (Real.rpow_nonneg (norm_nonneg _) _))
      (fun x hx ↦ by
        have hs : 0 < regNormProjSub n (n - 1) ε x := regNormProjSub_pos hε.1 x
        have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
        have hs_sp : regNormProjSub n (n - 1) ε x ^ (p * α) =
            regNormProjSub n (n - 1) ε x ^ α * (regNormProjSub n (n - 1) ε x ^ α) ^ (p - 1) := by
          rw [← Real.rpow_mul hs.le, ← Real.rpow_add hs]; congr 1; ring
        have hr_sp : ‖x‖ ^ (p * γ₁) * ‖x‖ = ‖x‖ ^ γ₂ * (‖x‖ ^ γ₃) ^ (p - 1) := by
          rw [← Real.rpow_add_one hr.ne', ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
          congr 1; linarith
        dsimp only [G, A, B]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos (Real.rpow_pos_of_pos hs _)
          (Real.rpow_pos_of_pos hr _)), Real.mul_rpow (Real.rpow_nonneg hs.le _)
          (Real.rpow_nonneg hr.le _)]
        calc regNormProjSub n (n - 1) ε x ^ (p * α) * ‖x‖ ^ (p * γ₁) * ‖x‖
            = regNormProjSub n (n - 1) ε x ^ (p * α) * (‖x‖ ^ (p * γ₁) * ‖x‖) := by ring
          _ ≤ _ := le_of_eq (by rw [hs_sp, hr_sp]; ring))
      hu hsupp hsub
    have hL : ∫ x, c ε x * (regNormProjSub n (n - 1) ε x ^ (p * α) * regNorm n ε x ^ (0 : ℝ)) *
          (‖x‖ ^ (p * γ₁) * |u x| ^ p) = ∫ x in Ω, |u x| ^ p * euclideanDiv G x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hup_sub hm)), zero_mul]]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x = 0
      · dsimp only
        rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hup_sub hm hx)]; ring
      · dsimp only [c, G]
        rw [euclideanDiv_regProjSub_norm_id_smul hε.1 (p * α) (p * γ₁) hx, Real.rpow_zero, mul_one]
        ring
    have hR1 : ∫ x in Ω, A x ^ p * ‖gradient u x‖ ^ p =
        ∫ x, (1 : ℝ) * (regNormProjSub n (n - 1) ε x ^ (p * α) * regNorm n ε x ^ (0 : ℝ)) *
          (‖x‖ ^ (p * γ₂) * ‖gradient u x‖ ^ p) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hgp_sub hm)), mul_zero]]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      have hs := (regNormProjSub_pos (n := n) (k := n - 1) hε.1 x).le
      dsimp only [A]
      rw [one_mul, Real.rpow_zero, mul_one,
        Real.mul_rpow (Real.rpow_nonneg hs _) (Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_mul hs, ← Real.rpow_mul (norm_nonneg _), mul_comm α p, mul_comm γ₂ p]; ring
    have hR2 : ∫ x in Ω, B x ^ p * |u x| ^ p =
        ∫ x, (1 : ℝ) * (regNormProjSub n (n - 1) ε x ^ (p * α) * regNorm n ε x ^ (0 : ℝ)) *
          (‖x‖ ^ (p * γ₃) * |u x| ^ p) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hup_sub hm)), mul_zero]]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      have hs := (regNormProjSub_pos (n := n) (k := n - 1) hε.1 x).le
      dsimp only [B]
      rw [one_mul, Real.rpow_zero, mul_one,
        Real.mul_rpow (Real.rpow_nonneg hs _) (Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_mul hs, ← Real.rpow_mul (norm_nonneg _), mul_comm α p, mul_comm γ₃ p]; ring
    rw [hL, ← hR1, ← hR2]
    exact hckn
  have hlhs_lim : Tendsto
      (fun ε : ℝ ↦ (1 / p) * |∫ x, c ε x *
        (regNormProjSub n (n - 1) ε x ^ (p * α) * regNorm n ε x ^ (0 : ℝ)) *
        (‖x‖ ^ (p * γ₁) * |u x| ^ p)|)
      (𝓝[>] 0)
      (𝓝 ((1 / p) * |∫ x, ((n : ℝ) + p * (α + γ₁)) *
        (‖projSub n (n - 1) x‖ ^ (p * α) * ‖x‖ ^ (0 : ℝ)) *
        (‖x‖ ^ (p * γ₁) * |u x| ^ p)|)) := by
    refine ((tendsto_integral_regWeight_mul hk1 hkn (a := p * α) (b := 0)
      (C := (n : ℝ) + |p * α| + |p * γ₁|) (by linarith [hcast]) (by linarith) (by positivity)
      (c := c) (c₀ := fun _ ↦ (n : ℝ) + p * (α + γ₁)) ?_ ?_ ?_
      (continuous_norm_rpow_mul_of_tsupport_ne_zero (p * γ₁) hup_cont hup_sub)
      (hup_supp.mul_left)).abs).const_mul _
    · intro ε hε
      exact (continuous_const.add (continuous_const.mul
        (((continuous_norm.comp (projSub n (n - 1)).continuous).pow 2).div
          (((continuous_norm.comp (projSub n (n - 1)).continuous).pow 2).add continuous_const)
          fun _ ↦ (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε.1)).ne'))).add
        continuous_const
    · intro ε hε x
      have hq1 := abs_sq_div_sq_add_sq_le_one (r := ‖projSub n (n - 1) x‖) hε.1
      dsimp only [c]
      have h1 := abs_add_le ((n : ℝ) + p * α * (‖projSub n (n - 1) x‖ ^ 2 /
        (‖projSub n (n - 1) x‖ ^ 2 + ε ^ 2))) (p * γ₁)
      have h2 := abs_add_le (n : ℝ) (p * α * (‖projSub n (n - 1) x‖ ^ 2 /
        (‖projSub n (n - 1) x‖ ^ 2 + ε ^ 2)))
      have hna : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
      rw [hna, abs_mul] at h2
      nlinarith [abs_nonneg (p * α)]
    · intro x hx0
      convert (tendsto_const_nhds.add ((tendsto_sq_div_sq_add_sq
        (norm_pos_iff.mpr hx0)).const_mul (p * α))).add tendsto_const_nhds using 2; ring
  have hrhs1_lim := tendsto_integral_regWeight_mul hk1 hkn (a := p * α) (b := 0)
    (c := fun _ _ ↦ (1 : ℝ)) (c₀ := fun _ ↦ (1 : ℝ))
    (by linarith [hcast]) (by linarith) zero_le_one
    (fun _ _ ↦ continuous_const) (fun _ _ _ ↦ by norm_num) (fun _ _ ↦ tendsto_const_nhds)
    (continuous_norm_rpow_mul_of_tsupport_ne_zero (p * γ₂) hgp_cont hgp_sub) (hgp_supp.mul_left)
  have hrhs2_lim := tendsto_integral_regWeight_mul hk1 hkn (a := p * α) (b := 0)
    (c := fun _ _ ↦ (1 : ℝ)) (c₀ := fun _ ↦ (1 : ℝ))
    (by linarith [hcast]) (by linarith) zero_le_one
    (fun _ _ ↦ continuous_const) (fun _ _ _ ↦ by norm_num) (fun _ _ ↦ tendsto_const_nhds)
    (continuous_norm_rpow_mul_of_tsupport_ne_zero (p * γ₃) hup_cont hup_sub) (hup_supp.mul_left)
  have hrhs_lim := (hrhs1_lim.rpow_const (p := 1 / p) (Or.inr (by positivity))).mul
    (hrhs2_lim.rpow_const (p := (p - 1) / p) (Or.inr (by positivity)))
  have hle := le_of_tendsto_of_tendsto hlhs_lim hrhs_lim
    (Filter.eventually_of_mem (Ioc_mem_nhdsGT zero_lt_one) hstep)
  have hL_eq : (1 / p) * |∫ x, ((n : ℝ) + p * (α + γ₁)) *
        (‖projSub n (n - 1) x‖ ^ (p * α) * ‖x‖ ^ (0 : ℝ)) * (‖x‖ ^ (p * γ₁) * |u x| ^ p)| =
      (|(n : ℝ) + p * (α + γ₁)| / p) *
        ∫ x, ‖x‖ ^ (p * γ₁) * ‖projPrime n x‖ ^ (p * α) * |u x| ^ p := by
    rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ ((n : ℝ) + p * (α + γ₁)) *
          (‖projSub n (n - 1) x‖ ^ (p * α) * ‖x‖ ^ (0 : ℝ)) * (‖x‖ ^ (p * γ₁) * |u x| ^ p)) =
        fun x ↦ ((n : ℝ) + p * (α + γ₁)) *
          (‖x‖ ^ (p * γ₁) * ‖projPrime n x‖ ^ (p * α) * |u x| ^ p) by
        ext x; rw [Real.rpow_zero, mul_one, projPrime_def]; ring,
      integral_const_mul, abs_mul, abs_of_nonneg (integral_nonneg fun x ↦ by positivity)]
    ring
  have hR1_eq : (∫ x, (1 : ℝ) * (‖projSub n (n - 1) x‖ ^ (p * α) * ‖x‖ ^ (0 : ℝ)) *
        (‖x‖ ^ (p * γ₂) * ‖gradient u x‖ ^ p)) =
      ∫ x, ‖x‖ ^ (p * γ₂) * ‖projPrime n x‖ ^ (p * α) * ‖gradient u x‖ ^ p :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [Real.rpow_zero, mul_one, projPrime_def]; ring)
  have hR2_eq : (∫ x, (1 : ℝ) * (‖projSub n (n - 1) x‖ ^ (p * α) * ‖x‖ ^ (0 : ℝ)) *
        (‖x‖ ^ (p * γ₃) * |u x| ^ p)) =
      ∫ x, ‖x‖ ^ (p * γ₃) * ‖projPrime n x‖ ^ (p * α) * |u x| ^ p :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [Real.rpow_zero, mul_one, projPrime_def]; ring)
  rw [hL_eq, hR1_eq, hR2_eq] at hle
  exact hle

/-- `eLpNorm` formulation of the anisotropic Do–Flynn–Lam–Lu $L^p$-CKN inequality on
`C_c^1(ℝⁿ \ {0})`. -/
theorem remark_4_1_dfll_eLpNorm {n : ℕ} (hn : 2 ≤ n)
    {p α γ₁ γ₂ γ₃ : ℝ} (hp : 1 < p)
    (hα : 1 - (n : ℝ) < p * α) (hγ : γ₁ * p = γ₃ * (p - 1) + γ₂ - 1)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u)
    (hsub : tsupport u ⊆ {x | x ≠ 0}) :
    ENNReal.ofReal (|(n : ℝ) + p * (α + γ₁)| / p) *
        eLpNorm (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ γ₁ * ‖projPrime n x‖ ^ α * u x)
          (ENNReal.ofReal p) volume ^ p ≤
      eLpNorm (fun x : EuclideanSpace ℝ (Fin n) ↦
          (‖x‖ ^ γ₂ * ‖projPrime n x‖ ^ α) • gradient u x)
        (ENNReal.ofReal p) volume *
        eLpNorm (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ γ₃ * ‖projPrime n x‖ ^ α * u x)
          (ENNReal.ofReal p) volume ^ (p - 1) := by
  obtain ⟨hp0, hp1, hk1, hkn, hcast⟩ := ckn_dim_exp_setup hn hp
  obtain ⟨hup_cont, hup_supp, hgp_cont, hgp_supp⟩ := ckn_cont_supp_powers hp hu hsupp
  have hup_sub : tsupport (fun x ↦ |u x| ^ p) ⊆ {x | x ≠ 0} :=
    (tsupport_comp_subset (g := fun t : ℝ ↦ |t| ^ p) (by simp [Real.zero_rpow hp0.ne']) u).trans
      hsub
  have hgp_sub : tsupport (fun x ↦ ‖gradient u x‖ ^ p) ⊆ {x | x ≠ 0} :=
    (closure_minimal (fun x hx ↦ by
      by_contra hnot
      have hg0 : gradient u x = 0 := by rw [gradient, fderiv_of_notMem_tsupport ℝ hnot]; simp
      exact hx (by simp [hg0, Real.zero_rpow hp0.ne'])) (isClosed_tsupport u)).trans hsub
  have hpow_smul : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (γ : ℝ) (v : F) (x : EuclideanSpace ℝ (Fin n)),
      ‖(‖x‖ ^ γ * ‖projPrime n x‖ ^ α) • v‖ ^ p =
        ‖x‖ ^ (p * γ) * ‖projPrime n x‖ ^ (p * α) * ‖v‖ ^ p := fun γ v x ↦ by
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _)),
      Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _)) (norm_nonneg _),
      Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
      mul_comm γ p, mul_comm α p]
  have hnorm_sc : ∀ (γ : ℝ) (x : EuclideanSpace ℝ (Fin n)),
      ‖‖x‖ ^ γ * ‖projPrime n x‖ ^ α * u x‖ ^ p =
        ‖x‖ ^ (p * γ) * ‖projPrime n x‖ ^ (p * α) * |u x| ^ p := fun γ x ↦ by
    simpa only [smul_eq_mul, Real.norm_eq_abs] using hpow_smul (F := ℝ) γ (u x) x
  have hf1_m : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ γ₁ * ‖projPrime n x‖ ^ α * u x) volume :=
    (((continuous_norm.measurable.pow_const _).mul
      ((continuous_norm.comp (projPrime n).continuous).measurable.pow_const _)).mul
      hu.continuous.measurable).aestronglyMeasurable
  have hf2_m : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin n) ↦ (‖x‖ ^ γ₂ * ‖projPrime n x‖ ^ α) • gradient u x)
      volume :=
    (((continuous_norm.measurable.pow_const _).mul
      ((continuous_norm.comp (projPrime n).continuous).measurable.pow_const _)).smul
      (hu.continuous_gradient one_ne_zero).measurable).aestronglyMeasurable
  have hf3_m : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ γ₃ * ‖projPrime n x‖ ^ α * u x) volume :=
    (((continuous_norm.measurable.pow_const _).mul
      ((continuous_norm.comp (projPrime n).continuous).measurable.pow_const _)).mul
      hu.continuous.measurable).aestronglyMeasurable
  have hf1_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖‖x‖ ^ γ₁ * ‖projPrime n x‖ ^ α * u x‖ ^ p) volume :=
    (integrable_anisotropic_weight_mul_of_hasCompactSupport hk1 hkn (a := p * α) (b := 0)
      (by linarith [hcast]) (by linarith)
      (continuous_norm_rpow_mul_of_tsupport_ne_zero (p * γ₁) hup_cont hup_sub)
      hup_supp.mul_left).congr (Filter.Eventually.of_forall fun x ↦ by
        dsimp only; rw [hnorm_sc γ₁ x, Real.rpow_zero, mul_one, projPrime_def]; ring)
  have hf2_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖(‖x‖ ^ γ₂ * ‖projPrime n x‖ ^ α) • gradient u x‖ ^ p) volume :=
    (integrable_anisotropic_weight_mul_of_hasCompactSupport hk1 hkn (a := p * α) (b := 0)
      (by linarith [hcast]) (by linarith)
      (continuous_norm_rpow_mul_of_tsupport_ne_zero (p * γ₂) hgp_cont hgp_sub)
      hgp_supp.mul_left).congr (Filter.Eventually.of_forall fun x ↦ by
        dsimp only; rw [hpow_smul γ₂ (gradient u x) x, Real.rpow_zero, mul_one, projPrime_def]
        ring)
  have hf3_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖‖x‖ ^ γ₃ * ‖projPrime n x‖ ^ α * u x‖ ^ p) volume :=
    (integrable_anisotropic_weight_mul_of_hasCompactSupport hk1 hkn (a := p * α) (b := 0)
      (by linarith [hcast]) (by linarith)
      (continuous_norm_rpow_mul_of_tsupport_ne_zero (p * γ₃) hup_cont hup_sub)
      hup_supp.mul_left).congr (Filter.Eventually.of_forall fun x ↦ by
        dsimp only; rw [hnorm_sc γ₃ x, Real.rpow_zero, mul_one, projPrime_def]; ring)
  rw [eLpNorm_rpow_eq_ofReal_integral hp0 hf1_m hf1_int,
    eLpNorm_rpow_eq_ofReal_integral hp0 hf2_m hf2_int,
    eLpNorm_rpow_eq_ofReal_integral hp0 hf3_m hf3_int]
  simp_rw [hnorm_sc, hpow_smul]
  have hI0 : 0 ≤ ∫ x, ‖x‖ ^ (p * γ₁) * ‖projPrime n x‖ ^ (p * α) * |u x| ^ p :=
    integral_nonneg fun x ↦ by positivity
  have hI1 : 0 ≤ ∫ x, ‖x‖ ^ (p * γ₂) * ‖projPrime n x‖ ^ (p * α) * ‖gradient u x‖ ^ p :=
    integral_nonneg fun x ↦ by positivity
  have hI2 : 0 ≤ ∫ x, ‖x‖ ^ (p * γ₃) * ‖projPrime n x‖ ^ (p * α) * |u x| ^ p :=
    integral_nonneg fun x ↦ by positivity
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hI0 _) hp0.le,
    ← Real.rpow_mul hI0, one_div_mul_cancel hp0.ne', Real.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hI2 _) hp1.le,
    ← Real.rpow_mul hI2, one_div_mul_eq_div,
    ← ENNReal.ofReal_mul (div_nonneg (abs_nonneg _) hp0.le),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hI1 _)]
  exact ENNReal.ofReal_le_ofReal (remark_4_1_dfll_inequality hn hp hα hγ hu hsupp hsub)

end Remark41Inequality

end Papers.arxiv_2411_12322
