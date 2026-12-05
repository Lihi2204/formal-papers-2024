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

public import Papers.arxiv_2412_05952.ChainRules

import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
import PaperLib.Optimization.VariationalAnalysis.SecondOrderSubdifferential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Counterexamples for `Coro-KL (c)` and Literal `Uniq1` (`arXiv:2412.05952`)

Explicit counterexamples showing two repairable errata in *A Newton-Like Dynamical System for
Nonsmooth and Nonconvex Optimization* (`arXiv:2412.05952`), proved under standard Lean axioms:

1. `disproof_coro_KL_literal_c` and `nonvacuity_coro_KL_literal_c`: the literal convergence-rate
   exponent `(1 - 2 * θ) / (1 - θ)` in Corollary `Coro-KL` part `(c)` is false on `ℝ` with
   `φ₁(x) = x ^ 4 / 4`, `φ₂ = 0`, `F = id`, `x₀ = 1`, `θ = 3 / 4`, and `x(t) = (1 + 2t)^(-1/2)`
   for `t ≥ 0`.
2. `uniq1_counterexample_prefix`: explicit finite-horizon `[0, T]` convex Lipschitz prefix on
   `EuclideanSpace ℝ (Fin 3)` with linear `1`-lower-definite non-self-adjoint `F` and two distinct
   `1`-energetic prefix trajectories `x₁ ≠ x₂` starting from `0` (refuting literal `Uniq1` without
   `IsSelfAdjoint F`).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal InnerProductSpace

namespace Papers.arxiv_2412_05952

section SharedHelpers

private lemma isPlrOn_of_convexOn_coe {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ}
    (hf : ConvexOn ℝ univ f) (hc : Continuous f) :
    IsPlrOn (fun z ↦ (f z : EReal)) univ := by
  rw [isPlrOn_iff]
  intro x _
  rw [isPlrAt_iff]
  refine ⟨0, isPlrAtWith_iff.2 ⟨le_rfl, 1, zero_lt_one, fun _ _ ↦ EReal.coe_ne_bot _,
    fun z _ ↦ (continuous_coe_real_ereal.comp hc).lowerSemicontinuous z, ?_⟩⟩
  intro u _ ζ hζ y _
  have hlip : VariationalAnalysis.IsLocallyLipschitzAt f u :=
    VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt hf hc.continuousAt
  rw [VariationalAnalysis.innerErealClarkeSubdiff_coe_eq_clarkeGradSubdiff hlip,
    VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hf hc.continuousAt]
    at hζ
  rw [EReal.toReal_coe, zero_mul, zero_mul, sub_zero, EReal.coe_le_coe_iff]
  exact hζ y

private lemma standingAssumptions_coe_convex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ}
    (hf : ConvexOn ℝ univ f) (hc : Continuous f) (F : E →L[ℝ] E) (x₀ : E) :
    StandingAssumptions (fun z ↦ (f z : EReal)) (0 : E → ℝ) F x₀ univ := by
  rw [standingAssumptions_iff]
  refine ⟨fun _ ↦ EReal.coe_ne_bot _, (continuous_coe_real_ereal.comp hc).lowerSemicontinuous,
    continuous_zero.lowerSemicontinuous, objFun_ne_top_iff.2 (EReal.coe_ne_top _),
    isOpen_univ, subset_univ _, isPlrOn_of_convexOn_coe hf hc, ?_, ?_⟩
  · rw [isLocallyLipschitzOn_iff]
    intro x _; exact ⟨0, univ, univ_mem, (LipschitzWith.const 0).lipschitzOnWith⟩
  · rw [isLocallyLipschitzOn_iff]
    intro x _; exact ⟨‖F‖₊, univ, univ_mem, F.lipschitzWith.lipschitzOnWith⟩

end SharedHelpers

section CoroKLCounterexample

private noncomputable def klPhi1Real (z : ℝ) : ℝ := z ^ 4 / 4
private noncomputable def klPhi1 (z : ℝ) : EReal := (klPhi1Real z : EReal)

private noncomputable def klX (t : ℝ) : ℝ :=
  if 0 ≤ t then (1 + 2 * t) ^ (-(1 / 2 : ℝ)) else 1

private noncomputable def klPsi (t : ℝ) : ℝ := 4 * t ^ (1 - (3 / 4 : ℝ))

private lemma klX_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    klX t = (1 + 2 * t) ^ (-(1 / 2 : ℝ)) := by
  dsimp [klX]; exact ite_eq_left_iff.mpr fun h ↦ absurd ht h

private lemma klX_pow_three {t : ℝ} (ht : 0 ≤ t) :
    (klX t) ^ 3 = (1 + 2 * t) ^ (-(3 / 2 : ℝ)) := by
  rw [klX_of_nonneg ht, ← Real.rpow_natCast ((1 + 2 * t) ^ (-(1 / 2 : ℝ))) 3,
    ← Real.rpow_mul (by linarith : 0 ≤ 1 + 2 * t)]
  norm_num

private lemma klX_base_hasDerivAt {t : ℝ} (ht : -1 / 2 < t) :
    HasDerivAt (fun s : ℝ ↦ (1 + 2 * s) ^ (-(1 / 2 : ℝ)))
      (-(1 + 2 * t) ^ (-(3 / 2 : ℝ))) t := by
  have hb : HasDerivAt (fun s : ℝ ↦ 1 + 2 * s) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).const_add (1 : ℝ)
  have hp := (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ))
    (Or.inl (by linarith : (1 + 2 * t : ℝ) ≠ 0))).comp t hb
  refine hp.congr_deriv ?_
  rw [show (-(1 / 2 : ℝ)) - 1 = -(3 / 2 : ℝ) by norm_num]; ring

private lemma klX_hasDerivAt {t : ℝ} (ht : 0 < t) : HasDerivAt klX (-(klX t) ^ 3) t := by
  rw [klX_pow_three ht.le]
  refine (klX_base_hasDerivAt (by linarith)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact klX_of_nonneg (le_of_lt hs)

private lemma klX_ac (b : ℝ) (hb : 0 ≤ b) : ODE.IsAbsolutelyContinuousOn klX 0 b := by
  refine ⟨fun s ↦ -(klX s) ^ 3, ?_, fun t ht ↦ ?_⟩
  · have hcont : ContinuousOn (fun s : ℝ ↦ -(1 + 2 * s) ^ (-(3 / 2 : ℝ))) (Icc 0 b) := by
      refine ContinuousOn.neg (ContinuousOn.rpow_const ?_ fun s hs ↦
        Or.inl (by linarith [hs.1] : (1 + 2 * s : ℝ) ≠ 0))
      exact (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
    refine (hcont.intervalIntegrable_of_Icc hb).congr_ae ?_
    change ∀ᵐ s ∂(volume.restrict (uIoc 0 b)), _
    rw [uIoc_of_le hb]
    exact ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by simp [klX_pow_three hs.1.le]
  · have hftc : ∫ s in (0 : ℝ)..t, -(1 + 2 * s) ^ (-(3 / 2 : ℝ)) =
        (1 + 2 * t) ^ (-(1 / 2 : ℝ)) - (1 + 2 * 0) ^ (-(1 / 2 : ℝ)) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ klX_base_hasDerivAt (by linarith [((uIcc_of_le ht.1).subset hs).1])) ?_
      refine (ContinuousOn.neg (ContinuousOn.rpow_const ?_ fun s hs ↦
        Or.inl (by linarith [hs.1] : (1 + 2 * s : ℝ) ≠ 0))).intervalIntegrable_of_Icc ht.1
      exact (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
    have hcongr : ∫ s in (0 : ℝ)..t, -(klX s) ^ 3 =
        ∫ s in (0 : ℝ)..t, -(1 + 2 * s) ^ (-(3 / 2 : ℝ)) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le ht.1]
      exact Eventually.of_forall fun s hs ↦ by simp [klX_pow_three hs.1.le]
    rw [hcongr, hftc, klX_of_nonneg ht.1, klX_of_nonneg le_rfl]; norm_num

private lemma klPhi1Real_convex : ConvexOn ℝ univ klPhi1Real := by
  have h := (Even.convexOn_pow (by decide : Even (4 : ℕ))).smul (by norm_num : (0 : ℝ) ≤ 1 / 4)
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simpa [klPhi1Real, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul, mul_comm] using
    h.2 hx hy ha hb hab

private lemma klPhi1Real_cont : Continuous klPhi1Real :=
  (continuous_id.pow 4).div_const 4

private lemma klPhi1_subdiff (z : ℝ) :
    VariationalAnalysis.innerErealClarkeSubdiff klPhi1 z = {z ^ 3} := by
  have hlip : VariationalAnalysis.IsLocallyLipschitzAt klPhi1Real z :=
    VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt
      klPhi1Real_convex klPhi1Real_cont.continuousAt
  rw [show klPhi1 = fun u : ℝ ↦ (klPhi1Real u : EReal) from rfl,
    VariationalAnalysis.innerErealClarkeSubdiff_coe_eq_clarkeGradSubdiff hlip]
  refine HasFDerivAt.clarkeGradSubdiff_eq_singleton_of_continuousAt (g := fun y : ℝ ↦ y ^ 3)
    (Eventually.of_forall fun y ↦ ?_) (continuous_id.pow 3).continuousAt
  have hd : HasDerivAt klPhi1Real (y ^ 3) y := by
    change HasDerivAt (fun u : ℝ ↦ u ^ 4 / 4) (y ^ 3) y
    exact ((hasDerivAt_pow 4 y).div_const 4).congr_deriv (by norm_num)
  refine hd.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [innerSL_apply_apply, RCLike.inner_apply]

private lemma klPsi_hasDerivAt {t : ℝ} (ht : 0 < t) :
    HasDerivAt klPsi (t ^ (-(3 / 4 : ℝ))) t := by
  have hd := (Real.hasDerivAt_rpow_const (x := t) (p := 1 - (3 / 4 : ℝ))
    (Or.inl ht.ne')).const_mul 4
  refine hd.congr_deriv ?_
  rw [show (1 - (3 / 4 : ℝ)) - 1 = -(3 / 4 : ℝ) by norm_num]; ring

private lemma kl_witness_data :
    StandingAssumptions klPhi1 (0 : ℝ → ℝ) id 1 univ ∧
    IsEnergeticWith klPhi1 (0 : ℝ → ℝ) id 1 1 klX ∧
    (0 : ℝ) ∈ omegaLimitSet klX ∧
    (0 : ℝ) < 4 ∧
    (3 / 4 : ℝ) ∈ Ioo (1 / 2 : ℝ) 1 ∧
    IsStructuredKLWith klPhi1 (0 : ℝ → ℝ) 0 1 (fun t ↦ 4 * t ^ (1 - (3 / 4 : ℝ))) ∧
    ¬ (∃ G > (0 : ℝ), ∃ T > (0 : ℝ), ∀ t ≥ T,
      ‖klX t - 0‖ ≤ G * t ^ ((1 - 2 * (3 / 4 : ℝ)) / (1 - (3 / 4 : ℝ)))) := by
  have hstand : StandingAssumptions klPhi1 (0 : ℝ → ℝ) id 1 univ :=
    standingAssumptions_coe_convex klPhi1Real_convex klPhi1Real_cont
      (ContinuousLinearMap.id ℝ ℝ) 1
  have hIoc_pos : ∀ {a : ℝ}, ∀ᵐ t ∂(volume.restrict (Ici a)), t ≠ a := fun {a} ↦ by
    rw [ae_restrict_iff' measurableSet_Ici]
    filter_upwards [show ∀ᵐ t : ℝ, t ≠ a by simp [ae_iff, measure_singleton]] with t h _
    exact h
  have hnewton : IsNewtonSolution klPhi1 (0 : ℝ → ℝ) id 1 klX := by
    rw [isNewtonSolution_iff]
    refine ⟨by rw [klX_of_nonneg le_rfl]; norm_num, fun b hb ↦ klX_ac b hb,
      fun t ↦ (klX t) ^ 3, 0, fun b hb ↦ ⟨?_, memLp_const (0 : ℝ)⟩, ?_⟩
    · have hcont : ContinuousOn (fun s : ℝ ↦ (1 + 2 * s) ^ (-(3 / 2 : ℝ))) (Icc 0 b) :=
        ContinuousOn.rpow_const
          (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
          fun s hs ↦ Or.inl (by linarith [hs.1] : (1 + 2 * s : ℝ) ≠ 0)
      exact (hcont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Icc
        Subset.rfl 2).ae_eq (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦
          (klX_pow_three hs.1).symm)
    · filter_upwards [ae_restrict_mem measurableSet_Ici, hIoc_pos] with t ht hne
      have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm hne)
      refine ⟨by rw [klPhi1_subdiff]; exact mem_singleton _,
        by rw [VariationalAnalysis.clarkeGradSubdiff_zero]; exact mem_singleton _, ?_⟩
      have hgd := graphicalDerivSingle_comp_hasDerivAt (F := (id : ℝ → ℝ))
        ⟨1, univ, univ_mem, LipschitzWith.id.lipschitzOnWith⟩ (klX_hasDerivAt ht_pos)
        (klX_hasDerivAt ht_pos)
      rw [graphicalDerivSingle_def, (klX_hasDerivAt ht_pos).deriv, hgd, mem_singleton_iff]
      change -((klX t) ^ 3 + 0) = -(klX t) ^ 3; ring
  have hener : IsEnergeticWith klPhi1 (0 : ℝ → ℝ) id 1 1 klX := by
    rw [isEnergeticWith_iff]
    refine ⟨hnewton, one_pos, fun b hb ↦ ?_, fun s t hs hst ↦ ?_⟩
    · have hcont : ContinuousOn (fun τ : ℝ ↦ -(1 + 2 * τ) ^ (-(3 / 2 : ℝ))) (Icc 0 b) :=
        ContinuousOn.neg (ContinuousOn.rpow_const
          (continuous_const.add (continuous_const.mul continuous_id)).continuousOn fun τ hτ ↦
            Or.inl (by linarith [hτ.1] : (1 + 2 * τ : ℝ) ≠ 0))
      refine (hcont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Icc
        Subset.rfl 2).ae_eq ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae (show ∀ᵐ τ : ℝ, τ ≠ 0 by simp [ae_iff, measure_singleton])] with
        τ hτ hτ0
      rw [(klX_hasDerivAt (lt_of_le_of_ne hτ.1 (Ne.symm hτ0))).deriv, klX_pow_three hτ.1]
    · have hphi_deriv : ∀ τ ∈ uIcc s t,
          HasDerivAt (fun r : ℝ ↦ ((1 + 2 * r) ^ (-(1 / 2 : ℝ))) ^ 4 / 4)
            (-((1 + 2 * τ) ^ (-(3 / 2 : ℝ))) ^ 2) τ := fun τ hτ ↦ by
        have hτ0 : -1 / 2 < τ := by linarith [hs, ((uIcc_of_le hst).subset hτ).1]
        have hd := ((klX_base_hasDerivAt hτ0).pow 4).div_const 4
        refine hd.congr_deriv ?_
        have hpow3 : ((1 + 2 * τ) ^ (-(1 / 2 : ℝ))) ^ 3 = (1 + 2 * τ) ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by linarith : 0 ≤ 1 + 2 * τ)]
          norm_num
        rw [show (4 : Nat) - 1 = 3 from rfl, hpow3]; norm_num; ring
      have hint_sq : IntervalIntegrable
          (fun τ : ℝ ↦ ((1 + 2 * τ) ^ (-(3 / 2 : ℝ))) ^ 2) volume s t :=
        ((ContinuousOn.rpow_const
          (continuous_const.add (continuous_const.mul continuous_id)).continuousOn fun τ hτ ↦
            Or.inl (by linarith [hs, hτ.1] : (1 + 2 * τ : ℝ) ≠ 0)).pow
          2).intervalIntegrable_of_Icc hst
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hphi_deriv hint_sq.neg
      have hint_eq : ∫ τ in s..t, ‖deriv klX τ‖ ^ 2 =
          ∫ τ in s..t, ((1 + 2 * τ) ^ (-(3 / 2 : ℝ))) ^ 2 := by
        refine intervalIntegral.integral_congr_ae ?_
        rw [uIoc_of_le hst]
        exact Eventually.of_forall fun τ hτ ↦ by
          have hτ0 : 0 < τ := lt_of_le_of_lt hs hτ.1
          rw [(klX_hasDerivAt hτ0).deriv, klX_pow_three hτ0.le, Real.norm_eq_abs, sq_abs, neg_sq]
      simp only [objFun_apply, klPhi1, klPhi1Real, Pi.zero_apply, EReal.coe_zero, add_zero]
      rw [← EReal.coe_add, EReal.coe_le_coe_iff, one_mul, hint_eq,
        ← neg_neg (∫ τ in s..t, ((1 + 2 * τ) ^ (-(3 / 2 : ℝ))) ^ 2),
        ← intervalIntegral.integral_neg, hftc, klX_of_nonneg (hs.trans hst), klX_of_nonneg hs]
      linarith
  have homega : (0 : ℝ) ∈ omegaLimitSet klX := by
    rw [mem_omegaLimitSet_iff]
    refine ⟨fun n ↦ (n : ℝ), fun n ↦ Nat.cast_nonneg n, tendsto_natCast_atTop_atTop, ?_⟩
    rw [show (fun n : ℕ ↦ klX (n : ℝ)) = fun n : ℕ ↦ (1 + 2 * (n : ℝ)) ^ (-(1 / 2 : ℝ)) from
      funext fun n ↦ klX_of_nonneg (Nat.cast_nonneg n)]
    exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos))
  have hkl : IsStructuredKLWith klPhi1 (0 : ℝ → ℝ) 0 1 (fun t ↦ 4 * t ^ (1 - (3 / 4 : ℝ))) := by
    rw [show (fun t : ℝ ↦ (4 : ℝ) * t ^ (1 - (3 / 4 : ℝ))) = klPsi from rfl,
      isStructuredKLWith_iff]
    refine ⟨fun _ ↦ EReal.coe_ne_bot _, objFun_ne_top_iff.2 (EReal.coe_ne_top _), one_pos,
      by dsimp [klPsi]; norm_num, fun t ht ↦ by
        dsimp [klPsi]; exact mul_nonneg (by norm_num) (Real.rpow_nonneg ht.1 _),
      continuousOn_const.mul
        (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 - 3 / 4)).continuousOn,
      ((Real.concaveOn_rpow (by norm_num : (0 : ℝ) ≤ 1 - 3 / 4)
        (by norm_num : 1 - (3 / 4 : ℝ) ≤ 1)).smul (by norm_num : (0 : ℝ) ≤ 4)).subset
        Icc_subset_Ici_self (convex_Icc 0 1),
      fun t ht ↦
        ((Real.contDiffAt_rpow_const_of_ne ht.1.ne').const_smul (4 : ℝ)).contDiffWithinAt,
      fun t ht ↦ by rw [(klPsi_hasDerivAt ht.1).deriv]; exact Real.rpow_pos_of_pos ht.1 _, ?_⟩
    intro z _ _ hlt hub
    have hset : {v : ℝ | ∃ v₁ ∈ VariationalAnalysis.innerErealClarkeSubdiff klPhi1 z,
        ∃ v₂ ∈ VariationalAnalysis.clarkeGradSubdiff (0 : ℝ → ℝ) z, v = v₁ + v₂} = {z ^ 3} := by
      ext v; simp [klPhi1_subdiff, VariationalAnalysis.clarkeGradSubdiff_zero]
    rw [hset, Metric.infDist_singleton, dist_zero_left, Real.norm_eq_abs, abs_pow]
    simp only [objFun_apply, klPhi1, klPhi1Real, Pi.zero_apply, EReal.coe_zero, add_zero,
      EReal.toReal_coe] at hlt hub ⊢
    norm_num at hlt hub ⊢
    have hlt4 : 0 < z ^ 4 / 4 := by linarith
    have hz_ne : z ≠ 0 := by intro h; subst h; norm_num at hlt4
    rw [(klPsi_hasDerivAt hlt4).deriv]
    have hle_z4 : z ^ 4 / 4 ≤ |z| ^ 4 := by
      rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ z ^ 4)]
      linarith [pow_nonneg (abs_nonneg z) 4]
    have hrpow_le := Real.rpow_le_rpow_of_nonpos hlt4 hle_z4 (by norm_num : -(3 / 4 : ℝ) ≤ 0)
    have hpow_id : (|z| ^ 4) ^ (-(3 / 4 : ℝ)) = (|z| ^ 3)⁻¹ := by
      rw [← Real.rpow_natCast (|z|) 4, ← Real.rpow_mul (abs_nonneg z)]
      norm_num
    have hz_abs_pos : 0 < |z| ^ 3 := pow_pos (abs_pos.2 hz_ne) 3
    calc (1 : ℝ) = (|z| ^ 3)⁻¹ * |z| ^ 3 := (inv_mul_cancel₀ hz_abs_pos.ne').symm
      _ = (|z| ^ 4) ^ (-(3 / 4 : ℝ)) * |z| ^ 3 := by rw [hpow_id]
      _ ≤ (z ^ 4 / 4) ^ (-(3 / 4 : ℝ)) * |z| ^ 3 :=
        mul_le_mul_of_nonneg_right hrpow_le hz_abs_pos.le
  refine ⟨hstand, hener, homega, by norm_num, by norm_num, hkl, ?_⟩
  rintro ⟨G, hG, T, hT, hbound⟩
  let t : ℝ := max T (max 1 (4 * G ^ 2 + 4))
  have ht_T : T ≤ t := le_max_left _ _
  have ht_1 : 1 ≤ t := (le_max_left _ _).trans (le_max_right _ _)
  have ht_G : 4 * G ^ 2 + 4 ≤ t := (le_max_right _ _).trans (le_max_right _ _)
  have ht_pos : 0 < t := by linarith
  have hbt := hbound t ht_T
  rw [sub_zero, Real.norm_eq_abs, klX_of_nonneg ht_pos.le,
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
    show (1 - 2 * (3 / 4 : ℝ)) / (1 - (3 / 4 : ℝ)) = -2 by norm_num,
    Real.rpow_neg ht_pos.le, Real.rpow_neg (by linarith : 0 ≤ 1 + 2 * t),
    Real.rpow_two, ← Real.sqrt_eq_rpow] at hbt
  have hsq : t ^ 4 ≤ G ^ 2 * (1 + 2 * t) := by
    have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ (Real.sqrt (1 + 2 * t))⁻¹) hbt 2
    rw [inv_pow, Real.sq_sqrt (by linarith), mul_pow, inv_pow,
      inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 + 2 * t)] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (t ^ 2) ^ 2)
    have hinv : ((t ^ 2) ^ 2)⁻¹ * (t ^ 2) ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
    have hrew : G ^ 2 * ((t ^ 2) ^ 2)⁻¹ * (1 + 2 * t) * (t ^ 2) ^ 2 =
        G ^ 2 * (1 + 2 * t) * (((t ^ 2) ^ 2)⁻¹ * (t ^ 2) ^ 2) := by ring
    nlinarith
  have h3t : t ^ 4 ≤ 3 * G ^ 2 * t := hsq.trans (by nlinarith [sq_nonneg G])
  have ht3 : t ^ 3 ≤ 3 * G ^ 2 := by nlinarith
  have ht3_ge : t ≤ t ^ 3 := by nlinarith [sq_nonneg t]
  linarith

/-- Joint satisfiability (non-vacuity) of all hypotheses of literal `Coro-KL (c)`. -/
theorem nonvacuity_coro_KL_literal_c :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : FiniteDimensional ℝ E) (φ₁ : E → EReal) (φ₂ : E → ℝ) (F : E → E)
      (x₀ : E) (Ω : Set E) (ρ : ℝ) (x : ℝ → E) (xStar : E) (η M θ : ℝ),
      StandingAssumptions φ₁ φ₂ F x₀ Ω ∧
      IsEnergeticWith φ₁ φ₂ F x₀ ρ x ∧
      xStar ∈ omegaLimitSet x ∧
      0 < M ∧
      θ ∈ Ioo (1 / 2 : ℝ) 1 ∧
      IsStructuredKLWith φ₁ φ₂ xStar η (fun t ↦ M * t ^ (1 - θ)) :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, klPhi1, 0, id, 1, univ, 1, klX, 0, 1, 4,
    3 / 4, kl_witness_data.1, kl_witness_data.2.1, kl_witness_data.2.2.1,
    kl_witness_data.2.2.2.1, kl_witness_data.2.2.2.2.1, kl_witness_data.2.2.2.2.2.1⟩

/-- Disproof of the literal `Coro-KL (c)` convergence rate with exponent `(1 - 2 * θ) / (1 - θ)`
under every hypothesis of `thm-KL` and `Coro-KL`. -/
theorem disproof_coro_KL_literal_c :
    ¬ (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        (φ₁ : E → EReal) (φ₂ : E → ℝ) (F : E → E) (x₀ : E) (Ω : Set E) (ρ : ℝ)
        (x : ℝ → E) (xStar : E) (η M θ : ℝ),
        StandingAssumptions φ₁ φ₂ F x₀ Ω →
        IsEnergeticWith φ₁ φ₂ F x₀ ρ x →
        xStar ∈ omegaLimitSet x →
        0 < M →
        θ ∈ Ioo (1 / 2 : ℝ) 1 →
        IsStructuredKLWith φ₁ φ₂ xStar η (fun t ↦ M * t ^ (1 - θ)) →
        ∃ G > (0 : ℝ), ∃ T > (0 : ℝ), ∀ t ≥ T,
          ‖x t - xStar‖ ≤ G * t ^ ((1 - 2 * θ) / (1 - θ))) := by
  intro h
  obtain ⟨h1, h2, h3, h4, h5, h6, hnot⟩ := kl_witness_data
  exact hnot (h ℝ klPhi1 0 id 1 univ 1 klX 0 1 4 (3 / 4) h1 h2 h3 h4 h5 h6)

end CoroKLCounterexample

section Uniq1CounterexamplePrefix

private abbrev E₃ := EuclideanSpace ℝ (Fin 3)

private noncomputable def mkE₃ (a b c : ℝ) : E₃ :=
  a • EuclideanSpace.single (0 : Fin 3) 1 +
    b • EuclideanSpace.single (1 : Fin 3) 1 +
    c • EuclideanSpace.single (2 : Fin 3) 1

private lemma mkE₃_0 (a b c : ℝ) : (mkE₃ a b c) 0 = a := by simp [mkE₃]
private lemma mkE₃_1 (a b c : ℝ) : (mkE₃ a b c) 1 = b := by simp [mkE₃]
private lemma mkE₃_2 (a b c : ℝ) : (mkE₃ a b c) 2 = c := by simp [mkE₃]
private lemma mkE₃_zero : mkE₃ 0 0 0 = 0 := by simp [mkE₃]

private lemma mkE₃_decomp (z : E₃) : z = mkE₃ (z 0) (z 1) (z 2) := by
  ext i; fin_cases i <;> simp [mkE₃]

private lemma mkE₃_inner (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    ⟪mkE₃ a₁ b₁ c₁, mkE₃ a₂ b₂ c₂⟫_ℝ = a₁ * a₂ + b₁ * b₂ + c₁ * c₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three, mkE₃_0, mkE₃_1, mkE₃_2, mkE₃_0, mkE₃_1, mkE₃_2]
  simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma mkE₃_norm_sq (a b c : ℝ) : ‖mkE₃ a b c‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, mkE₃_inner]; ring

private lemma mkE₃_sub (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    mkE₃ a₁ b₁ c₁ - mkE₃ a₂ b₂ c₂ = mkE₃ (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) := by
  ext i; fin_cases i <;> simp [mkE₃]

private lemma hasDerivAt_mkE₃ {a b c : ℝ → ℝ} {a' b' c' t : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) (hc : HasDerivAt c c' t) :
    HasDerivAt (fun s ↦ mkE₃ (a s) (b s) (c s)) (mkE₃ a' b' c') t := by
  unfold mkE₃; exact ((ha.smul_const _).add (hb.smul_const _)).add (hc.smul_const _)

private lemma continuous_mkE₃ {a b c : ℝ → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous (fun s ↦ mkE₃ (a s) (b s) (c s)) := by
  unfold mkE₃
  exact ((ha.smul continuous_const).add (hb.smul continuous_const)).add (hc.smul continuous_const)

private noncomputable def ceT : ℝ := 1 / 20
private noncomputable def ceBeta : ℝ := 4
private noncomputable def ceOmega : ℝ := 2
private noncomputable def ceEps : ℝ := 1 / 20
private noncomputable def ceQdotCoeff : ℝ := ceEps ^ 2 * (4 + ceOmega ^ 2) / 3
private noncomputable def ceCPos : ℝ := ceEps ^ 2 * (ceBeta * ceOmega - 2)
private noncomputable def ceC : ℝ := ceQdotCoeff + ceCPos / 2

private noncomputable def ceFLM : E₃ →ₗ[ℝ] E₃ where
  toFun z := mkE₃ (z 0) (z 1 - ceBeta * z 2) (ceBeta * z 1 + z 2)
  map_add' x y := by ext i; fin_cases i <;> simp [mkE₃_0, mkE₃_1, mkE₃_2] <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp [mkE₃_0, mkE₃_1, mkE₃_2] <;> ring

private noncomputable def ceF : E₃ →L[ℝ] E₃ := ceFLM.toContinuousLinearMap

private lemma ceF_apply (a b c : ℝ) :
    ceF (mkE₃ a b c) = mkE₃ a (b - ceBeta * c) (ceBeta * b + c) := by
  change ceFLM (mkE₃ a b c) = _; simp [ceFLM, mkE₃_0, mkE₃_1, mkE₃_2]

private lemma ceF_inner_self (z : E₃) : ⟪ceF z, z⟫_ℝ = ‖z‖ ^ 2 := by
  set a := z 0; set b := z 1; set c := z 2
  have hz : z = mkE₃ a b c := mkE₃_decomp z
  rw [hz, ceF_apply, mkE₃_inner, mkE₃_norm_sq]; ring

private noncomputable def ceU2 (t : ℝ) : ℝ := t - t ^ 2 / 2
private noncomputable def ceDU2 (t : ℝ) : ℝ := 1 - t
private noncomputable def ceF2 (t : ℝ) : ℝ := ((1 - t) ^ 3 - 1) / 3
private noncomputable def ceU1 (t : ℝ) : ℝ := ceU2 t - ceC * t ^ 3
private noncomputable def ceDU1 (t : ℝ) : ℝ := 1 - t - 3 * ceC * t ^ 2
private noncomputable def ceF1 (t : ℝ) : ℝ :=
  ceF2 t + 2 * ceC * t ^ 3 - (3 / 2) * ceC * t ^ 4 -
    (9 / 5) * ceC ^ 2 * t ^ 5 - ceQdotCoeff * t ^ 3

private noncomputable def cePhase (t : ℝ) : ℂ :=
  Complex.exp (((ceOmega * Real.log t : ℝ) : ℂ) * Complex.I)

private noncomputable def ceQC (t : ℝ) : ℂ :=
  if t ≤ 0 then 0 else ((ceEps * t ^ 2 : ℝ) : ℂ) * cePhase t

private noncomputable def ceDQC (t : ℝ) : ℂ :=
  if t ≤ 0 then 0 else ((ceEps * t : ℝ) : ℂ) * (2 + (ceOmega : ℂ) * Complex.I) * cePhase t

private noncomputable def ceDDQC (t : ℝ) : ℂ :=
  (ceEps : ℂ) * (2 + (ceOmega : ℂ) * Complex.I) * (1 + (ceOmega : ℂ) * Complex.I) * cePhase t

private noncomputable def ceX1 (t : ℝ) : E₃ := mkE₃ (ceU1 t) (ceQC t).re (ceQC t).im
private noncomputable def ceDX1 (t : ℝ) : E₃ := mkE₃ (ceDU1 t) (ceDQC t).re (ceDQC t).im
private noncomputable def ceX2 (t : ℝ) : E₃ := mkE₃ (ceU2 t) 0 0
private noncomputable def ceDX2 (t : ℝ) : E₃ := mkE₃ (ceDU2 t) 0 0
private noncomputable def ceV1 (t : ℝ) : E₃ := -ceF (ceDX1 t)
private noncomputable def ceV2 (t : ℝ) : E₃ := -ceF (ceDX2 t)

private lemma cePhase_norm (t : ℝ) : ‖cePhase t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (ceOmega * Real.log t)

private lemma ceQC_of_pos {t : ℝ} (ht : 0 < t) :
    ceQC t = ((ceEps * t ^ 2 : ℝ) : ℂ) * cePhase t :=
  ite_eq_right_iff.mpr fun h ↦ absurd ht h.not_gt

private lemma ceDQC_of_pos {t : ℝ} (ht : 0 < t) :
    ceDQC t = ((ceEps * t : ℝ) : ℂ) * (2 + (ceOmega : ℂ) * Complex.I) * cePhase t :=
  ite_eq_right_iff.mpr fun h ↦ absurd ht h.not_gt

private lemma ceQC_norm_le (t : ℝ) : ‖ceQC t‖ ≤ ceEps * t ^ 2 := by
  by_cases ht : t ≤ 0
  · rw [show ceQC t = 0 from ite_eq_left_iff.mpr fun h ↦ absurd ht h, norm_zero]
    exact mul_nonneg (by norm_num [ceEps]) (sq_nonneg t)
  · rw [ceQC_of_pos (lt_of_not_ge ht), norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (mul_nonneg (by norm_num [ceEps]) (sq_nonneg t)), cePhase_norm, mul_one]

private lemma ceDQC_norm_sq {t : ℝ} (ht : 0 ≤ t) :
    ‖ceDQC t‖ ^ 2 = ceEps ^ 2 * t ^ 2 * (4 + ceOmega ^ 2) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [ceDQC]
  · rw [ceDQC_of_pos ht_pos, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (mul_nonneg (by norm_num [ceEps]) ht_pos.le), cePhase_norm, mul_one, mul_pow,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp; ring

private lemma ceDQC_norm_le (t : ℝ) : ‖ceDQC t‖ ≤ ceEps * 3 * |t| := by
  by_cases ht : t ≤ 0
  · rw [show ceDQC t = 0 from ite_eq_left_iff.mpr fun h ↦ absurd ht h, norm_zero]
    exact mul_nonneg (by norm_num [ceEps]) (abs_nonneg t)
  · refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num [ceEps]) (abs_nonneg t))
    rw [ceDQC_norm_sq (lt_of_not_ge ht).le, mul_pow, mul_pow, sq_abs, show ceOmega = 2 from rfl]
    nlinarith [sq_nonneg ceEps, sq_nonneg t]

private lemma cePhase_hasDerivAt {t : ℝ} (ht : 0 < t) :
    HasDerivAt cePhase (cePhase t * (((ceOmega * t⁻¹ : ℝ) : ℂ) * Complex.I)) t :=
  ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
    ((Real.hasDerivAt_log ht.ne').const_mul ceOmega)).mul_const Complex.I).cexp

private lemma ceQC_hasDerivAt (t : ℝ) : HasDerivAt ceQC (ceDQC t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [show ceDQC t = 0 from ite_eq_left_iff.mpr fun h ↦ absurd ht.le h]
    exact (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds ht) fun s hs ↦
        ite_eq_left_iff.mpr fun h ↦ absurd hs.le h)
  · rw [show ceDQC 0 = 0 by simp [ceDQC], hasDerivAt_iff_isLittleO_nhds_zero,
      Asymptotics.isLittleO_iff]
    intro c hc
    have hce : (0 : ℝ) < ceEps := by norm_num [ceEps]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hc hce)] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    rw [zero_add, show ceQC 0 = 0 by simp [ceQC], sub_zero, smul_zero, sub_zero, Real.norm_eq_abs]
    calc ‖ceQC h‖ ≤ ceEps * h ^ 2 := ceQC_norm_le h
      _ = ceEps * |h| * |h| := by rw [← sq_abs]; ring
      _ ≤ c * |h| := mul_le_mul_of_nonneg_right
          (by rw [lt_div_iff₀ hce, mul_comm] at hh; exact hh.le) (abs_nonneg h)
  · have hp0 : HasDerivAt (fun s : ℝ ↦ ceEps * s ^ 2) (ceEps * (2 * t)) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul ceEps).congr_deriv (by norm_num)
    have hprod :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hp0).mul (cePhase_hasDerivAt ht)
    simp only [Function.comp_def, Complex.ofRealCLM_apply] at hprod
    have hdeq : ((ceEps * (2 * t) : ℝ) : ℂ) * cePhase t +
        ((ceEps * t ^ 2 : ℝ) : ℂ) * (cePhase t * (((ceOmega * t⁻¹ : ℝ) : ℂ) * Complex.I)) =
        ceDQC t := by
      rw [ceDQC_of_pos ht]
      have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
      push_cast; field_simp
    rw [hdeq] at hprod
    exact hprod.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun _ hs ↦ ceQC_of_pos hs)

private lemma ceDQC_hasDerivAt {t : ℝ} (ht : 0 < t) : HasDerivAt ceDQC (ceDDQC t) t := by
  have hl0 : HasDerivAt (fun s : ℝ ↦ ceEps * s) ceEps t := by
    simpa using (hasDerivAt_id t).const_mul ceEps
  have hprod := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hl0).mul_const
    (2 + (ceOmega : ℂ) * Complex.I)).mul (cePhase_hasDerivAt ht)
  simp only [Function.comp_def, Complex.ofRealCLM_apply] at hprod
  have hdeq : (ceEps : ℂ) * (2 + (ceOmega : ℂ) * Complex.I) * cePhase t +
      ((ceEps * t : ℝ) : ℂ) * (2 + (ceOmega : ℂ) * Complex.I) *
        (cePhase t * (((ceOmega * t⁻¹ : ℝ) : ℂ) * Complex.I)) = ceDDQC t := by
    dsimp [ceDDQC]
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
    push_cast; field_simp
  rw [hdeq] at hprod
  exact hprod.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun _ hs ↦ ceDQC_of_pos hs)

private lemma ceDQC_continuous : Continuous ceDQC := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℂ)) t).congr
      (Filter.eventually_of_mem (Iio_mem_nhds ht) fun s hs ↦
        (ite_eq_left_iff.mpr fun h ↦ absurd hs.le h).symm)
  · rw [ContinuousAt, show ceDQC 0 = 0 by simp [ceDQC], tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun s ↦ by simpa using ceDQC_norm_le s) ?_
    have hc : Continuous fun s : ℝ ↦ ceEps * 3 * |s| := continuous_const.mul continuous_abs
    simpa using hc.tendsto 0
  · exact (ceDQC_hasDerivAt ht).continuousAt

private lemma ceQ_cross {s : ℝ} (hs : 0 ≤ s) :
    ⟪ceF (mkE₃ 0 (ceDQC s).re (ceDQC s).im), mkE₃ 0 (ceQC s).re (ceQC s).im⟫_ℝ =
      -ceCPos * s ^ 3 := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp [ceQC, ceDQC, mkE₃_zero]
  · rw [ceF_apply, mkE₃_inner]
    have hre : 0 * 0 + ((ceDQC s).re - ceBeta * (ceDQC s).im) * (ceQC s).re +
        (ceBeta * (ceDQC s).re + (ceDQC s).im) * (ceQC s).im =
        (starRingEnd ℂ (ceDQC s) * ceQC s * (1 - (ceBeta : ℂ) * Complex.I)).re := by
      simp [Complex.mul_re, Complex.mul_im]; ring
    have hconj : starRingEnd ℂ (cePhase s) * cePhase s = 1 := by
      rw [mul_comm, Complex.mul_conj', cePhase_norm]; norm_num
    have hprod : starRingEnd ℂ (ceDQC s) * ceQC s * (1 - (ceBeta : ℂ) * Complex.I) =
        ((ceEps ^ 2 * s ^ 3 : ℝ) : ℂ) *
          ((2 - (ceOmega : ℂ) * Complex.I) * (1 - (ceBeta : ℂ) * Complex.I)) := by
      rw [ceDQC_of_pos hs_pos, ceQC_of_pos hs_pos]
      simp only [map_mul, Complex.conj_ofReal, map_add, Complex.conj_I, Complex.conj_ofNat]
      calc ((ceEps * s : ℝ) : ℂ) * (2 + (ceOmega : ℂ) * -Complex.I) *
              (starRingEnd ℂ) (cePhase s) * (((ceEps * s ^ 2 : ℝ) : ℂ) * cePhase s) *
            (1 - (ceBeta : ℂ) * Complex.I)
          = (((ceEps * s : ℝ) : ℂ) * ((ceEps * s ^ 2 : ℝ) : ℂ)) *
              (starRingEnd ℂ (cePhase s) * cePhase s) *
              ((2 - (ceOmega : ℂ) * Complex.I) * (1 - (ceBeta : ℂ) * Complex.I)) := by ring
        _ = ((ceEps ^ 2 * s ^ 3 : ℝ) : ℂ) *
              ((2 - (ceOmega : ℂ) * Complex.I) * (1 - (ceBeta : ℂ) * Complex.I)) := by
            rw [hconj, mul_one]; push_cast; ring
    rw [hre, hprod]
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im, ceCPos]
    ring

private lemma ceDQC_lip {r s : ℝ} (hr : r ∈ Icc 0 ceT) (hs : s ∈ Icc 0 ceT) :
    ‖ceDQC r - ceDQC s‖ ≤ 7 * ceEps * |r - s| := by
  have hbound : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ ceT →
      ‖ceDQC b - ceDQC a‖ ≤ 7 * ceEps * (b - a) := by
    intro a b ha hab _
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [sub_zero, show ceDQC 0 = 0 by simp [ceDQC], sub_zero]
      refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num [ceEps]) hab)
      rw [ceDQC_norm_sq hab, show ceOmega = 2 from rfl]
      nlinarith [sq_nonneg ceEps, sq_nonneg b]
    · have hderiv : ∀ x ∈ Icc a b, HasDerivWithinAt ceDQC (ceDDQC x) (Icc a b) x :=
        fun x hx ↦ (ceDQC_hasDerivAt (lt_of_lt_of_le ha_pos hx.1)).hasDerivWithinAt
      have hnorm : ∀ x ∈ Ico a b, ‖ceDDQC x‖ ≤ 7 * ceEps := fun x _ ↦ by
        refine le_of_sq_le_sq ?_ (by norm_num [ceEps])
        dsimp [ceDDQC]
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by norm_num [ceEps] : 0 ≤ ceEps), cePhase_norm, mul_one,
          mul_pow, mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
          Complex.add_im, Complex.im_ofNat, Complex.mul_im, zero_add, Complex.one_re,
          Complex.one_im, show ceOmega = 2 from rfl]
        nlinarith [sq_nonneg ceEps]
      exact norm_image_sub_le_of_norm_deriv_le_segment' hderiv hnorm b (right_mem_Icc.2 hab)
  rcases le_total r s with hrs | hsr
  · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.2 hrs), neg_sub]; exact hbound hr.1 hrs hs.2
  · rw [abs_of_nonneg (sub_nonneg.2 hsr)]; exact hbound hs.1 hsr hr.2

private lemma ceX1_hasDerivAt (t : ℝ) : HasDerivAt ceX1 (ceDX1 t) t :=
  hasDerivAt_mkE₃
    ((hasDerivAt_id t |>.sub ((hasDerivAt_pow 2 t).div_const 2)).sub
      ((hasDerivAt_pow 3 t).const_mul ceC) |>.congr_deriv (by dsimp [ceDU1]; ring))
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (ceQC_hasDerivAt t))
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (ceQC_hasDerivAt t))

private lemma ceX2_hasDerivAt (t : ℝ) : HasDerivAt ceX2 (ceDX2 t) t :=
  hasDerivAt_mkE₃
    (((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv
      (by dsimp [ceDU2]; ring))
    (hasDerivAt_const t 0) (hasDerivAt_const t 0)

private lemma ceDX1_continuous : Continuous ceDX1 :=
  continuous_mkE₃ (by fun_prop [ceDU1]) (Complex.continuous_re.comp ceDQC_continuous)
    (Complex.continuous_im.comp ceDQC_continuous)

private lemma ceV1_continuous : Continuous ceV1 := ceF.continuous.neg.comp ceDX1_continuous

private lemma ceDX2_continuous : Continuous ceDX2 :=
  continuous_mkE₃ (by fun_prop [ceDU2]) continuous_const continuous_const

private lemma ceV2_continuous : Continuous ceV2 := ceF.continuous.neg.comp ceDX2_continuous

private lemma ceF2_hasDerivAt (t : ℝ) : HasDerivAt ceF2 (⟪ceV2 t, ceDX2 t⟫_ℝ) t := by
  have hd2 :=
    ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).pow 3).sub_const 1).div_const 3
  refine hd2.congr_deriv ?_
  rw [show ⟪ceV2 t, ceDX2 t⟫_ℝ = -‖ceDX2 t‖ ^ 2 by
      dsimp [ceV2]; rw [inner_neg_left, ceF_inner_self],
    show ceDX2 t = mkE₃ (ceDU2 t) 0 0 from rfl, mkE₃_norm_sq]
  dsimp [ceDU2]; ring

private lemma ceF1_hasDerivAt {t : ℝ} (ht : 0 ≤ t) : HasDerivAt ceF1 (⟪ceV1 t, ceDX1 t⟫_ℝ) t := by
  have hd_poly : HasDerivAt
      (fun s : ℝ ↦ 2 * ceC * s ^ 3 - (3 / 2) * ceC * s ^ 4 -
        (9 / 5) * ceC ^ 2 * s ^ 5 - ceQdotCoeff * s ^ 3)
      (6 * ceC * t ^ 2 - 6 * ceC * t ^ 3 - 9 * ceC ^ 2 * t ^ 4 - 3 * ceQdotCoeff * t ^ 2) t :=
    ((((hasDerivAt_pow 3 t).const_mul (2 * ceC)).sub
      ((hasDerivAt_pow 4 t).const_mul ((3 / 2) * ceC))).sub
      ((hasDerivAt_pow 5 t).const_mul ((9 / 5) * ceC ^ 2))).sub
      ((hasDerivAt_pow 3 t).const_mul ceQdotCoeff) |>.congr_deriv (by ring)
  have hsum := (ceF2_hasDerivAt t).add hd_poly
  have hfn : ceF1 = ceF2 + fun s ↦ 2 * ceC * s ^ 3 - (3 / 2) * ceC * s ^ 4 -
      (9 / 5) * ceC ^ 2 * s ^ 5 - ceQdotCoeff * s ^ 3 := by
    ext s; dsimp [ceF1]; ring
  rw [hfn]
  refine hsum.congr_deriv ?_
  rw [show ⟪ceV2 t, ceDX2 t⟫_ℝ = -(ceDU2 t) ^ 2 by
      dsimp [ceV2, ceDX2]; rw [inner_neg_left, ceF_inner_self, mkE₃_norm_sq]; ring,
    show ⟪ceV1 t, ceDX1 t⟫_ℝ = -‖ceDX1 t‖ ^ 2 by
      dsimp [ceV1]; rw [inner_neg_left, ceF_inner_self],
    show ceDX1 t = mkE₃ (ceDU1 t) (ceDQC t).re (ceDQC t).im from rfl, mkE₃_norm_sq,
    add_assoc,
    show (ceDQC t).re ^ 2 + (ceDQC t).im ^ 2 = ‖ceDQC t‖ ^ 2 by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring,
    ceDQC_norm_sq ht]
  dsimp [ceDU1, ceDU2, ceQdotCoeff]; ring

private lemma ceF2_bounds {t : ℝ} (ht : t ∈ Icc 0 ceT) : -1 < ceF2 t ∧ ceF2 t ≤ 0 := by
  rcases ht with ⟨ht0, htT⟩; dsimp [ceF2, ceT] at *
  have h1 : (19 / 20 : ℝ) ^ 3 ≤ (1 - t) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
  have h2 : (1 - t) ^ 3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  constructor <;> linarith

private lemma ceF1_bounds {t : ℝ} (ht : t ∈ Icc 0 ceT) : -1 < ceF1 t ∧ ceF1 t ≤ 1 := by
  have ⟨hf2_lo, hf2_hi⟩ := ceF2_bounds ht
  rcases ht with ⟨ht0, htT⟩; dsimp [ceT] at htT
  have hC : ceC = 17 / 1200 := by norm_num [ceC, ceQdotCoeff, ceCPos, ceEps, ceOmega, ceBeta]
  have hq : ceQdotCoeff = 1 / 150 := by norm_num [ceQdotCoeff, ceEps, ceOmega]
  have ht3 : 0 ≤ t ^ 3 ∧ t ^ 3 ≤ (1 / 20 : ℝ) ^ 3 :=
    ⟨pow_nonneg ht0 3, pow_le_pow_left₀ ht0 htT 3⟩
  have ht4 : 0 ≤ t ^ 4 ∧ t ^ 4 ≤ (1 / 20 : ℝ) ^ 4 :=
    ⟨pow_nonneg ht0 4, pow_le_pow_left₀ ht0 htT 4⟩
  have ht5 : 0 ≤ t ^ 5 ∧ t ^ 5 ≤ (1 / 20 : ℝ) ^ 5 :=
    ⟨pow_nonneg ht0 5, pow_le_pow_left₀ ht0 htT 5⟩
  dsimp [ceF1]; rw [hC, hq]; constructor <;> nlinarith

private lemma ceX_norm_le_one (i : Bool) {t : ℝ} (ht : t ∈ Icc 0 ceT) :
    ‖if i then ceX1 t else ceX2 t‖ ≤ 1 := by
  rcases ht with ⟨ht0, htT⟩; dsimp [ceT] at htT
  cases i
  · have hu2 : |ceU2 t| ≤ 1 := by dsimp [ceU2]; rw [abs_le]; constructor <;> nlinarith
    refine le_of_sq_le_sq ?_ zero_le_one
    dsimp [ceX2]; rw [mkE₃_norm_sq, ← sq_abs (ceU2 t)]; nlinarith [abs_nonneg (ceU2 t)]
  · have hC : ceC = 17 / 1200 := by norm_num [ceC, ceQdotCoeff, ceCPos, ceEps, ceOmega, ceBeta]
    have ht3 : 0 ≤ t ^ 3 ∧ t ^ 3 ≤ 1 / 8000 :=
      ⟨pow_nonneg ht0 3, (pow_le_pow_left₀ ht0 htT 3).trans (by norm_num)⟩
    have hu1 : |ceU1 t| ≤ 1 / 10 := by
      dsimp [ceU1, ceU2]; rw [hC, abs_le]; constructor <;> nlinarith
    have hqc : (ceQC t).re ^ 2 + (ceQC t).im ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by
      have h1 : (ceQC t).re ^ 2 + (ceQC t).im ^ 2 = ‖ceQC t‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (ceQC_norm_le t) 2
      have hce : ceEps = 1 / 20 := rfl
      have ht2 : t ^ 2 ≤ 1 / 400 := by nlinarith
      rw [h1]; rw [hce] at h2; nlinarith
    refine le_of_sq_le_sq ?_ zero_le_one
    dsimp [ceX1]; rw [mkE₃_norm_sq, ← sq_abs (ceU1 t)]
    nlinarith [abs_nonneg (ceU1 t)]

private lemma ceV_norm_le_two (i : Bool) {t : ℝ} (ht : t ∈ Icc 0 ceT) :
    ‖if i then ceV1 t else ceV2 t‖ ≤ 2 := by
  rcases ht with ⟨ht0, htT⟩; dsimp [ceT] at htT
  cases i
  · refine le_of_sq_le_sq ?_ zero_le_two
    dsimp [ceV2, ceDX2, ceDU2]; rw [norm_neg, ceF_apply, mkE₃_norm_sq]; nlinarith
  · have hC : ceC = 17 / 1200 := by norm_num [ceC, ceQdotCoeff, ceCPos, ceEps, ceOmega, ceBeta]
    have hdu : (ceDU1 t) ^ 2 ≤ 1 := by
      dsimp [ceDU1]; rw [hC]
      have hlo : 0 ≤ 1 - t - 3 * (17 / 1200) * t ^ 2 := by nlinarith
      have hhi : 1 - t - 3 * (17 / 1200) * t ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hq : (ceDQC t).re ^ 2 + (ceDQC t).im ^ 2 ≤ 1 / 100 := by
      have h1 : (ceDQC t).re ^ 2 + (ceDQC t).im ^ 2 = ‖ceDQC t‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [h1, ceDQC_norm_sq ht0]
      have hco : ceEps ^ 2 * (4 + ceOmega ^ 2) = 1 / 50 := by norm_num [ceEps, ceOmega]
      nlinarith [show ceEps ^ 2 * t ^ 2 * (4 + ceOmega ^ 2) =
          ceEps ^ 2 * (4 + ceOmega ^ 2) * t ^ 2 by ring]
    refine le_of_sq_le_sq ?_ zero_le_two
    dsimp [ceV1, ceDX1]; rw [norm_neg, ceF_apply, mkE₃_norm_sq, show ceBeta = 4 from rfl]
    nlinarith [show ((ceDQC t).re - 4 * (ceDQC t).im) ^ 2 +
        (4 * (ceDQC t).re + (ceDQC t).im) ^ 2 =
        17 * ((ceDQC t).re ^ 2 + (ceDQC t).im ^ 2) by ring]

private noncomputable def ceS (z : E₃) : Set ℝ :=
  {r : ℝ | ∃ i : Bool, ∃ s ∈ Icc (0 : ℝ) ceT,
    r = (if i then ceF1 s else ceF2 s) +
      ⟪if i then ceV1 s else ceV2 s, z - (if i then ceX1 s else ceX2 s)⟫_ℝ}

private lemma ceS_nonempty (z : E₃) : (ceS z).Nonempty :=
  ⟨ceF2 0 + ⟪ceV2 0, z - ceX2 0⟫_ℝ, false, 0, ⟨le_rfl, by norm_num [ceT]⟩, rfl⟩

private lemma ceS_bddAbove (z : E₃) : BddAbove (ceS z) := by
  refine ⟨1 + 2 * (‖z‖ + 1), ?_⟩
  rintro r ⟨i, s, hs, rfl⟩
  have hf : (if i then ceF1 s else ceF2 s) ≤ 1 := by
    cases i; exacts [(ceF2_bounds hs).2.trans zero_le_one, (ceF1_bounds hs).2]
  have hv := ceV_norm_le_two i hs
  have hx := ceX_norm_le_one i hs
  have hin : ⟪if i then ceV1 s else ceV2 s, z - (if i then ceX1 s else ceX2 s)⟫_ℝ ≤
      2 * (‖z‖ + 1) := by
    calc ⟪if i then ceV1 s else ceV2 s, z - (if i then ceX1 s else ceX2 s)⟫_ℝ
        ≤ ‖if i then ceV1 s else ceV2 s‖ * ‖z - (if i then ceX1 s else ceX2 s)‖ :=
          real_inner_le_norm _ _
      _ ≤ 2 * (‖z‖ + ‖if i then ceX1 s else ceX2 s‖) := by gcongr; exact norm_sub_le _ _
      _ ≤ 2 * (‖z‖ + 1) := by gcongr
  linarith

private noncomputable def cePhi1Real (z : E₃) : ℝ := max (sSup (ceS z)) (-1)
private noncomputable def cePhi1 (z : E₃) : EReal := (cePhi1Real z : EReal)

private lemma cePhi1Real_ge_neg_one (z : E₃) : -1 ≤ cePhi1Real z := le_max_right _ _

private lemma cePhi1Real_convex : ConvexOn ℝ univ cePhi1Real := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  rw [smul_eq_mul, smul_eq_mul]
  refine max_le (csSup_le (ceS_nonempty _) ?_)
    (by nlinarith [cePhi1Real_ge_neg_one z₁, cePhi1Real_ge_neg_one z₂])
  rintro r ⟨i, s, hs, rfl⟩
  set xᵢ := if i then ceX1 s else ceX2 s
  set vᵢ := if i then ceV1 s else ceV2 s
  set fᵢ := if i then ceF1 s else ceF2 s
  have hvec : (a • z₁ + b • z₂) - xᵢ = a • (z₁ - xᵢ) + b • (z₂ - xᵢ) := by
    conv_lhs => rw [← one_smul ℝ xᵢ, ← hab]
    module
  have hsplit : fᵢ + ⟪vᵢ, (a • z₁ + b • z₂) - xᵢ⟫_ℝ =
      a * (fᵢ + ⟪vᵢ, z₁ - xᵢ⟫_ℝ) + b * (fᵢ + ⟪vᵢ, z₂ - xᵢ⟫_ℝ) := by
    rw [hvec, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hf : fᵢ = a * fᵢ + b * fᵢ := by rw [← add_mul, hab, one_mul]
    linarith
  have h1 := (le_csSup (ceS_bddAbove z₁) ⟨i, s, hs, rfl⟩).trans (le_max_left _ (-1))
  have h2 := (le_csSup (ceS_bddAbove z₂) ⟨i, s, hs, rfl⟩).trans (le_max_left _ (-1))
  rw [hsplit]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

private lemma cePhi1Real_lipschitz : LipschitzWith 2 cePhi1Real := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  have hle : ∀ u w : E₃, cePhi1Real u - cePhi1Real w ≤ 2 * ‖u - w‖ := fun u w ↦ by
    suffices cePhi1Real u ≤ cePhi1Real w + 2 * ‖u - w‖ by linarith
    refine max_le (csSup_le (ceS_nonempty u) ?_)
      (by linarith [cePhi1Real_ge_neg_one w, norm_nonneg (u - w)])
    rintro r ⟨i, s, hs, rfl⟩
    have hdiff : (if i then ceF1 s else ceF2 s) +
        ⟪if i then ceV1 s else ceV2 s, u - (if i then ceX1 s else ceX2 s)⟫_ℝ =
        ((if i then ceF1 s else ceF2 s) +
          ⟪if i then ceV1 s else ceV2 s, w - (if i then ceX1 s else ceX2 s)⟫_ℝ) +
        ⟪if i then ceV1 s else ceV2 s, u - w⟫_ℝ := by
      rw [add_assoc, ← inner_add_right]; congr 2; abel
    have hw : (if i then ceF1 s else ceF2 s) +
        ⟪if i then ceV1 s else ceV2 s, w - (if i then ceX1 s else ceX2 s)⟫_ℝ ≤
        cePhi1Real w :=
      (le_csSup (ceS_bddAbove w) ⟨i, s, hs, rfl⟩).trans (le_max_left _ _)
    have hin : ⟪if i then ceV1 s else ceV2 s, u - w⟫_ℝ ≤ 2 * ‖u - w‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (ceV_norm_le_two i hs)
        (norm_nonneg _))
    linarith
  rw [Real.dist_eq, dist_eq_norm, abs_le]
  push_cast
  exact ⟨by linarith [hle z₂ z₁, norm_sub_rev z₂ z₁], hle z₁ z₂⟩

private noncomputable def ceG (i j : Bool) (t s : ℝ) : ℝ :=
  (if i then ceF1 t else ceF2 t) - (if j then ceF1 s else ceF2 s) -
    ⟪if j then ceV1 s else ceV2 s,
      (if i then ceX1 t else ceX2 t) - (if j then ceX1 s else ceX2 s)⟫_ℝ

private lemma ce_g22_ge {t s : ℝ} (ht : t ∈ Icc 0 ceT) (hs : s ∈ Icc 0 ceT) :
    (1 / 4 : ℝ) * (t - s) ^ 2 ≤ ceG false false t s := by
  have hid : ceG false false t s = (1 / 2 : ℝ) * (t - s) ^ 2 * (1 - (2 * t + s) / 3) := by
    dsimp [ceG, ceF2, ceV2, ceX2, ceDX2, ceU2, ceDU2]
    rw [inner_neg_left, ceF_apply, mkE₃_sub, mkE₃_inner]; ring
  rcases ht with ⟨ht0, htT⟩; rcases hs with ⟨hs0, hsT⟩; dsimp [ceT] at htT hsT
  rw [hid, show (1 / 4 : ℝ) * (t - s) ^ 2 = (1 / 2 : ℝ) * (t - s) ^ 2 * (1 / 2 : ℝ) by ring]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private lemma ce_g12_nonneg {t s : ℝ} (ht : t ∈ Icc 0 ceT) (hs : s ∈ Icc 0 ceT) :
    0 ≤ ceG true false t s := by
  have h22_nn : 0 ≤ ceG false false t s := le_trans (by positivity) (ce_g22_ge ht hs)
  have hid : ceG true false t s = ceG false false t s +
      t ^ 3 * (ceC - ceQdotCoeff + ceC * s - (3 / 2) * ceC * t - (9 / 5) * ceC ^ 2 * t ^ 2) := by
    dsimp [ceG, ceF1, ceF2, ceV2, ceX1, ceX2, ceDX2, ceU1, ceU2, ceDU2]
    rw [inner_neg_left, inner_neg_left, ceF_apply, mkE₃_sub, mkE₃_sub, mkE₃_inner,
      mkE₃_inner]; ring
  rcases ht with ⟨ht0, htT⟩; rcases hs with ⟨hs0, hsT⟩; dsimp [ceT] at htT hsT
  have hC : ceC = 17 / 1200 := by norm_num [ceC, ceQdotCoeff, ceCPos, ceEps, ceOmega, ceBeta]
  have hq : ceQdotCoeff = 1 / 150 := by norm_num [ceQdotCoeff, ceEps, ceOmega]
  have hfac :
      0 ≤ ceC - ceQdotCoeff + ceC * s - (3 / 2) * ceC * t - (9 / 5) * ceC ^ 2 * t ^ 2 := by
    have ht2 : t ^ 2 ≤ 1 / 400 := by nlinarith
    rw [hC, hq]; nlinarith
  rw [hid]; exact add_nonneg h22_nn (mul_nonneg (pow_nonneg ht0 3) hfac)

private lemma ce_g21_nonneg {t s : ℝ} (ht : t ∈ Icc 0 ceT) (hs : s ∈ Icc 0 ceT) :
    0 ≤ ceG false true t s := by
  have h22 := ce_g22_ge ht hs
  have hid : ceG false true t s = ceG false false t s +
      s ^ 3 * (ceCPos / 2 + ceC * s / 2 - (6 / 5) * ceC ^ 2 * s ^ 2) -
      3 * ceC * s ^ 2 * (ceU2 t - ceU2 s) := by
    have hV1 : ⟪ceV1 s, ceX2 t - ceX1 s⟫_ℝ =
        -ceDU1 s * (ceU2 t - ceU1 s) +
          ⟪ceF (mkE₃ 0 (ceDQC s).re (ceDQC s).im), mkE₃ 0 (ceQC s).re (ceQC s).im⟫_ℝ := by
      dsimp [ceV1, ceX2, ceX1, ceDX1]
      rw [inner_neg_left, ceF_apply, ceF_apply, mkE₃_sub, mkE₃_inner, mkE₃_inner]; ring
    have hV2 : ⟪ceV2 s, ceX2 t - ceX2 s⟫_ℝ = -ceDU2 s * (ceU2 t - ceU2 s) := by
      dsimp [ceV2, ceX2, ceDX2]; rw [inner_neg_left, ceF_apply, mkE₃_sub, mkE₃_inner]; ring
    dsimp [ceG]; rw [hV1, hV2, ceQ_cross hs.1]
    dsimp [ceF1, ceU1, ceDU1, ceDU2]
    have hCdef : ceC = ceQdotCoeff + ceCPos / 2 := rfl
    rw [hCdef]; ring
  rcases ht with ⟨ht0, htT⟩; rcases hs with ⟨hs0, hsT⟩; dsimp [ceT] at htT hsT
  have hC : ceC = 17 / 1200 := by norm_num [ceC, ceQdotCoeff, ceCPos, ceEps, ceOmega, ceBeta]
  have hcp : ceCPos = 3 / 200 := by norm_num [ceCPos, ceEps, ceBeta, ceOmega]
  have hu_diff : |ceU2 t - ceU2 s| ≤ |t - s| := by
    rw [show ceU2 t - ceU2 s = (t - s) * (1 - (t + s) / 2) by dsimp [ceU2]; ring,
      abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - (t + s) / 2)]
    exact mul_le_of_le_one_right (abs_nonneg _) (by linarith)
  have hC_nn : 0 ≤ ceC := by rw [hC]; norm_num
  have hrem : 3 * ceC * s ^ 2 * (ceU2 t - ceU2 s) ≤
      (1 / 4 : ℝ) * (t - s) ^ 2 + 9 * ceC ^ 2 * s ^ 4 := by
    have h1 : 3 * ceC * s ^ 2 * (ceU2 t - ceU2 s) ≤ 3 * ceC * s ^ 2 * |t - s| :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hu_diff) (by positivity)
    nlinarith [sq_nonneg ((1 / 2 : ℝ) * |t - s| - 3 * ceC * s ^ 2), sq_abs (t - s)]
  have hs2 : s ^ 2 ≤ 1 / 400 := by nlinarith
  have hpoly : 0 ≤ ceCPos / 2 + ceC * s / 2 - (6 / 5) * ceC ^ 2 * s ^ 2 - 9 * ceC ^ 2 * s := by
    rw [hC, hcp]; nlinarith
  have hpoly3 : 0 ≤ s ^ 3 * (ceCPos / 2 + ceC * s / 2 - (6 / 5) * ceC ^ 2 * s ^ 2) -
      9 * ceC ^ 2 * s ^ 4 := by
    calc 0 ≤ s ^ 3 * (ceCPos / 2 + ceC * s / 2 - (6 / 5) * ceC ^ 2 * s ^ 2 - 9 * ceC ^ 2 * s) :=
          mul_nonneg (pow_nonneg hs0 3) hpoly
      _ = s ^ 3 * (ceCPos / 2 + ceC * s / 2 - (6 / 5) * ceC ^ 2 * s ^ 2) -
          9 * ceC ^ 2 * s ^ 4 := by ring
  linarith

private lemma ce_g11_nonneg {t s : ℝ} (ht : t ∈ Icc 0 ceT) (hs : s ∈ Icc 0 ceT) :
    0 ≤ ceG true true t s := by
  have hint_f : ∫ r in s..t, ⟪ceV1 r, ceDX1 r⟫_ℝ = ceF1 t - ceF1 s :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr ↦ ceF1_hasDerivAt (uIcc_subset_Icc hs ht hr).1)
      ((ceV1_continuous.inner ceDX1_continuous).intervalIntegrable s t)
  have hint_inner : ⟪ceV1 s, ceX1 t - ceX1 s⟫_ℝ = ∫ r in s..t, ⟪ceV1 s, ceDX1 r⟫_ℝ := by
    have hint_x : ∫ r in s..t, ceDX1 r = ceX1 t - ceX1 s :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ ceX1_hasDerivAt r)
        (ceDX1_continuous.intervalIntegrable s t)
    have hint_dx : IntervalIntegrable ceDX1 volume s t := ceDX1_continuous.intervalIntegrable s t
    have hc := (innerSL ℝ (ceV1 s)).intervalIntegral_comp_comm hint_dx
    simpa only [innerSL_apply_apply, hint_x] using hc.symm
  have hint_sub : ceG true true t s = ∫ r in s..t, ⟪ceV1 r - ceV1 s, ceDX1 r⟫_ℝ := by
    dsimp [ceG]
    rw [← hint_f, hint_inner, ← intervalIntegral.integral_sub
      ((ceV1_continuous.inner ceDX1_continuous).intervalIntegrable s t)
      ((continuous_const.inner ceDX1_continuous).intervalIntegrable s t)]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r _ ↦ ?_)
    rw [inner_sub_left]
  rw [hint_sub]
  have hC : ceC = 17 / 1200 := by norm_num [ceC, ceQdotCoeff, ceCPos, ceEps, ceOmega, ceBeta]
  have hce_nn : 0 ≤ ceEps := by norm_num [ceEps]
  have hT_nn : 0 ≤ ceT := by norm_num [ceT]
  have hq_bound : ∀ {r : ℝ}, r ∈ Icc 0 ceT →
      |⟪ceF (mkE₃ 0 ((ceDQC r).re - (ceDQC s).re) ((ceDQC r).im - (ceDQC s).im)),
          mkE₃ 0 (ceDQC r).re (ceDQC r).im⟫_ℝ| ≤ (1 / 5 : ℝ) * |r - s| := by
    intro r hr
    have hF_sq : ‖ceF (mkE₃ 0 ((ceDQC r).re - (ceDQC s).re) ((ceDQC r).im - (ceDQC s).im))‖ ^ 2 ≤
        (30 * ceEps * |r - s|) ^ 2 := by
      rw [ceF_apply, mkE₃_norm_sq, zero_pow two_ne_zero, zero_add, show ceBeta = 4 from rfl]
      have h17 : (((ceDQC r).re - (ceDQC s).re) - 4 * ((ceDQC r).im - (ceDQC s).im)) ^ 2 +
          (4 * ((ceDQC r).re - (ceDQC s).re) + ((ceDQC r).im - (ceDQC s).im)) ^ 2 =
          17 * ‖ceDQC r - ceDQC s‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
      have hlip2 := pow_le_pow_left₀ (norm_nonneg _) (ceDQC_lip hr hs) 2
      rw [h17]; nlinarith [sq_nonneg (ceEps * |r - s|)]
    have hF_norm := le_of_sq_le_sq hF_sq (by positivity)
    have hdq_r : ‖mkE₃ 0 (ceDQC r).re (ceDQC r).im‖ ≤ 3 * ceEps * ceT := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mkE₃_norm_sq, zero_pow two_ne_zero, zero_add,
        show (ceDQC r).re ^ 2 + (ceDQC r).im ^ 2 = ‖ceDQC r‖ ^ 2 by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring, ceDQC_norm_sq hr.1,
        show ceOmega = 2 from rfl]
      have hrT : r ^ 2 ≤ ceT ^ 2 := pow_le_pow_left₀ hr.1 hr.2 2
      nlinarith [sq_nonneg ceEps]
    calc |⟪ceF (mkE₃ 0 ((ceDQC r).re - (ceDQC s).re) ((ceDQC r).im - (ceDQC s).im)),
            mkE₃ 0 (ceDQC r).re (ceDQC r).im⟫_ℝ|
        ≤ ‖ceF (mkE₃ 0 ((ceDQC r).re - (ceDQC s).re) ((ceDQC r).im - (ceDQC s).im))‖ *
            ‖mkE₃ 0 (ceDQC r).re (ceDQC r).im‖ := abs_real_inner_le_norm _ _
      _ ≤ (30 * ceEps * |r - s|) * (3 * ceEps * ceT) := by gcongr
      _ = (90 * ceEps ^ 2 * ceT) * |r - s| := by ring
      _ ≤ (1 / 5 : ℝ) * |r - s| :=
          mul_le_mul_of_nonneg_right (by norm_num [ceEps, ceT]) (abs_nonneg _)
  have hsplit : ∀ r : ℝ, ⟪ceV1 r - ceV1 s, ceDX1 r⟫_ℝ =
      (ceDU1 s - ceDU1 r) * ceDU1 r -
        ⟪ceF (mkE₃ 0 ((ceDQC r).re - (ceDQC s).re) ((ceDQC r).im - (ceDQC s).im)),
          mkE₃ 0 (ceDQC r).re (ceDQC r).im⟫_ℝ := fun r ↦ by
    dsimp [ceV1, ceDX1]
    rw [show -ceF (mkE₃ (ceDU1 r) (ceDQC r).re (ceDQC r).im) -
          -ceF (mkE₃ (ceDU1 s) (ceDQC s).re (ceDQC s).im) =
          -(ceF (mkE₃ (ceDU1 r) (ceDQC r).re (ceDQC r).im) -
            ceF (mkE₃ (ceDU1 s) (ceDQC s).re (ceDQC s).im)) by abel,
      inner_neg_left, ← ceF.map_sub, mkE₃_sub, ceF_apply, ceF_apply, mkE₃_inner, mkE₃_inner]
    ring
  have hdu_ge : ∀ {r : ℝ}, r ∈ Icc 0 ceT → (9 / 10 : ℝ) ≤ ceDU1 r := fun {r} hr ↦ by
    dsimp [ceDU1]; rw [hC]; have hrT : r ≤ 1 / 20 := hr.2; nlinarith [hr.1]
  rcases le_total s t with hst | hts
  · refine intervalIntegral.integral_nonneg hst fun r hr ↦ ?_
    have hr_icc : r ∈ Icc 0 ceT := ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩
    have h1 : r - s ≤ ceDU1 s - ceDU1 r := by
      dsimp [ceDU1]
      have hsq : 0 ≤ 3 * ceC * (r ^ 2 - s ^ 2) := by
        have hCnn : 0 ≤ ceC := by rw [hC]; norm_num
        nlinarith [hr.1, hs.1]
      linarith
    have h2 : (9 / 10 : ℝ) * (r - s) ≤ (ceDU1 s - ceDU1 r) * ceDU1 r :=
      calc (9 / 10 : ℝ) * (r - s) ≤ (9 / 10 : ℝ) * (ceDU1 s - ceDU1 r) :=
            mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ ≤ ceDU1 r * (ceDU1 s - ceDU1 r) :=
            mul_le_mul_of_nonneg_right (hdu_ge hr_icc) (by linarith [hr.1])
        _ = (ceDU1 s - ceDU1 r) * ceDU1 r := mul_comm _ _
    have hq := (abs_le.1 (hq_bound hr_icc)).2
    rw [abs_of_nonneg (sub_nonneg.2 hr.1)] at hq
    rw [hsplit r]; linarith [hr.1]
  · rw [intervalIntegral.integral_symm t s, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg hts fun r hr ↦ ?_
    have hr_icc : r ∈ Icc 0 ceT := ⟨ht.1.trans hr.1, hr.2.trans hs.2⟩
    have h1 : s - r ≤ ceDU1 r - ceDU1 s := by
      dsimp [ceDU1]
      have hsq : 0 ≤ 3 * ceC * (s ^ 2 - r ^ 2) := by
        have hCnn : 0 ≤ ceC := by rw [hC]; norm_num
        nlinarith [hr.2, ht.1, hr.1]
      linarith
    have h2 : (9 / 10 : ℝ) * (s - r) ≤ (ceDU1 r - ceDU1 s) * ceDU1 r :=
      calc (9 / 10 : ℝ) * (s - r) ≤ (9 / 10 : ℝ) * (ceDU1 r - ceDU1 s) :=
            mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ ≤ ceDU1 r * (ceDU1 r - ceDU1 s) :=
            mul_le_mul_of_nonneg_right (hdu_ge hr_icc) (by linarith [hr.2])
        _ = (ceDU1 r - ceDU1 s) * ceDU1 r := mul_comm _ _
    have hq := (abs_le.1 (hq_bound hr_icc)).1
    rw [abs_of_nonpos (sub_nonpos.2 hr.2), neg_sub] at hq
    rw [hsplit r]; linarith [hr.2]

private lemma ceG_nonneg (i j : Bool) {t s : ℝ} (ht : t ∈ Icc 0 ceT) (hs : s ∈ Icc 0 ceT) :
    0 ≤ ceG i j t s := by
  cases i <;> cases j
  · exact le_trans (by positivity) (ce_g22_ge ht hs)
  · exact ce_g21_nonneg ht hs
  · exact ce_g12_nonneg ht hs
  · exact ce_g11_nonneg ht hs

private lemma cePhi1Real_at_traj (i : Bool) {t : ℝ} (ht : t ∈ Icc 0 ceT) :
    cePhi1Real (if i then ceX1 t else ceX2 t) = (if i then ceF1 t else ceF2 t) := by
  have hf_gt : -1 < (if i then ceF1 t else ceF2 t) := by
    cases i; exacts [(ceF2_bounds ht).1, (ceF1_bounds ht).1]
  have hsup_le : sSup (ceS (if i then ceX1 t else ceX2 t)) ≤
      (if i then ceF1 t else ceF2 t) := by
    refine csSup_le (ceS_nonempty _) ?_
    rintro r ⟨j, s, hs, rfl⟩
    have hg := ceG_nonneg i j ht hs
    dsimp [ceG] at hg
    linarith
  have hle_sup : (if i then ceF1 t else ceF2 t) ≤
      sSup (ceS (if i then ceX1 t else ceX2 t)) :=
    le_csSup (ceS_bddAbove _) ⟨i, t, ht, by simp⟩
  dsimp [cePhi1Real]
  rw [le_antisymm hsup_le hle_sup, max_eq_left hf_gt.le]

private lemma cePhi1_subdiff_traj (i : Bool) {t : ℝ} (ht : t ∈ Icc 0 ceT) :
    (if i then ceV1 t else ceV2 t) ∈
      VariationalAnalysis.innerErealClarkeSubdiff cePhi1 (if i then ceX1 t else ceX2 t) := by
  have hlip :
      VariationalAnalysis.IsLocallyLipschitzAt cePhi1Real (if i then ceX1 t else ceX2 t) :=
    VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt cePhi1Real_convex
      cePhi1Real_lipschitz.continuous.continuousAt
  rw [show cePhi1 = fun z : E₃ ↦ (cePhi1Real z : EReal) from rfl,
    VariationalAnalysis.innerErealClarkeSubdiff_coe_eq_clarkeGradSubdiff hlip,
    VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn cePhi1Real_convex
      cePhi1Real_lipschitz.continuous.continuousAt]
  intro y
  rw [cePhi1Real_at_traj i ht]
  exact (le_csSup (ceS_bddAbove y) ⟨i, t, ht, rfl⟩).trans (le_max_left _ (-1))

private lemma ceF_isLowerDefiniteOn : IsLowerDefiniteOn (ceF : E₃ → E₃) univ 1 := by
  rw [isLowerDefiniteOn_iff]
  intro z _ v d hd
  have hl : HasDerivAt (fun t : ℝ ↦ z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hfl : HasDerivAt ((ceF : E₃ → E₃) ∘ fun t : ℝ ↦ z + t • v) (ceF v) 0 :=
    ceF.hasFDerivAt.comp_hasDerivAt 0 hl
  have hgd := graphicalDerivSingle_comp_hasDerivAt (F := (ceF : E₃ → E₃))
    ⟨‖ceF‖₊, univ, univ_mem, ceF.lipschitzWith.lipschitzOnWith⟩ hl hfl
  rw [zero_smul, add_zero] at hgd
  rw [graphicalDerivSingle_def, hgd, mem_singleton_iff] at hd
  subst hd
  rw [ceF_inner_self, one_mul]

/-- Explicit finite-horizon convex Lipschitz prefix on `EuclideanSpace ℝ (Fin 3)` with linear
`1`-lower-definite non-self-adjoint `F` and two distinct `1`-energetic prefix trajectories
`x₁ ≠ x₂` starting from `0` (used to refute literal `Uniq1` without `IsSelfAdjoint F`). -/
theorem uniq1_counterexample_prefix :
    ∃ (φ₁ : EuclideanSpace ℝ (Fin 3) → EReal)
      (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (T : ℝ) (x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin 3)),
      0 < T ∧
      IsLinearMap ℝ F ∧
      (∀ z₀, StandingAssumptions φ₁ (0 : EuclideanSpace ℝ (Fin 3) → ℝ) F z₀ Set.univ) ∧
      IsLowerDefiniteOn F Set.univ 1 ∧
      (∀ z, ((-1 * (‖z‖ + 1) : ℝ) : EReal) ≤
        objFun φ₁ (0 : EuclideanSpace ℝ (Fin 3) → ℝ) z) ∧
      x₁ 0 = 0 ∧ x₂ 0 = 0 ∧ x₁ T ≠ x₂ T ∧
      ODE.IsAbsolutelyContinuousOn x₁ 0 T ∧ ODE.IsAbsolutelyContinuousOn x₂ 0 T ∧
      MemLp (deriv x₁) 2 (volume.restrict (Icc 0 T)) ∧
      MemLp (deriv x₂) 2 (volume.restrict (Icc 0 T)) ∧
      (∃ v₁ v₂ : ℝ → EuclideanSpace ℝ (Fin 3),
        MemLp v₁ 2 (volume.restrict (Icc 0 T)) ∧
        MemLp v₂ 2 (volume.restrict (Icc 0 T)) ∧
        (∀ t ∈ Icc (0 : ℝ) T,
          v₁ t ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ (x₁ t) ∧
          v₂ t ∈ VariationalAnalysis.innerErealClarkeSubdiff φ₁ (x₂ t)) ∧
        (∀ᵐ t ∂(volume.restrict (Icc 0 T)),
          -(v₁ t + 0) ∈ graphicalDerivSingle F (x₁ t) (deriv x₁ t) ∧
          -(v₂ t + 0) ∈ graphicalDerivSingle F (x₂ t) (deriv x₂ t))) ∧
      (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
        (((1 : ℝ) * (∫ τ in s..t, ‖deriv x₁ τ‖ ^ 2) : ℝ) : EReal) +
            objFun φ₁ (0 : EuclideanSpace ℝ (Fin 3) → ℝ) (x₁ t) ≤
          objFun φ₁ (0 : EuclideanSpace ℝ (Fin 3) → ℝ) (x₁ s) ∧
        (((1 : ℝ) * (∫ τ in s..t, ‖deriv x₂ τ‖ ^ 2) : ℝ) : EReal) +
            objFun φ₁ (0 : EuclideanSpace ℝ (Fin 3) → ℝ) (x₂ t) ≤
          objFun φ₁ (0 : EuclideanSpace ℝ (Fin 3) → ℝ) (x₂ s)) := by
  have hx1_0 : ceX1 0 = 0 := by simp [ceX1, ceU1, ceU2, ceQC, mkE₃_zero]
  have hx2_0 : ceX2 0 = 0 := by simp [ceX2, ceU2, mkE₃_zero]
  have hx_ne : ceX1 ceT ≠ ceX2 ceT := fun h ↦ by
    have h0 := congrArg (fun z : E₃ ↦ z 0) h
    dsimp [ceX1, ceX2, ceU1, ceU2] at h0
    rw [mkE₃_0, mkE₃_0] at h0
    have hC : ceC = 17 / 1200 := by norm_num [ceC, ceQdotCoeff, ceCPos, ceEps, ceOmega, ceBeta]
    have hT : ceT = 1 / 20 := rfl
    rw [hC, hT] at h0; linarith
  have hx1_ac : ODE.IsAbsolutelyContinuousOn ceX1 0 ceT :=
    ⟨ceDX1, ceDX1_continuous.intervalIntegrable 0 ceT, fun t _ ↦ by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ ceX1_hasDerivAt r)
        (ceDX1_continuous.intervalIntegrable 0 t)]; abel⟩
  have hx2_ac : ODE.IsAbsolutelyContinuousOn ceX2 0 ceT :=
    ⟨ceDX2, ceDX2_continuous.intervalIntegrable 0 ceT, fun t _ ↦ by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ ceX2_hasDerivAt r)
        (ceDX2_continuous.intervalIntegrable 0 t)]; abel⟩
  have hdx1_eq : deriv ceX1 = ceDX1 := funext fun t ↦ (ceX1_hasDerivAt t).deriv
  have hdx2_eq : deriv ceX2 = ceDX2 := funext fun t ↦ (ceX2_hasDerivAt t).deriv
  have hlin_lb : ∀ z : E₃, ((-1 * (‖z‖ + 1) : ℝ) : EReal) ≤ objFun cePhi1 0 z := fun z ↦ by
    rw [objFun_apply, cePhi1, Pi.zero_apply, EReal.coe_zero, add_zero, EReal.coe_le_coe_iff]
    linarith [cePhi1Real_ge_neg_one z, norm_nonneg z]
  have hgd_both : ∀ᵐ t ∂(volume.restrict (Icc 0 ceT)),
      -(ceV1 t + 0) ∈ graphicalDerivSingle ceF (ceX1 t) (deriv ceX1 t) ∧
      -(ceV2 t + 0) ∈ graphicalDerivSingle ceF (ceX2 t) (deriv ceX2 t) :=
    Eventually.of_forall fun t ↦ ⟨by
      have hgd := graphicalDerivSingle_comp_hasDerivAt (F := (ceF : E₃ → E₃))
        ⟨‖ceF‖₊, univ, univ_mem, ceF.lipschitzWith.lipschitzOnWith⟩ (ceX1_hasDerivAt t)
        (ceF.hasFDerivAt.comp_hasDerivAt t (ceX1_hasDerivAt t))
      rw [graphicalDerivSingle_def, hdx1_eq, hgd, mem_singleton_iff]; simp [ceV1], by
      have hgd := graphicalDerivSingle_comp_hasDerivAt (F := (ceF : E₃ → E₃))
        ⟨‖ceF‖₊, univ, univ_mem, ceF.lipschitzWith.lipschitzOnWith⟩ (ceX2_hasDerivAt t)
        (ceF.hasFDerivAt.comp_hasDerivAt t (ceX2_hasDerivAt t))
      rw [graphicalDerivSingle_def, hdx2_eq, hgd, mem_singleton_iff]; simp [ceV2]⟩
  have henergy : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ ceT →
      (((1 : ℝ) * (∫ τ in s..t, ‖deriv ceX1 τ‖ ^ 2) : ℝ) : EReal) +
          objFun cePhi1 (0 : E₃ → ℝ) (ceX1 t) ≤
        objFun cePhi1 (0 : E₃ → ℝ) (ceX1 s) ∧
      (((1 : ℝ) * (∫ τ in s..t, ‖deriv ceX2 τ‖ ^ 2) : ℝ) : EReal) +
          objFun cePhi1 (0 : E₃ → ℝ) (ceX2 t) ≤
        objFun cePhi1 (0 : E₃ → ℝ) (ceX2 s) := fun s t hs hst htT ↦ by
    have h1_int : ∫ τ in s..t, ‖deriv ceX1 τ‖ ^ 2 = ceF1 s - ceF1 t := by
      have hcongr : ∫ τ in s..t, ‖deriv ceX1 τ‖ ^ 2 = ∫ τ in s..t, -⟪ceV1 τ, ceDX1 τ⟫_ℝ :=
        intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ _ ↦ by
          rw [hdx1_eq]; dsimp [ceV1]; rw [inner_neg_left, ceF_inner_self, neg_neg])
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ hτ ↦ ceF1_hasDerivAt (hs.trans ((uIcc_of_le hst).subset hτ).1))
        ((ceV1_continuous.inner ceDX1_continuous).intervalIntegrable s t)
      rw [hcongr, intervalIntegral.integral_neg, hftc]; ring
    have h2_int : ∫ τ in s..t, ‖deriv ceX2 τ‖ ^ 2 = ceF2 s - ceF2 t := by
      have hcongr : ∫ τ in s..t, ‖deriv ceX2 τ‖ ^ 2 = ∫ τ in s..t, -⟪ceV2 τ, ceDX2 τ⟫_ℝ :=
        intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ _ ↦ by
          rw [hdx2_eq]; dsimp [ceV2]; rw [inner_neg_left, ceF_inner_self, neg_neg])
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ _ ↦ ceF2_hasDerivAt τ)
        ((ceV2_continuous.inner ceDX2_continuous).intervalIntegrable s t)
      rw [hcongr, intervalIntegral.integral_neg, hftc]; ring
    have ht1 := cePhi1Real_at_traj true ⟨hs.trans hst, htT⟩
    have hs1 := cePhi1Real_at_traj true ⟨hs, hst.trans htT⟩
    have ht2 := cePhi1Real_at_traj false ⟨hs.trans hst, htT⟩
    have hs2 := cePhi1Real_at_traj false ⟨hs, hst.trans htT⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at ht1 hs1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h Bool.false_ne_true,
      ite_eq_right_iff.mpr fun h ↦ absurd h Bool.false_ne_true] at ht2 hs2
    simp only [objFun_apply, Pi.zero_apply, EReal.coe_zero, add_zero]
    dsimp [cePhi1]
    rw [ht1, hs1, ht2, hs2, one_mul, one_mul, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff, EReal.coe_le_coe_iff, h1_int, h2_int]
    exact ⟨(sub_add_cancel _ _).le, (sub_add_cancel _ _).le⟩
  refine ⟨cePhi1, ceF, ceT, ceX1, ceX2, by norm_num [ceT], ceF.toLinearMap.isLinear,
    fun z₀ ↦ standingAssumptions_coe_convex cePhi1Real_convex cePhi1Real_lipschitz.continuous
      ceF z₀, ceF_isLowerDefiniteOn, hlin_lb, hx1_0, hx2_0, hx_ne, hx1_ac, hx2_ac,
    hdx1_eq ▸ ceDX1_continuous.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
      measurableSet_Icc Subset.rfl 2,
    hdx2_eq ▸ ceDX2_continuous.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
      measurableSet_Icc Subset.rfl 2,
    ⟨ceV1, ceV2,
      ceV1_continuous.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
        measurableSet_Icc Subset.rfl 2,
      ceV2_continuous.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
        measurableSet_Icc Subset.rfl 2,
      fun t ht ↦ ⟨cePhi1_subdiff_traj true ht, cePhi1_subdiff_traj false ht⟩, hgd_both⟩,
    henergy⟩

end Uniq1CounterexamplePrefix

end Papers.arxiv_2412_05952
