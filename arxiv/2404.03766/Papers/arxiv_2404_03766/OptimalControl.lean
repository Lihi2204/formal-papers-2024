module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ala' Alalabi and Kirsten Morris, "Finite-time Linear-Quadratic optimal control of partial
differential-algebraic equations", arXiv:2404.03766 (v1), https://arxiv.org/abs/2404.03766.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2404_03766.Variation

import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Existence of the Optimal Control and Bellman Principle of Optimality

This module formalizes Theorem 3.2, Lemma 4.1,
and Proposition 4.2 (equation (4.11)) of Ala' Alalabi and Kirsten Morris,
*Finite-time Linear-Quadratic optimal control of partial differential-algebraic equations*
(`arXiv:2404.03766v1`).

## Main declarations

* `RadialPDAE.QuadraticWeights.exists_costGrad_eq_zero` (Theorem 3.2):
  existence of a continuous control on `[t₀, t_f]` solving `z_u = 0`, proved via coercive
  Lax–Milgram inversion on `L²((t₀, t_f]; U)` bootstrapped to `C([t₀, t_f]; U)`.
* `RadialPDAE.QuadraticWeights.optControl`, `RadialPDAE.QuadraticWeights.optState1`,
  `RadialPDAE.QuadraticWeights.optState0`, `RadialPDAE.QuadraticWeights.optState`: the canonical
  unique continuous minimizer `u^{opt}(·; x_i, t₀, t_f)` and its optimal trajectory components.
* `RadialPDAE.QuadraticWeights.optControl_eq_feedback` (Theorem 3.2, equation (3.9)):
  feedback optimality formula for `u^{opt}` in terms of `R⁻¹` and `(x₁^{opt}, x₀^{opt})`.
* `RadialPDAE.QuadraticWeights.optControl_eq_dynamical_feedback` (Proposition 4.2,
  equation (4.11)): dynamical-state feedback representation in terms of `R̃⁻¹`.
* `RadialPDAE.QuadraticWeights.cost_optControl_le`,
  `RadialPDAE.QuadraticWeights.cost_optControl_lt_of_ne`: global strict optimality of `u^{opt}`
  on `C([t₀, t_f]; U)` (and hence on `𝒰_a` whenever `u^{opt} ∈ 𝒰_a`).
* `RadialPDAE.QuadraticWeights.optControl_principle_of_optimality`,
  `RadialPDAE.QuadraticWeights.optState_principle_of_optimality`,
  `RadialPDAE.QuadraticWeights.optState1_principle_of_optimality`,
  `RadialPDAE.QuadraticWeights.optState0_principle_of_optimality` (Lemma 4.1): Bellman principle
  of optimality for the control, full state,
  dynamical sub-state, and algebraic sub-state.

## Source correspondence

Corresponds to `ex_article.tex` (`arXiv:2404.03766v1`):
* `\label{fixed-point}` (Theorem 3.2): `exists_costGrad_eq_zero`, `optControl`,
  `optControl_eq_feedback`, `cost_optControl_le`, `cost_optControl_lt_of_ne`,
  `optControl_isAdmissibleControl_iff`, `cost_optControl_le_of_isAdmissibleControl`.
* `\label{opt-principle}` (Lemma 4.1): `optControl_principle_of_optimality`,
  `optState_principle_of_optimality`, `optState1_principle_of_optimality`,
  `optState0_principle_of_optimality`.
* Proposition 4.2 (Section 4, equation (4.11)): `optControl_eq_dynamical_feedback`.

## Formalization Notes

See `README.md#formalization-notes` for two compiled-source discrepancies in Theorem 3.2
(`arXiv:2404.03766v1`): the omitted terminal term in the fixed-point contraction step and the
compatibility requirement for `u^{opt} ∈ 𝒰_a` (disproved for arbitrary `x_i` in `Errata.lean`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups
open scoped Topology NNReal RealInnerProductSpace

namespace Papers.arxiv_2404_03766

namespace RadialPDAE

namespace QuadraticWeights

variable {X Z U : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {sys : RadialPDAE X Z U}

/-! ### 1. Coercive Lax–Milgram Existence on `L²((t₀, t_f]; U)` and Continuity Bootstrap -/

/-- Joint continuity of `(s, x) ↦ S.realOperator s x` on `ℝ × Y`. -/
private lemma continuous_realOperator_uncurry {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] (S : StronglyContinuousSemigroup Y) :
    Continuous (fun p : ℝ × Y ↦ S.realOperator p.1 p.2) := by
  rw [continuousOn_univ.symm]
  exact S.continuousOn_realOperator_apply continuous_fst.continuousOn continuous_snd.continuousOn

/-- Uniform operator-norm bound `C ≥ 1` for `‖T(s)‖` on `[0, tf - t0]`. -/
private lemma exists_semigroup_bound_on_interval (sys : RadialPDAE X Z U)
    {t0 tf : ℝ} (ht : t0 ≤ tf) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s ∈ Icc (0 : ℝ) (tf - t0), ‖sys.T.realOperator s‖ ≤ C := by
  obtain ⟨ω, M, hb⟩ := sys.T.existsGrowthBound
  refine ⟨M * Real.exp (max ω 0 * (tf - t0)), ?_, fun s hs ↦ ?_⟩
  · have hM : 1 ≤ M := hb.one_le
    have hexp : 1 ≤ Real.exp (max ω 0 * (tf - t0)) :=
      Real.one_le_exp (mul_nonneg (le_max_right _ _) (sub_nonneg.mpr ht))
    nlinarith
  · exact (hb.bound s hs.1).trans <|
      mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_max_left _ _) hs.1).trans
          (mul_le_mul_of_nonneg_left hs.2 (le_max_right _ _))))
        (by linarith [hb.one_le])

private lemma isFiniteMeasure_Ioc (t0 tf : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioc t0 tf)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩

private lemma setIntegral_const_Ioc {t0 tf c : ℝ} (ht : t0 ≤ tf) :
    (∫ _ in Ioc t0 tf, c) = (tf - t0) * c := by
  rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht), smul_eq_mul]

omit [CompleteSpace U] in
/-- Cauchy–Schwarz bound from `L²((t₀, t_f]; U)` to `L¹((t₀, t_f]; U)`. -/
private lemma integral_norm_le_sqrt_mul_norm_Lp {t0 tf : ℝ} (ht : t0 ≤ tf)
    (u : Lp U 2 (volume.restrict (Ioc t0 tf))) :
    (∫ s in Ioc t0 tf, ‖(u : ℝ → U) s‖) ≤ Real.sqrt (tf - t0) * ‖u‖ := by
  have : IsFiniteMeasure (volume.restrict (Ioc t0 tf)) := isFiniteMeasure_Ioc t0 tf
  have hu_norm : MemLp (fun s ↦ ‖(u : ℝ → U) s‖) (ENNReal.ofReal 2)
      (volume.restrict (Ioc t0 tf)) := by
    simpa only [ENNReal.ofReal_ofNat] using (Lp.memLp u).norm
  have h1_mem : MemLp (fun _ : ℝ ↦ (1 : ℝ)) (ENNReal.ofReal 2)
      (volume.restrict (Ioc t0 tf)) :=
    memLp_const 1
  have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
    (p := 2) (q := 2) (μ := volume.restrict (Ioc t0 tf))
    Real.HolderConjugate.two_two
    (Eventually.of_forall fun _ ↦ (zero_le_one : (0 : ℝ) ≤ 1))
    (Eventually.of_forall fun s ↦ norm_nonneg ((u : ℝ → U) s))
    h1_mem hu_norm
  have h1_int : (∫ _ in Ioc t0 tf, (1 : ℝ) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = Real.sqrt (tf - t0) := by
    have h1 : (∫ _ in Ioc t0 tf, (1 : ℝ) ^ (2 : ℝ)) = tf - t0 := by
      simpa only [Real.one_rpow, mul_one] using
        setIntegral_const_Ioc (t0 := t0) (tf := tf) (c := 1) ht
    rw [h1, ← Real.sqrt_eq_rpow]
  have hu_int : (∫ s in Ioc t0 tf, ‖(u : ℝ → U) s‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = ‖u‖ := by
    have hsq : ∫ s in Ioc t0 tf, ‖(u : ℝ → U) s‖ ^ (2 : ℝ) = ‖u‖ ^ 2 := by
      have hinner : ⟪u, u⟫ = ∫ s in Ioc t0 tf, ⟪(u : ℝ → U) s, (u : ℝ → U) s⟫ := L2.inner_def u u
      rw [real_inner_self_eq_norm_sq] at hinner
      rw [hinner]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      change ‖(u : ℝ → U) s‖ ^ (2 : ℝ) = ⟪(u : ℝ → U) s, (u : ℝ → U) s⟫
      rw [real_inner_self_eq_norm_sq]
      norm_cast
    rw [hsq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg u)]
  simpa only [one_mul, h1_int, hu_int] using hcs

/-- The `L²`-level homogeneous control-to-state map `L₁(u)(t) = ∫_{t₀}^t T(t - s) B̃₁ u(s) ds`. -/
private def l2StateVar1 (sys : RadialPDAE X Z U) (t0 tf : ℝ)
    (u : Lp U 2 (volume.restrict (Ioc t0 tf))) (t : ℝ) : sys.X1 :=
  ∫ s in Ioc t0 t, sys.T.realOperator (t - s) (sys.B1Tilde ((u : ℝ → U) s))

private lemma integrableOn_semigroup_B1Tilde_l2 (sys : RadialPDAE X Z U)
    {t0 tf t : ℝ} (ht0 : t0 ≤ t) (htf : t ≤ tf)
    (u : Lp U 2 (volume.restrict (Ioc t0 tf))) :
    IntegrableOn (fun s ↦ sys.T.realOperator (t - s) (sys.B1Tilde ((u : ℝ → U) s)))
      (Ioc t0 t) volume := by
  have : IsFiniteMeasure (volume.restrict (Ioc t0 tf)) := isFiniteMeasure_Ioc t0 tf
  have hu_int_tf : IntegrableOn (u : ℝ → U) (Ioc t0 tf) volume := (Lp.memLp u).integrable one_le_two
  have hu_int : IntegrableOn (u : ℝ → U) (Ioc t0 t) volume :=
    hu_int_tf.mono_set (Ioc_subset_Ioc_right htf)
  obtain ⟨C, hC1, hC⟩ := exists_semigroup_bound_on_interval sys (ht0.trans htf)
  have hmeas : AEStronglyMeasurable
      (fun s ↦ sys.T.realOperator (t - s) (sys.B1Tilde ((u : ℝ → U) s)))
      (volume.restrict (Ioc t0 t)) := by
    have hBu : AEStronglyMeasurable (fun s ↦ sys.B1Tilde ((u : ℝ → U) s))
        (volume.restrict (Ioc t0 t)) :=
      sys.B1Tilde.continuous.comp_aestronglyMeasurable hu_int.aestronglyMeasurable
    have hcont : Continuous (fun p : ℝ × sys.X1 ↦ sys.T.realOperator (t - p.1) p.2) :=
      (continuous_realOperator_uncurry sys.T).comp
        ((continuous_const.sub continuous_fst).prodMk continuous_snd)
    exact hcont.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk hBu)
  refine Integrable.mono' (hu_int.norm.const_mul (C * ‖sys.B1Tilde‖)) hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hts : t - s ∈ Icc (0 : ℝ) (tf - t0) := ⟨sub_nonneg.mpr hs.2, by linarith [hs.1, htf]⟩
  calc ‖sys.T.realOperator (t - s) (sys.B1Tilde ((u : ℝ → U) s))‖
      ≤ ‖sys.T.realOperator (t - s)‖ * ‖sys.B1Tilde ((u : ℝ → U) s)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ C * (‖sys.B1Tilde‖ * ‖(u : ℝ → U) s‖) :=
        mul_le_mul (hC _ hts) (sys.B1Tilde.le_opNorm _) (norm_nonneg _) (by linarith)
    _ = C * ‖sys.B1Tilde‖ * ‖(u : ℝ → U) s‖ := by ring

/-- Pointwise norm bound `‖l2StateVar1 u t‖ ≤ C * ‖B̃₁‖ * √(t_f - t₀) * ‖u‖_{L²}`. -/
private lemma norm_l2StateVar1_le (sys : RadialPDAE X Z U)
    {t0 tf t : ℝ} (ht0 : t0 ≤ t) (htf : t ≤ tf) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ s ∈ Icc (0 : ℝ) (tf - t0), ‖sys.T.realOperator s‖ ≤ C)
    (u : Lp U 2 (volume.restrict (Ioc t0 tf))) :
    ‖l2StateVar1 sys t0 tf u t‖ ≤ C * ‖sys.B1Tilde‖ * Real.sqrt (tf - t0) * ‖u‖ := by
  have : IsFiniteMeasure (volume.restrict (Ioc t0 tf)) := isFiniteMeasure_Ioc t0 tf
  have hu_int : IntegrableOn (u : ℝ → U) (Ioc t0 tf) volume := (Lp.memLp u).integrable one_le_two
  calc ‖l2StateVar1 sys t0 tf u t‖
      ≤ ∫ s in Ioc t0 t, ‖sys.T.realOperator (t - s) (sys.B1Tilde ((u : ℝ → U) s))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ s in Ioc t0 t, C * ‖sys.B1Tilde‖ * ‖(u : ℝ → U) s‖ := by
        refine setIntegral_mono_on
          (integrableOn_semigroup_B1Tilde_l2 sys ht0 htf u).norm
          ((hu_int.mono_set (Ioc_subset_Ioc_right htf)).norm.const_mul _)
          measurableSet_Ioc fun s hs ↦ ?_
        have hts : t - s ∈ Icc (0 : ℝ) (tf - t0) := ⟨sub_nonneg.mpr hs.2, by linarith [hs.1, htf]⟩
        calc ‖sys.T.realOperator (t - s) (sys.B1Tilde ((u : ℝ → U) s))‖
            ≤ ‖sys.T.realOperator (t - s)‖ * ‖sys.B1Tilde ((u : ℝ → U) s)‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ C * (‖sys.B1Tilde‖ * ‖(u : ℝ → U) s‖) :=
              mul_le_mul (hC _ hts) (sys.B1Tilde.le_opNorm _) (norm_nonneg _) hC0
          _ = C * ‖sys.B1Tilde‖ * ‖(u : ℝ → U) s‖ := by ring
    _ = C * ‖sys.B1Tilde‖ * ∫ s in Ioc t0 t, ‖(u : ℝ → U) s‖ := integral_const_mul _ _
    _ ≤ C * ‖sys.B1Tilde‖ * ∫ s in Ioc t0 tf, ‖(u : ℝ → U) s‖ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact setIntegral_mono_set hu_int.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Eventually.of_forall fun _ hs ↦ ⟨hs.1, hs.2.trans htf⟩)
    _ ≤ C * ‖sys.B1Tilde‖ * (Real.sqrt (tf - t0) * ‖u‖) :=
        mul_le_mul_of_nonneg_left (integral_norm_le_sqrt_mul_norm_Lp (ht0.trans htf) u)
          (by positivity)
    _ = C * ‖sys.B1Tilde‖ * Real.sqrt (tf - t0) * ‖u‖ := by ring

/-- Continuity of `t ↦ l2StateVar1 sys t0 tf u t` on `[t₀, t_f]` for every
`u ∈ L²((t₀, t_f]; U)`. -/
private lemma continuousOn_l2StateVar1 (sys : RadialPDAE X Z U)
    {t0 tf : ℝ} (ht : t0 ≤ tf) (u : Lp U 2 (volume.restrict (Ioc t0 tf))) :
    ContinuousOn (fun t ↦ l2StateVar1 sys t0 tf u t) (Icc t0 tf) := by
  have : IsFiniteMeasure (volume.restrict (Ioc t0 tf)) := isFiniteMeasure_Ioc t0 tf
  have hu_int : IntegrableOn (u : ℝ → U) (Ioc t0 tf) volume := (Lp.memLp u).integrable one_le_two
  obtain ⟨C, hC1, hC⟩ := exists_semigroup_bound_on_interval sys ht
  let F : ℝ → ℝ → sys.X1 := fun t s ↦
    if s ≤ t then sys.T.realOperator (t - s) (sys.B1Tilde ((u : ℝ → U) s)) else 0
  have hF_int : ∀ t ∈ Icc t0 tf,
      l2StateVar1 sys t0 tf u t = ∫ s in Ioc t0 tf, F t s := fun t ht' ↦ by
    rw [l2StateVar1]
    have hsplit : Ioc t0 tf = Ioc t0 t ∪ Ioc t tf := (Ioc_union_Ioc_eq_Ioc ht'.1 ht'.2).symm
    have hdisj : Disjoint (Ioc t0 t) (Ioc t tf) := Ioc_disjoint_Ioc_of_le le_rfl
    have h1 := integrableOn_semigroup_B1Tilde_l2 sys ht'.1 ht'.2 u
    have hF_left : IntegrableOn (F t) (Ioc t0 t) volume :=
      h1.congr_fun (fun s hs ↦ by simp [F, hs.2]) measurableSet_Ioc
    have hF_right : IntegrableOn (F t) (Ioc t tf) volume :=
      integrableOn_zero.congr_fun (fun s hs ↦ by simp [F, not_le.mpr hs.1]) measurableSet_Ioc
    have hunion : (∫ s in Ioc t0 tf, F t s) =
        (∫ s in Ioc t0 t, F t s) + ∫ s in Ioc t tf, F t s := by
      conv_lhs => rw [hsplit]
      exact setIntegral_union hdisj measurableSet_Ioc hF_left hF_right
    have hz : ∫ s in Ioc t tf, F t s = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by simp [F, not_le.mpr hs.1]
    rw [hunion, hz, add_zero]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by simp [F, hs.2]
  intro t ht'
  rw [ContinuousWithinAt]
  have hdom : Tendsto (fun τ ↦ ∫ s in Ioc t0 tf, F τ s) (𝓝[Icc t0 tf] t)
      (𝓝 (∫ s in Ioc t0 tf, F t s)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun s ↦ C * ‖sys.B1Tilde‖ * ‖(u : ℝ → U) s‖) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      have h1 := integrableOn_semigroup_B1Tilde_l2 sys hτ.1 hτ.2 u
      have hsplit : Ioc t0 tf = Ioc t0 τ ∪ Ioc τ tf := (Ioc_union_Ioc_eq_Ioc hτ.1 hτ.2).symm
      have hF_left : IntegrableOn (F τ) (Ioc t0 τ) volume :=
        h1.congr_fun (fun s hs ↦ by simp [F, hs.2]) measurableSet_Ioc
      have hF_right : IntegrableOn (F τ) (Ioc τ tf) volume :=
        integrableOn_zero.congr_fun (fun s hs ↦ by simp [F, not_le.mpr hs.1]) measurableSet_Ioc
      exact (hsplit ▸ (hF_left.union hF_right)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      by_cases hst : s ≤ τ
      · simp only [F, hst, ↓reduceIte]
        have hts : τ - s ∈ Icc (0 : ℝ) (tf - t0) := ⟨sub_nonneg.mpr hst, by linarith [hs.1, hτ.2]⟩
        calc ‖sys.T.realOperator (τ - s) (sys.B1Tilde ((u : ℝ → U) s))‖
            ≤ ‖sys.T.realOperator (τ - s)‖ * ‖sys.B1Tilde ((u : ℝ → U) s)‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ C * (‖sys.B1Tilde‖ * ‖(u : ℝ → U) s‖) :=
              mul_le_mul (hC _ hts) (sys.B1Tilde.le_opNorm _) (norm_nonneg _) (by linarith)
          _ = C * ‖sys.B1Tilde‖ * ‖(u : ℝ → U) s‖ := by ring
      · simp only [F, hst, ↓reduceIte, norm_zero]
        positivity
    · exact hu_int.norm.const_mul _
    · have hne : ∀ᵐ s ∂(volume.restrict (Ioc t0 tf)), s ≠ t := by
        rw [ae_iff]
        have hsub : {s : ℝ | ¬ s ≠ t} = {t} := by ext s; simp
        rw [hsub]
        have hle0 : (volume.restrict (Ioc t0 tf)) {t} ≤ 0 :=
          (Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton
        exact le_antisymm hle0 bot_le
      filter_upwards [hne] with s hst
      rcases lt_or_gt_of_ne hst with hlt | hgt
      · have hev : ∀ᶠ τ in 𝓝[Icc t0 tf] t, F τ s =
            sys.T.realOperator (τ - s) (sys.B1Tilde ((u : ℝ → U) s)) := by
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hlt)] with τ hτ
          simp [F, hτ.le]
        have hcont : Tendsto
            (fun τ ↦ sys.T.realOperator (τ - s) (sys.B1Tilde ((u : ℝ → U) s)))
            (𝓝[Icc t0 tf] t)
            (𝓝 (sys.T.realOperator (t - s) (sys.B1Tilde ((u : ℝ → U) s)))) :=
          ((sys.T.continuous_realOperator_apply (sys.B1Tilde ((u : ℝ → U) s))).comp
            (continuous_id.sub continuous_const)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        simpa [F, hlt.le] using hcont.congr' (hev.mono fun _ h ↦ h.symm)
      · have hev : ∀ᶠ τ in 𝓝[Icc t0 tf] t, F τ s = 0 := by
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hgt)] with τ hτ
          simp [F, not_le.mpr hτ]
        simpa [F, not_le.mpr hgt] using (tendsto_const_nhds (x := (0 : sys.X1))).congr'
          (hev.mono fun _ h ↦ h.symm)
  rw [hF_int t ht']
  exact hdom.congr' (Eventually.mono self_mem_nhdsWithin fun τ hτ ↦ (hF_int τ hτ).symm)

private lemma l2StateVar1_add (sys : RadialPDAE X Z U) {t0 tf t : ℝ} (ht0 : t0 ≤ t) (htf : t ≤ tf)
    (u v : Lp U 2 (volume.restrict (Ioc t0 tf))) :
    l2StateVar1 sys t0 tf (u + v) t = l2StateVar1 sys t0 tf u t + l2StateVar1 sys t0 tf v t := by
  have hu := integrableOn_semigroup_B1Tilde_l2 sys ht0 htf u
  have hv := integrableOn_semigroup_B1Tilde_l2 sys ht0 htf v
  have hae : (fun s ↦ sys.T.realOperator (t - s) (sys.B1Tilde (((u + v : Lp U 2 _) : ℝ → U) s)))
      =ᵐ[volume.restrict (Ioc t0 t)]
      fun s ↦ sys.T.realOperator (t - s) (sys.B1Tilde ((u : ℝ → U) s)) +
        sys.T.realOperator (t - s) (sys.B1Tilde ((v : ℝ → U) s)) := by
    have hadd := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right htf)
      (Lp.coeFn_add u v)
    filter_upwards [hadd] with s hs
    have hpt : ((u + v : Lp U 2 _) : ℝ → U) s = (u : ℝ → U) s + (v : ℝ → U) s := hs
    rw [hpt, map_add, map_add]
  rw [l2StateVar1, integral_congr_ae hae, integral_add hu hv]
  rfl

private lemma l2StateVar1_smul (sys : RadialPDAE X Z U) {t0 tf t : ℝ} (_ht0 : t0 ≤ t) (htf : t ≤ tf)
    (c : ℝ) (u : Lp U 2 (volume.restrict (Ioc t0 tf))) :
    l2StateVar1 sys t0 tf (c • u) t = c • l2StateVar1 sys t0 tf u t := by
  have hae : (fun s ↦ sys.T.realOperator (t - s) (sys.B1Tilde (((c • u : Lp U 2 _) : ℝ → U) s)))
      =ᵐ[volume.restrict (Ioc t0 t)]
      fun s ↦ c • sys.T.realOperator (t - s) (sys.B1Tilde ((u : ℝ → U) s)) := by
    have hsm := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right htf)
      (Lp.coeFn_smul c u)
    filter_upwards [hsm] with s hs
    have hpt : ((c • u : Lp U 2 _) : ℝ → U) s = c • (u : ℝ → U) s := hs
    rw [hpt, map_smul, map_smul]
  rw [l2StateVar1, integral_congr_ae hae, integral_smul]
  rfl

/-- The bilinear form `a(u, v)` on `L²((t₀, t_f]; U)` defining the Hessian of the reduced
quadratic cost. -/
private def l2HessianFun (w : QuadraticWeights sys) (t0 tf : ℝ)
    (u v : Lp U 2 (volume.restrict (Ioc t0 tf))) : ℝ :=
  ⟪l2StateVar1 sys t0 tf u tf, w.G1 (l2StateVar1 sys t0 tf v tf)⟫ +
    (∫ s in Ioc t0 tf, ⟪l2StateVar1 sys t0 tf u s, w.Q1 (l2StateVar1 sys t0 tf v s)⟫) +
    ⟪u, w.RTilde.compLp v⟫

private lemma inner_compLp_RTilde_eq (w : QuadraticWeights sys) {t0 tf : ℝ}
    (u v : Lp U 2 (volume.restrict (Ioc t0 tf))) :
    ⟪u, w.RTilde.compLp v⟫ = ∫ s in Ioc t0 tf, ⟪(u : ℝ → U) s, w.RTilde ((v : ℝ → U) s)⟫ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [w.RTilde.coeFn_compLp v] with s hs
  rw [hs]

omit [CompleteSpace U] in
private lemma compLp_add (L : U →L[ℝ] U) {t0 tf : ℝ}
    (v1 v2 : Lp U 2 (volume.restrict (Ioc t0 tf))) :
    L.compLp (v1 + v2) = L.compLp v1 + L.compLp v2 :=
  (L.compLpₗ 2 (volume.restrict (Ioc t0 tf))).map_add v1 v2

omit [CompleteSpace U] in
private lemma compLp_smul (L : U →L[ℝ] U) {t0 tf : ℝ}
    (c : ℝ) (v : Lp U 2 (volume.restrict (Ioc t0 tf))) :
    L.compLp (c • v) = c • L.compLp v :=
  (L.compLpₗ 2 (volume.restrict (Ioc t0 tf))).map_smul c v

private lemma integrableOn_inner_Q1_l2StateVar1 (w : QuadraticWeights sys) {t0 tf : ℝ}
    (ht : t0 ≤ tf) (u v : Lp U 2 (volume.restrict (Ioc t0 tf))) :
    IntegrableOn (fun s ↦ ⟪l2StateVar1 sys t0 tf u s, w.Q1 (l2StateVar1 sys t0 tf v s)⟫)
      (Ioc t0 tf) volume := by
  have hcont : ContinuousOn
      (fun s ↦ ⟪l2StateVar1 sys t0 tf u s, w.Q1 (l2StateVar1 sys t0 tf v s)⟫) (Icc t0 tf) :=
    (continuousOn_l2StateVar1 sys ht u).inner
      (w.Q1.continuous.comp_continuousOn (continuousOn_l2StateVar1 sys ht v))
  exact (hcont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

/-- Bundled continuous bilinear form `l2Hessian` on `L²((t₀, t_f]; U)`. -/
private def l2Hessian (w : QuadraticWeights sys) {t0 tf : ℝ} (ht : t0 ≤ tf) :
    Lp U 2 (volume.restrict (Ioc t0 tf)) →L[ℝ]
      Lp U 2 (volume.restrict (Ioc t0 tf)) →L[ℝ] ℝ := by
  let C := (exists_semigroup_bound_on_interval sys ht).choose
  have hCspec := (exists_semigroup_bound_on_interval sys ht).choose_spec
  have hC0 : 0 ≤ C := by linarith [hCspec.1]
  let K := C * ‖sys.B1Tilde‖ * Real.sqrt (tf - t0)
  have hK0 : 0 ≤ K := by positivity
  let M := (‖w.G1‖ + (tf - t0) * ‖w.Q1‖) * K ^ 2 + ‖w.RTilde‖
  refine LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ l2HessianFun w t0 tf u v
          map_add' := fun v1 v2 ↦ by
            simp only [l2HessianFun, l2StateVar1_add sys ht le_rfl, map_add, inner_add_right,
              compLp_add]
            have h1 : (∫ s in Ioc t0 tf,
                ⟪l2StateVar1 sys t0 tf u s, w.Q1 (l2StateVar1 sys t0 tf (v1 + v2) s)⟫) =
              (∫ s in Ioc t0 tf, ⟪l2StateVar1 sys t0 tf u s, w.Q1 (l2StateVar1 sys t0 tf v1 s)⟫) +
              ∫ s in Ioc t0 tf, ⟪l2StateVar1 sys t0 tf u s, w.Q1 (l2StateVar1 sys t0 tf v2 s)⟫ := by
              rw [← integral_add (integrableOn_inner_Q1_l2StateVar1 w ht u v1)
                (integrableOn_inner_Q1_l2StateVar1 w ht u v2)]
              refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
              rw [l2StateVar1_add sys hs.1.le hs.2, map_add, inner_add_right]
            rw [h1]; ring
          map_smul' := fun c v ↦ by
            simp only [l2HessianFun, RingHom.id_apply, smul_eq_mul,
              l2StateVar1_smul sys ht le_rfl, map_smul, inner_smul_right, compLp_smul]
            have h1 : (∫ s in Ioc t0 tf,
                ⟪l2StateVar1 sys t0 tf u s, w.Q1 (l2StateVar1 sys t0 tf (c • v) s)⟫) =
              c * ∫ s in Ioc t0 tf,
                ⟪l2StateVar1 sys t0 tf u s, w.Q1 (l2StateVar1 sys t0 tf v s)⟫ := by
              rw [← integral_const_mul]
              refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
              rw [l2StateVar1_smul sys hs.1.le hs.2, map_smul, inner_smul_right]
            rw [h1]; ring }
      map_add' := fun u1 u2 ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, l2HessianFun,
          l2StateVar1_add sys ht le_rfl, inner_add_left]
        have h1 : (∫ s in Ioc t0 tf,
            ⟪l2StateVar1 sys t0 tf (u1 + u2) s, w.Q1 (l2StateVar1 sys t0 tf v s)⟫) =
          (∫ s in Ioc t0 tf, ⟪l2StateVar1 sys t0 tf u1 s, w.Q1 (l2StateVar1 sys t0 tf v s)⟫) +
          ∫ s in Ioc t0 tf, ⟪l2StateVar1 sys t0 tf u2 s, w.Q1 (l2StateVar1 sys t0 tf v s)⟫ := by
          rw [← integral_add (integrableOn_inner_Q1_l2StateVar1 w ht u1 v)
            (integrableOn_inner_Q1_l2StateVar1 w ht u2 v)]
          refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
          rw [l2StateVar1_add sys hs.1.le hs.2, inner_add_left]
        rw [h1]; ring
      map_smul' := fun c u ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          smul_eq_mul, l2HessianFun, l2StateVar1_smul sys ht le_rfl, inner_smul_left,
          RCLike.conj_to_real]
        have h1 : (∫ s in Ioc t0 tf,
            ⟪l2StateVar1 sys t0 tf (c • u) s, w.Q1 (l2StateVar1 sys t0 tf v s)⟫) =
          c * ∫ s in Ioc t0 tf,
            ⟪l2StateVar1 sys t0 tf u s, w.Q1 (l2StateVar1 sys t0 tf v s)⟫ := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
          rw [l2StateVar1_smul sys hs.1.le hs.2, inner_smul_left, RCLike.conj_to_real]
        rw [h1]; ring }
    M
    fun u v ↦ by
      have : IsFiniteMeasure (volume.restrict (Ioc t0 tf)) := isFiniteMeasure_Ioc t0 tf
      simp only [LinearMap.coe_mk, AddHom.coe_mk, l2HessianFun, Real.norm_eq_abs]
      have hbu : ∀ s ∈ Icc t0 tf, ‖l2StateVar1 sys t0 tf u s‖ ≤ K * ‖u‖ := fun s hs ↦
        norm_l2StateVar1_le sys hs.1 hs.2 hC0 hCspec.2 u
      have hbv : ∀ s ∈ Icc t0 tf, ‖l2StateVar1 sys t0 tf v s‖ ≤ K * ‖v‖ := fun s hs ↦
        norm_l2StateVar1_le sys hs.1 hs.2 hC0 hCspec.2 v
      have ht1 : |⟪l2StateVar1 sys t0 tf u tf, w.G1 (l2StateVar1 sys t0 tf v tf)⟫| ≤
          ‖w.G1‖ * K ^ 2 * ‖u‖ * ‖v‖ := by
        have h1 := abs_real_inner_le_norm (l2StateVar1 sys t0 tf u tf)
          (w.G1 (l2StateVar1 sys t0 tf v tf))
        have h2 := w.G1.le_opNorm (l2StateVar1 sys t0 tf v tf)
        have hu' := hbu tf ⟨ht, le_rfl⟩
        have hv' := hbv tf ⟨ht, le_rfl⟩
        calc |⟪l2StateVar1 sys t0 tf u tf, w.G1 (l2StateVar1 sys t0 tf v tf)⟫|
            ≤ ‖l2StateVar1 sys t0 tf u tf‖ * (‖w.G1‖ * ‖l2StateVar1 sys t0 tf v tf‖) :=
              h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
          _ ≤ (K * ‖u‖) * (‖w.G1‖ * (K * ‖v‖)) :=
              mul_le_mul hu' (mul_le_mul_of_nonneg_left hv' (norm_nonneg _))
                (by positivity) (by positivity)
          _ = ‖w.G1‖ * K ^ 2 * ‖u‖ * ‖v‖ := by ring
      have ht2 : |∫ s in Ioc t0 tf,
          ⟪l2StateVar1 sys t0 tf u s, w.Q1 (l2StateVar1 sys t0 tf v s)⟫| ≤
          (tf - t0) * ‖w.Q1‖ * K ^ 2 * ‖u‖ * ‖v‖ := by
        calc |∫ s in Ioc t0 tf, ⟪l2StateVar1 sys t0 tf u s, w.Q1 (l2StateVar1 sys t0 tf v s)⟫|
            ≤ ∫ s in Ioc t0 tf, |⟪l2StateVar1 sys t0 tf u s, w.Q1 (l2StateVar1 sys t0 tf v s)⟫| :=
              abs_integral_le_integral_abs
          _ ≤ ∫ _ in Ioc t0 tf, ‖w.Q1‖ * K ^ 2 * ‖u‖ * ‖v‖ := by
              refine setIntegral_mono_on (integrableOn_inner_Q1_l2StateVar1 w ht u v).abs
                (integrable_const _) measurableSet_Ioc fun s hs ↦ ?_
              have h1 := abs_real_inner_le_norm (l2StateVar1 sys t0 tf u s)
                (w.Q1 (l2StateVar1 sys t0 tf v s))
              have h2 := w.Q1.le_opNorm (l2StateVar1 sys t0 tf v s)
              have hu' := hbu s ⟨hs.1.le, hs.2⟩
              have hv' := hbv s ⟨hs.1.le, hs.2⟩
              calc |⟪l2StateVar1 sys t0 tf u s, w.Q1 (l2StateVar1 sys t0 tf v s)⟫|
                  ≤ ‖l2StateVar1 sys t0 tf u s‖ * (‖w.Q1‖ * ‖l2StateVar1 sys t0 tf v s‖) :=
                    h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
                _ ≤ (K * ‖u‖) * (‖w.Q1‖ * (K * ‖v‖)) :=
                    mul_le_mul hu' (mul_le_mul_of_nonneg_left hv' (norm_nonneg _))
                      (by positivity) (by positivity)
                _ = ‖w.Q1‖ * K ^ 2 * ‖u‖ * ‖v‖ := by ring
          _ = (tf - t0) * ‖w.Q1‖ * K ^ 2 * ‖u‖ * ‖v‖ := by
              rw [setIntegral_const_Ioc ht]; ring
      have ht3 : |⟪u, w.RTilde.compLp v⟫| ≤ ‖w.RTilde‖ * ‖u‖ * ‖v‖ := by
        calc |⟪u, w.RTilde.compLp v⟫| ≤ ‖u‖ * ‖w.RTilde.compLp v‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖u‖ * (‖w.RTilde‖ * ‖v‖) :=
              mul_le_mul_of_nonneg_left (w.RTilde.norm_compLp_le v) (norm_nonneg _)
          _ = ‖w.RTilde‖ * ‖u‖ * ‖v‖ := by ring
      have habs := abs_add_three
        ⟪l2StateVar1 sys t0 tf u tf, w.G1 (l2StateVar1 sys t0 tf v tf)⟫
        (∫ s in Ioc t0 tf, ⟪l2StateVar1 sys t0 tf u s, w.Q1 (l2StateVar1 sys t0 tf v s)⟫)
        ⟪u, w.RTilde.compLp v⟫
      calc |⟪l2StateVar1 sys t0 tf u tf, w.G1 (l2StateVar1 sys t0 tf v tf)⟫ +
              (∫ s in Ioc t0 tf, ⟪l2StateVar1 sys t0 tf u s, w.Q1 (l2StateVar1 sys t0 tf v s)⟫) +
              ⟪u, w.RTilde.compLp v⟫|
          ≤ ‖w.G1‖ * K ^ 2 * ‖u‖ * ‖v‖ +
              (tf - t0) * ‖w.Q1‖ * K ^ 2 * ‖u‖ * ‖v‖ + ‖w.RTilde‖ * ‖u‖ * ‖v‖ := by linarith
        _ = M * ‖u‖ * ‖v‖ := by simp only [M]; ring

/-- Uniform coercivity of `l2Hessian` with constant `ε > 0`. -/
private lemma isCoercive_l2Hessian (w : QuadraticWeights sys) {t0 tf : ℝ} (ht : t0 ≤ tf) :
    IsCoercive (l2Hessian w ht) := by
  refine ⟨w.eps, w.eps_pos, fun u ↦ ?_⟩
  change w.eps * ‖u‖ * ‖u‖ ≤ l2HessianFun w t0 tf u u
  rw [l2HessianFun]
  have h1 : 0 ≤ ⟪l2StateVar1 sys t0 tf u tf, w.G1 (l2StateVar1 sys t0 tf u tf)⟫ :=
    w.G1_nonneg _
  have h2 : 0 ≤ ∫ s in Ioc t0 tf,
      ⟪l2StateVar1 sys t0 tf u s, w.Q1 (l2StateVar1 sys t0 tf u s)⟫ :=
    setIntegral_nonneg measurableSet_Ioc fun s _ ↦ w.Q1_nonneg _
  have hsq_eq : ∫ s in Ioc t0 tf, ‖(u : ℝ → U) s‖ ^ 2 = ‖u‖ ^ 2 := by
    have hinner : ⟪u, u⟫ = ∫ s in Ioc t0 tf, ⟪(u : ℝ → U) s, (u : ℝ → U) s⟫ := L2.inner_def u u
    rw [real_inner_self_eq_norm_sq] at hinner
    rw [hinner]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    exact (real_inner_self_eq_norm_sq ((u : ℝ → U) s)).symm
  have hsq_int : IntegrableOn (fun s ↦ ‖(u : ℝ → U) s‖ ^ 2) (Ioc t0 tf) volume :=
    (Lp.memLp u).norm.integrable_sq
  have hRT_int : IntegrableOn (fun s ↦ ⟪(u : ℝ → U) s, w.RTilde ((u : ℝ → U) s)⟫)
      (Ioc t0 tf) volume := by
    have hi : Integrable (fun s ↦ ⟪(u : ℝ → U) s, (w.RTilde.compLp u : ℝ → U) s⟫)
        (volume.restrict (Ioc t0 tf)) :=
      L2.integrable_inner (𝕜 := ℝ) u (w.RTilde.compLp u)
    refine hi.congr ?_
    filter_upwards [w.RTilde.coeFn_compLp u] with s hs
    simp [hs]
  have h3 : w.eps * ‖u‖ ^ 2 ≤ ⟪u, w.RTilde.compLp u⟫ := by
    rw [inner_compLp_RTilde_eq, ← hsq_eq, ← integral_const_mul]
    exact setIntegral_mono_on (hsq_int.const_mul w.eps) hRT_int
      measurableSet_Ioc fun s _ ↦ w.RTilde_coercive _
  nlinarith

/-- The bounded linear functional `ℓ(v)` on `L²((t₀, t_f]; U)` from the initial state `x₁₀`. -/
private def l2LinearFunctional (w : QuadraticWeights sys) (x10 : sys.X1) {t0 tf : ℝ}
    (ht : t0 ≤ tf) : StrongDual ℝ (Lp U 2 (volume.restrict (Ioc t0 tf))) := by
  let C := (exists_semigroup_bound_on_interval sys ht).choose
  have hCspec := (exists_semigroup_bound_on_interval sys ht).choose_spec
  have hC0 : 0 ≤ C := by linarith [hCspec.1]
  let K := C * ‖sys.B1Tilde‖ * Real.sqrt (tf - t0)
  have hK0 : 0 ≤ K := by positivity
  let M := (‖w.G1‖ + (tf - t0) * ‖w.Q1‖) * C * ‖x10‖ * K
  refine LinearMap.mkContinuous
    { toFun := fun v ↦
        -(⟪sys.T.realOperator (tf - t0) x10, w.G1 (l2StateVar1 sys t0 tf v tf)⟫ +
          ∫ s in Ioc t0 tf,
            ⟪sys.T.realOperator (s - t0) x10, w.Q1 (l2StateVar1 sys t0 tf v s)⟫)
      map_add' := fun v1 v2 ↦ by
        have hint : ∀ v : Lp U 2 (volume.restrict (Ioc t0 tf)),
            IntegrableOn
              (fun s ↦ ⟪sys.T.realOperator (s - t0) x10, w.Q1 (l2StateVar1 sys t0 tf v s)⟫)
              (Ioc t0 tf) volume := fun v ↦ by
          have hcont : ContinuousOn
              (fun s ↦ ⟪sys.T.realOperator (s - t0) x10, w.Q1 (l2StateVar1 sys t0 tf v s)⟫)
              (Icc t0 tf) :=
            (sys.T.continuousOn_realOperator_apply
              (continuous_id.sub continuous_const).continuousOn continuousOn_const).inner
              (w.Q1.continuous.comp_continuousOn (continuousOn_l2StateVar1 sys ht v))
          exact (hcont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
        have hsum :
            (∫ s in Ioc t0 tf,
              ⟪sys.T.realOperator (s - t0) x10, w.Q1 (l2StateVar1 sys t0 tf (v1 + v2) s)⟫) =
            (∫ s in Ioc t0 tf,
              ⟪sys.T.realOperator (s - t0) x10, w.Q1 (l2StateVar1 sys t0 tf v1 s)⟫) +
            ∫ s in Ioc t0 tf,
              ⟪sys.T.realOperator (s - t0) x10, w.Q1 (l2StateVar1 sys t0 tf v2 s)⟫ := by
          rw [← integral_add (hint v1) (hint v2)]
          refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
          rw [l2StateVar1_add sys hs.1.le hs.2, map_add, inner_add_right]
        rw [l2StateVar1_add sys ht le_rfl, map_add, inner_add_right, hsum]
        ring
      map_smul' := fun c v ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        have hsm :
            (∫ s in Ioc t0 tf,
              ⟪sys.T.realOperator (s - t0) x10, w.Q1 (l2StateVar1 sys t0 tf (c • v) s)⟫) =
            c * ∫ s in Ioc t0 tf,
              ⟪sys.T.realOperator (s - t0) x10, w.Q1 (l2StateVar1 sys t0 tf v s)⟫ := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
          rw [l2StateVar1_smul sys hs.1.le hs.2, map_smul, inner_smul_right]
        rw [l2StateVar1_smul sys ht le_rfl, map_smul, inner_smul_right, hsm]
        ring }
    M
    fun v ↦ by
      have : IsFiniteMeasure (volume.restrict (Ioc t0 tf)) := isFiniteMeasure_Ioc t0 tf
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, abs_neg]
      have hbv : ∀ s ∈ Icc t0 tf, ‖l2StateVar1 sys t0 tf v s‖ ≤ K * ‖v‖ := fun s hs ↦
        norm_l2StateVar1_le sys hs.1 hs.2 hC0 hCspec.2 v
      have hT : ∀ s ∈ Icc t0 tf, ‖sys.T.realOperator (s - t0) x10‖ ≤ C * ‖x10‖ := fun s hs ↦ by
        have h1 := (sys.T.realOperator (s - t0)).le_opNorm x10
        have h2 := hCspec.2 (s - t0) ⟨sub_nonneg.mpr hs.1, sub_le_sub_right hs.2 t0⟩
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
      have ht1 : |⟪sys.T.realOperator (tf - t0) x10, w.G1 (l2StateVar1 sys t0 tf v tf)⟫| ≤
          ‖w.G1‖ * C * ‖x10‖ * K * ‖v‖ := by
        have h1 := abs_real_inner_le_norm (sys.T.realOperator (tf - t0) x10)
          (w.G1 (l2StateVar1 sys t0 tf v tf))
        have h2 := w.G1.le_opNorm (l2StateVar1 sys t0 tf v tf)
        have h3 := hT tf ⟨ht, le_rfl⟩
        have h4 := hbv tf ⟨ht, le_rfl⟩
        calc |⟪sys.T.realOperator (tf - t0) x10, w.G1 (l2StateVar1 sys t0 tf v tf)⟫|
            ≤ ‖sys.T.realOperator (tf - t0) x10‖ * (‖w.G1‖ * ‖l2StateVar1 sys t0 tf v tf‖) :=
              h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
          _ ≤ (C * ‖x10‖) * (‖w.G1‖ * (K * ‖v‖)) :=
              mul_le_mul h3 (mul_le_mul_of_nonneg_left h4 (norm_nonneg _))
                (by positivity) (by positivity)
          _ = ‖w.G1‖ * C * ‖x10‖ * K * ‖v‖ := by ring
      have ht2 : |∫ s in Ioc t0 tf,
          ⟪sys.T.realOperator (s - t0) x10, w.Q1 (l2StateVar1 sys t0 tf v s)⟫| ≤
          (tf - t0) * ‖w.Q1‖ * C * ‖x10‖ * K * ‖v‖ := by
        have hcont : ContinuousOn
            (fun s ↦ ⟪sys.T.realOperator (s - t0) x10, w.Q1 (l2StateVar1 sys t0 tf v s)⟫)
            (Icc t0 tf) :=
          (sys.T.continuousOn_realOperator_apply
            (continuous_id.sub continuous_const).continuousOn continuousOn_const).inner
            (w.Q1.continuous.comp_continuousOn (continuousOn_l2StateVar1 sys ht v))
        calc |∫ s in Ioc t0 tf,
                ⟪sys.T.realOperator (s - t0) x10, w.Q1 (l2StateVar1 sys t0 tf v s)⟫|
            ≤ ∫ s in Ioc t0 tf,
                |⟪sys.T.realOperator (s - t0) x10, w.Q1 (l2StateVar1 sys t0 tf v s)⟫| :=
              abs_integral_le_integral_abs
          _ ≤ ∫ _ in Ioc t0 tf, ‖w.Q1‖ * C * ‖x10‖ * K * ‖v‖ := by
              refine setIntegral_mono_on
                ((hcont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self).abs
                (integrable_const _) measurableSet_Ioc fun s hs ↦ ?_
              have h1 := abs_real_inner_le_norm (sys.T.realOperator (s - t0) x10)
                (w.Q1 (l2StateVar1 sys t0 tf v s))
              have h2 := w.Q1.le_opNorm (l2StateVar1 sys t0 tf v s)
              have h3 := hT s ⟨hs.1.le, hs.2⟩
              have h4 := hbv s ⟨hs.1.le, hs.2⟩
              calc |⟪sys.T.realOperator (s - t0) x10, w.Q1 (l2StateVar1 sys t0 tf v s)⟫|
                  ≤ ‖sys.T.realOperator (s - t0) x10‖ * (‖w.Q1‖ * ‖l2StateVar1 sys t0 tf v s‖) :=
                    h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
                _ ≤ (C * ‖x10‖) * (‖w.Q1‖ * (K * ‖v‖)) :=
                    mul_le_mul h3 (mul_le_mul_of_nonneg_left h4 (norm_nonneg _))
                      (by positivity) (by positivity)
                _ = ‖w.Q1‖ * C * ‖x10‖ * K * ‖v‖ := by ring
          _ = (tf - t0) * ‖w.Q1‖ * C * ‖x10‖ * K * ‖v‖ := by
              rw [setIntegral_const_Ioc ht]; ring
      calc |⟪sys.T.realOperator (tf - t0) x10, w.G1 (l2StateVar1 sys t0 tf v tf)⟫ +
              ∫ s in Ioc t0 tf,
                ⟪sys.T.realOperator (s - t0) x10, w.Q1 (l2StateVar1 sys t0 tf v s)⟫|
          ≤ |⟪sys.T.realOperator (tf - t0) x10, w.G1 (l2StateVar1 sys t0 tf v tf)⟫| +
              |∫ s in Ioc t0 tf,
                ⟪sys.T.realOperator (s - t0) x10, w.Q1 (l2StateVar1 sys t0 tf v s)⟫| :=
            abs_add_le _ _
        _ ≤ ‖w.G1‖ * C * ‖x10‖ * K * ‖v‖ + (tf - t0) * ‖w.Q1‖ * C * ‖x10‖ * K * ‖v‖ := by
            linarith
        _ = M * ‖v‖ := by simp only [M]; ring

/-- Terminal adjoint-exchange identity for `l2StateVar1` against any `L²` test function `v`. -/
private lemma integral_inner_G1_l2StateVar1 (w : QuadraticWeights sys)
    (x1f : sys.X1) {t0 tf : ℝ} (ht : t0 ≤ tf)
    (v : Lp U 2 (volume.restrict (Ioc t0 tf))) :
    ⟪x1f, w.G1 (l2StateVar1 sys t0 tf v tf)⟫ =
      ∫ s in Ioc t0 tf,
        ⟪sys.B1Tilde.adjoint (sys.TAdj.realOperator (tf - s) (w.G1 x1f)),
          (v : ℝ → U) s⟫ := by
  have : IsFiniteMeasure (volume.restrict (Ioc t0 tf)) := isFiniteMeasure_Ioc t0 tf
  rw [l2StateVar1, ← w.adjoint_G1, ContinuousLinearMap.adjoint_inner_right, w.adjoint_G1,
    ← innerSL_apply_apply ℝ (w.G1 x1f),
    ← (innerSL ℝ (w.G1 x1f)).integral_comp_comm
      (integrableOn_semigroup_B1Tilde_l2 sys ht le_rfl v)]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  rw [innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_left,
    TAdj_realOperator, ContinuousLinearMap.adjoint_inner_left]

/-- Running-cost Fubini adjoint-exchange identity for `l2StateVar1` against any `L²` test
function `v` and any continuous curve `x₁` on `[t₀, t_f]`. -/
private lemma integral_inner_Q1_l2StateVar1 (w : QuadraticWeights sys)
    {x1 : ℝ → sys.X1} {t0 tf : ℝ} (ht : t0 ≤ tf)
    (hx1 : ContinuousOn x1 (Icc t0 tf))
    (v : Lp U 2 (volume.restrict (Ioc t0 tf))) :
    (∫ s in Ioc t0 tf, ⟪x1 s, w.Q1 (l2StateVar1 sys t0 tf v s)⟫) =
      ∫ r in Ioc t0 tf,
        ⟪sys.B1Tilde.adjoint (∫ s in r..tf, sys.TAdj.realOperator (s - r) (w.Q1 (x1 s))),
          (v : ℝ → U) r⟫ := by
  have : IsFiniteMeasure (volume.restrict (Ioc t0 tf)) := isFiniteMeasure_Ioc t0 tf
  have hv_int : IntegrableOn (v : ℝ → U) (Ioc t0 tf) volume := (Lp.memLp v).integrable one_le_two
  obtain ⟨C, hC1, hC⟩ := exists_semigroup_bound_on_interval sys ht
  let F : ℝ × ℝ → ℝ := fun p ↦
    ⟪w.Q1 (x1 p.1), sys.T.realOperator (p.1 - p.2) (sys.B1Tilde ((v : ℝ → U) p.2))⟫
  let K : ℝ × ℝ → ℝ := fun p ↦ if p.2 ≤ p.1 then F p else 0
  have hQ1_bdd : ∃ BQ : ℝ, 0 ≤ BQ ∧ ∀ s ∈ Icc t0 tf, ‖w.Q1 (x1 s)‖ ≤ BQ := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (w.Q1.continuous.comp_continuousOn hx1)
    exact ⟨max B 0, le_max_right _ _, fun s hs ↦ (hB s hs).trans (le_max_left _ _)⟩
  obtain ⟨BQ, hBQ0, hBQ⟩ := hQ1_bdd
  have hF_meas : AEStronglyMeasurable F
      ((volume.restrict (Ioc t0 tf)).prod (volume.restrict (Ioc t0 tf))) := by
    have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ w.Q1 (x1 p.1))
        ((volume.restrict (Ioc t0 tf)).prod (volume.restrict (Ioc t0 tf))) :=
      (((w.Q1.continuous.comp_continuousOn hx1).mono Ioc_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioc).comp_fst
    have h2 : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ sys.T.realOperator (p.1 - p.2) (sys.B1Tilde ((v : ℝ → U) p.2)))
        ((volume.restrict (Ioc t0 tf)).prod (volume.restrict (Ioc t0 tf))) := by
      have hBv : AEStronglyMeasurable (fun r ↦ sys.B1Tilde ((v : ℝ → U) r))
          (volume.restrict (Ioc t0 tf)) :=
        sys.B1Tilde.continuous.comp_aestronglyMeasurable hv_int.aestronglyMeasurable
      have hcont : Continuous
          (fun q : (ℝ × ℝ) × sys.X1 ↦ sys.T.realOperator (q.1.1 - q.1.2) q.2) :=
        (continuous_realOperator_uncurry sys.T).comp
          (((continuous_fst.comp continuous_fst).sub (continuous_snd.comp continuous_fst)).prodMk
            continuous_snd)
      exact hcont.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk hBv.comp_snd)
    exact continuous_inner.comp_aestronglyMeasurable (h1.prodMk h2)
  have hF_int :
      Integrable F ((volume.restrict (Ioc t0 tf)).prod (volume.restrict (Ioc t0 tf))) := by
    have hbound : Integrable (fun p : ℝ × ℝ ↦ BQ * C * ‖sys.B1Tilde‖ * ‖(v : ℝ → U) p.2‖)
        ((volume.restrict (Ioc t0 tf)).prod (volume.restrict (Ioc t0 tf))) :=
      (integrable_const (BQ * C * ‖sys.B1Tilde‖)).mul_prod hv_int.norm
    refine Integrable.mono' hbound hF_meas ?_
    have hmem : ∀ᵐ p ∂((volume.restrict (Ioc t0 tf)).prod (volume.restrict (Ioc t0 tf))),
        p ∈ Ioc t0 tf ×ˢ Ioc t0 tf := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    filter_upwards [hmem] with p hp
    have h1 : ‖w.Q1 (x1 p.1)‖ ≤ BQ := hBQ p.1 ⟨hp.1.1.le, hp.1.2⟩
    have h2 : ‖sys.T.realOperator (p.1 - p.2)‖ ≤ C := by
      by_cases hle : p.2 ≤ p.1
      · exact hC (p.1 - p.2) ⟨sub_nonneg.mpr hle, by linarith [hp.1.2, hp.2.1]⟩
      · have hneg : p.1 - p.2 ≤ 0 := by linarith
        have heq : sys.T.realOperator (p.1 - p.2) = ContinuousLinearMap.id ℝ sys.X1 := by
          rw [StronglyContinuousSemigroup.realOperator_def, Real.toNNReal_of_nonpos hneg,
            sys.T.map_zero]
        rw [heq]
        exact ContinuousLinearMap.norm_id_le.trans hC1
    calc ‖F p‖ = |⟪w.Q1 (x1 p.1), sys.T.realOperator (p.1 - p.2)
            (sys.B1Tilde ((v : ℝ → U) p.2))⟫| := Real.norm_eq_abs _
      _ ≤ ‖w.Q1 (x1 p.1)‖ * ‖sys.T.realOperator (p.1 - p.2) (sys.B1Tilde ((v : ℝ → U) p.2))‖ :=
            abs_real_inner_le_norm _ _
      _ ≤ BQ * (C * (‖sys.B1Tilde‖ * ‖(v : ℝ → U) p.2‖)) := by
            refine mul_le_mul h1 ?_ (norm_nonneg _) hBQ0
            exact (ContinuousLinearMap.le_opNorm _ _).trans <|
              mul_le_mul h2 (sys.B1Tilde.le_opNorm _) (norm_nonneg _) (by linarith)
      _ = BQ * C * ‖sys.B1Tilde‖ * ‖(v : ℝ → U) p.2‖ := by ring
  have hmeas_tri : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
    (isClosed_le continuous_snd continuous_fst).measurableSet
  have hK_int :
      Integrable K ((volume.restrict (Ioc t0 tf)).prod (volume.restrict (Ioc t0 tf))) := by
    have hK_eq : K = Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} F := by
      ext p; simp [K, F, Set.indicator]
    rw [hK_eq]
    exact hF_int.indicator hmeas_tri
  have hfub :
      (∫ s in Ioc t0 tf, ∫ r in Ioc t0 tf, K (s, r)) =
      ∫ r in Ioc t0 tf, ∫ s in Ioc t0 tf, K (s, r) :=
    MeasureTheory.integral_integral_swap (f := fun s r ↦ K (s, r)) hK_int
  have hterm2_lhs :
      (∫ s in Ioc t0 tf, ⟪x1 s, w.Q1 (l2StateVar1 sys t0 tf v s)⟫) =
      ∫ s in Ioc t0 tf, ∫ r in Ioc t0 tf, K (s, r) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hint := integrableOn_semigroup_B1Tilde_l2 sys hs.1.le hs.2 v
    have hQ1_eq : ⟪x1 s, w.Q1 (l2StateVar1 sys t0 tf v s)⟫ =
        ⟪w.Q1 (x1 s), l2StateVar1 sys t0 tf v s⟫ :=
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp w.isSelfAdjoint_Q1 _ _).symm
    rw [hQ1_eq, l2StateVar1, ← innerSL_apply_apply ℝ (w.Q1 (x1 s)),
      ← (innerSL ℝ (w.Q1 (x1 s))).integral_comp_comm hint]
    have hsplit : Ioc t0 tf = Ioc t0 s ∪ Ioc s tf := (Ioc_union_Ioc_eq_Ioc hs.1.le hs.2).symm
    have hdisj : Disjoint (Ioc t0 s) (Ioc s tf) := Ioc_disjoint_Ioc_of_le le_rfl
    have hK_left : IntegrableOn (fun r ↦ K (s, r)) (Ioc t0 s) volume :=
      ((innerSL ℝ (w.Q1 (x1 s))).integrable_comp hint).congr
        (Eventually.mono (ae_restrict_mem measurableSet_Ioc) fun r hr ↦ by
          simp [K, F, hr.2, innerSL_apply_apply])
    have hK_right : IntegrableOn (fun r ↦ K (s, r)) (Ioc s tf) volume :=
      integrableOn_zero.congr
        (Eventually.mono (ae_restrict_mem measurableSet_Ioc) fun r hr ↦ by
          simp [K, not_le.mpr hr.1])
    have hunion : (∫ r in Ioc t0 tf, K (s, r)) =
        (∫ r in Ioc t0 s, K (s, r)) + ∫ r in Ioc s tf, K (s, r) := by
      conv_lhs => rw [hsplit]
      exact setIntegral_union hdisj measurableSet_Ioc hK_left hK_right
    have hz : ∫ r in Ioc s tf, K (s, r) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ by simp [K, not_le.mpr hr.1]
    rw [hunion, hz, add_zero]
    exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
      simp [K, F, hr.2, innerSL_apply_apply]
  have hterm2_rhs :
      (∫ r in Ioc t0 tf,
        ⟪sys.B1Tilde.adjoint (∫ s in r..tf, sys.TAdj.realOperator (s - r) (w.Q1 (x1 s))),
          (v : ℝ → U) r⟫) =
      ∫ r in Ioc t0 tf, ∫ s in Ioc t0 tf, K (s, r) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    have hr_le : r ≤ tf := hr.2
    have hcont_s : ContinuousOn
        (fun s ↦ sys.TAdj.realOperator (s - r) (w.Q1 (x1 s))) (Icc r tf) :=
      sys.TAdj.continuousOn_realOperator_apply
        (continuous_id.sub continuous_const).continuousOn
        ((w.Q1.continuous.comp_continuousOn hx1).mono (Icc_subset_Icc_left hr.1.le))
    have hint_s : IntervalIntegrable
        (fun s ↦ sys.TAdj.realOperator (s - r) (w.Q1 (x1 s))) volume r tf := by
      rw [← uIcc_of_le hr_le] at hcont_s
      exact hcont_s.intervalIntegrable
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm,
      ← innerSL_apply_apply ℝ (sys.B1Tilde ((v : ℝ → U) r)),
      ← (innerSL ℝ (sys.B1Tilde ((v : ℝ → U) r))).intervalIntegral_comp_comm hint_s,
      intervalIntegral.integral_of_le hr_le]
    have hsplit : Ioc t0 tf = Ioc t0 r ∪ Ioc r tf := (Ioc_union_Ioc_eq_Ioc hr.1.le hr_le).symm
    have hdisj : Disjoint (Ioc t0 r) (Ioc r tf) := Ioc_disjoint_Ioc_of_le le_rfl
    have hK_right : IntegrableOn (fun s ↦ K (s, r)) (Ioc r tf) volume := by
      have hint' := (innerSL ℝ (sys.B1Tilde ((v : ℝ → U) r))).integrable_comp hint_s.1
      refine hint'.congr (Eventually.mono (ae_restrict_mem measurableSet_Ioc) fun s hs ↦ ?_)
      simp only [K, F, hs.1.le, ↓reduceIte, innerSL_apply_apply, TAdj_realOperator,
        ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
    have hK_left : IntegrableOn (fun s ↦ K (s, r)) (Ioc t0 r) volume := by
      have hae_z : (fun s ↦ K (s, r)) =ᵐ[volume.restrict (Ioc t0 r)] 0 := by
        have hIoo : volume.restrict (Ioc t0 r) = volume.restrict (Ioo t0 r) :=
          Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
        rw [hIoo]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        simp [K, not_le.mpr hs.2]
      exact (integrableOn_zero (μ := volume) (s := Ioc t0 r)).congr hae_z.symm
    have hunion : (∫ s in Ioc t0 tf, K (s, r)) =
        (∫ s in Ioc t0 r, K (s, r)) + ∫ s in Ioc r tf, K (s, r) := by
      conv_lhs => rw [hsplit]
      exact setIntegral_union hdisj measurableSet_Ioc hK_left hK_right
    have hz : ∫ s in Ioc t0 r, K (s, r) = 0 := by
      have hIoo : ∫ s in Ioo t0 r, K (s, r) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by simp [K, not_le.mpr hs.2]
      rwa [← integral_Ioc_eq_integral_Ioo] at hIoo
    rw [hunion, hz, zero_add]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    simp only [K, F, hs.1.le, ↓reduceIte, innerSL_apply_apply, TAdj_realOperator,
      ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  rw [hterm2_lhs, hfub, ← hterm2_rhs]

/-- Adjoint-exchange identity for `l2StateVar1` against any `L²` test function `v` and any
continuous curve `x₁` on `[t₀, t_f]`. -/
private lemma integral_inner_l2_adjoint_exchange (w : QuadraticWeights sys)
    {x1 : ℝ → sys.X1} {t0 tf : ℝ} (ht : t0 ≤ tf)
    (hx1 : ContinuousOn x1 (Icc t0 tf))
    (v : Lp U 2 (volume.restrict (Ioc t0 tf))) :
    ⟪x1 tf, w.G1 (l2StateVar1 sys t0 tf v tf)⟫ +
      (∫ s in Ioc t0 tf, ⟪x1 s, w.Q1 (l2StateVar1 sys t0 tf v s)⟫) =
    ∫ s in Ioc t0 tf,
      ⟪sys.B1Tilde.adjoint (sys.TAdj.realOperator (tf - s) (w.G1 (x1 tf))) +
        sys.B1Tilde.adjoint (∫ r in s..tf, sys.TAdj.realOperator (r - s) (w.Q1 (x1 r))),
        (v : ℝ → U) s⟫ := by
  have : IsFiniteMeasure (volume.restrict (Ioc t0 tf)) := isFiniteMeasure_Ioc t0 tf
  have hint_g1 : IntegrableOn
      (fun s ↦ ⟪sys.B1Tilde.adjoint (sys.TAdj.realOperator (tf - s) (w.G1 (x1 tf))),
        (v : ℝ → U) s⟫) (Ioc t0 tf) volume := by
    have hcont : ContinuousOn
        (fun s ↦ sys.B1Tilde.adjoint (sys.TAdj.realOperator (tf - s) (w.G1 (x1 tf))))
        (Icc t0 tf) :=
      sys.B1Tilde.adjoint.continuous.comp_continuousOn
        (sys.TAdj.continuousOn_realOperator_apply
          (continuous_const.sub continuous_id).continuousOn continuousOn_const)
    have hmem : MemLp
        (fun s ↦ sys.B1Tilde.adjoint (sys.TAdj.realOperator (tf - s) (w.G1 (x1 tf))))
        2 (volume.restrict (Ioc t0 tf)) :=
      MemLp.of_bound
        ((hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
        (isCompact_Icc.exists_bound_of_continuousOn hcont).choose
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          exact (isCompact_Icc.exists_bound_of_continuousOn hcont).choose_spec s ⟨hs.1.le, hs.2⟩)
    refine (L2.integrable_inner (hmem.toLp _) v).congr ?_
    filter_upwards [MemLp.coeFn_toLp hmem] with s hs
    rw [hs]
  have hint_g2 : IntegrableOn
      (fun s ↦ ⟪sys.B1Tilde.adjoint (∫ r in s..tf, sys.TAdj.realOperator (r - s) (w.Q1 (x1 r))),
        (v : ℝ → U) s⟫) (Ioc t0 tf) volume := by
    have hcont : ContinuousOn
        (fun s ↦ sys.B1Tilde.adjoint (∫ r in s..tf, sys.TAdj.realOperator (r - s) (w.Q1 (x1 r))))
        (Icc t0 tf) :=
      sys.B1Tilde.adjoint.continuous.comp_continuousOn
        (sys.continuousOn_backward_duhamel ht (w.Q1.continuous.comp_continuousOn hx1))
    have hmem : MemLp
        (fun s ↦ sys.B1Tilde.adjoint (∫ r in s..tf, sys.TAdj.realOperator (r - s) (w.Q1 (x1 r))))
        2 (volume.restrict (Ioc t0 tf)) :=
      MemLp.of_bound
        ((hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
        (isCompact_Icc.exists_bound_of_continuousOn hcont).choose
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          exact (isCompact_Icc.exists_bound_of_continuousOn hcont).choose_spec s ⟨hs.1.le, hs.2⟩)
    refine (L2.integrable_inner (hmem.toLp _) v).congr ?_
    filter_upwards [MemLp.coeFn_toLp hmem] with s hs
    rw [hs]
  rw [integral_inner_G1_l2StateVar1 w (x1 tf) ht v,
    integral_inner_Q1_l2StateVar1 w ht hx1 v, ← integral_add hint_g1 hint_g2]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  rw [inner_add_left]

/-- **Theorem 3.2 (Existence of the Continuous Stationary Control)**:
For every initial state `x_i ∈ X` and horizon `t₀ ≤ t_f`, there exists a continuous control
`u : ℝ → U` on `[t₀, t_f]` satisfying `z_u(t) = 0` for all `t ∈ [t₀, t_f]`. -/
theorem exists_costGrad_eq_zero (w : QuadraticWeights sys) (xi : X)
    {t0 tf : ℝ} (ht : t0 ≤ tf) :
    ∃ u : ℝ → U, ContinuousOn u (Icc t0 tf) ∧
      ∀ t ∈ Icc t0 tf, w.costGrad xi u t0 tf t = 0 := by
  have : IsFiniteMeasure (volume.restrict (Ioc t0 tf)) := isFiniteMeasure_Ioc t0 tf
  let x10 := sys.projX1 xi
  let B := l2Hessian w ht
  have hcoer : IsCoercive B := isCoercive_l2Hessian w ht
  let ℓ := l2LinearFunctional w x10 ht
  let fRiesz : Lp U 2 (volume.restrict (Ioc t0 tf)) :=
    (InnerProductSpace.toDual ℝ (Lp U 2 (volume.restrict (Ioc t0 tf)))).symm ℓ
  let uLp : Lp U 2 (volume.restrict (Ioc t0 tf)) :=
    hcoer.continuousLinearEquivOfBilin.symm fRiesz
  have huLp_eq : ∀ v : Lp U 2 (volume.restrict (Ioc t0 tf)), B uLp v = ℓ v := fun v ↦ by
    have h1 := hcoer.continuousLinearEquivOfBilin_apply uLp v
    have h2 : hcoer.continuousLinearEquivOfBilin uLp = fRiesz :=
      hcoer.continuousLinearEquivOfBilin.apply_symm_apply fRiesz
    rw [h2] at h1
    rw [← h1, InnerProductSpace.toDual_symm_apply]
  let x1Star : ℝ → sys.X1 := fun t ↦ sys.T.realOperator (t - t0) x10 + l2StateVar1 sys t0 tf uLp t
  have hx1Star_cont : ContinuousOn x1Star (Icc t0 tf) :=
    (sys.T.continuousOn_realOperator_apply
      (continuous_id.sub continuous_const).continuousOn continuousOn_const).add
      (continuousOn_l2StateVar1 sys ht uLp)
  let gStar : ℝ → U := fun t ↦
    sys.B1Tilde.adjoint (sys.TAdj.realOperator (tf - t) (w.G1 (x1Star tf))) +
      sys.B1Tilde.adjoint (∫ r in t..tf, sys.TAdj.realOperator (r - t) (w.Q1 (x1Star r)))
  let uCont : ℝ → U := fun t ↦ -(w.RTildeInv (gStar t))
  have hgStar_cont : ContinuousOn gStar (Icc t0 tf) := by
    refine (sys.B1Tilde.adjoint.continuous.comp_continuousOn
      (sys.TAdj.continuousOn_realOperator_apply
        (continuous_const.sub continuous_id).continuousOn continuousOn_const)).add ?_
    exact sys.B1Tilde.adjoint.continuous.comp_continuousOn
      (sys.continuousOn_backward_duhamel ht (w.Q1.continuous.comp_continuousOn hx1Star_cont))
  have huCont_cont : ContinuousOn uCont (Icc t0 tf) :=
    (w.RTildeInv.continuous.comp_continuousOn hgStar_cont).neg
  have hmem_gStar : MemLp gStar 2 (volume.restrict (Ioc t0 tf)) :=
    MemLp.of_bound
      ((hgStar_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (isCompact_Icc.exists_bound_of_continuousOn hgStar_cont).choose
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact (isCompact_Icc.exists_bound_of_continuousOn hgStar_cont).choose_spec
          s ⟨hs.1.le, hs.2⟩)
  let gLp : Lp U 2 (volume.restrict (Ioc t0 tf)) := hmem_gStar.toLp _
  let resLp : Lp U 2 (volume.restrict (Ioc t0 tf)) := gLp + w.RTilde.compLp uLp
  have hres_orth : ∀ v : Lp U 2 (volume.restrict (Ioc t0 tf)), ⟪resLp, v⟫ = 0 := fun v ↦ by
    have hsplit : ⟪resLp, v⟫ = ⟪gLp, v⟫ + ⟪w.RTilde.compLp uLp, v⟫ := inner_add_left _ _ _
    have hg_inner : ⟪gLp, v⟫ = ∫ s in Ioc t0 tf, ⟪gStar s, (v : ℝ → U) s⟫ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hmem_gStar] with s hs
      rw [hs]
    have hRT_symm : ⟪w.RTilde.compLp uLp, v⟫ = ⟪uLp, w.RTilde.compLp v⟫ := by
      rw [L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [w.RTilde.coeFn_compLp uLp, w.RTilde.coeFn_compLp v] with s hs1 hs2
      rw [hs1, hs2, ← w.adjoint_RTilde, ContinuousLinearMap.adjoint_inner_left, w.adjoint_RTilde]
    rw [hsplit, hg_inner, hRT_symm, ← integral_inner_l2_adjoint_exchange w ht hx1Star_cont v]
    have hB := huLp_eq v
    change l2HessianFun w t0 tf uLp v =
      -(⟪sys.T.realOperator (tf - t0) x10, w.G1 (l2StateVar1 sys t0 tf v tf)⟫ +
        ∫ s in Ioc t0 tf,
          ⟪sys.T.realOperator (s - t0) x10, w.Q1 (l2StateVar1 sys t0 tf v s)⟫) at hB
    rw [l2HessianFun] at hB
    have hsplit_x1 :
        (∫ s in Ioc t0 tf, ⟪x1Star s, w.Q1 (l2StateVar1 sys t0 tf v s)⟫) =
        (∫ s in Ioc t0 tf,
          ⟪sys.T.realOperator (s - t0) x10, w.Q1 (l2StateVar1 sys t0 tf v s)⟫) +
        ∫ s in Ioc t0 tf,
          ⟪l2StateVar1 sys t0 tf uLp s, w.Q1 (l2StateVar1 sys t0 tf v s)⟫ := by
      have hint_a : IntegrableOn
          (fun s ↦ ⟪sys.T.realOperator (s - t0) x10, w.Q1 (l2StateVar1 sys t0 tf v s)⟫)
          (Ioc t0 tf) volume := by
        have hcont : ContinuousOn
            (fun s ↦ ⟪sys.T.realOperator (s - t0) x10, w.Q1 (l2StateVar1 sys t0 tf v s)⟫)
            (Icc t0 tf) :=
          (sys.T.continuousOn_realOperator_apply
            (continuous_id.sub continuous_const).continuousOn continuousOn_const).inner
            (w.Q1.continuous.comp_continuousOn (continuousOn_l2StateVar1 sys ht v))
        exact (hcont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
      rw [← integral_add hint_a (integrableOn_inner_Q1_l2StateVar1 w ht uLp v)]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ inner_add_left _ _ _
    simp only [x1Star, inner_add_left] at hsplit_x1 ⊢
    linarith [hB, hsplit_x1]
  have hres_zero : resLp = 0 := inner_self_eq_zero.mp (hres_orth resLp)
  have hae_eq : (uLp : ℝ → U) =ᵐ[volume.restrict (Ioc t0 tf)] uCont := by
    have h0 : (resLp : ℝ → U) =ᵐ[volume.restrict (Ioc t0 tf)] 0 := by
      rw [hres_zero]; exact Lp.coeFn_zero _ _ _
    filter_upwards [Lp.coeFn_add gLp (w.RTilde.compLp uLp), MemLp.coeFn_toLp hmem_gStar,
      w.RTilde.coeFn_compLp uLp, h0] with s hadd hg hRT hzero
    have hsum0 : gStar s + w.RTilde ((uLp : ℝ → U) s) = 0 := by
      have : (resLp : ℝ → U) s = 0 := hzero
      change (gLp + w.RTilde.compLp uLp : Lp U 2 _) s = 0 at this
      rw [hadd, Pi.add_apply, hg, hRT] at this
      exact this
    have hRT' : w.RTilde ((uLp : ℝ → U) s) = -(gStar s) := eq_neg_of_add_eq_zero_right hsum0
    calc (uLp : ℝ → U) s = w.RTildeInv (w.RTilde ((uLp : ℝ → U) s)) :=
          (w.RTildeInv_RTilde_apply _).symm
      _ = w.RTildeInv (-(gStar s)) := congrArg w.RTildeInv hRT'
      _ = -(w.RTildeInv (gStar s)) := map_neg _ _
  have hx1_eq : ∀ t ∈ Icc t0 tf, sys.state1 x10 uCont t0 t = x1Star t := fun t ht' ↦ by
    rw [state1_def, intervalIntegral.integral_of_le ht'.1]
    simp only [x1Star, l2StateVar1]
    congr 1
    refine integral_congr_ae ?_
    have hae_t := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht'.2) hae_eq
    filter_upwards [hae_t] with s hs
    rw [hs]
  refine ⟨uCont, huCont_cont, fun t ht' ↦ ?_⟩
  rw [w.costGrad_eq_reduced]
  have hg_eq :
      sys.B1Tilde.adjoint (sys.TAdj.realOperator (tf - t)
          (w.G1 (sys.state1 (sys.projX1 xi) uCont t0 tf)))
        + sys.B1Tilde.adjoint
            (∫ r in t..tf, sys.TAdj.realOperator (r - t)
              (w.Q1 (sys.state1 (sys.projX1 xi) uCont t0 r))) = gStar t := by
    simp only [gStar]
    change sys.B1Tilde.adjoint
        (sys.TAdj.realOperator (tf - t) (w.G1 (sys.state1 x10 uCont t0 tf))) +
      sys.B1Tilde.adjoint (∫ r in t..tf, sys.TAdj.realOperator (r - t)
        (w.Q1 (sys.state1 x10 uCont t0 r))) = _
    rw [hx1_eq tf ⟨ht, le_rfl⟩]
    congr 2
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le ht'.2] at hr
    rw [hx1_eq r ⟨ht'.1.trans hr.1, hr.2⟩]
  rw [hg_eq]
  simp only [uCont, map_neg, w.RTilde_RTildeInv_apply, add_neg_cancel, smul_zero]

/-! ### 2. Canonical Optimal Control, Feedback Formulas, and Principle of Optimality -/

/-- The canonical continuous optimal control `u^{opt}(·; x_i, t₀, t_f)` minimizing
`J(x_i, ·; t₀, t_f)` over `C([t₀, t_f]; U)` (Theorem 3.2). -/
def optControl (w : QuadraticWeights sys) (xi : X) (t0 tf : ℝ) : ℝ → U :=
  if h : t0 ≤ tf then (w.exists_costGrad_eq_zero xi h).choose else 0

/-- Continuity of `optControl` on `[t₀, t_f]`. -/
theorem continuousOn_optControl (w : QuadraticWeights sys) (xi : X) {t0 tf : ℝ}
    (ht : t0 ≤ tf) :
    ContinuousOn (w.optControl xi t0 tf) (Icc t0 tf) := by
  rw [optControl, dite_eq_left ht]
  exact (w.exists_costGrad_eq_zero xi ht).choose_spec.1

/-- First-order stationarity `z_{u^{opt}}(t) = 0` for all `t ∈ [t₀, t_f]`. -/
theorem costGrad_optControl_eq_zero (w : QuadraticWeights sys) (xi : X) {t0 tf : ℝ}
    (ht : t0 ≤ tf) {t : ℝ} (ht' : t ∈ Icc t0 tf) :
    w.costGrad xi (w.optControl xi t0 tf) t0 tf t = 0 := by
  rw [optControl, dite_eq_left ht]
  exact (w.exists_costGrad_eq_zero xi ht).choose_spec.2 t ht'

/-- The optimal dynamical sub-state `x₁^{opt}(t; x_i, t₀, t_f)`. -/
def optState1 (w : QuadraticWeights sys) (xi : X) (t0 tf t : ℝ) : sys.X1 :=
  sys.state1 (sys.projX1 xi) (w.optControl xi t0 tf) t0 t

/-- The optimal algebraic sub-state `x₀^{opt}(t; x_i, t₀, t_f)`. -/
def optState0 (w : QuadraticWeights sys) (xi : X) (t0 tf t : ℝ) : sys.X0 :=
  sys.state0 (w.optControl xi t0 tf) t

/-- The optimal full PDAE state `x^{opt}(t; x_i, t₀, t_f)`. -/
def optState (w : QuadraticWeights sys) (xi : X) (t0 tf t : ℝ) : X :=
  sys.state xi (w.optControl xi t0 tf) t0 t

theorem optState1_def (w : QuadraticWeights sys) (xi : X) (t0 tf t : ℝ) :
    w.optState1 xi t0 tf t = sys.state1 (sys.projX1 xi) (w.optControl xi t0 tf) t0 t := by rfl

theorem optState0_def (w : QuadraticWeights sys) (xi : X) (t0 tf t : ℝ) :
    w.optState0 xi t0 tf t = sys.state0 (w.optControl xi t0 tf) t := by rfl

theorem optState_def (w : QuadraticWeights sys) (xi : X) (t0 tf t : ℝ) :
    w.optState xi t0 tf t = sys.state xi (w.optControl xi t0 tf) t0 t := by rfl

theorem optState_eq_add (w : QuadraticWeights sys) (xi : X) (t0 tf t : ℝ) :
    w.optState xi t0 tf t = (w.optState1 xi t0 tf t : X) + (w.optState0 xi t0 tf t : X) := by
  rfl

/-- **Theorem 3.2 (Feedback formula, equation (3.9))**:
For every `t ∈ [t₀, t_f]`,
$$u^{opt}(t) = -R^{-1}\Bigl[\tilde{B}_1^\dagger T^\dagger(t_f - t) G_1 x_1^{opt}(t_f)
  + \tilde{B}_1^\dagger \int_t^{t_f} T^\dagger(r - t) Q_1 x_1^{opt}(r)\,dr
  - \tilde{B}_0^\dagger Q_0 x_0^{opt}(t)\Bigr].$$ -/
theorem optControl_eq_feedback (w : QuadraticWeights sys) (xi : X) {t0 tf : ℝ}
    (ht : t0 ≤ tf) {t : ℝ} (ht' : t ∈ Icc t0 tf) :
    w.optControl xi t0 tf t =
      -(w.RInv
        (sys.B1Tilde.adjoint (sys.TAdj.realOperator (tf - t) (w.G1 (w.optState1 xi t0 tf tf)))
          + sys.B1Tilde.adjoint
              (∫ r in t..tf, sys.TAdj.realOperator (r - t) (w.Q1 (w.optState1 xi t0 tf r)))
          - sys.B0Tilde.adjoint (w.Q0 (w.optState0 xi t0 tf t)))) := by
  have hz := w.costGrad_optControl_eq_zero xi ht ht'
  rw [costGrad_def, smul_eq_zero] at hz
  have hz' := hz.resolve_left (by norm_num)
  have hRu : w.R (w.optControl xi t0 tf t) =
      -(sys.B1Tilde.adjoint (sys.TAdj.realOperator (tf - t) (w.G1 (w.optState1 xi t0 tf tf)))
        + sys.B1Tilde.adjoint
            (∫ r in t..tf, sys.TAdj.realOperator (r - t) (w.Q1 (w.optState1 xi t0 tf r)))
        - sys.B0Tilde.adjoint (w.Q0 (w.optState0 xi t0 tf t))) :=
    eq_neg_of_add_eq_zero_right hz'
  calc w.optControl xi t0 tf t = w.RInv (w.R (w.optControl xi t0 tf t)) :=
        (w.RInv_R_apply _).symm
    _ = w.RInv _ := congrArg w.RInv hRu
    _ = _ := map_neg _ _

/-- **Proposition 4.2 (Dynamical-state feedback formula, equation (4.11))**:
For every `t ∈ [t₀, t_f]`,
$$u^{opt}(t) = -\tilde{R}^{-1} \tilde{B}_1^\dagger \Bigl[T^\dagger(t_f - t) G_1 x_1^{opt}(t_f)
  + \int_t^{t_f} T^\dagger(r - t) Q_1 x_1^{opt}(r)\,dr\Bigr].$$ -/
theorem optControl_eq_dynamical_feedback (w : QuadraticWeights sys) (xi : X) {t0 tf : ℝ}
    (ht : t0 ≤ tf) {t : ℝ} (ht' : t ∈ Icc t0 tf) :
    w.optControl xi t0 tf t =
      -(w.RTildeInv (sys.B1Tilde.adjoint
        (sys.TAdj.realOperator (tf - t) (w.G1 (w.optState1 xi t0 tf tf))
          + ∫ r in t..tf, sys.TAdj.realOperator (r - t) (w.Q1 (w.optState1 xi t0 tf r))))) := by
  have hz := w.costGrad_optControl_eq_zero xi ht ht'
  rw [costGrad_eq_reduced, smul_eq_zero] at hz
  have hz' := hz.resolve_left (by norm_num)
  have hRTu : w.RTilde (w.optControl xi t0 tf t) =
      -(sys.B1Tilde.adjoint (sys.TAdj.realOperator (tf - t) (w.G1 (w.optState1 xi t0 tf tf)))
        + sys.B1Tilde.adjoint
            (∫ r in t..tf, sys.TAdj.realOperator (r - t) (w.Q1 (w.optState1 xi t0 tf r)))) :=
    eq_neg_of_add_eq_zero_right hz'
  rw [← map_add] at hRTu
  calc w.optControl xi t0 tf t = w.RTildeInv (w.RTilde (w.optControl xi t0 tf t)) :=
        (w.RTildeInv_RTilde_apply _).symm
    _ = w.RTildeInv _ := congrArg w.RTildeInv hRTu
    _ = _ := map_neg _ _

/-- **Theorem 3.2 (Global optimality on `C([t₀, t_f]; U)` and on `𝒰_a`)**:
`optControl` minimizes `J(x_i, ·; t₀, t_f)` over all continuous controls on `[t₀, t_f]`. -/
theorem cost_optControl_le (w : QuadraticWeights sys) (xi : X) {v : ℝ → U}
    {t0 tf : ℝ} (ht : t0 ≤ tf) (hv : ContinuousOn v (Icc t0 tf)) :
    w.cost xi (w.optControl xi t0 tf) t0 tf ≤ w.cost xi v t0 tf :=
  w.cost_le_of_costGrad_eq_zero xi ht (w.continuousOn_optControl xi ht) hv
    (fun _ ht' ↦ w.costGrad_optControl_eq_zero xi ht ht')

/-- **Theorem 3.2 (Strict uniqueness of the minimizer on `[t₀, t_f]` for `t₀ < t_f`)**. -/
theorem cost_optControl_lt_of_ne (w : QuadraticWeights sys) (xi : X) {v : ℝ → U}
    {t0 tf : ℝ} (ht : t0 < tf) (hv : ContinuousOn v (Icc t0 tf))
    (hne : ∃ t ∈ Icc t0 tf, v t ≠ w.optControl xi t0 tf t) :
    w.cost xi (w.optControl xi t0 tf) t0 tf < w.cost xi v t0 tf :=
  w.cost_lt_of_costGrad_eq_zero xi ht (w.continuousOn_optControl xi ht.le) hv
    (fun _ ht' ↦ w.costGrad_optControl_eq_zero xi ht.le ht') hne

/-- **Theorem 3.2 (Admissibility criterion for `optControl`)**:
`optControl` lies in `𝒰_a` iff `(x_i)₀ = -B̃₀ u^{opt}(t₀)`. -/
theorem optControl_isAdmissibleControl_iff (w : QuadraticWeights sys) (xi : X)
    {t0 tf : ℝ} (ht : t0 ≤ tf) :
    sys.IsAdmissibleControl xi t0 tf (w.optControl xi t0 tf) ↔
      sys.projX0 xi = -(sys.B0Tilde (w.optControl xi t0 tf t0)) := by
  rw [RadialPDAE.isAdmissibleControl_def]
  exact and_iff_right (w.continuousOn_optControl xi ht)

/-- **Theorem 3.2 (Optimality over `𝒰_a`)**:
`optControl` achieves cost no greater than every admissible control `v ∈ 𝒰_a`. -/
theorem cost_optControl_le_of_isAdmissibleControl (w : QuadraticWeights sys) (xi : X)
    {v : ℝ → U} {t0 tf : ℝ} (ht : t0 ≤ tf) (hv : sys.IsAdmissibleControl xi t0 tf v) :
    w.cost xi (w.optControl xi t0 tf) t0 tf ≤ w.cost xi v t0 tf :=
  w.cost_optControl_le xi ht hv.1

/-- Characterization of `optControl` among continuous stationary controls on `[t₀, t_f]`. -/
theorem eqOn_optControl_of_costGrad_eq_zero (w : QuadraticWeights sys) (xi : X) {u : ℝ → U}
    {t0 tf : ℝ} (ht : t0 ≤ tf) (hu : ContinuousOn u (Icc t0 tf))
    (hgrad : ∀ t ∈ Icc t0 tf, w.costGrad xi u t0 tf t = 0) :
    Set.EqOn u (w.optControl xi t0 tf) (Icc t0 tf) :=
  w.eqOn_of_costGrad_eq_zero xi ht hu (w.continuousOn_optControl xi ht) hgrad
    (fun _ ht' ↦ w.costGrad_optControl_eq_zero xi ht ht')

/-- `optControl` depends on `x_i` only through its dynamical projection `projX1 x_i`. -/
theorem optControl_eqOn_of_projX1_eq (w : QuadraticWeights sys) {xi₁ xi₂ : X}
    {t0 tf : ℝ} (ht : t0 ≤ tf) (hproj : sys.projX1 xi₁ = sys.projX1 xi₂) :
    Set.EqOn (w.optControl xi₁ t0 tf) (w.optControl xi₂ t0 tf) (Icc t0 tf) := by
  refine w.eqOn_optControl_of_costGrad_eq_zero xi₂ ht (w.continuousOn_optControl xi₁ ht) ?_
  intro t ht'
  have h1 := w.costGrad_optControl_eq_zero xi₁ ht ht'
  simpa [costGrad_def, hproj] using h1

/-- **Lemma 4.1 (Principle of Optimality for Controls)**. -/
theorem optControl_principle_of_optimality (w : QuadraticWeights sys) (xi : X)
    {ta t0 tf : ℝ} (h0 : ta ≤ t0) (hf : t0 ≤ tf) :
    Set.EqOn (w.optControl xi ta tf)
      (w.optControl (w.optState xi ta tf t0) t0 tf) (Icc t0 tf) := by
  have haf : ta ≤ tf := h0.trans hf
  have hu_cont : ContinuousOn (w.optControl xi ta tf) (Icc ta tf) :=
    w.continuousOn_optControl xi haf
  refine w.eqOn_optControl_of_costGrad_eq_zero (w.optState xi ta tf t0) hf
    (hu_cont.mono (Icc_subset_Icc_left h0)) fun t ht' ↦ ?_
  have hproj : sys.projX1 (w.optState xi ta tf t0) = w.optState1 xi ta tf t0 := by
    apply Subtype.ext
    rw [coe_projX1_apply, optState_eq_add, map_add,
      sys.mem_X1_iff.mp (w.optState1 xi ta tf t0).2]
    have h0' : sys.PX1 (w.optState0 xi ta tf t0 : X) = 0 := by
      rw [← sys.mem_X0_iff.mp (w.optState0 xi ta tf t0).2]
      exact DFunLike.congr_fun sys.PX1_comp_PX0 _
    rw [h0', add_zero]
  have hcocycle : ∀ r ∈ Icc t0 tf,
      sys.state1 (sys.projX1 (w.optState xi ta tf t0)) (w.optControl xi ta tf) t0 r =
      sys.state1 (sys.projX1 xi) (w.optControl xi ta tf) ta r := fun r hr ↦ by
    rw [hproj, optState1_def]
    exact (sys.state1_cocycle (sys.projX1 xi) h0 hr.1
      (hu_cont.mono (Icc_subset_Icc_right hr.2))).symm
  have hgrad_full := w.costGrad_optControl_eq_zero xi haf ⟨h0.trans ht'.1, ht'.2⟩
  rw [costGrad_def] at hgrad_full ⊢
  rw [hcocycle tf ⟨hf, le_rfl⟩]
  have hint_eq :
      (∫ r in t..tf, sys.TAdj.realOperator (r - t)
        (w.Q1 (sys.state1 (sys.projX1 (w.optState xi ta tf t0)) (w.optControl xi ta tf) t0 r))) =
      ∫ r in t..tf, sys.TAdj.realOperator (r - t)
        (w.Q1 (sys.state1 (sys.projX1 xi) (w.optControl xi ta tf) ta r)) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le ht'.2] at hr
    rw [hcocycle r ⟨ht'.1.trans hr.1, hr.2⟩]
  rw [hint_eq]
  exact hgrad_full

/-- **Lemma 4.1 (Principle of Optimality for the Dynamical Sub-State, equation (4.3))**. -/
theorem optState1_principle_of_optimality (w : QuadraticWeights sys) (xi : X)
    {ta t0 tf s : ℝ} (h0 : ta ≤ t0) (hf : t0 ≤ tf) (hs : s ∈ Icc t0 tf) :
    w.optState1 xi ta tf s = w.optState1 (w.optState xi ta tf t0) t0 tf s := by
  have hproj : sys.projX1 (w.optState xi ta tf t0) = w.optState1 xi ta tf t0 := by
    apply Subtype.ext
    rw [coe_projX1_apply, optState_eq_add, map_add,
      sys.mem_X1_iff.mp (w.optState1 xi ta tf t0).2]
    have h0' : sys.PX1 (w.optState0 xi ta tf t0 : X) = 0 := by
      rw [← sys.mem_X0_iff.mp (w.optState0 xi ta tf t0).2]
      exact DFunLike.congr_fun sys.PX1_comp_PX0 _
    rw [h0', add_zero]
  rw [optState1_def, optState1_def, hproj]
  have hcoc := sys.state1_cocycle (sys.projX1 xi) h0 hs.1
    ((w.continuousOn_optControl xi (h0.trans hf)).mono (Icc_subset_Icc_right hs.2))
  rw [hcoc, ← optState1_def]
  exact sys.state1_congr _ hs.1
    ((w.optControl_principle_of_optimality xi h0 hf).mono (Icc_subset_Icc_right hs.2))

/-- **Lemma 4.1 (Principle of Optimality for the Algebraic Sub-State)**. -/
theorem optState0_principle_of_optimality (w : QuadraticWeights sys) (xi : X)
    {ta t0 tf s : ℝ} (h0 : ta ≤ t0) (hf : t0 ≤ tf) (hs : s ∈ Icc t0 tf) :
    w.optState0 xi ta tf s = w.optState0 (w.optState xi ta tf t0) t0 tf s := by
  rw [optState0_def, optState0_def, state0_def, state0_def]
  rw [w.optControl_principle_of_optimality xi h0 hf hs]

/-- **Lemma 4.1 (Principle of Optimality for the Full State, equation (4.2))**. -/
theorem optState_principle_of_optimality (w : QuadraticWeights sys) (xi : X)
    {ta t0 tf s : ℝ} (h0 : ta ≤ t0) (hf : t0 ≤ tf) (hs : s ∈ Icc t0 tf) :
    w.optState xi ta tf s = w.optState (w.optState xi ta tf t0) t0 tf s := by
  rw [optState_eq_add, optState_eq_add,
    w.optState1_principle_of_optimality xi h0 hf hs,
    w.optState0_principle_of_optimality xi h0 hf hs]

end QuadraticWeights

end RadialPDAE

end Papers.arxiv_2404_03766
