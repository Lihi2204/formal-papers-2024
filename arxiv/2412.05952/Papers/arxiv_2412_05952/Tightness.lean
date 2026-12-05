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

public import Papers.arxiv_2412_05952.Defs

import Papers.arxiv_2412_05952.Preliminaries
import Papers.arxiv_2412_05952.WellPosednessPrep
import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Tightness of Exponential Rates (`arXiv:2412.05952`, Section 4.1 Remark)

Tightness of the exponential decay rates in Theorem `rateundermetric_reg` for `C^{1,+}`
objectives with `F = ∇φ` and for the quadratic objective `φ(x) = (1 / 2) ‖x‖²` with `F(x) = x`
(`remark_tightness_c1Plus`, `remark_tightness_quadratic`).

All theorems in this file are proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal InnerProductSpace

namespace Papers.arxiv_2412_05952

section TightnessRemark

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma continuousOn_Ici_of_ac_tight {x : ℝ → E}
    (hx_ac : ∀ b ≥ (0 : ℝ), ODE.IsAbsolutelyContinuousOn x 0 b) :
    ContinuousOn x (Ici (0 : ℝ)) := by
  intro t ht
  have hb : 0 ≤ t + 1 := by linarith [mem_Ici.1 ht]
  have hcwa : ContinuousWithinAt x (Icc 0 (t + 1)) t :=
    (hx_ac (t + 1) hb).continuousOn hb t ⟨mem_Ici.1 ht, by linarith⟩
  have hmem : Icc (0 : ℝ) (t + 1) ∈ 𝓝[Ici (0 : ℝ)] t :=
    Filter.mem_of_superset (inter_mem_nhdsWithin (Ici (0 : ℝ)) (Iio_mem_nhds (lt_add_one t)))
      fun _ ⟨hs0, hs1⟩ ↦ ⟨hs0, hs1.le⟩
  exact hcwa.mono_left (nhdsWithin_le_iff.2 hmem)

/-- For any `φ ∈ C^{1,+}` at `z`, `∂φ(z) = {∇φ(z)}`. -/
private lemma innerErealClarkeSubdiff_eq_singleton_of_isC1PlusAt
    {φ : E → ℝ} {z : E} (hφ : IsC1PlusAt φ z) :
    VariationalAnalysis.innerErealClarkeSubdiff (fun u ↦ (φ u : EReal)) z = {gradient φ z} := by
  obtain ⟨hdiff_nhds, _, U, hU, hLip⟩ := isC1PlusAt_iff.1 hφ
  have hgrad_cont : ContinuousAt (gradient φ) z :=
    hLip.continuousOn.continuousAt hU
  have hfd_nhds : ∀ᶠ y in 𝓝 z, HasFDerivAt φ (innerSL ℝ (gradient φ y)) y :=
    hdiff_nhds.mono fun y hy ↦ by
      have hg := hasGradientAt_iff_hasFDerivAt.1 hy.hasGradientAt
      convert hg using 1
      ext w; simp
  have hcont_dual : ContinuousAt (fun y ↦ innerSL ℝ (gradient φ y)) z :=
    (innerSL ℝ : E →L[ℝ] StrongDual ℝ E).continuous.continuousAt.comp hgrad_cont
  have hstrict : HasStrictFDerivAt φ (innerSL ℝ (gradient φ z)) z :=
    hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt hfd_nhds hcont_dual
  have hlip_z : VariationalAnalysis.IsLocallyLipschitzAt φ z := by
    obtain ⟨K, s, hs, hKs⟩ := hstrict.exists_lipschitzOnWith
    exact ⟨(K : ℝ),
      VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2 ⟨s, hs, hKs⟩⟩
  rw [VariationalAnalysis.innerErealClarkeSubdiff_coe_eq_clarkeGradSubdiff hlip_z]
  exact hstrict.clarkeGradSubdiff_eq_singleton

/-- Helper for the tightness remark: along any solution of `(3.1)` for `φ ∈ C^{1,+}` with
`F = ∇φ`, the gradient satisfies the exact exponential identity `∇φ(x(t)) = e^{-t} ∇φ(x₀)`. -/
private lemma gradient_eq_exp_neg_smul_of_isC1PlusOn {φ : E → ℝ} {x₀ : E} {x : ℝ → E}
    (hφ : IsC1PlusOn φ Set.univ)
    (hsol : IsNewtonSolution (fun z ↦ (φ z : EReal)) 0 (gradient φ) x₀ x) :
    ∀ t ≥ (0 : ℝ), gradient φ (x t) = Real.exp (-t) • gradient φ x₀ := by
  have hF_lip : IsLocallyLipschitzOn (gradient φ) Set.univ :=
    isLocallyLipschitzOn_iff.2 fun z _ ↦
      (isC1PlusAt_iff.1 (isC1PlusOn_iff.1 hφ z (Set.mem_univ z))).2
  obtain ⟨v₁, v₂, _, hv_sub, hint_eq⟩ :=
    equivalence_prop_to_integral hF_lip hsol (fun _ _ ↦ Set.mem_univ _)
  have hsub_grad : ∀ z : E,
      VariationalAnalysis.innerErealClarkeSubdiff (fun u ↦ (φ u : EReal)) z = {gradient φ z} :=
    fun z ↦ innerErealClarkeSubdiff_eq_singleton_of_isC1PlusAt
      (isC1PlusOn_iff.1 hφ z (Set.mem_univ z))
  have hv_ae_eq : ∀ᵐ s ∂(volume.restrict (Ici (0 : ℝ))), v₁ s + v₂ s = gradient φ (x s) := by
    filter_upwards [hv_sub] with s ⟨hv₁, hv₂⟩
    rw [hsub_grad (x s), mem_singleton_iff] at hv₁
    rw [VariationalAnalysis.clarkeGradSubdiff_zero, mem_singleton_iff] at hv₂
    simp [hv₁, hv₂]
  let y : ℝ → E := fun t ↦ gradient φ (x t)
  have hx_cont : ContinuousOn x (Ici (0 : ℝ)) :=
    continuousOn_Ici_of_ac_tight (isNewtonSolution_iff.1 hsol).2.1
  have hgrad_cont : Continuous (gradient φ) :=
    continuousOn_univ.1 hF_lip.continuousOn
  have hy_cont : ContinuousOn y (Ici (0 : ℝ)) := hgrad_cont.comp_continuousOn hx_cont
  have hy_eq : ∀ t ≥ (0 : ℝ), y t = y 0 - ∫ s in (0 : ℝ)..t, y s := by
    intro t ht
    have h0 : y 0 = gradient φ x₀ := by
      dsimp [y]; rw [(isNewtonSolution_iff.1 hsol).1]
    rw [h0, show y t = gradient φ (x t) from rfl, hint_eq t ht]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    have hae := ae_restrict_of_ae_restrict_of_subset
      (fun s (hs : s ∈ Ioc (0 : ℝ) t) ↦ (Set.mem_Ici.2 hs.1.le)) hv_ae_eq
    rw [ae_restrict_iff' measurableSet_Ioc] at hae
    filter_upwards [hae] with s hs_imp hs_uIoc
    rw [uIoc_of_le ht] at hs_uIoc
    exact hs_imp hs_uIoc
  have hy_deriv : ∀ t > (0 : ℝ), HasDerivAt y (-y t) t := by
    intro t ht
    have hint_t : IntervalIntegrable y volume 0 (t + 1) :=
      (hy_cont.mono fun s (hs : s ∈ Icc (0 : ℝ) (t + 1)) ↦ hs.1).intervalIntegrable_of_Icc
        (by linarith)
    have hmeas : StronglyMeasurableAtFilter y (𝓝 t) volume :=
      (hy_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter (μ := volume)
        (isOpen_Ioi (a := (0 : ℝ))) _ ht
    have hftc : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, y s) (y t) t :=
      intervalIntegral.integral_hasDerivAt_right (hint_t.mono_set
        (uIcc_subset_uIcc_left (Set.mem_uIcc.2 (Or.inl ⟨ht.le, (lt_add_one t).le⟩))))
        hmeas (hy_cont.continuousAt (Ici_mem_nhds ht))
    have hsub : HasDerivAt (fun r ↦ y 0 - ∫ s in (0 : ℝ)..r, y s) (-y t) t := by
      convert (hasDerivAt_const t (y 0)).sub hftc using 1
      simp
    refine hsub.congr_of_eventuallyEq ?_
    filter_upwards [Ici_mem_nhds ht] with r hr
    exact hy_eq r hr
  let z : ℝ → E := fun t ↦ Real.exp t • y t
  have hz_cont : ContinuousOn z (Ici (0 : ℝ)) :=
    (Real.continuous_exp.continuousOn).smul hy_cont
  have hz_deriv : ∀ t > (0 : ℝ), HasDerivAt z 0 t := by
    intro t ht
    have h := (Real.hasDerivAt_exp t).smul (hy_deriv t ht)
    convert h using 1
    simp [smul_neg]
  intro t ht
  have hzt_eq : z t = z 0 := by
    by_cases ht0 : t = 0
    · subst ht0; rfl
    have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have h0_tend : Tendsto z (𝓝[>] (0 : ℝ)) (𝓝 (z 0)) :=
      (hz_cont 0 (Set.mem_Ici.2 le_rfl)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have ht_tend : Tendsto z (𝓝[<] t) (𝓝 (z t)) :=
      ((hz_deriv t ht_pos).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have hint0 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht_pos
      (fun s hs ↦ hz_deriv s hs.1) intervalIntegrable_const h0_tend ht_tend
    rw [intervalIntegral.integral_zero] at hint0
    exact eq_of_sub_eq_zero hint0.symm
  have h0 : z 0 = gradient φ x₀ := by
    dsimp [z, y]; rw [Real.exp_zero, one_smul, (isNewtonSolution_iff.1 hsol).1]
  rw [h0] at hzt_eq
  have hmul := congrArg (fun u : E ↦ Real.exp (-t) • u) hzt_eq
  dsimp [z] at hmul
  rwa [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul] at hmul

/-- **Remark (tightness for `C^{1,+}` objectives)**:
For any `φ ∈ C^{1,+}(E)` and any solution `x` of `(3.1)` with `F = ∇φ` starting at `x₀`,
`‖∇φ(x(t))‖² = e^{-2t} ‖∇φ(x₀)‖²` and `∫_t^∞ ‖∇φ(x(s))‖² ds = (1/2) e^{-2t} ‖∇φ(x₀)‖²`
for all `t ≥ 0`. -/
theorem remark_tightness_c1Plus {φ : E → ℝ} {x₀ : E} {x : ℝ → E}
    (hφ : IsC1PlusOn φ Set.univ)
    (hsol : IsNewtonSolution (fun z ↦ (φ z : EReal)) 0 (gradient φ) x₀ x) :
    ∀ t ≥ (0 : ℝ),
      ‖gradient φ (x t)‖ ^ 2 = Real.exp (-2 * t) * ‖gradient φ x₀‖ ^ 2 ∧
      ∫ s in Ici t, ‖gradient φ (x s)‖ ^ 2 =
        (1 / 2 : ℝ) * Real.exp (-2 * t) * ‖gradient φ x₀‖ ^ 2 := by
  have hgrad := gradient_eq_exp_neg_smul_of_isC1PlusOn hφ hsol
  have hsq : ∀ s ≥ (0 : ℝ), ‖gradient φ (x s)‖ ^ 2 = Real.exp (-2 * s) * ‖gradient φ x₀‖ ^ 2 := by
    intro s hs
    rw [hgrad s hs, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
      ← Real.exp_nat_mul]
    congr 2; ring
  intro t ht
  refine ⟨hsq t ht, ?_⟩
  have hcongr : ∫ s in Ici t, ‖gradient φ (x s)‖ ^ 2 =
      ∫ s in Ici t, Real.exp (-2 * s) * ‖gradient φ x₀‖ ^ 2 :=
    setIntegral_congr_fun measurableSet_Ici fun s hs ↦ hsq s (ht.trans hs)
  rw [hcongr, integral_mul_const, integral_Ici_eq_integral_Ioi]
  have hint_exp : ∫ s in Ioi t, Real.exp (-2 * s) = (1 / 2 : ℝ) * Real.exp (-2 * t) := by
    let F_ant : ℝ → ℝ := fun s ↦ -(1 / 2 : ℝ) * Real.exp (-2 * s)
    have hderiv : ∀ s ∈ Ici t, HasDerivAt F_ant (Real.exp (-2 * s)) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun r : ℝ ↦ -2 * r) (-2) s := by
        simpa using (hasDerivAt_id s).const_mul (-2 : ℝ)
      have h2 : HasDerivAt (fun r : ℝ ↦ Real.exp (-2 * r)) (Real.exp (-2 * s) * -2) s :=
        (Real.hasDerivAt_exp (-2 * s)).comp s h1
      have h3 : HasDerivAt (fun r : ℝ ↦ -(1 / 2 : ℝ) * Real.exp (-2 * r))
          (-(1 / 2 : ℝ) * (Real.exp (-2 * s) * -2)) s := h2.const_mul (-(1 / 2 : ℝ))
      convert h3 using 1; ring
    have htend0 : Tendsto F_ant atTop (𝓝 0) := by
      have h1 : Tendsto (fun s : ℝ ↦ -2 * s) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0) tendsto_id
      have h2 : Tendsto (fun s : ℝ ↦ Real.exp (-2 * s)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp h1
      simpa [F_ant] using h2.const_mul (-(1 / 2 : ℝ))
    have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
      (fun s _ ↦ (Real.exp_pos _).le) htend0
    rw [hint]; dsimp [F_ant]; ring
  rw [hint_exp]

/-- **Remark (tightness for the quadratic objective `φ(x) = (1/2) ‖x‖²`, `F(x) = x`)**:
The curve `x(t) = e^{-t} x₀` is a `1`-energetic solution of `(3.1)`, is the unique solution on
`[0, ∞)`, converges to `0`, and satisfies `‖x(t) - 0‖ = e^{-t} ‖x₀‖` for all `t ≥ 0`. -/
theorem remark_tightness_quadratic (x₀ : E) :
    let φ : E → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let x : ℝ → E := fun t ↦ Real.exp (-t) • x₀
    IsEnergeticWith (fun z ↦ (φ z : EReal)) 0 id x₀ 1 x ∧
      (∀ y : ℝ → E, IsNewtonSolution (fun z ↦ (φ z : EReal)) 0 id x₀ y →
        ∀ t ≥ (0 : ℝ), y t = x t) ∧
      Tendsto x atTop (𝓝 0) ∧
      (∀ t ≥ (0 : ℝ), ‖x t - 0‖ = Real.exp (-t) * ‖x₀‖) := by
  intro φ x
  have hgrad_φ : ∀ z : E, HasGradientAt φ z z := fun z ↦ by
    have h1 := hasStrictFDerivAt_norm_sq z
    have hsq : HasFDerivAt (fun u : E ↦ ‖u‖ ^ 2) ((2 : ℝ) • innerSL ℝ z) z := by
      convert h1.hasFDerivAt using 1
      ext w; simp
    have h2 : HasFDerivAt φ ((1 / 2 : ℝ) • ((2 : ℝ) • innerSL ℝ z)) z :=
      hsq.const_mul (1 / 2 : ℝ)
    rw [hasGradientAt_iff_hasFDerivAt]
    convert h2 using 1
    ext w; simp
  have hgrad_eq : gradient φ = id := funext fun z ↦ (hgrad_φ z).gradient
  have hφ_c1 : IsC1PlusOn φ Set.univ := by
    refine isC1PlusOn_iff.2 fun z _ ↦ isC1PlusAt_iff.2 ?_
    refine ⟨Eventually.of_forall fun u ↦ (hgrad_φ u).differentiableAt,
      1, Set.univ, Filter.univ_mem, ?_⟩
    rw [hgrad_eq]
    exact LipschitzWith.id.lipschitzOnWith
  have hx_deriv : ∀ t : ℝ, HasDerivAt x (-x t) t := fun t ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-t)) t := by
      have hd : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (Real.exp (-t) * (-1)) t :=
        (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      convert hd using 1; ring
    simpa [x, neg_smul] using h1.smul_const x₀
  have hx_deriv_eq : deriv x = fun t ↦ -x t := funext fun t ↦ (hx_deriv t).deriv
  have hx_cont : Continuous x := (Real.continuous_exp.comp continuous_neg).smul continuous_const
  have hx_ac : ∀ b ≥ (0 : ℝ), ODE.IsAbsolutelyContinuousOn x 0 b := fun b hb ↦ by
    refine ⟨fun t ↦ -x t, hx_cont.neg.intervalIntegrable 0 b, fun t _ ↦ ?_⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hx_deriv s) (hx_cont.neg.intervalIntegrable 0 t)
    rw [hftc]; abel
  have hsub_φ : ∀ z : E,
      VariationalAnalysis.innerErealClarkeSubdiff (fun u ↦ (φ u : EReal)) z = {z} := fun z ↦ by
    have h1 := innerErealClarkeSubdiff_eq_singleton_of_isC1PlusAt
      (isC1PlusOn_iff.1 hφ_c1 z (Set.mem_univ z))
    rwa [hgrad_eq] at h1
  have hsol : IsNewtonSolution (fun z ↦ (φ z : EReal)) 0 id x₀ x := by
    refine isNewtonSolution_iff.2 ⟨by simp [x], hx_ac, x, 0, fun b _ ↦ ?_, ?_⟩
    · exact ⟨hx_cont.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
          measurableSet_Icc Subset.rfl 2,
        (continuous_const : Continuous (0 : ℝ → E)).continuousOn.memLp_restrict_of_subset_isCompact
          isCompact_Icc measurableSet_Icc Subset.rfl 2⟩
    · refine Eventually.of_forall fun t ↦ ⟨?_, ?_, ?_⟩
      · rw [hsub_φ (x t)]; exact mem_singleton _
      · rw [VariationalAnalysis.clarkeGradSubdiff_zero]; exact mem_singleton _
      · simp only [Pi.zero_apply, add_zero]
        have hgd := graphicalDerivSingle_comp_hasDerivAt (F := (id : E → E))
          ⟨1, Set.univ, Filter.univ_mem, LipschitzWith.id.lipschitzOnWith⟩
          (hx_deriv t) (hx_deriv t)
        rw [graphicalDerivSingle_def, (hx_deriv t).deriv, hgd]
        exact mem_singleton _
  have h_en : IsEnergeticWith (fun z ↦ (φ z : EReal)) 0 id x₀ 1 x := by
    refine isEnergeticWith_iff.2 ⟨hsol, one_pos, fun b _ ↦ ?_, fun s t hs hst ↦ ?_⟩
    · rw [hx_deriv_eq]
      exact hx_cont.neg.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
        measurableSet_Icc Subset.rfl 2
    · simp only [objFun_def, Pi.zero_apply, EReal.coe_zero, add_zero, one_mul]
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      have hderiv_φx : ∀ r : ℝ,
          HasDerivAt (fun u ↦ -φ (x u)) (‖deriv x r‖ ^ 2) r := fun r ↦ by
        have h1 : (fun u ↦ -φ (x u)) =
            fun u ↦ -(1 / 2 : ℝ) * ‖x₀‖ ^ 2 * Real.exp (-2 * u) := by
          funext u
          dsimp [φ, x]
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul]
          have h2u : (2 : ℕ) * (-u) = -2 * u := by push_cast; ring
          rw [h2u]; ring
        have h2 : HasDerivAt (fun u : ℝ ↦ -2 * u) (-2) r := by
          simpa using (hasDerivAt_id r).const_mul (-2 : ℝ)
        have h3 : HasDerivAt (fun u : ℝ ↦ -(1 / 2 : ℝ) * ‖x₀‖ ^ 2 * Real.exp (-2 * u))
            (-(1 / 2 : ℝ) * ‖x₀‖ ^ 2 * (Real.exp (-2 * r) * -2)) r :=
          ((Real.hasDerivAt_exp (-2 * r)).comp r h2).const_mul (-(1 / 2 : ℝ) * ‖x₀‖ ^ 2)
        rw [h1]
        refine h3.congr_deriv ?_
        rw [hx_deriv_eq, norm_neg]
        dsimp [x]
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul]
        have h2r : ((2 : ℕ) : ℝ) * (-r) = -2 * r := by push_cast; ring
        rw [h2r]; simp [mul_assoc, mul_comm, mul_left_comm]
      have hint_sq : IntervalIntegrable (fun τ ↦ ‖deriv x τ‖ ^ 2) volume s t := by
        rw [hx_deriv_eq]
        exact (hx_cont.neg.norm.pow 2).intervalIntegrable s t
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ ↦ hderiv_φx r) hint_sq
      linarith
  refine ⟨h_en, fun y hy t ht ↦ ?_, ?_, fun t _ ↦ ?_⟩
  · rw [← hgrad_eq] at hy
    have h := gradient_eq_exp_neg_smul_of_isC1PlusOn hφ_c1 hy t ht
    simpa [hgrad_eq, x] using h
  · have hlim : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    simpa [x] using hlim.smul_const x₀
  · simp [x, norm_smul, abs_of_pos (Real.exp_pos _)]

end TightnessRemark

end Papers.arxiv_2412_05952
