module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Hugo Gonzalez Martinez, Juan Ricardo
   Muñoz, "Feedback boundary stabilization for the Hirota-Satsuma system with time-delay",
   arXiv:2408.15705, https://arxiv.org/abs/2408.15705. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15705.LinearObservabilityBounds

import PaperLib.Analysis.Semigroups.AdjointGeneration
import PaperLib.Analysis.Sobolev.BanachAubinLions
import PaperLib.Analysis.Sobolev.IntervalDirichletCalculus
import PaperLib.Analysis.Sobolev.IntervalDistributionalRegularity
import PaperLib.Analysis.Sobolev.IntervalSobolevLifts
import PaperLib.Analysis.Sobolev.IntervalThirdOrder
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.Analysis.Sobolev.RellichKondrachov
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Linear Observability Inequality for the Delayed Hirota–Satsuma System (`\eqref{eq:Obs.1}`)

This module proves Proposition `eq:Obs.1` (`arXiv:2408.15705v2`, Section 3.2, `main.tex:713–776`),
establishing that for every observation horizon $T > h$, the initial state energy
$\|(u_0, v_0, z_0)\|_H^2$ is controlled by the $L^2(0, T)$ boundary traces
$u_x(\cdot, L)$, $z(\cdot, 1) = u_x(\cdot - h, L)$, and $v_x(\cdot, 0)$:

1. **Sequential compactness via Aubin–Lions (`exists_subseq_tendsto_of_traces_tendsto_zero`)**:
   using `TauCeti.exists_subseq_tendsto_compLp_of_integral_deriv_smul` for
   $[H^1(0, L)]^2 \Subset [L^2(0, L)]^2 \hookrightarrow ([H^3_0(0, L)]^2)^*$, together with the
   time-weighted spatial energy identity (`time_weighted_spatial_energy_identity`,
   `\eqref{eq:Kato.time}`) and $T > h$ delay capture (`norm_z_sq_le_traces_of_lt`,
   `\eqref{eq:Kato.delay}`), every bounded sequence of initial states whose three boundary traces
   vanish in $L^2(0, T')$ ($T' > h$) admits a strongly convergent subsequence in $H$.
2. **Triviality of the zero-trace subspace (`zeroTraceSubmodule_eq_bot`)**: the closed kernel
   `zeroTraceSubmodule T` of the three trace operators on $(0, T)$ ($T > h$) is finite-dimensional,
   stabilizes on $(0, T - r)$ for small $r > 0$, is invariant under the contraction semigroup
   $S(t)$, and hence admits a complex generator eigenpair if nontrivial via
   `HilbertSemigroups.exists_generator_complex_eigenpair_of_invariant_submodule`; integrating
   factors eliminate the delay component and Rosier's four-boundary-condition spectral uniqueness
   (`IntervalSobolev.eq_zero_of_thirdDeriv_complex_eigenpair_of_four_bc`) forces both spatial
   components to vanish.
3. **Observability inequality (`linear_observability_inequality`)**: a compactness-uniqueness
   contradiction argument yields $C > 0$ such that
   $\|U_0\|_H^2 \le C (\|u_x(\cdot, L)\|_{L^2(0, T)}^2 + \|z(\cdot, 1)\|_{L^2(0, T)}^2 +
   \|v_x(\cdot, 0)\|_{L^2(0, T)}^2)$ for all $U_0 \in H$.

## Main declarations

* `Papers.«arxiv-2408.15705».linear_observability_inequality`: Proposition `eq:Obs.1`
  (`main.tex:713–718`).

## Source correspondence

* `main.tex` (`arXiv:2408.15705v2`):
  * Section 3.2, Proposition (`\label{eq:Obs.1}`, `main.tex:713–776`):
    `Papers.«arxiv-2408.15705».linear_observability_inequality`.

## Formalization notes

None.
-/

public section

noncomputable section

open Distributions Filter IntervalSobolev MeasureTheory Set TauCeti TauCeti.Semigroups
  TopologicalSpace
open scoped ENNReal InnerProductSpace LinearPMap Real Topology

namespace Papers.arxiv_2408_15705

/-! ### 1. Basic $L^2$, Distributional, and Orbit Continuity Helpers -/

private lemma integrableOn_Ioo_of_continuous {a b : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f (Ioo a b) volume :=
  hf.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self

private lemma integrableOn_Ioo_of_continuous_normed {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : Continuous f) : IntegrableOn f (Ioo a b) volume :=
  hf.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self

private lemma norm_sq_toLp_Ioo {a b : ℝ} {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) :
    ‖hf.toLp f‖ ^ 2 = ∫ t in Ioo a b, (f t) ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with t ht
  rw [ht, Real.norm_eq_abs, sq_abs]

private lemma l2_inner_eq_setIntegral {a b : ℝ}
    (f g : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    ⟪f, g⟫_ℝ = ∫ x in Ioo a b, f x * g x := by
  rw [L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma eq_zero_of_testFunction_inner_eq_zero {a b : ℝ} (hab : a < b)
    (f : Lp ℝ 2 (volume.restrict (Ioo a b)))
    (hf : ∀ φ : 𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ),
      ⟪W1p.value (W1p.ofTestFunctionₗ volume ⟨Ioo a b, isOpen_Ioo⟩ 2 φ), f⟫_ℝ = 0) :
    f = 0 := by
  obtain ⟨u, hu_val, hu_grad⟩ := exists_w1p_of_testFunction_pairing hab 0 f fun φ ↦ by
    have h0 := hf φ
    rw [l2_inner_eq_setIntegral, W1p.value_ofTestFunctionₗ] at h0
    have hlhs : ∫ x in Ioo a b, (0 : Lp ℝ 2 (volume.restrict (Ioo a b))) x *
        deriv (φ : ℝ → ℝ) x = 0 := by
      have heq : ∫ x in Ioo a b, (0 : Lp ℝ 2 (volume.restrict (Ioo a b))) x *
          deriv (φ : ℝ → ℝ) x = ∫ _ in Ioo a b, (0 : ℝ) := integral_congr_ae <| by
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo a b))] with x hx
        rw [hx, Pi.zero_apply, zero_mul]
      rw [heq, integral_zero]
    have hrhs : ∫ x in Ioo a b, f x * (φ : ℝ → ℝ) x = 0 := by
      rw [← h0]; refine integral_congr_ae ?_
      filter_upwards [testFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
      rw [hx, mul_comm]
    rw [hlhs, hrhs, neg_zero]
  have hu0 : u = 0 := W1p.ext_value (hu_val.trans (by rw [← W1p.valueL_apply, map_zero]))
  rw [← hu_grad, hu0, ← W1p.gradientL_apply, map_zero]

private lemma hsGenerator_realOperator_eq'
    {L α β h : ℝ} [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]
    (hcond : IsAdmissibleGain α β) (U₀ : hsGeneratorDomain L α β h) (t : ℝ) :
    hsGenerator L α β h ⟨(hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator t
          (U₀ : HirotaSatsumaState L β h),
          hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t⟩ =
      (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator t
        (hsGenerator L α β h ⟨(U₀ : HirotaSatsumaState L β h), U₀.2⟩) := by
  let S := (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup
  let U₀' : S.domain := ⟨(U₀ : HirotaSatsumaState L β h),
    (hsSemigroup_domain L α β h hcond).symm ▸ U₀.2⟩
  have hmap := S.realOperator_generator_map (s := t) U₀'
  have hL := LinearPMap.congr_fun (hsSemigroup_generator L α β h hcond)
    (by rw [S.generator_domain]; exact S.realOperator_mem_domain U₀'.property)
    (hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t)
  have hR := LinearPMap.congr_fun (hsSemigroup_generator L α β h hcond)
    (by rw [S.generator_domain]; exact U₀'.property) U₀.2
  rwa [hL, hR] at hmap

private lemma hasDerivAt_realOperator_mem_domain
    {L α β h : ℝ} [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]
    (hcond : IsAdmissibleGain α β) (U₀ : hsGeneratorDomain L α β h) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s ↦ (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator s
        (U₀ : HirotaSatsumaState L β h))
      (hsGenerator L α β h
        ⟨(hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator t
          (U₀ : HirotaSatsumaState L β h),
          hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t⟩) t := by
  let S := (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup
  let hUt := hsSemigroup_realOperator_mem_domain L α β h hcond U₀.2 t
  let U₀' : S.domain := ⟨(U₀ : HirotaSatsumaState L β h),
    (hsSemigroup_domain L α β h hcond).symm ▸ U₀.2⟩
  have horbit := (S.realOperator_hasDerivWithinAt_Ici U₀' ht.le).hasDerivAt (Ici_mem_nhds ht)
  have hgen_eq : S.generator ⟨S.realOperator t (U₀' : HirotaSatsumaState L β h),
      by rw [S.generator_domain]; exact S.realOperator_mem_domain U₀'.property⟩ =
      hsGenerator L α β h ⟨S.realOperator t (U₀ : HirotaSatsumaState L β h), hUt⟩ :=
    LinearPMap.congr_fun (hsSemigroup_generator L α β h hcond)
      (by rw [S.generator_domain]; exact S.realOperator_mem_domain U₀'.property) hUt
  rwa [hgen_eq] at horbit

/-! ### 2. Aubin–Lions Space-Time Compactness and Trajectory Convergence -/

section SpatialCompactness

variable (L : ℝ) [Fact (0 < L)]

private def h3ZeroJetSubmodule : Submodule ℝ (IntervalH3 0 L) :=
  let hL : 0 < L := Fact.out
  (w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2).toSubmodule.comap (Wkp.firstOrderL 2).toLinearMap ⊓
    (LinearMap.ker ((ContinuousMap.evalCLM ℝ ⟨0, left_mem_Icc.2 hL.le⟩).comp
      (derivRepH3L hL)).toLinearMap ⊓
    (LinearMap.ker ((ContinuousMap.evalCLM ℝ ⟨L, right_mem_Icc.2 hL.le⟩).comp
      (derivRepH3L hL)).toLinearMap ⊓
    (LinearMap.ker ((ContinuousMap.evalCLM ℝ ⟨0, left_mem_Icc.2 hL.le⟩).comp
      (secondDerivRepH3L hL)).toLinearMap ⊓
    LinearMap.ker ((ContinuousMap.evalCLM ℝ ⟨L, right_mem_Icc.2 hL.le⟩).comp
      (secondDerivRepH3L hL)).toLinearMap)))

private lemma mem_h3ZeroJetSubmodule_iff (u : IntervalH3 0 L) :
    u ∈ h3ZeroJetSubmodule L ↔
      let hL : 0 < L := Fact.out
      Wkp.firstOrder 2 u ∈ w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 ∧
      derivRepH3L hL u ⟨0, left_mem_Icc.2 hL.le⟩ = 0 ∧
      derivRepH3L hL u ⟨L, right_mem_Icc.2 hL.le⟩ = 0 ∧
      secondDerivRepH3L hL u ⟨0, left_mem_Icc.2 hL.le⟩ = 0 ∧
      secondDerivRepH3L hL u ⟨L, right_mem_Icc.2 hL.le⟩ = 0 := by
  simp only [h3ZeroJetSubmodule, Submodule.mem_inf, Submodule.mem_comap,
    ContinuousLinearMap.coe_coe, LinearMap.mem_ker, ContinuousLinearMap.comp_apply,
    ContinuousMap.evalCLM_apply]
  rw [← Wkp.firstOrderL_apply 2]; rfl

private lemma isClosed_h3ZeroJetSubmodule :
    IsClosed (h3ZeroJetSubmodule L : Set (IntervalH3 0 L)) := by
  let hL : 0 < L := Fact.out
  refine (((w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2).isClosed.preimage
    (Wkp.firstOrderL 2).continuous).inter
    ((ContinuousLinearMap.isClosed_ker ((ContinuousMap.evalCLM ℝ ⟨0, left_mem_Icc.2 hL.le⟩).comp
      (derivRepH3L hL))).inter
    ((ContinuousLinearMap.isClosed_ker ((ContinuousMap.evalCLM ℝ ⟨L, right_mem_Icc.2 hL.le⟩).comp
      (derivRepH3L hL))).inter
    ((ContinuousLinearMap.isClosed_ker ((ContinuousMap.evalCLM ℝ ⟨0, left_mem_Icc.2 hL.le⟩).comp
      (secondDerivRepH3L hL))).inter
    (ContinuousLinearMap.isClosed_ker ((ContinuousMap.evalCLM ℝ ⟨L, right_mem_Icc.2 hL.le⟩).comp
      (secondDerivRepH3L hL)))))))

private instance : CompleteSpace (h3ZeroJetSubmodule L) :=
  (isClosed_h3ZeroJetSubmodule L).completeSpace_coe

private lemma spatialPairDualEmbed_bound (y : SpatialPairL2 L)
    (ψ : h3ZeroJetSubmodule L × h3ZeroJetSubmodule L) :
    |⟪SpatialPairL2.fst y, Wkp.value 3 ψ.1.1⟫_ℝ +
      ⟪SpatialPairL2.snd y, Wkp.value 3 ψ.2.1⟫_ℝ| ≤ 2 * ‖y‖ * ‖ψ‖ := by
  have hy1 : ‖SpatialPairL2.fst y‖ ≤ ‖y‖ := by
    have hsq : ‖SpatialPairL2.fst y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [SpatialPairL2.norm_sq_eq]; linarith [sq_nonneg ‖SpatialPairL2.snd y‖]
    nlinarith [norm_nonneg (SpatialPairL2.fst y), norm_nonneg y]
  have hy2 : ‖SpatialPairL2.snd y‖ ≤ ‖y‖ := by
    have hsq : ‖SpatialPairL2.snd y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [SpatialPairL2.norm_sq_eq]; linarith [sq_nonneg ‖SpatialPairL2.fst y‖]
    nlinarith [norm_nonneg (SpatialPairL2.snd y), norm_nonneg y]
  have h1 : ‖Wkp.value 3 ψ.1.1‖ ≤ ‖ψ‖ :=
    (Wkp.norm_value_le 3 ψ.1.1).trans (le_max_left ‖ψ.1‖ ‖ψ.2‖)
  have h2 : ‖Wkp.value 3 ψ.2.1‖ ≤ ‖ψ‖ :=
    (Wkp.norm_value_le 3 ψ.2.1).trans (le_max_right ‖ψ.1‖ ‖ψ.2‖)
  calc |⟪SpatialPairL2.fst y, Wkp.value 3 ψ.1.1⟫_ℝ + ⟪SpatialPairL2.snd y, Wkp.value 3 ψ.2.1⟫_ℝ|
      ≤ |⟪SpatialPairL2.fst y, Wkp.value 3 ψ.1.1⟫_ℝ| +
          |⟪SpatialPairL2.snd y, Wkp.value 3 ψ.2.1⟫_ℝ| := abs_add_le _ _
    _ ≤ ‖SpatialPairL2.fst y‖ * ‖Wkp.value 3 ψ.1.1‖ +
          ‖SpatialPairL2.snd y‖ * ‖Wkp.value 3 ψ.2.1‖ :=
        add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ ‖y‖ * ‖ψ‖ + ‖y‖ * ‖ψ‖ :=
        add_le_add (mul_le_mul hy1 h1 (norm_nonneg _) (norm_nonneg _))
          (mul_le_mul hy2 h2 (norm_nonneg _) (norm_nonneg _))
    _ = 2 * ‖y‖ * ‖ψ‖ := by ring

private def spatialPairDualEmbed :
    SpatialPairL2 L →L[ℝ] StrongDual ℝ (h3ZeroJetSubmodule L × h3ZeroJetSubmodule L) :=
  LinearMap.mkContinuous₂
    { toFun := fun y ↦
        { toFun := fun ψ ↦ ⟪SpatialPairL2.fst y, Wkp.value 3 (ψ.1 : IntervalH3 0 L)⟫_ℝ +
            ⟪SpatialPairL2.snd y, Wkp.value 3 (ψ.2 : IntervalH3 0 L)⟫_ℝ
          map_add' := fun ψ₁ ψ₂ ↦ by
            simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, ← Wkp.valueL_apply 3,
              map_add, inner_add_right]; ring
          map_smul' := fun c ψ ↦ by
            simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, ← Wkp.valueL_apply 3,
              map_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul, mul_add] }
      map_add' := fun y₁ y₂ ↦ by
        apply LinearMap.ext; intro ψ
        change ⟪SpatialPairL2.fst (y₁ + y₂), Wkp.value 3 (ψ.1 : IntervalH3 0 L)⟫_ℝ +
            ⟪SpatialPairL2.snd (y₁ + y₂), Wkp.value 3 (ψ.2 : IntervalH3 0 L)⟫_ℝ =
          (⟪SpatialPairL2.fst y₁, Wkp.value 3 (ψ.1 : IntervalH3 0 L)⟫_ℝ +
            ⟪SpatialPairL2.snd y₁, Wkp.value 3 (ψ.2 : IntervalH3 0 L)⟫_ℝ) +
          (⟪SpatialPairL2.fst y₂, Wkp.value 3 (ψ.1 : IntervalH3 0 L)⟫_ℝ +
            ⟪SpatialPairL2.snd y₂, Wkp.value 3 (ψ.2 : IntervalH3 0 L)⟫_ℝ)
        rw [SpatialPairL2.fst_add, SpatialPairL2.snd_add, inner_add_left, inner_add_left]; ring
      map_smul' := fun c y ↦ by
        apply LinearMap.ext; intro ψ
        change ⟪SpatialPairL2.fst (c • y), Wkp.value 3 (ψ.1 : IntervalH3 0 L)⟫_ℝ +
            ⟪SpatialPairL2.snd (c • y), Wkp.value 3 (ψ.2 : IntervalH3 0 L)⟫_ℝ =
          c * (⟪SpatialPairL2.fst y, Wkp.value 3 (ψ.1 : IntervalH3 0 L)⟫_ℝ +
            ⟪SpatialPairL2.snd y, Wkp.value 3 (ψ.2 : IntervalH3 0 L)⟫_ℝ)
        rw [SpatialPairL2.fst_smul, SpatialPairL2.snd_smul, real_inner_smul_left,
          real_inner_smul_left]; ring }
    2 fun y ψ ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, mul_assoc]
      exact (spatialPairDualEmbed_bound L y ψ).trans_eq (by ring)

private lemma spatialPairDualEmbed_apply (y : SpatialPairL2 L)
    (ψ : h3ZeroJetSubmodule L × h3ZeroJetSubmodule L) :
    spatialPairDualEmbed L y ψ = ⟪SpatialPairL2.fst y, Wkp.value 3 ψ.1.1⟫_ℝ +
      ⟪SpatialPairL2.snd y, Wkp.value 3 ψ.2.1⟫_ℝ := rfl

private lemma testFunction_lift_mem_h3ZeroJetSubmodule
    (φ : 𝓓((⟨Ioo 0 L, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    ∃ u : h3ZeroJetSubmodule L,
      Wkp.value 3 u.1 = W1p.value (W1p.ofTestFunctionₗ volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 φ) := by
  let hL : 0 < L := Fact.out
  obtain ⟨uHat, hu_w1p0, hu0, -, -, -, huda, hudb, husa, husb⟩ :=
    exists_intervalH3_of_testFunction hL φ
  refine ⟨⟨uHat, (mem_h3ZeroJetSubmodule_iff L uHat).2 ⟨hu_w1p0, huda, hudb, husa, husb⟩⟩, ?_⟩
  apply Lp.ext; rw [W1p.value_ofTestFunctionₗ]
  filter_upwards [value_ae_eq_valRepH3L hL uHat, testFunctionLp_apply_ae (mu := volume) 2 φ,
    ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hxI
  rw [hx1, projIcc_of_mem hL.le (Ioo_subset_Icc_self hxI), hu0 ⟨x, Ioo_subset_Icc_self hxI⟩, hx2]

private lemma spatialPairDualEmbed_injective : Function.Injective (spatialPairDualEmbed L) := by
  let hL : 0 < L := Fact.out
  rw [injective_iff_map_eq_zero]; intro y hy
  ext1
  · rw [SpatialPairL2.fst_zero]
    refine eq_zero_of_testFunction_inner_eq_zero hL (SpatialPairL2.fst y) fun φ ↦ ?_
    obtain ⟨u, hu⟩ := testFunction_lift_mem_h3ZeroJetSubmodule L φ
    have h0 := congrArg (fun F : StrongDual ℝ (h3ZeroJetSubmodule L × h3ZeroJetSubmodule L) ↦
      F (u, 0)) hy
    rw [spatialPairDualEmbed_apply, zero_apply] at h0
    have h0' : ⟪SpatialPairL2.fst y, Wkp.value 3 u.1⟫_ℝ +
        ⟪SpatialPairL2.snd y, Wkp.value 3 (0 : h3ZeroJetSubmodule L).1⟫_ℝ = 0 := h0
    have hz : Wkp.value 3 (0 : IntervalH3 0 L) = 0 := by rw [← Wkp.valueL_apply 3, map_zero]
    rw [Submodule.coe_zero, hz, inner_zero_right, add_zero, hu, real_inner_comm] at h0'
    exact h0'
  · rw [SpatialPairL2.snd_zero]
    refine eq_zero_of_testFunction_inner_eq_zero hL (SpatialPairL2.snd y) fun φ ↦ ?_
    obtain ⟨v, hv⟩ := testFunction_lift_mem_h3ZeroJetSubmodule L φ
    have h0 := congrArg (fun F : StrongDual ℝ (h3ZeroJetSubmodule L × h3ZeroJetSubmodule L) ↦
      F (0, v)) hy
    rw [spatialPairDualEmbed_apply, zero_apply] at h0
    have h0' : ⟪SpatialPairL2.fst y, Wkp.value 3 (0 : h3ZeroJetSubmodule L).1⟫_ℝ +
        ⟪SpatialPairL2.snd y, Wkp.value 3 v.1⟫_ℝ = 0 := h0
    have hz : Wkp.value 3 (0 : IntervalH3 0 L) = 0 := by rw [← Wkp.valueL_apply 3, map_zero]
    rw [Submodule.coe_zero, hz, inner_zero_right, zero_add, hv, real_inner_comm] at h0'
    exact h0'

private lemma isCompactOperator_spatialH1PairValueCLM :
    IsCompactOperator (spatialH1PairValueCLM L) := by
  let hL : 0 < L := Fact.out
  let inlCLM : SpatialL2 L →L[ℝ] SpatialPairL2 L :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ SpatialPairL2.mkPair x 0
        map_add' := fun _ _ ↦ by ext1 <;> simp
        map_smul' := fun _ _ ↦ by ext1 <;> simp }
      1 fun x ↦ by
        rw [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
        have hsq : ‖SpatialPairL2.mkPair x (0 : SpatialL2 L)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
          rw [SpatialPairL2.norm_sq_mkPair, norm_zero, zero_pow two_ne_zero, add_zero]
        nlinarith [norm_nonneg (SpatialPairL2.mkPair x (0 : SpatialL2 L)), norm_nonneg x]
  let inrCLM : SpatialL2 L →L[ℝ] SpatialPairL2 L :=
    LinearMap.mkContinuous
      { toFun := fun y ↦ SpatialPairL2.mkPair 0 y
        map_add' := fun _ _ ↦ by ext1 <;> simp
        map_smul' := fun _ _ ↦ by ext1 <;> simp }
      1 fun y ↦ by
        rw [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
        have hsq : ‖SpatialPairL2.mkPair (0 : SpatialL2 L) y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
          rw [SpatialPairL2.norm_sq_mkPair, norm_zero, zero_pow two_ne_zero, zero_add]
        nlinarith [norm_nonneg (SpatialPairL2.mkPair (0 : SpatialL2 L) y), norm_nonneg y]
  let valL := W1p.valueL (mu := volume) (Omega := ⟨Ioo 0 L, isOpen_Ioo⟩) (p := 2)
  have hcVal : IsCompactOperator valL :=
    TauCeti.W1p.isCompactOperator_valueL_interval (by norm_num) hL
  have hc1 := (hcVal.comp_clm (SpatialH1Pair.fstCLM L)).clm_comp inlCLM
  have hc2 := (hcVal.comp_clm (SpatialH1Pair.sndCLM L)).clm_comp inrCLM
  have hsum : spatialH1PairValueCLM L =
      inlCLM.comp (valL.comp (SpatialH1Pair.fstCLM L)) +
      inrCLM.comp (valL.comp (SpatialH1Pair.sndCLM L)) := by
    ext1 uv; ext1
    · rw [add_apply, SpatialPairL2.fst_add, spatialH1PairValueCLM_apply, SpatialPairL2.fst_mkPair]
      simp only [Opens.coe_mk, ContinuousLinearMap.comp_apply, LinearMap.mkContinuous_apply,
        LinearMap.coe_mk, AddHom.coe_mk, SpatialPairL2.fst_mkPair, add_zero, inlCLM, valL, inrCLM]
      rw [W1p.valueL_apply, SpatialH1Pair.fstCLM_apply]
    · rw [add_apply, SpatialPairL2.snd_add, spatialH1PairValueCLM_apply, SpatialPairL2.snd_mkPair]
      simp only [Opens.coe_mk, ContinuousLinearMap.comp_apply, LinearMap.mkContinuous_apply,
        LinearMap.coe_mk, AddHom.coe_mk, SpatialPairL2.snd_mkPair, zero_add, inlCLM, valL, inrCLM]
      rw [W1p.valueL_apply, SpatialH1Pair.sndCLM_apply]
  rw [hsum]; exact hc1.add hc2

section DualEvolution

variable (α β h : ℝ) [Fact (0 < β)] [Fact (0 < h)]

private lemma spatialRhsDualCLM_bound (W : HirotaSatsumaState L β h)
    (ψ : h3ZeroJetSubmodule L × h3ZeroJetSubmodule L) :
    |-(1 / 2 : ℝ) * ⟪W.u, thirdDerivLpL 0 L ψ.1.1⟫_ℝ + ⟪W.v, thirdDerivLpL 0 L ψ.2.1⟫_ℝ| ≤
      2 * ‖thirdDerivLpL 0 L‖ * ‖W‖ * ‖ψ‖ := by
  have hβ : 0 < β := Fact.out; have hh : 0 < h := Fact.out
  have hu : ‖W.u‖ ≤ ‖W‖ := by
    have hsq : ‖W.u‖ ^ 2 ≤ ‖W‖ ^ 2 := by
      rw [HirotaSatsumaState.norm_sq_eq]
      linarith [sq_nonneg ‖W.v‖, mul_nonneg (mul_nonneg hβ.le hh.le) (sq_nonneg ‖W.z‖)]
    nlinarith [norm_nonneg W.u, norm_nonneg W]
  have hv : ‖W.v‖ ≤ ‖W‖ := by
    have hsq : ‖W.v‖ ^ 2 ≤ ‖W‖ ^ 2 := by
      rw [HirotaSatsumaState.norm_sq_eq]
      linarith [sq_nonneg ‖W.u‖, mul_nonneg (mul_nonneg hβ.le hh.le) (sq_nonneg ‖W.z‖)]
    nlinarith [norm_nonneg W.v, norm_nonneg W]
  have hd1 : ‖thirdDerivLpL 0 L ψ.1.1‖ ≤ ‖thirdDerivLpL 0 L‖ * ‖ψ‖ :=
    ((thirdDerivLpL 0 L).le_opNorm ψ.1.1).trans
      (mul_le_mul_of_nonneg_left (le_max_left ‖ψ.1‖ ‖ψ.2‖) (norm_nonneg _))
  have hd2 : ‖thirdDerivLpL 0 L ψ.2.1‖ ≤ ‖thirdDerivLpL 0 L‖ * ‖ψ‖ :=
    ((thirdDerivLpL 0 L).le_opNorm ψ.2.1).trans
      (mul_le_mul_of_nonneg_left (le_max_right ‖ψ.1‖ ‖ψ.2‖) (norm_nonneg _))
  have h1 : |-(1 / 2 : ℝ) * ⟪W.u, thirdDerivLpL 0 L ψ.1.1⟫_ℝ| ≤
      ‖thirdDerivLpL 0 L‖ * ‖W‖ * ‖ψ‖ := by
    rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
    calc (1 / 2 : ℝ) * |⟪W.u, thirdDerivLpL 0 L ψ.1.1⟫_ℝ|
        ≤ 1 * (‖W.u‖ * ‖thirdDerivLpL 0 L ψ.1.1‖) :=
          mul_le_mul (by norm_num) (abs_real_inner_le_norm _ _) (abs_nonneg _) zero_le_one
      _ ≤ 1 * (‖W‖ * (‖thirdDerivLpL 0 L‖ * ‖ψ‖)) := by gcongr
      _ = ‖thirdDerivLpL 0 L‖ * ‖W‖ * ‖ψ‖ := by ring
  have h2 : |⟪W.v, thirdDerivLpL 0 L ψ.2.1⟫_ℝ| ≤ ‖thirdDerivLpL 0 L‖ * ‖W‖ * ‖ψ‖ :=
    (abs_real_inner_le_norm _ _).trans <|
      (mul_le_mul hv hd2 (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring)
  calc |-(1 / 2 : ℝ) * ⟪W.u, thirdDerivLpL 0 L ψ.1.1⟫_ℝ + ⟪W.v, thirdDerivLpL 0 L ψ.2.1⟫_ℝ|
      ≤ |-(1 / 2 : ℝ) * ⟪W.u, thirdDerivLpL 0 L ψ.1.1⟫_ℝ| +
          |⟪W.v, thirdDerivLpL 0 L ψ.2.1⟫_ℝ| := abs_add_le _ _
    _ ≤ ‖thirdDerivLpL 0 L‖ * ‖W‖ * ‖ψ‖ + ‖thirdDerivLpL 0 L‖ * ‖W‖ * ‖ψ‖ := add_le_add h1 h2
    _ = 2 * ‖thirdDerivLpL 0 L‖ * ‖W‖ * ‖ψ‖ := by ring

private def spatialRhsDualCLM :
    HirotaSatsumaState L β h →L[ℝ] StrongDual ℝ (h3ZeroJetSubmodule L × h3ZeroJetSubmodule L) :=
  LinearMap.mkContinuous₂
    { toFun := fun W ↦
        { toFun := fun ψ ↦ -(1 / 2 : ℝ) * ⟪W.u, thirdDerivLpL 0 L (ψ.1 : IntervalH3 0 L)⟫_ℝ +
            ⟪W.v, thirdDerivLpL 0 L (ψ.2 : IntervalH3 0 L)⟫_ℝ
          map_add' := fun ψ₁ ψ₂ ↦ by
            simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add,
              inner_add_right]; ring
          map_smul' := fun c ψ ↦ by
            simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, map_smul,
              inner_smul_right, RingHom.id_apply]; ring }
      map_add' := fun W₁ W₂ ↦ by
        apply LinearMap.ext; intro ψ
        change -(1 / 2 : ℝ) * ⟪(W₁ + W₂).u, thirdDerivLpL 0 L (ψ.1 : IntervalH3 0 L)⟫_ℝ +
            ⟪(W₁ + W₂).v, thirdDerivLpL 0 L (ψ.2 : IntervalH3 0 L)⟫_ℝ =
          (-(1 / 2 : ℝ) * ⟪W₁.u, thirdDerivLpL 0 L (ψ.1 : IntervalH3 0 L)⟫_ℝ +
            ⟪W₁.v, thirdDerivLpL 0 L (ψ.2 : IntervalH3 0 L)⟫_ℝ) +
          (-(1 / 2 : ℝ) * ⟪W₂.u, thirdDerivLpL 0 L (ψ.1 : IntervalH3 0 L)⟫_ℝ +
            ⟪W₂.v, thirdDerivLpL 0 L (ψ.2 : IntervalH3 0 L)⟫_ℝ)
        rw [HirotaSatsumaState.u_add, HirotaSatsumaState.v_add, inner_add_left,
          inner_add_left]; ring
      map_smul' := fun c W ↦ by
        apply LinearMap.ext; intro ψ
        change -(1 / 2 : ℝ) * ⟪(c • W).u, thirdDerivLpL 0 L (ψ.1 : IntervalH3 0 L)⟫_ℝ +
            ⟪(c • W).v, thirdDerivLpL 0 L (ψ.2 : IntervalH3 0 L)⟫_ℝ =
          c * (-(1 / 2 : ℝ) * ⟪W.u, thirdDerivLpL 0 L (ψ.1 : IntervalH3 0 L)⟫_ℝ +
            ⟪W.v, thirdDerivLpL 0 L (ψ.2 : IntervalH3 0 L)⟫_ℝ)
        rw [HirotaSatsumaState.u_smul, HirotaSatsumaState.v_smul, real_inner_smul_left,
          real_inner_smul_left]; ring }
    (2 * ‖thirdDerivLpL 0 L‖) fun W ψ ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs,
        mul_assoc]
      exact (spatialRhsDualCLM_bound L β h W ψ).trans_eq (by ring)

private lemma spatialRhsDualCLM_apply (W : HirotaSatsumaState L β h)
    (ψ : h3ZeroJetSubmodule L × h3ZeroJetSubmodule L) :
    spatialRhsDualCLM L β h W ψ =
      -(1 / 2 : ℝ) * ⟪W.u, thirdDerivLpL 0 L ψ.1.1⟫_ℝ + ⟪W.v, thirdDerivLpL 0 L ψ.2.1⟫_ℝ := rfl

private lemma inner_thirdDeriv_eq_neg_inner_of_mem_h3ZeroJet
    (w : IntervalH3 0 L) {ψ : IntervalH3 0 L} (hψ : ψ ∈ h3ZeroJetSubmodule L) :
    ⟪thirdDerivLpL 0 L w, Wkp.value 3 ψ⟫_ℝ = -⟪Wkp.value 3 w, thirdDerivLpL 0 L ψ⟫_ℝ := by
  let hL : 0 < L := Fact.out
  obtain ⟨hψ0, hψda, hψdb, hψsa, hψsb⟩ := (mem_h3ZeroJetSubmodule_iff L ψ).1 hψ
  rw [l2_inner_eq_setIntegral, l2_inner_eq_setIntegral, setIntegral_thirdDerivLpL_mul_value hL w ψ,
    valRepH3L_left_of_mem_w1p0 hL hψ0, valRepH3L_right_of_mem_w1p0 hL hψ0,
    hψda, hψdb, hψsa, hψsb]; ring

private lemma spatialPairDualEmbed_generator_eq (U : hsGeneratorDomain L α β h) :
    spatialPairDualEmbed L (HirotaSatsumaState.spatialPairCLM (hsGenerator L α β h ⟨U.1, U.2⟩)) =
      spatialRhsDualCLM L β h (U : HirotaSatsumaState L β h) := by
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  rw [spatialPairDualEmbed_apply, spatialRhsDualCLM_apply, HirotaSatsumaState.spatialPairCLM_apply,
    SpatialPairL2.fst_mkPair, SpatialPairL2.snd_mkPair, hsGenerator_u, hsGenerator_v,
    real_inner_smul_left, inner_neg_left,
    inner_thirdDeriv_eq_neg_inner_of_mem_h3ZeroJet L (hsLiftU U.2) ψ.1.2,
    inner_thirdDeriv_eq_neg_inner_of_mem_h3ZeroJet L (hsLiftV U.2) ψ.2.2,
    value_hsLiftU, value_hsLiftV]; ring

private lemma spatialPairDualEmbed_dist_eq (hcond : IsAdmissibleGain α β)
    {T' : ℝ} (hT' : 0 < T') (W : HirotaSatsumaState L β h)
    (φ : 𝓓((⟨Ioo 0 T', isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    ∫ t in Ioo 0 T', deriv (φ : ℝ → ℝ) t •
        spatialPairDualEmbed L (HirotaSatsumaState.spatialPairCLM
          ((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator t W)) =
      -∫ t in Ioo 0 T', (φ : ℝ → ℝ) t •
        spatialRhsDualCLM L β h
          ((hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator t W) := by
  let S := hsSemigroup L α β h hcond
  let E := StrongDual ℝ (h3ZeroJetSubmodule L × h3ZeroJetSubmodule L)
  let L₁ : HirotaSatsumaState L β h →L[ℝ] E :=
    (spatialPairDualEmbed L).comp HirotaSatsumaState.spatialPairCLM
  let L₂ : HirotaSatsumaState L β h →L[ℝ] E := spatialRhsDualCLM L β h
  have hcont_op : ∀ (K : HirotaSatsumaState L β h →L[ℝ] E) (ψ : ℝ → ℝ), Continuous ψ →
      Continuous fun X : HirotaSatsumaState L β h ↦
        ∫ t in Ioo 0 T', ψ t • K (S.toStronglyContinuousSemigroup.realOperator t X) := by
    intro K ψ hψ
    let Cψ : ℝ := ∫ t in Ioo 0 T', ‖ψ t‖
    have hintψ : IntegrableOn (fun t ↦ ‖ψ t‖) (Ioo 0 T') volume :=
      integrableOn_Ioo_of_continuous hψ.norm
    rw [continuous_iff_continuousAt]; intro X₀
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]; intro ε hε
    let B : ℝ := Cψ * ‖K‖ + 1
    filter_upwards [Metric.ball_mem_nhds X₀ (div_pos hε (by positivity : 0 < B))] with X hX
    rw [Metric.mem_ball, dist_eq_norm] at hX
    have hi : ∀ Y : HirotaSatsumaState L β h,
        IntegrableOn (fun t ↦ ψ t • K (S.toStronglyContinuousSemigroup.realOperator t Y))
          (Ioo 0 T') volume := fun Y ↦ integrableOn_Ioo_of_continuous_normed <|
      hψ.smul (K.continuous.comp (S.toStronglyContinuousSemigroup.continuous_realOperator_apply Y))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), ← integral_sub (hi X) (hi X₀)]
    calc ‖∫ t in Ioo 0 T',
            (ψ t • K (S.toStronglyContinuousSemigroup.realOperator t X) -
              ψ t • K (S.toStronglyContinuousSemigroup.realOperator t X₀))‖
        ≤ ∫ t in Ioo 0 T',
            ‖ψ t • K (S.toStronglyContinuousSemigroup.realOperator t X) -
              ψ t • K (S.toStronglyContinuousSemigroup.realOperator t X₀)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioo 0 T', ‖ψ t‖ * (‖K‖ * ‖X - X₀‖) := by
          refine setIntegral_mono_on ((hi X).sub (hi X₀)).norm
            (hintψ.mul_const _) measurableSet_Ioo fun t _ ↦ ?_
          rw [← smul_sub, ← map_sub, ← map_sub, norm_smul]
          refine mul_le_mul_of_nonneg_left ((K.le_opNorm _).trans ?_) (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left
            (((S.toStronglyContinuousSemigroup.realOperator t).le_opNorm _).trans
              (mul_le_of_le_one_left (norm_nonneg _) (S.contracting_real t))) (norm_nonneg _)
      _ = Cψ * ‖K‖ * ‖X - X₀‖ := by rw [integral_mul_const]; ring
      _ ≤ B * ‖X - X₀‖ := mul_le_mul_of_nonneg_right (by dsimp only [B]; linarith) (norm_nonneg _)
      _ < B * (ε / B) := mul_lt_mul_of_pos_left hX (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  refine (dense_hsGeneratorDomain L α β h).denseRange_val.induction_on W ?_ fun U ↦ ?_
  · exact isClosed_eq (hcont_op L₁ (deriv (φ : ℝ → ℝ)) (φ.contDiff.continuous_deriv (by simp)))
      (hcont_op L₂ (φ : ℝ → ℝ) φ.continuous).neg
  · let f : ℝ → E := fun t ↦
      L₁ (S.toStronglyContinuousSemigroup.realOperator t (U : HirotaSatsumaState L β h))
    let g : ℝ → E := fun t ↦
      L₂ (S.toStronglyContinuousSemigroup.realOperator t (U : HirotaSatsumaState L β h))
    have hf_cont : Continuous f :=
      L₁.continuous.comp (S.toStronglyContinuousSemigroup.continuous_realOperator_apply _)
    have hg_cont : Continuous g :=
      L₂.continuous.comp (S.toStronglyContinuousSemigroup.continuous_realOperator_apply _)
    have hf_der : ∀ t ∈ Ioo 0 T', HasDerivAt f (g t) t := fun t ht ↦ by
      have hd := L₁.hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_realOperator_mem_domain (L := L) (α := α) (β := β) (h := h) hcond U ht.1)
      have hge := spatialPairDualEmbed_generator_eq L α β h
        ⟨S.toStronglyContinuousSemigroup.realOperator t (U : HirotaSatsumaState L β h),
          hsSemigroup_realOperator_mem_domain L α β h hcond U.2 t⟩
      have heq_rhs : L₁ (hsGenerator L α β h
          ⟨S.toStronglyContinuousSemigroup.realOperator t (U : HirotaSatsumaState L β h),
            hsSemigroup_realOperator_mem_domain L α β h hcond U.2 t⟩) = g t := hge
      exact hd.congr_deriv heq_rhs
    have hprod_der : ∀ t ∈ Ioo 0 T', HasDerivAt (fun s ↦ (φ : ℝ → ℝ) s • f s)
          (deriv (φ : ℝ → ℝ) t • f t + (φ : ℝ → ℝ) t • g t) t := fun t ht ↦ by
      convert ((φ.contDiff.differentiable (by simp)).differentiableAt.hasDerivAt).smul
        (hf_der t ht) using 1
      rw [add_comm]
    have hi_int : Continuous fun t ↦ deriv (φ : ℝ → ℝ) t • f t + (φ : ℝ → ℝ) t • g t :=
      ((φ.contDiff.continuous_deriv (by simp)).smul hf_cont).add (φ.continuous.smul hg_cont)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT'.le
      (φ.continuous.smul hf_cont).continuousOn hprod_der (hi_int.intervalIntegrable 0 T')
    have hφ0 : (φ : ℝ → ℝ) 0 = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦ (φ.tsupport_subset hm).1.ne rfl
    have hφT : (φ : ℝ → ℝ) T' = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦ (φ.tsupport_subset hm).2.ne rfl
    change ∫ t in 0..T', (deriv (φ : ℝ → ℝ) t • f t + (φ : ℝ → ℝ) t • g t) =
      (φ : ℝ → ℝ) T' • f T' - (φ : ℝ → ℝ) 0 • f 0 at hftc
    rw [intervalIntegral.integral_of_le hT'.le, integral_Ioc_eq_integral_Ioo,
      hφ0, hφT, zero_smul, zero_smul, sub_zero] at hftc
    have hadd_int : ∫ t in Ioo 0 T', (deriv (φ : ℝ → ℝ) t • f t + (φ : ℝ → ℝ) t • g t) =
        (∫ t in Ioo 0 T', deriv (φ : ℝ → ℝ) t • f t) + ∫ t in Ioo 0 T', (φ : ℝ → ℝ) t • g t :=
      integral_add (integrableOn_Ioo_of_continuous_normed
        ((φ.contDiff.continuous_deriv (by simp)).smul hf_cont))
        (integrableOn_Ioo_of_continuous_normed (φ.continuous.smul hg_cont))
    rw [hadd_int] at hftc
    exact eq_neg_of_add_eq_zero_left hftc

private lemma exists_subseq_tendsto_spatialLp (hcond : IsAdmissibleGain α β)
    {T' : ℝ} [Fact (0 < T')] (U₀ : ℕ → HirotaSatsumaState L β h) {M : ℝ} (hM : ∀ n, ‖U₀ n‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (sp_lim : Lp (SpatialPairL2 L) 2 (volume.restrict (Ioo 0 T'))),
      StrictMono φ ∧ Tendsto (fun k ↦ (spatialH1PairValueCLM L).compLp
        ((linearKatoCLM L α β h hcond T' (U₀ (φ k))).sobolev)) atTop (𝓝 sp_lim) := by
  let hT' : 0 < T' := Fact.out
  let S := (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup
  let E := StrongDual ℝ (h3ZeroJetSubmodule L × h3ZeroJetSubmodule L)
  let u : ℕ → Lp (SpatialH1Pair L) 2 (volume.restrict (Ioo 0 T')) := fun n ↦
    (linearKatoCLM L α β h hcond T' (U₀ n)).sobolev
  let gFun : ℕ → ℝ → E := fun n t ↦ spatialRhsDualCLM L β h (S.realOperator t (U₀ n))
  have hg_cont : ∀ n, Continuous (gFun n) := fun n ↦
    (spatialRhsDualCLM L β h).continuous.comp (S.continuous_realOperator_apply (U₀ n))
  have hg_mem : ∀ n, MemLp (gFun n) 2 (volume.restrict (Ioo 0 T')) := fun n ↦
    (hg_cont n).continuousOn.memLp_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  let v : ℕ → Lp E 2 (volume.restrict (Ioo 0 T')) := fun n ↦ (hg_mem n).toLp (gFun n)
  let M₀ : ℝ := Real.sqrt (T' + 1) * ((1 + Real.sqrt (katoSmoothingConst L α β)) * max M 0)
  have hu_bdd : ∀ n, ‖u n‖ ≤ M₀ := fun n ↦
    (KatoSpace.norm_sobolev_le_mul_norm _).trans (mul_le_mul_of_nonneg_left
      ((norm_linearKatoCLM_le L α β h hcond T' (U₀ n)).trans (mul_le_mul_of_nonneg_left
        ((hM n).trans (le_max_left M 0)) (by positivity))) (Real.sqrt_nonneg _))
  let C₂ : ℝ := ‖spatialRhsDualCLM L β h‖ * max M 0
  let M₁ : ℝ := Real.sqrt T' * C₂
  have hv_bdd : ∀ n, ‖v n‖ ≤ M₁ := fun n ↦ by
    have hpt : ∀ t ∈ Ioo 0 T', ‖gFun n t‖ ≤ C₂ := fun t _ ↦
      ((spatialRhsDualCLM L β h).le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (((S.realOperator t).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _)
          ((hsSemigroup L α β h hcond).contracting_real t)).trans
            ((hM n).trans (le_max_left M 0)))) (norm_nonneg _))
    have hsq : ‖v n‖ ^ 2 ≤ M₁ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      calc ∫ t in Ioo 0 T', ‖v n t‖ ^ 2
          = ∫ t in Ioo 0 T', ‖gFun n t‖ ^ 2 :=
            integral_congr_ae (by filter_upwards [(hg_mem n).coeFn_toLp] with t ht; rw [ht])
        _ ≤ ∫ _ in Ioo 0 T', C₂ ^ 2 :=
            setIntegral_mono_on (integrableOn_Ioo_of_continuous ((hg_cont n).norm.pow 2))
              (integrableOn_const (hs := measure_Ioo_lt_top.ne))
              measurableSet_Ioo fun t ht ↦ pow_le_pow_left₀ (norm_nonneg _) (hpt t ht) 2
        _ = M₁ ^ 2 := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
              ENNReal.toReal_ofReal (sub_nonneg.2 hT'.le), sub_zero]
            have hM₁ : M₁ ^ 2 = T' * C₂ ^ 2 := by
              dsimp only [M₁]; rw [mul_pow, Real.sq_sqrt hT'.le]
            exact hM₁.symm
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (by positivity))
  refine TauCeti.exists_subseq_tendsto_compLp_of_integral_deriv_smul (p := 2) (q := 2)
    (by decide : (2 : ℝ≥0∞) ≠ ∞) (by norm_num : (1 : ℝ≥0∞) < 2)
    (isCompactOperator_spatialH1PairValueCLM L) (spatialPairDualEmbed_injective L) hT'
    hu_bdd hv_bdd fun n φ ↦ ?_
  have hlhs_ae : (fun t ↦ deriv (φ : ℝ → ℝ) t • spatialPairDualEmbed L
      (spatialH1PairValueCLM L (u n t))) =ᵐ[volume.restrict (Ioo 0 T')]
      fun t ↦ deriv (φ : ℝ → ℝ) t • spatialPairDualEmbed L
        (HirotaSatsumaState.spatialPairCLM (S.realOperator t (U₀ n))) := by
    filter_upwards [KatoSpace.spatialValue_ae_eq_traj (linearKatoCLM L α β h hcond T' (U₀ n)),
      ae_restrict_mem measurableSet_Ioo] with t ht htIoo
    change deriv (φ : ℝ → ℝ) t • spatialPairDualEmbed L
      (spatialH1PairValueCLM L ((linearKatoCLM L α β h hcond T' (U₀ n)).sobolev t)) = _
    rw [ht, Set.projIcc_of_mem hT'.le (Ioo_subset_Icc_self htIoo), linearKatoCLM_traj_apply]
  have hrhs_ae : (fun t ↦ (φ : ℝ → ℝ) t • v n t) =ᵐ[volume.restrict (Ioo 0 T')]
      fun t ↦ (φ : ℝ → ℝ) t • gFun n t := by
    filter_upwards [(hg_mem n).coeFn_toLp] with t ht; rw [ht]
  rw [integral_congr_ae hlhs_ae, integral_congr_ae hrhs_ae]
  exact spatialPairDualEmbed_dist_eq L α β h hcond hT' (U₀ n) φ

private lemma exists_subseq_tendsto_of_traces_tendsto_zero (hcond : IsAdmissibleGain α β)
    {T' : ℝ} [Fact (0 < T')] (hhT' : h < T')
    (U₀ : ℕ → HirotaSatsumaState L β h) {M : ℝ} (hM : ∀ n, ‖U₀ n‖ ≤ M)
    (hux : Tendsto (fun n ↦ ‖linearTraceUxRCLM L α β h hcond T' (U₀ n)‖) atTop (𝓝 0))
    (hz1 : Tendsto (fun n ↦ ‖linearTraceZ1RCLM L α β h hcond T' (U₀ n)‖) atTop (𝓝 0))
    (hvx : Tendsto (fun n ↦ ‖linearTraceVx0RCLM L α β h hcond T' (U₀ n)‖) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (U_lim : HirotaSatsumaState L β h),
      StrictMono φ ∧ Tendsto (fun k ↦ U₀ (φ k)) atTop (𝓝 U_lim) := by
  let hT' : 0 < T' := Fact.out; let hh : 0 < h := Fact.out
  let S := (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup
  let VCLM := spatialH1PairValueCLM L
  let sob := fun n ↦ (linearKatoCLM L α β h hcond T' (U₀ n)).sobolev
  obtain ⟨φ, sp_lim, hφ_mono, hφ_sp⟩ :=
    exists_subseq_tendsto_spatialLp L α β h hcond (T' := T') U₀ hM
  let trUx := linearTraceUxRCLM L α β h hcond T'
  let trZ1 := linearTraceZ1RCLM L α β h hcond T'
  let trVx := linearTraceVx0RCLM L α β h hcond T'
  have hsp_pair : Tendsto (fun p : ℕ × ℕ ↦ ‖VCLM.compLp (sob (φ p.1)) - VCLM.compLp (sob (φ p.2))‖)
      (atTop ×ˢ atTop) (𝓝 0) := by
    have hsub : Tendsto (fun p : ℕ × ℕ ↦ VCLM.compLp (sob (φ p.1)) - VCLM.compLp (sob (φ p.2)))
        (atTop ×ˢ atTop) (𝓝 (sp_lim - sp_lim)) :=
      (hφ_sp.comp tendsto_fst).sub (hφ_sp.comp tendsto_snd)
    simpa only [sub_self, norm_zero] using hsub.norm
  have hpair_sub : ∀ {tr : HirotaSatsumaState L β h →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo 0 T'))},
      Tendsto (fun n ↦ ‖tr (U₀ n)‖) atTop (𝓝 0) →
      Tendsto (fun p : ℕ × ℕ ↦ ‖tr (U₀ (φ p.1) - U₀ (φ p.2))‖) (atTop ×ˢ atTop) (𝓝 0) :=
    fun {tr} ht ↦ by
      have hadd : Tendsto (fun p : ℕ × ℕ ↦ ‖tr (U₀ (φ p.1))‖ + ‖tr (U₀ (φ p.2))‖)
          (atTop ×ˢ atTop) (𝓝 (0 + 0)) :=
        ((ht.comp hφ_mono.tendsto_atTop).comp tendsto_fst).add
          ((ht.comp hφ_mono.tendsto_atTop).comp tendsto_snd)
      rw [add_zero] at hadd
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hadd
        (fun _ ↦ norm_nonneg _) fun p ↦ by rw [map_sub]; exact norm_sub_le _ _
  have hux_pair := hpair_sub hux; have hz1_pair := hpair_sub hz1; have hvx_pair := hpair_sub hvx
  have huv_pair : Tendsto (fun p : ℕ × ℕ ↦
      ‖(U₀ (φ p.1) - U₀ (φ p.2)).u‖ ^ 2 + ‖(U₀ (φ p.1) - U₀ (φ p.2)).v‖ ^ 2)
      (atTop ×ˢ atTop) (𝓝 0) := by
    let C₀ : ℝ := (1 + (1 / 2 + 2 * α ^ 2) * T' + 2 * β ^ 2 * T' + T') / T'
    have hC₀ : 0 ≤ C₀ := by positivity
    have hlim : Tendsto (fun p : ℕ × ℕ ↦ C₀ * (‖VCLM.compLp (sob (φ p.1)) -
        VCLM.compLp (sob (φ p.2))‖ ^ 2 + ‖trUx (U₀ (φ p.1) - U₀ (φ p.2))‖ ^ 2 +
        ‖trZ1 (U₀ (φ p.1) - U₀ (φ p.2))‖ ^ 2 + ‖trVx (U₀ (φ p.1) - U₀ (φ p.2))‖ ^ 2))
        (atTop ×ˢ atTop) (𝓝 0) := by
      have h0 := (((hsp_pair.pow 2).add (hux_pair.pow 2)).add (hz1_pair.pow 2)).add
        (hvx_pair.pow 2)
      simpa only [zero_pow two_ne_zero, add_zero, mul_zero] using h0.const_mul C₀
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) fun p ↦ ?_
    let Δ := U₀ (φ p.1) - U₀ (φ p.2)
    have henergy := time_weighted_spatial_energy_identity L α β h hcond T' Δ
    dsimp only [S] at henergy
    have hsp_eq : (∫ t in Ioo 0 T', (‖(S.realOperator t Δ).u‖ ^ 2 + ‖(S.realOperator t Δ).v‖ ^ 2)) =
        ‖VCLM.compLp (sob (φ p.1)) - VCLM.compLp (sob (φ p.2))‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [VCLM.coeFn_compLp (sob (φ p.1)), VCLM.coeFn_compLp (sob (φ p.2)),
        Lp.coeFn_sub (VCLM.compLp (sob (φ p.1))) (VCLM.compLp (sob (φ p.2))),
        KatoSpace.spatialValue_ae_eq_traj (linearKatoCLM L α β h hcond T' (U₀ (φ p.1))),
        KatoSpace.spatialValue_ae_eq_traj (linearKatoCLM L α β h hcond T' (U₀ (φ p.2))),
        ae_restrict_mem measurableSet_Ioo] with t hc1 hc2 hsub hv1 hv2 htIoo
      rw [hsub, Pi.sub_apply, hc1, hc2, hv1, hv2,
        Set.projIcc_of_mem hT'.le (Ioo_subset_Icc_self htIoo), linearKatoCLM_traj_apply,
        linearKatoCLM_traj_apply, ← map_sub, ← map_sub, HirotaSatsumaState.spatialPairCLM_apply,
        SpatialPairL2.norm_sq_mkPair]
    have hweight_le : ∀ f : Lp ℝ 2 (volume.restrict (Ioo 0 T')),
        ∫ t in Ioo 0 T', (T' - t) * (f t) ^ 2 ≤ T' * ‖f‖ ^ 2 := fun f ↦ by
      rw [← setIntegral_sq_eq_norm_sq, ← MeasureTheory.integral_const_mul]
      refine setIntegral_mono_on (((Lp.memLp f).integrable_sq.norm.const_mul T').mono'
          ((continuous_const.sub continuous_id).aestronglyMeasurable.mul
            ((Lp.aestronglyMeasurable f).pow 2)) ?_)
        ((Lp.memLp f).integrable_sq.const_mul T') measurableSet_Ioo fun t ht ↦ ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [norm_mul, Real.norm_of_nonneg (sub_nonneg.2 hs.2.le), Real.norm_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_right (by linarith [hs.1]) (sq_nonneg _)
      · exact mul_le_mul_of_nonneg_right (by linarith [ht.1]) (sq_nonneg _)
    have hcomb_nn :
        0 ≤ ∫ t in Ioo 0 T', (T' - t) * (α * trUx Δ t + β * trZ1 Δ t) ^ 2 :=
      setIntegral_nonneg measurableSet_Ioo fun _ ht ↦
        mul_nonneg (sub_nonneg.2 ht.2.le) (sq_nonneg _)
    have hT'_le : T' * (‖Δ.u‖ ^ 2 + ‖Δ.v‖ ^ 2) ≤
        ‖VCLM.compLp (sob (φ p.1)) - VCLM.compLp (sob (φ p.2))‖ ^ 2 +
        (1 / 2 : ℝ) * (T' * ‖trUx Δ‖ ^ 2) + T' * ‖trVx Δ‖ ^ 2 := by
      linarith [henergy, hsp_eq, hweight_le (trUx Δ), hweight_le (trVx Δ), hcomb_nn]
    have hC₀_mul : T' * C₀ = 1 + (1 / 2 + 2 * α ^ 2) * T' + 2 * β ^ 2 * T' + T' := by
      dsimp only [C₀]; field_simp [hT'.ne']
    have hT'_prod : T' * (‖Δ.u‖ ^ 2 + ‖Δ.v‖ ^ 2) ≤ T' * (C₀ * (‖VCLM.compLp (sob (φ p.1)) -
        VCLM.compLp (sob (φ p.2))‖ ^ 2 + ‖trUx Δ‖ ^ 2 + ‖trZ1 Δ‖ ^ 2 + ‖trVx Δ‖ ^ 2)) := by
      rw [← mul_assoc, hC₀_mul]
      set nSP := ‖VCLM.compLp (sob (φ p.1)) - VCLM.compLp (sob (φ p.2))‖ ^ 2
      set nU := ‖trUx Δ‖ ^ 2
      set nZ := ‖trZ1 Δ‖ ^ 2
      set nV := ‖trVx Δ‖ ^ 2
      have h1 : 0 ≤ ((1 / 2 + 2 * α ^ 2) * T' + 2 * β ^ 2 * T' + T') * nSP := by positivity
      have h2 : 0 ≤ (1 + 2 * α ^ 2 * T' + 2 * β ^ 2 * T' + T') * nU := by positivity
      have h3 : 0 ≤ (1 + (1 / 2 + 2 * α ^ 2) * T' + 2 * β ^ 2 * T' + T') * nZ := by positivity
      have h4 : 0 ≤ (1 + (1 / 2 + 2 * α ^ 2) * T' + 2 * β ^ 2 * T') * nV := by positivity
      have hexpand : (1 + (1 / 2 + 2 * α ^ 2) * T' + 2 * β ^ 2 * T' + T') *
          (nSP + nU + nZ + nV) =
          nSP + (1 / 2 : ℝ) * (T' * nU) + T' * nV +
            (((1 / 2 + 2 * α ^ 2) * T' + 2 * β ^ 2 * T' + T') * nSP +
             (1 + 2 * α ^ 2 * T' + 2 * β ^ 2 * T' + T') * nU +
             (1 + (1 / 2 + 2 * α ^ 2) * T' + 2 * β ^ 2 * T' + T') * nZ +
             (1 + (1 / 2 + 2 * α ^ 2) * T' + 2 * β ^ 2 * T') * nV) := by ring
      linarith only [hT'_le, h1, h2, h3, h4, hexpand]
    exact le_of_mul_le_mul_left hT'_prod hT'
  have hz_pair : Tendsto (fun p : ℕ × ℕ ↦ ‖(U₀ (φ p.1) - U₀ (φ p.2)).z‖ ^ 2)
      (atTop ×ˢ atTop) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_pow two_ne_zero, add_zero, mul_zero] using
        ((hux_pair.pow 2).add (hz1_pair.pow 2)).const_mul (1 / h))
      (fun _ ↦ sq_nonneg _) fun p ↦ norm_z_sq_le_traces_of_lt L α β h hcond T' hhT' _
  have hnorm_pair : Tendsto (fun p : ℕ × ℕ ↦ ‖U₀ (φ p.1) - U₀ (φ p.2)‖) (atTop ×ˢ atTop) (𝓝 0) := by
    have hsq_lim : Tendsto (fun p : ℕ × ℕ ↦ ‖U₀ (φ p.1) - U₀ (φ p.2)‖ ^ 2)
        (atTop ×ˢ atTop) (𝓝 0) := by
      simpa only [HirotaSatsumaState.norm_sq_eq, add_zero, mul_zero] using
        huv_pair.add (hz_pair.const_mul (β * h))
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hsq_lim (ε ^ 2) (sq_pos_of_pos hε)] with p hp
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hp
    nlinarith [norm_nonneg (U₀ (φ p.1) - U₀ (φ p.2))]
  have hcauchy : CauchySeq (fun k ↦ U₀ (φ k)) := Metric.cauchySeq_iff'.2 fun ε hε ↦ by
    obtain ⟨⟨N₁, N₂⟩, -, hN⟩ := (Filter.atTop_basis.prod Filter.atTop_basis).eventually_iff.1
      (Metric.tendsto_nhds.mp hnorm_pair ε hε)
    refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
    have hp := hN (⟨le_trans (le_max_left N₁ N₂) hk, le_max_right N₁ N₂⟩ :
      (k, max N₁ N₂) ∈ Ici N₁ ×ˢ Ici N₂)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), ← dist_eq_norm] at hp
  obtain ⟨U_lim, hU_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact ⟨φ, U_lim, hφ_mono, hU_lim⟩

end DualEvolution

end SpatialCompactness

/-! ### 3. Zero-Trace Subspace, Semigroup Invariance, and Spectral Uniqueness -/

section ZeroTraceUniqueness

variable (L α β h : ℝ) [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]
  (hcond : IsAdmissibleGain α β)

private def zeroTraceSubmodule (T : ℝ) [Fact (0 < T)] :
    Submodule ℝ (HirotaSatsumaState L β h) :=
  LinearMap.ker (linearTraceUxRCLM L α β h hcond T).toLinearMap ⊓
    (LinearMap.ker (linearTraceZ1RCLM L α β h hcond T).toLinearMap ⊓
      LinearMap.ker (linearTraceVx0RCLM L α β h hcond T).toLinearMap)

private lemma mem_zeroTraceSubmodule_iff (T : ℝ) [Fact (0 < T)] (W : HirotaSatsumaState L β h) :
    W ∈ zeroTraceSubmodule L α β h hcond T ↔
      linearTraceUxRCLM L α β h hcond T W = 0 ∧
      linearTraceZ1RCLM L α β h hcond T W = 0 ∧
      linearTraceVx0RCLM L α β h hcond T W = 0 := by simp [zeroTraceSubmodule]

private lemma isClosed_zeroTraceSubmodule (T : ℝ) [Fact (0 < T)] :
    IsClosed (zeroTraceSubmodule L α β h hcond T : Set (HirotaSatsumaState L β h)) :=
  (ContinuousLinearMap.isClosed_ker (linearTraceUxRCLM L α β h hcond T)).inter
    ((ContinuousLinearMap.isClosed_ker (linearTraceZ1RCLM L α β h hcond T)).inter
      (ContinuousLinearMap.isClosed_ker (linearTraceVx0RCLM L α β h hcond T)))

private lemma finiteDimensional_zeroTraceSubmodule (T' : ℝ) [Fact (0 < T')] (hhT' : h < T') :
    FiniteDimensional ℝ (zeroTraceSubmodule L α β h hcond T') := by
  let M := zeroTraceSubmodule L α β h hcond T'
  refine FiniteDimensional.of_isCompact_closedBall₀ (𝕜 := ℝ) zero_lt_one ?_
  rw [isCompact_iff_isSeqCompact]; intro x hx
  have hx_mem : ∀ n, (x n : HirotaSatsumaState L β h) ∈ M := fun n ↦ (x n).2
  have hx_norm : ∀ n, ‖(x n : HirotaSatsumaState L β h)‖ ≤ 1 := fun n ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hx n
  have htr0 : ∀ n,
      ‖linearTraceUxRCLM L α β h hcond T' (x n : HirotaSatsumaState L β h)‖ = 0 ∧
      ‖linearTraceZ1RCLM L α β h hcond T' (x n : HirotaSatsumaState L β h)‖ = 0 ∧
      ‖linearTraceVx0RCLM L α β h hcond T' (x n : HirotaSatsumaState L β h)‖ = 0 := fun n ↦ by
    obtain ⟨h1, h2, h3⟩ := (mem_zeroTraceSubmodule_iff L α β h hcond T' _).1 (hx_mem n)
    simp [h1, h2, h3]
  obtain ⟨φ, U_lim, hφ_mono, hφ_lim⟩ := exists_subseq_tendsto_of_traces_tendsto_zero
    L α β h hcond hhT' (fun n ↦ (x n : HirotaSatsumaState L β h)) hx_norm
    (by simpa only [fun n ↦ (htr0 n).1] using tendsto_const_nhds)
    (by simpa only [fun n ↦ (htr0 n).2.1] using tendsto_const_nhds)
    (by simpa only [fun n ↦ (htr0 n).2.2] using tendsto_const_nhds)
  have hU_mem : U_lim ∈ M := (isClosed_zeroTraceSubmodule L α β h hcond T').mem_of_tendsto hφ_lim
    (Eventually.of_forall fun k ↦ hx_mem (φ k))
  have hU_ball : (⟨U_lim, hU_mem⟩ : M) ∈ Metric.closedBall (0 : M) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]; change ‖U_lim‖ ≤ 1
    exact (isClosed_le continuous_norm continuous_const).mem_of_tendsto hφ_lim
      (Eventually.of_forall fun k ↦ hx_norm (φ k))
  exact ⟨⟨U_lim, hU_mem⟩, hU_ball, φ, hφ_mono, tendsto_subtype_rng.2 hφ_lim⟩

private lemma norm_traces_shifted_le {t T₁ T : ℝ} [Fact (0 < T₁)] [Fact (0 < T)]
    (ht : 0 ≤ t) (htT : t + T₁ ≤ T) (W : HirotaSatsumaState L β h) :
    let S := (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup
    ‖linearTraceUxRCLM L α β h hcond T₁ (S.realOperator t W)‖ ^ 2 ≤
      ‖linearTraceUxRCLM L α β h hcond T W‖ ^ 2 ∧
    ‖linearTraceZ1RCLM L α β h hcond T₁ (S.realOperator t W)‖ ^ 2 ≤
      ‖linearTraceZ1RCLM L α β h hcond T W‖ ^ 2 ∧
    ‖linearTraceVx0RCLM L α β h hcond T₁ (S.realOperator t W)‖ ^ 2 ≤
      ‖linearTraceVx0RCLM L α β h hcond T W‖ ^ 2 := by
  let hL : 0 < L := Fact.out; let hT₁ : 0 < T₁ := Fact.out
  let S := (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup
  refine (dense_hsGeneratorDomain L α β h).denseRange_val.induction_on W ?_ fun U ↦ ?_
  · have hc : ∀ (tr : (T' : ℝ) → [Fact (0 < T')] →
        HirotaSatsumaState L β h →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo 0 T'))),
        IsClosed {X : HirotaSatsumaState L β h |
          ‖tr T₁ (S.realOperator t X)‖ ^ 2 ≤ ‖tr T X‖ ^ 2} := fun tr ↦
      isClosed_le (((tr T₁).continuous.comp (S.realOperator t).continuous).norm.pow 2)
        ((tr T).continuous.norm.pow 2)
    exact (hc (fun T' _ ↦ linearTraceUxRCLM L α β h hcond T')).inter
      ((hc (fun T' _ ↦ linearTraceZ1RCLM L α β h hcond T')).inter
        (hc (fun T' _ ↦ linearTraceVx0RCLM L α β h hcond T')))
  · let hUt := hsSemigroup_realOperator_mem_domain L α β h hcond U.2 t
    let Ut : hsGeneratorDomain L α β h := ⟨S.realOperator t (U : HirotaSatsumaState L β h), hUt⟩
    have hadd_eq : ∀ s : ℝ, 0 ≤ s → S.realOperator (s + t) (U : HirotaSatsumaState L β h) =
        S.realOperator s (Ut : HirotaSatsumaState L β h) := fun s hs ↦
      S.realOperator_add_apply s t hs ht _
    have hshift_int : ∀ (f : ℝ → ℝ), Continuous f →
        ∫ s in Ioo 0 T₁, (f (s + t)) ^ 2 ≤ ∫ τ in Ioo 0 T, (f τ) ^ 2 := fun f hf ↦ by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT₁.le,
        intervalIntegral.integral_comp_add_right (fun s ↦ (f s) ^ 2) t, zero_add,
        intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
      exact setIntegral_mono_set (integrableOn_Ioo_of_continuous (hf.pow 2))
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall (Ioo_subset_Ioo (by linarith) (by linarith)))
    refine ⟨?_, ?_, ?_⟩
    · change ‖linearTraceUxRCLM L α β h hcond T₁ (Ut : HirotaSatsumaState L β h)‖ ^ 2 ≤
        ‖linearTraceUxRCLM L α β h hcond T (U : HirotaSatsumaState L β h)‖ ^ 2
      rw [linearTraceUxRCLM_apply_coe, linearTraceUxRCLM_apply_coe,
        norm_sq_toLp_Ioo, norm_sq_toLp_Ioo]
      rw [integral_congr_ae (ae_restrict_mem measurableSet_Ioo |>.mono fun s hs ↦ by
        rw [hsLiftU_eq_of_value_eq (hsSemigroup_realOperator_mem_domain L α β h hcond Ut.2 s)
          (uHat := hsLiftU (hsSemigroup_realOperator_mem_domain L α β h hcond U.2 (s + t)))
          ((value_hsLiftU _).trans (congrArg HirotaSatsumaState.u (hadd_eq s hs.1.le)))])]
      exact hshift_int _ (continuous_uxL_orbit hcond U)
    · change ‖linearTraceZ1RCLM L α β h hcond T₁ (Ut : HirotaSatsumaState L β h)‖ ^ 2 ≤
        ‖linearTraceZ1RCLM L α β h hcond T (U : HirotaSatsumaState L β h)‖ ^ 2
      rw [linearTraceZ1RCLM_apply_coe, linearTraceZ1RCLM_apply_coe,
        norm_sq_toLp_Ioo, norm_sq_toLp_Ioo]
      rw [integral_congr_ae (ae_restrict_mem measurableSet_Ioo |>.mono fun s hs ↦ by
        rw [hsLiftZ_eq_of_value_eq (hsSemigroup_realOperator_mem_domain L α β h hcond Ut.2 s)
          (zHat := hsLiftZ (hsSemigroup_realOperator_mem_domain L α β h hcond U.2 (s + t)))
          ((value_hsLiftZ _).trans (congrArg HirotaSatsumaState.z (hadd_eq s hs.1.le)))])]
      exact hshift_int _ (continuous_z1_orbit hcond U)
    · change ‖linearTraceVx0RCLM L α β h hcond T₁ (Ut : HirotaSatsumaState L β h)‖ ^ 2 ≤
        ‖linearTraceVx0RCLM L α β h hcond T (U : HirotaSatsumaState L β h)‖ ^ 2
      rw [linearTraceVx0RCLM_apply_coe, linearTraceVx0RCLM_apply_coe,
        norm_sq_toLp_Ioo, norm_sq_toLp_Ioo]
      rw [integral_congr_ae (ae_restrict_mem measurableSet_Ioo |>.mono fun s hs ↦ by
        rw [hsLiftV_eq_of_value_eq (hsSemigroup_realOperator_mem_domain L α β h hcond Ut.2 s)
          (vHat := hsLiftV (hsSemigroup_realOperator_mem_domain L α β h hcond U.2 (s + t)))
          ((value_hsLiftV _).trans (congrArg HirotaSatsumaState.v (hadd_eq s hs.1.le)))])]
      exact hshift_int _ (continuous_vx0_orbit hcond U)

private lemma zeroTraceSubmodule_antitone {T₁ T₂ : ℝ} [Fact (0 < T₁)] [Fact (0 < T₂)]
    (hT : T₁ ≤ T₂) :
    zeroTraceSubmodule L α β h hcond T₂ ≤ zeroTraceSubmodule L α β h hcond T₁ := by
  intro W hW
  obtain ⟨h1, h2, h3⟩ := (mem_zeroTraceSubmodule_iff L α β h hcond T₂ W).1 hW
  obtain ⟨s1, s2, s3⟩ := norm_traces_shifted_le L α β h hcond (T₁ := T₁) (T := T₂) le_rfl
    (by linarith) W
  rw [(hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator_zero_apply]
    at s1 s2 s3
  have hs1 : ‖linearTraceUxRCLM L α β h hcond T₁ W‖ ^ 2 ≤ 0 := by
    rw [h1, norm_zero, zero_pow two_ne_zero] at s1; exact s1
  have hs2 : ‖linearTraceZ1RCLM L α β h hcond T₁ W‖ ^ 2 ≤ 0 := by
    rw [h2, norm_zero, zero_pow two_ne_zero] at s2; exact s2
  have hs3 : ‖linearTraceVx0RCLM L α β h hcond T₁ W‖ ^ 2 ≤ 0 := by
    rw [h3, norm_zero, zero_pow two_ne_zero] at s3; exact s3
  exact (mem_zeroTraceSubmodule_iff L α β h hcond T₁ W).2
    ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hs1 (sq_nonneg _))),
     norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hs2 (sq_nonneg _))),
     norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hs3 (sq_nonneg _)))⟩

private lemma realOperator_mem_zeroTraceSubmodule_sub {t T : ℝ} [Fact (0 < T)]
    (ht0 : 0 ≤ t) (_htT : t < T) {W : HirotaSatsumaState L β h}
    (hW : W ∈ zeroTraceSubmodule L α β h hcond T) (hTt : Fact (0 < T - t)) :
    (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator t W ∈
      zeroTraceSubmodule L α β h hcond (T - t) := by
  obtain ⟨h1, h2, h3⟩ := (mem_zeroTraceSubmodule_iff L α β h hcond T W).1 hW
  obtain ⟨s1, s2, s3⟩ := norm_traces_shifted_le L α β h hcond (T₁ := T - t) ht0 (by linarith) W
  rw [h1, norm_zero, zero_pow two_ne_zero] at s1
  rw [h2, norm_zero, zero_pow two_ne_zero] at s2
  rw [h3, norm_zero, zero_pow two_ne_zero] at s3
  exact (mem_zeroTraceSubmodule_iff L α β h hcond (T - t) _).2
    ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm s1 (sq_nonneg _))),
     norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm s2 (sq_nonneg _))),
     norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm s3 (sq_nonneg _)))⟩

private lemma trace_eq_zero_of_eq_zero_on_sub {T : ℝ} [Fact (0 < T)] {r₁ : ℝ}
    (hr₁ : 0 < r₁) (hr₁T : r₁ < T) (W : HirotaSatsumaState L β h)
    (hsub : ∀ r : ℝ, 0 < r → r ≤ r₁ → ∀ (_hTr : Fact (0 < T - r)),
      W ∈ zeroTraceSubmodule L α β h hcond (T - r)) :
    W ∈ zeroTraceSubmodule L α β h hcond T := by
  let hT : 0 < T := Fact.out
  let C_tr : ℝ := Real.sqrt (1 / (2 * dissipationConst α β))
  have hKpos : 0 < dissipationConst α β := dissipationConst_pos Fact.out hcond
  have hvanish : ∀ (tr : (T' : ℝ) → [Fact (0 < T')] →
      HirotaSatsumaState L β h →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo 0 T')))
      (fDom : hsGeneratorDomain L α β h → ℝ → ℝ),
      (∀ U : hsGeneratorDomain L α β h, Continuous (fDom U)) →
      (∀ (T' : ℝ) [Fact (0 < T')] (U : hsGeneratorDomain L α β h),
        ‖tr T' (U : HirotaSatsumaState L β h)‖ ^ 2 = ∫ s in Ioo 0 T', (fDom U s) ^ 2) →
      (∀ (T' : ℝ) [Fact (0 < T')] (X : HirotaSatsumaState L β h), ‖tr T' X‖ ≤ C_tr * ‖X‖) →
      (∀ r : ℝ, 0 < r → r ≤ r₁ → ∀ (hTr : Fact (0 < T - r)), tr (T - r) W = 0) →
      tr T W = 0 := by
    intro tr fDom hfCont htrSq htrBdd hW0
    refine norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _))
    rw [zero_add]
    obtain ⟨U, hUW⟩ := Metric.denseRange_iff.1 (dense_hsGeneratorDomain L α β h).denseRange_val
      W (ε / (4 * (C_tr + 1))) (div_pos hε (by positivity))
    obtain ⟨MU, hMU⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
      ((hfCont U).pow 2).continuousOn
    let M₀ : ℝ := max MU 0
    have hM₀ : 0 ≤ M₀ := le_max_right _ _
    let r : ℝ := min r₁ ((ε / 2) ^ 2 / (M₀ + 1))
    have hr_pos : 0 < r := lt_min hr₁ (div_pos (sq_pos_of_pos (half_pos hε)) (by positivity))
    have hr_le : r ≤ r₁ := min_le_left _ _
    have hr_lt_T : r < T := lt_of_le_of_lt hr_le hr₁T
    have hTr : Fact (0 < T - r) := ⟨by linarith⟩
    have hU_split : ‖tr T (U : HirotaSatsumaState L β h)‖ ^ 2 =
        ‖tr (T - r) (U : HirotaSatsumaState L β h)‖ ^ 2 +
          ∫ s in Ioo (T - r) T, (fDom U s) ^ 2 := by
      rw [htrSq T U, htrSq (T - r) U, ← integral_Ioc_eq_integral_Ioo,
        ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hT.le,
        ← intervalIntegral.integral_of_le (by linarith : 0 ≤ T - r),
        ← intervalIntegral.integral_of_le (by linarith : T - r ≤ T)]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (((hfCont U).pow 2).intervalIntegrable 0 (T - r))
        (((hfCont U).pow 2).intervalIntegrable (T - r) T)).symm
    have htail : ∫ s in Ioo (T - r) T, (fDom U s) ^ 2 ≤ (ε / 2) ^ 2 := by
      calc ∫ s in Ioo (T - r) T, (fDom U s) ^ 2
          ≤ ∫ _ in Ioo (T - r) T, M₀ := by
            refine setIntegral_mono_on (integrableOn_Ioo_of_continuous ((hfCont U).pow 2))
              (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo fun s hs ↦ ?_
            have hle := hMU s ⟨by linarith [hs.1], hs.2.le⟩
            simp only [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)] at hle
            exact hle.trans (le_max_left _ _)
        _ = r * M₀ := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
              ENNReal.toReal_ofReal (by linarith), show T - (T - r) = r by ring]
        _ ≤ ((ε / 2) ^ 2 / (M₀ + 1)) * (M₀ + 1) :=
            mul_le_mul (min_le_right _ _) (by linarith) hM₀ (by positivity)
        _ = (ε / 2) ^ 2 := div_mul_cancel₀ _ (by positivity)
    have hhead : ‖tr (T - r) (U : HirotaSatsumaState L β h)‖ ≤
        C_tr * dist (U : HirotaSatsumaState L β h) W := by
      have heq : tr (T - r) (U : HirotaSatsumaState L β h) =
          tr (T - r) ((U : HirotaSatsumaState L β h) - W) := by
        rw [map_sub, hW0 r hr_pos hr_le hTr, sub_zero]
      rw [heq, dist_eq_norm]; exact htrBdd (T - r) _
    have hU_le : ‖tr T (U : HirotaSatsumaState L β h)‖ ≤
        C_tr * dist (U : HirotaSatsumaState L β h) W + ε / 2 := by
      have hsq : ‖tr T (U : HirotaSatsumaState L β h)‖ ^ 2 ≤
          (C_tr * dist (U : HirotaSatsumaState L β h) W + ε / 2) ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) hhead 2
        nlinarith [norm_nonneg (tr (T - r) (U : HirotaSatsumaState L β h)),
          mul_nonneg (show 0 ≤ C_tr by positivity)
            (dist_nonneg (x := (U : HirotaSatsumaState L β h)) (y := W)), half_pos hε]
      exact le_of_sq_le_sq hsq (by positivity)
    have hdiff : ‖tr T W - tr T (U : HirotaSatsumaState L β h)‖ ≤
        C_tr * dist (U : HirotaSatsumaState L β h) W := by
      rw [← map_sub, dist_eq_norm, norm_sub_rev]; exact htrBdd T _
    have hUW' : dist (U : HirotaSatsumaState L β h) W < ε / (4 * (C_tr + 1)) := by rwa [dist_comm]
    have hC_lt : 2 * C_tr * dist (U : HirotaSatsumaState L β h) W < ε / 2 := by
      calc 2 * C_tr * dist (U : HirotaSatsumaState L β h) W
          ≤ 2 * (C_tr + 1) * dist (U : HirotaSatsumaState L β h) W := by gcongr; linarith
        _ < 2 * (C_tr + 1) * (ε / (4 * (C_tr + 1))) := by gcongr
        _ = ε / 2 := by field_simp [show (C_tr + 1 : ℝ) ≠ 0 by positivity]; ring
    have htri : ‖tr T W‖ ≤ ‖tr T W - tr T (U : HirotaSatsumaState L β h)‖ +
        ‖tr T (U : HirotaSatsumaState L β h)‖ := by
      simpa only [sub_add_cancel] using
        norm_add_le (tr T W - tr T (U : HirotaSatsumaState L β h))
          (tr T (U : HirotaSatsumaState L β h))
    linarith [htri, hdiff, hU_le, hC_lt]
  have hbdd_all : ∀ (T' : ℝ) [Fact (0 < T')] (X : HirotaSatsumaState L β h),
      ‖linearTraceUxRCLM L α β h hcond T' X‖ ≤ C_tr * ‖X‖ ∧
      ‖linearTraceZ1RCLM L α β h hcond T' X‖ ≤ C_tr * ‖X‖ ∧
      ‖linearTraceVx0RCLM L α β h hcond T' X‖ ≤ C_tr * ‖X‖ := fun T' _ X ↦ by
    have hsum := norm_sq_linearTraces_le L α β h hcond T' X
    have hCsq : C_tr ^ 2 = 1 / (2 * dissipationConst α β) :=
      Real.sq_sqrt (div_nonneg zero_le_one (mul_nonneg zero_le_two hKpos.le))
    refine ⟨?_, ?_, ?_⟩ <;>
    · refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      rw [mul_pow, hCsq]
      linarith [sq_nonneg ‖linearTraceUxRCLM L α β h hcond T' X‖,
        sq_nonneg ‖linearTraceZ1RCLM L α β h hcond T' X‖,
        sq_nonneg ‖linearTraceVx0RCLM L α β h hcond T' X‖]
  refine (mem_zeroTraceSubmodule_iff L α β h hcond T W).2 ⟨?_, ?_, ?_⟩
  · exact hvanish (fun T' _ ↦ linearTraceUxRCLM L α β h hcond T') _ (continuous_uxL_orbit hcond)
      (fun T' _ U ↦ by rw [linearTraceUxRCLM_apply_coe, norm_sq_toLp_Ioo])
      (fun T' _ X ↦ (hbdd_all T' X).1)
      fun r hr hrle hTr ↦ ((mem_zeroTraceSubmodule_iff L α β h hcond (T - r) W).1
        (hsub r hr hrle hTr)).1
  · exact hvanish (fun T' _ ↦ linearTraceZ1RCLM L α β h hcond T') _ (continuous_z1_orbit hcond)
      (fun T' _ U ↦ by rw [linearTraceZ1RCLM_apply_coe, norm_sq_toLp_Ioo])
      (fun T' _ X ↦ (hbdd_all T' X).2.1)
      fun r hr hrle hTr ↦ ((mem_zeroTraceSubmodule_iff L α β h hcond (T - r) W).1
        (hsub r hr hrle hTr)).2.1
  · exact hvanish (fun T' _ ↦ linearTraceVx0RCLM L α β h hcond T') _ (continuous_vx0_orbit hcond)
      (fun T' _ U ↦ by rw [linearTraceVx0RCLM_apply_coe, norm_sq_toLp_Ioo])
      (fun T' _ X ↦ (hbdd_all T' X).2.2)
      fun r hr hrle hTr ↦ ((mem_zeroTraceSubmodule_iff L α β h hcond (T - r) W).1
        (hsub r hr hrle hTr)).2.2

private lemma exists_stabilized_radius {T : ℝ} [Fact (0 < T)] (hhT : h < T) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ ≤ (T - h) / 2 ∧
      ∀ r : ℝ, 0 < r → r ≤ r₁ → ∀ (_hTr : Fact (0 < T - r)),
        zeroTraceSubmodule L α β h hcond (T - r) = zeroTraceSubmodule L α β h hcond T := by
  let hh : 0 < h := Fact.out
  let T₀ : ℝ := (T + h) / 2
  have hT₀_gt : h < T₀ := by dsimp only [T₀]; linarith
  have : Fact (0 < T₀) := ⟨lt_trans hh hT₀_gt⟩
  have : FiniteDimensional ℝ (zeroTraceSubmodule L α β h hcond T₀) :=
    finiteDimensional_zeroTraceSubmodule L α β h hcond T₀ hT₀_gt
  let S_ranks : Set ℕ := {d | ∃ r : ℝ, ∃ (_ : 0 < r) (_ : r ≤ (T - h) / 2)
    (_ : Fact (0 < T - r)),
    Module.finrank ℝ (zeroTraceSubmodule L α β h hcond (T - r)) = d}
  have hr₀_pos : 0 < (T - h) / 2 := by linarith
  have hTr₀ : Fact (0 < T - (T - h) / 2) := ⟨by linarith⟩
  have hS_ne : S_ranks.Nonempty := ⟨_, (T - h) / 2, hr₀_pos, le_rfl, hTr₀, rfl⟩
  let d_min : ℕ := WellFounded.min Nat.lt_wfRel.wf S_ranks hS_ne
  obtain ⟨r₁, hr₁_pos, hr₁_le, _hTr₁, hr₁_rank⟩ :=
    WellFounded.min_mem Nat.lt_wfRel.wf S_ranks hS_ne
  have hr₁_lt_T : r₁ < T := by linarith
  have hsub_le_T₀ : zeroTraceSubmodule L α β h hcond (T - r₁) ≤
      zeroTraceSubmodule L α β h hcond T₀ :=
    zeroTraceSubmodule_antitone L α β h hcond (by dsimp only [T₀]; linarith)
  have : FiniteDimensional ℝ (zeroTraceSubmodule L α β h hcond (T - r₁)) :=
    Submodule.finiteDimensional_of_le hsub_le_T₀
  have hconst_r₁ : ∀ r : ℝ, 0 < r → r ≤ r₁ → ∀ (hTr : Fact (0 < T - r)),
      zeroTraceSubmodule L α β h hcond (T - r) = zeroTraceSubmodule L α β h hcond (T - r₁) := by
    intro r hr hrle hTr
    have hle_sub : zeroTraceSubmodule L α β h hcond (T - r) ≤
        zeroTraceSubmodule L α β h hcond (T - r₁) :=
      zeroTraceSubmodule_antitone L α β h hcond (by linarith)
    have hrank_le : Module.finrank ℝ (zeroTraceSubmodule L α β h hcond (T - r)) ≤ d_min :=
      (Submodule.finrank_mono hle_sub).trans_eq hr₁_rank
    have hmem_S : Module.finrank ℝ (zeroTraceSubmodule L α β h hcond (T - r)) ∈ S_ranks :=
      ⟨r, hr, le_trans hrle hr₁_le, hTr, rfl⟩
    have hnot_lt : ¬ Module.finrank ℝ (zeroTraceSubmodule L α β h hcond (T - r)) < d_min :=
      WellFounded.not_lt_min Nat.lt_wfRel.wf S_ranks hmem_S
    exact Submodule.eq_of_le_of_finrank_eq hle_sub ((le_antisymm hrank_le (not_lt.1 hnot_lt)).trans
      hr₁_rank.symm)
  have heq_T : zeroTraceSubmodule L α β h hcond (T - r₁) = zeroTraceSubmodule L α β h hcond T := by
    refine le_antisymm ?_ (zeroTraceSubmodule_antitone L α β h hcond (by linarith))
    intro W hW
    refine trace_eq_zero_of_eq_zero_on_sub L α β h hcond hr₁_pos hr₁_lt_T W
      fun r hr hrle _hTr ↦ ?_
    rw [hconst_r₁ r hr hrle _hTr]; exact hW
  exact ⟨r₁, hr₁_pos, hr₁_le, fun r hr hrle hTr ↦ (hconst_r₁ r hr hrle hTr).trans heq_T⟩

private lemma zeroTraceSubmodule_invariant {T : ℝ} [Fact (0 < T)] (hhT : h < T) :
    ∀ t : ℝ, 0 ≤ t → ∀ W ∈ zeroTraceSubmodule L α β h hcond T,
      (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup.realOperator t W ∈
        zeroTraceSubmodule L α β h hcond T := by
  let S := (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup
  obtain ⟨r₁, hr₁_pos, hr₁_le, hstab⟩ := exists_stabilized_radius L α β h hcond hhT
  have hstep : ∀ s : ℝ, 0 ≤ s → s ≤ r₁ → ∀ W ∈ zeroTraceSubmodule L α β h hcond T,
      S.realOperator s W ∈ zeroTraceSubmodule L α β h hcond T := by
    intro s hs0 hs1 W hW
    rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · rwa [S.realOperator_zero_apply]
    · have hsT : s < T := by linarith [Fact.out (p := 0 < h)]
      have hTs : Fact (0 < T - s) := ⟨sub_pos.2 hsT⟩
      have hmem := realOperator_mem_zeroTraceSubmodule_sub L α β h hcond hs0 hsT hW hTs
      rwa [hstab s hs_pos hs1 hTs] at hmem
  have hind : ∀ k : ℕ, ∀ t : ℝ, 0 ≤ t → t ≤ (k : ℝ) * r₁ →
      ∀ W ∈ zeroTraceSubmodule L α β h hcond T,
        S.realOperator t W ∈ zeroTraceSubmodule L α β h hcond T := by
    intro k; induction k with
    | zero =>
        intro t ht0 ht_le W hW
        simp only [Nat.cast_zero, zero_mul] at ht_le
        have ht0' : t = 0 := le_antisymm ht_le ht0; subst ht0'
        rwa [S.realOperator_zero_apply]
    | succ k ih =>
        intro t ht0 ht_le W hW
        rcases le_or_gt t ((k : ℝ) * r₁) with hle | hgt
        · exact ih t ht0 hle W hW
        · let s := t - (k : ℝ) * r₁
          have hs0 : 0 ≤ s := sub_nonneg.2 hgt.le
          have hs1 : s ≤ r₁ := by push_cast at ht_le; dsimp only [s]; linarith
          have hk0 : 0 ≤ (k : ℝ) * r₁ := mul_nonneg (Nat.cast_nonneg k) hr₁_pos.le
          have heq_t : t = s + (k : ℝ) * r₁ := by dsimp only [s]; ring
          rw [heq_t, S.realOperator_add_apply s ((k : ℝ) * r₁) hs0 hk0]
          exact hstep s hs0 hs1 _ (ih ((k : ℝ) * r₁) hk0 le_rfl W hW)
  intro t ht0 W hW; obtain ⟨k, hk⟩ := exists_nat_gt (t / r₁)
  exact hind k t ht0 ((div_lt_iff₀ hr₁_pos).1 hk |>.le) W hW

private lemma boundary_traces_zero_of_mem_domain_of_mem_zeroTraceSubmodule
    {T : ℝ} [Fact (0 < T)] (U : hsGeneratorDomain L α β h)
    (hU : (U : HirotaSatsumaState L β h) ∈ zeroTraceSubmodule L α β h hcond T) :
    let hL : 0 < L := Fact.out
    derivRepH3L hL (hsLiftU U.2) ⟨L, right_mem_Icc.2 hL.le⟩ = 0 ∧
    W1p.intervalRepresentativeL zero_lt_one (hsLiftZ U.2) ⟨1, right_mem_Icc.2 zero_le_one⟩ = 0 ∧
    derivRepH3L hL (hsLiftV U.2) ⟨0, left_mem_Icc.2 hL.le⟩ = 0 := by
  let hL : 0 < L := Fact.out; let hT : 0 < T := Fact.out
  let S := (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup
  obtain ⟨h1, h2, h3⟩ := (mem_zeroTraceSubmodule_iff L α β h hcond T _).1 hU
  have heval0 : ∀ (f : ℝ → ℝ), Continuous f → (f =ᵐ[volume.restrict (Ioo 0 T)] 0) → f 0 = 0 := by
    intro f hf hae
    have hIoo : ∀ t ∈ Ioo 0 T, f t = 0 := fun t ht ↦ by
      by_contra hne
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.1 (hf.continuousAt (x := t))
        (‖f t‖ / 2) (half_pos (norm_pos_iff.2 hne))
      let a' := max 0 (t - δ / 2); let b' := min T (t + δ / 2)
      have hab' : a' < b' := lt_min (max_lt hT (by linarith [ht.2]))
        (max_lt (by linarith [ht.1]) (by linarith [ht.1]))
      have hsub : Ioo a' b' ⊆ Ioo 0 T := fun s hs ↦
        ⟨lt_of_le_of_lt (le_max_left _ _) hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
      have hpos_meas : volume (Ioo a' b') ≠ 0 := by
        rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.2 (sub_pos.2 hab')).ne'
      have hex : ∃ s ∈ Ioo a' b', f s = 0 := by
        have h_ae_sub : ∀ᵐ s ∂volume, s ∈ Ioo a' b' → f s = 0 :=
          ((ae_restrict_iff' measurableSet_Ioo).1 hae).mono fun s hs hsm ↦ hs (hsub hsm)
        by_contra hall; push Not at hall
        have hsub_null : Ioo a' b' ⊆ {s : ℝ | ¬ (s ∈ Ioo a' b' → f s = 0)} :=
          fun s hs (himp : s ∈ Ioo a' b' → f s = 0) ↦ hall s hs (himp hs)
        exact hpos_meas (measure_mono_null hsub_null (ae_iff.1 h_ae_sub))
      obtain ⟨s, hs, hfs0⟩ := hex
      have hs_dist : dist s t < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [lt_of_le_of_lt (le_max_right _ _) hs.1],
          by linarith [lt_of_lt_of_le hs.2 (min_le_right _ _)]⟩
      have hdist_f := hδ hs_dist; rw [hfs0, dist_zero_left] at hdist_f
      linarith [norm_pos_iff.2 hne]
    have : (nhdsWithin (0 : ℝ) (Ioo 0 T)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo hT.ne]; exact left_mem_Icc.2 hT.le)
    exact tendsto_nhds_unique (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (eventuallyEq_nhdsWithin_of_eqOn fun t ht ↦ (hIoo t ht).symm))
  have hae_of_toLp : ∀ {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Ioo 0 T))),
      hf.toLp f = 0 → f =ᵐ[volume.restrict (Ioo 0 T)] 0 := fun hf h0 ↦ by
    have hcoe := hf.coeFn_toLp; rw [h0] at hcoe
    exact hcoe.symm.trans (Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 T)))
  refine ⟨?_, ?_, ?_⟩
  · rw [linearTraceUxRCLM_apply_coe] at h1
    have h0 := heval0 _ (continuous_uxL_orbit hcond U) (hae_of_toLp _ h1)
    have hl := hsLiftU_eq_of_value_eq (hsSemigroup_realOperator_mem_domain L α β h hcond U.2 0)
      (uHat := hsLiftU U.2)
      ((value_hsLiftU U.2).trans (congrArg HirotaSatsumaState.u
        (S.realOperator_zero_apply (U : HirotaSatsumaState L β h)).symm))
    rwa [hl] at h0
  · rw [linearTraceZ1RCLM_apply_coe] at h2
    have h0 := heval0 _ (continuous_z1_orbit hcond U) (hae_of_toLp _ h2)
    have hl := hsLiftZ_eq_of_value_eq (hsSemigroup_realOperator_mem_domain L α β h hcond U.2 0)
      (zHat := hsLiftZ U.2)
      ((value_hsLiftZ U.2).trans (congrArg HirotaSatsumaState.z
        (S.realOperator_zero_apply (U : HirotaSatsumaState L β h)).symm))
    rwa [hl] at h0
  · rw [linearTraceVx0RCLM_apply_coe] at h3
    have h0 := heval0 _ (continuous_vx0_orbit hcond U) (hae_of_toLp _ h3)
    have hl := hsLiftV_eq_of_value_eq (hsSemigroup_realOperator_mem_domain L α β h hcond U.2 0)
      (vHat := hsLiftV U.2)
      ((value_hsLiftV U.2).trans (congrArg HirotaSatsumaState.v
        (S.realOperator_zero_apply (U : HirotaSatsumaState L β h)).symm))
    rwa [hl] at h0

private lemma eq_zero_of_delay_complex_eigenpair (σ τ : ℝ)
    {z₁ z₂ : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2}
    (hz1_0 : W1p.intervalRepresentativeL zero_lt_one z₁ ⟨0, left_mem_Icc.2 zero_le_one⟩ = 0)
    (hz2_0 : W1p.intervalRepresentativeL zero_lt_one z₂ ⟨0, left_mem_Icc.2 zero_le_one⟩ = 0)
    (heq1 : -(1 / h) • W1p.gradient z₁ = σ • W1p.value z₁ - τ • W1p.value z₂)
    (heq2 : -(1 / h) • W1p.gradient z₂ = τ • W1p.value z₁ + σ • W1p.value z₂) :
    W1p.value z₁ = 0 ∧ W1p.value z₂ = 0 := by
  let hh : 0 < h := Fact.out
  set w₁ : ℝ → ℝ := fun ρ ↦
    W1p.intervalRepresentativeL zero_lt_one z₁ (projIcc 0 1 zero_le_one ρ)
  set w₂ : ℝ → ℝ := fun ρ ↦
    W1p.intervalRepresentativeL zero_lt_one z₂ (projIcc 0 1 zero_le_one ρ)
  have hw₁_ac := W1p.absolutelyContinuousOnInterval_intervalRepresentativeL zero_lt_one z₁
  have hw₂_ac := W1p.absolutelyContinuousOnInterval_intervalRepresentativeL zero_lt_one z₂
  let Φ : ℝ → ℝ := fun ρ ↦ Real.exp (2 * σ * h * ρ) * (w₁ ρ ^ 2 + w₂ ρ ^ 2)
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ 0 1 := by
    let P : ℝ × (ℝ × ℝ) → ℝ := fun p ↦ Real.exp (2 * σ * h * p.1) * (p.2.1 ^ 2 + p.2.2 ^ 2)
    have hP : ContDiff ℝ 1 P := by dsimp only [P]; fun_prop
    exact (AbsolutelyContinuousOnInterval.comp_of_contDiffAt
      ((LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval).prodMk
        (hw₁_ac.prodMk hw₂_ac)) fun _ _ ↦ hP.contDiffAt)
  have hgrad1_ae : (W1p.gradient z₁ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun ρ ↦ -h * (σ * w₁ ρ - τ * w₂ ρ) := by
    filter_upwards [Lp.coeFn_smul (-(1 / h)) (W1p.gradient z₁),
      Lp.coeFn_sub (σ • W1p.value z₁) (τ • W1p.value z₂),
      Lp.coeFn_smul σ (W1p.value z₁), Lp.coeFn_smul τ (W1p.value z₂),
      W1p.value_ae_eq_intervalRepresentativeL zero_lt_one z₁,
      W1p.value_ae_eq_intervalRepresentativeL zero_lt_one z₂] with ρ hsm hsub hσ hτ hv1 hv2
    have hpt : (-(1 / h) • W1p.gradient z₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) ρ =
        (σ • W1p.value z₁ - τ • W1p.value z₂ :
          Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) ρ := by rw [heq1]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hsm hsub hσ hτ
    have hlin : -(1 / h) * W1p.gradient z₁ ρ = σ * w₁ ρ - τ * w₂ ρ := by
      dsimp only [w₁, w₂]; rw [← hv1, ← hv2, ← hσ, ← hτ, ← hsub, ← hpt, hsm]
    calc W1p.gradient z₁ ρ = -h * (-(1 / h) * W1p.gradient z₁ ρ) := by field_simp [hh.ne']
      _ = -h * (σ * w₁ ρ - τ * w₂ ρ) := by rw [hlin]
  have hgrad2_ae : (W1p.gradient z₂ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun ρ ↦ -h * (τ * w₁ ρ + σ * w₂ ρ) := by
    filter_upwards [Lp.coeFn_smul (-(1 / h)) (W1p.gradient z₂),
      Lp.coeFn_add (τ • W1p.value z₁) (σ • W1p.value z₂),
      Lp.coeFn_smul τ (W1p.value z₁), Lp.coeFn_smul σ (W1p.value z₂),
      W1p.value_ae_eq_intervalRepresentativeL zero_lt_one z₁,
      W1p.value_ae_eq_intervalRepresentativeL zero_lt_one z₂] with ρ hsm hadd hτ hσ hv1 hv2
    have hpt : (-(1 / h) • W1p.gradient z₂ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) ρ =
        (τ • W1p.value z₁ + σ • W1p.value z₂ :
          Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) ρ := by rw [heq2]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hsm hadd hτ hσ
    have hlin : -(1 / h) * W1p.gradient z₂ ρ = τ * w₁ ρ + σ * w₂ ρ := by
      dsimp only [w₁, w₂]; rw [← hv1, ← hv2, ← hτ, ← hσ, ← hadd, ← hpt, hsm]
    calc W1p.gradient z₂ ρ = -h * (-(1 / h) * W1p.gradient z₂ ρ) := by field_simp [hh.ne']
      _ = -h * (τ * w₁ ρ + σ * w₂ ρ) := by rw [hlin]
  have hΦ_der : ∀ᵐ ρ, ρ ∈ uIoc (0 : ℝ) 1 → HasDerivAt Φ 0 ρ := by
    filter_upwards [W1p.ae_hasDerivAt_intervalRepresentativeL zero_lt_one z₁,
      W1p.ae_hasDerivAt_intervalRepresentativeL zero_lt_one z₂,
      (ae_restrict_iff' measurableSet_Ioo).1 hgrad1_ae,
      (ae_restrict_iff' measurableSet_Ioo).1 hgrad2_ae,
      volume.ae_ne (1 : ℝ)] with ρ hd1 hd2 hg1 hg2 hne1 hmem
    have hρIoo : ρ ∈ Ioo (0 : ℝ) 1 := by
      rw [uIoc_of_le zero_le_one] at hmem; exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hne1⟩
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * σ * h * s))
        (Real.exp (2 * σ * h * ρ) * (2 * σ * h)) ρ := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (2 * σ * h * ρ)).comp ρ
        ((hasDerivAt_id ρ).const_mul (2 * σ * h))
    have hsq1 : HasDerivAt (fun s ↦ w₁ s ^ 2) (2 * w₁ ρ * (-h * (σ * w₁ ρ - τ * w₂ ρ))) ρ := by
      convert (hd1 hmem).pow 2 using 1; rw [hg1 hρIoo]; push_cast; ring
    have hsq2 : HasDerivAt (fun s ↦ w₂ s ^ 2) (2 * w₂ ρ * (-h * (τ * w₁ ρ + σ * w₂ ρ))) ρ := by
      convert (hd2 hmem).pow 2 using 1; rw [hg2 hρIoo]; push_cast; ring
    convert hexp.mul (hsq1.add hsq2) using 1; simp only [Pi.add_apply]; ring
  have hΦ0 : Φ 0 = 0 := by
    have hw10 : w₁ 0 = 0 := by
      dsimp only [w₁]; rw [projIcc_of_mem zero_le_one (left_mem_Icc.2 zero_le_one), hz1_0]
    have hw20 : w₂ 0 = 0 := by
      dsimp only [w₂]; rw [projIcc_of_mem zero_le_one (left_mem_Icc.2 zero_le_one), hz2_0]
    dsimp only [Φ]; rw [hw10, hw20]; ring
  have hw_Ioo : ∀ ρ ∈ Ioo (0 : ℝ) 1, w₁ ρ = 0 ∧ w₂ ρ = 0 := fun ρ hρ ↦ by
    have hsub_ac : AbsolutelyContinuousOnInterval Φ 0 ρ := hΦ_ac.mono <| by
      rw [uIcc_of_le hρ.1.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl hρ.2.le
    have hsub_der : ∀ᵐ s, s ∈ uIoc (0 : ℝ) ρ → HasDerivAt Φ 0 s :=
      hΦ_der.mono fun s hs hmem ↦ by
        rw [uIoc_of_le hρ.1.le] at hmem
        exact hs (by rw [uIoc_of_le zero_le_one]; exact ⟨hmem.1, hmem.2.trans hρ.2.le⟩)
    have hftc := hsub_ac.integral_eq_sub_of_ae_hasDerivAt hsub_der
    rw [intervalIntegral.integral_zero, hΦ0, sub_zero] at hftc
    have hsum0 : w₁ ρ ^ 2 + w₂ ρ ^ 2 = 0 :=
      (mul_eq_zero.mp hftc.symm).resolve_left (Real.exp_pos _).ne'
    exact ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w₁ ρ), sq_nonneg (w₂ ρ)]),
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w₁ ρ), sq_nonneg (w₂ ρ)])⟩
  have hlp0 : ∀ (z : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2),
      (∀ ρ ∈ Ioo (0 : ℝ) 1,
        W1p.intervalRepresentativeL zero_lt_one z (projIcc 0 1 zero_le_one ρ) = 0) →
      W1p.value z = 0 := fun z hz ↦ Lp.ext <| by
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL zero_lt_one z,
      Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)),
      ae_restrict_mem measurableSet_Ioo] with ρ hv hz0 hρ
    rw [hv, hz0, Pi.zero_apply]; exact hz ρ hρ
  exact ⟨hlp0 z₁ fun ρ hρ ↦ (hw_Ioo ρ hρ).1, hlp0 z₂ fun ρ hρ ↦ (hw_Ioo ρ hρ).2⟩

private lemma zeroTraceSubmodule_eq_bot {T : ℝ} [Fact (0 < T)] (hhT : h < T) :
    zeroTraceSubmodule L α β h hcond T = ⊥ := by
  let hL : 0 < L := Fact.out
  let S := (hsSemigroup L α β h hcond).toStronglyContinuousSemigroup
  let M := zeroTraceSubmodule L α β h hcond T
  have : FiniteDimensional ℝ M := finiteDimensional_zeroTraceSubmodule L α β h hcond T hhT
  by_contra hne
  have : Nontrivial M := Submodule.nontrivial_iff_ne_bot.2 hne
  obtain ⟨σ, τ, X, Y, hXY_ne, hgenX, hgenY⟩ :=
    HilbertSemigroups.exists_generator_complex_eigenpair_of_invariant_submodule
      S M (zeroTraceSubmodule_invariant L α β h hcond hhT)
  have hdom : ∀ Z ∈ M, Z ∈ hsGeneratorDomain L α β h := fun Z hZ ↦ by
    rw [← hsSemigroup_domain L α β h hcond]
    exact HilbertSemigroups.submodule_le_domain_of_finiteDimensional
      S M (zeroTraceSubmodule_invariant L α β h hcond hhT) hZ
  have hX_dom := hdom _ X.2; have hY_dom := hdom _ Y.2
  have hhs_eq : ∀ {Z : HirotaSatsumaState L β h} (hZ : Z ∈ hsGeneratorDomain L α β h)
      {W : HirotaSatsumaState L β h},
      S.generator ⟨Z, by rw [S.generator_domain, hsSemigroup_domain L α β h hcond]; exact hZ⟩ = W →
      hsGenerator L α β h ⟨Z, hZ⟩ = W := fun {Z} hZ {W} hEq ↦
    (LinearPMap.congr_fun (hsSemigroup_generator L α β h hcond)
      (by rw [S.generator_domain, hsSemigroup_domain L α β h hcond]; exact hZ) hZ).symm.trans hEq
  have hhsX := hhs_eq hX_dom hgenX; have hhsY := hhs_eq hY_dom hgenY
  obtain ⟨hX_ux, hX_z1, hX_vx0⟩ := boundary_traces_zero_of_mem_domain_of_mem_zeroTraceSubmodule
    L α β h hcond ⟨(X : HirotaSatsumaState L β h), hX_dom⟩ X.2
  obtain ⟨hY_ux, hY_z1, hY_vx0⟩ := boundary_traces_zero_of_mem_domain_of_mem_zeroTraceSubmodule
    L α β h hcond ⟨(Y : HirotaSatsumaState L β h), hY_dom⟩ Y.2
  have hX_z0 : W1p.intervalRepresentativeL zero_lt_one (hsLiftZ hX_dom)
      ⟨0, left_mem_Icc.2 zero_le_one⟩ = 0 := by rw [intervalRepresentativeL_hsLiftZ_left, hX_ux]
  have hY_z0 : W1p.intervalRepresentativeL zero_lt_one (hsLiftZ hY_dom)
      ⟨0, left_mem_Icc.2 zero_le_one⟩ = 0 := by rw [intervalRepresentativeL_hsLiftZ_left, hY_ux]
  obtain ⟨hXz, hYz⟩ := eq_zero_of_delay_complex_eigenpair h σ τ hX_z0 hY_z0
    (by simpa only [hsGenerator_z, HirotaSatsumaState.z_sub, HirotaSatsumaState.z_smul,
      value_hsLiftZ] using congrArg HirotaSatsumaState.z hhsX)
    (by simpa only [hsGenerator_z, HirotaSatsumaState.z_add, HirotaSatsumaState.z_smul,
      value_hsLiftZ] using congrArg HirotaSatsumaState.z hhsY)
  obtain ⟨hu1_0, hu2_0⟩ := IntervalSobolev.eq_zero_of_thirdDeriv_complex_eigenpair_of_four_bc
    hL (by norm_num : (1 / 2 : ℝ) ≠ 0) σ τ
    (firstOrder_hsLiftU_mem_w1p0 hX_dom) (firstOrder_hsLiftU_mem_w1p0 hY_dom)
    (derivRep_hsLiftU_left hX_dom) hX_ux (derivRep_hsLiftU_left hY_dom) hY_ux
    (by simpa only [hsGenerator_u, HirotaSatsumaState.u_sub, HirotaSatsumaState.u_smul,
      value_hsLiftU] using congrArg HirotaSatsumaState.u hhsX)
    (by simpa only [hsGenerator_u, HirotaSatsumaState.u_add, HirotaSatsumaState.u_smul,
      value_hsLiftU] using congrArg HirotaSatsumaState.u hhsY)
  have hX_vxL : derivRepH3L hL (hsLiftV hX_dom) ⟨L, right_mem_Icc.2 hL.le⟩ = 0 := by
    rw [derivRep_hsLiftV_right, hX_ux, hX_z1]; ring
  have hY_vxL : derivRepH3L hL (hsLiftV hY_dom) ⟨L, right_mem_Icc.2 hL.le⟩ = 0 := by
    rw [derivRep_hsLiftV_right, hY_ux, hY_z1]; ring
  obtain ⟨hv1_0, hv2_0⟩ := IntervalSobolev.eq_zero_of_thirdDeriv_complex_eigenpair_of_four_bc
    hL (by norm_num : (-1 : ℝ) ≠ 0) σ τ
    (firstOrder_hsLiftV_mem_w1p0 hX_dom) (firstOrder_hsLiftV_mem_w1p0 hY_dom)
    hX_vx0 hX_vxL hY_vx0 hY_vxL
    (by simpa only [hsGenerator_v, HirotaSatsumaState.v_sub, HirotaSatsumaState.v_smul,
      value_hsLiftV, neg_one_smul] using congrArg HirotaSatsumaState.v hhsX)
    (by simpa only [hsGenerator_v, HirotaSatsumaState.v_add, HirotaSatsumaState.v_smul,
      value_hsLiftV, neg_one_smul] using congrArg HirotaSatsumaState.v hhsY)
  have hX0 : X = 0 := Subtype.ext <| HirotaSatsumaState.ext
    (by rw [← value_hsLiftU hX_dom, hu1_0, ← Wkp.valueL_apply 3, map_zero]; rfl)
    (by rw [← value_hsLiftV hX_dom, hv1_0, ← Wkp.valueL_apply 3, map_zero]; rfl)
    (by rw [← value_hsLiftZ hX_dom, hXz]; rfl)
  have Y0 : Y = 0 := Subtype.ext <| HirotaSatsumaState.ext
    (by rw [← value_hsLiftU hY_dom, hu2_0, ← Wkp.valueL_apply 3, map_zero]; rfl)
    (by rw [← value_hsLiftV hY_dom, hv2_0, ← Wkp.valueL_apply 3, map_zero]; rfl)
    (by rw [← value_hsLiftZ hY_dom, hYz]; rfl)
  exact hXY_ne.elim (fun hneX ↦ hneX hX0) (fun hneY ↦ hneY Y0)

end ZeroTraceUniqueness

/-! ### 4. Linear Observability Inequality (`\eqref{eq:Obs.1}`) -/

section ObservabilityInequality

variable (L α β h : ℝ) [Fact (0 < L)] [Fact (0 < β)] [Fact (0 < h)]
  (hcond : IsAdmissibleGain α β)

/-- **Linear observability inequality (`arXiv:2408.15705v2`, Section 3.2, Proposition `eq:Obs.1`,
`main.tex:713–718`)**: for every observation time $T > h$, there exists $C > 0$ such that for all
initial states $U_0 = (u_0, v_0, z_0) \in H$,
`‖U₀‖ ^ 2 ≤ C * (‖linearTraceUxRCLM L α β h hcond T U₀‖ ^ 2 +`
`‖linearTraceZ1RCLM L α β h hcond T U₀‖ ^ 2 + ‖linearTraceVx0RCLM L α β h hcond T U₀‖ ^ 2)`. -/
theorem linear_observability_inequality (T : ℝ) [Fact (0 < T)] (hhT : h < T) :
    ∃ C > 0, ∀ U₀ : HirotaSatsumaState L β h,
      ‖U₀‖ ^ 2 ≤ C * (‖linearTraceUxRCLM L α β h hcond T U₀‖ ^ 2 +
        ‖linearTraceZ1RCLM L α β h hcond T U₀‖ ^ 2 +
        ‖linearTraceVx0RCLM L α β h hcond T U₀‖ ^ 2) := by
  let trUx := linearTraceUxRCLM L α β h hcond T
  let trZ1 := linearTraceZ1RCLM L α β h hcond T
  let trVx := linearTraceVx0RCLM L α β h hcond T
  by_contra! hnot
  choose W hW using fun n : ℕ ↦ hnot ((n : ℝ) + 1) (by positivity)
  have hW_pos : ∀ n : ℕ, 0 < ‖W n‖ := fun n ↦ by
    have hnn : 0 ≤ ((n : ℝ) + 1) * (‖trUx (W n)‖ ^ 2 + ‖trZ1 (W n)‖ ^ 2 + ‖trVx (W n)‖ ^ 2) :=
      by positivity
    have hsq : 0 < ‖W n‖ ^ 2 := lt_of_le_of_lt hnn (hW n)
    exact norm_pos_iff.2 fun h0 ↦ by
      rw [h0, norm_zero, zero_pow two_ne_zero] at hsq; exact lt_irrefl 0 hsq
  let U₀ : ℕ → HirotaSatsumaState L β h := fun n ↦ (‖W n‖)⁻¹ • W n
  have hU_norm : ∀ n : ℕ, ‖U₀ n‖ = 1 := fun n ↦ by
    dsimp only [U₀]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
      inv_mul_cancel₀ (hW_pos n).ne']
  have htr_sum_lt : ∀ n : ℕ,
      ‖trUx (U₀ n)‖ ^ 2 + ‖trZ1 (U₀ n)‖ ^ 2 + ‖trVx (U₀ n)‖ ^ 2 < 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hscale : ‖trUx (U₀ n)‖ ^ 2 + ‖trZ1 (U₀ n)‖ ^ 2 + ‖trVx (U₀ n)‖ ^ 2 =
        (‖W n‖ ^ 2)⁻¹ * (‖trUx (W n)‖ ^ 2 + ‖trZ1 (W n)‖ ^ 2 + ‖trVx (W n)‖ ^ 2) := by
      dsimp only [U₀]
      simp only [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
        mul_pow, inv_pow]; ring
    rw [hscale, inv_mul_lt_iff₀ (sq_pos_of_pos (hW_pos n)), one_div,
      lt_mul_inv_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    linarith [hW n,
      mul_comm ((n : ℝ) + 1) (‖trUx (W n)‖ ^ 2 + ‖trZ1 (W n)‖ ^ 2 + ‖trVx (W n)‖ ^ 2),
      mul_comm (‖W n‖ ^ 2) ((n : ℝ) + 1)]
  have hcomp_lim : ∀ (tr : HirotaSatsumaState L β h →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo 0 T))),
      (∀ n, ‖tr (U₀ n)‖ ^ 2 ≤ ‖trUx (U₀ n)‖ ^ 2 + ‖trZ1 (U₀ n)‖ ^ 2 + ‖trVx (U₀ n)‖ ^ 2) →
      Tendsto (fun n ↦ ‖tr (U₀ n)‖) atTop (𝓝 0) := fun tr hle ↦ by
    have hsq : Tendsto (fun n ↦ ‖tr (U₀ n)‖ ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ sq_nonneg _)
        fun n ↦ (hle n).trans (htr_sum_lt n).le
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt
  have hux_lim := hcomp_lim trUx fun n ↦ by
    linarith [sq_nonneg ‖trZ1 (U₀ n)‖, sq_nonneg ‖trVx (U₀ n)‖]
  have hz1_lim := hcomp_lim trZ1 fun n ↦ by
    linarith [sq_nonneg ‖trUx (U₀ n)‖, sq_nonneg ‖trVx (U₀ n)‖]
  have hvx_lim := hcomp_lim trVx fun n ↦ by
    linarith [sq_nonneg ‖trUx (U₀ n)‖, sq_nonneg ‖trZ1 (U₀ n)‖]
  obtain ⟨φ, U_lim, hφ_mono, hφ_lim⟩ := exists_subseq_tendsto_of_traces_tendsto_zero
    L α β h hcond hhT U₀ (fun n ↦ (hU_norm n).le) hux_lim hz1_lim hvx_lim
  have hU_lim_norm : ‖U_lim‖ = 1 :=
    tendsto_nhds_unique hφ_lim.norm
      (tendsto_const_nhds.congr fun k ↦ (hU_norm (φ k)).symm)
  have hU_lim_mem : U_lim ∈ zeroTraceSubmodule L α β h hcond T := by
    refine (mem_zeroTraceSubmodule_iff L α β h hcond T U_lim).2 ⟨?_, ?_, ?_⟩
    · exact norm_eq_zero.mp (tendsto_nhds_unique
        ((trUx.continuous.tendsto U_lim).comp hφ_lim).norm (hux_lim.comp hφ_mono.tendsto_atTop))
    · exact norm_eq_zero.mp (tendsto_nhds_unique
        ((trZ1.continuous.tendsto U_lim).comp hφ_lim).norm (hz1_lim.comp hφ_mono.tendsto_atTop))
    · exact norm_eq_zero.mp (tendsto_nhds_unique
        ((trVx.continuous.tendsto U_lim).comp hφ_lim).norm (hvx_lim.comp hφ_mono.tendsto_atTop))
  rw [zeroTraceSubmodule_eq_bot L α β h hcond hhT, Submodule.mem_bot] at hU_lim_mem
  rw [hU_lim_mem, norm_zero] at hU_lim_norm
  exact zero_ne_one hU_lim_norm

end ObservabilityInequality

end Papers.arxiv_2408_15705

end
