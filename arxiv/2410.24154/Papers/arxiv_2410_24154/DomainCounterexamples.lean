/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spyridon Pougkakiotis, Hassaan Hashmi,
   Dionysis Kalogerias, "Data-Driven Learning of Two-Stage Beamformers in Passive IRS-Assisted
   Systems with Inexact Oracles", arXiv:2410.24154 (v1), https://arxiv.org/abs/2410.24154.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Papers.arxiv_2410_24154.ConvergenceAnalysis

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Domain, Tail, and Dimension-Scaling Counterexamples

Constructs four self-contained counterexamples on canonical Euclidean and probability carriers for
Pougkakiotis, Hashmi, and Kalogerias (`arXiv:2410.24154v1`), documenting the boundary,
transverse-derivative, Gaussian-tail, and dimension-scaling phenomena in
`README.md#formalization-notes`:

1. **Boundary non-differentiability (`erratum1_counterexample`)**: on `S = 1, M_U = 1` with
   `Θ = [0, 1]`, unit-ball `W_set`, `F(W, z) = ⟪W, z⟫_ℝ`, and `H(θ, _) = θ_0`,
   `LiteralTwoStageAssumptions` holds, yet at `0 ∈ Θ` the objective `f(θ) = |θ_0|` is not
   differentiable on `ℝ^1` and distinct maximizers yield distinct `compGrad`.
2. **Transverse cross-Lipschitz unboundedness (`erratum2_counterexample`)**: on `S = 2, M_U = 1`
   with `Θ = [0, 1] × {0} ⊂ ℝ^2`, geometric measure `P` on `ℕ`, and `H(θ, n) = 4^{n+1} θ_1`,
   `LiteralTwoStageAssumptions` holds, yet no finite `L_{f,1} > 0` bounds
   `‖∇ f_{W₁}(0) - ∇ f_{W₂}(0)‖` by `L_{f,1} 𝔼[‖W₁ - W₂‖]`.
3. **Unbounded Gaussian tail growth (`erratum3_counterexample`)**: on `S = 1, M_U = 1` with
   `Θ = [0, 1]`, `W_set = {1}`, and `C^2` ramp `H(θ, _) = 1000 max(0, θ_0 - 2)^3` vanishing on
   `(-∞, 2] ⊇ Θ`, `LiteralTwoStageAssumptions` holds with unit moduli on `Θ`, yet at `0 ∈ Θ` both
   `𝔼[‖D_1(0, U; 1)‖^2]` and `‖∇^1 F - ∇ F‖` strictly exceed the nominal bounds.
4. **Quadratic-in-`S` iteration complexity (`erratum4_counterexample`)**: on `f(θ) = 2 θ_0` over
   `Θ_S = closedBall 0 1 ⊂ ℝ^S` (`S ≥ 1`) with exact zero-error oracle on `W_set = {1}`, all
   regularity and gap constants (`B_H = 2, L_{H,0} = 1, L_{H,1} = 0, B_F = 1, ρ = 1, Δ_f = 2,
   diam(Θ_S) ≤ 2, avgExpectedOracleErr = 0`) hold uniformly in `S`, yet under
   `izosgaTunedStepsize` (`C_2 = Θ(S^2)`), no `O(√S ε^{-4})` budget drives
   `𝔼[‖∇ φ^{1/(2ρ)}(θ_{t*})‖]` below `ε = 1 / 2` as `S → ∞`.

All proofs rely solely on standard Lean axioms.

## Main declarations

- `erratum1_Θ`, `erratum1_W_set`, `erratum1_F`, `erratum1_H`,
  `erratum1_literalTwoStageAssumptions`, `erratum1_zero_mem`, `erratum1_not_differentiableAt_zero`,
  `erratum1_compGrad_depend_on_argMax`, `erratum1_counterexample`
- `erratum2_Θ`, `erratum2_P`, `instIsProbabilityMeasureErratum2P`, `erratum2_H`,
  `erratum2_literalTwoStageAssumptions`, `erratum2_zero_mem`, `erratum2_counterexample`
- `erratum3_W_set`, `erratum3_H`, `erratum3_literalTwoStageAssumptions`,
  `erratum3_wirtingerCograd_bound`, `erratum3_sampleCompGrad_sq_gt`,
  `erratum3_zoCompGrad_bias_gt`, `erratum3_counterexample`
- `erratum4_Θ`, `erratum4_U`, `erratum4_W_set`, `erratum4_F`, `erratum4_H`,
  `erratum4_exactOracle`, `erratum4_twoStageAssumptions`, `erratum4_diam_le`, `erratum4_zero_mem`,
  `erratum4_wirtingerCograd_bound`, `erratum4_weakConcave_firstStageObj`, `erratum4_initialGap_le`,
  `erratum4_inexactOracle`, `erratum4_avgExpectedOracleErr_eq_zero`,
  `erratum4_exists_dimension_violation`, `erratum4_not_sqrt_dim_complexity`,
  `erratum4_counterexample`

## Source correspondence

- `iZoSGA_TWC.tex:198-207, 229-237` (`\label{assumption: two-stage problem}`, Theorem 1):
  `erratum1_literalTwoStageAssumptions`,
  `erratum1_not_differentiableAt_zero`, `erratum1_compGrad_depend_on_argMax`,
  `erratum1_counterexample`.
- `iZoSGA_TWC.tex:314-318` (`\label{lemma: auxiliary function properties}`,
  `\eqref{eqn: cross Lipschitz smooth}`, Lemma 2): `erratum2_literalTwoStageAssumptions`,
  `erratum2_counterexample`.
- `iZoSGA_TWC.tex:325-342` (`\label{lemma: bound on sample gradient variance}`,
  `\eqref{eqn: bound on the expected gradient}`, Lemma 3): `erratum3_literalTwoStageAssumptions`,
  `erratum3_sampleCompGrad_sq_gt`, `erratum3_zoCompGrad_bias_gt`, `erratum3_counterexample`.
- `iZoSGA_TWC.tex:450-458, 487-491` (`\label{remark: complexity}`, complexity discussion and
  Section IV rate statement): `erratum4_twoStageAssumptions`, `erratum4_inexactOracle`,
  `erratum4_exists_dimension_violation`, `erratum4_not_sqrt_dim_complexity`,
  `erratum4_counterexample`.

## Formalization Notes

- `README.md#formalization-notes` §1 (Theorem 1 boundary differentiability under
  `LiteralTwoStageAssumptions`):
  `erratum1_counterexample`; resolved by `thm_gradient_firstStageObj_interior` and
  `thm_gradient_firstStageObj`.
- `README.md#formalization-notes` §2 (Lemma 2 cross-Lipschitz auxiliary gradient under
  `LiteralTwoStageAssumptions`):
  `erratum2_counterexample`; resolved by `lemma_auxStageObj_crossLipschitz_interior` and
  `lemma_auxStageObj_crossLipschitz`.
- `README.md#formalization-notes` §3 (Lemma 3 Gaussian second-moment and bias bounds under
  `LiteralTwoStageAssumptions`): `erratum3_counterexample`; resolved by `lemma_bound_sampleGrad`.
- `README.md#formalization-notes` §4 (`O(√S ε^{-4})` vs. `Θ(S^2 ε^{-4})` iteration complexity):
  `erratum4_counterexample` (`C_2 = 4 B_F^2 L_{H,0}^2 (S^2 + 2 S)` yields `Θ(S^2 ε^{-4})`).
-/

public section

namespace Papers.arxiv_2410_24154

open Complex Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped InnerProductSpace RealInnerProductSpace NNReal ENNReal Gradient

/-! ### Shared Coordinate, Norm, and Convexity Helpers -/

section SharedHelpers

private noncomputable def paramCoordCLM {S : ℕ} (s : Fin S) : ParamSpace S →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) s).comp (EuclideanSpace.equiv (Fin S) ℝ).toContinuousLinearMap
private noncomputable def smulVecCLM {N : ℕ} (w : SignalSpace N) : ℂ →L[ℝ] SignalSpace N :=
  ((ContinuousLinearMap.id ℂ ℂ).smulRight w).restrictScalars ℝ
private lemma param1_norm_sq (θ : ParamSpace 1) : ‖θ‖ ^ 2 = (θ 0) ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq]
private lemma signal1_norm_sq (v : SignalSpace 1) : ‖v‖ ^ 2 = ‖v 0‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq]
private lemma signal1_norm (v : SignalSpace 1) : ‖v‖ = ‖v 0‖ := by
  rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_sq (norm_nonneg (v 0)), signal1_norm_sq]
private lemma norm_param_single {S : ℕ} (i : Fin S) (c : ℝ) :
    ‖(EuclideanSpace.single i c : ParamSpace S)‖ = |c| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg c), EuclideanSpace.norm_sq_eq,
    Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp [sq_abs]
private lemma isCompact_param1_interval {a b : ℝ} :
    IsCompact {θ : ParamSpace 1 | a ≤ θ 0 ∧ θ 0 ≤ b} := by
  have heq : {θ : ParamSpace 1 | a ≤ θ 0 ∧ θ 0 ≤ b} =
      (fun t : ℝ ↦ t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) '' Set.Icc a b := by
    ext θ; refine ⟨fun h ↦ ⟨θ 0, h, by ext i; fin_cases i; simp⟩, ?_⟩
    rintro ⟨t, ht, rfl⟩; simpa using ht
  rw [heq]; exact isCompact_Icc.image (continuous_id.smul continuous_const)
private lemma convex_param1_interval {a b : ℝ} :
    Convex ℝ {θ : ParamSpace 1 | a ≤ θ 0 ∧ θ 0 ≤ b} :=
  (convex_Icc a b).linear_preimage (paramCoordCLM 0).toLinearMap
private lemma convexOn_inner_add_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {s : Set E} (hs : Convex ℝ s) (v : E) :
    ConvexOn ℝ s (fun x ↦ ⟪v, x⟫_ℝ + (1 / 2) * ‖x‖ ^ 2) := by
  refine ⟨hs, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, inner_add_right, real_inner_smul_right]
  have hnorm : ‖a • x + b • y‖ ^ 2 =
      a ^ 2 * ‖x‖ ^ 2 + 2 * (a * b) * ⟪x, y⟫_ℝ + b ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
      real_inner_smul_left, real_inner_smul_right]; ring
  have hdiff : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
    rw [hnorm, norm_sub_sq_real, show b = 1 - a by linarith]; ring
  linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ‖x - y‖)]
private lemma wirtingerDeriv_scaled_inner_single0 (c : ℝ) (z : SignalSpace 1) :
    TauCeti.wirtingerDeriv
      (fun w : SignalSpace 1 ↦ ((c * ⟪EuclideanSpace.single 0 1, w⟫_ℝ : ℝ) : ℂ))
      z (EuclideanSpace.single 0 1) = ((c / 2 : ℝ) : ℂ) := by
  let L : SignalSpace 1 →L[ℝ] ℂ := Complex.ofRealCLM.comp ((c : ℝ) • (Complex.reCLM.comp
    (((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 1)).comp
      (EuclideanSpace.equiv (Fin 1) ℂ).toContinuousLinearMap).restrictScalars ℝ)))
  have hfn : (fun w : SignalSpace 1 ↦ ((c * ⟪EuclideanSpace.single 0 1, w⟫_ℝ : ℝ) : ℂ)) = L := by
    ext w; simp [L, PiLp.inner_apply]
  rw [hfn, TauCeti.wirtingerDeriv_apply, L.fderiv]
  have h1 : L (EuclideanSpace.single 0 (1 : ℂ)) = (c : ℂ) := by simp [L]
  have hI : L ((Complex.I : ℂ) • EuclideanSpace.single 0 (1 : ℂ)) = 0 := by simp [L]
  rw [h1, hI]; push_cast; ring
private noncomputable def coordChannelCLM {S : ℕ} (s : Fin S) (c : ℝ) :
    ParamSpace S →L[ℝ] SignalSpace 1 :=
  c • ((smulVecCLM (EuclideanSpace.single 0 (1 : ℂ))).comp
    (Complex.ofRealCLM.comp (paramCoordCLM s)))
private lemma lipschitzWith_zero_fderiv_clm {S : ℕ} (L : ParamSpace S →L[ℝ] SignalSpace 1) :
    LipschitzWith (Real.toNNReal 0) (fderiv ℝ L) := by
  rw [show fderiv ℝ L = fun _ ↦ L from funext fun _ ↦ L.fderiv]; simp
private lemma integral_sum_eq {α ι : Type*} [MeasurableSpace α] {ν : Measure α} (s : Finset ι)
    {g : ι → α → ℝ} (hg : ∀ i ∈ s, Integrable (g i) ν) :
    Integrable (fun a ↦ ∑ i ∈ s, g i a) ν ∧ ∫ a, (∑ i ∈ s, g i a) ∂ν = ∑ i ∈ s, ∫ a, g i a ∂ν := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert j s hj ih =>
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hj_int := hg j (Finset.mem_insert_self j s)
    simp_rw [Finset.sum_insert hj]
    exact ⟨hj_int.add hs_int, by rw [integral_add hj_int hs_int, hs_eq]⟩

end SharedHelpers

/-! ### 1. Boundary Non-Differentiability Counterexample -/

section BoundaryCounterexample

/-- Unit interval `[0, 1]` embedded in `ParamSpace 1`. -/
def erratum1_Θ : Set (ParamSpace 1) := {θ : ParamSpace 1 | 0 ≤ θ 0 ∧ θ 0 ≤ 1}
/-- Unfolding identity for `erratum1_Θ`. -/
theorem erratum1_Θ_def : erratum1_Θ = {θ : ParamSpace 1 | 0 ≤ θ 0 ∧ θ 0 ≤ 1} := by rw [erratum1_Θ]
@[simp] theorem mem_erratum1_Θ_iff {θ : ParamSpace 1} :
    θ ∈ erratum1_Θ ↔ 0 ≤ θ 0 ∧ θ 0 ≤ 1 := by rw [erratum1_Θ_def]; rfl
/-- Closed unit ball in `SignalSpace 1`. -/
noncomputable def erratum1_W_set : Set (SignalSpace 1) := Metric.closedBall 0 1
/-- Unfolding identity for `erratum1_W_set`. -/
theorem erratum1_W_set_def : erratum1_W_set = Metric.closedBall (0 : SignalSpace 1) 1 := by
  rw [erratum1_W_set]
/-- Real inner-product utility `F(W, z) = ⟪W, z⟫_ℝ` on `SignalSpace 1`. -/
noncomputable def erratum1_F (W z : SignalSpace 1) : ℝ := ⟪W, z⟫_ℝ
/-- Unfolding identity for `erratum1_F`. -/
theorem erratum1_F_def : erratum1_F = fun W z : SignalSpace 1 ↦ ⟪W, z⟫_ℝ := by
  ext W z; rw [erratum1_F]
@[simp] theorem erratum1_F_apply (W z : SignalSpace 1) : erratum1_F W z = ⟪W, z⟫_ℝ := by
  rw [erratum1_F]
/-- Real-embedded linear channel `H(θ, _) = (θ 0 : ℂ)` on `ParamSpace 1`. -/
noncomputable def erratum1_H (θ : ParamSpace 1) (_ : Unit) : SignalSpace 1 :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ (θ 0 : ℂ)
/-- Unfolding identity for `erratum1_H`. -/
theorem erratum1_H_def :
    erratum1_H = fun (θ : ParamSpace 1) (_ : Unit) ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (θ 0 : ℂ) := by
  ext θ u i; rw [erratum1_H]
@[simp] theorem erratum1_H_apply (θ : ParamSpace 1) (u : Unit) (k : Fin 1) :
    erratum1_H θ u k = (θ 0 : ℂ) := by rw [erratum1_H]

private lemma erratum1_H_eq_CLM (θ : ParamSpace 1) :
    erratum1_H θ () = coordChannelCLM (0 : Fin 1) 1 θ := by
  ext i; fin_cases i; simp [coordChannelCLM, smulVecCLM, paramCoordCLM]
private lemma erratum1_H_norm (θ : ParamSpace 1) : ‖erratum1_H θ ()‖ = ‖θ‖ := by
  rw [signal1_norm, ← Real.sqrt_sq (norm_nonneg θ), param1_norm_sq, Real.sqrt_sq_eq_abs]; simp
private lemma erratum1_secondStageVal_eq (θ : ParamSpace 1) :
    secondStageVal erratum1_F erratum1_W_set erratum1_H θ () = |θ 0| := by
  rw [secondStageVal_def]
  have hle : ∀ W ∈ erratum1_W_set, erratum1_F W (erratum1_H θ ()) ≤ |θ 0| := fun W hW ↦ by
    have hWn : ‖W‖ ≤ 1 := by simpa [erratum1_W_set_def, Metric.mem_closedBall] using hW
    calc ⟪W, erratum1_H θ ()⟫_ℝ ≤ ‖W‖ * ‖erratum1_H θ ()‖ := real_inner_le_norm _ _
      _ ≤ 1 * ‖erratum1_H θ ()‖ := mul_le_mul_of_nonneg_right hWn (norm_nonneg _)
      _ = |θ 0| := by
          rw [one_mul, erratum1_H_norm, ← Real.sqrt_sq (norm_nonneg θ), param1_norm_sq,
            Real.sqrt_sq_eq_abs]
  let Wstar : SignalSpace 1 :=
    if 0 ≤ θ 0 then EuclideanSpace.single 0 1 else EuclideanSpace.single 0 (-1)
  have hWs_mem : Wstar ∈ erratum1_W_set := by
    dsimp [Wstar]; split_ifs <;> simp [erratum1_W_set_def, Metric.mem_closedBall]
  have hWs_val : erratum1_F Wstar (erratum1_H θ ()) = |θ 0| := by
    dsimp [Wstar]; split_ifs with h0
    · rw [abs_of_nonneg h0]; simp [PiLp.inner_apply]
    · push Not at h0; rw [abs_of_neg h0]; simp [PiLp.inner_apply]
  exact le_antisymm
    (csSup_le ⟨_, Set.mem_image_of_mem _ hWs_mem⟩ (Set.forall_mem_image.2 hle))
    (hWs_val ▸ le_csSup ⟨|θ 0|, Set.forall_mem_image.2 hle⟩ (Set.mem_image_of_mem _ hWs_mem))
private lemma contDiff_erratum1_F : ContDiff ℝ 2 (Function.uncurry erratum1_F) :=
  (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := SignalSpace 1)).contDiff

/-- Domain-restricted two-stage regularity holds on `erratum1_Θ = [0, 1]` for the inner-product
utility `erratum1_F`, closed unit ball `erratum1_W_set`, and linear channel `erratum1_H`. -/
theorem erratum1_literalTwoStageAssumptions :
    LiteralTwoStageAssumptions erratum1_F erratum1_W_set erratum1_Θ erratum1_H
      (Measure.dirac ()) id 1 1 0 (fun _ ↦ 1) :=
  { hF_contDiff := contDiff_erratum1_F, hΘ_nonempty := ⟨0, by simp⟩
    hΘ_compact := by rw [erratum1_Θ_def]; exact isCompact_param1_interval
    hΘ_convex := by rw [erratum1_Θ_def]; exact convex_param1_interval
    hW_nonempty := by rw [erratum1_W_set_def]; exact Metric.nonempty_closedBall.2 zero_le_one
    hW_compact := by rw [erratum1_W_set_def]; exact isCompact_closedBall 0 1
    hω_meas := measurable_id, hH_meas := fun _ ↦ measurable_const
    hH_bound := Eventually.of_forall fun _ θ hθ ↦ by
      rw [erratum1_H_norm, ← Real.sqrt_sq (norm_nonneg θ), param1_norm_sq, Real.sqrt_sq_eq_abs,
        abs_of_nonneg hθ.1]; exact hθ.2
    hH_contDiff := Eventually.of_forall fun _ ↦ by
      rw [funext erratum1_H_eq_CLM]; exact (coordChannelCLM (0 : Fin 1) 1).contDiff
    hH_lip0 := Eventually.of_forall fun _ ↦ by
      refine LipschitzOnWith.of_dist_le_mul fun θ₁ _ θ₂ _ ↦ ?_
      have hsub : erratum1_H θ₁ () - erratum1_H θ₂ () = erratum1_H (θ₁ - θ₂) () := by
        simp [erratum1_H_eq_CLM, map_sub]
      simp [dist_eq_norm, hsub, erratum1_H_norm]
    hL_H0_nonneg := zero_le_one
    hH_lip1 := Eventually.of_forall fun _ ↦ by
      rw [funext erratum1_H_eq_CLM]
      exact (lipschitzWith_zero_fderiv_clm (coordChannelCLM (0 : Fin 1) 1)).lipschitzOnWith
    hL_H1_nonneg := le_rfl, hρtilde_pos := Eventually.of_forall fun _ ↦ one_pos
    hρtilde_int := integrable_const 1
    h_weakConcave := Eventually.of_forall fun _ ↦ by
      rw [NonsmoothOptimization.isWeaklyConcaveOn_iff]
      have hconv : Convex ℝ erratum1_Θ := by rw [erratum1_Θ_def]; exact convex_param1_interval
      refine (convexOn_inner_add_half_norm_sq hconv
        (EuclideanSpace.single 0 (-1 : ℝ))).congr fun θ hθ ↦ ?_
      dsimp only [id_eq]; rw [erratum1_secondStageVal_eq, abs_of_nonneg hθ.1]
      simp [PiLp.inner_apply] }

/-- The origin `0 : ParamSpace 1` belongs to `erratum1_Θ`. -/
theorem erratum1_zero_mem : (0 : ParamSpace 1) ∈ erratum1_Θ := by simp

/-- The first-stage objective `firstStageObj erratum1_F erratum1_W_set erratum1_H (dirac ()) id`
is not Fréchet differentiable at `0 ∈ erratum1_Θ`. -/
theorem erratum1_not_differentiableAt_zero :
    ¬ DifferentiableAt ℝ
        (firstStageObj erratum1_F erratum1_W_set erratum1_H (Measure.dirac ()) id) 0 := by
  intro hdiff
  have hf_eq : firstStageObj erratum1_F erratum1_W_set erratum1_H (Measure.dirac ()) id =
      fun θ : ParamSpace 1 ↦ |θ 0| := by
    ext θ; rw [firstStageObj_def, integral_dirac, id_eq, erratum1_secondStageVal_eq]
  rw [hf_eq] at hdiff
  let emb : ℝ →L[ℝ] ParamSpace 1 :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 (1 : ℝ))
  have hemb0 : emb 0 = 0 := by simp [emb]
  have habs_diff : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
    convert (hemb0 ▸ hdiff).comp (0 : ℝ) emb.differentiableAt using 1; ext t; simp [emb]
  exact not_differentiableAt_abs_zero habs_diff

/-- At `0 ∈ erratum1_Θ`, two distinct maximizers in `secondStageArgMax` produce distinct
compositional gradients `compGrad`. -/
theorem erratum1_compGrad_depend_on_argMax :
    ∃ W₁ ∈ secondStageArgMax erratum1_F erratum1_W_set erratum1_H 0 (),
      ∃ W₂ ∈ secondStageArgMax erratum1_F erratum1_W_set erratum1_H 0 (),
        compGrad erratum1_F erratum1_H W₁ 0 () ≠ compGrad erratum1_F erratum1_H W₂ 0 () := by
  let W₁ : SignalSpace 1 := EuclideanSpace.single 0 1
  let W₂ : SignalSpace 1 := EuclideanSpace.single 0 (-1)
  have hH0 : erratum1_H 0 () = 0 := by ext i; fin_cases i; simp
  have hmem1 : W₁ ∈ secondStageArgMax erratum1_F erratum1_W_set erratum1_H 0 () :=
    mem_secondStageArgMax_iff.2 ⟨by simp [W₁, erratum1_W_set_def, Metric.mem_closedBall],
      isMaxOn_iff.2 fun _ _ ↦ by simp [hH0]⟩
  have hmem2 : W₂ ∈ secondStageArgMax erratum1_F erratum1_W_set erratum1_H 0 () :=
    mem_secondStageArgMax_iff.2 ⟨by simp [W₂, erratum1_W_set_def, Metric.mem_closedBall],
      isMaxOn_iff.2 fun _ _ ↦ by simp [hH0]⟩
  have hcg : ∀ W : SignalSpace 1, compGrad erratum1_F erratum1_H W 0 () =
      EuclideanSpace.single 0 (W 0).re := fun W ↦ by
    have hF_d : DifferentiableAt ℝ (erratum1_F W) (erratum1_H 0 ()) :=
      (contDiff_erratum1_F.differentiable (by decide) (W, erratum1_H 0 ())).comp
        (erratum1_H 0 ()) (differentiableAt_const W |>.prodMk differentiableAt_id)
    have hH_d : DifferentiableAt ℝ (fun θ' ↦ erratum1_H θ' ()) 0 := by
      rw [funext erratum1_H_eq_CLM]; exact (coordChannelCLM (0 : Fin 1) 1).differentiableAt
    have hg := hasGradientAt_compObj hF_d hH_d
    have hf : (fun θ' : ParamSpace 1 ↦ erratum1_F W (erratum1_H θ' ())) =
        fun θ' ↦ ⟪EuclideanSpace.single (0 : Fin 1) (W 0).re, θ'⟫_ℝ := by
      ext θ'; simp [PiLp.inner_apply, mul_comm]
    rw [hf] at hg
    have hstd := hasGradientAt_iff_hasFDerivAt.2 ((InnerProductSpace.toDual ℝ (ParamSpace 1)
      (EuclideanSpace.single 0 (W 0).re)).hasFDerivAt (x := (0 : ParamSpace 1)))
    exact hg.gradient.symm.trans hstd.gradient
  refine ⟨W₁, hmem1, W₂, hmem2, fun heq ↦ ?_⟩; rw [hcg W₁, hcg W₂] at heq
  have h0_eq := congrArg (fun v : ParamSpace 1 ↦ v 0) heq
  simp [W₁, W₂] at h0_eq; norm_num at h0_eq

/-- Boundary counterexample under `LiteralTwoStageAssumptions`: at `0 ∈ erratum1_Θ`,
`firstStageObj` fails to be differentiable on `ParamSpace 1` and `compGrad` depends on the choice
of second-stage maximizer in `secondStageArgMax`. -/
theorem erratum1_counterexample :
    LiteralTwoStageAssumptions erratum1_F erratum1_W_set erratum1_Θ erratum1_H
      (Measure.dirac ()) id 1 1 0 (fun _ ↦ 1) ∧ (0 : ParamSpace 1) ∈ erratum1_Θ ∧
    ¬ DifferentiableAt ℝ
        (firstStageObj erratum1_F erratum1_W_set erratum1_H (Measure.dirac ()) id) 0 ∧
    ∃ W₁ ∈ secondStageArgMax erratum1_F erratum1_W_set erratum1_H 0 (),
      ∃ W₂ ∈ secondStageArgMax erratum1_F erratum1_W_set erratum1_H 0 (),
        compGrad erratum1_F erratum1_H W₁ 0 () ≠ compGrad erratum1_F erratum1_H W₂ 0 () :=
  ⟨erratum1_literalTwoStageAssumptions, erratum1_zero_mem,
    erratum1_not_differentiableAt_zero, erratum1_compGrad_depend_on_argMax⟩

end BoundaryCounterexample

/-! ### 2. Transverse Cross-Lipschitz Auxiliary Gradient Counterexample -/

section CrossLipschitzCounterexample

/-- Unit horizontal segment `[0, 1] × {0}` embedded in `ParamSpace 2`. -/
def erratum2_Θ : Set (ParamSpace 2) := {θ : ParamSpace 2 | 0 ≤ θ 0 ∧ θ 0 ≤ 1 ∧ θ 1 = 0}
/-- Unfolding identity for `erratum2_Θ`. -/
theorem erratum2_Θ_def :
    erratum2_Θ = {θ : ParamSpace 2 | 0 ≤ θ 0 ∧ θ 0 ≤ 1 ∧ θ 1 = 0} := by rw [erratum2_Θ]
@[simp] theorem mem_erratum2_Θ_iff {θ : ParamSpace 2} :
    θ ∈ erratum2_Θ ↔ 0 ≤ θ 0 ∧ θ 0 ≤ 1 ∧ θ 1 = 0 := by rw [erratum2_Θ_def]; rfl
/-- Geometric probability distribution `∑_{n ≥ 0} 2^{-(n + 1)} δ_n` on `ℕ`. -/
noncomputable def erratum2_P : Measure ℕ :=
  Measure.sum fun n : ℕ ↦ ((1 / 2 : ℝ≥0∞) ^ (n + 1)) • Measure.dirac n
/-- Unfolding identity for `erratum2_P`. -/
theorem erratum2_P_def :
    erratum2_P = Measure.sum fun n : ℕ ↦ ((1 / 2 : ℝ≥0∞) ^ (n + 1)) • Measure.dirac n := by
  rw [erratum2_P]

/-- `erratum2_P` is a probability measure on `ℕ`. -/
instance instIsProbabilityMeasureErratum2P : IsProbabilityMeasure erratum2_P where
  measure_univ := by
    rw [erratum2_P_def, Measure.sum_apply _ MeasurableSet.univ]
    simp_rw [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one, pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have hsub : (1 : ℝ≥0∞) - 1 / 2 = 1 / 2 :=
      (congrArg (· - (1 / 2 : ℝ≥0∞)) (ENNReal.add_halves 1).symm).trans
        (ENNReal.add_sub_cancel_right (by simp))
    rw [hsub]; exact ENNReal.mul_inv_cancel (by simp) (by simp)

/-- Transverse linear channel `H(θ, n) = 4^{n + 1} θ_1` vanishing identically on `erratum2_Θ`. -/
noncomputable def erratum2_H (θ : ParamSpace 2) (n : ℕ) : SignalSpace 1 :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ (((4 : ℝ) ^ (n + 1) * θ 1 : ℝ) : ℂ)
/-- Unfolding identity for `erratum2_H`. -/
theorem erratum2_H_def : erratum2_H = fun (θ : ParamSpace 2) (n : ℕ) ↦
    WithLp.toLp 2 fun _ : Fin 1 ↦ (((4 : ℝ) ^ (n + 1) * θ 1 : ℝ) : ℂ) := by
  ext θ n k; rw [erratum2_H]
@[simp] theorem erratum2_H_apply (θ : ParamSpace 2) (n : ℕ) (k : Fin 1) :
    erratum2_H θ n k = (((4 : ℝ) ^ (n + 1) * θ 1 : ℝ) : ℂ) := by rw [erratum2_H]
/-- The origin `0 : ParamSpace 2` belongs to `erratum2_Θ`. -/
theorem erratum2_zero_mem : (0 : ParamSpace 2) ∈ erratum2_Θ := by simp

private lemma erratum2_H_eq_CLM (θ : ParamSpace 2) (n : ℕ) :
    erratum2_H θ n = coordChannelCLM (1 : Fin 2) ((4 : ℝ) ^ (n + 1)) θ := by
  ext k; fin_cases k; simp [coordChannelCLM, smulVecCLM, paramCoordCLM, Complex.real_smul]
private lemma erratum2_H_eq_zero_of_mem {θ : ParamSpace 2} (hθ : θ ∈ erratum2_Θ) (n : ℕ) :
    erratum2_H θ n = 0 := by ext k; fin_cases k; simp [hθ.2.2]
private lemma isCompact_erratum2_Θ : IsCompact erratum2_Θ := by
  have heq : erratum2_Θ =
      (fun t : ℝ ↦ t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) '' Set.Icc 0 1 := by
    ext θ; refine ⟨fun h ↦ ⟨θ 0, ⟨h.1, h.2.1⟩, ?_⟩, ?_⟩
    · ext i; fin_cases i <;> simp [h.2.2]
    · rintro ⟨t, ht, rfl⟩; simp [ht.1, ht.2]
  rw [heq]; exact isCompact_Icc.image (continuous_id.smul continuous_const)
private lemma convex_erratum2_Θ : Convex ℝ erratum2_Θ := by
  have heq : erratum2_Θ = ((paramCoordCLM 0).toLinearMap ⁻¹' Set.Icc 0 1) ∩
      ((paramCoordCLM 1).toLinearMap ⁻¹' ({0} : Set ℝ)) := by ext θ; simp [paramCoordCLM, and_assoc]
  rw [heq]
  exact ((convex_Icc 0 1).linear_preimage _).inter ((convex_singleton 0).linear_preimage _)

/-- Domain-restricted two-stage regularity holds on `erratum2_Θ = [0, 1] × {0}` under the
geometric distribution `erratum2_P` for the transverse linear channel `erratum2_H`. -/
theorem erratum2_literalTwoStageAssumptions :
    LiteralTwoStageAssumptions erratum1_F erratum1_W_set erratum2_Θ erratum2_H
      erratum2_P id 1 1 0 (fun _ ↦ 1) :=
  { hF_contDiff := contDiff_erratum1_F, hΘ_nonempty := ⟨0, erratum2_zero_mem⟩
    hΘ_compact := isCompact_erratum2_Θ, hΘ_convex := convex_erratum2_Θ
    hW_nonempty := by rw [erratum1_W_set_def]; exact Metric.nonempty_closedBall.2 zero_le_one
    hW_compact := by rw [erratum1_W_set_def]; exact isCompact_closedBall 0 1
    hω_meas := measurable_id, hH_meas := fun θ ↦ measurable_of_countable (erratum2_H θ)
    hH_bound := Eventually.of_forall fun n θ hθ ↦ by
      dsimp only [id_eq]; rw [erratum2_H_eq_zero_of_mem hθ n, norm_zero]; exact zero_le_one
    hH_contDiff := Eventually.of_forall fun n ↦ by
      dsimp only [id_eq]; rw [funext fun θ ↦ erratum2_H_eq_CLM θ n]
      exact (coordChannelCLM (1 : Fin 2) ((4 : ℝ) ^ (n + 1))).contDiff
    hH_lip0 := Eventually.of_forall fun n ↦ by
      dsimp only [id_eq]; refine LipschitzOnWith.of_dist_le_mul fun θ₁ hθ₁ θ₂ hθ₂ ↦ ?_
      rw [erratum2_H_eq_zero_of_mem hθ₁ n, erratum2_H_eq_zero_of_mem hθ₂ n]; simp
    hL_H0_nonneg := zero_le_one
    hH_lip1 := Eventually.of_forall fun n ↦ by
      dsimp only [id_eq]; rw [funext fun θ ↦ erratum2_H_eq_CLM θ n]
      exact (lipschitzWith_zero_fderiv_clm
        (coordChannelCLM (1 : Fin 2) ((4 : ℝ) ^ (n + 1)))).lipschitzOnWith
    hL_H1_nonneg := le_rfl, hρtilde_pos := Eventually.of_forall fun _ ↦ one_pos
    hρtilde_int := integrable_const 1
    h_weakConcave := Eventually.of_forall fun n ↦ by
      rw [NonsmoothOptimization.isWeaklyConcaveOn_iff]
      refine (convexOn_inner_add_half_norm_sq convex_erratum2_Θ 0).congr fun θ hθ ↦ ?_
      dsimp only [id_eq]; rw [inner_zero_left, zero_add]
      have hval : secondStageVal erratum1_F erratum1_W_set erratum2_H θ n = 0 := by
        rw [secondStageVal_def, erratum2_H_eq_zero_of_mem hθ n]
        have himg : (fun W ↦ erratum1_F W 0) '' erratum1_W_set = {0} := by
          refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨0, ?_, by simp⟩, ?_⟩
          · rw [erratum1_W_set_def]; exact Metric.mem_closedBall_self zero_le_one
          · rintro _ ⟨W, -, rfl⟩; simp
        rw [himg, csSup_singleton]
      rw [hval]; ring }

private lemma integral_erratum2_P_ite_single (m : ℕ) (c : ℝ) :
    ∫ n : ℕ, (if n = m then c else 0) ∂erratum2_P = (1 / 2 : ℝ) ^ (m + 1) * c := by
  have hind : (fun n : ℕ ↦ if n = m then c else 0) = ({m} : Set ℕ).indicator (fun _ ↦ c) := by
    ext n; simp [Set.indicator_apply]
  rw [hind, integral_indicator_const c (measurableSet_singleton m), smul_eq_mul]; congr 1
  rw [Measure.real, erratum2_P_def, Measure.sum_smul_dirac_singleton, ENNReal.toReal_pow, one_div,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]

/-- Under `LiteralTwoStageAssumptions` on `erratum2_Θ = [0, 1] × {0}` with probability measure
`erratum2_P`, for every candidate constant `L_{f,1} > 0` there exist measurable feasible selections
`W₁, W₂ : ℕ → SignalSpace 1` and `θ ∈ erratum2_Θ` such that both `auxStageObjXi` and
`auxStageObj` violate the `L_{f,1}`-cross-Lipschitz gradient inequality at `θ`. -/
theorem erratum2_counterexample :
    IsProbabilityMeasure erratum2_P ∧
    LiteralTwoStageAssumptions erratum1_F erratum1_W_set erratum2_Θ erratum2_H
      erratum2_P id 1 1 0 (fun _ ↦ 1) ∧ (0 : ParamSpace 2) ∈ erratum2_Θ ∧
    ∀ L_f1 : ℝ, 0 < L_f1 → ∃ (W₁ W₂ : ℕ → SignalSpace 1),
      AEStronglyMeasurable W₁ erratum2_P ∧ AEStronglyMeasurable W₂ erratum2_P ∧
      (∀ᵐ n ∂erratum2_P, W₁ n ∈ erratum1_W_set) ∧ (∀ᵐ n ∂erratum2_P, W₂ n ∈ erratum1_W_set) ∧
      ∃ θ ∈ erratum2_Θ,
        L_f1 * (∫ n, ‖W₁ n - W₂ n‖ ∂erratum2_P) <
          ‖gradient (auxStageObjXi erratum1_F erratum2_H erratum2_P id W₁) θ -
            gradient (auxStageObjXi erratum1_F erratum2_H erratum2_P id W₂) θ‖ ∧
        L_f1 * (∫ n, ‖W₁ n - W₂ n‖ ∂erratum2_P) <
          ‖gradient (auxStageObj erratum1_F erratum2_H erratum2_P id W₁) θ -
            gradient (auxStageObj erratum1_F erratum2_H erratum2_P id W₂) θ‖ := by
  refine ⟨inferInstance, erratum2_literalTwoStageAssumptions, erratum2_zero_mem, fun L_f1 _ ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt L_f1
  let W₁ : ℕ → SignalSpace 1 := fun n ↦ if n = m then EuclideanSpace.single 0 1 else 0
  let W₂ : ℕ → SignalSpace 1 := fun _ ↦ 0
  have hW₁_meas : AEStronglyMeasurable W₁ erratum2_P :=
    (measurable_of_countable W₁).aestronglyMeasurable
  have hW₂_meas : AEStronglyMeasurable W₂ erratum2_P := measurable_const.aestronglyMeasurable
  have hW₁_mem : ∀ᵐ n ∂erratum2_P, W₁ n ∈ erratum1_W_set := Eventually.of_forall fun n ↦ by
    dsimp [W₁]; split_ifs <;> simp [erratum1_W_set_def, Metric.mem_closedBall]
  have hW₂_mem : ∀ᵐ n ∂erratum2_P, W₂ n ∈ erratum1_W_set := Eventually.of_forall fun _ ↦ by
    simp [W₂, erratum1_W_set_def, Metric.mem_closedBall]
  have hdist_int : ∫ n, ‖W₁ n - W₂ n‖ ∂erratum2_P = (1 / 2 : ℝ) ^ (m + 1) := by
    have hnorm : (fun n : ℕ ↦ ‖W₁ n - W₂ n‖) = fun n ↦ if n = m then (1 : ℝ) else 0 := by
      ext n; dsimp [W₁, W₂]; split_ifs <;> simp
    rw [hnorm, integral_erratum2_P_ite_single, mul_one]
  have haux₁ : auxStageObjXi erratum1_F erratum2_H erratum2_P id W₁ =
      fun θ : ParamSpace 2 ↦ ⟪EuclideanSpace.single (1 : Fin 2) ((2 : ℝ) ^ (m + 1)), θ⟫_ℝ := by
    ext θ; rw [auxStageObjXi_def]
    have hfn : (fun n : ℕ ↦ erratum1_F (W₁ n) (erratum2_H θ (id n))) =
        fun n ↦ if n = m then (4 : ℝ) ^ (m + 1) * θ 1 else 0 := by
      ext n; dsimp [W₁]; split_ifs with hnm
      · subst hnm; simp [PiLp.inner_apply, -Complex.ofReal_pow]
      · simp
    rw [hfn, integral_erratum2_P_ite_single, ← mul_assoc, ← mul_pow,
      show (1 / 2 : ℝ) * 4 = 2 by norm_num]
    simp [PiLp.inner_apply, mul_comm]
  have haux₂ : auxStageObjXi erratum1_F erratum2_H erratum2_P id W₂ = fun _ ↦ 0 := by
    ext θ; rw [auxStageObjXi_def]; simp [W₂]
  have hgrad₁ : gradient (auxStageObjXi erratum1_F erratum2_H erratum2_P id W₁) 0 =
      EuclideanSpace.single (1 : Fin 2) ((2 : ℝ) ^ (m + 1)) := by
    rw [haux₁]; exact (hasGradientAt_iff_hasFDerivAt.2 ((InnerProductSpace.toDual ℝ (ParamSpace 2)
      (EuclideanSpace.single (1 : Fin 2) ((2 : ℝ) ^ (m + 1)))).hasFDerivAt (x := 0))).gradient
  have hgrad₂ : gradient (auxStageObjXi erratum1_F erratum2_H erratum2_P id W₂) 0 = 0 := by
    rw [haux₂]; simp
  have hlt : L_f1 * (∫ n, ‖W₁ n - W₂ n‖ ∂erratum2_P) <
      ‖gradient (auxStageObjXi erratum1_F erratum2_H erratum2_P id W₁) 0 -
        gradient (auxStageObjXi erratum1_F erratum2_H erratum2_P id W₂) 0‖ := by
    rw [hdist_int, hgrad₁, hgrad₂, sub_zero, norm_param_single,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (m + 1))]
    have hm_lt_pow : (m : ℝ) < (4 : ℝ) ^ (m + 1) := by
      exact_mod_cast (Nat.lt_succ_self m).trans (Nat.lt_pow_self (by decide : 1 < 4))
    have hLf1_lt : L_f1 < (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1) :=
      (hm.trans hm_lt_pow).trans_eq (by rw [← mul_pow]; norm_num)
    calc L_f1 * (1 / 2 : ℝ) ^ (m + 1)
        < (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (m + 1) :=
          mul_lt_mul_of_pos_right hLf1_lt (by positivity)
      _ = (2 : ℝ) ^ (m + 1) * ((2 * (1 / 2 : ℝ)) ^ (m + 1)) := by rw [mul_assoc, ← mul_pow]
      _ = (2 : ℝ) ^ (m + 1) := by norm_num
  have heq₁ := funext (auxStageObj_eq_auxStageObjXi erratum1_F erratum2_H erratum2_P id W₁)
  have heq₂ := funext (auxStageObj_eq_auxStageObjXi erratum1_F erratum2_H erratum2_P id W₂)
  exact ⟨W₁, W₂, hW₁_meas, hW₂_meas, hW₁_mem, hW₂_mem, 0, erratum2_zero_mem, hlt, by
    rwa [heq₁, heq₂]⟩

end CrossLipschitzCounterexample

/-! ### 3. Unbounded Gaussian Tail Counterexample -/

section GaussianTailCounterexample

/-- Singleton feasible beamformer set `{single 0 1}` in `SignalSpace 1`. -/
noncomputable def erratum3_W_set : Set (SignalSpace 1) := {EuclideanSpace.single 0 1}
/-- Unfolding identity for `erratum3_W_set`. -/
theorem erratum3_W_set_def : erratum3_W_set = {EuclideanSpace.single 0 1} := by
  rw [erratum3_W_set]
/-- Twice continuously differentiable cubic-ramp channel `1000 max(0, θ_0 - 2)^3` vanishing
identically on `(-∞, 2] ⊇ erratum1_Θ`. -/
noncomputable def erratum3_H (θ : ParamSpace 1) (_ : Unit) : SignalSpace 1 :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ (((1000 * max (0 : ℝ) (θ 0 - 2) ^ 3) : ℝ) : ℂ)
/-- Unfolding identity for `erratum3_H`. -/
theorem erratum3_H_def : erratum3_H = fun (θ : ParamSpace 1) (_ : Unit) ↦
    WithLp.toLp 2 fun _ : Fin 1 ↦ (((1000 * max (0 : ℝ) (θ 0 - 2) ^ 3) : ℝ) : ℂ) := by
  ext θ u k; rw [erratum3_H]
@[simp] theorem erratum3_H_apply (θ : ParamSpace 1) (u : Unit) (k : Fin 1) :
    erratum3_H θ u k = (((1000 * max (0 : ℝ) (θ 0 - 2) ^ 3) : ℝ) : ℂ) := by rw [erratum3_H]

private lemma hasDerivAt_pow_ramp (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ max (0 : ℝ) (y - 2) ^ (n + 2))
      (((n + 2 : ℕ) : ℝ) * max (0 : ℝ) (x - 2) ^ (n + 1)) x := by
  rcases lt_trichotomy x 2 with hx | rfl | hx
  · have hev : (fun y : ℝ ↦ max (0 : ℝ) (y - 2) ^ (n + 2)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      rw [max_eq_left (sub_nonpos.2 (mem_Iio.1 hy).le), zero_pow (Nat.succ_ne_zero _)]
    rw [max_eq_left (sub_nonpos.2 hx.le), zero_pow (Nat.succ_ne_zero _), mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [sub_self, max_self, zero_pow (Nat.succ_ne_zero _), mul_zero,
      hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc; filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min one_pos hc)] with h hh
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hh
    have hh1 : |h| ≤ 1 := hh.le.trans (min_le_left _ _)
    have hhc : |h| ≤ c := hh.le.trans (min_le_right _ _)
    have hm0 : 0 ≤ max (0 : ℝ) h := le_max_left 0 h
    simp only [add_sub_cancel_left, sub_self, max_self, zero_pow (Nat.succ_ne_zero _),
      smul_zero, sub_zero, Real.norm_of_nonneg (pow_nonneg hm0 _), Real.norm_eq_abs]
    calc max (0 : ℝ) h ^ (n + 2) ≤ |h| ^ (n + 2) :=
          pow_le_pow_left₀ hm0 (max_le (abs_nonneg h) (le_abs_self h)) _
      _ = |h| ^ n * |h| * |h| := by ring
      _ ≤ 1 * c * |h| := mul_le_mul
          (mul_le_mul (pow_le_one₀ (abs_nonneg h) hh1) hhc (abs_nonneg h) zero_le_one)
          le_rfl (abs_nonneg h) (mul_nonneg zero_le_one hc.le)
      _ = c * |h| := by ring
  · have hev : (fun y : ℝ ↦ max (0 : ℝ) (y - 2) ^ (n + 2)) =ᶠ[𝓝 x]
        fun y ↦ (y - 2) ^ (n + 2) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      rw [max_eq_right (sub_nonneg.2 (mem_Ioi.1 hy).le)]
    rw [max_eq_right (sub_nonneg.2 hx.le)]
    have hp := ((hasDerivAt_id x).sub_const 2).pow (n + 2)
    simp only [id_eq, mul_one] at hp; exact hp.congr_of_eventuallyEq hev
private lemma contDiff_erratum3_H : ContDiff ℝ 2 (fun θ ↦ erratum3_H θ ()) := by
  have hd0 : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ max (0 : ℝ) (y - 2) ^ 2)
      (2 * max (0 : ℝ) (x - 2)) x := fun x ↦ by simpa using hasDerivAt_pow_ramp 0 x
  have hd1 : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ max (0 : ℝ) (y - 2) ^ 3)
      (3 * max (0 : ℝ) (x - 2) ^ 2) x := fun x ↦ by simpa using hasDerivAt_pow_ramp 1 x
  have hc1 : ContDiff ℝ 1 (fun y : ℝ ↦ max (0 : ℝ) (y - 2) ^ 2) :=
    contDiff_one_iff_deriv.2 ⟨fun x ↦ (hd0 x).differentiableAt, by
      rw [show deriv (fun y : ℝ ↦ max (0 : ℝ) (y - 2) ^ 2) =
        fun x ↦ 2 * max (0 : ℝ) (x - 2) from funext fun x ↦ (hd0 x).deriv]
      exact continuous_const.mul (continuous_const.max (continuous_id.sub continuous_const))⟩
  have hc2 : ContDiff ℝ 2 (fun y : ℝ ↦ 1000 * max (0 : ℝ) (y - 2) ^ 3) := by
    refine contDiff_const.mul ?_
    change ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (fun y : ℝ ↦ max (0 : ℝ) (y - 2) ^ 3)
    rw [contDiff_succ_iff_deriv]; refine ⟨fun x ↦ (hd1 x).differentiableAt, by simp, ?_⟩
    rw [show deriv (fun y : ℝ ↦ max (0 : ℝ) (y - 2) ^ 3) =
      fun x ↦ 3 * max (0 : ℝ) (x - 2) ^ 2 from funext fun x ↦ (hd1 x).deriv]
    exact contDiff_const.mul hc1
  have heq : (fun θ : ParamSpace 1 ↦ erratum3_H θ ()) =
      ((smulVecCLM (EuclideanSpace.single 0 (1 : ℂ))).comp Complex.ofRealCLM) ∘
        (fun y : ℝ ↦ 1000 * max (0 : ℝ) (y - 2) ^ 3) ∘ (paramCoordCLM 0) := by
    ext θ i; fin_cases i; simp [smulVecCLM, paramCoordCLM]
  rw [heq]; exact ((smulVecCLM _).comp Complex.ofRealCLM).contDiff.comp
    (hc2.comp (paramCoordCLM 0).contDiff)
private lemma erratum3_H_eq_zero_of_lt_two {θ : ParamSpace 1} (hθ : θ 0 < 2) :
    erratum3_H θ () = 0 := by ext i; fin_cases i; simp [max_eq_left (by linarith : θ 0 - 2 ≤ 0)]
private lemma erratum3_fderiv_eq_zero_of_lt_two {θ : ParamSpace 1} (hθ : θ 0 < 2) :
    fderiv ℝ (fun θ' ↦ erratum3_H θ' ()) θ = 0 := by
  have hev : (fun θ' : ParamSpace 1 ↦ erratum3_H θ' ()) =ᶠ[𝓝 θ] fun _ ↦ (0 : SignalSpace 1) := by
    filter_upwards [(isOpen_lt (paramCoordCLM 0).continuous continuous_const).mem_nhds hθ]
      with θ' hθ'; exact erratum3_H_eq_zero_of_lt_two hθ'
  rw [hev.fderiv_eq]; simp

/-- Domain-restricted two-stage regularity holds on `erratum1_Θ = [0, 1]` with unit moduli
(`B_H = 1, L_{H,0} = 1, L_{H,1} = 1, ρtilde = 1`) for the cubic-ramp channel `erratum3_H`. -/
theorem erratum3_literalTwoStageAssumptions :
    LiteralTwoStageAssumptions erratum1_F erratum3_W_set erratum1_Θ erratum3_H
      (Measure.dirac ()) id 1 1 1 (fun _ ↦ 1) :=
  { hF_contDiff := contDiff_erratum1_F, hΘ_nonempty := ⟨0, erratum1_zero_mem⟩
    hΘ_compact := by rw [erratum1_Θ_def]; exact isCompact_param1_interval
    hΘ_convex := by rw [erratum1_Θ_def]; exact convex_param1_interval
    hW_nonempty := ⟨EuclideanSpace.single 0 1, by rw [erratum3_W_set_def]; rfl⟩
    hW_compact := by rw [erratum3_W_set_def]; exact isCompact_singleton
    hω_meas := measurable_id, hH_meas := fun _ ↦ measurable_const
    hH_bound := Eventually.of_forall fun _ θ hθ ↦ by
      rw [erratum3_H_eq_zero_of_lt_two (by linarith [hθ.2])]; simp
    hH_contDiff := Eventually.of_forall fun _ ↦ contDiff_erratum3_H
    hH_lip0 := Eventually.of_forall fun _ ↦ by
      refine LipschitzOnWith.of_dist_le_mul fun θ₁ hθ₁ θ₂ hθ₂ ↦ ?_
      rw [erratum3_H_eq_zero_of_lt_two (by linarith [hθ₁.2]),
        erratum3_H_eq_zero_of_lt_two (by linarith [hθ₂.2])]; simp
    hL_H0_nonneg := zero_le_one
    hH_lip1 := Eventually.of_forall fun _ ↦ by
      refine LipschitzOnWith.of_dist_le_mul fun θ₁ hθ₁ θ₂ hθ₂ ↦ ?_
      rw [erratum3_fderiv_eq_zero_of_lt_two (by linarith [hθ₁.2]),
        erratum3_fderiv_eq_zero_of_lt_two (by linarith [hθ₂.2])]; simp
    hL_H1_nonneg := zero_le_one, hρtilde_pos := Eventually.of_forall fun _ ↦ one_pos
    hρtilde_int := integrable_const 1
    h_weakConcave := Eventually.of_forall fun _ ↦ by
      rw [NonsmoothOptimization.isWeaklyConcaveOn_iff]
      have hconv : Convex ℝ erratum1_Θ := by rw [erratum1_Θ_def]; exact convex_param1_interval
      refine (convexOn_inner_add_half_norm_sq hconv 0).congr fun z hz ↦ ?_
      dsimp only [id_eq]; rw [inner_zero_left, zero_add, secondStageVal_def, erratum3_W_set_def,
        Set.image_singleton, erratum3_H_eq_zero_of_lt_two (by linarith [hz.2]), erratum1_F_apply,
        inner_zero_right, csSup_singleton]; ring }

private lemma wirtingerCograd_erratum3_eq (z : SignalSpace 1) :
    wirtingerCograd erratum1_F (EuclideanSpace.single 0 1) z 0 = (1 / 2 : ℂ) := by
  rw [wirtingerCograd_apply]; simpa [one_mul] using wirtingerDeriv_scaled_inner_single0 1 z

/-- Uniform Wirtinger cogradient norm bound `‖wirtingerCograd erratum1_F W z‖ ≤ 1` on
`erratum3_W_set`. -/
theorem erratum3_wirtingerCograd_bound (z : SignalSpace 1) :
    ∀ W ∈ erratum3_W_set, ‖wirtingerCograd erratum1_F W z‖ ≤ 1 := by
  rw [erratum3_W_set_def]; rintro W rfl; rw [signal1_norm, wirtingerCograd_erratum3_eq]; norm_num

private noncomputable def erratum3_scalarSample (u : ℝ) : ℝ :=
  500 * |u| * max (0 : ℝ) (|u| - 2) ^ 3
private lemma sampleCompGrad_erratum3_zero (U : ParamSpace 1) :
    sampleCompGrad 1 erratum1_F erratum3_H (EuclideanSpace.single 0 1) 0 () U 0 =
      erratum3_scalarSample (U 0) := by
  rw [sampleCompGrad_apply, Fin.sum_univ_one, Fin.sum_univ_one, wirtingerCograd_erratum3_eq]
  have hre : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
  have him : (Complex.I * (1 / 2 : ℂ)).re = 0 := by simp
  rw [hre, him, mul_zero, add_zero, div_one, one_mul, zero_add, zero_sub, one_smul]
  have hsub : (erratum3_H U () 0 - erratum3_H (-U) () 0).re =
      1000 * max (0 : ℝ) (U 0 - 2) ^ 3 - 1000 * max (0 : ℝ) (-U 0 - 2) ^ 3 := by
    simp [-Complex.ofReal_pow]
  rw [hsub, erratum3_scalarSample]
  rcases le_or_gt 0 (U 0) with hu | hu
  · rw [abs_of_nonneg hu, max_eq_left (by linarith : -U 0 - 2 ≤ 0)]; ring
  · rw [abs_of_neg hu, max_eq_left (by linarith : U 0 - 2 ≤ 0)]; ring
private lemma erratum3_scalarSample_nonneg (u : ℝ) : 0 ≤ erratum3_scalarSample u := by
  unfold erratum3_scalarSample; positivity
private lemma erratum3_scalarSample_cont : Continuous erratum3_scalarSample := by
  unfold erratum3_scalarSample; exact (continuous_const.mul continuous_abs).mul
    ((continuous_const.max (continuous_abs.sub continuous_const)).pow 3)
private lemma erratum3_scalarSample_sq_cont :
    Continuous (fun u : ℝ ↦ erratum3_scalarSample u ^ 2) := erratum3_scalarSample_cont.pow 2
private lemma erratum3_scalarSample_le (u : ℝ) : erratum3_scalarSample u ≤ 500 * |u| ^ 4 := by
  unfold erratum3_scalarSample
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_left 0 _)
    (max_le (abs_nonneg u) (by linarith)) 3) (by positivity)).trans_eq (by ring)
private lemma map_coord0_stdGaussian :
    (ProbabilityTheory.stdGaussian (ParamSpace 1)).map (fun U : ParamSpace 1 ↦ U 0) =
      ProbabilityTheory.gaussianReal 0 1 := by
  let ν : Measure (Fin 1 → ℝ) := Measure.pi (fun _ : Fin 1 ↦ ProbabilityTheory.gaussianReal 0 1)
  rw [← (ProbabilityTheory.map_pi_eq_stdGaussian :
      ν.map (WithLp.toLp 2 : (Fin 1 → ℝ) → ParamSpace 1) = _),
    Measure.map_map (PiLp.continuous_apply 2 _ (0 : Fin 1)).measurable
      (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable]
  exact (MeasureTheory.measurePreserving_eval
    (fun _ : Fin 1 ↦ ProbabilityTheory.gaussianReal 0 1) 0).map_eq
private lemma integral_stdGaussian_coord0 {g : ℝ → ℝ} (hg_cont : Continuous g) :
    ∫ U : ParamSpace 1, g (U 0) ∂(ProbabilityTheory.stdGaussian (ParamSpace 1)) =
      ∫ u : ℝ, g u ∂(ProbabilityTheory.gaussianReal 0 1) := by
  rw [← map_coord0_stdGaussian, integral_map
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).aemeasurable
    hg_cont.aestronglyMeasurable]
private lemma integral_cubic_exp_Icc :
    (3 / 50 : ℝ) ≤ ∫ x in (3 : ℝ)..5, x ^ 3 * Real.exp (-x ^ 2 / 2) := by
  let F : ℝ → ℝ := fun x ↦ -(x ^ 2 + 2) * Real.exp (-x ^ 2 / 2)
  have hF_deriv : ∀ x ∈ Set.uIcc (3 : ℝ) 5,
      HasDerivAt F (x ^ 3 * Real.exp (-x ^ 2 / 2)) x := fun x _ ↦ by
    have hv : -(2 * x ^ (2 - 1)) * Real.exp (-x ^ 2 / 2) +
        -(x ^ 2 + 2) * (Real.exp (-x ^ 2 / 2) * (-(2 * x ^ (2 - 1)) / 2)) =
        x ^ 3 * Real.exp (-x ^ 2 / 2) := by ring
    exact hv ▸ (((hasDerivAt_pow 2 x).add_const 2).neg.mul
      (((hasDerivAt_pow 2 x).neg).div_const 2).exp)
  have hint : IntervalIntegrable (fun x : ℝ ↦ x ^ 3 * Real.exp (-x ^ 2 / 2)) volume 3 5 :=
    (Continuous.mul (continuous_id.pow 3)
      (Real.continuous_exp.comp ((continuous_id.pow 2).neg.div_const 2))).intervalIntegrable 3 5
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint]; dsimp [F]
  have hexp92 : Real.exp (9 / 2) ≤ 158 :=
    (Real.exp_le_exp.2 (by norm_num : (9 / 2 : ℝ) ≤ (5 : ℕ) * 1)).trans
      ((Real.exp_nat_mul 1 5).trans_le ((pow_le_pow_left₀ (Real.exp_nonneg 1)
        (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 11 / 4) 5).trans (by norm_num)))
  have hexp252 : (4096 : ℝ) ≤ Real.exp (25 / 2) := (by norm_num : (4096 : ℝ) = 2 ^ 12).trans_le
    ((pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp (1 : ℝ)]) 12).trans
      ((Real.exp_nat_mul 1 12).symm.trans_le (Real.exp_le_exp.2 (by norm_num))))
  have h1 : (158 : ℝ)⁻¹ ≤ Real.exp (-(3 ^ 2) / 2) := by
    rw [show -(3 : ℝ) ^ 2 / 2 = -(9 / 2) by norm_num, Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) hexp92
  have h2 : Real.exp (-(5 ^ 2) / 2) ≤ (4096 : ℝ)⁻¹ := by
    rw [show -(5 : ℝ) ^ 2 / 2 = -(25 / 2) by norm_num, Real.exp_neg]
    exact inv_anti₀ (by norm_num) hexp252
  linarith
private lemma gaussianReal_tail_lower_bound {g : ℝ → ℝ} {c : ℝ} (hg_cont : Continuous g)
    (hg_int : Integrable g (ProbabilityTheory.gaussianReal 0 1)) (hg_nn : ∀ x, 0 ≤ g x)
    (hg_even : ∀ x, g (-x) = g x) (hc_nn : 0 ≤ c)
    (hg_Icc : ∀ x ∈ Set.Icc (3 : ℝ) 5, c * x ^ 3 ≤ g x) :
    (c / 25 : ℝ) ≤ ∫ x, g x ∂(ProbabilityTheory.gaussianReal 0 1) := by
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]; simp_rw [smul_eq_mul]
  let h : ℝ → ℝ := fun x ↦ ProbabilityTheory.gaussianPDFReal 0 1 x * g x
  have hh_int : Integrable h volume := by
    simpa [h, smul_eq_mul] using
      (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
        one_ne_zero).1 hg_int
  have hh_cont : Continuous h := by
    change Continuous (fun x ↦ ProbabilityTheory.gaussianPDFReal 0 1 x * g x)
    rw [funext TauCeti.Probability.gaussianPDFReal_zero_one]
    exact (continuous_const.mul
      (Real.continuous_exp.comp ((continuous_id.pow 2).div_const 2).neg)).mul hg_cont
  have hh_nn : ∀ x, 0 ≤ h x := fun x ↦
    mul_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x) (hg_nn x)
  have hh_even : ∀ x, h (-x) = h x := fun x ↦ by
    dsimp [h]; rw [TauCeti.Probability.gaussianPDFReal_zero_neg 1 x, hg_even x]
  have hpdf_ge : ∀ x : ℝ,
      (1 / 3 : ℝ) * Real.exp (-x ^ 2 / 2) ≤ ProbabilityTheory.gaussianPDFReal 0 1 x := fun x ↦ by
    have hsqrt_le : Real.sqrt (2 * Real.pi) ≤ 3 :=
      (Real.sqrt_le_sqrt (by linarith [Real.pi_le_four] : 2 * Real.pi ≤ 3 ^ 2)).trans_eq
        (Real.sqrt_sq (by norm_num))
    rw [TauCeti.Probability.gaussianPDFReal_zero_one x, show -(x ^ 2 / 2) = -x ^ 2 / 2 by ring]
    exact mul_le_mul_of_nonneg_right
      (one_div (3 : ℝ) ▸ inv_anti₀ (Real.sqrt_pos.2 (mul_pos two_pos Real.pi_pos)) hsqrt_le)
      (Real.exp_nonneg _)
  have hlow_cont : Continuous (fun x : ℝ ↦ (c / 3) * (x ^ 3 * Real.exp (-x ^ 2 / 2))) :=
    continuous_const.mul ((continuous_id.pow 3).mul
      (Real.continuous_exp.comp ((continuous_id.pow 2).neg.div_const 2)))
  have hpos_side : (c / 50 : ℝ) ≤ ∫ x in Set.Ioc (3 : ℝ) 5, h x := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (3 : ℝ) ≤ 5)]
    have hmono : ∫ x in (3 : ℝ)..5, (c / 3) * (x ^ 3 * Real.exp (-x ^ 2 / 2)) ≤
        ∫ x in (3 : ℝ)..5, h x := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        (hlow_cont.intervalIntegrable 3 5) (hh_cont.intervalIntegrable 3 5) fun x hx ↦ ?_
      calc (c / 3) * (x ^ 3 * Real.exp (-x ^ 2 / 2))
          = ((1 / 3) * Real.exp (-x ^ 2 / 2)) * (c * x ^ 3) := by ring
        _ ≤ ProbabilityTheory.gaussianPDFReal 0 1 x * g x :=
            mul_le_mul (hpdf_ge x) (hg_Icc x hx)
              (mul_nonneg hc_nn (pow_nonneg (by linarith [hx.1]) 3))
              (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x)
    rw [intervalIntegral.integral_const_mul] at hmono
    linarith [mul_le_mul_of_nonneg_left integral_cubic_exp_Icc (show 0 ≤ c / 3 by positivity)]
  have hneg_side : ∫ x in Set.Ioc (-5 : ℝ) (-3), h x = ∫ x in Set.Ioc (3 : ℝ) 5, h x := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (-5 : ℝ) ≤ -3),
      ← intervalIntegral.integral_of_le (by norm_num : (3 : ℝ) ≤ 5)]
    have hcomp := intervalIntegral.integral_comp_neg h (a := (3 : ℝ)) (b := 5)
    simp only [hh_even] at hcomp; exact hcomp.symm
  have hdisj : Disjoint (Set.Ioc (-5 : ℝ) (-3)) (Set.Ioc (3 : ℝ) 5) :=
    Set.disjoint_left.2 fun _ hx1 hx2 ↦ by linarith [hx1.2, hx2.1]
  have hunion := MeasureTheory.setIntegral_union hdisj measurableSet_Ioc
    hh_int.integrableOn hh_int.integrableOn
  linarith [MeasureTheory.setIntegral_le_integral
    (s := Set.Ioc (-5 : ℝ) (-3) ∪ Set.Ioc (3 : ℝ) 5) hh_int (Eventually.of_forall hh_nn)]
private lemma erratum3_scalarSample_Icc {x : ℝ} (hx : x ∈ Set.Icc (3 : ℝ) 5) :
    (500 / 9 : ℝ) * x ^ 3 ≤ erratum3_scalarSample x := by
  have hx_pos : 0 ≤ x := by linarith [hx.1]
  have hmax : x / 3 ≤ max (0 : ℝ) (x - 2) := by
    rw [max_eq_right (by linarith [hx.1])]; linarith [hx.1]
  unfold erratum3_scalarSample; rw [abs_of_nonneg hx_pos]
  calc (500 / 9 : ℝ) * x ^ 3 = (500 / 27) * 3 * x ^ 3 := by ring
    _ ≤ (500 / 27) * x * x ^ 3 := by nlinarith [pow_nonneg hx_pos 3, hx.1]
    _ = 500 * x * (x / 3) ^ 3 := by ring
    _ ≤ 500 * x * max (0 : ℝ) (x - 2) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmax 3) (by positivity)
private lemma integrable_gaussianReal_of_poly_bound {g : ℝ → ℝ} {C : ℝ} {k : ℕ}
    (hg_cont : Continuous g) (hg_bound : ∀ u, ‖g u‖ ≤ C * |u| ^ (2 * k)) :
    Integrable g (ProbabilityTheory.gaussianReal 0 1) ∧ Integrable
      (fun U : ParamSpace 1 ↦ g (U 0)) (ProbabilityTheory.stdGaussian (ParamSpace 1)) := by
  have hU : Integrable (fun U : ParamSpace 1 ↦ g (U 0))
      (ProbabilityTheory.stdGaussian (ParamSpace 1)) :=
    ((integrable_norm_pow_stdGaussian 1 (2 * k)).const_mul C).mono'
      (hg_cont.comp (PiLp.continuous_apply 2 _ 0)).aestronglyMeasurable
      (Eventually.of_forall fun U ↦ (hg_bound (U 0)).trans_eq
        (by rw [pow_mul, sq_abs, ← param1_norm_sq, ← pow_mul]))
  refine ⟨?_, hU⟩; rw [← map_coord0_stdGaussian]
  exact (integrable_map_measure hg_cont.aestronglyMeasurable
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).aemeasurable).2 hU
private lemma integrable_erratum3_scalarSample :
    Integrable erratum3_scalarSample (ProbabilityTheory.gaussianReal 0 1) ∧
      Integrable (fun U : ParamSpace 1 ↦ erratum3_scalarSample (U 0))
        (ProbabilityTheory.stdGaussian (ParamSpace 1)) :=
  integrable_gaussianReal_of_poly_bound (C := 500) (k := 2) erratum3_scalarSample_cont fun u ↦ by
    rw [Real.norm_of_nonneg (erratum3_scalarSample_nonneg u)]; exact erratum3_scalarSample_le u
private lemma integrable_erratum3_scalarSample_sq :
    Integrable (fun u ↦ erratum3_scalarSample u ^ 2) (ProbabilityTheory.gaussianReal 0 1) :=
  (integrable_gaussianReal_of_poly_bound (C := 250000) (k := 4) erratum3_scalarSample_sq_cont
    fun u ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le ((pow_le_pow_left₀
      (erratum3_scalarSample_nonneg u) (erratum3_scalarSample_le u) 2).trans_eq (by ring))).1

/-- Under `LiteralTwoStageAssumptions` on `erratum1_Θ` (`B_F = 1, L_{H,0} = 1, S = 1`), the
Gaussian second moment of `sampleCompGrad` at `0 ∈ erratum1_Θ` strictly exceeds
`4 * 1^2 * 1^2 * (1^2 + 2 * 1) = 12`. -/
theorem erratum3_sampleCompGrad_sq_gt :
    ∫ U : ParamSpace 1,
        ‖sampleCompGrad 1 erratum1_F erratum3_H (EuclideanSpace.single 0 1) 0 () U‖ ^ 2
          ∂(ProbabilityTheory.stdGaussian (ParamSpace 1)) >
      4 * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 * ((1 : ℝ) ^ 2 + 2 * 1) := by
  have heq : (fun U : ParamSpace 1 ↦
      ‖sampleCompGrad 1 erratum1_F erratum3_H (EuclideanSpace.single 0 1) 0 () U‖ ^ 2) =
      fun U ↦ erratum3_scalarSample (U 0) ^ 2 := by
    ext U; rw [param1_norm_sq, sampleCompGrad_erratum3_zero]
  rw [heq, integral_stdGaussian_coord0 erratum3_scalarSample_sq_cont]
  have htail := gaussianReal_tail_lower_bound (c := 250000 / 3)
    erratum3_scalarSample_sq_cont integrable_erratum3_scalarSample_sq
    (fun _ ↦ sq_nonneg _) (fun x ↦ by simp [erratum3_scalarSample]) (by positivity)
    (fun x hx ↦ by
      have hx3_ge : (27 : ℝ) ≤ x ^ 3 :=
        (by norm_num : (27 : ℝ) = 3 ^ 3).trans_le (pow_le_pow_left₀ (by norm_num) hx.1 3)
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (500 / 9 : ℝ) * x ^ 3)
        (erratum3_scalarSample_Icc hx) 2
      have hx3_nn : 0 ≤ x ^ 3 := pow_nonneg (by linarith [hx.1]) 3
      calc (250000 / 3 : ℝ) * x ^ 3 = (250000 / 81) * 27 * x ^ 3 := by ring
        _ ≤ (250000 / 81) * x ^ 3 * x ^ 3 := by nlinarith
        _ = ((500 / 9 : ℝ) * x ^ 3) ^ 2 := by ring
        _ ≤ erratum3_scalarSample x ^ 2 := hsq)
  linarith

/-- Under `LiteralTwoStageAssumptions` on `erratum1_Θ` (`B_F = 1, L_{H,1} = 1, S = 1, M = 1,
μ = 1`), the Gaussian zeroth-order bias `‖zoCompGrad ... - compGrad ...‖` at `0 ∈ erratum1_Θ`
strictly exceeds `2 * 1 * 1 * 1 * √(1 * 1) = 2`. -/
theorem erratum3_zoCompGrad_bias_gt :
    ‖zoCompGrad 1 erratum1_F erratum3_H (EuclideanSpace.single 0 1) 0 () -
        compGrad erratum1_F erratum3_H (EuclideanSpace.single 0 1) 0 ()‖ >
      2 * 1 * 1 * 1 * Real.sqrt (1 * 1) := by
  have hcomp0 : compGrad erratum1_F erratum3_H (EuclideanSpace.single 0 1) 0 () = 0 := by
    ext i; fin_cases i; rw [compGrad_apply, Fin.sum_univ_one, Fin.sum_univ_one,
      channelJacRe_apply, channelJacIm_apply, erratum3_fderiv_eq_zero_of_lt_two two_pos]; simp
  have hzo0 : zoCompGrad 1 erratum1_F erratum3_H (EuclideanSpace.single 0 1) 0 () 0 =
      ∫ u : ℝ, erratum3_scalarSample u ∂(ProbabilityTheory.gaussianReal 0 1) := by
    rw [zoCompGrad_apply, Fin.sum_univ_one, Fin.sum_univ_one, wirtingerCograd_erratum3_eq]
    have hre : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
    have him : (Complex.I * (1 / 2 : ℂ)).re = 0 := by simp
    rw [hre, him, mul_zero, add_zero, zoChannelJacRe_apply]
    have hint_fn : (fun U : ParamSpace 1 ↦
        (U 0 : ℂ) * (erratum3_H (0 + (1 : ℝ) • U) () 0 - erratum3_H (0 - (1 : ℝ) • U) () 0)) =
        fun U ↦ Complex.ofRealCLM (2 * erratum3_scalarSample (U 0)) := by
      ext U; simp only [zero_add, zero_sub, one_smul, erratum3_H_apply, PiLp.neg_apply,
        Complex.ofRealCLM_apply, ← Complex.ofReal_sub, ← Complex.ofReal_mul, erratum3_scalarSample]
      congr 1; rcases le_or_gt 0 (U 0) with hu | hu
      · rw [abs_of_nonneg hu, max_eq_left (by linarith : -U 0 - 2 ≤ 0)]; ring
      · rw [abs_of_neg hu, max_eq_left (by linarith : U 0 - 2 ≤ 0)]; ring
    rw [hint_fn, Complex.ofRealCLM.integral_comp_comm
        (integrable_erratum3_scalarSample.2.const_mul 2),
      Complex.ofRealCLM_apply, Complex.ofReal_re, integral_const_mul,
      integral_stdGaussian_coord0 erratum3_scalarSample_cont]; ring
  have htail := gaussianReal_tail_lower_bound (c := 500 / 9)
    erratum3_scalarSample_cont integrable_erratum3_scalarSample.1
    erratum3_scalarSample_nonneg (fun x ↦ by simp [erratum3_scalarSample]) (by positivity)
    (fun _ hx ↦ erratum3_scalarSample_Icc hx)
  rw [hcomp0, sub_zero, ← Real.sqrt_sq (norm_nonneg _), param1_norm_sq, Real.sqrt_sq_eq_abs, hzo0]
  have hrhs : 2 * (1 : ℝ) * 1 * 1 * Real.sqrt (1 * 1) = 2 := by norm_num
  rw [hrhs, abs_of_nonneg (by linarith)]; linarith

/-- Gaussian-tail counterexample under `LiteralTwoStageAssumptions`: restricting channel Lipschitz
moduli to compact `erratum1_Θ` allows cubic growth outside `erratum1_Θ`, violating both the
Gaussian second-moment bound and the smoothing-bias bound at `0 ∈ erratum1_Θ`. -/
theorem erratum3_counterexample :
    LiteralTwoStageAssumptions erratum1_F erratum3_W_set erratum1_Θ erratum3_H
      (Measure.dirac ()) id 1 1 1 (fun _ ↦ 1) ∧ (0 : ParamSpace 1) ∈ erratum1_Θ ∧
    (∀ z : SignalSpace 1, ∀ W ∈ erratum3_W_set, ‖wirtingerCograd erratum1_F W z‖ ≤ 1) ∧
    ∫ U : ParamSpace 1,
        ‖sampleCompGrad 1 erratum1_F erratum3_H (EuclideanSpace.single 0 1) 0 () U‖ ^ 2
          ∂(ProbabilityTheory.stdGaussian (ParamSpace 1)) >
      4 * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 * ((1 : ℝ) ^ 2 + 2 * 1) ∧
    ‖zoCompGrad 1 erratum1_F erratum3_H (EuclideanSpace.single 0 1) 0 () -
        compGrad erratum1_F erratum3_H (EuclideanSpace.single 0 1) 0 ()‖ >
      2 * 1 * 1 * 1 * Real.sqrt (1 * 1) :=
  ⟨erratum3_literalTwoStageAssumptions, erratum1_zero_mem, erratum3_wirtingerCograd_bound,
    erratum3_sampleCompGrad_sq_gt, erratum3_zoCompGrad_bias_gt⟩

end GaussianTailCounterexample

/-! ### 4. Dimension-Scaling Counterexample (`O(S ε^{-4})` vs. `O(√S ε^{-4})`) -/

section DimensionScalingCounterexample

/-- Closed unit Euclidean ball `closedBall 0 1` in `ParamSpace S`. -/
noncomputable def erratum4_Θ (S : ℕ) : Set (ParamSpace S) := Metric.closedBall 0 1
/-- Unfolding identity for `erratum4_Θ`. -/
theorem erratum4_Θ_def (S : ℕ) : erratum4_Θ S = Metric.closedBall (0 : ParamSpace S) 1 := by
  rw [erratum4_Θ]
/-- Open Euclidean ball `ball 0 2` of radius `2` containing `erratum4_Θ S`. -/
noncomputable def erratum4_U (S : ℕ) : Set (ParamSpace S) := Metric.ball 0 2
/-- Unfolding identity for `erratum4_U`. -/
theorem erratum4_U_def (S : ℕ) : erratum4_U S = Metric.ball (0 : ParamSpace S) 2 := by
  rw [erratum4_U]
/-- Singleton feasible beamformer set `{single 0 1}` in `SignalSpace 1`. -/
noncomputable def erratum4_W_set : Set (SignalSpace 1) := {EuclideanSpace.single 0 1}
/-- Unfolding identity for `erratum4_W_set`. -/
theorem erratum4_W_set_def :
    erratum4_W_set = ({EuclideanSpace.single 0 1} : Set (SignalSpace 1)) := by rw [erratum4_W_set]
/-- Scaled real inner-product utility `F(W, z) = 2 ⟪W, z⟫_ℝ` with unit Wirtinger cogradient norm
at `single 0 1`. -/
noncomputable def erratum4_F (W z : SignalSpace 1) : ℝ := 2 * ⟪W, z⟫_ℝ
/-- Unfolding identity for `erratum4_F`. -/
theorem erratum4_F_def : erratum4_F = fun W z : SignalSpace 1 ↦ 2 * ⟪W, z⟫_ℝ := by
  ext W z; rw [erratum4_F]
@[simp] theorem erratum4_F_apply (W z : SignalSpace 1) : erratum4_F W z = 2 * ⟪W, z⟫_ℝ := by
  rw [erratum4_F]
/-- First-coordinate linear channel `H(θ, _) = (θ_0 : ℂ)` on `ParamSpace S` for `1 ≤ S`. -/
noncomputable def erratum4_H {S : ℕ} (hS : 1 ≤ S) (θ : ParamSpace S) (_ : Unit) : SignalSpace 1 :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ (θ ⟨0, hS⟩ : ℂ)
/-- Unfolding identity for `erratum4_H`. -/
theorem erratum4_H_def {S : ℕ} (hS : 1 ≤ S) : erratum4_H hS = fun (θ : ParamSpace S) (_ : Unit) ↦
    WithLp.toLp 2 fun _ : Fin 1 ↦ (θ ⟨0, hS⟩ : ℂ) := by ext θ u k; rw [erratum4_H]
@[simp] theorem erratum4_H_apply {S : ℕ} (hS : 1 ≤ S) (θ : ParamSpace S) (u : Unit) (k : Fin 1) :
    erratum4_H hS θ u k = (θ ⟨0, hS⟩ : ℂ) := by rw [erratum4_H]
/-- Constant exact second-stage oracle returning the unique feasible beamformer `single 0 1`. -/
noncomputable def erratum4_exactOracle (S : ℕ) (_ : ParamSpace S) (_ : Unit) : SignalSpace 1 :=
  EuclideanSpace.single 0 1
/-- Unfolding identity for `erratum4_exactOracle`. -/
theorem erratum4_exactOracle_def (S : ℕ) :
    erratum4_exactOracle S = fun (_ : ParamSpace S) (_ : Unit) ↦ EuclideanSpace.single 0 1 := by
  ext θ u; rw [erratum4_exactOracle]
@[simp] theorem erratum4_exactOracle_apply (S : ℕ) (θ : ParamSpace S) (u : Unit) :
    erratum4_exactOracle S θ u = EuclideanSpace.single 0 1 := by rw [erratum4_exactOracle]

private lemma erratum4_H_eq_CLM {S : ℕ} (hS : 1 ≤ S) (θ : ParamSpace S) :
    erratum4_H hS θ () = coordChannelCLM ⟨0, hS⟩ 1 θ := by
  ext k; fin_cases k; simp [coordChannelCLM, smulVecCLM, paramCoordCLM]
private lemma erratum4_H_norm_le {S : ℕ} (hS : 1 ≤ S) (θ : ParamSpace S) :
    ‖erratum4_H hS θ ()‖ ≤ ‖θ‖ := by
  rw [signal1_norm, erratum4_H_apply, Complex.norm_real]; exact PiLp.norm_apply_le θ ⟨0, hS⟩
private lemma erratum4_secondStageVal_eq {S : ℕ} (hS : 1 ≤ S) (θ : ParamSpace S) :
    secondStageVal erratum4_F erratum4_W_set (erratum4_H hS) θ () = 2 * θ ⟨0, hS⟩ := by
  rw [secondStageVal_def, erratum4_W_set_def, Set.image_singleton, csSup_singleton]
  simp [PiLp.inner_apply]
private lemma erratum4_firstStageObj_eq {S : ℕ} (hS : 1 ≤ S) (θ : ParamSpace S) :
    firstStageObj erratum4_F erratum4_W_set (erratum4_H hS) (Measure.dirac ()) id θ =
      2 * θ ⟨0, hS⟩ := by rw [firstStageObj_def, integral_dirac, id_eq, erratum4_secondStageVal_eq]
private lemma contDiff_erratum4_F : ContDiff ℝ 2 (Function.uncurry erratum4_F) :=
  contDiff_const.mul (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := SignalSpace 1)).contDiff

/-- Full `TwoStageAssumptions` holds for every dimension `S ≥ 1` with dimension-independent
constants `B_H = 2, L_{H,0} = 1, L_{H,1} = 0, ρtilde = 1`. -/
theorem erratum4_twoStageAssumptions {S : ℕ} (hS : 1 ≤ S) :
    TwoStageAssumptions erratum4_F erratum4_W_set (erratum4_Θ S) (erratum4_U S)
      (erratum4_H hS) (Measure.dirac ()) id 2 1 0 (fun _ ↦ 1) :=
  { hF_contDiff := contDiff_erratum4_F
    hΘ_nonempty := by rw [erratum4_Θ_def]; exact Metric.nonempty_closedBall.2 zero_le_one
    hΘ_compact := by rw [erratum4_Θ_def]; exact isCompact_closedBall 0 1
    hΘ_convex := by rw [erratum4_Θ_def]; exact convex_closedBall 0 1
    hΘ_subset := by
      rw [erratum4_Θ_def, erratum4_U_def]; exact Metric.closedBall_subset_ball (by norm_num)
    hU_open := by rw [erratum4_U_def]; exact Metric.isOpen_ball
    hU_convex := by rw [erratum4_U_def]; exact convex_ball 0 2
    hW_nonempty := ⟨EuclideanSpace.single 0 1, by rw [erratum4_W_set_def]; rfl⟩
    hW_compact := by rw [erratum4_W_set_def]; exact isCompact_singleton
    hω_meas := measurable_id, hH_meas := fun _ ↦ measurable_const
    hH_bound := Eventually.of_forall fun _ θ hθ ↦ by
      rw [erratum4_U_def, Metric.mem_ball, dist_zero_right] at hθ
      exact (erratum4_H_norm_le hS θ).trans hθ.le
    hH_contDiff := Eventually.of_forall fun _ ↦ by
      rw [funext (erratum4_H_eq_CLM hS)]; exact (coordChannelCLM ⟨0, hS⟩ 1).contDiff
    hH_lip0 := Eventually.of_forall fun _ ↦ by
      refine LipschitzWith.of_dist_le_mul fun θ₁ θ₂ ↦ ?_
      have hsub : erratum4_H hS θ₁ () - erratum4_H hS θ₂ () = erratum4_H hS (θ₁ - θ₂) () := by
        simp [erratum4_H_eq_CLM hS, map_sub]
      simpa [dist_eq_norm, hsub] using erratum4_H_norm_le hS (θ₁ - θ₂)
    hL_H0_nonneg := zero_le_one
    hH_lip1 := Eventually.of_forall fun _ ↦ by
      rw [funext (erratum4_H_eq_CLM hS)]
      exact lipschitzWith_zero_fderiv_clm (coordChannelCLM ⟨0, hS⟩ 1)
    hL_H1_nonneg := le_rfl, hρtilde_pos := Eventually.of_forall fun _ ↦ one_pos
    hρtilde_int := integrable_const 1
    h_weakConcave := Eventually.of_forall fun _ ↦ by
      rw [NonsmoothOptimization.isWeaklyConcaveOn_iff]
      have hconv : Convex ℝ (erratum4_U S) := by rw [erratum4_U_def]; exact convex_ball 0 2
      refine (convexOn_inner_add_half_norm_sq hconv
        (EuclideanSpace.single ⟨0, hS⟩ (-2 : ℝ))).congr fun θ _ ↦ ?_
      dsimp only [id_eq]; rw [erratum4_secondStageVal_eq]; simp [PiLp.inner_apply]; ring }

/-- Uniform diameter bound `diam(erratum4_Θ S) ≤ 2` for every dimension `S`. -/
theorem erratum4_diam_le (S : ℕ) : Metric.diam (erratum4_Θ S) ≤ 2 := by
  rw [erratum4_Θ_def]; exact (Metric.diam_closedBall zero_le_one).trans_eq (by norm_num)
/-- The origin `0 : ParamSpace S` belongs to `erratum4_Θ S` for every dimension `S`. -/
theorem erratum4_zero_mem (S : ℕ) : (0 : ParamSpace S) ∈ erratum4_Θ S := by
  rw [erratum4_Θ_def]; exact Metric.mem_closedBall_self zero_le_one
private lemma wirtingerCograd_erratum4_eq (z : SignalSpace 1) :
    wirtingerCograd erratum4_F (EuclideanSpace.single 0 1) z 0 = (1 : ℂ) := by
  rw [wirtingerCograd_apply]; simpa using wirtingerDeriv_scaled_inner_single0 2 z
/-- Uniform Wirtinger cogradient bound `‖wirtingerCograd erratum4_F W z‖ ≤ 1` (`B_F = 1`) on
`erratum4_W_set`. -/
theorem erratum4_wirtingerCograd_bound (z : SignalSpace 1) :
    ∀ W ∈ erratum4_W_set, ‖wirtingerCograd erratum4_F W z‖ ≤ 1 := by
  rw [erratum4_W_set_def]; rintro W rfl; rw [signal1_norm, wirtingerCograd_erratum4_eq]; norm_num
/-- `1`-weak concavity of `firstStageObj` on `erratum4_Θ S` (`ρ = 1`) for every `S ≥ 1`. -/
theorem erratum4_weakConcave_firstStageObj {S : ℕ} (hS : 1 ≤ S) :
    NonsmoothOptimization.IsWeaklyConcaveOn 1 (erratum4_Θ S)
      (firstStageObj erratum4_F erratum4_W_set (erratum4_H hS) (Measure.dirac ()) id) := by
  rw [NonsmoothOptimization.isWeaklyConcaveOn_iff]
  have hconv : Convex ℝ (erratum4_Θ S) := by rw [erratum4_Θ_def]; exact convex_closedBall 0 1
  refine (convexOn_inner_add_half_norm_sq hconv
    (EuclideanSpace.single ⟨0, hS⟩ (-2 : ℝ))).congr fun θ _ ↦ ?_
  dsimp only; rw [erratum4_firstStageObj_eq]; simp [PiLp.inner_apply]; ring

private lemma erratum4_twoStageOptVal_eq {S : ℕ} (hS : 1 ≤ S) :
    twoStageOptVal erratum4_F erratum4_W_set (erratum4_Θ S) (erratum4_H hS)
      (Measure.dirac ()) id = 2 := by
  rw [twoStageOptVal_def]
  let z : ParamSpace S := EuclideanSpace.single ⟨0, hS⟩ (1 : ℝ)
  have hz_mem : z ∈ erratum4_Θ S := by
    rw [erratum4_Θ_def, Metric.mem_closedBall, dist_zero_right, norm_param_single]; norm_num
  have hz_val : firstStageObj erratum4_F erratum4_W_set (erratum4_H hS) (Measure.dirac ()) id z =
      2 := by rw [erratum4_firstStageObj_eq]; simp [z]
  have hle : ∀ θ ∈ erratum4_Θ S,
      firstStageObj erratum4_F erratum4_W_set (erratum4_H hS) (Measure.dirac ()) id θ ≤ 2 :=
    fun θ hθ ↦ by
      rw [erratum4_Θ_def, Metric.mem_closedBall, dist_zero_right] at hθ
      have ha : |θ ⟨0, hS⟩| ≤ ‖θ‖ := by simpa using PiLp.norm_apply_le θ ⟨0, hS⟩
      have hc : θ ⟨0, hS⟩ ≤ 1 := (le_abs_self _).trans (ha.trans hθ)
      rw [erratum4_firstStageObj_eq]; linarith
  exact le_antisymm
    (csSup_le ⟨_, Set.mem_image_of_mem _ hz_mem⟩ (Set.forall_mem_image.2 hle))
    (hz_val ▸ le_csSup ⟨2, Set.forall_mem_image.2 hle⟩ (Set.mem_image_of_mem _ hz_mem))

/-- Uniform Moreau-envelope initial suboptimality bound `φ^{1/2}(0) - (-twoStageOptVal) ≤ 2`
(`Δ_f = 2`) for every `S ≥ 1`. -/
theorem erratum4_initialGap_le {S : ℕ} (hS : 1 ≤ S) :
    constrainedMoreauEnv (erratum4_Θ S)
        (firstStageObj erratum4_F erratum4_W_set (erratum4_H hS) (Measure.dirac ()) id) (2 * 1) 0 -
      (-twoStageOptVal erratum4_F erratum4_W_set (erratum4_Θ S) (erratum4_H hS)
        (Measure.dirac ()) id) ≤ 2 := by
  have hA := erratum4_twoStageAssumptions hS
  have henv0 := constrainedMoreauEnv_le hA.hΘ_nonempty hA.hΘ_compact.isClosed
    (continuousOn_firstStageObj hA) (erratum4_weakConcave_firstStageObj hS)
    (by norm_num : (0 : ℝ) < 2 * 1) (by norm_num : (1 : ℝ) < 2 * 1) 0 (erratum4_zero_mem S)
  rw [erratum4_firstStageObj_eq, PiLp.zero_apply, mul_zero, neg_zero, sub_self, norm_zero,
    zero_pow two_ne_zero, mul_zero, add_zero] at henv0
  rw [erratum4_twoStageOptVal_eq hS]; linarith

/-- `erratum4_exactOracle S` is an exact zero-error `InexactOracle` (`err = 0`) for every `S ≥ 1`.
-/
theorem erratum4_inexactOracle {S : ℕ} (hS : 1 ≤ S) :
    InexactOracle erratum4_F erratum4_W_set (erratum4_Θ S) (erratum4_H hS)
      (Measure.dirac ()) id (erratum4_exactOracle S) (fun _ _ ↦ 0) where
  horacle_meas := measurable_const
  herr_meas := measurable_const
  horacle_mem := Eventually.of_forall fun _ _ _ ↦ by
    rw [erratum4_exactOracle_apply, erratum4_W_set_def]; rfl
  h_dist := Eventually.of_forall fun _ _ _ ↦ by
    refine (Metric.infDist_zero_of_mem ?_).le
    rw [mem_secondStageArgMax_iff, erratum4_exactOracle_apply, erratum4_W_set_def]
    exact ⟨rfl, isMaxOn_iff.2 fun _ hW ↦ by rw [Set.mem_singleton_iff.1 hW]⟩

/-- Averaged expected oracle error `avgExpectedOracleErr` vanishes identically under the zero-error
oracle `erratum4_exactOracle S`. -/
theorem erratum4_avgExpectedOracleErr_eq_zero {S : ℕ} (hS : 1 ≤ S) (T : ℕ) (μ η : ℝ)
    (θ₀ : ParamSpace S) :
    avgExpectedOracleErr T μ η (erratum4_Θ S) erratum4_F (erratum4_H hS) (Measure.dirac ()) id
      (erratum4_exactOracle S) (fun _ _ ↦ 0) θ₀ = 0 := by simp [avgExpectedOracleErr_apply]

private lemma sampleCompGrad_erratum4_eq {S : ℕ} (hS : 1 ≤ S) {μ : ℝ} (hμ : 0 < μ)
    (θ U : ParamSpace S) :
    sampleCompGrad μ erratum4_F (erratum4_H hS) (EuclideanSpace.single 0 1) θ () U =
      (2 * U ⟨0, hS⟩) • U := by
  rw [sampleCompGrad_eq_smul, Fin.sum_univ_one, Fin.sum_univ_one, wirtingerCograd_erratum4_eq]
  have hre : ((1 : ℂ)).re = 1 := rfl
  have him : (Complex.I * (1 : ℂ)).re = 0 := by simp
  rw [hre, him, mul_zero, add_zero, mul_one]
  have hdiff : (erratum4_H hS (θ + μ • U) () 0 - erratum4_H hS (θ - μ • U) () 0).re =
      2 * μ * U ⟨0, hS⟩ := by simp; ring
  rw [hdiff]; congr 1; field_simp [hμ.ne']
private lemma integral_coord_sq_stdGaussian {S : ℕ} (i : Fin S) :
    ∫ U : ParamSpace S, (U i) ^ 2 ∂(stdGaussian (ParamSpace S)) = 1 := by
  have heq : (fun U : ParamSpace S ↦ (U i) ^ 2) = fun U ↦ U i * paramCoordCLM i U := by
    ext U; simp [paramCoordCLM, sq]
  rw [heq, integral_coord_mul_eq_integral_fderiv_stdGaussian
    (paramCoordCLM i).differentiable (paramCoordCLM i).lipschitzWith i]
  have hfd : (fun U : ParamSpace S ↦ fderiv ℝ (paramCoordCLM i) U (EuclideanSpace.single i 1)) =
      fun _ ↦ (1 : ℝ) := by ext U; rw [(paramCoordCLM i).fderiv]; simp [paramCoordCLM]
  rw [hfd, integral_const, smul_eq_mul, probReal_univ, mul_one]
private lemma integrable_coord_sq_stdGaussian {S : ℕ} (i : Fin S) :
    Integrable (fun U : ParamSpace S ↦ (U i) ^ 2) (stdGaussian (ParamSpace S)) := by
  refine (integrable_norm_pow_stdGaussian S 2).mono'
    ((PiLp.continuous_apply 2 (fun _ : Fin S ↦ ℝ) i).pow 2).aestronglyMeasurable
    (Eventually.of_forall fun U ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using PiLp.norm_apply_le U i) 2
private lemma integral_norm_sq_stdGaussian (S : ℕ) :
    ∫ U : ParamSpace S, ‖U‖ ^ 2 ∂(stdGaussian (ParamSpace S)) = (S : ℝ) := by
  have heq : (fun U : ParamSpace S ↦ ‖U‖ ^ 2) = fun U ↦ ∑ i : Fin S, (U i) ^ 2 := by
    ext U; simp [EuclideanSpace.norm_sq_eq]
  rw [heq, (integral_sum_eq Finset.univ (fun i _ ↦ integrable_coord_sq_stdGaussian i)).2]
  simp [integral_coord_sq_stdGaussian]
private lemma integrable_norm_sampleDir {S : ℕ} (hS : 1 ≤ S) :
    Integrable (fun U : ParamSpace S ↦ ‖(2 * U ⟨0, hS⟩) • U‖) (stdGaussian (ParamSpace S)) := by
  let i0 : Fin S := ⟨0, hS⟩
  have hcont : Continuous (fun U : ParamSpace S ↦ ‖(2 * U i0) • U‖) :=
    ((continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin S ↦ ℝ) i0)).smul
      continuous_id).norm
  refine ((integrable_norm_pow_stdGaussian S 2).const_mul 2).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun U ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _), norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_pos two_pos, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (by simpa using PiLp.norm_apply_le U i0)
      (norm_nonneg U)).trans_eq (sq ‖U‖).symm) zero_le_two
private lemma integral_norm_sampleDir_le {S : ℕ} (hS : 1 ≤ S) :
    ∫ U : ParamSpace S, ‖(2 * U ⟨0, hS⟩) • U‖ ∂(stdGaussian (ParamSpace S)) ≤ 2 * √(S : ℝ) := by
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hsqrt_pos : 0 < √(S : ℝ) := Real.sqrt_pos.2 hS_pos
  have hpt : ∀ U : ParamSpace S,
      ‖(2 * U ⟨0, hS⟩) • U‖ ≤ √(S : ℝ) * (U ⟨0, hS⟩) ^ 2 + (1 / √(S : ℝ)) * ‖U‖ ^ 2 := fun U ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
    have hmul : √(S : ℝ) * (2 * |U ⟨0, hS⟩| * ‖U‖) ≤
        √(S : ℝ) * (√(S : ℝ) * (U ⟨0, hS⟩) ^ 2 + (1 / √(S : ℝ)) * ‖U‖ ^ 2) := by
      have hr : √(S : ℝ) * (√(S : ℝ) * (U ⟨0, hS⟩) ^ 2 + (1 / √(S : ℝ)) * ‖U‖ ^ 2) =
          √(S : ℝ) ^ 2 * (U ⟨0, hS⟩) ^ 2 + ‖U‖ ^ 2 := by field_simp [hsqrt_pos.ne']
      rw [hr]; nlinarith [sq_nonneg (√(S : ℝ) * |U ⟨0, hS⟩| - ‖U‖), sq_abs (U ⟨0, hS⟩)]
    exact le_of_mul_le_mul_left hmul hsqrt_pos
  have hint_rhs : Integrable
      (fun U : ParamSpace S ↦ √(S : ℝ) * (U ⟨0, hS⟩) ^ 2 + (1 / √(S : ℝ)) * ‖U‖ ^ 2)
      (stdGaussian (ParamSpace S)) :=
    ((integrable_coord_sq_stdGaussian ⟨0, hS⟩).const_mul _).add
      ((integrable_norm_pow_stdGaussian S 2).const_mul _)
  calc ∫ U : ParamSpace S, ‖(2 * U ⟨0, hS⟩) • U‖ ∂(stdGaussian (ParamSpace S))
      ≤ ∫ U : ParamSpace S, (√(S : ℝ) * (U ⟨0, hS⟩) ^ 2 + (1 / √(S : ℝ)) * ‖U‖ ^ 2)
          ∂(stdGaussian (ParamSpace S)) := integral_mono (integrable_norm_sampleDir hS) hint_rhs hpt
    _ = √(S : ℝ) * (∫ U : ParamSpace S, (U ⟨0, hS⟩) ^ 2 ∂(stdGaussian (ParamSpace S))) +
          (1 / √(S : ℝ)) * (∫ U : ParamSpace S, ‖U‖ ^ 2 ∂(stdGaussian (ParamSpace S))) := by
        rw [integral_add ((integrable_coord_sq_stdGaussian ⟨0, hS⟩).const_mul _)
          ((integrable_norm_pow_stdGaussian S 2).const_mul _), integral_const_mul,
          integral_const_mul]
    _ = 2 * √(S : ℝ) := by
        rw [integral_coord_sq_stdGaussian, integral_norm_sq_stdGaussian, mul_one]
        have hdiv : (1 / √(S : ℝ)) * (S : ℝ) = √(S : ℝ) := by
          rw [one_div, inv_mul_eq_iff_eq_mul₀ hsqrt_pos.ne', Real.mul_self_sqrt hS_pos.le]
        linarith
private lemma norm_izosgaStep_erratum4_le {S : ℕ} (hS : 1 ≤ S) {μ η : ℝ} (hμ : 0 < μ)
    (hη : 0 ≤ η) (θ : ParamSpace S) (u : Unit) (U : ParamSpace S) :
    ‖izosgaStep μ η (erratum4_Θ S) erratum4_F (erratum4_H hS) id (erratum4_exactOracle S)
        θ u U‖ ≤ ‖θ‖ + η * ‖(2 * U ⟨0, hS⟩) • U‖ := by
  rw [izosgaStep_apply, erratum4_exactOracle_apply, id_eq, sampleCompGrad_erratum4_eq hS hμ]
  set v := θ + η • ((2 * U ⟨0, hS⟩) • U)
  have hproj0 : Optimization.metricProj (erratum4_Θ S) 0 = 0 :=
    Optimization.metricProj_eq_self (erratum4_zero_mem S)
  have hlip := (Optimization.lipschitzWith_one_metricProj (erratum4_Θ S)).dist_le_mul v 0
  rw [hproj0, NNReal.coe_one, one_mul, dist_zero_right, dist_zero_right] at hlip
  exact hlip.trans ((norm_add_le θ _).trans (by rw [norm_smul, Real.norm_of_nonneg hη]))
private lemma norm_izosgaIterate_erratum4_le {S T : ℕ} (hS : 1 ≤ S) {μ η : ℝ} (hμ : 0 < μ)
    (hη : 0 ≤ η) (path : SamplePath T Unit S) {k : ℕ} (hk_le : k ≤ T + 1) :
    ‖izosgaIterate μ η (erratum4_Θ S) erratum4_F (erratum4_H hS) id (erratum4_exactOracle S)
        0 path k‖ ≤
      η * ∑ s ∈ Finset.univ.filter (fun s : Fin (T + 1) ↦ (s : ℕ) < k),
        ‖(2 * (path s).2 ⟨0, hS⟩) • (path s).2‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : k < T + 1 := Nat.lt_of_succ_le hk_le
    have ih' := ih hk.le
    rw [izosgaIterate_succ_of_lt _ _ _ _ _ _ _ _ _ hk]
    have hstep := norm_izosgaStep_erratum4_le hS hμ hη
      (izosgaIterate μ η (erratum4_Θ S) erratum4_F (erratum4_H hS) id
        (erratum4_exactOracle S) 0 path k) (path ⟨k, hk⟩).1 (path ⟨k, hk⟩).2
    have hfilt : Finset.univ.filter (fun s : Fin (T + 1) ↦ (s : ℕ) < k + 1) =
        insert (⟨k, hk⟩ : Fin (T + 1))
          (Finset.univ.filter (fun s : Fin (T + 1) ↦ (s : ℕ) < k)) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    have hnot_mem : (⟨k, hk⟩ : Fin (T + 1)) ∉
        Finset.univ.filter (fun s : Fin (T + 1) ↦ (s : ℕ) < k) := by simp
    rw [hfilt, Finset.sum_insert hnot_mem, mul_add]; linarith
private lemma expected_norm_izosgaIterate_erratum4_le {S T : ℕ} (hS : 1 ≤ S) {μ η : ℝ}
    (hμ : 0 < μ) (hη : 0 ≤ η) :
    ∫ q, ‖izosgaIterate μ η (erratum4_Θ S) erratum4_F (erratum4_H hS) id (erratum4_exactOracle S)
          0 q.1 q.2‖ ∂(jointMeasure (Measure.dirac ()) T S) ≤
      η * ((T : ℝ) + 1) * (2 * √(S : ℝ)) := by
  have hA := erratum4_twoStageAssumptions hS; have horacle := erratum4_inexactOracle hS
  let P0 : Measure Unit := Measure.dirac ()
  have hmp_coord : ∀ s : Fin (T + 1), MeasurePreserving (fun path : SamplePath T Unit S ↦
      (path s).2) (pathMeasure P0 T S) (stdGaussian (ParamSpace S)) := fun s ↦ by
    rw [pathMeasure_def]
    exact (measurePreserving_snd (μ := P0) (ν := stdGaussian (ParamSpace S))).comp
      (measurePreserving_eval (fun _ : Fin (T + 1) ↦ P0.prod (stdGaussian (ParamSpace S))) s)
  have hs_sum := integral_sum_eq (Finset.univ : Finset (Fin (T + 1))) fun s _ ↦
    (hmp_coord s).integrable_comp_of_integrable (integrable_norm_sampleDir hS)
  have hpath_int : ∀ t : Fin (T + 1), Integrable (fun path : SamplePath T Unit S ↦
      ‖izosgaIterate μ η (erratum4_Θ S) erratum4_F (erratum4_H hS) id
        (erratum4_exactOracle S) 0 path t‖) (pathMeasure P0 T S) := fun t ↦ by
    refine Integrable.of_bound (continuous_norm.comp_aestronglyMeasurable
      (aestronglyMeasurable_izosgaIterate hA horacle μ η 0 t)) 1 (Eventually.of_forall fun p ↦ ?_)
    have hmem := izosgaIterate_mem μ η hA.hΘ_nonempty hA.hΘ_compact.isClosed hA.hΘ_convex
      erratum4_F (erratum4_H hS) id (erratum4_exactOracle S) (erratum4_zero_mem S) p t
    rw [erratum4_Θ_def, Metric.mem_closedBall, dist_zero_right] at hmem
    rwa [Real.norm_of_nonneg (norm_nonneg _)]
  have hpath_le : ∀ t : Fin (T + 1), ∫ path, ‖izosgaIterate μ η (erratum4_Θ S) erratum4_F
      (erratum4_H hS) id (erratum4_exactOracle S) 0 path t‖ ∂(pathMeasure P0 T S) ≤
        η * ((T : ℝ) + 1) * (2 * √(S : ℝ)) := fun t ↦ by
    have hdom : ∀ path : SamplePath T Unit S, ‖izosgaIterate μ η (erratum4_Θ S) erratum4_F
        (erratum4_H hS) id (erratum4_exactOracle S) 0 path t‖ ≤
          η * ∑ s : Fin (T + 1), ‖(2 * (path s).2 ⟨0, hS⟩) • (path s).2‖ := fun path ↦
      (norm_izosgaIterate_erratum4_le hS hμ hη path t.isLt.le).trans
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun _ _ _ ↦ norm_nonneg _) hη)
    calc ∫ path, ‖izosgaIterate μ η (erratum4_Θ S) erratum4_F (erratum4_H hS) id
            (erratum4_exactOracle S) 0 path t‖ ∂(pathMeasure P0 T S)
        ≤ ∫ path, (η * ∑ s : Fin (T + 1), ‖(2 * (path s).2 ⟨0, hS⟩) • (path s).2‖)
            ∂(pathMeasure P0 T S) := integral_mono (hpath_int t) (hs_sum.1.const_mul η) hdom
      _ = η * ∑ s : Fin (T + 1),
            ∫ path, ‖(2 * (path s).2 ⟨0, hS⟩) • (path s).2‖ ∂(pathMeasure P0 T S) := by
          rw [integral_const_mul]; exact congrArg (η * ·) hs_sum.2
      _ ≤ η * ∑ _ : Fin (T + 1), (2 * √(S : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ ?_) hη
          let g : ParamSpace S → ℝ := fun U ↦ ‖(2 * U ⟨0, hS⟩) • U‖
          have hg : Continuous g :=
            ((continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin S ↦ ℝ) _)).smul
              continuous_id).norm
          change ∫ path, g ((path s).2) ∂(pathMeasure P0 T S) ≤ 2 * √(S : ℝ)
          rw [← integral_map (hmp_coord s).measurable.aemeasurable hg.aestronglyMeasurable,
            (hmp_coord s).map_eq]
          exact integral_norm_sampleDir_le hS
      _ = η * ((T : ℝ) + 1) * (2 * √(S : ℝ)) := by simp; ring
  rw [integral_jointMeasure_izosgaIterate μ η (erratum4_Θ S) erratum4_F (erratum4_H hS) id
    (erratum4_exactOracle S) 0 (fun u ↦ ‖u‖) hpath_int]
  calc (1 / ((T : ℝ) + 1)) * ∑ t : Fin (T + 1), ∫ path, ‖izosgaIterate μ η (erratum4_Θ S)
          erratum4_F (erratum4_H hS) id (erratum4_exactOracle S) 0 path t‖ ∂(pathMeasure P0 T S)
      ≤ (1 / ((T : ℝ) + 1)) * ∑ _ : Fin (T + 1), (η * ((T : ℝ) + 1) * (2 * √(S : ℝ))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ hpath_le t) (by positivity)
    _ = η * ((T : ℝ) + 1) * (2 * √(S : ℝ)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]
        have hT_pos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
        field_simp [hT_pos.ne']
private lemma norm_gradient_moreau_erratum4_ge {S : ℕ} (hS : 1 ≤ S) {u : ParamSpace S}
    (hu : u ∈ erratum4_Θ S) :
    1 - 20 * ‖u‖ ≤ ‖∇ (constrainedMoreauEnv (erratum4_Θ S)
      (firstStageObj erratum4_F erratum4_W_set (erratum4_H hS) (Measure.dirac ()) id)
      (2 * 1)) u‖ := by
  have hA := erratum4_twoStageAssumptions hS; have hfc := continuousOn_firstStageObj hA
  have hfwc := erratum4_weakConcave_firstStageObj hS
  have hρbar : (0 : ℝ) < 2 * 1 := by norm_num
  have hρlt : (1 : ℝ) < 2 * 1 := by norm_num
  set f := firstStageObj erratum4_F erratum4_W_set (erratum4_H hS) (Measure.dirac ()) id
  set p := constrainedProx (erratum4_Θ S) f (2 * 1) u; set r := ‖u - p‖
  have hu_le : ‖u‖ ≤ 1 := by rwa [erratum4_Θ_def, Metric.mem_closedBall, dist_zero_right] at hu
  have hu_nn : 0 ≤ ‖u‖ := norm_nonneg u
  rw [gradient_constrainedMoreauEnv hA.hΘ_nonempty hA.hΘ_compact.isClosed hfc hfwc hρbar hρlt u,
    norm_smul, Real.norm_of_nonneg hρbar.le, show (2 * 1 : ℝ) * r = 2 * r by ring]
  let z : ParamSpace S := EuclideanSpace.single ⟨0, hS⟩ (1 : ℝ)
  have hz_norm : ‖z‖ = 1 := by rw [norm_param_single]; norm_num
  have hz_mem : z ∈ erratum4_Θ S := by
    rw [erratum4_Θ_def, Metric.mem_closedBall, dist_zero_right, hz_norm]
  have henv_eq : constrainedMoreauEnv (erratum4_Θ S) f (2 * 1) u = -f p + ((2 * 1) / 2) * r ^ 2 :=
    constrainedMoreauEnv_eq hA.hΘ_nonempty hA.hΘ_compact.isClosed hfc hfwc hρbar hρlt u
  have henv_le := constrainedMoreauEnv_le hA.hΘ_nonempty hA.hΘ_compact.isClosed hfc hfwc
    hρbar hρlt u hz_mem
  rw [show f z = 2 by dsimp [f]; rw [erratum4_firstStageObj_eq]; simp [z]] at henv_le
  have huz : ‖u - z‖ ≤ ‖u‖ + 1 := (norm_sub_le u z).trans_eq (by rw [hz_norm])
  have huz_sq : ‖u - z‖ ^ 2 ≤ 1 + 3 * ‖u‖ := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg (u - z)) huz 2]
  have hfp_le : f p ≤ 2 * (‖u‖ + r) := by
    have hp_norm : ‖p‖ ≤ ‖u‖ + r :=
      (congrArg norm (sub_sub_cancel u p).symm).trans_le (norm_sub_le u (u - p))
    have hp0 : p ⟨0, hS⟩ ≤ ‖p‖ :=
      (le_abs_self _).trans (by simpa using PiLp.norm_apply_le p ⟨0, hS⟩)
    dsimp [f]; rw [erratum4_firstStageObj_eq]; linarith
  have h1mr_sq : (1 - r) ^ 2 ≤ 5 * ‖u‖ := by nlinarith
  by_cases hr : 1 / 2 ≤ r <;> [linarith; nlinarith]
private lemma tuned_drift_erratum4_le_one_fiftieth {S T : ℕ} (hS : 1 ≤ S)
    (hTS : (T : ℝ) + 1 ≤ (1 / 5000) * (S : ℝ)) :
    izosgaTunedStepsize 2 1 1 1 T S * ((T : ℝ) + 1) * (2 * √(S : ℝ)) ≤ 1 / 50 := by
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hT_pos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  set η := izosgaTunedStepsize 2 1 1 1 T S; set M := η * ((T : ℝ) + 1) * (2 * √(S : ℝ))
  have hη_nn : 0 ≤ η := by dsimp [η]; rw [izosgaTunedStepsize_apply]; exact Real.sqrt_nonneg _
  have hη_sq : η ^ 2 ≤ 2 / ((4 * (S : ℝ) ^ 2) * ((T : ℝ) + 1)) := by
    dsimp [η]; rw [izosgaTunedStepsize_apply]
    have hden_pos : 0 < (4 * (S : ℝ) ^ 2) * ((T : ℝ) + 1) := by positivity
    have hden_le : (4 * (S : ℝ) ^ 2) * ((T : ℝ) + 1) ≤ izosgaC2 1 1 S * 1 * ((T : ℝ) + 1) := by
      rw [mul_one, izosgaC2_apply]; exact mul_le_mul_of_nonneg_right (by nlinarith) hT_pos.le
    rw [Real.sq_sqrt (div_nonneg zero_le_two (hden_pos.le.trans hden_le))]
    exact div_le_div_of_nonneg_left zero_le_two hden_pos hden_le
  have hM_nn : 0 ≤ M := by positivity
  have hM_sq : M ^ 2 ≤ (1 / 50 : ℝ) ^ 2 := by
    calc M ^ 2 = η ^ 2 * (4 * ((T : ℝ) + 1) ^ 2 * (S : ℝ)) := by
          dsimp [M]; rw [show (η * ((T : ℝ) + 1) * (2 * √(S : ℝ))) ^ 2 =
            η ^ 2 * (4 * ((T : ℝ) + 1) ^ 2 * √(S : ℝ) ^ 2) by ring, Real.sq_sqrt hS_pos.le]
      _ ≤ (2 / ((4 * (S : ℝ) ^ 2) * ((T : ℝ) + 1))) * (4 * ((T : ℝ) + 1) ^ 2 * (S : ℝ)) :=
          mul_le_mul_of_nonneg_right hη_sq (by positivity)
      _ = 2 * (((T : ℝ) + 1) / (S : ℝ)) := by field_simp [hS_pos.ne', hT_pos.ne']
      _ ≤ 2 * (1 / 5000) :=
          mul_le_mul_of_nonneg_left ((div_le_iff₀ hS_pos).2 (by linarith)) zero_le_two
      _ = (1 / 50 : ℝ) ^ 2 := by norm_num
  nlinarith

/-- **Constructive dimension-scaling counterexample**: for every constant `C > 0`, there exists a
dimension `S ≥ 1` (with nonempty horizon range `T₀ > 0` satisfying
`(1 / 2) C √S (1 / 2)^{-4} ≤ T₀ + 1 ≤ C √S (1 / 2)^{-4}`) on which `TwoStageAssumptions` and exact
zero-error `InexactOracle` hold with `S`-independent constants, yet for **every** horizon `T : ℕ`
satisfying `T + 1 ≤ C √S (1 / 2)^{-4}` and every smoothing parameter `μ > 0`, the expected Moreau
stationarity residual under the tuned variance-scaled stepsize strictly exceeds `1 / 2`. -/
theorem erratum4_exists_dimension_violation (C : ℝ) (hC : 0 < C) :
    ∃ (S : ℕ) (hS : 1 ≤ S) (T₀ : ℕ), 0 < T₀ ∧
      (1 / 2 : ℝ) * (C * √(S : ℝ) * (1 / 2 : ℝ) ^ (-4 : ℤ)) ≤ (T₀ : ℝ) + 1 ∧
      (T₀ : ℝ) + 1 ≤ C * √(S : ℝ) * (1 / 2 : ℝ) ^ (-4 : ℤ) ∧
      TwoStageAssumptions erratum4_F erratum4_W_set (erratum4_Θ S) (erratum4_U S)
        (erratum4_H hS) (Measure.dirac ()) id 2 1 0 (fun _ ↦ 1) ∧
      InexactOracle erratum4_F erratum4_W_set (erratum4_Θ S) (erratum4_H hS)
        (Measure.dirac ()) id (erratum4_exactOracle S) (fun _ _ ↦ 0) ∧
      ∀ (T : ℕ), (T : ℝ) + 1 ≤ C * √(S : ℝ) * (1 / 2 : ℝ) ^ (-4 : ℤ) → ∀ {μ : ℝ}, 0 < μ →
        (1 / 2 : ℝ) < ∫ q, ‖∇ (constrainedMoreauEnv (erratum4_Θ S)
            (firstStageObj erratum4_F erratum4_W_set (erratum4_H hS) (Measure.dirac ()) id) (2 * 1))
          (izosgaIterate μ (izosgaTunedStepsize 2 1 1 1 T S) (erratum4_Θ S) erratum4_F
            (erratum4_H hS) id (erratum4_exactOracle S) 0 q.1 q.2)‖
          ∂(jointMeasure (Measure.dirac ()) T S) := by
  let B : ℝ := max ((80000 * C) ^ 2) ((1 / C) ^ 2); let S : ℕ := Nat.floor B + 1
  have hS : 1 ≤ S := Nat.le_add_left 1 _
  have hB_le_S : B ≤ (S : ℝ) := by exact_mod_cast (Nat.lt_floor_add_one B).le
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hsqrt_ge1 : 80000 * C ≤ √(S : ℝ) := Real.le_sqrt_of_sq_le ((le_max_left _ _).trans hB_le_S)
  have hsqrt_ge2 : 1 / C ≤ √(S : ℝ) := Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hB_le_S)
  have hpow16 : (1 / 2 : ℝ) ^ (-4 : ℤ) = 16 := by norm_num
  let K : ℝ := C * √(S : ℝ) * (1 / 2 : ℝ) ^ (-4 : ℤ)
  have hK_ge16 : 16 ≤ K := by
    dsimp [K]; rw [hpow16]
    have hm := mul_le_mul_of_nonneg_left hsqrt_ge2 hC.le
    rw [mul_one_div_cancel hC.ne'] at hm; linarith
  let T₀ : ℕ := Nat.floor K - 1
  have hN₀_ge16 : 16 ≤ Nat.floor K := (Nat.le_floor_iff (by linarith)).2 hK_ge16
  have hT₀_cast : (T₀ : ℝ) + 1 = (Nat.floor K : ℝ) := by exact_mod_cast (by omega : T₀ + 1 = _)
  refine ⟨S, hS, T₀, by omega,
    by change (1 / 2 : ℝ) * K ≤ (T₀ : ℝ) + 1; linarith [hT₀_cast, Nat.lt_floor_add_one K],
    hT₀_cast.trans_le (Nat.floor_le (by linarith)), erratum4_twoStageAssumptions hS,
    erratum4_inexactOracle hS, fun T hT {μ} hμ ↦ ?_⟩
  have hTS : (T : ℝ) + 1 ≤ (1 / 5000) * (S : ℝ) := by
    rw [hpow16] at hT
    have hm := mul_le_mul_of_nonneg_right hsqrt_ge1 (Real.sqrt_nonneg (S : ℝ))
    rw [Real.mul_self_sqrt hS_pos.le] at hm; linarith
  have hA := erratum4_twoStageAssumptions hS; have horacle := erratum4_inexactOracle hS
  let η := izosgaTunedStepsize 2 1 1 1 T S
  have hη_nn : 0 ≤ η := by dsimp [η]; rw [izosgaTunedStepsize_apply]; exact Real.sqrt_nonneg _
  let f := firstStageObj erratum4_F erratum4_W_set (erratum4_H hS) (Measure.dirac ()) id
  let iter := fun q : SamplePath T Unit S × Fin (T + 1) ↦
    izosgaIterate μ η (erratum4_Θ S) erratum4_F (erratum4_H hS) id
      (erratum4_exactOracle S) 0 q.1 q.2
  have hint_norm : Integrable (fun q ↦ ‖iter q‖) (jointMeasure (Measure.dirac ()) T S) :=
    integrable_jointMeasure_continuous_izosgaIterate hA horacle μ η (erratum4_zero_mem S)
      continuous_norm
  have hint_grad : Integrable (fun q ↦ ‖∇ (constrainedMoreauEnv (erratum4_Θ S) f (2 * 1)) (iter q)‖)
      (jointMeasure (Measure.dirac ()) T S) :=
    integrable_jointMeasure_continuous_izosgaIterate hA horacle μ η (erratum4_zero_mem S)
      (continuous_gradient_constrainedMoreauEnv hA.hΘ_nonempty hA.hΘ_compact.isClosed
        (continuousOn_firstStageObj hA) (erratum4_weakConcave_firstStageObj hS)
        (by norm_num) (by norm_num)).norm
  have hint_mono := integral_mono ((integrable_const (1 : ℝ)).sub (hint_norm.const_mul 20))
    hint_grad fun q ↦ norm_gradient_moreau_erratum4_ge hS (izosgaIterate_mem μ η hA.hΘ_nonempty
      hA.hΘ_compact.isClosed hA.hΘ_convex erratum4_F (erratum4_H hS) id (erratum4_exactOracle S)
      (erratum4_zero_mem S) q.1 q.2)
  change ∫ q, ((1 : ℝ) - 20 * ‖iter q‖) ∂(jointMeasure (Measure.dirac ()) T S) ≤ _ at hint_mono
  rw [integral_sub (integrable_const 1) (hint_norm.const_mul 20), integral_const, smul_eq_mul,
    probReal_univ, one_mul, integral_const_mul] at hint_mono
  have hexp_le : ∫ q, ‖iter q‖ ∂(jointMeasure (Measure.dirac ()) T S) ≤ 1 / 50 :=
    (expected_norm_izosgaIterate_erratum4_le hS hμ hη_nn).trans
      (tuned_drift_erratum4_le_one_fiftieth hS hTS)
  calc (1 / 2 : ℝ) < 1 - 20 * (1 / 50) := by norm_num
    _ ≤ 1 - 20 * ∫ q, ‖iter q‖ ∂(jointMeasure (Measure.dirac ()) T S) :=
        sub_le_sub_left (mul_le_mul_of_nonneg_left hexp_le (by positivity)) 1
    _ ≤ ∫ q, ‖∇ (constrainedMoreauEnv (erratum4_Θ S) f (2 * 1)) (iter q)‖
          ∂(jointMeasure (Measure.dirac ()) T S) := hint_mono

/-- Refutation of uniform `O(√S ε^{-4})` iteration complexity at `ε = 1 / 2`: there is no positive
constant `C > 0` such that `T + 1 ≤ C √S (1 / 2)^{-4}` guarantees expected Moreau-envelope
gradient norm `≤ 1 / 2` across all dimensions `S ≥ 1`. -/
theorem erratum4_not_sqrt_dim_complexity :
    ¬ ∃ C > 0, ∀ (S : ℕ) (hS : 1 ≤ S) (T : ℕ),
      (T : ℝ) + 1 ≤ C * √(S : ℝ) * (1 / 2 : ℝ) ^ (-4 : ℤ) → ∀ {μ : ℝ}, 0 < μ →
        ∫ q, ‖∇ (constrainedMoreauEnv (erratum4_Θ S)
            (firstStageObj erratum4_F erratum4_W_set (erratum4_H hS) (Measure.dirac ()) id) (2 * 1))
          (izosgaIterate μ (izosgaTunedStepsize 2 1 1 1 T S) (erratum4_Θ S) erratum4_F
            (erratum4_H hS) id (erratum4_exactOracle S) 0 q.1 q.2)‖
          ∂(jointMeasure (Measure.dirac ()) T S) ≤ (1 / 2 : ℝ) := by
  rintro ⟨C, hC, hrate⟩
  obtain ⟨S, hS, T₀, -, -, hT₀_le, -, -, hviol⟩ := erratum4_exists_dimension_violation C hC
  linarith [hrate S hS T₀ hT₀_le one_pos, hviol T₀ hT₀_le one_pos]

/-- Combined dimension-scaling counterexample under `TwoStageAssumptions` and exact zero-error
`InexactOracle`: all regularity constants and initial-gap bounds hold uniformly in `S ≥ 1`, yet no
`O(√S ε^{-4})` iteration budget achieves `𝔼[‖∇ φ^{1/2}(θ_{t*})‖] ≤ 1 / 2`. -/
theorem erratum4_counterexample :
    (∀ (S : ℕ) (hS : 1 ≤ S),
      TwoStageAssumptions erratum4_F erratum4_W_set (erratum4_Θ S) (erratum4_U S)
        (erratum4_H hS) (Measure.dirac ()) id 2 1 0 (fun _ ↦ 1) ∧
      Metric.diam (erratum4_Θ S) ≤ 2 ∧ (0 : ParamSpace S) ∈ erratum4_Θ S ∧
      (∀ z : SignalSpace 1, ∀ W ∈ erratum4_W_set, ‖wirtingerCograd erratum4_F W z‖ ≤ 1) ∧
      NonsmoothOptimization.IsWeaklyConcaveOn 1 (erratum4_Θ S)
        (firstStageObj erratum4_F erratum4_W_set (erratum4_H hS) (Measure.dirac ()) id) ∧
      constrainedMoreauEnv (erratum4_Θ S)
          (firstStageObj erratum4_F erratum4_W_set (erratum4_H hS) (Measure.dirac ()) id) (2 * 1)
          0 - (-twoStageOptVal erratum4_F erratum4_W_set (erratum4_Θ S) (erratum4_H hS)
          (Measure.dirac ()) id) ≤ 2 ∧
      InexactOracle erratum4_F erratum4_W_set (erratum4_Θ S) (erratum4_H hS)
        (Measure.dirac ()) id (erratum4_exactOracle S) (fun _ _ ↦ 0) ∧
      ∀ (T : ℕ) (μ η : ℝ) (θ₀ : ParamSpace S),
        avgExpectedOracleErr T μ η (erratum4_Θ S) erratum4_F (erratum4_H hS) (Measure.dirac ()) id
          (erratum4_exactOracle S) (fun _ _ ↦ 0) θ₀ = 0) ∧
    (¬ ∃ C > 0, ∀ (S : ℕ) (hS : 1 ≤ S) (T : ℕ),
      (T : ℝ) + 1 ≤ C * √(S : ℝ) * (1 / 2 : ℝ) ^ (-4 : ℤ) → ∀ {μ : ℝ}, 0 < μ →
        ∫ q, ‖∇ (constrainedMoreauEnv (erratum4_Θ S)
            (firstStageObj erratum4_F erratum4_W_set (erratum4_H hS) (Measure.dirac ()) id) (2 * 1))
          (izosgaIterate μ (izosgaTunedStepsize 2 1 1 1 T S) (erratum4_Θ S) erratum4_F
            (erratum4_H hS) id (erratum4_exactOracle S) 0 q.1 q.2)‖
          ∂(jointMeasure (Measure.dirac ()) T S) ≤ (1 / 2 : ℝ)) ∧
    (∀ C : ℝ, 0 < C → ∃ (S : ℕ) (hS : 1 ≤ S) (T₀ : ℕ), 0 < T₀ ∧
      (1 / 2 : ℝ) * (C * √(S : ℝ) * (1 / 2 : ℝ) ^ (-4 : ℤ)) ≤ (T₀ : ℝ) + 1 ∧
      (T₀ : ℝ) + 1 ≤ C * √(S : ℝ) * (1 / 2 : ℝ) ^ (-4 : ℤ) ∧
      ∀ (T : ℕ), (T : ℝ) + 1 ≤ C * √(S : ℝ) * (1 / 2 : ℝ) ^ (-4 : ℤ) → ∀ {μ : ℝ}, 0 < μ →
        (1 / 2 : ℝ) < ∫ q, ‖∇ (constrainedMoreauEnv (erratum4_Θ S)
            (firstStageObj erratum4_F erratum4_W_set (erratum4_H hS) (Measure.dirac ()) id) (2 * 1))
          (izosgaIterate μ (izosgaTunedStepsize 2 1 1 1 T S) (erratum4_Θ S) erratum4_F
            (erratum4_H hS) id (erratum4_exactOracle S) 0 q.1 q.2)‖
          ∂(jointMeasure (Measure.dirac ()) T S)) :=
  ⟨fun S hS ↦ ⟨erratum4_twoStageAssumptions hS, erratum4_diam_le S, erratum4_zero_mem S,
      erratum4_wirtingerCograd_bound, erratum4_weakConcave_firstStageObj hS,
      erratum4_initialGap_le hS, erratum4_inexactOracle hS,
      erratum4_avgExpectedOracleErr_eq_zero hS⟩,
    erratum4_not_sqrt_dim_complexity,
    fun C hC ↦
      let ⟨S, hS, T₀, hT₀_pos, hT₀_ge, hT₀_le, _, _, hviol⟩ :=
        erratum4_exists_dimension_violation C hC
      ⟨S, hS, T₀, hT₀_pos, hT₀_ge, hT₀_le, hviol⟩⟩

end DimensionScalingCounterexample

end Papers.arxiv_2410_24154
