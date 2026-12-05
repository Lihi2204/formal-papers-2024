module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Lorraine, "Scalable Nested
   Optimization for Deep Learning", arXiv:2407.01526 (v1), https://arxiv.org/abs/2407.01526.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2407_01526.NestedOptimization

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Module

/-!
# Implicit Hypergradients, Neumann Inverse-Hessian Approximation, and Unrolled SGD

Formalizes Chapter 3 and Appendix A of Jonathan Lorraine, *Scalable Nested Optimization for Deep
Learning* (`arXiv:2407.01526v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2407.01526».sgdFixedPointOp`,
  `Papers.«arxiv-2407.01526».stationary_branch_jacobian`,
  `Papers.«arxiv-2407.01526».implicit_function_theorem_complete`,
  `Papers.«arxiv-2407.01526».ift_best_response_jacobian`.
- `Papers.«arxiv-2407.01526».neumannPartialSum`, `Papers.«arxiv-2407.01526».approxInverseHVP`,
  `Papers.«arxiv-2407.01526».approxInverseHVP_eq_comp_neumannPartialSum`,
  `Papers.«arxiv-2407.01526».neumannHypergradient`, `Papers.«arxiv-2407.01526».neumannHessianEquiv`,
  `Papers.«arxiv-2407.01526».norm_inv_sub_neumannPartialSum_le`,
  `Papers.«arxiv-2407.01526».neumannPartialSum_tendsto_inv`.
- `Papers.«arxiv-2407.01526».unrollSGD`, `Papers.«arxiv-2407.01526».orderedOpProd`,
  `Papers.«arxiv-2407.01526».hasFDerivAt_unrollSGD`,
  `Papers.«arxiv-2407.01526».hasFDerivAt_unrollSGD_unit_lr`,
  `Papers.«arxiv-2407.01526».truncatedUnrollSGD`,
  `Papers.«arxiv-2407.01526».hasFDerivAt_truncatedUnrollSGD`,
  `Papers.«arxiv-2407.01526».neumann_sgd_fderiv_at_stationary`,
  `Papers.«arxiv-2407.01526».neumann_sgd_tendsto_ift`,
  `Papers.«arxiv-2407.01526».neumann_sgd_tendsto_ift_of_equiv`.
- `Papers.«arxiv-2407.01526».anisoHessian`, `Papers.«arxiv-2407.01526».anisoHessianEquiv`,
  `Papers.«arxiv-2407.01526».anisotropic_ift_neumann_sgd_witness`.

## Source correspondence

Anchored to `arXiv:2407.01526v1`:
- `latex/hyperparamsWithIFT/main.tex` `\label{ift_thm:IFT}`,
  `\label{ift_eqn:response-approximation}` (lines 258–270) and `appendix.tex`
  `\label{ift_app:IFTComplete}` (lines 122–138) and Lemma 1 (lines 145–169).
- `latex/hyperparamsWithIFT/main.tex` `\label{ift_eq:neumann}` (line 283),
  `\label{ift_alg:hyper_gradient}` (lines 349–360), `\label{ift_alg:approxInverseHVP}`
  (lines 362–371), `\label{ift_tab:response_approxes}` (lines 400–434), and
  `\label{ift_eqn:inv_approx}` (lines 595–599).
- `latex/hyperparamsWithIFT/main.tex` `\label{ift_eqn:sgd_recurrence}` (line 557),
  `\label{ift_lemma:unrolled_grad}` (lines 562–569), `\label{ift_thm:unrolled_to_IFT}`
  (lines 575–590), and `appendix.tex` Lemma 2 and `[Neumann-SGD]` (lines 172–235).
-/

@[expose] public section

namespace Papers.arxiv_2407_01526

open Filter
open scoped Topology ContDiff

/-! ### 1. Cauchy Implicit Function Theorem and Stationary-Branch Jacobian -/

section StationaryAndIFT

/-- Single inner gradient-descent fixed-point operator
$\Phi(\lambda, w) = w - \alpha g_{\mathrm{T}}(\lambda, w)$. -/
def sgdFixedPointOp {Λ W : Type*} [AddCommGroup W] [Module ℝ W]
    (g_T : Λ → W → W) (α : ℝ) (lam : Λ) (w : W) : W := w - α • g_T lam w

theorem sgdFixedPointOp_def {Λ W : Type*} [AddCommGroup W] [Module ℝ W]
    (g_T : Λ → W → W) (α : ℝ) (lam : Λ) (w : W) :
    sgdFixedPointOp g_T α lam w = w - α • g_T lam w := rfl

@[simp, grind =] theorem sgdFixedPointOp_apply {Λ W : Type*} [AddCommGroup W] [Module ℝ W]
    (g_T : Λ → W → W) (α : ℝ) (lam : Λ) (w : W) :
    sgdFixedPointOp g_T α lam w = w - α • g_T lam w := rfl

/-- For $\alpha \ne 0$, fixed points of `sgdFixedPointOp` coincide with zeros of `g_T`. -/
theorem sgdFixedPointOp_eq_self_iff {Λ W : Type*} [AddCommGroup W] [Module ℝ W]
    [NoZeroSMulDivisors ℝ W] {g_T : Λ → W → W} {α : ℝ} (hα : α ≠ 0) {lam : Λ} {w : W} :
    sgdFixedPointOp g_T α lam w = w ↔ g_T lam w = 0 := by
  rw [sgdFixedPointOp_apply, sub_eq_self, smul_eq_zero]
  exact or_iff_right hα

variable {Λ W : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Implicit differentiation along a locally zero curve `f lam (wStar lam) = 0`. -/
theorem hasFDerivAt_of_eventually_zero {f : Λ → W → W} {wStar : Λ → W}
    {J_lam : Λ →L[ℝ] W} {J_w : W ≃L[ℝ] W} {lam₀ : Λ}
    (hZero : ∀ᶠ lam in 𝓝 lam₀, f lam (wStar lam) = 0)
    (hf : HasFDerivAt (Function.uncurry f) (J_lam.coprod (J_w : W →L[ℝ] W)) (lam₀, wStar lam₀))
    (hw : DifferentiableAt ℝ wStar lam₀) :
    HasFDerivAt wStar (-(J_w.symm : W →L[ℝ] W).comp J_lam) lam₀ := by
  have hc := HasFDerivAt.comp lam₀ hf ((hasFDerivAt_id (𝕜 := ℝ) lam₀).prodMk hw.hasFDerivAt)
  have hcomp : HasFDerivAt (fun lam ↦ f lam (wStar lam))
      (J_lam + (J_w : W →L[ℝ] W).comp (fderiv ℝ wStar lam₀)) lam₀ :=
    hc.congr_fderiv (by ext v; simp)
  have hconst : HasFDerivAt (fun lam ↦ f lam (wStar lam)) (0 : Λ →L[ℝ] W) lam₀ :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : W) lam₀).congr_of_eventuallyEq hZero
  have hsum : J_lam + (J_w : W →L[ℝ] W).comp (fderiv ℝ wStar lam₀) = 0 := hcomp.unique hconst
  refine hw.hasFDerivAt.congr_fderiv ?_
  ext v
  have hv : J_lam v + J_w (fderiv ℝ wStar lam₀ v) = 0 := by
    simpa using DFunLike.congr_fun hsum v
  calc fderiv ℝ wStar lam₀ v
      = J_w.symm (J_w (fderiv ℝ wStar lam₀ v)) := (J_w.symm_apply_apply _).symm
    _ = J_w.symm (-J_lam v) := by rw [eq_neg_of_add_eq_zero_right hv]
    _ = (-(J_w.symm : W →L[ℝ] W).comp J_lam) v := by simp

/-- **Stationary SGD fixed-point branch Jacobian**: if `wInf : Λ → W` is a local fixed-point
branch of `sgdFixedPointOp g_T α` ($\alpha \ne 0$) near `lam₀`, differentiable at `lam₀`, and
`Function.uncurry g_T` has joint Fréchet derivative `M.coprod H` at `(lam₀, wInf lam₀)` with
invertible training Hessian `H : W ≃L[ℝ] W`, then `wInf` has Fréchet derivative $-H^{-1} \circ M$
at `lam₀`. -/
theorem stationary_branch_jacobian {g_T : Λ → W → W} {wInf : Λ → W}
    {M : Λ →L[ℝ] W} {H : W ≃L[ℝ] W} {α : ℝ} {lam₀ : Λ} (hα : α ≠ 0)
    (hFixed : ∀ᶠ lam in 𝓝 lam₀, sgdFixedPointOp g_T α lam (wInf lam) = wInf lam)
    (hg : HasFDerivAt (Function.uncurry g_T) (M.coprod (H : W →L[ℝ] W)) (lam₀, wInf lam₀))
    (hw : DifferentiableAt ℝ wInf lam₀) :
    HasFDerivAt wInf (-(H.symm : W →L[ℝ] W).comp M) lam₀ :=
  hasFDerivAt_of_eventually_zero
    (hFixed.mono fun _ h ↦ (sgdFixedPointOp_eq_self_iff hα).mp h) hg hw

/-- Unit-learning-rate ($\alpha = 1$) specialization of `stationary_branch_jacobian`. -/
theorem stationary_branch_jacobian_unit_lr {g_T : Λ → W → W} {wInf : Λ → W}
    {M : Λ →L[ℝ] W} {H : W ≃L[ℝ] W} {lam₀ : Λ}
    (hFixed : ∀ᶠ lam in 𝓝 lam₀, sgdFixedPointOp g_T 1 lam (wInf lam) = wInf lam)
    (hg : HasFDerivAt (Function.uncurry g_T) (M.coprod (H : W →L[ℝ] W)) (lam₀, wInf lam₀))
    (hw : DifferentiableAt ℝ wInf lam₀) :
    HasFDerivAt wInf (-(H.symm : W →L[ℝ] W).comp M) lam₀ :=
  stationary_branch_jacobian one_ne_zero hFixed hg hw

/-- **Cauchy Implicit Function Theorem on Banach spaces**: if `f : Λ → W → W` is `C¹` at
`(lam₀, w₀)` with `f lam₀ w₀ = 0` and joint Fréchet derivative `J_lam.coprod J_w` where
`J_w : W ≃L[ℝ] W` is invertible, there exist an open neighborhood `U` of `lam₀` and a `C¹` map
`wStar : Λ → W` on `U` with `wStar lam₀ = w₀`, `f lam (wStar lam) = 0` on `U`,
`HasStrictFDerivAt wStar (-J_w⁻¹ ∘ J_lam) lam₀`, and the implicit Jacobian throughout `U`. -/
theorem implicit_function_theorem_complete [CompleteSpace Λ] [CompleteSpace W]
    {f : Λ → W → W} {lam₀ : Λ} {w₀ : W} {J_lam : Λ →L[ℝ] W} {J_w : W ≃L[ℝ] W}
    (hf_smooth : ContDiffAt ℝ 1 (Function.uncurry f) (lam₀, w₀)) (hf_zero : f lam₀ w₀ = 0)
    (hf_deriv : HasFDerivAt (Function.uncurry f) (J_lam.coprod (J_w : W →L[ℝ] W)) (lam₀, w₀)) :
    ∃ (U : Set Λ) (wStar : Λ → W),
      IsOpen U ∧ lam₀ ∈ U ∧ wStar lam₀ = w₀ ∧ (∀ lam ∈ U, f lam (wStar lam) = 0) ∧
      ContDiffOn ℝ 1 wStar U ∧
      HasStrictFDerivAt wStar (-(J_w.symm : W →L[ℝ] W).comp J_lam) lam₀ ∧
      (∀ lam ∈ U, ∀ (J_lam_x : Λ →L[ℝ] W) (J_w_x : W ≃L[ℝ] W),
        HasFDerivAt (Function.uncurry f) (J_lam_x.coprod (J_w_x : W →L[ℝ] W)) (lam, wStar lam) →
        HasFDerivAt wStar (-(J_w_x.symm : W →L[ℝ] W).comp J_lam_x) lam) := by
  let F : Λ × W → Λ × W := fun p ↦ (p.1, f p.1 p.2)
  let DF_to : (Λ × W) →L[ℝ] Λ × W :=
    (ContinuousLinearMap.fst ℝ Λ W).prod (J_lam.coprod (J_w : W →L[ℝ] W))
  let DF_inv : (Λ × W) →L[ℝ] Λ × W :=
    (ContinuousLinearMap.fst ℝ Λ W).prod ((J_w.symm : W →L[ℝ] W).comp
      (ContinuousLinearMap.snd ℝ Λ W - J_lam.comp (ContinuousLinearMap.fst ℝ Λ W)))
  let DF : (Λ × W) ≃L[ℝ] Λ × W := ContinuousLinearEquiv.equivOfInverse DF_to DF_inv
    (fun ⟨u, v⟩ ↦ by simp [DF_to, DF_inv]) (fun ⟨u, v⟩ ↦ by simp [DF_to, DF_inv])
  have hF_smooth : ContDiffAt ℝ 1 F (lam₀, w₀) := contDiffAt_fst.prodMk hf_smooth
  have hF_deriv : HasFDerivAt F (DF : (Λ × W) →L[ℝ] Λ × W) (lam₀, w₀) :=
    ((ContinuousLinearMap.fst ℝ Λ W).hasFDerivAt.prodMk hf_deriv).congr_fderiv
      (ContinuousLinearMap.ext fun p ↦ by simp [DF, DF_to])
  have hn : (1 : WithTop ℕ∞) ≠ 0 := one_ne_zero
  let G : Λ × W → Λ × W := hF_smooth.localInverse hF_deriv hn
  have hF0 : F (lam₀, w₀) = (lam₀, 0) := Prod.ext rfl hf_zero
  have hG_img : G (lam₀, 0) = (lam₀, w₀) := hF0 ▸ hF_smooth.localInverse_apply_image hF_deriv hn
  have hG_smooth0 : ContDiffAt ℝ 1 G (lam₀, 0) := hF0 ▸ hF_smooth.to_localInverse hF_deriv hn
  have hG_ev_smooth : ∀ᶠ y in 𝓝 (lam₀, (0 : W)), ContDiffAt ℝ 1 G y :=
    hG_smooth0.eventually (by simp)
  have hG_ev_rinv : ∀ᶠ y in 𝓝 (lam₀, (0 : W)), F (G y) = y :=
    hF0 ▸ (hF_smooth.hasStrictFDerivAt hF_deriv hn).eventually_right_inverse
  obtain ⟨V, hV_prop, hV_open, hV0⟩ := mem_nhds_iff.mp (hG_ev_smooth.and hG_ev_rinv)
  let U : Set Λ := (fun lam ↦ (lam, (0 : W))) ⁻¹' V
  let wStar : Λ → W := fun lam ↦ (G (lam, 0)).2
  have hU_open : IsOpen U := hV_open.preimage (continuous_id.prodMk continuous_const)
  have hw₀ : wStar lam₀ = w₀ := congrArg Prod.snd hG_img
  have hzero_on : ∀ lam ∈ U, f lam (wStar lam) = 0 := fun lam hlam ↦ by
    have hFG := (hV_prop hlam).2
    have hsnd : f (G (lam, 0)).1 (G (lam, 0)).2 = 0 := congrArg Prod.snd hFG
    rwa [congrArg Prod.fst hFG] at hsnd
  have hw_cd_at : ∀ lam ∈ U, ContDiffAt ℝ 1 wStar lam := fun lam hlam ↦
    contDiffAt_snd.comp lam ((hV_prop hlam).1.comp lam (contDiff_prodMk_left (0 : W)).contDiffAt)
  have hderiv_on : ∀ lam ∈ U, ∀ (J_lam_x : Λ →L[ℝ] W) (J_w_x : W ≃L[ℝ] W),
      HasFDerivAt (Function.uncurry f) (J_lam_x.coprod (J_w_x : W →L[ℝ] W)) (lam, wStar lam) →
      HasFDerivAt wStar (-(J_w_x.symm : W →L[ℝ] W).comp J_lam_x) lam :=
    fun lam hlam _ _ hfx ↦ hasFDerivAt_of_eventually_zero
      (Filter.eventually_of_mem (hU_open.mem_nhds hlam) hzero_on) hfx
      ((hw_cd_at lam hlam).differentiableAt hn)
  have hderiv₀ := hderiv_on lam₀ hV0 J_lam J_w (hw₀.symm ▸ hf_deriv)
  exact ⟨U, wStar, hU_open, hV0, hw₀, hzero_on,
    fun lam hlam ↦ (hw_cd_at lam hlam).contDiffWithinAt,
    (hw_cd_at lam₀ hV0).hasStrictFDerivAt hderiv₀ hn, hderiv_on⟩

/-- **Implicit Function Theorem for best-responding inner stationary points**: constructs the local
stationary response curve `wStar` with Jacobian $-H^{-1} \circ M$ and outer hypergradient
`hypergradientForm dL_lam dL_w (-(H.symm : W →L[ℝ] W).comp M)`. -/
theorem ift_best_response_jacobian [CompleteSpace Λ] [CompleteSpace W]
    {L_out : Λ → W → ℝ} {grad_T : Λ → W → W}
    {lam₀ : Λ} {w₀ : W} {dL_lam : StrongDual ℝ Λ} {dL_w : StrongDual ℝ W}
    {M : Λ →L[ℝ] W} {H : W ≃L[ℝ] W}
    (hg_smooth : ContDiffAt ℝ 1 (Function.uncurry grad_T) (lam₀, w₀)) (hg_zero : grad_T lam₀ w₀ = 0)
    (hg_deriv : HasFDerivAt (Function.uncurry grad_T) (M.coprod (H : W →L[ℝ] W)) (lam₀, w₀))
    (hL_out : HasFDerivAt (Function.uncurry L_out) (dL_lam.coprod dL_w) (lam₀, w₀)) :
    ∃ (U : Set Λ) (wStar : Λ → W),
      IsOpen U ∧ lam₀ ∈ U ∧ wStar lam₀ = w₀ ∧ (∀ lam ∈ U, grad_T lam (wStar lam) = 0) ∧
      HasFDerivAt wStar (-(H.symm : W →L[ℝ] W).comp M) lam₀ ∧
      HasFDerivAt (bestResponseLoss L_out wStar)
        (hypergradientForm dL_lam dL_w (-(H.symm : W →L[ℝ] W).comp M)) lam₀ := by
  obtain ⟨U, wStar, hUo, hmem, hw₀, hzero, _, hstrict, _⟩ :=
    implicit_function_theorem_complete hg_smooth hg_zero hg_deriv
  have hw := hstrict.hasFDerivAt
  exact ⟨U, wStar, hUo, hmem, hw₀, hzero, hw,
    hasFDerivAt_bestResponseLoss_of_coprod (hw₀.symm ▸ hL_out) hw⟩

end StationaryAndIFT

/-! ### 2. Neumann Series Inverse Hessian and `approxInverseHVP` -/

section NeumannSeries

variable {Λ W : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Degree-$i$ Neumann partial sum $\alpha \sum_{j=0}^{i} (I - \alpha H)^j$ in `W →L[ℝ] W`. -/
def neumannPartialSum (H : W →L[ℝ] W) (α : ℝ) (i : ℕ) : W →L[ℝ] W :=
  α • ∑ j ∈ Finset.range (i + 1), (ContinuousLinearMap.id ℝ W - α • H) ^ j

theorem neumannPartialSum_def (H : W →L[ℝ] W) (α : ℝ) (i : ℕ) :
    neumannPartialSum H α i =
      α • ∑ j ∈ Finset.range (i + 1), (ContinuousLinearMap.id ℝ W - α • H) ^ j := rfl

@[simp, grind =] theorem neumannPartialSum_zero (H : W →L[ℝ] W) (α : ℝ) :
    neumannPartialSum H α 0 = α • ContinuousLinearMap.id ℝ W := by
  simp [neumannPartialSum_def]; rfl

/-- One-step recurrence for `neumannPartialSum`. -/
theorem neumannPartialSum_succ (H : W →L[ℝ] W) (α : ℝ) (i : ℕ) :
    neumannPartialSum H α (i + 1) =
      neumannPartialSum H α i + α • (ContinuousLinearMap.id ℝ W - α • H) ^ (i + 1) := by
  rw [neumannPartialSum_def, Finset.sum_range_succ, smul_add, ← neumannPartialSum_def]

/-- At $i = 0$ and $\alpha = 1$, `neumannPartialSum` recovers the identity ($T_1 - T_2$). -/
theorem neumannPartialSum_zero_unit_lr (H : W →L[ℝ] W) :
    neumannPartialSum H 1 0 = ContinuousLinearMap.id ℝ W := by simp

/-- Internal `(v, p)` loop state of `approxInverseHVP`: initialized at `(v₁, v₁)` and updating
`v ↦ v - α • (v ∘ H)`, `p ↦ p + v` at each step. -/
def approxInverseHVPState (H : W →L[ℝ] W) (α : ℝ) (v₁ : StrongDual ℝ W) :
    ℕ → StrongDual ℝ W × StrongDual ℝ W
  | 0 => (v₁, v₁)
  | j + 1 =>
    let vp := approxInverseHVPState H α v₁ j
    let v' := vp.1 - α • vp.1.comp H
    (v', vp.2 + v')

/-- Matrix-free vector-inverse-Hessian product approximation (`approxInverseHVP`) returning
$\alpha p_i$ after $i$ vector-Hessian product iterations. -/
def approxInverseHVP (H : W →L[ℝ] W) (α : ℝ) (v₁ : StrongDual ℝ W) (i : ℕ) : StrongDual ℝ W :=
  α • (approxInverseHVPState H α v₁ i).2

theorem approxInverseHVP_def (H : W →L[ℝ] W) (α : ℝ) (v₁ : StrongDual ℝ W) (i : ℕ) :
    approxInverseHVP H α v₁ i = α • (approxInverseHVPState H α v₁ i).2 := rfl

@[simp, grind =] theorem approxInverseHVP_zero (H : W →L[ℝ] W) (α : ℝ) (v₁ : StrongDual ℝ W) :
    approxInverseHVP H α v₁ 0 = α • v₁ := rfl

private lemma approxInverseHVPState_eq (H : W →L[ℝ] W) (α : ℝ) (v₁ : StrongDual ℝ W) (i : ℕ) :
    approxInverseHVPState H α v₁ i =
      (v₁.comp ((ContinuousLinearMap.id ℝ W - α • H) ^ i),
        v₁.comp (∑ j ∈ Finset.range (i + 1), (ContinuousLinearMap.id ℝ W - α • H) ^ j)) := by
  induction i with
  | zero => ext w <;> simp [approxInverseHVPState]
  | succ i ih =>
    simp only [approxInverseHVPState, ih, Finset.sum_range_succ, pow_succ]
    exact Prod.ext (by ext w; simp [map_sub, map_smul]) (by ext w; simp [map_sub, map_smul])

/-- **Exactness of `approxInverseHVP` for the Neumann partial sum**: `approxInverseHVP H α v₁ i`
equals `v₁.comp (neumannPartialSum H α i)`. -/
theorem approxInverseHVP_eq_comp_neumannPartialSum
    (H : W →L[ℝ] W) (α : ℝ) (v₁ : StrongDual ℝ W) (i : ℕ) :
    approxInverseHVP H α v₁ i = v₁.comp (neumannPartialSum H α i) := by
  rw [approxInverseHVP_def, approxInverseHVPState_eq, neumannPartialSum_def]
  ext w; simp

/-- Approximate hypergradient $\partial_\lambda L_{\mathrm{out}} - (\mathrm{approxInverseHVP}(H,
\alpha, \partial_w L_{\mathrm{out}}, i)) \circ M$. -/
def neumannHypergradient (dL_lam : StrongDual ℝ Λ) (dL_w : StrongDual ℝ W)
    (H : W →L[ℝ] W) (M : Λ →L[ℝ] W) (α : ℝ) (i : ℕ) : StrongDual ℝ Λ :=
  dL_lam - (approxInverseHVP H α dL_w i).comp M

theorem neumannHypergradient_def (dL_lam : StrongDual ℝ Λ) (dL_w : StrongDual ℝ W)
    (H : W →L[ℝ] W) (M : Λ →L[ℝ] W) (α : ℝ) (i : ℕ) :
    neumannHypergradient dL_lam dL_w H M α i = dL_lam - (approxInverseHVP H α dL_w i).comp M := rfl

/-- `neumannHypergradient` equals `hypergradientForm` on `-(neumannPartialSum H α i).comp M`. -/
theorem neumannHypergradient_eq_hypergradientForm (dL_lam : StrongDual ℝ Λ) (dL_w : StrongDual ℝ W)
    (H : W →L[ℝ] W) (M : Λ →L[ℝ] W) (α : ℝ) (i : ℕ) :
    neumannHypergradient dL_lam dL_w H M α i =
      hypergradientForm dL_lam dL_w (-(neumannPartialSum H α i).comp M) := by
  rw [neumannHypergradient_def, approxInverseHVP_eq_comp_neumannPartialSum]
  ext v; simp [sub_eq_add_neg]

/-- On any nontrivial normed space `W`, contractivity `‖id - α • H‖ < 1` forces `α ≠ 0`. -/
theorem alpha_ne_zero_of_contractive [Nontrivial W] {H : W →L[ℝ] W} {α : ℝ}
    (hU : ‖ContinuousLinearMap.id ℝ W - α • H‖ < 1) : α ≠ 0 := by
  rintro rfl
  simp only [zero_smul, sub_zero, ContinuousLinearMap.norm_id] at hU
  exact lt_irrefl 1 hU

section CompleteNeumann

variable [CompleteSpace W]

/-- Under contractivity `‖id - α • H‖ < 1` on a Banach space `W`, `H` is invertible as a
`ContinuousLinearEquiv` with inverse $\alpha \sum_{j=0}^\infty (I - \alpha H)^j$. -/
noncomputable def neumannHessianEquiv (H : W →L[ℝ] W) (α : ℝ)
    (hU : ‖ContinuousLinearMap.id ℝ W - α • H‖ < 1) : W ≃L[ℝ] W :=
  let U : W →L[ℝ] W := ContinuousLinearMap.id ℝ W - α • H
  let S : W →L[ℝ] W := α • ∑' j : ℕ, U ^ j
  have h1 : (1 : W →L[ℝ] W) - U = α • H := sub_sub_cancel _ _
  have hL : S * H = 1 := by
    rw [smul_mul_assoc, ← mul_smul_comm, ← h1]; exact geom_series_mul_neg U hU
  have hR : H * S = 1 := by
    rw [mul_smul_comm, ← smul_mul_assoc, ← h1]; exact mul_neg_geom_series U hU
  ContinuousLinearEquiv.equivOfInverse H S
    (fun w ↦ by simpa using DFunLike.congr_fun hL w)
    (fun w ↦ by simpa using DFunLike.congr_fun hR w)

@[simp, grind =] theorem coe_neumannHessianEquiv (H : W →L[ℝ] W) (α : ℝ)
    (hU : ‖ContinuousLinearMap.id ℝ W - α • H‖ < 1) :
    (neumannHessianEquiv H α hU : W →L[ℝ] W) = H := rfl

theorem coe_neumannHessianEquiv_symm (H : W →L[ℝ] W) (α : ℝ)
    (hU : ‖ContinuousLinearMap.id ℝ W - α • H‖ < 1) :
    ((neumannHessianEquiv H α hU).symm : W →L[ℝ] W) =
      α • ∑' j : ℕ, (ContinuousLinearMap.id ℝ W - α • H) ^ j := rfl

/-- Explicit geometric operator-norm truncation error bound for `neumannPartialSum`. -/
theorem norm_inv_sub_neumannPartialSum_le {H : W →L[ℝ] W} {H_equiv : W ≃L[ℝ] W}
    (hH : (H_equiv : W →L[ℝ] W) = H) {α : ℝ}
    (hU : ‖ContinuousLinearMap.id ℝ W - α • H‖ < 1) (i : ℕ) :
    ‖(H_equiv.symm : W →L[ℝ] W) - neumannPartialSum H α i‖ ≤
      |α| * ‖ContinuousLinearMap.id ℝ W - α • H‖ ^ (i + 1) /
        (1 - ‖ContinuousLinearMap.id ℝ W - α • H‖) := by
  have heq : H_equiv = neumannHessianEquiv H α hU :=
    ContinuousLinearEquiv.coe_injective (hH.trans (coe_neumannHessianEquiv H α hU).symm)
  rw [heq]
  let U : W →L[ℝ] W := ContinuousLinearMap.id ℝ W - α • H
  have hsum : Summable (fun j : ℕ ↦ U ^ j) := summable_geometric_of_norm_lt_one hU
  have htail : (∑' j : ℕ, U ^ j) - ∑ j ∈ Finset.range (i + 1), U ^ j =
      ∑' k : ℕ, U ^ (k + (i + 1)) :=
    sub_eq_of_eq_add' (hsum.sum_add_tsum_nat_add (i + 1)).symm
  have hdiff : ((neumannHessianEquiv H α hU).symm : W →L[ℝ] W) - neumannPartialSum H α i =
      α • ∑' k : ℕ, U ^ (k + (i + 1)) := by
    rw [coe_neumannHessianEquiv_symm, neumannPartialSum_def, ← smul_sub, htail]
  have hgeom : Summable (fun k : ℕ ↦ ‖U‖ ^ (i + 1) * ‖U‖ ^ k) :=
    (summable_geometric_of_lt_one (norm_nonneg U) hU).mul_left _
  have hterm : ∀ k : ℕ, ‖U ^ (k + (i + 1))‖ ≤ ‖U‖ ^ (i + 1) * ‖U‖ ^ k := fun k ↦ by
    calc ‖U ^ (k + (i + 1))‖ ≤ ‖U‖ ^ (k + (i + 1)) := norm_pow_le' U (Nat.succ_pos _)
      _ = ‖U‖ ^ (i + 1) * ‖U‖ ^ k := by rw [add_comm, pow_add]
  have hnorm_sum : Summable (fun k : ℕ ↦ ‖U ^ (k + (i + 1))‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hgeom
  have htsum_le : ‖∑' k : ℕ, U ^ (k + (i + 1))‖ ≤ ‖U‖ ^ (i + 1) / (1 - ‖U‖) := by
    calc ‖∑' k : ℕ, U ^ (k + (i + 1))‖
        ≤ ∑' k : ℕ, ‖U ^ (k + (i + 1))‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' k : ℕ, ‖U‖ ^ (i + 1) * ‖U‖ ^ k := hnorm_sum.tsum_le_tsum hterm hgeom
      _ = ‖U‖ ^ (i + 1) * ∑' k : ℕ, ‖U‖ ^ k := tsum_mul_left
      _ = ‖U‖ ^ (i + 1) / (1 - ‖U‖) := by
          rw [tsum_geometric_of_lt_one (norm_nonneg U) hU, div_eq_mul_inv]
  rw [hdiff, norm_smul, Real.norm_eq_abs, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left htsum_le (abs_nonneg α)

/-- **Neumann series inverse-Hessian convergence** (given `H_equiv : W ≃L[ℝ] W`). -/
theorem neumannPartialSum_tendsto_inv_of_equiv {H : W →L[ℝ] W} {H_equiv : W ≃L[ℝ] W}
    (hH : (H_equiv : W →L[ℝ] W) = H) {α : ℝ}
    (hU : ‖ContinuousLinearMap.id ℝ W - α • H‖ < 1) :
    Tendsto (neumannPartialSum H α) atTop (𝓝 (H_equiv.symm : W →L[ℝ] W)) := by
  let r := ‖ContinuousLinearMap.id ℝ W - α • H‖
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun i : ℕ ↦ |α| * r ^ (i + 1) / (1 - r))
    (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) ?_
  · rw [norm_sub_rev]; exact norm_inv_sub_neumannPartialSum_le hH hU i
  · have hp : Tendsto (fun i : ℕ ↦ r ^ (i + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hU).comp (tendsto_add_atTop_nat 1)
    simpa [mul_div_assoc] using (hp.const_mul |α|).div_const (1 - r)

/-- **Neumann series inverse-Hessian convergence**: under `[Nontrivial W]` and `‖id - α • H‖ < 1`,
`α ≠ 0` and `neumannPartialSum H α` converges to `(neumannHessianEquiv H α hU).symm`. -/
theorem neumannPartialSum_tendsto_inv [Nontrivial W] {H : W →L[ℝ] W} {α : ℝ}
    (hU : ‖ContinuousLinearMap.id ℝ W - α • H‖ < 1) :
    α ≠ 0 ∧
      Tendsto (neumannPartialSum H α) atTop
        (𝓝 ((neumannHessianEquiv H α hU).symm : W →L[ℝ] W)) ∧
      ∀ i : ℕ, ‖((neumannHessianEquiv H α hU).symm : W →L[ℝ] W) - neumannPartialSum H α i‖ ≤
        |α| * ‖ContinuousLinearMap.id ℝ W - α • H‖ ^ (i + 1) /
          (1 - ‖ContinuousLinearMap.id ℝ W - α • H‖) :=
  ⟨alpha_ne_zero_of_contractive hU,
    neumannPartialSum_tendsto_inv_of_equiv (H_equiv := neumannHessianEquiv H α hU)
      (coe_neumannHessianEquiv H α hU) hU,
    norm_inv_sub_neumannPartialSum_le (H_equiv := neumannHessianEquiv H α hU)
      (coe_neumannHessianEquiv H α hU) hU⟩

end CompleteNeumann

end NeumannSeries

/-! ### 3. Unrolled SGD Differentiation and Theorem `[Neumann-SGD]` -/

section UnrolledSGD

/-- $i$-step unrolled gradient-descent map $\lambda \mapsto w_i(\lambda)$ initialized at $w_0$. -/
def unrollSGD {Λ W : Type*} [AddCommGroup W] [Module ℝ W]
    (g_T : Λ → W → W) (α : ℝ) (w₀ : W) : ℕ → Λ → W
  | 0 => fun _ ↦ w₀
  | i + 1 => fun lam ↦ sgdFixedPointOp g_T α lam (unrollSGD g_T α w₀ i lam)

theorem unrollSGD_def {Λ W : Type*} [AddCommGroup W] [Module ℝ W]
    (g_T : Λ → W → W) (α : ℝ) (w₀ : W) (i : ℕ) :
    unrollSGD g_T α w₀ i = match i with
      | 0 => fun _ ↦ w₀
      | r + 1 => fun lam ↦ sgdFixedPointOp g_T α lam (unrollSGD g_T α w₀ r lam) := by
  cases i <;> rfl

@[simp, grind =] theorem unrollSGD_zero {Λ W : Type*} [AddCommGroup W] [Module ℝ W]
    (g_T : Λ → W → W) (α : ℝ) (w₀ : W) (lam : Λ) : unrollSGD g_T α w₀ 0 lam = w₀ := rfl

theorem unrollSGD_succ {Λ W : Type*} [AddCommGroup W] [Module ℝ W]
    (g_T : Λ → W → W) (α : ℝ) (w₀ : W) (i : ℕ) (lam : Λ) :
    unrollSGD g_T α w₀ (i + 1) lam = sgdFixedPointOp g_T α lam (unrollSGD g_T α w₀ i lam) := rfl

/-- Stationary points $g_{\mathrm{T}}(\lambda, w_0) = 0$ stay fixed for all unrolled SGD steps. -/
theorem unrollSGD_eq_of_stationary {Λ W : Type*} [AddCommGroup W] [Module ℝ W]
    {g_T : Λ → W → W} {α : ℝ} {w₀ : W} {lam : Λ} (hg0 : g_T lam w₀ = 0) (i : ℕ) :
    unrollSGD g_T α w₀ i lam = w₀ := by
  induction i with
  | zero => rfl
  | succ i ih => simp [unrollSGD_succ, ih, hg0]

private lemma unrollSGD_add_apply {Λ W : Type*} [AddCommGroup W] [Module ℝ W]
    (g_T : Λ → W → W) (α : ℝ) (w₀ : W) (lam : Λ) (s k : ℕ) :
    unrollSGD g_T α (unrollSGD g_T α w₀ s lam) k lam = unrollSGD g_T α w₀ (s + k) lam := by
  induction k with
  | zero => simp
  | succ k ih => rw [← Nat.add_assoc, unrollSGD_succ, unrollSGD_succ, ih]

/-- $L$-step truncated unrolled SGD: runs `totalSteps - L` detached burn-in steps at fixed `lam₀`,
then differentiates through the final `L` unrolled steps as a function of `lam`. -/
def truncatedUnrollSGD {Λ W : Type*} [AddCommGroup W] [Module ℝ W]
    (g_T : Λ → W → W) (α : ℝ) (w₀ : W) (lam₀ : Λ) (totalSteps L : ℕ) (lam : Λ) : W :=
  unrollSGD g_T α (unrollSGD g_T α w₀ (totalSteps - L) lam₀) L lam

theorem truncatedUnrollSGD_def {Λ W : Type*} [AddCommGroup W] [Module ℝ W]
    (g_T : Λ → W → W) (α : ℝ) (w₀ : W) (lam₀ : Λ) (totalSteps L : ℕ) (lam : Λ) :
    truncatedUnrollSGD g_T α w₀ lam₀ totalSteps L lam =
      unrollSGD g_T α (unrollSGD g_T α w₀ (totalSteps - L) lam₀) L lam := rfl

/-- At `lam₀`, `truncatedUnrollSGD` equals the `totalSteps` SGD iterate when `L ≤ totalSteps`. -/
theorem truncatedUnrollSGD_self {Λ W : Type*} [AddCommGroup W] [Module ℝ W]
    (g_T : Λ → W → W) (α : ℝ) (w₀ : W) (lam₀ : Λ) {totalSteps L : ℕ} (hL : L ≤ totalSteps) :
    truncatedUnrollSGD g_T α w₀ lam₀ totalSteps L lam₀ = unrollSGD g_T α w₀ totalSteps lam₀ := by
  rw [truncatedUnrollSGD_def, unrollSGD_add_apply, Nat.sub_add_cancel hL]

variable {Λ W : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Left-to-right ordered operator product $\prod_{k < j} A_{i - k}$ in `W →L[ℝ] W`. -/
def orderedOpProd (A : ℕ → (W →L[ℝ] W)) (i j : ℕ) : W →L[ℝ] W :=
  ((List.range j).map (fun k ↦ A (i - k))).prod

theorem orderedOpProd_def (A : ℕ → (W →L[ℝ] W)) (i j : ℕ) :
    orderedOpProd A i j = ((List.range j).map (fun k ↦ A (i - k))).prod := rfl

@[simp, grind =] theorem orderedOpProd_zero (A : ℕ → (W →L[ℝ] W)) (i : ℕ) :
    orderedOpProd A i 0 = ContinuousLinearMap.id ℝ W := rfl

/-- Right-append recurrence for `orderedOpProd`. -/
theorem orderedOpProd_succ (A : ℕ → (W →L[ℝ] W)) (i j : ℕ) :
    orderedOpProd A i (j + 1) = (orderedOpProd A i j).comp (A (i - j)) := by
  simp [orderedOpProd_def, List.range_succ, ContinuousLinearMap.mul_def]

/-- Left-prepend recurrence $\prod_{k < j + 1} A_{(i + 1) - k} = A_{i + 1} \circ \prod_{k < j}
A_{i - k}$. -/
theorem orderedOpProd_succ_succ (A : ℕ → (W →L[ℝ] W)) (i j : ℕ) :
    orderedOpProd A (i + 1) (j + 1) = (A (i + 1)).comp (orderedOpProd A i j) := by
  rw [orderedOpProd_def, List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map]
  simp only [Nat.sub_zero, ContinuousLinearMap.mul_def]
  congr 2; ext k; simp [Function.comp_apply]

/-- For a constant operator sequence `fun _ ↦ U`, `orderedOpProd` reduces to `U ^ j`. -/
theorem orderedOpProd_const (U : W →L[ℝ] W) (i j : ℕ) :
    orderedOpProd (fun _ ↦ U) i j = U ^ j := by
  rw [orderedOpProd_def, List.map_const', List.length_range, List.prod_replicate]

/-- **Exact Fréchet derivative of unrolled SGD**: if `Function.uncurry g_T` has joint Fréchet
derivative `(M r).coprod (H r)` at `(lam, unrollSGD g_T α w₀ r lam)` for every step $r \le i$,
then `unrollSGD g_T α w₀ (i + 1)` has Fréchet derivative
$-\alpha \sum_{j=0}^{i} \bigl(\prod_{k < j} (I - \alpha H_{i - k})\bigr) \circ M_{i - j}$ at
`lam`. -/
theorem hasFDerivAt_unrollSGD {g_T : Λ → W → W} {α : ℝ} {w₀ : W} {lam : Λ}
    {M : ℕ → (Λ →L[ℝ] W)} {H : ℕ → (W →L[ℝ] W)} {i : ℕ}
    (hg : ∀ r ≤ i, HasFDerivAt (Function.uncurry g_T)
      ((M r).coprod (H r)) (lam, unrollSGD g_T α w₀ r lam)) :
    HasFDerivAt (unrollSGD g_T α w₀ (i + 1))
      (-(α • ∑ j ∈ Finset.range (i + 1),
        (orderedOpProd (fun r ↦ ContinuousLinearMap.id ℝ W - α • H r) i j).comp (M (i - j))))
      lam := by
  let U : ℕ → (W →L[ℝ] W) := fun r ↦ ContinuousLinearMap.id ℝ W - α • H r
  induction i with
  | zero =>
    have hw0 : HasFDerivAt (unrollSGD g_T α w₀ 0) (0 : Λ →L[ℝ] W) lam :=
      hasFDerivAt_const (𝕜 := ℝ) w₀ lam
    have hcomp := HasFDerivAt.comp lam (hg 0 le_rfl)
      ((hasFDerivAt_id (𝕜 := ℝ) lam).prodMk hw0)
    have hstep : HasFDerivAt (unrollSGD g_T α w₀ 1) _ lam := hw0.sub (hcomp.const_smul α)
    exact hstep.congr_fderiv (by ext v; simp)
  | succ i ih =>
    have hprev := ih (fun r hr ↦ hg r (Nat.le_succ_of_le hr))
    have hcomp := HasFDerivAt.comp lam (hg (i + 1) le_rfl)
      ((hasFDerivAt_id (𝕜 := ℝ) lam).prodMk hprev)
    have hstep : HasFDerivAt (unrollSGD g_T α w₀ (i + 2)) _ lam :=
      hprev.sub (hcomp.const_smul α)
    refine hstep.congr_fderiv ?_
    let S : Λ →L[ℝ] W := ∑ j ∈ Finset.range (i + 1), (orderedOpProd U i j).comp (M (i - j))
    have hUS : (U (i + 1)).comp S =
        ∑ j ∈ Finset.range (i + 1),
          (orderedOpProd U (i + 1) (j + 1)).comp (M ((i + 1) - (j + 1))) := by
      ext v
      change (U (i + 1)) ((∑ j ∈ Finset.range (i + 1),
          (orderedOpProd U i j).comp (M (i - j))) v) = _
      rw [sum_apply, map_sum, sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [orderedOpProd_succ_succ, Nat.succ_sub_succ_eq_sub]
    have hsum_next : ∑ j ∈ Finset.range (i + 2),
        (orderedOpProd U (i + 1) j).comp (M ((i + 1) - j)) =
        (U (i + 1)).comp S + M (i + 1) := by
      rw [Finset.sum_range_succ', Nat.sub_zero, orderedOpProd_zero, ContinuousLinearMap.id_comp,
        hUS]
    change -(α • S) - α • (((M (i + 1)).coprod (H (i + 1))).comp
        ((ContinuousLinearMap.id ℝ Λ).prod (-(α • S)))) =
      -(α • ∑ j ∈ Finset.range (i + 2), (orderedOpProd U (i + 1) j).comp (M ((i + 1) - j)))
    rw [hsum_next]
    ext v
    simp only [sub_apply, neg_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coprod_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, map_neg, map_smul, U]
    module

/-- Unit-learning-rate ($\alpha = 1$) specialization of `hasFDerivAt_unrollSGD`. -/
theorem hasFDerivAt_unrollSGD_unit_lr {g_T : Λ → W → W} {w₀ : W} {lam : Λ}
    {M : ℕ → (Λ →L[ℝ] W)} {H : ℕ → (W →L[ℝ] W)} {i : ℕ}
    (hg : ∀ r ≤ i, HasFDerivAt (Function.uncurry g_T)
      ((M r).coprod (H r)) (lam, unrollSGD g_T 1 w₀ r lam)) :
    HasFDerivAt (unrollSGD g_T 1 w₀ (i + 1))
      (-(∑ j ∈ Finset.range (i + 1),
        (orderedOpProd (fun r ↦ ContinuousLinearMap.id ℝ W - H r) i j).comp (M (i - j))))
      lam := by
  simpa only [one_smul] using hasFDerivAt_unrollSGD hg

/-- Fréchet derivative of $L = m + 1$-step truncated unrolled SGD (`m ≤ i`, detaching the first
`i - m` steps at `lam₀`), truncating the unrolled sum from `i + 1` terms to `m + 1` terms. -/
theorem hasFDerivAt_truncatedUnrollSGD {g_T : Λ → W → W} {α : ℝ} {w₀ : W} {lam₀ : Λ}
    {M : ℕ → (Λ →L[ℝ] W)} {H : ℕ → (W →L[ℝ] W)} {i m : ℕ} (hm : m ≤ i)
    (hg : ∀ r, i - m ≤ r → r ≤ i → HasFDerivAt (Function.uncurry g_T)
      ((M r).coprod (H r)) (lam₀, unrollSGD g_T α w₀ r lam₀)) :
    HasFDerivAt (truncatedUnrollSGD g_T α w₀ lam₀ (i + 1) (m + 1))
      (-(α • ∑ j ∈ Finset.range (m + 1),
        (orderedOpProd (fun r ↦ ContinuousLinearMap.id ℝ W - α • H r) i j).comp (M (i - j))))
      lam₀ := by
  have hsub : (i + 1) - (m + 1) = i - m := Nat.succ_sub_succ_eq_sub i m
  have hg' : ∀ r ≤ m, HasFDerivAt (Function.uncurry g_T)
      ((M ((i - m) + r)).coprod (H ((i - m) + r)))
      (lam₀, unrollSGD g_T α (unrollSGD g_T α w₀ (i - m) lam₀) r lam₀) := fun r hr ↦ by
    rw [unrollSGD_add_apply]; exact hg ((i - m) + r) (Nat.le_add_right _ _) (by omega)
  have hbase := hasFDerivAt_unrollSGD hg'
  change HasFDerivAt (unrollSGD g_T α (unrollSGD g_T α w₀ ((i + 1) - (m + 1)) lam₀) (m + 1)) _ lam₀
  rw [hsub]
  refine hbase.congr_fderiv ?_
  congr 2; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hidx : (i - m) + (m - j) = i - j := by omega
  have hprod : orderedOpProd (fun r ↦ ContinuousLinearMap.id ℝ W - α • H ((i - m) + r)) m j =
      orderedOpProd (fun r ↦ ContinuousLinearMap.id ℝ W - α • H r) i j := by
    simp only [orderedOpProd_def]; congr 1
    refine List.map_congr_left fun k hk ↦ ?_
    have hkj : k < j := List.mem_range.mp hk
    have hk_idx : (i - m) + (m - k) = i - k := by omega
    rw [hk_idx]
  rw [hprod, hidx]

/-- **Theorem `[Neumann-SGD]` (finite-step stationary equivalence)**: unrolling SGD for $i + 1$
steps starting from a stationary weight vector $w^*$ ($g_{\mathrm{T}}(\lambda, w^*) = 0$) yields
exact Fréchet Jacobian $-(\mathrm{neumannPartialSum}\; H\; \alpha\; i) \circ M$ at $\lambda$. -/
theorem neumann_sgd_fderiv_at_stationary {g_T : Λ → W → W} {α : ℝ} {wStar : W} {lam : Λ}
    {M : Λ →L[ℝ] W} {H : W →L[ℝ] W} (hg0 : g_T lam wStar = 0)
    (hg : HasFDerivAt (Function.uncurry g_T) (M.coprod H) (lam, wStar)) (i : ℕ) :
    HasFDerivAt (unrollSGD g_T α wStar (i + 1)) (-(neumannPartialSum H α i).comp M) lam ∧
      fderiv ℝ (unrollSGD g_T α wStar (i + 1)) lam = -(neumannPartialSum H α i).comp M := by
  have hg_all : ∀ r ≤ i, HasFDerivAt (Function.uncurry g_T)
      (M.coprod H) (lam, unrollSGD g_T α wStar r lam) := fun r _ ↦ by
    rwa [unrollSGD_eq_of_stationary hg0 r]
  have hd : HasFDerivAt (unrollSGD g_T α wStar (i + 1))
      (-(neumannPartialSum H α i).comp M) lam :=
    (hasFDerivAt_unrollSGD (M := fun _ ↦ M) (H := fun _ ↦ H) hg_all).congr_fderiv
      (by ext v; simp [neumannPartialSum_def, orderedOpProd_const, sum_apply])
  exact ⟨hd, hd.fderiv⟩

/-- **Theorem `[Neumann-SGD]` (asymptotic convergence to IFT given `H_equiv`)**: on a Banach space
`W`, if $w^*$ is stationary and `‖id - α • H‖ < 1`, the unrolled SGD Jacobians converge in operator
norm as $i \to \infty$ to $-H^{-1} \circ M$. -/
theorem neumann_sgd_tendsto_ift_of_equiv [CompleteSpace W]
    {g_T : Λ → W → W} {α : ℝ} {wStar : W} {lam : Λ}
    {M : Λ →L[ℝ] W} {H : W →L[ℝ] W} {H_equiv : W ≃L[ℝ] W}
    (hH : (H_equiv : W →L[ℝ] W) = H) (hg0 : g_T lam wStar = 0)
    (hg : HasFDerivAt (Function.uncurry g_T) (M.coprod H) (lam, wStar))
    (hU : ‖ContinuousLinearMap.id ℝ W - α • H‖ < 1) :
    Tendsto (fun i : ℕ ↦ fderiv ℝ (unrollSGD g_T α wStar (i + 1)) lam)
        atTop (𝓝 (-(H_equiv.symm : W →L[ℝ] W).comp M)) ∧
      ∀ i : ℕ, ‖fderiv ℝ (unrollSGD g_T α wStar (i + 1)) lam -
          (-(H_equiv.symm : W →L[ℝ] W).comp M)‖ ≤
        (|α| * ‖ContinuousLinearMap.id ℝ W - α • H‖ ^ (i + 1) /
          (1 - ‖ContinuousLinearMap.id ℝ W - α • H‖)) * ‖M‖ := by
  have hrate : ∀ i : ℕ, ‖fderiv ℝ (unrollSGD g_T α wStar (i + 1)) lam -
        (-(H_equiv.symm : W →L[ℝ] W).comp M)‖ ≤
      (|α| * ‖ContinuousLinearMap.id ℝ W - α • H‖ ^ (i + 1) /
        (1 - ‖ContinuousLinearMap.id ℝ W - α • H‖)) * ‖M‖ := fun i ↦ by
    rw [(neumann_sgd_fderiv_at_stationary hg0 hg i).2]
    have hsub : -(neumannPartialSum H α i).comp M - (-(H_equiv.symm : W →L[ℝ] W).comp M) =
        ((H_equiv.symm : W →L[ℝ] W) - neumannPartialSum H α i).comp M := by
      ext v; simp [sub_eq_add_neg, add_comm]
    rw [hsub]
    exact (ContinuousLinearMap.opNorm_comp_le _ M).trans
      (mul_le_mul_of_nonneg_right (norm_inv_sub_neumannPartialSum_le hH hU i) (norm_nonneg M))
  refine ⟨?_, hrate⟩
  let r := ‖ContinuousLinearMap.id ℝ W - α • H‖
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun i : ℕ ↦ (|α| * r ^ (i + 1) / (1 - r)) * ‖M‖)
    (fun _ ↦ norm_nonneg _) hrate ?_
  have hp : Tendsto (fun i : ℕ ↦ r ^ (i + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hU).comp (tendsto_add_atTop_nat 1)
  simpa [mul_div_assoc] using ((hp.const_mul |α|).div_const (1 - r)).mul_const ‖M‖

/-- **Theorem `[Neumann-SGD]` (constructing `H_equiv` from contractivity)**: on a nontrivial Banach
space `W`, contractivity `‖id - α • H‖ < 1` guarantees `α ≠ 0`, invertibility of `H`, and
operator-norm convergence of the unrolled SGD Jacobians to
$-(\mathrm{neumannHessianEquiv}\; H\; \alpha\; hU)^{-1} \circ M$. -/
theorem neumann_sgd_tendsto_ift [CompleteSpace W] [Nontrivial W]
    {g_T : Λ → W → W} {α : ℝ} {wStar : W} {lam : Λ}
    {M : Λ →L[ℝ] W} {H : W →L[ℝ] W} (hg0 : g_T lam wStar = 0)
    (hg : HasFDerivAt (Function.uncurry g_T) (M.coprod H) (lam, wStar))
    (hU : ‖ContinuousLinearMap.id ℝ W - α • H‖ < 1) :
    α ≠ 0 ∧
      Tendsto (fun i : ℕ ↦ fderiv ℝ (unrollSGD g_T α wStar (i + 1)) lam)
        atTop (𝓝 (-((neumannHessianEquiv H α hU).symm : W →L[ℝ] W).comp M)) :=
  ⟨alpha_ne_zero_of_contractive hU,
    (neumann_sgd_tendsto_ift_of_equiv (H_equiv := neumannHessianEquiv H α hU)
      (coe_neumannHessianEquiv H α hU) hg0 hg hU).1⟩

end UnrolledSGD

/-! ### 4. Concrete Intended-Domain Multi-Dimensional Anisotropic Witness -/

section AnisotropicWitness

/-- Non-scalar 2D anisotropic positive-definite Hessian operator $\mathrm{diag}(1, 3)$ on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def anisoHessian :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (EuclideanSpace.single 0 (1 : ℝ)) +
    (3 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) 1).smulRight (EuclideanSpace.single 1 (1 : ℝ))

private lemma anisoHessian_apply_zero (w : EuclideanSpace ℝ (Fin 2)) :
    anisoHessian w 0 = w 0 := by simp [anisoHessian]

private lemma anisoHessian_apply_one (w : EuclideanSpace ℝ (Fin 2)) :
    anisoHessian w 1 = 3 * w 1 := by simp [anisoHessian]

/-- Explicit `ContinuousLinearEquiv` for `anisoHessian` with inverse $\mathrm{diag}(1, 1/3)$. -/
noncomputable def anisoHessianEquiv :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearEquiv.equivOfInverse anisoHessian
    ((EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (EuclideanSpace.single 0 (1 : ℝ)) +
      (1 / 3 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) 1).smulRight (EuclideanSpace.single 1 (1 : ℝ)))
    (fun w ↦ by ext i; fin_cases i <;> simp [anisoHessian])
    (fun w ↦ by ext i; fin_cases i <;> simp [anisoHessian])

/-- With step size $\alpha = 1/2$, `id - (1/2) • anisoHessian` has norm at most $1/2 < 1$. -/
theorem norm_id_sub_half_anisoHessian_lt_one :
    ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) - (1 / 2 : ℝ) • anisoHessian‖ < 1 := by
  let U := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) - (1 / 2 : ℝ) • anisoHessian
  have hbound : ‖U‖ ≤ 1 / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w ↦ ?_
    have h0 : (U w).ofLp 0 = (1 / 2 : ℝ) * w.ofLp 0 := by simp [U, anisoHessian]; ring
    have h1 : (U w).ofLp 1 = -(1 / 2 : ℝ) * w.ofLp 1 := by simp [U, anisoHessian]; ring
    have hsq : ‖U w‖ ^ 2 = ((1 / 2 : ℝ) * ‖w‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two, h0, h1]
      ring
    have hnn : 0 ≤ (1 / 2 : ℝ) * ‖w‖ := mul_nonneg (by norm_num) (norm_nonneg w)
    exact (sq_eq_sq₀ (norm_nonneg _) hnn).mp hsq |>.le
  linarith

/-- Concrete 2D anisotropic witness on $\Lambda = W = \text{EuclideanSpace } \mathbb{R}
\text{ (Fin 2)}$ with non-scalar Hessian $\mathrm{diag}(1, 3)$ and $\alpha = 1/2$, jointly
inhabiting and verifying `implicit_function_theorem_complete`, `approxInverseHVP`, and
`neumann_sgd_tendsto_ift`. -/
theorem anisotropic_ift_neumann_sgd_witness
    (lam₀ : EuclideanSpace ℝ (Fin 2)) (v₁ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) :
    let W2 := EuclideanSpace ℝ (Fin 2)
    let g_T : W2 → W2 → W2 := fun lam w ↦ anisoHessian w - lam
    let w₀ : W2 := anisoHessianEquiv.symm lam₀
    (anisoHessian (EuclideanSpace.single 0 1) ≠ (3 : ℝ) • EuclideanSpace.single 0 1 ∧
      anisoHessian (EuclideanSpace.single 1 1) = (3 : ℝ) • EuclideanSpace.single 1 1) ∧
    ‖ContinuousLinearMap.id ℝ W2 - (1 / 2 : ℝ) • anisoHessian‖ < 1 ∧
    (∃ (U : Set W2) (wStar : W2 → W2),
      IsOpen U ∧ lam₀ ∈ U ∧ wStar lam₀ = w₀ ∧ (∀ lam ∈ U, g_T lam (wStar lam) = 0) ∧
      HasStrictFDerivAt wStar (anisoHessianEquiv.symm : W2 →L[ℝ] W2) lam₀) ∧
    (∀ i : ℕ, approxInverseHVP anisoHessian (1 / 2) v₁ i =
      v₁.comp (neumannPartialSum anisoHessian (1 / 2) i)) ∧
    Tendsto (fun i : ℕ ↦ fderiv ℝ (unrollSGD g_T (1 / 2) w₀ (i + 1)) lam₀)
      atTop (𝓝 (anisoHessianEquiv.symm : W2 →L[ℝ] W2)) := by
  intro W2 g_T w₀
  have hcoe : (anisoHessianEquiv : W2 →L[ℝ] W2) = anisoHessian := rfl
  have hg0 : g_T lam₀ w₀ = 0 :=
    sub_eq_zero.mpr (anisoHessianEquiv.apply_symm_apply lam₀)
  have hL : Function.uncurry g_T =
      ((-ContinuousLinearMap.id ℝ W2).coprod (anisoHessianEquiv : W2 →L[ℝ] W2) :
        W2 × W2 →L[ℝ] W2) := by
    funext ⟨l, w⟩; simp [g_T, hcoe, sub_eq_add_neg, add_comm]
  have hg_smooth : ContDiffAt ℝ 1 (Function.uncurry g_T) (lam₀, w₀) := by
    rw [hL]; exact ContinuousLinearMap.contDiff _ |>.contDiffAt
  have hg_deriv : HasFDerivAt (Function.uncurry g_T)
      ((-ContinuousLinearMap.id ℝ W2).coprod (anisoHessianEquiv : W2 →L[ℝ] W2)) (lam₀, w₀) := by
    rw [hL]; exact ContinuousLinearMap.hasFDerivAt _
  have htarget : -((anisoHessianEquiv.symm : W2 →L[ℝ] W2).comp (-ContinuousLinearMap.id ℝ W2)) =
      (anisoHessianEquiv.symm : W2 →L[ℝ] W2) := by ext w; simp
  refine ⟨⟨?_, ?_⟩, norm_id_sub_half_anisoHessian_lt_one, ?_,
    approxInverseHVP_eq_comp_neumannPartialSum anisoHessian (1 / 2) v₁, ?_⟩
  · intro hscalar
    have h0 := congrArg (fun x : W2 ↦ x 0) hscalar
    simp [anisoHessian_apply_zero] at h0
  · ext i; fin_cases i <;> simp [anisoHessian_apply_zero, anisoHessian_apply_one]
  · obtain ⟨U, wStar, hUo, hmem, hw₀, hz, _, hstrict, _⟩ :=
      implicit_function_theorem_complete hg_smooth hg0 hg_deriv
    rw [htarget] at hstrict
    exact ⟨U, wStar, hUo, hmem, hw₀, hz, hstrict⟩
  · have ht := (neumann_sgd_tendsto_ift_of_equiv (H_equiv := anisoHessianEquiv) hcoe hg0
      (hcoe ▸ hg_deriv) norm_id_sub_half_anisoHessian_lt_one).1
    rwa [htarget] at ht

end AnisotropicWitness

end Papers.arxiv_2407_01526
