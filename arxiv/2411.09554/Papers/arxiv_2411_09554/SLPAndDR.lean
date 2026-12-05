module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei-Yang Zhang, Feng-Lian Dong, Zhi-Wei
   Wei, Yan-Ru Wang, Ze-Jin Xu, Wei-Kun Chen, Yu-Hong Dai, "Distributed Recursion Revisited",
   arXiv:2411.09554, https://arxiv.org/abs/2411.09554. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_09554/README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2411_09554.Formulations

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Successive Linear Programming and the Distributed Recursion Algorithm

This module formalizes Section 2.2 of Zhang et al. (`arXiv:2411.09554`):

1. **General SLP subproblem `(LP(x^t))`**: `Optimization.NonlinearProgram` first-order Taylor
   linearization `linearizeNLP`, inner-product gradient form, and fixed-point feasibility soundness.
2. **Classic SLP for `(P)` (`SLP(\alpha^t, y^t)`, Algorithm 1)**: `slpBilinearApprox`
   (`\eqref{tmp-approx}`) proved equal to the exact Fréchet Taylor expansion of
   `\alpha_{\ell k} y_{\ell j}`, `Network.IsSLP_P_Feasible`, exact correspondence with
   `linearizeNLP (toNLP_P N) (yt, \alpha t)`, and Algorithm 1 fixed-point soundness (`IsPFeasible`).
3. **Distributed Recursion (`DR(\alpha^t, y^t)`, Algorithm 2)**: `sigmaApproxRaw`, `sigmaApprox`
   (`\eqref{tmp-approx2}`, `\eqref{sigmaapprox}`), quality error `qualityError` (`\eqref{def:R}`),
   distribution factor `distFactor` (`\eqref{def:beta}`, `\sum_j \beta^t_{\ell j} = 1`),
   `Network.IsDRRawFeasible`, `Network.IsDRFeasible`, `toNLP_DR`, and Algorithm 2 fixed-point
   soundness (`y^{t+1} = y^t` yields feasible solutions of `(F)` and `(P)`).
4. **Lasdon–Joffe (1990) equivalence & Greenberg (1995) blocking**: `(DR)` and `(SLP-P)` are
   equivalent whenever every pool has positive outflow (`0 < poolOutflow yt l`), while vanishing
   pool outflow can block pool flow in `(SLP-P)` (`slp_P_blocks_pool_of_poolOutflow_eq_zero_lt`,
   `exists_slp_P_blocked_drFeasible`).

## Main declarations

* `linearizeNLP`, `isFeasible_linearizeNLP_self_iff`, `slp_fixed_point_isFeasible`: general SLP
  Taylor approximation `\text{LP}(x^t)` and fixed-point soundness.
* `slpBilinearApprox`, `slpBilinearApprox_eq_taylor`, `Network.IsSLP_P_Feasible`,
  `isFeasible_linearizeNLP_toNLP_P_iff`, `isPFeasible_of_isSLP_P_Feasible_self`:
  `(SLP(\alpha^t, y^t))` and Algorithm 1 fixed-point theorem.
* `sigmaApproxRaw`, `sigmaApprox`, `qualityError`, `distFactor`, `sum_distFactor_eq_one`,
  `Network.IsDRRawFeasible`, `Network.IsDRFeasible`, `toNLP_DR`,
  `isFFeasible_of_isDRFeasible_self`, `isPFeasible_of_isDRFeasible_self`,
  `dr_fixed_point_isFeasible`: `(DR(\alpha^t, y^t))` and Algorithm 2 fixed-point theorem.
* `isDRRawFeasible_iff_exists_isSLP_P_Feasible_of_pos`, `sSup_drRaw_eq_sSup_slp_of_pos`:
  Lasdon–Joffe equivalence for positive pool outflows.
* `slp_P_blocks_pool_of_poolOutflow_eq_zero_lt`, `slp_P_blocks_pool_of_poolOutflow_eq_zero_gt`,
  `exists_slp_P_blocked_drFeasible`: Greenberg blocking lemma and strict separation witness.

## Source correspondence

Compiled source `arXiv:2411.09554` (`section_problem-arXiv.tex`, Section 2.2 `\label{subsec:DR}`):
* `\label{prob:nlp}`, `\label{prob:nlp-Delta}`: `linearizeNLP`, `isFeasible_linearizeNLP_self_iff`.
* `\label{tmp-approx}`, `\label{SLP:material-balance-ell}`–
  `\label{SLP:material-balance-j-ub}`, `\label{alg:SLP0}`: `slpBilinearApprox`,
  `Network.IsSLP_P_Feasible`, `isFeasible_linearizeNLP_toNLP_P_iff`.
* `\label{tmp-approx2}`, `\label{alg:DR-pooling-P}`:
  `sigmaApproxRaw`, `sigmaApprox`, `Network.IsDRRawFeasible`, `Network.IsDRFeasible` (note:
  `\eqref{prob:pooling-P-DR}` prints `c_{ij}` for `w_{ij}`; we uniformly use `N.arcWeight`).
* `\label{def:R}`, `\label{def:beta}`: `qualityError`, `distFactor`, `sum_distFactor_eq_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_09554

open Finset Optimization
open scoped InnerProductSpace

/-! ### 1. General SLP Linearization `LP(x^t)` -/

section GeneralSLP

variable {E ιEq ιIneq : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- First-order Taylor linearization `LP(x^t)` (`\eqref{prob:nlp-Delta}`) of a nonlinear program
`P` at base point `xt`, linearizing objective and constraints via Fréchet derivatives. -/
noncomputable def linearizeNLP (P : NonlinearProgram E ιEq ιIneq) (xt : E) :
    NonlinearProgram E ιEq ιIneq where
  obj := fun x ↦ P.obj xt + fderiv ℝ P.obj xt (x - xt)
  eqCon := fun i x ↦ P.eqCon i xt + fderiv ℝ (P.eqCon i) xt (x - xt)
  ineqCon := fun j x ↦ P.ineqCon j xt + fderiv ℝ (P.ineqCon j) xt (x - xt)

theorem linearizeNLP_def (P : NonlinearProgram E ιEq ιIneq) (xt : E) :
    linearizeNLP P xt =
      ⟨fun x ↦ P.obj xt + fderiv ℝ P.obj xt (x - xt),
       fun i x ↦ P.eqCon i xt + fderiv ℝ (P.eqCon i) xt (x - xt),
       fun j x ↦ P.ineqCon j xt + fderiv ℝ (P.ineqCon j) xt (x - xt)⟩ := rfl

@[simp, grind =] theorem linearizeNLP_obj_apply (P : NonlinearProgram E ιEq ιIneq) (xt x : E) :
    (linearizeNLP P xt).obj x = P.obj xt + fderiv ℝ P.obj xt (x - xt) := rfl

@[simp, grind =] theorem linearizeNLP_eqCon_apply (P : NonlinearProgram E ιEq ιIneq)
    (xt : E) (i : ιEq) (x : E) :
    (linearizeNLP P xt).eqCon i x = P.eqCon i xt + fderiv ℝ (P.eqCon i) xt (x - xt) := rfl

@[simp, grind =] theorem linearizeNLP_ineqCon_apply (P : NonlinearProgram E ιEq ιIneq)
    (xt : E) (j : ιIneq) (x : E) :
    (linearizeNLP P xt).ineqCon j x = P.ineqCon j xt + fderiv ℝ (P.ineqCon j) xt (x - xt) := rfl

theorem linearizeNLP_obj_self (P : NonlinearProgram E ιEq ιIneq) (xt : E) :
    (linearizeNLP P xt).obj xt = P.obj xt := by simp

theorem linearizeNLP_eqCon_self (P : NonlinearProgram E ιEq ιIneq) (xt : E) (i : ιEq) :
    (linearizeNLP P xt).eqCon i xt = P.eqCon i xt := by simp

theorem linearizeNLP_ineqCon_self (P : NonlinearProgram E ιEq ιIneq) (xt : E)
    (j : ιIneq) :
    (linearizeNLP P xt).ineqCon j xt = P.ineqCon j xt := by simp

/-- Fixed-point feasibility of the general SLP subproblem: `xt` is feasible for `LP(xt)` iff
`xt` is feasible for `P`. -/
theorem isFeasible_linearizeNLP_self_iff (P : NonlinearProgram E ιEq ιIneq) (xt : E) :
    (linearizeNLP P xt).IsFeasible xt ↔ P.IsFeasible xt := by
  simp [NonlinearProgram.isFeasible_iff]

/-- If an iterate sequence `xSeq` of `(LP(x^t))` terminates at a fixed point
`xSeq (t + 1) = xSeq t` with `(linearizeNLP P (xSeq t)).IsFeasible (xSeq (t + 1))`, then
`xSeq (t + 1)` is feasible for `P`. -/
theorem slp_fixed_point_isFeasible (P : NonlinearProgram E ιEq ιIneq) (xSeq : ℕ → E) (t : ℕ)
    (hstep : (linearizeNLP P (xSeq t)).IsFeasible (xSeq (t + 1)))
    (hfix : xSeq (t + 1) = xSeq t) : P.IsFeasible (xSeq (t + 1)) := by
  rw [← hfix] at hstep
  exact (isFeasible_linearizeNLP_self_iff P (xSeq (t + 1))).1 hstep

end GeneralSLP

section GeneralSLPInner

variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Gradient inner-product form of `linearizeNLP` objective `f(x^t) + ⟪∇f(x^t), x - x^t⟫`. -/
theorem linearizeNLP_obj_eq_inner (P : NonlinearProgram E ιEq ιIneq) {xt : E}
    (hf : DifferentiableAt ℝ P.obj xt) (x : E) :
    (linearizeNLP P xt).obj x = P.obj xt + ⟪gradient P.obj xt, x - xt⟫_ℝ := by
  rw [linearizeNLP_obj_apply, HasFDerivAt.fderiv hf.hasGradientAt,
    InnerProductSpace.toDual_apply_apply]

/-- Gradient inner-product form of `linearizeNLP` inequality constraints. -/
theorem linearizeNLP_ineqCon_eq_inner (P : NonlinearProgram E ιEq ιIneq) {xt : E} (j : ιIneq)
    (hg : DifferentiableAt ℝ (P.ineqCon j) xt) (x : E) :
    (linearizeNLP P xt).ineqCon j x =
      P.ineqCon j xt + ⟪gradient (P.ineqCon j) xt, x - xt⟫_ℝ := by
  rw [linearizeNLP_ineqCon_apply, HasFDerivAt.fderiv hg.hasGradientAt,
    InnerProductSpace.toDual_apply_apply]

end GeneralSLPInner

/-! ### 2. Classic SLP for `(P)`: `SLP(\alpha^t, y^t)` and Algorithm 1 -/

section SLPBilinear

variable {I L J K : Type*} [DecidableEq I] [DecidableEq L] [DecidableEq J]

/-- First-order Taylor approximation of the bilinear term `\alpha_{\ell k} y_{\ell j}` around
`(y^t, \alpha^t)` from `\eqref{tmp-approx}`: `\alpha^t_{\ell k} y_{\ell j} +
y^t_{\ell j}(\alpha_{\ell k} - \alpha^t_{\ell k})`. -/
noncomputable def slpBilinearApprox (N : Network I L J K) (yt : N.Arc → ℝ) (αt : L → K → ℝ)
    (y : N.Arc → ℝ) (αL : L → K → ℝ) (l : L) (j : J) (k : K) : ℝ :=
  αt l k * N.flowLJ y l j + N.flowLJ yt l j * (αL l k - αt l k)

theorem slpBilinearApprox_def (N : Network I L J K) (yt : N.Arc → ℝ) (αt : L → K → ℝ)
    (y : N.Arc → ℝ) (αL : L → K → ℝ) (l : L) (j : J) (k : K) :
    slpBilinearApprox N yt αt y αL l j k =
      αt l k * N.flowLJ y l j + N.flowLJ yt l j * (αL l k - αt l k) := rfl

/-- Expanded three-term first-order Taylor series form `\eqref{tmp-approx}`. -/
theorem slpBilinearApprox_eq_expanded (N : Network I L J K) (yt : N.Arc → ℝ) (αt : L → K → ℝ)
    (y : N.Arc → ℝ) (αL : L → K → ℝ) (l : L) (j : J) (k : K) :
    slpBilinearApprox N yt αt y αL l j k =
      αt l k * N.flowLJ yt l j + αt l k * (N.flowLJ y l j - N.flowLJ yt l j) +
        N.flowLJ yt l j * (αL l k - αt l k) := by
  rw [slpBilinearApprox_def]; ring

@[simp] theorem slpBilinearApprox_self (N : Network I L J K) (y : N.Arc → ℝ) (αL : L → K → ℝ)
    (l : L) (j : J) (k : K) :
    slpBilinearApprox N y αL y αL l j k = αL l k * N.flowLJ y l j := by
  simp [slpBilinearApprox_def]

/-- Sum of `slpBilinearApprox` over output nodes `j : J` gives the right-hand side of
`\eqref{SLP:material-balance-ell}`. -/
theorem sum_slpBilinearApprox [Fintype J] (N : Network I L J K) (yt : N.Arc → ℝ) (αt : L → K → ℝ)
    (y : N.Arc → ℝ) (αL : L → K → ℝ) (l : L) (k : K) :
    ∑ j : J, slpBilinearApprox N yt αt y αL l j k =
      αt l k * N.poolOutflow y l + (αL l k - αt l k) * N.poolOutflow yt l := by
  simp only [slpBilinearApprox_def, sum_add_distrib, ← mul_sum, ← sum_mul, Network.poolOutflow_def]
  ring

end SLPBilinear

section SLPBilinearDeriv

variable {I L J K : Type*} [DecidableEq I] [DecidableEq L] [DecidableEq J]

omit [DecidableEq I] [DecidableEq L] [DecidableEq J] in
private theorem hasFDerivAt_alphaProj {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (l : L) (k : K) (z : E × (L → K → ℝ)) :
    HasFDerivAt (fun w : E × (L → K → ℝ) ↦ w.2 l k)
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K ↦ ℝ) k).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : L ↦ K → ℝ) l)).comp
        (ContinuousLinearMap.snd ℝ E (L → K → ℝ))) z :=
  (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K ↦ ℝ) k).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : L ↦ K → ℝ) l)).comp
    (ContinuousLinearMap.snd ℝ E (L → K → ℝ))).hasFDerivAt

/-- Exact Fréchet derivative of the bilinear term `z ↦ z.2 l k * N.flowLJ z.1 l j` on
`(N.Arc → ℝ) × (L → K → ℝ)`. -/
theorem hasFDerivAt_bilinearTerm [Finite L] [Finite K] (N : Network I L J K) (l : L) (j : J)
    (k : K) (z : (N.Arc → ℝ) × (L → K → ℝ)) :
    HasFDerivAt (fun w : (N.Arc → ℝ) × (L → K → ℝ) ↦ w.2 l k * N.flowLJ w.1 l j)
      (z.2 l k • ((N.flowLJCLM l j).comp (ContinuousLinearMap.fst ℝ (N.Arc → ℝ) (L → K → ℝ))) +
        N.flowLJ z.1 l j • (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K ↦ ℝ) k).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : L ↦ K → ℝ) l)).comp
          (ContinuousLinearMap.snd ℝ (N.Arc → ℝ) (L → K → ℝ)))) z := by
  let _ := Fintype.ofFinite L
  let _ := Fintype.ofFinite K
  have h1 : HasFDerivAt (fun w : (N.Arc → ℝ) × (L → K → ℝ) ↦ w.2 l k)
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K ↦ ℝ) k).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : L ↦ K → ℝ) l)).comp
        (ContinuousLinearMap.snd ℝ (N.Arc → ℝ) (L → K → ℝ))) z :=
    hasFDerivAt_alphaProj l k z
  have h2 : HasFDerivAt (fun w : (N.Arc → ℝ) × (L → K → ℝ) ↦ N.flowLJ w.1 l j)
      ((N.flowLJCLM l j).comp (ContinuousLinearMap.fst ℝ (N.Arc → ℝ) (L → K → ℝ))) z :=
    (N.hasFDerivAt_flowLJ l j z.1).comp z hasFDerivAt_fst
  exact h1.mul h2

/-- `slpBilinearApprox` equals the exact first-order Taylor expansion of
`w ↦ w.2 l k * N.flowLJ w.1 l j` at `(yt, αt)` using `fderiv`. -/
theorem slpBilinearApprox_eq_taylor [Finite L] [Finite K] (N : Network I L J K) (yt : N.Arc → ℝ)
    (αt : L → K → ℝ) (y : N.Arc → ℝ) (αL : L → K → ℝ) (l : L) (j : J) (k : K) :
    slpBilinearApprox N yt αt y αL l j k =
      αt l k * N.flowLJ yt l j +
        fderiv ℝ (fun w : (N.Arc → ℝ) × (L → K → ℝ) ↦ w.2 l k * N.flowLJ w.1 l j) (yt, αt)
          ((y, αL) - (yt, αt)) := by
  let _ := Fintype.ofFinite L
  let _ := Fintype.ofFinite K
  rw [(hasFDerivAt_bilinearTerm N l j k (yt, αt)).fderiv]
  have hf : (ContinuousLinearMap.fst ℝ (N.Arc → ℝ) (L → K → ℝ)) ((y, αL) - (yt, αt)) =
      y - yt := rfl
  have hs : (ContinuousLinearMap.snd ℝ (N.Arc → ℝ) (L → K → ℝ)) ((y, αL) - (yt, αt)) =
      αL - αt := rfl
  rw [add_apply, smul_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hf, hs,
    Network.flowLJCLM_apply, Network.flowLJ_sub, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.proj_apply, Pi.sub_apply, Pi.sub_apply, smul_eq_mul, smul_eq_mul,
    slpBilinearApprox_def]
  ring

end SLPBilinearDeriv

section TaylorHelpers

private lemma taylor_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] ℝ) (xt x : E) :
    A xt + fderiv ℝ A xt (x - xt) = A x := by
  rw [A.hasFDerivAt.fderiv, map_sub]; ring

private lemma taylor_const_sub_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (A : E →L[ℝ] ℝ) (xt x : E) :
    (c - A xt) + fderiv ℝ (fun w ↦ c - A w) xt (x - xt) = c - A x := by
  have h : HasFDerivAt (fun w ↦ c - A w) (-A) xt := A.hasFDerivAt.const_sub c
  rw [h.fderiv, neg_apply, map_sub]; ring

private lemma taylor_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {xt : E} (hf : DifferentiableAt ℝ f xt) (hg : DifferentiableAt ℝ g xt)
    (x : E) :
    (f xt + g xt) + fderiv ℝ (fun w ↦ f w + g w) xt (x - xt) =
      (f xt + fderiv ℝ f xt (x - xt)) + (g xt + fderiv ℝ g xt (x - xt)) := by
  rw [(hf.hasFDerivAt.fun_add hg.hasFDerivAt).fderiv, add_apply]; ring

private lemma taylor_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {xt : E} (hf : DifferentiableAt ℝ f xt) (hg : DifferentiableAt ℝ g xt)
    (x : E) :
    (f xt - g xt) + fderiv ℝ (fun w ↦ f w - g w) xt (x - xt) =
      (f xt + fderiv ℝ f xt (x - xt)) - (g xt + fderiv ℝ g xt (x - xt)) := by
  rw [(hf.hasFDerivAt.fun_sub hg.hasFDerivAt).fderiv, sub_apply]; ring

private lemma taylor_sum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} {xt : E} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) xt)
    (x : E) :
    (∑ i ∈ s, f i xt) + fderiv ℝ (fun w ↦ ∑ i ∈ s, f i w) xt (x - xt) =
      ∑ i ∈ s, (f i xt + fderiv ℝ (f i) xt (x - xt)) := by
  have hs : HasFDerivAt (fun w ↦ ∑ i ∈ s, f i w) (∑ i ∈ s, fderiv ℝ (f i) xt) xt :=
    HasFDerivAt.fun_sum fun i hi ↦ (hf i hi).hasFDerivAt
  rw [hs.fderiv, sum_apply, sum_add_distrib]

end TaylorHelpers

section SLP_P

variable {I L J K : Type*} [Fintype I] [Fintype L] [Fintype J]
  [DecidableEq I] [DecidableEq L] [DecidableEq J]

/-- Feasibility predicate of the classic SLP subproblem `SLP(\alpha^t, y^t)`
(`\eqref{prob:pooling-P-SLP}`), consisting of `(mcf)` and linearized balance constraints
`\eqref{SLP:material-balance-ell}`–`\eqref{SLP:material-balance-j-ub}`. -/
def Network.IsSLP_P_Feasible (N : Network I L J K) (yt : N.Arc → ℝ) (αt : L → K → ℝ)
    (y : N.Arc → ℝ) (αL : L → K → ℝ) : Prop :=
  N.IsLinearFlowFeasible y ∧
    (∀ l k, ∑ i : I, N.inputQuality i k * N.flowIL y i l =
      αt l k * N.poolOutflow y l + (αL l k - αt l k) * N.poolOutflow yt l) ∧
    (∀ j k, N.outputMinQuality j k * N.outputInflow y j ≤
      ∑ i : I, N.inputQuality i k * N.flowIJ y i j +
        ∑ l : L, slpBilinearApprox N yt αt y αL l j k) ∧
    (∀ j k, ∑ i : I, N.inputQuality i k * N.flowIJ y i j +
        ∑ l : L, slpBilinearApprox N yt αt y αL l j k ≤
      N.outputMaxQuality j k * N.outputInflow y j)

theorem Network.isSLP_P_Feasible_def (N : Network I L J K) (yt : N.Arc → ℝ) (αt : L → K → ℝ)
    (y : N.Arc → ℝ) (αL : L → K → ℝ) :
    N.IsSLP_P_Feasible yt αt y αL =
      (N.IsLinearFlowFeasible y ∧
        (∀ l k, ∑ i : I, N.inputQuality i k * N.flowIL y i l =
          αt l k * N.poolOutflow y l + (αL l k - αt l k) * N.poolOutflow yt l) ∧
        (∀ j k, N.outputMinQuality j k * N.outputInflow y j ≤
          ∑ i : I, N.inputQuality i k * N.flowIJ y i j +
            ∑ l : L, slpBilinearApprox N yt αt y αL l j k) ∧
        (∀ j k, ∑ i : I, N.inputQuality i k * N.flowIJ y i j +
            ∑ l : L, slpBilinearApprox N yt αt y αL l j k ≤
          N.outputMaxQuality j k * N.outputInflow y j)) := rfl

@[simp, grind =] theorem Network.isSLP_P_Feasible_iff (N : Network I L J K) (yt : N.Arc → ℝ)
    (αt : L → K → ℝ) (y : N.Arc → ℝ) (αL : L → K → ℝ) :
    N.IsSLP_P_Feasible yt αt y αL ↔
      N.IsLinearFlowFeasible y ∧
        (∀ l k, ∑ i : I, N.inputQuality i k * N.flowIL y i l =
          αt l k * N.poolOutflow y l + (αL l k - αt l k) * N.poolOutflow yt l) ∧
        (∀ j k, N.outputMinQuality j k * N.outputInflow y j ≤
          ∑ i : I, N.inputQuality i k * N.flowIJ y i j +
            ∑ l : L, slpBilinearApprox N yt αt y αL l j k) ∧
        (∀ j k, ∑ i : I, N.inputQuality i k * N.flowIJ y i j +
            ∑ l : L, slpBilinearApprox N yt αt y αL l j k ≤
          N.outputMaxQuality j k * N.outputInflow y j) := Iff.rfl

omit [Fintype I] [Fintype L] [Fintype J] [DecidableEq I] [DecidableEq L] [DecidableEq J] in
private lemma taylor_fst_clm [Finite L] [Finite K] (N : Network I L J K)
    (A : (N.Arc → ℝ) →L[ℝ] ℝ) (yt : N.Arc → ℝ) (αt : L → K → ℝ) (y : N.Arc → ℝ)
    (αL : L → K → ℝ) :
    A yt + fderiv ℝ (fun w : (N.Arc → ℝ) × (L → K → ℝ) ↦ A w.1) (yt, αt) ((y, αL) - (yt, αt)) =
      A y := by
  let _ := Fintype.ofFinite L
  let _ := Fintype.ofFinite K
  exact taylor_clm (A.comp (ContinuousLinearMap.fst ℝ (N.Arc → ℝ) (L → K → ℝ))) (yt, αt) (y, αL)

omit [Fintype I] [Fintype L] [Fintype J] [DecidableEq I] [DecidableEq L] [DecidableEq J] in
private lemma taylor_fst_const_sub_clm [Finite L] [Finite K] (N : Network I L J K) (c : ℝ)
    (A : (N.Arc → ℝ) →L[ℝ] ℝ) (yt : N.Arc → ℝ) (αt : L → K → ℝ) (y : N.Arc → ℝ)
    (αL : L → K → ℝ) :
    (c - A yt) +
        fderiv ℝ (fun w : (N.Arc → ℝ) × (L → K → ℝ) ↦ c - A w.1) (yt, αt) ((y, αL) - (yt, αt)) =
      c - A y := by
  let _ := Fintype.ofFinite L
  let _ := Fintype.ofFinite K
  exact taylor_const_sub_clm c
    (A.comp (ContinuousLinearMap.fst ℝ (N.Arc → ℝ) (L → K → ℝ))) (yt, αt) (y, αL)

omit [Fintype I] [Fintype L] in
private lemma taylor_bilinear_eq [Finite L] [Finite K] (N : Network I L J K) (yt : N.Arc → ℝ)
    (αt : L → K → ℝ) (y : N.Arc → ℝ) (αL : L → K → ℝ) (l : L) (k : K) :
    (αt l k * N.poolOutflow yt l) +
        fderiv ℝ (fun w : (N.Arc → ℝ) × (L → K → ℝ) ↦ w.2 l k * N.poolOutflow w.1 l) (yt, αt)
          ((y, αL) - (yt, αt)) =
      αt l k * N.poolOutflow y l + (αL l k - αt l k) * N.poolOutflow yt l := by
  let _ := Fintype.ofFinite L
  let _ := Fintype.ofFinite K
  have heq : (fun w : (N.Arc → ℝ) × (L → K → ℝ) ↦ w.2 l k * N.poolOutflow w.1 l) =
      fun w ↦ ∑ j : J, w.2 l k * N.flowLJ w.1 l j := by
    ext w; simp [Network.poolOutflow_def, mul_sum]
  have hlhs : αt l k * N.poolOutflow yt l = ∑ j : J, αt l k * N.flowLJ yt l j := by
    simp [Network.poolOutflow_def, mul_sum]
  rw [heq, hlhs, taylor_sum Finset.univ
    (fun j _ ↦ (hasFDerivAt_bilinearTerm N l j k (yt, αt)).differentiableAt) (y, αL)]
  rw [Finset.sum_congr rfl fun j _ ↦ (slpBilinearApprox_eq_taylor N yt αt y αL l j k).symm,
    sum_slpBilinearApprox]

private lemma linearize_mcf_eqCon [Fintype K] (N : Network I L J K) (yt y : N.Arc → ℝ)
    (αt αL : L → K → ℝ) (l : L) :
    (linearizeNLP (toNLP_P N) (yt, αt)).eqCon (.inl (.inl l)) (y, αL) =
      N.poolInflow y l - N.poolOutflow y l := by
  rw [linearizeNLP_eqCon_apply]
  have hfun : (toNLP_P N).eqCon (.inl (.inl l)) =
      fun w : (N.Arc → ℝ) × (L → K → ℝ) ↦ (N.poolInflowCLM l - N.poolOutflowCLM l) w.1 := by
    ext w; simp
  rw [hfun]
  simpa using taylor_fst_clm N (N.poolInflowCLM l - N.poolOutflowCLM l) yt αt y αL

private lemma linearize_mcf_ineqCon [Fintype K] (N : Network I L J K) (yt y : N.Arc → ℝ)
    (αt αL : L → K → ℝ) (c : I ⊕ L ⊕ J ⊕ N.Arc ⊕ N.Arc) :
    (linearizeNLP (toNLP_P N) (yt, αt)).ineqCon (.inl c) (y, αL) =
      (mcfHardProgram N).ineqCon c y := by
  rcases c with i | l | j | e | e
  · have hfun : (toNLP_P N).ineqCon (.inl (.inl i)) = fun w : (N.Arc → ℝ) × (L → K → ℝ) ↦
        N.nodeCap (.input i) - N.inputOutflowCLM i w.1 := by ext w; simp
    rw [linearizeNLP_ineqCon_apply, hfun, mcfHardProgram_ineqCon_inl, ← N.inputOutflowCLM_apply i y]
    exact taylor_fst_const_sub_clm N _ (N.inputOutflowCLM i) yt αt y αL
  · have hfun : (toNLP_P N).ineqCon (.inl (.inr (.inl l))) =
        fun w : (N.Arc → ℝ) × (L → K → ℝ) ↦
          N.nodeCap (.pool l) - N.poolOutflowCLM l w.1 := by ext w; simp
    rw [linearizeNLP_ineqCon_apply, hfun, mcfHardProgram_ineqCon_inr_inl,
      ← N.poolOutflowCLM_apply l y]
    exact taylor_fst_const_sub_clm N _ (N.poolOutflowCLM l) yt αt y αL
  · have hfun : (toNLP_P N).ineqCon (.inl (.inr (.inr (.inl j)))) =
        fun w : (N.Arc → ℝ) × (L → K → ℝ) ↦
          N.nodeCap (.output j) - N.outputInflowCLM j w.1 := by ext w; simp
    rw [linearizeNLP_ineqCon_apply, hfun, mcfHardProgram_ineqCon_inr_inr_inl,
      ← N.outputInflowCLM_apply j y]
    exact taylor_fst_const_sub_clm N _ (N.outputInflowCLM j) yt αt y αL
  · have hfun : (toNLP_P N).ineqCon (.inl (.inr (.inr (.inr (.inl e))))) =
        fun w : (N.Arc → ℝ) × (L → K → ℝ) ↦
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : N.Arc ↦ ℝ) e w.1 := by ext w; simp
    rw [linearizeNLP_ineqCon_apply, hfun]
    exact taylor_fst_clm N (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : N.Arc ↦ ℝ) e)
      yt αt y αL
  · have hfun : (toNLP_P N).ineqCon (.inl (.inr (.inr (.inr (.inr e))))) =
        fun w : (N.Arc → ℝ) × (L → K → ℝ) ↦ N.arcCap e.1 -
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : N.Arc ↦ ℝ) e w.1 := by ext w; simp
    rw [linearizeNLP_ineqCon_apply, hfun]
    exact taylor_fst_const_sub_clm N _
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : N.Arc ↦ ℝ) e) yt αt y αL

/-- Smooth LP subproblem `(toNLP_P N)` linearized via `linearizeNLP` matches `IsSLP_P_Feasible`
pointwise on `(y, αL)`. -/
theorem isFeasible_linearizeNLP_toNLP_P_iff [Fintype K] (N : Network I L J K)
    (yt : N.Arc → ℝ) (αt : L → K → ℝ) (y : N.Arc → ℝ) (αL : L → K → ℝ) :
    (linearizeNLP (toNLP_P N) (yt, αt)).IsFeasible (y, αL) ↔
      N.IsSLP_P_Feasible yt αt y αL := by
  let zt : (N.Arc → ℝ) × (L → K → ℝ) := (yt, αt)
  let z : (N.Arc → ℝ) × (L → K → ℝ) := (y, αL)
  have hDiffIL : ∀ (i : I) (l : L) (k : K), DifferentiableAt ℝ
      (fun w : (N.Arc → ℝ) × (L → K → ℝ) ↦ N.inputQuality i k * N.flowIL w.1 i l) zt := by
    intro i l k
    exact ((N.hasFDerivAt_flowIL i l zt.1).comp zt hasFDerivAt_fst).differentiableAt.const_mul _
  have hDiffIJ : ∀ (i : I) (j : J) (k : K), DifferentiableAt ℝ
      (fun w : (N.Arc → ℝ) × (L → K → ℝ) ↦ N.inputQuality i k * N.flowIJ w.1 i j) zt := by
    intro i j k
    exact ((N.hasFDerivAt_flowIJ i j zt.1).comp zt hasFDerivAt_fst).differentiableAt.const_mul _
  have hmcf_lin : (∀ l, (linearizeNLP (toNLP_P N) zt).eqCon (.inl (.inl l)) z = 0) ∧
      (∀ c, 0 ≤ (linearizeNLP (toNLP_P N) zt).ineqCon (.inl c) z) ↔
      N.IsLinearFlowFeasible y := by
    rw [← isFeasible_mcfHardProgram_iff N y, NonlinearProgram.isFeasible_iff]
    simp only [linearize_mcf_eqCon, linearize_mcf_ineqCon, zt, z, mcfHardProgram_eqCon_apply]
  have hbalL : ∀ l k,
      (linearizeNLP (toNLP_P N) zt).eqCon (Sum.inl (Sum.inr (l, k))) z =
        (∑ i : I, N.inputQuality i k * N.flowIL y i l) -
          (αt l k * N.poolOutflow y l + (αL l k - αt l k) * N.poolOutflow yt l) := by
    intro l k
    have hd1 : DifferentiableAt ℝ (fun w : (N.Arc → ℝ) × (L → K → ℝ) ↦
        ∑ i : I, N.inputQuality i k * N.flowIL w.1 i l) zt :=
      DifferentiableAt.fun_sum fun i _ ↦ hDiffIL i l k
    have hd2 : DifferentiableAt ℝ (fun w : (N.Arc → ℝ) × (L → K → ℝ) ↦
        w.2 l k * N.poolOutflow w.1 l) zt :=
      (hasFDerivAt_alphaProj l k zt).differentiableAt.mul
        ((N.hasFDerivAt_poolOutflow l zt.1).comp zt hasFDerivAt_fst).differentiableAt
    have hfun : (toNLP_P N).eqCon (Sum.inl (Sum.inr (l, k))) =
        fun w : (N.Arc → ℝ) × (L → K → ℝ) ↦
          (∑ i : I, N.inputQuality i k * N.flowIL w.1 i l) -
            w.2 l k * N.poolOutflow w.1 l := by ext w; simp
    rw [linearizeNLP_eqCon_apply, hfun, taylor_sub hd1 hd2 z]
    have ht1 : (∑ i : I, N.inputQuality i k * N.flowIL yt i l) +
        fderiv ℝ (fun w : (N.Arc → ℝ) × (L → K → ℝ) ↦
          ∑ i : I, N.inputQuality i k * N.flowIL w.1 i l) zt (z - zt) =
        ∑ i : I, N.inputQuality i k * N.flowIL y i l := by
      have hclm : (fun w : (N.Arc → ℝ) × (L → K → ℝ) ↦
            ∑ i : I, N.inputQuality i k * N.flowIL w.1 i l) =
          fun w ↦ (∑ i : I, N.inputQuality i k • N.flowILCLM i l) w.1 := by
        ext w; simp [smul_eq_mul]
      rw [hclm]
      dsimp only [zt, z]
      simpa [smul_eq_mul] using
        taylor_fst_clm N (∑ i : I, N.inputQuality i k • N.flowILCLM i l) yt αt y αL
    rw [ht1, taylor_bilinear_eq]
  have hbalJ_common : ∀ j k,
      ((∑ i : I, N.inputQuality i k * N.flowIJ yt i j +
          ∑ l : L, αt l k * N.flowLJ yt l j) +
        fderiv ℝ (fun w : (N.Arc → ℝ) × (L → K → ℝ) ↦
          ∑ i : I, N.inputQuality i k * N.flowIJ w.1 i j +
            ∑ l : L, w.2 l k * N.flowLJ w.1 l j) zt (z - zt)) =
      ∑ i : I, N.inputQuality i k * N.flowIJ y i j +
        ∑ l : L, slpBilinearApprox N yt αt y αL l j k := by
    intro j k
    have hd1 : DifferentiableAt ℝ (fun w : (N.Arc → ℝ) × (L → K → ℝ) ↦
        ∑ i : I, N.inputQuality i k * N.flowIJ w.1 i j) zt :=
      DifferentiableAt.fun_sum fun i _ ↦ hDiffIJ i j k
    have hd2 : DifferentiableAt ℝ (fun w : (N.Arc → ℝ) × (L → K → ℝ) ↦
        ∑ l : L, w.2 l k * N.flowLJ w.1 l j) zt :=
      DifferentiableAt.fun_sum fun l _ ↦ (hasFDerivAt_bilinearTerm N l j k zt).differentiableAt
    rw [taylor_add hd1 hd2 z]
    have ht1 : (∑ i : I, N.inputQuality i k * N.flowIJ yt i j) +
        fderiv ℝ (fun w : (N.Arc → ℝ) × (L → K → ℝ) ↦
          ∑ i : I, N.inputQuality i k * N.flowIJ w.1 i j) zt (z - zt) =
        ∑ i : I, N.inputQuality i k * N.flowIJ y i j := by
      have hclm : (fun w : (N.Arc → ℝ) × (L → K → ℝ) ↦
            ∑ i : I, N.inputQuality i k * N.flowIJ w.1 i j) =
          fun w ↦ (∑ i : I, N.inputQuality i k • N.flowIJCLM i j) w.1 := by
        ext w; simp [smul_eq_mul]
      rw [hclm]
      dsimp only [zt, z]
      simpa [smul_eq_mul] using
        taylor_fst_clm N (∑ i : I, N.inputQuality i k • N.flowIJCLM i j) yt αt y αL
    have ht2 : (∑ l : L, αt l k * N.flowLJ yt l j) +
        fderiv ℝ (fun w : (N.Arc → ℝ) × (L → K → ℝ) ↦
          ∑ l : L, w.2 l k * N.flowLJ w.1 l j) zt (z - zt) =
        ∑ l : L, slpBilinearApprox N yt αt y αL l j k := by
      rw [taylor_sum Finset.univ
        (fun l _ ↦ (hasFDerivAt_bilinearTerm N l j k zt).differentiableAt) z]
      exact Finset.sum_congr rfl fun l _ ↦ (slpBilinearApprox_eq_taylor N yt αt y αL l j k).symm
    rw [ht1, ht2]
  have hbalJ_lb : ∀ j k,
      (linearizeNLP (toNLP_P N) zt).ineqCon (Sum.inr (Sum.inl (j, k))) z =
        (∑ i : I, N.inputQuality i k * N.flowIJ y i j +
          ∑ l : L, slpBilinearApprox N yt αt y αL l j k) -
          N.outputMinQuality j k * N.outputInflow y j := by
    intro j k
    have hdA : DifferentiableAt ℝ (fun w : (N.Arc → ℝ) × (L → K → ℝ) ↦
        ∑ i : I, N.inputQuality i k * N.flowIJ w.1 i j +
          ∑ l : L, w.2 l k * N.flowLJ w.1 l j) zt :=
      (DifferentiableAt.fun_sum fun i _ ↦ hDiffIJ i j k).add
        (DifferentiableAt.fun_sum fun l _ ↦ (hasFDerivAt_bilinearTerm N l j k zt).differentiableAt)
    have hdB : DifferentiableAt ℝ (fun w : (N.Arc → ℝ) × (L → K → ℝ) ↦
        N.outputMinQuality j k * N.outputInflow w.1 j) zt :=
      ((N.hasFDerivAt_outputInflow j zt.1).comp zt hasFDerivAt_fst).differentiableAt.const_mul _
    have hfun : (toNLP_P N).ineqCon (Sum.inr (Sum.inl (j, k))) =
        fun w : (N.Arc → ℝ) × (L → K → ℝ) ↦
          (∑ i : I, N.inputQuality i k * N.flowIJ w.1 i j +
              ∑ l : L, w.2 l k * N.flowLJ w.1 l j) -
            N.outputMinQuality j k * N.outputInflow w.1 j := by ext w; simp
    rw [linearizeNLP_ineqCon_apply, hfun, taylor_sub hdA hdB z, hbalJ_common j k]
    have htB : N.outputMinQuality j k * N.outputInflow yt j +
        fderiv ℝ (fun w : (N.Arc → ℝ) × (L → K → ℝ) ↦
          N.outputMinQuality j k * N.outputInflow w.1 j) zt (z - zt) =
        N.outputMinQuality j k * N.outputInflow y j := by
      have hclm : (fun w : (N.Arc → ℝ) × (L → K → ℝ) ↦
            N.outputMinQuality j k * N.outputInflow w.1 j) =
          fun w ↦ (N.outputMinQuality j k • N.outputInflowCLM j) w.1 := by
        ext w; simp [smul_eq_mul]
      rw [hclm]
      dsimp only [zt, z]
      simpa [smul_eq_mul] using
        taylor_fst_clm N (N.outputMinQuality j k • N.outputInflowCLM j) yt αt y αL
    rw [htB]
  have hbalJ_ub : ∀ j k,
      (linearizeNLP (toNLP_P N) zt).ineqCon (Sum.inr (Sum.inr (j, k))) z =
        N.outputMaxQuality j k * N.outputInflow y j -
          (∑ i : I, N.inputQuality i k * N.flowIJ y i j +
            ∑ l : L, slpBilinearApprox N yt αt y αL l j k) := by
    intro j k
    have hdA : DifferentiableAt ℝ (fun w : (N.Arc → ℝ) × (L → K → ℝ) ↦
        ∑ i : I, N.inputQuality i k * N.flowIJ w.1 i j +
          ∑ l : L, w.2 l k * N.flowLJ w.1 l j) zt :=
      (DifferentiableAt.fun_sum fun i _ ↦ hDiffIJ i j k).add
        (DifferentiableAt.fun_sum fun l _ ↦ (hasFDerivAt_bilinearTerm N l j k zt).differentiableAt)
    have hdB : DifferentiableAt ℝ (fun w : (N.Arc → ℝ) × (L → K → ℝ) ↦
        N.outputMaxQuality j k * N.outputInflow w.1 j) zt :=
      ((N.hasFDerivAt_outputInflow j zt.1).comp zt hasFDerivAt_fst).differentiableAt.const_mul _
    have hfun : (toNLP_P N).ineqCon (Sum.inr (Sum.inr (j, k))) =
        fun w : (N.Arc → ℝ) × (L → K → ℝ) ↦
          N.outputMaxQuality j k * N.outputInflow w.1 j -
            (∑ i : I, N.inputQuality i k * N.flowIJ w.1 i j +
              ∑ l : L, w.2 l k * N.flowLJ w.1 l j) := by ext w; simp
    rw [linearizeNLP_ineqCon_apply, hfun, taylor_sub hdB hdA z, hbalJ_common j k]
    have htB : N.outputMaxQuality j k * N.outputInflow yt j +
        fderiv ℝ (fun w : (N.Arc → ℝ) × (L → K → ℝ) ↦
          N.outputMaxQuality j k * N.outputInflow w.1 j) zt (z - zt) =
        N.outputMaxQuality j k * N.outputInflow y j := by
      have hclm : (fun w : (N.Arc → ℝ) × (L → K → ℝ) ↦
            N.outputMaxQuality j k * N.outputInflow w.1 j) =
          fun w ↦ (N.outputMaxQuality j k • N.outputInflowCLM j) w.1 := by
        ext w; simp [smul_eq_mul]
      rw [hclm]
      dsimp only [zt, z]
      simpa [smul_eq_mul] using
        taylor_fst_clm N (N.outputMaxQuality j k • N.outputInflowCLM j) yt αt y αL
    rw [htB]
  rw [NonlinearProgram.isFeasible_iff, Network.isSLP_P_Feasible_iff]
  constructor
  · rintro ⟨heq, hineq⟩
    refine ⟨hmcf_lin.1 ⟨fun l ↦ heq (.inl (.inl l)), fun c ↦ hineq (.inl c)⟩,
      fun l k ↦ sub_eq_zero.1 ((hbalL l k).symm.trans (heq (.inl (.inr (l, k))))),
      fun j k ↦ ?_, fun j k ↦ ?_⟩
    · have h := hineq (.inr (.inl (j, k)))
      rw [hbalJ_lb j k, sub_nonneg] at h
      exact h
    · have h := hineq (.inr (.inr (j, k)))
      rw [hbalJ_ub j k, sub_nonneg] at h
      exact h
  · rintro ⟨hmcf, hL, hlb, hub⟩
    obtain ⟨heq0, hineq0⟩ := hmcf_lin.2 hmcf
    refine ⟨fun i ↦ ?_, fun c ↦ ?_⟩
    · rcases i with (l | ⟨l, k⟩) | e
      · exact heq0 l
      · rw [hbalL l k, sub_eq_zero]; exact hL l k
      · exact e.elim
    · rcases c with c | (⟨j, k⟩ | ⟨j, k⟩)
      · exact hineq0 c
      · rw [hbalJ_lb j k, sub_nonneg]; exact hlb j k
      · rw [hbalJ_ub j k, sub_nonneg]; exact hub j k

/-- Fixed-point characterization of Algorithm 1 (`alg:SLP0`): `(y, αL)` is feasible for
`SLP(αL, y)` iff `(y, αL)` is feasible for `(P)`. -/
theorem isPFeasible_of_isSLP_P_Feasible_self_iff (N : Network I L J K)
    (y : N.Arc → ℝ) (αL : L → K → ℝ) :
    N.IsSLP_P_Feasible y αL y αL ↔ N.IsPFeasible y αL := by
  simp [Network.isSLP_P_Feasible_iff, Network.isPFeasible_iff]

/-- Soundness of Algorithm 1 stopping criterion (`alg:SLP0`): if `(ySeq (t + 1), αSeq (t + 1))` is
feasible for `SLP(αSeq t, ySeq t)` and satisfies `(ySeq (t + 1), αSeq (t + 1)) = (ySeq t, αSeq t)`,
then `(ySeq (t + 1), αSeq (t + 1))` is feasible for `(P)`. -/
theorem isPFeasible_of_isSLP_P_Feasible_self (N : Network I L J K)
    (ySeq : ℕ → N.Arc → ℝ) (αSeq : ℕ → L → K → ℝ) (t : ℕ)
    (hstep : N.IsSLP_P_Feasible (ySeq t) (αSeq t) (ySeq (t + 1)) (αSeq (t + 1)))
    (hfixY : ySeq (t + 1) = ySeq t) (hfixA : αSeq (t + 1) = αSeq t) :
    N.IsPFeasible (ySeq (t + 1)) (αSeq (t + 1)) := by
  rw [← isPFeasible_of_isSLP_P_Feasible_self_iff]
  rw [hfixY, hfixA] at hstep ⊢
  exact hstep

end SLP_P

/-! ### 3. Distributed Recursion (`DR(\alpha^t, y^t)`, Algorithm 2) -/

section DRApprox

variable {I L J K : Type*} [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq L] [DecidableEq J]

/-- Error term `R_{\ell k}` from `\eqref{def:R}`:
`∑ i, λ_{ik} y_{i\ell} - α^t_{\ell k} ∑ j, y_{\ell j}`. -/
noncomputable def qualityError (N : Network I L J K) (αt : L → K → ℝ) (y : N.Arc → ℝ)
    (l : L) (k : K) : ℝ :=
  ∑ i : I, N.inputQuality i k * N.flowIL y i l - αt l k * N.poolOutflow y l

theorem qualityError_def (N : Network I L J K) (αt : L → K → ℝ) (y : N.Arc → ℝ)
    (l : L) (k : K) :
    qualityError N αt y l k =
      ∑ i : I, N.inputQuality i k * N.flowIL y i l - αt l k * N.poolOutflow y l := rfl

omit [Fintype I] in
/-- Distribution factor `\beta^t_{\ell j} = y^t_{\ell j} / \sum_r y^t_{\ell r}`
(`\eqref{def:beta}`). -/
noncomputable def distFactor (N : Network I L J K) (yt : N.Arc → ℝ) (l : L) (j : J) : ℝ :=
  N.flowLJ yt l j / N.poolOutflow yt l

omit [Fintype I] in
theorem distFactor_def (N : Network I L J K) (yt : N.Arc → ℝ) (l : L) (j : J) :
    distFactor N yt l j = N.flowLJ yt l j / N.poolOutflow yt l := rfl

omit [Fintype I] in
/-- The distribution factors at any pool with nonzero outflow sum to `1` (`∑_j β^t_{ℓj} = 1`). -/
theorem sum_distFactor_eq_one (N : Network I L J K) {yt : N.Arc → ℝ} {l : L}
    (hp : N.poolOutflow yt l ≠ 0) :
    ∑ j : J, distFactor N yt l j = 1 := by
  simp only [distFactor_def, ← sum_div, ← Network.poolOutflow_def, div_self hp]

/-- Linearization `\sigma_{\ell j k}(y)` at arbitrary `(αt, yt)` from `\eqref{tmp-approx2}`. -/
noncomputable def sigmaApproxRaw (N : Network I L J K) (yt : N.Arc → ℝ) (αt : L → K → ℝ)
    (y : N.Arc → ℝ) (l : L) (j : J) (k : K) : ℝ :=
  if 0 < N.poolOutflow yt l then
    αt l k * N.flowLJ y l j +
      (N.flowLJ yt l j / N.poolOutflow yt l) *
        (∑ i : I, N.inputQuality i k * N.flowIL y i l - αt l k * N.poolOutflow y l)
  else αt l k * N.flowLJ y l j

theorem sigmaApproxRaw_def (N : Network I L J K) (yt : N.Arc → ℝ) (αt : L → K → ℝ)
    (y : N.Arc → ℝ) (l : L) (j : J) (k : K) :
    sigmaApproxRaw N yt αt y l j k =
      if 0 < N.poolOutflow yt l then
        αt l k * N.flowLJ y l j +
          (N.flowLJ yt l j / N.poolOutflow yt l) *
            (∑ i : I, N.inputQuality i k * N.flowIL y i l - αt l k * N.poolOutflow y l)
      else αt l k * N.flowLJ y l j := rfl

@[simp] theorem sigmaApproxRaw_of_pos (N : Network I L J K) {yt : N.Arc → ℝ} {l : L}
    (hp : 0 < N.poolOutflow yt l) (αt : L → K → ℝ) (y : N.Arc → ℝ) (j : J) (k : K) :
    sigmaApproxRaw N yt αt y l j k =
      αt l k * N.flowLJ y l j +
        (N.flowLJ yt l j / N.poolOutflow yt l) *
          (∑ i : I, N.inputQuality i k * N.flowIL y i l - αt l k * N.poolOutflow y l) :=
  ite_eq_left hp

@[simp] theorem sigmaApproxRaw_of_not_pos (N : Network I L J K) {yt : N.Arc → ℝ} {l : L}
    (hp : ¬ 0 < N.poolOutflow yt l) (αt : L → K → ℝ) (y : N.Arc → ℝ) (j : J) (k : K) :
    sigmaApproxRaw N yt αt y l j k = αt l k * N.flowLJ y l j :=
  ite_eq_right hp

/-- Error-distribution identity for `\sigma_{\ell j k}(y)` when `0 < poolOutflow yt l`:
`\sigma_{\ell j k}(y) = \alpha^t_{\ell k} y_{\ell j} + \beta^t_{\ell j} R_{\ell k}`. -/
theorem sigmaApproxRaw_eq_qualityError_distFactor (N : Network I L J K) {yt : N.Arc → ℝ} {l : L}
    (hp : 0 < N.poolOutflow yt l) (αt : L → K → ℝ) (y : N.Arc → ℝ) (j : J) (k : K) :
    sigmaApproxRaw N yt αt y l j k =
      αt l k * N.flowLJ y l j + distFactor N yt l j * qualityError N αt y l k := by
  rw [sigmaApproxRaw_of_pos N hp, distFactor_def, qualityError_def]

/-- Linearization `\sigma_{\ell j k}(y)` with `\alpha^t = q(y^t)` from `\eqref{sigmaapprox}`. -/
noncomputable def sigmaApprox (N : Network I L J K) (yt y : N.Arc → ℝ) (l : L) (j : J) (k : K) :
    ℝ :=
  if 0 < N.poolOutflow yt l then
    N.poolQuality yt l k * N.flowLJ y l j +
      (N.flowLJ yt l j / N.poolOutflow yt l) *
        (∑ i : I, N.inputQuality i k * N.flowIL y i l -
          N.poolQuality yt l k * N.poolOutflow y l)
  else 0

theorem sigmaApprox_def (N : Network I L J K) (yt y : N.Arc → ℝ) (l : L) (j : J) (k : K) :
    sigmaApprox N yt y l j k =
      if 0 < N.poolOutflow yt l then
        N.poolQuality yt l k * N.flowLJ y l j +
          (N.flowLJ yt l j / N.poolOutflow yt l) *
            (∑ i : I, N.inputQuality i k * N.flowIL y i l -
              N.poolQuality yt l k * N.poolOutflow y l)
      else 0 := rfl

@[simp] theorem sigmaApprox_of_pos (N : Network I L J K) {yt : N.Arc → ℝ} {l : L}
    (hp : 0 < N.poolOutflow yt l) (y : N.Arc → ℝ) (j : J) (k : K) :
    sigmaApprox N yt y l j k =
      N.poolQuality yt l k * N.flowLJ y l j +
        (N.flowLJ yt l j / N.poolOutflow yt l) *
          (∑ i : I, N.inputQuality i k * N.flowIL y i l -
            N.poolQuality yt l k * N.poolOutflow y l) :=
  ite_eq_left hp

@[simp] theorem sigmaApprox_of_not_pos (N : Network I L J K) {yt : N.Arc → ℝ} {l : L}
    (hp : ¬ 0 < N.poolOutflow yt l) (y : N.Arc → ℝ) (j : J) (k : K) :
    sigmaApprox N yt y l j k = 0 :=
  ite_eq_right hp

/-- Evaluating `sigmaApproxRaw` at `αt = N.poolQuality yt` reduces to `sigmaApprox`
`\eqref{sigmaapprox}`. -/
@[simp] theorem sigmaApproxRaw_poolQuality (N : Network I L J K) (yt y : N.Arc → ℝ)
    (l : L) (j : J) (k : K) :
    sigmaApproxRaw N yt (N.poolQuality yt) y l j k = sigmaApprox N yt y l j k := by
  by_cases hp : 0 < N.poolOutflow yt l
  · rw [sigmaApproxRaw_of_pos N hp, sigmaApprox_of_pos N hp]
  · rw [sigmaApproxRaw_of_not_pos N hp, sigmaApprox_of_not_pos N hp,
      N.poolQuality_of_not_pos hp, zero_mul]

/-- When `(y, αL)` satisfies `\eqref{SLP:material-balance-ell}` and `0 < poolOutflow yt l`,
`sigmaApproxRaw` equals `slpBilinearApprox`. -/
theorem sigmaApproxRaw_eq_slpBilinearApprox_of_slpEq (N : Network I L J K) {yt : N.Arc → ℝ}
    {αt : L → K → ℝ} {y : N.Arc → ℝ} {αL : L → K → ℝ} {l : L} {k : K}
    (hp : 0 < N.poolOutflow yt l)
    (hbal : ∑ i : I, N.inputQuality i k * N.flowIL y i l =
      αt l k * N.poolOutflow y l + (αL l k - αt l k) * N.poolOutflow yt l) (j : J) :
    sigmaApproxRaw N yt αt y l j k = slpBilinearApprox N yt αt y αL l j k := by
  rw [sigmaApproxRaw_of_pos N hp, slpBilinearApprox_def, hbal, add_sub_cancel_left]
  rw [mul_comm (αL l k - αt l k), ← mul_assoc, div_mul_cancel₀ _ hp.ne', mul_comm]

/-- Evaluating `sigmaApprox` at `yt = y` on any nonnegative flow reproduces the exact bilinear term
`N.poolQuality y l k * N.flowLJ y l j`. -/
theorem sigmaApprox_self (N : Network I L J K) {y : N.Arc → ℝ} (hy : 0 ≤ y)
    (l : L) (j : J) (k : K) :
    sigmaApprox N y y l j k = N.poolQuality y l k * N.flowLJ y l j := by
  by_cases hp : 0 < N.poolOutflow y l
  · rw [sigmaApprox_of_pos N hp, N.poolQuality_of_pos hp, div_mul_cancel₀ _ hp.ne', sub_self,
      mul_zero, add_zero]
  · have hz : N.poolOutflow y l = 0 :=
      le_antisymm (not_lt.1 hp) (N.poolOutflow_nonneg hy l)
    rw [sigmaApprox_of_not_pos N hp, flowLJ_eq_zero_of_poolOutflow_eq_zero N hy hz j, mul_zero]

end DRApprox

section DRFeasibility

variable {I L J K : Type*} [Fintype I] [Fintype L] [Fintype J]
  [DecidableEq I] [DecidableEq L] [DecidableEq J]

/-- Feasibility predicate of `DR(α^t, y^t)` (`\eqref{prob:pooling-P-DR}`) for general quality
iterates `αt`. -/
def Network.IsDRRawFeasible (N : Network I L J K) (yt : N.Arc → ℝ) (αt : L → K → ℝ)
    (y : N.Arc → ℝ) : Prop :=
  N.IsLinearFlowFeasible y ∧
    (∀ j k, N.outputMinQuality j k * N.outputInflow y j ≤
      ∑ i : I, N.inputQuality i k * N.flowIJ y i j +
        ∑ l : L, sigmaApproxRaw N yt αt y l j k) ∧
    (∀ j k, ∑ i : I, N.inputQuality i k * N.flowIJ y i j +
        ∑ l : L, sigmaApproxRaw N yt αt y l j k ≤
      N.outputMaxQuality j k * N.outputInflow y j)

theorem Network.isDRRawFeasible_def (N : Network I L J K) (yt : N.Arc → ℝ) (αt : L → K → ℝ)
    (y : N.Arc → ℝ) :
    N.IsDRRawFeasible yt αt y =
      (N.IsLinearFlowFeasible y ∧
        (∀ j k, N.outputMinQuality j k * N.outputInflow y j ≤
          ∑ i : I, N.inputQuality i k * N.flowIJ y i j +
            ∑ l : L, sigmaApproxRaw N yt αt y l j k) ∧
        (∀ j k, ∑ i : I, N.inputQuality i k * N.flowIJ y i j +
            ∑ l : L, sigmaApproxRaw N yt αt y l j k ≤
          N.outputMaxQuality j k * N.outputInflow y j)) := rfl

@[simp, grind =] theorem Network.isDRRawFeasible_iff (N : Network I L J K) (yt : N.Arc → ℝ)
    (αt : L → K → ℝ) (y : N.Arc → ℝ) :
    N.IsDRRawFeasible yt αt y ↔
      N.IsLinearFlowFeasible y ∧
        (∀ j k, N.outputMinQuality j k * N.outputInflow y j ≤
          ∑ i : I, N.inputQuality i k * N.flowIJ y i j +
            ∑ l : L, sigmaApproxRaw N yt αt y l j k) ∧
        (∀ j k, ∑ i : I, N.inputQuality i k * N.flowIJ y i j +
            ∑ l : L, sigmaApproxRaw N yt αt y l j k ≤
          N.outputMaxQuality j k * N.outputInflow y j) := Iff.rfl

/-- Feasibility predicate of `DR(y^t)` (Algorithm 2 `\label{alg:DR-pooling-P}`, where
`α^t = q(y^t)` so `sigmaApprox` applies). -/
def Network.IsDRFeasible (N : Network I L J K) (yt y : N.Arc → ℝ) : Prop :=
  N.IsLinearFlowFeasible y ∧
    (∀ j k, N.outputMinQuality j k * N.outputInflow y j ≤
      ∑ i : I, N.inputQuality i k * N.flowIJ y i j +
        ∑ l : L, sigmaApprox N yt y l j k) ∧
    (∀ j k, ∑ i : I, N.inputQuality i k * N.flowIJ y i j +
        ∑ l : L, sigmaApprox N yt y l j k ≤
      N.outputMaxQuality j k * N.outputInflow y j)

theorem Network.isDRFeasible_def (N : Network I L J K) (yt y : N.Arc → ℝ) :
    N.IsDRFeasible yt y =
      (N.IsLinearFlowFeasible y ∧
        (∀ j k, N.outputMinQuality j k * N.outputInflow y j ≤
          ∑ i : I, N.inputQuality i k * N.flowIJ y i j +
            ∑ l : L, sigmaApprox N yt y l j k) ∧
        (∀ j k, ∑ i : I, N.inputQuality i k * N.flowIJ y i j +
            ∑ l : L, sigmaApprox N yt y l j k ≤
          N.outputMaxQuality j k * N.outputInflow y j)) := rfl

@[simp, grind =] theorem Network.isDRFeasible_iff (N : Network I L J K) (yt y : N.Arc → ℝ) :
    N.IsDRFeasible yt y ↔
      N.IsLinearFlowFeasible y ∧
        (∀ j k, N.outputMinQuality j k * N.outputInflow y j ≤
          ∑ i : I, N.inputQuality i k * N.flowIJ y i j +
            ∑ l : L, sigmaApprox N yt y l j k) ∧
        (∀ j k, ∑ i : I, N.inputQuality i k * N.flowIJ y i j +
            ∑ l : L, sigmaApprox N yt y l j k ≤
          N.outputMaxQuality j k * N.outputInflow y j) := Iff.rfl

/-- `DR(y^t)` coincides with `DR(q(y^t), y^t)`. -/
theorem isDRFeasible_iff_isDRRawFeasible_poolQuality (N : Network I L J K) (yt y : N.Arc → ℝ) :
    N.IsDRFeasible yt y ↔ N.IsDRRawFeasible yt (N.poolQuality yt) y := by
  simp [Network.isDRFeasible_iff, Network.isDRRawFeasible_iff]

/-- Every `DR` iterate satisfies the linear multicommodity network flow constraints `(mcf)`. -/
theorem Network.IsDRFeasible.to_isLinearFlowFeasible {N : Network I L J K} {yt y : N.Arc → ℝ}
    (h : N.IsDRFeasible yt y) : N.IsLinearFlowFeasible y := h.1

/-- `Optimization.NonlinearProgram` realizing `DR(y^t)` on `N.Arc → ℝ`. -/
noncomputable def toNLP_DR (N : Network I L J K) (yt : N.Arc → ℝ) :
    NonlinearProgram (N.Arc → ℝ) (L ⊕ Empty)
      ((I ⊕ L ⊕ J ⊕ N.Arc ⊕ N.Arc) ⊕ ((J × K) ⊕ (J × K))) :=
  (mcfHardProgram N).combine Empty.elim <|
    Sum.elim
      (fun jk y ↦ (∑ i : I, N.inputQuality i jk.2 * N.flowIJ y i jk.1 +
          ∑ l : L, sigmaApprox N yt y l jk.1 jk.2) -
        N.outputMinQuality jk.1 jk.2 * N.outputInflow y jk.1)
      (fun jk y ↦ N.outputMaxQuality jk.1 jk.2 * N.outputInflow y jk.1 -
        (∑ i : I, N.inputQuality i jk.2 * N.flowIJ y i jk.1 +
          ∑ l : L, sigmaApprox N yt y l jk.1 jk.2))

theorem toNLP_DR_obj (N : Network I L J K) (yt y : N.Arc → ℝ) :
    (toNLP_DR N yt).obj y = N.objective y := rfl

@[simp, grind =] theorem toNLP_DR_obj_apply (N : Network I L J K) (yt y : N.Arc → ℝ) :
    (toNLP_DR N yt).obj y = N.objective y := rfl

@[simp, grind =] theorem toNLP_DR_ineqCon_inr_inl (N : Network I L J K) (yt : N.Arc → ℝ)
    (jk : J × K) (y : N.Arc → ℝ) :
    (toNLP_DR N yt).ineqCon (.inr (.inl jk)) y =
      (∑ i : I, N.inputQuality i jk.2 * N.flowIJ y i jk.1 +
          ∑ l : L, sigmaApprox N yt y l jk.1 jk.2) -
        N.outputMinQuality jk.1 jk.2 * N.outputInflow y jk.1 := rfl

@[simp, grind =] theorem toNLP_DR_ineqCon_inr_inr (N : Network I L J K) (yt : N.Arc → ℝ)
    (jk : J × K) (y : N.Arc → ℝ) :
    (toNLP_DR N yt).ineqCon (.inr (.inr jk)) y =
      N.outputMaxQuality jk.1 jk.2 * N.outputInflow y jk.1 -
        (∑ i : I, N.inputQuality i jk.2 * N.flowIJ y i jk.1 +
          ∑ l : L, sigmaApprox N yt y l jk.1 jk.2) := rfl

@[grind =] theorem isFeasible_toNLP_DR_iff (N : Network I L J K) (yt y : N.Arc → ℝ) :
    (toNLP_DR N yt).IsFeasible y ↔ N.IsDRFeasible yt y := by
  simp only [toNLP_DR, NonlinearProgram.isFeasible_combine_iff, isFeasible_mcfHardProgram_iff,
    Network.isDRFeasible_iff]
  constructor
  · rintro ⟨hmcf, _, hbal⟩
    exact ⟨hmcf, fun j k ↦ sub_nonneg.1 (hbal (Sum.inl (j, k))),
      fun j k ↦ sub_nonneg.1 (hbal (Sum.inr (j, k)))⟩
  · intro h
    exact ⟨h.1, isEmptyElim, fun p ↦ match p with
      | Sum.inl (j, k) => sub_nonneg.2 (h.2.1 j k)
      | Sum.inr (j, k) => sub_nonneg.2 (h.2.2 j k)⟩

/-- Fixed-point feasibility of Algorithm 2 (`alg:DR-pooling-P`): for a flow `y` satisfying `(mcf)`
(hence `0 ≤ y`), `N.IsDRFeasible y y ↔ N.IsFFeasible y`. -/
theorem isFFeasible_of_isDRFeasible_self_iff (N : Network I L J K) (y : N.Arc → ℝ) :
    N.IsDRFeasible y y ↔ N.IsFFeasible y := by
  constructor
  · intro h
    refine ⟨h.1, fun j k ↦ ?_, fun j k ↦ ?_⟩
    · have hsum : ∑ l : L, N.poolQuality y l k * N.flowLJ y l j =
          ∑ l : L, sigmaApprox N y y l j k :=
        sum_congr rfl fun l _ ↦ (sigmaApprox_self N h.1.nonneg l j k).symm
      rw [hsum]; exact h.2.1 j k
    · have hsum : ∑ l : L, N.poolQuality y l k * N.flowLJ y l j =
          ∑ l : L, sigmaApprox N y y l j k :=
        sum_congr rfl fun l _ ↦ (sigmaApprox_self N h.1.nonneg l j k).symm
      rw [hsum]; exact h.2.2 j k
  · intro h
    refine ⟨h.1, fun j k ↦ ?_, fun j k ↦ ?_⟩
    · have hsum : ∑ l : L, sigmaApprox N y y l j k =
          ∑ l : L, N.poolQuality y l k * N.flowLJ y l j :=
        sum_congr rfl fun l _ ↦ sigmaApprox_self N h.1.nonneg l j k
      rw [hsum]; exact h.2.1 j k
    · have hsum : ∑ l : L, sigmaApprox N y y l j k =
          ∑ l : L, N.poolQuality y l k * N.flowLJ y l j :=
        sum_congr rfl fun l _ ↦ sigmaApprox_self N h.1.nonneg l j k
      rw [hsum]; exact h.2.2 j k

/-- Fixed point of `DR` yields a feasible solution of `(F)`. -/
theorem isFFeasible_of_isDRFeasible_self (N : Network I L J K) {y : N.Arc → ℝ}
    (h : N.IsDRFeasible y y) : N.IsFFeasible y :=
  (isFFeasible_of_isDRFeasible_self_iff N y).1 h

/-- Fixed point `(y, q(y))` of Algorithm 2 (`alg:DR-pooling-P`) yields a feasible solution
of `(P)`. -/
theorem isPFeasible_of_isDRFeasible_self (N : Network I L J K) {y : N.Arc → ℝ}
    (h : N.IsDRFeasible y y) : N.IsPFeasible y (N.poolQuality y) :=
  (isFFeasible_of_isDRFeasible_self N h).to_isPFeasible

/-- Soundness of Algorithm 2 stopping criterion (`alg:DR-pooling-P`): if `ySeq (t + 1)` is
feasible for `DR(ySeq t)` and satisfies `ySeq (t + 1) = ySeq t`, then `(ySeq (t + 1),
N.poolQuality (ySeq (t + 1)))` is feasible for `(P)`. -/
theorem dr_fixed_point_isFeasible (N : Network I L J K) (ySeq : ℕ → N.Arc → ℝ) (t : ℕ)
    (hstep : N.IsDRFeasible (ySeq t) (ySeq (t + 1))) (hfix : ySeq (t + 1) = ySeq t) :
    N.IsPFeasible (ySeq (t + 1)) (N.poolQuality (ySeq (t + 1))) := by
  rw [hfix] at hstep ⊢
  exact isPFeasible_of_isDRFeasible_self N hstep

end DRFeasibility

/-! ### 4. Lasdon–Joffe (1990) Equivalence and Greenberg (1995) Blocking -/

section LasdonAndGreenberg

variable {I L J K : Type*} [Fintype I] [Fintype L] [Fintype J]
  [DecidableEq I] [DecidableEq L] [DecidableEq J]

/-- **Lasdon–Joffe (1990) equivalence**: whenever every pool has strictly positive outflow at
`yt` (`∀ l, 0 < N.poolOutflow yt l`), `DR(α^t, y^t)` and `SLP(α^t, y^t)` are equivalent in exact
feasibility projection. -/
theorem isDRRawFeasible_iff_exists_isSLP_P_Feasible_of_pos (N : Network I L J K)
    {yt : N.Arc → ℝ} (hpos : ∀ l : L, 0 < N.poolOutflow yt l) (αt : L → K → ℝ)
    (y : N.Arc → ℝ) :
    N.IsDRRawFeasible yt αt y ↔ ∃ αL : L → K → ℝ, N.IsSLP_P_Feasible yt αt y αL := by
  constructor
  · intro hdr
    let αL : L → K → ℝ := fun l k ↦
      αt l k + (∑ i : I, N.inputQuality i k * N.flowIL y i l - αt l k * N.poolOutflow y l) /
        N.poolOutflow yt l
    have hbal : ∀ l k, ∑ i : I, N.inputQuality i k * N.flowIL y i l =
        αt l k * N.poolOutflow y l + (αL l k - αt l k) * N.poolOutflow yt l := by
      intro l k
      simp only [αL, add_sub_cancel_left, div_mul_cancel₀ _ (hpos l).ne']
      ring
    refine ⟨αL, hdr.1, hbal, fun j k ↦ ?_, fun j k ↦ ?_⟩
    · have hsum : ∑ l : L, slpBilinearApprox N yt αt y αL l j k =
          ∑ l : L, sigmaApproxRaw N yt αt y l j k :=
        sum_congr rfl fun l _ ↦
          (sigmaApproxRaw_eq_slpBilinearApprox_of_slpEq N (hpos l) (hbal l k) j).symm
      rw [hsum]; exact hdr.2.1 j k
    · have hsum : ∑ l : L, slpBilinearApprox N yt αt y αL l j k =
          ∑ l : L, sigmaApproxRaw N yt αt y l j k :=
        sum_congr rfl fun l _ ↦
          (sigmaApproxRaw_eq_slpBilinearApprox_of_slpEq N (hpos l) (hbal l k) j).symm
      rw [hsum]; exact hdr.2.2 j k
  · rintro ⟨αL, hslp⟩
    refine ⟨hslp.1, fun j k ↦ ?_, fun j k ↦ ?_⟩
    · have hsum : ∑ l : L, sigmaApproxRaw N yt αt y l j k =
          ∑ l : L, slpBilinearApprox N yt αt y αL l j k :=
        sum_congr rfl fun l _ ↦
          sigmaApproxRaw_eq_slpBilinearApprox_of_slpEq N (hpos l) (hslp.2.1 l k) j
      rw [hsum]; exact hslp.2.2.1 j k
    · have hsum : ∑ l : L, sigmaApproxRaw N yt αt y l j k =
          ∑ l : L, slpBilinearApprox N yt αt y αL l j k :=
        sum_congr rfl fun l _ ↦
          sigmaApproxRaw_eq_slpBilinearApprox_of_slpEq N (hpos l) (hslp.2.1 l k) j
      rw [hsum]; exact hslp.2.2.2 j k

/-- Specialization of Lasdon–Joffe equivalence to Algorithm 2 (`α^t = q(y^t)`). -/
theorem isDRFeasible_iff_exists_isSLP_P_Feasible_of_pos (N : Network I L J K)
    {yt : N.Arc → ℝ} (hpos : ∀ l : L, 0 < N.poolOutflow yt l) (y : N.Arc → ℝ) :
    N.IsDRFeasible yt y ↔ ∃ αL : L → K → ℝ, N.IsSLP_P_Feasible yt (N.poolQuality yt) y αL := by
  rw [isDRFeasible_iff_isDRRawFeasible_poolQuality]
  exact isDRRawFeasible_iff_exists_isSLP_P_Feasible_of_pos N hpos (N.poolQuality yt) y

/-- Equality of optimal objective values (`sSup`) between `(DR(\alpha^t, y^t))` and
`(SLP(\alpha^t, y^t))` when every pool has positive outflow at `yt`. -/
theorem sSup_drRaw_eq_sSup_slp_of_pos (N : Network I L J K)
    {yt : N.Arc → ℝ} (hpos : ∀ l : L, 0 < N.poolOutflow yt l) (αt : L → K → ℝ) :
    sSup {v | ∃ y, N.IsDRRawFeasible yt αt y ∧ N.objective y = v} =
      sSup {v | ∃ y αL, N.IsSLP_P_Feasible yt αt y αL ∧ N.objective y = v} := by
  congr 1; ext v
  simp only [Set.mem_ofPred_eq, isDRRawFeasible_iff_exists_isSLP_P_Feasible_of_pos N hpos αt]
  exact ⟨fun ⟨y, ⟨αL, h⟩, hv⟩ ↦ ⟨y, αL, h, hv⟩, fun ⟨y, αL, h, hv⟩ ↦ ⟨y, ⟨αL, h⟩, hv⟩⟩

/-- **Greenberg (1995) blocking lemma (`αt < λ`)**: if pool `l` has zero outflow at `yt` and for
some attribute `k` we have `αt l k < N.inputQuality i k` for all inputs `i : I`, then constraint
`\eqref{SLP:material-balance-ell}` in `SLP(αt, yt)` forces all incoming and outgoing flows at
pool `l` to vanish (`flowIL y i l = 0`, `flowLJ y l j = 0`, `poolOutflow y l = 0`). -/
theorem slp_P_blocks_pool_of_poolOutflow_eq_zero_lt (N : Network I L J K)
    {yt : N.Arc → ℝ} {αt : L → K → ℝ} {y : N.Arc → ℝ} {αL : L → K → ℝ}
    {l : L} {k : K} (hz : N.poolOutflow yt l = 0)
    (hlt : ∀ i : I, αt l k < N.inputQuality i k)
    (hslp : N.IsSLP_P_Feasible yt αt y αL) :
    (∀ i : I, N.flowIL y i l = 0) ∧ (∀ j : J, N.flowLJ y l j = 0) ∧ N.poolOutflow y l = 0 := by
  have hbal : ∑ i : I, N.inputQuality i k * N.flowIL y i l = αt l k * N.poolOutflow y l := by
    have h := hslp.2.1 l k
    rw [hz, mul_zero, add_zero] at h
    exact h
  rw [← hslp.1.conserve l, Network.poolInflow_def, mul_sum] at hbal
  have hdiff : ∑ i : I, (N.inputQuality i k - αt l k) * N.flowIL y i l = 0 := by
    simp only [sub_mul, sum_sub_distrib, sub_eq_zero]
    exact hbal
  have hIL : ∀ i : I, N.flowIL y i l = 0 := by
    have hzero := (sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (sub_pos.2 (hlt i)).le (N.flowIL_nonneg hslp.1.nonneg i l)).1 hdiff
    intro i
    exact (mul_eq_zero.1 (hzero i (mem_univ i))).resolve_left (sub_pos.2 (hlt i)).ne'
  have hout : N.poolOutflow y l = 0 := by
    rw [← hslp.1.conserve l, Network.poolInflow_def]
    exact sum_eq_zero fun i _ ↦ hIL i
  exact ⟨hIL, fun j ↦ flowLJ_eq_zero_of_poolOutflow_eq_zero N hslp.1.nonneg hout j, hout⟩

/-- **Greenberg (1995) blocking lemma (`λ < αt`)**: symmetric blocking when `N.inputQuality i k <
αt l k` for all `i : I` at a pool with `N.poolOutflow yt l = 0`. -/
theorem slp_P_blocks_pool_of_poolOutflow_eq_zero_gt (N : Network I L J K)
    {yt : N.Arc → ℝ} {αt : L → K → ℝ} {y : N.Arc → ℝ} {αL : L → K → ℝ}
    {l : L} {k : K} (hz : N.poolOutflow yt l = 0)
    (hgt : ∀ i : I, N.inputQuality i k < αt l k)
    (hslp : N.IsSLP_P_Feasible yt αt y αL) :
    (∀ i : I, N.flowIL y i l = 0) ∧ (∀ j : J, N.flowLJ y l j = 0) ∧ N.poolOutflow y l = 0 := by
  have hbal : ∑ i : I, N.inputQuality i k * N.flowIL y i l = αt l k * N.poolOutflow y l := by
    have h := hslp.2.1 l k
    rw [hz, mul_zero, add_zero] at h
    exact h
  rw [← hslp.1.conserve l, Network.poolInflow_def, mul_sum] at hbal
  have hdiff : ∑ i : I, (αt l k - N.inputQuality i k) * N.flowIL y i l = 0 := by
    simp only [sub_mul, sum_sub_distrib, sub_eq_zero]
    exact hbal.symm
  have hIL : ∀ i : I, N.flowIL y i l = 0 := by
    have hzero := (sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (sub_pos.2 (hgt i)).le (N.flowIL_nonneg hslp.1.nonneg i l)).1 hdiff
    intro i
    exact (mul_eq_zero.1 (hzero i (mem_univ i))).resolve_left (sub_pos.2 (hgt i)).ne'
  have hout : N.poolOutflow y l = 0 := by
    rw [← hslp.1.conserve l, Network.poolInflow_def]
    exact sum_eq_zero fun i _ ↦ hIL i
  exact ⟨hIL, fun j ↦ flowLJ_eq_zero_of_poolOutflow_eq_zero N hslp.1.nonneg hout j, hout⟩

/-- **Concrete separation of `(DR)` and `(SLP-P)` when `poolOutflow yt l = 0`**: on a well-posed
2-input, 1-pool, 1-output pooling network initialized at `yt = 0`, `DR(0)` admits a feasible
solution with strictly positive objective `1`, whereas `SLP(q(0), 0)` blocks all pool flows and
forces every feasible iterate to be identically zero. -/
theorem exists_slp_P_blocked_drFeasible :
    ∃ (N : Network (Fin 2) (Fin 1) (Fin 1) (Fin 1)) (y : N.Arc → ℝ),
      N.IsWellPosed ∧ N.IsDRFeasible 0 y ∧ 0 < N.objective y ∧
      ∀ (y' : N.Arc → ℝ) (αL : Fin 1 → Fin 1 → ℝ),
        N.IsSLP_P_Feasible 0 (N.poolQuality 0) y' αL → y' = 0 := by
  let a0 : CandidateArc (Fin 2) (Fin 1) (Fin 1) := .inToPool 0 0
  let a1 : CandidateArc (Fin 2) (Fin 1) (Fin 1) := .inToPool 1 0
  let b0 : CandidateArc (Fin 2) (Fin 1) (Fin 1) := .poolToOut 0 0
  let N : Network (Fin 2) (Fin 1) (Fin 1) (Fin 1) := {
    arcs := {a0, a1, b0}
    nodeCap := fun _ ↦ 1
    arcCap := fun _ ↦ 1
    arcWeight := fun a ↦ if a = b0 then 1 else 0
    inputQuality := fun i _ ↦ if i = 0 then 1 else 3
    outputMinQuality := fun _ _ ↦ 0
    outputMaxQuality := fun _ _ ↦ 3
  }
  let y : N.Arc → ℝ := fun e ↦ if e.1 = b0 ∨ e.1 = a0 then 1 else 0
  have ha0 : a0 ∈ N.arcs := by simp [N]
  have ha1 : a1 ∈ N.arcs := by simp [N]
  have hb0 : b0 ∈ N.arcs := by simp [N]
  have ha1ne : a1 ≠ a0 := by decide
  have ha1neb : a1 ≠ b0 := by decide
  have hb0ne : b0 ≠ a0 := by decide
  have hnIJ : ∀ i : Fin 2, CandidateArc.inToOut i 0 ∉ N.arcs := by
    intro i; fin_cases i <;> decide
  have hy_a0 : N.flowIL y 0 0 = 1 := by
    rw [N.flowIL_of_mem y ha0]; dsimp [y]; simp [a0]
  have hy_a1 : N.flowIL y 1 0 = 0 := by
    rw [N.flowIL_of_mem y ha1]; dsimp [y]; rw [ite_eq_right]; push Not; exact ⟨ha1neb, ha1ne⟩
  have hy_b0 : N.flowLJ y 0 0 = 1 := by
    rw [N.flowLJ_of_mem y hb0]; dsimp [y]; simp [b0]
  have hy_IJ : ∀ i : Fin 2, N.flowIJ y i 0 = 0 := fun i ↦ N.flowIJ_of_notMem y (hnIJ i)
  have hWell : N.IsWellPosed :=
    ⟨fun _ ↦ zero_le_one, fun _ _ ↦ zero_le_one, fun _ _ ↦ by norm_num⟩
  have hlin : N.IsLinearFlowFeasible y := by
    refine ⟨fun l ↦ ?_, fun i ↦ ?_, fun l ↦ ?_, fun j ↦ ?_, fun e ↦ ?_⟩
    · fin_cases l
      simp [Network.poolInflow_def, Network.poolOutflow_def, Fin.sum_univ_two, hy_a0, hy_a1, hy_b0]
    · fin_cases i
      · simp [Network.inputOutflow_def, hy_a0, N]
      · simp [Network.inputOutflow_def, hy_a1, N]
    · fin_cases l
      simp [Network.poolOutflow_def, hy_b0, N]
    · fin_cases j
      simp [Network.outputInflow_def, hy_b0, N]
    · dsimp [y, N]; split_ifs <;> norm_num
  have hDR : N.IsDRFeasible 0 y := by
    have hout_eq : N.outputInflow y 0 = 1 := by
      simp [Network.outputInflow_def, hy_b0, N]
    refine ⟨hlin, fun j k ↦ ?_, fun j k ↦ ?_⟩
    · fin_cases j; fin_cases k
      simp [N]
    · fin_cases j; fin_cases k
      simp only [Fin.sum_univ_two, Fin.sum_univ_one, Fin.zero_eta,
        sigmaApprox_of_not_pos N (by simp : ¬ 0 < N.poolOutflow 0 0), add_zero]
      rw [hy_IJ 0, hy_IJ 1, hout_eq]
      dsimp [N]; norm_num
  have hobj : 0 < N.objective y := by
    have hsum := N.objective_eq_sum y
    simp only [hsum, Fin.sum_univ_two, Fin.sum_univ_one, hy_a0, hy_a1, hy_b0, hy_IJ 0, hy_IJ 1]
    dsimp [a0, a1, b0, N]
    simp
  refine ⟨N, y, hWell, hDR, hobj, fun y' αL hslp ↦ ?_⟩
  have hq0 : N.poolQuality 0 0 0 = 0 := N.poolQuality_of_not_pos (by simp) 0
  have hlt : ∀ i : Fin 2, N.poolQuality 0 0 0 < N.inputQuality i 0 := by
    intro i; rw [hq0]; fin_cases i <;> norm_num [N]
  obtain ⟨hIL, hLJ, _⟩ :=
    slp_P_blocks_pool_of_poolOutflow_eq_zero_lt N (by simp) hlt hslp
  ext e
  rcases e with ⟨a, ha⟩
  have ha' : a = a0 ∨ a = a1 ∨ a = b0 := by simpa [N] using ha
  rcases ha' with rfl | rfl | rfl
  · simpa [a0, ha0] using hIL 0
  · simpa [a1, ha1] using hIL 1
  · simpa [b0, hb0] using hLJ 0

end LasdonAndGreenberg

end Papers.arxiv_2411_09554
