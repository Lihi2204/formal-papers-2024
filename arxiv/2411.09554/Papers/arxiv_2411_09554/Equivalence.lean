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

public import Papers.arxiv_2411_09554.SLPAndDR

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Nonsmoothness, Flow-Formulation SLP `(SLP-F)`, and Equivalence with Distributed Recursion

This module formalizes Sections 3.1–3.2 of Zhang et al. (`arXiv:2411.09554`):

1. **Smoothness vs. non-differentiability of `q_{ℓk}` (`section_analysis-arXiv.tex:48–69`)**:
   - On `{y | 0 < N.poolOutflow y l}`, `y ↦ N.poolQuality y l k` and
     `y ↦ N.poolQuality y l k * N.flowLJ y l j` are `C^∞` (`ContDiffAt ℝ ⊤`) with exact
     Fréchet derivatives `poolQualityFDerivCLM` and `poolQualityMulFlowLJFDerivCLM`, whose
     coordinate partial derivatives match `\eqref{tmp-derivative-F}`.
   - Whenever `N.poolOutflow yt l = 0` at a pool connected to active arcs `(i, l)` and `(l, j)`
     with `N.inputQuality i k ≠ 0`, `y ↦ N.poolQuality y l k` fails to be continuous (hence fails
     to be differentiable) at `yt`, and `y ↦ N.poolQuality y l k * N.flowLJ y l j` fails to be
     differentiable at `yt` (`not_differentiableAt_poolQuality_mul_flowLJ_of_poolOutflow_eq_zero`).
2. **SLP formulation `(SLP-F(y^t))` and Algorithm 3 (`subsect:flow-SLP`)**:
   - `tauApprox` (`\eqref{tmp-approx3}`), its exact finite-sum coordinate partial derivative form,
     and the expanded product-rule identities `\eqref{tmpeq0}`–`\eqref{tmpeq1}`.
   - `Network.IsSLPF_Feasible` (`\eqref{prob:pooling-F-SLP}`), `toNLP_SLPF`, and Algorithm 3
     (`alg:SLP-y`) fixed-point soundness (`slpf_fixed_point_isFeasible`).
3. **Equivalence of `(DR)` and `(SLP-F)` (`thm:relation-DR-SLPy`)**:
   - Pointwise equality `sigmaApprox N yt y l j k = tauApprox N yt y l j k` for all `yt, y`
     (`sigmaApprox_eq_tauApprox`, generalizing `\eqref{eq:sigmatau}` beyond `y^t, y ≥ 0`).
   - Exact feasibility, `NonlinearProgram`, `sSup` objective, and Algorithm 2 / Algorithm 3 iterate
     trajectory equivalences (`isDRFeasible_iff_isSLPF_Feasible`, `toNLP_DR_eq_toNLP_SLPF`,
     `sSup_dr_eq_sSup_slpf`, `alg2_iterate_iff_alg3_iterate`).

## Main declarations

* `poolQualityFDerivCLM`, `contDiffAt_poolQuality_of_pos`, `hasStrictFDerivAt_poolQuality_of_pos`,
  `fderiv_poolQuality_of_pos`, `poolQualityFDerivCLM_single_inToPool`,
  `poolQualityFDerivCLM_single_poolToOut`, `poolQualityFDerivCLM_single_other`,
  `hasStrictFDerivAt_poolQuality_mul_flowLJ_of_pos`, `fderiv_poolQuality_mul_flowLJ_of_pos`:
  exact Fréchet derivatives and partial derivatives `\eqref{tmp-derivative-F}` when
  `0 < poolOutflow yt l`.
* `not_continuousAt_poolQuality_of_poolOutflow_eq_zero`,
  `not_differentiableAt_poolQuality_of_poolOutflow_eq_zero`,
  `not_differentiableAt_poolQuality_mul_flowLJ_of_poolOutflow_eq_zero`: non-differentiability when
  `poolOutflow yt l = 0`.
* `tauApprox`, `tauApprox_eq_sum_partial`, `Network.IsSLPF_Feasible`, `toNLP_SLPF`,
  `slpf_fixed_point_isFeasible`: `(SLP-F(y^t))` and Algorithm 3 soundness.
* `sigmaApprox_eq_tauApprox`, `isDRFeasible_iff_isSLPF_Feasible`, `toNLP_DR_eq_toNLP_SLPF`,
  `sSup_dr_eq_sSup_slpf`, `alg2_iterate_iff_alg3_iterate`: Main Theorem `thm:relation-DR-SLPy`.

## Source correspondence

Compiled source `arXiv:2411.09554` (`section_analysis-arXiv.tex`, Sections 3.1–3.2):
* Section 3.1: smoothness on `{0 < poolOutflow}` and
  non-differentiability at `poolOutflow = 0`.
* `\label{tmp-approx3}`, `\label{alg:SLP-y}`: `tauApprox`, `Network.IsSLPF_Feasible`,
  `toNLP_SLPF`, `slpf_fixed_point_isFeasible`.
* Theorem `\label{thm:relation-DR-SLPy}`: `sigmaApprox_eq_tauApprox` and `(DR) ↔ (SLP-F)`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_09554

open Finset Filter Optimization
open scoped Topology

/-! ### 1. Smoothness, Exact Derivatives (`\eqref{tmp-derivative-F}`), and Nonsmoothness -/

section PoolWeightedInflow

variable {I L J K : Type*} [Fintype I] [DecidableEq I] [DecidableEq L] [DecidableEq J]

/-- Continuous linear map realizing the numerator `y ↦ ∑ i, λ_{ik} y_{i\ell}` of `q_{\ell k}`. -/
noncomputable def poolWeightedInflowCLM (N : Network I L J K) (l : L) (k : K) :
    (N.Arc → ℝ) →L[ℝ] ℝ :=
  ∑ i : I, N.inputQuality i k • N.flowILCLM i l

@[simp] theorem poolWeightedInflowCLM_apply (N : Network I L J K) (l : L) (k : K)
    (y : N.Arc → ℝ) :
    poolWeightedInflowCLM N l k y = ∑ i : I, N.inputQuality i k * N.flowIL y i l := by
  simp [poolWeightedInflowCLM, smul_eq_mul]

end PoolWeightedInflow

section PoolQualityCalculus

variable {I L J K : Type*} [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq L] [DecidableEq J]

/-- Exact Fréchet derivative CLM of `q_{\ell k}` at `yt` when `0 < N.poolOutflow yt l`,
matching `\eqref{tmp-derivative-F}`. -/
noncomputable def poolQualityFDerivCLM (N : Network I L J K) (yt : N.Arc → ℝ) (l : L) (k : K) :
    (N.Arc → ℝ) →L[ℝ] ℝ :=
  (1 / N.poolOutflow yt l) • poolWeightedInflowCLM N l k -
    (N.poolQuality yt l k / N.poolOutflow yt l) • N.poolOutflowCLM l

theorem poolQualityFDerivCLM_apply (N : Network I L J K) (yt : N.Arc → ℝ) (l : L) (k : K)
    (h : N.Arc → ℝ) :
    poolQualityFDerivCLM N yt l k h =
      (1 / N.poolOutflow yt l) * (∑ i : I, N.inputQuality i k * N.flowIL h i l) -
        (N.poolQuality yt l k / N.poolOutflow yt l) * N.poolOutflow h l := by
  simp [poolQualityFDerivCLM, smul_eq_mul]

/-- Exact Fréchet derivative CLM of `y ↦ q_{\ell k}(y) y_{\ell j}` at `yt` when
`0 < N.poolOutflow yt l`. -/
noncomputable def poolQualityMulFlowLJFDerivCLM (N : Network I L J K) (yt : N.Arc → ℝ)
    (l : L) (j : J) (k : K) : (N.Arc → ℝ) →L[ℝ] ℝ :=
  N.poolQuality yt l k • N.flowLJCLM l j + N.flowLJ yt l j • poolQualityFDerivCLM N yt l k

theorem poolQualityMulFlowLJFDerivCLM_apply (N : Network I L J K) (yt : N.Arc → ℝ)
    (l : L) (j : J) (k : K) (h : N.Arc → ℝ) :
    poolQualityMulFlowLJFDerivCLM N yt l j k h =
      N.poolQuality yt l k * N.flowLJ h l j +
        N.flowLJ yt l j * poolQualityFDerivCLM N yt l k h := by
  simp [poolQualityMulFlowLJFDerivCLM, smul_eq_mul]

private lemma poolQuality_eventuallyEq_div {N : Network I L J K} {yt : N.Arc → ℝ} {l : L}
    (hp : 0 < N.poolOutflow yt l) (k : K) :
    (fun y ↦ N.poolQuality y l k) =ᶠ[𝓝 yt]
      fun y ↦ poolWeightedInflowCLM N l k y / N.poolOutflow y l := by
  have hopen : IsOpen {y : N.Arc → ℝ | 0 < N.poolOutflow y l} :=
    isOpen_Ioi.preimage (N.continuous_poolOutflow l)
  filter_upwards [hopen.mem_nhds hp] with y hy
  rw [N.poolQuality_of_pos hy k, poolWeightedInflowCLM_apply]

/-- When `0 < N.poolOutflow yt l`, `y ↦ N.poolQuality y l k` is `C^∞` at `yt`. -/
theorem contDiffAt_poolQuality_of_pos (N : Network I L J K) {yt : N.Arc → ℝ} {l : L}
    (hp : 0 < N.poolOutflow yt l) (k : K) :
    ContDiffAt ℝ ⊤ (fun y ↦ N.poolQuality y l k) yt := by
  have hnum : ContDiffAt ℝ ⊤ (poolWeightedInflowCLM N l k : (N.Arc → ℝ) → ℝ) yt :=
    (poolWeightedInflowCLM N l k).contDiff.contDiffAt
  have hden : ContDiffAt ℝ ⊤ (fun y ↦ N.poolOutflow y l) yt :=
    (N.contDiff_poolOutflow l).contDiffAt
  exact (ContDiffAt.div hnum hden hp.ne').congr_of_eventuallyEq (poolQuality_eventuallyEq_div hp k)

/-- On `{y | 0 < N.poolOutflow y l}`, `y ↦ N.poolQuality y l k` is `C^∞`. -/
theorem contDiffOn_poolQuality (N : Network I L J K) (l : L) (k : K) :
    ContDiffOn ℝ ⊤ (fun y ↦ N.poolQuality y l k) {y | 0 < N.poolOutflow y l} :=
  fun _ hy ↦ (contDiffAt_poolQuality_of_pos N hy k).contDiffWithinAt

/-- When `0 < N.poolOutflow yt l`, `y ↦ N.poolQuality y l k * N.flowLJ y l j` is `C^∞` at `yt`. -/
theorem contDiffAt_poolQuality_mul_flowLJ_of_pos (N : Network I L J K) {yt : N.Arc → ℝ} {l : L}
    (hp : 0 < N.poolOutflow yt l) (j : J) (k : K) :
    ContDiffAt ℝ ⊤ (fun y ↦ N.poolQuality y l k * N.flowLJ y l j) yt :=
  ContDiffAt.mul (contDiffAt_poolQuality_of_pos N hp k) (N.contDiff_flowLJ l j).contDiffAt

/-- On `{y | 0 < N.poolOutflow y l}`, `y ↦ N.poolQuality y l k * N.flowLJ y l j` is `C^∞`. -/
theorem contDiffOn_poolQuality_mul_flowLJ (N : Network I L J K) (l : L) (j : J) (k : K) :
    ContDiffOn ℝ ⊤ (fun y ↦ N.poolQuality y l k * N.flowLJ y l j)
      {y | 0 < N.poolOutflow y l} :=
  fun _ hy ↦ (contDiffAt_poolQuality_mul_flowLJ_of_pos N hy j k).contDiffWithinAt

/-- When `∀ l, 0 < N.poolOutflow yt l`, all output balance inequalities `fOutputBalanceIneq` of
formulation `(F)` are `C^∞` at `yt`. -/
theorem contDiffAt_fOutputBalanceIneq_of_pos [Fintype L] (N : Network I L J K) {yt : N.Arc → ℝ}
    (hpos : ∀ l : L, 0 < N.poolOutflow yt l) (p : (J × K) ⊕ (J × K)) :
    ContDiffAt ℝ ⊤ (fOutputBalanceIneq N p) yt := by
  have hterm : ∀ j k, ContDiffAt ℝ ⊤
      (fun y ↦ ∑ i : I, N.inputQuality i k * N.flowIJ y i j +
        ∑ l : L, N.poolQuality y l k * N.flowLJ y l j) yt := by
    intro j k
    refine ContDiffAt.add ?_ ?_
    · exact ContDiffAt.sum fun i _ ↦
        ContDiffAt.mul contDiffAt_const (N.contDiff_flowIJ i j).contDiffAt
    · exact ContDiffAt.sum fun l _ ↦
        contDiffAt_poolQuality_mul_flowLJ_of_pos N (hpos l) j k
  rcases p with ⟨j, k⟩ | ⟨j, k⟩
  · exact ContDiffAt.sub (hterm j k)
      (ContDiffAt.mul contDiffAt_const (N.contDiff_outputInflow j).contDiffAt)
  · exact ContDiffAt.sub
      (ContDiffAt.mul contDiffAt_const (N.contDiff_outputInflow j).contDiffAt) (hterm j k)

/-- Strict Fréchet derivative of `y ↦ N.poolQuality y l k` at `yt` when `0 < N.poolOutflow yt l`. -/
theorem hasStrictFDerivAt_poolQuality_of_pos (N : Network I L J K) {yt : N.Arc → ℝ} {l : L}
    (hp : 0 < N.poolOutflow yt l) (k : K) :
    HasStrictFDerivAt (fun y ↦ N.poolQuality y l k) (poolQualityFDerivCLM N yt l k) yt := by
  have hnum : HasStrictFDerivAt (poolWeightedInflowCLM N l k : (N.Arc → ℝ) → ℝ)
      (poolWeightedInflowCLM N l k) yt :=
    (poolWeightedInflowCLM N l k).hasStrictFDerivAt
  have hinv := (hasStrictFDerivAt_inv hp.ne').comp yt (N.hasStrictFDerivAt_poolOutflow l yt)
  have hmul := hnum.fun_mul hinv
  have heq_fn : (fun y ↦ poolWeightedInflowCLM N l k y / N.poolOutflow y l) =
      fun y ↦ poolWeightedInflowCLM N l k y * (N.poolOutflow y l)⁻¹ := by
    ext y; rw [div_eq_mul_inv]
  have hclm : (poolWeightedInflowCLM N l k yt •
        ((ContinuousLinearMap.toSpanSingleton ℝ (-(N.poolOutflow yt l ^ 2)⁻¹)).comp
          (N.poolOutflowCLM l)) +
        (N.poolOutflow yt l)⁻¹ • poolWeightedInflowCLM N l k) =
      poolQualityFDerivCLM N yt l k := by
    ext h
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      poolQualityFDerivCLM_apply, poolWeightedInflowCLM_apply, N.poolOutflowCLM_apply,
      N.poolQuality_of_pos hp k]
    field_simp [hp.ne']
    ring
  rw [hclm] at hmul
  rw [← heq_fn] at hmul
  exact hmul.congr_of_eventuallyEq (poolQuality_eventuallyEq_div hp k).symm

/-- Fréchet derivative of `y ↦ N.poolQuality y l k` at `yt` when `0 < N.poolOutflow yt l`. -/
theorem hasFDerivAt_poolQuality_of_pos (N : Network I L J K) {yt : N.Arc → ℝ} {l : L}
    (hp : 0 < N.poolOutflow yt l) (k : K) :
    HasFDerivAt (fun y ↦ N.poolQuality y l k) (poolQualityFDerivCLM N yt l k) yt :=
  (hasStrictFDerivAt_poolQuality_of_pos N hp k).hasFDerivAt

theorem fderiv_poolQuality_of_pos (N : Network I L J K) {yt : N.Arc → ℝ} {l : L}
    (hp : 0 < N.poolOutflow yt l) (k : K) :
    fderiv ℝ (fun y ↦ N.poolQuality y l k) yt = poolQualityFDerivCLM N yt l k :=
  (hasFDerivAt_poolQuality_of_pos N hp k).fderiv

theorem differentiableAt_poolQuality_of_pos (N : Network I L J K) {yt : N.Arc → ℝ} {l : L}
    (hp : 0 < N.poolOutflow yt l) (k : K) :
    DifferentiableAt ℝ (fun y ↦ N.poolQuality y l k) yt :=
  (hasFDerivAt_poolQuality_of_pos N hp k).differentiableAt

omit [Fintype I] [Fintype J] in
private lemma flowIL_single_inToPool (N : Network I L J K) (s : I) (l' : L) (e : N.Arc) :
    N.flowIL (Pi.single e (1 : ℝ)) s l' =
      if e.1 = CandidateArc.inToPool s l' then 1 else 0 := by
  by_cases ha : CandidateArc.inToPool s l' ∈ N.arcs
  · rw [N.flowIL_of_mem _ ha, Pi.single_apply]
    by_cases he : e = ⟨CandidateArc.inToPool s l', ha⟩
    · subst he; simp
    · have h1 : e.1 ≠ CandidateArc.inToPool s l' := fun h ↦ he (Subtype.ext h)
      have h2 : (⟨CandidateArc.inToPool s l', ha⟩ : N.Arc) ≠ e := fun h ↦ he h.symm
      rw [ite_eq_right h2, ite_eq_right h1]
  · rw [N.flowIL_of_notMem _ ha]
    have hne : e.1 ≠ CandidateArc.inToPool s l' := fun h ↦ ha (h ▸ e.2)
    rw [ite_eq_right hne]

omit [Fintype I] [Fintype J] in
private lemma flowLJ_single_poolToOut (N : Network I L J K) (l' : L) (r : J) (e : N.Arc) :
    N.flowLJ (Pi.single e (1 : ℝ)) l' r =
      if e.1 = CandidateArc.poolToOut l' r then 1 else 0 := by
  by_cases ha : CandidateArc.poolToOut l' r ∈ N.arcs
  · rw [N.flowLJ_of_mem _ ha, Pi.single_apply]
    by_cases he : e = ⟨CandidateArc.poolToOut l' r, ha⟩
    · subst he; simp
    · have h1 : e.1 ≠ CandidateArc.poolToOut l' r := fun h ↦ he (Subtype.ext h)
      have h2 : (⟨CandidateArc.poolToOut l' r, ha⟩ : N.Arc) ≠ e := fun h ↦ he h.symm
      rw [ite_eq_right h2, ite_eq_right h1]
  · rw [N.flowLJ_of_notMem _ ha]
    have hne : e.1 ≠ CandidateArc.poolToOut l' r := fun h ↦ ha (h ▸ e.2)
    rw [ite_eq_right hne]

omit [Fintype I] in
private lemma poolOutflow_single_eq_ite (N : Network I L J K) (l : L) (e : N.Arc) :
    N.poolOutflow (Pi.single e (1 : ℝ)) l =
      if ∃ r : J, e.1 = CandidateArc.poolToOut l r then 1 else 0 := by
  rw [Network.poolOutflow_def]
  simp_rw [flowLJ_single_poolToOut]
  by_cases hr : ∃ r : J, e.1 = CandidateArc.poolToOut l r
  · obtain ⟨r₀, hr₀⟩ := hr
    rw [ite_eq_left ⟨r₀, hr₀⟩, Fintype.sum_eq_single r₀]
    · simp [hr₀]
    · intro r hrne
      have hne : e.1 ≠ CandidateArc.poolToOut l r := by
        rw [hr₀]; intro h; exact hrne (CandidateArc.poolToOut.inj h).2.symm
      simp [hne]
  · rw [ite_eq_right hr]
    exact Finset.sum_eq_zero fun r _ ↦ by
      have hne : e.1 ≠ CandidateArc.poolToOut l r := fun h ↦ hr ⟨r, h⟩
      simp [hne]

/-- Partial derivative `\eqref{tmp-derivative-F}` of `q_{\ell k}` along an input-to-pool arc
`(s, \ell)`. -/
theorem poolQualityFDerivCLM_single_inToPool (N : Network I L J K) (yt : N.Arc → ℝ) (l : L)
    (k : K) {s : I} {e : N.Arc} (he : e.1 = CandidateArc.inToPool s l) :
    poolQualityFDerivCLM N yt l k (Pi.single e (1 : ℝ)) =
      N.inputQuality s k / N.poolOutflow yt l := by
  rw [poolQualityFDerivCLM_apply, poolOutflow_single_eq_ite]
  have hn : ¬ ∃ r : J, e.1 = CandidateArc.poolToOut l r := by
    rintro ⟨r, hr⟩; rw [he] at hr; cases hr
  rw [ite_eq_right hn, mul_zero, sub_zero]
  simp_rw [flowIL_single_inToPool]
  rw [Fintype.sum_eq_single s]
  · simp [he, div_eq_mul_inv, mul_comm]
  · intro i hine
    have hne : e.1 ≠ CandidateArc.inToPool i l := by
      rw [he]; intro h; exact hine (CandidateArc.inToPool.inj h).1.symm
    simp [hne]

/-- Partial derivative `\eqref{tmp-derivative-F}` of `q_{\ell k}` along a pool-to-output arc
`(\ell, r)`. -/
theorem poolQualityFDerivCLM_single_poolToOut (N : Network I L J K) (yt : N.Arc → ℝ) (l : L)
    (k : K) {r : J} {e : N.Arc} (he : e.1 = CandidateArc.poolToOut l r) :
    poolQualityFDerivCLM N yt l k (Pi.single e (1 : ℝ)) =
      -(N.poolQuality yt l k / N.poolOutflow yt l) := by
  rw [poolQualityFDerivCLM_apply, poolOutflow_single_eq_ite]
  have hy : ∃ r' : J, e.1 = CandidateArc.poolToOut l r' := ⟨r, he⟩
  rw [ite_eq_left hy, mul_one]
  simp_rw [flowIL_single_inToPool]
  have hsum : ∑ i : I, N.inputQuality i k *
      (if e.1 = CandidateArc.inToPool i l then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      have hne : e.1 ≠ CandidateArc.inToPool i l := by rw [he]; intro h; cases h
      simp [hne]
  rw [hsum, mul_zero, zero_sub]

/-- Partial derivative `\eqref{tmp-derivative-F}` of `q_{\ell k}` along any arc not incident to
pool `l` (matching the "otherwise `0`" branch). -/
theorem poolQualityFDerivCLM_single_other (N : Network I L J K) (yt : N.Arc → ℝ) (l : L)
    (k : K) {e : N.Arc} (hIn : ∀ s : I, e.1 ≠ CandidateArc.inToPool s l)
    (hOut : ∀ r : J, e.1 ≠ CandidateArc.poolToOut l r) :
    poolQualityFDerivCLM N yt l k (Pi.single e (1 : ℝ)) = 0 := by
  rw [poolQualityFDerivCLM_apply, poolOutflow_single_eq_ite]
  have hn : ¬ ∃ r : J, e.1 = CandidateArc.poolToOut l r := fun ⟨r, hr⟩ ↦ hOut r hr
  rw [ite_eq_right hn, mul_zero, sub_zero]
  simp_rw [flowIL_single_inToPool]
  have hsum : ∑ i : I, N.inputQuality i k *
      (if e.1 = CandidateArc.inToPool i l then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [hIn i]
  rw [hsum, mul_zero]

/-- Coordinate partial derivatives `\eqref{tmp-derivative-F}` of `y ↦ N.poolQuality y l k` at `yt`
when `0 < N.poolOutflow yt l`. -/
theorem fderiv_poolQuality_single_inToPool (N : Network I L J K) {yt : N.Arc → ℝ} {l : L}
    (hp : 0 < N.poolOutflow yt l) (k : K) {s : I} {e : N.Arc}
    (he : e.1 = CandidateArc.inToPool s l) :
    fderiv ℝ (fun y ↦ N.poolQuality y l k) yt (Pi.single e (1 : ℝ)) =
      N.inputQuality s k / N.poolOutflow yt l := by
  rw [fderiv_poolQuality_of_pos N hp k, poolQualityFDerivCLM_single_inToPool N yt l k he]

theorem fderiv_poolQuality_single_poolToOut (N : Network I L J K) {yt : N.Arc → ℝ} {l : L}
    (hp : 0 < N.poolOutflow yt l) (k : K) {r : J} {e : N.Arc}
    (he : e.1 = CandidateArc.poolToOut l r) :
    fderiv ℝ (fun y ↦ N.poolQuality y l k) yt (Pi.single e (1 : ℝ)) =
      -(N.poolQuality yt l k / N.poolOutflow yt l) := by
  rw [fderiv_poolQuality_of_pos N hp k, poolQualityFDerivCLM_single_poolToOut N yt l k he]

theorem fderiv_poolQuality_single_other (N : Network I L J K) {yt : N.Arc → ℝ} {l : L}
    (hp : 0 < N.poolOutflow yt l) (k : K) {e : N.Arc}
    (hIn : ∀ s : I, e.1 ≠ CandidateArc.inToPool s l)
    (hOut : ∀ r : J, e.1 ≠ CandidateArc.poolToOut l r) :
    fderiv ℝ (fun y ↦ N.poolQuality y l k) yt (Pi.single e (1 : ℝ)) = 0 := by
  rw [fderiv_poolQuality_of_pos N hp k, poolQualityFDerivCLM_single_other N yt l k hIn hOut]

/-- Strict Fréchet derivative of `y ↦ N.poolQuality y l k * N.flowLJ y l j` at `yt` when
`0 < N.poolOutflow yt l`. -/
theorem hasStrictFDerivAt_poolQuality_mul_flowLJ_of_pos (N : Network I L J K) {yt : N.Arc → ℝ}
    {l : L} (hp : 0 < N.poolOutflow yt l) (j : J) (k : K) :
    HasStrictFDerivAt (fun y ↦ N.poolQuality y l k * N.flowLJ y l j)
      (poolQualityMulFlowLJFDerivCLM N yt l j k) yt :=
  (hasStrictFDerivAt_poolQuality_of_pos N hp k).fun_mul (N.hasStrictFDerivAt_flowLJ l j yt)

theorem hasFDerivAt_poolQuality_mul_flowLJ_of_pos (N : Network I L J K) {yt : N.Arc → ℝ}
    {l : L} (hp : 0 < N.poolOutflow yt l) (j : J) (k : K) :
    HasFDerivAt (fun y ↦ N.poolQuality y l k * N.flowLJ y l j)
      (poolQualityMulFlowLJFDerivCLM N yt l j k) yt :=
  (hasStrictFDerivAt_poolQuality_mul_flowLJ_of_pos N hp j k).hasFDerivAt

theorem fderiv_poolQuality_mul_flowLJ_of_pos (N : Network I L J K) {yt : N.Arc → ℝ}
    {l : L} (hp : 0 < N.poolOutflow yt l) (j : J) (k : K) :
    fderiv ℝ (fun y ↦ N.poolQuality y l k * N.flowLJ y l j) yt =
      poolQualityMulFlowLJFDerivCLM N yt l j k :=
  (hasFDerivAt_poolQuality_mul_flowLJ_of_pos N hp j k).fderiv

theorem differentiableAt_poolQuality_mul_flowLJ_of_pos (N : Network I L J K) {yt : N.Arc → ℝ}
    {l : L} (hp : 0 < N.poolOutflow yt l) (j : J) (k : K) :
    DifferentiableAt ℝ (fun y ↦ N.poolQuality y l k * N.flowLJ y l j) yt :=
  (hasFDerivAt_poolQuality_mul_flowLJ_of_pos N hp j k).differentiableAt

/-! #### Non-differentiability when `poolOutflow yt l = 0` (`section_analysis-arXiv.tex:48, 69`) -/

omit [Fintype I] in
private lemma poolOutflow_dir_ray (N : Network I L J K) {yt : N.Arc → ℝ} {l : L}
    (hz : N.poolOutflow yt l = 0) {i : I} {j : J}
    (haIn : CandidateArc.inToPool i l ∈ N.arcs) (haOut : CandidateArc.poolToOut l j ∈ N.arcs)
    (t : ℝ) :
    let v : N.Arc → ℝ := Pi.single ⟨.inToPool i l, haIn⟩ 1 + Pi.single ⟨.poolToOut l j, haOut⟩ 1
    N.poolOutflow (yt + t • v) l = t := by
  intro v
  have hvOut : N.poolOutflow v l = 1 := by
    have h1 : N.poolOutflow (Pi.single ⟨.inToPool i l, haIn⟩ (1 : ℝ)) l = 0 := by
      rw [poolOutflow_single_eq_ite]
      have hn : ¬ ∃ r : J, (CandidateArc.inToPool i l : CandidateArc I L J) = .poolToOut l r := by
        rintro ⟨r, hr⟩; cases hr
      exact ite_eq_right hn
    have h2 : N.poolOutflow (Pi.single ⟨.poolToOut l j, haOut⟩ (1 : ℝ)) l = 1 := by
      rw [poolOutflow_single_eq_ite]
      exact ite_eq_left ⟨j, rfl⟩
    rw [N.poolOutflow_add, h1, h2, zero_add]
  rw [N.poolOutflow_add, N.poolOutflow_smul, hz, hvOut, zero_add, mul_one]

omit [Fintype J] in
private lemma poolWeightedInflow_dir_ray (N : Network I L J K) (yt : N.Arc → ℝ) {l : L} {i : I}
    {j : J} (k : K) (haIn : CandidateArc.inToPool i l ∈ N.arcs)
    (haOut : CandidateArc.poolToOut l j ∈ N.arcs) (t : ℝ) :
    let v : N.Arc → ℝ := Pi.single ⟨.inToPool i l, haIn⟩ 1 + Pi.single ⟨.poolToOut l j, haOut⟩ 1
    ∑ s : I, N.inputQuality s k * N.flowIL (yt + t • v) s l =
      (∑ s : I, N.inputQuality s k * N.flowIL yt s l) + t * N.inputQuality i k := by
  intro v
  have h1 : ∀ s : I, N.flowIL v s l = if s = i then 1 else 0 := fun s ↦ by
    rw [N.flowIL_add, flowIL_single_inToPool, flowIL_single_inToPool]
    have hne : (⟨CandidateArc.poolToOut l j, haOut⟩ : N.Arc).1 ≠ CandidateArc.inToPool s l := by
      intro h; cases h
    rw [ite_eq_right hne, add_zero]
    by_cases hs : s = i
    · subst hs; simp
    · have hne' : (⟨CandidateArc.inToPool i l, haIn⟩ : N.Arc).1 ≠
          CandidateArc.inToPool s l := fun h ↦ hs (CandidateArc.inToPool.inj h).1.symm
      rw [ite_eq_right hne', ite_eq_right hs]
  have hvSum : ∑ s : I, N.inputQuality s k * N.flowIL v s l = N.inputQuality i k := by
    simp_rw [h1]
    rw [Fintype.sum_eq_single i]
    · simp
    · intro s hs; simp [hs]
  simp only [N.flowIL_add, N.flowIL_smul, mul_add, sum_add_distrib]
  congr 1
  calc ∑ s : I, N.inputQuality s k * (t * N.flowIL v s l)
      = t * ∑ s : I, N.inputQuality s k * N.flowIL v s l := by
        rw [mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring
    _ = t * N.inputQuality i k := by rw [hvSum]

omit [Fintype I] [Fintype J] in
private lemma flowLJ_dir_ray (N : Network I L J K) (yt : N.Arc → ℝ) {l : L} {i : I} {j : J}
    (haIn : CandidateArc.inToPool i l ∈ N.arcs) (haOut : CandidateArc.poolToOut l j ∈ N.arcs)
    (t : ℝ) :
    let v : N.Arc → ℝ := Pi.single ⟨.inToPool i l, haIn⟩ 1 + Pi.single ⟨.poolToOut l j, haOut⟩ 1
    N.flowLJ (yt + t • v) l j = N.flowLJ yt l j + t := by
  intro v
  have hvLJ : N.flowLJ v l j = 1 := by
    rw [N.flowLJ_add, flowLJ_single_poolToOut, flowLJ_single_poolToOut]
    have hne : (CandidateArc.inToPool i l : CandidateArc I L J) ≠ .poolToOut l j := by
      intro h; cases h
    simp [hne]
  rw [N.flowLJ_add, N.flowLJ_smul, hvLJ, mul_one]

/-- **Non-continuity / non-differentiability of `q_{\ell k}` when `poolOutflow yt l = 0`**
(`section_analysis-arXiv.tex:48`): if `N.poolOutflow yt l = 0` and pool `l` has active incoming
and outgoing arcs `(i, l)` and `(l, j)` with `λ_{ik} ≠ 0`, then `y ↦ N.poolQuality y l k` is not
continuous at `yt`. -/
theorem not_continuousAt_poolQuality_of_poolOutflow_eq_zero (N : Network I L J K)
    {yt : N.Arc → ℝ} {l : L} (hz : N.poolOutflow yt l = 0) {i : I} {j : J} {k : K}
    (haIn : CandidateArc.inToPool i l ∈ N.arcs) (haOut : CandidateArc.poolToOut l j ∈ N.arcs)
    (hq : N.inputQuality i k ≠ 0) :
    ¬ ContinuousAt (fun y ↦ N.poolQuality y l k) yt := by
  intro hcont
  let v : N.Arc → ℝ := Pi.single ⟨.inToPool i l, haIn⟩ 1 + Pi.single ⟨.poolToOut l j, haOut⟩ 1
  let γ : ℝ → N.Arc → ℝ := fun t ↦ yt + t • v
  let ψ : ℝ → ℝ := fun t ↦ N.poolQuality (γ t) l k
  let S : ℝ := ∑ s : I, N.inputQuality s k * N.flowIL yt s l
  have hγ_cont : Continuous γ :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hγ0 : γ 0 = yt := by simp [γ]
  have hcont0 : ContinuousAt (fun y ↦ N.poolQuality y l k) (γ 0) := by
    rw [hγ0]; exact hcont
  have hψ_tend : Tendsto ψ (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hlim : N.poolQuality (γ 0) l k = 0 := by
      rw [hγ0]; exact N.poolQuality_of_not_pos (by simp [hz] : ¬ 0 < N.poolOutflow yt l) k
    have h1 : Tendsto ψ (𝓝[>] (0 : ℝ)) (𝓝 (N.poolQuality (γ 0) l k)) :=
      hcont0.tendsto.comp
        ((hγ_cont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
    rwa [hlim] at h1
  have hmul_eq : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t * ψ t = S + t * N.inputQuality i k := by
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with t (ht : 0 < t)
    have hp : 0 < N.poolOutflow (γ t) l := by
      dsimp [γ]; rw [poolOutflow_dir_ray N hz haIn haOut t]; exact ht
    rw [show ψ t = (∑ s : I, N.inputQuality s k * N.flowIL (γ t) s l) /
        N.poolOutflow (γ t) l from N.poolQuality_of_pos hp k]
    rw [poolOutflow_dir_ray N hz haIn haOut t, poolWeightedInflow_dir_ray N yt k haIn haOut t]
    exact mul_div_cancel₀ _ ht.ne'
  have hmul_tend1 : Tendsto (fun t : ℝ ↦ t * ψ t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt.tendsto).mul
      hψ_tend
  have hmul_tend2 : Tendsto (fun t : ℝ ↦ t * ψ t) (𝓝[>] (0 : ℝ)) (𝓝 S) := by
    refine Tendsto.congr' (EventuallyEq.symm hmul_eq) ?_
    have hlin : Tendsto (fun t : ℝ ↦ S + t * N.inputQuality i k) (𝓝 (0 : ℝ)) (𝓝 S) := by
      have hid : Tendsto (fun t : ℝ ↦ t) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        continuous_id.continuousAt.tendsto
      simpa using (tendsto_const_nhds (x := S)).add
        (hid.mul (tendsto_const_nhds (x := N.inputQuality i k)))
    exact hlin.mono_left nhdsWithin_le_nhds
  have hS : S = 0 := tendsto_nhds_unique hmul_tend2 hmul_tend1
  have hψ_const : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ψ t = N.inputQuality i k := by
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with t (ht : 0 < t)
    have hp : 0 < N.poolOutflow (γ t) l := by
      dsimp [γ]; rw [poolOutflow_dir_ray N hz haIn haOut t]; exact ht
    rw [show ψ t = (∑ s : I, N.inputQuality s k * N.flowIL (γ t) s l) /
        N.poolOutflow (γ t) l from N.poolQuality_of_pos hp k]
    rw [poolOutflow_dir_ray N hz haIn haOut t, poolWeightedInflow_dir_ray N yt k haIn haOut t]
    change (S + t * N.inputQuality i k) / t = N.inputQuality i k
    rw [hS, zero_add, mul_div_cancel_left₀ _ ht.ne']
  have hψ_tend2 : Tendsto ψ (𝓝[>] (0 : ℝ)) (𝓝 (N.inputQuality i k)) :=
    tendsto_const_nhds.congr' (EventuallyEq.symm hψ_const)
  exact hq (tendsto_nhds_unique hψ_tend2 hψ_tend)

/-- **Non-differentiability of `q_{\ell k}` when `poolOutflow yt l = 0`**
(`section_analysis-arXiv.tex:48`). -/
theorem not_differentiableAt_poolQuality_of_poolOutflow_eq_zero (N : Network I L J K)
    {yt : N.Arc → ℝ} {l : L} (hz : N.poolOutflow yt l = 0) {i : I} {j : J} {k : K}
    (haIn : CandidateArc.inToPool i l ∈ N.arcs) (haOut : CandidateArc.poolToOut l j ∈ N.arcs)
    (hq : N.inputQuality i k ≠ 0) :
    ¬ DifferentiableAt ℝ (fun y ↦ N.poolQuality y l k) yt :=
  fun h ↦ not_continuousAt_poolQuality_of_poolOutflow_eq_zero N hz haIn haOut hq h.continuousAt

/-- **Non-differentiability of `q_{\ell k}(y) y_{\ell j}` when `poolOutflow yt l = 0`**
(`section_analysis-arXiv.tex:48, 69`): even though `q_{\ell k}(y) y_{\ell j}` is continuous at a
zero-flow point `yt`, its right and left directional derivatives along `e_{i\ell} + e_{\ell j}`
differ by `λ_{ik} ≠ 0`, so it is not differentiable at `yt`. -/
theorem not_differentiableAt_poolQuality_mul_flowLJ_of_poolOutflow_eq_zero (N : Network I L J K)
    {yt : N.Arc → ℝ} {l : L} (hz : N.poolOutflow yt l = 0) {i : I} {j : J} {k : K}
    (haIn : CandidateArc.inToPool i l ∈ N.arcs) (haOut : CandidateArc.poolToOut l j ∈ N.arcs)
    (hq : N.inputQuality i k ≠ 0) :
    ¬ DifferentiableAt ℝ (fun y ↦ N.poolQuality y l k * N.flowLJ y l j) yt := by
  intro hdiff
  let v : N.Arc → ℝ := Pi.single ⟨.inToPool i l, haIn⟩ 1 + Pi.single ⟨.poolToOut l j, haOut⟩ 1
  let γ : ℝ → N.Arc → ℝ := fun t ↦ yt + t • v
  let φ : ℝ → ℝ := fun t ↦ N.poolQuality (γ t) l k * N.flowLJ (γ t) l j
  let S : ℝ := ∑ s : I, N.inputQuality s k * N.flowIL yt s l
  let a : ℝ := N.flowLJ yt l j
  have hγ : HasDerivAt γ v 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add yt
  have hγ0 : γ 0 = yt := by simp [γ]
  have hdiff0 : HasFDerivAt (fun y ↦ N.poolQuality y l k * N.flowLJ y l j)
      (fderiv ℝ (fun y ↦ N.poolQuality y l k * N.flowLJ y l j) yt) (γ 0) := by
    rw [hγ0]; exact hdiff.hasFDerivAt
  have hφ : HasDerivAt φ (fderiv ℝ (fun y ↦ N.poolQuality y l k * N.flowLJ y l j) yt v) 0 :=
    hdiff0.comp_hasDerivAt 0 hγ
  have hφ0 : φ 0 = 0 := by
    simp [φ, γ, N.poolQuality_of_not_pos (by simp [hz] : ¬ 0 < N.poolOutflow yt l) k]
  have hφ_left : ∀ t ∈ Set.Iic (0 : ℝ), φ t = 0 := by
    intro t (ht : t ≤ 0)
    have hnp : ¬ 0 < N.poolOutflow (γ t) l := by
      dsimp [γ]; rw [poolOutflow_dir_ray N hz haIn haOut t]; exact not_lt.2 ht
    simp [φ, N.poolQuality_of_not_pos hnp k]
  have hd_left : HasDerivWithinAt φ 0 (Set.Iic (0 : ℝ)) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Set.Iic (0 : ℝ)) (0 : ℝ)).congr
      hφ_left (hφ_left 0 le_rfl)
  have hd0 : fderiv ℝ (fun y ↦ N.poolQuality y l k * N.flowLJ y l j) yt v = 0 :=
    (uniqueDiffWithinAt_Iic 0).eq_deriv _ hφ.hasDerivWithinAt hd_left
  rw [hd0] at hφ
  have hφ_tend : Tendsto φ (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa [hφ0] using hφ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hmul_eq : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      t * φ t = S * a + (S + a * N.inputQuality i k) * t + N.inputQuality i k * t ^ 2 := by
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with t (ht : 0 < t)
    have hp : 0 < N.poolOutflow (γ t) l := by
      dsimp [γ]; rw [poolOutflow_dir_ray N hz haIn haOut t]; exact ht
    rw [show φ t = ((∑ s : I, N.inputQuality s k * N.flowIL (γ t) s l) /
        N.poolOutflow (γ t) l) * N.flowLJ (γ t) l j by
      simp [φ, N.poolQuality_of_pos hp k]]
    rw [poolOutflow_dir_ray N hz haIn haOut t, poolWeightedInflow_dir_ray N yt k haIn haOut t,
      flowLJ_dir_ray N yt haIn haOut t]
    change t * ((S + t * N.inputQuality i k) / t * (a + t)) =
      S * a + (S + a * N.inputQuality i k) * t + N.inputQuality i k * t ^ 2
    field_simp [ht.ne']
    ring
  have hmul_tend1 : Tendsto (fun t : ℝ ↦ t * φ t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt.tendsto).mul
      hφ_tend
  have hmul_tend2 : Tendsto (fun t : ℝ ↦ t * φ t) (𝓝[>] (0 : ℝ)) (𝓝 (S * a)) := by
    refine Tendsto.congr' (EventuallyEq.symm hmul_eq) ?_
    have hpoly : Tendsto
        (fun t : ℝ ↦ S * a + (S + a * N.inputQuality i k) * t + N.inputQuality i k * t ^ 2)
        (𝓝 (0 : ℝ)) (𝓝 (S * a)) := by
      have hid : Tendsto (fun t : ℝ ↦ t) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        continuous_id.continuousAt.tendsto
      have h1 : Tendsto (fun t : ℝ ↦ (S + a * N.inputQuality i k) * t) (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := S + a * N.inputQuality i k)).mul hid
      have h2 : Tendsto (fun t : ℝ ↦ N.inputQuality i k * t ^ 2) (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := N.inputQuality i k)).mul
          ((continuous_id.pow 2).continuousAt.tendsto (x := (0 : ℝ)))
      simpa using ((tendsto_const_nhds (x := S * a)).add h1).add h2
    exact hpoly.mono_left nhdsWithin_le_nhds
  have hSa : S * a = 0 := tendsto_nhds_unique hmul_tend2 hmul_tend1
  have hφ_eq1 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      φ t = (S + a * N.inputQuality i k) + N.inputQuality i k * t := by
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with t (ht : 0 < t)
    have hp : 0 < N.poolOutflow (γ t) l := by
      dsimp [γ]; rw [poolOutflow_dir_ray N hz haIn haOut t]; exact ht
    rw [show φ t = ((∑ s : I, N.inputQuality s k * N.flowIL (γ t) s l) /
        N.poolOutflow (γ t) l) * N.flowLJ (γ t) l j by
      simp [φ, N.poolQuality_of_pos hp k]]
    rw [poolOutflow_dir_ray N hz haIn haOut t, poolWeightedInflow_dir_ray N yt k haIn haOut t,
      flowLJ_dir_ray N yt haIn haOut t]
    change (S + t * N.inputQuality i k) / t * (a + t) =
      S + a * N.inputQuality i k + N.inputQuality i k * t
    have hstep : (S + t * N.inputQuality i k) / t * (a + t) =
        (S * a) / t + (S + a * N.inputQuality i k + N.inputQuality i k * t) := by
      field_simp [ht.ne']; ring
    rw [hstep, hSa, zero_div, zero_add]
  have hφ_tend2 :
      Tendsto φ (𝓝[>] (0 : ℝ)) (𝓝 (S + a * N.inputQuality i k)) := by
    refine Tendsto.congr' (EventuallyEq.symm hφ_eq1) ?_
    have hid : Tendsto (fun t : ℝ ↦ t) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      continuous_id.continuousAt.tendsto
    have hlin : Tendsto (fun t : ℝ ↦ S + a * N.inputQuality i k + N.inputQuality i k * t)
        (𝓝 (0 : ℝ)) (𝓝 (S + a * N.inputQuality i k)) := by
      simpa using (tendsto_const_nhds (x := S + a * N.inputQuality i k)).add
        ((tendsto_const_nhds (x := N.inputQuality i k)).mul hid)
    exact hlin.mono_left nhdsWithin_le_nhds
  have hSaL : S + a * N.inputQuality i k = 0 := tendsto_nhds_unique hφ_tend2 hφ_tend
  have hslope_eq : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (φ t - φ 0) / t = N.inputQuality i k := by
    filter_upwards [hφ_eq1, self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with t ht1 (ht : 0 < t)
    rw [ht1, hSaL, zero_add, hφ0, sub_zero, mul_div_cancel_right₀ _ ht.ne']
  have hslope1 : Tendsto (fun t : ℝ ↦ (φ t - φ 0) / t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa [zero_add, smul_eq_mul, div_eq_inv_mul] using hφ.tendsto_slope_zero_right
  have hslope2 :
      Tendsto (fun t : ℝ ↦ (φ t - φ 0) / t) (𝓝[>] (0 : ℝ)) (𝓝 (N.inputQuality i k)) :=
    tendsto_const_nhds.congr' (EventuallyEq.symm hslope_eq)
  exact hq (tendsto_nhds_unique hslope2 hslope1)

end PoolQualityCalculus

/-! ### 2. Pure-Flow SLP Approximation `(SLP-F(y^t))` and Algorithm 3 -/

section SLPFApprox

variable {I L J K : Type*} [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq L] [DecidableEq J]

/-- First-order Taylor linearization `\tau_{\ell j k}(y)` of `q_{\ell k}(y) y_{\ell j}` around
`y^t` from `\eqref{tmp-approx3}`: first-order Fréchet Taylor expansion when
`0 < N.poolOutflow yt l`, and `0` otherwise. -/
noncomputable def tauApprox (N : Network I L J K) (yt y : N.Arc → ℝ) (l : L) (j : J) (k : K) :
    ℝ :=
  if 0 < N.poolOutflow yt l then
    N.poolQuality yt l k * N.flowLJ yt l j +
      fderiv ℝ (fun w ↦ N.poolQuality w l k * N.flowLJ w l j) yt (y - yt)
  else 0

theorem tauApprox_def (N : Network I L J K) (yt y : N.Arc → ℝ) (l : L) (j : J) (k : K) :
    tauApprox N yt y l j k =
      if 0 < N.poolOutflow yt l then
        N.poolQuality yt l k * N.flowLJ yt l j +
          fderiv ℝ (fun w ↦ N.poolQuality w l k * N.flowLJ w l j) yt (y - yt)
      else 0 := rfl

@[simp] theorem tauApprox_of_pos (N : Network I L J K) {yt : N.Arc → ℝ} {l : L}
    (hp : 0 < N.poolOutflow yt l) (y : N.Arc → ℝ) (j : J) (k : K) :
    tauApprox N yt y l j k =
      N.poolQuality yt l k * N.flowLJ yt l j +
        fderiv ℝ (fun w ↦ N.poolQuality w l k * N.flowLJ w l j) yt (y - yt) :=
  ite_eq_left hp

@[simp] theorem tauApprox_of_not_pos (N : Network I L J K) {yt : N.Arc → ℝ} {l : L}
    (hp : ¬ 0 < N.poolOutflow yt l) (y : N.Arc → ℝ) (j : J) (k : K) :
    tauApprox N yt y l j k = 0 :=
  ite_eq_right hp

omit [Fintype I] [Fintype J] in
private lemma arcVec_eq_sum_single (N : Network I L J K) (z : N.Arc → ℝ) :
    ∑ e : N.Arc, z e • Pi.single e (1 : ℝ) = z := by
  ext e
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Coordinate partial-derivative form of `\eqref{tmp-approx3}` matching the finite sum over
active arcs `e ∈ A`. -/
theorem tauApprox_eq_sum_partial (N : Network I L J K) (yt y : N.Arc → ℝ)
    (l : L) (j : J) (k : K) :
    tauApprox N yt y l j k =
      if 0 < N.poolOutflow yt l then
        N.poolQuality yt l k * N.flowLJ yt l j +
          ∑ e : N.Arc,
            fderiv ℝ (fun w ↦ N.poolQuality w l k * N.flowLJ w l j) yt (Pi.single e (1 : ℝ)) *
              (y e - yt e)
      else 0 := by
  by_cases hp : 0 < N.poolOutflow yt l
  · rw [ite_eq_left hp, tauApprox_of_pos N hp]
    congr 1
    conv_lhs => rw [← arcVec_eq_sum_single N (y - yt)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun e _ ↦ by
      rw [map_smul, smul_eq_mul, Pi.sub_apply, mul_comm]
  · rw [ite_eq_right hp, tauApprox_of_not_pos N hp]

/-- Product-rule expansion `\eqref{tmpeq0}` for `tauApprox` when `0 < N.poolOutflow yt l`. -/
theorem tauApprox_of_pos_eq_expanded (N : Network I L J K) {yt : N.Arc → ℝ} {l : L}
    (hp : 0 < N.poolOutflow yt l) (y : N.Arc → ℝ) (j : J) (k : K) :
    tauApprox N yt y l j k =
      N.poolQuality yt l k * N.flowLJ y l j +
        N.flowLJ yt l j * fderiv ℝ (fun w ↦ N.poolQuality w l k) yt (y - yt) := by
  rw [tauApprox_of_pos N hp, fderiv_poolQuality_mul_flowLJ_of_pos N hp j k,
    poolQualityMulFlowLJFDerivCLM_apply, ← fderiv_poolQuality_of_pos N hp k, N.flowLJ_sub]
  ring

/-- Algebraic error-distribution identity `\eqref{tmpeq1}` for `N.flowLJ yt l j * Df(y - yt)`
when `0 < N.poolOutflow yt l`. -/
theorem flowLJ_mul_fderiv_poolQuality_eq (N : Network I L J K) {yt : N.Arc → ℝ} {l : L}
    (hp : 0 < N.poolOutflow yt l) (y : N.Arc → ℝ) (j : J) (k : K) :
    N.flowLJ yt l j * fderiv ℝ (fun w ↦ N.poolQuality w l k) yt (y - yt) =
      (N.flowLJ yt l j / N.poolOutflow yt l) *
        (∑ i : I, N.inputQuality i k * N.flowIL y i l -
          N.poolQuality yt l k * N.poolOutflow y l) := by
  rw [fderiv_poolQuality_of_pos N hp k, poolQualityFDerivCLM_apply]
  simp_rw [N.flowIL_sub, N.poolOutflow_sub]
  have hq : N.poolQuality yt l k =
      (∑ i : I, N.inputQuality i k * N.flowIL yt i l) / N.poolOutflow yt l :=
    N.poolQuality_of_pos hp k
  have hmul : N.poolQuality yt l k * N.poolOutflow yt l =
      ∑ i : I, N.inputQuality i k * N.flowIL yt i l := by
    rw [hq, div_mul_cancel₀ _ hp.ne']
  have hsum : ∑ i : I, N.inputQuality i k * (N.flowIL y i l - N.flowIL yt i l) =
      (∑ i : I, N.inputQuality i k * N.flowIL y i l) -
        ∑ i : I, N.inputQuality i k * N.flowIL yt i l := by
    simp [mul_sub, sum_sub_distrib]
  rw [hsum, ← hmul]
  field_simp [hp.ne']
  ring

/-- Evaluating `tauApprox` at `y = yt` for any nonnegative flow `y` reproduces
`N.poolQuality y l k * N.flowLJ y l j`. -/
theorem tauApprox_self (N : Network I L J K) {y : N.Arc → ℝ} (hy : 0 ≤ y)
    (l : L) (j : J) (k : K) :
    tauApprox N y y l j k = N.poolQuality y l k * N.flowLJ y l j := by
  by_cases hp : 0 < N.poolOutflow y l
  · simp [tauApprox_of_pos N hp]
  · have hz : N.poolOutflow y l = 0 :=
      le_antisymm (not_lt.1 hp) (N.poolOutflow_nonneg hy l)
    rw [tauApprox_of_not_pos N hp, flowLJ_eq_zero_of_poolOutflow_eq_zero N hy hz j, mul_zero]

end SLPFApprox

section SLPFFeasibility

variable {I L J K : Type*} [Fintype I] [Fintype L] [Fintype J]
  [DecidableEq I] [DecidableEq L] [DecidableEq J]

/-- Feasibility predicate of the flow-formulation SLP subproblem `SLP-F(y^t)`
(`\eqref{prob:pooling-F-SLP}`) with linearized quality constraints
`\eqref{ySLP:material-balance-j-lb}`–`\eqref{ySLP:material-balance-j-ub}`. -/
def Network.IsSLPF_Feasible (N : Network I L J K) (yt y : N.Arc → ℝ) : Prop :=
  N.IsLinearFlowFeasible y ∧
    (∀ j k, N.outputMinQuality j k * N.outputInflow y j ≤
      ∑ i : I, N.inputQuality i k * N.flowIJ y i j + ∑ l : L, tauApprox N yt y l j k) ∧
    (∀ j k, ∑ i : I, N.inputQuality i k * N.flowIJ y i j + ∑ l : L, tauApprox N yt y l j k ≤
      N.outputMaxQuality j k * N.outputInflow y j)

theorem Network.isSLPF_Feasible_def (N : Network I L J K) (yt y : N.Arc → ℝ) :
    N.IsSLPF_Feasible yt y =
      (N.IsLinearFlowFeasible y ∧
        (∀ j k, N.outputMinQuality j k * N.outputInflow y j ≤
          ∑ i : I, N.inputQuality i k * N.flowIJ y i j + ∑ l : L, tauApprox N yt y l j k) ∧
        (∀ j k, ∑ i : I, N.inputQuality i k * N.flowIJ y i j + ∑ l : L, tauApprox N yt y l j k ≤
          N.outputMaxQuality j k * N.outputInflow y j)) := rfl

@[simp, grind =] theorem Network.isSLPF_Feasible_iff (N : Network I L J K) (yt y : N.Arc → ℝ) :
    N.IsSLPF_Feasible yt y ↔
      N.IsLinearFlowFeasible y ∧
        (∀ j k, N.outputMinQuality j k * N.outputInflow y j ≤
          ∑ i : I, N.inputQuality i k * N.flowIJ y i j + ∑ l : L, tauApprox N yt y l j k) ∧
        (∀ j k, ∑ i : I, N.inputQuality i k * N.flowIJ y i j + ∑ l : L, tauApprox N yt y l j k ≤
          N.outputMaxQuality j k * N.outputInflow y j) := Iff.rfl

/-- `Optimization.NonlinearProgram` realizing `SLP-F(y^t)` on `N.Arc → ℝ`. -/
noncomputable def toNLP_SLPF (N : Network I L J K) (yt : N.Arc → ℝ) :
    NonlinearProgram (N.Arc → ℝ) (L ⊕ Empty)
      ((I ⊕ L ⊕ J ⊕ N.Arc ⊕ N.Arc) ⊕ ((J × K) ⊕ (J × K))) :=
  (mcfHardProgram N).combine Empty.elim <|
    Sum.elim
      (fun jk y ↦ (∑ i : I, N.inputQuality i jk.2 * N.flowIJ y i jk.1 +
          ∑ l : L, tauApprox N yt y l jk.1 jk.2) -
        N.outputMinQuality jk.1 jk.2 * N.outputInflow y jk.1)
      (fun jk y ↦ N.outputMaxQuality jk.1 jk.2 * N.outputInflow y jk.1 -
        (∑ i : I, N.inputQuality i jk.2 * N.flowIJ y i jk.1 +
          ∑ l : L, tauApprox N yt y l jk.1 jk.2))

theorem toNLP_SLPF_obj (N : Network I L J K) (yt y : N.Arc → ℝ) :
    (toNLP_SLPF N yt).obj y = N.objective y := rfl

@[grind =] theorem isFeasible_toNLP_SLPF_iff (N : Network I L J K) (yt y : N.Arc → ℝ) :
    (toNLP_SLPF N yt).IsFeasible y ↔ N.IsSLPF_Feasible yt y := by
  simp only [toNLP_SLPF, NonlinearProgram.isFeasible_combine_iff, isFeasible_mcfHardProgram_iff,
    Network.isSLPF_Feasible_iff]
  constructor
  · rintro ⟨hmcf, _, hbal⟩
    exact ⟨hmcf, fun j k ↦ sub_nonneg.1 (hbal (Sum.inl (j, k))),
      fun j k ↦ sub_nonneg.1 (hbal (Sum.inr (j, k)))⟩
  · intro h
    exact ⟨h.1, isEmptyElim, fun p ↦ match p with
      | Sum.inl (j, k) => sub_nonneg.2 (h.2.1 j k)
      | Sum.inr (j, k) => sub_nonneg.2 (h.2.2 j k)⟩

/-- Fixed-point characterization of Algorithm 3 (`alg:SLP-y`): `y` is feasible for `SLP-F(y)` iff
`y` is feasible for `(F)`. -/
theorem isFFeasible_of_isSLPF_Feasible_self_iff (N : Network I L J K) (y : N.Arc → ℝ) :
    N.IsSLPF_Feasible y y ↔ N.IsFFeasible y := by
  constructor
  · intro h
    refine ⟨h.1, fun j k ↦ ?_, fun j k ↦ ?_⟩
    · have hsum : ∑ l : L, N.poolQuality y l k * N.flowLJ y l j =
          ∑ l : L, tauApprox N y y l j k :=
        sum_congr rfl fun l _ ↦ (tauApprox_self N h.1.nonneg l j k).symm
      rw [hsum]; exact h.2.1 j k
    · have hsum : ∑ l : L, N.poolQuality y l k * N.flowLJ y l j =
          ∑ l : L, tauApprox N y y l j k :=
        sum_congr rfl fun l _ ↦ (tauApprox_self N h.1.nonneg l j k).symm
      rw [hsum]; exact h.2.2 j k
  · intro h
    refine ⟨h.1, fun j k ↦ ?_, fun j k ↦ ?_⟩
    · have hsum : ∑ l : L, tauApprox N y y l j k =
          ∑ l : L, N.poolQuality y l k * N.flowLJ y l j :=
        sum_congr rfl fun l _ ↦ tauApprox_self N h.1.nonneg l j k
      rw [hsum]; exact h.2.1 j k
    · have hsum : ∑ l : L, tauApprox N y y l j k =
          ∑ l : L, N.poolQuality y l k * N.flowLJ y l j :=
        sum_congr rfl fun l _ ↦ tauApprox_self N h.1.nonneg l j k
      rw [hsum]; exact h.2.2 j k

/-- Fixed point of `SLP-F` yields a feasible solution of `(F)`. -/
theorem isFFeasible_of_isSLPF_Feasible_self (N : Network I L J K) {y : N.Arc → ℝ}
    (h : N.IsSLPF_Feasible y y) : N.IsFFeasible y :=
  (isFFeasible_of_isSLPF_Feasible_self_iff N y).1 h

/-- Soundness of Algorithm 3 stopping criterion (`alg:SLP-y`): if `ySeq (t + 1)` is feasible for
`SLP-F(ySeq t)` and `ySeq (t + 1) = ySeq t`, then `ySeq (t + 1)` is feasible for `(F)`. -/
theorem slpf_fixed_point_isFeasible (N : Network I L J K) (ySeq : ℕ → N.Arc → ℝ) (t : ℕ)
    (hstep : N.IsSLPF_Feasible (ySeq t) (ySeq (t + 1))) (hfix : ySeq (t + 1) = ySeq t) :
    N.IsFFeasible (ySeq (t + 1)) := by
  rw [hfix] at hstep ⊢
  exact isFFeasible_of_isSLPF_Feasible_self N hstep

end SLPFFeasibility

/-! ### 3. Main Theorem (`thm:relation-DR-SLPy`): Exact Equivalence of `(DR)` and `(SLP-F)` -/

section EquivalenceMain

variable {I L J K : Type*} [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq L] [DecidableEq J]

/-- **Main Theorem (`thm:relation-DR-SLPy`, `\eqref{eq:sigmatau}`)**: for all `yt, y : N.Arc → ℝ`,
the Distributed Recursion linearization `sigmaApprox N yt y l j k` coincides pointwise with the
first-order Taylor linearization `tauApprox N yt y l j k` of `q_{\ell k}(y) y_{\ell j}`.
(This holds for all real arc vectors `yt, y`, generalizing the paper's `y^t, y ≥ 0` hypothesis.)
-/
theorem sigmaApprox_eq_tauApprox (N : Network I L J K) (yt y : N.Arc → ℝ)
    (l : L) (j : J) (k : K) :
    sigmaApprox N yt y l j k = tauApprox N yt y l j k := by
  by_cases hp : 0 < N.poolOutflow yt l
  · rw [sigmaApprox_of_pos N hp, tauApprox_of_pos_eq_expanded N hp,
      flowLJ_mul_fderiv_poolQuality_eq N hp]
  · rw [sigmaApprox_of_not_pos N hp, tauApprox_of_not_pos N hp]

end EquivalenceMain

section EquivalenceLP

variable {I L J K : Type*} [Fintype I] [Fintype L] [Fintype J]
  [DecidableEq I] [DecidableEq L] [DecidableEq J]

/-- **Equivalence of `(DR(y^t))` and `(SLP-F(y^t))` subproblems (`thm:relation-DR-SLPy`)**:
the two LP subproblems have the exact same feasible set at every base point `yt : N.Arc → ℝ`. -/
theorem isDRFeasible_iff_isSLPF_Feasible (N : Network I L J K) (yt y : N.Arc → ℝ) :
    N.IsDRFeasible yt y ↔ N.IsSLPF_Feasible yt y := by
  simp [Network.isDRFeasible_iff, Network.isSLPF_Feasible_iff, sigmaApprox_eq_tauApprox]

/-- Exact equality of `Optimization.NonlinearProgram` representations of `(DR(y^t))` and
`(SLP-F(y^t))`. -/
theorem toNLP_DR_eq_toNLP_SLPF (N : Network I L J K) (yt : N.Arc → ℝ) :
    toNLP_DR N yt = toNLP_SLPF N yt := by
  ext p y
  · rfl
  · rfl
  · rcases p with c | (⟨j, k⟩ | ⟨j, k⟩)
    · rfl
    · simp only [toNLP_DR_ineqCon_inr_inl, toNLP_SLPF, NonlinearProgram.combine_ineqCon,
        Sum.elim_inr, Sum.elim_inl, sigmaApprox_eq_tauApprox]
    · simp only [toNLP_DR_ineqCon_inr_inr, toNLP_SLPF, NonlinearProgram.combine_ineqCon,
        Sum.elim_inr, sigmaApprox_eq_tauApprox]

/-- Equality of optimal objective values (`sSup`) between `(DR(y^t))` and `(SLP-F(y^t))`. -/
theorem sSup_dr_eq_sSup_slpf (N : Network I L J K) (yt : N.Arc → ℝ) :
    sSup {v | ∃ y, N.IsDRFeasible yt y ∧ N.objective y = v} =
      sSup {v | ∃ y, N.IsSLPF_Feasible yt y ∧ N.objective y = v} := by
  congr 1; ext v
  simp only [Set.mem_ofPred_eq, isDRFeasible_iff_isSLPF_Feasible]

/-- Stepwise optimality correspondence between Algorithm 2 (`alg:DR-pooling-P`) and Algorithm 3
(`alg:SLP-y`): a point `yNext` maximizes `DR(yt)` iff it maximizes `SLP-F(yt)`. -/
theorem alg2_iterate_iff_alg3_iterate (N : Network I L J K) (yt yNext : N.Arc → ℝ) :
    (N.IsDRFeasible yt yNext ∧ IsMaxOn N.objective {y | N.IsDRFeasible yt y} yNext) ↔
      (N.IsSLPF_Feasible yt yNext ∧ IsMaxOn N.objective {y | N.IsSLPF_Feasible yt y} yNext) := by
  have hset : {y | N.IsDRFeasible yt y} = {y | N.IsSLPF_Feasible yt y} := by
    ext y; exact isDRFeasible_iff_isSLPF_Feasible N yt y
  rw [hset, isDRFeasible_iff_isSLPF_Feasible]

/-- Trajectory correspondence between Algorithm 2 (`alg:DR-pooling-P`) and Algorithm 3
(`alg:SLP-y`) from any shared initial flow `y^0`: a sequence `ySeq : ℕ → N.Arc → ℝ` is a valid
optimal-iterate sequence of Algorithm 2 iff it is a valid optimal-iterate sequence of
Algorithm 3. -/
theorem alg2_trajectory_iff_alg3_trajectory (N : Network I L J K) (ySeq : ℕ → N.Arc → ℝ) :
    (∀ t : ℕ, N.IsDRFeasible (ySeq t) (ySeq (t + 1)) ∧
        IsMaxOn N.objective {y | N.IsDRFeasible (ySeq t) y} (ySeq (t + 1))) ↔
      (∀ t : ℕ, N.IsSLPF_Feasible (ySeq t) (ySeq (t + 1)) ∧
        IsMaxOn N.objective {y | N.IsSLPF_Feasible (ySeq t) y} (ySeq (t + 1))) :=
  forall_congr' fun t ↦ alg2_iterate_iff_alg3_iterate N (ySeq t) (ySeq (t + 1))

end EquivalenceLP

end Papers.arxiv_2411_09554
