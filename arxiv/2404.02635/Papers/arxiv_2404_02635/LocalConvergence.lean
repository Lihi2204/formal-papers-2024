module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simeon vom Dahl, Christian Kanzow, "An
   Inexact Regularized Proximal Newton Method without Line Search", arXiv:2404.02635,
   https://arxiv.org/abs/2404.02635. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02635.GlobalConvergence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Convex.Subdifferential
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Local Superlinear Convergence of Algorithm 1

Section 5 local superlinear convergence analysis of the inexact regularized proximal Newton method
without line search (IRPNM), following vom Dahl–Kanzow (`arXiv:2404.02635`).

## Main declarations

- `AssumptionLocal`: local accumulation-point, Hessian Lipschitz, and Hölderian error bound
  assumptions (`Assumption 2`).
- `localEps0`, `localGradLip`, `localHessLipConst`: localized neighborhood radius `ε₀`, local
  gradient Lipschitz bound `L_g ≥ 1`, and Hessian Lipschitz constant `L = ‖A‖³ L_ψ`.
- `AlgorithmRun.Follows.norm_proxRes_le_localGradLip`: local residual bound `‖r(x^k)‖ ≤
  (2 + L_g) dist(x^k, X*)`.
- `AlgorithmRun.Follows.norm_xHat_sub_exactSubproblemSol_le`: local subproblem inexactness estimate
  for `k ∈ \mathcal K` with `r(x^k) ≠ 0`.
- `AlgorithmRun.Follows.regLambda_le_of_mem_closedBall`: Weyl-perturbation bound
  `Λ_k ≤ a L_ψ ‖A‖ dist(x^k, X*)`.
- `lemma15Const`, `localEps1`, `AlgorithmRun.Follows.norm_d_le_lemma15Const`: local step-size
  bound `‖d^k‖ ≤ c dist(x^k, X*)` for `k ∈ \mathcal K` with `r(x^k) ≠ 0`.
- `localEps2`, `lemma16HatC`, `lemma16TildeC`, `AlgorithmRun.Follows.superlinear_one_step`:
  one-step superlinear decrease estimates for `‖r(\hat x^k)‖` and `dist(\hat x^k, X*)`.

The full-sequence local superlinear convergence theorem and its distance-rate corollary are
developed in `Papers.arxiv_2404_02635.LocalConvergenceRate`.

## Source correspondence

Compiled source `RegProxNewton_PP.tex` (`arXiv:2404.02635`):
- `Assumption 2`: `AssumptionLocal`.
- `\eqref{eq_locLip_hess_f}`, `\eqref{eq_LipContCorr_cvx}`, `\eqref{eq_LocLip}`,
  `\eqref{eq_Hess_loc_bd}`: `norm_hessFMat_sub_le_of_mem_closedBall`,
  `norm_gradF_sub_gradF_sub_hessFMat_le`, `norm_gradF_sub_le_localGradLip`,
  `norm_hessFMat_le_localGradLip`.
- `Lemma 12`: `AlgorithmRun.Follows.norm_proxRes_le_localGradLip`.
- `Lemma 13`:
  `AlgorithmRun.Follows.norm_xHat_sub_exactSubproblemSol_le`.
- `Lemma 14`: `AlgorithmRun.Follows.regLambda_le_of_mem_closedBall`.
- `Lemma 15`: `lemma15Const`, `localEps1`,
  `AlgorithmRun.Follows.norm_d_le_lemma15Const`.
- `Lemma 16`: `localEps2`, `lemma16HatC`, `lemma16TildeC`,
  `AlgorithmRun.Follows.superlinear_one_step`.

## Formalization Notes

When `k ∈ \mathcal K` reaches `r(x^k) = 0` at a point where `∇²f(x^k) + Λ_k Aᵀ A` is
singular, `μ_k = 0` and `Lemmas 13`, `15`, and `16` require `r(x^k) ≠ 0` (while `Lemma 12`
and `Lemma 14` remain valid unconditionally under `Assumption 2`). See
`README.md#formalization-notes`.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2404_02635

section LocalAssumptionsAndSetup

@[expose] public section

/-- Local superlinear convergence assumptions: strongly stationary accumulation point `x* ∈ X*` of
`{x^k}_{k ∈ \mathcal K}`, local Lipschitz continuity of `∇²ψ(A · - b)` on `B_ε(x*) ∩ dom φ`, and
local Hölderian error bound `β dist(x, X*) ≤ ‖r(x)‖^q` on `B_ε(x*) ∩ dom φ` with
`q > max {δ, 1 - δ}`. -/
structure AssumptionLocal {m n : ℕ} (P : CompositeProblem m n)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (p : AlgorithmParams) (run : AlgorithmRun m n)
    (xStar : EuclideanSpace ℝ (Fin n)) (eps lPsi beta q : ℝ) : Prop where
  /-- `x* ∈ X*` is a strongly stationary point. -/
  xStar_mem : xStar ∈ P.stronglyStationarySet
  /-- `x*` is an accumulation point of the subsequence `{x^k}_{k ∈ \mathcal K}`. -/
  clusterPt_xStar : MapClusterPt xStar (atTop ⊓ Filter.principal (KSet P p run)) run.x
  /-- Localization radius `ε > 0`. -/
  eps_pos : 0 < eps
  /-- Local Hessian Lipschitz constant `L_ψ > 0`. -/
  lPsi_pos : 0 < lPsi
  /-- Local Lipschitz continuity of `∇²ψ(A · - b)` on `B_ε(x*) ∩ dom φ`. -/
  hessPsi_lipschitz :
    ∀ x ∈ Metric.closedBall xStar eps ∩ P.domPhi,
      ∀ y ∈ Metric.closedBall xStar eps ∩ P.domPhi,
        ‖P.hessPsiMat (P.affineMap x) - P.hessPsiMat (P.affineMap y)‖ ≤
          lPsi * ‖P.affineMap x - P.affineMap y‖
  /-- Error bound modulus `β > 0`. -/
  beta_pos : 0 < beta
  /-- Hölder error bound exponent `q > max {δ, 1 - δ}`. -/
  max_delta_lt_q : max p.delta (1 - p.delta) < q
  /-- Local Hölderian error bound `β dist(x, X*) ≤ ‖r(x)‖^q` on `B_ε(x*) ∩ dom φ`. -/
  error_bound :
    ∀ x ∈ Metric.closedBall xStar eps ∩ P.domPhi,
      beta * Metric.infDist x P.stronglyStationarySet ≤ ‖P.proxRes x‖ ^ q

end

section SetupHelpers

variable {m n : ℕ} {P : CompositeProblem m n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {p : AlgorithmParams} {run : AlgorithmRun m n} {xStar : EuclideanSpace ℝ (Fin n)}
  {eps lPsi beta q : ℝ}

lemma AssumptionLocal.q_pos (hpar : p.Admissible)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) : 0 < q :=
  lt_of_lt_of_le hpar.delta_pos ((le_max_left _ _).trans hLoc.max_delta_lt_q.le)

lemma AssumptionLocal.delta_lt_q
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) : p.delta < q :=
  lt_of_le_of_lt (le_max_left _ _) hLoc.max_delta_lt_q

lemma AssumptionLocal.one_sub_delta_lt_q
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) : 1 - p.delta < q :=
  lt_of_le_of_lt (le_max_right _ _) hLoc.max_delta_lt_q

private lemma exists_localBall_contDiff (hAss : AssumptionGeneral P Ω)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) :
    ∃ r : ℝ, 0 < r ∧ r ≤ eps ∧
      ∃ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V ∧ Ω ⊆ V ∧
        Metric.closedBall xStar r ⊆ V ∧
        (∀ x ∈ V, P.f x = (P.fReal x : EReal)) ∧ ContDiffOn ℝ 2 P.fReal V := by
  obtain ⟨V, hVopen, hΩV, hVf, hVc2⟩ := hAss.exists_open_contDiff_f
  have hxStarV : xStar ∈ V := hΩV (hAss.domPhi_subset_omega hLoc.xStar_mem.1.1)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hVopen.mem_nhds hxStarV)
  refine ⟨min eps δ, lt_min hLoc.eps_pos hδ_pos, min_le_left _ _, V, hVopen, hΩV, ?_, hVf, hVc2⟩
  exact (Metric.closedBall_subset_closedBall (min_le_right _ _)).trans hball

/-- Localized radius `ε₀ ∈ (0, ε]` such that `B_{ε₀}(x*)` lies inside the open `C²` region of
`f`. -/
noncomputable def localEps0 (hAss : AssumptionGeneral P Ω)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) : ℝ :=
  (exists_localBall_contDiff hAss hLoc).choose

lemma localEps0_pos (hAss : AssumptionGeneral P Ω)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) :
    0 < localEps0 hAss hLoc :=
  (exists_localBall_contDiff hAss hLoc).choose_spec.1

lemma localEps0_le_eps (hAss : AssumptionGeneral P Ω)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) :
    localEps0 hAss hLoc ≤ eps :=
  (exists_localBall_contDiff hAss hLoc).choose_spec.2.1

private lemma exists_open_contDiff_localEps0 (hAss : AssumptionGeneral P Ω)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) :
    ∃ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V ∧ Ω ⊆ V ∧
      Metric.closedBall xStar (localEps0 hAss hLoc) ⊆ V ∧
      (∀ x ∈ V, P.f x = (P.fReal x : EReal)) ∧ ContDiffOn ℝ 2 P.fReal V :=
  (exists_localBall_contDiff hAss hLoc).choose_spec.2.2

private lemma contDiffOn_gradF_of_open {V : Set (EuclideanSpace ℝ (Fin n))}
    (hV : IsOpen V) (hf : ContDiffOn ℝ 2 P.fReal V) : ContDiffOn ℝ 1 P.gradF V := by
  have hcd1 : ContDiffOn ℝ 1 (fderiv ℝ P.fReal) V :=
    ((contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) hV).mp hf).2.2
  set e : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin n))).symm.toLinearIsometry.toContinuousLinearMap
  have hgrad_eq : EqOn P.gradF (fun z ↦ e (fderiv ℝ P.fReal z)) V := fun z _ ↦ by
    rw [P.gradF_def]
    exact (LinearIsometryEquiv.symm_apply_apply _ _).symm.trans
      (congrArg e (toDual_gradient (𝕜 := ℝ) (f := P.fReal) (x := z)))
  exact (e.contDiff.comp_contDiffOn hcd1).congr hgrad_eq

private lemma continuousOn_hessFMat_of_open {V : Set (EuclideanSpace ℝ (Fin n))}
    (hV : IsOpen V) (hf : ContDiffOn ℝ 2 P.fReal V) : ContinuousOn P.hessFMat V := by
  have hcd1 : ContDiffOn ℝ 1 P.gradF V := contDiffOn_gradF_of_open hV hf
  have hhess_cont : ContinuousOn (fderiv ℝ P.gradF) V :=
    ((contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hV).mp hcd1).2.2.continuousOn
  have hgf : P.gradF = gradient P.fReal := funext P.gradF_def
  have hfun : P.hessFMat =
      fun y ↦ (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (fderiv ℝ P.gradF y) := by
    ext y i j
    rw [P.hessFMat_def, Optimization.gradHessian_def, hgf]
  rw [hfun]
  exact Matrix.continuous_toEuclideanCLM_symm.comp_continuousOn hhess_cont

private lemma exists_localGradLip (hAss : AssumptionGeneral P Ω)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x ∈ Metric.closedBall xStar (localEps0 hAss hLoc), ‖P.hessFMat x‖ ≤ M := by
  obtain ⟨V, hVopen, _, hballV, _, hVc2⟩ := exists_open_contDiff_localEps0 hAss hLoc
  have hK : IsCompact (Metric.closedBall xStar (localEps0 hAss hLoc)) :=
    isCompact_closedBall xStar (localEps0 hAss hLoc)
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn
    ((continuousOn_hessFMat_of_open hVopen hVc2).mono hballV)
  exact ⟨max 1 M₀, le_max_left _ _, fun x hx ↦ (hM₀ x hx).trans (le_max_right _ _)⟩

/-- Local Lipschitz constant `L_g ≥ 1` for `∇f` and operator-norm upper bound for `∇²f` on
`B_{ε₀}(x*)`. -/
noncomputable def localGradLip (hAss : AssumptionGeneral P Ω)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) : ℝ :=
  (exists_localGradLip hAss hLoc).choose

lemma one_le_localGradLip (hAss : AssumptionGeneral P Ω)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) :
    1 ≤ localGradLip hAss hLoc :=
  (exists_localGradLip hAss hLoc).choose_spec.1

lemma localGradLip_pos (hAss : AssumptionGeneral P Ω)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) :
    0 < localGradLip hAss hLoc :=
  lt_of_lt_of_le zero_lt_one (one_le_localGradLip hAss hLoc)

/-- Local Hessian operator-norm bound `‖∇²f(x)‖ ≤ L_g` on `B_{ε₀}(x*)`. -/
theorem norm_hessFMat_le_localGradLip (hAss : AssumptionGeneral P Ω)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.closedBall xStar (localEps0 hAss hLoc)) :
    ‖P.hessFMat x‖ ≤ localGradLip hAss hLoc :=
  (exists_localGradLip hAss hLoc).choose_spec.2 x hx

/-- Local gradient Lipschitz bound `‖∇f(x) - ∇f(y)‖ ≤ L_g ‖x - y‖` on `B_{ε₀}(x*)`. -/
theorem norm_gradF_sub_le_localGradLip (hAss : AssumptionGeneral P Ω)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.closedBall xStar (localEps0 hAss hLoc))
    (hy : y ∈ Metric.closedBall xStar (localEps0 hAss hLoc)) :
    ‖P.gradF x - P.gradF y‖ ≤ localGradLip hAss hLoc * ‖x - y‖ := by
  obtain ⟨V, hVopen, _, hballV, _, hVc2⟩ := exists_open_contDiff_localEps0 hAss hLoc
  have hgrad_cd : ContDiffOn ℝ 1 P.gradF V := contDiffOn_gradF_of_open hVopen hVc2
  have hconv : Convex ℝ (Metric.closedBall xStar (localEps0 hAss hLoc)) := convex_closedBall _ _
  have hgf : P.gradF = gradient P.fReal := funext P.gradF_def
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ P.gradF (y + t • (x - y))
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt γ ((P.hessFMat (y + t • (x - y))).toEuclideanLin (x - y))
        (Set.Icc (0 : ℝ) 1) t := by
    intro t ht
    have hz : y + t • (x - y) ∈ Metric.closedBall xStar (localEps0 hAss hLoc) := by
      have hseg : y + t • (x - y) = (1 - t) • y + t • x := by module
      rw [hseg]
      exact hconv hy hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hcd_z : ContDiffAt ℝ 1 P.gradF (y + t • (x - y)) :=
      hgrad_cd.contDiffAt (hVopen.mem_nhds (hballV hz))
    have hfd : HasFDerivAt P.gradF
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (P.hessFMat (y + t • (x - y))))
        (y + t • (x - y)) := by
      rw [P.hessFMat_def, Matrix.toEuclideanCLM.apply_symm_apply, Optimization.gradHessian_def, hgf]
      exact (hcd_z.differentiableAt one_ne_zero).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ ↦ y + s • (x - y)) (x - y) t := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const (x - y)).const_add y
    exact (hfd.comp_hasDerivAt t hline).hasDerivWithinAt
  have hbd : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ‖(P.hessFMat (y + t • (x - y))).toEuclideanLin (x - y)‖ ≤
        localGradLip hAss hLoc * ‖x - y‖ := by
    intro t ht
    have hz : y + t • (x - y) ∈ Metric.closedBall xStar (localEps0 hAss hLoc) := by
      have hseg : y + t • (x - y) = (1 - t) • y + t • x := by module
      rw [hseg]
      exact hconv hy hx (sub_nonneg.mpr ht.2.le) ht.1 (sub_add_cancel 1 t)
    calc ‖(P.hessFMat (y + t • (x - y))).toEuclideanLin (x - y)‖
        = ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
            (P.hessFMat (y + t • (x - y))) (x - y)‖ := rfl
      _ ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (P.hessFMat (y + t • (x - y)))‖ *
            ‖x - y‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖P.hessFMat (y + t • (x - y))‖ * ‖x - y‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
      _ ≤ localGradLip hAss hLoc * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (norm_hessFMat_le_localGradLip hAss hLoc hz) (norm_nonneg _)
  simpa [γ] using norm_image_sub_le_of_norm_deriv_le_segment_01' hderiv hbd

/-- Hessian Lipschitz constant `L = ‖A‖³ L_ψ` on `B_{ε₀}(x*) ∩ dom φ`. -/
@[expose] noncomputable def localHessLipConst (P : CompositeProblem m n) (lPsi : ℝ) : ℝ :=
  ‖P.A‖ ^ 3 * lPsi

lemma localHessLipConst_def (P : CompositeProblem m n) (lPsi : ℝ) :
    localHessLipConst P lPsi = ‖P.A‖ ^ 3 * lPsi := rfl

lemma localHessLipConst_nonneg (P : CompositeProblem m n) {lPsi : ℝ} (hl : 0 ≤ lPsi) :
    0 ≤ localHessLipConst P lPsi :=
  mul_nonneg (pow_nonneg (norm_nonneg _) _) hl

/-- Local Hessian Lipschitz bound `‖∇²f(x) - ∇²f(y)‖ ≤ L ‖x - y‖` on `B_{ε₀}(x*) ∩ dom φ`. -/
theorem norm_hessFMat_sub_le_of_mem_closedBall (hAss : AssumptionGeneral P Ω)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q)
    {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.closedBall xStar (localEps0 hAss hLoc) ∩ P.domPhi)
    (hy : y ∈ Metric.closedBall xStar (localEps0 hAss hLoc) ∩ P.domPhi) :
    ‖P.hessFMat x - P.hessFMat y‖ ≤ localHessLipConst P lPsi * ‖x - y‖ := by
  have hxΩ : x ∈ Ω := hAss.domPhi_subset_omega hx.2
  have hyΩ : y ∈ Ω := hAss.domPhi_subset_omega hy.2
  have hx_eps : x ∈ Metric.closedBall xStar eps ∩ P.domPhi :=
    ⟨Metric.closedBall_subset_closedBall (localEps0_le_eps hAss hLoc) hx.1, hx.2⟩
  have hy_eps : y ∈ Metric.closedBall xStar eps ∩ P.domPhi :=
    ⟨Metric.closedBall_subset_closedBall (localEps0_le_eps hAss hLoc) hy.1, hy.2⟩
  rw [P.hessFMat_eq_transpose_mul_hessPsiMat_mul hAss hxΩ,
    P.hessFMat_eq_transpose_mul_hessPsiMat_mul hAss hyΩ]
  have hmat : P.Aᵀ * P.hessPsiMat (P.affineMap x) * P.A -
      P.Aᵀ * P.hessPsiMat (P.affineMap y) * P.A =
      P.Aᵀ * (P.hessPsiMat (P.affineMap x) - P.hessPsiMat (P.affineMap y)) * P.A := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]
  rw [hmat]
  have hAT : ‖P.Aᵀ‖ = ‖P.A‖ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.l2_opNorm_conjTranspose (A := P.A))
  have hpsi := hLoc.hessPsi_lipschitz x hx_eps y hy_eps
  have haff : ‖P.affineMap x - P.affineMap y‖ ≤ ‖P.A‖ * ‖x - y‖ := by
    rw [P.affineMap_def, P.affineMap_def,
      show (P.A.toEuclideanLin x - P.b) - (P.A.toEuclideanLin y - P.b) =
        P.A.toEuclideanLin (x - y) by rw [map_sub]; abel]
    exact P.A.l2_opNorm_mulVec (x - y)
  calc ‖P.Aᵀ * (P.hessPsiMat (P.affineMap x) - P.hessPsiMat (P.affineMap y)) * P.A‖
      ≤ ‖P.Aᵀ * (P.hessPsiMat (P.affineMap x) - P.hessPsiMat (P.affineMap y))‖ * ‖P.A‖ :=
          Matrix.l2_opNorm_mul _ _
    _ ≤ (‖P.Aᵀ‖ * ‖P.hessPsiMat (P.affineMap x) - P.hessPsiMat (P.affineMap y)‖) * ‖P.A‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ = ‖P.A‖ * ‖P.hessPsiMat (P.affineMap x) - P.hessPsiMat (P.affineMap y)‖ * ‖P.A‖ := by
          rw [hAT]
    _ ≤ ‖P.A‖ * (lPsi * ‖P.affineMap x - P.affineMap y‖) * ‖P.A‖ := by
          gcongr
    _ ≤ ‖P.A‖ * (lPsi * (‖P.A‖ * ‖x - y‖)) * ‖P.A‖ := by
          gcongr; exact hLoc.lPsi_pos.le
    _ = localHessLipConst P lPsi * ‖x - y‖ := by
          rw [localHessLipConst_def]; ring

/-- Quadratic Taylor remainder bound `‖∇f(x) - ∇f(y) - ∇²f(x)(x - y)‖ ≤ (L / 2) ‖x - y‖²` on
`B_{ε₀}(x*) ∩ dom φ`. -/
theorem norm_gradF_sub_gradF_sub_hessFMat_le (hAss : AssumptionGeneral P Ω)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q)
    {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.closedBall xStar (localEps0 hAss hLoc) ∩ P.domPhi)
    (hy : y ∈ Metric.closedBall xStar (localEps0 hAss hLoc) ∩ P.domPhi) :
    ‖P.gradF x - P.gradF y - (P.hessFMat x).toEuclideanLin (x - y)‖ ≤
      (localHessLipConst P lPsi / 2) * ‖x - y‖ ^ 2 := by
  obtain ⟨V, hVopen, _, hballV, _, hVc2⟩ := exists_open_contDiff_localEps0 hAss hLoc
  have hgrad_cd : ContDiffOn ℝ 1 P.gradF V := contDiffOn_gradF_of_open hVopen hVc2
  have hconv : Convex ℝ (Metric.closedBall xStar (localEps0 hAss hLoc) ∩ P.domPhi) :=
    (convex_closedBall _ _).inter (P.convex_domPhi hAss)
  have hgf : P.gradF = gradient P.fReal := funext P.gradF_def
  let r : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦
    P.gradF (x + t • (y - x)) - P.gradF x - t • ((P.hessFMat x).toEuclideanLin (y - x))
  let r' : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦
    (P.hessFMat (x + t • (y - x)) - P.hessFMat x).toEuclideanLin (y - x)
  have hr_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt r (r' t) t := by
    intro t ht
    have hz : x + t • (y - x) ∈ Metric.closedBall xStar (localEps0 hAss hLoc) ∩ P.domPhi := by
      have hseg : x + t • (y - x) = (1 - t) • x + t • y := by module
      rw [hseg]
      exact hconv hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hcd_z : ContDiffAt ℝ 1 P.gradF (x + t • (y - x)) :=
      hgrad_cd.contDiffAt (hVopen.mem_nhds (hballV hz.1))
    have hfd : HasFDerivAt P.gradF
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (P.hessFMat (x + t • (y - x))))
        (x + t • (y - x)) := by
      rw [P.hessFMat_def, Matrix.toEuclideanCLM.apply_symm_apply, Optimization.gradHessian_def, hgf]
      exact (hcd_z.differentiableAt one_ne_zero).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have h1 := (hfd.comp_hasDerivAt t hline).sub_const (P.gradF x)
    have h2 : HasDerivAt (fun s : ℝ ↦ s • ((P.hessFMat x).toEuclideanLin (y - x)))
        ((P.hessFMat x).toEuclideanLin (y - x)) t := by
      simpa only [id_eq, one_smul] using
        (hasDerivAt_id t).smul_const ((P.hessFMat x).toEuclideanLin (y - x))
    refine (h1.sub h2).congr_deriv ?_
    change Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (P.hessFMat (x + t • (y - x))) (y - x) -
      (P.hessFMat x).toEuclideanLin (y - x) = r' t
    rw [Matrix.toEuclideanCLM_apply, ← Matrix.toEuclideanCLM_apply, ← Matrix.toEuclideanCLM_apply,
      ← sub_apply, ← map_sub]
    rfl
  let B : ℝ → ℝ := fun t ↦ (localHessLipConst P lPsi / 2) * ‖y - x‖ ^ 2 * t ^ 2
  let B' : ℝ → ℝ := fun t ↦ localHessLipConst P lPsi * ‖y - x‖ ^ 2 * t
  have hB : ∀ t : ℝ, HasDerivAt B (B' t) t := fun t ↦ by
    have hsq : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    convert hsq.const_mul ((localHessLipConst P lPsi / 2) * ‖y - x‖ ^ 2) using 1
    simp only [B']; ring
  have hbd : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖r' t‖ ≤ B' t := by
    intro t ht
    have hz : x + t • (y - x) ∈ Metric.closedBall xStar (localEps0 hAss hLoc) ∩ P.domPhi := by
      have hseg : x + t • (y - x) = (1 - t) • x + t • y := by module
      rw [hseg]
      exact hconv hx hy (sub_nonneg.mpr ht.2.le) ht.1 (sub_add_cancel 1 t)
    have hL := norm_hessFMat_sub_le_of_mem_closedBall hAss hLoc hz hx
    have hdiff_pt : (x + t • (y - x)) - x = t • (y - x) := by abel
    rw [hdiff_pt, norm_smul, Real.norm_of_nonneg ht.1] at hL
    calc ‖r' t‖
        = ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
            (P.hessFMat (x + t • (y - x)) - P.hessFMat x) (y - x)‖ := rfl
      _ ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
            (P.hessFMat (x + t • (y - x)) - P.hessFMat x)‖ * ‖y - x‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖P.hessFMat (x + t • (y - x)) - P.hessFMat x‖ * ‖y - x‖ := by
          rw [Matrix.l2_opNorm_toEuclideanCLM]
      _ ≤ (localHessLipConst P lPsi * (t * ‖y - x‖)) * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right hL (norm_nonneg _)
      _ = B' t := by simp only [B']; ring
  have hres := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hr_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hr_deriv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [r, B]) hB hbd (Set.right_mem_Icc.mpr zero_le_one)
  have hr1 : ‖r 1‖ = ‖P.gradF x - P.gradF y - (P.hessFMat x).toEuclideanLin (x - y)‖ := by
    have heq : r 1 = -(P.gradF x - P.gradF y - (P.hessFMat x).toEuclideanLin (x - y)) := by
      simp only [r, one_smul, add_sub_cancel]
      rw [show x - y = -(y - x) by abel, map_neg]
      abel
    rw [heq, norm_neg]
  rw [hr1] at hres
  simpa [B, norm_sub_rev y x] using hres

end SetupHelpers

end LocalAssumptionsAndSetup

section LocalConvergenceLemmas

variable {m n : ℕ} {P : CompositeProblem m n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {p : AlgorithmParams} {run : AlgorithmRun m n} {xStar : EuclideanSpace ℝ (Fin n)}
  {eps lPsi beta q : ℝ}

namespace AlgorithmRun.Follows

private lemma nearest_stronglyStationary_mem (hAss : AssumptionGeneral P Ω)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃ y ∈ P.stronglyStationarySet, dist x y = Metric.infDist x P.stronglyStationarySet := by
  obtain ⟨y, hy⟩ := VariationalAnalysis.nonempty_nearestPts_of_isClosed ⟨xStar, hLoc.xStar_mem⟩
    (P.isClosed_stronglyStationarySet hAss) x
  exact ⟨y, VariationalAnalysis.mem_nearestPts_iff_dist_eq_infDist.mp hy⟩

private lemma nearest_stronglyStationary_closedBall (hAss : AssumptionGeneral P Ω)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q)
    {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.closedBall xStar (localEps0 hAss hLoc / 2))
    (hyS : y ∈ P.stronglyStationarySet)
    (hydist : dist x y = Metric.infDist x P.stronglyStationarySet) :
    y ∈ Metric.closedBall xStar (localEps0 hAss hLoc) ∩ P.domPhi := by
  refine ⟨Metric.mem_closedBall.mpr ?_, hyS.1.1⟩
  have hinf : Metric.infDist x P.stronglyStationarySet ≤ dist x xStar :=
    Metric.infDist_le_dist_of_mem hLoc.xStar_mem
  have hx_dist : dist x xStar ≤ localEps0 hAss hLoc / 2 := Metric.mem_closedBall.mp hx
  calc dist y xStar ≤ dist y x + dist x xStar := dist_triangle y x xStar
    _ = dist x y + dist x xStar := by rw [dist_comm]
    _ ≤ dist x xStar + dist x xStar := by linarith [hydist ▸ hinf]
    _ ≤ localEps0 hAss hLoc := by linarith [hx_dist]

private lemma norm_proxRes_le_localGradLip_of_mem (hAss : AssumptionGeneral P Ω)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.closedBall xStar (localEps0 hAss hLoc / 2)) :
    ‖P.proxRes x‖ ≤ (2 + localGradLip hAss hLoc) * Metric.infDist x P.stronglyStationarySet := by
  obtain ⟨y, hyS, hydist⟩ := nearest_stronglyStationary_mem hAss hLoc x
  have hy_ball : y ∈ Metric.closedBall xStar (localEps0 hAss hLoc) :=
    (nearest_stronglyStationary_closedBall hAss hLoc hx hyS hydist).1
  have hx_ball : x ∈ Metric.closedBall xStar (localEps0 hAss hLoc) :=
    Metric.closedBall_subset_closedBall (by linarith [localEps0_pos hAss hLoc]) hx
  have hry : P.proxRes y = 0 := (P.isStationary_iff_proxRes_eq_zero hAss).mp hyS.1
  have hprox_lip : ‖P.prox (x - P.gradF x) - P.prox (y - P.gradF y)‖ ≤
      ‖(x - P.gradF x) - (y - P.gradF y)‖ := by
    simpa [dist_eq_norm] using
      (P.lipschitzWith_one_prox hAss).dist_le_mul (x - P.gradF x) (y - P.gradF y)
  have hgrad := norm_gradF_sub_le_localGradLip hAss hLoc hx_ball hy_ball
  have hxy_dist : ‖x - y‖ = Metric.infDist x P.stronglyStationarySet := by
    rw [← dist_eq_norm, hydist]
  calc ‖P.proxRes x‖
      = ‖P.proxRes x - P.proxRes y‖ := by rw [hry, sub_zero]
    _ = ‖(x - y) - (P.prox (x - P.gradF x) - P.prox (y - P.gradF y))‖ := by
        rw [P.proxRes_def, P.proxRes_def]
        congr 1; abel
    _ ≤ ‖x - y‖ + ‖P.prox (x - P.gradF x) - P.prox (y - P.gradF y)‖ := norm_sub_le _ _
    _ ≤ ‖x - y‖ + ‖(x - P.gradF x) - (y - P.gradF y)‖ := add_le_add le_rfl hprox_lip
    _ ≤ ‖x - y‖ + (‖x - y‖ + ‖P.gradF x - P.gradF y‖) := by
        gcongr
        rw [show (x - P.gradF x) - (y - P.gradF y) = (x - y) - (P.gradF x - P.gradF y) by abel]
        exact norm_sub_le _ _
    _ ≤ ‖x - y‖ + (‖x - y‖ + localGradLip hAss hLoc * ‖x - y‖) := by gcongr
    _ = (2 + localGradLip hAss hLoc) * Metric.infDist x P.stronglyStationarySet := by
        rw [hxy_dist]; ring

private lemma mem_KSet_helper (hpar : p.Admissible) (hrun : run.Follows P p)
    {k : ℕ} (hk : k ∈ KSet P p run) (hr : P.proxRes (run.x k) ≠ 0) :
    (∀ j ≤ k, P.proxRes (run.x j) ≠ 0) ∧ 0 < run.rBar k ∧ 0 < run.mu k ∧
      run.rBar k = ‖P.proxRes (run.x k)‖ ∧ run.nu k ≤ p.nuBar ∧
      run.mu k ≤ p.nuBar * ‖P.proxRes (run.x k)‖ ^ p.delta ∧
      run.mu k = run.nu k * ‖P.proxRes (run.x k)‖ ^ p.delta := by
  have hne : ∀ j ≤ k, P.proxRes (run.x j) ≠ 0 := by
    intro j hj hj0
    cases k with
    | zero => exact hr (Nat.le_zero.mp hj ▸ hj0)
    | succ m =>
      have hrBar_j : run.rBar j = 0 := hrun.rBar_eq_zero_of_proxRes_eq_zero hpar hj0
      have hrBar_s : run.rBar (m + 1) = 0 := le_antisymm
        ((hrun.rBar_antitone hpar hj).trans_eq hrBar_j) (hrun.rBar_nonneg (m + 1))
      have hprop := hrun.mem_KSet_props hpar hk (Nat.succ_pos m)
      rw [hprop.2.1] at hrBar_s
      exact hr (norm_eq_zero.mp hrBar_s)
  have hrBar_pos : 0 < run.rBar k := hrun.rBar_pos_of_forall_ne_zero k hne
  have hmu_pos : 0 < run.mu k := hrun.mu_pos_of_forall_ne_zero hpar k hne
  have hrBar_eq : run.rBar k = ‖P.proxRes (run.x k)‖ := by
    cases k with
    | zero => exact hrun.rBar0_eq
    | succ m => exact (hrun.mem_KSet_props hpar hk (Nat.succ_pos m)).2.1
  have hnu_le : run.nu k ≤ p.nuBar := by
    cases k with
    | zero => rw [hrun.nu0_eq]; exact hpar.nu0_le_nuBar
    | succ m =>
      exact ((hrun.mem_KSet_props hpar hk (Nat.succ_pos m)).2.2.2
        fun j hj ↦ hne j hj.le).2
  have hmu_eq : run.mu k = run.nu k * ‖P.proxRes (run.x k)‖ ^ p.delta := by
    rw [hrun.mu_eq, hrBar_eq]
  have hmu_le : run.mu k ≤ p.nuBar * ‖P.proxRes (run.x k)‖ ^ p.delta := by
    rw [hmu_eq]
    exact mul_le_mul_of_nonneg_right hnu_le (Real.rpow_nonneg (norm_nonneg _) _)
  exact ⟨hne, hrBar_pos, hmu_pos, hrBar_eq, hnu_le, hmu_le, hmu_eq⟩

/-- Local residual upper bound `‖r(x^k)‖ ≤ (2 + L_g) dist(x^k, X*)` whenever
`x^k ∈ B_{ε₀/2}(x*)`. -/
theorem norm_proxRes_le_localGradLip (hAss : AssumptionGeneral P Ω)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) {k : ℕ}
    (hk : run.x k ∈ Metric.closedBall xStar (localEps0 hAss hLoc / 2)) :
    ‖P.proxRes (run.x k)‖ ≤
      (2 + localGradLip hAss hLoc) * Metric.infDist (run.x k) P.stronglyStationarySet :=
  norm_proxRes_le_localGradLip_of_mem hAss hLoc hk

/-- Subproblem inexactness deviation bound
`‖\hat x^k - \overline x^k‖ ≤ ν_min⁻¹ θ (1 + ‖G_k‖) ‖r(x^k)‖^{1 + τ - δ}` for `k ∈ \mathcal K`
with `r(x^k) ≠ 0`. -/
theorem norm_xHat_sub_exactSubproblemSol_le (hAss : AssumptionGeneral P Ω)
    (hpar : p.Admissible) (hrun : run.Follows P p) {k : ℕ}
    (hk : k ∈ KSet P p run) (hr : P.proxRes (run.x k) ≠ 0) :
    ‖run.xHat k - P.exactSubproblemSol p.a (run.mu k) (run.x k)‖ ≤
      p.nuMin⁻¹ * p.theta * (1 + ‖P.regG p.a (run.mu k) (run.x k)‖) *
        ‖P.proxRes (run.x k)‖ ^ (1 + p.tau - p.delta) := by
  obtain ⟨_, _, hmu_pos, _, _, _, hmu_eq⟩ := mem_KSet_helper hpar hrun hk hr
  set x : EuclideanSpace ℝ (Fin n) := run.x k
  set xHat : EuclideanSpace ℝ (Fin n) := run.xHat k
  set xBar : EuclideanSpace ℝ (Fin n) := P.exactSubproblemSol p.a (run.mu k) x
  set G : Matrix (Fin n) (Fin n) ℝ := P.regG p.a (run.mu k) x
  set R : EuclideanSpace ℝ (Fin n) := P.subproblemRes p.a (run.mu k) x xHat
  have hxΩ : x ∈ Ω := hrun.x_mem_omega hAss k
  have hp_R : xHat - R = P.prox (xHat - P.gradF x - G.toEuclideanLin (xHat - x)) := by
    dsimp only [R, G]; rw [P.subproblemRes_def]; abel
  have hsub_R : R - P.gradF x - G.toEuclideanLin (xHat - x) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) P.φ (xHat - R) := by
    have h := (P.eq_prox_iff_mem_subdifferential hAss).mp hp_R
    rwa [show (xHat - P.gradF x - G.toEuclideanLin (xHat - x)) - (xHat - R) =
      R - P.gradF x - G.toEuclideanLin (xHat - x) by abel] at h
  have hsub_xBar : -P.gradF x - G.toEuclideanLin (xBar - x) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) P.φ xBar :=
    P.exactSubproblemSol_fermat hAss hpar.one_le_a hmu_pos hxΩ
  have hmono := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ _) hsub_xBar hsub_R
  rw [innerₗ_apply_apply, innerₗ_apply_apply] at hmono
  have hdiff_pts : (xHat - R) - xBar = (xHat - xBar) - R := by abel
  have hdiff_sub : (R - P.gradF x - G.toEuclideanLin (xHat - x)) -
      (-P.gradF x - G.toEuclideanLin (xBar - x)) = R - G.toEuclideanLin (xHat - xBar) := by
    rw [show xHat - x = (xHat - xBar) + (xBar - x) by abel, map_add]
    abel
  have hinner_mono : 0 ≤ ⟪R - G.toEuclideanLin (xHat - xBar), (xHat - xBar) - R⟫_ℝ := by
    have hsub := sub_nonneg.mpr hmono
    rw [hdiff_pts, ← inner_sub_right, hdiff_sub, real_inner_comm] at hsub
    exact hsub
  have hid : ⟪R - G.toEuclideanLin (xHat - xBar), (xHat - xBar) - R⟫_ℝ =
      ⟪R, (xHat - xBar) + G.toEuclideanLin (xHat - xBar)⟫_ℝ -
        ‖R‖ ^ 2 - ⟪xHat - xBar, G.toEuclideanLin (xHat - xBar)⟫_ℝ := by
    have h1 : ⟪R - G.toEuclideanLin (xHat - xBar), (xHat - xBar) - R⟫_ℝ =
        ⟪R, (xHat - xBar) - R⟫_ℝ - ⟪G.toEuclideanLin (xHat - xBar), (xHat - xBar) - R⟫_ℝ :=
      inner_sub_left _ _ _
    have h2 : ⟪R, (xHat - xBar) - R⟫_ℝ = ⟪R, xHat - xBar⟫_ℝ - ‖R‖ ^ 2 := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
    have h3 : ⟪G.toEuclideanLin (xHat - xBar), (xHat - xBar) - R⟫_ℝ =
        ⟪xHat - xBar, G.toEuclideanLin (xHat - xBar)⟫_ℝ -
          ⟪R, G.toEuclideanLin (xHat - xBar)⟫_ℝ := by
      rw [inner_sub_right, real_inner_comm (G.toEuclideanLin (xHat - xBar)) (xHat - xBar),
        real_inner_comm (G.toEuclideanLin (xHat - xBar)) R]
    have h4 : ⟪R, (xHat - xBar) + G.toEuclideanLin (xHat - xBar)⟫_ℝ =
        ⟪R, xHat - xBar⟫_ℝ + ⟪R, G.toEuclideanLin (xHat - xBar)⟫_ℝ := inner_add_right _ _ _
    linarith
  have hG_lb : run.mu k * ‖xHat - xBar‖ ^ 2 ≤
      ⟪xHat - xBar, G.toEuclideanLin (xHat - xBar)⟫_ℝ :=
    P.mul_norm_sq_le_inner_toEuclideanLin_regG hAss hpar.one_le_a (run.mu k) hxΩ (xHat - xBar)
  have hG_op : ‖(xHat - xBar) + G.toEuclideanLin (xHat - xBar)‖ ≤
      (1 + ‖G‖) * ‖xHat - xBar‖ := by
    have hop : ‖G.toEuclideanLin (xHat - xBar)‖ ≤ ‖G‖ * ‖xHat - xBar‖ := by
      rw [← Matrix.toEuclideanCLM_apply, ← Matrix.l2_opNorm_toEuclideanCLM G]
      exact (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) G).le_opNorm (xHat - xBar)
    calc ‖(xHat - xBar) + G.toEuclideanLin (xHat - xBar)‖
        ≤ ‖xHat - xBar‖ + ‖G.toEuclideanLin (xHat - xBar)‖ := norm_add_le _ _
      _ ≤ ‖xHat - xBar‖ + ‖G‖ * ‖xHat - xBar‖ := by linarith
      _ = (1 + ‖G‖) * ‖xHat - xBar‖ := by ring
  have hmu_sq : run.mu k * ‖xHat - xBar‖ ^ 2 ≤ ‖R‖ * ((1 + ‖G‖) * ‖xHat - xBar‖) := by
    have hcs : ⟪R, (xHat - xBar) + G.toEuclideanLin (xHat - xBar)⟫_ℝ ≤
        ‖R‖ * ((1 + ‖G‖) * ‖xHat - xBar‖) :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hG_op (norm_nonneg _))
    linarith [hinner_mono, hid, hG_lb, hcs, sq_nonneg ‖R‖]
  have hr_pos : 0 < ‖P.proxRes x‖ := norm_pos_iff.mpr hr
  have hR_le : ‖R‖ ≤ p.theta * ‖P.proxRes x‖ ^ (1 + p.tau) :=
    (hrun.inexact_step k).1.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hpar.theta_pos.le)
  have hnu_inv : (run.nu k)⁻¹ ≤ p.nuMin⁻¹ :=
    (inv_le_inv₀ (hrun.nu_pos hpar k) hpar.nuMin_pos).mpr (hrun.nuMin_le_nu hpar k)
  have hnuMin := hpar.nuMin_pos
  have htheta := hpar.theta_pos
  by_cases hzero : ‖xHat - xBar‖ = 0
  · rw [hzero]
    positivity
  · have hpos : 0 < ‖xHat - xBar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    have hdiv : run.mu k * ‖xHat - xBar‖ ≤ ‖R‖ * (1 + ‖G‖) := by
      nlinarith [sq_pos_of_pos hpos]
    have hpow : ‖P.proxRes x‖ ^ (1 + p.tau) / ‖P.proxRes x‖ ^ p.delta =
        ‖P.proxRes x‖ ^ (1 + p.tau - p.delta) :=
      (Real.rpow_sub hr_pos (1 + p.tau) p.delta).symm
    calc ‖xHat - xBar‖
        ≤ (‖R‖ * (1 + ‖G‖)) / run.mu k := (le_div_iff₀ hmu_pos).mpr (by linarith)
      _ ≤ (p.theta * ‖P.proxRes x‖ ^ (1 + p.tau) * (1 + ‖G‖)) / run.mu k := by
          gcongr
      _ = (run.nu k)⁻¹ * p.theta * (1 + ‖G‖) *
            (‖P.proxRes x‖ ^ (1 + p.tau) / ‖P.proxRes x‖ ^ p.delta) := by
          rw [hmu_eq]
          ring
      _ ≤ p.nuMin⁻¹ * p.theta * (1 + ‖G‖) * ‖P.proxRes x‖ ^ (1 + p.tau - p.delta) := by
          rw [hpow]
          have h0 : 0 ≤ p.theta * (1 + ‖G‖) * ‖P.proxRes x‖ ^ (1 + p.tau - p.delta) := by
            positivity
          calc (run.nu k)⁻¹ * p.theta * (1 + ‖G‖) * ‖P.proxRes x‖ ^ (1 + p.tau - p.delta)
              = (run.nu k)⁻¹ * (p.theta * (1 + ‖G‖) * ‖P.proxRes x‖ ^ (1 + p.tau - p.delta)) := by
                  ring
            _ ≤ p.nuMin⁻¹ * (p.theta * (1 + ‖G‖) * ‖P.proxRes x‖ ^ (1 + p.tau - p.delta)) :=
                  mul_le_mul_of_nonneg_right hnu_inv h0
            _ = p.nuMin⁻¹ * p.theta * (1 + ‖G‖) * ‖P.proxRes x‖ ^ (1 + p.tau - p.delta) := by
                  ring

/-- Weyl eigenvalue perturbation bound `Λ_k ≤ a L_ψ ‖A‖ dist(x^k, X*)` whenever
`x^k ∈ B_{ε₀/2}(x*)`. -/
theorem regLambda_le_of_mem_closedBall (hAss : AssumptionGeneral P Ω)
    (hpar : p.Admissible) (hrun : run.Follows P p)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) {k : ℕ}
    (hk : run.x k ∈ Metric.closedBall xStar (localEps0 hAss hLoc / 2)) :
    P.regLambda p.a (run.x k) ≤
      p.a * lPsi * ‖P.A‖ * Metric.infDist (run.x k) P.stronglyStationarySet := by
  have ha0 : 0 ≤ p.a := zero_le_one.trans hpar.one_le_a
  by_cases hm : m = 0
  · subst hm
    have hzero : P.regLambda p.a (run.x k) = 0 := by
      rw [CompositeProblem.regLambda_def, Matrix.minEigenvalue_def]
      have he : IsEmpty {v : Fin 0 → ℝ // v ⬝ᵥ v = 1} := ⟨fun ⟨v, hv⟩ ↦ by simp at hv⟩
      have hr : Set.range (fun v : {v : Fin 0 → ℝ // v ⬝ᵥ v = 1} ↦
          v.1 ⬝ᵥ (P.hessPsiMat (P.affineMap (run.x k)) *ᵥ v.1)) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨v, _⟩ ↦ he.false v
      rw [hr, Real.sInf_empty]
      simp
    rw [hzero]
    have hinf := Metric.infDist_nonneg (x := run.x k) (s := P.stronglyStationarySet)
    exact mul_nonneg (mul_nonneg (mul_nonneg ha0 hLoc.lPsi_pos.le) (norm_nonneg _)) hinf
  · have : NeZero m := ⟨hm⟩
    set M_k := P.hessPsiMat (P.affineMap (run.x k))
    rcases le_or_gt 0 (Matrix.minEigenvalue M_k) with hnn | hneg
    · rw [P.regLambda_def, max_eq_left (neg_nonpos.mpr hnn), mul_zero]
      have hinf := Metric.infDist_nonneg (x := run.x k) (s := P.stronglyStationarySet)
      exact mul_nonneg (mul_nonneg (mul_nonneg ha0 hLoc.lPsi_pos.le) (norm_nonneg _)) hinf
    · obtain ⟨y, hyS, hydist⟩ := nearest_stronglyStationary_mem hAss hLoc (run.x k)
      obtain ⟨hy_ball, hy_dom⟩ := nearest_stronglyStationary_closedBall hAss hLoc hk hyS hydist
      have hy_eps : y ∈ Metric.closedBall xStar eps ∩ P.domPhi :=
        ⟨Metric.closedBall_subset_closedBall (localEps0_le_eps hAss hLoc) hy_ball, hy_dom⟩
      have hx_eps : run.x k ∈ Metric.closedBall xStar eps ∩ P.domPhi :=
        ⟨Metric.closedBall_subset_closedBall
          (by linarith [localEps0_pos hAss hLoc, localEps0_le_eps hAss hLoc]) hk,
          hrun.x_mem_domPhi hAss k⟩
      set M_y := P.hessPsiMat (P.affineMap y)
      have hMk_herm : M_k.IsHermitian :=
        Matrix.isHermitian_iff_isSymm.mpr
          (P.isSymm_hessPsiMat_of_mem_omega hAss (hrun.x_mem_omega hAss k))
      have hMy_herm : M_y.IsHermitian :=
        Matrix.isHermitian_iff_isSymm.mpr
          (P.isSymm_hessPsiMat_of_mem_omega hAss (hAss.domPhi_subset_omega hy_dom))
      have hMy_eig : 0 ≤ Matrix.minEigenvalue M_y :=
        (Matrix.minEigenvalue_nonneg_iff_posSemidef
          (Matrix.isHermitian_iff_isSymm.mp hMy_herm)).mpr hyS.2
      have hweyl : -Matrix.minEigenvalue M_k ≤ ‖M_y - M_k‖ := by
        calc -Matrix.minEigenvalue M_k
            ≤ Matrix.minEigenvalue M_y - Matrix.minEigenvalue M_k := by linarith
          _ ≤ |Matrix.minEigenvalue M_y - Matrix.minEigenvalue M_k| := le_abs_self _
          _ = |hMy_herm.minEigenvalue - hMk_herm.minEigenvalue| := by
              rw [Matrix.minEigenvalue_eq_isHermitian_minEigenvalue hMy_herm,
                Matrix.minEigenvalue_eq_isHermitian_minEigenvalue hMk_herm]
          _ ≤ ‖M_y - M_k‖ := hMy_herm.abs_minEigenvalue_sub_le_l2_opNorm hMk_herm
      have haff : ‖P.affineMap y - P.affineMap (run.x k)‖ ≤
          ‖P.A‖ * Metric.infDist (run.x k) P.stronglyStationarySet := by
        rw [P.affineMap_def, P.affineMap_def,
          show (P.A.toEuclideanLin y - P.b) - (P.A.toEuclideanLin (run.x k) - P.b) =
            P.A.toEuclideanLin (y - run.x k) by rw [map_sub]; abel]
        calc ‖P.A.toEuclideanLin (y - run.x k)‖
            ≤ ‖P.A‖ * ‖y - run.x k‖ := P.A.l2_opNorm_mulVec (y - run.x k)
          _ = ‖P.A‖ * Metric.infDist (run.x k) P.stronglyStationarySet := by
              rw [norm_sub_rev, ← dist_eq_norm, hydist]
      have hlip : ‖M_y - M_k‖ ≤ lPsi * (‖P.A‖ * Metric.infDist (run.x k) P.stronglyStationarySet) :=
        (hLoc.hessPsi_lipschitz y hy_eps (run.x k) hx_eps).trans
          (mul_le_mul_of_nonneg_left haff hLoc.lPsi_pos.le)
      rw [P.regLambda_def, max_eq_right (neg_pos.mpr hneg).le]
      calc p.a * (-Matrix.minEigenvalue M_k)
          ≤ p.a * ‖M_y - M_k‖ := mul_le_mul_of_nonneg_left hweyl ha0
        _ ≤ p.a * (lPsi * (‖P.A‖ * Metric.infDist (run.x k) P.stronglyStationarySet)) :=
            mul_le_mul_of_nonneg_left hlip ha0
        _ = p.a * lPsi * ‖P.A‖ * Metric.infDist (run.x k) P.stronglyStationarySet := by ring

end AlgorithmRun.Follows

/-- Local linear step-to-distance ratio constant `c ≥ 2` bounding `‖d^k‖` by `c dist(x^k, X*)`. -/
noncomputable def lemma15Const (hAss : AssumptionGeneral P Ω)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) : ℝ :=
  let lg := localGradLip hAss hLoc
  let l := localHessLipConst P lPsi
  p.nuMin⁻¹ * p.theta * (2 + lg) ^ (1 + p.tau - p.delta) *
      (1 + lg + p.a * l + p.nuBar * (2 + lg) ^ p.delta) +
    (l + 2 * p.a * l) / (2 * p.nuMin * beta) + 2

lemma lemma15Const_def (hAss : AssumptionGeneral P Ω)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) :
    lemma15Const hAss hLoc =
      p.nuMin⁻¹ * p.theta * (2 + localGradLip hAss hLoc) ^ (1 + p.tau - p.delta) *
          (1 + localGradLip hAss hLoc + p.a * localHessLipConst P lPsi +
            p.nuBar * (2 + localGradLip hAss hLoc) ^ p.delta) +
        (localHessLipConst P lPsi + 2 * p.a * localHessLipConst P lPsi) /
          (2 * p.nuMin * beta) + 2 := by
  rw [lemma15Const]

lemma two_le_lemma15Const (hpar : p.Admissible) (hAss : AssumptionGeneral P Ω)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) :
    2 ≤ lemma15Const hAss hLoc := by
  rw [lemma15Const_def]
  have hnuMin := hpar.nuMin_pos
  have htheta := hpar.theta_pos
  have ha : 0 ≤ p.a := zero_le_one.trans hpar.one_le_a
  have hnuBar : 0 < p.nuBar :=
    hpar.nuMin_pos.trans_le (hpar.nuMin_le_nu0.trans hpar.nu0_le_nuBar)
  have hlg : 0 < localGradLip hAss hLoc := localGradLip_pos hAss hLoc
  have hl : 0 ≤ localHessLipConst P lPsi := localHessLipConst_nonneg P hLoc.lPsi_pos.le
  have hbeta := hLoc.beta_pos
  have h1 : 0 ≤ p.nuMin⁻¹ * p.theta * (2 + localGradLip hAss hLoc) ^ (1 + p.tau - p.delta) *
      (1 + localGradLip hAss hLoc + p.a * localHessLipConst P lPsi +
        p.nuBar * (2 + localGradLip hAss hLoc) ^ p.delta) := by positivity
  have h2 : 0 ≤ (localHessLipConst P lPsi + 2 * p.a * localHessLipConst P lPsi) /
      (2 * p.nuMin * beta) := by positivity
  linarith

lemma lemma15Const_pos (hpar : p.Admissible) (hAss : AssumptionGeneral P Ω)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) :
    0 < lemma15Const hAss hLoc :=
  lt_of_lt_of_le two_pos (two_le_lemma15Const hpar hAss hLoc)

/-- Local neighborhood radius `ε₁ = min {1 / (2 + L_g), ε₀ / 2}` where `‖r(x^k)‖ ≤ 1` and
`‖d^k‖ ≤ c dist(x^k, X*)`. -/
noncomputable def localEps1 (hAss : AssumptionGeneral P Ω)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) : ℝ :=
  min (1 / (2 + localGradLip hAss hLoc)) (localEps0 hAss hLoc / 2)

lemma localEps1_def (hAss : AssumptionGeneral P Ω)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) :
    localEps1 hAss hLoc = min (1 / (2 + localGradLip hAss hLoc)) (localEps0 hAss hLoc / 2) := by
  rw [localEps1]

lemma localEps1_pos (hAss : AssumptionGeneral P Ω)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) :
    0 < localEps1 hAss hLoc := by
  rw [localEps1_def]
  have hlg := localGradLip_pos hAss hLoc
  have heps := localEps0_pos hAss hLoc
  positivity

lemma localEps1_le_inv (hAss : AssumptionGeneral P Ω)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) :
    localEps1 hAss hLoc ≤ 1 / (2 + localGradLip hAss hLoc) := by
  rw [localEps1_def]; exact min_le_left _ _

lemma localEps1_le_half_eps0 (hAss : AssumptionGeneral P Ω)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) :
    localEps1 hAss hLoc ≤ localEps0 hAss hLoc / 2 := by
  rw [localEps1_def]; exact min_le_right _ _

lemma localEps1_lt_one (hAss : AssumptionGeneral P Ω)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) :
    localEps1 hAss hLoc < 1 := by
  have hlg := one_le_localGradLip hAss hLoc
  have h1 : 1 / (2 + localGradLip hAss hLoc) ≤ (1 / 3 : ℝ) := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  exact (localEps1_le_inv hAss hLoc).trans_lt (h1.trans_lt (by norm_num))

private lemma l2_opNorm_transpose_mul_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖Aᵀ * A‖ = ‖A‖ ^ 2 := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, sq] using
    Matrix.l2_opNorm_conjTranspose_mul_self A

namespace AlgorithmRun.Follows

/-- Local trial-step bound `‖d^k‖ ≤ c dist(x^k, X*)` for `k ∈ \mathcal K` with `r(x^k) ≠ 0` and
`x^k ∈ B_{ε₁}(x*)`. -/
theorem norm_d_le_lemma15Const (hAss : AssumptionGeneral P Ω)
    (hpar : p.Admissible) (hrun : run.Follows P p)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) {k : ℕ}
    (hk : k ∈ KSet P p run) (hr : P.proxRes (run.x k) ≠ 0)
    (hx : run.x k ∈ Metric.closedBall xStar (localEps1 hAss hLoc)) :
    ‖run.d k‖ ≤ lemma15Const hAss hLoc * Metric.infDist (run.x k) P.stronglyStationarySet := by
  obtain ⟨_, _, hmu_pos, _, _, hmu_le, hmu_eq⟩ := mem_KSet_helper hpar hrun hk hr
  set x : EuclideanSpace ℝ (Fin n) := run.x k
  set xHat : EuclideanSpace ℝ (Fin n) := run.xHat k
  set xBar : EuclideanSpace ℝ (Fin n) := P.exactSubproblemSol p.a (run.mu k) x
  set G : Matrix (Fin n) (Fin n) ℝ := P.regG p.a (run.mu k) x
  set H : Matrix (Fin n) (Fin n) ℝ := P.regH p.a x
  set lg : ℝ := localGradLip hAss hLoc
  set l : ℝ := localHessLipConst P lPsi
  set d : ℝ := Metric.infDist x P.stronglyStationarySet
  have hx_half : x ∈ Metric.closedBall xStar (localEps0 hAss hLoc / 2) :=
    Metric.closedBall_subset_closedBall (localEps1_le_half_eps0 hAss hLoc) hx
  have hx_eps0 : x ∈ Metric.closedBall xStar (localEps0 hAss hLoc) :=
    Metric.closedBall_subset_closedBall (by linarith [localEps0_pos hAss hLoc]) hx_half
  have hx_dom : x ∈ P.domPhi := hrun.x_mem_domPhi hAss k
  have hxΩ : x ∈ Ω := hrun.x_mem_omega hAss k
  have hx_eps : x ∈ Metric.closedBall xStar eps ∩ P.domPhi :=
    ⟨Metric.closedBall_subset_closedBall (localEps0_le_eps hAss hLoc) hx_eps0, hx_dom⟩
  obtain ⟨y, hyS, hydist⟩ := nearest_stronglyStationary_mem hAss hLoc x
  have hy_eps0 : y ∈ Metric.closedBall xStar (localEps0 hAss hLoc) ∩ P.domPhi :=
    nearest_stronglyStationary_closedBall hAss hLoc hx_half hyS hydist
  have hd_eq : ‖y - x‖ = d := by rw [norm_sub_rev, ← dist_eq_norm, hydist]
  have hd_le_1 : d ≤ 1 := by
    have hinf : d ≤ dist x xStar := Metric.infDist_le_dist_of_mem hLoc.xStar_mem
    have hx1 : dist x xStar < 1 :=
      (Metric.mem_closedBall.mp hx).trans_lt (localEps1_lt_one hAss hLoc)
    exact hinf.trans hx1.le
  have hd_nn : 0 ≤ d := Metric.infDist_nonneg
  have hr_le_d : ‖P.proxRes x‖ ≤ (2 + lg) * d :=
    norm_proxRes_le_localGradLip hAss hLoc hx_half
  have hr_le_1 : ‖P.proxRes x‖ ≤ 1 := by
    have hinf : d ≤ dist x xStar := Metric.infDist_le_dist_of_mem hLoc.xStar_mem
    have h2 : d ≤ 1 / (2 + lg) := hinf.trans ((Metric.mem_closedBall.mp hx).trans
      (localEps1_le_inv hAss hLoc))
    have hlg_pos : 0 < 2 + lg := by linarith [localGradLip_pos hAss hLoc]
    calc ‖P.proxRes x‖ ≤ (2 + lg) * d := hr_le_d
      _ ≤ (2 + lg) * (1 / (2 + lg)) := mul_le_mul_of_nonneg_left h2 hlg_pos.le
      _ = 1 := mul_one_div_cancel hlg_pos.ne'
  have hr_pos : 0 < ‖P.proxRes x‖ := norm_pos_iff.mpr hr
  have hd_pos : 0 < d := by
    have hlg_pos : 0 < 2 + lg := by linarith [localGradLip_pos hAss hLoc]
    exact pos_of_mul_pos_right (hr_pos.trans_le hr_le_d) hlg_pos.le
  have hsub_y : -P.gradF y ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) P.φ y :=
    hyS.1.2
  have hsub_xBar : -P.gradF x - G.toEuclideanLin (xBar - x) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) P.φ xBar :=
    P.exactSubproblemSol_fermat hAss hpar.one_le_a hmu_pos hxΩ
  have hmono := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ _) hsub_xBar hsub_y
  rw [innerₗ_apply_apply, innerₗ_apply_apply] at hmono
  have hdiff_sub : (-P.gradF y) - (-P.gradF x - G.toEuclideanLin (xBar - x)) =
      (P.gradF x - P.gradF y + G.toEuclideanLin (y - x)) - G.toEuclideanLin (y - xBar) := by
    have hsub_id : y - x = (y - xBar) + (xBar - x) := by abel
    rw [hsub_id, map_add]
    abel
  have hinner_mono : 0 ≤ ⟪(P.gradF x - P.gradF y + G.toEuclideanLin (y - x)) -
      G.toEuclideanLin (y - xBar), y - xBar⟫_ℝ := by
    have hsub := sub_nonneg.mpr hmono
    rw [← inner_sub_right, hdiff_sub, real_inner_comm] at hsub
    exact hsub
  have hG_lb : run.mu k * ‖y - xBar‖ ^ 2 ≤
      ⟪y - xBar, G.toEuclideanLin (y - xBar)⟫_ℝ :=
    P.mul_norm_sq_le_inner_toEuclideanLin_regG hAss hpar.one_le_a (run.mu k) hxΩ (y - xBar)
  have hcs : ⟪P.gradF x - P.gradF y + G.toEuclideanLin (y - x), y - xBar⟫_ℝ ≤
      ‖P.gradF x - P.gradF y + G.toEuclideanLin (y - x)‖ * ‖y - xBar‖ :=
    real_inner_le_norm _ _
  have hsym_G : ⟪G.toEuclideanLin (y - xBar), y - xBar⟫_ℝ =
      ⟪y - xBar, G.toEuclideanLin (y - xBar)⟫_ℝ := real_inner_comm _ _
  have hy_xBar_mu : run.mu k * ‖y - xBar‖ ≤
      ‖P.gradF x - P.gradF y + G.toEuclideanLin (y - x)‖ := by
    by_cases h0 : ‖y - xBar‖ = 0
    · rw [h0, mul_zero]; exact norm_nonneg _
    · have hpos : 0 < ‖y - xBar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hsq : run.mu k * ‖y - xBar‖ ^ 2 ≤
          ‖P.gradF x - P.gradF y + G.toEuclideanLin (y - x)‖ * ‖y - xBar‖ := by
        rw [inner_sub_left, hsym_G] at hinner_mono
        linarith
      nlinarith
  have hG_split : P.gradF x - P.gradF y + G.toEuclideanLin (y - x) =
      (P.gradF x - P.gradF y + H.toEuclideanLin (y - x)) + run.mu k • (y - x) := by
    rw [show G = H + run.mu k • (1 : Matrix (Fin n) (Fin n) ℝ) from P.regG_def p.a (run.mu k) x,
      ← Matrix.toEuclideanCLM_apply, map_add, map_smul, map_one, add_apply, smul_apply,
      one_apply_eq_self, Matrix.toEuclideanCLM_apply]
    abel
  have hH_split : P.gradF x - P.gradF y + H.toEuclideanLin (y - x) =
      (P.gradF x - P.gradF y - (P.hessFMat x).toEuclideanLin (x - y)) +
        P.regLambda p.a x • (P.Aᵀ * P.A).toEuclideanLin (y - x) := by
    rw [show H = P.hessFMat x + P.regLambda p.a x • (P.Aᵀ * P.A) from P.regH_def p.a x,
      ← Matrix.toEuclideanCLM_apply, map_add, map_smul, add_apply, smul_apply,
      Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply,
      show x - y = -(y - x) by abel, map_neg]
    abel
  have htay := norm_gradF_sub_gradF_sub_hessFMat_le hAss hLoc ⟨hx_eps0, hx_dom⟩ hy_eps0
  rw [norm_sub_rev x y, hd_eq] at htay
  have hlam : P.regLambda p.a x ≤ p.a * lPsi * ‖P.A‖ * d :=
    hrun.regLambda_le_of_mem_closedBall hAss hpar hLoc hx_half
  have hlam_nn : 0 ≤ P.regLambda p.a x :=
    P.regLambda_nonneg (zero_le_one.trans hpar.one_le_a) x
  have hAtA_vec : ‖(P.Aᵀ * P.A).toEuclideanLin (y - x)‖ ≤ ‖P.A‖ ^ 2 * d := by
    rw [← Matrix.toEuclideanCLM_apply]
    calc ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (P.Aᵀ * P.A) (y - x)‖
        ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (P.Aᵀ * P.A)‖ * ‖y - x‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ = ‖P.Aᵀ * P.A‖ * ‖y - x‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
      _ = ‖P.A‖ ^ 2 * d := by rw [l2_opNorm_transpose_mul_self, hd_eq]
  have hlam_term : ‖P.regLambda p.a x • (P.Aᵀ * P.A).toEuclideanLin (y - x)‖ ≤
      p.a * l * d ^ 2 := by
    have ha0 : 0 ≤ p.a := zero_le_one.trans hpar.one_le_a
    have hlpsi0 := hLoc.lPsi_pos.le
    rw [norm_smul, Real.norm_of_nonneg hlam_nn]
    calc P.regLambda p.a x * ‖(P.Aᵀ * P.A).toEuclideanLin (y - x)‖
        ≤ (p.a * lPsi * ‖P.A‖ * d) * (‖P.A‖ ^ 2 * d) :=
            mul_le_mul hlam hAtA_vec (norm_nonneg _) (by positivity)
      _ = p.a * l * d ^ 2 := by dsimp [l]; rw [localHessLipConst_def]; ring
  have hH_norm : ‖P.gradF x - P.gradF y + H.toEuclideanLin (y - x)‖ ≤
      ((l + 2 * p.a * l) / 2) * d ^ 2 := by
    rw [hH_split]
    calc ‖(P.gradF x - P.gradF y - (P.hessFMat x).toEuclideanLin (x - y)) +
          P.regLambda p.a x • (P.Aᵀ * P.A).toEuclideanLin (y - x)‖
        ≤ ‖P.gradF x - P.gradF y - (P.hessFMat x).toEuclideanLin (x - y)‖ +
            ‖P.regLambda p.a x • (P.Aᵀ * P.A).toEuclideanLin (y - x)‖ := norm_add_le _ _
      _ ≤ (l / 2) * d ^ 2 + p.a * l * d ^ 2 := add_le_add htay hlam_term
      _ = ((l + 2 * p.a * l) / 2) * d ^ 2 := by ring
  have hy_xBar_le : ‖y - xBar‖ ≤
      ((l + 2 * p.a * l) / 2 * d ^ 2) / run.mu k + d := by
    have htri : ‖P.gradF x - P.gradF y + G.toEuclideanLin (y - x)‖ ≤
        ‖P.gradF x - P.gradF y + H.toEuclideanLin (y - x)‖ + run.mu k * d := by
      rw [hG_split]
      calc ‖(P.gradF x - P.gradF y + H.toEuclideanLin (y - x)) + run.mu k • (y - x)‖
          ≤ ‖P.gradF x - P.gradF y + H.toEuclideanLin (y - x)‖ + ‖run.mu k • (y - x)‖ :=
              norm_add_le _ _
        _ = ‖P.gradF x - P.gradF y + H.toEuclideanLin (y - x)‖ + run.mu k * d := by
              rw [norm_smul, Real.norm_of_nonneg hmu_pos.le, hd_eq]
    have h1 : run.mu k * ‖y - xBar‖ ≤ ((l + 2 * p.a * l) / 2 * d ^ 2) + run.mu k * d :=
      hy_xBar_mu.trans (htri.trans (add_le_add hH_norm le_rfl))
    calc ‖y - xBar‖ = (run.mu k * ‖y - xBar‖) / run.mu k := by
          field_simp [hmu_pos.ne']
      _ ≤ (((l + 2 * p.a * l) / 2 * d ^ 2) + run.mu k * d) / run.mu k :=
          div_le_div_of_nonneg_right h1 hmu_pos.le
      _ = ((l + 2 * p.a * l) / 2 * d ^ 2) / run.mu k + d := by
          rw [add_div, mul_div_cancel_left₀ d hmu_pos.ne']
  have hmu_lb : p.nuMin * beta * d ≤ run.mu k := by
    have hEB := hLoc.error_bound x hx_eps
    have hpow_le : ‖P.proxRes x‖ ^ q ≤ ‖P.proxRes x‖ ^ p.delta :=
      Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le_1 hLoc.delta_lt_q.le
    have hnu := hrun.nuMin_le_nu hpar k
    rw [hmu_eq]
    calc p.nuMin * beta * d = p.nuMin * (beta * d) := by ring
      _ ≤ p.nuMin * ‖P.proxRes x‖ ^ q := mul_le_mul_of_nonneg_left hEB hpar.nuMin_pos.le
      _ ≤ p.nuMin * ‖P.proxRes x‖ ^ p.delta :=
          mul_le_mul_of_nonneg_left hpow_le hpar.nuMin_pos.le
      _ ≤ run.nu k * ‖P.proxRes x‖ ^ p.delta :=
          mul_le_mul_of_nonneg_right hnu (Real.rpow_nonneg (norm_nonneg _) _)
  have hdiv_d : ((l + 2 * p.a * l) / 2 * d ^ 2) / run.mu k ≤
      ((l + 2 * p.a * l) / (2 * p.nuMin * beta)) * d := by
    have ha0 : 0 ≤ p.a := zero_le_one.trans hpar.one_le_a
    have hl0 : 0 ≤ l := localHessLipConst_nonneg P hLoc.lPsi_pos.le
    have hnum_nn : 0 ≤ (l + 2 * p.a * l) / 2 * d ^ 2 := by positivity
    have hden_pos : 0 < p.nuMin * beta * d :=
      mul_pos (mul_pos hpar.nuMin_pos hLoc.beta_pos) hd_pos
    calc ((l + 2 * p.a * l) / 2 * d ^ 2) / run.mu k
        ≤ ((l + 2 * p.a * l) / 2 * d ^ 2) / (p.nuMin * beta * d) :=
            div_le_div_of_nonneg_left hnum_nn hden_pos hmu_lb
      _ = ((l + 2 * p.a * l) / (2 * p.nuMin * beta)) * d := by
          field_simp [hd_pos.ne']
  have hxBar_x : ‖xBar - x‖ ≤ ((l + 2 * p.a * l) / (2 * p.nuMin * beta) + 2) * d := by
    have htri : ‖xBar - x‖ ≤ ‖y - xBar‖ + ‖y - x‖ := by
      rw [norm_sub_rev, show x - xBar = (y - xBar) - (y - x) by abel]
      exact norm_sub_le _ _
    rw [hd_eq] at htri
    linarith [htri, hy_xBar_le, hdiv_d]
  have hG_bd : ‖G‖ ≤ lg + p.a * l + p.nuBar * (2 + lg) ^ p.delta := by
    have hG_le : ‖G‖ ≤ ‖P.hessFMat x‖ + P.regLambda p.a x * ‖P.Aᵀ * P.A‖ + run.mu k := by
      have h1 : ‖G‖ ≤ ‖H‖ + run.mu k := P.norm_regG_le p.a hmu_pos.le x
      have h2 : ‖H‖ ≤ ‖P.hessFMat x‖ + P.regLambda p.a x * ‖P.Aᵀ * P.A‖ := by
        dsimp only [H]
        rw [P.regH_def]
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_smul, Real.norm_of_nonneg hlam_nn]
      linarith
    have hhess_le : ‖P.hessFMat x‖ ≤ lg := norm_hessFMat_le_localGradLip hAss hLoc hx_eps0
    have hlam_A : P.regLambda p.a x * ‖P.Aᵀ * P.A‖ ≤ p.a * l := by
      rw [l2_opNorm_transpose_mul_self]
      have ha0 : 0 ≤ p.a := zero_le_one.trans hpar.one_le_a
      have hlpsi0 := hLoc.lPsi_pos.le
      calc P.regLambda p.a x * ‖P.A‖ ^ 2
          ≤ (p.a * lPsi * ‖P.A‖ * d) * ‖P.A‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hlam (sq_nonneg _)
        _ = (p.a * l) * d := by dsimp [l]; rw [localHessLipConst_def]; ring
        _ ≤ (p.a * l) * 1 := mul_le_mul_of_nonneg_left hd_le_1 (by
              have := localHessLipConst_nonneg P hlpsi0; positivity)
        _ = p.a * l := mul_one _
    have hmu_bd : run.mu k ≤ p.nuBar * (2 + lg) ^ p.delta := by
      have hnuBar0 : 0 ≤ p.nuBar :=
        (hpar.nuMin_pos.trans_le (hpar.nuMin_le_nu0.trans hpar.nu0_le_nuBar)).le
      have hlg0 : 0 ≤ 2 + lg := by linarith [localGradLip_pos hAss hLoc]
      have hd_pow : d ^ p.delta ≤ 1 := Real.rpow_le_one hd_nn hd_le_1 hpar.delta_pos.le
      calc run.mu k ≤ p.nuBar * ‖P.proxRes x‖ ^ p.delta := hmu_le
        _ ≤ p.nuBar * ((2 + lg) * d) ^ p.delta :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (norm_nonneg _) hr_le_d hpar.delta_pos.le) hnuBar0
        _ = p.nuBar * ((2 + lg) ^ p.delta * d ^ p.delta) := by
            rw [Real.mul_rpow hlg0 hd_nn]
        _ ≤ p.nuBar * ((2 + lg) ^ p.delta * 1) := by
            gcongr
        _ = p.nuBar * (2 + lg) ^ p.delta := by ring
    linarith [hG_le, hhess_le, hlam_A, hmu_bd]
  have hxHat_xBar : ‖xHat - xBar‖ ≤
      p.nuMin⁻¹ * p.theta * (2 + lg) ^ (1 + p.tau - p.delta) *
        (1 + lg + p.a * l + p.nuBar * (2 + lg) ^ p.delta) * d := by
    have h13 := hrun.norm_xHat_sub_exactSubproblemSol_le hAss hpar hk hr
    have hnuMin := hpar.nuMin_pos
    have htheta := hpar.theta_pos
    have hlg_pos : 0 < 2 + lg := by linarith [localGradLip_pos hAss hLoc]
    have hexp_ge : (1 : ℝ) ≤ 1 + p.tau - p.delta := by linarith [hpar.delta_le_tau]
    have hexp_nn : 0 ≤ 1 + p.tau - p.delta := zero_le_one.trans hexp_ge
    have hd_pow : d ^ (1 + p.tau - p.delta) ≤ d := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hd_pos hd_le_1 hexp_ge
    have hr_pow : ‖P.proxRes x‖ ^ (1 + p.tau - p.delta) ≤
        (2 + lg) ^ (1 + p.tau - p.delta) * d := by
      calc ‖P.proxRes x‖ ^ (1 + p.tau - p.delta)
          ≤ ((2 + lg) * d) ^ (1 + p.tau - p.delta) :=
              Real.rpow_le_rpow (norm_nonneg _) hr_le_d hexp_nn
        _ = (2 + lg) ^ (1 + p.tau - p.delta) * d ^ (1 + p.tau - p.delta) :=
              Real.mul_rpow hlg_pos.le hd_nn
        _ ≤ (2 + lg) ^ (1 + p.tau - p.delta) * d := by gcongr
    have h1G_nn : 0 ≤ 1 + ‖G‖ := by positivity
    have h13_1 : p.nuMin⁻¹ * p.theta * (1 + ‖G‖) * ‖P.proxRes x‖ ^ (1 + p.tau - p.delta) ≤
        p.nuMin⁻¹ * p.theta * (1 + lg + p.a * l + p.nuBar * (2 + lg) ^ p.delta) *
          ((2 + lg) ^ (1 + p.tau - p.delta) * d) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [hG_bd]) (by positivity))
        hr_pow (Real.rpow_nonneg (norm_nonneg _) _) ?_
      have hnuBar0 : 0 ≤ p.nuBar :=
        (hpar.nuMin_pos.trans_le (hpar.nuMin_le_nu0.trans hpar.nu0_le_nuBar)).le
      have ha0 : 0 ≤ p.a := zero_le_one.trans hpar.one_le_a
      have hl0 : 0 ≤ l := localHessLipConst_nonneg P hLoc.lPsi_pos.le
      have hlg0 : 0 ≤ 2 + lg := hlg_pos.le
      have hdelta0 : 0 ≤ p.delta := hpar.delta_pos.le
      have hlg_nn : 0 ≤ lg := (localGradLip_pos hAss hLoc).le
      positivity
    refine h13.trans (h13_1.trans_eq ?_)
    ring
  calc ‖run.d k‖ = ‖(xHat - xBar) + (xBar - x)‖ := by
        rw [AlgorithmRun.d_def]; congr 1; abel
    _ ≤ ‖xHat - xBar‖ + ‖xBar - x‖ := norm_add_le _ _
    _ ≤ lemma15Const hAss hLoc * d := by
        rw [lemma15Const_def]
        linarith [hxHat_xBar, hxBar_x]

end AlgorithmRun.Follows

/-- Local neighborhood radius `ε₂ = min {1 / (2 + L_g), 1 / max 1 (a L_ψ ‖A‖), ε₀ / (1 + c)}`
ensuring `\hat x^k ∈ B_{ε₀}(x*)` and `Λ_k ≤ 1`. -/
noncomputable def localEps2 (hAss : AssumptionGeneral P Ω)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) : ℝ :=
  min (1 / (2 + localGradLip hAss hLoc))
    (min (1 / max 1 (p.a * lPsi * ‖P.A‖)) (localEps0 hAss hLoc / (1 + lemma15Const hAss hLoc)))

lemma localEps2_def (hAss : AssumptionGeneral P Ω)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) :
    localEps2 hAss hLoc =
      min (1 / (2 + localGradLip hAss hLoc))
        (min (1 / max 1 (p.a * lPsi * ‖P.A‖))
          (localEps0 hAss hLoc / (1 + lemma15Const hAss hLoc))) := by
  rw [localEps2]

lemma localEps2_pos (hpar : p.Admissible) (hAss : AssumptionGeneral P Ω)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) :
    0 < localEps2 hAss hLoc := by
  rw [localEps2_def]
  have hlg := localGradLip_pos hAss hLoc
  have heps := localEps0_pos hAss hLoc
  have hc := lemma15Const_pos hpar hAss hLoc
  have hmax : (0 : ℝ) < max 1 (p.a * lPsi * ‖P.A‖) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  positivity

lemma localEps2_le_localEps1 (hpar : p.Admissible) (hAss : AssumptionGeneral P Ω)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) :
    localEps2 hAss hLoc ≤ localEps1 hAss hLoc := by
  rw [localEps2_def, localEps1_def]
  refine min_le_min le_rfl ((min_le_right _ _).trans ?_)
  have hc : 2 ≤ lemma15Const hAss hLoc := two_le_lemma15Const hpar hAss hLoc
  exact div_le_div_of_nonneg_left (localEps0_pos hAss hLoc).le zero_lt_two (by linarith)

/-- One-step superlinear residual contraction constant `\hat c > 0`. -/
noncomputable def lemma16HatC (hAss : AssumptionGeneral P Ω)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) : ℝ :=
  let c := lemma15Const hAss hLoc
  let l := localHessLipConst P lPsi
  (c ^ 2 * l + 2 * p.a * c * lPsi * ‖P.A‖ ^ 3 + 2 * beta * c * p.nuBar) / (2 * beta ^ 2) +
    p.theta

lemma lemma16HatC_def (hAss : AssumptionGeneral P Ω)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) :
    lemma16HatC hAss hLoc =
      (lemma15Const hAss hLoc ^ 2 * localHessLipConst P lPsi +
          2 * p.a * lemma15Const hAss hLoc * lPsi * ‖P.A‖ ^ 3 +
          2 * beta * lemma15Const hAss hLoc * p.nuBar) / (2 * beta ^ 2) + p.theta := by
  rw [lemma16HatC]

lemma lemma16HatC_pos (hpar : p.Admissible) (hAss : AssumptionGeneral P Ω)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) :
    0 < lemma16HatC hAss hLoc := by
  rw [lemma16HatC_def]
  have hc := (lemma15Const_pos hpar hAss hLoc).le
  have hl := localHessLipConst_nonneg P hLoc.lPsi_pos.le
  have ha : 0 ≤ p.a := zero_le_one.trans hpar.one_le_a
  have hpsi := hLoc.lPsi_pos.le
  have hbeta := hLoc.beta_pos.le
  have hnuBar : 0 ≤ p.nuBar :=
    (hpar.nuMin_pos.trans_le (hpar.nuMin_le_nu0.trans hpar.nu0_le_nuBar)).le
  have htheta := hpar.theta_pos
  positivity

/-- One-step superlinear distance-to-solution contraction constant `\widetilde c > 0`. -/
noncomputable def lemma16TildeC (hAss : AssumptionGeneral P Ω)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) : ℝ :=
  let c := lemma15Const hAss hLoc
  let lg := localGradLip hAss hLoc
  let l := localHessLipConst P lPsi
  (1 / beta) * (c ^ 2 * l / 2 + p.a * c * lPsi * ‖P.A‖ ^ 3 +
    c * p.nuBar * (2 + lg) ^ p.delta + p.theta * (2 + lg) ^ (1 + p.tau)) ^ q

lemma lemma16TildeC_def (hAss : AssumptionGeneral P Ω)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) :
    lemma16TildeC hAss hLoc =
      (1 / beta) * (lemma15Const hAss hLoc ^ 2 * localHessLipConst P lPsi / 2 +
        p.a * lemma15Const hAss hLoc * lPsi * ‖P.A‖ ^ 3 +
        lemma15Const hAss hLoc * p.nuBar * (2 + localGradLip hAss hLoc) ^ p.delta +
        p.theta * (2 + localGradLip hAss hLoc) ^ (1 + p.tau)) ^ q := by
  rw [lemma16TildeC]

lemma lemma16TildeC_pos (hpar : p.Admissible) (hAss : AssumptionGeneral P Ω)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) :
    0 < lemma16TildeC hAss hLoc := by
  rw [lemma16TildeC_def]
  have hc := (lemma15Const_pos hpar hAss hLoc).le
  have hl := localHessLipConst_nonneg P hLoc.lPsi_pos.le
  have ha : 0 ≤ p.a := zero_le_one.trans hpar.one_le_a
  have hpsi := hLoc.lPsi_pos.le
  have hbeta := hLoc.beta_pos
  have hnuBar : 0 ≤ p.nuBar :=
    (hpar.nuMin_pos.trans_le (hpar.nuMin_le_nu0.trans hpar.nu0_le_nuBar)).le
  have hlg := localGradLip_pos hAss hLoc
  have htheta := hpar.theta_pos
  have hpos_base : 0 < lemma15Const hAss hLoc ^ 2 * localHessLipConst P lPsi / 2 +
      p.a * lemma15Const hAss hLoc * lPsi * ‖P.A‖ ^ 3 +
      lemma15Const hAss hLoc * p.nuBar * (2 + localGradLip hAss hLoc) ^ p.delta +
      p.theta * (2 + localGradLip hAss hLoc) ^ (1 + p.tau) := by positivity
  exact mul_pos (one_div_pos.mpr hbeta) (Real.rpow_pos_of_pos hpos_base q)

namespace AlgorithmRun.Follows

/-- For `k ∈ \mathcal K` with `r(x^k) ≠ 0` and `x^k ∈ B_{ε₂}(x*)`, the candidate `\hat x^k`
satisfies one-step superlinear bounds in both `‖r(\hat x^k)‖` and `dist(\hat x^k, X*)`. -/
theorem superlinear_one_step (hAss : AssumptionGeneral P Ω)
    (hpar : p.Admissible) (hrun : run.Follows P p)
    (hLoc : AssumptionLocal P Ω p run xStar eps lPsi beta q) {k : ℕ}
    (hk : k ∈ KSet P p run) (hr : P.proxRes (run.x k) ≠ 0)
    (hx : run.x k ∈ Metric.closedBall xStar (localEps2 hAss hLoc)) :
    ‖P.proxRes (run.xHat k)‖ ≤
        lemma16HatC hAss hLoc * ‖P.proxRes (run.x k)‖ ^ min (p.delta + q) (1 + p.tau) ∧
      Metric.infDist (run.xHat k) P.stronglyStationarySet ≤
        lemma16TildeC hAss hLoc *
          Metric.infDist (run.x k) P.stronglyStationarySet ^ ((1 + p.delta) * q) := by
  obtain ⟨_, _, hmu_pos, _, _, hmu_le, _⟩ := mem_KSet_helper hpar hrun hk hr
  set x : EuclideanSpace ℝ (Fin n) := run.x k
  set xHat : EuclideanSpace ℝ (Fin n) := run.xHat k
  set dVec : EuclideanSpace ℝ (Fin n) := run.d k
  set G : Matrix (Fin n) (Fin n) ℝ := P.regG p.a (run.mu k) x
  set R : EuclideanSpace ℝ (Fin n) := P.subproblemRes p.a (run.mu k) x xHat
  set c : ℝ := lemma15Const hAss hLoc
  set lg : ℝ := localGradLip hAss hLoc
  set l : ℝ := localHessLipConst P lPsi
  set d : ℝ := Metric.infDist x P.stronglyStationarySet
  have hx1 : x ∈ Metric.closedBall xStar (localEps1 hAss hLoc) :=
    Metric.closedBall_subset_closedBall (localEps2_le_localEps1 hpar hAss hLoc) hx
  have hx_half : x ∈ Metric.closedBall xStar (localEps0 hAss hLoc / 2) :=
    Metric.closedBall_subset_closedBall (localEps1_le_half_eps0 hAss hLoc) hx1
  have hx_eps0 : x ∈ Metric.closedBall xStar (localEps0 hAss hLoc) :=
    Metric.closedBall_subset_closedBall (by linarith [localEps0_pos hAss hLoc]) hx_half
  have hx_dom : x ∈ P.domPhi := hrun.x_mem_domPhi hAss k
  have hx_eps : x ∈ Metric.closedBall xStar eps ∩ P.domPhi :=
    ⟨Metric.closedBall_subset_closedBall (localEps0_le_eps hAss hLoc) hx_eps0, hx_dom⟩
  have hd_nn : 0 ≤ d := Metric.infDist_nonneg
  have hd_le_1 : d ≤ 1 := by
    have hinf : d ≤ dist x xStar := Metric.infDist_le_dist_of_mem hLoc.xStar_mem
    have hx_lt1 : dist x xStar < 1 :=
      (Metric.mem_closedBall.mp hx1).trans_lt (localEps1_lt_one hAss hLoc)
    exact hinf.trans hx_lt1.le
  have hr_le_d : ‖P.proxRes x‖ ≤ (2 + lg) * d :=
    norm_proxRes_le_localGradLip hAss hLoc hx_half
  have hr_le_1 : ‖P.proxRes x‖ ≤ 1 := by
    have hinf : d ≤ dist x xStar := Metric.infDist_le_dist_of_mem hLoc.xStar_mem
    have h2 : d ≤ 1 / (2 + lg) := hinf.trans ((Metric.mem_closedBall.mp hx1).trans
      (localEps1_le_inv hAss hLoc))
    have hlg_pos : 0 < 2 + lg := by linarith [localGradLip_pos hAss hLoc]
    calc ‖P.proxRes x‖ ≤ (2 + lg) * d := hr_le_d
      _ ≤ (2 + lg) * (1 / (2 + lg)) := mul_le_mul_of_nonneg_left h2 hlg_pos.le
      _ = 1 := mul_one_div_cancel hlg_pos.ne'
  have hr_pos : 0 < ‖P.proxRes x‖ := norm_pos_iff.mpr hr
  have hd_pos : 0 < d := by
    have hlg_pos : 0 < 2 + lg := by linarith [localGradLip_pos hAss hLoc]
    exact pos_of_mul_pos_right (hr_pos.trans_le hr_le_d) hlg_pos.le
  have hdVec_le : ‖dVec‖ ≤ c * d :=
    hrun.norm_d_le_lemma15Const hAss hpar hLoc hk hr hx1
  have hc_pos : 0 < c := lemma15Const_pos hpar hAss hLoc
  have hxHat_ball : xHat ∈ Metric.closedBall xStar (localEps0 hAss hLoc) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hx_dist : ‖x - xStar‖ ≤ localEps0 hAss hLoc / (1 + c) := by
      rw [← dist_eq_norm]
      exact (Metric.mem_closedBall.mp hx).trans
        (by rw [localEps2_def]; exact (min_le_right _ _).trans (min_le_right _ _))
    have hd_dist : d ≤ ‖x - xStar‖ := by
      rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hLoc.xStar_mem
    have hxHat_diff : ‖xHat - xStar‖ ≤ (1 + c) * ‖x - xStar‖ := by
      calc ‖xHat - xStar‖ = ‖(x - xStar) + dVec‖ := by
            dsimp only [dVec]; rw [AlgorithmRun.d_def]; congr 1; abel
        _ ≤ ‖x - xStar‖ + ‖dVec‖ := norm_add_le _ _
        _ ≤ ‖x - xStar‖ + c * d := add_le_add le_rfl hdVec_le
        _ ≤ ‖x - xStar‖ + c * ‖x - xStar‖ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hd_dist hc_pos.le)
        _ = (1 + c) * ‖x - xStar‖ := by ring
    calc ‖xHat - xStar‖ ≤ (1 + c) * ‖x - xStar‖ := hxHat_diff
      _ ≤ (1 + c) * (localEps0 hAss hLoc / (1 + c)) :=
          mul_le_mul_of_nonneg_left hx_dist (by linarith)
      _ = localEps0 hAss hLoc := mul_div_cancel₀ _ (by linarith)
  have hxHat_dom : xHat ∈ P.domPhi := hrun.xHat_mem_domPhi hAss k
  have hxHat_eps : xHat ∈ Metric.closedBall xStar eps ∩ P.domPhi :=
    ⟨Metric.closedBall_subset_closedBall (localEps0_le_eps hAss hLoc) hxHat_ball, hxHat_dom⟩
  have hlam : P.regLambda p.a x ≤ p.a * lPsi * ‖P.A‖ * d :=
    hrun.regLambda_le_of_mem_closedBall hAss hpar hLoc hx_half
  have hlam_nn : 0 ≤ P.regLambda p.a x :=
    P.regLambda_nonneg (zero_le_one.trans hpar.one_le_a) x
  have hprox_lip : ‖P.proxRes xHat - R‖ ≤ ‖P.gradF xHat - P.gradF x - G.toEuclideanLin dVec‖ := by
    have heq : P.proxRes xHat - R = P.prox (xHat - P.gradF x - G.toEuclideanLin dVec) -
        P.prox (xHat - P.gradF xHat) := by
      rw [P.proxRes_def]
      dsimp only [R, G, dVec]
      rw [P.subproblemRes_def]
      abel
    rw [heq]
    have hlip := (P.lipschitzWith_one_prox hAss).dist_le_mul
      (xHat - P.gradF x - G.toEuclideanLin dVec) (xHat - P.gradF xHat)
    rw [dist_eq_norm, dist_eq_norm, show (xHat - P.gradF x - G.toEuclideanLin dVec) -
      (xHat - P.gradF xHat) = P.gradF xHat - P.gradF x - G.toEuclideanLin dVec by abel] at hlip
    simpa only [NNReal.coe_one, one_mul] using hlip
  have hG_split : P.gradF xHat - P.gradF x - G.toEuclideanLin dVec =
      (P.gradF xHat - P.gradF x - (P.hessFMat x).toEuclideanLin dVec) -
        P.regLambda p.a x • (P.Aᵀ * P.A).toEuclideanLin dVec - run.mu k • dVec := by
    rw [show G = P.hessFMat x + P.regLambda p.a x • (P.Aᵀ * P.A) +
        run.mu k • (1 : Matrix (Fin n) (Fin n) ℝ) by
        dsimp only [G]; rw [P.regG_def, P.regH_def],
      ← Matrix.toEuclideanCLM_apply, map_add, map_add, map_smul, map_smul, map_one,
      add_apply, add_apply, smul_apply, smul_apply, one_apply_eq_self,
      Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply]
    abel
  have htay : ‖P.gradF xHat - P.gradF x - (P.hessFMat x).toEuclideanLin dVec‖ ≤
      (l / 2) * ‖dVec‖ ^ 2 := by
    have ht := norm_gradF_sub_gradF_sub_hessFMat_le hAss hLoc ⟨hx_eps0, hx_dom⟩
      ⟨hxHat_ball, hxHat_dom⟩
    have hrev : P.gradF xHat - P.gradF x - (P.hessFMat x).toEuclideanLin dVec =
        -(P.gradF x - P.gradF xHat - (P.hessFMat x).toEuclideanLin (x - xHat)) := by
      rw [show x - xHat = -dVec by dsimp [dVec]; rw [AlgorithmRun.d_def]; abel, map_neg]
      abel
    have hd_norm : ‖x - xHat‖ = ‖dVec‖ := by
      dsimp only [dVec]; rw [AlgorithmRun.d_def, norm_sub_rev]
    rw [hrev, norm_neg]
    rwa [hd_norm] at ht
  have hAtA_dVec : ‖(P.Aᵀ * P.A).toEuclideanLin dVec‖ ≤ ‖P.A‖ ^ 2 * ‖dVec‖ := by
    rw [← Matrix.toEuclideanCLM_apply]
    calc ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (P.Aᵀ * P.A) dVec‖
        ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (P.Aᵀ * P.A)‖ * ‖dVec‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ = ‖P.Aᵀ * P.A‖ * ‖dVec‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
      _ = ‖P.A‖ ^ 2 * ‖dVec‖ := by rw [l2_opNorm_transpose_mul_self]
  have hrHat_step5 : ‖P.proxRes xHat‖ ≤
      (c ^ 2 * l / 2) * d ^ 2 + (p.a * c * lPsi * ‖P.A‖ ^ 3) * d ^ 2 +
        c * run.mu k * d + ‖R‖ := by
    have htri : ‖P.proxRes xHat‖ ≤ ‖P.proxRes xHat - R‖ + ‖R‖ := by
      calc ‖P.proxRes xHat‖ = ‖(P.proxRes xHat - R) + R‖ := by abel_nf
        _ ≤ ‖P.proxRes xHat - R‖ + ‖R‖ := norm_add_le _ _
    have hgrad_bd : ‖P.gradF xHat - P.gradF x - G.toEuclideanLin dVec‖ ≤
        (l / 2) * ‖dVec‖ ^ 2 + P.regLambda p.a x * ‖P.A‖ ^ 2 * ‖dVec‖ + run.mu k * ‖dVec‖ := by
      rw [hG_split]
      calc ‖(P.gradF xHat - P.gradF x - (P.hessFMat x).toEuclideanLin dVec) -
            P.regLambda p.a x • (P.Aᵀ * P.A).toEuclideanLin dVec - run.mu k • dVec‖
          ≤ ‖(P.gradF xHat - P.gradF x - (P.hessFMat x).toEuclideanLin dVec) -
              P.regLambda p.a x • (P.Aᵀ * P.A).toEuclideanLin dVec‖ + ‖run.mu k • dVec‖ :=
              norm_sub_le _ _
        _ ≤ ‖P.gradF xHat - P.gradF x - (P.hessFMat x).toEuclideanLin dVec‖ +
              ‖P.regLambda p.a x • (P.Aᵀ * P.A).toEuclideanLin dVec‖ + ‖run.mu k • dVec‖ :=
              add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ (l / 2) * ‖dVec‖ ^ 2 + P.regLambda p.a x * (‖P.A‖ ^ 2 * ‖dVec‖) +
              run.mu k * ‖dVec‖ := by
            rw [norm_smul, Real.norm_of_nonneg hlam_nn, norm_smul,
              Real.norm_of_nonneg hmu_pos.le]
            gcongr
        _ = (l / 2) * ‖dVec‖ ^ 2 + P.regLambda p.a x * ‖P.A‖ ^ 2 * ‖dVec‖ + run.mu k * ‖dVec‖ := by
            ring
    have hl_nn : 0 ≤ l := localHessLipConst_nonneg P hLoc.lPsi_pos.le
    have hq_term : (l / 2) * ‖dVec‖ ^ 2 ≤ (c ^ 2 * l / 2) * d ^ 2 := by
      have hsq : ‖dVec‖ ^ 2 ≤ (c * d) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg dVec, hc_pos, hd_nn]) hdVec_le
      calc (l / 2) * ‖dVec‖ ^ 2 ≤ (l / 2) * (c * d) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (c ^ 2 * l / 2) * d ^ 2 := by ring
    have hlam_term : P.regLambda p.a x * ‖P.A‖ ^ 2 * ‖dVec‖ ≤
        (p.a * c * lPsi * ‖P.A‖ ^ 3) * d ^ 2 := by
      have ha0 : 0 ≤ p.a := zero_le_one.trans hpar.one_le_a
      have hpsi0 := hLoc.lPsi_pos.le
      calc P.regLambda p.a x * ‖P.A‖ ^ 2 * ‖dVec‖
          ≤ (p.a * lPsi * ‖P.A‖ * d) * ‖P.A‖ ^ 2 * (c * d) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hlam (sq_nonneg _)) hdVec_le
                (norm_nonneg _) (by positivity)
        _ = (p.a * c * lPsi * ‖P.A‖ ^ 3) * d ^ 2 := by ring
    have hmu_term : run.mu k * ‖dVec‖ ≤ c * run.mu k * d := by
      calc run.mu k * ‖dVec‖ ≤ run.mu k * (c * d) :=
            mul_le_mul_of_nonneg_left hdVec_le hmu_pos.le
        _ = c * run.mu k * d := by ring
    linarith [htri, hprox_lip, hgrad_bd, hq_term, hlam_term, hmu_term]
  have hR_le : ‖R‖ ≤ p.theta * ‖P.proxRes x‖ ^ (1 + p.tau) :=
    (hrun.inexact_step k).1.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hpar.theta_pos.le)
  have h1 : ‖P.proxRes xHat‖ ≤
      lemma16HatC hAss hLoc * ‖P.proxRes x‖ ^ min (p.delta + q) (1 + p.tau) := by
    have hEB := hLoc.error_bound x hx_eps
    have hbeta := hLoc.beta_pos
    have hd_r : d ≤ ‖P.proxRes x‖ ^ q / beta := by
      rw [le_div_iff₀ hbeta]; linarith
    have hd_sq : d ^ 2 ≤ ‖P.proxRes x‖ ^ (2 * q) / beta ^ 2 := by
      have hsq : d ^ 2 ≤ (‖P.proxRes x‖ ^ q / beta) ^ 2 :=
        sq_le_sq' (by linarith [hd_nn, Real.rpow_nonneg (norm_nonneg (P.proxRes x)) q]) hd_r
      have hr2q : (‖P.proxRes x‖ ^ q) ^ 2 = ‖P.proxRes x‖ ^ (2 * q) := by
        rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _), mul_comm]
      calc d ^ 2 ≤ (‖P.proxRes x‖ ^ q / beta) ^ 2 := hsq
        _ = (‖P.proxRes x‖ ^ q) ^ 2 / beta ^ 2 := div_pow _ _ 2
        _ = ‖P.proxRes x‖ ^ (2 * q) / beta ^ 2 := by rw [hr2q]
    have hmu_d : c * run.mu k * d ≤ (c * p.nuBar / beta) * ‖P.proxRes x‖ ^ (p.delta + q) := by
      have hr_mul : ‖P.proxRes x‖ ^ p.delta * ‖P.proxRes x‖ ^ q =
          ‖P.proxRes x‖ ^ (p.delta + q) :=
        (Real.rpow_add hr_pos p.delta q).symm
      have hnuBar : 0 ≤ p.nuBar :=
        (hpar.nuMin_pos.trans_le (hpar.nuMin_le_nu0.trans hpar.nu0_le_nuBar)).le
      calc c * run.mu k * d
          ≤ c * (p.nuBar * ‖P.proxRes x‖ ^ p.delta) * (‖P.proxRes x‖ ^ q / beta) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hmu_le hc_pos.le) hd_r hd_nn (by positivity)
        _ = (c * p.nuBar / beta) * (‖P.proxRes x‖ ^ p.delta * ‖P.proxRes x‖ ^ q) := by ring
        _ = (c * p.nuBar / beta) * ‖P.proxRes x‖ ^ (p.delta + q) := by rw [hr_mul]
    set rho := min (p.delta + q) (1 + p.tau)
    have hpow2q : ‖P.proxRes x‖ ^ (2 * q) ≤ ‖P.proxRes x‖ ^ rho :=
      Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le_1
        ((min_le_left _ _).trans (by linarith [hLoc.delta_lt_q]))
    have hpowdq : ‖P.proxRes x‖ ^ (p.delta + q) ≤ ‖P.proxRes x‖ ^ rho :=
      Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le_1 (min_le_left _ _)
    have hpow1t : ‖P.proxRes x‖ ^ (1 + p.tau) ≤ ‖P.proxRes x‖ ^ rho :=
      Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le_1 (min_le_right _ _)
    have hl0 : 0 ≤ l := localHessLipConst_nonneg P hLoc.lPsi_pos.le
    have ha0 : 0 ≤ p.a := zero_le_one.trans hpar.one_le_a
    have hpsi0 := hLoc.lPsi_pos.le
    have hnuBar0 : 0 ≤ p.nuBar :=
      (hpar.nuMin_pos.trans_le (hpar.nuMin_le_nu0.trans hpar.nu0_le_nuBar)).le
    have ht1 : (c ^ 2 * l / 2) * d ^ 2 ≤ (c ^ 2 * l / (2 * beta ^ 2)) * ‖P.proxRes x‖ ^ rho := by
      calc (c ^ 2 * l / 2) * d ^ 2
          ≤ (c ^ 2 * l / 2) * (‖P.proxRes x‖ ^ (2 * q) / beta ^ 2) :=
              mul_le_mul_of_nonneg_left hd_sq (by positivity)
        _ = (c ^ 2 * l / (2 * beta ^ 2)) * ‖P.proxRes x‖ ^ (2 * q) := by ring
        _ ≤ (c ^ 2 * l / (2 * beta ^ 2)) * ‖P.proxRes x‖ ^ rho :=
              mul_le_mul_of_nonneg_left hpow2q (by positivity)
    have ht2 : (p.a * c * lPsi * ‖P.A‖ ^ 3) * d ^ 2 ≤
        (p.a * c * lPsi * ‖P.A‖ ^ 3 / beta ^ 2) * ‖P.proxRes x‖ ^ rho := by
      calc (p.a * c * lPsi * ‖P.A‖ ^ 3) * d ^ 2
          ≤ (p.a * c * lPsi * ‖P.A‖ ^ 3) * (‖P.proxRes x‖ ^ (2 * q) / beta ^ 2) :=
              mul_le_mul_of_nonneg_left hd_sq (by positivity)
        _ = (p.a * c * lPsi * ‖P.A‖ ^ 3 / beta ^ 2) * ‖P.proxRes x‖ ^ (2 * q) := by ring
        _ ≤ (p.a * c * lPsi * ‖P.A‖ ^ 3 / beta ^ 2) * ‖P.proxRes x‖ ^ rho :=
              mul_le_mul_of_nonneg_left hpow2q (by positivity)
    have ht3 : c * run.mu k * d ≤ (c * p.nuBar / beta) * ‖P.proxRes x‖ ^ rho :=
      hmu_d.trans (mul_le_mul_of_nonneg_left hpowdq (by positivity))
    have ht4 : ‖R‖ ≤ p.theta * ‖P.proxRes x‖ ^ rho :=
      hR_le.trans (mul_le_mul_of_nonneg_left hpow1t hpar.theta_pos.le)
    rw [lemma16HatC_def]
    calc ‖P.proxRes xHat‖
        ≤ (c ^ 2 * l / (2 * beta ^ 2)) * ‖P.proxRes x‖ ^ rho +
            (p.a * c * lPsi * ‖P.A‖ ^ 3 / beta ^ 2) * ‖P.proxRes x‖ ^ rho +
            (c * p.nuBar / beta) * ‖P.proxRes x‖ ^ rho + p.theta * ‖P.proxRes x‖ ^ rho := by
            linarith [hrHat_step5, ht1, ht2, ht3, ht4]
      _ = ((c ^ 2 * l + 2 * p.a * c * lPsi * ‖P.A‖ ^ 3 + 2 * beta * c * p.nuBar) /
              (2 * beta ^ 2) + p.theta) * ‖P.proxRes x‖ ^ rho := by
            have hne : beta ≠ 0 := hbeta.ne'; field_simp
  have h2 : Metric.infDist xHat P.stronglyStationarySet ≤
      lemma16TildeC hAss hLoc * d ^ ((1 + p.delta) * q) := by
    have hd_sq_le : d ^ 2 ≤ d ^ (1 + p.delta) := by
      have hle : 1 + p.delta ≤ (2 : ℝ) := by linarith [hpar.delta_le_one]
      simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_ge hd_pos hd_le_1 hle
    have hnuBar0 : 0 ≤ p.nuBar :=
      (hpar.nuMin_pos.trans_le (hpar.nuMin_le_nu0.trans hpar.nu0_le_nuBar)).le
    have hlg_pos : 0 < 2 + lg := by linarith [localGradLip_pos hAss hLoc]
    have hmu_d_bd : c * run.mu k * d ≤ (c * p.nuBar * (2 + lg) ^ p.delta) * d ^ (1 + p.delta) := by
      have hr_pow : ‖P.proxRes x‖ ^ p.delta ≤ (2 + lg) ^ p.delta * d ^ p.delta := by
        rw [← Real.mul_rpow hlg_pos.le hd_nn]
        exact Real.rpow_le_rpow (norm_nonneg _) hr_le_d hpar.delta_pos.le
      have hadd : d ^ p.delta * d = d ^ (1 + p.delta) := by
        calc d ^ p.delta * d = d ^ p.delta * d ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = d ^ (p.delta + 1) := (Real.rpow_add hd_pos p.delta 1).symm
          _ = d ^ (1 + p.delta) := by ring_nf
      calc c * run.mu k * d
          ≤ c * (p.nuBar * ‖P.proxRes x‖ ^ p.delta) * d :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmu_le hc_pos.le) hd_nn
        _ ≤ c * (p.nuBar * ((2 + lg) ^ p.delta * d ^ p.delta)) * d := by gcongr
        _ = (c * p.nuBar * (2 + lg) ^ p.delta) * (d ^ p.delta * d) := by ring
        _ = (c * p.nuBar * (2 + lg) ^ p.delta) * d ^ (1 + p.delta) := by rw [hadd]
    have hR_bd_d : ‖R‖ ≤ p.theta * (2 + lg) ^ (1 + p.tau) * d ^ (1 + p.delta) := by
      have hexp1 : (0 : ℝ) ≤ 1 + p.tau := by linarith [hpar.delta_pos, hpar.delta_le_tau]
      have hr_pow : ‖P.proxRes x‖ ^ (1 + p.tau) ≤ (2 + lg) ^ (1 + p.tau) * d ^ (1 + p.tau) := by
        rw [← Real.mul_rpow hlg_pos.le hd_nn]
        exact Real.rpow_le_rpow (norm_nonneg _) hr_le_d hexp1
      have hd_pow : d ^ (1 + p.tau) ≤ d ^ (1 + p.delta) :=
        Real.rpow_le_rpow_of_exponent_ge hd_pos hd_le_1 (by linarith [hpar.delta_le_tau])
      have htheta := hpar.theta_pos.le
      calc ‖R‖ ≤ p.theta * ‖P.proxRes x‖ ^ (1 + p.tau) := hR_le
        _ ≤ p.theta * ((2 + lg) ^ (1 + p.tau) * d ^ (1 + p.tau)) :=
            mul_le_mul_of_nonneg_left hr_pow htheta
        _ ≤ p.theta * ((2 + lg) ^ (1 + p.tau) * d ^ (1 + p.delta)) := by gcongr
        _ = p.theta * (2 + lg) ^ (1 + p.tau) * d ^ (1 + p.delta) := by ring
    set M := c ^ 2 * l / 2 + p.a * c * lPsi * ‖P.A‖ ^ 3 +
      c * p.nuBar * (2 + lg) ^ p.delta + p.theta * (2 + lg) ^ (1 + p.tau)
    have hM_nn : 0 ≤ M := by
      have ha0 : 0 ≤ p.a := zero_le_one.trans hpar.one_le_a
      have hl0 := localHessLipConst_nonneg P hLoc.lPsi_pos.le
      have hpsi0 := hLoc.lPsi_pos.le
      have htheta := hpar.theta_pos.le
      positivity
    have hrHat_d : ‖P.proxRes xHat‖ ≤ M * d ^ (1 + p.delta) := by
      have ha0 : 0 ≤ p.a := zero_le_one.trans hpar.one_le_a
      have hl0 := localHessLipConst_nonneg P hLoc.lPsi_pos.le
      have hpsi0 := hLoc.lPsi_pos.le
      have ht1 : (c ^ 2 * l / 2) * d ^ 2 ≤ (c ^ 2 * l / 2) * d ^ (1 + p.delta) :=
        mul_le_mul_of_nonneg_left hd_sq_le (by positivity)
      have ht2 : (p.a * c * lPsi * ‖P.A‖ ^ 3) * d ^ 2 ≤
          (p.a * c * lPsi * ‖P.A‖ ^ 3) * d ^ (1 + p.delta) :=
        mul_le_mul_of_nonneg_left hd_sq_le (by positivity)
      calc ‖P.proxRes xHat‖
          ≤ (c ^ 2 * l / 2) * d ^ (1 + p.delta) +
              (p.a * c * lPsi * ‖P.A‖ ^ 3) * d ^ (1 + p.delta) +
              (c * p.nuBar * (2 + lg) ^ p.delta) * d ^ (1 + p.delta) +
              (p.theta * (2 + lg) ^ (1 + p.tau)) * d ^ (1 + p.delta) := by
              linarith [hrHat_step5, ht1, ht2, hmu_d_bd, hR_bd_d]
        _ = M * d ^ (1 + p.delta) := by dsimp [M]; ring
    have hEB_hat := hLoc.error_bound xHat hxHat_eps
    have hq_pos : 0 < q := AssumptionLocal.q_pos hpar hLoc
    have hpow_q : ‖P.proxRes xHat‖ ^ q ≤ M ^ q * d ^ ((1 + p.delta) * q) := by
      calc ‖P.proxRes xHat‖ ^ q
          ≤ (M * d ^ (1 + p.delta)) ^ q :=
              Real.rpow_le_rpow (norm_nonneg _) hrHat_d hq_pos.le
        _ = M ^ q * (d ^ (1 + p.delta)) ^ q :=
              Real.mul_rpow hM_nn (Real.rpow_nonneg hd_nn _)
        _ = M ^ q * d ^ ((1 + p.delta) * q) := by
              rw [← Real.rpow_mul hd_nn]
    have hdiv : Metric.infDist xHat P.stronglyStationarySet ≤
        (1 / beta) * (M ^ q * d ^ ((1 + p.delta) * q)) := by
      rw [one_div_mul_eq_div, le_div_iff₀ hLoc.beta_pos]
      linarith [hEB_hat, hpow_q]
    rw [lemma16TildeC_def]
    exact hdiv.trans_eq (by dsimp [M, c, lg, l]; ring)
  exact ⟨h1, h2⟩

end AlgorithmRun.Follows

end LocalConvergenceLemmas

end Papers.arxiv_2404_02635

end
