module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Panagiotis D. Grontas, Anastasios Tsiamis,
   John Lygeros, "Operator Splitting for Convex Constrained Markov Decision Processes",
   arXiv:2412.14002, https://arxiv.org/abs/2412.14002. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14002.Basic
public import PaperLib.Analysis.Matrix.Cholesky
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.MonotoneOperator.ProxDouglasRachford
public import TauCeti.Analysis.Matrix.EuclideanLin
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Lp.Matrix

import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Operator Splitting Algorithm for Constrained MDPs (OS-CMDP) and QRPI

Formalization of Section III (Algorithm Design) and Appendix A (Derivations of Section III) of
Grontas, Tsiamis, and Lygeros, *Operator Splitting for Convex Constrained Markov Decision
Processes* (`arXiv:2412.14002`):

1. **Bellman flow matrices and nullspace triviality**: matrix representations $\Xi, P \in
   \mathbb{R}^{(S \times A) \times S}$, continuous linear maps `xiOp`, `transOp`, `bellmanMatOp`,
   adjoint identities, Bellman-flow balance equation, `lemma:trivial_nullspace` showing
   $\ker(\gamma P - \Xi) = \{0\}$, positive definiteness and Cholesky factorization of the
   normal matrix $B^\top B = (\gamma P - \Xi)^\top (\gamma P - \Xi)$, and normal-equation inverse.
2. **Quadratically regularized MDP, Lagrangian, and strong duality**: regularized MDP subproblem
   (Equation (9)), Lagrangian $\mathcal{L}(d; V, \varphi)$ (Equation (21)), closed-form
   $d$-minimizer (Equation (22)), dual objective $\kappa(V, \varphi)$ (Equation (10)), closed-form
   coordinate maximizers $V(\varphi)$ (Equation (11)) and $\varphi(V)$ (Equation (12)), primal
   recovery (Equation (13)), and the advantage/disadvantage decomposition $A(V)$ (Figure 1).
3. **Constraint projection and dual QP**: Hilbert projection onto $\mathcal{C}$ (Equation (14))
   and the small dual QP for polytopic constraint sets $\mathcal{C} = \{d \mid E d \le b\}$.
4. **QRPI inner loop and OS-CMDP outer loop**: QRPI iterates `(qrpiVStep, qrpiPhiStep, qrpiDStep)`
   (Equation (14a–c)) and outer Douglas–Rachford iterations `osCmdpInexactIter`,
   `exactOsCmdpIter`, `relaxedOsCmdpStep`, `relaxedOsCmdpIter`, and `dualIterate` (Algorithm 1).

## Main declarations

- `Papers.arxiv_2412_14002.xiMat`, `Papers.arxiv_2412_14002.transMat`,
  `Papers.arxiv_2412_14002.bellmanMat`, `Papers.arxiv_2412_14002.bellmanNormalMat`,
  `Papers.arxiv_2412_14002.trivial_nullspace_gammaP_sub_xi`,
  `Papers.arxiv_2412_14002.posDef_bellmanNormalMat`,
  `Papers.arxiv_2412_14002.exists_cholesky_bellmanNormalMat`.
- `Papers.arxiv_2412_14002.regMdpPrimalObj`, `Papers.arxiv_2412_14002.regMdpLagrangian`,
  `Papers.arxiv_2412_14002.regMdpLagrangian_minimizer`,
  `Papers.arxiv_2412_14002.regMdpDualKappa`,
  `Papers.arxiv_2412_14002.regMdpVMaximizer`, `Papers.arxiv_2412_14002.regMdpPhiMaximizer`,
  `Papers.arxiv_2412_14002.regMdpPrimalFromDual`, `Papers.arxiv_2412_14002.regMdpAdvantage`,
  `Papers.arxiv_2412_14002.regMdpDualKappa_weak_duality`.
- `Papers.arxiv_2412_14002.polytopicDualQPObj`,
  `Papers.arxiv_2412_14002.polytopic_proj_from_dual_qp`.
- `Papers.arxiv_2412_14002.qrpiStep`, `Papers.arxiv_2412_14002.qrpiIter`,
  `Papers.arxiv_2412_14002.exactOsCmdpStep`, `Papers.arxiv_2412_14002.exactOsCmdpIter`,
  `Papers.arxiv_2412_14002.relaxedOsCmdpStep`, `Papers.arxiv_2412_14002.relaxedOsCmdpIter`,
  `Papers.arxiv_2412_14002.osCmdpInexactStep`, `Papers.arxiv_2412_14002.osCmdpInexactIter`.

## Source correspondence

Corresponds to `oscmdp_arxiv.tex`:
- Section III, Equations (8)–(13) & Figure 1 (lines 323–486): `regMdpPrimalObj`,
  `regMdpDualKappa`, `regMdpVMaximizer`, `regMdpPhiMaximizer`, `regMdpPrimalFromDual`,
  `regMdpAdvantage`, `qrpiStep`, `qrpiIter`.
- Section III.B, Equation (14) & lines 501–513: `constraintProj`, `polytopicDualQPObj`,
  `polytopic_proj_from_dual_qp`.
- Section III.C, Algorithm 1 (lines 515–579) & Section VI relaxation (lines 835–843):
  `osCmdpInexactIter`, `exactOsCmdpIter`, `relaxedOsCmdpIter`.
- Appendix A, Equations (21)–(22), Lemma 1 (`\label{lemma:trivial_nullspace}`, lines 1093–1163):
  `regMdpLagrangian`, `regMdpLagrangian_minimizer`, `trivial_nullspace_gammaP_sub_xi`.

## Formalization Notes

All definitions and statements in this module faithfully formalize Section III and Appendix A of
the source.
-/

public section

noncomputable section

open scoped BigOperators NNReal InnerProductSpace Matrix
open Filter Set

namespace Papers.arxiv_2412_14002

section FlowOperators

/-- State-action indicator matrix $\Xi \in \mathbb{R}^{(S \times A) \times S}$ with
$\Xi_{(s,a), s'} = 1_{s = s'}$, so $\Xi^\top d$ sums $d(s, \cdot)$ over $a \in \mathcal{A}$. -/
@[expose] def xiMat (S A : Type*) [DecidableEq S] : Matrix (S × A) S ℝ :=
  fun sa s' ↦ if sa.1 = s' then 1 else 0

/-- Matrix-vector action of $\Xi$ as a continuous linear map $\mathbb{R}^S \to \mathbb{R}^{SA}$. -/
@[expose] def xiOp (S A : Type*) [Fintype S] [Fintype A] [DecidableEq S] :
    StateSpace S →L[ℝ] StateActionSpace S A :=
  ((xiMat S A).toEuclideanLin).toContinuousLinearMap

variable {S A : Type*} [Fintype S] [Fintype A]

omit [Fintype S] [Fintype A] in
@[simp]
lemma xiMat_apply [DecidableEq S] (sa : S × A) (s' : S) :
    xiMat S A sa s' = if sa.1 = s' then 1 else 0 := rfl

lemma xiOp_apply [DecidableEq S] (V : StateSpace S) (sa : S × A) :
    (xiOp S A V).ofLp sa = V.ofLp sa.1 := by
  change ((xiMat S A).toLpLin 2 2 V).ofLp sa = V.ofLp sa.1
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp]
  simp only [Matrix.mulVec, dotProduct, xiMat_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

lemma xiOp_adjoint_apply [DecidableEq S] (d : StateActionSpace S A) (s' : S) :
    ((xiOp S A).adjoint d).ofLp s' = ∑ a : A, d.ofLp (s', a) := by
  classical
  have hadj : (xiOp S A).adjoint = ((xiMat S A)ᵀ.toEuclideanLin).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℝ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_left]
    simpa [xiOp, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.inner_toEuclideanLin_eq_inner_transpose (xiMat S A) x y)
  rw [hadj]
  change ((xiMat S A)ᵀ.toLpLin 2 2 d).ofLp s' = ∑ a : A, d.ofLp (s', a)
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, xiMat_apply,
    Fintype.sum_prod_type]
  have hrow : ∀ s : S,
      (∑ a : A, (if s = s' then (1 : ℝ) else 0) * d.ofLp (s, a)) =
        if s = s' then ∑ a : A, d.ofLp (s', a) else 0 := by
    intro s
    by_cases hs : s = s'
    · subst hs; simp
    · simp [hs]
  simp_rw [hrow]
  simp

variable [Nonempty S] [Nonempty A]

/-- Transition matrix $P \in \mathbb{R}^{(S \times A) \times S}$ with entries
$P_{(s,a), s'} = P(s' \mid s, a)$. -/
@[expose] def transMat (M : TabularMDP S A) : Matrix (S × A) S ℝ :=
  fun sa s' ↦ (M.P sa.1 sa.2 s').toReal

@[simp]
lemma transMat_apply (M : TabularMDP S A) (sa : S × A) (s' : S) :
    transMat M sa s' = (M.P sa.1 sa.2 s').toReal := rfl

/-- Bellman operator matrix $B = \gamma P - \Xi \in \mathbb{R}^{(S \times A) \times S}$. -/
@[expose] def bellmanMat [DecidableEq S] (M : TabularMDP S A) : Matrix (S × A) S ℝ :=
  M.γ • transMat M - xiMat S A

@[simp]
lemma bellmanMat_apply [DecidableEq S] (M : TabularMDP S A) (sa : S × A) (s' : S) :
    bellmanMat M sa s' = M.γ * (M.P sa.1 sa.2 s').toReal - (if sa.1 = s' then 1 else 0) :=
  rfl

/-- Matrix-vector action of $P$ as a continuous linear map $\mathbb{R}^S \to \mathbb{R}^{SA}$. -/
@[expose] def transOp [DecidableEq S] (M : TabularMDP S A) :
    StateSpace S →L[ℝ] StateActionSpace S A :=
  ((transMat M).toEuclideanLin).toContinuousLinearMap

lemma transOp_apply [DecidableEq S] (M : TabularMDP S A) (V : StateSpace S) (sa : S × A) :
    (transOp M V).ofLp sa = ∑ s' : S, (M.P sa.1 sa.2 s').toReal * V.ofLp s' := by
  change ((transMat M).toLpLin 2 2 V).ofLp sa = _
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp]
  rfl

/-- Continuous linear map $B = \gamma P - \Xi : \mathbb{R}^S \to \mathbb{R}^{SA}$. -/
@[expose] def bellmanMatOp [DecidableEq S] (M : TabularMDP S A) :
    StateSpace S →L[ℝ] StateActionSpace S A :=
  ((bellmanMat M).toEuclideanLin).toContinuousLinearMap

lemma bellmanMatOp_eq [DecidableEq S] (M : TabularMDP S A) :
    bellmanMatOp M = M.γ • transOp M - xiOp S A := by
  ext V sa
  rw [sub_apply, smul_apply, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  change ((bellmanMat M).toLpLin 2 2 V).ofLp sa =
    M.γ * ((transMat M).toLpLin 2 2 V).ofLp sa - ((xiMat S A).toLpLin 2 2 V).ofLp sa
  rw [Matrix.toLpLin_apply, Matrix.toLpLin_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    WithLp.ofLp_toLp, WithLp.ofLp_toLp]
  simp [bellmanMat, Matrix.sub_mulVec, Matrix.smul_mulVec]

lemma bellmanMatOp_apply [DecidableEq S] (M : TabularMDP S A) (V : StateSpace S) (sa : S × A) :
    (bellmanMatOp M V).ofLp sa =
      M.γ * (∑ s' : S, (M.P sa.1 sa.2 s').toReal * V.ofLp s') - V.ofLp sa.1 := by
  rw [bellmanMatOp_eq, sub_apply, smul_apply, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, transOp_apply, xiOp_apply]

lemma transOp_adjoint_apply [DecidableEq S] (M : TabularMDP S A)
    (d : StateActionSpace S A) (s' : S) :
    ((transOp M).adjoint d).ofLp s' =
      ∑ s : S, ∑ a : A, d.ofLp (s, a) * (M.P s a s').toReal := by
  classical
  have hadj : (transOp M).adjoint = ((transMat M)ᵀ.toEuclideanLin).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℝ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_left]
    simpa [transOp, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.inner_toEuclideanLin_eq_inner_transpose (transMat M) x y)
  rw [hadj]
  change ((transMat M)ᵀ.toLpLin 2 2 d).ofLp s' =
    ∑ s : S, ∑ a : A, d.ofLp (s, a) * (M.P s a s').toReal
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, transMat_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  ring

lemma bellmanMatOp_adjoint_apply [DecidableEq S] (M : TabularMDP S A)
    (d : StateActionSpace S A) (s' : S) :
    ((bellmanMatOp M).adjoint d).ofLp s' =
      M.γ * (∑ s : S, ∑ a : A, d.ofLp (s, a) * (M.P s a s').toReal) -
        ∑ a : A, d.ofLp (s', a) := by
  rw [bellmanMatOp_eq, map_sub, map_smul, sub_apply, smul_apply, WithLp.ofLp_sub,
    WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, transOp_adjoint_apply,
    xiOp_adjoint_apply]

/-- Occupancy polytope characterization via matrix adjoints:
$d \in \mathcal{D} \iff d \ge 0 \land (\gamma P - \Xi)^\top d + (1 - \gamma)\rho = 0$. -/
theorem mem_occupancySet_iff_adjoint [DecidableEq S] (M : TabularMDP S A)
    (d : StateActionSpace S A) :
    d ∈ occupancySet M ↔
      (∀ sa : S × A, 0 ≤ d.ofLp sa) ∧
        (bellmanMatOp M).adjoint d + (1 - M.γ) • initDistVec M = 0 := by
  rw [mem_occupancySet_iff]
  refine and_congr Iff.rfl ?_
  constructor
  · intro hbal
    ext s'
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      WithLp.ofLp_zero, Pi.zero_apply, bellmanMatOp_adjoint_apply, ofLp_initDistVec]
    linarith [hbal s']
  · intro heq s'
    have h := congrFun (congrArg WithLp.ofLp heq) s'
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      WithLp.ofLp_zero, Pi.zero_apply, bellmanMatOp_adjoint_apply, ofLp_initDistVec] at h
    linarith

lemma bellmanMatOp_inner [DecidableEq S] (M : TabularMDP S A)
    (d : StateActionSpace S A) (V : StateSpace S) :
    ⟪bellmanMatOp M V, d⟫_ℝ = ⟪V, (bellmanMatOp M).adjoint d⟫_ℝ :=
  ((bellmanMatOp M).adjoint_inner_right V d).symm

/-- **Lemma 1 (`lemma:trivial_nullspace`)**: for any tabular MDP with $\gamma \in (0, 1)$, the
matrix $\gamma P - \Xi \in \mathbb{R}^{SA \times S}$ has trivial nullspace:
$(\gamma P - \Xi) V = 0 \implies V = 0$. -/
theorem trivial_nullspace_gammaP_sub_xi [DecidableEq S] (M : TabularMDP S A)
    {V : StateSpace S} (hV : bellmanMatOp M V = 0) : V = 0 := by
  let a₀ : A := Classical.arbitrary A
  let d₀ : S → A := fun _ ↦ a₀
  have hfix : ProbabilityTheory.policyBellmanOp M.P (fun _ _ ↦ (0 : ℝ)) M.γ d₀ V.ofLp =
      V.ofLp := by
    ext s
    rw [ProbabilityTheory.policyBellmanOp_apply, ProbabilityTheory.bellmanActionVal_def, zero_add]
    have h0 := congrFun (congrArg WithLp.ofLp hV) (s, a₀)
    rw [bellmanMatOp_apply, WithLp.ofLp_zero, Pi.zero_apply, sub_eq_zero] at h0
    exact h0
  have hval :=
    ProbabilityTheory.policyValue_unique M.P (fun _ _ ↦ (0 : ℝ)) M.hγ_nonneg M.hγ_lt d₀ hfix
  have hzero : ProbabilityTheory.policyBellmanOp M.P (fun _ _ ↦ (0 : ℝ)) M.γ d₀ (0 : S → ℝ) =
      (0 : S → ℝ) := by
    ext s
    simp [ProbabilityTheory.policyBellmanOp_apply, ProbabilityTheory.bellmanActionVal_def]
  have hval0 :=
    ProbabilityTheory.policyValue_unique M.P (fun _ _ ↦ (0 : ℝ)) M.hγ_nonneg M.hγ_lt d₀ hzero
  have hV_fun : V.ofLp = (0 : S → ℝ) := hval.trans hval0.symm
  ext s
  exact congrFun hV_fun s

/-- Injection of `bellmanMatOp M`: $(\gamma P - \Xi) V_1 = (\gamma P - \Xi) V_2 \implies
V_1 = V_2$. -/
theorem bellmanMatOp_injective [DecidableEq S] (M : TabularMDP S A) :
    Function.Injective (bellmanMatOp M) := by
  intro V₁ V₂ h
  have hsub : bellmanMatOp M (V₁ - V₂) = 0 := by
    rw [map_sub, h, sub_self]
  exact sub_eq_zero.mp (trivial_nullspace_gammaP_sub_xi M hsub)

/-- Normal matrix $N = (\gamma P - \Xi)^\top (\gamma P - \Xi) \in \mathbb{R}^{S \times S}$. -/
@[expose] def bellmanNormalMat [DecidableEq S] (M : TabularMDP S A) : Matrix S S ℝ :=
  (bellmanMat M)ᵀ * bellmanMat M

lemma bellmanNormalMat_isSymm [DecidableEq S] (M : TabularMDP S A) :
    (bellmanNormalMat M).IsSymm := by
  simpa [bellmanNormalMat, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.posSemidef_conjTranspose_mul_self (bellmanMat M)).isHermitian

lemma bellmanNormalMat_toEuclideanLin [DecidableEq S] (M : TabularMDP S A)
    (V : StateSpace S) :
    (bellmanNormalMat M).toEuclideanLin V = (bellmanMatOp M).adjoint (bellmanMatOp M V) := by
  classical
  apply ext_inner_right ℝ
  intro U
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪(bellmanNormalMat M).toEuclideanLin V, U⟫_ℝ =
    ⟪(bellmanMat M).toEuclideanLin V, (bellmanMat M).toEuclideanLin U⟫_ℝ
  rw [bellmanNormalMat, Matrix.mul_toEuclideanLin_apply]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.inner_toEuclideanLin_eq_inner_transpose
      (bellmanMat M) ((bellmanMat M).toEuclideanLin V) U).symm

/-- Positive definiteness of $(\gamma P - \Xi)^\top (\gamma P - \Xi)$ (Section V, lines 813–816). -/
theorem posDef_bellmanNormalMat [DecidableEq S] (M : TabularMDP S A) :
    (bellmanNormalMat M).PosDef := by
  refine Matrix.PosDef.conjTranspose_mul_self (bellmanMat M) ?_
  intro x y hxy
  let Vx : StateSpace S := WithLp.toLp 2 x
  let Vy : StateSpace S := WithLp.toLp 2 y
  have hBx : bellmanMatOp M Vx = bellmanMatOp M Vy := by
    change (bellmanMat M).toEuclideanLin Vx = (bellmanMat M).toEuclideanLin Vy
    ext sa
    change ((bellmanMat M).toLpLin 2 2 Vx).ofLp sa = ((bellmanMat M).toLpLin 2 2 Vy).ofLp sa
    rw [Matrix.toLpLin_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp]
    exact congrFun hxy sa
  have hVxy : Vx = Vy := bellmanMatOp_injective M hBx
  exact congrArg WithLp.ofLp hVxy

lemma bellmanNormalMat_det_ne_zero [DecidableEq S] (M : TabularMDP S A) :
    (bellmanNormalMat M).det ≠ 0 :=
  (posDef_bellmanNormalMat M).det_pos.ne'

/-- Cholesky lower-triangular factorization $L L^\top = (\gamma P - \Xi)^\top (\gamma P - \Xi)$
guaranteed by positive definiteness (Section V, lines 813–816). -/
theorem exists_cholesky_bellmanNormalMat [LinearOrder S] (M : TabularMDP S A) :
    ∃ L : Matrix S S ℝ,
      L.IsLowerTriangular ∧ (∀ s : S, 0 ≤ L s s) ∧ L * Lᵀ = bellmanNormalMat M := by
  obtain ⟨L, htri, hdiag, hmul⟩ :=
    (posDef_bellmanNormalMat M).posSemidef.exists_isLowerTriangular_mul_transpose_self
  exact ⟨L, htri, hdiag, hmul.symm⟩

/-- Inverse of the normal operator $((\gamma P - \Xi)^\top (\gamma P - \Xi))^{-1}$ on
`StateSpace S`. -/
@[expose] def bellmanNormalInvOp [DecidableEq S] (M : TabularMDP S A) :
    StateSpace S →L[ℝ] StateSpace S :=
  ((bellmanNormalMat M)⁻¹.toEuclideanLin).toContinuousLinearMap

lemma bellmanNormalOp_bellmanNormalInvOp [DecidableEq S] (M : TabularMDP S A)
    (y : StateSpace S) :
    (bellmanMatOp M).adjoint (bellmanMatOp M (bellmanNormalInvOp M y)) = y := by
  rw [← bellmanNormalMat_toEuclideanLin]
  change Matrix.toEuclideanCLM (𝕜 := ℝ) (bellmanNormalMat M)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (bellmanNormalMat M)⁻¹ y) = y
  exact Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply
    (bellmanNormalMat_det_ne_zero M) y

lemma bellmanNormalInvOp_bellmanNormalOp [DecidableEq S] (M : TabularMDP S A)
    (V : StateSpace S) :
    bellmanNormalInvOp M ((bellmanMatOp M).adjoint (bellmanMatOp M V)) = V := by
  rw [← bellmanNormalMat_toEuclideanLin]
  have hdet : IsUnit (bellmanNormalMat M).det := (bellmanNormalMat_det_ne_zero M).isUnit
  have h1 : (1 : Matrix S S ℝ).toEuclideanLin V = V := by
    ext s
    change ((1 : Matrix S S ℝ).toLpLin 2 2 V).ofLp s = V.ofLp s
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.one_mulVec]
  dsimp only [bellmanNormalInvOp, LinearMap.coe_toContinuousLinearMap']
  rw [← Matrix.mul_toEuclideanLin_apply, Matrix.nonsing_inv_mul _ hdet, h1]

lemma bellmanNormalInvOp_apply_unique [DecidableEq S] (M : TabularMDP S A)
    {V rhs : StateSpace S}
    (h : (bellmanMatOp M).adjoint (bellmanMatOp M V) = rhs) :
    V = bellmanNormalInvOp M rhs := by
  subst h
  exact (bellmanNormalInvOp_bellmanNormalOp M V).symm

end FlowOperators

section RegularizedMDP

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]

/-- Primal objective of the quadratically regularized MDP (Equation (9a)):
$d \mapsto \langle c, d \rangle + \frac{1}{2\sigma} \|d - w_k\|^2$. -/
@[expose] def regMdpPrimalObj (M : TabularMDP S A) (σ : ℝ≥0) (w d : StateActionSpace S A) : ℝ :=
  ⟪costVec M, d⟫_ℝ + (1 / (2 * (σ : ℝ))) * ‖d - w‖ ^ 2

/-- Lagrangian of the quadratically regularized MDP (Equation (21)):
$\mathcal{L}(d; V, \varphi) = \langle c + (\gamma P - \Xi) V, d \rangle +
(1 - \gamma)\langle \rho, V \rangle + \frac{1}{2\sigma}\|d - w\|^2 - \langle \varphi, d \rangle$. -/
@[expose] def regMdpLagrangian [DecidableEq S] (M : TabularMDP S A) (σ : ℝ≥0)
    (w d : StateActionSpace S A) (V : StateSpace S) (φ : StateActionSpace S A) : ℝ :=
  ⟪costVec M + bellmanMatOp M V, d⟫_ℝ + (1 - M.γ) * ⟪initDistVec M, V⟫_ℝ +
    (1 / (2 * (σ : ℝ))) * ‖d - w‖ ^ 2 - ⟪φ, d⟫_ℝ

/-- Unique unconstrained $d$-minimizer of $\mathcal{L}(\cdot; V, \varphi)$ (Equation (22)):
$d(V, \varphi) = w + \sigma (-c - (\gamma P - \Xi) V + \varphi)$. -/
@[expose] def regMdpLagrangianMinimizer [DecidableEq S] (M : TabularMDP S A) (σ : ℝ≥0)
    (w : StateActionSpace S A) (V : StateSpace S) (φ : StateActionSpace S A) :
    StateActionSpace S A :=
  w + (σ : ℝ) • (-(costVec M) - bellmanMatOp M V + φ)

/-- Exact quadratic completion identity showing `regMdpLagrangianMinimizer` globally minimizes
`regMdpLagrangian` over $d \in \mathbb{R}^{SA}$ with minimum value `regMdpDualKappa`. -/
@[expose] def regMdpDualKappa [DecidableEq S] (M : TabularMDP S A) (σ : ℝ≥0)
    (w : StateActionSpace S A) (V : StateSpace S) (φ : StateActionSpace S A) : ℝ :=
  -((σ : ℝ) / 2) * ‖costVec M + bellmanMatOp M V - φ‖ ^ 2 +
    ⟪w, costVec M + bellmanMatOp M V - φ⟫_ℝ + (1 - M.γ) * ⟪initDistVec M, V⟫_ℝ

lemma regMdpLagrangian_eq_dualKappa_add_sq [DecidableEq S] (M : TabularMDP S A)
    {σ : ℝ≥0} (hσ : 0 < σ)
    (w d : StateActionSpace S A) (V : StateSpace S) (φ : StateActionSpace S A) :
    regMdpLagrangian M σ w d V φ =
      regMdpDualKappa M σ w V φ +
        (1 / (2 * (σ : ℝ))) * ‖d - regMdpLagrangianMinimizer M σ w V φ‖ ^ 2 := by
  have hσ_pos : (0 : ℝ) < σ := NNReal.coe_pos.2 hσ
  have hσ_ne : (σ : ℝ) ≠ 0 := hσ_pos.ne'
  let q : StateActionSpace S A := costVec M + bellmanMatOp M V - φ
  let dHat : StateActionSpace S A := regMdpLagrangianMinimizer M σ w V φ
  have hd_sub : d - w = (d - dHat) - (σ : ℝ) • q := by
    dsimp only [dHat, q, regMdpLagrangianMinimizer]; module
  have hnorm_dw : ‖d - w‖ ^ 2 =
      ‖d - dHat‖ ^ 2 - 2 * (σ : ℝ) * ⟪d - dHat, q⟫_ℝ + (σ : ℝ) ^ 2 * ‖q‖ ^ 2 := by
    rw [hd_sub, norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg hσ_pos.le, mul_pow]
    ring
  have hd_inner : ⟪q, d⟫_ℝ = ⟪q, d - dHat⟫_ℝ + ⟪q, w⟫_ℝ - (σ : ℝ) * ‖q‖ ^ 2 := by
    have hd_eq : d = (d - dHat) + w - (σ : ℝ) • q := by
      dsimp only [dHat, q, regMdpLagrangianMinimizer]; module
    conv_lhs => rw [hd_eq]
    rw [inner_sub_right, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
  have hlag : regMdpLagrangian M σ w d V φ =
      ⟪q, d⟫_ℝ + (1 - M.γ) * ⟪initDistVec M, V⟫_ℝ + (1 / (2 * (σ : ℝ))) * ‖d - w‖ ^ 2 := by
    dsimp only [regMdpLagrangian, q]
    rw [inner_sub_left]
    ring
  rw [hlag, hd_inner, hnorm_dw]
  dsimp only [regMdpDualKappa, dHat]
  change ⟪q, d - regMdpLagrangianMinimizer M σ w V φ⟫_ℝ + ⟪q, w⟫_ℝ - (σ : ℝ) * ‖q‖ ^ 2 +
      (1 - M.γ) * ⟪initDistVec M, V⟫_ℝ +
      (1 / (2 * (σ : ℝ))) *
        (‖d - regMdpLagrangianMinimizer M σ w V φ‖ ^ 2 -
          2 * (σ : ℝ) * ⟪d - regMdpLagrangianMinimizer M σ w V φ, q⟫_ℝ + (σ : ℝ) ^ 2 * ‖q‖ ^ 2) =
    -((σ : ℝ) / 2) * ‖q‖ ^ 2 + ⟪w, q⟫_ℝ + (1 - M.γ) * ⟪initDistVec M, V⟫_ℝ +
      (1 / (2 * (σ : ℝ))) * ‖d - regMdpLagrangianMinimizer M σ w V φ‖ ^ 2
  rw [real_inner_comm (d - regMdpLagrangianMinimizer M σ w V φ) q, real_inner_comm w q]
  field_simp [hσ_ne]
  ring

theorem regMdpLagrangian_minimizer [DecidableEq S] (M : TabularMDP S A)
    {σ : ℝ≥0} (hσ : 0 < σ)
    (w : StateActionSpace S A) (V : StateSpace S) (φ : StateActionSpace S A) :
    IsMinOn (fun d ↦ regMdpLagrangian M σ w d V φ) Set.univ
      (regMdpLagrangianMinimizer M σ w V φ) ∧
      regMdpLagrangian M σ w (regMdpLagrangianMinimizer M σ w V φ) V φ =
        regMdpDualKappa M σ w V φ := by
  refine ⟨isMinOn_iff.mpr fun d _ ↦ ?_, ?_⟩
  · rw [regMdpLagrangian_eq_dualKappa_add_sq M hσ w d V φ,
      regMdpLagrangian_eq_dualKappa_add_sq M hσ w _ V φ]
    simp only [sub_self, norm_zero, sq, mul_zero, add_zero, le_add_iff_nonneg_right]
    positivity
  · rw [regMdpLagrangian_eq_dualKappa_add_sq M hσ w _ V φ]
    simp

/-- Weak duality for the regularized MDP: for any $d \in \mathcal{D}$, $V \in \mathbb{R}^S$,
and $\varphi \in \mathbb{R}_{\ge 0}^{SA}$, $\kappa(V, \varphi) \le c^\top d + \frac{1}{2\sigma}
\|d - w\|^2$. -/
theorem regMdpDualKappa_weak_duality [DecidableEq S] (M : TabularMDP S A)
    {σ : ℝ≥0} (hσ : 0 < σ)
    (w : StateActionSpace S A) {d : StateActionSpace S A} (hd : d ∈ occupancySet M)
    (V : StateSpace S) {φ : StateActionSpace S A} (hφ : ∀ sa, 0 ≤ φ.ofLp sa) :
    regMdpDualKappa M σ w V φ ≤ regMdpPrimalObj M σ w d := by
  have hmin : regMdpLagrangian M σ w (regMdpLagrangianMinimizer M σ w V φ) V φ ≤
      regMdpLagrangian M σ w d V φ :=
    (regMdpLagrangian_minimizer M hσ w V φ).1 (Set.mem_univ d)
  rw [(regMdpLagrangian_minimizer M hσ w V φ).2] at hmin
  have hflow := (mem_occupancySet_iff_adjoint M d).mp hd
  have hVflow : ⟪bellmanMatOp M V, d⟫_ℝ + (1 - M.γ) * ⟪initDistVec M, V⟫_ℝ = 0 := by
    have h0 : ⟪V, (bellmanMatOp M).adjoint d + (1 - M.γ) • initDistVec M⟫_ℝ = 0 := by
      rw [hflow.2, inner_zero_right]
    have hcomm : ⟪V, initDistVec M⟫_ℝ = ⟪initDistVec M, V⟫_ℝ := real_inner_comm _ _
    rw [bellmanMatOp_inner]
    rw [inner_add_right, real_inner_smul_right, hcomm] at h0
    exact h0
  have hφd : 0 ≤ ⟪φ, d⟫_ℝ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_nonneg fun sa _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    exact mul_nonneg (hflow.1 sa) (hφ sa)
  have hlag_le : regMdpLagrangian M σ w d V φ ≤ regMdpPrimalObj M σ w d := by
    dsimp only [regMdpLagrangian, regMdpPrimalObj]
    rw [inner_add_left]
    linarith
  exact hmin.trans hlag_le

/-- Optimal value update $V(\varphi)$ maximizing $V \mapsto \kappa(V, \varphi)$ (Equation (11) /
Equation (14a)):
$V(\varphi) = (B^\top B)^{-1} \left( B^\top (w / \sigma - c + \varphi) +
\frac{1 - \gamma}{\sigma} \rho \right)$ where $B = \gamma P - \Xi$. -/
@[expose] def regMdpVMaximizer [DecidableEq S] (M : TabularMDP S A) (σ : ℝ≥0)
    (w φ : StateActionSpace S A) : StateSpace S :=
  bellmanNormalInvOp M
    ((bellmanMatOp M).adjoint ((σ : ℝ)⁻¹ • w - costVec M + φ) +
      ((1 - M.γ) / (σ : ℝ)) • initDistVec M)

/-- Normal-equation identity characterizing `regMdpVMaximizer`:
$B^\top B V(\varphi) = B^\top (\sigma^{-1} w - c + \varphi) + \sigma^{-1}(1 - \gamma)\rho$. -/
lemma regMdpVMaximizer_normal_eq [DecidableEq S] (M : TabularMDP S A) (σ : ℝ≥0)
    (w φ : StateActionSpace S A) :
    (bellmanMatOp M).adjoint (bellmanMatOp M (regMdpVMaximizer M σ w φ)) =
      (bellmanMatOp M).adjoint ((σ : ℝ)⁻¹ • w - costVec M + φ) +
        ((1 - M.γ) / (σ : ℝ)) • initDistVec M :=
  bellmanNormalOp_bellmanNormalInvOp M _

/-- Exact quadratic optimality showing `regMdpVMaximizer` uniquely maximizes
$V \mapsto \kappa(V, \varphi)$ over $V \in \mathbb{R}^S$. -/
theorem regMdpVMaximizer_isMaxOn [DecidableEq S] (M : TabularMDP S A)
    {σ : ℝ≥0} (hσ : 0 < σ) (w φ : StateActionSpace S A) :
    IsMaxOn (fun V ↦ regMdpDualKappa M σ w V φ) Set.univ (regMdpVMaximizer M σ w φ) := by
  have hσ_pos : (0 : ℝ) < σ := NNReal.coe_pos.2 hσ
  have hσ_ne : (σ : ℝ) ≠ 0 := hσ_pos.ne'
  set VStar : StateSpace S := regMdpVMaximizer M σ w φ
  have hnorm : (bellmanMatOp M).adjoint (bellmanMatOp M VStar) =
      (bellmanMatOp M).adjoint ((σ : ℝ)⁻¹ • w - costVec M + φ) +
        ((1 - M.γ) / (σ : ℝ)) • initDistVec M :=
    regMdpVMaximizer_normal_eq M σ w φ
  refine isMaxOn_iff.mpr fun V _ ↦ ?_
  let r : StateActionSpace S A := costVec M + bellmanMatOp M VStar - φ
  let h : StateActionSpace S A := bellmanMatOp M (V - VStar)
  have hsplit : costVec M + bellmanMatOp M V - φ = r + h := by
    dsimp only [r, h]; rw [map_sub]; abel
  have hlin_zero : -((σ : ℝ) * ⟪r, h⟫_ℝ) + ⟪w, h⟫_ℝ +
      (1 - M.γ) * ⟪initDistVec M, V - VStar⟫_ℝ = 0 := by
    have hstat : ⟪(σ : ℝ) • r - w, bellmanMatOp M (V - VStar)⟫_ℝ -
        (1 - M.γ) * ⟪initDistVec M, V - VStar⟫_ℝ = 0 := by
      have hadj : ⟪(σ : ℝ) • r - w, bellmanMatOp M (V - VStar)⟫_ℝ =
          (σ : ℝ) * ⟪V - VStar, (bellmanMatOp M).adjoint
            (costVec M + bellmanMatOp M VStar - φ - (σ : ℝ)⁻¹ • w)⟫_ℝ := by
        have hrw : (σ : ℝ) • r - w =
            (σ : ℝ) • (costVec M + bellmanMatOp M VStar - φ - (σ : ℝ)⁻¹ • w) := by
          dsimp only [r]; rw [smul_sub, smul_sub, smul_inv_smul₀ hσ_ne]; module
        rw [hrw, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_right,
          real_inner_comm]
      rw [hadj]
      have hdiff : (bellmanMatOp M).adjoint
            (costVec M + bellmanMatOp M VStar - φ - (σ : ℝ)⁻¹ • w) =
          ((1 - M.γ) / (σ : ℝ)) • initDistVec M := by
        rw [show costVec M + bellmanMatOp M VStar - φ - (σ : ℝ)⁻¹ • w =
            bellmanMatOp M VStar - ((σ : ℝ)⁻¹ • w - costVec M + φ) by abel,
          map_sub, hnorm]
        abel
      rw [hdiff, real_inner_smul_right, real_inner_comm (V - VStar) (initDistVec M)]
      field_simp [hσ_ne]
      ring
    dsimp only [h]
    rw [inner_sub_left, real_inner_smul_left] at hstat
    linarith
  have hκ_sub : regMdpDualKappa M σ w VStar φ - regMdpDualKappa M σ w V φ =
      ((σ : ℝ) / 2) * ‖h‖ ^ 2 := by
    dsimp only [regMdpDualKappa]
    rw [hsplit, norm_add_sq_real, inner_add_right]
    have hV_eq : ⟪initDistVec M, V⟫_ℝ =
        ⟪initDistVec M, VStar⟫_ℝ + ⟪initDistVec M, V - VStar⟫_ℝ := by
      rw [← inner_add_right, add_sub_cancel]
    rw [hV_eq]
    change (-((σ : ℝ) / 2) * ‖r‖ ^ 2 + ⟪w, r⟫_ℝ + (1 - M.γ) * ⟪initDistVec M, VStar⟫_ℝ) -
        (-((σ : ℝ) / 2) * (‖r‖ ^ 2 + 2 * ⟪r, h⟫_ℝ + ‖h‖ ^ 2) + (⟪w, r⟫_ℝ + ⟪w, h⟫_ℝ) +
          (1 - M.γ) * (⟪initDistVec M, VStar⟫_ℝ + ⟪initDistVec M, V - VStar⟫_ℝ)) =
      ((σ : ℝ) / 2) * ‖h‖ ^ 2
    linarith
  have hnn : 0 ≤ ((σ : ℝ) / 2) * ‖h‖ ^ 2 := by positivity
  linarith

/-- Advantage-like operator (lines 436–441):
$A(V) = c + (\gamma P - \Xi) V - \frac{1}{\sigma} w_k$. -/
@[expose] def regMdpAdvantage [DecidableEq S] (M : TabularMDP S A) (σ : ℝ≥0)
    (w : StateActionSpace S A) (V : StateSpace S) : StateActionSpace S A :=
  costVec M + bellmanMatOp M V - (σ : ℝ)⁻¹ • w

lemma regMdpAdvantage_apply [DecidableEq S] (M : TabularMDP S A) (σ : ℝ≥0)
    (w : StateActionSpace S A) (V : StateSpace S) (sa : S × A) :
    (regMdpAdvantage M σ w V).ofLp sa =
      M.c sa.1 sa.2 + M.γ * (∑ s' : S, (M.P sa.1 sa.2 s').toReal * V.ofLp s') - V.ofLp sa.1 -
        (σ : ℝ)⁻¹ * w.ofLp sa := by
  simp only [regMdpAdvantage, WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofLp_costVec]
  rw [bellmanMatOp_apply]
  ring

/-- Optimal dual occupancy update $\varphi(V) = \max(A(V), 0)$ (Equation (12) / Equation (14b)). -/
@[expose] def regMdpPhiMaximizer [DecidableEq S] (M : TabularMDP S A) (σ : ℝ≥0)
    (w : StateActionSpace S A) (V : StateSpace S) : StateActionSpace S A :=
  WithLp.toLp 2 (fun sa : S × A ↦ max ((regMdpAdvantage M σ w V).ofLp sa) 0)

@[simp]
lemma ofLp_regMdpPhiMaximizer [DecidableEq S] (M : TabularMDP S A) (σ : ℝ≥0)
    (w : StateActionSpace S A) (V : StateSpace S) (sa : S × A) :
    (regMdpPhiMaximizer M σ w V).ofLp sa =
      max ((regMdpAdvantage M σ w V).ofLp sa) 0 := rfl

lemma regMdpPhiMaximizer_nonneg [DecidableEq S] (M : TabularMDP S A) (σ : ℝ≥0)
    (w : StateActionSpace S A) (V : StateSpace S) (sa : S × A) :
    0 ≤ (regMdpPhiMaximizer M σ w V).ofLp sa :=
  le_max_right _ _

/-- Projection identity showing `regMdpPhiMaximizer` maximizes $\varphi \mapsto \kappa(V, \varphi)$
over the nonnegative orthant $\mathbb{R}_{\ge 0}^{SA}$ (Appendix A, lines 1149–1163). -/
theorem regMdpPhiMaximizer_isMaxOn [DecidableEq S] (M : TabularMDP S A)
    {σ : ℝ≥0} (hσ : 0 < σ) (w : StateActionSpace S A) (V : StateSpace S) :
    IsMaxOn (fun φ ↦ regMdpDualKappa M σ w V φ) {φ : StateActionSpace S A | ∀ sa, 0 ≤ φ.ofLp sa}
      (regMdpPhiMaximizer M σ w V) := by
  have hσ_pos : (0 : ℝ) < σ := NNReal.coe_pos.2 hσ
  have hσ_ne : (σ : ℝ) ≠ 0 := hσ_pos.ne'
  set A_V : StateActionSpace S A := regMdpAdvantage M σ w V
  set φStar : StateActionSpace S A := regMdpPhiMaximizer M σ w V
  have hid : ∀ φ : StateActionSpace S A,
      regMdpDualKappa M σ w V φ =
        -((σ : ℝ) / 2) * ‖φ - A_V‖ ^ 2 + (1 / (2 * (σ : ℝ))) * ‖w‖ ^ 2 +
          (1 - M.γ) * ⟪initDistVec M, V⟫_ℝ := by
    intro φ
    have hsplit : costVec M + bellmanMatOp M V - φ = A_V - φ + (σ : ℝ)⁻¹ • w := by
      dsimp only [A_V, regMdpAdvantage]; abel
    dsimp only [regMdpDualKappa]
    rw [hsplit, norm_add_sq_real, inner_add_right, inner_sub_right, real_inner_smul_right,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ_pos.le), norm_sub_rev φ A_V]
    have hcomm1 : ⟪A_V - φ, w⟫_ℝ = ⟪w, A_V⟫_ℝ - ⟪w, φ⟫_ℝ := by
      rw [real_inner_comm, inner_sub_right]
    have hww : ⟪w, (σ : ℝ)⁻¹ • w⟫_ℝ = (σ : ℝ)⁻¹ * ‖w‖ ^ 2 := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [hcomm1, hww]
    field_simp [hσ_ne]
    ring
  refine isMaxOn_iff.mpr fun φ hφ ↦ ?_
  rw [hid φ, hid φStar]
  have hnorm_le : ‖φStar - A_V‖ ^ 2 ≤ ‖φ - A_V‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun sa _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs, WithLp.ofLp_sub, Pi.sub_apply, φStar,
      ofLp_regMdpPhiMaximizer]
    rcases le_or_gt 0 (A_V.ofLp sa) with ha | ha
    · rw [max_eq_left ha, sub_self, sq]; norm_num; exact sq_nonneg _
    · rw [max_eq_right ha.le, zero_sub]
      have hle0 : (A_V.ofLp sa) ^ 2 ≤ (φ.ofLp sa - A_V.ofLp sa) ^ 2 := by
        nlinarith [hφ sa]
      linarith
  nlinarith

/-- Primal recovery from the regularized value function (Equation (13) / Equation (14c)):
$d(V) = \sigma \max(-A(V), 0)$. -/
@[expose] def regMdpPrimalFromDual [DecidableEq S] (M : TabularMDP S A) (σ : ℝ≥0)
    (w : StateActionSpace S A) (V : StateSpace S) : StateActionSpace S A :=
  (σ : ℝ) • WithLp.toLp 2 (fun sa : S × A ↦ max (-(regMdpAdvantage M σ w V).ofLp sa) 0)

@[simp]
lemma ofLp_regMdpPrimalFromDual [DecidableEq S] (M : TabularMDP S A) (σ : ℝ≥0)
    (w : StateActionSpace S A) (V : StateSpace S) (sa : S × A) :
    (regMdpPrimalFromDual M σ w V).ofLp sa =
      (σ : ℝ) * max (-(regMdpAdvantage M σ w V).ofLp sa) 0 := rfl

lemma regMdpPrimalFromDual_nonneg [DecidableEq S] (M : TabularMDP S A) (σ : ℝ≥0)
    (w : StateActionSpace S A) (V : StateSpace S) (sa : S × A) :
    0 ≤ (regMdpPrimalFromDual M σ w V).ofLp sa :=
  mul_nonneg σ.2 (le_max_right _ _)

/-- **Figure 1 (`subfigure:decomposition_of_advantage`)**: complementarity and recovery relating
$\varphi(V) = \max(A(V), 0)$ and $d(V) = \sigma \max(-A(V), 0)$:
1. $d(V) - \varphi(V)$ recovers $A(V)$ via $\varphi(V) - \sigma^{-1} d(V) = A(V)$;
2. `regMdpPrimalFromDual M σ w V` coincides with
   `regMdpLagrangianMinimizer M σ w V (regMdpPhiMaximizer M σ w V)`;
3. orthogonal complementarity $\langle \varphi(V), d(V) \rangle = 0$ and coordinatewise
   $\varphi(V)_{sa} \cdot d(V)_{sa} = 0$. -/
theorem regMdp_advantage_decomposition [DecidableEq S] (M : TabularMDP S A)
    {σ : ℝ≥0} (hσ : 0 < σ) (w : StateActionSpace S A) (V : StateSpace S) :
    regMdpPrimalFromDual M σ w V =
        regMdpLagrangianMinimizer M σ w V (regMdpPhiMaximizer M σ w V) ∧
      (∀ sa : S × A,
        (regMdpPhiMaximizer M σ w V).ofLp sa * (regMdpPrimalFromDual M σ w V).ofLp sa = 0) ∧
      ⟪regMdpPhiMaximizer M σ w V, regMdpPrimalFromDual M σ w V⟫_ℝ = 0 := by
  have hσ_ne : (σ : ℝ) ≠ 0 := (NNReal.coe_pos.2 hσ).ne'
  have heq : regMdpPrimalFromDual M σ w V =
      regMdpLagrangianMinimizer M σ w V (regMdpPhiMaximizer M σ w V) := by
    ext sa
    simp only [ofLp_regMdpPrimalFromDual, regMdpLagrangianMinimizer, WithLp.ofLp_add,
      WithLp.ofLp_smul, WithLp.ofLp_sub, WithLp.ofLp_neg, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, Pi.neg_apply, smul_eq_mul, ofLp_regMdpPhiMaximizer]
    have hA : (regMdpAdvantage M σ w V).ofLp sa =
        (costVec M).ofLp sa + (bellmanMatOp M V).ofLp sa - (σ : ℝ)⁻¹ * w.ofLp sa := by
      simp [regMdpAdvantage]
    rw [hA]
    rcases le_or_gt 0 ((costVec M).ofLp sa + (bellmanMatOp M V).ofLp sa - (σ : ℝ)⁻¹ * w.ofLp sa)
        with hle | hgt
    · rw [max_eq_right (by linarith), max_eq_left hle, mul_zero]
      field_simp [hσ_ne]; ring
    · rw [max_eq_left (by linarith), max_eq_right hgt.le]
      field_simp [hσ_ne]; ring
  have hcomp : ∀ sa : S × A,
      (regMdpPhiMaximizer M σ w V).ofLp sa * (regMdpPrimalFromDual M σ w V).ofLp sa = 0 := by
    intro sa
    simp only [ofLp_regMdpPhiMaximizer, ofLp_regMdpPrimalFromDual]
    rcases le_or_gt 0 ((regMdpAdvantage M σ w V).ofLp sa) with hle | hgt
    · rw [max_eq_right (neg_nonpos.mpr hle), mul_zero, mul_zero]
    · rw [max_eq_right hgt.le, zero_mul]
  refine ⟨heq, hcomp, ?_⟩
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun sa _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  rw [mul_comm, hcomp sa]

/-- Strong duality optimality check for `(d, V, φ)` in the quadratically regularized MDP:
if $d \in \mathcal{D}$, $\varphi \ge 0$, $d = d(V, \varphi)$, and $\langle \varphi, d \rangle = 0$,
then $d = \mathrm{prox}_{\sigma f}(w)$ and `(V, φ)` solves the dual $\max_{V,
  \varphi \ge 0} \kappa$. -/
theorem proximalMap_cmdpPrimalF_of_dual_pair [DecidableEq S] (M : TabularMDP S A)
    {σ : ℝ≥0} (hσ : 0 < σ)
    (w d : StateActionSpace S A) (V : StateSpace S) (φ : StateActionSpace S A)
    (hdD : d ∈ occupancySet M) (hφ : ∀ sa, 0 ≤ φ.ofLp sa)
    (hd_eq : d = regMdpLagrangianMinimizer M σ w V φ) (hcomp : ⟪φ, d⟫_ℝ = 0) :
    d = TauCeti.proximalMap (cmdpPrimalF M) σ w ∧
      IsMinOn (regMdpPrimalObj M σ w) (occupancySet M) d ∧
      IsMaxOn (fun p : StateSpace S × StateActionSpace S A ↦ regMdpDualKappa M σ w p.1 p.2)
        {p | ∀ sa, 0 ≤ p.2.ofLp sa} (V, φ) := by
  classical
  have hσ_pos : (0 : ℝ) < σ := NNReal.coe_pos.2 hσ
  have hσ_ne : (σ : ℝ) ≠ 0 := hσ_pos.ne'
  have hflow := (mem_occupancySet_iff_adjoint M d).mp hdD
  have hVflow : ⟪bellmanMatOp M V, d⟫_ℝ + (1 - M.γ) * ⟪initDistVec M, V⟫_ℝ = 0 := by
    have h0 : ⟪V, (bellmanMatOp M).adjoint d + (1 - M.γ) • initDistVec M⟫_ℝ = 0 := by
      rw [hflow.2, inner_zero_right]
    have hcomm : ⟪V, initDistVec M⟫_ℝ = ⟪initDistVec M, V⟫_ℝ := real_inner_comm _ _
    rw [bellmanMatOp_inner]
    rw [inner_add_right, real_inner_smul_right, hcomm] at h0
    exact h0
  have hκ_eq_primal : regMdpDualKappa M σ w V φ = regMdpPrimalObj M σ w d := by
    rw [← (regMdpLagrangian_minimizer M hσ w V φ).2, ← hd_eq]
    dsimp only [regMdpLagrangian, regMdpPrimalObj]
    rw [inner_add_left, hcomp, sub_zero]
    linarith
  have hd_min : IsMinOn (regMdpPrimalObj M σ w) (occupancySet M) d := by
    refine isMinOn_iff.mpr fun d' hd' ↦ ?_
    rw [← hκ_eq_primal]
    exact regMdpDualKappa_weak_duality M hσ w hd' V hφ
  have hκ_max :
      IsMaxOn (fun p : StateSpace S × StateActionSpace S A ↦ regMdpDualKappa M σ w p.1 p.2)
        {p | ∀ sa, 0 ≤ p.2.ofLp sa} (V, φ) := by
    refine isMaxOn_iff.mpr fun ⟨V', φ'⟩ hφ' ↦ ?_
    calc regMdpDualKappa M σ w V' φ'
        ≤ regMdpPrimalObj M σ w d := regMdpDualKappa_weak_duality M hσ w hdD V' hφ'
      _ = regMdpDualKappa M σ w V φ := hκ_eq_primal.symm
  have hd_prox : d = TauCeti.proximalMap (cmdpPrimalF M) σ w := by
    rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent
      (isProper_cmdpPrimalF M) (convex_epigraph_cmdpPrimalF M)
      (lowerSemicontinuous_cmdpPrimalF M) hσ,
      TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential
      (isProper_cmdpPrimalF M) (convex_epigraph_cmdpPrimalF M) hσ,
      TauCeti.mem_subdifferential_iff]
    refine ⟨(isProper_cmdpPrimalF M).ne_bot d, by simp [cmdpPrimalF_of_mem M hdD], fun y ↦ ?_⟩
    by_cases hyD : y ∈ occupancySet M
    · simp only [cmdpPrimalF_of_mem M hdD, cmdpPrimalF_of_mem M hyD, innerₗ_apply_apply,
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hgrad : (σ : ℝ)⁻¹ • (w - d) = costVec M + bellmanMatOp M V - φ := by
        have hdw : w - d = (σ : ℝ) • (costVec M + bellmanMatOp M V - φ) := by
          rw [hd_eq]; dsimp only [regMdpLagrangianMinimizer]; module
        rw [hdw, smul_smul, inv_mul_cancel₀ hσ_ne, one_smul]
      have hyflow : ⟪bellmanMatOp M V, y⟫_ℝ + (1 - M.γ) * ⟪initDistVec M, V⟫_ℝ = 0 := by
        have h0 : ⟪V, (bellmanMatOp M).adjoint y + (1 - M.γ) • initDistVec M⟫_ℝ = 0 := by
          rw [((mem_occupancySet_iff_adjoint M y).mp hyD).2, inner_zero_right]
        have hcomm : ⟪V, initDistVec M⟫_ℝ = ⟪initDistVec M, V⟫_ℝ := real_inner_comm _ _
        rw [bellmanMatOp_inner]
        rw [inner_add_right, real_inner_smul_right, hcomm] at h0
        exact h0
      have hφy : 0 ≤ ⟪φ, y⟫_ℝ := by
        rw [PiLp.inner_apply]
        refine Finset.sum_nonneg fun sa _ ↦ ?_
        simp only [RCLike.inner_apply, conj_trivial]
        exact mul_nonneg (((mem_occupancySet_iff_adjoint M y).mp hyD).1 sa) (hφ sa)
      have hBV : ⟪bellmanMatOp M V, y - d⟫_ℝ = 0 := by rw [inner_sub_right]; linarith
      have hφ_yd : ⟪φ, y - d⟫_ℝ = ⟪φ, y⟫_ℝ := by rw [inner_sub_right, hcomp, sub_zero]
      have hcomm1 : ⟪y - d, costVec M + bellmanMatOp M V - φ⟫_ℝ =
          ⟪costVec M + bellmanMatOp M V - φ, y - d⟫_ℝ := real_inner_comm _ _
      have hcomm2 : ⟪costVec M, y - d⟫_ℝ = ⟪y, costVec M⟫_ℝ - ⟪d, costVec M⟫_ℝ := by
        rw [inner_sub_right, real_inner_comm (costVec M) y, real_inner_comm (costVec M) d]
      rw [hgrad, hcomm1, inner_sub_left, inner_add_left, hBV, hφ_yd, hcomm2]
      linarith [real_inner_comm (costVec M) y, real_inner_comm (costVec M) d]
    · simp [cmdpPrimalF_of_notMem M hyD]
  exact ⟨hd_prox, hd_min, hκ_max⟩

end RegularizedMDP

section ConstraintProjection

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]

/-- Euclidean projection onto the closed convex constraint set $\mathcal{C}$ (Equation (14)):
$\mathrm{prox}_{\sigma g}(u) = \mathbb{P}_{\mathcal{C}}(u)$. -/
@[expose] def constraintProj (M : ConstrainedMDP S A) (u : StateActionSpace S A) :
    StateActionSpace S A :=
  GameTheory.hilbertProjection M.C M.hC_nonempty M.hC_closed.isComplete M.hC_convex u

lemma constraintProj_mem (M : ConstrainedMDP S A) (u : StateActionSpace S A) :
    constraintProj M u ∈ M.C :=
  GameTheory.hilbertProjection_mem M.C M.hC_nonempty M.hC_closed.isComplete M.hC_convex u

lemma proximalMap_cmdpPrimalG_eq_constraintProj (M : ConstrainedMDP S A) {σ : ℝ≥0} (hσ : 0 < σ)
    (u : StateActionSpace S A) :
    TauCeti.proximalMap (cmdpPrimalG M) σ u = constraintProj M u := by
  set p := constraintProj M u
  have hpC : p ∈ M.C := constraintProj_mem M u
  symm
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent
    (isProper_cmdpPrimalG M) (convex_epigraph_cmdpPrimalG M)
    (lowerSemicontinuous_cmdpPrimalG M) hσ,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential
    (isProper_cmdpPrimalG M) (convex_epigraph_cmdpPrimalG M) hσ,
    TauCeti.mem_subdifferential_iff]
  refine ⟨(isProper_cmdpPrimalG M).ne_bot p, by simp [cmdpPrimalG_of_mem M hpC], fun y ↦ ?_⟩
  by_cases hyC : y ∈ M.C
  · have hproj := GameTheory.inner_hilbertProjection_le_zero
      M.hC_nonempty M.hC_closed.isComplete M.hC_convex u hyC
    change ⟪u - p, y - p⟫_ℝ ≤ 0 at hproj
    have hσ_pos : (0 : ℝ) < σ := NNReal.coe_pos.2 hσ
    simp only [cmdpPrimalG_of_mem M hpC, cmdpPrimalG_of_mem M hyC, innerₗ_apply_apply, zero_add,
      real_inner_smul_right, real_inner_comm (u - p) (y - p)]
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hσ_pos.le) hproj
  · simp [cmdpPrimalG_of_notMem M hyC]

/-- Dual quadratic objective (Section III.B, line 511) for projecting $u = 2 d_k - w_k$ onto a
polytopic constraint set $\mathcal{C} = \{d \in \mathbb{R}^{SA} \mid E d \le b\}$:
$\lambda \mapsto -\frac{1}{4} \lambda^\top E E^\top \lambda + (E u - b)^\top \lambda$. -/
@[expose] def polytopicDualQPObj [DecidableEq S] [DecidableEq A] {nc : ℕ}
    (E : Matrix (Fin nc) (S × A) ℝ) (b : EuclideanSpace ℝ (Fin nc))
    (u : StateActionSpace S A) (lam : EuclideanSpace ℝ (Fin nc)) : ℝ :=
  -(1 / 4 : ℝ) * ‖(Eᵀ).toEuclideanLin lam‖ ^ 2 +
    ⟪(E.toEuclideanLin u) - b, lam⟫_ℝ

omit [Nonempty S] [Nonempty A] in
/-- **Polyhedral projection dual QP theorem (Section III.B, lines 509–513)**: for any polytopic
set $\mathcal{C} = \{d \mid E d \le b\}$, if $\lambda^\star \in \mathbb{R}_{\ge 0}^{n_c}$ maximizes
`polytopicDualQPObj E b u` over $\lambda \ge 0$, then
$p^\star = u - \frac{1}{2} E^\top \lambda^\star$ equals the orthogonal projection
$\mathbb{P}_{\mathcal{C}}(u)$ whenever $p^\star \in \mathcal{C}$ and complementary slackness
$\langle \lambda^\star, E p^\star - b \rangle = 0$ holds (exact KKT primal-dual recovery). -/
theorem polytopic_proj_from_dual_qp [DecidableEq S] [DecidableEq A] {nc : ℕ}
    (E : Matrix (Fin nc) (S × A) ℝ) (b : EuclideanSpace ℝ (Fin nc))
    (u : StateActionSpace S A) (lamStar : EuclideanSpace ℝ (Fin nc))
    (hC_ne : (polytopicConstraintSet (fun i sa ↦ E i sa) b.ofLp).Nonempty)
    (hlam_nn : ∀ i : Fin nc, 0 ≤ lamStar.ofLp i)
    (hlam_max : IsMaxOn (polytopicDualQPObj E b u)
      {lam : EuclideanSpace ℝ (Fin nc) | ∀ i, 0 ≤ lam.ofLp i} lamStar) :
    let C := polytopicConstraintSet (fun i sa ↦ E i sa) b.ofLp
    let pStar : StateActionSpace S A := u - (1 / 2 : ℝ) • ((Eᵀ).toEuclideanLin lamStar)
    have hcomp : IsComplete C := (polytopicConstraintSet_isClosed _ _).isComplete
    have hconv : Convex ℝ C := polytopicConstraintSet_convex _ _
    pStar ∈ C ∧ ⟪lamStar, E.toEuclideanLin pStar - b⟫_ℝ = 0 ∧
      pStar = GameTheory.hilbertProjection C hC_ne hcomp hconv u := by
  classical
  intro C pStar hcomp hconv
  have hE_adj : ∀ v : StateActionSpace S A, ∀ lam : EuclideanSpace ℝ (Fin nc),
      ⟪E.toEuclideanLin v, lam⟫_ℝ = ⟪v, (Eᵀ).toEuclideanLin lam⟫_ℝ := fun v lam ↦ by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, real_inner_comm] using
      (Matrix.inner_toEuclideanLin_eq_inner_transpose E lam v)
  have hvar : ∀ lam : EuclideanSpace ℝ (Fin nc), (∀ i, 0 ≤ lam.ofLp i) →
      ⟪E.toEuclideanLin pStar - b, lam - lamStar⟫_ℝ ≤ 0 := by
    intro lam hlam
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    let N : ℝ := ‖(Eᵀ).toEuclideanLin (lam - lamStar)‖ ^ 2 + 1
    have hN_pos : 0 < N := by positivity
    let t : ℝ := min 1 (η / N)
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hη hN_pos)
    have ht_le : t ≤ 1 := min_le_left _ _
    let lamt : EuclideanSpace ℝ (Fin nc) := (1 - t) • lamStar + t • lam
    have hlamt : ∀ i : Fin nc, 0 ≤ lamt.ofLp i := fun i ↦ by
      simp only [lamt, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht_le) (hlam_nn i))
        (mul_nonneg ht_pos.le (hlam i))
    have hmax := (isMaxOn_iff.mp hlam_max) lamt hlamt
    have hlamt_eq : lamt = lamStar + t • (lam - lamStar) := by
      dsimp only [lamt]; module
    have hEt_sub : (Eᵀ).toEuclideanLin lamt =
        (Eᵀ).toEuclideanLin lamStar + t • (Eᵀ).toEuclideanLin (lam - lamStar) := by
      rw [hlamt_eq, map_add, map_smul]
    dsimp only [polytopicDualQPObj] at hmax
    rw [hEt_sub, norm_add_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg ht_pos.le, mul_pow, hlamt_eq, inner_add_right,
      real_inner_smul_right] at hmax
    have hEp_eq : ⟪E.toEuclideanLin pStar - b, lam - lamStar⟫_ℝ =
        ⟪E.toEuclideanLin u - b, lam - lamStar⟫_ℝ -
          (1 / 2 : ℝ) * ⟪(Eᵀ).toEuclideanLin lamStar, (Eᵀ).toEuclideanLin (lam - lamStar)⟫_ℝ := by
      have hp_lin : E.toEuclideanLin pStar =
          E.toEuclideanLin u - (1 / 2 : ℝ) • E.toEuclideanLin ((Eᵀ).toEuclideanLin lamStar) := by
        dsimp only [pStar]; rw [map_sub, map_smul]
      rw [hp_lin, show E.toEuclideanLin u -
          (1 / 2 : ℝ) • E.toEuclideanLin ((Eᵀ).toEuclideanLin lamStar) - b =
          (E.toEuclideanLin u - b) -
          (1 / 2 : ℝ) • E.toEuclideanLin ((Eᵀ).toEuclideanLin lamStar) by abel,
        inner_sub_left, real_inner_smul_left, hE_adj]
    have hlin : t * ⟪E.toEuclideanLin pStar - b, lam - lamStar⟫_ℝ ≤
        t ^ 2 * ((1 / 4 : ℝ) * ‖(Eᵀ).toEuclideanLin (lam - lamStar)‖ ^ 2) := by
      have hcomm : ⟪(Eᵀ).toEuclideanLin (lam - lamStar), (Eᵀ).toEuclideanLin lamStar⟫_ℝ =
          ⟪(Eᵀ).toEuclideanLin lamStar, (Eᵀ).toEuclideanLin (lam - lamStar)⟫_ℝ :=
        real_inner_comm _ _
      rw [hEp_eq]
      linarith
    have hdiv : ⟪E.toEuclideanLin pStar - b, lam - lamStar⟫_ℝ ≤
        t * ((1 / 4 : ℝ) * ‖(Eᵀ).toEuclideanLin (lam - lamStar)‖ ^ 2) := by
      have h1 : 0 ≤ t * (t * ((1 / 4 : ℝ) * ‖(Eᵀ).toEuclideanLin (lam - lamStar)‖ ^ 2) -
          ⟪E.toEuclideanLin pStar - b, lam - lamStar⟫_ℝ) := by linarith
      have h2 := nonneg_of_mul_nonneg_right h1 ht_pos
      linarith
    have hη_bd : t * ((1 / 4 : ℝ) * ‖(Eᵀ).toEuclideanLin (lam - lamStar)‖ ^ 2) ≤ η := by
      have h1 : t * N ≤ η := (le_div_iff₀ hN_pos).mp (min_le_right _ _)
      dsimp only [N] at h1
      nlinarith [sq_nonneg ‖(Eᵀ).toEuclideanLin (lam - lamStar)‖]
    linarith
  have hpC : pStar ∈ C := by
    rw [mem_polytopicConstraintSet_iff]
    intro i
    let lam : EuclideanSpace ℝ (Fin nc) := lamStar + EuclideanSpace.single i (1 : ℝ)
    have hlam : ∀ j : Fin nc, 0 ≤ lam.ofLp j := fun j ↦ by
      simp only [lam, WithLp.ofLp_add, Pi.add_apply]
      refine add_nonneg (hlam_nn j) ?_
      change 0 ≤ (PiLp.single (β := fun _ : Fin nc ↦ ℝ) 2 i (1 : ℝ)).ofLp j
      rw [PiLp.ofLp_single, Pi.single_apply]
      split_ifs <;> norm_num
    have hv := hvar lam hlam
    have hsub : lam - lamStar = EuclideanSpace.single i (1 : ℝ) := by
      dsimp only [lam]; abel
    rw [hsub, PiLp.inner_apply, Finset.sum_eq_single i
      (fun j _ hj ↦ by simp [hj])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)] at hv
    have hsingle : (EuclideanSpace.single i (1 : ℝ)).ofLp i = (1 : ℝ) := by simp
    simp only [RCLike.inner_apply, conj_trivial, WithLp.ofLp_sub, Pi.sub_apply] at hv
    rw [hsingle, one_mul] at hv
    have hEi : (E.toEuclideanLin pStar).ofLp i = ∑ sa : S × A, E i sa * pStar.ofLp sa := by
      change ((E.toLpLin 2 2) pStar).ofLp i = _
      rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp]
      rfl
    linarith
  have hcomp_eq : ⟪lamStar, E.toEuclideanLin pStar - b⟫_ℝ = 0 := by
    have hv0 := hvar 0 (fun _ ↦ le_rfl)
    have hv2 := hvar ((2 : ℝ) • lamStar) (fun i ↦ by
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]; linarith [hlam_nn i])
    rw [zero_sub, inner_neg_right, real_inner_comm] at hv0
    rw [show (2 : ℝ) • lamStar - lamStar = lamStar by module, real_inner_comm] at hv2
    linarith
  refine ⟨hpC, hcomp_eq, ?_⟩
  rw [GameTheory.eq_hilbertProjection_iff]
  refine ⟨hpC, fun d hd ↦ ?_⟩
  have hcomm : ⟪(Eᵀ).toEuclideanLin lamStar, d - pStar⟫_ℝ =
      ⟪d - pStar, (Eᵀ).toEuclideanLin lamStar⟫_ℝ := real_inner_comm _ _
  rw [show u - pStar = (1 / 2 : ℝ) • ((Eᵀ).toEuclideanLin lamStar) by dsimp only [pStar]; abel,
    real_inner_smul_left, hcomm, ← hE_adj]
  have hd_le : ⟪lamStar, E.toEuclideanLin d - b⟫_ℝ ≤ 0 := by
    rw [PiLp.inner_apply]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, WithLp.ofLp_sub, Pi.sub_apply]
    have hdi : (E.toEuclideanLin d).ofLp i ≤ b.ofLp i := by
      have hmem := (mem_polytopicConstraintSet_iff _ _ _).mp hd i
      have hEi : (E.toEuclideanLin d).ofLp i = ∑ sa : S × A, E i sa * d.ofLp sa := by
        change ((E.toLpLin 2 2) d).ofLp i = _
        rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp]
        rfl
      linarith
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hdi]) (hlam_nn i)
  have hsub_le : ⟪lamStar, E.toEuclideanLin d - E.toEuclideanLin pStar⟫_ℝ ≤ 0 := by
    rw [show E.toEuclideanLin d - E.toEuclideanLin pStar =
        (E.toEuclideanLin d - b) - (E.toEuclideanLin pStar - b) by abel,
      inner_sub_right, hcomp_eq, sub_zero]
    exact hd_le
  have hcomm2 : ⟪lamStar, E.toEuclideanLin (d - pStar)⟫_ℝ =
      ⟪E.toEuclideanLin (d - pStar), lamStar⟫_ℝ := real_inner_comm _ _
  rw [← map_sub, hcomm2] at hsub_le
  linarith

end ConstraintProjection

section AlgorithmLoops

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]

/-- One inner loop iteration of QRPI (Equations (14a)–(14c)):
given $(\varphi_{\ell}^{\textrm{in}})$ and outer $w_k$, compute
$V_{\ell+1}^{\textrm{in}} = V(\varphi_{\ell}^{\textrm{in}})$,
$\varphi_{\ell+1}^{\textrm{in}} = \varphi(V_{\ell+1}^{\textrm{in}})$, and
$d_{\ell+1}^{\textrm{in}} = \sigma \max(-A(V_{\ell+1}^{\textrm{in}}), 0)$. -/
@[expose] def qrpiStep [DecidableEq S] (M : TabularMDP S A) (σ : ℝ≥0) (w : StateActionSpace S A)
    (φ : StateActionSpace S A) :
    StateSpace S × StateActionSpace S A × StateActionSpace S A :=
  let V' := regMdpVMaximizer M σ w φ
  let φ' := regMdpPhiMaximizer M σ w V'
  let d' := regMdpPrimalFromDual M σ w V'
  (V', φ', d')

/-- Iterate $\varphi_{\ell}^{\textrm{in}}$ of QRPI starting from `φ₀`. -/
@[expose] def qrpiPhiIter [DecidableEq S] (M : TabularMDP S A) (σ : ℝ≥0)
    (w φ₀ : StateActionSpace S A) : ℕ → StateActionSpace S A
  | 0 => φ₀
  | ℓ + 1 => (qrpiStep M σ w (qrpiPhiIter M σ w φ₀ ℓ)).2.1

/-- Iterate `(V_{ℓ+1}, φ_{ℓ+1}, d_{ℓ+1})` produced after `ℓ + 1` QRPI steps. -/
@[expose] def qrpiIter [DecidableEq S] (M : TabularMDP S A) (σ : ℝ≥0)
    (w φ₀ : StateActionSpace S A) (ℓ : ℕ) :
    StateSpace S × StateActionSpace S A × StateActionSpace S A :=
  qrpiStep M σ w (qrpiPhiIter M σ w φ₀ ℓ)

lemma qrpiPhiIter_zero [DecidableEq S] (M : TabularMDP S A) (σ : ℝ≥0)
    (w φ₀ : StateActionSpace S A) :
    qrpiPhiIter M σ w φ₀ 0 = φ₀ := rfl

lemma qrpiPhiIter_succ [DecidableEq S] (M : TabularMDP S A) (σ : ℝ≥0)
    (w φ₀ : StateActionSpace S A) (ℓ : ℕ) :
    qrpiPhiIter M σ w φ₀ (ℓ + 1) =
      regMdpPhiMaximizer M σ w (regMdpVMaximizer M σ w (qrpiPhiIter M σ w φ₀ ℓ)) := rfl

lemma qrpiIter_components [DecidableEq S] (M : TabularMDP S A) (σ : ℝ≥0)
    (w φ₀ : StateActionSpace S A) (ℓ : ℕ) :
    qrpiIter M σ w φ₀ ℓ =
      (regMdpVMaximizer M σ w (qrpiPhiIter M σ w φ₀ ℓ),
        qrpiPhiIter M σ w φ₀ (ℓ + 1),
        regMdpPrimalFromDual M σ w (regMdpVMaximizer M σ w (qrpiPhiIter M σ w φ₀ ℓ))) := rfl

lemma qrpiPhiIter_nonneg [DecidableEq S] (M : TabularMDP S A) (σ : ℝ≥0)
    (w φ₀ : StateActionSpace S A) (hφ₀ : ∀ sa, 0 ≤ φ₀.ofLp sa) (ℓ : ℕ) (sa : S × A) :
    0 ≤ (qrpiPhiIter M σ w φ₀ ℓ).ofLp sa := by
  cases ℓ with
  | zero => exact hφ₀ sa
  | succ ℓ => exact regMdpPhiMaximizer_nonneg M σ w _ sa

/-- Outer dual variable $\nu_k = \sigma^{-1}(w_k - d_k)$ (Equation (8b)). -/
@[expose] def dualIterate (σ : ℝ≥0) (w d : StateActionSpace S A) : StateActionSpace S A :=
  (σ : ℝ)⁻¹ • (w - d)

/-- Exact relaxed Douglas–Rachford outer step ($\overline{\ell} = +\infty$, $\omega \in (0, 2)$)
for OS-CMDP (Equations (8a)–(8d) and Section VI relaxation). -/
@[expose] def relaxedOsCmdpStep (M : ConstrainedMDP S A) (σ : ℝ≥0) (ω : ℝ) :
    StateActionSpace S A → StateActionSpace S A :=
  MonotoneOperator.relaxedProxDouglasRachfordOp (cmdpPrimalF M.toTabularMDP) (cmdpPrimalG M) σ ω

/-- Standard exact Douglas–Rachford outer step ($\overline{\ell} = +\infty$, $\omega = 1$,
Equation (8)). -/
@[expose] def exactOsCmdpStep (M : ConstrainedMDP S A) (σ : ℝ≥0) :
    StateActionSpace S A → StateActionSpace S A :=
  MonotoneOperator.proxDouglasRachfordOp (cmdpPrimalF M.toTabularMDP) (cmdpPrimalG M) σ

/-- Governing sequence $w_k$ generated by exact relaxed OS-CMDP starting from $w_0$. -/
@[expose] def relaxedOsCmdpIter (M : ConstrainedMDP S A) (σ : ℝ≥0) (ω : ℝ)
    (w₀ : StateActionSpace S A) (k : ℕ) : StateActionSpace S A :=
  (relaxedOsCmdpStep M σ ω)^[k] w₀

/-- Governing sequence $w_k$ generated by exact unrelaxed OS-CMDP starting from $w_0 = 0$. -/
@[expose] def exactOsCmdpIter (M : ConstrainedMDP S A) (σ : ℝ≥0) (w₀ : StateActionSpace S A) (k : ℕ)
  :
    StateActionSpace S A :=
  (exactOsCmdpStep M σ)^[k] w₀

lemma exactOsCmdpStep_eq_relaxed (M : ConstrainedMDP S A) (σ : ℝ≥0) :
    exactOsCmdpStep M σ = relaxedOsCmdpStep M σ 1 :=
  (MonotoneOperator.relaxedProxDouglasRachfordOp_one _ _ _).symm

lemma exactOsCmdpIter_eq_relaxed (M : ConstrainedMDP S A) (σ : ℝ≥0)
    (w₀ : StateActionSpace S A) (k : ℕ) :
    exactOsCmdpIter M σ w₀ k = relaxedOsCmdpIter M σ 1 w₀ k := by
  simp [exactOsCmdpIter, relaxedOsCmdpIter, exactOsCmdpStep_eq_relaxed]

/-- Primal shadow $d_k = \mathrm{prox}_{\sigma f}(w_k)$ for exact OS-CMDP. -/
@[expose] def exactPrimalShadow (M : ConstrainedMDP S A) (σ : ℝ≥0) (w : StateActionSpace S A) :
    StateActionSpace S A :=
  TauCeti.proximalMap (cmdpPrimalF M.toTabularMDP) σ w

/-- Projection shadow $z_k = \mathbb{P}_{\mathcal{C}}(2 d_k - w_k)$ for exact OS-CMDP. -/
@[expose] def exactProjShadow (M : ConstrainedMDP S A) (σ : ℝ≥0) (w : StateActionSpace S A) :
    StateActionSpace S A :=
  constraintProj M ((2 : ℝ) • exactPrimalShadow M σ w - w)

lemma relaxedOsCmdpStep_eq_update (M : ConstrainedMDP S A) {σ : ℝ≥0} (hσ : 0 < σ) (ω : ℝ)
    (w : StateActionSpace S A) :
    relaxedOsCmdpStep M σ ω w =
      w + ω • (exactProjShadow M σ w - exactPrimalShadow M σ w) := by
  dsimp only [relaxedOsCmdpStep, exactProjShadow, exactPrimalShadow]
  rw [MonotoneOperator.relaxedProxDouglasRachfordOp_apply,
    MonotoneOperator.proxDouglasRachfordOp_apply,
    proximalMap_cmdpPrimalG_eq_constraintProj M hσ]
  module

lemma exactOsCmdpStep_eq_update (M : ConstrainedMDP S A) {σ : ℝ≥0} (hσ : 0 < σ)
    (w : StateActionSpace S A) :
    exactOsCmdpStep M σ w = w + (exactProjShadow M σ w - exactPrimalShadow M σ w) := by
  rw [exactOsCmdpStep_eq_relaxed, relaxedOsCmdpStep_eq_update M hσ 1 w, one_smul]

/-- Warm-started outer state `(w_k, φ_{k-1})` for Algorithm 1 (OS-CMDP) with finite inner
budget `ℓBar` steps of QRPI (note: `ℓBar + 1` step evaluation produces $(V, \varphi, d)$) and
outer relaxation $\omega \in (0, 2)$. -/
structure OsCmdpState (S' A' : Type*) [Fintype S'] [Fintype A'] where
  /-- Outer governing vector $w_k \in \mathbb{R}^{SA}$. -/
  w : StateActionSpace S' A'
  /-- Warm-start dual occupancy $\varphi_{k-1} \in \mathbb{R}_{\ge 0}^{SA}$. -/
  φPrev : StateActionSpace S' A'

/-- Single outer step of Algorithm 1 (OS-CMDP) running `ℓBar` inner QRPI iterations
(if `ℓBar = 0`, 1 step is performed so `d_k` and `φ_k` are updated from the warm-start) and
updating $(w_k, \varphi_{k-1}) \mapsto (w_{k+1}, \varphi_k)$ together with $(d_k, z_k, \nu_k)$. -/
@[expose] def osCmdpStep [DecidableEq S] (M : ConstrainedMDP S A) (σ : ℝ≥0) (ω : ℝ) (ℓBar : ℕ)
    (st : OsCmdpState S A) :
    OsCmdpState S A × StateActionSpace S A × StateActionSpace S A × StateActionSpace S A :=
  let innerRes := qrpiIter M.toTabularMDP σ st.w st.φPrev (ℓBar - 1)
  let φk := innerRes.2.1
  let dk := innerRes.2.2
  let νk := dualIterate σ st.w dk
  let zk := constraintProj M ((2 : ℝ) • dk - st.w)
  let wk1 := st.w + ω • (zk - dk)
  (⟨wk1, φk⟩, dk, zk, νk)

lemma osCmdpStep_eq_iterate_succ [DecidableEq S] (M : ConstrainedMDP S A) (σ : ℝ≥0) (ω : ℝ)
    {ℓBar : ℕ} (hℓ : 1 ≤ ℓBar) (st : OsCmdpState S A) :
    let Vℓ := regMdpVMaximizer M.toTabularMDP σ st.w
      (qrpiPhiIter M.toTabularMDP σ st.w st.φPrev (ℓBar - 1))
    let φℓ := qrpiPhiIter M.toTabularMDP σ st.w st.φPrev ℓBar
    let dℓ := regMdpPrimalFromDual M.toTabularMDP σ st.w Vℓ
    let zℓ := constraintProj M ((2 : ℝ) • dℓ - st.w)
    osCmdpStep M σ ω ℓBar st =
      (⟨st.w + ω • (zℓ - dℓ), φℓ⟩, dℓ, zℓ, dualIterate σ st.w dℓ) := by
  have hsub : ℓBar - 1 + 1 = ℓBar := Nat.sub_add_cancel hℓ
  simp [osCmdpStep, qrpiIter_components, hsub]

/-- Trajectory of Algorithm 1 initialized at $w_0 = 0$, $\varphi_{-1} = 0$ (or arbitrary $w_0$). -/
@[expose] def osCmdpStateIter [DecidableEq S] (M : ConstrainedMDP S A) (σ : ℝ≥0)
    (ω : ℝ) (ℓBar : ℕ) (w₀ : StateActionSpace S A) : ℕ → OsCmdpState S A
  | 0 => ⟨w₀, 0⟩
  | k + 1 => (osCmdpStep M σ ω ℓBar (osCmdpStateIter M σ ω ℓBar w₀ k)).1

/-- Output primal iterate $d_k$ of Algorithm 1 at outer iteration `k`. -/
@[expose] def osCmdpPrimalIter [DecidableEq S] (M : ConstrainedMDP S A) (σ : ℝ≥0)
    (ω : ℝ) (ℓBar : ℕ) (w₀ : StateActionSpace S A) (k : ℕ) : StateActionSpace S A :=
  (osCmdpStep M σ ω ℓBar (osCmdpStateIter M σ ω ℓBar w₀ k)).2.1

/-- Output projected iterate $z_k$ of Algorithm 1 at outer iteration `k`. -/
@[expose] def osCmdpProjIter [DecidableEq S] (M : ConstrainedMDP S A) (σ : ℝ≥0)
    (ω : ℝ) (ℓBar : ℕ) (w₀ : StateActionSpace S A) (k : ℕ) : StateActionSpace S A :=
  (osCmdpStep M σ ω ℓBar (osCmdpStateIter M σ ω ℓBar w₀ k)).2.2.1

/-- Output dual iterate $\nu_k$ of Algorithm 1 at outer iteration `k`. -/
@[expose] def osCmdpDualIter [DecidableEq S] (M : ConstrainedMDP S A) (σ : ℝ≥0)
    (ω : ℝ) (ℓBar : ℕ) (w₀ : StateActionSpace S A) (k : ℕ) : StateActionSpace S A :=
  (osCmdpStep M σ ω ℓBar (osCmdpStateIter M σ ω ℓBar w₀ k)).2.2.2

/-- Nonnegativity invariant $\varphi_k \ge 0$ along Algorithm 1. -/
theorem osCmdp_phi_nonneg [DecidableEq S] (M : ConstrainedMDP S A) (σ : ℝ≥0)
    (ω : ℝ) (ℓBar : ℕ) (w₀ : StateActionSpace S A) (k : ℕ) (sa : S × A) :
    0 ≤ (osCmdpStateIter M σ ω ℓBar w₀ k).φPrev.ofLp sa := by
  induction k with
  | zero => simp [osCmdpStateIter]
  | succ k ih =>
    simp only [osCmdpStateIter, osCmdpStep, qrpiIter_components]
    exact regMdpPhiMaximizer_nonneg M.toTabularMDP σ _ _ sa

/-- Nonnegativity invariant $d_k \ge 0$ along Algorithm 1 (line 1330). -/
theorem osCmdp_primal_nonneg [DecidableEq S] (M : ConstrainedMDP S A) (σ : ℝ≥0)
    (ω : ℝ) (ℓBar : ℕ) (w₀ : StateActionSpace S A) (k : ℕ) (sa : S × A) :
    0 ≤ (osCmdpPrimalIter M σ ω ℓBar w₀ k).ofLp sa :=
  regMdpPrimalFromDual_nonneg M.toTabularMDP σ _ _ sa

/-- Feasibility of $z_k \in \mathcal{C}$ along Algorithm 1. -/
theorem osCmdp_proj_mem [DecidableEq S] (M : ConstrainedMDP S A) (σ : ℝ≥0)
    (ω : ℝ) (ℓBar : ℕ) (w₀ : StateActionSpace S A) (k : ℕ) :
    osCmdpProjIter M σ ω ℓBar w₀ k ∈ M.C :=
  constraintProj_mem M _

end AlgorithmLoops

end Papers.arxiv_2412_14002

end
end
