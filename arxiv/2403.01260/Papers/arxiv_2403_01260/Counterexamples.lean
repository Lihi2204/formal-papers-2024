module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Fuentes Valenzuela, Robin Brown,
   Marco Pavone, "Decentralized Implicit Differentiation", arXiv:2403.01260 (v1),
   https://arxiv.org/abs/2403.01260. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01260.Framework
public import Papers.arxiv_2403_01260.BipartiteSystem
public import Papers.arxiv_2403_01260.BandedStructure

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Joint Non-Vacuity Witness and Statement Discrepancy Counterexamples

Intended-domain joint satisfiability witness and concrete real-carrier counterexamples documenting
statement discrepancies in `arXiv:2403.01260v1` (*Decentralized Implicit Differentiation*) under
standard Lean axioms:

1. **Joint intended-domain non-vacuity witness** (`exists_nonSymm_coupled_nlp_joint_witness`):
   three-subproblem strongly convex `SeparableCoupledNLP` with local and coupling parameters, local
   inequalities, a coupling equality, and both active and inactive coupling inequalities, jointly
   satisfying all regularity, KKT, LICQ, strict complementarity, positive-definite subproblem
   Hessian, local SOSC, nonsingularity, and distributed contraction properties with a non-symmetric
   `couplingMatrix`.
2. **Strict convexity without second-order sufficiency**
   (`exists_strictConvex_coupled_quartic_not_isUnit_projCouplingMatrix`): smooth strictly convex
   coupled quartic failing `HasGlobalSOSC` and `HasLocalSOSC`, with singular `localKktJac`,
   `couplingMatrix`, and `projCouplingMatrix`.
3. **Zero-horizon complement superscript in $T_{-k}^\omega$**
   (`SeparableCoupledNLP.localIterMatrixS_eq_of_constraintComplProj_zero`,
   `exists_literal_zero_compl_counterexample`): left multiplication by
   $(T_k)^T T_k^\omega (\partial C_k^\omega)^{-1}$ cancels $\mathcal{V}_k^\omega \setminus
   \mathcal{V}_k^0$ columns inside $S_k^\omega$, whereas replacing $\mathcal{V}_c \setminus
   \mathcal{V}_k^\omega$ by $\mathcal{V}_c \setminus \mathcal{V}_k^0$ violates the distance
   $2\omega+1$ characterization, breaks $T_k^\omega (T_k^\omega)^T + T_{-k}^\omega
   (T_{-k}^\omega)^T = I$ and row block-splitting, and inflates the off-diagonal $\ell^1$ sum so
   the literal rate bound exceeds $1$ even when `convergenceRateFactor = 0`.
4. **Squared-singular-value prose convention** (`exists_squared_singularValue_rate_counterexample`):
   strongly convex chain QP where taking $\bar{\sigma}_k^2, \underline{\sigma}_k^2$ as the singular
   values of $\partial C_k^\omega$ underestimates the single-step synchronous coordination error.
5. **Coupling block decomposition sign** (`exists_eq12_literal_sign_mismatch`): negated leading
   term $-\mathrm{diag}(I, \lambda^\star) M_C \bar{G} M_C^T - \mathrm{diag}(0, F(x^\star))$ differs
   from `couplingMatrix` on `dynamicStorageDispatchNLP 0`.
6. **Reordered centralized KKT block structure and Schur-complement sign**
   (`exists_reordered_global_kkt_schur_discrepancy`): nonzero inactive-inequality slack entry in the
   bottom-right block, multiplier-scaled asymmetric off-diagonal coupling blocks, and determinant
   sign factor $\det(-\partial C) \ne \det(\partial C)$ on a strongly convex coupled nonlinear
   program satisfying all standing assumptions.

## Source correspondence and errata

- `body/2.ProblemStatement.tex` (`\label{A1}`–`\label{A5}`, line 75) and
  `body/3b.Distributedv2.tex` (`\label{lemma:Lkw_invertible}`, line 63, `\label{eq:alpha}` line
  279): `README.md#formalization-notes` Items 1–3.
- `Appendices/Proof.tex` (`\label{app:proof_did}` line 35, `\label{eq:decomp}`):
  `README.md#formalization-notes`
  Items 4–5.
-/

public section

namespace Papers.arxiv_2403_01260

open Filter Function Set Matrix Optimization
open scoped Topology BigOperators InnerProductSpace Matrix.Norms.L2Operator

/-! ### 0. Shared Scalar-Subproblem, Graph, and Matrix Helpers -/

section SharedHelpers

private noncomputable def fin1Proj : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
@[simp] private lemma fin1Proj_apply (x : EuclideanSpace ℝ (Fin 1)) : fin1Proj x = x.ofLp 0 := rfl

private lemma strictConvexOn_quad_shift_linear (s c : ℝ) :
    StrictConvexOn ℝ Set.univ
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (x.ofLp 0 - s) ^ 2 + c * x.ofLp 0) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have h0 : x.ofLp 0 ≠ y.ofLp 0 := fun h ↦ hxy (by ext k; fin_cases k; exact h)
  have hpos : 0 < (1 / 2 : ℝ) * a * b * (x.ofLp 0 - y.ofLp 0) ^ 2 :=
    mul_pos (mul_pos (mul_pos (by norm_num) ha) hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr h0))
  have hid : a * ((1 / 2 : ℝ) * (x.ofLp 0 - s) ^ 2 + c * x.ofLp 0) +
      b * ((1 / 2 : ℝ) * (y.ofLp 0 - s) ^ 2 + c * y.ofLp 0) -
      ((1 / 2 : ℝ) * (a * x.ofLp 0 + b * y.ofLp 0 - s) ^ 2 +
        c * (a * x.ofLp 0 + b * y.ofLp 0)) =
      (1 / 2 : ℝ) * a * b * (x.ofLp 0 - y.ofLp 0) ^ 2 := by rw [show a = 1 - b by linarith]; ring
  dsimp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith

private lemma strictConvexOn_pow_four_fin1 :
    StrictConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x.ofLp 0) ^ 4) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have h0 : x.ofLp 0 ≠ y.ofLp 0 := fun h ↦ hxy (by ext k; fin_cases k; exact h)
  have hsub : a * (x.ofLp 0) ^ 4 + b * (y.ofLp 0) ^ 4 - (a * x.ofLp 0 + b * y.ofLp 0) ^ 4 =
      a * b * ((x.ofLp 0) ^ 2 - (y.ofLp 0) ^ 2) ^ 2 +
        2 * a * b * (a * x.ofLp 0 + b * y.ofLp 0) ^ 2 * (x.ofLp 0 - y.ofLp 0) ^ 2 +
        a ^ 2 * b ^ 2 * (x.ofLp 0 - y.ofLp 0) ^ 4 := by rw [show a = 1 - b by linarith]; ring
  have ht3 : 0 < a ^ 2 * b ^ 2 * (x.ofLp 0 - y.ofLp 0) ^ 4 :=
    mul_pos (mul_pos (pow_pos ha 2) (pow_pos hb 2))
      (Even.pow_pos (by decide) (sub_ne_zero.mpr h0))
  have ht1 : 0 ≤ a * b * ((x.ofLp 0) ^ 2 - (y.ofLp 0) ^ 2) ^ 2 := by positivity
  have ht2 : 0 ≤ 2 * a * b * (a * x.ofLp 0 + b * y.ofLp 0) ^ 2 * (x.ofLp 0 - y.ofLp 0) ^ 2 := by
    positivity
  dsimp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith

private lemma strictConvexOn_toGlobalNLP_obj
    {ιSub : Type*} {ιVar ιParam : ιSub → Type*} {ιCouplParam : Type*}
    {ιLocEq ιLocIneq : ιSub → Type*} {ιCouplEq ιCouplIneq : Type*} [Fintype ιSub]
    {P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq}
    {θ₀ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)}
    (hsc : ∀ i, StrictConvexOn ℝ Set.univ (fun xi ↦ P.localObj i xi (localParamProj i θ₀))) :
    StrictConvexOn ℝ Set.univ (fun x ↦ P.toGlobalNLP.obj x θ₀) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  obtain ⟨⟨i₀, k₀⟩, hik⟩ := Function.ne_iff.mp (fun h ↦ hxy (by ext p; exact congr_fun h p))
  have hi₀ : globalPrimalProj i₀ x ≠ globalPrimalProj i₀ y := fun h ↦
    hik (by simpa using congr_arg (fun z : EuclideanSpace ℝ (ιVar i₀) ↦ z.ofLp k₀) h)
  simp only [SeparableCoupledNLP.toGlobalNLP_obj, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · by_cases hi : globalPrimalProj i x = globalPrimalProj i y
    · rw [hi, show globalPrimalProj i (a • x + b • y) = globalPrimalProj i y by
        rw [map_add, map_smul, map_smul, hi, ← add_smul, hab, one_smul], ← add_mul, hab, one_mul]
    · simpa [map_add, map_smul] using ((hsc i).2 trivial trivial hi ha hb hab).le
  · simpa [map_add, map_smul] using (hsc i₀).2 trivial trivial hi₀ ha hb hab

private lemma fderiv_half_sq_fin1 (y : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (z.ofLp 0) ^ 2) y =
      y.ofLp 0 • fin1Proj :=
  ((((fin1Proj.hasFDerivAt (x := y)).pow 2).const_mul (1 / 2 : ℝ)).congr_fderiv
    (by ext u; simp; ring)).fderiv

private lemma hessianMatrix_half_sq_fin1 :
    hessianMatrix (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (z.ofLp 0) ^ 2) 0 = 1 := by
  have hf2 : HasFDerivAt
      (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (z.ofLp 0) ^ 2))
      (fin1Proj.smulRight fin1Proj) 0 := by
    rw [funext fderiv_half_sq_fin1]; exact (fin1Proj.hasFDerivAt (x := 0)).smul_const fin1Proj
  ext a b; rw [Optimization.hessianMatrix_apply, hf2.fderiv]; fin_cases a; fin_cases b; simp

private lemma posDef_one_fin1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun v hv ↦ ?_
  have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun k ↦ by fin_cases k; exact h0)
  simpa [Matrix.one_mulVec, dotProduct] using mul_self_pos.mpr hv0

private lemma not_isUnit_zero_matrix {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] :
    ¬ IsUnit (0 : Matrix α α ℝ) := by
  obtain ⟨a⟩ := ‹Nonempty α›
  have : Nontrivial (Matrix α α ℝ) := ⟨0, 1, fun h ↦ by simpa using congr_fun (congr_fun h a) a⟩
  exact not_isUnit_zero

private lemma opNorm_and_minSingularValue_of_card_one {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} {s : ℝ} (hs : 0 ≤ s) (hcard : Fintype.card α = 1)
    (hdiag : A = Matrix.diagonal fun _ ↦ s) : ‖A‖ = s ∧ A.minSingularValue = s := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hnorm : ‖A‖ = s := by
    rw [hdiag, Matrix.l2_opNorm_diagonal, pi_norm_const, Real.norm_of_nonneg hs]
  exact ⟨hnorm, by rw [Matrix.minSingularValue_def, hcard, Nat.sub_self,
    ← Matrix.l2_opNorm_eq_singularValues_zero, hnorm]⟩

private lemma edist_le_three_of_adj3 {V : Type*} {G : SimpleGraph V} {u v₁ w v₂ : V}
    (h1 : G.Adj u v₁) (h2 : G.Adj w v₁) (h3 : G.Adj w v₂) : G.edist u v₂ ≤ 3 := by
  calc G.edist u v₂ ≤ G.edist u v₁ + (G.edist v₁ w + G.edist w v₂) :=
        SimpleGraph.edist_triangle.trans (add_le_add_right SimpleGraph.edist_triangle _)
    _ = 3 := by
        rw [SimpleGraph.edist_eq_one_iff_adj.mpr h1, SimpleGraph.edist_comm,
          SimpleGraph.edist_eq_one_iff_adj.mpr h2, SimpleGraph.edist_eq_one_iff_adj.mpr h3]; rfl

private lemma sum_subtype_singleton {α β : Type*} [AddCommMonoid β]
    {S : Finset α} {c : α} (hS : S = {c}) (f : ↥S → β) :
    ∑ x : ↥S, f x = f ⟨c, hS ▸ Finset.mem_singleton_self c⟩ := by
  classical
  refine Finset.sum_eq_single (⟨c, hS ▸ Finset.mem_singleton_self c⟩ : ↥S) (fun x _ hne ↦ ?_)
    fun hm ↦ absurd (Finset.mem_univ _) hm
  exact absurd (Subtype.ext (Finset.mem_singleton.mp (hS ▸ x.2))) hne

private lemma sum_fin2_sum_fin0 {β : Type*} [AddCommMonoid β]
    {S : Finset (Fin 2 ⊕ Fin 0)} (hS : S = Finset.univ) (f : ↥S → β) :
    ∑ x : ↥S, f x = f ⟨Sum.inl 0, by simp [hS]⟩ + f ⟨Sum.inl 1, by simp [hS]⟩ := by
  let e : Fin 2 ≃ ↥S :=
    { toFun := fun s ↦ ⟨Sum.inl s, by simp [hS]⟩, invFun := fun x ↦ x.1.elim id Fin.elim0,
      left_inv := fun _ ↦ rfl,
      right_inv := fun | ⟨Sum.inl _, _⟩ => rfl | ⟨Sum.inr rc, _⟩ => Fin.elim0 rc }
  rw [← Equiv.sum_comp e, Fin.sum_univ_two]; rfl

private lemma convergenceRateFactor_eq_zero_of_ball_univ
    {ιSub : Type*} {ιVar ιParam : ιSub → Type*} {ιCouplParam : Type*}
    {ιLocEq ιLocIneq : ιSub → Type*} {ιCouplEq ιCouplIneq : Type*}
    [Fintype ιSub] [Nonempty ιSub] [DecidableEq ιSub]
    [∀ i, Fintype (ιVar i)] [∀ i, DecidableEq (ιVar i)]
    [∀ i, DecidableEq (ιParam i)] [DecidableEq ιCouplParam]
    [∀ i, Fintype (ιLocEq i)] [∀ i, DecidableEq (ιLocEq i)]
    [∀ i, Fintype (ιLocIneq i)] [∀ i, DecidableEq (ιLocIneq i)]
    [Fintype ιCouplEq] [DecidableEq ιCouplEq] [Fintype ιCouplIneq] [DecidableEq ιCouplIneq]
    {P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq}
    {ω : ℤ} (hball : ∀ k, P.constraintBall k ω = Finset.univ)
    (x : EuclideanSpace ℝ (Sigma ιVar)) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) :
    P.convergenceRateFactor ω x θ νLoc lamLoc ν lam = 0 := by
  have hloc : ∀ k, P.localConvergenceRateFactor k ω x θ νLoc lamLoc ν lam = 0 := fun k ↦ by
    have hRk : P.offDiagRowAbsSum k ω x θ νLoc lamLoc ν lam = 0 := by
      rw [P.offDiagRowAbsSum_def]
      exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun j _ ↦
        False.elim (by simpa [P.mem_constraintBallCompl_iff, hball k] using j.2)
    rw [P.localConvergenceRateFactor_def]; dsimp only; rw [hRk]; ring
  obtain ⟨k₀⟩ := ‹Nonempty ιSub›
  refine le_antisymm ?_ (by
    rw [← hloc k₀]
    exact P.localConvergenceRateFactor_le_convergenceRateFactor ω x θ νLoc lamLoc ν lam k₀)
  rw [P.convergenceRateFactor_def]; exact Finset.sup'_le _ _ fun k _ ↦ (hloc k).le

end SharedHelpers

/-! ### 1. Joint Intended-Domain Non-Vacuity Witness -/

section JointWitness

private abbrev jwZeroX : EuclideanSpace ℝ (Sigma fun _ : Fin 3 ↦ Fin 1) := 0
private abbrev jwZeroTheta : EuclideanSpace ℝ ((Sigma fun _ : Fin 3 ↦ Fin 1) ⊕ Fin 1) := 0
private noncomputable def nonSymmWitnessLinearCoeff : Fin 3 → ℝ | 0 => 0 | 1 => -(1 / 2) | 2 => -2
private def nonSymmWitnessLam : Fin 2 → ℝ | 0 => 2 | 1 => 0

private noncomputable def nonSymmWitnessNLP :
    SeparableCoupledNLP (Fin 3) (fun _ ↦ Fin 1) (fun _ ↦ Fin 1) (Fin 1)
      (fun _ ↦ Fin 0) (fun _ ↦ Fin 1) (Fin 1) (Fin 2) where
  localObj i xi θi :=
    (1 / 2 : ℝ) * (xi.ofLp 0 - θi.ofLp 0) ^ 2 + nonSymmWitnessLinearCoeff i * xi.ofLp 0
  localEqCon _ j _ _ := Fin.elim0 j
  localIneqCon _ _ xi θi := -xi.ofLp 0 - θi.ofLp 0 - 1
  couplEqTerm i _ xi θc :=
    match i with | 0 => xi.ofLp 0 - θc.ofLp 0 | 1 => (1 / 4 : ℝ) * xi.ofLp 0 | 2 => 0
  couplIneqTerm i rc xi θc :=
    match rc, i with
    | 0, 1 => (1 / 4 : ℝ) * xi.ofLp 0 | 0, 2 => xi.ofLp 0 - θc.ofLp 0
    | 1, 2 => xi.ofLp 0 - 1 | _, _ => 0

private lemma hasProblemC2Regularity_nonSymmWitnessNLP :
    nonSymmWitnessNLP.HasProblemC2Regularity jwZeroX jwZeroTheta := by
  rw [SeparableCoupledNLP.hasProblemC2Regularity_iff]
  let xL := fin1Proj.comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
  let pL := fin1Proj.comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
  refine ⟨fun _ ↦ ((contDiff_const.mul ((xL.contDiff.sub pL.contDiff).pow 2)).add
      (contDiff_const.mul xL.contDiff)).contDiffAt, fun _ j ↦ Fin.elim0 j,
    fun _ _ ↦ ((xL.contDiff.neg.sub pL.contDiff).sub contDiff_const).contDiffAt,
    fun i _ ↦ ?_, fun i rc ↦ ?_⟩
  · fin_cases i <;> dsimp only [Function.uncurry, nonSymmWitnessNLP]
    · exact (xL.contDiff.sub pL.contDiff).contDiffAt
    · exact (contDiff_const.mul xL.contDiff).contDiffAt
    · exact contDiff_const.contDiffAt
  · fin_cases rc <;> fin_cases i <;> dsimp only [Function.uncurry, nonSymmWitnessNLP]
    · exact contDiff_const.contDiffAt
    · exact (contDiff_const.mul xL.contDiff).contDiffAt
    · exact (xL.contDiff.sub pL.contDiff).contDiffAt
    · exact contDiff_const.contDiffAt
    · exact contDiff_const.contDiffAt
    · exact (xL.contDiff.sub contDiff_const).contDiffAt

private lemma subproblem_lagrangian_nonSymmWitnessNLP (i : Fin 3) :
    (fun yi ↦ (nonSymmWitnessNLP.subproblemNLP i).lagrangian yi
      (augLocalParam i jwZeroTheta (0 : Fin 1 → ℝ) nonSymmWitnessLam) Fin.elim0 (0 : Fin 1 → ℝ)) =
    fun yi : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (yi.ofLp 0) ^ 2 := by
  ext yi; fin_cases i <;>
    simp [ParametricNLP.lagrangian_apply, SeparableCoupledNLP.subproblemNLP_obj,
      SeparableCoupledNLP.subproblemNLP_eqCon, SeparableCoupledNLP.subproblemNLP_ineqCon,
      SeparableCoupledNLP.subproblemObjective_apply, nonSymmWitnessNLP, nonSymmWitnessLinearCoeff,
      nonSymmWitnessLam, Fin.sum_univ_two]; ring

private lemma primalInvKKTBlock_nonSymmWitnessNLP (i : Fin 3) :
    (nonSymmWitnessNLP.subproblemNLP i).primalInvKKTBlock
      (globalPrimalProj i jwZeroX) (augLocalParam i jwZeroTheta (0 : Fin 1 → ℝ) nonSymmWitnessLam)
      Fin.elim0 (0 : Fin 1 → ℝ) 0 0 = 1 := by
  let Q := nonSymmWitnessNLP.subproblemNLP i
  let θb := augLocalParam i jwZeroTheta (0 : Fin 1 → ℝ) nonSymmWitnessLam
  let K := Q.kktJacobianMatrix 0 θb Fin.elim0 (0 : Fin 1 → ℝ)
  have hhess : hessianMatrix (fun y ↦ Q.lagrangian y θb Fin.elim0 0) 0 0 0 = 1 := by
    rw [show (fun y ↦ Q.lagrangian y θb Fin.elim0 0) = _ from
      subproblem_lagrangian_nonSymmWitnessNLP i, hessianMatrix_half_sq_fin1]; rfl
  have hineqJ : Q.ineqJacX 0 θb 0 0 = -1 := by
    rw [ParametricNLP.ineqJacX_apply]
    have hd : HasFDerivAt (fun y ↦ Q.ineqCon 0 y θb) (-fin1Proj) 0 :=
      (fin1Proj.hasFDerivAt.neg.sub_const 1).congr_of_eventuallyEq (Filter.Eventually.of_forall
        fun y ↦ by simp [Q, SeparableCoupledNLP.subproblemNLP_ineqCon, nonSymmWitnessNLP, θb])
    rw [hd.fderiv]; simp
  have hineq0 : Q.ineqCon 0 0 θb = -1 := by
    simp [Q, SeparableCoupledNLP.subproblemNLP_ineqCon, nonSymmWitnessNLP, θb]
  have hK00 : K (Sum.inl 0) (Sum.inl 0) = 1 := by
    dsimp only [K]; rw [ParametricNLP.kktJacobianMatrix_inl_inl, hhess]
  have hK02 : K (Sum.inl 0) (Sum.inr (Sum.inr 0)) = -1 := by
    dsimp only [K]; rw [ParametricNLP.kktJacobianMatrix_inl_inr_inr, Matrix.transpose_apply, hineqJ]
  have hK20 : K (Sum.inr (Sum.inr 0)) (Sum.inl 0) = 0 := by simp [K]
  have hK22 : K (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inr 0)) = -1 := by simp [K, hineq0]
  have hself : K * K = 1 := by
    ext (rk | rj | ri) (ck | cj | ci) <;> try exact Fin.elim0 rj
    · fin_cases rk; fin_cases ck; simp only [Fin.reduceFinMk, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_one, Fintype.sum_empty, zero_add, hK00, hK02, hK20,
        Matrix.one_apply_eq]; norm_num
    · exact Fin.elim0 cj
    · fin_cases rk; fin_cases ci; simp only [Fin.reduceFinMk, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_one, Fintype.sum_empty, zero_add, hK00, hK02, hK22,
        Matrix.one_apply, reduceCtorEq, ↓reduceIte]; norm_num
    · fin_cases ri; fin_cases ck; simp only [Fin.reduceFinMk, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_one, Fintype.sum_empty, zero_add, hK00, hK20, hK22,
        Matrix.one_apply, reduceCtorEq, ↓reduceIte]; norm_num
    · exact Fin.elim0 cj
    · fin_cases ri; fin_cases ci; simp only [Fin.reduceFinMk, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_one, Fintype.sum_empty, zero_add, hK02, hK20, hK22,
        Matrix.one_apply_eq]; norm_num
  rw [map_zero, ParametricNLP.primalInvKKTBlock_apply]
  change K⁻¹ (Sum.inl 0) (Sum.inl 0) = 1; rw [Matrix.inv_eq_right_inv hself, hK00]

private lemma constraintBall_two_nonSymmWitnessNLP (k : Fin 3) :
    nonSymmWitnessNLP.constraintBall k 2 = Finset.univ := by
  let e1 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he1 : e1.ofLp 0 = 1 := by simp [e1]
  have h0_eq : nonSymmWitnessNLP.couplingBipartiteGraph.Adj (Sum.inr (Sum.inl 0)) (Sum.inl 0) :=
    ⟨e1, 0, by simp [nonSymmWitnessNLP, he1]⟩
  have h1_eq : nonSymmWitnessNLP.couplingBipartiteGraph.Adj (Sum.inr (Sum.inl 0)) (Sum.inl 1) :=
    ⟨e1, 0, by simp [nonSymmWitnessNLP, he1]⟩
  have h1_in0 : nonSymmWitnessNLP.couplingBipartiteGraph.Adj (Sum.inr (Sum.inr 0)) (Sum.inl 1) :=
    ⟨e1, 0, by simp [nonSymmWitnessNLP, he1]⟩
  have h2_in0 : nonSymmWitnessNLP.couplingBipartiteGraph.Adj (Sum.inr (Sum.inr 0)) (Sum.inl 2) :=
    ⟨e1, 0, by simp [nonSymmWitnessNLP, he1]⟩
  have h2_in1 : nonSymmWitnessNLP.couplingBipartiteGraph.Adj (Sum.inr (Sum.inr 1)) (Sum.inl 2) :=
    ⟨0, 0, by simp [nonSymmWitnessNLP]⟩
  have d_in0_0 := edist_le_three_of_adj3 h1_in0 h1_eq h0_eq
  ext c; simp only [Finset.mem_univ, iff_true, SeparableCoupledNLP.mem_constraintBall_iff]
  refine ⟨by omega, ?_⟩
  change nonSymmWitnessNLP.couplingBipartiteGraph.edist (Sum.inr c) (Sum.inl k) ≤ 5
  rcases c with jc | rc
  · fin_cases jc; fin_cases k <;> simp only [Fin.reduceFinMk]
    · rw [SimpleGraph.edist_eq_one_iff_adj.mpr h0_eq]; decide
    · rw [SimpleGraph.edist_eq_one_iff_adj.mpr h1_eq]; decide
    · exact (edist_le_three_of_adj3 h1_eq h1_in0 h2_in0).trans (by decide)
  · fin_cases rc <;> fin_cases k <;> simp only [Fin.reduceFinMk]
    · exact d_in0_0.trans (by decide)
    · rw [SimpleGraph.edist_eq_one_iff_adj.mpr h1_in0]; decide
    · rw [SimpleGraph.edist_eq_one_iff_adj.mpr h2_in0]; decide
    · calc nonSymmWitnessNLP.couplingBipartiteGraph.edist (Sum.inr (Sum.inr 1)) (Sum.inl 0)
        _ ≤ nonSymmWitnessNLP.couplingBipartiteGraph.edist (Sum.inr (Sum.inr 1)) (Sum.inl 2) +
              (nonSymmWitnessNLP.couplingBipartiteGraph.edist (Sum.inl 2) (Sum.inr (Sum.inr 0)) +
                nonSymmWitnessNLP.couplingBipartiteGraph.edist (Sum.inr (Sum.inr 0)) (Sum.inl 0)) :=
            SimpleGraph.edist_triangle.trans (add_le_add_right SimpleGraph.edist_triangle _)
        _ ≤ 1 + (1 + 3) := by
            rw [SimpleGraph.edist_eq_one_iff_adj.mpr h2_in1,
              SimpleGraph.edist_comm (u := Sum.inl 2), SimpleGraph.edist_eq_one_iff_adj.mpr h2_in0]
            gcongr
        _ = 5 := rfl
    · exact (edist_le_three_of_adj3 h2_in1 h2_in0 h1_in0).trans (by decide)
    · rw [SimpleGraph.edist_eq_one_iff_adj.mpr h2_in1]; decide

private lemma couplIneqJacX_one_zero_nonSymmWitnessNLP :
    nonSymmWitnessNLP.couplIneqJacX 1 jwZeroX jwZeroTheta 0 0 = 1 / 4 := by
  rw [SeparableCoupledNLP.couplIneqJacX_apply, map_zero, map_zero]
  change fderiv ℝ (fun y ↦ (1 / 4 : ℝ) * fin1Proj y) 0 _ = 1 / 4
  rw [((fin1Proj.hasFDerivAt (x := 0)).const_mul (1 / 4 : ℝ)).fderiv]; simp

private lemma nonSymmWitnessNLP_spec :
    let P := nonSymmWitnessNLP
    let νLoc₀ : ∀ _ : Fin 3, Fin 0 → ℝ := fun _ ↦ Fin.elim0
    let lamLoc₀ : ∀ _ : Fin 3, Fin 1 → ℝ := fun _ ↦ 0
    let ν₀ : Fin 1 → ℝ := 0
    let lam₀ : Fin 2 → ℝ := nonSymmWitnessLam
    StrictConvexOn ℝ Set.univ (fun x ↦ P.toGlobalNLP.obj x jwZeroTheta) ∧
    (∀ i, StrictConvexOn ℝ Set.univ (fun xi ↦ P.localObj i xi (localParamProj i jwZeroTheta))) ∧
    P.toGlobalNLP.ineqCon (Sum.inr 0) jwZeroX jwZeroTheta = 0 ∧ 0 < lam₀ 0 ∧
    P.toGlobalNLP.ineqCon (Sum.inr 1) jwZeroX jwZeroTheta < 0 ∧ lam₀ 1 = 0 ∧
    P.HasProblemC2Regularity jwZeroX jwZeroTheta ∧
    P.IsGlobalKKT jwZeroX jwZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀ ∧
    P.HasGlobalLICQ jwZeroX jwZeroTheta ∧
    P.HasGlobalStrictComplementarity jwZeroX jwZeroTheta lamLoc₀ lam₀ ∧
    (∀ i, (hessianMatrix (fun yi ↦ (P.subproblemNLP i).lagrangian yi
      (augLocalParam i jwZeroTheta ν₀ lam₀) (νLoc₀ i) (lamLoc₀ i))
      (globalPrimalProj i jwZeroX)).PosDef) ∧
    P.HasLocalSOSC jwZeroX jwZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀ ∧
    ¬ (P.couplingMatrix jwZeroX jwZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀).IsSymm ∧
    IsUnit (P.couplingMatrix jwZeroX jwZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀) ∧
    (∀ (k : Fin 3) (ω : ℤ),
      IsUnit (P.projCouplingMatrix k ω jwZeroX jwZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀)) ∧
    P.convergenceRateFactor 2 jwZeroX jwZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀ < 1 := by
  dsimp only
  let P := nonSymmWitnessNLP
  let νLoc₀ : ∀ _ : Fin 3, Fin 0 → ℝ := fun _ ↦ Fin.elim0
  let lamLoc₀ : ∀ _ : Fin 3, Fin 1 → ℝ := fun _ ↦ 0
  let ν₀ : Fin 1 → ℝ := 0
  let lam₀ : Fin 2 → ℝ := nonSymmWitnessLam
  have hC2 := hasProblemC2Regularity_nonSymmWitnessNLP
  have hsc_loc : ∀ i : Fin 3, StrictConvexOn ℝ Set.univ
      (fun xi ↦ P.localObj i xi (localParamProj i jwZeroTheta)) := fun i ↦ by
    simpa [P, nonSymmWitnessNLP] using
      strictConvexOn_quad_shift_linear 0 (nonSymmWitnessLinearCoeff i)
  have hkkt : P.IsGlobalKKT jwZeroX jwZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀ := by
    rw [P.isGlobalKKT_iff, ParametricNLP.isKKT_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro (⟨_, j⟩ | jc); · exact Fin.elim0 j
      · fin_cases jc; simp [P, nonSymmWitnessNLP, Fin.sum_univ_three]
    · rintro (⟨_, r⟩ | rc); · fin_cases r; simp [P, nonSymmWitnessNLP]
      · fin_cases rc <;> simp [P, nonSymmWitnessNLP, Fin.sum_univ_three]
    · rintro (⟨_, r⟩ | rc); · fin_cases r; simp [lamLoc₀, Sigma.uncurry]
      · fin_cases rc <;> simp [lam₀, nonSymmWitnessLam]
    · rintro (⟨_, r⟩ | rc); · fin_cases r; simp [lamLoc₀, Sigma.uncurry]
      · fin_cases rc <;> simp [P, nonSymmWitnessNLP, lam₀, nonSymmWitnessLam, Fin.sum_univ_three]
    · rw [P.fderiv_toGlobalNLP_lagrangian_eq_sum hC2 νLoc₀ lamLoc₀ ν₀ lam₀]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_zero, show (fun yi ↦ (P.subproblemNLP i).lagrangian yi
          (augLocalParam i jwZeroTheta ν₀ lam₀) (νLoc₀ i) (lamLoc₀ i)) = _ from
          subproblem_lagrangian_nonSymmWitnessNLP i, fderiv_half_sq_fin1]; ext u; simp
  have hlicq : P.HasGlobalLICQ jwZeroX jwZeroTheta := by
    let EGlob := EuclideanSpace ℝ (Sigma fun _ : Fin 3 ↦ Fin 1)
    let π0 : EGlob →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, 0⟩
    let π1 : EGlob →L[ℝ] ℝ := EuclideanSpace.proj ⟨1, 0⟩
    let π2 : EGlob →L[ℝ] ℝ := EuclideanSpace.proj ⟨2, 0⟩
    have hfeq : fderiv ℝ (fun y ↦ P.toGlobalNLP.eqCon (Sum.inr 0) y jwZeroTheta) jwZeroX =
        π0 + (1 / 4 : ℝ) • π1 := by
      have hfn : (fun y ↦ P.toGlobalNLP.eqCon (Sum.inr 0) y jwZeroTheta) =
          fun y ↦ π0 y + (1 / 4 : ℝ) * π1 y := by
        ext y; simp [P, nonSymmWitnessNLP, Fin.sum_univ_three, π0, π1]; rfl
      rw [hfn]; exact (π0.hasFDerivAt.add (π1.hasFDerivAt.const_mul (1 / 4 : ℝ))).fderiv
    have hfineq0 : fderiv ℝ (fun y ↦ P.toGlobalNLP.ineqCon (Sum.inr 0) y jwZeroTheta) jwZeroX =
        (1 / 4 : ℝ) • π1 + π2 := by
      have hfn : (fun y ↦ P.toGlobalNLP.ineqCon (Sum.inr 0) y jwZeroTheta) =
          fun y ↦ (1 / 4 : ℝ) * π1 y + π2 y := by
        ext y; simp [P, nonSymmWitnessNLP, Fin.sum_univ_three, π1, π2]; rfl
      rw [hfn]; exact ((π1.hasFDerivAt.const_mul (1 / 4 : ℝ)).add π2.hasFDerivAt).fderiv
    rw [P.hasGlobalLICQ_iff, ParametricNLP.hasLICQ_iff_forall_sum_eq_zero]
    intro v w hw hsum
    have hw_loc : ∀ i : Fin 3, w (Sum.inl ⟨i, 0⟩) = 0 :=
      fun i ↦ hw (Sum.inl ⟨i, 0⟩) (by simp [P, nonSymmWitnessNLP])
    have hw_in1 : w (Sum.inr 1) = 0 :=
      hw (Sum.inr 1) (by simp [P, nonSymmWitnessNLP, Fin.sum_univ_three])
    simp only [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_empty, Fin.sum_univ_one,
      Fin.sum_univ_two, Fin.sum_univ_three, hw_loc, hw_in1, zero_smul, add_zero, zero_add,
      hfeq, hfineq0] at hsum
    have hv0 : v (Sum.inr 0) = 0 := by
      have hev := DFunLike.congr_fun hsum (EuclideanSpace.single ⟨0, 0⟩ (1 : ℝ))
      simp [π0, π1, π2] at hev; linarith
    have hw0 : w (Sum.inr 0) = 0 := by
      have hev := DFunLike.congr_fun hsum (EuclideanSpace.single ⟨2, 0⟩ (1 : ℝ))
      simp [π0, π1, π2, hv0] at hev; linarith
    refine ⟨funext ?_, funext ?_⟩
    · rintro (⟨_, j⟩ | jc); · exact Fin.elim0 j
      · fin_cases jc; exact hv0
    · rintro (⟨i, r⟩ | rc); · fin_cases r; exact hw_loc i
      · fin_cases rc <;> [exact hw0; exact hw_in1]
  have hsc : P.HasGlobalStrictComplementarity jwZeroX jwZeroTheta lamLoc₀ lam₀ := by
    rw [P.hasGlobalStrictComplementarity_iff, ParametricNLP.hasStrictComplementarity_iff]
    rintro (⟨_, r⟩ | rc) hact
    · fin_cases r; simp [P, nonSymmWitnessNLP] at hact
    · fin_cases rc
      · simp [lam₀, nonSymmWitnessLam]
      · simp [P, nonSymmWitnessNLP, Fin.sum_univ_three] at hact
  have hposDef : ∀ i : Fin 3, (hessianMatrix (fun yi ↦ (P.subproblemNLP i).lagrangian yi
      (augLocalParam i jwZeroTheta ν₀ lam₀) (νLoc₀ i) (lamLoc₀ i))
      (globalPrimalProj i jwZeroX)).PosDef := fun i ↦ by
    rw [map_zero, show (fun yi ↦ (P.subproblemNLP i).lagrangian yi
        (augLocalParam i jwZeroTheta ν₀ lam₀) (νLoc₀ i) (lamLoc₀ i)) = _ from
        subproblem_lagrangian_nonSymmWitnessNLP i, hessianMatrix_half_sq_fin1]
    exact posDef_one_fin1
  have hsosc : P.HasLocalSOSC jwZeroX jwZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀ := by
    rw [P.hasLocalSOSC_iff]
    exact fun i ↦ (P.subproblemNLP i).hasSOSC_of_posDef_hessianMatrix (hposDef i)
  have hnot_symm : ¬ (P.couplingMatrix jwZeroX jwZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀).IsSymm := by
    intro hsymm
    have hEqJ1 : nonSymmWitnessNLP.couplEqJacX 1 jwZeroX jwZeroTheta 0 0 = 1 / 4 := by
      rw [SeparableCoupledNLP.couplEqJacX_apply, map_zero, map_zero]
      change fderiv ℝ (fun y ↦ (1 / 4 : ℝ) * fin1Proj y) 0 _ = 1 / 4
      rw [((fin1Proj.hasFDerivAt (x := 0)).const_mul (1 / 4 : ℝ)).fderiv]; simp
    have hEqJ2 : nonSymmWitnessNLP.couplEqJacX 2 jwZeroX jwZeroTheta 0 0 = 0 := by
      rw [SeparableCoupledNLP.couplEqJacX_apply, map_zero, map_zero]
      change fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) 0 _ = 0; simp
    have hInJ0 : nonSymmWitnessNLP.couplIneqJacX 0 jwZeroX jwZeroTheta 0 0 = 0 := by
      rw [SeparableCoupledNLP.couplIneqJacX_apply, map_zero, map_zero]
      change fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) 0 _ = 0; simp
    have hInJ1 := couplIneqJacX_one_zero_nonSymmWitnessNLP
    let D1 : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ :=
      Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 (Matrix.diagonal lam₀)
    have h12 : P.couplingMatrix jwZeroX jwZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀
        (Sum.inl 0) (Sum.inr 0) = 1 / 16 := by
      rw [P.couplingMatrix_eq_decomp hC2 νLoc₀ lamLoc₀ ν₀ lam₀, Matrix.mul_assoc D1,
        Matrix.mul_assoc D1, P.couplingGradMatrix_mul_blockDiag_mul_transpose,
        Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
        Fin.sum_univ_two]
      dsimp only [P, νLoc₀, lamLoc₀, ν₀, lam₀]
      simp only [D1, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.one_apply_eq,
        Matrix.zero_apply, one_mul, zero_mul, add_zero, sub_zero, Matrix.sum_apply,
        Fin.sum_univ_three]
      simp_rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply,
        primalInvKKTBlock_nonSymmWitnessNLP, hEqJ1, hEqJ2, hInJ0, hInJ1]
      norm_num
    have h21 : P.couplingMatrix jwZeroX jwZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀
        (Sum.inr 0) (Sum.inl 0) = 1 / 8 := by
      rw [P.couplingMatrix_eq_decomp hC2 νLoc₀ lamLoc₀ ν₀ lam₀, Matrix.mul_assoc D1,
        Matrix.mul_assoc D1, P.couplingGradMatrix_mul_blockDiag_mul_transpose,
        Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
        Fin.sum_univ_two]
      dsimp only [P, νLoc₀, lamLoc₀, ν₀]
      simp only [D1, lam₀, nonSymmWitnessLam, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.diagonal_apply, Matrix.zero_apply, Fin.isValue, ↓reduceIte, zero_ne_one, zero_mul,
        zero_add, add_zero, sub_zero, Matrix.sum_apply, Fin.sum_univ_three]
      simp_rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply,
        primalInvKKTBlock_nonSymmWitnessNLP, hEqJ1, hEqJ2, hInJ0, hInJ1]
      norm_num
    have heq := congr_fun (congr_fun hsymm (Sum.inl 0)) (Sum.inr 0)
    rw [Matrix.transpose_apply, h21, h12] at heq; norm_num at heq
  have hrate0 := convergenceRateFactor_eq_zero_of_ball_univ constraintBall_two_nonSymmWitnessNLP
    jwZeroX jwZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀
  refine ⟨strictConvexOn_toGlobalNLP_obj hsc_loc, hsc_loc,
    by simp [nonSymmWitnessNLP, Fin.sum_univ_three], by simp [nonSymmWitnessLam],
    by simp [nonSymmWitnessNLP, Fin.sum_univ_three], rfl, hC2, hkkt, hlicq, hsc, hposDef, hsosc,
    hnot_symm, P.isUnit_couplingMatrix hC2 hkkt hlicq hsc hsosc,
    fun k ω ↦ P.projCouplingMatrix_eq_submatrix k ω _ _ _ _ _ _ ▸
      P.isUnit_submatrix_couplingMatrix hC2 hkkt hlicq hsc hsosc Subtype.val_injective,
    by linarith [hrate0]⟩

/-- Joint intended-domain satisfiability witness: a three-subproblem strongly convex
`SeparableCoupledNLP` featuring local and coupling parameters, local inequality constraints, a
coupling equality constraint, an active coupling inequality constraint with positive multiplier,
and a strictly inactive coupling inequality constraint, simultaneously satisfying all regularity,
first- and second-order optimality, constraint qualification, strict complementarity, coupling
nonsingularity, and distributed contraction properties while having a non-symmetric coupling
system matrix. -/
theorem exists_nonSymm_coupled_nlp_joint_witness :
    ∃ (P : SeparableCoupledNLP (Fin 3) (fun _ ↦ Fin 1) (fun _ ↦ Fin 1) (Fin 1)
        (fun _ ↦ Fin 0) (fun _ ↦ Fin 1) (Fin 1) (Fin 2))
      (x₀ : EuclideanSpace ℝ (Sigma fun _ : Fin 3 ↦ Fin 1))
      (θ₀ : EuclideanSpace ℝ ((Sigma fun _ : Fin 3 ↦ Fin 1) ⊕ Fin 1))
      (νLoc₀ : ∀ _ : Fin 3, Fin 0 → ℝ) (lamLoc₀ : ∀ _ : Fin 3, Fin 1 → ℝ)
      (ν₀ : Fin 1 → ℝ) (lam₀ : Fin 2 → ℝ),
      StrictConvexOn ℝ Set.univ (fun x ↦ P.toGlobalNLP.obj x θ₀) ∧
      (∀ i, StrictConvexOn ℝ Set.univ (fun xi ↦ P.localObj i xi (localParamProj i θ₀))) ∧
      P.toGlobalNLP.ineqCon (Sum.inr 0) x₀ θ₀ = 0 ∧ 0 < lam₀ 0 ∧
      P.toGlobalNLP.ineqCon (Sum.inr 1) x₀ θ₀ < 0 ∧ lam₀ 1 = 0 ∧
      P.HasProblemC2Regularity x₀ θ₀ ∧ P.IsGlobalKKT x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ ∧
      P.HasGlobalLICQ x₀ θ₀ ∧ P.HasGlobalStrictComplementarity x₀ θ₀ lamLoc₀ lam₀ ∧
      (∀ i, (hessianMatrix (fun yi ↦ (P.subproblemNLP i).lagrangian yi
        (augLocalParam i θ₀ ν₀ lam₀) (νLoc₀ i) (lamLoc₀ i))
        (globalPrimalProj i x₀)).PosDef) ∧
      P.HasLocalSOSC x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ ∧
      ¬ (P.couplingMatrix x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀).IsSymm ∧
      IsUnit (P.couplingMatrix x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀) ∧
      (∀ (k : Fin 3) (ω : ℤ),
        IsUnit (P.projCouplingMatrix k ω x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀)) ∧
      P.convergenceRateFactor 2 x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ < 1 :=
  ⟨nonSymmWitnessNLP, jwZeroX, jwZeroTheta, fun _ ↦ Fin.elim0, fun _ ↦ 0, 0, nonSymmWitnessLam,
    nonSymmWitnessNLP_spec⟩

end JointWitness

/-! ### 2. Strict Convexity Without Second-Order Sufficiency -/

section QuarticSOSCCounterexample

private abbrev qZeroX : EuclideanSpace ℝ (Sigma fun _ : Fin 2 ↦ Fin 1) := 0
private abbrev qZeroTheta : EuclideanSpace ℝ ((Sigma fun _ : Fin 2 ↦ Fin 1) ⊕ Fin 0) := 0

/-- Smooth two-subproblem strictly convex coupled quartic problem
$\min_{x_0, x_1} (x_0 - \theta_0)^4 + (x_1 - \theta_1)^4$ subject to $x_0 - x_1 = 0$: at
$(x_0, \theta_0) = (0, 0)$, both the global objective and every local objective are strictly
convex on `Set.univ`, and `HasProblemC2Regularity`, `IsGlobalKKT`, `HasGlobalLICQ`, and
`HasGlobalStrictComplementarity` all hold, yet both `HasGlobalSOSC` and `HasLocalSOSC` fail and
every local KKT Jacobian `localKktJac`, `couplingMatrix`, and `projCouplingMatrix 0 0` are
singular. -/
theorem exists_strictConvex_coupled_quartic_not_isUnit_projCouplingMatrix :
    ∃ (P : SeparableCoupledNLP (Fin 2) (fun _ ↦ Fin 1) (fun _ ↦ Fin 1) (Fin 0)
        (fun _ ↦ Fin 0) (fun _ ↦ Fin 0) (Fin 1) (Fin 0)),
      let νLoc₀ : ∀ _ : Fin 2, Fin 0 → ℝ := fun _ ↦ Fin.elim0
      let lamLoc₀ : ∀ _ : Fin 2, Fin 0 → ℝ := fun _ ↦ Fin.elim0
      let ν₀ : Fin 1 → ℝ := 0
      let lam₀ : Fin 0 → ℝ := Fin.elim0
      (∀ x θ, P.toGlobalNLP.obj x θ = (x.ofLp ⟨0, 0⟩ - θ.ofLp (Sum.inl ⟨0, 0⟩)) ^ 4 +
        (x.ofLp ⟨1, 0⟩ - θ.ofLp (Sum.inl ⟨1, 0⟩)) ^ 4) ∧
      (∀ x θ, P.toGlobalNLP.eqCon (Sum.inr 0) x θ = x.ofLp ⟨0, 0⟩ - x.ofLp ⟨1, 0⟩) ∧
      StrictConvexOn ℝ Set.univ (fun x ↦ P.toGlobalNLP.obj x 0) ∧
      (∀ i, StrictConvexOn ℝ Set.univ (fun xi ↦ P.localObj i xi 0)) ∧
      P.HasProblemC2Regularity 0 0 ∧ P.IsGlobalKKT 0 0 νLoc₀ lamLoc₀ ν₀ lam₀ ∧
      P.HasGlobalLICQ 0 0 ∧ P.HasGlobalStrictComplementarity 0 0 lamLoc₀ lam₀ ∧
      ¬ P.HasGlobalSOSC 0 0 νLoc₀ lamLoc₀ ν₀ lam₀ ∧
      ¬ P.HasLocalSOSC 0 0 νLoc₀ lamLoc₀ ν₀ lam₀ ∧
      (∀ k, ¬ IsUnit (P.localKktJac k 0 0 νLoc₀ lamLoc₀ ν₀ lam₀)) ∧
      ¬ IsUnit (P.couplingMatrix 0 0 νLoc₀ lamLoc₀ ν₀ lam₀) ∧
      ¬ IsUnit (P.projCouplingMatrix 0 0 0 0 νLoc₀ lamLoc₀ ν₀ lam₀) := by
  let P : SeparableCoupledNLP (Fin 2) (fun _ ↦ Fin 1) (fun _ ↦ Fin 1) (Fin 0)
      (fun _ ↦ Fin 0) (fun _ ↦ Fin 0) (Fin 1) (Fin 0) :=
    { localObj := fun _ xi θi ↦ (xi.ofLp 0 - θi.ofLp 0) ^ 4, localEqCon := fun _ j ↦ Fin.elim0 j,
      localIneqCon := fun _ r ↦ Fin.elim0 r, couplIneqTerm := fun _ rc ↦ Fin.elim0 rc,
      couplEqTerm := fun i _ xi _ ↦ if i = 0 then xi.ofLp 0 else -xi.ofLp 0 }
  refine ⟨P, ?_⟩; dsimp only
  let νLoc₀ : ∀ _ : Fin 2, Fin 0 → ℝ := fun _ ↦ Fin.elim0
  let lamLoc₀ : ∀ _ : Fin 2, Fin 0 → ℝ := fun _ ↦ Fin.elim0
  let ν₀ : Fin 1 → ℝ := 0
  let lam₀ : Fin 0 → ℝ := Fin.elim0
  have hsc_loc : ∀ i : Fin 2, StrictConvexOn ℝ Set.univ (fun xi ↦ P.localObj i xi 0) :=
    fun _ ↦ by simpa [P] using strictConvexOn_pow_four_fin1
  have hC2 : P.HasProblemC2Regularity qZeroX qZeroTheta := by
    rw [P.hasProblemC2Regularity_iff]
    let xL := fin1Proj.comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
    let pL := fin1Proj.comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
    let xcL := fin1Proj.comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 0)))
    refine ⟨fun _ ↦ ((xL.contDiff.sub pL.contDiff).pow 4).contDiffAt,
      fun _ j ↦ Fin.elim0 j, fun _ r ↦ Fin.elim0 r, fun i _ ↦ ?_, fun _ rc ↦ Fin.elim0 rc⟩
    fin_cases i <;> [exact xcL.contDiff.contDiffAt; exact xcL.contDiff.neg.contDiffAt]
  have hsubL : ∀ (k : Fin 2) (yi : EuclideanSpace ℝ (Fin 1)),
      (P.subproblemNLP k).lagrangian yi (augLocalParam k qZeroTheta ν₀ lam₀)
        (νLoc₀ k) (lamLoc₀ k) = (yi.ofLp 0) ^ 4 :=
    fun _ _ ↦ by simp [ParametricNLP.lagrangian_apply, P, ν₀]
  have hfd1_sub : ∀ (k : Fin 2) (yi : EuclideanSpace ℝ (Fin 1)),
      HasFDerivAt (fun z ↦ (P.subproblemNLP k).lagrangian z
        (augLocalParam k qZeroTheta ν₀ lam₀) (νLoc₀ k) (lamLoc₀ k))
        ((4 * (yi.ofLp 0) ^ 3) • fin1Proj) yi := fun k yi ↦ by
    rw [funext (hsubL k)]
    exact ((fin1Proj.hasFDerivAt (x := yi)).pow 4).congr_fderiv (by ext u; simp)
  have hfd2_sub : ∀ k : Fin 2, fderiv ℝ (fderiv ℝ (fun z ↦ (P.subproblemNLP k).lagrangian z
      (augLocalParam k qZeroTheta ν₀ lam₀) (νLoc₀ k) (lamLoc₀ k))) 0 = 0 := fun k ↦ by
    rw [show fderiv ℝ (fun z ↦ (P.subproblemNLP k).lagrangian z
        (augLocalParam k qZeroTheta ν₀ lam₀) (νLoc₀ k) (lamLoc₀ k)) =
        fun yi : EuclideanSpace ℝ (Fin 1) ↦ (4 * (fin1Proj yi) ^ 3) • fin1Proj from
      funext fun yi ↦ (hfd1_sub k yi).fderiv]
    exact (((((fin1Proj.hasFDerivAt (x := 0)).pow 3).const_mul 4).smul_const
      fin1Proj).congr_fderiv (by ext u v; simp)).fderiv
  let π0 : EuclideanSpace ℝ (Sigma fun _ : Fin 2 ↦ Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, 0⟩
  let π1 : EuclideanSpace ℝ (Sigma fun _ : Fin 2 ↦ Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj ⟨1, 0⟩
  have hfd_eq : fderiv ℝ (fun y ↦ P.toGlobalNLP.eqCon (Sum.inr 0) y qZeroTheta) qZeroX =
      π0 - π1 := by
    have hfn : (fun y ↦ P.toGlobalNLP.eqCon (Sum.inr 0) y qZeroTheta) = fun y ↦ π0 y - π1 y := by
      ext y; simp [P, Fin.sum_univ_two, π0, π1, sub_eq_add_neg]
    rw [hfn]; exact (π0.hasFDerivAt.sub π1.hasFDerivAt).fderiv
  have hnoIneq : ∀ idx : Sigma (fun _ : Fin 2 ↦ Fin 0) ⊕ Fin 0, False :=
    fun | Sum.inl ⟨_, r⟩ => Fin.elim0 r | Sum.inr rc => Fin.elim0 rc
  have hkkt : P.IsGlobalKKT qZeroX qZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀ := by
    rw [P.isGlobalKKT_iff, ParametricNLP.isKKT_iff]
    refine ⟨?_, fun idx ↦ (hnoIneq idx).elim, fun idx ↦ (hnoIneq idx).elim,
      fun idx ↦ (hnoIneq idx).elim, ?_⟩
    · rintro (⟨_, j⟩ | jc); · exact Fin.elim0 j
      · fin_cases jc; simp [P]
    · rw [P.fderiv_toGlobalNLP_lagrangian_eq_sum hC2 νLoc₀ lamLoc₀ ν₀ lam₀]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [map_zero, (hfd1_sub k 0).fderiv]; ext u; simp
  have hlicq : P.HasGlobalLICQ qZeroX qZeroTheta := by
    rw [P.hasGlobalLICQ_iff, ParametricNLP.hasLICQ_iff_forall_sum_eq_zero]; intro v _ _ hsum
    simp only [Fintype.sum_sum_type, Fintype.sum_empty, Fin.sum_univ_one,
      zero_add, add_zero, hfd_eq] at hsum
    have hv0 : v (Sum.inr 0) = 0 := by
      simpa [π0, π1] using DFunLike.congr_fun hsum (EuclideanSpace.single ⟨0, 0⟩ (1 : ℝ))
    refine ⟨funext ?_, funext fun idx ↦ (hnoIneq idx).elim⟩
    rintro (⟨_, j⟩ | jc); · exact Fin.elim0 j
    · fin_cases jc; exact hv0
  have hsc : P.HasGlobalStrictComplementarity qZeroX qZeroTheta lamLoc₀ lam₀ := by
    rw [P.hasGlobalStrictComplementarity_iff, ParametricNLP.hasStrictComplementarity_iff]
    exact fun idx ↦ (hnoIneq idx).elim
  have hnot_gsosc : ¬ P.HasGlobalSOSC qZeroX qZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀ := by
    rw [P.hasGlobalSOSC_iff, ParametricNLP.hasSOSC_iff]; intro hsosc
    let u : EuclideanSpace ℝ (Sigma fun _ : Fin 2 ↦ Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    have hu_cone : u ∈ P.toGlobalNLP.criticalCone qZeroX qZeroTheta
        (Sum.elim (Sigma.uncurry lamLoc₀) lam₀) := by
      rw [ParametricNLP.mem_criticalCone_iff]
      refine ⟨fun idx ↦ (hnoIneq idx).elim, fun idx ↦ (hnoIneq idx).elim, ?_⟩
      rintro (⟨_, j⟩ | jc); · exact Fin.elim0 j
      · fin_cases jc; simp only [Fin.reduceFinMk]; rw [hfd_eq]; simp [u, π0, π1]
    have hu_ne : u ≠ 0 := fun h0 ↦ by simpa [u] using congr_arg (fun z ↦ z.ofLp ⟨0, 0⟩) h0
    have hpos := hsosc u hu_cone hu_ne
    change 0 < fderiv ℝ (fderiv ℝ (fun y ↦ P.toGlobalNLP.lagrangian y qZeroTheta
      (Sum.elim (Sigma.uncurry νLoc₀) ν₀) (Sum.elim (Sigma.uncurry lamLoc₀) lam₀))) qZeroX u u
      at hpos
    rw [P.fderiv_fderiv_toGlobalNLP_lagrangian_eq_sum hC2 νLoc₀ lamLoc₀ ν₀ lam₀ u u] at hpos
    simp_rw [map_zero, hfd2_sub] at hpos; simp at hpos
  have hlocK_zero : ∀ k : Fin 2, P.localKktJac k qZeroX qZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀ = 0 :=
    fun k ↦ by
      rw [P.localKktJac_def]; ext (k₁ | j₁ | r₁) (k₂ | j₂ | r₂) <;> try exact Fin.elim0 ‹Fin 0›
      rw [map_zero, ParametricNLP.kktJacobianMatrix_inl_inl, Optimization.hessianMatrix_apply,
        hfd2_sub k]; simp
  have hGBar_zero : P.blockDiagPrimalInvKkt qZeroX qZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀ = 0 := by
    ext ⟨i, k₁⟩ ⟨j, k₂⟩; rw [P.blockDiagPrimalInvKkt_apply]
    by_cases h : i = j
    · subst h; simp only [↓reduceDIte, ParametricNLP.primalInvKKTBlock_apply, Matrix.zero_apply]
      have hk0 := hlocK_zero i; rw [P.localKktJac_def] at hk0
      rw [hk0, Matrix.inv_zero, Matrix.zero_apply]
    · simp [h]
  have hC_zero : P.couplingMatrix qZeroX qZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀ = 0 := by
    rw [P.couplingMatrix_eq_decomp hC2 νLoc₀ lamLoc₀ ν₀ lam₀, hGBar_zero]
    ext (_ | rc) (_ | rc') <;> try exact Fin.elim0 ‹Fin 0›
    simp
  have hnot_unit_proj :
      ¬ IsUnit (P.projCouplingMatrix 0 0 qZeroX qZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀) := by
    have : Nonempty ↥(P.constraintBall 0 0) :=
      ⟨⟨Sum.inl 0, P.mem_constraintBall_zero_iff.mpr ⟨EuclideanSpace.single 0 1, 0, by simp [P]⟩⟩⟩
    rw [P.projCouplingMatrix_def, hC_zero, Matrix.mul_zero, Matrix.zero_mul]
    exact not_isUnit_zero_matrix
  have : Nonempty (Fin 1 ⊕ Fin 0 ⊕ Fin 0) := ⟨Sum.inl 0⟩
  have : Nonempty (Fin 1 ⊕ Fin 0) := ⟨Sum.inl 0⟩
  exact ⟨fun x θ ↦ by simp [P, Fin.sum_univ_two],
    fun x θ ↦ by simp [P, Fin.sum_univ_two, sub_eq_add_neg],
    strictConvexOn_toGlobalNLP_obj fun i ↦ by simpa [map_zero] using hsc_loc i, hsc_loc, hC2, hkkt,
    hlicq, hsc, hnot_gsosc, fun hls ↦ hnot_gsosc (hls.toGlobalSOSC hC2),
    fun k ↦ hlocK_zero k ▸ not_isUnit_zero_matrix,
    hC_zero ▸ not_isUnit_zero_matrix, hnot_unit_proj⟩

end QuarticSOSCCounterexample

/-! ### 3. Zero-Horizon Complement Superscript in $T_{-k}^\omega$ -/

section LiteralZeroComplCounterexample

namespace SeparableCoupledNLP

/-- When `0 ≤ ω` and `projCouplingMatrix k ω` is invertible, replacing `constraintComplProj k ω`
by `constraintComplProj k 0` in the definition of `localIterMatrixS` produces the identical matrix
`localIterMatrixS k ω`, because `(directConstraintProj k)ᵀ * constraintBallProj k ω *
(projCouplingMatrix k ω)⁻¹ * (constraintBallProj k ω)ᵀ * couplingMatrix` acts as
`(directConstraintProj k)ᵀ` on `constraintBall k ω` and therefore annihilates every overlap column
in `constraintBall k ω \ constraintBall k 0`. -/
theorem localIterMatrixS_eq_of_constraintComplProj_zero
    {ιSub : Type*} {ιVar ιParam : ιSub → Type*} {ιCouplParam : Type*}
    {ιLocEq ιLocIneq : ιSub → Type*} {ιCouplEq ιCouplIneq : Type*}
    [Fintype ιSub] [DecidableEq ιSub] [∀ i, Fintype (ιVar i)] [∀ i, DecidableEq (ιVar i)]
    [∀ i, DecidableEq (ιParam i)] [DecidableEq ιCouplParam]
    [∀ i, Fintype (ιLocEq i)] [∀ i, DecidableEq (ιLocEq i)]
    [∀ i, Fintype (ιLocIneq i)] [∀ i, DecidableEq (ιLocIneq i)]
    [Fintype ιCouplEq] [DecidableEq ιCouplEq] [Fintype ιCouplIneq] [DecidableEq ιCouplIneq]
    {P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq}
    {k : ιSub} {ω : ℤ} (hω : 0 ≤ ω)
    {x : EuclideanSpace ℝ (Sigma ιVar)} {θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)}
    {νLoc : ∀ i, ιLocEq i → ℝ} {lamLoc : ∀ i, ιLocIneq i → ℝ}
    {ν : ιCouplEq → ℝ} {lam : ιCouplIneq → ℝ}
    (hunit : IsUnit (P.projCouplingMatrix k ω x θ νLoc lamLoc ν lam)) :
    -((P.directConstraintProj k)ᵀ * P.constraintBallProj k ω *
        (P.projCouplingMatrix k ω x θ νLoc lamLoc ν lam)⁻¹ *
        ((P.constraintBallProj k ω)ᵀ * P.couplingMatrix x θ νLoc lamLoc ν lam *
          P.constraintComplProj k 0) * (P.constraintComplProj k 0)ᵀ) =
      P.localIterMatrixS k ω x θ νLoc lamLoc ν lam := by
  let C := P.couplingMatrix x θ νLoc lamLoc ν lam
  let T0 := P.directConstraintProj k; let Tω := P.constraintBallProj k ω
  let Tc0 := P.constraintComplProj k 0; let Tcω := P.constraintComplProj k ω
  let Cω := P.projCouplingMatrix k ω x θ νLoc lamLoc ν lam
  have hinv : Cω⁻¹ * Cω = 1 :=
    Matrix.nonsing_inv_mul Cω ((Matrix.isUnit_iff_isUnit_det Cω).mp hunit)
  have hTc0 : Tc0 * Tc0ᵀ = 1 - T0 * T0ᵀ :=
    eq_sub_of_add_eq' (P.constraintBallProj_mul_transpose_add_compl k 0)
  have hTcω : Tcω * Tcωᵀ = 1 - Tω * Tωᵀ :=
    eq_sub_of_add_eq' (P.constraintBallProj_mul_transpose_add_compl k ω)
  have hT0T0 : T0ᵀ * T0 = 1 := by
    ext c₁ c₂; rw [Matrix.mul_apply, Fintype.sum_eq_single c₁.1
      (fun d hne ↦ by simp [T0, directConstraintProj_apply, hne])]
    by_cases h : c₁ = c₂
    · subst h; simp [T0, directConstraintProj_apply]
    · have hval : c₁.1 ≠ c₂.1 := fun hv ↦ h (Subtype.ext hv)
      simp [T0, directConstraintProj_apply, h, hval]
  have hT0Tω : T0ᵀ * Tω * Tωᵀ = T0ᵀ := by
    ext c₀ d; have hmem : c₀.1 ∈ P.constraintBall k ω := P.constraintBall_mono hω c₀.2
    rw [Matrix.mul_apply, Fintype.sum_eq_single ⟨c₀.1, hmem⟩]
    · rw [Matrix.mul_apply, Fintype.sum_eq_single c₀.1
        (fun e hne ↦ by simp [T0, directConstraintProj_apply, hne])]
      simp [T0, Tω, directConstraintProj_apply, constraintBallProj_apply]
    · intro u hne; rw [Matrix.mul_apply, Fintype.sum_eq_single c₀.1
        (fun e hne' ↦ by simp [T0, directConstraintProj_apply, hne'])]
      simp [T0, Tω, directConstraintProj_apply, constraintBallProj_apply,
        show c₀.1 ≠ u.1 from fun h ↦ hne (Subtype.ext h.symm)]
  have habsorb : (Tω * Tωᵀ) * (T0 * T0ᵀ) = T0 * T0ᵀ := by
    have htr : Tω * (Tωᵀ * T0) = T0 := by
      have h := congr_arg Matrix.transpose hT0Tω
      rwa [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_transpose] at h
    calc (Tω * Tωᵀ) * (T0 * T0ᵀ) = (Tω * (Tωᵀ * T0)) * T0ᵀ := by simp only [Matrix.mul_assoc]
      _ = T0 * T0ᵀ := by rw [htr]
  have hcancel1 : T0ᵀ * Tω * Cω⁻¹ * Tωᵀ * C * (Tω * Tωᵀ) = T0ᵀ := by
    have hdef : Tωᵀ * (C * Tω) = Cω := by rw [← Matrix.mul_assoc]; rfl
    calc T0ᵀ * Tω * Cω⁻¹ * Tωᵀ * C * (Tω * Tωᵀ)
      _ = T0ᵀ * Tω * (Cω⁻¹ * (Tωᵀ * (C * Tω))) * Tωᵀ := by simp only [Matrix.mul_assoc]
      _ = T0ᵀ := by rw [hdef, hinv, Matrix.mul_one, hT0Tω]
  have hcancel0 : T0ᵀ * Tω * Cω⁻¹ * Tωᵀ * C * (T0 * T0ᵀ) = T0ᵀ := by
    calc T0ᵀ * Tω * Cω⁻¹ * Tωᵀ * C * (T0 * T0ᵀ)
      _ = (T0ᵀ * Tω * Cω⁻¹ * Tωᵀ * C * (Tω * Tωᵀ)) * (T0 * T0ᵀ) := by
          conv_lhs => rw [← habsorb]
          simp only [Matrix.mul_assoc]
      _ = (T0ᵀ * T0) * T0ᵀ := by rw [hcancel1, Matrix.mul_assoc]
      _ = T0ᵀ := by rw [hT0T0, Matrix.one_mul]
  rw [P.localIterMatrixS_def, P.offDiagCouplingMatrix_def]
  change -(T0ᵀ * Tω * Cω⁻¹ * (Tωᵀ * C * Tc0) * Tc0ᵀ) =
    -(T0ᵀ * Tω * Cω⁻¹ * (Tωᵀ * C * Tcω) * Tcωᵀ)
  congr 1
  calc T0ᵀ * Tω * Cω⁻¹ * (Tωᵀ * C * Tc0) * Tc0ᵀ
    _ = T0ᵀ * Tω * Cω⁻¹ * Tωᵀ * C * (Tc0 * Tc0ᵀ) := by simp only [Matrix.mul_assoc]
    _ = T0ᵀ * Tω * Cω⁻¹ * Tωᵀ * C - T0ᵀ * Tω * Cω⁻¹ * Tωᵀ * C * (T0 * T0ᵀ) := by
        rw [hTc0, Matrix.mul_sub, Matrix.mul_one]
    _ = T0ᵀ * Tω * Cω⁻¹ * Tωᵀ * C - T0ᵀ * Tω * Cω⁻¹ * Tωᵀ * C * (Tω * Tωᵀ) := by
        rw [hcancel0, hcancel1]
    _ = T0ᵀ * Tω * Cω⁻¹ * Tωᵀ * C * (Tcω * Tcωᵀ) := by rw [hTcω, Matrix.mul_sub, Matrix.mul_one]
    _ = T0ᵀ * Tω * Cω⁻¹ * (Tωᵀ * C * Tcω) * Tcωᵀ := by simp only [Matrix.mul_assoc]

end SeparableCoupledNLP

/-- Concrete real-carrier witness on `dynamicStorageDispatchNLP 1` at `ω = 1` demonstrating the
discrepancies caused by replacing `constraintBallCompl k ω` with `constraintBallCompl k 0` in the
complement projection: (1) `constraintBallCompl 0 0` contains a coupling constraint within
bipartite distance `2 * 1 + 1 = 3` of subproblem `0` whereas `constraintBallCompl 0 1 = ∅`;
(2) `constraintBallProj 0 1 * (constraintBallProj 0 1)ᵀ +
constraintComplProj 0 0 * (constraintComplProj 0 0)ᵀ ≠ 1` and the block row decomposition of
`(constraintBallProj 0 1)ᵀ * couplingMatrix` fails; and (3) while `convergenceRateFactor 1 = 0`
and `syncCoordStep 1` reaches the exact solution in one step from any initial vector, forming the
off-diagonal coupling block with `constraintComplProj k 0` produces a spurious off-diagonal `ℓ¹`
sum equal to `3` and a local rate factor at least `6 > 1`. -/
theorem exists_literal_zero_compl_counterexample :
    let P := dynamicStorageDispatchNLP 1
    let νLoc₀ : ∀ _ : Fin 3, Fin 0 → ℝ := fun _ ↦ Fin.elim0
    let lamLoc₀ : ∀ _ : Fin 3, Unit → ℝ := fun _ _ ↦ (1 : ℝ)
    let ν₀ : Fin 2 → ℝ := 0; let lam₀ : Fin 0 → ℝ := Fin.elim0
    let C := P.couplingMatrix 0 0 νLoc₀ lamLoc₀ ν₀ lam₀
    let litOffDiag := fun k : Fin 3 ↦ (P.constraintBallProj k 1)ᵀ * C * P.constraintComplProj k 0
    let litRk := fun k : Fin 3 ↦
      ∑ i : ↥(P.constraintBall k 1), ∑ j : ↥(P.constraintBallCompl k 0), |litOffDiag k i j|
    let litAlpha := Finset.univ.sup' Finset.univ_nonempty fun k : Fin 3 ↦
      let σMax := P.projMaxSingularValue k 1 0 0 νLoc₀ lamLoc₀ ν₀ lam₀
      let σMin := P.projMinSingularValue k 1 0 0 νLoc₀ lamLoc₀ ν₀ lam₀
      let Bk := max (P.projBandwidth k 1 0 0 νLoc₀ lamLoc₀ ν₀ lam₀) 1
      (litRk k * σMax / σMin ^ 2) * ((σMax ^ 2 - σMin ^ 2) / (σMax ^ 2 + σMin ^ 2)) ^
        Int.toNat ⌈(1 : ℝ) / (2 * (Bk : ℝ)) - 1⌉
    P.HasProblemC2Regularity 0 0 ∧ P.IsGlobalKKT 0 0 νLoc₀ lamLoc₀ ν₀ lam₀ ∧
      P.HasGlobalLICQ 0 0 ∧ P.HasGlobalStrictComplementarity 0 0 lamLoc₀ lam₀ ∧
      P.HasLocalSOSC 0 0 νLoc₀ lamLoc₀ ν₀ lam₀ ∧ P.constraintBallCompl 0 1 = ∅ ∧
      (Sum.inl 1 : Fin 2 ⊕ Fin 0) ∈ P.constraintBallCompl 0 0 ∧
      P.couplingBipartiteGraph.edist (Sum.inr (Sum.inl 1)) (Sum.inl 0) ≤
        ((2 * (1 : ℤ) + 1).toNat : ℕ∞) ∧
      P.constraintBallProj 0 1 * (P.constraintBallProj 0 1)ᵀ +
        P.constraintComplProj 0 0 * (P.constraintComplProj 0 0)ᵀ ≠ 1 ∧
      (P.constraintBallProj 0 1)ᵀ * C ≠
        P.projCouplingMatrix 0 1 0 0 νLoc₀ lamLoc₀ ν₀ lam₀ * (P.constraintBallProj 0 1)ᵀ +
          litOffDiag 0 * (P.constraintComplProj 0 0)ᵀ ∧
      (∀ (yStar y : (Fin 2 ⊕ Fin 0) → ℝ),
        P.syncCoordStep 1 0 0 νLoc₀ lamLoc₀ ν₀ lam₀ (C *ᵥ yStar) y = yStar) ∧
      P.convergenceRateFactor 1 0 0 νLoc₀ lamLoc₀ ν₀ lam₀ = 0 ∧
      litRk 0 = 3 ∧ 6 ≤ litAlpha ∧ 1 < litAlpha := by
  dsimp only
  let P := dynamicStorageDispatchNLP 1
  let νLoc₀ : ∀ _ : Fin 3, Fin 0 → ℝ := fun _ ↦ Fin.elim0
  let lamLoc₀ : ∀ _ : Fin 3, Unit → ℝ := fun _ _ ↦ (1 : ℝ)
  let ν₀ : Fin 2 → ℝ := 0; let lam₀ : Fin 0 → ℝ := Fin.elim0
  let C := P.couplingMatrix 0 0 νLoc₀ lamLoc₀ ν₀ lam₀
  obtain ⟨hC2, hkkt, hlicq, hsc, hsosc, _, _, _⟩ := dynamicStorageDispatchNLP_spec 1
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have he0 : e0.ofLp 0 = 1 := by simp [e0]
  have hadj00 : P.couplingBipartiteGraph.Adj (Sum.inr (Sum.inl 0)) (Sum.inl 0) :=
    ⟨e0, 0, by simp [P, he0]⟩
  have hadj10 : P.couplingBipartiteGraph.Adj (Sum.inr (Sum.inl 0)) (Sum.inl 1) :=
    ⟨e0, 0, by simp [P, he0]⟩
  have hadj11 : P.couplingBipartiteGraph.Adj (Sum.inr (Sum.inl 1)) (Sum.inl 1) :=
    ⟨e0, 0, by simp [P, he0]⟩
  have hadj21 : P.couplingBipartiteGraph.Adj (Sum.inr (Sum.inl 1)) (Sum.inl 2) :=
    ⟨e0, 0, by simp [P, he0]⟩
  have hed_1_0 := edist_le_three_of_adj3 hadj11 hadj10 hadj00
  have hball1 : ∀ k : Fin 3, P.constraintBall k 1 = Finset.univ := fun k ↦ by
    ext (s | rc); swap; · exact Fin.elim0 rc
    simp only [Finset.mem_univ, iff_true, SeparableCoupledNLP.mem_constraintBall_iff]
    refine ⟨by omega, ?_⟩
    change P.couplingBipartiteGraph.edist (Sum.inr (Sum.inl s)) (Sum.inl k) ≤ 3
    fin_cases s <;> fin_cases k <;> simp only [Fin.reduceFinMk]
    · rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj00]; decide
    · rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj10]; decide
    · exact edist_le_three_of_adj3 hadj10 hadj11 hadj21
    · exact hed_1_0
    · rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj11]; decide
    · rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj21]; decide
  have hcompl10 : P.constraintBallCompl 0 1 = ∅ := by
    ext c; simp [SeparableCoupledNLP.mem_constraintBallCompl_iff, hball1 0]
  have hcompl00 : P.constraintBallCompl 0 0 = {Sum.inl 1} := by
    ext (s | rc); swap; · exact Fin.elim0 rc
    rw [SeparableCoupledNLP.mem_constraintBallCompl_iff,
      SeparableCoupledNLP.mem_constraintBall_zero_iff, Finset.mem_singleton, Sum.inl.injEq]
    fin_cases s <;> simp only [Fin.reduceFinMk]
    · simpa using hadj00
    · simp [P]
  have hmem_compl00 : (Sum.inl 1 : Fin 2 ⊕ Fin 0) ∈ P.constraintBallCompl 0 0 := by
    simp [hcompl00]
  have hC00 : C (Sum.inl 0) (Sum.inl 0) = 2 := by
    simpa [C] using couplingMatrix_dynamicStorageDispatchNLP_apply 1 0 0
  have hC01 : C (Sum.inl 0) (Sum.inl 1) = -1 := by
    simpa [C, show (timeHorizonGraph 2).Adj 0 1 from Or.inl rfl] using
      couplingMatrix_dynamicStorageDispatchNLP_apply 1 0 1
  have hC10 : C (Sum.inl 1) (Sum.inl 0) = -1 := by
    simpa [C, show (timeHorizonGraph 2).Adj 1 0 from Or.inr rfl] using
      couplingMatrix_dynamicStorageDispatchNLP_apply 1 1 0
  have hC11 : C (Sum.inl 1) (Sum.inl 1) = 2 := by
    simpa [C] using couplingMatrix_dynamicStorageDispatchNLP_apply 1 1 1
  let c0_1 : ↥(P.constraintBall 0 1) := ⟨Sum.inl 0, by simp [hball1 0]⟩
  let c1_1 : ↥(P.constraintBall 0 1) := ⟨Sum.inl 1, by simp [hball1 0]⟩
  let d1_0 : ↥(P.constraintBallCompl 0 0) := ⟨Sum.inl 1, hmem_compl00⟩
  have hproj_sum_ne : P.constraintBallProj 0 1 * (P.constraintBallProj 0 1)ᵀ +
      P.constraintComplProj 0 0 * (P.constraintComplProj 0 0)ᵀ ≠ 1 := by
    intro heq; have h11 := congr_fun (congr_fun heq (Sum.inl 1)) (Sum.inl 1)
    have hb1 : (P.constraintBallProj 0 1 * (P.constraintBallProj 0 1)ᵀ)
        (Sum.inl 1) (Sum.inl 1) = 1 := by
      rw [Matrix.mul_apply, Fintype.sum_eq_single c1_1
        (fun x hne ↦ by simp [show (Sum.inl 1 : Fin 2 ⊕ Fin 0) ≠ x.1 from
          fun h ↦ hne (Subtype.ext h.symm)])]; simp [c1_1]
    have hc0 : (P.constraintComplProj 0 0 * (P.constraintComplProj 0 0)ᵀ)
        (Sum.inl 1) (Sum.inl 1) = 1 := by
      rw [Matrix.mul_apply, sum_subtype_singleton hcompl00]; simp
    rw [Matrix.add_apply, hb1, hc0, Matrix.one_apply_eq] at h11; norm_num at h11
  let litOffDiag := fun k : Fin 3 ↦ (P.constraintBallProj k 1)ᵀ * C * P.constraintComplProj k 0
  have hlit_val : ∀ i : ↥(P.constraintBall 0 1), litOffDiag 0 i d1_0 = C i.1 (Sum.inl 1) :=
    fun i ↦ by
      dsimp only [litOffDiag]
      rw [Matrix.mul_apply, Fintype.sum_eq_single (Sum.inl 1) (fun x hne ↦ by simp [d1_0, hne])]
      simp only [SeparableCoupledNLP.constraintComplProj_apply, d1_0, ↓reduceIte, mul_one,
        Matrix.mul_apply, Matrix.transpose_apply, SeparableCoupledNLP.constraintBallProj_apply]
      rw [Fintype.sum_eq_single i.1 (fun x hne ↦ by simp [hne])]; simp
  have hsplit_ne : (P.constraintBallProj 0 1)ᵀ * C ≠
      P.projCouplingMatrix 0 1 0 0 νLoc₀ lamLoc₀ ν₀ lam₀ * (P.constraintBallProj 0 1)ᵀ +
        litOffDiag 0 * (P.constraintComplProj 0 0)ᵀ := by
    intro heq; have h01 := congr_fun (congr_fun heq c0_1) (Sum.inl 1)
    have hlhs : ((P.constraintBallProj 0 1)ᵀ * C) c0_1 (Sum.inl 1) = -1 := by
      rw [Matrix.mul_apply, Fintype.sum_eq_single (Sum.inl 0) (fun x hne ↦ by simp [c0_1, hne])]
      simp only [Matrix.transpose_apply, SeparableCoupledNLP.constraintBallProj_apply, c0_1,
        ↓reduceIte, one_mul]; exact hC01
    have hrhs1 : (P.projCouplingMatrix 0 1 0 0 νLoc₀ lamLoc₀ ν₀ lam₀ *
        (P.constraintBallProj 0 1)ᵀ) c0_1 (Sum.inl 1) = -1 := by
      rw [Matrix.mul_apply, Fintype.sum_eq_single c1_1
        (fun x hne ↦ by simp [show (Sum.inl 1 : Fin 2 ⊕ Fin 0) ≠ x.1 from
          fun h ↦ hne (Subtype.ext h.symm)]), SeparableCoupledNLP.projCouplingMatrix_apply]
      simp only [Matrix.transpose_apply, SeparableCoupledNLP.constraintBallProj_apply, c0_1, c1_1,
        ↓reduceIte, mul_one]; exact hC01
    have hrhs2 : (litOffDiag 0 * (P.constraintComplProj 0 0)ᵀ) c0_1 (Sum.inl 1) = -1 := by
      rw [Matrix.mul_apply, sum_subtype_singleton hcompl00]
      change litOffDiag 0 c0_1 d1_0 * _ = -1
      rw [hlit_val c0_1]; simp only [Matrix.transpose_apply,
        SeparableCoupledNLP.constraintComplProj_apply, c0_1, ↓reduceIte, mul_one]; exact hC01
    rw [hlhs, Matrix.add_apply, hrhs1, hrhs2] at h01; norm_num at h01
  have hunitProj : ∀ k : Fin 3, IsUnit (P.projCouplingMatrix k 1 0 0 νLoc₀ lamLoc₀ ν₀ lam₀) :=
    fun k ↦ P.projCouplingMatrix_eq_submatrix k 1 _ _ _ _ _ _ ▸
      P.isUnit_submatrix_couplingMatrix hC2 hkkt hlicq hsc hsosc Subtype.val_injective
  have hS_zero : P.stackedIterMatrixS 1 0 0 νLoc₀ lamLoc₀ ν₀ lam₀ = 0 := by
    ext ⟨k, c₀⟩ j; rw [P.stackedIterMatrixS_apply, P.localIterMatrixS_apply zero_le_one]
    simp [hball1 k]
  have hstep_exact : ∀ (yStar y : (Fin 2 ⊕ Fin 0) → ℝ),
      P.syncCoordStep 1 0 0 νLoc₀ lamLoc₀ ν₀ lam₀ (C *ᵥ yStar) y = yStar := fun yStar y ↦ by
    have hfp := P.syncCoordStep_fixedPoint zero_le_one
      (P.exists_isInvolvedIn_of_hasGlobalLICQ hlicq) hunitProj (rfl : C *ᵥ yStar = C *ᵥ yStar)
    have hdiff := P.syncCoordStep_sub_eq 1 0 0 νLoc₀ lamLoc₀ ν₀ lam₀ (C *ᵥ yStar) y yStar
    rw [hS_zero, Matrix.mul_zero, Matrix.zero_mulVec, sub_eq_zero] at hdiff
    exact hdiff.trans hfp
  have hlitRk0 : (∑ i : ↥(P.constraintBall 0 1),
      ∑ j : ↥(P.constraintBallCompl 0 0), |litOffDiag 0 i j|) = 3 := by
    rw [sum_fin2_sum_fin0 (hball1 0), sum_subtype_singleton hcompl00,
      sum_subtype_singleton hcompl00]
    change |litOffDiag 0 c0_1 d1_0| + |litOffDiag 0 c1_1 d1_0| = 3
    rw [hlit_val c0_1, hlit_val c1_1]; dsimp only [c0_1, c1_1]; rw [hC01, hC11]; norm_num
  let Cω := P.projCouplingMatrix 0 1 0 0 νLoc₀ lamLoc₀ ν₀ lam₀
  have hσMax_ge : 2 ≤ P.projMaxSingularValue 0 1 0 0 νLoc₀ lamLoc₀ ν₀ lam₀ := by
    rw [P.projMaxSingularValue_def]; have h := Matrix.norm_apply_le_l2_opNorm Cω c0_1 c0_1
    have hval : Cω c0_1 c0_1 = 2 := by
      dsimp only [Cω]; rw [SeparableCoupledNLP.projCouplingMatrix_apply]; exact hC00
    simpa [hval] using h
  have hσMin_pos : 0 < P.projMinSingularValue 0 1 0 0 νLoc₀ lamLoc₀ ν₀ lam₀ := by
    have : Nonempty ↥(P.constraintBall 0 1) := ⟨c0_1⟩; rw [P.projMinSingularValue_def]
    exact (Matrix.minSingularValue_pos_and_norm_toEuclideanLin_bounds_of_isUnit (hunitProj 0)).1
  have hσMin_le : P.projMinSingularValue 0 1 0 0 νLoc₀ lamLoc₀ ν₀ lam₀ ≤ 1 := by
    rw [P.projMinSingularValue_def]
    let u : EuclideanSpace ℝ ↥(P.constraintBall 0 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr fun h0 ↦ by
      simpa [u] using congr_arg (fun z : EuclideanSpace ℝ _ ↦ z.ofLp c0_1) h0
    have hCu : Cω.toEuclideanLin u = u := by
      ext ⟨s | rc, hx⟩; swap; · exact Fin.elim0 rc
      change (Cω *ᵥ u.ofLp) ⟨Sum.inl s, hx⟩ = 1
      rw [Matrix.mulVec, dotProduct, sum_fin2_sum_fin0 (hball1 0)]
      dsimp only [Cω, u, WithLp.ofLp_toLp]
      simp only [mul_one, SeparableCoupledNLP.projCouplingMatrix_apply]
      change C (Sum.inl s) (Sum.inl 0) + C (Sum.inl s) (Sum.inl 1) = 1
      fin_cases s <;> simp only [Fin.reduceFinMk] <;>
        [rw [hC00, hC01]; rw [hC10, hC11]] <;> norm_num
    have hle := Cω.minSingularValue_mul_norm_le u
    rw [hCu] at hle; exact le_of_mul_le_mul_right (by simpa using hle) hu_pos
  let B0 : ℕ := max (P.projBandwidth 0 1 0 0 νLoc₀ lamLoc₀ ν₀ lam₀) 1
  have hexp0 : Int.toNat ⌈(1 : ℝ) / (2 * (B0 : ℝ)) - 1⌉ = 0 := by
    have hBk : (1 : ℝ) ≤ (B0 : ℝ) := by exact_mod_cast le_max_right _ 1
    have hdiv : (1 : ℝ) / (2 * (B0 : ℝ)) ≤ 1 / 2 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    exact Int.toNat_of_nonpos (Int.ceil_le.mpr (by push_cast; linarith [hdiv]))
  let litTerm := fun k : Fin 3 ↦
    let σMax := P.projMaxSingularValue k 1 0 0 νLoc₀ lamLoc₀ ν₀ lam₀
    let σMin := P.projMinSingularValue k 1 0 0 νLoc₀ lamLoc₀ ν₀ lam₀
    let Bk := max (P.projBandwidth k 1 0 0 νLoc₀ lamLoc₀ ν₀ lam₀) 1
    ((∑ i : ↥(P.constraintBall k 1), ∑ j : ↥(P.constraintBallCompl k 0), |litOffDiag k i j|) *
      σMax / σMin ^ 2) *
      ((σMax ^ 2 - σMin ^ 2) / (σMax ^ 2 + σMin ^ 2)) ^ Int.toNat ⌈(1 : ℝ) / (2 * (Bk : ℝ)) - 1⌉
  have hlit6 : 6 ≤ Finset.univ.sup' Finset.univ_nonempty litTerm := by
    refine le_trans ?_ (Finset.le_sup' litTerm (Finset.mem_univ (0 : Fin 3)))
    dsimp only [litTerm]; change 6 ≤ _ * _ ^ Int.toNat ⌈(1 : ℝ) / (2 * (B0 : ℝ)) - 1⌉
    rw [hlitRk0, hexp0, pow_zero, mul_one]
    have hsq_pos : 0 < P.projMinSingularValue 0 1 0 0 νLoc₀ lamLoc₀ ν₀ lam₀ ^ 2 :=
      sq_pos_of_pos hσMin_pos
    have hsq_le : P.projMinSingularValue 0 1 0 0 νLoc₀ lamLoc₀ ν₀ lam₀ ^ 2 ≤ 1 := by
      nlinarith [hσMin_pos, hσMin_le]
    rw [le_div_iff₀ hsq_pos]; linarith
  exact ⟨hC2, hkkt, hlicq, hsc, hsosc, hcompl10, hmem_compl00, hed_1_0, hproj_sum_ne, hsplit_ne,
    hstep_exact, convergenceRateFactor_eq_zero_of_ball_univ hball1 0 0 νLoc₀ lamLoc₀ ν₀ lam₀,
    hlitRk0, hlit6, by linarith⟩

end LiteralZeroComplCounterexample

/-! ### 4. Squared-Singular-Value Prose Convention in the Convergence Rate -/

section SquaredSingularValueCounterexample

private abbrev crZeroX : EuclideanSpace ℝ (Sigma fun _ : Fin 3 ↦ Fin 1) := 0
private abbrev crZeroTheta : EuclideanSpace ℝ ((Sigma fun _ : Fin 3 ↦ Fin 1) ⊕ Fin 2) := 0

private noncomputable def chainRateNLP :
    SeparableCoupledNLP (Fin 3) (fun _ ↦ Fin 1) (fun _ ↦ Fin 1) (Fin 2)
      (fun _ ↦ Fin 0) (fun _ ↦ Fin 0) (Fin 2) (Fin 0) where
  localObj _ xi θi := (1 / 2 : ℝ) * (xi.ofLp 0 - θi.ofLp 0) ^ 2
  localEqCon _ j _ _ := Fin.elim0 j
  localIneqCon _ r _ _ := Fin.elim0 r
  couplIneqTerm _ rc _ _ := Fin.elim0 rc
  couplEqTerm t s xi θc :=
    if s.1 = t.1 then -(1 / 4 : ℝ) * xi.ofLp 0 - (1 / 4 : ℝ) * θc.ofLp s
    else if s.1 + 1 = t.1 then (1 / 4 : ℝ) * xi.ofLp 0 else 0

private lemma hasProblemC2Regularity_chainRateNLP :
    chainRateNLP.HasProblemC2Regularity crZeroX crZeroTheta := by
  rw [SeparableCoupledNLP.hasProblemC2Regularity_iff]
  let xL := fin1Proj.comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
  let pL := fin1Proj.comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
  let xcL := fin1Proj.comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 2)))
  refine ⟨fun _ ↦ (contDiff_const.mul ((xL.contDiff.sub pL.contDiff).pow 2)).contDiffAt,
    fun _ j ↦ Fin.elim0 j, fun _ r ↦ Fin.elim0 r, fun t s ↦ ?_, fun _ rc ↦ Fin.elim0 rc⟩
  change ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) ↦
    chainRateNLP.couplEqTerm t s q.1 q.2) _
  dsimp only [chainRateNLP]; split_ifs
  · let pcL : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      (EuclideanSpace.proj s).comp (ContinuousLinearMap.snd ℝ _ _)
    exact ((contDiff_const.mul xcL.contDiff).sub (contDiff_const.mul pcL.contDiff)).contDiffAt
  · exact (contDiff_const.mul xcL.contDiff).contDiffAt
  · exact contDiff_const.contDiffAt

private lemma primalInvKKTBlock_chainRateNLP (t : Fin 3) :
    (chainRateNLP.subproblemNLP t).primalInvKKTBlock
      (globalPrimalProj t crZeroX) (augLocalParam t crZeroTheta (0 : Fin 2 → ℝ) Fin.elim0)
      Fin.elim0 Fin.elim0 0 0 = 1 := by
  let Q := chainRateNLP.subproblemNLP t
  let θb := augLocalParam t crZeroTheta (0 : Fin 2 → ℝ) Fin.elim0
  let K := Q.kktJacobianMatrix 0 θb Fin.elim0 Fin.elim0
  have hlag : (fun y ↦ Q.lagrangian y θb Fin.elim0 Fin.elim0) =
      fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (y.ofLp 0) ^ 2 := by
    ext y; simp [Q, ParametricNLP.lagrangian_apply, SeparableCoupledNLP.subproblemNLP_obj,
      SeparableCoupledNLP.subproblemObjective_apply, chainRateNLP, θb]
  have hK1 : K = 1 := by
    ext (k₁ | j₁ | r₁) (k₂ | j₂ | r₂) <;> try exact Fin.elim0 ‹Fin 0›
    fin_cases k₁; fin_cases k₂; simp only [Fin.reduceFinMk]
    dsimp only [K]; rw [ParametricNLP.kktJacobianMatrix_inl_inl, hlag, hessianMatrix_half_sq_fin1]
    rfl
  rw [map_zero, ParametricNLP.primalInvKKTBlock_apply]
  change K⁻¹ (Sum.inl 0) (Sum.inl 0) = 1
  rw [hK1, Matrix.inv_eq_right_inv (Matrix.mul_one 1), Matrix.one_apply_eq]

private lemma couplEqJacX_chainRateNLP (t : Fin 3) (s : Fin 2) :
    chainRateNLP.couplEqJacX t crZeroX crZeroTheta s 0 =
      if s.1 = t.1 then -(1 / 4 : ℝ) else if s.1 + 1 = t.1 then (1 / 4 : ℝ) else 0 := by
  rw [SeparableCoupledNLP.couplEqJacX_apply, map_zero, map_zero]
  by_cases h0 : s.1 = t.1
  · have hd : HasFDerivAt (fun yi ↦ chainRateNLP.couplEqTerm t s yi 0)
        ((-(1 / 4 : ℝ)) • fin1Proj) 0 :=
      (fin1Proj.hasFDerivAt.const_mul (-(1 / 4 : ℝ))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun yi ↦ by simp [chainRateNLP, h0])
    rw [hd.fderiv]; simp [h0]
  · by_cases h1 : s.1 + 1 = t.1
    · have hd : HasFDerivAt (fun yi ↦ chainRateNLP.couplEqTerm t s yi 0)
          ((1 / 4 : ℝ) • fin1Proj) 0 :=
        (fin1Proj.hasFDerivAt.const_mul (1 / 4 : ℝ)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun yi ↦ by simp [chainRateNLP, h0, h1])
      rw [hd.fderiv]; simp [h0, h1]
    · have hfn : (fun yi ↦ chainRateNLP.couplEqTerm t s yi 0) = fun _ ↦ (0 : ℝ) := by
        ext yi; simp [chainRateNLP, h0, h1]
      rw [hfn]; simp [h0, h1]

private lemma couplingMatrix_chainRateNLP (s₁ s₂ : Fin 2) :
    chainRateNLP.couplingMatrix crZeroX crZeroTheta (fun _ ↦ Fin.elim0) (fun _ ↦ Fin.elim0)
      0 Fin.elim0 (Sum.inl s₁) (Sum.inl s₂) =
      if s₁ = s₂ then (1 / 8 : ℝ) else -(1 / 16 : ℝ) := by
  let D1 : Matrix (Fin 2 ⊕ Fin 0) (Fin 2 ⊕ Fin 0) ℝ :=
    Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 (Matrix.diagonal Fin.elim0)
  rw [chainRateNLP.couplingMatrix_eq_decomp hasProblemC2Regularity_chainRateNLP
      (fun _ ↦ Fin.elim0) (fun _ ↦ Fin.elim0) 0 Fin.elim0,
    Matrix.mul_assoc D1, Matrix.mul_assoc D1,
    chainRateNLP.couplingGradMatrix_mul_blockDiag_mul_transpose crZeroX crZeroTheta
      (fun _ ↦ Fin.elim0) (fun _ ↦ Fin.elim0) 0 Fin.elim0]
  simp only [D1, Matrix.sub_apply, Matrix.fromBlocks_apply₁₁, Matrix.one_apply, Matrix.zero_apply,
    sub_zero, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_empty, add_zero]
  simp_rw [Matrix.sum_apply, Fin.sum_univ_three, Matrix.fromBlocks_apply₁₁, Matrix.mul_apply,
    Fin.sum_univ_one, Matrix.transpose_apply, primalInvKKTBlock_chainRateNLP,
    couplEqJacX_chainRateNLP]
  fin_cases s₁ <;> fin_cases s₂ <;> simp <;> norm_num

/-- Three-subproblem, two-coupling-equality strongly convex chain quadratic program demonstrating
that defining $\bar{\sigma}_k^2$ and $\underline{\sigma}_k^2$ as the largest and smallest singular
values of $\partial C_k^\omega$ ($\bar{\sigma}_k = \sqrt{\|\partial C_k^\omega\|}$,
$\underline{\sigma}_k = \sqrt{\sigma_{\min}(\partial C_k^\omega)}$) strictly underestimates the
single-step synchronous coordination error at $\omega = 0$: `convergenceRateFactor 0 = 1 / 2 < 1`,
whereas `alphaSq = (1 / 2) * √(1 / 8) < 1 / 4` violates
`‖syncCoordStep 0 ... qVec y₀ - yStar‖ ≤ alphaSq ^ 1 * ‖y₀ - yStar‖` at `y₀ = 0`,
`yStar = fun _ ↦ 1`. -/
theorem exists_squared_singularValue_rate_counterexample :
    ∃ (P : SeparableCoupledNLP (Fin 3) (fun _ ↦ Fin 1) (fun _ ↦ Fin 1) (Fin 2)
        (fun _ ↦ Fin 0) (fun _ ↦ Fin 0) (Fin 2) (Fin 0)),
      let νLoc₀ : ∀ _ : Fin 3, Fin 0 → ℝ := fun _ ↦ Fin.elim0
      let lamLoc₀ : ∀ _ : Fin 3, Fin 0 → ℝ := fun _ ↦ Fin.elim0
      let ν₀ : Fin 2 → ℝ := 0; let lam₀ : Fin 0 → ℝ := Fin.elim0
      let Rk := fun k : Fin 3 ↦ P.offDiagRowAbsSum k 0 0 0 νLoc₀ lamLoc₀ ν₀ lam₀
      let sMax := fun k : Fin 3 ↦ P.projMaxSingularValue k 0 0 0 νLoc₀ lamLoc₀ ν₀ lam₀
      let sMin := fun k : Fin 3 ↦ P.projMinSingularValue k 0 0 0 νLoc₀ lamLoc₀ ν₀ lam₀
      let Bk := fun k : Fin 3 ↦ P.projBandwidth k 0 0 0 νLoc₀ lamLoc₀ ν₀ lam₀
      let alphaSq := Finset.univ.sup' Finset.univ_nonempty fun k : Fin 3 ↦
        (Rk k * Real.sqrt (sMax k) / sMin k) * ((sMax k - sMin k) / (sMax k + sMin k)) ^
          Int.toNat ⌈(0 : ℝ) / (2 * (max (Bk k) 1 : ℝ)) - 1⌉
      let yStar : (Fin 2 ⊕ Fin 0) → ℝ := fun _ ↦ 1
      let qVec := P.couplingMatrix 0 0 νLoc₀ lamLoc₀ ν₀ lam₀ *ᵥ yStar
      let y₀ : (Fin 2 ⊕ Fin 0) → ℝ := 0
      StrictConvexOn ℝ Set.univ (fun x ↦ P.toGlobalNLP.obj x 0) ∧
      (∀ t, StrictConvexOn ℝ Set.univ (fun xi ↦ P.localObj t xi 0)) ∧
      P.HasProblemC2Regularity 0 0 ∧ P.IsGlobalKKT 0 0 νLoc₀ lamLoc₀ ν₀ lam₀ ∧
      P.HasGlobalLICQ 0 0 ∧ P.HasGlobalStrictComplementarity 0 0 lamLoc₀ lam₀ ∧
      P.HasLocalSOSC 0 0 νLoc₀ lamLoc₀ ν₀ lam₀ ∧
      P.convergenceRateFactor 0 0 0 νLoc₀ lamLoc₀ ν₀ lam₀ = 1 / 2 ∧
      alphaSq ^ 1 * ‖y₀ - yStar‖ <
        ‖P.syncCoordStep 0 0 0 νLoc₀ lamLoc₀ ν₀ lam₀ qVec y₀ - yStar‖ := by
  let P := chainRateNLP; refine ⟨P, ?_⟩; dsimp only
  let νLoc₀ : ∀ _ : Fin 3, Fin 0 → ℝ := fun _ ↦ Fin.elim0
  let lamLoc₀ : ∀ _ : Fin 3, Fin 0 → ℝ := fun _ ↦ Fin.elim0
  let ν₀ : Fin 2 → ℝ := 0; let lam₀ : Fin 0 → ℝ := Fin.elim0
  have hC2 := hasProblemC2Regularity_chainRateNLP
  have hsc_loc : ∀ t : Fin 3, StrictConvexOn ℝ Set.univ (fun xi ↦ P.localObj t xi 0) :=
    fun _ ↦ by simpa [P, chainRateNLP] using strictConvexOn_quad_shift_linear 0 0
  have hsubL : ∀ t : Fin 3, (fun yi ↦ (P.subproblemNLP t).lagrangian yi
      (augLocalParam t crZeroTheta ν₀ lam₀) (νLoc₀ t) (lamLoc₀ t)) =
      fun yi : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (yi.ofLp 0) ^ 2 := fun t ↦ by
    ext yi; simp [P, ParametricNLP.lagrangian_apply, SeparableCoupledNLP.subproblemNLP_obj,
      SeparableCoupledNLP.subproblemObjective_apply, chainRateNLP, ν₀]
  have hnoIneq : ∀ idx : Sigma (fun _ : Fin 3 ↦ Fin 0) ⊕ Fin 0, False :=
    fun | Sum.inl ⟨_, r⟩ => Fin.elim0 r | Sum.inr rc => Fin.elim0 rc
  have hkkt : P.IsGlobalKKT crZeroX crZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀ := by
    rw [P.isGlobalKKT_iff, ParametricNLP.isKKT_iff]
    refine ⟨?_, fun idx ↦ (hnoIneq idx).elim, fun idx ↦ (hnoIneq idx).elim,
      fun idx ↦ (hnoIneq idx).elim, ?_⟩
    · rintro (⟨_, j⟩ | s); · exact Fin.elim0 j
      · fin_cases s <;> simp [P, chainRateNLP]
    · rw [P.fderiv_toGlobalNLP_lagrangian_eq_sum hC2 νLoc₀ lamLoc₀ ν₀ lam₀]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [map_zero, hsubL t, fderiv_half_sq_fin1]; ext u; simp
  have hlicq : P.HasGlobalLICQ crZeroX crZeroTheta := by
    let EGlob := EuclideanSpace ℝ (Sigma fun _ : Fin 3 ↦ Fin 1)
    let π0 : EGlob →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, 0⟩
    let π1 : EGlob →L[ℝ] ℝ := EuclideanSpace.proj ⟨1, 0⟩
    let π2 : EGlob →L[ℝ] ℝ := EuclideanSpace.proj ⟨2, 0⟩
    have hf0 : fderiv ℝ (fun y ↦ P.toGlobalNLP.eqCon (Sum.inr 0) y crZeroTheta) crZeroX =
        (-(1 / 4 : ℝ)) • π0 + (1 / 4 : ℝ) • π1 := by
      have hfn : (fun y ↦ P.toGlobalNLP.eqCon (Sum.inr 0) y crZeroTheta) =
          fun y ↦ -(1 / 4 : ℝ) * π0 y + (1 / 4 : ℝ) * π1 y := by
        ext y; simp [P, chainRateNLP, Fin.sum_univ_three, π0, π1]; rfl
      rw [hfn]; exact ((π0.hasFDerivAt.const_mul _).add (π1.hasFDerivAt.const_mul _)).fderiv
    have hf1 : fderiv ℝ (fun y ↦ P.toGlobalNLP.eqCon (Sum.inr 1) y crZeroTheta) crZeroX =
        (-(1 / 4 : ℝ)) • π1 + (1 / 4 : ℝ) • π2 := by
      have hfn : (fun y ↦ P.toGlobalNLP.eqCon (Sum.inr 1) y crZeroTheta) =
          fun y ↦ -(1 / 4 : ℝ) * π1 y + (1 / 4 : ℝ) * π2 y := by
        ext y; simp [P, chainRateNLP, Fin.sum_univ_three, π1, π2]; rfl
      rw [hfn]; exact ((π1.hasFDerivAt.const_mul _).add (π2.hasFDerivAt.const_mul _)).fderiv
    rw [P.hasGlobalLICQ_iff, ParametricNLP.hasLICQ_iff_forall_sum_eq_zero]; intro v _ _ hsum
    simp only [Fintype.sum_sum_type, Fintype.sum_empty, Fin.sum_univ_two,
      zero_add, add_zero, hf0, hf1] at hsum
    have hv0 : v (Sum.inr 0) = 0 := by
      have hev := DFunLike.congr_fun hsum (EuclideanSpace.single ⟨0, 0⟩ (1 : ℝ))
      simp [π0, π1, π2] at hev; linarith
    have hv1 : v (Sum.inr 1) = 0 := by
      have hev := DFunLike.congr_fun hsum (EuclideanSpace.single ⟨2, 0⟩ (1 : ℝ))
      simp [π0, π1, π2] at hev; linarith
    refine ⟨funext ?_, funext fun idx ↦ (hnoIneq idx).elim⟩
    rintro (⟨_, j⟩ | s); · exact Fin.elim0 j
    · fin_cases s <;> [exact hv0; exact hv1]
  have hsc : P.HasGlobalStrictComplementarity crZeroX crZeroTheta lamLoc₀ lam₀ := by
    rw [P.hasGlobalStrictComplementarity_iff, ParametricNLP.hasStrictComplementarity_iff]
    exact fun idx ↦ (hnoIneq idx).elim
  have hsosc : P.HasLocalSOSC crZeroX crZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀ := by
    rw [P.hasLocalSOSC_iff]; intro t
    refine (P.subproblemNLP t).hasSOSC_of_posDef_hessianMatrix ?_
    rw [map_zero, hsubL t, hessianMatrix_half_sq_fin1]; exact posDef_one_fin1
  let e1 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he1 : e1.ofLp 0 = 1 := by simp [e1]
  have hb0 : P.constraintBall 0 0 = {Sum.inl 0} := by
    ext (s | rc); swap; · exact Fin.elim0 rc
    rw [P.mem_constraintBall_zero_iff, Finset.mem_singleton, Sum.inl.injEq]
    fin_cases s <;> simp only [Fin.reduceFinMk]
    · simpa using (⟨e1, 0, by simp [P, chainRateNLP, he1]⟩ : P.IsInvolvedIn 0 (Sum.inl 0))
    · simp [P, chainRateNLP]
  have hb1 : P.constraintBall 1 0 = Finset.univ := by
    ext (s | rc); swap; · exact Fin.elim0 rc
    rw [P.mem_constraintBall_zero_iff]; simp only [Finset.mem_univ, iff_true]
    fin_cases s <;> exact ⟨e1, 0, by simp [P, chainRateNLP, he1]⟩
  have hb2 : P.constraintBall 2 0 = {Sum.inl 1} := by
    ext (s | rc); swap; · exact Fin.elim0 rc
    rw [P.mem_constraintBall_zero_iff, Finset.mem_singleton, Sum.inl.injEq]
    fin_cases s <;> simp only [Fin.reduceFinMk]
    · simp [P, chainRateNLP]
    · simpa using (⟨e1, 0, by simp [P, chainRateNLP, he1]⟩ : P.IsInvolvedIn 2 (Sum.inl 1))
  have hc0 : P.constraintBallCompl 0 0 = {Sum.inl 1} := by
    ext (s | rc); · rw [P.mem_constraintBallCompl_iff, hb0]; fin_cases s <;> simp
    · exact Fin.elim0 rc
  have hc1 : P.constraintBallCompl 1 0 = ∅ := by ext c; simp [P.mem_constraintBallCompl_iff, hb1]
  have hc2 : P.constraintBallCompl 2 0 = {Sum.inl 0} := by
    ext (s | rc); · rw [P.mem_constraintBallCompl_iff, hb2]; fin_cases s <;> simp
    · exact Fin.elim0 rc
  have hRk0 : P.offDiagRowAbsSum 0 0 crZeroX crZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀ = 1 / 16 := by
    rw [P.offDiagRowAbsSum_def, sum_subtype_singleton hb0, sum_subtype_singleton hc0,
      SeparableCoupledNLP.offDiagCouplingMatrix_apply]
    dsimp only [P, νLoc₀, lamLoc₀, ν₀, lam₀]; rw [couplingMatrix_chainRateNLP]; norm_num
  have hRk1 : P.offDiagRowAbsSum 1 0 crZeroX crZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀ = 0 := by
    rw [P.offDiagRowAbsSum_def]
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun j _ ↦
      False.elim (by simpa [hc1] using j.2)
  have hRk2 : P.offDiagRowAbsSum 2 0 crZeroX crZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀ = 1 / 16 := by
    rw [P.offDiagRowAbsSum_def, sum_subtype_singleton hb2, sum_subtype_singleton hc2,
      SeparableCoupledNLP.offDiagCouplingMatrix_apply]
    dsimp only [P, νLoc₀, lamLoc₀, ν₀, lam₀]; rw [couplingMatrix_chainRateNLP]; norm_num
  have hsing : ∀ (k : Fin 3) (s : Fin 2), P.constraintBall k 0 = {Sum.inl s} →
      P.projMaxSingularValue k 0 crZeroX crZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀ = 1 / 8 ∧
      P.projMinSingularValue k 0 crZeroX crZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀ = 1 / 8 :=
    fun k s hbs ↦ opNorm_and_minSingularValue_of_card_one (by norm_num)
      (by rw [Fintype.card_coe, hbs, Finset.card_singleton]) <| by
        ext a b; have ha : a.1 = Sum.inl s := Finset.mem_singleton.mp (hbs ▸ a.2)
        have hb' : b.1 = Sum.inl s := Finset.mem_singleton.mp (hbs ▸ b.2)
        have hab_eq : a = b := Subtype.ext (ha.trans hb'.symm); subst hab_eq
        rw [SeparableCoupledNLP.projCouplingMatrix_apply, ha, Matrix.diagonal_apply_eq]
        dsimp only [P, νLoc₀, lamLoc₀, ν₀, lam₀]; rw [couplingMatrix_chainRateNLP]; simp
  have hsing0 := hsing 0 0 hb0; have hsing2 := hsing 2 1 hb2
  have hexp0 : ∀ r : ℝ, Int.toNat ⌈(0 : ℝ) / r - 1⌉ = 0 :=
    fun _ ↦ Int.toNat_of_nonpos (Int.ceil_le.mpr (by norm_num))
  have htrueRate : P.convergenceRateFactor 0 crZeroX crZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀ =
      1 / 2 := by
    have hl0 : P.localConvergenceRateFactor 0 0 crZeroX crZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀ =
        1 / 2 := by
      rw [P.localConvergenceRateFactor_def]; dsimp only
      rw [Int.cast_zero, hRk0, hsing0.1, hsing0.2, hexp0]; norm_num
    have hl1 : P.localConvergenceRateFactor 1 0 crZeroX crZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀ =
        0 := by rw [P.localConvergenceRateFactor_def]; dsimp only; rw [hRk1]; ring
    have hl2 : P.localConvergenceRateFactor 2 0 crZeroX crZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀ =
        1 / 2 := by
      rw [P.localConvergenceRateFactor_def]; dsimp only
      rw [Int.cast_zero, hRk2, hsing2.1, hsing2.2, hexp0]; norm_num
    refine le_antisymm ?_ (by
      rw [← hl0]
      exact P.localConvergenceRateFactor_le_convergenceRateFactor 0 crZeroX crZeroTheta
        νLoc₀ lamLoc₀ ν₀ lam₀ 0)
    rw [P.convergenceRateFactor_def]; refine Finset.sup'_le _ _ fun k _ ↦ ?_
    fin_cases k <;> simp only [Fin.reduceFinMk] <;> linarith
  let sqTerm := fun k : Fin 3 ↦
    let Rk := P.offDiagRowAbsSum k 0 crZeroX crZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀
    let sMax := P.projMaxSingularValue k 0 crZeroX crZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀
    let sMin := P.projMinSingularValue k 0 crZeroX crZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀
    let Bk := P.projBandwidth k 0 crZeroX crZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀
    (Rk * Real.sqrt sMax / sMin) *
      ((sMax - sMin) / (sMax + sMin)) ^ Int.toNat ⌈(0 : ℝ) / (2 * (max Bk 1 : ℝ)) - 1⌉
  have halphaSq : Finset.univ.sup' Finset.univ_nonempty sqTerm =
      (1 / 2 : ℝ) * Real.sqrt (1 / 8 : ℝ) := by
    have ht0 : sqTerm 0 = (1 / 2 : ℝ) * Real.sqrt (1 / 8 : ℝ) := by
      dsimp only [sqTerm]; rw [hRk0, hsing0.1, hsing0.2, hexp0, pow_zero, mul_one]; ring
    refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ ?_)
      (ht0 ▸ Finset.le_sup' sqTerm (Finset.mem_univ (0 : Fin 3)))
    fin_cases k <;> simp only [Fin.reduceFinMk]
    · exact ht0.le
    · dsimp only [sqTerm]; rw [hRk1]; simp
    · dsimp only [sqTerm]; rw [hRk2, hsing2.1, hsing2.2, hexp0, pow_zero, mul_one]; linarith
  let yStar : (Fin 2 ⊕ Fin 0) → ℝ := fun _ ↦ 1
  let qVec := P.couplingMatrix crZeroX crZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀ *ᵥ yStar
  have hunitProj : ∀ k : Fin 3,
      IsUnit (P.projCouplingMatrix k 0 crZeroX crZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀) :=
    fun k ↦ P.projCouplingMatrix_eq_submatrix k 0 _ _ _ _ _ _ ▸
      P.isUnit_submatrix_couplingMatrix hC2 hkkt hlicq hsc hsosc Subtype.val_injective
  have hfp := P.syncCoordStep_fixedPoint le_rfl (P.exists_isInvolvedIn_of_hasGlobalLICQ hlicq)
    hunitProj (rfl : P.couplingMatrix crZeroX crZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀ *ᵥ yStar = qVec)
  have hC0_inv : (P.projCouplingMatrix 0 0 crZeroX crZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀)⁻¹ =
      Matrix.diagonal fun _ ↦ (8 : ℝ) := by
    refine Matrix.inv_eq_right_inv ?_; ext a b
    have ha : a.1 = Sum.inl 0 := Finset.mem_singleton.mp (hb0 ▸ a.2)
    have hb' : b.1 = Sum.inl 0 := Finset.mem_singleton.mp (hb0 ▸ b.2)
    have hab_eq : a = b := Subtype.ext (ha.trans hb'.symm)
    subst hab_eq; rw [Matrix.mul_apply, sum_subtype_singleton hb0]
    have hau : a = ⟨Sum.inl 0, hb0 ▸ Finset.mem_singleton_self _⟩ := Subtype.ext ha; subst hau
    rw [SeparableCoupledNLP.projCouplingMatrix_apply, Matrix.diagonal_apply_eq,
      Matrix.one_apply_eq]
    dsimp only [P, νLoc₀, lamLoc₀, ν₀, lam₀]; rw [couplingMatrix_chainRateNLP]; norm_num
  have hcnt0 : (P.involvedCount (Sum.inl 0) : ℝ) = 2 := by
    have hinv0 : P.involvedSubproblems (Sum.inl 0) = {0, 1} := by
      ext k; rw [P.mem_involvedSubproblems_iff, ← P.mem_constraintBall_zero_iff]
      fin_cases k <;> simp [hb0, hb1, hb2]
    rw [P.involvedCount_def, hinv0]; norm_num
  have hdiff0 : (P.syncCoordStep 0 crZeroX crZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀ qVec 0 - yStar)
      (Sum.inl 0) = -(1 / 4 : ℝ) := by
    have hsub : P.syncCoordStep 0 crZeroX crZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀ qVec 0 - yStar =
        -(P.aggregationMatrix *ᵥ
          (P.stackedIterMatrixS 0 crZeroX crZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀ *ᵥ yStar)) := by
      calc P.syncCoordStep 0 crZeroX crZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀ qVec 0 - yStar
        _ = P.syncCoordStep 0 crZeroX crZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀ qVec 0 -
              P.syncCoordStep 0 crZeroX crZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀ qVec yStar := by
            conv_lhs => rhs; rw [← hfp]
        _ = (P.aggregationMatrix *
              P.stackedIterMatrixS 0 crZeroX crZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀) *ᵥ (0 - yStar) :=
            P.syncCoordStep_sub_eq 0 crZeroX crZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀ qVec 0 yStar
        _ = -(P.aggregationMatrix *ᵥ
              (P.stackedIterMatrixS 0 crZeroX crZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀ *ᵥ yStar)) := by
            rw [zero_sub, Matrix.mulVec_neg, Matrix.mulVec_mulVec]
    rw [hsub, Pi.neg_apply, Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fin.sum_univ_three,
      sum_subtype_singleton hb0, sum_subtype_singleton hb2]
    have hs0 : (P.stackedIterMatrixS 0 crZeroX crZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀ *ᵥ yStar)
        ⟨0, ⟨Sum.inl 0, hb0 ▸ Finset.mem_singleton_self _⟩⟩ = 1 / 2 := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
        Fintype.sum_empty, add_zero, SeparableCoupledNLP.stackedIterMatrixS_apply,
        P.localIterMatrixS_apply le_rfl, hb0, Finset.mem_singleton, Sum.inl.injEq,
        Fin.isValue, ↓reduceIte, zero_mul, zero_add, one_ne_zero]
      rw [sum_subtype_singleton hb0, hC0_inv, Matrix.diagonal_apply_eq]
      dsimp only [yStar, P, νLoc₀, lamLoc₀, ν₀, lam₀]; rw [couplingMatrix_chainRateNLP]; norm_num
    have hs1 : ∑ x : ↥(P.constraintBall 1 0), P.aggregationMatrix (Sum.inl 0) ⟨1, x⟩ *
        (P.stackedIterMatrixS 0 crZeroX crZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀ *ᵥ yStar) ⟨1, x⟩ = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        simp [Matrix.mulVec, dotProduct, SeparableCoupledNLP.stackedIterMatrixS_apply,
          P.localIterMatrixS_apply le_rfl, hb1]
    rw [hs0, hs1, SeparableCoupledNLP.aggregationMatrix_apply,
      SeparableCoupledNLP.aggregationMatrix_apply, hcnt0]; norm_num
  have herr_ge : (1 / 4 : ℝ) ≤
      ‖P.syncCoordStep 0 crZeroX crZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀ qVec 0 - yStar‖ := by
    have hle := norm_le_pi_norm
      (P.syncCoordStep 0 crZeroX crZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀ qVec 0 - yStar) (Sum.inl 0)
    rw [hdiff0] at hle; norm_num at hle; exact hle
  have hy0_norm : ‖(0 : (Fin 2 ⊕ Fin 0) → ℝ) - yStar‖ = 1 := by
    have : Nonempty (Fin 2 ⊕ Fin 0) := ⟨Sum.inl 0⟩
    rw [zero_sub, norm_neg, pi_norm_const]; norm_num
  have hlt_quarter : (1 / 2 : ℝ) * Real.sqrt (1 / 8 : ℝ) < 1 / 4 := by
    have hsq : ((1 / 2 : ℝ) * Real.sqrt (1 / 8 : ℝ)) ^ 2 < (1 / 4 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num : (0 : ℝ) ≤ 1 / 4) hsq
  refine ⟨strictConvexOn_toGlobalNLP_obj fun t ↦ by simpa [map_zero] using hsc_loc t,
    hsc_loc, hC2, hkkt, hlicq, hsc, hsosc, htrueRate, ?_⟩
  change Finset.univ.sup' Finset.univ_nonempty sqTerm ^ 1 * _ < _
  rw [halphaSq, pow_one, hy0_norm, mul_one]; exact hlt_quarter.trans_le herr_ge

end SquaredSingularValueCounterexample

/-! ### 5. Sign Convention in the Coupling Matrix Block Decomposition -/

section Eq12SignCounterexample

/-- Concrete sign-mismatch witness on `dynamicStorageDispatchNLP 0` at `(0, 0)`: all regularity,
first- and second-order optimality, constraint qualification, and strict complementarity
assumptions hold jointly, and `couplingMatrix` has entry `2` at `(Sum.inl 0, Sum.inl 0)`, whereas
the negated block expression
`-fromBlocks 1 0 0 (diagonal lam₀) * couplingGradMatrix * blockDiagPrimalInvKkt *
(couplingGradMatrix)ᵀ - fromBlocks 0 0 0 (diagonal ...)` evaluates to `-2` and therefore differs
from `couplingMatrix`. -/
theorem exists_eq12_literal_sign_mismatch :
    let P := dynamicStorageDispatchNLP 0
    let νLoc₀ : ∀ _ : Fin 2, Fin 0 → ℝ := fun _ ↦ Fin.elim0
    let lamLoc₀ : ∀ _ : Fin 2, Unit → ℝ := fun _ _ ↦ (1 : ℝ)
    let ν₀ : Fin 1 → ℝ := 0; let lam₀ : Fin 0 → ℝ := Fin.elim0
    let x₀ : EuclideanSpace ℝ (Sigma fun _ : Fin 2 ↦ Fin 2) := 0
    let θ₀ : EuclideanSpace ℝ ((Sigma fun _ : Fin 2 ↦ Unit) ⊕ Fin 1) := 0
    P.HasProblemC2Regularity x₀ θ₀ ∧ P.IsGlobalKKT x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ ∧
      P.HasGlobalLICQ x₀ θ₀ ∧ P.HasGlobalStrictComplementarity x₀ θ₀ lamLoc₀ lam₀ ∧
      P.HasLocalSOSC x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ ∧
      -Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 (Matrix.diagonal lam₀) *
          P.couplingGradMatrix x₀ θ₀ * P.blockDiagPrimalInvKkt x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ *
          (P.couplingGradMatrix x₀ θ₀)ᵀ -
        Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
          (Matrix.diagonal fun rc ↦
            ∑ i : Fin 2, P.couplIneqTerm i rc (globalPrimalProj i x₀) (couplParamProj θ₀)) ≠
        P.couplingMatrix x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ := by
  dsimp only
  let P := dynamicStorageDispatchNLP 0
  let νLoc₀ : ∀ _ : Fin 2, Fin 0 → ℝ := fun _ ↦ Fin.elim0
  let lamLoc₀ : ∀ _ : Fin 2, Unit → ℝ := fun _ _ ↦ (1 : ℝ)
  let ν₀ : Fin 1 → ℝ := 0; let lam₀ : Fin 0 → ℝ := Fin.elim0
  obtain ⟨hC2, hkkt, hlicq, hsc, hsosc, _, _, _⟩ := dynamicStorageDispatchNLP_spec 0
  refine ⟨hC2, hkkt, hlicq, hsc, hsosc, fun heq ↦ ?_⟩
  have hval : P.couplingMatrix 0 0 νLoc₀ lamLoc₀ ν₀ lam₀ (Sum.inl 0) (Sum.inl 0) = 2 := by
    simpa [P, νLoc₀, lamLoc₀, ν₀, lam₀] using couplingMatrix_dynamicStorageDispatchNLP_apply 0 0 0
  have hdecomp := congr_fun (congr_fun
    (P.couplingMatrix_eq_decomp hC2 νLoc₀ lamLoc₀ ν₀ lam₀) (Sum.inl 0)) (Sum.inl 0)
  have hentry := congr_fun (congr_fun heq (Sum.inl 0)) (Sum.inl 0)
  simp only [Matrix.sub_apply, Matrix.fromBlocks_apply₁₁, Matrix.zero_apply, sub_zero,
    Matrix.neg_mul, Matrix.neg_apply] at hdecomp hentry
  rw [hval] at hdecomp hentry; linarith

end Eq12SignCounterexample

/-! ### 6. Reordered Centralized KKT Block Structure and Schur-Complement Sign -/

section ReorderedGlobalKKTCounterexample

/-- Concrete witness for `README.md#formalization-notes` Item 5: on a strongly convex
three-subproblem
`SeparableCoupledNLP` satisfying `HasProblemC2Regularity`, `IsGlobalKKT`, `HasGlobalLICQ`,
`HasGlobalStrictComplementarity`, and `HasLocalSOSC`, the reordered centralized KKT Jacobian has a
nonzero bottom-right entry (from an inactive coupling inequality), asymmetric off-diagonal coupling
blocks (from an active coupling multiplier $\lambda_0^\star \ne 1$), and determinant equal to
$(\prod_i \det K_i) \det(-\partial C) \ne (\prod_i \det K_i) \det(\partial C)$. -/
theorem exists_reordered_global_kkt_schur_discrepancy :
    ∃ (P : SeparableCoupledNLP (Fin 3) (fun _ ↦ Fin 1) (fun _ ↦ Fin 1) (Fin 1)
        (fun _ ↦ Fin 0) (fun _ ↦ Fin 1) (Fin 1) (Fin 2))
      (x₀ : EuclideanSpace ℝ (Sigma fun _ : Fin 3 ↦ Fin 1))
      (θ₀ : EuclideanSpace ℝ ((Sigma fun _ : Fin 3 ↦ Fin 1) ⊕ Fin 1))
      (νLoc₀ : ∀ _ : Fin 3, Fin 0 → ℝ) (lamLoc₀ : ∀ _ : Fin 3, Fin 1 → ℝ)
      (ν₀ : Fin 1 → ℝ) (lam₀ : Fin 2 → ℝ),
      StrictConvexOn ℝ Set.univ (fun x ↦ P.toGlobalNLP.obj x θ₀) ∧
      P.HasProblemC2Regularity x₀ θ₀ ∧ P.IsGlobalKKT x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ ∧
      P.HasGlobalLICQ x₀ θ₀ ∧ P.HasGlobalStrictComplementarity x₀ θ₀ lamLoc₀ lam₀ ∧
      P.HasLocalSOSC x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ ∧
      let Jf := (P.toGlobalNLP.kktJacobianMatrix x₀ θ₀
        (Sum.elim (Sigma.uncurry νLoc₀) ν₀) (Sum.elim (Sigma.uncurry lamLoc₀) lam₀)).reindex
        globalKktBlockEquiv.symm globalKktBlockEquiv.symm
      Jf (Sum.inr (Sum.inr 1)) (Sum.inr (Sum.inr 1)) ≠ 0 ∧
      Jf (Sum.inr (Sum.inr 0)) (Sum.inl ⟨1, Sum.inl 0⟩) ≠
        Jf (Sum.inl ⟨1, Sum.inl 0⟩) (Sum.inr (Sum.inr 0)) ∧
      (P.toGlobalNLP.kktJacobianMatrix x₀ θ₀
          (Sum.elim (Sigma.uncurry νLoc₀) ν₀) (Sum.elim (Sigma.uncurry lamLoc₀) lam₀)).det ≠
        (∏ i : Fin 3, (P.localKktJac i x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀).det) *
          (P.couplingMatrix x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀).det := by
  let P := nonSymmWitnessNLP
  let νLoc₀ : ∀ _ : Fin 3, Fin 0 → ℝ := fun _ ↦ Fin.elim0
  let lamLoc₀ : ∀ _ : Fin 3, Fin 1 → ℝ := fun _ ↦ 0
  let ν₀ : Fin 1 → ℝ := 0
  let lam₀ : Fin 2 → ℝ := nonSymmWitnessLam
  obtain ⟨hsc_glob, _, _, _, _, _, hC2, hkkt, hlicq, hsc, _, hsosc, _, _, _, _⟩ :=
    nonSymmWitnessNLP_spec
  refine ⟨P, jwZeroX, jwZeroTheta, νLoc₀, lamLoc₀, ν₀, lam₀, hsc_glob, hC2, hkkt, hlicq, hsc,
    hsosc, ?_, ?_, ?_⟩
  · rw [P.reordered_global_kktJacobianMatrix_eq_fromBlocks hC2 νLoc₀ lamLoc₀ ν₀ lam₀]
    simp [P, nonSymmWitnessNLP, Fin.sum_univ_three]
  · rw [P.reordered_global_kktJacobianMatrix_eq_fromBlocks hC2 νLoc₀ lamLoc₀ ν₀ lam₀]
    dsimp only [P, lam₀, nonSymmWitnessLam, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.fromBlocks_apply₁₂, Matrix.of_apply]
    rw [SeparableCoupledNLP.couplingGradMatrix_inr, couplIneqJacX_one_zero_nonSymmWitnessNLP]
    norm_num
  · let Kglob := P.toGlobalNLP.kktJacobianMatrix jwZeroX jwZeroTheta
      (Sum.elim (Sigma.uncurry νLoc₀) ν₀) (Sum.elim (Sigma.uncurry lamLoc₀) lam₀)
    have hdet_ne : Kglob.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det Kglob).1
      (P.isUnit_global_kktJacobianMatrix hC2 hkkt hlicq hsc hsosc)).ne_zero
    have hdet_eq : Kglob.det =
        -((∏ i : Fin 3, (P.localKktJac i jwZeroX jwZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀).det) *
          (P.couplingMatrix jwZeroX jwZeroTheta νLoc₀ lamLoc₀ ν₀ lam₀).det) := by
      rw [show Kglob.det = _ from P.det_global_kktJacobianMatrix_eq hC2 hkkt hlicq hsc hsosc,
        Matrix.det_neg, show Fintype.card (Fin 1 ⊕ Fin 2) = 3 by decide]
      ring
    intro heq
    exact hdet_ne (by linarith [hdet_eq, show Kglob.det = _ from heq])

end ReorderedGlobalKKTCounterexample

end Papers.arxiv_2403_01260
