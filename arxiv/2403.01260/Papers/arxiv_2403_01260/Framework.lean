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

public import Papers.arxiv_2403_01260.BlockDecomp

import TauCeti.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Decentralized Implicit Differentiation Framework, Validity Theorem, and Complexity

Decentralized sensitivity equations, KKT and coupling-system nonsingularity, Schur-complement
factorization, global-versus-local second-order sufficiency sharpness, and cubic complexity
scaling for `arXiv:2403.01260v1` (*Decentralized Implicit Differentiation*):

## Main declarations

- `Papers.«arxiv-2403.01260».SeparableCoupledNLP.isUnit_localKktJac`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.exists_local_kkt_sensitivity`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.localPrimalJacTheta_eq_zero_of_ne`.
- `Papers.«arxiv-2403.01260».globalKktBlockEquiv`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.isUnit_submatrix_couplingMatrix`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.isUnit_couplingMatrix`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.isUnit_global_kktJacobianMatrix`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.reordered_global_kktJacobianMatrix_eq_fromBlocks`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.det_global_kktJacobianMatrix_eq`.
- `Papers.«arxiv-2403.01260».SeparableCoupledNLP.decentralized_implicit_differentiation`,
  `Papers.«arxiv-2403.01260».exists_globalSOSC_not_localSOSC_singular_localKktJac`.
- `Papers.«arxiv-2403.01260».couplingRatio`, `Papers.«arxiv-2403.01260».computeTimeRatio`,
  `Papers.«arxiv-2403.01260».computeTimeRatio_eq_couplingRatio_formula`,
  `Papers.«arxiv-2403.01260».computeTimeRatio_lt_one`,
  `Papers.«arxiv-2403.01260».tendsto_computeTimeRatio_atTop`.

## Source correspondence

- `body/2.ProblemStatement.tex`:
  - Section II-B (`\label{sec:decentralized_diff}`), Eqs. (1), (3), (5) (`\label{eq:local_jac}`,
    `\label{eq:coupling_gradients}`, `\label{eq:update_local}`):
    `exists_local_kkt_sensitivity`, `localPrimalJacTheta_eq_zero_of_ne`,
    `decentralized_implicit_differentiation`.
  - Section II-C, Theorem 1 (`\label{th:DID}`) and global-versus-local SOSC counterexample:
    `isUnit_localKktJac`, `isUnit_couplingMatrix`, `decentralized_implicit_differentiation`,
    `exists_globalSOSC_not_localSOSC_singular_localKktJac`.
  - Section II-D (`\label{sec:complexity}`), Eq. (6) (`\label{eq:complexity}`), and Section IV-A
    (`\label{sec:validation}`): `couplingRatio`, `computeTimeRatio`,
    `computeTimeRatio_eq_couplingRatio_formula`, `computeTimeRatio_lt_one`,
    `tendsto_computeTimeRatio_atTop`.
- `Appendices/Proof.tex`:
  - Appendix A-A (`\label{app:proof_did}`): `reordered_global_kktJacobianMatrix_eq_fromBlocks`,
    `det_global_kktJacobianMatrix_eq`, `isUnit_submatrix_couplingMatrix`, `isUnit_couplingMatrix`.
-/

@[expose] public section

namespace Papers.arxiv_2403_01260

open Filter Set Matrix Optimization
open scoped Topology BigOperators InnerProductSpace ContDiff

/-! ### 1. Subproblem KKT Nonsingularity and Local Sensitivity -/

namespace SeparableCoupledNLP

section SubproblemSensitivity
variable {ιSub : Type*} {ιVar ιParam : ιSub → Type*} {ιCouplParam : Type*}
  {ιLocEq ιLocIneq : ιSub → Type*} {ιCouplEq ιCouplIneq : Type*}

/-- Nonsingularity of every augmented subproblem KKT Jacobian `localKktJac i` under componentwise
$C^2$ regularity, centralized KKT optimality, global LICQ, global strict complementarity, and
subproblem-wise second-order sufficiency. -/
theorem isUnit_localKktJac [Fintype ιSub] [∀ i, Fintype (ιVar i)] [∀ i, DecidableEq (ιVar i)]
    [∀ i, Fintype (ιParam i)] [Fintype ιCouplParam] [∀ i, Fintype (ιLocEq i)]
    [∀ i, DecidableEq (ιLocEq i)] [∀ i, Fintype (ιLocIneq i)] [∀ i, DecidableEq (ιLocIneq i)]
    [Fintype ιCouplEq] [Fintype ιCouplIneq]
    {P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq}
    {x₀ : EuclideanSpace ℝ (Sigma ιVar)} {θ₀ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)}
    {νLoc₀ : ∀ i, ιLocEq i → ℝ} {lamLoc₀ : ∀ i, ιLocIneq i → ℝ}
    {ν₀ : ιCouplEq → ℝ} {lam₀ : ιCouplIneq → ℝ}
    (hC2 : P.HasProblemC2Regularity x₀ θ₀) (hkkt : P.IsGlobalKKT x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀)
    (hlicq : P.HasGlobalLICQ x₀ θ₀) (hsc : P.HasGlobalStrictComplementarity x₀ θ₀ lamLoc₀ lam₀)
    (hsosc : P.HasLocalSOSC x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀) (i : ιSub) :
    IsUnit (P.localKktJac i x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀) := by
  rw [P.localKktJac_def]
  exact (P.subproblemNLP i).isUnit_kktJacobianMatrix (hkkt.subproblemNLP hC2 i)
    (hlicq.subproblemNLP hC2 i ν₀ lam₀) (hsc.subproblemNLP i ν₀)
    ((P.hasLocalSOSC_iff x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀).1 hsosc i)

/-- Implicit $C^1$ primal-dual sensitivity trajectory for subproblem `i` around its augmented
parameter `augLocalParam i θ₀ ν₀ lam₀`, with primal Jacobian equal to `P.localPrimalJac i`. -/
theorem exists_local_kkt_sensitivity [Fintype ιSub] [∀ i, Fintype (ιVar i)]
    [∀ i, DecidableEq (ιVar i)] [∀ i, Fintype (ιParam i)] [∀ i, DecidableEq (ιParam i)]
    [Fintype ιCouplParam] [DecidableEq ιCouplParam] [∀ i, Fintype (ιLocEq i)]
    [∀ i, DecidableEq (ιLocEq i)] [∀ i, Fintype (ιLocIneq i)] [∀ i, DecidableEq (ιLocIneq i)]
    [Fintype ιCouplEq] [DecidableEq ιCouplEq] [Fintype ιCouplIneq] [DecidableEq ιCouplIneq]
    {P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq}
    {x₀ : EuclideanSpace ℝ (Sigma ιVar)} {θ₀ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)}
    {νLoc₀ : ∀ i, ιLocEq i → ℝ} {lamLoc₀ : ∀ i, ιLocIneq i → ℝ}
    {ν₀ : ιCouplEq → ℝ} {lam₀ : ιCouplIneq → ℝ}
    (hC2 : P.HasProblemC2Regularity x₀ θ₀) (hkkt : P.IsGlobalKKT x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀)
    (hlicq : P.HasGlobalLICQ x₀ θ₀) (hsc : P.HasGlobalStrictComplementarity x₀ θ₀ lamLoc₀ lam₀)
    (hsosc : P.HasLocalSOSC x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀) (i : ιSub) :
    ∃ (U_θb : Set (EuclideanSpace ℝ (ιParam i ⊕ ιCouplParam ⊕ ιCouplEq ⊕ ιCouplIneq)))
      (U_zi : Set (EuclideanSpace ℝ (ιVar i) × (ιLocEq i → ℝ) × (ιLocIneq i → ℝ)))
      (xiSol : EuclideanSpace ℝ (ιParam i ⊕ ιCouplParam ⊕ ιCouplEq ⊕ ιCouplIneq) →
        EuclideanSpace ℝ (ιVar i))
      (νiSol : EuclideanSpace ℝ (ιParam i ⊕ ιCouplParam ⊕ ιCouplEq ⊕ ιCouplIneq) → ιLocEq i → ℝ)
      (lamiSol : EuclideanSpace ℝ (ιParam i ⊕ ιCouplParam ⊕ ιCouplEq ⊕ ιCouplIneq) →
        ιLocIneq i → ℝ),
      IsOpen U_θb ∧ augLocalParam i θ₀ ν₀ lam₀ ∈ U_θb ∧
      IsOpen U_zi ∧ (globalPrimalProj i x₀, νLoc₀ i, lamLoc₀ i) ∈ U_zi ∧
      (xiSol (augLocalParam i θ₀ ν₀ lam₀), νiSol (augLocalParam i θ₀ ν₀ lam₀),
        lamiSol (augLocalParam i θ₀ ν₀ lam₀)) = (globalPrimalProj i x₀, νLoc₀ i, lamLoc₀ i) ∧
      ContDiffOn ℝ 1 (fun θb ↦ (xiSol θb, νiSol θb, lamiSol θb)) U_θb ∧
      ContDiffAt ℝ 1 (fun θb ↦ (xiSol θb, νiSol θb, lamiSol θb)) (augLocalParam i θ₀ ν₀ lam₀) ∧
      (∀ θb ∈ U_θb, (P.subproblemNLP i).IsKKT (xiSol θb) θb (νiSol θb) (lamiSol θb) ∧
        (P.subproblemNLP i).HasStrictComplementarity (xiSol θb) θb (lamiSol θb) ∧
        (P.subproblemNLP i).activeSet (xiSol θb) θb =
          (P.subproblemNLP i).activeSet (globalPrimalProj i x₀) (augLocalParam i θ₀ ν₀ lam₀) ∧
        ∀ xi νi lami, (xi, νi, lami) ∈ U_zi →
          ((P.subproblemNLP i).kktResidualMap (xi, νi, lami) θb = 0 ↔
            (xi, νi, lami) = (xiSol θb, νiSol θb, lamiSol θb))) ∧
      (Matrix.of fun k s ↦
        (fderiv ℝ xiSol (augLocalParam i θ₀ ν₀ lam₀) (EuclideanSpace.single s (1 : ℝ))).ofLp k) =
        P.localPrimalJac i x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ := by
  obtain ⟨U_θb, U_zi, xiSol, νiSol, lamiSol, hUo, hθm, hUzo, hzm, hself, hcdOn, hcdAt, hsol, _,
      hprimal⟩ :=
    (P.subproblemNLP i).exists_contDiffOn_kkt_sensitivity (hC2.subproblemNLP i ν₀ lam₀)
      (hkkt.subproblemNLP hC2 i) (hlicq.subproblemNLP hC2 i ν₀ lam₀) (hsc.subproblemNLP i ν₀)
      ((P.hasLocalSOSC_iff x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀).1 hsosc i)
  rw [← P.localKktJac_def, ← P.localKktParamJac_def, ← P.localPrimalJac_def] at hprimal
  exact ⟨U_θb, U_zi, xiSol, νiSol, lamiSol, hUo, hθm, hUzo, hzm, hself, hcdOn, hcdAt, hsol,
    hprimal⟩

/-- Direct parameter sensitivity `localPrimalJacTheta i` vanishes on every local parameter column
belonging to a distinct subproblem `j ≠ i`. -/
theorem localPrimalJacTheta_eq_zero_of_ne [Finite ιSub] [DecidableEq ιSub]
    [∀ i, Fintype (ιVar i)] [∀ i, DecidableEq (ιVar i)] [∀ i, Fintype (ιParam i)]
    [∀ i, DecidableEq (ιParam i)] [Fintype ιCouplParam] [DecidableEq ιCouplParam]
    [∀ i, Fintype (ιLocEq i)] [∀ i, DecidableEq (ιLocEq i)] [∀ i, Fintype (ιLocIneq i)]
    [∀ i, DecidableEq (ιLocIneq i)] [Fintype ιCouplEq] [DecidableEq ιCouplEq]
    [Fintype ιCouplIneq] [DecidableEq ιCouplIneq]
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    {i j : ιSub} (hne : j ≠ i) (x₀ : EuclideanSpace ℝ (Sigma ιVar))
    (θ₀ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (νLoc₀ : ∀ i, ιLocEq i → ℝ) (lamLoc₀ : ∀ i, ιLocIneq i → ℝ)
    (ν₀ : ιCouplEq → ℝ) (lam₀ : ιCouplIneq → ℝ) (k : ιVar i) (s : ιParam j) :
    P.localPrimalJacTheta i x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ k (Sum.inl ⟨j, s⟩) = 0 := by
  have : Fintype ιSub := Fintype.ofFinite ιSub
  let c : Sigma ιParam ⊕ ιCouplParam := Sum.inl ⟨j, s⟩
  have hA : ∀ r,
      thetaToAugMatrix (ιCouplEq := ιCouplEq) (ιCouplIneq := ιCouplIneq) i r c = 0 := by
    intro r
    have h0 := congr_fun
      (thetaToAugMatrix_mulVec (ιCouplEq := ιCouplEq) (ιCouplIneq := ιCouplIneq)
        i (Pi.single c (1 : ℝ))) r
    have hlhs : (thetaToAugMatrix (ιCouplEq := ιCouplEq) (ιCouplIneq := ιCouplIneq) i *ᵥ
        Pi.single c (1 : ℝ)) r =
        thetaToAugMatrix (ιCouplEq := ιCouplEq) (ιCouplIneq := ιCouplIneq) i r c := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single c]
      · simp
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · intro hm; exact absurd (Finset.mem_univ c) hm
    rw [hlhs] at h0
    rcases r with s' | sc | jc | rc
    · simpa [c, Pi.single_eq_of_ne (fun h : (Sum.inl ⟨i, s'⟩ : Sigma ιParam ⊕ ιCouplParam) = c ↦
        hne (congr_arg Sigma.fst (Sum.inl.inj h)).symm)] using h0
    · simpa [c] using h0
    · exact h0
    · exact h0
  rw [P.localPrimalJacTheta_def, Matrix.mul_apply]; simp [c, hA]

end SubproblemSensitivity

end SeparableCoupledNLP

/-! ### 2. Principal-Submatrix Nonsingularity and Schur-Complement Factorization -/

/-- Canonical index permutation reordering the centralized KKT index type into subproblem-wise
local KKT triples followed by global coupling indices. -/
def globalKktBlockEquiv {ιSub : Type*} {ιVar ιLocEq ιLocIneq : ιSub → Type*}
    {ιCouplEq ιCouplIneq : Type*} :
    ((Sigma fun i : ιSub ↦ ιVar i ⊕ ιLocEq i ⊕ ιLocIneq i) ⊕ (ιCouplEq ⊕ ιCouplIneq)) ≃
      (Sigma ιVar ⊕ (Sigma ιLocEq ⊕ ιCouplEq) ⊕ (Sigma ιLocIneq ⊕ ιCouplIneq)) where
  toFun
    | Sum.inl ⟨i, Sum.inl k⟩ => Sum.inl ⟨i, k⟩
    | Sum.inl ⟨i, Sum.inr (Sum.inl j)⟩ => Sum.inr (Sum.inl (Sum.inl ⟨i, j⟩))
    | Sum.inl ⟨i, Sum.inr (Sum.inr r)⟩ => Sum.inr (Sum.inr (Sum.inl ⟨i, r⟩))
    | Sum.inr (Sum.inl jc) => Sum.inr (Sum.inl (Sum.inr jc))
    | Sum.inr (Sum.inr rc) => Sum.inr (Sum.inr (Sum.inr rc))
  invFun
    | Sum.inl ⟨i, k⟩ => Sum.inl ⟨i, Sum.inl k⟩
    | Sum.inr (Sum.inl (Sum.inl ⟨i, j⟩)) => Sum.inl ⟨i, Sum.inr (Sum.inl j)⟩
    | Sum.inr (Sum.inl (Sum.inr jc)) => Sum.inr (Sum.inl jc)
    | Sum.inr (Sum.inr (Sum.inl ⟨i, r⟩)) => Sum.inl ⟨i, Sum.inr (Sum.inr r)⟩
    | Sum.inr (Sum.inr (Sum.inr rc)) => Sum.inr (Sum.inr rc)
  left_inv := by rintro (⟨i, k | j | r⟩ | jc | rc) <;> rfl
  right_inv := by rintro (⟨i, k⟩ | (⟨i, j⟩ | jc) | (⟨i, r⟩ | rc)) <;> rfl

namespace SeparableCoupledNLP

section GlobalJacHelpers
variable {ιSub : Type*} {ιVar ιParam : ιSub → Type*} {ιCouplParam : Type*}
  {ιLocEq ιLocIneq : ιSub → Type*} {ιCouplEq ιCouplIneq : Type*}
  [DecidableEq ιSub] [∀ i, DecidableEq (ιVar i)]

private lemma proj_single_same (i : ιSub) (k : ιVar i) :
    globalPrimalProj i (EuclideanSpace.single (⟨i, k⟩ : Sigma ιVar) (1 : ℝ)) =
      EuclideanSpace.single k (1 : ℝ) := by ext k'; simp

private lemma proj_single_ne {i i' : ιSub} (hne : i' ≠ i) (k : ιVar i) :
    globalPrimalProj i' (EuclideanSpace.single (⟨i, k⟩ : Sigma ιVar) (1 : ℝ)) = 0 := by
  ext k'; simp [hne]

section WithC2
variable [Fintype ιSub] [∀ i, Fintype (ιVar i)] [∀ i, Fintype (ιParam i)] [Fintype ιCouplParam]
  {P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq}
  {x₀ : EuclideanSpace ℝ (Sigma ιVar)} {θ₀ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)}

omit [DecidableEq ιSub] [∀ i, DecidableEq (ιVar i)] [Fintype ιSub] in
private lemma fderiv_comp_proj_apply [Finite ιSub] {P' : Type*} [NormedAddCommGroup P']
    [NormedSpace ℝ P'] {i' : ιSub} {g : EuclideanSpace ℝ (ιVar i') → P' → ℝ} {c : P'}
    (hg : ContDiffAt ℝ 2 (Function.uncurry g) (globalPrimalProj i' x₀, c))
    (v : EuclideanSpace ℝ (Sigma ιVar)) :
    fderiv ℝ (fun y ↦ g (globalPrimalProj i' y) c) x₀ v =
      fderiv ℝ (fun yi ↦ g yi c) (globalPrimalProj i' x₀) (globalPrimalProj i' v) := by
  have : Fintype ιSub := Fintype.ofFinite ιSub
  have hd : DifferentiableAt ℝ (fun yi ↦ g yi c) (globalPrimalProj i' x₀) :=
    (hg.comp (globalPrimalProj i' x₀)
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num)
  have hcomp : HasFDerivAt (fun y ↦ g (globalPrimalProj i' y) c)
      ((fderiv ℝ (fun yi ↦ g yi c) (globalPrimalProj i' x₀)).comp (globalPrimalProj i')) x₀ :=
    (hd.hasFDerivAt.comp x₀ (globalPrimalProj i').hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [hcomp.fderiv]; rfl

private lemma fderiv_sum_comp_proj_single {P' : Type*} [NormedAddCommGroup P'] [NormedSpace ℝ P']
    {g : ∀ i', EuclideanSpace ℝ (ιVar i') → P' → ℝ} {c : P'}
    (hg : ∀ i', ContDiffAt ℝ 2 (Function.uncurry (g i')) (globalPrimalProj i' x₀, c))
    (i : ιSub) (k : ιVar i) :
    fderiv ℝ (fun y ↦ ∑ i', g i' (globalPrimalProj i' y) c) x₀
        (EuclideanSpace.single ⟨i, k⟩ 1) =
      fderiv ℝ (fun yi ↦ g i yi c) (globalPrimalProj i x₀) (EuclideanSpace.single k 1) := by
  have hd : ∀ i', DifferentiableAt ℝ (fun yi ↦ g i' yi c) (globalPrimalProj i' x₀) := fun i' ↦
    (((hg i').comp (globalPrimalProj i' x₀)
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num))
  have hsum : HasFDerivAt (fun y ↦ ∑ i', g i' (globalPrimalProj i' y) c)
      (∑ i', (fderiv ℝ (fun yi ↦ g i' yi c) (globalPrimalProj i' x₀)).comp
        (globalPrimalProj i')) x₀ :=
    HasFDerivAt.fun_sum (u := Finset.univ) fun i' _ ↦
      ((hd i').hasFDerivAt.comp x₀ (globalPrimalProj i').hasFDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [hsum.fderiv, FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single i]
  · simp [proj_single_same]
  · intro i' _ hne; simp [proj_single_ne hne]
  · intro hm; exact absurd (Finset.mem_univ i) hm

private lemma toGlobalNLP_eqJacX_inl_same [Fintype ιCouplEq] [Fintype ιCouplIneq]
    (hC2 : P.HasProblemC2Regularity x₀ θ₀) (ν₀ : ιCouplEq → ℝ) (lam₀ : ιCouplIneq → ℝ)
    (i : ιSub) (j : ιLocEq i) (k : ιVar i) :
    P.toGlobalNLP.eqJacX x₀ θ₀ (Sum.inl ⟨i, j⟩) ⟨i, k⟩ =
      (P.subproblemNLP i).eqJacX (globalPrimalProj i x₀) (augLocalParam i θ₀ ν₀ lam₀) j k := by
  rw [ParametricNLP.eqJacX_apply, ParametricNLP.eqJacX_apply]
  simpa [proj_single_same] using fderiv_comp_proj_apply (hC2.contDiffAt_localEqCon i j)
    (EuclideanSpace.single ⟨i, k⟩ 1)

private lemma toGlobalNLP_eqJacX_inl_ne (hC2 : P.HasProblemC2Regularity x₀ θ₀)
    {i' i : ιSub} (hne : i' ≠ i) (j : ιLocEq i') (k : ιVar i) :
    P.toGlobalNLP.eqJacX x₀ θ₀ (Sum.inl ⟨i', j⟩) ⟨i, k⟩ = 0 := by
  rw [ParametricNLP.eqJacX_apply]
  simpa [proj_single_ne hne] using fderiv_comp_proj_apply (hC2.contDiffAt_localEqCon i' j)
    (EuclideanSpace.single ⟨i, k⟩ 1)

private lemma toGlobalNLP_eqJacX_inr (hC2 : P.HasProblemC2Regularity x₀ θ₀)
    (jc : ιCouplEq) (i : ιSub) (k : ιVar i) :
    P.toGlobalNLP.eqJacX x₀ θ₀ (Sum.inr jc) ⟨i, k⟩ =
      P.couplingGradMatrix x₀ θ₀ (Sum.inl jc) ⟨i, k⟩ := by
  rw [ParametricNLP.eqJacX_apply, P.couplingGradMatrix_inl, P.couplEqJacX_apply]
  exact fderiv_sum_comp_proj_single (fun i' ↦ hC2.contDiffAt_couplEqTerm i' jc) i k

private lemma toGlobalNLP_ineqJacX_inl_same [Fintype ιCouplEq] [Fintype ιCouplIneq]
    (hC2 : P.HasProblemC2Regularity x₀ θ₀) (ν₀ : ιCouplEq → ℝ) (lam₀ : ιCouplIneq → ℝ)
    (i : ιSub) (r : ιLocIneq i) (k : ιVar i) :
    P.toGlobalNLP.ineqJacX x₀ θ₀ (Sum.inl ⟨i, r⟩) ⟨i, k⟩ =
      (P.subproblemNLP i).ineqJacX (globalPrimalProj i x₀) (augLocalParam i θ₀ ν₀ lam₀) r k := by
  rw [ParametricNLP.ineqJacX_apply, ParametricNLP.ineqJacX_apply]
  simpa [proj_single_same] using fderiv_comp_proj_apply (hC2.contDiffAt_localIneqCon i r)
    (EuclideanSpace.single ⟨i, k⟩ 1)

private lemma toGlobalNLP_ineqJacX_inl_ne (hC2 : P.HasProblemC2Regularity x₀ θ₀)
    {i' i : ιSub} (hne : i' ≠ i) (r : ιLocIneq i') (k : ιVar i) :
    P.toGlobalNLP.ineqJacX x₀ θ₀ (Sum.inl ⟨i', r⟩) ⟨i, k⟩ = 0 := by
  rw [ParametricNLP.ineqJacX_apply]
  simpa [proj_single_ne hne] using fderiv_comp_proj_apply (hC2.contDiffAt_localIneqCon i' r)
    (EuclideanSpace.single ⟨i, k⟩ 1)

private lemma toGlobalNLP_ineqJacX_inr (hC2 : P.HasProblemC2Regularity x₀ θ₀)
    (rc : ιCouplIneq) (i : ιSub) (k : ιVar i) :
    P.toGlobalNLP.ineqJacX x₀ θ₀ (Sum.inr rc) ⟨i, k⟩ =
      P.couplingGradMatrix x₀ θ₀ (Sum.inr rc) ⟨i, k⟩ := by
  rw [ParametricNLP.ineqJacX_apply, P.couplingGradMatrix_inr, P.couplIneqJacX_apply]
  exact fderiv_sum_comp_proj_single (fun i' ↦ hC2.contDiffAt_couplIneqTerm i' rc) i k

end WithC2
end GlobalJacHelpers

section CouplingNonsingularity
variable {ιSub : Type*} {ιVar ιParam : ιSub → Type*} {ιCouplParam : Type*}
  {ιLocEq ιLocIneq : ιSub → Type*} {ιCouplEq ιCouplIneq : Type*}
  [Fintype ιSub] [DecidableEq ιSub] [∀ i, Fintype (ιVar i)] [∀ i, DecidableEq (ιVar i)]
  [∀ i, Fintype (ιParam i)] [∀ i, DecidableEq (ιParam i)]
  [Fintype ιCouplParam] [DecidableEq ιCouplParam]
  [∀ i, Fintype (ιLocEq i)] [∀ i, DecidableEq (ιLocEq i)]
  [∀ i, Fintype (ιLocIneq i)] [∀ i, DecidableEq (ιLocIneq i)]
  [Fintype ιCouplEq] [DecidableEq ιCouplEq] [Fintype ιCouplIneq] [DecidableEq ιCouplIneq]
  {P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq}
  {x₀ : EuclideanSpace ℝ (Sigma ιVar)} {θ₀ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)}
  {νLoc₀ : ∀ i, ιLocEq i → ℝ} {lamLoc₀ : ∀ i, ιLocIneq i → ℝ}
  {ν₀ : ιCouplEq → ℝ} {lam₀ : ιCouplIneq → ℝ}

/-- Every principal submatrix of `P.couplingMatrix` indexed by an injective map `f` is invertible
under componentwise $C^2$ regularity, centralized KKT optimality, global LICQ, global strict
complementarity, and subproblem-wise second-order sufficiency. -/
theorem isUnit_submatrix_couplingMatrix (hC2 : P.HasProblemC2Regularity x₀ θ₀)
    (hkkt : P.IsGlobalKKT x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀) (hlicq : P.HasGlobalLICQ x₀ θ₀)
    (hsc : P.HasGlobalStrictComplementarity x₀ θ₀ lamLoc₀ lam₀)
    (hsosc : P.HasLocalSOSC x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀)
    {α : Type*} [Fintype α] [DecidableEq α] {f : α → ιCouplEq ⊕ ιCouplIneq}
    (hf : Function.Injective f) :
    IsUnit ((P.couplingMatrix x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀).submatrix f f) := by
  rw [← Matrix.isUnit_toLin'_iff, LinearMap.isUnit_iff_ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv; rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hv
  let MC := P.couplingGradMatrix x₀ θ₀
  let GBar := P.blockDiagPrimalInvKkt x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀
  let S : Matrix (ιCouplEq ⊕ ιCouplIneq) (ιCouplEq ⊕ ιCouplIneq) ℝ := MC * GBar * MCᵀ
  let d₁ : (ιCouplEq ⊕ ιCouplIneq) → ℝ := Sum.elim (fun _ ↦ 1) lam₀
  let d₂ : (ιCouplEq ⊕ ιCouplIneq) → ℝ :=
    Sum.elim (fun _ ↦ 0) (fun rc ↦ P.toGlobalNLP.ineqCon (Sum.inr rc) x₀ θ₀)
  have hC_eq : P.couplingMatrix x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ =
      Matrix.diagonal d₁ * S - Matrix.diagonal d₂ := by
    rw [P.couplingMatrix_eq_decomp hC2 νLoc₀ lamLoc₀ ν₀ lam₀]
    have hD₁ : Matrix.fromBlocks (1 : Matrix ιCouplEq ιCouplEq ℝ) 0 0 (Matrix.diagonal lam₀) =
        Matrix.diagonal d₁ := by
      ext (_ | _) (_ | _) <;> simp [d₁, Matrix.one_apply, diagonal_apply]
    have hD₂ : Matrix.fromBlocks (0 : Matrix ιCouplEq ιCouplEq ℝ) 0 0
          (Matrix.diagonal fun rc ↦
            ∑ i : ιSub, P.couplIneqTerm i rc (globalPrimalProj i x₀) (couplParamProj θ₀)) =
        Matrix.diagonal d₂ := by ext (_ | _) (_ | _) <;> simp [d₂, diagonal_apply]
    rw [hD₁, hD₂]; simp only [S, MC, GBar, Matrix.mul_assoc]
  let w : (ιCouplEq ⊕ ιCouplIneq) → ℝ := ∑ b : α, Pi.single (f b) (v b)
  have hw_apply : ∀ a : α, w (f a) = v a := fun a ↦ by
    simp only [w, Finset.sum_apply]; rw [Finset.sum_eq_single a]; · simp
    · intro b _ hba; exact Pi.single_eq_of_ne (fun hfb ↦ hba (hf hfb).symm) _
    · intro hm; exact absurd (Finset.mem_univ a) hm
  have hSw_apply : ∀ a : α, ∑ b : α, S (f a) (f b) * v b = (S *ᵥ w) (f a) := fun a ↦ by
    simp only [Matrix.mulVec, dotProduct, w, Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_eq_single (f b)]; · simp
    · intro c _ hne; simp [Pi.single_eq_of_ne hne]
    · intro hm; exact absurd (Finset.mem_univ (f b)) hm
  have hrow : ∀ a : α, d₁ (f a) * (S *ᵥ w) (f a) - d₂ (f a) * v a = 0 := fun a ↦ by
    have ha := congr_fun hv a; rw [hC_eq] at ha
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.mulVec, dotProduct, sub_mul,
      Finset.sum_sub_distrib, Pi.zero_apply, Matrix.diagonal_mul] at ha
    have h1 : (∑ b : α, d₁ (f a) * S (f a) (f b) * v b) = d₁ (f a) * (S *ᵥ w) (f a) := by
      rw [← hSw_apply a, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2 : (∑ b : α, Matrix.diagonal d₂ (f a) (f b) * v b) = d₂ (f a) * v a := by
      rw [Finset.sum_eq_single a]; · simp
      · intro b _ hba; rw [Matrix.diagonal_apply_ne _ (fun h ↦ hba (hf h).symm), zero_mul]
      · intro hm; exact absurd (Finset.mem_univ a) hm
    rwa [h1, h2] at ha
  have hkktG := (P.isGlobalKKT_iff x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀).1 hkkt
  have hscG := (P.hasGlobalStrictComplementarity_iff x₀ θ₀ lamLoc₀ lam₀).1 hsc
  have hv_inact : ∀ a rc, f a = Sum.inr rc →
      P.toGlobalNLP.ineqCon (Sum.inr rc) x₀ θ₀ ≠ 0 → v a = 0 := fun a rc hfa hne ↦ by
    have hlam0 : lam₀ rc = 0 := by
      simpa using hkktG.lam_eq_zero_of_ineqCon_ne_zero (i := Sum.inr rc) hne
    have hr := hrow a; rw [hfa] at hr
    simp only [d₁, d₂, Sum.elim_inr, hlam0, zero_mul, zero_sub, neg_eq_zero] at hr
    exact (mul_eq_zero.1 hr).resolve_left hne
  have hw_inact : ∀ rc, P.toGlobalNLP.ineqCon (Sum.inr rc) x₀ θ₀ ≠ 0 → w (Sum.inr rc) = 0 :=
    fun rc hne ↦ by
      simp only [w, Finset.sum_apply]; refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hfb : f b = Sum.inr rc
      · rw [hv_inact b rc hfb hne, Pi.single_zero, Pi.zero_apply]
      · exact Pi.single_eq_of_ne (Ne.symm hfb) _
  have hwSw : w ⬝ᵥ (S *ᵥ w) = 0 := by
    have hterm : ∀ a : α, v a * (S *ᵥ w) (f a) = 0 := fun a ↦ by
      rcases hfa : f a with jc | rc
      · have hr := hrow a; rw [hfa] at hr
        simp only [d₁, d₂, Sum.elim_inl, one_mul, zero_mul, sub_zero] at hr; rw [hr, mul_zero]
      · by_cases hrc : P.toGlobalNLP.ineqCon (Sum.inr rc) x₀ θ₀ = 0
        · have hpos : 0 < lam₀ rc := by simpa using hscG (Sum.inr rc) hrc
          have hr := hrow a; rw [hfa] at hr
          simp only [d₁, d₂, Sum.elim_inr, hrc, zero_mul, sub_zero] at hr
          rw [(mul_eq_zero.1 hr).resolve_left hpos.ne', mul_zero]
        · rw [hv_inact a rc hfa hrc, zero_mul]
    simp only [dotProduct, w, Finset.sum_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [Finset.sum_eq_single (f a)]; · simpa using hterm a
    · intro c _ hne; simp [Pi.single_eq_of_ne hne]
    · intro hm; exact absurd (Finset.mem_univ (f a)) hm
  let rGlob : Sigma ιVar → ℝ := MCᵀ *ᵥ w
  let rLoc : ∀ i : ιSub, ιVar i → ℝ := fun i k ↦ rGlob ⟨i, k⟩
  let Gi : ∀ i : ιSub, Matrix (ιVar i) (ιVar i) ℝ := fun i ↦
    (P.subproblemNLP i).primalInvKKTBlock (globalPrimalProj i x₀)
      (augLocalParam i θ₀ ν₀ lam₀) (νLoc₀ i) (lamLoc₀ i)
  have hquad_sum : ∑ i : ιSub, rLoc i ⬝ᵥ (Gi i *ᵥ rLoc i) = 0 := by
    have h1 : w ⬝ᵥ (S *ᵥ w) = rGlob ⬝ᵥ (GBar *ᵥ rGlob) := by
      dsimp only [S, rGlob]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have h2 : rGlob ⬝ᵥ (GBar *ᵥ rGlob) = ∑ i : ιSub, rLoc i ⬝ᵥ (Gi i *ᵥ rLoc i) := by
      simp only [dotProduct, Fintype.sum_sigma, Matrix.mulVec]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1; rw [Finset.sum_eq_single i]
      · exact Finset.sum_congr rfl fun k' _ ↦ by simp [GBar, Gi, rLoc]
      · intro i' _ hne; exact Finset.sum_eq_zero fun _ _ ↦ by simp [GBar, Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    rw [← h2, ← h1, hwSw]
  have hr_span : ∀ i : ιSub, ∃ (αi : ιLocEq i → ℝ) (βi : ιLocIneq i → ℝ),
      (∀ ir, (P.subproblemNLP i).ineqCon ir (globalPrimalProj i x₀)
        (augLocalParam i θ₀ ν₀ lam₀) ≠ 0 → βi ir = 0) ∧
      rLoc i = ((P.subproblemNLP i).eqJacX (globalPrimalProj i x₀)
        (augLocalParam i θ₀ ν₀ lam₀))ᵀ *ᵥ αi +
        ((P.subproblemNLP i).ineqJacX (globalPrimalProj i x₀)
          (augLocalParam i θ₀ ν₀ lam₀))ᵀ *ᵥ βi := by
    have hnn : ∀ i ∈ Finset.univ, 0 ≤ rLoc i ⬝ᵥ (Gi i *ᵥ rLoc i) := fun i _ ↦ by
      simpa using ((P.subproblemNLP i).posSemidef_primalInvKKTBlock (hC2.subproblemNLP i ν₀ lam₀)
        (hkkt.subproblemNLP hC2 i) (hlicq.subproblemNLP hC2 i ν₀ lam₀) (hsc.subproblemNLP i ν₀)
        ((P.hasLocalSOSC_iff x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀).1 hsosc i)).dotProduct_mulVec_nonneg _
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hquad_sum
    intro i; have hs_i := (P.hasLocalSOSC_iff x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀).1 hsosc i
    exact ((P.subproblemNLP i).primalInvKKTBlock_mulVec_eq_zero_iff (hkkt.subproblemNLP hC2 i)
      (hlicq.subproblemNLP hC2 i ν₀ lam₀) (hsc.subproblemNLP i ν₀) hs_i (rLoc i)).1 <|
      ((P.subproblemNLP i).dotProduct_primalInvKKTBlock_mulVec_eq_zero_iff
        (hkkt.subproblemNLP hC2 i) (hlicq.subproblemNLP hC2 i ν₀ lam₀)
        (hsc.subproblemNLP i ν₀) hs_i (rLoc i)).1 (hall i (Finset.mem_univ i))
  choose αLoc βLoc hβ_inact hrLoc_eq using hr_span
  let vEq : Sigma ιLocEq ⊕ ιCouplEq → ℝ :=
    Sum.elim (Sigma.uncurry αLoc) (fun jc ↦ -w (Sum.inl jc))
  let wIneq : Sigma ιLocIneq ⊕ ιCouplIneq → ℝ :=
    Sum.elim (Sigma.uncurry βLoc) (fun rc ↦ -w (Sum.inr rc))
  have hwIneq_inact : ∀ idx, P.toGlobalNLP.ineqCon idx x₀ θ₀ ≠ 0 → wIneq idx = 0 := by
    rintro (⟨i, ir⟩ | rc) hne <;> [exact hβ_inact i ir hne; simp [wIneq, hw_inact rc hne]]
  have hGlob_zero :
      (P.toGlobalNLP.eqJacX x₀ θ₀)ᵀ *ᵥ vEq + (P.toGlobalNLP.ineqJacX x₀ θ₀)ᵀ *ᵥ wIneq = 0 := by
    ext ⟨i, k⟩
    simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Fintype.sum_sum_type, Fintype.sum_sigma]
    have heq_loc : (∑ i' : ιSub, ∑ j : ιLocEq i',
          P.toGlobalNLP.eqJacX x₀ θ₀ (Sum.inl ⟨i', j⟩) ⟨i, k⟩ * vEq (Sum.inl ⟨i', j⟩)) =
        (((P.subproblemNLP i).eqJacX (globalPrimalProj i x₀)
          (augLocalParam i θ₀ ν₀ lam₀))ᵀ *ᵥ αLoc i) k := by
      rw [Finset.sum_eq_single i]
      · exact Finset.sum_congr rfl fun j _ ↦ by
          rw [toGlobalNLP_eqJacX_inl_same hC2 ν₀ lam₀ i j k]; rfl
      · intro i' _ hne
        exact Finset.sum_eq_zero fun j _ ↦ by rw [toGlobalNLP_eqJacX_inl_ne hC2 hne j k, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    have hineq_loc : (∑ i' : ιSub, ∑ ir : ιLocIneq i',
          P.toGlobalNLP.ineqJacX x₀ θ₀ (Sum.inl ⟨i', ir⟩) ⟨i, k⟩ * wIneq (Sum.inl ⟨i', ir⟩)) =
        (((P.subproblemNLP i).ineqJacX (globalPrimalProj i x₀)
          (augLocalParam i θ₀ ν₀ lam₀))ᵀ *ᵥ βLoc i) k := by
      rw [Finset.sum_eq_single i]
      · exact Finset.sum_congr rfl fun ir _ ↦ by
          rw [toGlobalNLP_ineqJacX_inl_same hC2 ν₀ lam₀ i ir k]; rfl
      · intro i' _ hne
        exact Finset.sum_eq_zero fun ir _ ↦ by
          rw [toGlobalNLP_ineqJacX_inl_ne hC2 hne ir k, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    have heq_c : (∑ jc : ιCouplEq,
          P.toGlobalNLP.eqJacX x₀ θ₀ (Sum.inr jc) ⟨i, k⟩ * vEq (Sum.inr jc)) =
        -∑ jc : ιCouplEq, MC (Sum.inl jc) ⟨i, k⟩ * w (Sum.inl jc) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun jc _ ↦ by
        rw [toGlobalNLP_eqJacX_inr hC2 jc i k]; simp [vEq, MC]
    have hineq_c : (∑ rc : ιCouplIneq,
          P.toGlobalNLP.ineqJacX x₀ θ₀ (Sum.inr rc) ⟨i, k⟩ * wIneq (Sum.inr rc)) =
        -∑ rc : ιCouplIneq, MC (Sum.inr rc) ⟨i, k⟩ * w (Sum.inr rc) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun rc _ ↦ by
        rw [toGlobalNLP_ineqJacX_inr hC2 rc i k]; simp [wIneq, MC]
    rw [heq_loc, hineq_loc, heq_c, hineq_c]
    have hr_ik : (((P.subproblemNLP i).eqJacX (globalPrimalProj i x₀)
          (augLocalParam i θ₀ ν₀ lam₀))ᵀ *ᵥ αLoc i) k +
        (((P.subproblemNLP i).ineqJacX (globalPrimalProj i x₀)
          (augLocalParam i θ₀ ν₀ lam₀))ᵀ *ᵥ βLoc i) k =
        (∑ jc : ιCouplEq, MC (Sum.inl jc) ⟨i, k⟩ * w (Sum.inl jc)) +
          ∑ rc : ιCouplIneq, MC (Sum.inr rc) ⟨i, k⟩ * w (Sum.inr rc) := by
      simpa [rLoc, rGlob, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using
        (congr_fun (hrLoc_eq i) k).symm
    linarith
  obtain ⟨hvEq0, hwIneq0⟩ := (P.toGlobalNLP.hasLICQ_iff_transpose_mulVec_eq_zero x₀ θ₀).1
    ((P.hasGlobalLICQ_iff x₀ θ₀).1 hlicq) vEq wIneq hwIneq_inact hGlob_zero
  have hw_zero : w = 0 := by
    ext (jc | rc)
    · simpa [vEq] using congr_fun hvEq0 (Sum.inr jc)
    · simpa [wIneq] using congr_fun hwIneq0 (Sum.inr rc)
  ext a; simp [← hw_apply a, hw_zero]

/-- Nonsingularity of the full coupling system matrix `P.couplingMatrix`. -/
theorem isUnit_couplingMatrix (hC2 : P.HasProblemC2Regularity x₀ θ₀)
    (hkkt : P.IsGlobalKKT x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀) (hlicq : P.HasGlobalLICQ x₀ θ₀)
    (hsc : P.HasGlobalStrictComplementarity x₀ θ₀ lamLoc₀ lam₀)
    (hsosc : P.HasLocalSOSC x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀) :
    IsUnit (P.couplingMatrix x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀) := by
  simpa using P.isUnit_submatrix_couplingMatrix hC2 hkkt hlicq hsc hsosc Function.injective_id

omit [∀ i, DecidableEq (ιParam i)] [DecidableEq ιCouplParam] in
/-- Nonsingularity of the centralized KKT Jacobian matrix of `P.toGlobalNLP` under subproblem-wise
second-order sufficiency. -/
theorem isUnit_global_kktJacobianMatrix (hC2 : P.HasProblemC2Regularity x₀ θ₀)
    (hkkt : P.IsGlobalKKT x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀) (hlicq : P.HasGlobalLICQ x₀ θ₀)
    (hsc : P.HasGlobalStrictComplementarity x₀ θ₀ lamLoc₀ lam₀)
    (hsosc : P.HasLocalSOSC x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀) :
    IsUnit (P.toGlobalNLP.kktJacobianMatrix x₀ θ₀
      (Sum.elim (Sigma.uncurry νLoc₀) ν₀) (Sum.elim (Sigma.uncurry lamLoc₀) lam₀)) :=
  P.toGlobalNLP.isUnit_kktJacobianMatrix
    ((P.isGlobalKKT_iff x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀).1 hkkt)
    ((P.hasGlobalLICQ_iff x₀ θ₀).1 hlicq)
    ((P.hasGlobalStrictComplementarity_iff x₀ θ₀ lamLoc₀ lam₀).1 hsc)
    ((P.hasGlobalSOSC_iff x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀).1 (hsosc.toGlobalSOSC hC2))

omit [∀ i, DecidableEq (ιParam i)] [DecidableEq ιCouplParam] [∀ i, DecidableEq (ιLocEq i)]
  [DecidableEq ιCouplEq] in
/-- Reordered block decomposition of the centralized KKT Jacobian into the block-diagonal of
`P.localKktJac` and the coupling blocks. -/
theorem reordered_global_kktJacobianMatrix_eq_fromBlocks (hC2 : P.HasProblemC2Regularity x₀ θ₀)
    (νLoc₀ : ∀ i, ιLocEq i → ℝ) (lamLoc₀ : ∀ i, ιLocIneq i → ℝ)
    (ν₀ : ιCouplEq → ℝ) (lam₀ : ιCouplIneq → ℝ) :
    (P.toGlobalNLP.kktJacobianMatrix x₀ θ₀
        (Sum.elim (Sigma.uncurry νLoc₀) ν₀) (Sum.elim (Sigma.uncurry lamLoc₀) lam₀)).reindex
        globalKktBlockEquiv.symm globalKktBlockEquiv.symm =
      Matrix.fromBlocks
        (Matrix.blockDiagonal' fun i ↦ P.localKktJac i x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀)
        (Matrix.of fun (p : Sigma fun i ↦ ιVar i ⊕ ιLocEq i ⊕ ιLocIneq i)
            (c : ιCouplEq ⊕ ιCouplIneq) ↦
          match p.2 with | Sum.inl k => P.couplingGradMatrix x₀ θ₀ c ⟨p.1, k⟩ | Sum.inr _ => 0)
        (Matrix.of fun (c : ιCouplEq ⊕ ιCouplIneq)
            (p : Sigma fun i ↦ ιVar i ⊕ ιLocEq i ⊕ ιLocIneq i) ↦
          match p.2 with
          | Sum.inl k => (match c with | Sum.inl _ => 1 | Sum.inr rc => lam₀ rc) *
              P.couplingGradMatrix x₀ θ₀ c ⟨p.1, k⟩
          | Sum.inr _ => 0)
        (Matrix.fromBlocks (0 : Matrix ιCouplEq ιCouplEq ℝ) 0 0
          (Matrix.diagonal fun rc ↦
            ∑ i : ιSub, P.couplIneqTerm i rc (globalPrimalProj i x₀) (couplParamProj θ₀))) := by
  ext r c
  rcases r with ⟨i₁, k₁ | j₁ | r₁⟩ | jc₁ | rc₁ <;>
    rcases c with ⟨i₂, k₂ | j₂ | r₂⟩ | jc₂ | rc₂
  · simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, globalKktBlockEquiv,
      Equiv.coe_fn_mk, ParametricNLP.kktJacobianMatrix_inl_inl, Optimization.hessianMatrix_apply,
      P.fderiv_fderiv_toGlobalNLP_lagrangian_eq_sum hC2 νLoc₀ lamLoc₀ ν₀ lam₀,
      Matrix.fromBlocks_apply₁₁]
    by_cases h : i₁ = i₂
    · subst h; rw [Matrix.blockDiagonal'_apply_eq, P.localKktJac_def,
        ParametricNLP.kktJacobianMatrix_inl_inl, Optimization.hessianMatrix_apply,
        Finset.sum_eq_single i₁]
      · rw [proj_single_same, proj_single_same]
      · intro i' _ hne; rw [proj_single_ne hne, map_zero, zero_apply]
      · intro hm; exact absurd (Finset.mem_univ i₁) hm
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h]; refine Finset.sum_eq_zero fun i' _ ↦ ?_
      by_cases hi₁ : i' = i₁
      · subst hi₁; rw [proj_single_ne h, map_zero]
      · rw [proj_single_ne hi₁, map_zero, zero_apply]
  · simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, globalKktBlockEquiv,
      Equiv.coe_fn_mk, ParametricNLP.kktJacobianMatrix_inl_inr_inl, Matrix.transpose_apply,
      Matrix.fromBlocks_apply₁₁]
    by_cases h : i₁ = i₂
    · subst h; rw [toGlobalNLP_eqJacX_inl_same hC2 ν₀ lam₀, Matrix.blockDiagonal'_apply_eq,
        P.localKktJac_def]; rfl
    · rw [toGlobalNLP_eqJacX_inl_ne hC2 (Ne.symm h), Matrix.blockDiagonal'_apply_ne _ _ _ h]
  · simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, globalKktBlockEquiv,
      Equiv.coe_fn_mk, ParametricNLP.kktJacobianMatrix_inl_inr_inr, Matrix.transpose_apply,
      Matrix.fromBlocks_apply₁₁]
    by_cases h : i₁ = i₂
    · subst h; rw [toGlobalNLP_ineqJacX_inl_same hC2 ν₀ lam₀, Matrix.blockDiagonal'_apply_eq,
        P.localKktJac_def]; rfl
    · rw [toGlobalNLP_ineqJacX_inl_ne hC2 (Ne.symm h), Matrix.blockDiagonal'_apply_ne _ _ _ h]
  · simpa [globalKktBlockEquiv] using toGlobalNLP_eqJacX_inr hC2 jc₂ i₁ k₁
  · simpa [globalKktBlockEquiv] using toGlobalNLP_ineqJacX_inr hC2 rc₂ i₁ k₁
  · simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, globalKktBlockEquiv,
      Equiv.coe_fn_mk, ParametricNLP.kktJacobianMatrix_inr_inl_inl, Matrix.fromBlocks_apply₁₁]
    by_cases h : i₁ = i₂
    · subst h; rw [toGlobalNLP_eqJacX_inl_same hC2 ν₀ lam₀, Matrix.blockDiagonal'_apply_eq,
        P.localKktJac_def]; rfl
    · rw [toGlobalNLP_eqJacX_inl_ne hC2 h, Matrix.blockDiagonal'_apply_ne _ _ _ h]
  · by_cases h : i₁ = i₂
    · subst h; simp [globalKktBlockEquiv, P.localKktJac_def]
    · simp [globalKktBlockEquiv, Matrix.blockDiagonal'_apply_ne _ _ _ h]
  · by_cases h : i₁ = i₂
    · subst h; simp [globalKktBlockEquiv, P.localKktJac_def]
    · simp [globalKktBlockEquiv, Matrix.blockDiagonal'_apply_ne _ _ _ h]
  · simp [globalKktBlockEquiv]
  · simp [globalKktBlockEquiv]
  · simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, globalKktBlockEquiv,
      Equiv.coe_fn_mk, ParametricNLP.kktJacobianMatrix_inr_inr_inl, Matrix.fromBlocks_apply₁₁]
    by_cases h : i₁ = i₂
    · subst h; rw [toGlobalNLP_ineqJacX_inl_same hC2 ν₀ lam₀, Matrix.blockDiagonal'_apply_eq,
        P.localKktJac_def]; rfl
    · rw [toGlobalNLP_ineqJacX_inl_ne hC2 h, mul_zero, Matrix.blockDiagonal'_apply_ne _ _ _ h]
  · by_cases h : i₁ = i₂
    · subst h; simp [globalKktBlockEquiv, P.localKktJac_def]
    · simp [globalKktBlockEquiv, Matrix.blockDiagonal'_apply_ne _ _ _ h]
  · simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, globalKktBlockEquiv,
      Equiv.coe_fn_mk, ParametricNLP.kktJacobianMatrix_inr_inr_inr_inr, Matrix.fromBlocks_apply₁₁]
    by_cases h : i₁ = i₂
    · subst h; rw [Matrix.blockDiagonal'_apply_eq, P.localKktJac_def,
        ParametricNLP.kktJacobianMatrix_inr_inr_inr_inr]
      by_cases hr : r₁ = r₂
      · subst hr; simp
      · have hne : (Sum.inl ⟨i₁, r₁⟩ : Sigma ιLocIneq ⊕ ιCouplIneq) ≠ Sum.inl ⟨i₁, r₂⟩ :=
          fun heq ↦ hr (eq_of_heq (Sigma.mk.inj (Sum.inl.inj heq)).2)
        rw [Matrix.diagonal_apply_ne _ hne, Matrix.diagonal_apply_ne _ hr]
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h]
      have hne : (Sum.inl ⟨i₁, r₁⟩ : Sigma ιLocIneq ⊕ ιCouplIneq) ≠ Sum.inl ⟨i₂, r₂⟩ :=
        fun heq ↦ h (Sigma.mk.inj (Sum.inl.inj heq)).1
      rw [Matrix.diagonal_apply_ne _ hne]
  · simp [globalKktBlockEquiv]
  · simp [globalKktBlockEquiv]
  · simpa [globalKktBlockEquiv] using toGlobalNLP_eqJacX_inr hC2 jc₁ i₂ k₂
  · simp [globalKktBlockEquiv]
  · simp [globalKktBlockEquiv]
  · simp [globalKktBlockEquiv]
  · simp [globalKktBlockEquiv]
  · simpa [globalKktBlockEquiv] using congr_arg (lam₀ rc₁ * ·)
      (toGlobalNLP_ineqJacX_inr hC2 rc₁ i₂ k₂)
  · simp [globalKktBlockEquiv]
  · simp [globalKktBlockEquiv]
  · simp [globalKktBlockEquiv]
  · simp [globalKktBlockEquiv, Matrix.diagonal_apply]

/-- Exact Schur-complement determinant factorization of the centralized KKT Jacobian into the
product of local KKT determinants times `(-P.couplingMatrix).det`. -/
theorem det_global_kktJacobianMatrix_eq (hC2 : P.HasProblemC2Regularity x₀ θ₀)
    (hkkt : P.IsGlobalKKT x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀) (hlicq : P.HasGlobalLICQ x₀ θ₀)
    (hsc : P.HasGlobalStrictComplementarity x₀ θ₀ lamLoc₀ lam₀)
    (hsosc : P.HasLocalSOSC x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀) :
    (P.toGlobalNLP.kktJacobianMatrix x₀ θ₀
        (Sum.elim (Sigma.uncurry νLoc₀) ν₀) (Sum.elim (Sigma.uncurry lamLoc₀) lam₀)).det =
      (∏ i : ιSub, (P.localKktJac i x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀).det) *
        (-P.couplingMatrix x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀).det := by
  let Ki := fun i ↦ P.localKktJac i x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀
  let A := Matrix.blockDiagonal' Ki
  let Ainv := Matrix.blockDiagonal' fun i ↦ (Ki i)⁻¹
  have hKi_unit : ∀ i, IsUnit (Ki i).det := fun i ↦
    (Matrix.isUnit_iff_isUnit_det (Ki i)).1 (P.isUnit_localKktJac hC2 hkkt hlicq hsc hsosc i)
  let hInvA : Invertible A :=
    { invOf := Ainv
      invOf_mul_self := by
        rw [← Matrix.blockDiagonal'_mul, show (fun i ↦ (Ki i)⁻¹ * Ki i) = 1 from
          funext fun i ↦ Matrix.nonsing_inv_mul (Ki i) (hKi_unit i), Matrix.blockDiagonal'_one]
      mul_invOf_self := by
        rw [← Matrix.blockDiagonal'_mul, show (fun i ↦ Ki i * (Ki i)⁻¹) = 1 from
          funext fun i ↦ Matrix.mul_nonsing_inv (Ki i) (hKi_unit i), Matrix.blockDiagonal'_one] }
  rw [← Matrix.det_reindex_self globalKktBlockEquiv.symm,
    P.reordered_global_kktJacobianMatrix_eq_fromBlocks hC2 νLoc₀ lamLoc₀ ν₀ lam₀,
    Matrix.det_fromBlocks₁₁, Matrix.det_blockDiagonal']
  congr 2
  have hinvOf : ⅟A = Ainv := rfl
  have hD1 : Matrix.fromBlocks (1 : Matrix ιCouplEq ιCouplEq ℝ) 0 0 (Matrix.diagonal lam₀) *
      P.couplingGradMatrix x₀ θ₀ = Matrix.of fun c p ↦
        (match c with | Sum.inl _ => 1 | Sum.inr rc => lam₀ rc) *
          P.couplingGradMatrix x₀ θ₀ c p := by
    ext (_ | _) _ <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Matrix.diagonal_apply]
  rw [hinvOf, P.couplingMatrix_eq_decomp hC2 νLoc₀ lamLoc₀ ν₀ lam₀, neg_sub, hD1]
  congr 1; ext c₁ c₂
  simp only [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_sum_type, Ainv, Matrix.of_apply,
    Matrix.transpose_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun k₁ _ ↦ ?_
  congr 1; refine Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
  congr 1
  by_cases h : i₂ = i₁
  · subst h; simp [Ki, P.localKktJac_def]
  · simp [Matrix.blockDiagonal'_apply_ne _ _ _ h, h]

end CouplingNonsingularity

/-! ### 3. Decentralized Implicit Differentiation and Chain-Rule Updates -/

section DecentralizedDifferentiation
variable {ιSub : Type*} {ιVar ιParam : ιSub → Type*} {ιCouplParam : Type*}
  {ιLocEq ιLocIneq : ιSub → Type*} {ιCouplEq ιCouplIneq : Type*}

private def augLocalParamCLM (i : ιSub) :
    (EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam) × (ιCouplEq → ℝ) × (ιCouplIneq → ℝ)) →L[ℝ]
      EuclideanSpace ℝ (ιParam i ⊕ ιCouplParam ⊕ ιCouplEq ⊕ ιCouplIneq) where
  toFun p := augLocalParam i p.1 p.2.1 p.2.2
  map_add' _ _ := by ext (_ | _ | _ | _) <;> rfl
  map_smul' _ _ := by ext (_ | _ | _ | _) <;> rfl
  cont := (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun
    | Sum.inl s =>
        (PiLp.continuous_apply 2 _ (Sum.inl (⟨i, s⟩ : Sigma ιParam))).comp continuous_fst
    | Sum.inr (Sum.inl sc) => (PiLp.continuous_apply 2 _ (Sum.inr sc)).comp continuous_fst
    | Sum.inr (Sum.inr (Sum.inl jc)) =>
        (continuous_apply jc).comp (continuous_fst.comp continuous_snd)
    | Sum.inr (Sum.inr (Sum.inr rc)) =>
        (continuous_apply rc).comp (continuous_snd.comp continuous_snd)

private lemma eventually_hasProblemC2Regularity [Finite ιSub]
    [∀ i, Fintype (ιVar i)] [∀ i, Fintype (ιParam i)] [Fintype ιCouplParam]
    [∀ i, Finite (ιLocEq i)] [∀ i, Finite (ιLocIneq i)] [Finite ιCouplEq] [Finite ιCouplIneq]
    {P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq}
    {x₀ : EuclideanSpace ℝ (Sigma ιVar)} {θ₀ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)}
    (hC2 : P.HasProblemC2Regularity x₀ θ₀)
    {xSol : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam) → EuclideanSpace ℝ (Sigma ιVar)}
    (hx0 : xSol θ₀ = x₀) (hx_cont : ContinuousAt xSol θ₀) :
    ∀ᶠ θ in 𝓝 θ₀, P.HasProblemC2Regularity (xSol θ) θ := by
  have hloc : ∀ i, ContinuousAt
      (fun θ ↦ (globalPrimalProj i (xSol θ), localParamProj i θ)) θ₀ := fun i ↦
    ((globalPrimalProj i).continuous.continuousAt.comp hx_cont).prodMk
      (localParamProj i).continuous.continuousAt
  have hcoupl : ∀ i, ContinuousAt
      (fun θ ↦ (globalPrimalProj i (xSol θ), couplParamProj θ)) θ₀ := fun i ↦
    ((globalPrimalProj i).continuous.continuousAt.comp hx_cont).prodMk
      couplParamProj.continuous.continuousAt
  simp only [P.hasProblemC2Regularity_iff]
  refine (eventually_all.2 fun i ↦ (hloc i).eventually (by
      dsimp only; rw [hx0]; exact (hC2.contDiffAt_localObj i).eventually (by norm_num))).and <|
    (eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ (hloc i).eventually (by
      dsimp only; rw [hx0]
      exact (hC2.contDiffAt_localEqCon i j).eventually (by norm_num))).and <|
    (eventually_all.2 fun i ↦ eventually_all.2 fun r ↦ (hloc i).eventually (by
      dsimp only; rw [hx0]
      exact (hC2.contDiffAt_localIneqCon i r).eventually (by norm_num))).and <|
    (eventually_all.2 fun i ↦ eventually_all.2 fun jc ↦ (hcoupl i).eventually (by
      dsimp only; rw [hx0]; exact (hC2.contDiffAt_couplEqTerm i jc).eventually (by norm_num))).and
    (eventually_all.2 fun i ↦ eventually_all.2 fun rc ↦ (hcoupl i).eventually (by
      dsimp only; rw [hx0]; exact (hC2.contDiffAt_couplIneqTerm i rc).eventually (by norm_num)))

private lemma fderiv_comp_prod3 {E A B C : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {Φ : A × B × C → ℝ} {fa : E → A} {fb : E → B} {fc : E → C} {e₀ : E}
    (hΦ : DifferentiableAt ℝ Φ (fa e₀, fb e₀, fc e₀))
    (ha : DifferentiableAt ℝ fa e₀) (hb : DifferentiableAt ℝ fb e₀)
    (hc : DifferentiableAt ℝ fc e₀) (v : E) :
    fderiv ℝ (fun e ↦ Φ (fa e, fb e, fc e)) e₀ v =
      fderiv ℝ (fun a ↦ Φ (a, fb e₀, fc e₀)) (fa e₀) (fderiv ℝ fa e₀ v) +
      fderiv ℝ (fun b ↦ Φ (fa e₀, b, fc e₀)) (fb e₀) (fderiv ℝ fb e₀ v) +
      fderiv ℝ (fun c ↦ Φ (fa e₀, fb e₀, c)) (fc e₀) (fderiv ℝ fc e₀ v) := by
  let a₀ := fa e₀; let b₀ := fb e₀; let c₀ := fc e₀
  have htot := (hΦ.hasFDerivAt.comp e₀
    (ha.hasFDerivAt.prodMk (hb.hasFDerivAt.prodMk hc.hasFDerivAt))).fderiv
  have hpa := (hΦ.hasFDerivAt.comp a₀ ((hasFDerivAt_id (𝕜 := ℝ) a₀).prodMk
    (hasFDerivAt_const (𝕜 := ℝ) (b₀, c₀) a₀))).fderiv
  have hpb := (hΦ.hasFDerivAt.comp b₀ ((hasFDerivAt_const (𝕜 := ℝ) a₀ b₀).prodMk
    ((hasFDerivAt_id (𝕜 := ℝ) b₀).prodMk (hasFDerivAt_const (𝕜 := ℝ) c₀ b₀)))).fderiv
  have hpc := (hΦ.hasFDerivAt.comp c₀ ((hasFDerivAt_const (𝕜 := ℝ) a₀ c₀).prodMk
    ((hasFDerivAt_const (𝕜 := ℝ) b₀ c₀).prodMk (hasFDerivAt_id (𝕜 := ℝ) c₀)))).fderiv
  dsimp only [id_eq] at hpa hpb hpc
  change fderiv ℝ (Φ ∘ fun e ↦ (fa e, fb e, fc e)) e₀ v =
    fderiv ℝ (Φ ∘ fun a ↦ (a, b₀, c₀)) a₀ (fderiv ℝ fa e₀ v) +
    fderiv ℝ (Φ ∘ fun b ↦ (a₀, b, c₀)) b₀ (fderiv ℝ fb e₀ v) +
    fderiv ℝ (Φ ∘ fun c ↦ (a₀, b₀, c)) c₀ (fderiv ℝ fc e₀ v)
  rw [htot, hpa, hpb, hpc]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply, ← map_add]
  congr 1; ext <;> simp

/-- **Decentralized Implicit Differentiation**: under componentwise $C^2$ regularity, centralized
KKT optimality, global LICQ, global strict complementarity, and subproblem-wise second-order
sufficiency, the centralized KKT Jacobian, all subproblem KKT Jacobians `localKktJac i`, and the
coupling Jacobian `couplingMatrix` are invertible, and there exists a locally unique $C^1$ global
KKT trajectory whose coupling multipliers satisfy `couplingMatrix * couplingJac = couplingRhs` and
whose subproblem primal trajectories satisfy the decentralized chain-rule update. -/
theorem decentralized_implicit_differentiation [Fintype ιSub] [DecidableEq ιSub]
    [∀ i, Fintype (ιVar i)] [∀ i, DecidableEq (ιVar i)] [∀ i, Fintype (ιParam i)]
    [∀ i, DecidableEq (ιParam i)] [Fintype ιCouplParam] [DecidableEq ιCouplParam]
    [∀ i, Fintype (ιLocEq i)] [∀ i, DecidableEq (ιLocEq i)] [∀ i, Fintype (ιLocIneq i)]
    [∀ i, DecidableEq (ιLocIneq i)] [Fintype ιCouplEq] [DecidableEq ιCouplEq]
    [Fintype ιCouplIneq] [DecidableEq ιCouplIneq]
    {P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq}
    {x₀ : EuclideanSpace ℝ (Sigma ιVar)} {θ₀ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)}
    {νLoc₀ : ∀ i, ιLocEq i → ℝ} {lamLoc₀ : ∀ i, ιLocIneq i → ℝ}
    {ν₀ : ιCouplEq → ℝ} {lam₀ : ιCouplIneq → ℝ}
    (hC2 : P.HasProblemC2Regularity x₀ θ₀) (hkkt : P.IsGlobalKKT x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀)
    (hlicq : P.HasGlobalLICQ x₀ θ₀) (hsc : P.HasGlobalStrictComplementarity x₀ θ₀ lamLoc₀ lam₀)
    (hsosc : P.HasLocalSOSC x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀) :
    IsUnit (P.toGlobalNLP.kktJacobianMatrix x₀ θ₀
      (Sum.elim (Sigma.uncurry νLoc₀) ν₀) (Sum.elim (Sigma.uncurry lamLoc₀) lam₀)) ∧
    (∀ i : ιSub, IsUnit (P.localKktJac i x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀)) ∧
    IsUnit (P.couplingMatrix x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀) ∧
    ∃ (U_θ : Set (EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)))
      (U_z : Set (EuclideanSpace ℝ (Sigma ιVar) × (∀ i, ιLocEq i → ℝ) ×
        (∀ i, ιLocIneq i → ℝ) × (ιCouplEq → ℝ) × (ιCouplIneq → ℝ)))
      (xSol : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam) → EuclideanSpace ℝ (Sigma ιVar))
      (νLocSol : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam) → ∀ i, ιLocEq i → ℝ)
      (lamLocSol : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam) → ∀ i, ιLocIneq i → ℝ)
      (νSol : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam) → ιCouplEq → ℝ)
      (lamSol : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam) → ιCouplIneq → ℝ),
      IsOpen U_θ ∧ θ₀ ∈ U_θ ∧ IsOpen U_z ∧ (x₀, νLoc₀, lamLoc₀, ν₀, lam₀) ∈ U_z ∧
      (xSol θ₀, νLocSol θ₀, lamLocSol θ₀, νSol θ₀, lamSol θ₀) =
        (x₀, νLoc₀, lamLoc₀, ν₀, lam₀) ∧
      ContDiffOn ℝ 1 (fun θ ↦ (xSol θ, νLocSol θ, lamLocSol θ, νSol θ, lamSol θ)) U_θ ∧
      ContDiffAt ℝ 1 (fun θ ↦ (xSol θ, νLocSol θ, lamLocSol θ, νSol θ, lamSol θ)) θ₀ ∧
      (∀ θ ∈ U_θ,
        P.IsGlobalKKT (xSol θ) θ (νLocSol θ) (lamLocSol θ) (νSol θ) (lamSol θ) ∧
        P.HasGlobalStrictComplementarity (xSol θ) θ (lamLocSol θ) (lamSol θ) ∧
        ∀ x νLoc lamLoc ν lam, (x, νLoc, lamLoc, ν, lam) ∈ U_z →
          (P.toGlobalNLP.kktResidualMap
            (x, Sum.elim (Sigma.uncurry νLoc) ν, Sum.elim (Sigma.uncurry lamLoc) lam) θ = 0 ↔
            (x, νLoc, lamLoc, ν, lam) =
              (xSol θ, νLocSol θ, lamLocSol θ, νSol θ, lamSol θ))) ∧
      (let dNu := Matrix.of fun jc s ↦ fderiv ℝ νSol θ₀ (EuclideanSpace.single s 1) jc
       let dLam := Matrix.of fun rc s ↦ fderiv ℝ lamSol θ₀ (EuclideanSpace.single s 1) rc
       let couplingJac := Matrix.of fun (c : ιCouplEq ⊕ ιCouplIneq) s ↦
         Sum.elim (fun jc ↦ dNu jc s) (fun rc ↦ dLam rc s) c
       P.couplingMatrix x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ * couplingJac =
         P.couplingRhs x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ ∧
       couplingJac = (P.couplingMatrix x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀)⁻¹ *
         P.couplingRhs x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ ∧
       ∀ i : ιSub,
         (Matrix.of fun k s ↦
           (fderiv ℝ (fun θ ↦ globalPrimalProj i (xSol θ)) θ₀
             (EuclideanSpace.single s 1)).ofLp k) =
         P.localPrimalJacTheta i x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ +
           P.localPrimalJacNu i x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ * dNu +
           P.localPrimalJacLam i x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ * dLam) := by
  have hCouplUnit := P.isUnit_couplingMatrix hC2 hkkt hlicq hsc hsosc
  refine ⟨P.isUnit_global_kktJacobianMatrix hC2 hkkt hlicq hsc hsosc,
    fun i ↦ P.isUnit_localKktJac hC2 hkkt hlicq hsc hsosc i, hCouplUnit, ?_⟩
  obtain ⟨U_θ, U_zG, xSol, νGlobSol, lamGlobSol, hUθ_open, hθ₀_mem, hUzG_open, hz₀_mem,
      hselfG, hcdOnG, hcdAtG, hsolG, _, _⟩ :=
    P.toGlobalNLP.exists_contDiffOn_kkt_sensitivity hC2.toGlobalNLP
      ((P.isGlobalKKT_iff x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀).1 hkkt)
      ((P.hasGlobalLICQ_iff x₀ θ₀).1 hlicq)
      ((P.hasGlobalStrictComplementarity_iff x₀ θ₀ lamLoc₀ lam₀).1 hsc)
      ((P.hasGlobalSOSC_iff x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀).1 (hsosc.toGlobalSOSC hC2))
  let unpackZ : (EuclideanSpace ℝ (Sigma ιVar) × ((Sigma ιLocEq ⊕ ιCouplEq) → ℝ) ×
        ((Sigma ιLocIneq ⊕ ιCouplIneq) → ℝ)) →L[ℝ]
      (EuclideanSpace ℝ (Sigma ιVar) × (∀ i, ιLocEq i → ℝ) ×
        (∀ i, ιLocIneq i → ℝ) × (ιCouplEq → ℝ) × (ιCouplIneq → ℝ)) :=
    { toFun := fun z ↦ (z.1, fun i j ↦ z.2.1 (Sum.inl ⟨i, j⟩),
        fun i r ↦ z.2.2 (Sum.inl ⟨i, r⟩), fun jc ↦ z.2.1 (Sum.inr jc),
        fun rc ↦ z.2.2 (Sum.inr rc))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_fst.prodMk <|
        (continuous_pi fun i ↦ continuous_pi fun j ↦
          (continuous_apply (Sum.inl (⟨i, j⟩ : Sigma ιLocEq))).comp
            (continuous_fst.comp continuous_snd)).prodMk <|
        (continuous_pi fun i ↦ continuous_pi fun r ↦
          (continuous_apply (Sum.inl (⟨i, r⟩ : Sigma ιLocIneq))).comp
            (continuous_snd.comp continuous_snd)).prodMk <|
        (continuous_pi fun jc ↦
          (continuous_apply (Sum.inr jc)).comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_pi fun rc ↦
          (continuous_apply (Sum.inr rc)).comp (continuous_snd.comp continuous_snd)) }
  let packZ : (EuclideanSpace ℝ (Sigma ιVar) × (∀ i, ιLocEq i → ℝ) ×
        (∀ i, ιLocIneq i → ℝ) × (ιCouplEq → ℝ) × (ιCouplIneq → ℝ)) →
      (EuclideanSpace ℝ (Sigma ιVar) × ((Sigma ιLocEq ⊕ ιCouplEq) → ℝ) ×
        ((Sigma ιLocIneq ⊕ ιCouplIneq) → ℝ)) :=
    fun w ↦ (w.1, Sum.elim (Sigma.uncurry w.2.1) w.2.2.2.1,
      Sum.elim (Sigma.uncurry w.2.2.1) w.2.2.2.2)
  have hpack_cont : Continuous packZ :=
    continuous_fst.prodMk <|
      (continuous_pi fun
        | Sum.inl ⟨i, j⟩ => (continuous_apply j).comp
            ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
        | Sum.inr jc => (continuous_apply jc).comp
            (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))
        |>.prodMk <| continuous_pi fun
        | Sum.inl ⟨i, r⟩ => (continuous_apply r).comp
            ((continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))
        | Sum.inr rc => (continuous_apply rc).comp
            (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  let νLocSol := fun θ i j ↦ νGlobSol θ (Sum.inl ⟨i, j⟩)
  let lamLocSol := fun θ i r ↦ lamGlobSol θ (Sum.inl ⟨i, r⟩)
  let νSol := fun θ jc ↦ νGlobSol θ (Sum.inr jc)
  let lamSol := fun θ rc ↦ lamGlobSol θ (Sum.inr rc)
  let U_z := packZ ⁻¹' U_zG
  have hx0 : xSol θ₀ = x₀ := congr_arg Prod.fst hselfG
  have hνLoc0 : νLocSol θ₀ = νLoc₀ := funext fun i ↦ funext fun j ↦
    congr_fun (congr_arg (fun z ↦ z.2.1) hselfG) (Sum.inl ⟨i, j⟩)
  have hlamLoc0 : lamLocSol θ₀ = lamLoc₀ := funext fun i ↦ funext fun r ↦
    congr_fun (congr_arg (fun z ↦ z.2.2) hselfG) (Sum.inl ⟨i, r⟩)
  have hν0 : νSol θ₀ = ν₀ := funext fun jc ↦
    congr_fun (congr_arg (fun z ↦ z.2.1) hselfG) (Sum.inr jc)
  have hlam0 : lamSol θ₀ = lam₀ := funext fun rc ↦
    congr_fun (congr_arg (fun z ↦ z.2.2) hselfG) (Sum.inr rc)
  have hself : (xSol θ₀, νLocSol θ₀, lamLocSol θ₀, νSol θ₀, lamSol θ₀) =
      (x₀, νLoc₀, lamLoc₀, ν₀, lam₀) := by rw [hx0, hνLoc0, hlamLoc0, hν0, hlam0]
  have hcdOn : ContDiffOn ℝ 1 (fun θ ↦ (xSol θ, νLocSol θ, lamLocSol θ, νSol θ, lamSol θ)) U_θ :=
    unpackZ.contDiff.comp_contDiffOn hcdOnG
  have hcdAt : ContDiffAt ℝ 1 (fun θ ↦ (xSol θ, νLocSol θ, lamLocSol θ, νSol θ, lamSol θ)) θ₀ :=
    unpackZ.contDiff.contDiffAt.comp θ₀ hcdAtG
  have hx_diff : DifferentiableAt ℝ xSol θ₀ :=
    ((contDiff_fst.contDiffAt.comp θ₀ hcdAtG).differentiableAt one_ne_zero).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hνG_diff : DifferentiableAt ℝ νGlobSol θ₀ :=
    (((contDiff_fst.comp contDiff_snd).contDiffAt.comp θ₀ hcdAtG).differentiableAt
      one_ne_zero).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hlamG_diff : DifferentiableAt ℝ lamGlobSol θ₀ :=
    (((contDiff_snd.comp contDiff_snd).contDiffAt.comp θ₀ hcdAtG).differentiableAt
      one_ne_zero).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hν_diff : DifferentiableAt ℝ νSol θ₀ :=
    differentiableAt_pi.2 fun jc ↦ (differentiableAt_pi.1 hνG_diff) (Sum.inr jc)
  have hlam_diff : DifferentiableAt ℝ lamSol θ₀ :=
    differentiableAt_pi.2 fun rc ↦ (differentiableAt_pi.1 hlamG_diff) (Sum.inr rc)
  have htraj_sol : ∀ θ ∈ U_θ,
      P.IsGlobalKKT (xSol θ) θ (νLocSol θ) (lamLocSol θ) (νSol θ) (lamSol θ) ∧
      P.HasGlobalStrictComplementarity (xSol θ) θ (lamLocSol θ) (lamSol θ) ∧
      ∀ x νLoc lamLoc ν lam, (x, νLoc, lamLoc, ν, lam) ∈ U_z →
        (P.toGlobalNLP.kktResidualMap
          (x, Sum.elim (Sigma.uncurry νLoc) ν, Sum.elim (Sigma.uncurry lamLoc) lam) θ = 0 ↔
          (x, νLoc, lamLoc, ν, lam) =
            (xSol θ, νLocSol θ, lamLocSol θ, νSol θ, lamSol θ)) := by
    intro θ hθ; obtain ⟨hkkt_θ, hsc_θ, _, huniq_θ⟩ := hsolG θ hθ
    have hν_eta : Sum.elim (Sigma.uncurry (νLocSol θ)) (νSol θ) = νGlobSol θ := by
      ext (⟨_, _⟩ | _) <;> rfl
    have hlam_eta : Sum.elim (Sigma.uncurry (lamLocSol θ)) (lamSol θ) = lamGlobSol θ := by
      ext (⟨_, _⟩ | _) <;> rfl
    refine ⟨(P.isGlobalKKT_iff _ _ _ _ _ _).2 (by rwa [hν_eta, hlam_eta]),
      (P.hasGlobalStrictComplementarity_iff _ _ _ _).2 (by rwa [hlam_eta]),
      fun x νLoc lamLoc ν lam hz ↦ ?_⟩
    rw [huniq_θ x _ _ hz]
    exact ⟨fun h ↦ congr_arg unpackZ h, fun h ↦ by
      have hp := congr_arg packZ h; dsimp only [packZ] at hp; rwa [hν_eta, hlam_eta] at hp⟩
  let dNu := Matrix.of fun jc s ↦ fderiv ℝ νSol θ₀ (EuclideanSpace.single s 1) jc
  let dLam := Matrix.of fun rc s ↦ fderiv ℝ lamSol θ₀ (EuclideanSpace.single s 1) rc
  let couplingJac := Matrix.of fun (c : ιCouplEq ⊕ ιCouplIneq) s ↦
    Sum.elim (fun jc ↦ dNu jc s) (fun rc ↦ dLam rc s) c
  have heq5 : ∀ i : ιSub,
      (Matrix.of fun k s ↦
        (fderiv ℝ (fun θ ↦ globalPrimalProj i (xSol θ)) θ₀
          (EuclideanSpace.single s 1)).ofLp k) =
      P.localPrimalJacTheta i x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ +
        P.localPrimalJacNu i x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ * dNu +
        P.localPrimalJacLam i x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ * dLam := by
    intro i
    obtain ⟨U_θb, U_zi, xiSol, _, _, hUθb_open, hθb₀_mem, hUzi_open, hzi₀_mem,
        _, _, hcdAt_i, hloc_sol, hjac_i⟩ :=
      P.exists_local_kkt_sensitivity hC2 hkkt hlicq hsc hsosc i
    let θBarMap := fun θ ↦ augLocalParam i θ (νSol θ) (lamSol θ)
    have hθBar_0 : θBarMap θ₀ = augLocalParam i θ₀ ν₀ lam₀ := by simp [θBarMap, hν0, hlam0]
    have hθBar_diff : HasFDerivAt θBarMap
        ((augLocalParamCLM i).comp ((ContinuousLinearMap.id ℝ _).prod
          ((fderiv ℝ νSol θ₀).prod (fderiv ℝ lamSol θ₀)))) θ₀ :=
      ((augLocalParamCLM i).hasFDerivAt.comp θ₀
        ((hasFDerivAt_id θ₀).prodMk
          (hν_diff.hasFDerivAt.prodMk hlam_diff.hasFDerivAt))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hzi_cont : ContinuousAt
        (fun θ ↦ (globalPrimalProj i (xSol θ), νLocSol θ i, lamLocSol θ i)) θ₀ :=
      ((globalPrimalProj i).continuous.continuousAt.comp hx_diff.continuousAt).prodMk
        (((continuous_apply i).comp (continuous_fst.comp continuous_snd)).continuousAt.comp
          hcdAt.continuousAt |>.prodMk (((continuous_apply i).comp
            (continuous_fst.comp (continuous_snd.comp continuous_snd))).continuousAt.comp
            hcdAt.continuousAt))
    have hzi_0 : (globalPrimalProj i (xSol θ₀), νLocSol θ₀ i, lamLocSol θ₀ i) =
        (globalPrimalProj i x₀, νLoc₀ i, lamLoc₀ i) :=
      congr_arg (fun w ↦ (globalPrimalProj i w.1, w.2.1 i, w.2.2.1 i)) hself
    have hev_eq : (fun θ ↦ globalPrimalProj i (xSol θ)) =ᶠ[𝓝 θ₀] fun θ ↦ xiSol (θBarMap θ) := by
      filter_upwards [hUθ_open.mem_nhds hθ₀_mem,
        eventually_hasProblemC2Regularity hC2 hx0 hx_diff.continuousAt,
        hθBar_diff.continuousAt.eventually (hθBar_0 ▸ hUθb_open.mem_nhds hθb₀_mem),
        hzi_cont.eventually (hzi_0 ▸ hUzi_open.mem_nhds hzi₀_mem)] with θ hθ hC2_θ hθb hzi
      have hres_i := ((P.subproblemNLP i).isKKT_iff_kktResidualMap_eq_zero _ _ _ _).1
        ((htraj_sol θ hθ).1.subproblemNLP hC2_θ i) |>.1
      exact congr_arg Prod.fst (((hloc_sol (θBarMap θ) hθb).2.2.2 _ _ _ hzi).1 hres_i)
    have hxi_diff : DifferentiableAt ℝ xiSol (augLocalParam i θ₀ ν₀ lam₀) :=
      ((contDiff_fst.contDiffAt.comp _ hcdAt_i).differentiableAt
        one_ne_zero).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hcomp_fd := ((hθBar_0.symm ▸ hxi_diff).hasFDerivAt.comp θ₀ hθBar_diff).fderiv
    ext k s
    let es := EuclideanSpace.single s (1 : ℝ)
    rw [Matrix.of_apply, hev_eq.fderiv_eq]
    change ((fderiv ℝ (xiSol ∘ θBarMap) θ₀) es).ofLp k = _
    rw [hcomp_fd, ContinuousLinearMap.comp_apply, hθBar_0]
    let dθb := augLocalParam i es (fderiv ℝ νSol θ₀ es) (fderiv ℝ lamSol θ₀ es)
    change (fderiv ℝ xiSol (augLocalParam i θ₀ ν₀ lam₀) dθb).ofLp k = _
    have hdθb_sum : dθb = ∑ t, dθb.ofLp t • EuclideanSpace.single t (1 : ℝ) := by
      ext (t | t | t | t) <;> simp [Pi.single_apply]
    have hlin_ofLp : (fderiv ℝ xiSol (augLocalParam i θ₀ ν₀ lam₀) dθb).ofLp k =
        ∑ t, P.localPrimalJac i x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ k t * dθb.ofLp t := by
      conv_lhs => rw [hdθb_sum, map_sum]
      have hsum_lp : (∑ t, fderiv ℝ xiSol (augLocalParam i θ₀ ν₀ lam₀)
            (dθb.ofLp t • EuclideanSpace.single t 1)).ofLp k =
          ∑ t, (fderiv ℝ xiSol (augLocalParam i θ₀ ν₀ lam₀)
            (dθb.ofLp t • EuclideanSpace.single t 1)).ofLp k := by simp
      rw [hsum_lp]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [map_smul]
      change dθb.ofLp t *
        ((fderiv ℝ xiSol (augLocalParam i θ₀ ν₀ lam₀)) (EuclideanSpace.single t 1)).ofLp k = _
      rw [mul_comm, ← hjac_i, Matrix.of_apply]
    rw [hlin_ofLp, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hth_vec := thetaToAugMatrix_mulVec (ιCouplEq := ιCouplEq) (ιCouplIneq := ιCouplIneq) i
      (Pi.single s (1 : ℝ))
    have h_es : es.ofLp = Pi.single s (1 : ℝ) := by ext p; simp [es, Pi.single_apply]
    have htheta_part :
        (∑ s' : ιParam i, P.localPrimalJac i x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ k (Sum.inl s') *
            dθb.ofLp (Sum.inl s')) +
          (∑ sc : ιCouplParam, P.localPrimalJac i x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ k
            (Sum.inr (Sum.inl sc)) * dθb.ofLp (Sum.inr (Sum.inl sc))) =
        P.localPrimalJacTheta i x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ k s := by
      have hm : (P.localPrimalJacTheta i x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ *ᵥ Pi.single s 1) k =
          P.localPrimalJacTheta i x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ k s := by
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single s]
        · simp
        · intro b _ hb; simp [Pi.single_eq_of_ne hb]
        · intro hm'; exact absurd (Finset.mem_univ s) hm'
      rw [← hm, P.localPrimalJacTheta_def, ← Matrix.mulVec_mulVec, hth_vec]
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, dθb, h_es]
    have hnu_part :
        (∑ jc : ιCouplEq, P.localPrimalJac i x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ k
            (Sum.inr (Sum.inr (Sum.inl jc))) * dθb.ofLp (Sum.inr (Sum.inr (Sum.inl jc)))) =
        (P.localPrimalJacNu i x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ * dNu) k s := by
      simp [P.localPrimalJacNu_def, Matrix.mul_apply, dθb, dNu, es]
    have hlam_part :
        (∑ rc : ιCouplIneq, P.localPrimalJac i x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ k
            (Sum.inr (Sum.inr (Sum.inr rc))) * dθb.ofLp (Sum.inr (Sum.inr (Sum.inr rc)))) =
        (P.localPrimalJacLam i x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ * dLam) k s := by
      simp [P.localPrimalJacLam_def, Matrix.mul_apply, dθb, dLam, es]
    simp only [Matrix.add_apply]; linarith
  have heq3 : P.couplingMatrix x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ * couplingJac =
      P.couplingRhs x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ := by
    ext c s
    let es := EuclideanSpace.single s (1 : ℝ)
    have hres_ev : (fun θ ↦ P.couplingResidualMap (xSol θ) (lamSol θ) θ c) =ᶠ[𝓝 θ₀] 0 := by
      filter_upwards [hUθ_open.mem_nhds hθ₀_mem] with θ hθ
      exact congr_fun (htraj_sol θ hθ).1.couplingResidualMap_eq_zero c
    have hfd_zero :
        fderiv ℝ (fun θ ↦ P.couplingResidualMap (xSol θ) (lamSol θ) θ c) θ₀ es = 0 := by
      rw [hres_ev.fderiv_eq]; simp
    let Φ : EuclideanSpace ℝ (Sigma ιVar) × (ιCouplIneq → ℝ) ×
        EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam) → ℝ :=
      fun q ↦ P.couplingResidualMap q.1 q.2.1 q.2.2 c
    have hΦ_diff : DifferentiableAt ℝ Φ (x₀, lam₀, θ₀) := by
      let pX : ∀ i, EuclideanSpace ℝ (Sigma ιVar) →L[ℝ] EuclideanSpace ℝ (ιVar i) :=
        globalPrimalProj
      let pC : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam) →L[ℝ] EuclideanSpace ℝ ιCouplParam :=
        couplParamProj
      have hp_pair : ∀ i, ContDiff ℝ 2
          (fun q : EuclideanSpace ℝ (Sigma ιVar) × (ιCouplIneq → ℝ) ×
            EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam) ↦
            (globalPrimalProj i q.1, couplParamProj q.2.2)) := fun i ↦
        ((pX i).contDiff.comp contDiff_fst).prodMk
          (pC.contDiff.comp (contDiff_snd.comp contDiff_snd))
      rcases c with jc | rc
      · exact (ContDiffAt.sum fun i _ ↦ (hC2.contDiffAt_couplEqTerm i jc).comp (x₀, lam₀, θ₀)
          (hp_pair i).contDiffAt).differentiableAt (by norm_num)
      · have hlam_cd : ContDiff ℝ 2
            (fun q : EuclideanSpace ℝ (Sigma ιVar) × (ιCouplIneq → ℝ) ×
              EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam) ↦ q.2.1 rc) :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ιCouplIneq ↦ ℝ) rc).contDiff.comp
            (contDiff_fst.comp contDiff_snd)
        exact (hlam_cd.contDiffAt.mul <| ContDiffAt.sum fun i _ ↦
          (hC2.contDiffAt_couplIneqTerm i rc).comp (x₀, lam₀, θ₀)
            (hp_pair i).contDiffAt).differentiableAt (by norm_num)
    have hchain := fderiv_comp_prod3 (Φ := Φ) (fa := xSol) (fb := lamSol) (fc := id) (e₀ := θ₀)
      (by simpa [hx0, hlam0] using hΦ_diff) hx_diff hlam_diff differentiableAt_id es
    dsimp only [Φ] at hchain
    rw [hx0, hlam0, (hasFDerivAt_id θ₀).fderiv, ContinuousLinearMap.id_apply] at hchain
    dsimp only [id_eq] at hchain
    rw [hchain] at hfd_zero
    let dx := fderiv ℝ xSol θ₀ es
    have hpart_x : fderiv ℝ (fun a ↦ Φ (a, lam₀, θ₀)) x₀ dx =
        ∑ p : Sigma ιVar, P.couplingResidualJacX x₀ lam₀ θ₀ c p * dx.ofLp p := by
      have hdx_sum : dx = ∑ p : Sigma ιVar, dx.ofLp p • EuclideanSpace.single p (1 : ℝ) := by
        ext p; simp [Pi.single_apply]
      conv_lhs => rw [hdx_sum, map_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by
        rw [map_smul, smul_eq_mul, mul_comm, ← P.couplingResidualJacX_apply]
    have hpart_lam : fderiv ℝ (fun b ↦ Φ (x₀, b, θ₀)) lam₀ (fderiv ℝ lamSol θ₀ es) =
        (P.couplingResidualJacLam x₀ θ₀ * dLam) c s := by
      rcases c with jc | rc
      · have hc0 : (fun b ↦ Φ (x₀, b, θ₀)) =
            fun _ ↦ ∑ i, P.couplEqTerm i jc (globalPrimalProj i x₀) (couplParamProj θ₀) := rfl
        rw [hc0]; simp [Matrix.mul_apply]
      · let S_rc := ∑ i : ιSub, P.couplIneqTerm i rc (globalPrimalProj i x₀) (couplParamProj θ₀)
        have hlin : HasFDerivAt (fun b : ιCouplIneq → ℝ ↦ b rc * S_rc)
            (S_rc • ContinuousLinearMap.proj (R := ℝ) rc) lam₀ := by
          simpa [mul_comm] using
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ιCouplIneq ↦ ℝ) rc).hasFDerivAt
              (x := lam₀)).mul_const S_rc
        change fderiv ℝ (fun b : ιCouplIneq → ℝ ↦ b rc * S_rc) lam₀ (fderiv ℝ lamSol θ₀ es) = _
        rw [hlin.fderiv]; simp [Matrix.mul_apply, dLam, es, S_rc]
    have hpart_θ : fderiv ℝ (fun θ' ↦ Φ (x₀, lam₀, θ')) θ₀ es =
        P.couplingResidualJacParam x₀ lam₀ θ₀ c s := rfl
    dsimp only [Φ] at hpart_x hpart_lam hpart_θ
    rw [hpart_x, hpart_lam, hpart_θ] at hfd_zero
    have hdx_expand : ∀ p : Sigma ιVar, dx.ofLp p =
        P.globalPrimalJacTheta x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ p s +
          (P.globalPrimalJacNu x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ * dNu) p s +
          (P.globalPrimalJacLam x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ * dLam) p s := fun ⟨i, k⟩ ↦ by
      have hproj : dx.ofLp ⟨i, k⟩ =
          (fderiv ℝ (fun θ ↦ globalPrimalProj i (xSol θ)) θ₀ es).ofLp k := by
        change dx.ofLp ⟨i, k⟩ = (fderiv ℝ (globalPrimalProj i ∘ xSol) θ₀ es).ofLp k
        rw [((globalPrimalProj i).hasFDerivAt.comp θ₀ hx_diff.hasFDerivAt).fderiv]; rfl
      rw [hproj]
      simpa [Matrix.add_apply, Matrix.mul_apply] using congr_fun (congr_fun (heq5 i) k) s
    simp only [hdx_expand, mul_add, Finset.sum_add_distrib] at hfd_zero
    have hlhs : (P.couplingMatrix x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ * couplingJac) c s =
        -(∑ p : Sigma ιVar, P.couplingResidualJacX x₀ lam₀ θ₀ c p *
            (P.globalPrimalJacNu x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ * dNu) p s) -
          (∑ p : Sigma ιVar, P.couplingResidualJacX x₀ lam₀ θ₀ c p *
            (P.globalPrimalJacLam x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ * dLam) p s) -
          (P.couplingResidualJacLam x₀ θ₀ * dLam) c s := by
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, couplingJac, Matrix.of_apply,
        Sum.elim_inl, Sum.elim_inr, P.couplingMatrix_inl, P.couplingMatrix_inr, Matrix.add_apply,
        neg_mul, add_mul, Finset.sum_neg_distrib, Finset.sum_add_distrib]
      have hnu_a : (∑ x : ιCouplEq, (∑ p : Sigma ιVar, P.couplingResidualJacX x₀ lam₀ θ₀ c p *
            P.globalPrimalJacNu x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ p x) * dNu x s) =
          ∑ p : Sigma ιVar, P.couplingResidualJacX x₀ lam₀ θ₀ c p *
            ∑ x : ιCouplEq, P.globalPrimalJacNu x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ p x * dNu x s := by
        simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
      have hlam_a : (∑ x : ιCouplIneq, (∑ p : Sigma ιVar, P.couplingResidualJacX x₀ lam₀ θ₀ c p *
            P.globalPrimalJacLam x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ p x) * dLam x s) =
          ∑ p : Sigma ιVar, P.couplingResidualJacX x₀ lam₀ θ₀ c p * ∑ x : ιCouplIneq,
            P.globalPrimalJacLam x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ p x * dLam x s := by
        simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
      rw [hnu_a, hlam_a]; ring
    have hrhs : P.couplingRhs x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ c s =
        (∑ p : Sigma ιVar, P.couplingResidualJacX x₀ lam₀ θ₀ c p *
            P.globalPrimalJacTheta x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ p s) +
          P.couplingResidualJacParam x₀ lam₀ θ₀ c s := by
      rw [P.couplingRhs_def]; simp [Matrix.mul_apply]
    rw [hlhs, hrhs]; linarith
  have heq3_inv : couplingJac = (P.couplingMatrix x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀)⁻¹ *
      P.couplingRhs x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ := by
    rw [← heq3, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hCouplUnit), Matrix.one_mul]
  exact ⟨U_θ, U_z, xSol, νLocSol, lamLocSol, νSol, lamSol, hUθ_open, hθ₀_mem,
    hUzG_open.preimage hpack_cont, hz₀_mem, hself, hcdOn, hcdAt, htraj_sol, heq3, heq3_inv, heq5⟩

end DecentralizedDifferentiation

end SeparableCoupledNLP

/-! ### 4. Global-Versus-Local Second-Order Sufficiency Sharpness -/

section GlobalVsLocalSOSC

/-- Two-subproblem coupled quadratic program `min_{x_1, x_2} (1/2) (x_1 - θ)^2` subject to
`x_1 - x_2 = 0`: every global parameter `θ₀` admits a global KKT solution satisfying
`HasProblemC2Regularity`, `HasGlobalLICQ`, `HasGlobalStrictComplementarity`, and `HasGlobalSOSC`,
while failing `HasLocalSOSC` with singular second subproblem KKT Jacobian `localKktJac 1`. -/
theorem exists_globalSOSC_not_localSOSC_singular_localKktJac :
    ∃ (P : SeparableCoupledNLP (Fin 2) (fun _ ↦ Fin 1) (fun _ ↦ Fin 1) (Fin 0)
        (fun _ ↦ Fin 0) (fun _ ↦ Fin 0) (Fin 1) (Fin 0)),
      (∀ x θ, P.toGlobalNLP.obj x θ =
        (1 / 2 : ℝ) * (x.ofLp ⟨0, 0⟩ - θ.ofLp (Sum.inl ⟨0, 0⟩)) ^ 2) ∧
      (∀ x θ, P.toGlobalNLP.eqCon (Sum.inr 0) x θ = x.ofLp ⟨0, 0⟩ - x.ofLp ⟨1, 0⟩) ∧
      ∀ θ₀ : EuclideanSpace ℝ (Sigma (fun _ : Fin 2 ↦ Fin 1) ⊕ Fin 0),
        ∃ (x₀ : EuclideanSpace ℝ (Sigma (fun _ : Fin 2 ↦ Fin 1)))
          (νLoc₀ : ∀ _ : Fin 2, Fin 0 → ℝ) (lamLoc₀ : ∀ _ : Fin 2, Fin 0 → ℝ)
          (ν₀ : Fin 1 → ℝ) (lam₀ : Fin 0 → ℝ),
          P.HasProblemC2Regularity x₀ θ₀ ∧ P.IsGlobalKKT x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ ∧
          P.HasGlobalLICQ x₀ θ₀ ∧ P.HasGlobalStrictComplementarity x₀ θ₀ lamLoc₀ lam₀ ∧
          P.HasGlobalSOSC x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ ∧
          ¬ P.HasLocalSOSC x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ ∧
          P.localKktJac 1 x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ = 0 ∧
          ¬ IsUnit (P.localKktJac 1 x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀) := by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let P : SeparableCoupledNLP (Fin 2) (fun _ ↦ Fin 1) (fun _ ↦ Fin 1) (Fin 0)
      (fun _ ↦ Fin 0) (fun _ ↦ Fin 0) (Fin 1) (Fin 0) :=
    { localObj := fun i xi θi ↦ if i = 0 then (1 / 2 : ℝ) * (p0 xi - p0 θi) ^ 2 else 0
      localEqCon := fun _ j ↦ Fin.elim0 j
      localIneqCon := fun _ r ↦ Fin.elim0 r
      couplEqTerm := fun i _ xi _ ↦ if i = 0 then p0 xi else -p0 xi
      couplIneqTerm := fun _ rc ↦ Fin.elim0 rc }
  refine ⟨P, fun x θ ↦ by simp [P, p0],
    fun x θ ↦ by simp [P, Fin.sum_univ_two, p0, sub_eq_add_neg], fun θ₀ ↦ ?_⟩
  let ϑ : ℝ := θ₀.ofLp (Sum.inl ⟨0, 0⟩)
  let x₀ : EuclideanSpace ℝ (Sigma (fun _ : Fin 2 ↦ Fin 1)) := WithLp.toLp 2 fun _ ↦ ϑ
  let νLoc₀ : ∀ _ : Fin 2, Fin 0 → ℝ := fun _ ↦ Fin.elim0
  let lamLoc₀ : ∀ _ : Fin 2, Fin 0 → ℝ := fun _ ↦ Fin.elim0
  let ν₀ : Fin 1 → ℝ := fun _ ↦ 0
  let lam₀ : Fin 0 → ℝ := Fin.elim0
  have hC2 : P.HasProblemC2Regularity x₀ θ₀ := by
    rw [P.hasProblemC2Regularity_iff]
    refine ⟨fun i ↦ ?_, fun _ j ↦ Fin.elim0 j, fun _ r ↦ Fin.elim0 r,
      fun i _ ↦ ?_, fun _ rc ↦ Fin.elim0 rc⟩
    · fin_cases i
      · change ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          (1 / 2 : ℝ) * (p0 q.1 - p0 q.2) ^ 2) _
        exact (contDiff_const.mul
          (((p0.contDiff.comp contDiff_fst).sub (p0.contDiff.comp contDiff_snd)).pow 2))
          |>.contDiffAt
      · exact contDiff_const.contDiffAt
    · fin_cases i
      · exact (p0.contDiff.comp contDiff_fst).contDiffAt
      · exact (p0.contDiff.comp contDiff_fst).neg.contDiffAt
  let π0 : EuclideanSpace ℝ (Sigma (fun _ : Fin 2 ↦ Fin 1)) →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, 0⟩
  let π1 : EuclideanSpace ℝ (Sigma (fun _ : Fin 2 ↦ Fin 1)) →L[ℝ] ℝ := EuclideanSpace.proj ⟨1, 0⟩
  have hL_eq : (fun y ↦ P.toGlobalNLP.lagrangian y θ₀
        (Sum.elim (Sigma.uncurry νLoc₀) ν₀) (Sum.elim (Sigma.uncurry lamLoc₀) lam₀)) =
      fun y ↦ (1 / 2 : ℝ) * (π0 y - ϑ) ^ 2 := by
    ext y
    simp [ParametricNLP.lagrangian_apply, P, νLoc₀, lamLoc₀, ν₀, lam₀, Fintype.sum_sum_type,
      p0, π0, ϑ]
  have hfd_L : ∀ y, HasFDerivAt (fun z ↦ P.toGlobalNLP.lagrangian z θ₀
        (Sum.elim (Sigma.uncurry νLoc₀) ν₀) (Sum.elim (Sigma.uncurry lamLoc₀) lam₀))
      ((π0 y - ϑ) • π0) y := fun y ↦ by
    rw [hL_eq]
    refine ((((π0.hasFDerivAt (x := y)).sub_const ϑ).pow 2).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext u; simp; ring
  have hfd_eq : fderiv ℝ (fun y ↦ P.toGlobalNLP.eqCon (Sum.inr 0) y θ₀) x₀ = π0 - π1 := by
    have heq_fn : (fun y ↦ P.toGlobalNLP.eqCon (Sum.inr 0) y θ₀) = fun y ↦ π0 y - π1 y := by
      ext y; simp [P, Fin.sum_univ_two, p0, π0, π1, sub_eq_add_neg]
    rw [heq_fn]; exact (π0.hasFDerivAt.sub π1.hasFDerivAt).fderiv
  have hnoIneq : ∀ idx : Sigma (fun _ : Fin 2 ↦ Fin 0) ⊕ Fin 0, False :=
    fun | Sum.inl ⟨_, r⟩ => Fin.elim0 r | Sum.inr rc => Fin.elim0 rc
  have hkkt : P.IsGlobalKKT x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ := by
    rw [P.isGlobalKKT_iff, ParametricNLP.isKKT_iff]
    refine ⟨?_, fun idx ↦ (hnoIneq idx).elim, fun idx ↦ (hnoIneq idx).elim,
      fun idx ↦ (hnoIneq idx).elim, ?_⟩
    · rintro (⟨_, j⟩ | jc)
      · exact Fin.elim0 j
      · fin_cases jc; simp [P, Fin.sum_univ_two, x₀, p0]
    · rw [(hfd_L x₀).fderiv]; ext u; simp [x₀, π0, ϑ]
  have hlicq : P.HasGlobalLICQ x₀ θ₀ := by
    rw [P.hasGlobalLICQ_iff, ParametricNLP.hasLICQ_iff_forall_sum_eq_zero]
    intro v w _ hsum
    have hv0 : v (Sum.inr 0) = 0 := by
      have hev := congr_arg (fun L : StrongDual ℝ _ ↦ L (EuclideanSpace.single ⟨0, 0⟩ 1)) hsum
      simp only [Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty,
        Fin.sum_univ_one, zero_add, add_zero, hfd_eq] at hev
      simpa [π0, π1] using hev
    exact ⟨funext fun | Sum.inl ⟨_, j⟩ => Fin.elim0 j | Sum.inr jc => by fin_cases jc; exact hv0,
      funext fun idx ↦ (hnoIneq idx).elim⟩
  have hsc : P.HasGlobalStrictComplementarity x₀ θ₀ lamLoc₀ lam₀ := by
    rw [P.hasGlobalStrictComplementarity_iff, ParametricNLP.hasStrictComplementarity_iff]
    exact fun idx ↦ (hnoIneq idx).elim
  have hgsosc : P.HasGlobalSOSC x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ := by
    rw [P.hasGlobalSOSC_iff, ParametricNLP.hasSOSC_iff]
    intro u hu hne; rw [ParametricNLP.mem_criticalCone_iff] at hu
    have hu_eq : u.ofLp ⟨0, 0⟩ = u.ofLp ⟨1, 0⟩ := by
      have h0 := hu.2.2 (Sum.inr 0); rw [hfd_eq] at h0; simpa [π0, π1, sub_eq_zero] using h0
    have hu0_ne : u.ofLp ⟨0, 0⟩ ≠ 0 := fun h0 ↦ hne (by
      ext ⟨i, k⟩; fin_cases k; fin_cases i <;> [exact h0; exact hu_eq.symm.trans h0])
    have hfd1 : fderiv ℝ (fun z ↦ P.toGlobalNLP.lagrangian z θ₀
          (Sum.elim (Sigma.uncurry νLoc₀) ν₀) (Sum.elim (Sigma.uncurry lamLoc₀) lam₀)) =
        fun y ↦ (π0 y - ϑ) • π0 := funext fun y ↦ (hfd_L y).fderiv
    have hfd2 : HasFDerivAt (fderiv ℝ (fun z ↦ P.toGlobalNLP.lagrangian z θ₀
          (Sum.elim (Sigma.uncurry νLoc₀) ν₀) (Sum.elim (Sigma.uncurry lamLoc₀) lam₀)))
        (π0.smulRight π0) x₀ := by
      rw [hfd1]; exact ((π0.hasFDerivAt (x := x₀)).sub_const ϑ).smul_const π0
    change 0 < fderiv ℝ (fderiv ℝ (fun z ↦ P.toGlobalNLP.lagrangian z θ₀
      (Sum.elim (Sigma.uncurry νLoc₀) ν₀) (Sum.elim (Sigma.uncurry lamLoc₀) lam₀))) x₀ u u
    rw [hfd2.fderiv]; simpa [π0] using mul_self_pos.2 hu0_ne
  let xi₁ := globalPrimalProj (ιVar := fun _ : Fin 2 ↦ Fin 1) 1 x₀
  let θb₁ := augLocalParam (ιParam := fun _ : Fin 2 ↦ Fin 1) 1 θ₀ ν₀ lam₀
  have hL1_zero : (fun yi ↦ (P.subproblemNLP 1).lagrangian yi θb₁ (νLoc₀ 1) (lamLoc₀ 1)) = 0 := by
    ext yi; simp [ParametricNLP.lagrangian_apply, P, θb₁, ν₀]
  have hnot_lsosc : ¬ P.HasLocalSOSC x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ := by
    rw [P.hasLocalSOSC_iff]; intro hloc
    let e1 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have he1_cone : e1 ∈ (P.subproblemNLP 1).criticalCone xi₁ θb₁ (lamLoc₀ 1) := by
      rw [ParametricNLP.mem_criticalCone_iff]
      exact ⟨fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r, fun j ↦ Fin.elim0 j⟩
    have he1_ne : e1 ≠ 0 := fun h0 ↦ by
      simpa [e1] using congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h0
    have hpos := (ParametricNLP.hasSOSC_iff _ _ _ _ _).1 (hloc 1) e1 he1_cone he1_ne
    change 0 < fderiv ℝ (fderiv ℝ (fun yi ↦
      (P.subproblemNLP 1).lagrangian yi θb₁ (νLoc₀ 1) (lamLoc₀ 1))) xi₁ e1 e1 at hpos
    rw [hL1_zero] at hpos; simp at hpos
  have hjac1_zero : P.localKktJac 1 x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ = 0 := by
    rw [P.localKktJac_def]
    ext (k₁ | j₁ | r₁) (k₂ | j₂ | r₂) <;> try exact Fin.elim0 ‹Fin 0›
    change hessianMatrix (fun yi ↦
      (P.subproblemNLP 1).lagrangian yi θb₁ (νLoc₀ 1) (lamLoc₀ 1)) xi₁ k₁ k₂ = 0
    rw [Optimization.hessianMatrix_apply, hL1_zero]; simp
  have hnot_unit : ¬ IsUnit (P.localKktJac 1 x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀) := by
    rw [hjac1_zero]
    have : Nontrivial (Matrix (Fin 1 ⊕ Fin 0 ⊕ Fin 0) (Fin 1 ⊕ Fin 0 ⊕ Fin 0) ℝ) :=
      ⟨0, 1, fun h01 ↦ zero_ne_one (congr_fun (congr_fun h01 (Sum.inl 0)) (Sum.inl 0))⟩
    exact not_isUnit_zero
  exact ⟨x₀, νLoc₀, lamLoc₀, ν₀, lam₀, hC2, hkkt, hlicq, hsc, hgsosc, hnot_lsosc,
    hjac1_zero, hnot_unit⟩

end GlobalVsLocalSOSC

/-! ### 5. Cubic Complexity Ratio and Asymptotic Scaling -/

section ComplexityAnalysis

/-- Coupling ratio `ρ = Λ / (N * (n + l))` measuring the number of global coupling constraints
relative to total subproblem variables and local constraints. -/
noncomputable def couplingRatio (N n l Λ : ℕ) : ℝ :=
  (Λ : ℝ) / ((N : ℝ) * ((n : ℝ) + (l : ℝ)))

theorem couplingRatio_def :
    couplingRatio = fun N n l Λ : ℕ ↦ (Λ : ℝ) / ((N : ℝ) * ((n : ℝ) + (l : ℝ))) := rfl

@[simp, grind =] theorem couplingRatio_apply (N n l Λ : ℕ) :
    couplingRatio N n l Λ = (Λ : ℝ) / ((N : ℝ) * ((n : ℝ) + (l : ℝ))) := rfl

/-- Ratio `η = (Λ^3 + N * (n + l)^3) / (Λ + N * (n + l))^3` of decentralized to centralized cubic
linear-solve complexity. -/
noncomputable def computeTimeRatio (N n l Λ : ℕ) : ℝ :=
  ((Λ : ℝ) ^ 3 + (N : ℝ) * ((n : ℝ) + (l : ℝ)) ^ 3) /
    ((Λ : ℝ) + (N : ℝ) * ((n : ℝ) + (l : ℝ))) ^ 3

theorem computeTimeRatio_def :
    computeTimeRatio = fun N n l Λ : ℕ ↦
      ((Λ : ℝ) ^ 3 + (N : ℝ) * ((n : ℝ) + (l : ℝ)) ^ 3) /
        ((Λ : ℝ) + (N : ℝ) * ((n : ℝ) + (l : ℝ))) ^ 3 := rfl

@[simp, grind =] theorem computeTimeRatio_apply (N n l Λ : ℕ) :
    computeTimeRatio N n l Λ =
      ((Λ : ℝ) ^ 3 + (N : ℝ) * ((n : ℝ) + (l : ℝ)) ^ 3) /
        ((Λ : ℝ) + (N : ℝ) * ((n : ℝ) + (l : ℝ))) ^ 3 := rfl

/-- Algebraic expression of `computeTimeRatio` in terms of `couplingRatio` and `1 / N^2`. -/
theorem computeTimeRatio_eq_couplingRatio_formula {N n l : ℕ} (hN : 0 < N) (hnl : 0 < n + l)
    (Λ : ℕ) :
    computeTimeRatio N n l Λ =
      (couplingRatio N n l Λ ^ 3 + 1 / (N : ℝ) ^ 2) / (1 + couplingRatio N n l Λ) ^ 3 := by
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.2 hN).ne'
  have hnl_ne : (n : ℝ) + (l : ℝ) ≠ 0 :=
    (by exact_mod_cast hnl : (0 : ℝ) < (n : ℝ) + (l : ℝ)).ne'
  have hden1 : (Λ : ℝ) + (N : ℝ) * ((n : ℝ) + (l : ℝ)) ≠ 0 := by positivity
  have hρ_nonneg : 0 ≤ couplingRatio N n l Λ := by rw [couplingRatio_apply]; positivity
  have hden2 : 1 + couplingRatio N n l Λ ≠ 0 := by linarith
  rw [computeTimeRatio_apply, couplingRatio_apply]; field_simp; ring

/-- Strict speedup `computeTimeRatio N n l Λ < 1` whenever `2 ≤ N` and `0 < n + l`. -/
theorem computeTimeRatio_lt_one {N n l : ℕ} (hN : 2 ≤ N) (hnl : 0 < n + l) (Λ : ℕ) :
    computeTimeRatio N n l Λ < 1 := by
  rw [computeTimeRatio_apply]
  have ha : (0 : ℝ) ≤ (Λ : ℝ) := Nat.cast_nonneg Λ
  have hb : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hc : (1 : ℝ) ≤ (n : ℝ) + (l : ℝ) := by exact_mod_cast (hnl : 1 ≤ n + l)
  rw [div_lt_one (by positivity)]
  have hb2 : (N : ℝ) < (N : ℝ) ^ 2 := by nlinarith
  have hb3 : (N : ℝ) < (N : ℝ) ^ 3 := by nlinarith
  have hbc : (N : ℝ) * ((n : ℝ) + (l : ℝ)) ^ 3 < (N : ℝ) ^ 3 * ((n : ℝ) + (l : ℝ)) ^ 3 :=
    mul_lt_mul_of_pos_right hb3 (by positivity)
  have hcross : 0 ≤ 3 * (Λ : ℝ) ^ 2 * ((N : ℝ) * ((n : ℝ) + (l : ℝ))) +
      3 * (Λ : ℝ) * ((N : ℝ) * ((n : ℝ) + (l : ℝ))) ^ 2 := by positivity
  nlinarith

/-- For fixed positive coupling ratio `0 < ρ`, the complexity ratio `(ρ^3 + 1 / N^2) / (1 + ρ)^3`
converges as `N → ∞` to `(1 + 1 / ρ) ^ (-3 : ℤ) = ρ^3 / (1 + ρ)^3`. -/
theorem tendsto_computeTimeRatio_atTop {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun N : ℕ ↦ (ρ ^ 3 + 1 / (N : ℝ) ^ 2) / (1 + ρ) ^ 3) atTop
      (𝓝 ((1 + 1 / ρ) ^ (-3 : ℤ))) ∧
    (1 + 1 / ρ) ^ (-3 : ℤ) = ρ ^ 3 / (1 + ρ) ^ 3 := by
  have hlim_eq : (1 + 1 / ρ) ^ (-3 : ℤ) = ρ ^ 3 / (1 + ρ) ^ 3 := by
    have hρ_ne : ρ ≠ 0 := hρ.ne'
    have h1ρ_ne : 1 + ρ ≠ 0 := by positivity
    rw [show (-3 : ℤ) = -(3 : ℕ) by norm_num, _root_.zpow_neg, zpow_natCast]; field_simp; ring
  refine ⟨?_, hlim_eq⟩; rw [hlim_eq]
  have hN2 : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ) ^ 2) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)).congr
      fun _ ↦ by simp [one_div]
  simpa using (tendsto_const_nhds.add hN2).div_const ((1 + ρ) ^ 3)

end ComplexityAnalysis

end Papers.arxiv_2403_01260
