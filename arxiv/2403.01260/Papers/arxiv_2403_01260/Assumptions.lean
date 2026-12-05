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

public import Papers.arxiv_2403_01260.Defs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Technical Assumptions and Global/Local Optimality Transfers

Technical assumptions A1–A5 and bidirectional regularity/optimality transfer theorems between the
centralized problem and augmented subproblems for `arXiv:2403.01260v1` (*Decentralized Implicit
Differentiation*):

1. **Technical assumptions A1–A5**: `HasProblemC2Regularity`, `IsGlobalKKT`, `HasGlobalSOSC`,
   `HasLocalSOSC`, `HasGlobalLICQ`, and `HasGlobalStrictComplementarity`.
2. **Global/local transfer theorems**: global $C^2$ regularity transfers to both `toGlobalNLP` and
   every `subproblemNLP i`; global KKT optimality, LICQ, and strict complementarity transfer to
   every subproblem; and subproblem-wise `HasLocalSOSC` implies `HasGlobalSOSC`.

## Main declarations

- `Papers.«arxiv-2403.01260».SeparableCoupledNLP.HasProblemC2Regularity`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.IsGlobalKKT`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.HasGlobalSOSC`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.HasLocalSOSC`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.HasGlobalLICQ`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.HasGlobalStrictComplementarity`.
- `Papers.«arxiv-2403.01260».SeparableCoupledNLP.HasProblemC2Regularity.toGlobalNLP`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.HasProblemC2Regularity.subproblemNLP`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.IsGlobalKKT.subproblemNLP`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.HasGlobalLICQ.subproblemNLP`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.HasGlobalStrictComplementarity.subproblemNLP`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.HasLocalSOSC.toGlobalSOSC`.

## Source correspondence

- `body/2.ProblemStatement.tex`:
  - Assumptions 1–5 (`\label{A1}`–`\label{A5}`): `HasProblemC2Regularity`, `IsGlobalKKT`,
    `HasGlobalSOSC`, `HasLocalSOSC`, `HasGlobalLICQ`, `HasGlobalStrictComplementarity`.
- `Appendices/Proof.tex`:
  - Appendix A-A (`\label{app:proof_did}`), local-to-global SOSC and global-to-local KKT, LICQ,
    and strict complementarity transfers: `HasLocalSOSC.toGlobalSOSC`, `IsGlobalKKT.subproblemNLP`,
    `HasGlobalLICQ.subproblemNLP`, `HasGlobalStrictComplementarity.subproblemNLP`.
-/

@[expose] public section

namespace Papers.arxiv_2403_01260

open Filter Set Matrix Optimization
open scoped Topology BigOperators InnerProductSpace ContDiff

namespace SeparableCoupledNLP

/-! ### 1. Technical Assumptions A1–A5 -/

section AssumptionPredicates
variable {ιSub : Type*} {ιVar ιParam : ιSub → Type*} {ιCouplParam : Type*}
  {ιLocEq ιLocIneq : ιSub → Type*} {ιCouplEq ιCouplIneq : Type*}

/-- Joint $C^2$ differentiability of all problem-defining component functions (`localObj`,
`localEqCon`, `localIneqCon`, `couplEqTerm`, `couplIneqTerm`) at `(x₀, θ₀)`. -/
def HasProblemC2Regularity [∀ i, Fintype (ιVar i)] [∀ i, Fintype (ιParam i)]
    [Fintype ιCouplParam]
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (x₀ : EuclideanSpace ℝ (Sigma ιVar)) (θ₀ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)) :
    Prop :=
  (∀ i, ContDiffAt ℝ 2 (Function.uncurry (P.localObj i))
      (globalPrimalProj i x₀, localParamProj i θ₀)) ∧
    (∀ i j, ContDiffAt ℝ 2 (Function.uncurry (P.localEqCon i j))
      (globalPrimalProj i x₀, localParamProj i θ₀)) ∧
    (∀ i r, ContDiffAt ℝ 2 (Function.uncurry (P.localIneqCon i r))
      (globalPrimalProj i x₀, localParamProj i θ₀)) ∧
    (∀ i jc, ContDiffAt ℝ 2 (Function.uncurry (P.couplEqTerm i jc))
      (globalPrimalProj i x₀, couplParamProj θ₀)) ∧
    (∀ i rc, ContDiffAt ℝ 2 (Function.uncurry (P.couplIneqTerm i rc))
      (globalPrimalProj i x₀, couplParamProj θ₀))

@[simp, grind =] theorem hasProblemC2Regularity_iff [∀ i, Fintype (ιVar i)]
    [∀ i, Fintype (ιParam i)] [Fintype ιCouplParam]
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (x₀ : EuclideanSpace ℝ (Sigma ιVar)) (θ₀ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)) :
    P.HasProblemC2Regularity x₀ θ₀ ↔
      (∀ i, ContDiffAt ℝ 2 (Function.uncurry (P.localObj i))
          (globalPrimalProj i x₀, localParamProj i θ₀)) ∧
        (∀ i j, ContDiffAt ℝ 2 (Function.uncurry (P.localEqCon i j))
          (globalPrimalProj i x₀, localParamProj i θ₀)) ∧
        (∀ i r, ContDiffAt ℝ 2 (Function.uncurry (P.localIneqCon i r))
          (globalPrimalProj i x₀, localParamProj i θ₀)) ∧
        (∀ i jc, ContDiffAt ℝ 2 (Function.uncurry (P.couplEqTerm i jc))
          (globalPrimalProj i x₀, couplParamProj θ₀)) ∧
        (∀ i rc, ContDiffAt ℝ 2 (Function.uncurry (P.couplIneqTerm i rc))
          (globalPrimalProj i x₀, couplParamProj θ₀)) := Iff.rfl

section C2Proj
variable [∀ i, Fintype (ιVar i)] [∀ i, Fintype (ιParam i)] [Fintype ιCouplParam]
  {P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq}
  {x₀ : EuclideanSpace ℝ (Sigma ιVar)} {θ₀ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)}

theorem HasProblemC2Regularity.contDiffAt_localObj (h : P.HasProblemC2Regularity x₀ θ₀)
    (i : ιSub) : ContDiffAt ℝ 2 (Function.uncurry (P.localObj i))
      (globalPrimalProj i x₀, localParamProj i θ₀) := h.1 i
theorem HasProblemC2Regularity.contDiffAt_localEqCon (h : P.HasProblemC2Regularity x₀ θ₀)
    (i : ιSub) (j : ιLocEq i) : ContDiffAt ℝ 2 (Function.uncurry (P.localEqCon i j))
      (globalPrimalProj i x₀, localParamProj i θ₀) := h.2.1 i j
theorem HasProblemC2Regularity.contDiffAt_localIneqCon (h : P.HasProblemC2Regularity x₀ θ₀)
    (i : ιSub) (r : ιLocIneq i) : ContDiffAt ℝ 2 (Function.uncurry (P.localIneqCon i r))
      (globalPrimalProj i x₀, localParamProj i θ₀) := h.2.2.1 i r
theorem HasProblemC2Regularity.contDiffAt_couplEqTerm (h : P.HasProblemC2Regularity x₀ θ₀)
    (i : ιSub) (jc : ιCouplEq) : ContDiffAt ℝ 2 (Function.uncurry (P.couplEqTerm i jc))
      (globalPrimalProj i x₀, couplParamProj θ₀) := h.2.2.2.1 i jc
theorem HasProblemC2Regularity.contDiffAt_couplIneqTerm (h : P.HasProblemC2Regularity x₀ θ₀)
    (i : ιSub) (rc : ιCouplIneq) : ContDiffAt ℝ 2 (Function.uncurry (P.couplIneqTerm i rc))
      (globalPrimalProj i x₀, couplParamProj θ₀) := h.2.2.2.2 i rc
end C2Proj

/-- First-order Karush–Kuhn–Tucker optimality for the centralized problem `P.toGlobalNLP`. -/
def IsGlobalKKT [Fintype ιSub] [∀ i, Fintype (ιVar i)] [∀ i, Fintype (ιLocEq i)]
    [∀ i, Fintype (ιLocIneq i)] [Fintype ιCouplEq] [Fintype ιCouplIneq]
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (x₀ : EuclideanSpace ℝ (Sigma ιVar)) (θ₀ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (νLoc₀ : ∀ i, ιLocEq i → ℝ) (lamLoc₀ : ∀ i, ιLocIneq i → ℝ)
    (ν₀ : ιCouplEq → ℝ) (lam₀ : ιCouplIneq → ℝ) : Prop :=
  P.toGlobalNLP.IsKKT x₀ θ₀ (Sum.elim (Sigma.uncurry νLoc₀) ν₀)
    (Sum.elim (Sigma.uncurry lamLoc₀) lam₀)

@[simp, grind =] theorem isGlobalKKT_iff [Fintype ιSub] [∀ i, Fintype (ιVar i)]
    [∀ i, Fintype (ιLocEq i)] [∀ i, Fintype (ιLocIneq i)] [Fintype ιCouplEq] [Fintype ιCouplIneq]
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (x₀ : EuclideanSpace ℝ (Sigma ιVar)) (θ₀ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (νLoc₀ : ∀ i, ιLocEq i → ℝ) (lamLoc₀ : ∀ i, ιLocIneq i → ℝ)
    (ν₀ : ιCouplEq → ℝ) (lam₀ : ιCouplIneq → ℝ) :
    P.IsGlobalKKT x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ ↔
      P.toGlobalNLP.IsKKT x₀ θ₀ (Sum.elim (Sigma.uncurry νLoc₀) ν₀)
        (Sum.elim (Sigma.uncurry lamLoc₀) lam₀) := Iff.rfl

/-- Global second-order sufficient optimality condition for `P.toGlobalNLP`. -/
def HasGlobalSOSC [Fintype ιSub] [∀ i, Fintype (ιVar i)] [∀ i, Fintype (ιLocEq i)]
    [∀ i, Fintype (ιLocIneq i)] [Fintype ιCouplEq] [Fintype ιCouplIneq]
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (x₀ : EuclideanSpace ℝ (Sigma ιVar)) (θ₀ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (νLoc₀ : ∀ i, ιLocEq i → ℝ) (lamLoc₀ : ∀ i, ιLocIneq i → ℝ)
    (ν₀ : ιCouplEq → ℝ) (lam₀ : ιCouplIneq → ℝ) : Prop :=
  P.toGlobalNLP.HasSOSC x₀ θ₀ (Sum.elim (Sigma.uncurry νLoc₀) ν₀)
    (Sum.elim (Sigma.uncurry lamLoc₀) lam₀)

@[simp, grind =] theorem hasGlobalSOSC_iff [Fintype ιSub] [∀ i, Fintype (ιVar i)]
    [∀ i, Fintype (ιLocEq i)] [∀ i, Fintype (ιLocIneq i)] [Fintype ιCouplEq] [Fintype ιCouplIneq]
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (x₀ : EuclideanSpace ℝ (Sigma ιVar)) (θ₀ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (νLoc₀ : ∀ i, ιLocEq i → ℝ) (lamLoc₀ : ∀ i, ιLocIneq i → ℝ)
    (ν₀ : ιCouplEq → ℝ) (lam₀ : ιCouplIneq → ℝ) :
    P.HasGlobalSOSC x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ ↔
      P.toGlobalNLP.HasSOSC x₀ θ₀ (Sum.elim (Sigma.uncurry νLoc₀) ν₀)
        (Sum.elim (Sigma.uncurry lamLoc₀) lam₀) := Iff.rfl

/-- Subproblem-wise second-order sufficient optimality condition: every augmented local subproblem
`P.subproblemNLP i` satisfies `HasSOSC` at `(x_{0,i}, θBar_{0,i}, νLoc_{0,i}, lamLoc_{0,i})`. -/
def HasLocalSOSC [∀ i, Fintype (ιVar i)] [∀ i, Fintype (ιLocEq i)] [∀ i, Fintype (ιLocIneq i)]
    [Fintype ιCouplEq] [Fintype ιCouplIneq]
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (x₀ : EuclideanSpace ℝ (Sigma ιVar)) (θ₀ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (νLoc₀ : ∀ i, ιLocEq i → ℝ) (lamLoc₀ : ∀ i, ιLocIneq i → ℝ)
    (ν₀ : ιCouplEq → ℝ) (lam₀ : ιCouplIneq → ℝ) : Prop :=
  ∀ i : ιSub, (P.subproblemNLP i).HasSOSC (globalPrimalProj i x₀) (augLocalParam i θ₀ ν₀ lam₀)
    (νLoc₀ i) (lamLoc₀ i)

@[simp, grind =] theorem hasLocalSOSC_iff [∀ i, Fintype (ιVar i)] [∀ i, Fintype (ιLocEq i)]
    [∀ i, Fintype (ιLocIneq i)] [Fintype ιCouplEq] [Fintype ιCouplIneq]
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (x₀ : EuclideanSpace ℝ (Sigma ιVar)) (θ₀ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (νLoc₀ : ∀ i, ιLocEq i → ℝ) (lamLoc₀ : ∀ i, ιLocIneq i → ℝ)
    (ν₀ : ιCouplEq → ℝ) (lam₀ : ιCouplIneq → ℝ) :
    P.HasLocalSOSC x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ ↔
      ∀ i : ιSub, (P.subproblemNLP i).HasSOSC (globalPrimalProj i x₀)
        (augLocalParam i θ₀ ν₀ lam₀) (νLoc₀ i) (lamLoc₀ i) := Iff.rfl

/-- Linear independence of all binding local and coupling constraint gradients of
`P.toGlobalNLP`. -/
def HasGlobalLICQ [Fintype ιSub] [∀ i, Fintype (ιVar i)]
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (x₀ : EuclideanSpace ℝ (Sigma ιVar)) (θ₀ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)) :
    Prop :=
  P.toGlobalNLP.HasLICQ x₀ θ₀

@[simp, grind =] theorem hasGlobalLICQ_iff [Fintype ιSub] [∀ i, Fintype (ιVar i)]
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (x₀ : EuclideanSpace ℝ (Sigma ιVar)) (θ₀ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)) :
    P.HasGlobalLICQ x₀ θ₀ ↔ P.toGlobalNLP.HasLICQ x₀ θ₀ := Iff.rfl

/-- Strict complementary slackness for all binding local and coupling inequality constraints of
`P.toGlobalNLP`. -/
def HasGlobalStrictComplementarity [Fintype ιSub]
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (x₀ : EuclideanSpace ℝ (Sigma ιVar)) (θ₀ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (lamLoc₀ : ∀ i, ιLocIneq i → ℝ) (lam₀ : ιCouplIneq → ℝ) : Prop :=
  P.toGlobalNLP.HasStrictComplementarity x₀ θ₀ (Sum.elim (Sigma.uncurry lamLoc₀) lam₀)

@[simp, grind =] theorem hasGlobalStrictComplementarity_iff [Fintype ιSub]
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (x₀ : EuclideanSpace ℝ (Sigma ιVar)) (θ₀ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (lamLoc₀ : ∀ i, ιLocIneq i → ℝ) (lam₀ : ιCouplIneq → ℝ) :
    P.HasGlobalStrictComplementarity x₀ θ₀ lamLoc₀ lam₀ ↔
      P.toGlobalNLP.HasStrictComplementarity x₀ θ₀ (Sum.elim (Sigma.uncurry lamLoc₀) lam₀) :=
  Iff.rfl

end AssumptionPredicates

/-! ### 2. Global/Local Optimality and Regularity Transfer Theorems -/

section Transfers
variable {ιSub : Type*} {ιVar ιParam : ιSub → Type*} {ιCouplParam : Type*}
  {ιLocEq ιLocIneq : ιSub → Type*} {ιCouplEq ιCouplIneq : Type*}

/-- Componentwise $C^2$ regularity implies centralized `HasC2Regularity` for `P.toGlobalNLP`. -/
theorem HasProblemC2Regularity.toGlobalNLP [Fintype ιSub] [∀ i, Fintype (ιVar i)]
    [∀ i, Fintype (ιParam i)] [Fintype ιCouplParam]
    {P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq}
    {x₀ : EuclideanSpace ℝ (Sigma ιVar)} {θ₀ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)}
    (hC2 : P.HasProblemC2Regularity x₀ θ₀) :
    P.toGlobalNLP.HasC2Regularity x₀ θ₀ := by
  let EGlob := EuclideanSpace ℝ (Sigma ιVar)
  let PGlob := EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)
  have hlocPair : ∀ i, ContDiff ℝ 2
      (fun q : EGlob × PGlob ↦ (globalPrimalProj i q.1, localParamProj i q.2)) :=
    fun i ↦ (((globalPrimalProj i).comp (ContinuousLinearMap.fst ℝ EGlob PGlob)).prod
      ((localParamProj i).comp (ContinuousLinearMap.snd ℝ EGlob PGlob))).contDiff
  have hcouplPair : ∀ i, ContDiff ℝ 2
      (fun q : EGlob × PGlob ↦ (globalPrimalProj i q.1, couplParamProj q.2)) :=
    fun i ↦ (((globalPrimalProj i).comp (ContinuousLinearMap.fst ℝ EGlob PGlob)).prod
      (couplParamProj.comp (ContinuousLinearMap.snd ℝ EGlob PGlob))).contDiff
  refine ⟨?_, ?_, ?_⟩
  · exact ContDiffAt.sum fun i _ ↦ ContDiffAt.comp (g := Function.uncurry (P.localObj i))
      (x₀, θ₀) (hC2.contDiffAt_localObj i) (hlocPair i).contDiffAt
  · rintro (⟨i, j⟩ | jc)
    · exact ContDiffAt.comp (g := Function.uncurry (P.localEqCon i j))
        (x₀, θ₀) (hC2.contDiffAt_localEqCon i j) (hlocPair i).contDiffAt
    · exact ContDiffAt.sum fun i _ ↦ ContDiffAt.comp (g := Function.uncurry (P.couplEqTerm i jc))
        (x₀, θ₀) (hC2.contDiffAt_couplEqTerm i jc) (hcouplPair i).contDiffAt
  · rintro (⟨i, r⟩ | rc)
    · exact ContDiffAt.comp (g := Function.uncurry (P.localIneqCon i r))
        (x₀, θ₀) (hC2.contDiffAt_localIneqCon i r) (hlocPair i).contDiffAt
    · exact ContDiffAt.sum fun i _ ↦ ContDiffAt.comp (g := Function.uncurry (P.couplIneqTerm i rc))
        (x₀, θ₀) (hC2.contDiffAt_couplIneqTerm i rc) (hcouplPair i).contDiffAt

/-- Componentwise $C^2$ regularity implies augmented local `HasC2Regularity` for every subproblem
`P.subproblemNLP i` at `(x_{0,i}, augLocalParam i θ₀ ν lam)`. -/
theorem HasProblemC2Regularity.subproblemNLP [∀ i, Fintype (ιVar i)]
    [∀ i, Fintype (ιParam i)] [Fintype ιCouplParam] [Fintype ιCouplEq] [Fintype ιCouplIneq]
    {P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq}
    {x₀ : EuclideanSpace ℝ (Sigma ιVar)} {θ₀ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)}
    (hC2 : P.HasProblemC2Regularity x₀ θ₀) (i : ιSub)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) :
    (P.subproblemNLP i).HasC2Regularity (globalPrimalProj i x₀) (augLocalParam i θ₀ ν lam) := by
  let ESub := EuclideanSpace ℝ (ιVar i)
  let PAug := EuclideanSpace ℝ (ιParam i ⊕ ιCouplParam ⊕ ιCouplEq ⊕ ιCouplIneq)
  let θb₀ := augLocalParam i θ₀ ν lam
  let xi₀ := globalPrimalProj i x₀
  have hlocPair : ContDiff ℝ 2 (fun q : ESub × PAug ↦ (q.1, augParamLocProj q.2)) :=
    ((ContinuousLinearMap.fst ℝ ESub PAug).prod
      (augParamLocProj.comp (ContinuousLinearMap.snd ℝ ESub PAug))).contDiff
  have hcouplPair : ContDiff ℝ 2 (fun q : ESub × PAug ↦ (q.1, augParamCouplProj q.2)) :=
    ((ContinuousLinearMap.fst ℝ ESub PAug).prod
      (augParamCouplProj.comp (ContinuousLinearMap.snd ℝ ESub PAug))).contDiff
  have hnu : ∀ jc : ιCouplEq, ContDiff ℝ 2 (fun q : ESub × PAug ↦ augParamNuProj q.2 jc) :=
    fun jc ↦ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ιCouplEq ↦ ℝ) jc).comp
      (augParamNuProj.comp (ContinuousLinearMap.snd ℝ ESub PAug))).contDiff
  have hlam : ∀ rc : ιCouplIneq, ContDiff ℝ 2 (fun q : ESub × PAug ↦ augParamLamProj q.2 rc) :=
    fun rc ↦ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ιCouplIneq ↦ ℝ) rc).comp
      (augParamLamProj.comp (ContinuousLinearMap.snd ℝ ESub PAug))).contDiff
  have hf : ContDiffAt ℝ 2
      (fun q : EuclideanSpace ℝ (ιVar i) ×
        EuclideanSpace ℝ (ιParam i ⊕ ιCouplParam ⊕ ιCouplEq ⊕ ιCouplIneq) ↦
        P.localObj i q.1 (augParamLocProj q.2)) (xi₀, θb₀) := by
    have h0 := hC2.contDiffAt_localObj i
    rw [show localParamProj i θ₀ = augParamLocProj θb₀ from rfl] at h0
    exact h0.comp (xi₀, θb₀) hlocPair.contDiffAt
  have hH : ∀ jc, ContDiffAt ℝ 2
      (fun q : EuclideanSpace ℝ (ιVar i) ×
        EuclideanSpace ℝ (ιParam i ⊕ ιCouplParam ⊕ ιCouplEq ⊕ ιCouplIneq) ↦
        P.couplEqTerm i jc q.1 (augParamCouplProj q.2)) (xi₀, θb₀) := fun jc ↦ by
    have h0 := hC2.contDiffAt_couplEqTerm i jc
    rw [show couplParamProj θ₀ = augParamCouplProj θb₀ from rfl] at h0
    exact h0.comp (xi₀, θb₀) hcouplPair.contDiffAt
  have hF : ∀ rc, ContDiffAt ℝ 2
      (fun q : EuclideanSpace ℝ (ιVar i) ×
        EuclideanSpace ℝ (ιParam i ⊕ ιCouplParam ⊕ ιCouplEq ⊕ ιCouplIneq) ↦
        P.couplIneqTerm i rc q.1 (augParamCouplProj q.2)) (xi₀, θb₀) := fun rc ↦ by
    have h0 := hC2.contDiffAt_couplIneqTerm i rc
    rw [show couplParamProj θ₀ = augParamCouplProj θb₀ from rfl] at h0
    exact h0.comp (xi₀, θb₀) hcouplPair.contDiffAt
  refine ⟨?_, fun j ↦ ?_, fun r ↦ ?_⟩
  · exact (hf.add (ContDiffAt.sum fun jc _ ↦ (hnu jc).contDiffAt.mul (hH jc))).add
      (ContDiffAt.sum fun rc _ ↦ (hlam rc).contDiffAt.mul (hF rc))
  · have h0 := hC2.contDiffAt_localEqCon i j
    rw [show localParamProj i θ₀ = augParamLocProj θb₀ from rfl] at h0
    exact h0.comp (xi₀, θb₀) hlocPair.contDiffAt
  · have h0 := hC2.contDiffAt_localIneqCon i r
    rw [show localParamProj i θ₀ = augParamLocProj θb₀ from rfl] at h0
    exact h0.comp (xi₀, θb₀) hlocPair.contDiffAt

/-- Primal Fréchet derivative of the centralized Lagrangian decomposes coordinate-blockwise into
the primal Fréchet derivatives of the subproblem Lagrangians. -/
theorem fderiv_toGlobalNLP_lagrangian_eq_sum [Fintype ιSub] [∀ i, Fintype (ιVar i)]
    [∀ i, Fintype (ιParam i)] [Fintype ιCouplParam] [∀ i, Fintype (ιLocEq i)]
    [∀ i, Fintype (ιLocIneq i)] [Fintype ιCouplEq] [Fintype ιCouplIneq]
    {P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq}
    {x₀ : EuclideanSpace ℝ (Sigma ιVar)} {θ₀ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)}
    (hC2 : P.HasProblemC2Regularity x₀ θ₀)
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) :
    fderiv ℝ (fun y ↦ P.toGlobalNLP.lagrangian y θ₀
        (Sum.elim (Sigma.uncurry νLoc) ν) (Sum.elim (Sigma.uncurry lamLoc) lam)) x₀ =
      ∑ i : ιSub, (fderiv ℝ (fun yi ↦ (P.subproblemNLP i).lagrangian yi
        (augLocalParam i θ₀ ν lam) (νLoc i) (lamLoc i)) (globalPrimalProj i x₀)).comp
        (globalPrimalProj i) := by
  have heq : (fun y ↦ P.toGlobalNLP.lagrangian y θ₀
        (Sum.elim (Sigma.uncurry νLoc) ν) (Sum.elim (Sigma.uncurry lamLoc) lam)) =
      fun y ↦ ∑ i : ιSub, (P.subproblemNLP i).lagrangian (globalPrimalProj i y)
        (augLocalParam i θ₀ ν lam) (νLoc i) (lamLoc i) :=
    funext fun y ↦ P.toGlobalNLP_lagrangian_eq_sum_subproblemNLP y θ₀ νLoc lamLoc ν lam
  rw [heq]
  refine (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ ?_).fderiv
  have hdiff_i : DifferentiableAt ℝ (fun yi ↦ (P.subproblemNLP i).lagrangian yi
      (augLocalParam i θ₀ ν lam) (νLoc i) (lamLoc i)) (globalPrimalProj i x₀) :=
    ((hC2.subproblemNLP i ν lam).contDiffAt_lagrangian_x (νLoc i) (lamLoc i)).differentiableAt
      (by norm_num)
  exact hdiff_i.hasFDerivAt.comp x₀ (globalPrimalProj i).hasFDerivAt

/-- Evaluating the primal Fréchet derivative of `P.toGlobalNLP.lagrangian` along
`globalPrimalEmbed i` recovers the primal Fréchet derivative of `(P.subproblemNLP i).lagrangian`. -/
theorem fderiv_toGlobalNLP_lagrangian_embed [Fintype ιSub] [DecidableEq ιSub]
    [∀ i, Fintype (ιVar i)] [∀ i, Fintype (ιParam i)] [Fintype ιCouplParam]
    [∀ i, Fintype (ιLocEq i)] [∀ i, Fintype (ιLocIneq i)] [Fintype ιCouplEq] [Fintype ιCouplIneq]
    {P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq}
    {x₀ : EuclideanSpace ℝ (Sigma ιVar)} {θ₀ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)}
    (hC2 : P.HasProblemC2Regularity x₀ θ₀)
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) (i : ιSub) (ui : EuclideanSpace ℝ (ιVar i)) :
    fderiv ℝ (fun y ↦ P.toGlobalNLP.lagrangian y θ₀
        (Sum.elim (Sigma.uncurry νLoc) ν) (Sum.elim (Sigma.uncurry lamLoc) lam)) x₀
        (globalPrimalEmbed i ui) =
      fderiv ℝ (fun yi ↦ (P.subproblemNLP i).lagrangian yi
        (augLocalParam i θ₀ ν lam) (νLoc i) (lamLoc i)) (globalPrimalProj i x₀) ui := by
  rw [P.fderiv_toGlobalNLP_lagrangian_eq_sum hC2 νLoc lamLoc ν lam, sum_apply,
    Finset.sum_eq_single i]
  · simp
  · intro i' _ hne; simp [globalPrimalProj_embed_ne hne]
  · intro hmem; exact absurd (Finset.mem_univ i) hmem

/-- Global KKT optimality transfers to every augmented local subproblem `P.subproblemNLP i`. -/
theorem IsGlobalKKT.subproblemNLP [Fintype ιSub] [∀ i, Fintype (ιVar i)]
    [∀ i, Fintype (ιParam i)] [Fintype ιCouplParam] [∀ i, Fintype (ιLocEq i)]
    [∀ i, Fintype (ιLocIneq i)] [Fintype ιCouplEq] [Fintype ιCouplIneq]
    {P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq}
    {x₀ : EuclideanSpace ℝ (Sigma ιVar)} {θ₀ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)}
    {νLoc₀ : ∀ i, ιLocEq i → ℝ} {lamLoc₀ : ∀ i, ιLocIneq i → ℝ}
    {ν₀ : ιCouplEq → ℝ} {lam₀ : ιCouplIneq → ℝ}
    (hC2 : P.HasProblemC2Regularity x₀ θ₀)
    (hkkt : P.IsGlobalKKT x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀) (i : ιSub) :
    (P.subproblemNLP i).IsKKT (globalPrimalProj i x₀) (augLocalParam i θ₀ ν₀ lam₀)
      (νLoc₀ i) (lamLoc₀ i) := by
  classical
  refine ⟨fun j ↦ hkkt.eqCon_eq_zero (Sum.inl ⟨i, j⟩),
    fun r ↦ hkkt.ineqCon_nonpos (Sum.inl ⟨i, r⟩),
    fun r ↦ hkkt.lam_nonneg (Sum.inl ⟨i, r⟩),
    fun r ↦ hkkt.compl_slackness (Sum.inl ⟨i, r⟩), ?_⟩
  ext ui
  rw [← P.fderiv_toGlobalNLP_lagrangian_embed hC2 νLoc₀ lamLoc₀ ν₀ lam₀ i ui, hkkt.stationarity]
  rfl

/-- Global strict complementarity transfers to every augmented local subproblem
`P.subproblemNLP i`. -/
theorem HasGlobalStrictComplementarity.subproblemNLP [Fintype ιSub]
    [Fintype ιCouplEq] [Fintype ιCouplIneq]
    {P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq}
    {x₀ : EuclideanSpace ℝ (Sigma ιVar)} {θ₀ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)}
    {lamLoc₀ : ∀ i, ιLocIneq i → ℝ} {lam₀ : ιCouplIneq → ℝ}
    (hsc : P.HasGlobalStrictComplementarity x₀ θ₀ lamLoc₀ lam₀) (i : ιSub)
    (ν : ιCouplEq → ℝ) :
    (P.subproblemNLP i).HasStrictComplementarity (globalPrimalProj i x₀)
      (augLocalParam i θ₀ ν lam₀) (lamLoc₀ i) :=
  fun r hr ↦ hsc (Sum.inl ⟨i, r⟩) hr

/-- Global LICQ transfers to every augmented local subproblem `P.subproblemNLP i`. -/
theorem HasGlobalLICQ.subproblemNLP [Fintype ιSub] [∀ i, Fintype (ιVar i)]
    [∀ i, Fintype (ιParam i)] [Fintype ιCouplParam] [∀ i, Finite (ιLocEq i)]
    [∀ i, Finite (ιLocIneq i)] [Fintype ιCouplEq] [Fintype ιCouplIneq]
    {P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq}
    {x₀ : EuclideanSpace ℝ (Sigma ιVar)} {θ₀ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)}
    (hC2 : P.HasProblemC2Regularity x₀ θ₀) (hlicq : P.HasGlobalLICQ x₀ θ₀) (i : ιSub)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) :
    (P.subproblemNLP i).HasLICQ (globalPrimalProj i x₀) (augLocalParam i θ₀ ν lam) := by
  classical
  have : ∀ k, Fintype (ιLocEq k) := fun k ↦ Fintype.ofFinite _
  have : ∀ k, Fintype (ιLocIneq k) := fun k ↦ Fintype.ofFinite _
  rw [ParametricNLP.hasLICQ_iff_forall_sum_eq_zero]
  intro v w hw_inact hsum
  let vGlob : Sigma ιLocEq ⊕ ιCouplEq → ℝ :=
    Sum.elim (fun p ↦ if h : p.1 = i then v (h ▸ p.2) else 0) 0
  let wGlob : Sigma ιLocIneq ⊕ ιCouplIneq → ℝ :=
    Sum.elim (fun p ↦ if h : p.1 = i then w (h ▸ p.2) else 0) 0
  have hwGlob_inact : ∀ idx, P.toGlobalNLP.ineqCon idx x₀ θ₀ ≠ 0 → wGlob idx = 0 := by
    rintro (⟨i', r'⟩ | rc) hne
    · dsimp only [wGlob, Sum.elim_inl]
      by_cases h : i' = i
      · subst h; simpa using hw_inact r' hne
      · simp [h]
    · rfl
  have hGlob_sum : (∑ idx, vGlob idx • fderiv ℝ (fun y ↦ P.toGlobalNLP.eqCon idx y θ₀) x₀) +
      (∑ idx, wGlob idx • fderiv ℝ (fun y ↦ P.toGlobalNLP.ineqCon idx y θ₀) x₀) = 0 := by
    have heq_f : ∀ j, fderiv ℝ (fun y ↦ P.toGlobalNLP.eqCon (Sum.inl ⟨i, j⟩) y θ₀) x₀ =
        (fderiv ℝ (fun yi ↦ (P.subproblemNLP i).eqCon j yi (augLocalParam i θ₀ ν lam))
          (globalPrimalProj i x₀)).comp (globalPrimalProj i) := fun j ↦ by
      have hd : DifferentiableAt ℝ (fun yi ↦ P.localEqCon i j yi (localParamProj i θ₀))
          (globalPrimalProj i x₀) :=
        (((hC2.contDiffAt_localEqCon i j).comp (globalPrimalProj i x₀)
          (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num))
      exact (hd.hasFDerivAt.comp x₀ (globalPrimalProj i).hasFDerivAt).fderiv
    have hineq_f : ∀ r, fderiv ℝ (fun y ↦ P.toGlobalNLP.ineqCon (Sum.inl ⟨i, r⟩) y θ₀) x₀ =
        (fderiv ℝ (fun yi ↦ (P.subproblemNLP i).ineqCon r yi (augLocalParam i θ₀ ν lam))
          (globalPrimalProj i x₀)).comp (globalPrimalProj i) := fun r ↦ by
      have hd : DifferentiableAt ℝ (fun yi ↦ P.localIneqCon i r yi (localParamProj i θ₀))
          (globalPrimalProj i x₀) :=
        (((hC2.contDiffAt_localIneqCon i r).comp (globalPrimalProj i x₀)
          (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num))
      exact (hd.hasFDerivAt.comp x₀ (globalPrimalProj i).hasFDerivAt).fderiv
    ext u
    simp only [vGlob, wGlob, Fintype.sum_sum_type, Fintype.sum_sigma, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
    · simp only [↓reduceDIte, heq_f, hineq_f]
      have hu := congr_arg (fun L : StrongDual ℝ (EuclideanSpace ℝ (ιVar i)) ↦
        L (globalPrimalProj i u)) hsum
      simpa [add_apply, sum_apply, smul_apply] using hu
    · intro i' _ hne; simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
    · intro i' _ hne; simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  obtain ⟨hvG, hwG⟩ :=
    (P.toGlobalNLP.hasLICQ_iff_forall_sum_eq_zero x₀ θ₀).1 hlicq vGlob wGlob hwGlob_inact hGlob_sum
  refine ⟨funext fun j ↦ ?_, funext fun r ↦ ?_⟩
  · simpa [vGlob] using congr_fun hvG (Sum.inl ⟨i, j⟩)
  · simpa [wGlob] using congr_fun hwG (Sum.inl ⟨i, r⟩)

/-- Second primal Fréchet derivative of `P.toGlobalNLP.lagrangian` decomposes into the sum of
second primal Fréchet derivatives of `(P.subproblemNLP i).lagrangian` evaluated on each subproblem
component `globalPrimalProj i u`. -/
theorem fderiv_fderiv_toGlobalNLP_lagrangian_eq_sum [Fintype ιSub] [∀ i, Fintype (ιVar i)]
    [∀ i, Fintype (ιParam i)] [Fintype ιCouplParam] [∀ i, Fintype (ιLocEq i)]
    [∀ i, Fintype (ιLocIneq i)] [Fintype ιCouplEq] [Fintype ιCouplIneq]
    {P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq}
    {x₀ : EuclideanSpace ℝ (Sigma ιVar)} {θ₀ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)}
    (hC2 : P.HasProblemC2Regularity x₀ θ₀)
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ)
    (u w : EuclideanSpace ℝ (Sigma ιVar)) :
    fderiv ℝ (fderiv ℝ (fun y ↦ P.toGlobalNLP.lagrangian y θ₀
        (Sum.elim (Sigma.uncurry νLoc) ν) (Sum.elim (Sigma.uncurry lamLoc) lam))) x₀ u w =
      ∑ i : ιSub, fderiv ℝ (fderiv ℝ (fun yi ↦ (P.subproblemNLP i).lagrangian yi
        (augLocalParam i θ₀ ν lam) (νLoc i) (lamLoc i))) (globalPrimalProj i x₀)
        (globalPrimalProj i u) (globalPrimalProj i w) := by
  have hev_c2 : ∀ᶠ x in 𝓝 x₀, P.HasProblemC2Regularity x θ₀ := by
    have hlocPair : ∀ i, ContinuousAt
        (fun x : EuclideanSpace ℝ (Sigma ιVar) ↦ (globalPrimalProj i x, localParamProj i θ₀)) x₀ :=
      fun i ↦ (globalPrimalProj i).continuous.continuousAt.prodMk continuousAt_const
    have hcouplPair : ∀ i, ContinuousAt
        (fun x : EuclideanSpace ℝ (Sigma ιVar) ↦ (globalPrimalProj i x, couplParamProj θ₀)) x₀ :=
      fun i ↦ (globalPrimalProj i).continuous.continuousAt.prodMk continuousAt_const
    refine (Filter.eventually_all.2 fun i ↦ (hlocPair i).eventually
      ((hC2.contDiffAt_localObj i).eventually (by norm_num))).and <|
      (Filter.eventually_all.2 fun i ↦ Filter.eventually_all.2 fun j ↦ (hlocPair i).eventually
        ((hC2.contDiffAt_localEqCon i j).eventually (by norm_num))).and <|
      (Filter.eventually_all.2 fun i ↦ Filter.eventually_all.2 fun r ↦ (hlocPair i).eventually
        ((hC2.contDiffAt_localIneqCon i r).eventually (by norm_num))).and <|
      (Filter.eventually_all.2 fun i ↦ Filter.eventually_all.2 fun jc ↦ (hcouplPair i).eventually
        ((hC2.contDiffAt_couplEqTerm i jc).eventually (by norm_num))).and
      (Filter.eventually_all.2 fun i ↦ Filter.eventually_all.2 fun rc ↦ (hcouplPair i).eventually
        ((hC2.contDiffAt_couplIneqTerm i rc).eventually (by norm_num)))
  have hev_fd : (fun x ↦ fderiv ℝ (fun y ↦ P.toGlobalNLP.lagrangian y θ₀
        (Sum.elim (Sigma.uncurry νLoc) ν) (Sum.elim (Sigma.uncurry lamLoc) lam)) x) =ᶠ[𝓝 x₀]
      fun x ↦ ∑ i : ιSub, (fderiv ℝ (fun yi ↦ (P.subproblemNLP i).lagrangian yi
        (augLocalParam i θ₀ ν lam) (νLoc i) (lamLoc i)) (globalPrimalProj i x)).comp
        (globalPrimalProj i) :=
    hev_c2.mono fun x hx ↦ P.fderiv_toGlobalNLP_lagrangian_eq_sum hx νLoc lamLoc ν lam
  rw [hev_fd.fderiv_eq]
  have hd_sum : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Sigma ιVar) ↦
        ∑ i : ιSub, (fderiv ℝ (fun yi ↦ (P.subproblemNLP i).lagrangian yi
          (augLocalParam i θ₀ ν lam) (νLoc i) (lamLoc i)) (globalPrimalProj i x)).comp
          (globalPrimalProj i))
      (∑ i : ιSub, ((globalPrimalProj i).precomp ℝ).comp
        ((fderiv ℝ (fderiv ℝ (fun yi ↦ (P.subproblemNLP i).lagrangian yi
          (augLocalParam i θ₀ ν lam) (νLoc i) (lamLoc i))) (globalPrimalProj i x₀)).comp
          (globalPrimalProj i))) x₀ := by
    refine HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ ?_
    let postMap : StrongDual ℝ (EuclideanSpace ℝ (ιVar i)) →L[ℝ]
        StrongDual ℝ (EuclideanSpace ℝ (Sigma ιVar)) := (globalPrimalProj i).precomp ℝ
    have hd2 : DifferentiableAt ℝ (fderiv ℝ (fun yi ↦ (P.subproblemNLP i).lagrangian yi
        (augLocalParam i θ₀ ν lam) (νLoc i) (lamLoc i))) (globalPrimalProj i x₀) :=
      (((hC2.subproblemNLP i ν lam).contDiffAt_lagrangian_x (νLoc i) (lamLoc i)).fderiv_right
        (m := 1) (by norm_num)).differentiableAt one_ne_zero
    exact (postMap.hasFDerivAt.comp x₀
      (hd2.hasFDerivAt.comp x₀ (globalPrimalProj i).hasFDerivAt)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  rw [hd_sum.fderiv]
  simp

/-- Subproblem-wise second-order sufficiency (`HasLocalSOSC`) implies global second-order
sufficiency (`HasGlobalSOSC`) for `P.toGlobalNLP`. -/
theorem HasLocalSOSC.toGlobalSOSC [Fintype ιSub] [∀ i, Fintype (ιVar i)]
    [∀ i, Fintype (ιParam i)] [Fintype ιCouplParam] [∀ i, Fintype (ιLocEq i)]
    [∀ i, Fintype (ιLocIneq i)] [Fintype ιCouplEq] [Fintype ιCouplIneq]
    {P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq}
    {x₀ : EuclideanSpace ℝ (Sigma ιVar)} {θ₀ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)}
    {νLoc₀ : ∀ i, ιLocEq i → ℝ} {lamLoc₀ : ∀ i, ιLocIneq i → ℝ}
    {ν₀ : ιCouplEq → ℝ} {lam₀ : ιCouplIneq → ℝ}
    (hC2 : P.HasProblemC2Regularity x₀ θ₀)
    (hsosc : P.HasLocalSOSC x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀) :
    P.HasGlobalSOSC x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀ := by
  rw [hasGlobalSOSC_iff, ParametricNLP.hasSOSC_iff]
  intro u hu hne
  have hu_loc : ∀ i : ιSub, globalPrimalProj i u ∈
      (P.subproblemNLP i).criticalCone (globalPrimalProj i x₀) (augLocalParam i θ₀ ν₀ lam₀)
        (lamLoc₀ i) := fun i ↦ by
    rw [ParametricNLP.mem_criticalCone_iff] at hu ⊢
    have hineq_f : ∀ r, fderiv ℝ (fun y ↦ P.toGlobalNLP.ineqCon (Sum.inl ⟨i, r⟩) y θ₀) x₀ u =
        fderiv ℝ (fun yi ↦ (P.subproblemNLP i).ineqCon r yi (augLocalParam i θ₀ ν₀ lam₀))
          (globalPrimalProj i x₀) (globalPrimalProj i u) := fun r ↦ by
      have hd : DifferentiableAt ℝ (fun yi ↦ P.localIneqCon i r yi (localParamProj i θ₀))
          (globalPrimalProj i x₀) :=
        (((hC2.contDiffAt_localIneqCon i r).comp (globalPrimalProj i x₀)
          (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num))
      exact congr_arg (· u) (hd.hasFDerivAt.comp x₀ (globalPrimalProj i).hasFDerivAt).fderiv
    have heq_f : ∀ j, fderiv ℝ (fun y ↦ P.toGlobalNLP.eqCon (Sum.inl ⟨i, j⟩) y θ₀) x₀ u =
        fderiv ℝ (fun yi ↦ (P.subproblemNLP i).eqCon j yi (augLocalParam i θ₀ ν₀ lam₀))
          (globalPrimalProj i x₀) (globalPrimalProj i u) := fun j ↦ by
      have hd : DifferentiableAt ℝ (fun yi ↦ P.localEqCon i j yi (localParamProj i θ₀))
          (globalPrimalProj i x₀) :=
        (((hC2.contDiffAt_localEqCon i j).comp (globalPrimalProj i x₀)
          (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num))
      exact congr_arg (· u) (hd.hasFDerivAt.comp x₀ (globalPrimalProj i).hasFDerivAt).fderiv
    refine ⟨fun r hr ↦ hineq_f r ▸ hu.1 (Sum.inl ⟨i, r⟩) hr,
      fun r hr ↦ hineq_f r ▸ hu.2.1 (Sum.inl ⟨i, r⟩) hr,
      fun j ↦ heq_f j ▸ hu.2.2 (Sum.inl ⟨i, j⟩)⟩
  obtain ⟨⟨i₀, k₀⟩, hik₀⟩ := Function.ne_iff.1 (fun h0 ↦ hne (by ext p; exact congr_fun h0 p))
  have hui₀_ne : globalPrimalProj i₀ u ≠ 0 := fun h0 ↦
    hik₀ (by simpa using congr_arg (fun v : EuclideanSpace ℝ (ιVar i₀) ↦ v.ofLp k₀) h0)
  change 0 < fderiv ℝ (fderiv ℝ (fun y ↦ P.toGlobalNLP.lagrangian y θ₀
      (Sum.elim (Sigma.uncurry νLoc₀) ν₀) (Sum.elim (Sigma.uncurry lamLoc₀) lam₀))) x₀ u u
  rw [P.fderiv_fderiv_toGlobalNLP_lagrangian_eq_sum hC2 νLoc₀ lamLoc₀ ν₀ lam₀ u u]
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, hsosc i₀ _ (hu_loc i₀) hui₀_ne⟩
  by_cases hi : globalPrimalProj i u = 0
  · simp [hi]
  · exact (hsosc i _ (hu_loc i) hi).le

end Transfers

end SeparableCoupledNLP

end Papers.arxiv_2403_01260

