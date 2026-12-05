module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carmine Delle Femine, "KKT-Informed Neural
   Network", arXiv:2409.09087, https://arxiv.org/abs/2409.09087v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Carmine Delle Femine, "KKT-Informed Neural
Network: A Parallel Solver for Parametric Convex Optimization Problems", arXiv:2409.09087 (v1),
https://arxiv.org/abs/2409.09087v1. Original paper copyright (c) 2024 Carmine Delle Femine, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See Papers/arxiv_2409_09087/README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.ConvexSlater

import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Parametric Convex Optimization and KKT Optimality Conditions

Formalization of Section 2 (`Background`) of Carmine Delle Femine,
*KKT-Informed Neural Network: A Parallel Solver for Parametric Convex Optimization Problems*
(`arXiv:2409.09087v1`).

For primal dimension `n`, parameter dimension `k`, inequality count `m`, and equality count `p`,
a standard-form parametric convex optimization problem
$$\min_{x \in \mathcal{D}(\theta) \subseteq \mathbb{R}^n} f(x, \theta) \quad \text{s.t.} \quad
  g_i(x, \theta) \le 0 \ (i = 1, \dots, m), \quad A(\theta) x - b(\theta) = 0$$
is modeled on canonical Euclidean spaces (`EuclideanSpace ℝ (Fin d)`) by `ParametricConvexProgram`:

1. **Parametric convex programs & domain slices**: `ParametricConvexProgram`, primal domain slice
   `domainSlice`, openness/closedness of slices, and global-domain constructor `ofUniv`.
2. **Feasibility, optimality, Slater's condition & parametric KKT**: `eqLinOp`, `IsFeasibleAt`,
   `feasibleSetAt`, `IsOptimalAt`, `HasSlaterAt`, and `IsKKTAt` matching Section 2 (`Preprint.tex`,
   lines 252–256), convexity/closedness of `feasibleSetAt`, and exact equivalences with
   `IsStdConvexFeasible`, `stdConvexFeasibleSet`, `HasStdSlater`, and `IsStdKKT`.
3. **Parametric KKT optimality & quantitative suboptimality bounds**: global KKT sufficiency
   (`IsKKTAt.isOptimalAt`), quantitative primal-dual suboptimality bounds
   (`inner_cost_sub_le_of_dual_nonneg`, `cost_sub_le_of_dual_nonneg`), KKT necessity under Slater's
   condition (`exists_isKKTAt_of_isOptimalAt`, `exists_isKKTAt_of_isOpen_of_isOptimalAt`), the
   Section 2 KKT equivalence (`isOptimalAt_iff_exists_isKKTAt`,
   `isOptimalAt_ofUniv_iff_exists_isKKTAt`), and uniqueness under strict convexity
   (`eq_of_isOptimalAt_of_strictConvexOn`).
4. **Non-degenerate parametric nonlinear convex witness**: `coupledParametricWitness` on
   `ParametricConvexProgram 2 2 1 1` minimizing $\frac{1}{2}\|x - \theta\|_2^2$ over the unit disk
   $x_0^2 + x_1^2 - 1 \le 0$ and line $x_0 - x_1 = 0$, with closed-form parameter-dependent KKT
   maps across active and inactive constraint regimes.

## Main declarations

- `Papers.arxiv_2409_09087.ParametricConvexProgram`, `ParametricConvexProgram.domainSlice`,
  `ParametricConvexProgram.ofUniv`, `ParametricConvexProgram.eqLinOp`.
- `ParametricConvexProgram.IsFeasibleAt`, `ParametricConvexProgram.feasibleSetAt`,
  `ParametricConvexProgram.IsOptimalAt`, `ParametricConvexProgram.HasSlaterAt`,
  `ParametricConvexProgram.IsKKTAt`.
- `ParametricConvexProgram.convex_feasibleSetAt`, `ParametricConvexProgram.isClosed_feasibleSetAt`,
  `ParametricConvexProgram.isFeasibleAt_iff_isStdConvexFeasible`,
  `ParametricConvexProgram.feasibleSetAt_eq_stdConvexFeasibleSet`,
  `ParametricConvexProgram.hasSlaterAt_iff_hasStdSlater`,
  `ParametricConvexProgram.isKKTAt_iff_isStdKKT`.
- `ParametricConvexProgram.inner_cost_sub_le_of_dual_nonneg`,
  `ParametricConvexProgram.cost_sub_le_of_dual_nonneg`,
  `ParametricConvexProgram.IsKKTAt.isOptimalAt`,
  `ParametricConvexProgram.exists_isKKTAt_of_isOptimalAt`,
  `ParametricConvexProgram.exists_isKKTAt_of_isOpen_of_isOptimalAt`,
  `ParametricConvexProgram.isOptimalAt_iff_exists_isKKTAt`,
  `ParametricConvexProgram.isOptimalAt_iff_exists_isKKTAt_of_mem_nhds`,
  `ParametricConvexProgram.isOptimalAt_ofUniv_iff_exists_isKKTAt`,
  `ParametricConvexProgram.eq_of_isOptimalAt_of_strictConvexOn`.
- `Papers.arxiv_2409_09087.coupledParametricWitness`,
  `Papers.arxiv_2409_09087.coupledWitnessPrimal`,
  `Papers.arxiv_2409_09087.coupledWitnessDualIneq`,
  `Papers.arxiv_2409_09087.coupledWitnessDualEq`,
  `Papers.arxiv_2409_09087.hasSlaterAt_coupledParametricWitness`,
  `Papers.arxiv_2409_09087.isKKTAt_coupledParametricWitness`,
  `Papers.arxiv_2409_09087.isOptimalAt_coupledParametricWitness`,
  `Papers.arxiv_2409_09087.coupledParametricWitness_active_and_inactive_regimes`.

## Source correspondence

Anchored to `Preprint.tex` (`arXiv:2409.09087v1`, lines 220–258):

- Standard-form parametric convex problem (lines 222–243): `ParametricConvexProgram`, `domainSlice`,
  `ofUniv`, `eqLinOp`, `IsFeasibleAt`, `feasibleSetAt`, `IsOptimalAt`. Line 242 writes
  $\mathcal{D} = \bigcap_{i=1}^m \mathcal{D}_{g_i} \cap \mathcal{D}_f$ while line 232 writes
  $x \in \mathcal{D} \subseteq \mathbb{R}^n$ for $\mathcal{D}_f, \mathcal{D}_{g_i} \subseteq
  \mathbb{R}^n \times \mathbb{R}^k$; for fixed $\theta$, this primal domain in $\mathbb{R}^n$ is
  formalized explicitly as the $\theta$-slice `domainSlice`.
- Parametric KKT conditions and Slater optimality equivalence (lines 245–257): `HasSlaterAt`,
  `IsKKTAt`, `IsKKTAt.isOptimalAt`, `exists_isKKTAt_of_isOptimalAt`,
  `isOptimalAt_iff_exists_isKKTAt`, `isOptimalAt_ofUniv_iff_exists_isKKTAt` (making explicit that
  the primal domain slice contains a neighborhood of $x^*$, e.g. when $\mathcal{D}(\theta)$ is open
  in $\mathbb{R}^n$, so unconstrained primal gradients at $x^*$ are well-defined).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace Matrix

namespace Papers.arxiv_2409_09087

/-! ### 1. Parametric Convex Optimization Problems and Domain Slices -/

/-- A standard-form parametric convex optimization problem (`Preprint.tex`, Section 2, lines
222–243) with primal variable $x \in \mathbb{R}^n$, parameter $\theta \in \mathcal{D}_\theta
\subseteq \mathbb{R}^k$, convex cost $f(x, \theta)$ on $\mathcal{D}_f$, $m$ convex inequality
constraints $g_i(x, \theta) \le 0$ on $\mathcal{D}_{g_i}$, and $p$ affine equality constraints
$A(\theta) x - b(\theta) = 0$. -/
@[ext] structure ParametricConvexProgram (n k m p : ℕ) where
  /-- Parameter domain $\mathcal{D}_\theta \subseteq \mathbb{R}^k$. -/
  paramDom : Set (EuclideanSpace ℝ (Fin k))
  /-- Joint domain $\mathcal{D}_f \subseteq \mathbb{R}^n \times \mathbb{R}^k$ of the cost. -/
  costDom : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k))
  /-- Joint domains $\mathcal{D}_{g_i} \subseteq \mathbb{R}^n \times \mathbb{R}^k$ of $g_i$. -/
  ineqDom : Fin m → Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k))
  /-- Parametric cost function $f(x, \theta)$. -/
  cost : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ
  /-- Parametric inequality constraint functions $g_i(x, \theta)$ ($i \in \mathrm{Fin}\ m$). -/
  ineq : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ
  /-- Parametric equality constraint matrix $A(\theta) \in \mathbb{R}^{p \times n}$. -/
  eqMat : EuclideanSpace ℝ (Fin k) → Matrix (Fin p) (Fin n) ℝ
  /-- Parametric equality right-hand side vector $b(\theta) \in \mathbb{R}^p$. -/
  eqVec : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin p)
  /-- Convexity of the primal domain slice for every $\theta \in \mathcal{D}_\theta$. -/
  convex_domainSlice : ∀ θ ∈ paramDom,
    Convex ℝ {x | (x, θ) ∈ (⋂ i : Fin m, ineqDom i) ∩ costDom}
  /-- Primal convexity of $x \mapsto f(x, \theta)$ on the domain slice for $\theta \in
  \mathcal{D}_\theta$. -/
  convexOn_cost : ∀ θ ∈ paramDom,
    ConvexOn ℝ {x | (x, θ) ∈ (⋂ i : Fin m, ineqDom i) ∩ costDom} (fun x ↦ cost x θ)
  /-- Primal convexity of each $x \mapsto g_i(x, \theta)$ on the domain slice for $\theta \in
  \mathcal{D}_\theta$. -/
  convexOn_ineq : ∀ θ ∈ paramDom, ∀ i : Fin m,
    ConvexOn ℝ {x | (x, θ) ∈ (⋂ i : Fin m, ineqDom i) ∩ costDom} (fun x ↦ ineq i x θ)

namespace ParametricConvexProgram

section DomainSlice
variable {n k m p : ℕ}

/-- Primal optimization domain slice $\mathcal{D}(\theta) \subseteq \mathbb{R}^n$ at parameter
$\theta \in \mathbb{R}^k$ (`Preprint.tex`, line 242). -/
def domainSlice (P : ParametricConvexProgram n k m p)
    (θ : EuclideanSpace ℝ (Fin k)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (x, θ) ∈ (⋂ i : Fin m, P.ineqDom i) ∩ P.costDom}

theorem domainSlice_def (P : ParametricConvexProgram n k m p) (θ : EuclideanSpace ℝ (Fin k)) :
    P.domainSlice θ = {x | (x, θ) ∈ (⋂ i : Fin m, P.ineqDom i) ∩ P.costDom} := rfl

@[simp, grind =] theorem mem_domainSlice_iff {P : ParametricConvexProgram n k m p}
    {θ : EuclideanSpace ℝ (Fin k)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ P.domainSlice θ ↔ (∀ i : Fin m, (x, θ) ∈ P.ineqDom i) ∧ (x, θ) ∈ P.costDom := by
  simp [domainSlice_def]

/-- For every $\theta \in \mathcal{D}_\theta$, `P.domainSlice θ` is convex in $\mathbb{R}^n$. -/
theorem convex_domainSlice_of_mem (P : ParametricConvexProgram n k m p)
    {θ : EuclideanSpace ℝ (Fin k)} (hθ : θ ∈ P.paramDom) : Convex ℝ (P.domainSlice θ) :=
  P.convex_domainSlice θ hθ

/-- For every $\theta \in \mathcal{D}_\theta$, the cost slice is convex on `P.domainSlice θ`. -/
theorem convexOn_cost_of_mem (P : ParametricConvexProgram n k m p)
    {θ : EuclideanSpace ℝ (Fin k)} (hθ : θ ∈ P.paramDom) :
    ConvexOn ℝ (P.domainSlice θ) (fun x ↦ P.cost x θ) := P.convexOn_cost θ hθ

/-- For every $\theta \in \mathcal{D}_\theta$ and `i`, `fun x ↦ P.ineq i x θ` is convex on
`P.domainSlice θ`. -/
theorem convexOn_ineq_of_mem (P : ParametricConvexProgram n k m p)
    {θ : EuclideanSpace ℝ (Fin k)} (hθ : θ ∈ P.paramDom) (i : Fin m) :
    ConvexOn ℝ (P.domainSlice θ) (fun x ↦ P.ineq i x θ) := P.convexOn_ineq θ hθ i

/-- Openness of `P.domainSlice θ` when `P.costDom` and all `P.ineqDom i` are open. -/
theorem isOpen_domainSlice (P : ParametricConvexProgram n k m p) (hCostOpen : IsOpen P.costDom)
    (hIneqOpen : ∀ i : Fin m, IsOpen (P.ineqDom i)) (θ : EuclideanSpace ℝ (Fin k)) :
    IsOpen (P.domainSlice θ) :=
  ((isOpen_iInter_of_finite hIneqOpen).inter hCostOpen).preimage
    (continuous_id.prodMk continuous_const)

/-- Closedness of `P.domainSlice θ` when `P.costDom` and all `P.ineqDom i` are closed. -/
theorem isClosed_domainSlice (P : ParametricConvexProgram n k m p)
    (hCostClosed : IsClosed P.costDom) (hIneqClosed : ∀ i : Fin m, IsClosed (P.ineqDom i))
    (θ : EuclideanSpace ℝ (Fin k)) : IsClosed (P.domainSlice θ) :=
  ((isClosed_iInter hIneqClosed).inter hCostClosed).preimage
    (continuous_id.prodMk continuous_const)

/-- Constructor for globally defined parametric convex programs (`costDom = Set.univ` and
`ineqDom = fun _ ↦ Set.univ`), whose primal domain slice is `Set.univ` for every $\theta$. -/
def ofUniv (paramDom : Set (EuclideanSpace ℝ (Fin k)))
    (cost : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ)
    (ineq : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ)
    (eqMat : EuclideanSpace ℝ (Fin k) → Matrix (Fin p) (Fin n) ℝ)
    (eqVec : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin p))
    (hCost : ∀ θ ∈ paramDom, ConvexOn ℝ Set.univ (fun x ↦ cost x θ))
    (hIneq : ∀ θ ∈ paramDom, ∀ i : Fin m, ConvexOn ℝ Set.univ (fun x ↦ ineq i x θ)) :
    ParametricConvexProgram n k m p where
  paramDom := paramDom
  costDom := Set.univ
  ineqDom := fun _ ↦ Set.univ
  cost := cost
  ineq := ineq
  eqMat := eqMat
  eqVec := eqVec
  convex_domainSlice := fun _ _ ↦ by convert convex_univ using 1; ext x; simp
  convexOn_cost := fun θ hθ ↦ by convert hCost θ hθ using 1; ext x; simp
  convexOn_ineq := fun θ hθ i ↦ by convert hIneq θ hθ i using 1; ext x; simp

section OfUnivAPI
variable {paramDom : Set (EuclideanSpace ℝ (Fin k))}
  {cost : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
  {ineq : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
  {eqMat : EuclideanSpace ℝ (Fin k) → Matrix (Fin p) (Fin n) ℝ}
  {eqVec : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin p)}
  {hCost : ∀ θ ∈ paramDom, ConvexOn ℝ Set.univ (fun x ↦ cost x θ)}
  {hIneq : ∀ θ ∈ paramDom, ∀ i : Fin m, ConvexOn ℝ Set.univ (fun x ↦ ineq i x θ)}

theorem ofUniv_def :
    (ofUniv paramDom cost ineq eqMat eqVec hCost hIneq).paramDom = paramDom ∧
      (ofUniv paramDom cost ineq eqMat eqVec hCost hIneq).costDom = Set.univ ∧
      (ofUniv paramDom cost ineq eqMat eqVec hCost hIneq).ineqDom = (fun _ ↦ Set.univ) ∧
      (ofUniv paramDom cost ineq eqMat eqVec hCost hIneq).cost = cost ∧
      (ofUniv paramDom cost ineq eqMat eqVec hCost hIneq).ineq = ineq ∧
      (ofUniv paramDom cost ineq eqMat eqVec hCost hIneq).eqMat = eqMat ∧
      (ofUniv paramDom cost ineq eqMat eqVec hCost hIneq).eqVec = eqVec :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

@[simp, grind =] theorem ofUniv_paramDom :
    (ofUniv paramDom cost ineq eqMat eqVec hCost hIneq).paramDom = paramDom := rfl
@[simp, grind =] theorem ofUniv_costDom :
    (ofUniv paramDom cost ineq eqMat eqVec hCost hIneq).costDom = Set.univ := rfl
@[simp, grind =] theorem ofUniv_ineqDom (i : Fin m) :
    (ofUniv paramDom cost ineq eqMat eqVec hCost hIneq).ineqDom i = Set.univ := rfl
@[simp, grind =] theorem ofUniv_cost (x : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin k)) :
    (ofUniv paramDom cost ineq eqMat eqVec hCost hIneq).cost x θ = cost x θ := rfl
@[simp, grind =] theorem ofUniv_ineq (i : Fin m) (x : EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin k)) :
    (ofUniv paramDom cost ineq eqMat eqVec hCost hIneq).ineq i x θ = ineq i x θ := rfl
@[simp, grind =] theorem ofUniv_eqMat (θ : EuclideanSpace ℝ (Fin k)) :
    (ofUniv paramDom cost ineq eqMat eqVec hCost hIneq).eqMat θ = eqMat θ := rfl
@[simp, grind =] theorem ofUniv_eqVec (θ : EuclideanSpace ℝ (Fin k)) :
    (ofUniv paramDom cost ineq eqMat eqVec hCost hIneq).eqVec θ = eqVec θ := rfl
@[simp, grind =] theorem domainSlice_ofUniv (θ : EuclideanSpace ℝ (Fin k)) :
    (ofUniv paramDom cost ineq eqMat eqVec hCost hIneq).domainSlice θ = Set.univ := by ext x; simp

/-- Every domain slice of `ofUniv` is open in `EuclideanSpace ℝ (Fin n)`. -/
theorem isOpen_domainSlice_ofUniv (θ : EuclideanSpace ℝ (Fin k)) :
    IsOpen ((ofUniv paramDom cost ineq eqMat eqVec hCost hIneq).domainSlice θ) := by
  rw [domainSlice_ofUniv]; exact isOpen_univ
end OfUnivAPI
end DomainSlice

/-! ### 2. Feasibility, Optimality, Slater's Condition, and `ConvexSlater` Bridges -/

section CoreDefs
variable {n k m p : ℕ} (P : ParametricConvexProgram n k m p) (θ : EuclideanSpace ℝ (Fin k))

/-- Continuous linear equality operator $x \mapsto A(\theta) x$ between Euclidean spaces. -/
noncomputable def eqLinOp : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  (Matrix.toEuclideanLin (P.eqMat θ)).toContinuousLinearMap

theorem eqLinOp_def : P.eqLinOp θ = (Matrix.toEuclideanLin (P.eqMat θ)).toContinuousLinearMap := rfl
@[simp, grind =] theorem eqLinOp_apply (x : EuclideanSpace ℝ (Fin n)) :
    P.eqLinOp θ x = Matrix.toEuclideanLin (P.eqMat θ) x := rfl

/-- The Hilbert-space adjoint of `P.eqLinOp θ` is induced by `(P.eqMat θ)ᵀ`. -/
theorem adjoint_eqLinOp :
    (P.eqLinOp θ).adjoint = (Matrix.toEuclideanLin (P.eqMat θ)ᵀ).toContinuousLinearMap := by
  rw [eqLinOp_def, Optimization.adjoint_toContinuousLinearMap_toEuclideanLin]

@[simp, grind =] theorem adjoint_eqLinOp_apply (ν : EuclideanSpace ℝ (Fin p)) :
    (P.eqLinOp θ).adjoint ν = Matrix.toEuclideanLin (P.eqMat θ)ᵀ ν := by
  rw [eqLinOp_def, Optimization.adjoint_toContinuousLinearMap_toEuclideanLin_apply]

/-- Primal feasibility of $x \in \mathbb{R}^n$ at parameter $\theta$: $x \in \mathcal{D}(\theta)$,
$g_i(x, \theta) \le 0$ for all $i \in \mathrm{Fin}\ m$, and $A(\theta) x - b(\theta) = 0$. -/
def IsFeasibleAt (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ P.domainSlice θ ∧ (∀ i : Fin m, P.ineq i x θ ≤ 0) ∧
    Matrix.toEuclideanLin (P.eqMat θ) x - P.eqVec θ = 0

theorem isFeasibleAt_def (x : EuclideanSpace ℝ (Fin n)) :
    P.IsFeasibleAt θ x = (x ∈ P.domainSlice θ ∧ (∀ i : Fin m, P.ineq i x θ ≤ 0) ∧
      Matrix.toEuclideanLin (P.eqMat θ) x - P.eqVec θ = 0) := rfl

/-- Primal feasible set $\{x \in \mathbb{R}^n \mid P.\mathrm{IsFeasibleAt}\ \theta\ x\}$. -/
def feasibleSetAt : Set (EuclideanSpace ℝ (Fin n)) := {x | P.IsFeasibleAt θ x}
theorem feasibleSetAt_def : P.feasibleSetAt θ = {x | P.IsFeasibleAt θ x} := rfl

/-- Global primal optimality of $x^* \in \mathbb{R}^n$ at parameter $\theta$: $x^*$ is feasible at
$\theta$ and minimizes $x \mapsto f(x, \theta)$ over `P.feasibleSetAt θ`. -/
def IsOptimalAt (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  P.IsFeasibleAt θ xStar ∧ IsMinOn (fun x ↦ P.cost x θ) (P.feasibleSetAt θ) xStar

theorem isOptimalAt_def (xStar : EuclideanSpace ℝ (Fin n)) :
    P.IsOptimalAt θ xStar =
      (P.IsFeasibleAt θ xStar ∧ IsMinOn (fun x ↦ P.cost x θ) (P.feasibleSetAt θ) xStar) := rfl

/-- Slater's strict feasibility condition at parameter $\theta$: $\exists x \in \mathcal{D}(\theta)$
with $g_i(x, \theta) < 0$ for all $i \in \mathrm{Fin}\ m$ and $A(\theta) x - b(\theta) = 0$. -/
def HasSlaterAt : Prop :=
  ∃ x ∈ P.domainSlice θ, (∀ i : Fin m, P.ineq i x θ < 0) ∧
    Matrix.toEuclideanLin (P.eqMat θ) x - P.eqVec θ = 0

theorem hasSlaterAt_def :
    P.HasSlaterAt θ = (∃ x ∈ P.domainSlice θ, (∀ i : Fin m, P.ineq i x θ < 0) ∧
      Matrix.toEuclideanLin (P.eqMat θ) x - P.eqVec θ = 0) := rfl

/-- Karush–Kuhn–Tucker optimality system at parameter $\theta$ (`Preprint.tex`, lines 251–257) for
primal point $x^* \in \mathbb{R}^n$ and multipliers $\lambda^* \in \mathbb{R}^m$,
$\nu^* \in \mathbb{R}^p$. -/
def IsKKTAt (xStar : EuclideanSpace ℝ (Fin n)) (lamStar : EuclideanSpace ℝ (Fin m))
    (νStar : EuclideanSpace ℝ (Fin p)) : Prop :=
  xStar ∈ P.domainSlice θ ∧ Matrix.toEuclideanLin (P.eqMat θ) xStar - P.eqVec θ = 0 ∧
    (∀ i : Fin m, P.ineq i xStar θ ≤ 0) ∧ (∀ i : Fin m, 0 ≤ lamStar i) ∧
    (∀ i : Fin m, lamStar i * P.ineq i xStar θ = 0) ∧
    gradient (fun x ↦ P.cost x θ) xStar +
      (∑ i : Fin m, lamStar i • gradient (fun x ↦ P.ineq i x θ) xStar) +
      Matrix.toEuclideanLin (P.eqMat θ)ᵀ νStar = 0

theorem isKKTAt_def (xStar : EuclideanSpace ℝ (Fin n)) (lamStar : EuclideanSpace ℝ (Fin m))
    (νStar : EuclideanSpace ℝ (Fin p)) :
    P.IsKKTAt θ xStar lamStar νStar =
      (xStar ∈ P.domainSlice θ ∧ Matrix.toEuclideanLin (P.eqMat θ) xStar - P.eqVec θ = 0 ∧
        (∀ i : Fin m, P.ineq i xStar θ ≤ 0) ∧ (∀ i : Fin m, 0 ≤ lamStar i) ∧
        (∀ i : Fin m, lamStar i * P.ineq i xStar θ = 0) ∧
        gradient (fun x ↦ P.cost x θ) xStar +
          (∑ i : Fin m, lamStar i • gradient (fun x ↦ P.ineq i x θ) xStar) +
          Matrix.toEuclideanLin (P.eqMat θ)ᵀ νStar = 0) := rfl

/-- Exact equivalence between `P.IsFeasibleAt θ x` and `Optimization.IsStdConvexFeasible`. -/
theorem isFeasibleAt_iff_isStdConvexFeasible (x : EuclideanSpace ℝ (Fin n)) :
    P.IsFeasibleAt θ x ↔
      Optimization.IsStdConvexFeasible (P.domainSlice θ) (fun i z ↦ P.ineq i z θ)
        (P.eqLinOp θ) (P.eqVec θ) x := by
  rw [isFeasibleAt_def, Optimization.isStdConvexFeasible_iff, eqLinOp_apply]

/-- Equality of `P.feasibleSetAt θ` and `Optimization.stdConvexFeasibleSet` on the slice. -/
theorem feasibleSetAt_eq_stdConvexFeasibleSet :
    P.feasibleSetAt θ =
      Optimization.stdConvexFeasibleSet (P.domainSlice θ) (fun i z ↦ P.ineq i z θ)
        (P.eqLinOp θ) (P.eqVec θ) := by
  ext y; rw [feasibleSetAt_def, Set.mem_ofPred_eq, Optimization.mem_stdConvexFeasibleSet_iff,
    isFeasibleAt_iff_isStdConvexFeasible]

/-- Exact equivalence between `P.HasSlaterAt θ` and `Optimization.HasStdSlater`. -/
theorem hasSlaterAt_iff_hasStdSlater :
    P.HasSlaterAt θ ↔
      Optimization.HasStdSlater (P.domainSlice θ) (fun i z ↦ P.ineq i z θ)
        (P.eqLinOp θ) (P.eqVec θ) := by
  simp only [hasSlaterAt_def, Optimization.hasStdSlater_iff, eqLinOp_apply]

/-- Exact equivalence between `P.IsKKTAt` and `Optimization.IsStdKKT` on the $\theta$-slice. -/
theorem isKKTAt_iff_isStdKKT (xStar : EuclideanSpace ℝ (Fin n))
    (lamStar : EuclideanSpace ℝ (Fin m)) (νStar : EuclideanSpace ℝ (Fin p)) :
    P.IsKKTAt θ xStar lamStar νStar ↔
      Optimization.IsStdKKT (P.domainSlice θ) (fun z ↦ P.cost z θ)
        (fun i z ↦ P.ineq i z θ) (P.eqLinOp θ) (P.eqVec θ) xStar lamStar νStar := by
  rw [isKKTAt_def, Optimization.isStdKKT_iff, eqLinOp_apply, adjoint_eqLinOp_apply]
end CoreDefs

section CoreProjections
variable {n k m p : ℕ} {P : ParametricConvexProgram n k m p} {θ : EuclideanSpace ℝ (Fin k)}
  {x xStar : EuclideanSpace ℝ (Fin n)} {lamStar : EuclideanSpace ℝ (Fin m)}
  {νStar : EuclideanSpace ℝ (Fin p)}

@[simp, grind =] theorem isFeasibleAt_iff :
    P.IsFeasibleAt θ x ↔ x ∈ P.domainSlice θ ∧ (∀ i : Fin m, P.ineq i x θ ≤ 0) ∧
      Matrix.toEuclideanLin (P.eqMat θ) x - P.eqVec θ = 0 := Iff.rfl
@[simp, grind =] theorem mem_feasibleSetAt_iff : x ∈ P.feasibleSetAt θ ↔ P.IsFeasibleAt θ x :=
  Iff.rfl
@[simp, grind =] theorem isOptimalAt_iff :
    P.IsOptimalAt θ xStar ↔
      P.IsFeasibleAt θ xStar ∧ IsMinOn (fun x ↦ P.cost x θ) (P.feasibleSetAt θ) xStar := Iff.rfl
@[simp, grind =] theorem hasSlaterAt_iff :
    P.HasSlaterAt θ ↔ ∃ y ∈ P.domainSlice θ, (∀ i : Fin m, P.ineq i y θ < 0) ∧
      Matrix.toEuclideanLin (P.eqMat θ) y - P.eqVec θ = 0 := Iff.rfl
@[simp, grind =] theorem isKKTAt_iff :
    P.IsKKTAt θ xStar lamStar νStar ↔
      xStar ∈ P.domainSlice θ ∧ Matrix.toEuclideanLin (P.eqMat θ) xStar - P.eqVec θ = 0 ∧
        (∀ i : Fin m, P.ineq i xStar θ ≤ 0) ∧ (∀ i : Fin m, 0 ≤ lamStar i) ∧
        (∀ i : Fin m, lamStar i * P.ineq i xStar θ = 0) ∧
        gradient (fun x ↦ P.cost x θ) xStar +
          (∑ i : Fin m, lamStar i • gradient (fun x ↦ P.ineq i x θ) xStar) +
          Matrix.toEuclideanLin (P.eqMat θ)ᵀ νStar = 0 := Iff.rfl

theorem IsFeasibleAt.mem_domainSlice (h : P.IsFeasibleAt θ x) : x ∈ P.domainSlice θ := h.1
theorem IsFeasibleAt.ineq_nonpos (h : P.IsFeasibleAt θ x) (i : Fin m) : P.ineq i x θ ≤ 0 := h.2.1 i
theorem IsFeasibleAt.eq_con (h : P.IsFeasibleAt θ x) :
    Matrix.toEuclideanLin (P.eqMat θ) x - P.eqVec θ = 0 := h.2.2
theorem IsFeasibleAt.mem_feasibleSetAt (h : P.IsFeasibleAt θ x) : x ∈ P.feasibleSetAt θ := h

theorem IsOptimalAt.isFeasibleAt (h : P.IsOptimalAt θ xStar) : P.IsFeasibleAt θ xStar := h.1
theorem IsOptimalAt.mem_feasibleSetAt (h : P.IsOptimalAt θ xStar) : xStar ∈ P.feasibleSetAt θ := h.1
theorem IsOptimalAt.mem_domainSlice (h : P.IsOptimalAt θ xStar) : xStar ∈ P.domainSlice θ := h.1.1
theorem IsOptimalAt.isMinOn (h : P.IsOptimalAt θ xStar) :
    IsMinOn (fun z ↦ P.cost z θ) (P.feasibleSetAt θ) xStar := h.2
theorem IsOptimalAt.cost_le (h : P.IsOptimalAt θ xStar) {y : EuclideanSpace ℝ (Fin n)}
    (hy : P.IsFeasibleAt θ y) : P.cost xStar θ ≤ P.cost y θ := h.2 hy

/-- Slater's condition at $\theta$ implies that `P.feasibleSetAt θ` is nonempty. -/
theorem HasSlaterAt.nonempty_feasibleSetAt (h : P.HasSlaterAt θ) :
    (P.feasibleSetAt θ).Nonempty := by
  obtain ⟨y, hyD, hyg, hA⟩ := h; exact ⟨y, hyD, fun i ↦ (hyg i).le, hA⟩

theorem IsKKTAt.mem_domainSlice (h : P.IsKKTAt θ xStar lamStar νStar) :
    xStar ∈ P.domainSlice θ := h.1
theorem IsKKTAt.eq_con (h : P.IsKKTAt θ xStar lamStar νStar) :
    Matrix.toEuclideanLin (P.eqMat θ) xStar - P.eqVec θ = 0 := h.2.1
theorem IsKKTAt.ineq_nonpos (h : P.IsKKTAt θ xStar lamStar νStar) (i : Fin m) :
    P.ineq i xStar θ ≤ 0 := h.2.2.1 i
theorem IsKKTAt.lam_nonneg (h : P.IsKKTAt θ xStar lamStar νStar) (i : Fin m) :
    0 ≤ lamStar i := h.2.2.2.1 i
theorem IsKKTAt.compl_slackness (h : P.IsKKTAt θ xStar lamStar νStar) (i : Fin m) :
    lamStar i * P.ineq i xStar θ = 0 := h.2.2.2.2.1 i
theorem IsKKTAt.stationarity (h : P.IsKKTAt θ xStar lamStar νStar) :
    gradient (fun z ↦ P.cost z θ) xStar +
      (∑ i : Fin m, lamStar i • gradient (fun z ↦ P.ineq i z θ) xStar) +
      Matrix.toEuclideanLin (P.eqMat θ)ᵀ νStar = 0 := h.2.2.2.2.2
theorem IsKKTAt.isFeasibleAt (h : P.IsKKTAt θ xStar lamStar νStar) : P.IsFeasibleAt θ xStar :=
  ⟨h.mem_domainSlice, h.ineq_nonpos, h.eq_con⟩
theorem IsKKTAt.mem_feasibleSetAt (h : P.IsKKTAt θ xStar lamStar νStar) :
    xStar ∈ P.feasibleSetAt θ := h.isFeasibleAt

/-- Convexity of the primal feasible set `P.feasibleSetAt θ` for $\theta \in \mathcal{D}_\theta$. -/
theorem convex_feasibleSetAt (P : ParametricConvexProgram n k m p)
    {θ : EuclideanSpace ℝ (Fin k)} (hθ : θ ∈ P.paramDom) : Convex ℝ (P.feasibleSetAt θ) := by
  rw [P.feasibleSetAt_eq_stdConvexFeasibleSet θ]
  exact Optimization.convex_stdConvexFeasibleSet (P.convex_domainSlice θ hθ)
    (P.convexOn_ineq θ hθ)

/-- Closedness of `P.feasibleSetAt θ` when `P.domainSlice θ` is closed and each inequality slice
`x ↦ P.ineq i x θ` is continuous on `P.domainSlice θ`. -/
theorem isClosed_feasibleSetAt (P : ParametricConvexProgram n k m p)
    {θ : EuclideanSpace ℝ (Fin k)} (hClosed : IsClosed (P.domainSlice θ))
    (hIneqCont : ∀ i : Fin m, ContinuousOn (fun z ↦ P.ineq i z θ) (P.domainSlice θ)) :
    IsClosed (P.feasibleSetAt θ) := by
  have hEq : P.feasibleSetAt θ =
      (P.domainSlice θ ∩ ⋂ i : Fin m, (P.domainSlice θ ∩ {z | P.ineq i z θ ≤ 0})) ∩
        {z | P.eqLinOp θ z - P.eqVec θ = 0} := by
    ext z; simp only [mem_feasibleSetAt_iff, isFeasibleAt_iff, mem_inter_iff, mem_iInter,
      Set.mem_ofPred_eq, eqLinOp_apply]
    exact ⟨fun ⟨hzD, hzg, hzE⟩ ↦ ⟨⟨hzD, fun i ↦ ⟨hzD, hzg i⟩⟩, hzE⟩,
      fun ⟨⟨hzD, hzg⟩, hzE⟩ ↦ ⟨hzD, fun i ↦ (hzg i).2, hzE⟩⟩
  rw [hEq]
  exact (hClosed.inter (isClosed_iInter fun i ↦
    (hIneqCont i).preimage_isClosed_of_isClosed hClosed isClosed_Iic)).inter
    (isClosed_singleton.preimage ((P.eqLinOp θ).continuous.sub continuous_const))
end CoreProjections

/-! ### 3. Parametric KKT Optimality Theorems and Quantitative Suboptimality Bounds -/

section OptimalityTheorems
variable {n k m p : ℕ} {P : ParametricConvexProgram n k m p} {θ : EuclideanSpace ℝ (Fin k)}

/-- Exact inner-product primal-dual suboptimality bound at parameter $\theta \in
\mathcal{D}_\theta$ under differentiability at $x$. -/
theorem inner_cost_sub_le_of_dual_nonneg {x y : EuclideanSpace ℝ (Fin n)}
    {lam : EuclideanSpace ℝ (Fin m)} (ν : EuclideanSpace ℝ (Fin p))
    (hθ : θ ∈ P.paramDom) (hx : x ∈ P.domainSlice θ) (hy : y ∈ P.feasibleSetAt θ)
    (hlam : ∀ i : Fin m, 0 ≤ lam i) (hCostDiff : DifferentiableAt ℝ (fun z ↦ P.cost z θ) x)
    (hIneqDiff : ∀ i : Fin m, DifferentiableAt ℝ (fun z ↦ P.ineq i z θ) x) :
    let rS := gradient (fun z ↦ P.cost z θ) x +
      (∑ i : Fin m, lam i • gradient (fun z ↦ P.ineq i z θ) x) +
      Matrix.toEuclideanLin (P.eqMat θ)ᵀ ν
    P.cost x θ - P.cost y θ ≤ ⟪rS, x - y⟫_ℝ - (∑ i : Fin m, lam i * P.ineq i x θ) -
      ⟪ν, Matrix.toEuclideanLin (P.eqMat θ) x - P.eqVec θ⟫_ℝ := by
  intro rS; rw [P.feasibleSetAt_eq_stdConvexFeasibleSet θ] at hy
  simpa only [rS, eqLinOp_apply, adjoint_eqLinOp_apply] using
    Optimization.inner_sub_le_of_convexOn_of_dual_nonneg ν
      (P.convexOn_cost θ hθ) (P.convexOn_ineq θ hθ) hCostDiff hIneqDiff hx hy hlam

/-- Quantitative Euclidean-norm primal-dual suboptimality bound at parameter $\theta \in
\mathcal{D}_\theta$ (requiring neither Slater's condition nor openness of $\mathcal{D}(\theta)$). -/
theorem cost_sub_le_of_dual_nonneg {x y : EuclideanSpace ℝ (Fin n)}
    {lam : EuclideanSpace ℝ (Fin m)} (ν : EuclideanSpace ℝ (Fin p))
    (hθ : θ ∈ P.paramDom) (hx : x ∈ P.domainSlice θ) (hy : y ∈ P.feasibleSetAt θ)
    (hlam : ∀ i : Fin m, 0 ≤ lam i) (hCostDiff : DifferentiableAt ℝ (fun z ↦ P.cost z θ) x)
    (hIneqDiff : ∀ i : Fin m, DifferentiableAt ℝ (fun z ↦ P.ineq i z θ) x) :
    let rS := gradient (fun z ↦ P.cost z θ) x +
      (∑ i : Fin m, lam i • gradient (fun z ↦ P.ineq i z θ) x) +
      Matrix.toEuclideanLin (P.eqMat θ)ᵀ ν
    P.cost x θ - P.cost y θ ≤ ‖rS‖ * ‖x - y‖ - (∑ i : Fin m, lam i * P.ineq i x θ) +
      ‖ν‖ * ‖Matrix.toEuclideanLin (P.eqMat θ) x - P.eqVec θ‖ := by
  intro rS; rw [P.feasibleSetAt_eq_stdConvexFeasibleSet θ] at hy
  simpa only [rS, eqLinOp_apply, adjoint_eqLinOp_apply] using
    Optimization.sub_le_of_convexOn_of_dual_nonneg ν
      (P.convexOn_cost θ hθ) (P.convexOn_ineq θ hθ) hCostDiff hIneqDiff hx hy hlam

/-- **Parametric KKT global sufficiency** (`Preprint.tex`, Section 2, lines 247–257): any KKT point
at which the cost and inequality slices are differentiable is globally optimal at $\theta$, with
neither Slater's condition nor openness of $\mathcal{D}(\theta)$ required. -/
theorem IsKKTAt.isOptimalAt {xStar : EuclideanSpace ℝ (Fin n)}
    {lamStar : EuclideanSpace ℝ (Fin m)} {νStar : EuclideanSpace ℝ (Fin p)}
    (hkkt : P.IsKKTAt θ xStar lamStar νStar) (hθ : θ ∈ P.paramDom)
    (hCostDiff : DifferentiableAt ℝ (fun x ↦ P.cost x θ) xStar)
    (hIneqDiff : ∀ i : Fin m, DifferentiableAt ℝ (fun x ↦ P.ineq i x θ) xStar) :
    P.IsOptimalAt θ xStar := by
  refine ⟨hkkt.isFeasibleAt, ?_⟩; rw [P.feasibleSetAt_eq_stdConvexFeasibleSet θ]
  exact ((P.isKKTAt_iff_isStdKKT θ xStar lamStar νStar).1 hkkt).isMinOn
    (P.convexOn_cost θ hθ) (P.convexOn_ineq θ hθ) hCostDiff hIneqDiff

/-- **Parametric KKT necessity under Slater's condition** (neighborhood form, with no rank
assumption on $A(\theta)$). -/
theorem exists_isKKTAt_of_isOptimalAt {xStar : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ P.paramDom)
    (hDomNhds : P.domainSlice θ ∈ 𝓝 xStar)
    (hCostDiff : DifferentiableAt ℝ (fun x ↦ P.cost x θ) xStar)
    (hIneqDiff : ∀ i : Fin m, DifferentiableAt ℝ (fun x ↦ P.ineq i x θ) xStar)
    (hSlater : P.HasSlaterAt θ) (hOpt : P.IsOptimalAt θ xStar) :
    ∃ (lamStar : EuclideanSpace ℝ (Fin m)) (νStar : EuclideanSpace ℝ (Fin p)),
      P.IsKKTAt θ xStar lamStar νStar := by
  obtain ⟨lam, νStar, hStd⟩ := Optimization.exists_isStdKKT_of_isMinOn_of_hasStdSlater
    hDomNhds (P.convexOn_cost θ hθ) (P.convexOn_ineq θ hθ) hCostDiff hIneqDiff
    ((P.hasSlaterAt_iff_hasStdSlater θ).1 hSlater)
    ((P.isFeasibleAt_iff_isStdConvexFeasible θ xStar).1 hOpt.isFeasibleAt)
    (P.feasibleSetAt_eq_stdConvexFeasibleSet θ ▸ hOpt.isMinOn)
  exact ⟨WithLp.toLp 2 lam, νStar,
    (P.isKKTAt_iff_isStdKKT θ xStar (WithLp.toLp 2 lam) νStar).2 hStd⟩

/-- **Parametric KKT necessity under Slater's condition** (`IsOpen (P.domainSlice θ)` form). -/
theorem exists_isKKTAt_of_isOpen_of_isOptimalAt {xStar : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ P.paramDom) (hOpen : IsOpen (P.domainSlice θ))
    (hCostDiff : DifferentiableAt ℝ (fun x ↦ P.cost x θ) xStar)
    (hIneqDiff : ∀ i : Fin m, DifferentiableAt ℝ (fun x ↦ P.ineq i x θ) xStar)
    (hSlater : P.HasSlaterAt θ) (hOpt : P.IsOptimalAt θ xStar) :
    ∃ (lamStar : EuclideanSpace ℝ (Fin m)) (νStar : EuclideanSpace ℝ (Fin p)),
      P.IsKKTAt θ xStar lamStar νStar :=
  exists_isKKTAt_of_isOptimalAt hθ (hOpen.mem_nhds hOpt.mem_domainSlice) hCostDiff hIneqDiff
    hSlater hOpt

/-- **Parametric KKT optimality equivalence** (`P.domainSlice θ ∈ 𝓝 xStar` form). -/
theorem isOptimalAt_iff_exists_isKKTAt_of_mem_nhds {xStar : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ P.paramDom) (hDomNhds : P.domainSlice θ ∈ 𝓝 xStar)
    (hCostDiff : DifferentiableAt ℝ (fun x ↦ P.cost x θ) xStar)
    (hIneqDiff : ∀ i : Fin m, DifferentiableAt ℝ (fun x ↦ P.ineq i x θ) xStar)
    (hSlater : P.HasSlaterAt θ) :
    P.IsOptimalAt θ xStar ↔
      ∃ (lamStar : EuclideanSpace ℝ (Fin m)) (νStar : EuclideanSpace ℝ (Fin p)),
        P.IsKKTAt θ xStar lamStar νStar :=
  ⟨exists_isKKTAt_of_isOptimalAt hθ hDomNhds hCostDiff hIneqDiff hSlater,
   fun ⟨_, _, hkkt⟩ ↦ hkkt.isOptimalAt hθ hCostDiff hIneqDiff⟩

/-- **Section 2 Headline Parametric KKT Optimality Equivalence** (`Preprint.tex`, lines 245–257):
for $\theta \in \mathcal{D}_\theta$ with open domain slice $\mathcal{D}(\theta)$, differentiability
at $x^*$, and Slater's condition at $\theta$, $x^*$ is globally optimal at $\theta$ if and only if
there exist multipliers $\lambda^* \in \mathbb{R}^m$ and $\nu^* \in \mathbb{R}^p$ satisfying
`P.IsKKTAt θ xStar lamStar νStar`. -/
theorem isOptimalAt_iff_exists_isKKTAt {xStar : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ P.paramDom)
    (hOpen : IsOpen (P.domainSlice θ)) (hCostDiff : DifferentiableAt ℝ (fun x ↦ P.cost x θ) xStar)
    (hIneqDiff : ∀ i : Fin m, DifferentiableAt ℝ (fun x ↦ P.ineq i x θ) xStar)
    (hSlater : P.HasSlaterAt θ) :
    P.IsOptimalAt θ xStar ↔
      ∃ (lamStar : EuclideanSpace ℝ (Fin m)) (νStar : EuclideanSpace ℝ (Fin p)),
        P.IsKKTAt θ xStar lamStar νStar :=
  ⟨exists_isKKTAt_of_isOpen_of_isOptimalAt hθ hOpen hCostDiff hIneqDiff hSlater,
   fun ⟨_, _, hkkt⟩ ↦ hkkt.isOptimalAt hθ hCostDiff hIneqDiff⟩

/-- Global-domain (`ofUniv`) specialization of `isOptimalAt_iff_exists_isKKTAt`. -/
theorem isOptimalAt_ofUniv_iff_exists_isKKTAt {paramDom : Set (EuclideanSpace ℝ (Fin k))}
    {cost : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {ineq : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → ℝ}
    {eqMat : EuclideanSpace ℝ (Fin k) → Matrix (Fin p) (Fin n) ℝ}
    {eqVec : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin p)}
    {hCost : ∀ θ ∈ paramDom, ConvexOn ℝ Set.univ (fun x ↦ cost x θ)}
    {hIneq : ∀ θ ∈ paramDom, ∀ i : Fin m, ConvexOn ℝ Set.univ (fun x ↦ ineq i x θ)}
    {xStar : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ paramDom)
    (hCostDiff : DifferentiableAt ℝ (fun x ↦ cost x θ) xStar)
    (hIneqDiff : ∀ i : Fin m, DifferentiableAt ℝ (fun x ↦ ineq i x θ) xStar)
    (hSlater : (ofUniv paramDom cost ineq eqMat eqVec hCost hIneq).HasSlaterAt θ) :
    (ofUniv paramDom cost ineq eqMat eqVec hCost hIneq).IsOptimalAt θ xStar ↔
      ∃ (lamStar : EuclideanSpace ℝ (Fin m)) (νStar : EuclideanSpace ℝ (Fin p)),
        (ofUniv paramDom cost ineq eqMat eqVec hCost hIneq).IsKKTAt θ xStar lamStar νStar :=
  isOptimalAt_iff_exists_isKKTAt hθ (isOpen_domainSlice_ofUniv θ) hCostDiff hIneqDiff hSlater

/-- Strict suboptimality of every distinct feasible point under strict convexity of the cost slice
`x ↦ P.cost x θ` on `P.domainSlice θ`. -/
theorem lt_of_ne_of_isOptimalAt_of_strictConvexOn {xStar y : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ P.paramDom) (hStrict : StrictConvexOn ℝ (P.domainSlice θ) (fun x ↦ P.cost x θ))
    (hOpt : P.IsOptimalAt θ xStar) (hy : P.IsFeasibleAt θ y) (hne : y ≠ xStar) :
    P.cost xStar θ < P.cost y θ :=
  Optimization.lt_of_ne_stdConvexFeasibleSet_of_strictConvexOn hStrict (P.convexOn_ineq θ hθ)
    ((P.isFeasibleAt_iff_isStdConvexFeasible θ xStar).1 hOpt.isFeasibleAt)
    (P.feasibleSetAt_eq_stdConvexFeasibleSet θ ▸ hOpt.isMinOn)
    (P.feasibleSetAt_eq_stdConvexFeasibleSet θ ▸ hy.mem_feasibleSetAt) hne

/-- Uniqueness of the optimal primal solution at $\theta \in \mathcal{D}_\theta$ under strict
convexity of `x ↦ P.cost x θ` on `P.domainSlice θ`. -/
theorem eq_of_isOptimalAt_of_strictConvexOn {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ P.paramDom) (hStrict : StrictConvexOn ℝ (P.domainSlice θ) (fun x ↦ P.cost x θ))
    (hOpt₁ : P.IsOptimalAt θ x₁) (hOpt₂ : P.IsOptimalAt θ x₂) : x₁ = x₂ := by
  by_contra hne
  exact (lt_of_ne_of_isOptimalAt_of_strictConvexOn hθ hStrict hOpt₁ hOpt₂.isFeasibleAt
    (Ne.symm hne)).not_ge (hOpt₂.cost_le hOpt₁.isFeasibleAt)

/-- Any optimal primal solution at $\theta$ coincides with a KKT primal point $x^*$ under strict
convexity of `x ↦ P.cost x θ` on `P.domainSlice θ`. -/
theorem IsKKTAt.eq_of_isOptimalAt_of_strictConvexOn {xStar y : EuclideanSpace ℝ (Fin n)}
    {lamStar : EuclideanSpace ℝ (Fin m)} {νStar : EuclideanSpace ℝ (Fin p)}
    (hkkt : P.IsKKTAt θ xStar lamStar νStar) (hθ : θ ∈ P.paramDom)
    (hStrict : StrictConvexOn ℝ (P.domainSlice θ) (fun x ↦ P.cost x θ))
    (hCostDiff : DifferentiableAt ℝ (fun x ↦ P.cost x θ) xStar)
    (hIneqDiff : ∀ i : Fin m, DifferentiableAt ℝ (fun x ↦ P.ineq i x θ) xStar)
    (hOpt : P.IsOptimalAt θ y) : y = xStar :=
  P.eq_of_isOptimalAt_of_strictConvexOn hθ hStrict hOpt (hkkt.isOptimalAt hθ hCostDiff hIneqDiff)
end OptimalityTheorems

end ParametricConvexProgram

/-! ### 4. Non-Degenerate Parametric Nonlinear Convex Witness (`n = 2, k = 2, m = 1, p = 1`) -/

section ParametricWitness

private lemma convex_combo_sq_sub {a b u v : ℝ} (hab : a + b = 1) :
    a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq; ring

private lemma norm_sq_fin2_eq (z : EuclideanSpace ℝ (Fin 2)) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity),
    Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

/-- Strict convexity of $x \mapsto \frac{1}{2}\|x - \theta\|_2^2$ on `EuclideanSpace ℝ (Fin 2)`. -/
theorem strictConvexOn_half_norm_sub_sq (θ : EuclideanSpace ℝ (Fin 2)) :
    StrictConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖x - θ‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ hne a b ha hb hab ↦ ?_⟩
  have hdiff_pos : 0 < (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
    by_contra! hle
    have h0 : x 0 = y 0 := by nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
    have h1 : x 1 = y 1 := by nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
    exact hne (by ext i; fin_cases i <;> assumption)
  dsimp only; rw [norm_sq_fin2_eq, norm_sq_fin2_eq, norm_sq_fin2_eq]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [show a * x 0 + b * y 0 - θ 0 = a * (x 0 - θ 0) + b * (y 0 - θ 0) by
        linear_combination θ 0 * hab,
      show a * x 1 + b * y 1 - θ 1 = a * (x 1 - θ 1) + b * (y 1 - θ 1) by
        linear_combination θ 1 * hab]
  have hid₀ := convex_combo_sq_sub (u := x 0 - θ 0) (v := y 0 - θ 0) hab
  have hid₁ := convex_combo_sq_sub (u := x 1 - θ 1) (v := y 1 - θ 1) hab
  rw [show (x 0 - θ 0 - (y 0 - θ 0)) ^ 2 = (x 0 - y 0) ^ 2 by ring] at hid₀
  rw [show (x 1 - θ 1 - (y 1 - θ 1)) ^ 2 = (x 1 - y 1) ^ 2 by ring] at hid₁
  nlinarith [mul_pos (mul_pos ha hb) hdiff_pos]

/-- Convexity of $x \mapsto x_0^2 + x_1^2 - 1$ on `EuclideanSpace ℝ (Fin 2)`. -/
theorem convexOn_unit_disk_fin2 :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2 + x 1 ^ 2 - 1) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hid₀ := convex_combo_sq_sub (u := x 0) (v := y 0) hab
  have hid₁ := convex_combo_sq_sub (u := x 1) (v := y 1) hab
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x 0 - y 0)),
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x 1 - y 1))]

private lemma hasGradientAt_sub_sq_coord_fin2 (j : Fin 2) (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y j - c) ^ 2)
      ((2 * (x j - c)) • EuclideanSpace.single j (1 : ℝ)) x := by
  let ej : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single j (1 : ℝ)
  have hcoord : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y j)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) ej) x := by
    rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ y j) =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) ej by
          ext y; simp [ej, PiLp.inner_apply]]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) ej).hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  convert (hcoord.sub_const c).pow 2 using 1; ext v; simp [ej, pow_one, mul_assoc]

private lemma hasGradientAt_half_norm_sub_sq (θ x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y - θ‖ ^ 2) (x - θ) x := by
  have hfeq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y - θ‖ ^ 2) =
      fun y ↦ (1 / 2 : ℝ) * ((y 0 - θ 0) ^ 2 + (y 1 - θ 1) ^ 2) := by
    ext y; rw [norm_sq_fin2_eq]; rfl
  have hsum : (2 * (x 0 - θ 0)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (2 * (x 1 - θ 1)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = (2 : ℝ) • (x - θ) := by
    ext j; fin_cases j <;> simp
  rw [hfeq, hasGradientAt_iff_hasFDerivAt]
  have hbase := (hasGradientAt_sub_sq_coord_fin2 0 (θ 0) x).hasFDerivAt.fun_add
    (hasGradientAt_sub_sq_coord_fin2 1 (θ 1) x).hasFDerivAt
  rw [← map_add, hsum] at hbase
  convert hbase.const_mul (1 / 2 : ℝ) using 1; ext v; simp

private lemma hasGradientAt_unit_disk_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 + y 1 ^ 2 - 1) ((2 : ℝ) • x) x := by
  have hsum : (2 * (x 0 - 0)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (2 * (x 1 - 0)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = (2 : ℝ) • x := by
    ext j; fin_cases j <;> simp
  rw [hasGradientAt_iff_hasFDerivAt]
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2)
      (InnerProductSpace.toDual ℝ _ ((2 * (x 0 - 0)) • EuclideanSpace.single 0 (1 : ℝ))) x := by
    simpa only [sub_zero] using (hasGradientAt_sub_sq_coord_fin2 0 0 x).hasFDerivAt
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 ^ 2)
      (InnerProductSpace.toDual ℝ _ ((2 * (x 1 - 0)) • EuclideanSpace.single 1 (1 : ℝ))) x := by
    simpa only [sub_zero] using (hasGradientAt_sub_sq_coord_fin2 1 0 x).hasFDerivAt
  have hadd := (h0.fun_add h1).sub_const 1
  rwa [← map_add, hsum] at hadd

/-- Concrete non-degenerate parametric nonlinear convex optimization program (`n = 2, k = 2,
m = 1, p = 1`) minimizing $f(x, \theta) = \frac{1}{2}\|x - \theta\|_2^2$ subject to $x_0^2 + x_1^2
- 1 \le 0$ and $x_0 - x_1 = 0$ over $\mathcal{D}_\theta = \mathbb{R}^2$. -/
noncomputable def coupledParametricWitness : ParametricConvexProgram 2 2 1 1 :=
  ParametricConvexProgram.ofUniv Set.univ (fun x θ ↦ (1 / 2 : ℝ) * ‖x - θ‖ ^ 2)
    (fun _ x _ ↦ x 0 ^ 2 + x 1 ^ 2 - 1) (fun _ ↦ Matrix.of ![![1, -1]]) (fun _ ↦ 0)
    (fun θ _ ↦ (strictConvexOn_half_norm_sub_sq θ).convexOn) (fun _ _ _ ↦ convexOn_unit_disk_fin2)

/-- Explicit parameter-dependent optimal inequality multiplier $\lambda^*(\theta) \in \mathbb{R}^1$
for `coupledParametricWitness`:
$\lambda_0^*(\theta) = \max\bigl(0, \frac{|\theta_0 + \theta_1| - \sqrt{2}}{2\sqrt{2}}\bigr)$. -/
noncomputable def coupledWitnessDualIneq (θ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ max 0 ((|θ 0 + θ 1| - Real.sqrt 2) / (2 * Real.sqrt 2))

theorem coupledWitnessDualIneq_def (θ : EuclideanSpace ℝ (Fin 2)) :
    coupledWitnessDualIneq θ =
      WithLp.toLp 2 fun _ ↦ max 0 ((|θ 0 + θ 1| - Real.sqrt 2) / (2 * Real.sqrt 2)) := rfl
@[simp, grind =] theorem coupledWitnessDualIneq_apply (θ : EuclideanSpace ℝ (Fin 2)) (i : Fin 1) :
    coupledWitnessDualIneq θ i = max 0 ((|θ 0 + θ 1| - Real.sqrt 2) / (2 * Real.sqrt 2)) := rfl

/-- Explicit parameter-dependent optimal primal solution $x^*(\theta) = (t(\theta), t(\theta))$ for
`coupledParametricWitness`, where $t(\theta) = (\theta_0 + \theta_1)/(2(1 + 2\lambda_0^*))$. -/
noncomputable def coupledWitnessPrimal (θ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let t := (θ 0 + θ 1) / (2 * (1 + 2 * coupledWitnessDualIneq θ 0))
  WithLp.toLp 2 ![t, t]

theorem coupledWitnessPrimal_def (θ : EuclideanSpace ℝ (Fin 2)) :
    coupledWitnessPrimal θ =
      WithLp.toLp 2 ![(θ 0 + θ 1) / (2 * (1 + 2 * coupledWitnessDualIneq θ 0)),
        (θ 0 + θ 1) / (2 * (1 + 2 * coupledWitnessDualIneq θ 0))] := rfl

/-- Explicit parameter-dependent optimal equality multiplier $\nu_0^*(\theta) =
\frac{\theta_0 - \theta_1}{2}$ for `coupledParametricWitness`. -/
noncomputable def coupledWitnessDualEq (θ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ (θ 0 - θ 1) / 2

theorem coupledWitnessDualEq_def (θ : EuclideanSpace ℝ (Fin 2)) :
    coupledWitnessDualEq θ = WithLp.toLp 2 fun _ ↦ (θ 0 - θ 1) / 2 := rfl
@[simp, grind =] theorem coupledWitnessDualEq_apply (θ : EuclideanSpace ℝ (Fin 2)) (i : Fin 1) :
    coupledWitnessDualEq θ i = (θ 0 - θ 1) / 2 := rfl

/-- Every parameter $\theta \in \mathbb{R}^2$ belongs to `coupledParametricWitness.paramDom`. -/
theorem mem_paramDom_coupledParametricWitness (θ : EuclideanSpace ℝ (Fin 2)) :
    θ ∈ coupledParametricWitness.paramDom := Set.mem_univ θ

/-- Every primal domain slice of `coupledParametricWitness` is open in $\mathbb{R}^2$. -/
theorem isOpen_domainSlice_coupledParametricWitness (θ : EuclideanSpace ℝ (Fin 2)) :
    IsOpen (coupledParametricWitness.domainSlice θ) := by simp [coupledParametricWitness]

/-- Every cost slice of `coupledParametricWitness` is strictly convex on its domain slice. -/
theorem strictConvexOn_cost_coupledParametricWitness (θ : EuclideanSpace ℝ (Fin 2)) :
    StrictConvexOn ℝ (coupledParametricWitness.domainSlice θ)
      (fun x ↦ coupledParametricWitness.cost x θ) := by
  simpa [coupledParametricWitness] using strictConvexOn_half_norm_sub_sq θ

/-- Differentiability of `x ↦ coupledParametricWitness.cost x θ` at every $x \in \mathbb{R}^2$. -/
theorem differentiableAt_cost_coupledParametricWitness (θ x : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ (fun z ↦ coupledParametricWitness.cost z θ) x :=
  (hasGradientAt_half_norm_sub_sq θ x).hasFDerivAt.differentiableAt

/-- Differentiability of `x ↦ coupledParametricWitness.ineq i x θ` at every $x \in \mathbb{R}^2$. -/
theorem differentiableAt_ineq_coupledParametricWitness (θ : EuclideanSpace ℝ (Fin 2))
    (i : Fin 1) (x : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ (fun z ↦ coupledParametricWitness.ineq i z θ) x :=
  (hasGradientAt_unit_disk_fin2 x).hasFDerivAt.differentiableAt

/-- Slater's condition holds for `coupledParametricWitness` at every $\theta \in \mathbb{R}^2$,
witnessed explicitly by the origin $x = (0, 0)$. -/
theorem hasSlaterAt_coupledParametricWitness (θ : EuclideanSpace ℝ (Fin 2)) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ coupledParametricWitness.domainSlice θ ∧
      (∀ i : Fin 1, coupledParametricWitness.ineq i 0 θ < 0) ∧
      Matrix.toEuclideanLin (coupledParametricWitness.eqMat θ) 0 -
        coupledParametricWitness.eqVec θ = 0 ∧
      coupledParametricWitness.HasSlaterAt θ := by
  have hDom : (0 : EuclideanSpace ℝ (Fin 2)) ∈ coupledParametricWitness.domainSlice θ := by
    simp [coupledParametricWitness]
  have hIneq : ∀ i : Fin 1, coupledParametricWitness.ineq i 0 θ < 0 := fun _ ↦ by
    norm_num [coupledParametricWitness]
  have hEq : Matrix.toEuclideanLin (coupledParametricWitness.eqMat θ) 0 -
      coupledParametricWitness.eqVec θ = 0 := by simp [coupledParametricWitness]
  exact ⟨hDom, hIneq, hEq, ⟨0, hDom, hIneq, hEq⟩⟩

/-- For every parameter $\theta \in \mathbb{R}^2$, the explicit primal-dual triple
`(coupledWitnessPrimal θ, coupledWitnessDualIneq θ, coupledWitnessDualEq θ)` satisfies the full
parametric KKT system `coupledParametricWitness.IsKKTAt`. -/
theorem isKKTAt_coupledParametricWitness (θ : EuclideanSpace ℝ (Fin 2)) :
    coupledParametricWitness.IsKKTAt θ (coupledWitnessPrimal θ)
      (coupledWitnessDualIneq θ) (coupledWitnessDualEq θ) := by
  set lam0 : ℝ := coupledWitnessDualIneq θ 0
  set denom : ℝ := 2 * (1 + 2 * lam0)
  set t : ℝ := (θ 0 + θ 1) / denom
  have hlam0_nonneg : 0 ≤ lam0 := le_max_left 0 _
  have ht_mul : (1 + 2 * lam0) * t = (θ 0 + θ 1) / 2 := by
    have h12 : 1 + 2 * lam0 ≠ 0 := by positivity
    calc (1 + 2 * lam0) * ((θ 0 + θ 1) / (2 * (1 + 2 * lam0)))
        = ((1 + 2 * lam0) * (θ 0 + θ 1)) / ((1 + 2 * lam0) * 2) := by
          rw [mul_div_assoc, mul_comm 2 (1 + 2 * lam0)]
      _ = (θ 0 + θ 1) / 2 := mul_div_mul_left (θ 0 + θ 1) 2 h12
  have hx0 : coupledWitnessPrimal θ 0 = t := rfl
  have hx1 : coupledWitnessPrimal θ 1 = t := rfl
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 zero_lt_two
  have hineq_compl : 2 * t ^ 2 - 1 ≤ 0 ∧ lam0 * (2 * t ^ 2 - 1) = 0 := by
    by_cases hle : (|θ 0 + θ 1| - Real.sqrt 2) / (2 * Real.sqrt 2) ≤ 0
    · have hlam_zero : lam0 = 0 := max_eq_left hle
      have habs_le : |θ 0 + θ 1| ≤ Real.sqrt 2 := by
        by_contra! hpos; exact (div_pos (by linarith) (by positivity)).not_ge hle
      have hsq_le : (θ 0 + θ 1) ^ 2 ≤ 2 := by
        calc (θ 0 + θ 1) ^ 2 = |θ 0 + θ 1| ^ 2 := (sq_abs _).symm
          _ ≤ (Real.sqrt 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs_le 2
          _ = 2 := Real.sq_sqrt zero_le_two
      have ht_simp : t = (θ 0 + θ 1) / 2 := by simp [t, denom, hlam_zero]
      exact ⟨by rw [ht_simp]; nlinarith, by rw [hlam_zero, zero_mul]⟩
    · push Not at hle
      have hlam_eq : lam0 = (|θ 0 + θ 1| - Real.sqrt 2) / (2 * Real.sqrt 2) := max_eq_right hle.le
      have habs_pos : 0 < |θ 0 + θ 1| := lt_trans hsqrt2_pos <| by
        by_contra! hle'
        exact hle.not_ge (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
      have hdenom_eq : denom = Real.sqrt 2 * |θ 0 + θ 1| := by
        apply mul_right_cancel₀ hsqrt2_pos.ne'
        have h2s : (2 : ℝ) * Real.sqrt 2 ≠ 0 := by positivity
        have hmul := div_mul_cancel₀ (|θ 0 + θ 1| - Real.sqrt 2) h2s
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
        have hd : denom = 2 * (1 + 2 * lam0) := rfl
        rw [hd, hlam_eq]; linear_combination 2 * hmul - |θ 0 + θ 1| * hsq2
      have hsq_denom : denom ^ 2 = 2 * (θ 0 + θ 1) ^ 2 := by
        rw [hdenom_eq, mul_pow, Real.sq_sqrt zero_le_two, sq_abs]
      have hsq_ne : (θ 0 + θ 1) ^ 2 ≠ 0 := pow_ne_zero 2 (abs_pos.1 habs_pos)
      have h2t2 : 2 * t ^ 2 - 1 = 0 := by
        have hdiv : 2 * t ^ 2 - 1 = (2 * (θ 0 + θ 1) ^ 2) / denom ^ 2 - 1 := by
          rw [div_pow, mul_div_assoc]
        rw [hdiv, hsq_denom, div_self (mul_ne_zero two_ne_zero hsq_ne), sub_self]
      exact ⟨h2t2.le, by rw [h2t2, mul_zero]⟩
  refine ⟨by simp [coupledParametricWitness], ?_, ?_, fun _ ↦ hlam0_nonneg, ?_, ?_⟩
  · ext j; fin_cases j
    simp [coupledParametricWitness, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      dotProduct, Fin.sum_univ_two, hx0, hx1]
  · intro i; fin_cases i
    change coupledWitnessPrimal θ 0 ^ 2 + coupledWitnessPrimal θ 1 ^ 2 - 1 ≤ 0
    rw [hx0, hx1, ← two_mul]; exact hineq_compl.1
  · intro i; fin_cases i
    change lam0 * (coupledWitnessPrimal θ 0 ^ 2 + coupledWitnessPrimal θ 1 ^ 2 - 1) = 0
    rw [hx0, hx1, ← two_mul]; exact hineq_compl.2
  · have hgrad_f : gradient (fun x ↦ coupledParametricWitness.cost x θ)
        (coupledWitnessPrimal θ) = coupledWitnessPrimal θ - θ :=
      (hasGradientAt_half_norm_sub_sq θ (coupledWitnessPrimal θ)).gradient
    have hgrad_g : gradient (fun x ↦ coupledParametricWitness.ineq 0 x θ)
        (coupledWitnessPrimal θ) = (2 : ℝ) • coupledWitnessPrimal θ :=
      (hasGradientAt_unit_disk_fin2 (coupledWitnessPrimal θ)).gradient
    rw [hgrad_f, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hgrad_g]
    ext j; fin_cases j <;> simp only [coupledParametricWitness,
      ParametricConvexProgram.ofUniv_eqMat, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, PiLp.zero_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_one, Matrix.transpose_apply, Matrix.of_apply, Fin.isValue,
      Matrix.cons_val_zero, coupledWitnessDualEq_apply]
    · change (t - θ 0) + lam0 * (2 * t) + 1 * ((θ 0 - θ 1) / 2) = 0; linarith [ht_mul]
    · change (t - θ 1) + lam0 * (2 * t) + (-1) * ((θ 0 - θ 1) / 2) = 0; linarith [ht_mul]

/-- For every parameter $\theta \in \mathbb{R}^2$, `coupledWitnessPrimal θ` is globally optimal for
`coupledParametricWitness`, and by strict convexity it is the unique optimal primal point. -/
theorem isOptimalAt_coupledParametricWitness (θ : EuclideanSpace ℝ (Fin 2)) :
    coupledParametricWitness.IsOptimalAt θ (coupledWitnessPrimal θ) ∧
      ∀ y : EuclideanSpace ℝ (Fin 2),
        coupledParametricWitness.IsOptimalAt θ y ↔ y = coupledWitnessPrimal θ := by
  have hOpt : coupledParametricWitness.IsOptimalAt θ (coupledWitnessPrimal θ) :=
    (isKKTAt_coupledParametricWitness θ).isOptimalAt (mem_paramDom_coupledParametricWitness θ)
      (differentiableAt_cost_coupledParametricWitness θ (coupledWitnessPrimal θ))
      (fun i ↦ differentiableAt_ineq_coupledParametricWitness θ i (coupledWitnessPrimal θ))
  refine ⟨hOpt, fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ hOpt⟩⟩
  exact coupledParametricWitness.eq_of_isOptimalAt_of_strictConvexOn
    (mem_paramDom_coupledParametricWitness θ) (strictConvexOn_cost_coupledParametricWitness θ)
    hy hOpt

/-- Joint intended-domain witness theorem for `coupledParametricWitness`: at $\theta = (2, 1)$ the
nonlinear disk constraint is active with both $\lambda_0^*(\theta) > 0$ and $\nu_0^*(\theta) \ne 0$,
whereas at $\theta = (1/2, 0)$ it is strictly inactive with $\lambda_0^*(\theta) = 0$ and
$\nu_0^*(\theta) \ne 0$. -/
theorem coupledParametricWitness_active_and_inactive_regimes :
    let θAct : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    let θInact : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
    0 < coupledWitnessDualIneq θAct 0 ∧ coupledWitnessDualEq θAct 0 ≠ 0 ∧
      coupledParametricWitness.ineq 0 (coupledWitnessPrimal θAct) θAct = 0 ∧
      coupledWitnessDualIneq θInact 0 = 0 ∧ coupledWitnessDualEq θInact 0 ≠ 0 ∧
      coupledParametricWitness.ineq 0 (coupledWitnessPrimal θInact) θInact < 0 := by
  intro θAct θInact
  have hsqrt2_lt_3 : Real.sqrt 2 < 3 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hhalf_lt_sqrt2 : (1 / 2 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hAct_sum : |θAct 0 + θAct 1| = 3 := by change |(2 : ℝ) + 1| = 3; norm_num
  have hInact_sum : |θInact 0 + θInact 1| = 1 / 2 := by change |(1 / 2 : ℝ) + 0| = 1 / 2; norm_num
  have hAct_lam_pos : 0 < coupledWitnessDualIneq θAct 0 := by
    rw [coupledWitnessDualIneq_apply, hAct_sum]
    exact lt_max_of_lt_right (div_pos (by linarith) (by positivity))
  have hAct_nu_ne : coupledWitnessDualEq θAct 0 ≠ 0 := by
    rw [coupledWitnessDualEq_apply]; change ((2 : ℝ) - 1) / 2 ≠ 0; norm_num
  have hAct_active : coupledParametricWitness.ineq 0 (coupledWitnessPrimal θAct) θAct = 0 :=
    (mul_eq_zero.1 ((isKKTAt_coupledParametricWitness θAct).compl_slackness 0)).resolve_left
      hAct_lam_pos.ne'
  have hInact_lam_zero : coupledWitnessDualIneq θInact 0 = 0 := by
    rw [coupledWitnessDualIneq_apply, hInact_sum]
    exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have hInact_nu_ne : coupledWitnessDualEq θInact 0 ≠ 0 := by
    rw [coupledWitnessDualEq_apply]; change ((1 / 2 : ℝ) - 0) / 2 ≠ 0; norm_num
  have hInact_strict :
      coupledParametricWitness.ineq 0 (coupledWitnessPrimal θInact) θInact < 0 := by
    change coupledWitnessPrimal θInact 0 ^ 2 + coupledWitnessPrimal θInact 1 ^ 2 - 1 < 0
    have ht0 : coupledWitnessPrimal θInact 0 = 1 / 4 := by
      change (θInact 0 + θInact 1) / (2 * (1 + 2 * coupledWitnessDualIneq θInact 0)) = 1 / 4
      rw [hInact_lam_zero]; change ((1 / 2 : ℝ) + 0) / (2 * (1 + 2 * 0)) = 1 / 4; norm_num
    rw [ht0, show coupledWitnessPrimal θInact 1 = 1 / 4 from ht0]; norm_num
  exact ⟨hAct_lam_pos, hAct_nu_ne, hAct_active, hInact_lam_zero, hInact_nu_ne, hInact_strict⟩

end ParametricWitness

end Papers.arxiv_2409_09087
