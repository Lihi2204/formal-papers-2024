module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sang Bin Moon, Jong Gwang Kim, Ashish
   Chandra, Christopher Brinton, Abolfazl Hashemi, "Beyond Convexity: Proximal-Perturbed
   Lagrangian Methods for Efficient Functional Constrained Optimization", arXiv:2406.17107,
   https://arxiv.org/abs/2406.17107. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
public import PaperLib.Optimization.VariationalAnalysis.NormalCone
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Core Definitions for Proximal-Perturbed Lagrangian Methods (`arXiv:2406.17107`)

Formalization of the functional constrained optimization problem (`eq:op`), KKT and `ε`-KKT
optimality conditions (`def_kkt`, `def_epsilon-kkt`), standing assumptions (Assumptions 1–6),
the Proximal-Perturbed Lagrangian (`eq:ppl`), the Proximal-Perturbed Augmented Lagrangian
(`eq:ppal`), and the PLADA (`alg:plada`) and PPALA (`alg:ppala`) primal-dual algorithms from
Moon–Kim–Chandra–Brinton–Hashemi (*Beyond Convexity: Proximal-Perturbed Lagrangian Methods
for Efficient Functional Constrained Optimization*, `arXiv:2406.17107`, 2025-10-28).

## Main declarations

- `Papers.arxiv_2406_17107.FuncConstrainedProb`: Problem `(f, g, r)` on `ℝⁿ → ℝ` / `ℝᵐ`.
- `Papers.arxiv_2406_17107.nonnegOrthant`, `Papers.arxiv_2406_17107.effDom`,
  `Papers.arxiv_2406_17107.posPartVec`: Orthant `ℝᵐ_+`, effective domain `dom(r)`, `[v]^+`.
- `Papers.arxiv_2406_17107.IsKKTPoint`, `Papers.arxiv_2406_17107.IsEpsKKTSolution`:
  Smooth and nonsmooth (limiting-subdifferential) KKT and `ε`-KKT points (`def_kkt`,
  `def_epsilon-kkt`), plus bridges to `Optimization.NonlinearProgram.IsKKTPoint`.
- `Papers.arxiv_2406_17107.HasKKTAssumption`, `HasLipschitzGradF`, `HasLipschitzGradG`,
  `HasBoundedDom`, `HasBoundedMultipliers`, `HasBoundedSubgradG`: Assumptions 1–6.
- `Papers.arxiv_2406_17107.pplLagrangian`, `reducedPplLagrangian`, `ppalLagrangian`,
  `ppalSmooth`, `reducedPpalLagrangian`: P-Lagrangian (`eq:ppl`), PPAL (`eq:ppal`), and reduced
  forms.
- `Papers.arxiv_2406_17107.PLADAParams`, `AlgoState`, `IsPLADATrajectory`,
  `IsPLADATrajectoryLit`, `pladaNu`, `pladaUProjGrad`: PLADA iterates under both `(eq:mu_update)`
  L258 (`σ_k / ρ` step) and Algorithm 1 L230 literal (`σ_k` step), plus auxiliary multiplier
  `ν_k` and projected-gradient slack residual.
- `Papers.arxiv_2406_17107.PPALAParams`, `ppalaStep`, `ppalaSeq`, `IsPPALATrajectory`,
  `ppalaNu`, `ppalaDelta`: PPALA iterates (`alg:ppala`) and auxiliary multiplier `ν_k`
  (`eq:nu_ppala`).

## Source correspondence

- `arxiv.tex:48-53` (`eq:op`): `FuncConstrainedProb`, `FuncConstrainedProb.IsFeasible`.
- `arxiv.tex:112-120` (`def_kkt`): `IsSmoothKKTPoint`, `IsKKTPoint`,
  `isSmoothKKTPoint_zero_iff_nonlinearProgram`.
- `arxiv.tex:124-133` (`def_epsilon-kkt`): `IsEpsKKTSolution`, `IsSmoothEpsKKTSolution`.
- `arxiv.tex:137-179` (`assumption_kkt`..`assumption_bounded_subgradient`):
  `HasKKTAssumption`, `HasLipschitzGradF`, `HasLipschitzGradG`, `HasBoundedDom`,
  `HasBoundedMultipliers`, `HasBoundedSubgradG`.
- `arxiv.tex:196-214` (`eq:ppl`, `eq:reduced_ppl`, `eq:opt_lambda`):
  `pplLagrangian`, `reducedPplLagrangian`, `optZ`, `optLambda`.
- `arxiv.tex:218-275`, `348-355` (`alg:plada`, `eq:nu`):
  `PLADAParams`, `AlgoState`, `IsPLADATrajectory`, `IsPLADATrajectoryLit`, `pladaNu`.
- `arxiv.tex:391-468`, `535-548` (`eq:ppal`, `eq:reduced_ppal`, `alg:ppala`, `eq:nu_ppala`):
  `ppalLagrangian`, `ppalSmooth`, `reducedPpalLagrangian`, `PPALAParams`, `ppalaStep`,
  `ppalaSeq`, `IsPPALATrajectory`, `ppalaNu`.

## Source notes

- Algorithm 1 (`arxiv.tex:230`) writes `m_{k+1} = m_k + σ_k (λ_k - m_k)`, whereas
  `eq:mu_update` (`arxiv.tex:258`) writes `m_{k+1} = m_k + (σ_k / ρ)(λ_k - m_k)`.
  Both recurrences are formalized (`IsPLADATrajectory` for L258 and `IsPLADATrajectoryLit` for
  L230); both refute the main convergence theorems when `ρ = 1` and `σ_0 ≥ 1`, where they
  coincide.
-/

public section

open Filter Set
open scoped Topology BigOperators InnerProductSpace Gradient

namespace Papers.arxiv_2406_17107

/-! ### 1. Basic Vector Spaces, Orthants, and Projections -/

section BasicGeom

/-- The nonnegative orthant `ℝᵐ_+ := {u : EuclideanSpace ℝ (Fin m) | ∀ j, 0 ≤ u j}`. -/
def nonnegOrthant (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {u | ∀ j : Fin m, 0 ≤ u j}

/-- Definitional unfolding of `nonnegOrthant`. -/
theorem nonnegOrthant_def (m : ℕ) :
    nonnegOrthant m = {u : EuclideanSpace ℝ (Fin m) | ∀ j : Fin m, 0 ≤ u j} := by
  rfl

/-- Membership characterization of `nonnegOrthant`. -/
@[simp, grind =]
theorem mem_nonnegOrthant_iff {m : ℕ} {u : EuclideanSpace ℝ (Fin m)} :
    u ∈ nonnegOrthant m ↔ ∀ j : Fin m, 0 ≤ u j :=
  Iff.rfl

/-- `nonnegOrthant m` equals the `Optimization.productSet` of `[0, ∞)` rays. -/
theorem nonnegOrthant_eq_productSet (m : ℕ) :
    nonnegOrthant m = Optimization.productSet (fun _ : Fin m ↦ Set.Ici (0 : ℝ)) := by
  ext u; simp [nonnegOrthant_def]

/-- `nonnegOrthant m` is nonempty (`0 ∈ nonnegOrthant m`). -/
theorem nonempty_nonnegOrthant (m : ℕ) : (nonnegOrthant m).Nonempty :=
  ⟨0, fun _ ↦ le_rfl⟩

/-- `nonnegOrthant m` is closed in `EuclideanSpace ℝ (Fin m)`. -/
theorem isClosed_nonnegOrthant (m : ℕ) : IsClosed (nonnegOrthant m) := by
  rw [nonnegOrthant_eq_productSet]
  exact Optimization.isClosed_productSet fun _ ↦ isClosed_Ici

/-- `nonnegOrthant m` is convex in `EuclideanSpace ℝ (Fin m)`. -/
theorem convex_nonnegOrthant (m : ℕ) : Convex ℝ (nonnegOrthant m) := by
  rw [nonnegOrthant_eq_productSet]
  exact Optimization.convex_productSet fun _ ↦ convex_Ici (0 : ℝ)

/-- Coordinatewise nonnegative-orthant projection `[v]^+ = max 0 v` in
`EuclideanSpace ℝ (Fin m)`. -/
noncomputable def posPartVec {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j ↦ max 0 (v j)

/-- Definitional unfolding of `posPartVec`. -/
theorem posPartVec_def {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    posPartVec v = WithLp.toLp 2 fun j ↦ max 0 (v j) := by
  rfl

/-- Coordinate evaluation of `posPartVec`. -/
@[simp, grind =]
theorem posPartVec_apply {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    posPartVec v j = max 0 (v j) := by
  rfl

/-- Every coordinate of `posPartVec v` is nonnegative. -/
theorem posPartVec_mem_nonnegOrthant {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    posPartVec v ∈ nonnegOrthant m :=
  fun _ ↦ le_max_left 0 _

/-- The metric projection onto `nonnegOrthant m` equals `posPartVec`. -/
@[simp, grind =]
theorem metricProj_nonnegOrthant_eq {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    Optimization.metricProj (nonnegOrthant m) v = posPartVec v := by
  symm
  rw [Optimization.eq_metricProj_iff (nonempty_nonnegOrthant m) (isClosed_nonnegOrthant m)
    (convex_nonnegOrthant m)]
  refine ⟨posPartVec_mem_nonnegOrthant v, fun y hy ↦ ?_⟩
  rw [PiLp.inner_apply]
  refine Finset.sum_nonpos fun j _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, posPartVec_apply, mul_comm]
  rcases le_total (v j) 0 with hv | hv
  · rw [max_eq_left hv, sub_zero, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg hv (hy j)
  · rw [max_eq_right hv, sub_self, zero_mul]

/-- The squared norm of `posPartVec v` equals `∑ j, (max 0 (v j)) ^ 2`. -/
theorem norm_posPartVec_sq {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    ‖posPartVec v‖ ^ 2 = ∑ j : Fin m, (max 0 (v j)) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [posPartVec_apply, Real.norm_eq_abs, sq_abs]

/-- Canonical finite-sum pairing `TauCeti.innerₗ` between `EuclideanSpace ℝ (Fin d)` and itself. -/
noncomputable abbrev innerPair (d : ℕ) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
  innerₗ (EuclideanSpace ℝ (Fin d))

end BasicGeom

/-! ### 2. Problem Formulation, Domains, Subdifferentials, and Proximal Operators -/

section ProblemDef

/-- Functional constrained optimization problem (`eq:op`):
`min_{x ∈ ℝⁿ} f(x) + r(x)  s.t.  g(x) ≤ 0`, where `r : ℝⁿ → EReal` is proper, closed,
and convex. -/
@[ext]
structure FuncConstrainedProb (n m : ℕ) where
  /-- Objective smooth part `f : ℝⁿ → ℝ`. -/
  f : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Functional constraint map `g : ℝⁿ → ℝᵐ`. -/
  g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)
  /-- Extended-real convex regularizer / indicator `r : ℝⁿ → EReal`. -/
  r : EuclideanSpace ℝ (Fin n) → EReal

/-- Effective domain `dom(r) = {x | r x < ⊤}` (`arxiv.tex:107`). -/
def effDom {n : ℕ} (r : EuclideanSpace ℝ (Fin n) → EReal) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | r x ≠ ⊤}

/-- Definitional unfolding of `effDom`. -/
theorem effDom_def {n : ℕ} (r : EuclideanSpace ℝ (Fin n) → EReal) :
    effDom r = {x | r x ≠ ⊤} := by
  rfl

/-- Membership characterization for `effDom`. -/
@[simp, grind =]
theorem mem_effDom_iff {n : ℕ} {r : EuclideanSpace ℝ (Fin n) → EReal}
    {x : EuclideanSpace ℝ (Fin n)} : x ∈ effDom r ↔ r x ≠ ⊤ :=
  Iff.rfl

/-- Well-posedness predicate for `r`: proper (`TauCeti.IsProper`), closed (`LowerSemicontinuous`),
and convex (`Convex ℝ {p | r p.1 ≤ p.2}`). -/
def IsProperClosedConvex {n : ℕ} (r : EuclideanSpace ℝ (Fin n) → EReal) : Prop :=
  TauCeti.IsProper r ∧ LowerSemicontinuous r ∧
    Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | r p.1 ≤ (p.2 : EReal)}

/-- Definitional unfolding of `IsProperClosedConvex`. -/
theorem isProperClosedConvex_def {n : ℕ} (r : EuclideanSpace ℝ (Fin n) → EReal) :
    IsProperClosedConvex r =
      (TauCeti.IsProper r ∧ LowerSemicontinuous r ∧
        Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | r p.1 ≤ (p.2 : EReal)}) := by
  rfl

/-- Characterization of `IsProperClosedConvex`. -/
@[simp, grind =]
theorem isProperClosedConvex_iff {n : ℕ} {r : EuclideanSpace ℝ (Fin n) → EReal} :
    IsProperClosedConvex r ↔
      TauCeti.IsProper r ∧ LowerSemicontinuous r ∧
        Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | r p.1 ≤ (p.2 : EReal)} :=
  Iff.rfl

/-- Feasibility of `x` for `P`: `x ∈ dom(r)` and `g_j(x) ≤ 0` for every `j`. -/
def FuncConstrainedProb.IsFeasible {n m : ℕ} (P : FuncConstrainedProb n m)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ effDom P.r ∧ ∀ j : Fin m, P.g x j ≤ 0

/-- Definitional unfolding of `FuncConstrainedProb.IsFeasible`. -/
theorem FuncConstrainedProb.isFeasible_def {n m : ℕ} (P : FuncConstrainedProb n m)
    (x : EuclideanSpace ℝ (Fin n)) :
    P.IsFeasible x = (x ∈ effDom P.r ∧ ∀ j : Fin m, P.g x j ≤ 0) := by
  rfl

/-- Equivalence characterization of `FuncConstrainedProb.IsFeasible`. -/
@[simp, grind =]
theorem FuncConstrainedProb.isFeasible_iff {n m : ℕ} (P : FuncConstrainedProb n m)
    {x : EuclideanSpace ℝ (Fin n)} :
    P.IsFeasible x ↔ x ∈ effDom P.r ∧ ∀ j : Fin m, P.g x j ≤ 0 :=
  Iff.rfl

/-- Convex subdifferential `∂r(x)` on `EuclideanSpace ℝ (Fin n)` via `TauCeti.subdifferential`. -/
noncomputable def convexSubdiff {n : ℕ} (r : EuclideanSpace ℝ (Fin n) → EReal)
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  TauCeti.subdifferential (innerPair n) r x

/-- Definitional unfolding of `convexSubdiff`. -/
theorem convexSubdiff_def {n : ℕ} (r : EuclideanSpace ℝ (Fin n) → EReal)
    (x : EuclideanSpace ℝ (Fin n)) :
    convexSubdiff r x = TauCeti.subdifferential (innerPair n) r x := by
  rfl

/-- Membership characterization for `convexSubdiff`. -/
@[simp, grind =]
theorem mem_convexSubdiff_iff {n : ℕ} {r : EuclideanSpace ℝ (Fin n) → EReal}
    {x v : EuclideanSpace ℝ (Fin n)} :
    v ∈ convexSubdiff r x ↔
      r x ≠ ⊥ ∧ r x ≠ ⊤ ∧ ∀ y, r x + (⟪y - x, v⟫_ℝ : EReal) ≤ r y := by
  simp only [convexSubdiff_def, TauCeti.mem_subdifferential_iff]
  rfl

/-- Proximal map `prox_{η r}(x)` for `η : ℝ` (`0 < η`), delegating to `TauCeti.proximalMap`. -/
noncomputable def proxMap {n : ℕ} (r : EuclideanSpace ℝ (Fin n) → EReal) (η : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  TauCeti.proximalMap r (Real.toNNReal η) x

/-- Definitional unfolding of `proxMap`. -/
theorem proxMap_def {n : ℕ} (r : EuclideanSpace ℝ (Fin n) → EReal) (η : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    proxMap r η x = TauCeti.proximalMap r (Real.toNNReal η) x := by
  rfl

/-- When `0 ≤ η`, `proxMap r η x` equals `TauCeti.proximalMap r ⟨η, hη⟩ x`. -/
theorem proxMap_eq_tauCeti {n : ℕ} (r : EuclideanSpace ℝ (Fin n) → EReal) {η : ℝ} (hη : 0 ≤ η)
    (x : EuclideanSpace ℝ (Fin n)) :
    proxMap r η x = TauCeti.proximalMap r ⟨η, hη⟩ x := by
  rw [proxMap_def]
  congr 1
  exact Real.toNNReal_of_nonneg hη

/-- Vector representation of a limiting subgradient of a scalar map `φ : ℝⁿ → ℝ` via
`InnerProductSpace.toDual` and `VariationalAnalysis.limitingSubdiff`. -/
noncomputable def limitingSubgradVec {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {d | InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) d ∈
    VariationalAnalysis.limitingSubdiff (fun z ↦ (φ z : EReal)) x}

/-- Definitional unfolding of `limitingSubgradVec`. -/
theorem limitingSubgradVec_def {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    limitingSubgradVec φ x =
      {d | InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) d ∈
        VariationalAnalysis.limitingSubdiff (fun z ↦ (φ z : EReal)) x} := by
  rfl

/-- Membership characterization for `limitingSubgradVec`. -/
@[simp, grind =]
theorem mem_limitingSubgradVec_iff {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x d : EuclideanSpace ℝ (Fin n)} :
    d ∈ limitingSubgradVec φ x ↔
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) d ∈
        VariationalAnalysis.limitingSubdiff (fun z ↦ (φ z : EReal)) x :=
  Iff.rfl

/-- Vector representation of a Fréchet subgradient of a scalar map `φ : ℝⁿ → ℝ` via
`InnerProductSpace.toDual` and `VariationalAnalysis.frechetSubdiff` (`arxiv.tex:284-290`). -/
noncomputable def frechetSubgradVec {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {d | InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) d ∈
    VariationalAnalysis.frechetSubdiff (fun z ↦ (φ z : EReal)) x}

/-- Definitional unfolding of `frechetSubgradVec`. -/
theorem frechetSubgradVec_def {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    frechetSubgradVec φ x =
      {d | InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) d ∈
        VariationalAnalysis.frechetSubdiff (fun z ↦ (φ z : EReal)) x} := by
  rfl

/-- Membership characterization for `frechetSubgradVec`. -/
@[simp, grind =]
theorem mem_frechetSubgradVec_iff {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x d : EuclideanSpace ℝ (Fin n)} :
    d ∈ frechetSubgradVec φ x ↔
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) d ∈
        VariationalAnalysis.frechetSubdiff (fun z ↦ (φ z : EReal)) x :=
  Iff.rfl

/-- Inclusion `frechetSubgradVec φ x ⊆ limitingSubgradVec φ x` (`arxiv.tex:298`). -/
theorem frechetSubgradVec_subset_limitingSubgradVec {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    frechetSubgradVec φ x ⊆ limitingSubgradVec φ x := fun _ hd ↦
  VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff (fun z ↦ (φ z : EReal)) x hd

/-- Generalized Jacobian-transpose product set `∂g(x)ᵀ λ` (`arxiv.tex:116`, `282`, `307`):
`{∑ j, λ_j • d_j | ∀ j, d_j ∈ limitingSubgradVec (fun z ↦ g z j) x}`. -/
noncomputable def subgradMulSet {n m : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {w | ∃ d : Fin m → EuclideanSpace ℝ (Fin n),
    (∀ j, d j ∈ limitingSubgradVec (fun z ↦ g z j) x) ∧ w = ∑ j : Fin m, lam j • d j}

/-- Definitional unfolding of `subgradMulSet`. -/
theorem subgradMulSet_def {n m : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    subgradMulSet g x lam =
      {w | ∃ d : Fin m → EuclideanSpace ℝ (Fin n),
        (∀ j, d j ∈ limitingSubgradVec (fun z ↦ g z j) x) ∧ w = ∑ j : Fin m, lam j • d j} := by
  rfl

/-- Membership characterization for `subgradMulSet`. -/
@[simp, grind =]
theorem mem_subgradMulSet_iff {n m : ℕ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x w : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)} :
    w ∈ subgradMulSet g x lam ↔
      ∃ d : Fin m → EuclideanSpace ℝ (Fin n),
        (∀ j, d j ∈ limitingSubgradVec (fun z ↦ g z j) x) ∧ w = ∑ j : Fin m, lam j • d j :=
  Iff.rfl

/-- At a `C¹` constraint point, `subgradMulSet g x lam` collapses to the singleton
`{∑ j, lam j • ∇ (fun z ↦ g z j) x}`. -/
theorem subgradMulSet_eq_singleton_of_contDiffAt {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (lam : EuclideanSpace ℝ (Fin m))
    (hg : ∀ j : Fin m, ContDiffAt ℝ 1 (fun z ↦ g z j) x) :
    subgradMulSet g x lam = {∑ j : Fin m, lam j • ∇ (fun z ↦ g z j) x} := by
  ext w
  rw [mem_subgradMulSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨d, hd, rfl⟩
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := hd j
    rw [mem_limitingSubgradVec_iff,
      VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt (hg j),
      Set.mem_singleton_iff] at hj
    have hd_eq : d j = ∇ (fun z ↦ g z j) x := by
      apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
      simpa [gradient] using hj
    rw [hd_eq]
  · intro hw
    refine ⟨fun j ↦ ∇ (fun z ↦ g z j) x, fun j ↦ ?_, hw⟩
    rw [mem_limitingSubgradVec_iff,
      VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt (hg j),
      Set.mem_singleton_iff]
    simp [gradient]

/-- Smooth Jacobian-transpose action `J_g(x)ᵀ λ := ∑ j, λ_j • ∇ (fun z ↦ g z j) x`. -/
noncomputable def smoothJacobianTransposeMul {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  ∑ j : Fin m, lam j • ∇ (fun z ↦ g z j) x

/-- At any point where each coordinate `g · j` is differentiable, `J_g(x)ᵀ λ` belongs to
`subgradMulSet g x λ`. -/
theorem smoothJacobianTransposeMul_mem_subgradMulSet_of_differentiableAt {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (lam : EuclideanSpace ℝ (Fin m))
    (hg : ∀ j : Fin m, DifferentiableAt ℝ (fun z ↦ g z j) x) :
    smoothJacobianTransposeMul g x lam ∈ subgradMulSet g x lam := by
  refine ⟨fun j ↦ ∇ (fun z ↦ g z j) x, fun j ↦ ?_, rfl⟩
  rw [mem_limitingSubgradVec_iff]
  refine VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff _ x ?_
  have hfd := hasGradientAt_iff_hasFDerivAt.mp (hg j).hasGradientAt
  have h0 : (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ∈
      VariationalAnalysis.frechetSubdiff (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : EReal)) x :=
    VariationalAnalysis.zero_mem_frechetSubdiff_of_isLocalMin
      (EReal.coe_ne_bot 0) (EReal.coe_ne_top 0)
      (Filter.Eventually.of_forall fun _ ↦ le_rfl)
  have hmem := (VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt
    (f := fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : EReal))
    (ξ := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ (fun z ↦ g z j) x)) hfd).mpr
    (by simpa only [sub_self] using h0)
  simpa only [zero_add] using hmem

/-- Definitional unfolding of `smoothJacobianTransposeMul`. -/
theorem smoothJacobianTransposeMul_def {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    smoothJacobianTransposeMul g x lam = ∑ j : Fin m, lam j • ∇ (fun z ↦ g z j) x := by
  rfl

end ProblemDef

/-! ### 3. KKT and ε-KKT Optimality Conditions (`def_kkt`, `def_epsilon-kkt`) -/

section KKTConds

/-- Smooth KKT condition (`def_kkt`, `arxiv.tex:112-120`) for `(P, x*, ν*)`. -/
def IsSmoothKKTPoint {n m : ℕ} (P : FuncConstrainedProb n m)
    (x : EuclideanSpace ℝ (Fin n)) (nu : EuclideanSpace ℝ (Fin m)) : Prop :=
  nu ∈ nonnegOrthant m ∧
    (∃ v ∈ convexSubdiff P.r x,
      ∇ P.f x + v + smoothJacobianTransposeMul P.g x nu = 0) ∧
    (∀ j : Fin m, P.g x j ≤ 0) ∧
    (∀ j : Fin m, nu j * P.g x j = 0)

/-- Definitional unfolding of `IsSmoothKKTPoint`. -/
theorem isSmoothKKTPoint_def {n m : ℕ} (P : FuncConstrainedProb n m)
    (x : EuclideanSpace ℝ (Fin n)) (nu : EuclideanSpace ℝ (Fin m)) :
    IsSmoothKKTPoint P x nu =
      (nu ∈ nonnegOrthant m ∧
        (∃ v ∈ convexSubdiff P.r x,
          ∇ P.f x + v + smoothJacobianTransposeMul P.g x nu = 0) ∧
        (∀ j : Fin m, P.g x j ≤ 0) ∧
        (∀ j : Fin m, nu j * P.g x j = 0)) := by
  rfl

/-- Characterization of `IsSmoothKKTPoint`. -/
@[simp, grind =]
theorem isSmoothKKTPoint_iff {n m : ℕ} {P : FuncConstrainedProb n m}
    {x : EuclideanSpace ℝ (Fin n)} {nu : EuclideanSpace ℝ (Fin m)} :
    IsSmoothKKTPoint P x nu ↔
      nu ∈ nonnegOrthant m ∧
        (∃ v ∈ convexSubdiff P.r x,
          ∇ P.f x + v + smoothJacobianTransposeMul P.g x nu = 0) ∧
        (∀ j : Fin m, P.g x j ≤ 0) ∧
        (∀ j : Fin m, nu j * P.g x j = 0) :=
  Iff.rfl

/-- Nonsmooth / general KKT condition (`def_kkt`, `arxiv.tex:112-120`) using `subgradMulSet`. -/
def IsKKTPoint {n m : ℕ} (P : FuncConstrainedProb n m)
    (x : EuclideanSpace ℝ (Fin n)) (nu : EuclideanSpace ℝ (Fin m)) : Prop :=
  nu ∈ nonnegOrthant m ∧
    (∃ v ∈ convexSubdiff P.r x, ∃ w ∈ subgradMulSet P.g x nu,
      ∇ P.f x + v + w = 0) ∧
    (∀ j : Fin m, P.g x j ≤ 0) ∧
    (∀ j : Fin m, nu j * P.g x j = 0)

/-- Definitional unfolding of `IsKKTPoint`. -/
theorem isKKTPoint_def {n m : ℕ} (P : FuncConstrainedProb n m)
    (x : EuclideanSpace ℝ (Fin n)) (nu : EuclideanSpace ℝ (Fin m)) :
    IsKKTPoint P x nu =
      (nu ∈ nonnegOrthant m ∧
        (∃ v ∈ convexSubdiff P.r x, ∃ w ∈ subgradMulSet P.g x nu,
          ∇ P.f x + v + w = 0) ∧
        (∀ j : Fin m, P.g x j ≤ 0) ∧
        (∀ j : Fin m, nu j * P.g x j = 0)) := by
  rfl

/-- Characterization of `IsKKTPoint`. -/
@[simp, grind =]
theorem isKKTPoint_iff {n m : ℕ} {P : FuncConstrainedProb n m}
    {x : EuclideanSpace ℝ (Fin n)} {nu : EuclideanSpace ℝ (Fin m)} :
    IsKKTPoint P x nu ↔
      nu ∈ nonnegOrthant m ∧
        (∃ v ∈ convexSubdiff P.r x, ∃ w ∈ subgradMulSet P.g x nu,
          ∇ P.f x + v + w = 0) ∧
        (∀ j : Fin m, P.g x j ≤ 0) ∧
        (∀ j : Fin m, nu j * P.g x j = 0) :=
  Iff.rfl

/-- When `g` is `C¹` at `x`, `IsKKTPoint` coincides with `IsSmoothKKTPoint`. -/
theorem isKKTPoint_iff_isSmoothKKTPoint_of_contDiffAt {n m : ℕ} {P : FuncConstrainedProb n m}
    {x : EuclideanSpace ℝ (Fin n)} {nu : EuclideanSpace ℝ (Fin m)}
    (hg : ∀ j : Fin m, ContDiffAt ℝ 1 (fun z ↦ P.g z j) x) :
    IsKKTPoint P x nu ↔ IsSmoothKKTPoint P x nu := by
  simp only [isKKTPoint_iff, isSmoothKKTPoint_iff,
    subgradMulSet_eq_singleton_of_contDiffAt nu hg, Set.mem_singleton_iff, exists_eq_left]
  rfl

/-- Bridge from `IsSmoothKKTPoint` (for `r = 0`) to PaperLib's
`Optimization.NonlinearProgram.IsKKTPoint` (using sign convention `ineqCon j z = -g z j ≥ 0`). -/
theorem isSmoothKKTPoint_zero_iff_nonlinearProgram {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ j : Fin m, DifferentiableAt ℝ (fun z ↦ g z j) x)
    {nu : EuclideanSpace ℝ (Fin m)} :
    IsSmoothKKTPoint ⟨f, g, fun _ ↦ (0 : EReal)⟩ x nu ↔
      (⟨f, fun (_ : Empty) _ ↦ 0, fun j z ↦ -g z j⟩ :
        Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin n)) Empty (Fin m)).IsKKTPoint
        x (fun e ↦ Empty.elim e) nu := by
  let NP : Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin n)) Empty (Fin m) :=
    ⟨f, fun (_ : Empty) _ ↦ 0, fun j z ↦ -g z j⟩
  rw [Optimization.NonlinearProgram.isKKTPoint_iff_gradient NP x (fun e ↦ Empty.elim e) nu]
  have hsub0 : ∀ v : EuclideanSpace ℝ (Fin n),
      v ∈ convexSubdiff (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : EReal)) x ↔ v = 0 := by
    intro v
    rw [mem_convexSubdiff_iff]
    constructor
    · rintro ⟨_, _, hle⟩
      have h0 : ((‖v‖ ^ 2 : ℝ) : EReal) ≤ ((0 : ℝ) : EReal) := by
        simpa [add_sub_cancel_left, real_inner_self_eq_norm_sq] using hle (x + v)
      have h1 : ‖v‖ ^ 2 ≤ 0 := EReal.coe_le_coe_iff.mp h0
      have hnorm : ‖v‖ ^ 2 = 0 := le_antisymm h1 (sq_nonneg ‖v‖)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    · rintro rfl
      refine ⟨EReal.coe_ne_bot 0, EReal.coe_ne_top 0, fun y ↦ ?_⟩
      simp
  have hgrad_neg : ∀ j : Fin m, ∇ (fun z ↦ -g z j) x = -∇ (fun z ↦ g z j) x := fun j ↦ by
    have hfd : fderiv ℝ (fun z ↦ -g z j) x = -fderiv ℝ (fun z ↦ g z j) x :=
      (hx j).hasFDerivAt.neg.fderiv
    simp only [gradient, hfd, map_neg]
  rw [isSmoothKKTPoint_iff]
  simp only [hsub0, exists_eq_left, add_zero, mem_nonnegOrthant_iff]
  simp only [NP, Optimization.NonlinearProgram.isFeasible_iff, Fintype.sum_empty, sub_zero,
    IsEmpty.forall_iff, true_and, hgrad_neg, smul_neg, Finset.sum_neg_distrib, sub_neg_eq_add,
    neg_nonneg, mul_neg, neg_eq_zero, smoothJacobianTransposeMul_def]
  constructor
  · rintro ⟨hnu, hstat, hg, hcomp⟩
    exact ⟨hg, hnu, hcomp, hstat⟩
  · rintro ⟨hg, hnu, hcomp, hstat⟩
    exact ⟨hnu, hstat, hg, hcomp⟩

/-- Smooth `ε`-KKT solution (`def_epsilon-kkt`, `arxiv.tex:124-133`) for `ε > 0`. -/
def IsSmoothEpsKKTSolution {n m : ℕ} (P : FuncConstrainedProb n m) (eps : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  0 < eps ∧
    ∃ nu ∈ nonnegOrthant m,
      (∃ v ∈ convexSubdiff P.r x,
        ‖∇ P.f x + v + smoothJacobianTransposeMul P.g x nu‖ ≤ eps) ∧
      ‖posPartVec (P.g x)‖ ≤ eps ∧
      (∑ j : Fin m, |nu j * P.g x j|) ≤ eps

/-- Nonsmooth / general `ε`-KKT solution (`def_epsilon-kkt`, `arxiv.tex:124-133`) for `ε > 0`. -/
def IsEpsKKTSolution {n m : ℕ} (P : FuncConstrainedProb n m) (eps : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  0 < eps ∧
    ∃ nu ∈ nonnegOrthant m,
      (∃ v ∈ convexSubdiff P.r x, ∃ w ∈ subgradMulSet P.g x nu,
        ‖∇ P.f x + v + w‖ ≤ eps) ∧
      ‖posPartVec (P.g x)‖ ≤ eps ∧
      (∑ j : Fin m, |nu j * P.g x j|) ≤ eps

/-- Definitional unfolding of `IsEpsKKTSolution`. -/
theorem isEpsKKTSolution_def {n m : ℕ} (P : FuncConstrainedProb n m) (eps : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsEpsKKTSolution P eps x =
      (0 < eps ∧
        ∃ nu ∈ nonnegOrthant m,
          (∃ v ∈ convexSubdiff P.r x, ∃ w ∈ subgradMulSet P.g x nu,
            ‖∇ P.f x + v + w‖ ≤ eps) ∧
          ‖posPartVec (P.g x)‖ ≤ eps ∧
          (∑ j : Fin m, |nu j * P.g x j|) ≤ eps) := by
  rfl

/-- Characterization of `IsEpsKKTSolution`. -/
@[simp, grind =]
theorem isEpsKKTSolution_iff {n m : ℕ} {P : FuncConstrainedProb n m} {eps : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    IsEpsKKTSolution P eps x ↔
      0 < eps ∧
        ∃ nu ∈ nonnegOrthant m,
          (∃ v ∈ convexSubdiff P.r x, ∃ w ∈ subgradMulSet P.g x nu,
            ‖∇ P.f x + v + w‖ ≤ eps) ∧
          ‖posPartVec (P.g x)‖ ≤ eps ∧
          (∑ j : Fin m, |nu j * P.g x j|) ≤ eps :=
  Iff.rfl

/-- Characterization of `IsSmoothEpsKKTSolution`. -/
@[simp, grind =]
theorem isSmoothEpsKKTSolution_iff {n m : ℕ} {P : FuncConstrainedProb n m} {eps : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    IsSmoothEpsKKTSolution P eps x ↔
      0 < eps ∧
        ∃ nu ∈ nonnegOrthant m,
          (∃ v ∈ convexSubdiff P.r x,
            ‖∇ P.f x + v + smoothJacobianTransposeMul P.g x nu‖ ≤ eps) ∧
          ‖posPartVec (P.g x)‖ ≤ eps ∧
          (∑ j : Fin m, |nu j * P.g x j|) ≤ eps :=
  Iff.rfl

/-- When `g` is `C¹` at `x`, `IsEpsKKTSolution` coincides with `IsSmoothEpsKKTSolution`. -/
theorem isEpsKKTSolution_iff_isSmooth_of_contDiffAt {n m : ℕ} {P : FuncConstrainedProb n m}
    {eps : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hg : ∀ j : Fin m, ContDiffAt ℝ 1 (fun z ↦ P.g z j) x) :
    IsEpsKKTSolution P eps x ↔ IsSmoothEpsKKTSolution P eps x := by
  simp only [isEpsKKTSolution_iff, isSmoothEpsKKTSolution_iff,
    subgradMulSet_eq_singleton_of_contDiffAt _ hg, Set.mem_singleton_iff, exists_eq_left]
  rfl

end KKTConds

/-! ### 4. Standing Assumptions 1–6 (`arxiv.tex:137-179`) -/

section Assumptions

/-- **Assumption 1** (`assumption_kkt`, `arxiv.tex:137-139`):
There exists `(x*, ν*) ∈ dom(r) × ℝᵐ_+` satisfying `IsKKTPoint`. -/
def HasKKTAssumption {n m : ℕ} (P : FuncConstrainedProb n m) : Prop :=
  ∃ (x : EuclideanSpace ℝ (Fin n)) (nu : EuclideanSpace ℝ (Fin m)),
    x ∈ effDom P.r ∧ IsKKTPoint P x nu

/-- Smooth variant of Assumption 1 for `C¹` constraints. -/
def HasSmoothKKTAssumption {n m : ℕ} (P : FuncConstrainedProb n m) : Prop :=
  ∃ (x : EuclideanSpace ℝ (Fin n)) (nu : EuclideanSpace ℝ (Fin m)),
    x ∈ effDom P.r ∧ IsSmoothKKTPoint P x nu

/-- **Assumption 2** (`assumption_lipschitz_f`, `arxiv.tex:141-146`):
`f` is differentiable on `dom(r)` and `∇f` is `L_f`-Lipschitz on `dom(r)` with `L_f > 0`. -/
def HasLipschitzGradF {n m : ℕ} (P : FuncConstrainedProb n m) (Lf : ℝ) : Prop :=
  0 < Lf ∧ (∀ x ∈ effDom P.r, DifferentiableAt ℝ P.f x) ∧
    ∀ x ∈ effDom P.r, ∀ x' ∈ effDom P.r, ‖∇ P.f x - ∇ P.f x'‖ ≤ Lf * ‖x - x'‖

/-- **Assumption 3** (`assumption_lipschitz_g`, `arxiv.tex:148-153`):
`g` is differentiable on `dom(r)` and `∇g` (via `fderiv`) is `L_g`-Lipschitz on `dom(r)`
with `L_g > 0`. -/
def HasLipschitzGradG {n m : ℕ} (P : FuncConstrainedProb n m) (Lg : ℝ) : Prop :=
  0 < Lg ∧ (∀ x ∈ effDom P.r, DifferentiableAt ℝ P.g x) ∧
    ∀ x ∈ effDom P.r, ∀ x' ∈ effDom P.r, ‖fderiv ℝ P.g x - fderiv ℝ P.g x'‖ ≤ Lg * ‖x - x'‖

/-- **Assumption 4** (`assumption_bounded_domain`, `arxiv.tex:155-158`):
`dom(r)` is nonempty, compact, and bounded with diameter at most `Dx`. -/
def HasBoundedDom {n m : ℕ} (P : FuncConstrainedProb n m) (Dx : ℝ) : Prop :=
  (effDom P.r).Nonempty ∧ IsCompact (effDom P.r) ∧
    ∀ x ∈ effDom P.r, ∀ x' ∈ effDom P.r, ‖x - x'‖ ≤ Dx

/-- **Assumption 5** (`assumption_bounded_multiplier`, `arxiv.tex:160-162`):
The multiplier sequence `{λ_k}` is contained in a convex compact subset `Λ ⊂ ℝᵐ`. -/
def HasBoundedMultipliers {m : ℕ} (lamSeq : ℕ → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ Lambda : Set (EuclideanSpace ℝ (Fin m)),
    Convex ℝ Lambda ∧ IsCompact Lambda ∧ ∀ k : ℕ, lamSeq k ∈ Lambda

/-- **Assumption 6** (`assumption_bounded_subgradient`, `arxiv.tex:177-179`):
`g` is continuous on `dom(r)`, all component limiting subdifferentials are nonempty on `dom(r)`,
and all subgradients/Lipschitz differences are bounded by `M_g > 0` (`‖∂g(x)‖ ≤ M_g`). -/
def HasBoundedSubgradG {n m : ℕ} (P : FuncConstrainedProb n m) (Mg : ℝ) : Prop :=
  0 < Mg ∧ ContinuousOn P.g (effDom P.r) ∧
    (∀ x ∈ effDom P.r, ∀ j : Fin m, (limitingSubgradVec (fun z ↦ P.g z j) x).Nonempty) ∧
    (∀ x ∈ effDom P.r, ∀ d : Fin m → EuclideanSpace ℝ (Fin n),
      (∀ j, d j ∈ limitingSubgradVec (fun z ↦ P.g z j) x) →
        Real.sqrt (∑ j : Fin m, ‖d j‖ ^ 2) ≤ Mg) ∧
    (∀ x ∈ effDom P.r, ∀ x' ∈ effDom P.r, ‖P.g x - P.g x'‖ ≤ Mg * ‖x - x'‖)

/-- Boundedness constants `B_g, M_g > 0` from `eq:bound_jacobian_gx` (`arxiv.tex:169-173`). -/
def HasBoundedConstraintValAndJac {n m : ℕ} (P : FuncConstrainedProb n m) (Bg Mg : ℝ) : Prop :=
  0 < Bg ∧ 0 < Mg ∧
    (∀ x ∈ effDom P.r, ‖P.g x‖ ≤ Bg) ∧
    (∀ x ∈ effDom P.r, ‖fderiv ℝ P.g x‖ ≤ Mg) ∧
    (∀ x ∈ effDom P.r, ∀ x' ∈ effDom P.r, ‖P.g x - P.g x'‖ ≤ Mg * ‖x - x'‖)

@[simp, grind =]
theorem hasKKTAssumption_iff {n m : ℕ} {P : FuncConstrainedProb n m} :
    HasKKTAssumption P ↔
      ∃ (x : EuclideanSpace ℝ (Fin n)) (nu : EuclideanSpace ℝ (Fin m)),
        x ∈ effDom P.r ∧ IsKKTPoint P x nu :=
  Iff.rfl

@[simp, grind =]
theorem hasLipschitzGradF_iff {n m : ℕ} {P : FuncConstrainedProb n m} {Lf : ℝ} :
    HasLipschitzGradF P Lf ↔
      0 < Lf ∧ (∀ x ∈ effDom P.r, DifferentiableAt ℝ P.f x) ∧
        ∀ x ∈ effDom P.r, ∀ x' ∈ effDom P.r, ‖∇ P.f x - ∇ P.f x'‖ ≤ Lf * ‖x - x'‖ :=
  Iff.rfl

@[simp, grind =]
theorem hasLipschitzGradG_iff {n m : ℕ} {P : FuncConstrainedProb n m} {Lg : ℝ} :
    HasLipschitzGradG P Lg ↔
      0 < Lg ∧ (∀ x ∈ effDom P.r, DifferentiableAt ℝ P.g x) ∧
        ∀ x ∈ effDom P.r, ∀ x' ∈ effDom P.r,
          ‖fderiv ℝ P.g x - fderiv ℝ P.g x'‖ ≤ Lg * ‖x - x'‖ :=
  Iff.rfl

@[simp, grind =]
theorem hasBoundedDom_iff {n m : ℕ} {P : FuncConstrainedProb n m} {Dx : ℝ} :
    HasBoundedDom P Dx ↔
      (effDom P.r).Nonempty ∧ IsCompact (effDom P.r) ∧
        ∀ x ∈ effDom P.r, ∀ x' ∈ effDom P.r, ‖x - x'‖ ≤ Dx :=
  Iff.rfl

@[simp, grind =]
theorem hasBoundedMultipliers_iff {m : ℕ} {lamSeq : ℕ → EuclideanSpace ℝ (Fin m)} :
    HasBoundedMultipliers lamSeq ↔
      ∃ Lambda : Set (EuclideanSpace ℝ (Fin m)),
        Convex ℝ Lambda ∧ IsCompact Lambda ∧ ∀ k : ℕ, lamSeq k ∈ Lambda :=
  Iff.rfl

@[simp, grind =]
theorem hasBoundedSubgradG_iff {n m : ℕ} {P : FuncConstrainedProb n m} {Mg : ℝ} :
    HasBoundedSubgradG P Mg ↔
      0 < Mg ∧ ContinuousOn P.g (effDom P.r) ∧
        (∀ x ∈ effDom P.r, ∀ j : Fin m, (limitingSubgradVec (fun z ↦ P.g z j) x).Nonempty) ∧
        (∀ x ∈ effDom P.r, ∀ d : Fin m → EuclideanSpace ℝ (Fin n),
          (∀ j, d j ∈ limitingSubgradVec (fun z ↦ P.g z j) x) →
            Real.sqrt (∑ j : Fin m, ‖d j‖ ^ 2) ≤ Mg) ∧
        (∀ x ∈ effDom P.r, ∀ x' ∈ effDom P.r, ‖P.g x - P.g x'‖ ≤ Mg * ‖x - x'‖) :=
  Iff.rfl

@[simp, grind =]
theorem hasSmoothKKTAssumption_iff {n m : ℕ} {P : FuncConstrainedProb n m} :
    HasSmoothKKTAssumption P ↔
      ∃ (x : EuclideanSpace ℝ (Fin n)) (nu : EuclideanSpace ℝ (Fin m)),
        x ∈ effDom P.r ∧ IsSmoothKKTPoint P x nu :=
  Iff.rfl

@[simp, grind =]
theorem hasBoundedConstraintValAndJac_iff {n m : ℕ} {P : FuncConstrainedProb n m}
    {Bg Mg : ℝ} :
    HasBoundedConstraintValAndJac P Bg Mg ↔
      0 < Bg ∧ 0 < Mg ∧
        (∀ x ∈ effDom P.r, ‖P.g x‖ ≤ Bg) ∧
        (∀ x ∈ effDom P.r, ‖fderiv ℝ P.g x‖ ≤ Mg) ∧
        (∀ x ∈ effDom P.r, ∀ x' ∈ effDom P.r, ‖P.g x - P.g x'‖ ≤ Mg * ‖x - x'‖) :=
  Iff.rfl

end Assumptions

/-! ### 5. Proximal-Perturbed Lagrangian (`eq:ppl`) and PPAL (`eq:ppal`) -/

section Lagrangians

/-- Effective penalty parameter `ρ := α / (1 + α β)` (`arxiv.tex:209`, `222`, `413`). -/
noncomputable def rhoParam (alpha beta : ℝ) : ℝ := alpha / (1 + alpha * beta)

/-- Definitional unfolding of `rhoParam`. -/
theorem rhoParam_def (alpha beta : ℝ) :
    rhoParam alpha beta = alpha / (1 + alpha * beta) := by
  rfl

/-- If `α > 0` and `β > 0`, then `0 < rhoParam α β`. -/
theorem rhoParam_pos {alpha beta : ℝ} (ha : 0 < alpha) (hb : 0 < beta) :
    0 < rhoParam alpha beta := by
  rw [rhoParam_def]
  exact div_pos ha (by positivity)

/-- Reciprocal identity `1 / ρ = 1 / α + β` when `α ≠ 0` and `1 + α β ≠ 0`. -/
theorem inv_rhoParam {alpha beta : ℝ} (ha : alpha ≠ 0) (hab : 1 + alpha * beta ≠ 0) :
    1 / rhoParam alpha beta = 1 / alpha + beta := by
  rw [rhoParam_def, one_div_div]
  field_simp

/-- Closed-form minimizer in `z`: `z(λ, μ) = (λ - μ) / α` (`arxiv.tex:203`). -/
noncomputable def optZ {m : ℕ} (alpha : ℝ) (lam mu : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  (1 / alpha) • (lam - mu)

/-- Definitional unfolding of `optZ`. -/
theorem optZ_def {m : ℕ} (alpha : ℝ) (lam mu : EuclideanSpace ℝ (Fin m)) :
    optZ alpha lam mu = (1 / alpha) • (lam - mu) := by
  rfl

/-- Closed-form maximizer in `λ` of the reduced P-Lagrangian: `μ + ρ (g(x) + u)`
(`eq:opt_lambda`). -/
noncomputable def optLambda {n m : ℕ} (P : FuncConstrainedProb n m) (rho : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u mu : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  mu + rho • (P.g x + u)

/-- Definitional unfolding of `optLambda`. -/
theorem optLambda_def {n m : ℕ} (P : FuncConstrainedProb n m) (rho : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u mu : EuclideanSpace ℝ (Fin m)) :
    optLambda P rho x u mu = mu + rho • (P.g x + u) := by
  rfl

/-- Finite part of the Proximal-Perturbed Lagrangian (`eq:ppl`, `arxiv.tex:198`, excluding `r`). -/
noncomputable def pplSmooth {n m : ℕ} (P : FuncConstrainedProb n m) (alpha beta : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u z lam mu : EuclideanSpace ℝ (Fin m)) : ℝ :=
  P.f x + ⟪lam, P.g x + u - z⟫_ℝ + ⟪mu, z⟫_ℝ + (alpha / 2) * ‖z‖ ^ 2 -
    (beta / 2) * ‖lam - mu‖ ^ 2

/-- Extended-real Proximal-Perturbed Lagrangian `ℒ_{αβ}` (`eq:ppl`, `arxiv.tex:198`). -/
noncomputable def pplLagrangian {n m : ℕ} (P : FuncConstrainedProb n m) (alpha beta : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u z lam mu : EuclideanSpace ℝ (Fin m)) : EReal :=
  (pplSmooth P alpha beta x u z lam mu : EReal) + P.r x

/-- Finite part of the reduced P-Lagrangian (`eq:reduced_ppl`, `arxiv.tex:207`). -/
noncomputable def reducedPplSmooth {n m : ℕ} (P : FuncConstrainedProb n m) (alpha beta : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u lam mu : EuclideanSpace ℝ (Fin m)) : ℝ :=
  P.f x + ⟪lam, P.g x + u⟫_ℝ - (1 / (2 * rhoParam alpha beta)) * ‖lam - mu‖ ^ 2

/-- Extended-real reduced P-Lagrangian (`eq:reduced_ppl`). -/
noncomputable def reducedPplLagrangian {n m : ℕ} (P : FuncConstrainedProb n m) (alpha beta : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u lam mu : EuclideanSpace ℝ (Fin m)) : EReal :=
  (reducedPplSmooth P alpha beta x u lam mu : EReal) + P.r x

/-- Finite smooth part `ℓ_ρ` of the PPAL (`eq:ppal`, `arxiv.tex:397`). -/
noncomputable def ppalSmooth {n m : ℕ} (P : FuncConstrainedProb n m) (alpha beta : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u z lam mu : EuclideanSpace ℝ (Fin m)) : ℝ :=
  pplSmooth P alpha beta x u z lam mu + (rhoParam alpha beta / 2) * ‖P.g x + u‖ ^ 2

/-- Extended-real PPAL `ℒ_ρ = ℓ_ρ + r(x)` (`eq:ppal`, `arxiv.tex:393`). -/
noncomputable def ppalLagrangian {n m : ℕ} (P : FuncConstrainedProb n m) (alpha beta : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u z lam mu : EuclideanSpace ℝ (Fin m)) : EReal :=
  (ppalSmooth P alpha beta x u z lam mu : EReal) + P.r x

/-- Finite part of the reduced PPAL (`eq:reduced_ppal`, `arxiv.tex:403`). -/
noncomputable def reducedPpalSmooth {n m : ℕ} (P : FuncConstrainedProb n m) (alpha beta : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u lam mu : EuclideanSpace ℝ (Fin m)) : ℝ :=
  reducedPplSmooth P alpha beta x u lam mu + (rhoParam alpha beta / 2) * ‖P.g x + u‖ ^ 2

/-- Extended-real reduced PPAL (`eq:reduced_ppal`). -/
noncomputable def reducedPpalLagrangian {n m : ℕ} (P : FuncConstrainedProb n m) (alpha beta : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u lam mu : EuclideanSpace ℝ (Fin m)) : EReal :=
  (reducedPpalSmooth P alpha beta x u lam mu : EReal) + P.r x

theorem pplSmooth_def {n m : ℕ} (P : FuncConstrainedProb n m) (alpha beta : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u z lam mu : EuclideanSpace ℝ (Fin m)) :
    pplSmooth P alpha beta x u z lam mu =
      P.f x + ⟪lam, P.g x + u - z⟫_ℝ + ⟪mu, z⟫_ℝ + (alpha / 2) * ‖z‖ ^ 2 -
        (beta / 2) * ‖lam - mu‖ ^ 2 := by
  rfl

theorem pplLagrangian_def {n m : ℕ} (P : FuncConstrainedProb n m) (alpha beta : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u z lam mu : EuclideanSpace ℝ (Fin m)) :
    pplLagrangian P alpha beta x u z lam mu =
      (pplSmooth P alpha beta x u z lam mu : EReal) + P.r x := by
  rfl

theorem reducedPplSmooth_def {n m : ℕ} (P : FuncConstrainedProb n m) (alpha beta : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u lam mu : EuclideanSpace ℝ (Fin m)) :
    reducedPplSmooth P alpha beta x u lam mu =
      P.f x + ⟪lam, P.g x + u⟫_ℝ - (1 / (2 * rhoParam alpha beta)) * ‖lam - mu‖ ^ 2 := by
  rfl

theorem ppalSmooth_def {n m : ℕ} (P : FuncConstrainedProb n m) (alpha beta : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u z lam mu : EuclideanSpace ℝ (Fin m)) :
    ppalSmooth P alpha beta x u z lam mu =
      pplSmooth P alpha beta x u z lam mu + (rhoParam alpha beta / 2) * ‖P.g x + u‖ ^ 2 := by
  rfl

theorem ppalLagrangian_def {n m : ℕ} (P : FuncConstrainedProb n m) (alpha beta : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u z lam mu : EuclideanSpace ℝ (Fin m)) :
    ppalLagrangian P alpha beta x u z lam mu =
      (ppalSmooth P alpha beta x u z lam mu : EReal) + P.r x := by
  rfl

theorem reducedPpalSmooth_def {n m : ℕ} (P : FuncConstrainedProb n m) (alpha beta : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u lam mu : EuclideanSpace ℝ (Fin m)) :
    reducedPpalSmooth P alpha beta x u lam mu =
      reducedPplSmooth P alpha beta x u lam mu +
        (rhoParam alpha beta / 2) * ‖P.g x + u‖ ^ 2 := by
  rfl

/-- Definitional unfolding of `reducedPplLagrangian`. -/
theorem reducedPplLagrangian_def {n m : ℕ} (P : FuncConstrainedProb n m) (alpha beta : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u lam mu : EuclideanSpace ℝ (Fin m)) :
    reducedPplLagrangian P alpha beta x u lam mu =
      (reducedPplSmooth P alpha beta x u lam mu : EReal) + P.r x := by
  rfl

/-- Definitional unfolding of `reducedPpalLagrangian`. -/
theorem reducedPpalLagrangian_def {n m : ℕ} (P : FuncConstrainedProb n m) (alpha beta : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u lam mu : EuclideanSpace ℝ (Fin m)) :
    reducedPpalLagrangian P alpha beta x u lam mu =
      (reducedPpalSmooth P alpha beta x u lam mu : EReal) + P.r x := by
  rfl

end Lagrangians

/-! ### 6. Algorithm 1: PLADA (`alg:plada`, `arxiv.tex:218-275`) -/

section PLADADef

/-- Hyperparameters of PLADA (`alg:plada`, `arxiv.tex:222`, `264`) for a problem `(P, Lf, Mg)`. -/
@[ext]
structure PLADAParams (Lf Mg : ℝ) where
  /-- Penalty parameter `α > 1`. -/
  alpha : ℝ
  /-- Proximal parameter `β ∈ (0, 1)`. -/
  beta : ℝ
  /-- Primal proximal step size `η`. -/
  eta : ℝ
  /-- Slack step size `τ`. -/
  tau : ℝ
  /-- Initial damping factor `σ_0 > 0` (`alg:plada`, L230). -/
  sigma0 : ℝ
  /-- Step-size numerator `κ > 0` in `δ_k = κ / (k + 1)` (`arxiv.tex:264`). -/
  kappa : ℝ
  alpha_gt_one : 1 < alpha
  beta_pos : 0 < beta
  beta_lt_one : beta < 1
  eta_pos : 0 < eta
  eta_lt : eta < 1 / (Lf + 3 * rhoParam alpha beta * Mg ^ 2)
  tau_pos : 0 < tau
  tau_lt : tau < 1 / (3 * rhoParam alpha beta)
  sigma0_pos : 0 < sigma0
  kappa_pos : 0 < kappa
  delta0_le_one : kappa ≤ 1

/-- Diminishing sequence `δ_k = κ / (k + 1)` (`arxiv.tex:264`). -/
noncomputable def pladaDelta (kappa : ℝ) (k : ℕ) : ℝ := kappa / ((k : ℝ) + 1)

/-- Definitional unfolding of `pladaDelta`. -/
theorem pladaDelta_def (kappa : ℝ) (k : ℕ) :
    pladaDelta kappa k = kappa / ((k : ℝ) + 1) := by
  rfl

/-- Step-size `σ_k := min σ_0 (ρ δ_k / (‖λ_k - μ_k‖² + 1))` (`alg:plada` L230, L260). -/
noncomputable def pladaSigma {m : ℕ} (rho sigma0 delta : ℝ)
    (lam mu : EuclideanSpace ℝ (Fin m)) : ℝ :=
  min sigma0 (rho * delta / (‖lam - mu‖ ^ 2 + 1))

/-- Definitional unfolding of `pladaSigma`. -/
theorem pladaSigma_def {m : ℕ} (rho sigma0 delta : ℝ)
    (lam mu : EuclideanSpace ℝ (Fin m)) :
    pladaSigma rho sigma0 delta lam mu = min sigma0 (rho * delta / (‖lam - mu‖ ^ 2 + 1)) := by
  rfl

/-- Iterate tuple `w = (x, u, z, λ, μ)` for PLADA and PPALA. -/
@[ext]
structure AlgoState (n m : ℕ) where
  /-- Primal iterate `x`. -/
  x : EuclideanSpace ℝ (Fin n)
  /-- Slack iterate `u`. -/
  u : EuclideanSpace ℝ (Fin m)
  /-- Perturbation iterate `z`. -/
  z : EuclideanSpace ℝ (Fin m)
  /-- Dual multiplier iterate `λ`. -/
  lam : EuclideanSpace ℝ (Fin m)
  /-- Auxiliary multiplier iterate `μ`. -/
  mu : EuclideanSpace ℝ (Fin m)

/-- Objective minimized in the PLADA `x`-subproblem (`eq:x_update`, `arxiv.tex:243`). -/
noncomputable def pladaXSubprobObj {n m : ℕ} (P : FuncConstrainedProb n m) (eta : ℝ)
    (xk : EuclideanSpace ℝ (Fin n)) (lamk : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  ((⟪∇ P.f xk, x⟫_ℝ + ⟪lamk, P.g x⟫_ℝ + (1 / (2 * eta)) * ‖x - xk‖ ^ 2 : ℝ) : EReal) +
    P.r x

/-- Predicate stating that `wSeq` is a valid PLADA trajectory (`alg:plada` with `eq:mu_update` L258:
`μ_{k+1} = μ_k + (σ_k / ρ)(λ_k - μ_k)`). -/
def IsPLADATrajectory {n m : ℕ} (P : FuncConstrainedProb n m) {Lf Mg : ℝ}
    (hp : PLADAParams Lf Mg) (wSeq : ℕ → AlgoState n m) : Prop :=
  ∀ k : ℕ,
    let w := wSeq k
    let w' := wSeq (k + 1)
    let rho := rhoParam hp.alpha hp.beta
    let sig := pladaSigma rho hp.sigma0 (pladaDelta hp.kappa k) w.lam w.mu
    IsMinOn (pladaXSubprobObj P hp.eta w.x w.lam) Set.univ w'.x ∧
      w'.u = Optimization.metricProj (nonnegOrthant m) (w.u - hp.tau • w.lam) ∧
      w'.mu = w.mu + (sig / rho) • (w.lam - w.mu) ∧
      w'.lam = w'.mu + rho • (P.g w'.x + w'.u) ∧
      w'.z = optZ hp.alpha w'.lam w'.mu

/-- Literal Algorithm 1 trajectory (`alg:plada` L230: `μ_{k+1} = μ_k + σ_k (λ_k - μ_k)`). -/
def IsPLADATrajectoryLit {n m : ℕ} (P : FuncConstrainedProb n m) {Lf Mg : ℝ}
    (hp : PLADAParams Lf Mg) (wSeq : ℕ → AlgoState n m) : Prop :=
  ∀ k : ℕ,
    let w := wSeq k
    let w' := wSeq (k + 1)
    let rho := rhoParam hp.alpha hp.beta
    let sig := pladaSigma rho hp.sigma0 (pladaDelta hp.kappa k) w.lam w.mu
    IsMinOn (pladaXSubprobObj P hp.eta w.x w.lam) Set.univ w'.x ∧
      w'.u = Optimization.metricProj (nonnegOrthant m) (w.u - hp.tau • w.lam) ∧
      w'.mu = w.mu + sig • (w.lam - w.mu) ∧
      w'.lam = w'.mu + rho • (P.g w'.x + w'.u) ∧
      w'.z = optZ hp.alpha w'.lam w'.mu

/-- When `ρ = 1`, `IsPLADATrajectory` and `IsPLADATrajectoryLit` coincide. -/
theorem isPLADATrajectory_iff_lit_of_rho_eq_one {n m : ℕ} (P : FuncConstrainedProb n m)
    {Lf Mg : ℝ} (hp : PLADAParams Lf Mg) (hrho : rhoParam hp.alpha hp.beta = 1)
    (wSeq : ℕ → AlgoState n m) :
    IsPLADATrajectory P hp wSeq ↔ IsPLADATrajectoryLit P hp wSeq := by
  simp only [IsPLADATrajectory, IsPLADATrajectoryLit, hrho, div_one]

/-- Auxiliary nonnegative multiplier sequence `ν_k := λ_k + (u_{k+1} - u_k) / τ` (`eq:nu`). -/
noncomputable def pladaNu {n m : ℕ} (tau : ℝ) (wSeq : ℕ → AlgoState n m) (k : ℕ) :
    EuclideanSpace ℝ (Fin m) :=
  (wSeq k).lam + (1 / tau) • ((wSeq (k + 1)).u - (wSeq k).u)

/-- Definitional unfolding of `pladaNu`. -/
theorem pladaNu_def {n m : ℕ} (tau : ℝ) (wSeq : ℕ → AlgoState n m) (k : ℕ) :
    pladaNu tau wSeq k = (wSeq k).lam + (1 / tau) • ((wSeq (k + 1)).u - (wSeq k).u) := by
  rfl

/-- Projected-gradient slack stationarity residual `u_{k+1} - Π_{ℝᵐ_+}[u_{k+1} - λ_{k+1}]`
for PLADA (`lem_upper_bound_primal_gradient_plada`, `arxiv.tex:936`). -/
noncomputable def pladaUProjGrad {n m : ℕ} (wSeq : ℕ → AlgoState n m) (k : ℕ) :
    EuclideanSpace ℝ (Fin m) :=
  let wk1 := wSeq (k + 1)
  wk1.u - Optimization.metricProj (nonnegOrthant m) (wk1.u - wk1.lam)

/-- Definitional unfolding of `pladaXSubprobObj`. -/
theorem pladaXSubprobObj_def {n m : ℕ} (P : FuncConstrainedProb n m) (eta : ℝ)
    (xk : EuclideanSpace ℝ (Fin n)) (lamk : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    pladaXSubprobObj P eta xk lamk x =
      ((⟪∇ P.f xk, x⟫_ℝ + ⟪lamk, P.g x⟫_ℝ + (1 / (2 * eta)) * ‖x - xk‖ ^ 2 : ℝ) : EReal) +
        P.r x := by
  rfl

/-- Characterization of `IsPLADATrajectory`. -/
theorem isPLADATrajectory_iff {n m : ℕ} (P : FuncConstrainedProb n m) {Lf Mg : ℝ}
    (hp : PLADAParams Lf Mg) (wSeq : ℕ → AlgoState n m) :
    IsPLADATrajectory P hp wSeq ↔
      ∀ k : ℕ,
        let w := wSeq k
        let w' := wSeq (k + 1)
        let rho := rhoParam hp.alpha hp.beta
        let sig := pladaSigma rho hp.sigma0 (pladaDelta hp.kappa k) w.lam w.mu
        IsMinOn (pladaXSubprobObj P hp.eta w.x w.lam) Set.univ w'.x ∧
          w'.u = Optimization.metricProj (nonnegOrthant m) (w.u - hp.tau • w.lam) ∧
          w'.mu = w.mu + (sig / rho) • (w.lam - w.mu) ∧
          w'.lam = w'.mu + rho • (P.g w'.x + w'.u) ∧
          w'.z = optZ hp.alpha w'.lam w'.mu :=
  Iff.rfl

/-- Characterization of `IsPLADATrajectoryLit`. -/
theorem isPLADATrajectoryLit_iff {n m : ℕ} (P : FuncConstrainedProb n m) {Lf Mg : ℝ}
    (hp : PLADAParams Lf Mg) (wSeq : ℕ → AlgoState n m) :
    IsPLADATrajectoryLit P hp wSeq ↔
      ∀ k : ℕ,
        let w := wSeq k
        let w' := wSeq (k + 1)
        let rho := rhoParam hp.alpha hp.beta
        let sig := pladaSigma rho hp.sigma0 (pladaDelta hp.kappa k) w.lam w.mu
        IsMinOn (pladaXSubprobObj P hp.eta w.x w.lam) Set.univ w'.x ∧
          w'.u = Optimization.metricProj (nonnegOrthant m) (w.u - hp.tau • w.lam) ∧
          w'.mu = w.mu + sig • (w.lam - w.mu) ∧
          w'.lam = w'.mu + rho • (P.g w'.x + w'.u) ∧
          w'.z = optZ hp.alpha w'.lam w'.mu :=
  Iff.rfl

/-- Definitional unfolding of `pladaUProjGrad`. -/
theorem pladaUProjGrad_def {n m : ℕ} (wSeq : ℕ → AlgoState n m) (k : ℕ) :
    pladaUProjGrad wSeq k =
      (wSeq (k + 1)).u -
        Optimization.metricProj (nonnegOrthant m) ((wSeq (k + 1)).u - (wSeq (k + 1)).lam) := by
  rfl

end PLADADef

/-! ### 7. Algorithm 2: PPALA (`alg:ppala`, `arxiv.tex:409-468`) -/

section PPALADef

/-- Hyperparameters of PPALA (`alg:ppala`, `arxiv.tex:413`, `eq:delta_k` `462`). -/
@[ext]
structure PPALAParams (Ll Mg : ℝ) where
  /-- Penalty parameter `α > 1`. -/
  alpha : ℝ
  /-- Proximal parameter `β ∈ (0, 1)`. -/
  beta : ℝ
  /-- Primal proximal step size `η`. -/
  eta : ℝ
  /-- Slack step size `τ`. -/
  tau : ℝ
  /-- Step-size scale `p > 0` in `δ_k = 1 / (p * k^q + 1)`. -/
  p : ℝ
  /-- Decay exponent `q ∈ (2/3, 1]` in `δ_k = 1 / (p * k^q + 1)`. -/
  q : ℝ
  alpha_gt_one : 1 < alpha
  beta_pos : 0 < beta
  beta_lt_one : beta < 1
  eta_pos : 0 < eta
  eta_lt : eta < 1 / (Ll + 3 * rhoParam alpha beta * Mg ^ 2)
  tau_pos : 0 < tau
  tau_lt : tau < 1 / (2 * rhoParam alpha beta)
  p_pos : 0 < p
  q_gt : (2 : ℝ) / 3 < q
  q_le : q ≤ 1

/-- Step-size sequence `δ_k = 1 / (p * k^q + 1)` (`eq:delta_k`, `arxiv.tex:462`). -/
noncomputable def ppalaDelta (p q : ℝ) (k : ℕ) : ℝ :=
  1 / (p * (k : ℝ) ^ q + 1)

/-- Definitional unfolding of `ppalaDelta`. -/
theorem ppalaDelta_def (p q : ℝ) (k : ℕ) :
    ppalaDelta p q k = 1 / (p * (k : ℝ) ^ q + 1) := by
  rfl

/-- When `q = 1`, `ppalaDelta p 1 k = 1 / (p * k + 1)`. -/
theorem ppalaDelta_q_one (p : ℝ) (k : ℕ) :
    ppalaDelta p 1 k = 1 / (p * (k : ℝ) + 1) := by
  simp [ppalaDelta_def]

/-- `σ_k = δ_k / (‖λ_k - μ_k‖² + 1)` (`eq:mu_update_ppala`, `arxiv.tex:429`). -/
noncomputable def ppalaSigma {m : ℕ} (delta : ℝ) (lam mu : EuclideanSpace ℝ (Fin m)) : ℝ :=
  delta / (‖lam - mu‖ ^ 2 + 1)

/-- Definitional unfolding of `ppalaSigma`. -/
theorem ppalaSigma_def {m : ℕ} (delta : ℝ) (lam mu : EuclideanSpace ℝ (Fin m)) :
    ppalaSigma delta lam mu = delta / (‖lam - mu‖ ^ 2 + 1) := by
  rfl

/-- Partial gradient `∇_x ℓ_ρ(x, u, z, λ, μ)` (`arxiv.tex:1231`). -/
noncomputable def gradXppalSmooth {n m : ℕ} (P : FuncConstrainedProb n m) (rho : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u lam : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  ∇ P.f x + smoothJacobianTransposeMul P.g x (lam + rho • (P.g x + u))

/-- Definitional unfolding of `gradXppalSmooth`. -/
theorem gradXppalSmooth_def {n m : ℕ} (P : FuncConstrainedProb n m) (rho : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u lam : EuclideanSpace ℝ (Fin m)) :
    gradXppalSmooth P rho x u lam =
      ∇ P.f x + smoothJacobianTransposeMul P.g x (lam + rho • (P.g x + u)) := by
  rfl

/-- Objective minimized in the PPALA `x`-subproblem (`alg:ppala`, `arxiv.tex:419`). -/
noncomputable def ppalaXSubprobObj {n m : ℕ} (P : FuncConstrainedProb n m) (rho eta : ℝ)
    (wk : AlgoState n m) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  ((⟪gradXppalSmooth P rho wk.x wk.u wk.lam, x - wk.x⟫_ℝ +
    (1 / (2 * eta)) * ‖x - wk.x‖ ^ 2 : ℝ) : EReal) + P.r x

/-- One-step deterministic PPALA update (`alg:ppala`, `arxiv.tex:419-436`, `447`), using
`TauCeti.proximalMap` (`eq:x_update_ppala`) for the `x`-update. -/
noncomputable def ppalaStep {n m : ℕ} (P : FuncConstrainedProb n m) {Ll Mg : ℝ}
    (hp : PPALAParams Ll Mg) (k : ℕ) (wk : AlgoState n m) : AlgoState n m :=
  let rho := rhoParam hp.alpha hp.beta
  let gx := gradXppalSmooth P rho wk.x wk.u wk.lam
  let x1 := proxMap P.r hp.eta (wk.x - hp.eta • gx)
  let u1 := Optimization.metricProj (nonnegOrthant m)
    (wk.u - hp.tau • (wk.lam + rho • (P.g x1 + wk.u)))
  let sig := ppalaSigma (ppalaDelta hp.p hp.q k) wk.lam wk.mu
  let mu1 := wk.mu + sig • (wk.lam - wk.mu)
  let lam1 := mu1 + rho • (P.g x1 + u1)
  let z1 := optZ hp.alpha lam1 mu1
  ⟨x1, u1, z1, lam1, mu1⟩

/-- Full PPALA trajectory generated by iterating `ppalaStep` from `w0`. -/
noncomputable def ppalaSeq {n m : ℕ} (P : FuncConstrainedProb n m) {Ll Mg : ℝ}
    (hp : PPALAParams Ll Mg) (w0 : AlgoState n m) : ℕ → AlgoState n m
  | 0 => w0
  | k + 1 => ppalaStep P hp k (ppalaSeq P hp w0 k)

/-- Unfolding of `ppalaSeq` at `k + 1`. -/
@[simp, grind =]
theorem ppalaSeq_succ {n m : ℕ} (P : FuncConstrainedProb n m) {Ll Mg : ℝ}
    (hp : PPALAParams Ll Mg) (w0 : AlgoState n m) (k : ℕ) :
    ppalaSeq P hp w0 (k + 1) = ppalaStep P hp k (ppalaSeq P hp w0 k) := by
  rfl

/-- Predicate stating `wSeq` satisfies the `alg:ppala` relations with argmin `x`-step. -/
def IsPPALATrajectory {n m : ℕ} (P : FuncConstrainedProb n m) {Ll Mg : ℝ}
    (hp : PPALAParams Ll Mg) (wSeq : ℕ → AlgoState n m) : Prop :=
  ∀ k : ℕ,
    let w := wSeq k
    let w' := wSeq (k + 1)
    let rho := rhoParam hp.alpha hp.beta
    let sig := ppalaSigma (ppalaDelta hp.p hp.q k) w.lam w.mu
    IsMinOn (ppalaXSubprobObj P rho hp.eta w) Set.univ w'.x ∧
      w'.u = Optimization.metricProj (nonnegOrthant m)
        (w.u - hp.tau • (w.lam + rho • (P.g w'.x + w.u))) ∧
      w'.mu = w.mu + sig • (w.lam - w.mu) ∧
      w'.lam = w'.mu + rho • (P.g w'.x + w'.u) ∧
      w'.z = optZ hp.alpha w'.lam w'.mu

/-- If `r` is proper, closed, and convex, `ppalaSeq P hp w0` satisfies `IsPPALATrajectory`. -/
theorem ppalaSeq_isPPALATrajectory {n m : ℕ} (P : FuncConstrainedProb n m) {Ll Mg : ℝ}
    (hp : PPALAParams Ll Mg) (hr : IsProperClosedConvex P.r) (w0 : AlgoState n m) :
    IsPPALATrajectory P hp (ppalaSeq P hp w0) := by
  intro k
  dsimp only
  set wk := ppalaSeq P hp w0 k
  set rho := rhoParam hp.alpha hp.beta
  set gx := gradXppalSmooth P rho wk.x wk.u wk.lam
  set x1 := proxMap P.r hp.eta (wk.x - hp.eta • gx)
  have hx1_eq : x1 = TauCeti.proximalMap P.r ⟨hp.eta, hp.eta_pos.le⟩ (wk.x - hp.eta • gx) :=
    proxMap_eq_tauCeti P.r hp.eta_pos.le _
  have hsub_t : ((⟨hp.eta, hp.eta_pos.le⟩ : NNReal) : ℝ)⁻¹ • (wk.x - hp.eta • gx - x1) ∈
      TauCeti.subdifferential (innerPair n) P.r x1 := by
    rw [hx1_eq]
    exact TauCeti.smul_sub_proximalMap_mem_subdifferential hr.1 hr.2.2 hr.2.1 hp.eta_pos _
  have hmin : IsMinOn (ppalaXSubprobObj P rho hp.eta wk) Set.univ x1 := by
    intro y _
    have hbot : P.r x1 ≠ ⊥ := hr.1.ne_bot x1
    have htop : P.r x1 ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerPair n) hsub_t
    by_cases hy : P.r y = ⊤
    · change ppalaXSubprobObj P rho hp.eta wk x1 ≤ ppalaXSubprobObj P rho hp.eta wk y
      rw [ppalaXSubprobObj, ppalaXSubprobObj, hy, EReal.coe_add_top]
      exact le_top
    · have hreal : (P.r x1).toReal +
          ⟪y - x1, hp.eta⁻¹ • (wk.x - hp.eta • gx - x1)⟫_ℝ ≤ (P.r y).toReal :=
        TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerPair n) hsub_t hy
      have hid : ⟪y - x1, hp.eta⁻¹ • (wk.x - hp.eta • gx - x1)⟫_ℝ =
          (⟪gx, x1 - wk.x⟫_ℝ + (1 / (2 * hp.eta)) * ‖x1 - wk.x‖ ^ 2) -
            (⟪gx, y - wk.x⟫_ℝ + (1 / (2 * hp.eta)) * ‖y - wk.x‖ ^ 2) +
            (1 / (2 * hp.eta)) * ‖y - x1‖ ^ 2 := by
        have heta : hp.eta ≠ 0 := hp.eta_pos.ne'
        have hsq : ‖y - wk.x‖ ^ 2 = ‖x1 - wk.x‖ ^ 2 + ‖y - x1‖ ^ 2 +
            2 * ⟪y - x1, x1 - wk.x⟫_ℝ := by
          rw [show y - wk.x = (y - x1) + (x1 - wk.x) by abel, norm_add_sq_real]
          ring
        have hgx_inner : ⟪y - x1, gx⟫_ℝ = ⟪gx, y - wk.x⟫_ℝ - ⟪gx, x1 - wk.x⟫_ℝ := by
          rw [real_inner_comm, show y - x1 = (y - wk.x) - (x1 - wk.x) by abel, inner_sub_right]
        have hinner_diff : ⟪y - x1, wk.x - hp.eta • gx - x1⟫_ℝ =
            -⟪y - x1, x1 - wk.x⟫_ℝ - hp.eta * (⟪gx, y - wk.x⟫_ℝ - ⟪gx, x1 - wk.x⟫_ℝ) := by
          rw [show wk.x - hp.eta • gx - x1 = -(x1 - wk.x) - hp.eta • gx by abel,
            inner_sub_right, inner_neg_right, inner_smul_right, hgx_inner]
        rw [inner_smul_right, hinner_diff, hsq]
        field_simp [heta]
        ring
      have hsq_nonneg : 0 ≤ (1 / (2 * hp.eta)) * ‖y - x1‖ ^ 2 := by
        have h2 : 0 ≤ 2 * hp.eta := mul_nonneg (by norm_num) hp.eta_pos.le
        exact mul_nonneg (one_div_nonneg.mpr h2) (sq_nonneg _)
      have hdiff : ⟪gx, x1 - wk.x⟫_ℝ + (1 / (2 * hp.eta)) * ‖x1 - wk.x‖ ^ 2 + (P.r x1).toReal ≤
          ⟪gx, y - wk.x⟫_ℝ + (1 / (2 * hp.eta)) * ‖y - wk.x‖ ^ 2 + (P.r y).toReal := by
        linarith
      have hx1_coe : ((P.r x1).toReal : EReal) = P.r x1 := EReal.coe_toReal htop hbot
      have hy_coe : ((P.r y).toReal : EReal) = P.r y := EReal.coe_toReal hy (hr.1.ne_bot y)
      change ppalaXSubprobObj P rho hp.eta wk x1 ≤ ppalaXSubprobObj P rho hp.eta wk y
      rw [ppalaXSubprobObj, ppalaXSubprobObj, ← hx1_coe, ← hy_coe, ← EReal.coe_add,
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      exact hdiff
  refine ⟨hmin, rfl, rfl, rfl, rfl⟩

/-- Auxiliary nonnegative multiplier sequence `ν_k` for PPALA (`eq:nu_ppala`, `arxiv.tex:537`). -/
noncomputable def ppalaNu {n m : ℕ} (rho tau : ℝ) (wSeq : ℕ → AlgoState n m) (k : ℕ) :
    EuclideanSpace ℝ (Fin m) :=
  (wSeq k).lam + ((wSeq (k + 1)).lam - (wSeq (k + 1)).mu) +
    (1 / tau - rho) • ((wSeq (k + 1)).u - (wSeq k).u)

/-- Definitional unfolding of `ppalaNu`. -/
theorem ppalaNu_def {n m : ℕ} (rho tau : ℝ) (wSeq : ℕ → AlgoState n m) (k : ℕ) :
    ppalaNu rho tau wSeq k =
      (wSeq k).lam + ((wSeq (k + 1)).lam - (wSeq (k + 1)).mu) +
        (1 / tau - rho) • ((wSeq (k + 1)).u - (wSeq k).u) := by
  rfl

/-- Primal stationarity residual components for PPALA (`lem_upper_bound_primal_gradient`,
`arxiv.tex:1399-1402`). -/
noncomputable def ppalaPrimalResidual {n m : ℕ} (P : FuncConstrainedProb n m) (rho eta : ℝ)
    (wSeq : ℕ → AlgoState n m) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) :=
  let wk := wSeq k
  let wk1 := wSeq (k + 1)
  (gradXppalSmooth P rho wk1.x wk1.u wk1.lam -
      gradXppalSmooth P rho wk.x wk.u wk.lam - (1 / eta) • (wk1.x - wk.x),
    wk1.u - Optimization.metricProj (nonnegOrthant m)
      (wk1.u - (wk1.lam + rho • (P.g wk1.x + wk1.u))),
    (0 : EuclideanSpace ℝ (Fin m)))

/-- Dual stationarity residual for PPALA (`eq:dual_rate`, `arxiv.tex:513`). -/
noncomputable def ppalaDualResidual {n m : ℕ} (rho : ℝ)
    (wSeq : ℕ → AlgoState n m) (k : ℕ) :
    EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) :=
  (0, (1 / rho) • ((wSeq (k + 1)).lam - (wSeq (k + 1)).mu))

/-- Definitional unfolding of `ppalaXSubprobObj`. -/
theorem ppalaXSubprobObj_def {n m : ℕ} (P : FuncConstrainedProb n m) (rho eta : ℝ)
    (wk : AlgoState n m) (x : EuclideanSpace ℝ (Fin n)) :
    ppalaXSubprobObj P rho eta wk x =
      ((⟪gradXppalSmooth P rho wk.x wk.u wk.lam, x - wk.x⟫_ℝ +
        (1 / (2 * eta)) * ‖x - wk.x‖ ^ 2 : ℝ) : EReal) + P.r x := by
  rfl

/-- Definitional unfolding of `ppalaStep`. -/
theorem ppalaStep_def {n m : ℕ} (P : FuncConstrainedProb n m) {Ll Mg : ℝ}
    (hp : PPALAParams Ll Mg) (k : ℕ) (wk : AlgoState n m) :
    ppalaStep P hp k wk =
      let rho := rhoParam hp.alpha hp.beta
      let gx := gradXppalSmooth P rho wk.x wk.u wk.lam
      let x1 := proxMap P.r hp.eta (wk.x - hp.eta • gx)
      let u1 := Optimization.metricProj (nonnegOrthant m)
        (wk.u - hp.tau • (wk.lam + rho • (P.g x1 + wk.u)))
      let sig := ppalaSigma (ppalaDelta hp.p hp.q k) wk.lam wk.mu
      let mu1 := wk.mu + sig • (wk.lam - wk.mu)
      let lam1 := mu1 + rho • (P.g x1 + u1)
      let z1 := optZ hp.alpha lam1 mu1
      ⟨x1, u1, z1, lam1, mu1⟩ := by
  rfl

/-- Base case `ppalaSeq P hp w0 0 = w0`. -/
@[simp, grind =]
theorem ppalaSeq_zero {n m : ℕ} (P : FuncConstrainedProb n m) {Ll Mg : ℝ}
    (hp : PPALAParams Ll Mg) (w0 : AlgoState n m) :
    ppalaSeq P hp w0 0 = w0 := by
  rfl

/-- Characterization of `IsPPALATrajectory`. -/
theorem isPPALATrajectory_iff {n m : ℕ} (P : FuncConstrainedProb n m) {Ll Mg : ℝ}
    (hp : PPALAParams Ll Mg) (wSeq : ℕ → AlgoState n m) :
    IsPPALATrajectory P hp wSeq ↔
      ∀ k : ℕ,
        let w := wSeq k
        let w' := wSeq (k + 1)
        let rho := rhoParam hp.alpha hp.beta
        let sig := ppalaSigma (ppalaDelta hp.p hp.q k) w.lam w.mu
        IsMinOn (ppalaXSubprobObj P rho hp.eta w) Set.univ w'.x ∧
          w'.u = Optimization.metricProj (nonnegOrthant m)
            (w.u - hp.tau • (w.lam + rho • (P.g w'.x + w.u))) ∧
          w'.mu = w.mu + sig • (w.lam - w.mu) ∧
          w'.lam = w'.mu + rho • (P.g w'.x + w'.u) ∧
          w'.z = optZ hp.alpha w'.lam w'.mu :=
  Iff.rfl

/-- Definitional unfolding of `ppalaPrimalResidual`. -/
theorem ppalaPrimalResidual_def {n m : ℕ} (P : FuncConstrainedProb n m) (rho eta : ℝ)
    (wSeq : ℕ → AlgoState n m) (k : ℕ) :
    ppalaPrimalResidual P rho eta wSeq k =
      let wk := wSeq k
      let wk1 := wSeq (k + 1)
      (gradXppalSmooth P rho wk1.x wk1.u wk1.lam -
          gradXppalSmooth P rho wk.x wk.u wk.lam - (1 / eta) • (wk1.x - wk.x),
        wk1.u - Optimization.metricProj (nonnegOrthant m)
          (wk1.u - (wk1.lam + rho • (P.g wk1.x + wk1.u))),
        (0 : EuclideanSpace ℝ (Fin m))) := by
  rfl

/-- Definitional unfolding of `ppalaDualResidual`. -/
theorem ppalaDualResidual_def {n m : ℕ} (rho : ℝ)
    (wSeq : ℕ → AlgoState n m) (k : ℕ) :
    ppalaDualResidual rho wSeq k =
      (0, (1 / rho) • ((wSeq (k + 1)).lam - (wSeq (k + 1)).mu)) := by
  rfl

end PPALADef

end Papers.arxiv_2406_17107
