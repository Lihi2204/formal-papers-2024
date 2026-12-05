module

/- Source paper attribution (adapted work):
   Adapted from Igor N. Ignashin, Demyan V. Yarmoshik (https://arxiv.org/abs/2403.04863v1);
   copyright (c) 2024 the author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv_2403_04863/README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Igor N. Ignashin and Demyan V. Yarmoshik,
"Modifications of the Frank-Wolfe algorithm in the problem of finding an equilibrium distribution
of traffic flows", arXiv:2403.04863 (v1), https://arxiv.org/abs/2403.04863v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2403_04863/README.md.
-/

public import PaperLib.Combinatorics.Network.MultiCommodity
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-!
# Beckmann Traffic Equilibrium Model, BPR Potential, and Shortest-Path Frank-Wolfe Subproblem

This module formalizes the mathematical formulation of the Beckmann traffic assignment model,
Bureau of Public Roads (BPR) edge travel-time functions, the separable Beckmann potential, its
gradient, analytical diagonal Hessian, Lipschitz smoothness on bounded flow sets, variational
inequality characterization of equilibrium flows, and the shortest-path reduction of the
Frank-Wolfe linear subproblem from Ignashin and Yarmoshik, *Modifications of the Frank-Wolfe
algorithm in the problem of finding an equilibrium distribution of traffic flows*
(`arXiv:2403.04863v1`).

## Main declarations

* **Road network, path-flow polytope, and edge-path projection**:
  `Papers.arxiv_2403_04863.RoadEdge` , `Papers.arxiv_2403_04863.originDestPairs` ,
  `Papers.arxiv_2403_04863.ODPathIndex` ,
  `Papers.arxiv_2403_04863.odPathFinset` , `Papers.arxiv_2403_04863.pathFlowPolytope` ,
  `Papers.arxiv_2403_04863.edgePathIncidence` ,
  `Papers.arxiv_2403_04863.edgeFlowMap` ,
  `Papers.arxiv_2403_04863.edgeFlowMap_eq_totalArcFlow_pathFlowToArc` ,
  `Papers.arxiv_2403_04863.nonnegOrthant`, `Papers.arxiv_2403_04863.edgeFlowPolytope`,
  `Papers.arxiv_2403_04863.pathFlowPolytope_nonempty_iff` ,
  `Papers.arxiv_2403_04863.edgeFlowPolytope_nonempty_iff` ,
  `Papers.arxiv_2403_04863.convex_pathFlowPolytope` ,
  `Papers.arxiv_2403_04863.isCompact_pathFlowPolytope` ,
  `Papers.arxiv_2403_04863.convex_edgeFlowPolytope` ,
  `Papers.arxiv_2403_04863.isCompact_edgeFlowPolytope` ,
  `Papers.arxiv_2403_04863.isBounded_edgeFlowPolytope` ,
  `Papers.arxiv_2403_04863.edgeFlowPolytope_nonneg` .
* **BPR travel-time map, Beckmann potential, gradient, and equilibrium**:
  `Papers.arxiv_2403_04863.bprEdgeCost` , `Papers.arxiv_2403_04863.bprTravelTime` ,
  `Papers.arxiv_2403_04863.beckmannEdgePotential` ,
  `Papers.arxiv_2403_04863.beckmannEdgePotential_eq` ,
  `Papers.arxiv_2403_04863.beckmannPotential` ,
  `Papers.arxiv_2403_04863.beckmannPotential_ge_add_inner` ,
  `Papers.arxiv_2403_04863.convexOn_beckmannPotential` ,
  `Papers.arxiv_2403_04863.strictConvexOn_beckmannPotential`,
  `Papers.arxiv_2403_04863.hasFDerivWithinAt_beckmannPotential` ,
  `Papers.arxiv_2403_04863.hasFDerivAt_beckmannPotential` ,
  `Papers.arxiv_2403_04863.exists_isMinOn_beckmannPotential`,
  `Papers.arxiv_2403_04863.exists_isMinOn_beckmannPotential_edgeFlowPolytope`,
  `Papers.arxiv_2403_04863.eq_of_isMinOn_beckmannPotential`,
  `Papers.arxiv_2403_04863.isMinOn_beckmannPotential_iff_variational`.
* **Analytical diagonal Hessian and Lipschitz smoothness**:
  `Papers.arxiv_2403_04863.bprHessianDiag`, `Papers.arxiv_2403_04863.bprHessianCLM`,
  `Papers.arxiv_2403_04863.inner_bprHessianCLM_symm` ,
  `Papers.arxiv_2403_04863.isSymmetric_bprHessianCLM` ,
  `Papers.arxiv_2403_04863.inner_bprHessianCLM_self_nonneg`,
  `Papers.arxiv_2403_04863.inner_bprHessianCLM_self_nonneg_of_pos`,
  `Papers.arxiv_2403_04863.inner_bprHessianCLM_self_pos` ,
  `Papers.arxiv_2403_04863.hasFDerivAt_bprTravelTime` ,
  `Papers.arxiv_2403_04863.bprLipschitzConst` ,
  `Papers.arxiv_2403_04863.lipschitzOnWith_bprTravelTime` ,
  `Papers.arxiv_2403_04863.beckmannPotential_le_add_inner_add_sq`,
  `Papers.arxiv_2403_04863.exists_lipschitz_quad_upper_bound_on_isBounded`,
  `Papers.arxiv_2403_04863.exists_lipschitz_quad_upper_bound_edgeFlowPolytope`.
* **Shortest-path reduction of the Frank-Wolfe linear subproblem**:
  `Papers.arxiv_2403_04863.edgeCostAssignment` ,
  `Papers.arxiv_2403_04863.inner_edgeFlowMap_eq_sum_walkCost` ,
  `Papers.arxiv_2403_04863.exists_shortestPath_isMinOn_edgeFlowPolytope`,
  `Papers.arxiv_2403_04863.exists_nontrivial_beckmann_equilibrium_fin2`.

## Source correspondence

* Problem formulation (`\paragraph{Постановка задачи}`, tags `(Primal)`, `(Beckman)`, `(times)`,
  `(roads)`, `(flows)`, `(origin-destination)`, `(correspondences)`, `(flow on path)`):
  `RoadEdge`, `originDestPairs`, `ODPathIndex`, `pathFlowPolytope`, `edgePathIncidence`,
  `edgeFlowMap`, `edgeFlowPolytope`, `bprEdgeCost`, `bprTravelTime`, `beckmannEdgePotential`,
  `beckmannPotential`.
* Shortest-path solution of `(solve LP)` (`\subparagraph{Frank-Wolfe}`):
  `edgeCostAssignment`, `inner_edgeFlowMap_eq_sum_walkCost`,
  `exists_shortestPath_isMinOn_edgeFlowPolytope`.
* Compactness, bounded diameter, gradient equality $\partial \Psi / \partial f_e = \tau_e(f_e)$,
  and Lipschitz gradient on the flow compactum (`\subparagraph{Frank-Wolfe}`):
  `isCompact_pathFlowPolytope`, `isCompact_edgeFlowPolytope`, `isBounded_edgeFlowPolytope`,
  `hasFDerivWithinAt_beckmannPotential`, `hasFDerivAt_beckmannPotential`,
  `lipschitzOnWith_bprTravelTime`, `beckmannPotential_le_add_inner_add_sq`,
  `exists_lipschitz_quad_upper_bound_on_isBounded`.
* Analytical Hessian $\nabla^2 \Psi(f)$ (`\subparagraph{Conjugate Frank-Wolfe}`):
  `bprHessianDiag`, `bprHessianCLM`, `inner_bprHessianCLM_symm`, `hasFDerivAt_bprTravelTime`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_04863

open Finset Filter
open scoped InnerProductSpace Topology NNReal
/-! ### Road network, origin-destination path polytope, and edge-path projection -/
section RoadNetwork

/-- A directed road edge (arc) in a road network with vertex type `V` and arrow family `Q`,
bundled with its source and target endpoints. -/
abbrev RoadEdge {V : Type*} (Q : V → V → Type*) : Type _ := Σ (u v : V), Q u v

/-- The finite set $OD = \{(i, j) \mid i \in O,\; j \in D\}$ of origin-destination vertex pairs
formed from origin set `O` and destination set `D`. -/
def originDestPairs {V : Type*} (O D : Finset V) : Finset (V × V) := O ×ˢ D
theorem originDestPairs_def {V : Type*} (O D : Finset V) : originDestPairs O D = O ×ˢ D := rfl
@[simp, grind =] theorem mem_originDestPairs {V : Type*} {O D : Finset V} {w : V × V} :
    w ∈ originDestPairs O D ↔ w.1 ∈ O ∧ w.2 ∈ D := Finset.mem_product

/-- Disjoint union $\mathcal{P} = \bigsqcup_{(i, j) \in OD} \mathcal{P}_{i, j}$ of simple directed
paths connecting origin-destination pairs in `originDestPairs O D`. -/
abbrev ODPathIndex {V : Type*} (Q : V → V → Type*) (O D : Finset V) : Type _ :=
  Σ w : {w // w ∈ originDestPairs O D}, TauCeti.SimplePath Q w.1.1 w.1.2

/-- A simple directed path from `s` to `t` exists if and only if a directed walk from `s` to `t`
exists, obtained by cycle deletion along any walk. -/
theorem nonempty_simplePath_iff_nonempty_arrowWalk {V : Type*} {Q : V → V → Type*} {s t : V} :
    Nonempty (TauCeti.SimplePath Q s t) ↔ Nonempty (TauCeti.ArrowWalk Q s t) := by
  refine ⟨fun ⟨p⟩ ↦ ⟨p.1⟩, fun ⟨w⟩ ↦ ?_⟩
  obtain ⟨p, hp, -⟩ := TauCeti.ArrowWalk.exists_isPath_arrows_subset w
  exact ⟨⟨p, hp⟩⟩

/-- `[0, 1]`-valued edge-path incidence indicator $\delta_{e, p}$, equal to `1` if the simple
directed path `p` traverses road edge `e` and `0` otherwise. -/
noncomputable def edgePathIncidence {V : Type*} {Q : V → V → Type*} {s t : V}
    (e : RoadEdge Q) (p : TauCeti.SimplePath Q s t) : ℝ := by
  classical exact if e ∈ p.1.arrows then 1 else 0
theorem edgePathIncidence_def {V : Type*} {Q : V → V → Type*} {s t : V}
    (e : RoadEdge Q) (p : TauCeti.SimplePath Q s t) :
    edgePathIncidence e p = (by classical exact if e ∈ p.1.arrows then 1 else 0) := rfl
@[simp, grind =] theorem edgePathIncidence_of_mem {V : Type*} {Q : V → V → Type*} {s t : V}
    {e : RoadEdge Q} {p : TauCeti.SimplePath Q s t} (he : e ∈ p.1.arrows) :
    edgePathIncidence e p = 1 := by classical simp [edgePathIncidence_def, he]
@[simp, grind =] theorem edgePathIncidence_of_notMem {V : Type*} {Q : V → V → Type*} {s t : V}
    {e : RoadEdge Q} {p : TauCeti.SimplePath Q s t} (he : e ∉ p.1.arrows) :
    edgePathIncidence e p = 0 := by classical simp [edgePathIncidence_def, he]

/-- Every entry of `edgePathIncidence` is nonnegative. -/
theorem edgePathIncidence_nonneg {V : Type*} {Q : V → V → Type*} {s t : V}
    (e : RoadEdge Q) (p : TauCeti.SimplePath Q s t) : 0 ≤ edgePathIncidence e p := by
  classical rw [edgePathIncidence_def]; split_ifs <;> norm_num

/-- Every entry of `edgePathIncidence` is at most `1`. -/
theorem edgePathIncidence_le_one {V : Type*} {Q : V → V → Type*} {s t : V}
    (e : RoadEdge Q) (p : TauCeti.SimplePath Q s t) : edgePathIncidence e p ≤ 1 := by
  classical rw [edgePathIncidence_def]; split_ifs <;> norm_num
end RoadNetwork
section PathPolytope

variable {V : Type*} {Q : V → V → Type*} [Finite V] [∀ u v, Finite (Q u v)]

variable (Q) in
/-- The finite set of all indexed origin-destination simple paths in a finite road network. -/
noncomputable def odPathFinset (O D : Finset V) : Finset (ODPathIndex Q O D) :=
  (Finset.univ : Finset {w // w ∈ originDestPairs O D}).sigma
    fun w ↦ TauCeti.simplePathFinset Q w.1.1 w.1.2
theorem odPathFinset_def (O D : Finset V) :
    odPathFinset Q O D =
      (Finset.univ : Finset {w // w ∈ originDestPairs O D}).sigma
        fun w ↦ TauCeti.simplePathFinset Q w.1.1 w.1.2 := rfl
@[simp] theorem mem_odPathFinset {O D : Finset V} (idx : ODPathIndex Q O D) :
    idx ∈ odPathFinset Q O D := by rcases idx with ⟨w, p⟩; simp [odPathFinset_def]

variable (Q) in
/-- The path-flow polytope
$X = \{x \mid \forall (i, j) \in OD,\; d_{(i, j)} = \sum_{p \in \mathcal{P}_{i, j}} x_p
\;\wedge\; \forall p,\; x_p \ge 0\}$
of nonnegative path flows satisfying all origin-destination demands `d`. -/
def pathFlowPolytope (O D : Finset V) (d : V × V → ℝ) : Set (ODPathIndex Q O D → ℝ) :=
  {x | (∀ w : {w // w ∈ originDestPairs O D},
      d w.1 = ∑ p ∈ TauCeti.simplePathFinset Q w.1.1 w.1.2, x ⟨w, p⟩) ∧
    ∀ idx, 0 ≤ x idx}
theorem pathFlowPolytope_def (O D : Finset V) (d : V × V → ℝ) :
    pathFlowPolytope Q O D d =
      {x | (∀ w : {w // w ∈ originDestPairs O D},
          d w.1 = ∑ p ∈ TauCeti.simplePathFinset Q w.1.1 w.1.2, x ⟨w, p⟩) ∧
        ∀ idx, 0 ≤ x idx} := rfl
@[simp, grind =] theorem mem_pathFlowPolytope {O D : Finset V} {d : V × V → ℝ}
    {x : ODPathIndex Q O D → ℝ} :
    x ∈ pathFlowPolytope Q O D d ↔
      (∀ w : {w // w ∈ originDestPairs O D},
        d w.1 = ∑ p ∈ TauCeti.simplePathFinset Q w.1.1 w.1.2, x ⟨w, p⟩) ∧
      ∀ idx, 0 ≤ x idx := Iff.rfl

/-- Every feasible path flow in `pathFlowPolytope Q O D d` is coordinatewise nonnegative. -/
theorem pathFlowPolytope_nonneg {O D : Finset V} {d : V × V → ℝ} {x : ODPathIndex Q O D → ℝ}
    (hx : x ∈ pathFlowPolytope Q O D d) (idx : ODPathIndex Q O D) : 0 ≤ x idx := hx.2 idx

/-- Every coordinate `x idx` of a feasible path flow is bounded above by the corresponding
origin-destination demand `d idx.1.1`. -/
theorem pathFlowPolytope_le_demand {O D : Finset V} {d : V × V → ℝ} {x : ODPathIndex Q O D → ℝ}
    (hx : x ∈ pathFlowPolytope Q O D d) (idx : ODPathIndex Q O D) : x idx ≤ d idx.1.1 := by
  rcases idx with ⟨w, p⟩
  dsimp only
  rw [hx.1 w]
  exact Finset.single_le_sum (fun q _ ↦ hx.2 ⟨w, q⟩) (TauCeti.mem_simplePathFinset p)

/-- `pathFlowPolytope Q O D d` is nonempty if and only if every origin-destination demand `d w` on
`originDestPairs O D` is nonnegative and every pair with nonzero demand is connected by a directed
walk in `Q`. -/
theorem pathFlowPolytope_nonempty_iff {O D : Finset V} {d : V × V → ℝ} :
    (pathFlowPolytope Q O D d).Nonempty ↔
      ∀ w ∈ originDestPairs O D,
        0 ≤ d w ∧ (d w ≠ 0 → Nonempty (TauCeti.ArrowWalk Q w.1 w.2)) := by
  classical
  constructor
  · rintro ⟨x, hx⟩ w hw
    let wSub : {w // w ∈ originDestPairs O D} := ⟨w, hw⟩
    have hsum : d w = ∑ p ∈ TauCeti.simplePathFinset Q w.1 w.2, x ⟨wSub, p⟩ := hx.1 wSub
    refine ⟨hsum ▸ Finset.sum_nonneg fun p _ ↦ hx.2 ⟨wSub, p⟩, fun hd_ne ↦ ?_⟩
    obtain ⟨p, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum ▸ hd_ne)
    exact ⟨p.1⟩
  · intro hd
    have hchoice : ∀ w : {w // w ∈ originDestPairs O D},
        d w.1 ≠ 0 → Nonempty (TauCeti.SimplePath Q w.1.1 w.1.2) := fun w hne ↦
      nonempty_simplePath_iff_nonempty_arrowWalk.mpr ((hd w.1 w.2).2 hne)
    let x : ODPathIndex Q O D → ℝ := fun ⟨w, p⟩ ↦
      if hne : d w.1 = 0 then (0 : ℝ)
      else if p = (hchoice w hne).some then d w.1 else (0 : ℝ)
    refine ⟨x, fun w ↦ ?_, fun ⟨w, p⟩ ↦ ?_⟩
    · by_cases hne : d w.1 = 0
      · simp only [x, hne, ↓reduceDIte, Finset.sum_const_zero]
      · simp only [x, hne, ↓reduceDIte]
        rw [Finset.sum_ite_eq' (TauCeti.simplePathFinset Q w.1.1 w.1.2) (hchoice w hne).some]
        simp
    · dsimp only [x]
      split_ifs
      · exact le_rfl
      · exact (hd w.1 w.2).1
      · exact le_rfl

/-- Sufficient condition for nonemptiness of `pathFlowPolytope Q O D d`. -/
theorem nonempty_pathFlowPolytope {O D : Finset V} {d : V × V → ℝ}
    (hd : ∀ w ∈ originDestPairs O D,
      0 ≤ d w ∧ (d w ≠ 0 → Nonempty (TauCeti.ArrowWalk Q w.1 w.2))) :
    (pathFlowPolytope Q O D d).Nonempty :=
  pathFlowPolytope_nonempty_iff.mpr hd

/-- The path-flow polytope `pathFlowPolytope Q O D d` is convex. -/
theorem convex_pathFlowPolytope (O D : Finset V) (d : V × V → ℝ) :
    Convex ℝ (pathFlowPolytope Q O D d) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun w ↦ ?_, fun idx ↦ add_nonneg (mul_nonneg ha (hx.2 idx)) (mul_nonneg hb (hy.2 idx))⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← hx.1 w, ← hy.1 w]
  rw [← add_mul, hab, one_mul]

/-- The path-flow polytope `pathFlowPolytope Q O D d` is closed in the product topology. -/
theorem isClosed_pathFlowPolytope (O D : Finset V) (d : V × V → ℝ) :
    IsClosed (pathFlowPolytope Q O D d) := by
  classical
  have hsum_cont : ∀ (w : {w // w ∈ originDestPairs O D})
      (s : Finset (TauCeti.SimplePath Q w.1.1 w.1.2)),
      Continuous (fun x : ODPathIndex Q O D → ℝ ↦ ∑ p ∈ s, x ⟨w, p⟩) := by
    intro w s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert p s hp ih =>
      have heq : (fun x : ODPathIndex Q O D → ℝ ↦ ∑ q ∈ insert p s, x ⟨w, q⟩) =
          fun x ↦ x ⟨w, p⟩ + ∑ q ∈ s, x ⟨w, q⟩ := funext fun _ ↦ Finset.sum_insert hp
      rw [heq]; exact (continuous_apply ⟨w, p⟩).add ih
  have heq : pathFlowPolytope Q O D d =
      (⋂ w : {w // w ∈ originDestPairs O D},
        {x : ODPathIndex Q O D → ℝ |
          d w.1 = ∑ p ∈ TauCeti.simplePathFinset Q w.1.1 w.1.2, x ⟨w, p⟩}) ∩
      (⋂ idx : ODPathIndex Q O D, {x : ODPathIndex Q O D → ℝ | 0 ≤ x idx}) := by
    ext x; simp [pathFlowPolytope_def]
  rw [heq]
  exact (isClosed_iInter fun w ↦ isClosed_eq continuous_const (hsum_cont w _)).inter
    (isClosed_iInter fun idx ↦ isClosed_le continuous_const (continuous_apply idx))

/-- The path-flow polytope `pathFlowPolytope Q O D d` is compact, as a closed subset of the
product box $\prod_{p} [0, d_{w(p)}]$. -/
theorem isCompact_pathFlowPolytope (O D : Finset V) (d : V × V → ℝ) :
    IsCompact (pathFlowPolytope Q O D d) :=
  (isCompact_univ_pi fun idx : ODPathIndex Q O D ↦
      (isCompact_Icc : IsCompact (Set.Icc 0 (d idx.1.1)))).of_isClosed_subset
    (isClosed_pathFlowPolytope O D d) fun _ hx idx _ ↦ ⟨hx.2 idx, pathFlowPolytope_le_demand hx idx⟩

variable (Q) in
/-- The continuous linear edge-path incidence operator
$\Theta : \mathbb{R}^{\mathcal{P}} \to \mathbb{R}^{\mathcal{E}}$ mapping a path-flow vector `x` to
its induced road-edge flow $f_e = (\Theta x)_e = \sum_{p \in \mathcal{P}} \delta_{e, p} x_p$. -/
noncomputable def edgeFlowMap (O D : Finset V) :
    (ODPathIndex Q O D → ℝ) →L[ℝ] EuclideanSpace ℝ (RoadEdge Q) :=
  (EuclideanSpace.equiv (RoadEdge Q) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun e : RoadEdge Q ↦
      ∑ idx ∈ odPathFinset Q O D,
        edgePathIncidence e idx.2 • ContinuousLinearMap.proj (R := ℝ) idx)
theorem edgeFlowMap_def (O D : Finset V) :
    edgeFlowMap Q O D =
      (EuclideanSpace.equiv (RoadEdge Q) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun e : RoadEdge Q ↦
          ∑ idx ∈ odPathFinset Q O D,
            edgePathIncidence e idx.2 • ContinuousLinearMap.proj (R := ℝ) idx) := rfl
@[simp, grind =] theorem edgeFlowMap_apply (O D : Finset V) (x : ODPathIndex Q O D → ℝ)
    (e : RoadEdge Q) :
    edgeFlowMap Q O D x e = ∑ idx ∈ odPathFinset Q O D, edgePathIncidence e idx.2 * x idx := by
  simp [edgeFlowMap_def]

/-- Double-sum expansion of `edgeFlowMap` over origin-destination pairs and simple directed
paths. -/
theorem edgeFlowMap_apply_eq_sum_simplePathFinset (O D : Finset V)
    (x : ODPathIndex Q O D → ℝ) (e : RoadEdge Q) :
    edgeFlowMap Q O D x e =
      ∑ w : {w // w ∈ originDestPairs O D},
        ∑ p ∈ TauCeti.simplePathFinset Q w.1.1 w.1.2,
          edgePathIncidence e p * x ⟨w, p⟩ := by
  rw [edgeFlowMap_apply, odPathFinset_def, Finset.sum_sigma]

/-- **Multi-commodity projection bridge.** On every road edge `⟨u, v, a⟩ : RoadEdge Q`,
`edgeFlowMap Q O D x ⟨u, v, a⟩` coincides with `TauCeti.totalArcFlow` applied to
`TauCeti.pathFlowToArc` of the curried path flow. -/
theorem edgeFlowMap_eq_totalArcFlow_pathFlowToArc (O D : Finset V)
    (x : ODPathIndex Q O D → ℝ) {u v : V} (a : Q u v) :
    edgeFlowMap Q O D x ⟨u, v, a⟩ =
      TauCeti.totalArcFlow
        (TauCeti.pathFlowToArc
          (fun (w : {w // w ∈ originDestPairs O D}) p ↦ x ⟨w, p⟩)) a := by
  classical
  rw [edgeFlowMap_apply_eq_sum_simplePathFinset, TauCeti.totalArcFlow_apply]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [TauCeti.pathFlowToArc_apply_eq_sum_filter, Finset.sum_filter]
  exact Finset.sum_congr rfl fun p _ ↦ by
    by_cases ha : (⟨u, v, a⟩ : RoadEdge Q) ∈ p.1.arrows <;> simp [ha]

variable (Q) in
/-- The feasible road-edge flow polytope $\{f = \Theta x \mid x \in X\} \subseteq
\mathbb{R}^{\mathcal{E}}$ in `EuclideanSpace ℝ (RoadEdge Q)`. -/
noncomputable def edgeFlowPolytope (O D : Finset V) (d : V × V → ℝ) :
    Set (EuclideanSpace ℝ (RoadEdge Q)) :=
  edgeFlowMap Q O D '' pathFlowPolytope Q O D d
theorem edgeFlowPolytope_def (O D : Finset V) (d : V × V → ℝ) :
    edgeFlowPolytope Q O D d = edgeFlowMap Q O D '' pathFlowPolytope Q O D d := rfl
@[simp, grind =] theorem mem_edgeFlowPolytope {O D : Finset V} {d : V × V → ℝ}
    {f : EuclideanSpace ℝ (RoadEdge Q)} :
    f ∈ edgeFlowPolytope Q O D d ↔
      ∃ x ∈ pathFlowPolytope Q O D d, edgeFlowMap Q O D x = f :=
  Set.mem_image _ _ _

/-- `edgeFlowPolytope Q O D d` is nonempty if and only if every origin-destination demand on
`originDestPairs O D` is nonnegative and every pair with nonzero demand is joined by a directed
walk in `Q`. -/
theorem edgeFlowPolytope_nonempty_iff {O D : Finset V} {d : V × V → ℝ} :
    (edgeFlowPolytope Q O D d).Nonempty ↔
      ∀ w ∈ originDestPairs O D,
        0 ≤ d w ∧ (d w ≠ 0 → Nonempty (TauCeti.ArrowWalk Q w.1 w.2)) := by
  rw [edgeFlowPolytope_def, Set.image_nonempty, pathFlowPolytope_nonempty_iff]

/-- Sufficient condition for nonemptiness of `edgeFlowPolytope Q O D d`. -/
theorem nonempty_edgeFlowPolytope {O D : Finset V} {d : V × V → ℝ}
    (hd : ∀ w ∈ originDestPairs O D,
      0 ≤ d w ∧ (d w ≠ 0 → Nonempty (TauCeti.ArrowWalk Q w.1 w.2))) :
    (edgeFlowPolytope Q O D d).Nonempty :=
  edgeFlowPolytope_nonempty_iff.mpr hd

/-- The road-edge flow polytope `edgeFlowPolytope Q O D d` is convex. -/
theorem convex_edgeFlowPolytope (O D : Finset V) (d : V × V → ℝ) :
    Convex ℝ (edgeFlowPolytope Q O D d) :=
  (convex_pathFlowPolytope O D d).linear_image (edgeFlowMap Q O D).toLinearMap

/-- The road-edge flow polytope `edgeFlowPolytope Q O D d` is compact in
`EuclideanSpace ℝ (RoadEdge Q)`. -/
theorem isCompact_edgeFlowPolytope (O D : Finset V) (d : V × V → ℝ) :
    IsCompact (edgeFlowPolytope Q O D d) :=
  (isCompact_pathFlowPolytope O D d).image (edgeFlowMap Q O D).continuous

/-- The road-edge flow polytope `edgeFlowPolytope Q O D d` is closed. -/
theorem isClosed_edgeFlowPolytope (O D : Finset V) (d : V × V → ℝ) :
    IsClosed (edgeFlowPolytope Q O D d) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : ∀ u v, Fintype (Q u v) := fun u v ↦ Fintype.ofFinite (Q u v)
  exact (isCompact_edgeFlowPolytope O D d).isClosed

/-- The road-edge flow polytope `edgeFlowPolytope Q O D d` has bounded diameter in
`EuclideanSpace ℝ (RoadEdge Q)`. -/
theorem isBounded_edgeFlowPolytope (O D : Finset V) (d : V × V → ℝ) :
    Bornology.IsBounded (edgeFlowPolytope Q O D d) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : ∀ u v, Fintype (Q u v) := fun u v ↦ Fintype.ofFinite (Q u v)
  exact (isCompact_edgeFlowPolytope O D d).isBounded

/-- Every feasible edge flow `f ∈ edgeFlowPolytope Q O D d` is nonnegative on every road edge. -/
theorem edgeFlowPolytope_nonneg {O D : Finset V} {d : V × V → ℝ}
    {f : EuclideanSpace ℝ (RoadEdge Q)} (hf : f ∈ edgeFlowPolytope Q O D d)
    (e : RoadEdge Q) : 0 ≤ f e := by
  rcases hf with ⟨x, hx, rfl⟩
  rw [edgeFlowMap_apply]
  exact Finset.sum_nonneg fun idx _ ↦ mul_nonneg (edgePathIncidence_nonneg e idx.2) (hx.2 idx)
end PathPolytope
section NonnegOrthant

/-- The nonnegative orthant $\{f \in \mathbb{R}^{\mathcal{E}} \mid \forall e,\; 0 \le f_e\}$ in
`EuclideanSpace ℝ E`. -/
def nonnegOrthant (E : Type*) : Set (EuclideanSpace ℝ E) := {f | ∀ e, 0 ≤ f e}
theorem nonnegOrthant_def (E : Type*) :
    nonnegOrthant E = {f : EuclideanSpace ℝ E | ∀ e, 0 ≤ f e} := rfl
@[simp, grind =] theorem mem_nonnegOrthant {E : Type*} {f : EuclideanSpace ℝ E} :
    f ∈ nonnegOrthant E ↔ ∀ e, 0 ≤ f e := Iff.rfl

/-- The zero vector belongs to `nonnegOrthant E`. -/
theorem zero_mem_nonnegOrthant (E : Type*) : (0 : EuclideanSpace ℝ E) ∈ nonnegOrthant E :=
  fun _ ↦ le_rfl

/-- The nonnegative orthant `nonnegOrthant E` is convex. -/
theorem convex_nonnegOrthant (E : Type*) : Convex ℝ (nonnegOrthant E) :=
  fun _ hx _ hy _ _ ha hb _ e ↦ add_nonneg (mul_nonneg ha (hx e)) (mul_nonneg hb (hy e))

/-- The nonnegative orthant `nonnegOrthant E` is closed in `EuclideanSpace ℝ E`. -/
theorem isClosed_nonnegOrthant (E : Type*) : IsClosed (nonnegOrthant E) := by
  rw [show nonnegOrthant E = ⋂ e : E, {f : EuclideanSpace ℝ E | 0 ≤ f e} by ext f; simp]
  exact isClosed_iInter fun e ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ e)

/-- The road-edge flow polytope is contained in the nonnegative orthant. -/
theorem edgeFlowPolytope_subset_nonnegOrthant {V : Type*} {Q : V → V → Type*} [Finite V]
    [∀ u v, Finite (Q u v)] (O D : Finset V) (d : V × V → ℝ) :
    edgeFlowPolytope Q O D d ⊆ nonnegOrthant (RoadEdge Q) :=
  fun _ hf e ↦ edgeFlowPolytope_nonneg hf e
end NonnegOrthant
/-! ### BPR travel-time functions and scalar Beckmann edge potential -/
section ScalarBPR

/-- Scalar Bureau of Public Roads (BPR) edge travel-time function
$\tau_e(f_e) = \bar{t}_e \left(1 + \rho (f_e / \bar{f}_e)^{1/\mu}\right)$. -/
noncomputable def bprEdgeCost (tBar fBar ρ μ flow : ℝ) : ℝ :=
  tBar * (1 + ρ * (flow / fBar) ^ (1 / μ))
theorem bprEdgeCost_def (tBar fBar ρ μ flow : ℝ) :
    bprEdgeCost tBar fBar ρ μ flow = tBar * (1 + ρ * (flow / fBar) ^ (1 / μ)) := rfl
@[simp, grind =] theorem bprEdgeCost_zero {tBar fBar ρ μ : ℝ} (hμ : 0 < μ) :
    bprEdgeCost tBar fBar ρ μ 0 = tBar := by
  rw [bprEdgeCost_def, zero_div, Real.zero_rpow (one_div_ne_zero hμ.ne'), mul_zero, add_zero,
    mul_one]

/-- Under nonnegative free-flow time `tBar ≥ 0`, positive capacity `fBar > 0`, `ρ ≥ 0`, and
nonnegative flow `flow ≥ 0`, `bprEdgeCost` is nonnegative. -/
theorem bprEdgeCost_nonneg {tBar fBar ρ μ flow : ℝ} (htBar : 0 ≤ tBar) (hfBar : 0 < fBar)
    (hρ : 0 ≤ ρ) (hflow : 0 ≤ flow) : 0 ≤ bprEdgeCost tBar fBar ρ μ flow := by
  rw [bprEdgeCost_def]
  have hpow : 0 ≤ (flow / fBar) ^ (1 / μ) := Real.rpow_nonneg (div_nonneg hflow hfBar.le) (1 / μ)
  exact mul_nonneg htBar (by linarith [mul_nonneg hρ hpow])

/-- `bprEdgeCost tBar fBar ρ μ` is monotone on `[0, ∞)` when `0 ≤ tBar`, `0 < fBar`, `0 ≤ ρ`, and
`0 < μ`. -/
theorem monotoneOn_bprEdgeCost {tBar fBar ρ μ : ℝ} (htBar : 0 ≤ tBar) (hfBar : 0 < fBar)
    (hρ : 0 ≤ ρ) (hμ : 0 < μ) : MonotoneOn (bprEdgeCost tBar fBar ρ μ) (Set.Ici 0) := by
  intro x hx y _ hxy
  rw [bprEdgeCost_def, bprEdgeCost_def]
  have hpow := Real.rpow_le_rpow (div_nonneg hx hfBar.le)
    (div_le_div_of_nonneg_right hxy hfBar.le) (one_div_nonneg.mpr hμ.le)
  exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hpow hρ]) htBar

/-- `bprEdgeCost tBar fBar ρ μ` is strictly monotone on `[0, ∞)` when `0 < tBar`, `0 < fBar`,
`0 < ρ`, and `0 < μ`. -/
theorem strictMonoOn_bprEdgeCost {tBar fBar ρ μ : ℝ} (htBar : 0 < tBar) (hfBar : 0 < fBar)
    (hρ : 0 < ρ) (hμ : 0 < μ) : StrictMonoOn (bprEdgeCost tBar fBar ρ μ) (Set.Ici 0) := by
  intro x hx y _ hxy
  rw [bprEdgeCost_def, bprEdgeCost_def]
  have hpow := Real.rpow_lt_rpow (div_nonneg hx hfBar.le)
    (div_lt_div_of_pos_right hxy hfBar) (one_div_pos.mpr hμ)
  exact mul_lt_mul_of_pos_left (by linarith [mul_lt_mul_of_pos_left hpow hρ]) htBar

/-- `bprEdgeCost tBar fBar ρ μ` is continuous on `[0, ∞)` when `0 < fBar` and `0 < μ`. -/
theorem continuousOn_bprEdgeCost {tBar fBar ρ μ : ℝ} (hfBar : 0 < fBar) (hμ : 0 < μ) :
    ContinuousOn (bprEdgeCost tBar fBar ρ μ) (Set.Ici 0) := by
  rw [show bprEdgeCost tBar fBar ρ μ =
      fun flow ↦ tBar * (1 + ρ * (flow / fBar) ^ (1 / μ)) from rfl]
  refine continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul ?_))
  exact (continuousOn_id.div continuousOn_const fun _ _ ↦ hfBar.ne').rpow_const fun _ _ ↦
    Or.inr (one_div_nonneg.mpr hμ.le)

/-- Scalar Beckmann edge potential $\sigma_e(f_e) = \int_0^{f_e} \tau_e(z)\,dz$. -/
noncomputable def beckmannEdgePotential (tBar fBar ρ μ flow : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..flow, bprEdgeCost tBar fBar ρ μ z
theorem beckmannEdgePotential_def (tBar fBar ρ μ flow : ℝ) :
    beckmannEdgePotential tBar fBar ρ μ flow =
      ∫ z in (0 : ℝ)..flow, bprEdgeCost tBar fBar ρ μ z := rfl
@[simp, grind =] theorem beckmannEdgePotential_zero (tBar fBar ρ μ : ℝ) :
    beckmannEdgePotential tBar fBar ρ μ 0 = 0 := by simp [beckmannEdgePotential_def]

private noncomputable def beckmannEdgeClosedForm (tBar fBar ρ μ flow : ℝ) : ℝ :=
  tBar * (flow + ρ * fBar / (1 + 1 / μ) * (flow / fBar) ^ (1 + 1 / μ))

private lemma hasDerivAt_beckmannEdgeClosedForm {tBar fBar ρ μ z : ℝ} (hfBar : 0 < fBar)
    (hμ : 0 < μ) :
    HasDerivAt (beckmannEdgeClosedForm tBar fBar ρ μ) (bprEdgeCost tBar fBar ρ μ z) z := by
  unfold beckmannEdgeClosedForm
  have hp : 1 ≤ 1 + 1 / μ := le_add_of_nonneg_right (one_div_nonneg.mpr hμ.le)
  have h1μ : 1 + 1 / μ ≠ 0 := by positivity
  have hdiv : HasDerivAt (fun w : ℝ ↦ w / fBar) (1 / fBar) z :=
    ((hasDerivAt_id z).div_const fBar).congr_deriv (by ring)
  have hrpow : HasDerivAt (fun w : ℝ ↦ (w / fBar) ^ (1 + 1 / μ))
      (((1 + 1 / μ) * (z / fBar) ^ (1 / μ)) * (1 / fBar)) z := by
    have h0 := (Real.hasDerivAt_rpow_const (x := z / fBar) (p := 1 + 1 / μ) (Or.inr hp)).comp
      z hdiv
    exact h0.congr_deriv (by rw [add_sub_cancel_left])
  have hcomb := ((hasDerivAt_id z).add (hrpow.const_mul (ρ * fBar / (1 + 1 / μ)))).const_mul tBar
  refine hcomb.congr_deriv ?_
  rw [bprEdgeCost_def]
  have hfne : fBar ≠ 0 := hfBar.ne'
  field_simp [hfne, h1μ]

/-- **Closed-form evaluation of the scalar Beckmann edge potential.** For `0 < fBar`, `0 < μ`, and
`0 ≤ flow`,
$\int_0^{\mathrm{flow}} \tau_e(z)\,dz = \bar{t}_e \left(\mathrm{flow} +
\frac{\rho \bar{f}_e}{1 + 1/\mu} (\mathrm{flow} / \bar{f}_e)^{1 + 1/\mu}\right)$. -/
theorem beckmannEdgePotential_eq {tBar fBar ρ μ flow : ℝ} (hfBar : 0 < fBar) (hμ : 0 < μ)
    (hflow : 0 ≤ flow) :
    beckmannEdgePotential tBar fBar ρ μ flow =
      tBar * (flow + ρ * fBar / (1 + 1 / μ) * (flow / fBar) ^ (1 + 1 / μ)) := by
  rw [beckmannEdgePotential_def]
  have hcont_f : ContinuousOn (beckmannEdgeClosedForm tBar fBar ρ μ) (Set.Icc 0 flow) :=
    fun _ _ ↦ (hasDerivAt_beckmannEdgeClosedForm hfBar hμ).continuousAt.continuousWithinAt
  have hcont_bpr : ContinuousOn (bprEdgeCost tBar fBar ρ μ) (Set.uIcc 0 flow) := by
    rw [Set.uIcc_of_le hflow]
    exact (continuousOn_bprEdgeCost hfBar hμ).mono fun _ hz ↦ hz.1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hflow hcont_f
    (fun _ _ ↦ hasDerivAt_beckmannEdgeClosedForm hfBar hμ) hcont_bpr.intervalIntegrable]
  have h0 : ((0 : ℝ) / fBar) ^ (1 + 1 / μ) = 0 := by
    rw [zero_div]; exact Real.zero_rpow (by positivity)
  simp only [beckmannEdgeClosedForm, h0, mul_zero, add_zero, sub_zero]

/-- Nonnegativity of `beckmannEdgePotential` for nonnegative parameters and `0 ≤ flow`. -/
theorem beckmannEdgePotential_nonneg {tBar fBar ρ μ flow : ℝ} (htBar : 0 ≤ tBar)
    (hfBar : 0 < fBar) (hρ : 0 ≤ ρ) (hμ : 0 < μ) (hflow : 0 ≤ flow) :
    0 ≤ beckmannEdgePotential tBar fBar ρ μ flow := by
  rw [beckmannEdgePotential_eq hfBar hμ hflow]
  have hpow : 0 ≤ (flow / fBar) ^ (1 + 1 / μ) := Real.rpow_nonneg (div_nonneg hflow hfBar.le) _
  exact mul_nonneg htBar
    (add_nonneg hflow (mul_nonneg (div_nonneg (mul_nonneg hρ hfBar.le) (by positivity)) hpow))

/-- Right-sided / `[0, ∞)` derivative of `beckmannEdgePotential` equals `bprEdgeCost`. -/
theorem hasDerivWithinAt_beckmannEdgePotential {tBar fBar ρ μ flow : ℝ} (hfBar : 0 < fBar)
    (hμ : 0 < μ) (hflow : 0 ≤ flow) :
    HasDerivWithinAt (beckmannEdgePotential tBar fBar ρ μ)
      (bprEdgeCost tBar fBar ρ μ flow) (Set.Ici 0) flow :=
  (hasDerivAt_beckmannEdgeClosedForm hfBar hμ).hasDerivWithinAt.congr
    (fun _ hz ↦ beckmannEdgePotential_eq hfBar hμ (Set.mem_Ici.mp hz))
    (beckmannEdgePotential_eq hfBar hμ hflow)

/-- Full derivative of `beckmannEdgePotential` at any strictly positive flow `0 < flow`. -/
theorem hasDerivAt_beckmannEdgePotential {tBar fBar ρ μ flow : ℝ} (hfBar : 0 < fBar)
    (hμ : 0 < μ) (hflow : 0 < flow) :
    HasDerivAt (beckmannEdgePotential tBar fBar ρ μ)
      (bprEdgeCost tBar fBar ρ μ flow) flow :=
  (hasDerivWithinAt_beckmannEdgePotential hfBar hμ hflow.le).hasDerivAt (Ici_mem_nhds hflow)

/-- `beckmannEdgePotential` is continuous on `[0, ∞)` when `0 < fBar` and `0 < μ`. -/
theorem continuousOn_beckmannEdgePotential {tBar fBar ρ μ : ℝ} (hfBar : 0 < fBar) (hμ : 0 < μ) :
    ContinuousOn (beckmannEdgePotential tBar fBar ρ μ) (Set.Ici 0) :=
  fun _ hz ↦ (hasDerivWithinAt_beckmannEdgePotential hfBar hμ hz).continuousWithinAt

private lemma intervalIntegrable_bprEdgeCost {tBar fBar ρ μ a b : ℝ} (hfBar : 0 < fBar)
    (hμ : 0 < μ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (bprEdgeCost tBar fBar ρ μ) MeasureTheory.volume a b := by
  refine ((continuousOn_bprEdgeCost hfBar hμ).mono fun z hz ↦ ?_).intervalIntegrable
  rcases Set.mem_uIcc.mp hz with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact ha.trans h1
  · exact hb.trans h1

private lemma beckmannEdgePotential_sub_add_mul_eq_integral {tBar fBar ρ μ a b : ℝ}
    (hfBar : 0 < fBar) (hμ : 0 < μ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    beckmannEdgePotential tBar fBar ρ μ b -
        (beckmannEdgePotential tBar fBar ρ μ a + bprEdgeCost tBar fBar ρ μ a * (b - a)) =
      ∫ z in a..b, (bprEdgeCost tBar fBar ρ μ z - bprEdgeCost tBar fBar ρ μ a) := by
  have hint_0a := intervalIntegrable_bprEdgeCost (tBar := tBar) (ρ := ρ) hfBar hμ le_rfl ha
  have hint_ab := intervalIntegrable_bprEdgeCost (tBar := tBar) (ρ := ρ) hfBar hμ ha hb
  have hadj : beckmannEdgePotential tBar fBar ρ μ b - beckmannEdgePotential tBar fBar ρ μ a =
      ∫ z in a..b, bprEdgeCost tBar fBar ρ μ z := by
    rw [beckmannEdgePotential_def, beckmannEdgePotential_def,
      ← intervalIntegral.integral_add_adjacent_intervals hint_0a hint_ab]
    ring
  rw [intervalIntegral.integral_sub hint_ab intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, ← hadj]
  ring

private lemma beckmannEdgePotential_ge_add_mul {tBar fBar ρ μ a b : ℝ} (htBar : 0 ≤ tBar)
    (hfBar : 0 < fBar) (hρ : 0 ≤ ρ) (hμ : 0 < μ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    beckmannEdgePotential tBar fBar ρ μ a +
        bprEdgeCost tBar fBar ρ μ a * (b - a) ≤
      beckmannEdgePotential tBar fBar ρ μ b := by
  rw [← sub_nonneg, beckmannEdgePotential_sub_add_mul_eq_integral hfBar hμ ha hb]
  have hmono := monotoneOn_bprEdgeCost htBar hfBar hρ hμ
  rcases le_total a b with hab | hba
  · exact intervalIntegral.integral_nonneg hab fun _ hz ↦
      sub_nonneg.mpr (hmono ha (ha.trans hz.1) hz.1)
  · rw [intervalIntegral.integral_symm b a, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg hba fun _ hz ↦ by
      simp only [neg_sub]
      exact sub_nonneg.mpr (hmono (hb.trans hz.1) ha hz.2)

private lemma beckmannEdgePotential_gt_add_mul_of_ne {tBar fBar ρ μ a b : ℝ} (htBar : 0 < tBar)
    (hfBar : 0 < fBar) (hρ : 0 < ρ) (hμ : 0 < μ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ b) :
    beckmannEdgePotential tBar fBar ρ μ a +
        bprEdgeCost tBar fBar ρ μ a * (b - a) <
      beckmannEdgePotential tBar fBar ρ μ b := by
  have hsmono := strictMonoOn_bprEdgeCost htBar hfBar hρ hμ
  let m : ℝ := (a + b) / 2
  have hm : 0 ≤ m := by dsimp [m]; linarith
  have h1 := beckmannEdgePotential_ge_add_mul htBar.le hfBar hρ.le hμ ha hm
  have h2 := beckmannEdgePotential_ge_add_mul htBar.le hfBar hρ.le hμ hm hb
  have hdiff : 0 < (bprEdgeCost tBar fBar ρ μ m - bprEdgeCost tBar fBar ρ μ a) * (b - m) := by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact mul_pos (sub_pos.mpr (hsmono ha hm (by dsimp [m]; linarith)))
        (sub_pos.mpr (by dsimp [m]; linarith))
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hsmono hm ha (by dsimp [m]; linarith)))
        (sub_neg.mpr (by dsimp [m]; linarith))
  have hid : b - a = (m - a) + (b - m) := by ring
  calc beckmannEdgePotential tBar fBar ρ μ a + bprEdgeCost tBar fBar ρ μ a * (b - a)
      = beckmannEdgePotential tBar fBar ρ μ a + bprEdgeCost tBar fBar ρ μ a * (m - a) +
          bprEdgeCost tBar fBar ρ μ a * (b - m) := by rw [hid]; ring
    _ ≤ beckmannEdgePotential tBar fBar ρ μ m + bprEdgeCost tBar fBar ρ μ a * (b - m) := by
          linarith
    _ < beckmannEdgePotential tBar fBar ρ μ m + bprEdgeCost tBar fBar ρ μ m * (b - m) := by
          linarith
    _ ≤ beckmannEdgePotential tBar fBar ρ μ b := h2
end ScalarBPR
/-! ### Vector BPR travel time, Beckmann potential, gradient, and equilibrium -/
section VectorBeckmann

variable {E : Type*}

/-- Coordinatewise BPR travel-time vector $\tau(f) = \{\tau_e(f_e)\}_{e \in \mathcal{E}}$ in
`EuclideanSpace ℝ E`. -/
noncomputable def bprTravelTime (tBar fBar : E → ℝ) (ρ μ : ℝ)
    (f : EuclideanSpace ℝ E) : EuclideanSpace ℝ E :=
  (WithLp.equiv 2 (E → ℝ)).symm (fun e ↦ bprEdgeCost (tBar e) (fBar e) ρ μ (f e))
theorem bprTravelTime_def (tBar fBar : E → ℝ) (ρ μ : ℝ) (f : EuclideanSpace ℝ E) :
    bprTravelTime tBar fBar ρ μ f =
      (WithLp.equiv 2 (E → ℝ)).symm (fun e ↦ bprEdgeCost (tBar e) (fBar e) ρ μ (f e)) := rfl
@[simp, grind =] theorem bprTravelTime_apply (tBar fBar : E → ℝ) (ρ μ : ℝ)
    (f : EuclideanSpace ℝ E) (e : E) :
    bprTravelTime tBar fBar ρ μ f e = bprEdgeCost (tBar e) (fBar e) ρ μ (f e) := rfl

/-- At zero flow (for `0 < μ`), `bprTravelTime` equals the free-flow travel-time vector `tBar`. -/
@[simp, grind =] theorem bprTravelTime_zero (tBar fBar : E → ℝ) (ρ : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    bprTravelTime tBar fBar ρ μ 0 = (WithLp.equiv 2 (E → ℝ)).symm tBar := by ext e; simp [hμ]

/-- On `nonnegOrthant E`, `bprTravelTime` takes values in `nonnegOrthant E` under nonnegative
parameters. -/
theorem bprTravelTime_mem_nonnegOrthant {tBar fBar : E → ℝ} {ρ μ : ℝ}
    (htBar : ∀ e, 0 ≤ tBar e) (hfBar : ∀ e, 0 < fBar e) (hρ : 0 ≤ ρ)
    {f : EuclideanSpace ℝ E} (hf : f ∈ nonnegOrthant E) :
    bprTravelTime tBar fBar ρ μ f ∈ nonnegOrthant E :=
  fun e ↦ bprEdgeCost_nonneg (htBar e) (hfBar e) hρ (hf e)
end VectorBeckmann
section FiniteBeckmannPotential
variable {E : Type*} [Fintype E]

/-- Separable Beckmann potential $\Psi(f) = \sum_{e \in \mathcal{E}} \int_0^{f_e} \tau_e(z)\,dz$ on
`EuclideanSpace ℝ E`. -/
noncomputable def beckmannPotential (tBar fBar : E → ℝ) (ρ μ : ℝ) (f : EuclideanSpace ℝ E) : ℝ :=
  ∑ e : E, beckmannEdgePotential (tBar e) (fBar e) ρ μ (f e)
theorem beckmannPotential_def (tBar fBar : E → ℝ) (ρ μ : ℝ) (f : EuclideanSpace ℝ E) :
    beckmannPotential tBar fBar ρ μ f =
      ∑ e : E, beckmannEdgePotential (tBar e) (fBar e) ρ μ (f e) := rfl
@[simp, grind =] theorem beckmannPotential_zero (tBar fBar : E → ℝ) (ρ μ : ℝ) :
    beckmannPotential tBar fBar ρ μ 0 = 0 := by simp [beckmannPotential_def]

/-- Nonnegativity of `beckmannPotential` on `nonnegOrthant E`. -/
theorem beckmannPotential_nonneg {tBar fBar : E → ℝ} {ρ μ : ℝ}
    (htBar : ∀ e, 0 ≤ tBar e) (hfBar : ∀ e, 0 < fBar e) (hρ : 0 ≤ ρ) (hμ : 0 < μ)
    {f : EuclideanSpace ℝ E} (hf : f ∈ nonnegOrthant E) :
    0 ≤ beckmannPotential tBar fBar ρ μ f :=
  Finset.sum_nonneg fun e _ ↦ beckmannEdgePotential_nonneg (htBar e) (hfBar e) hρ hμ (hf e)

/-- **First-order supporting hyperplane inequality for the Beckmann potential.** For any
`x, y ∈ nonnegOrthant E`, $\Psi(x) + \langle \tau(x), y - x \rangle \le \Psi(y)$. -/
theorem beckmannPotential_ge_add_inner {tBar fBar : E → ℝ} {ρ μ : ℝ}
    (htBar : ∀ e, 0 ≤ tBar e) (hfBar : ∀ e, 0 < fBar e) (hρ : 0 ≤ ρ) (hμ : 0 < μ)
    {x y : EuclideanSpace ℝ E} (hx : x ∈ nonnegOrthant E) (hy : y ∈ nonnegOrthant E) :
    beckmannPotential tBar fBar ρ μ x + ⟪bprTravelTime tBar fBar ρ μ x, y - x⟫_ℝ ≤
      beckmannPotential tBar fBar ρ μ y := by
  rw [beckmannPotential_def, beckmannPotential_def, PiLp.inner_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  simpa [mul_comm] using
    beckmannEdgePotential_ge_add_mul (htBar e) (hfBar e) hρ hμ (hx e) (hy e)

/-- **Strict supporting hyperplane inequality for the Beckmann potential.** When `∀ e, 0 < tBar e`
and `0 < ρ`, any distinct `x, y ∈ nonnegOrthant E` satisfy
$\Psi(x) + \langle \tau(x), y - x \rangle < \Psi(y)$. -/
theorem beckmannPotential_gt_add_inner_of_ne {tBar fBar : E → ℝ} {ρ μ : ℝ}
    (htBar : ∀ e, 0 < tBar e) (hfBar : ∀ e, 0 < fBar e) (hρ : 0 < ρ) (hμ : 0 < μ)
    {x y : EuclideanSpace ℝ E} (hx : x ∈ nonnegOrthant E) (hy : y ∈ nonnegOrthant E)
    (hxy : x ≠ y) :
    beckmannPotential tBar fBar ρ μ x + ⟪bprTravelTime tBar fBar ρ μ x, y - x⟫_ℝ <
      beckmannPotential tBar fBar ρ μ y := by
  have hex : ∃ e : E, x e ≠ y e := by
    by_contra hall; push Not at hall; exact hxy (by ext e; exact hall e)
  obtain ⟨e₀, he₀⟩ := hex
  rw [beckmannPotential_def, beckmannPotential_def, PiLp.inner_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun e _ ↦ ?_) ⟨e₀, Finset.mem_univ e₀, ?_⟩
  · simpa [mul_comm] using
      beckmannEdgePotential_ge_add_mul (htBar e).le (hfBar e) hρ.le hμ (hx e) (hy e)
  · simpa [mul_comm] using
      beckmannEdgePotential_gt_add_mul_of_ne (htBar e₀) (hfBar e₀) hρ hμ (hx e₀) (hy e₀) he₀

private lemma convexComb_inner_zero (u x y : EuclideanSpace ℝ E) {a b : ℝ} (hab : a + b = 1) :
    a * ⟪u, x - (a • x + b • y)⟫_ℝ + b * ⟪u, y - (a • x + b • y)⟫_ℝ = 0 := by
  have hcomb : a • (x - (a • x + b • y)) + b • (y - (a • x + b • y)) = 0 := by
    calc a • (x - (a • x + b • y)) + b • (y - (a • x + b • y))
        = (a • x + b • y) - (a + b) • (a • x + b • y) := by rw [smul_sub, smul_sub, add_smul]; abel
      _ = 0 := by rw [hab, one_smul, sub_self]
  rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hcomb, inner_zero_right]

/-- Convexity of `beckmannPotential` on `nonnegOrthant E` when `∀ e, 0 ≤ tBar e`,
`∀ e, 0 < fBar e`, `0 ≤ ρ`, and `0 < μ`. -/
theorem convexOn_beckmannPotential {tBar fBar : E → ℝ} {ρ μ : ℝ}
    (htBar : ∀ e, 0 ≤ tBar e) (hfBar : ∀ e, 0 < fBar e) (hρ : 0 ≤ ρ) (hμ : 0 < μ) :
    ConvexOn ℝ (nonnegOrthant E) (beckmannPotential tBar fBar ρ μ) := by
  refine ⟨convex_nonnegOrthant E, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let z : EuclideanSpace ℝ E := a • x + b • y
  have hz : z ∈ nonnegOrthant E := convex_nonnegOrthant E hx hy ha hb hab
  have hmul_x := mul_le_mul_of_nonneg_left
    (beckmannPotential_ge_add_inner htBar hfBar hρ hμ hz hx) ha
  have hmul_y := mul_le_mul_of_nonneg_left
    (beckmannPotential_ge_add_inner htBar hfBar hρ hμ hz hy) hb
  have hinner := convexComb_inner_zero (bprTravelTime tBar fBar ρ μ z) x y hab
  have hsum : (a + b) * beckmannPotential tBar fBar ρ μ z ≤
      a * beckmannPotential tBar fBar ρ μ x + b * beckmannPotential tBar fBar ρ μ y := by
    linarith
  rw [hab, one_mul] at hsum
  simpa [z, smul_eq_mul] using hsum

/-- Strict convexity of `beckmannPotential` on `nonnegOrthant E` when `∀ e, 0 < tBar e`,
`∀ e, 0 < fBar e`, `0 < ρ`, and `0 < μ`. -/
theorem strictConvexOn_beckmannPotential {tBar fBar : E → ℝ} {ρ μ : ℝ}
    (htBar : ∀ e, 0 < tBar e) (hfBar : ∀ e, 0 < fBar e) (hρ : 0 < ρ) (hμ : 0 < μ) :
    StrictConvexOn ℝ (nonnegOrthant E) (beckmannPotential tBar fBar ρ μ) := by
  refine ⟨convex_nonnegOrthant E, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  let z : EuclideanSpace ℝ E := a • x + b • y
  have hz : z ∈ nonnegOrthant E := convex_nonnegOrthant E hx hy ha.le hb.le hab
  have hzx_ne : z ≠ x := by
    intro h
    have hsub : b • (y - x) = 0 := by
      calc b • (y - x) = z - (a + b) • x := by simp only [z, add_smul, smul_sub]; abel
        _ = 0 := by rw [hab, one_smul, sub_eq_zero.mpr h]
    exact hxy.symm (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left hb.ne'))
  have hzy_ne : z ≠ y := by
    intro h
    have hsub : a • (x - y) = 0 := by
      calc a • (x - y) = z - (a + b) • y := by simp only [z, add_smul, smul_sub]; abel
        _ = 0 := by rw [hab, one_smul, sub_eq_zero.mpr h]
    exact hxy (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left ha.ne'))
  have hmul_x := mul_lt_mul_of_pos_left
    (beckmannPotential_gt_add_inner_of_ne htBar hfBar hρ hμ hz hx hzx_ne) ha
  have hmul_y := mul_lt_mul_of_pos_left
    (beckmannPotential_gt_add_inner_of_ne htBar hfBar hρ hμ hz hy hzy_ne) hb
  have hinner := convexComb_inner_zero (bprTravelTime tBar fBar ρ μ z) x y hab
  have hsum : (a + b) * beckmannPotential tBar fBar ρ μ z <
      a * beckmannPotential tBar fBar ρ μ x + b * beckmannPotential tBar fBar ρ μ y := by
    linarith
  rw [hab, one_mul] at hsum
  simpa [z, smul_eq_mul] using hsum

/-- **Fréchet derivative of `beckmannPotential` within `nonnegOrthant E`.** At every
`f ∈ nonnegOrthant E`, the gradient of $\Psi$ is $\tau(f)$ (`bprTravelTime tBar fBar ρ μ f`). -/
theorem hasFDerivWithinAt_beckmannPotential {tBar fBar : E → ℝ} {ρ μ : ℝ}
    (hfBar : ∀ e, 0 < fBar e) (hμ : 0 < μ) {f : EuclideanSpace ℝ E}
    (hf : f ∈ nonnegOrthant E) :
    HasFDerivWithinAt (beckmannPotential tBar fBar ρ μ)
      (innerSL ℝ (bprTravelTime tBar fBar ρ μ f)) (nonnegOrthant E) f := by
  have hcoord : ∀ e : E,
      HasFDerivWithinAt
        (fun z : EuclideanSpace ℝ E ↦ beckmannEdgePotential (tBar e) (fBar e) ρ μ (z e))
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (bprEdgeCost (tBar e) (fBar e) ρ μ (f e))).comp
            (EuclideanSpace.proj e : EuclideanSpace ℝ E →L[ℝ] ℝ))
        (nonnegOrthant E) f := by
    intro e
    have hd : HasDerivWithinAt (beckmannEdgePotential (tBar e) (fBar e) ρ μ)
        (bprEdgeCost (tBar e) (fBar e) ρ μ (f e)) (Set.Ici 0) (f e) :=
      hasDerivWithinAt_beckmannEdgePotential (hfBar e) hμ (hf e)
    exact hd.hasFDerivWithinAt.comp f
      (EuclideanSpace.proj e : EuclideanSpace ℝ E →L[ℝ] ℝ).hasFDerivWithinAt
      fun z (hz : z ∈ nonnegOrthant E) ↦ hz e
  have hsum := HasFDerivWithinAt.fun_sum fun e (_ : e ∈ (Finset.univ : Finset E)) ↦ hcoord e
  refine hsum.congr_fderiv ?_
  ext v
  simp [PiLp.inner_apply, mul_comm]

/-- `beckmannPotential` is continuous on `nonnegOrthant E` when `∀ e, 0 < fBar e` and `0 < μ`. -/
theorem continuousOn_beckmannPotential {tBar fBar : E → ℝ} {ρ μ : ℝ}
    (hfBar : ∀ e, 0 < fBar e) (hμ : 0 < μ) :
    ContinuousOn (beckmannPotential tBar fBar ρ μ) (nonnegOrthant E) :=
  fun _ hf ↦ (hasFDerivWithinAt_beckmannPotential hfBar hμ hf).continuousWithinAt

/-- **Unrestricted Fréchet derivative of `beckmannPotential` on the positive orthant.** When
`∀ e, 0 < f e`, `beckmannPotential` has Fréchet derivative `innerSL ℝ (bprTravelTime ... f)` at
`f`. -/
theorem hasFDerivAt_beckmannPotential {tBar fBar : E → ℝ} {ρ μ : ℝ}
    (hfBar : ∀ e, 0 < fBar e) (hμ : 0 < μ) {f : EuclideanSpace ℝ E} (hf : ∀ e, 0 < f e) :
    HasFDerivAt (beckmannPotential tBar fBar ρ μ)
      (innerSL ℝ (bprTravelTime tBar fBar ρ μ f)) f := by
  have hnhds : nonnegOrthant E ∈ 𝓝 f := by
    have heq : nonnegOrthant E =
        ⋂ e : E, (EuclideanSpace.proj e : EuclideanSpace ℝ E →L[ℝ] ℝ) ⁻¹' Set.Ici 0 := by
      ext z; simp
    rw [heq, Filter.iInter_mem]
    exact fun e ↦ (EuclideanSpace.proj e : EuclideanSpace ℝ E →L[ℝ] ℝ).continuous.continuousAt
      |>.preimage_mem_nhds (Ici_mem_nhds (hf e))
  exact (hasFDerivWithinAt_beckmannPotential hfBar hμ fun e ↦ (hf e).le).hasFDerivAt hnhds

/-- **Existence of a Beckmann minimizer on any nonempty compact subset of `nonnegOrthant E`.** -/
theorem exists_isMinOn_beckmannPotential {tBar fBar : E → ℝ} {ρ μ : ℝ}
    (hfBar : ∀ e, 0 < fBar e) (hμ : 0 < μ) {C : Set (EuclideanSpace ℝ E)}
    (hC : C ⊆ nonnegOrthant E) (hne : C.Nonempty) (hcomp : IsCompact C) :
    ∃ fStar ∈ C, IsMinOn (beckmannPotential tBar fBar ρ μ) C fStar :=
  hcomp.exists_isMinOn hne ((continuousOn_beckmannPotential hfBar hμ).mono hC)

/-- **Existence of a Beckmann traffic equilibrium on `edgeFlowPolytope Q O D d`.** -/
theorem exists_isMinOn_beckmannPotential_edgeFlowPolytope {V : Type*} {Q : V → V → Type*}
    [Fintype V] [∀ u v, Fintype (Q u v)] {O D : Finset V} {d : V × V → ℝ}
    {tBar fBar : RoadEdge Q → ℝ} {ρ μ : ℝ} (hfBar : ∀ e, 0 < fBar e) (hμ : 0 < μ)
    (hd : ∀ w ∈ originDestPairs O D,
      0 ≤ d w ∧ (d w ≠ 0 → Nonempty (TauCeti.ArrowWalk Q w.1 w.2))) :
    ∃ fStar ∈ edgeFlowPolytope Q O D d,
      IsMinOn (beckmannPotential tBar fBar ρ μ) (edgeFlowPolytope Q O D d) fStar :=
  exists_isMinOn_beckmannPotential hfBar hμ
    (edgeFlowPolytope_subset_nonnegOrthant O D d)
    (nonempty_edgeFlowPolytope hd)
    (isCompact_edgeFlowPolytope O D d)

/-- **Uniqueness of the Beckmann minimizer** on any convex subset `C ⊆ nonnegOrthant E` when
`∀ e, 0 < tBar e`, `∀ e, 0 < fBar e`, `0 < ρ`, and `0 < μ`. -/
theorem eq_of_isMinOn_beckmannPotential {tBar fBar : E → ℝ} {ρ μ : ℝ}
    (htBar : ∀ e, 0 < tBar e) (hfBar : ∀ e, 0 < fBar e) (hρ : 0 < ρ) (hμ : 0 < μ)
    {C : Set (EuclideanSpace ℝ E)} (hC : C ⊆ nonnegOrthant E) (hconv : Convex ℝ C)
    {f₁ f₂ : EuclideanSpace ℝ E} (hf₁ : f₁ ∈ C) (hf₂ : f₂ ∈ C)
    (hmin₁ : IsMinOn (beckmannPotential tBar fBar ρ μ) C f₁)
    (hmin₂ : IsMinOn (beckmannPotential tBar fBar ρ μ) C f₂) :
    f₁ = f₂ := by
  by_contra hne
  let mid : EuclideanSpace ℝ E := (1 / 2 : ℝ) • f₁ + (1 / 2 : ℝ) • f₂
  have hmid_mem : mid ∈ C := hconv hf₁ hf₂ (by norm_num) (by norm_num) (by norm_num)
  have hstrict : beckmannPotential tBar fBar ρ μ mid <
      (1 / 2 : ℝ) • beckmannPotential tBar fBar ρ μ f₁ +
        (1 / 2 : ℝ) • beckmannPotential tBar fBar ρ μ f₂ :=
    (strictConvexOn_beckmannPotential htBar hfBar hρ hμ).2
      (hC hf₁) (hC hf₂) hne (by norm_num) (by norm_num) (by norm_num)
  have hle₁ : beckmannPotential tBar fBar ρ μ f₁ ≤ beckmannPotential tBar fBar ρ μ mid :=
    hmin₁ hmid_mem
  have hle₂ : beckmannPotential tBar fBar ρ μ f₂ ≤ beckmannPotential tBar fBar ρ μ mid :=
    hmin₂ hmid_mem
  simp only [smul_eq_mul] at hstrict
  linarith

/-- **Variational-inequality characterization of Beckmann equilibrium.** On any convex set
`C ⊆ nonnegOrthant E`, `fStar ∈ C` minimizes `beckmannPotential` on `C` if and only if
$\langle \tau(f^*), y - f^* \rangle \ge 0$ for all $y \in C$. -/
theorem isMinOn_beckmannPotential_iff_variational {tBar fBar : E → ℝ} {ρ μ : ℝ}
    (htBar : ∀ e, 0 ≤ tBar e) (hfBar : ∀ e, 0 < fBar e) (hρ : 0 ≤ ρ) (hμ : 0 < μ)
    {C : Set (EuclideanSpace ℝ E)} (hC : C ⊆ nonnegOrthant E) (hconv : Convex ℝ C)
    {fStar : EuclideanSpace ℝ E} (hfStar : fStar ∈ C) :
    IsMinOn (beckmannPotential tBar fBar ρ μ) C fStar ↔
      ∀ y ∈ C, 0 ≤ ⟪bprTravelTime tBar fBar ρ μ fStar, y - fStar⟫_ℝ := by
  constructor
  · intro hmin y hy
    let γ : ℝ → EuclideanSpace ℝ E := fun t ↦ (1 - t) • fStar + t • y
    have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ C := fun t ht ↦
      hconv hfStar hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hγ0 : γ 0 = fStar := by simp [γ]
    have hγ_der : HasDerivAt γ (y - fStar) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) • fStar) ((-1 : ℝ) • fStar) 0 :=
        (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)).smul_const fStar).congr_deriv
          (by simp)
      have h2 : HasDerivAt (fun t : ℝ ↦ t • y) ((1 : ℝ) • y) 0 := (hasDerivAt_id 0).smul_const y
      exact (h1.add h2).congr_deriv (by simp [sub_eq_add_neg, add_comm])
    have hcomp : HasDerivWithinAt (beckmannPotential tBar fBar ρ μ ∘ γ)
        ⟪bprTravelTime tBar fBar ρ μ fStar, y - fStar⟫_ℝ (Set.Icc 0 1) 0 := by
      have hfd := hasFDerivWithinAt_beckmannPotential (tBar := tBar) (ρ := ρ) hfBar hμ (hC hfStar)
      exact ((hγ0 ▸ hfd).comp_hasDerivWithinAt 0 hγ_der.hasDerivWithinAt
        fun t ht ↦ hC (hγ_mem t ht)).congr_deriv (by simp [hγ0])
    have hcomp_Ioi : HasDerivWithinAt (beckmannPotential tBar fBar ρ μ ∘ γ)
        ⟪bprTravelTime tBar fBar ρ μ fStar, y - fStar⟫_ℝ (Set.Ioi 0) 0 :=
      hcomp.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT zero_lt_one)
    have htend := hasDerivWithinAt_iff_tendsto_slope.mp hcomp_Ioi
    have hpos : ∀ᶠ t in 𝓝[Set.Ioi 0 \ {0}] (0 : ℝ),
        0 ≤ slope (beckmannPotential tBar fBar ρ μ ∘ γ) 0 t := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [Iio_mem_nhds zero_lt_one] with t ht1 ht0
      rw [slope_def_module, sub_zero]
      refine smul_nonneg (inv_nonneg.mpr ht0.1.le) ?_
      simp only [Function.comp_apply, hγ0, sub_nonneg]
      exact hmin (hγ_mem t ⟨ht0.1.le, ht1.le⟩)
    have hset : Set.Ioi (0 : ℝ) \ {0} = Set.Ioi 0 := by ext x; simp
    have hne : (𝓝[Set.Ioi 0 \ {0}] (0 : ℝ)).NeBot := by rw [hset]; infer_instance
    exact ge_of_tendsto htend hpos
  · intro hvi y hy
    change beckmannPotential tBar fBar ρ μ fStar ≤ beckmannPotential tBar fBar ρ μ y
    linarith [beckmannPotential_ge_add_inner htBar hfBar hρ hμ (hC hfStar) (hC hy), hvi y hy]
end FiniteBeckmannPotential
/-! ### Analytical diagonal Hessian and Lipschitz gradient smoothness -/
section HessianAndSmoothness

/-- Analytical diagonal entry of the Beckmann Hessian $\nabla^2 \Psi(f)$:
$\tau_e'(f_e) = \frac{\bar{t}_e \rho}{\mu \bar{f}_e} (f_e / \bar{f}_e)^{1/\mu - 1}$. -/
noncomputable def bprHessianDiag (tBar fBar ρ μ flow : ℝ) : ℝ :=
  tBar * ρ / (μ * fBar) * (flow / fBar) ^ (1 / μ - 1)
theorem bprHessianDiag_def (tBar fBar ρ μ flow : ℝ) :
    bprHessianDiag tBar fBar ρ μ flow =
      tBar * ρ / (μ * fBar) * (flow / fBar) ^ (1 / μ - 1) := rfl

/-- Nonnegativity of `bprHessianDiag` on `[0, ∞)` when `0 < μ ≤ 1` (so `1 / μ - 1 ≥ 0`). -/
theorem bprHessianDiag_nonneg {tBar fBar ρ μ flow : ℝ} (htBar : 0 ≤ tBar) (hfBar : 0 < fBar)
    (hρ : 0 ≤ ρ) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hflow : 0 ≤ flow) :
    0 ≤ bprHessianDiag tBar fBar ρ μ flow := by
  rw [bprHessianDiag_def]
  have hpow : 0 ≤ (flow / fBar) ^ (1 / μ - 1) := by
    rcases eq_or_lt_of_le hflow with rfl | hpos
    · rw [zero_div]
      rcases eq_or_lt_of_le hμ1 with rfl | hlt
      · norm_num
      · rw [Real.zero_rpow (sub_pos.mpr (one_lt_one_div hμ hlt)).ne']
    · exact (Real.rpow_pos_of_pos (div_pos hpos hfBar) _).le
  exact mul_nonneg (div_nonneg (mul_nonneg htBar hρ) (mul_pos hμ hfBar).le) hpow

/-- Nonnegativity of `bprHessianDiag` at strictly positive flow `0 < flow` for all `0 < μ`. -/
theorem bprHessianDiag_nonneg_of_pos {tBar fBar ρ μ flow : ℝ} (htBar : 0 ≤ tBar)
    (hfBar : 0 < fBar) (hρ : 0 ≤ ρ) (hμ : 0 < μ) (hflow : 0 < flow) :
    0 ≤ bprHessianDiag tBar fBar ρ μ flow :=
  mul_nonneg (div_nonneg (mul_nonneg htBar hρ) (mul_pos hμ hfBar).le)
    (Real.rpow_pos_of_pos (div_pos hflow hfBar) _).le

/-- Strict positivity of `bprHessianDiag` when `0 < tBar`, `0 < fBar`, `0 < ρ`, `0 < μ`, and
`0 < flow`. -/
theorem bprHessianDiag_pos {tBar fBar ρ μ flow : ℝ} (htBar : 0 < tBar) (hfBar : 0 < fBar)
    (hρ : 0 < ρ) (hμ : 0 < μ) (hflow : 0 < flow) :
    0 < bprHessianDiag tBar fBar ρ μ flow :=
  mul_pos (div_pos (mul_pos htBar hρ) (mul_pos hμ hfBar))
    (Real.rpow_pos_of_pos (div_pos hflow hfBar) _)

/-- Monotonicity of `bprHessianDiag` on `[0, ∞)` when `0 < μ ≤ 1`. -/
theorem bprHessianDiag_mono {tBar fBar ρ μ a b : ℝ} (htBar : 0 ≤ tBar) (hfBar : 0 < fBar)
    (hρ : 0 ≤ ρ) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (ha : 0 ≤ a) (hab : a ≤ b) :
    bprHessianDiag tBar fBar ρ μ a ≤ bprHessianDiag tBar fBar ρ μ b := by
  rw [bprHessianDiag_def, bprHessianDiag_def]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (div_nonneg ha hfBar.le) (div_le_div_of_nonneg_right hab hfBar.le)
      (sub_nonneg.mpr (one_le_one_div hμ hμ1)))
    (div_nonneg (mul_nonneg htBar hρ) (mul_pos hμ hfBar).le)

private lemma hasDerivAt_bprEdgeCost_aux {tBar fBar ρ μ flow : ℝ} (hfBar : 0 < fBar) (hμ : 0 < μ)
    (hcond : flow / fBar ≠ 0 ∨ 1 ≤ 1 / μ) :
    HasDerivAt (bprEdgeCost tBar fBar ρ μ) (bprHessianDiag tBar fBar ρ μ flow) flow := by
  unfold bprEdgeCost
  have hdiv : HasDerivAt (fun w : ℝ ↦ w / fBar) (1 / fBar) flow :=
    ((hasDerivAt_id flow).div_const fBar).congr_deriv (by ring)
  have h0 := (Real.hasDerivAt_rpow_const (x := flow / fBar) (p := 1 / μ) hcond).comp flow hdiv
  have hrpow : HasDerivAt (fun w : ℝ ↦ (w / fBar) ^ (1 / μ))
      (1 / μ * (flow / fBar) ^ (1 / μ - 1) * (1 / fBar)) flow := h0
  have hcomb := ((hasDerivAt_const flow (1 : ℝ)).add (hrpow.const_mul ρ)).const_mul tBar
  refine hcomb.congr_deriv ?_
  rw [bprHessianDiag_def]
  have hfne : fBar ≠ 0 := hfBar.ne'
  have hμne : μ ≠ 0 := hμ.ne'
  field_simp [hfne, hμne]
  ring

/-- Scalar derivative of `bprEdgeCost` at any positive flow `0 < flow`. -/
theorem hasDerivAt_bprEdgeCost {tBar fBar ρ μ flow : ℝ} (hfBar : 0 < fBar) (hμ : 0 < μ)
    (hflow : 0 < flow) :
    HasDerivAt (bprEdgeCost tBar fBar ρ μ) (bprHessianDiag tBar fBar ρ μ flow) flow :=
  hasDerivAt_bprEdgeCost_aux hfBar hμ (Or.inl (div_pos hflow hfBar).ne')

/-- Right-hand / `[0, ∞)` scalar derivative of `bprEdgeCost` at every `flow ≥ 0` (including
`flow = 0`) when `0 < μ ≤ 1`. -/
theorem hasDerivWithinAt_bprEdgeCost_Ici {tBar fBar ρ μ flow : ℝ} (hfBar : 0 < fBar)
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hflow : 0 ≤ flow) :
    HasDerivWithinAt (bprEdgeCost tBar fBar ρ μ)
      (bprHessianDiag tBar fBar ρ μ flow) (Set.Ici 0) flow := by
  rcases eq_or_lt_of_le hflow with rfl | hpos
  · exact (hasDerivAt_bprEdgeCost_aux hfBar hμ (Or.inr (one_le_one_div hμ hμ1))).hasDerivWithinAt
  · exact (hasDerivAt_bprEdgeCost hfBar hμ hpos).hasDerivWithinAt

/-- Analytical diagonal Hessian operator $\nabla^2 \Psi(f) : \mathbb{R}^{\mathcal{E}}
\toL[\mathbb{R}] \mathbb{R}^{\mathcal{E}}$ scaling coordinate `e` by
`bprHessianDiag (tBar e) (fBar e) ρ μ (f e)`. -/
noncomputable def bprHessianCLM {E : Type*} (tBar fBar : E → ℝ) (ρ μ : ℝ)
    (f : EuclideanSpace ℝ E) : EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E :=
  (EuclideanSpace.equiv E ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun e : E ↦
      bprHessianDiag (tBar e) (fBar e) ρ μ (f e) •
        (EuclideanSpace.proj e : EuclideanSpace ℝ E →L[ℝ] ℝ))
theorem bprHessianCLM_def {E : Type*} (tBar fBar : E → ℝ) (ρ μ : ℝ) (f : EuclideanSpace ℝ E) :
    bprHessianCLM tBar fBar ρ μ f =
      (EuclideanSpace.equiv E ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun e : E ↦
          bprHessianDiag (tBar e) (fBar e) ρ μ (f e) •
            (EuclideanSpace.proj e : EuclideanSpace ℝ E →L[ℝ] ℝ)) := rfl
@[simp, grind =] theorem bprHessianCLM_apply {E : Type*} (tBar fBar : E → ℝ) (ρ μ : ℝ)
    (f v : EuclideanSpace ℝ E) (e : E) :
    bprHessianCLM tBar fBar ρ μ f v e =
      bprHessianDiag (tBar e) (fBar e) ρ μ (f e) * v e := by simp [bprHessianCLM_def]

/-- **Analytical Fréchet derivative of `bprTravelTime` (Hessian of `beckmannPotential`).** When
`∀ e, 0 < fBar e`, `0 < μ`, and `∀ e, 0 < f e`, the Fréchet derivative of $\tau$ at $f$ is
`bprHessianCLM tBar fBar ρ μ f`. -/
theorem hasFDerivAt_bprTravelTime {E : Type*} [Finite E] {tBar fBar : E → ℝ} {ρ μ : ℝ}
    (hfBar : ∀ e, 0 < fBar e) (hμ : 0 < μ) {f : EuclideanSpace ℝ E} (hf : ∀ e, 0 < f e) :
    HasFDerivAt (bprTravelTime tBar fBar ρ μ) (bprHessianCLM tBar fBar ρ μ f) f := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  let φ : E → EuclideanSpace ℝ E → ℝ := fun e z ↦ bprEdgeCost (tBar e) (fBar e) ρ μ (z e)
  have hpi : HasFDerivAt (fun z : EuclideanSpace ℝ E ↦ fun e : E ↦ φ e z)
      (ContinuousLinearMap.pi fun e : E ↦
        bprHessianDiag (tBar e) (fBar e) ρ μ (f e) •
          (EuclideanSpace.proj e : EuclideanSpace ℝ E →L[ℝ] ℝ)) f := by
    refine hasFDerivAt_pi.mpr fun e ↦ ?_
    have h1 := (hasDerivAt_bprEdgeCost (tBar := tBar e) (ρ := ρ) (hfBar e) hμ (hf e)).hasFDerivAt
    have h2 := h1.comp f (EuclideanSpace.proj e : EuclideanSpace ℝ E →L[ℝ] ℝ).hasFDerivAt
    refine h2.congr_fderiv ?_
    ext v
    simp [mul_comm]
  exact (EuclideanSpace.equiv E ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp f hpi
section FintypeHessianInner

variable {E : Type*} [Fintype E]

/-- Self-adjointness of `bprHessianCLM` with respect to the Euclidean inner product. -/
theorem inner_bprHessianCLM_symm (tBar fBar : E → ℝ) (ρ μ : ℝ)
    (f u v : EuclideanSpace ℝ E) :
    ⟪u, bprHessianCLM tBar fBar ρ μ f v⟫_ℝ = ⟪bprHessianCLM tBar fBar ρ μ f u, v⟫_ℝ := by
  simp only [PiLp.inner_apply, bprHessianCLM_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `bprHessianCLM` is a symmetric linear operator on `EuclideanSpace ℝ E`. -/
theorem isSymmetric_bprHessianCLM (tBar fBar : E → ℝ) (ρ μ : ℝ) (f : EuclideanSpace ℝ E) :
    (bprHessianCLM tBar fBar ρ μ f).toLinearMap.IsSymmetric :=
  fun u v ↦ (inner_bprHessianCLM_symm tBar fBar ρ μ f u v).symm

/-- Positive semidefiniteness of `bprHessianCLM` on `nonnegOrthant E` when `0 < μ ≤ 1`. -/
theorem inner_bprHessianCLM_self_nonneg {tBar fBar : E → ℝ} {ρ μ : ℝ}
    (htBar : ∀ e, 0 ≤ tBar e) (hfBar : ∀ e, 0 < fBar e) (hρ : 0 ≤ ρ) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    {f : EuclideanSpace ℝ E} (hf : f ∈ nonnegOrthant E) (u : EuclideanSpace ℝ E) :
    0 ≤ ⟪u, bprHessianCLM tBar fBar ρ μ f u⟫_ℝ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_nonneg fun e _ ↦ ?_
  simp only [bprHessianCLM_apply, RCLike.inner_apply, conj_trivial]
  have hd := bprHessianDiag_nonneg (htBar e) (hfBar e) hρ hμ hμ1 (hf e)
  linarith [mul_nonneg hd (mul_self_nonneg (u e)),
    show bprHessianDiag (tBar e) (fBar e) ρ μ (f e) * u e * u e =
      bprHessianDiag (tBar e) (fBar e) ρ μ (f e) * (u e * u e) by ring]

/-- Positive semidefiniteness of `bprHessianCLM` on strictly positive flows `∀ e, 0 < f e` for all
`0 < μ`. -/
theorem inner_bprHessianCLM_self_nonneg_of_pos {tBar fBar : E → ℝ} {ρ μ : ℝ}
    (htBar : ∀ e, 0 ≤ tBar e) (hfBar : ∀ e, 0 < fBar e) (hρ : 0 ≤ ρ) (hμ : 0 < μ)
    {f : EuclideanSpace ℝ E} (hf : ∀ e, 0 < f e) (u : EuclideanSpace ℝ E) :
    0 ≤ ⟪u, bprHessianCLM tBar fBar ρ μ f u⟫_ℝ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_nonneg fun e _ ↦ ?_
  simp only [bprHessianCLM_apply, RCLike.inner_apply, conj_trivial]
  have hd := bprHessianDiag_nonneg_of_pos (htBar e) (hfBar e) hρ hμ (hf e)
  linarith [mul_nonneg hd (mul_self_nonneg (u e)),
    show bprHessianDiag (tBar e) (fBar e) ρ μ (f e) * u e * u e =
      bprHessianDiag (tBar e) (fBar e) ρ μ (f e) * (u e * u e) by ring]

/-- Strict positive definiteness of `bprHessianCLM` at strictly positive flows when
`∀ e, 0 < tBar e`, `∀ e, 0 < fBar e`, `0 < ρ`, `0 < μ`, and `u ≠ 0`. -/
theorem inner_bprHessianCLM_self_pos {tBar fBar : E → ℝ} {ρ μ : ℝ}
    (htBar : ∀ e, 0 < tBar e) (hfBar : ∀ e, 0 < fBar e) (hρ : 0 < ρ) (hμ : 0 < μ)
    {f : EuclideanSpace ℝ E} (hf : ∀ e, 0 < f e) {u : EuclideanSpace ℝ E} (hu : u ≠ 0) :
    0 < ⟪u, bprHessianCLM tBar fBar ρ μ f u⟫_ℝ := by
  have hex : ∃ e : E, u e ≠ 0 := by
    by_contra hall; push Not at hall; exact hu (by ext e; exact hall e)
  obtain ⟨e₀, he₀⟩ := hex
  rw [PiLp.inner_apply]
  refine Finset.sum_pos' (fun e _ ↦ ?_) ⟨e₀, Finset.mem_univ e₀, ?_⟩
  · simp only [bprHessianCLM_apply, RCLike.inner_apply, conj_trivial]
    have hd := (bprHessianDiag_pos (htBar e) (hfBar e) hρ hμ (hf e)).le
    linarith [mul_nonneg hd (mul_self_nonneg (u e)),
      show bprHessianDiag (tBar e) (fBar e) ρ μ (f e) * u e * u e =
        bprHessianDiag (tBar e) (fBar e) ρ μ (f e) * (u e * u e) by ring]
  · simp only [bprHessianCLM_apply, RCLike.inner_apply, conj_trivial]
    have hd := bprHessianDiag_pos (htBar e₀) (hfBar e₀) hρ hμ (hf e₀)
    linarith [mul_pos hd (mul_self_pos.mpr he₀),
      show bprHessianDiag (tBar e₀) (fBar e₀) ρ μ (f e₀) * u e₀ * u e₀ =
        bprHessianDiag (tBar e₀) (fBar e₀) ρ μ (f e₀) * (u e₀ * u e₀) by ring]

/-- Explicit Lipschitz modulus $\max_{e \in \mathcal{E}} \max(0, \tau_e'(R))$ for `bprTravelTime` on
the box $\{f \in \mathbb{R}_+^{\mathcal{E}} \mid \forall e,\; f_e \le R\}$. -/
noncomputable def bprLipschitzConst (tBar fBar : E → ℝ) (ρ μ R : ℝ) : ℝ :=
  ↑((Finset.univ : Finset E).sup fun e ↦ Real.toNNReal (bprHessianDiag (tBar e) (fBar e) ρ μ R))
theorem bprLipschitzConst_def (tBar fBar : E → ℝ) (ρ μ R : ℝ) :
    bprLipschitzConst tBar fBar ρ μ R =
      ↑((Finset.univ : Finset E).sup
        fun e ↦ Real.toNNReal (bprHessianDiag (tBar e) (fBar e) ρ μ R)) := rfl

/-- `bprLipschitzConst` is always nonnegative. -/
theorem bprLipschitzConst_nonneg (tBar fBar : E → ℝ) (ρ μ R : ℝ) :
    0 ≤ bprLipschitzConst tBar fBar ρ μ R := NNReal.coe_nonneg _

/-- Every diagonal Hessian entry at `R` is bounded above by `bprLipschitzConst tBar fBar ρ μ R`. -/
theorem bprHessianDiag_le_bprLipschitzConst (tBar fBar : E → ℝ) (ρ μ R : ℝ) (e : E) :
    bprHessianDiag (tBar e) (fBar e) ρ μ R ≤ bprLipschitzConst tBar fBar ρ μ R :=
  (Real.le_coe_toNNReal _).trans
    (NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun e' ↦
      Real.toNNReal (bprHessianDiag (tBar e') (fBar e') ρ μ R)) (Finset.mem_univ e)))

private lemma abs_bprEdgeCost_sub_le {tBar fBar ρ μ R a b : ℝ} (htBar : 0 ≤ tBar)
    (hfBar : 0 < fBar) (hρ : 0 ≤ ρ) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (ha : a ∈ Set.Icc 0 R) (hb : b ∈ Set.Icc 0 R) :
    |bprEdgeCost tBar fBar ρ μ b - bprEdgeCost tBar fBar ρ μ a| ≤
      bprHessianDiag tBar fBar ρ μ R * |b - a| := by
  have hder : ∀ z ∈ Set.Icc 0 R,
      HasDerivWithinAt (bprEdgeCost tBar fBar ρ μ)
        (bprHessianDiag tBar fBar ρ μ z) (Set.Icc 0 R) z :=
    fun _ hz ↦ (hasDerivWithinAt_bprEdgeCost_Ici hfBar hμ hμ1 hz.1).mono Set.Icc_subset_Ici_self
  have hbd : ∀ z ∈ Set.Icc 0 R,
      ‖bprHessianDiag tBar fBar ρ μ z‖ ≤ bprHessianDiag tBar fBar ρ μ R := fun _ hz ↦ by
    rw [Real.norm_of_nonneg (bprHessianDiag_nonneg htBar hfBar hρ hμ hμ1 hz.1)]
    exact bprHessianDiag_mono htBar hfBar hρ hμ hμ1 hz.1 hz.2
  simpa only [Real.norm_eq_abs] using
    (convex_Icc 0 R).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd ha hb

/-- Euclidean norm Lipschitz bound for `bprTravelTime` on $\{f \in \mathbb{R}_+^{\mathcal{E}} \mid
\forall e,\; f_e \le R\}$ when `0 < μ ≤ 1`. -/
theorem norm_bprTravelTime_sub_le {tBar fBar : E → ℝ} {ρ μ R : ℝ}
    (htBar : ∀ e, 0 ≤ tBar e) (hfBar : ∀ e, 0 < fBar e) (hρ : 0 ≤ ρ) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    {x y : EuclideanSpace ℝ E}
    (hx : x ∈ {f ∈ nonnegOrthant E | ∀ e, f e ≤ R})
    (hy : y ∈ {f ∈ nonnegOrthant E | ∀ e, f e ≤ R}) :
    ‖bprTravelTime tBar fBar ρ μ y - bprTravelTime tBar fBar ρ μ x‖ ≤
      bprLipschitzConst tBar fBar ρ μ R * ‖y - x‖ := by
  let L := bprLipschitzConst tBar fBar ρ μ R
  have hL : 0 ≤ L := bprLipschitzConst_nonneg tBar fBar ρ μ R
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  have hcoord : |bprEdgeCost (tBar e) (fBar e) ρ μ (y e) -
      bprEdgeCost (tBar e) (fBar e) ρ μ (x e)| ≤ L * |y e - x e| :=
    (abs_bprEdgeCost_sub_le (htBar e) (hfBar e) hρ hμ hμ1
      ⟨hx.1 e, hx.2 e⟩ ⟨hy.1 e, hy.2 e⟩).trans
      (mul_le_mul_of_nonneg_right (bprHessianDiag_le_bprLipschitzConst tBar fBar ρ μ R e)
        (abs_nonneg _))
  have hsq := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hL (abs_nonneg _))).mpr hcoord
  simpa only [PiLp.sub_apply, bprTravelTime_apply, Real.norm_eq_abs, mul_pow] using hsq

/-- `LipschitzOnWith` bound for `bprTravelTime` with constant `bprLipschitzConst tBar fBar ρ μ R`
on $\{f \in \mathbb{R}_+^{\mathcal{E}} \mid \forall e,\; f_e \le R\}$ when `0 < μ ≤ 1`. -/
theorem lipschitzOnWith_bprTravelTime {tBar fBar : E → ℝ} {ρ μ R : ℝ}
    (htBar : ∀ e, 0 ≤ tBar e) (hfBar : ∀ e, 0 < fBar e) (hρ : 0 ≤ ρ) (hμ : 0 < μ) (hμ1 : μ ≤ 1) :
    LipschitzOnWith (Real.toNNReal (bprLipschitzConst tBar fBar ρ μ R))
      (bprTravelTime tBar fBar ρ μ) {f ∈ nonnegOrthant E | ∀ e, f e ≤ R} := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [dist_eq_norm, dist_eq_norm,
    Real.coe_toNNReal _ (bprLipschitzConst_nonneg tBar fBar ρ μ R)]
  exact norm_bprTravelTime_sub_le htBar hfBar hρ hμ hμ1 hy hx

private lemma beckmannEdgePotential_le_add_mul_add_sq {tBar fBar ρ μ R L a b : ℝ}
    (htBar : 0 ≤ tBar) (hfBar : 0 < fBar) (hρ : 0 ≤ ρ) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hL : bprHessianDiag tBar fBar ρ μ R ≤ L)
    (ha : a ∈ Set.Icc 0 R) (hb : b ∈ Set.Icc 0 R) :
    beckmannEdgePotential tBar fBar ρ μ b ≤
      beckmannEdgePotential tBar fBar ρ μ a +
        bprEdgeCost tBar fBar ρ μ a * (b - a) + L / 2 * (b - a) ^ 2 := by
  have hsub_eq := beckmannEdgePotential_sub_add_mul_eq_integral (tBar := tBar) (ρ := ρ)
    hfBar hμ ha.1 hb.1
  have hint_lin : IntervalIntegrable (fun z : ℝ ↦ L * (z - a)) MeasureTheory.volume a b :=
    (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable a b
  have hquad_int : ∫ z in a..b, L * (z - a) = L / 2 * (b - a) ^ 2 := by
    have hder : ∀ z ∈ Set.uIcc a b,
        HasDerivAt (fun w : ℝ ↦ L / 2 * (w - a) ^ 2) (L * (z - a)) z := fun z _ ↦ by
      refine (((hasDerivAt_id z).sub_const a).pow 2 |>.const_mul (L / 2)).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, id_eq]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint_lin]; ring
  have hint_diff : IntervalIntegrable
      (fun z ↦ bprEdgeCost tBar fBar ρ μ z - bprEdgeCost tBar fBar ρ μ a)
      MeasureTheory.volume a b :=
    (intervalIntegrable_bprEdgeCost hfBar hμ ha.1 hb.1).sub intervalIntegrable_const
  suffices h : ∫ z in a..b, (bprEdgeCost tBar fBar ρ μ z - bprEdgeCost tBar fBar ρ μ a) ≤
      ∫ z in a..b, L * (z - a) by linarith
  rcases le_total a b with hab | hba
  · refine intervalIntegral.integral_mono_on hab hint_diff hint_lin fun z hz ↦ ?_
    have hlip := (abs_bprEdgeCost_sub_le htBar hfBar hρ hμ hμ1 ha
      ⟨ha.1.trans hz.1, hz.2.trans hb.2⟩).trans
      (mul_le_mul_of_nonneg_right hL (abs_nonneg _))
    rw [abs_of_nonneg (sub_nonneg.mpr hz.1)] at hlip
    exact (le_abs_self _).trans hlip
  · rw [intervalIntegral.integral_symm b a,
      intervalIntegral.integral_symm (f := fun z ↦ L * (z - a)) b a,
      ← intervalIntegral.integral_neg, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_mono_on hba hint_diff.symm.neg hint_lin.symm.neg fun z hz ↦ ?_
    simp only [neg_sub]
    have hlip := (abs_bprEdgeCost_sub_le htBar hfBar hρ hμ hμ1
      ⟨hb.1.trans hz.1, hz.2.trans ha.2⟩ ha).trans
      (mul_le_mul_of_nonneg_right hL (abs_nonneg _))
    rw [abs_of_nonneg (sub_nonneg.mpr hz.2)] at hlip
    linarith [le_abs_self (bprEdgeCost tBar fBar ρ μ a - bprEdgeCost tBar fBar ρ μ z)]

/-- **Quadratic smoothness upper bound for `beckmannPotential`.** For `0 < μ ≤ 1` and
`x, y ∈ {f ∈ nonnegOrthant E | ∀ e, f e ≤ R}`, with `L = bprLipschitzConst tBar fBar ρ μ R`,
$\Psi(y) \le \Psi(x) + \langle \tau(x), y - x \rangle + \frac{L}{2} \|y - x\|^2$. -/
theorem beckmannPotential_le_add_inner_add_sq {tBar fBar : E → ℝ} {ρ μ R : ℝ}
    (htBar : ∀ e, 0 ≤ tBar e) (hfBar : ∀ e, 0 < fBar e) (hρ : 0 ≤ ρ) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    {x y : EuclideanSpace ℝ E}
    (hx : x ∈ {f ∈ nonnegOrthant E | ∀ e, f e ≤ R})
    (hy : y ∈ {f ∈ nonnegOrthant E | ∀ e, f e ≤ R}) :
    beckmannPotential tBar fBar ρ μ y ≤
      beckmannPotential tBar fBar ρ μ x + ⟪bprTravelTime tBar fBar ρ μ x, y - x⟫_ℝ +
        bprLipschitzConst tBar fBar ρ μ R / 2 * ‖y - x‖ ^ 2 := by
  rw [beckmannPotential_def, beckmannPotential_def, PiLp.inner_apply, EuclideanSpace.norm_sq_eq,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  have h1 := beckmannEdgePotential_le_add_mul_add_sq (htBar e) (hfBar e) hρ hμ hμ1
    (bprHessianDiag_le_bprLipschitzConst tBar fBar ρ μ R e) ⟨hx.1 e, hx.2 e⟩ ⟨hy.1 e, hy.2 e⟩
  simpa only [PiLp.sub_apply, bprTravelTime_apply, RCLike.inner_apply, conj_trivial,
    Real.norm_eq_abs, sq_abs, mul_comm (y e - x e)] using h1

/-- **Existence of a Lipschitz gradient constant and quadratic upper bound on any bounded subset
of `nonnegOrthant E`.** -/
theorem exists_lipschitz_quad_upper_bound_on_isBounded {tBar fBar : E → ℝ} {ρ μ : ℝ}
    (htBar : ∀ e, 0 ≤ tBar e) (hfBar : ∀ e, 0 < fBar e) (hρ : 0 ≤ ρ) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    {C : Set (EuclideanSpace ℝ E)} (hC : C ⊆ nonnegOrthant E) (hbdd : Bornology.IsBounded C) :
    ∃ L : ℝ, 0 ≤ L ∧
      LipschitzOnWith (Real.toNNReal L) (bprTravelTime tBar fBar ρ μ) C ∧
      ∀ x ∈ C, ∀ y ∈ C,
        beckmannPotential tBar fBar ρ μ y ≤
          beckmannPotential tBar fBar ρ μ x + ⟪bprTravelTime tBar fBar ρ μ x, y - x⟫_ℝ +
            L / 2 * ‖y - x‖ ^ 2 := by
  obtain ⟨r, hr⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ E)
  let R : ℝ := max r 0
  have hsub : C ⊆ {f ∈ nonnegOrthant E | ∀ e, f e ≤ R} := fun f hf ↦
    ⟨hC hf, fun e ↦ (le_abs_self (f e)).trans <|
      (Real.norm_eq_abs (f e)).symm.le.trans <|
        (PiLp.norm_apply_le f e).trans <|
          (by simpa [Metric.mem_closedBall] using hr hf : ‖f‖ ≤ r).trans (le_max_left r 0)⟩
  exact ⟨bprLipschitzConst tBar fBar ρ μ R, bprLipschitzConst_nonneg tBar fBar ρ μ R,
    (lipschitzOnWith_bprTravelTime htBar hfBar hρ hμ hμ1).mono hsub,
    fun _ hx _ hy ↦ beckmannPotential_le_add_inner_add_sq htBar hfBar hρ hμ hμ1 (hsub hx) (hsub hy)⟩

/-- **Lipschitz gradient and quadratic smoothness bound specialized to `edgeFlowPolytope`.** -/
theorem exists_lipschitz_quad_upper_bound_edgeFlowPolytope {V : Type*} {Q : V → V → Type*}
    [Fintype V] [∀ u v, Fintype (Q u v)] (O D : Finset V) (d : V × V → ℝ)
    {tBar fBar : RoadEdge Q → ℝ} {ρ μ : ℝ}
    (htBar : ∀ e, 0 ≤ tBar e) (hfBar : ∀ e, 0 < fBar e) (hρ : 0 ≤ ρ) (hμ : 0 < μ) (hμ1 : μ ≤ 1) :
    ∃ L : ℝ, 0 ≤ L ∧
      LipschitzOnWith (Real.toNNReal L) (bprTravelTime tBar fBar ρ μ)
        (edgeFlowPolytope Q O D d) ∧
      ∀ x ∈ edgeFlowPolytope Q O D d, ∀ y ∈ edgeFlowPolytope Q O D d,
        beckmannPotential tBar fBar ρ μ y ≤
          beckmannPotential tBar fBar ρ μ x + ⟪bprTravelTime tBar fBar ρ μ x, y - x⟫_ℝ +
            L / 2 * ‖y - x‖ ^ 2 :=
  exists_lipschitz_quad_upper_bound_on_isBounded htBar hfBar hρ hμ hμ1
    (edgeFlowPolytope_subset_nonnegOrthant O D d)
    (isBounded_edgeFlowPolytope O D d)
end FintypeHessianInner
end HessianAndSmoothness
/-! ### Shortest-path reduction of the Frank-Wolfe linear subproblem -/
section ShortestPathSubproblem

/-- Arrow cost assignment on `Q` induced by a road-edge cost vector
`t : EuclideanSpace ℝ (RoadEdge Q)`. -/
def edgeCostAssignment {V : Type*} {Q : V → V → Type*}
    (t : EuclideanSpace ℝ (RoadEdge Q)) : TauCeti.Assignment Q ℝ := fun u v a ↦ t ⟨u, v, a⟩
theorem edgeCostAssignment_def {V : Type*} {Q : V → V → Type*}
    (t : EuclideanSpace ℝ (RoadEdge Q)) : edgeCostAssignment t = fun u v a ↦ t ⟨u, v, a⟩ := rfl
@[simp, grind =] theorem edgeCostAssignment_apply {V : Type*} {Q : V → V → Type*}
    (t : EuclideanSpace ℝ (RoadEdge Q)) {u v : V} (a : Q u v) :
    edgeCostAssignment t a = t ⟨u, v, a⟩ := rfl

/-- Nonnegativity of `edgeCostAssignment t` when `t` has nonnegative coordinates. -/
theorem edgeCostAssignment_nonneg {V : Type*} {Q : V → V → Type*}
    {t : EuclideanSpace ℝ (RoadEdge Q)} (ht : ∀ e, 0 ≤ t e) : 0 ≤ edgeCostAssignment t :=
  fun u v a ↦ ht ⟨u, v, a⟩
section FiniteShortestPath
variable {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]

/-- **Total road-cost identity.** The Euclidean inner product $\langle t, \Theta x \rangle$ between
edge travel times `t` and edge flows `edgeFlowMap Q O D x` equals the sum of path flows multiplied
by their additive walk costs `TauCeti.walkCost (edgeCostAssignment t) p.1`. -/
theorem inner_edgeFlowMap_eq_sum_walkCost (O D : Finset V)
    (t : EuclideanSpace ℝ (RoadEdge Q)) (x : ODPathIndex Q O D → ℝ) :
    ⟪t, edgeFlowMap Q O D x⟫_ℝ =
      ∑ w : {w // w ∈ originDestPairs O D},
        ∑ p ∈ TauCeti.simplePathFinset Q w.1.1 w.1.2,
          x ⟨w, p⟩ * TauCeti.walkCost (edgeCostAssignment t) p.1 := by
  let x' : ∀ w : {w // w ∈ originDestPairs O D}, TauCeti.SimplePath Q w.1.1 w.1.2 → ℝ :=
    fun w p ↦ x ⟨w, p⟩
  have hinner : ⟪t, edgeFlowMap Q O D x⟫_ℝ =
      ∑ u : V, ∑ v : V, ∑ a : Q u v,
        edgeFlowMap Q O D x ⟨u, v, a⟩ * t ⟨u, v, a⟩ := by
    rw [PiLp.inner_apply, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun v _ ↦
      Finset.sum_congr rfl fun a _ ↦ by simp [RCLike.inner_apply]
  have hcost : ∑ u : V, ∑ v : V, ∑ a : Q u v,
        edgeFlowMap Q O D x ⟨u, v, a⟩ * t ⟨u, v, a⟩ =
      ∑ w : {w // w ∈ originDestPairs O D},
        TauCeti.assignmentCost (edgeCostAssignment t) (TauCeti.pathFlowToArc x' w) := by
    simp only [edgeFlowMap_eq_totalArcFlow_pathFlowToArc, TauCeti.totalArcFlow_apply,
      Finset.sum_mul, TauCeti.assignmentCost_def, edgeCostAssignment_apply, smul_eq_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_comm]
  rw [hinner, hcost]
  exact Finset.sum_congr rfl fun w _ ↦ by
    simpa [x', smul_eq_mul] using TauCeti.assignmentCost_pathFlowToArc (edgeCostAssignment t) x' w

/-- **Shortest-path reduction of the Frank-Wolfe linear subproblem.** For any nonnegative edge-cost
vector `t` and nonnegative demands `d` with reachable origin-destination pairs, routing each demand
`d w` along a shortest simple directed path constructs `xMin ∈ pathFlowPolytope Q O D d` whose
induced edge flow `s = edgeFlowMap Q O D xMin ∈ edgeFlowPolytope Q O D d` minimizes
`y ↦ ⟪t, y⟫_ℝ` over `edgeFlowPolytope Q O D d`, with minimum value
$\sum_{(i, j) \in OD} d_{(i, j)} \cdot \mathrm{shortestPathCost}(t, i, j)$. -/
theorem exists_shortestPath_isMinOn_edgeFlowPolytope {O D : Finset V} {d : V × V → ℝ}
    {t : EuclideanSpace ℝ (RoadEdge Q)} (ht : ∀ e, 0 ≤ t e)
    (hd : ∀ w ∈ originDestPairs O D, 0 ≤ d w ∧ Nonempty (TauCeti.ArrowWalk Q w.1 w.2)) :
    ∃ xMin ∈ pathFlowPolytope Q O D d,
      edgeFlowMap Q O D xMin ∈ edgeFlowPolytope Q O D d ∧
      IsMinOn (fun y ↦ ⟪t, y⟫_ℝ) (edgeFlowPolytope Q O D d) (edgeFlowMap Q O D xMin) ∧
      ⟪t, edgeFlowMap Q O D xMin⟫_ℝ =
        ∑ w ∈ originDestPairs O D,
          d w * TauCeti.shortestPathCost (edgeCostAssignment t) w.1 w.2 := by
  classical
  have hc : 0 ≤ edgeCostAssignment t := edgeCostAssignment_nonneg ht
  have hex : ∀ w : {w // w ∈ originDestPairs O D},
      ∃ p : TauCeti.SimplePath Q w.1.1 w.1.2,
        TauCeti.walkCost (edgeCostAssignment t) p.1 =
          TauCeti.shortestPathCost (edgeCostAssignment t) w.1.1 w.1.2 := fun w ↦ by
    obtain ⟨p, hp⟩ := TauCeti.exists_simplePath_walkCost_eq_shortestPathCompletion hc (hd w.1 w.2).2
    exact ⟨p, WithTop.coe_inj.mp
      (hp.trans (TauCeti.coe_shortestPathCost_of_nonempty hc (hd w.1 w.2).2).symm)⟩
  choose pStar hpStar using hex
  let xMin : ODPathIndex Q O D → ℝ := fun ⟨w, p⟩ ↦ if p = pStar w then d w.1 else 0
  have hxMin : xMin ∈ pathFlowPolytope Q O D d := by
    refine ⟨fun w ↦ ?_, fun ⟨w, p⟩ ↦ ?_⟩
    · simp only [xMin]
      rw [Finset.sum_ite_eq' (TauCeti.simplePathFinset Q w.1.1 w.1.2) (pStar w)]; simp
    · dsimp only [xMin]; split_ifs <;> [exact (hd w.1 w.2).1; exact le_rfl]
  let spTerm : V × V → ℝ :=
    fun w ↦ d w * TauCeti.shortestPathCost (edgeCostAssignment t) w.1 w.2
  have hval : ⟪t, edgeFlowMap Q O D xMin⟫_ℝ = ∑ w ∈ originDestPairs O D, spTerm w := by
    rw [inner_edgeFlowMap_eq_sum_walkCost]
    have hsub : (∑ w : {w // w ∈ originDestPairs O D},
          ∑ p ∈ TauCeti.simplePathFinset Q w.1.1 w.1.2,
            xMin ⟨w, p⟩ * TauCeti.walkCost (edgeCostAssignment t) p.1) =
        ∑ w : {w // w ∈ originDestPairs O D}, spTerm w.1 :=
      Finset.sum_congr rfl fun w _ ↦ by
        simp only [xMin, ite_mul, zero_mul]
        rw [Finset.sum_ite_eq' (TauCeti.simplePathFinset Q w.1.1 w.1.2) (pStar w)]
        simp [hpStar w, spTerm]
    rw [hsub, Finset.sum_coe_sort (originDestPairs O D) spTerm]
  refine ⟨xMin, hxMin, Set.mem_image_of_mem _ hxMin, ?_, hval⟩
  rintro y ⟨x, hx, rfl⟩
  change ⟪t, edgeFlowMap Q O D xMin⟫_ℝ ≤ ⟪t, edgeFlowMap Q O D x⟫_ℝ
  rw [hval, ← Finset.sum_coe_sort (originDestPairs O D) spTerm,
    inner_edgeFlowMap_eq_sum_walkCost]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  dsimp only [spTerm]
  rw [hx.1 w, Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left ?_ (hx.2 ⟨w, p⟩)
  refine WithTop.coe_le_coe.mp ?_
  rw [TauCeti.coe_shortestPathCost_of_nonempty hc (hd w.1 w.2).2]
  exact TauCeti.shortestPathCompletion_le_walkCost hc p.1
end FiniteShortestPath
end ShortestPathSubproblem
/-! ### Non-vacuity witness on a two-route parallel road network -/
section Witnesses

private abbrev twoLinkHom (u v : Fin 2) : Type := {_k : Fin 2 // u = 0 ∧ v = 1}

/-- **Concrete intended-domain witness on a two-route parallel road network (`Fin 2`).** Exhibits a
parallel two-edge road network with standard quartic BPR travel times (`μ = 1 / 4`, `ρ = 15 / 100`)
whose edge-flow polytope contains multiple distinct feasible flows, admits a unique Beckmann
equilibrium characterized by the variational inequality, satisfies a uniform Lipschitz/quadratic
smoothness bound, and solves the Frank-Wolfe linear subproblem via shortest paths. -/
theorem exists_nontrivial_beckmann_equilibrium_fin2 :
    ∃ (Q : Fin 2 → Fin 2 → Type) (_ : ∀ u v, Fintype (Q u v))
      (O D : Finset (Fin 2)) (d : Fin 2 × Fin 2 → ℝ)
      (tBar fBar : RoadEdge Q → ℝ) (ρ μ : ℝ),
      0 < ρ ∧ 0 < μ ∧ μ ≤ 1 ∧ (∀ e, 0 < tBar e) ∧ (∀ e, 0 < fBar e) ∧
      (∃ f₁ ∈ edgeFlowPolytope Q O D d, ∃ f₂ ∈ edgeFlowPolytope Q O D d, f₁ ≠ f₂) ∧
      (∃! fStar, fStar ∈ edgeFlowPolytope Q O D d ∧
        IsMinOn (beckmannPotential tBar fBar ρ μ) (edgeFlowPolytope Q O D d) fStar ∧
        ∀ y ∈ edgeFlowPolytope Q O D d,
          0 ≤ ⟪bprTravelTime tBar fBar ρ μ fStar, y - fStar⟫_ℝ) ∧
      (∃ L ≥ 0, LipschitzOnWith (Real.toNNReal L) (bprTravelTime tBar fBar ρ μ)
        (edgeFlowPolytope Q O D d)) ∧
      (∃ xMin ∈ pathFlowPolytope Q O D d,
        IsMinOn (fun y ↦ ⟪bprTravelTime tBar fBar ρ μ 0, y⟫_ℝ)
          (edgeFlowPolytope Q O D d) (edgeFlowMap Q O D xMin)) := by
  classical
  let O : Finset (Fin 2) := {0}
  let D : Finset (Fin 2) := {1}
  let d : Fin 2 × Fin 2 → ℝ := fun _ ↦ 2
  let e₀ : twoLinkHom 0 1 := ⟨0, rfl, rfl⟩
  let e₁ : twoLinkHom 0 1 := ⟨1, rfl, rfl⟩
  let tBar : RoadEdge twoLinkHom → ℝ := fun e ↦ if e.2.2.1 = 0 then 1 else 2
  let fBar : RoadEdge twoLinkHom → ℝ := fun _ ↦ 1
  have htBar : ∀ e, 0 < tBar e := fun e ↦ by dsimp [tBar]; split_ifs <;> norm_num
  have hfBar : ∀ e, 0 < fBar e := fun _ ↦ zero_lt_one
  have hd : ∀ w ∈ originDestPairs O D,
      0 ≤ d w ∧ Nonempty (TauCeti.ArrowWalk twoLinkHom w.1 w.2) := fun w hw ↦ by
    rcases Finset.mem_product.mp hw with ⟨hwO, hwD⟩
    rw [Finset.mem_singleton.mp hwO, Finset.mem_singleton.mp hwD]
    exact ⟨by norm_num [d], ⟨(TauCeti.ArrowWalk.nil 0).cons e₀⟩⟩
  let w₀ : {w // w ∈ originDestPairs O D} := ⟨(0, 1), by simp [O, D]⟩
  have hroute : ∀ p : TauCeti.SimplePath twoLinkHom 0 1,
      (fun idx : ODPathIndex twoLinkHom O D ↦ if idx = ⟨w₀, p⟩ then (2 : ℝ) else 0) ∈
        pathFlowPolytope twoLinkHom O D d := fun p ↦ by
    refine ⟨fun w ↦ ?_, fun _ ↦ by dsimp only; split_ifs <;> norm_num⟩
    have hw : w = w₀ := Subtype.ext (by
      rcases Finset.mem_product.mp w.2 with ⟨h1, h2⟩
      exact Prod.ext (Finset.mem_singleton.mp h1) (Finset.mem_singleton.mp h2))
    subst hw
    simp only [Sigma.mk.inj_iff, true_and, heq_eq_eq]
    rw [Finset.sum_ite_eq' (TauCeti.simplePathFinset twoLinkHom 0 1) p]; simp [d]
  let p₀ : TauCeti.SimplePath twoLinkHom 0 1 := TauCeti.SimplePath.single e₀ (by decide)
  let p₁ : TauCeti.SimplePath twoLinkHom 0 1 := TauCeti.SimplePath.single e₁ (by decide)
  let x₀ : ODPathIndex twoLinkHom O D → ℝ := fun idx ↦ if idx = ⟨w₀, p₀⟩ then 2 else 0
  let x₁ : ODPathIndex twoLinkHom O D → ℝ := fun idx ↦ if idx = ⟨w₀, p₁⟩ then 2 else 0
  have hf_ne : edgeFlowMap twoLinkHom O D x₀ ≠ edgeFlowMap twoLinkHom O D x₁ := fun heq ↦ by
    have hval := congrArg (fun f : EuclideanSpace ℝ (RoadEdge twoLinkHom) ↦ f ⟨0, 1, e₀⟩) heq
    have h0 : edgeFlowMap twoLinkHom O D x₀ ⟨0, 1, e₀⟩ = 2 := by
      rw [edgeFlowMap_apply, Finset.sum_eq_single ⟨w₀, p₀⟩
        (fun idx _ hne ↦ by simp [x₀, hne]) (fun h ↦ False.elim (h (mem_odPathFinset _)))]
      have hmem : (⟨0, 1, e₀⟩ : RoadEdge twoLinkHom) ∈ p₀.1.arrows := by simp [p₀]
      simp [x₀, hmem]
    have h1 : edgeFlowMap twoLinkHom O D x₁ ⟨0, 1, e₀⟩ = 0 := by
      rw [edgeFlowMap_apply, Finset.sum_eq_single ⟨w₀, p₁⟩
        (fun idx _ hne ↦ by simp [x₁, hne]) (fun h ↦ False.elim (h (mem_odPathFinset _)))]
      have hnot : (⟨0, 1, e₀⟩ : RoadEdge twoLinkHom) ∉ p₁.1.arrows := by simp [p₁, e₀, e₁]
      simp [x₁, hnot]
    linarith
  obtain ⟨fStar, hfStar_mem, hfStar_min⟩ := exists_isMinOn_beckmannPotential_edgeFlowPolytope
    (tBar := tBar) (ρ := 15 / 100) (μ := 1 / 4) hfBar (by norm_num)
    (fun w hw ↦ ⟨(hd w hw).1, fun _ ↦ (hd w hw).2⟩)
  have hvi := (isMinOn_beckmannPotential_iff_variational
    (fun e ↦ (htBar e).le) hfBar (by norm_num) (by norm_num)
    (edgeFlowPolytope_subset_nonnegOrthant O D d) (convex_edgeFlowPolytope O D d)
    hfStar_mem).mp hfStar_min
  obtain ⟨L, hL, hlip, -⟩ := exists_lipschitz_quad_upper_bound_edgeFlowPolytope O D d
    (ρ := 15 / 100) (μ := 1 / 4) (fun e ↦ (htBar e).le) hfBar
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨xMin, hxMin, -, hspMin, -⟩ := exists_shortestPath_isMinOn_edgeFlowPolytope
    (t := bprTravelTime tBar fBar (15 / 100) (1 / 4) 0)
    (fun e ↦ bprTravelTime_mem_nonnegOrthant (fun e' ↦ (htBar e').le) hfBar (by norm_num)
      (zero_mem_nonnegOrthant _) e) hd
  refine ⟨twoLinkHom, inferInstance, O, D, d, tBar, fBar, 15 / 100, 1 / 4,
    by norm_num, by norm_num, by norm_num, htBar, hfBar,
    ⟨_, Set.mem_image_of_mem _ (hroute p₀), _, Set.mem_image_of_mem _ (hroute p₁), hf_ne⟩,
    ExistsUnique.intro fStar ⟨hfStar_mem, hfStar_min, hvi⟩ fun g hg ↦
      (eq_of_isMinOn_beckmannPotential htBar hfBar (by norm_num) (by norm_num)
        (edgeFlowPolytope_subset_nonnegOrthant O D d) (convex_edgeFlowPolytope O D d)
        hfStar_mem hg.1 hfStar_min hg.2.1).symm,
    ⟨L, hL, hlip⟩, ⟨xMin, hxMin, hspMin⟩⟩
end Witnesses
end Papers.arxiv_2403_04863
