module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markó Horváth, Tamás Kis, Péter Györgyi, "A
   cost function approximation method for dynamic vehicle routing with docking and LIFO
   constraints", arXiv:2405.01915, https://arxiv.org/abs/2405.01915, DOI:
   https://doi.org/10.1016/j.multra.2025.100194. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01915.RouteOperators

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Variable Neighborhood Search Procedure, No-Cycling, and Local-Minimum Termination

Formalization of Variable Neighborhood Search (VNS Algorithm 1), strict cost improvement,
local-minimum characterization, no-cycling of visited states, finite-space termination, and a
concrete two-vehicle local-minimum witness from Markó Horváth, Tamás Kis, and Péter Györgyi,
*A cost function approximation method for dynamic vehicle routing with docking and LIFO
constraints* (`arXiv:2405.01915v1`, `dpdp_arxiv.tex`).

## Main declarations

- **VNS procedure & termination**: `Papers.arxiv_2405_01915.bestStrictImprover`,
  `Papers.arxiv_2405_01915.bestStrictImprover_eq_none_iff`,
  `Papers.arxiv_2405_01915.bestStrictImprover_spec`, `Papers.arxiv_2405_01915.vnsStep`,
  `Papers.arxiv_2405_01915.IsVnsLocalMin`, `Papers.arxiv_2405_01915.vnsStep_cost_le`,
  `Papers.arxiv_2405_01915.vnsStep_lt_of_ne`,
  `Papers.arxiv_2405_01915.vnsStep_eq_self_iff_isVnsLocalMin`,
  `Papers.arxiv_2405_01915.vnsLoop`, `Papers.arxiv_2405_01915.vnsLoop_no_cycling`,
  `Papers.arxiv_2405_01915.vnsLoop_terminates_localMin_of_finite`,
  `Papers.arxiv_2405_01915.vnsLoop_terminates_localMin_fintype`,
  `Papers.arxiv_2405_01915.vns_twoVehicle_localMin_witness`.

## Source correspondence

Corresponds to `dpdp_arxiv.tex`:
- Section 4.2.2 (`\label{sec:vns}`, lines 1296–1329): VNS Algorithm 1 (`\label{algo:vns}`,
  `vnsStep`, `vnsLoop`, `vnsLoop_no_cycling`, `vnsLoop_terminates_localMin_of_finite`) and
  concrete multi-vehicle instantiation (`vns_twoVehicle_localMin_witness`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_01915

section VnsProcedure
/-- Selects a neighbor from `cands` minimizing `cost` among candidates with strictly smaller
cost than `S`, or `none` if no candidate strictly improves `S`. -/
noncomputable def bestStrictImprover {Sol : Type*} (cost : Sol → ℝ) (S : Sol) (cands : List Sol) :
    Option Sol := bestCandidateBy (fun S' ↦ cost S' < cost S) cost cands
/-- Definitional unfolding of `bestStrictImprover`. -/
theorem bestStrictImprover_def {Sol : Type*} (cost : Sol → ℝ) (S : Sol) (cands : List Sol) :
    bestStrictImprover cost S cands =
      bestCandidateBy (fun S' ↦ cost S' < cost S) cost cands := rfl
/-- `bestStrictImprover` returns `none` iff every candidate in `cands` has cost at least
`cost S`. -/
theorem bestStrictImprover_eq_none_iff {Sol : Type*} (cost : Sol → ℝ) (S : Sol) (cands : List Sol) :
    bestStrictImprover cost S cands = none ↔ ∀ S' ∈ cands, cost S ≤ cost S' := by
  rw [bestStrictImprover_def, bestCandidateBy_eq_none_iff]; simp only [not_lt]
/-- Any candidate returned by `bestStrictImprover` belongs to `cands`, strictly decreases `cost`,
and minimizes `cost` over all candidates in `cands`. -/
theorem bestStrictImprover_spec {Sol : Type*} (cost : Sol → ℝ) (S : Sol)
    {cands : List Sol} {S' : Sol} (h : bestStrictImprover cost S cands = some S') :
    S' ∈ cands ∧ cost S' < cost S ∧ ∀ y ∈ cands, cost S' ≤ cost y := by
  obtain ⟨hmem, hlt, hmin⟩ := bestCandidateBy_spec _ cost h
  refine ⟨hmem, hlt, fun y hy ↦ ?_⟩
  by_cases hylt : cost y < cost S
  · exact hmin y hy hylt
  · exact le_trans hlt.le (not_lt.mp hylt)
/-- Single outer step of VNS Algorithm 1: applies `relocate-bridge`, then
`block-exchange`, then `relocate-block`, returning the first strict improver found or `S`. -/
noncomputable def vnsStep {Sol : Type*} (cost : Sol → ℝ)
    (nbrBridge nbrExchange nbrReloc : Sol → List Sol) (S : Sol) : Sol :=
  match bestStrictImprover cost S (nbrBridge S) with
  | some S' => S'
  | none => match bestStrictImprover cost S (nbrExchange S) with
      | some S' => S'
      | none => (bestStrictImprover cost S (nbrReloc S)).getD S
/-- Definitional unfolding of `vnsStep`. -/
theorem vnsStep_def {Sol : Type*} (cost : Sol → ℝ)
    (nbrBridge nbrExchange nbrReloc : Sol → List Sol) (S : Sol) :
    vnsStep cost nbrBridge nbrExchange nbrReloc S =
      match bestStrictImprover cost S (nbrBridge S) with
      | some S' => S'
      | none => match bestStrictImprover cost S (nbrExchange S) with
          | some S' => S'
          | none => (bestStrictImprover cost S (nbrReloc S)).getD S := rfl
/-- VNS local-minimum predicate: no neighbor produced by `nbrBridge`, `nbrExchange`, or `nbrReloc`
has strictly lower cost than `S`. -/
def IsVnsLocalMin {Sol : Type*} (cost : Sol → ℝ)
    (nbrBridge nbrExchange nbrReloc : Sol → List Sol) (S : Sol) : Prop :=
  (∀ S' ∈ nbrBridge S, cost S ≤ cost S') ∧ (∀ S' ∈ nbrExchange S, cost S ≤ cost S') ∧
    (∀ S' ∈ nbrReloc S, cost S ≤ cost S')
/-- Definitional unfolding of `IsVnsLocalMin`. -/
theorem isVnsLocalMin_def {Sol : Type*} (cost : Sol → ℝ)
    (nbrBridge nbrExchange nbrReloc : Sol → List Sol) (S : Sol) :
    IsVnsLocalMin cost nbrBridge nbrExchange nbrReloc S = ((∀ S' ∈ nbrBridge S, cost S ≤ cost S') ∧
      (∀ S' ∈ nbrExchange S, cost S ≤ cost S') ∧ (∀ S' ∈ nbrReloc S, cost S ≤ cost S')) := rfl
@[simp, grind =] theorem isVnsLocalMin_iff {Sol : Type*} (cost : Sol → ℝ)
    (nbrBridge nbrExchange nbrReloc : Sol → List Sol) (S : Sol) :
    IsVnsLocalMin cost nbrBridge nbrExchange nbrReloc S ↔ ((∀ S' ∈ nbrBridge S, cost S ≤ cost S') ∧
      (∀ S' ∈ nbrExchange S, cost S ≤ cost S') ∧ (∀ S' ∈ nbrReloc S, cost S ≤ cost S')) := Iff.rfl
private lemma vnsStep_cases {Sol : Type*} (cost : Sol → ℝ)
    (nbrBridge nbrExchange nbrReloc : Sol → List Sol) (S : Sol) :
    (vnsStep cost nbrBridge nbrExchange nbrReloc S = S ∧
      IsVnsLocalMin cost nbrBridge nbrExchange nbrReloc S) ∨
      (cost (vnsStep cost nbrBridge nbrExchange nbrReloc S) < cost S ∧
        (vnsStep cost nbrBridge nbrExchange nbrReloc S ∈ nbrBridge S ∨
          vnsStep cost nbrBridge nbrExchange nbrReloc S ∈ nbrExchange S ∨
          vnsStep cost nbrBridge nbrExchange nbrReloc S ∈ nbrReloc S)) := by
  rw [vnsStep_def, isVnsLocalMin_iff]
  cases h1 : bestStrictImprover cost S (nbrBridge S) with
  | some S' => have hs := bestStrictImprover_spec cost S h1; exact Or.inr ⟨hs.2.1, Or.inl hs.1⟩
  | none =>
    cases h2 : bestStrictImprover cost S (nbrExchange S) with
    | some S' =>
      have hs := bestStrictImprover_spec cost S h2; exact Or.inr ⟨hs.2.1, Or.inr (Or.inl hs.1)⟩
    | none =>
      cases h3 : bestStrictImprover cost S (nbrReloc S) with
      | some S' =>
        have hs := bestStrictImprover_spec cost S h3
        exact Or.inr ⟨hs.2.1, Or.inr (Or.inr hs.1)⟩
      | none =>
        exact Or.inl ⟨rfl, (bestStrictImprover_eq_none_iff cost S _).mp h1,
          (bestStrictImprover_eq_none_iff cost S _).mp h2,
          (bestStrictImprover_eq_none_iff cost S _).mp h3⟩
/-- Every `vnsStep` yields a solution whose cost is at most `cost S`. -/
theorem vnsStep_cost_le {Sol : Type*} (cost : Sol → ℝ)
    (nbrBridge nbrExchange nbrReloc : Sol → List Sol) (S : Sol) :
    cost (vnsStep cost nbrBridge nbrExchange nbrReloc S) ≤ cost S := by
  rcases vnsStep_cases cost nbrBridge nbrExchange nbrReloc S with ⟨heq, _⟩ | ⟨hlt, _⟩
  · rw [heq]
  · exact hlt.le
/-- Whenever `vnsStep` moves to a different solution, the cost strictly decreases. -/
theorem vnsStep_lt_of_ne {Sol : Type*} (cost : Sol → ℝ)
    (nbrBridge nbrExchange nbrReloc : Sol → List Sol) {S : Sol}
    (hne : vnsStep cost nbrBridge nbrExchange nbrReloc S ≠ S) :
    cost (vnsStep cost nbrBridge nbrExchange nbrReloc S) < cost S := by
  rcases vnsStep_cases cost nbrBridge nbrExchange nbrReloc S with ⟨heq, _⟩ | ⟨hlt, _⟩
  · exact absurd heq hne
  · exact hlt
/-- `vnsStep` fixes `S` iff `S` is a VNS local minimum. -/
theorem vnsStep_eq_self_iff_isVnsLocalMin {Sol : Type*} (cost : Sol → ℝ)
    (nbrBridge nbrExchange nbrReloc : Sol → List Sol) (S : Sol) :
    vnsStep cost nbrBridge nbrExchange nbrReloc S = S ↔
      IsVnsLocalMin cost nbrBridge nbrExchange nbrReloc S := by
  constructor
  · intro heq; rcases vnsStep_cases cost nbrBridge nbrExchange nbrReloc S with ⟨_, hmin⟩ | ⟨hlt, _⟩
    · exact hmin
    · rw [heq] at hlt; exact absurd hlt (lt_irrefl _)
  · intro hmin; rw [isVnsLocalMin_iff] at hmin
    rw [vnsStep_def, (bestStrictImprover_eq_none_iff cost S _).mpr hmin.1,
      (bestStrictImprover_eq_none_iff cost S _).mpr hmin.2.1,
      (bestStrictImprover_eq_none_iff cost S _).mpr hmin.2.2]; rfl
private lemma vnsStep_mem_of_closed {Sol : Type*} (cost : Sol → ℝ)
    (nbrBridge nbrExchange nbrReloc : Sol → List Sol) {U : Finset Sol}
    (hclosed : ∀ S ∈ U, (∀ S' ∈ nbrBridge S, S' ∈ U) ∧
      (∀ S' ∈ nbrExchange S, S' ∈ U) ∧ (∀ S' ∈ nbrReloc S, S' ∈ U))
    {S : Sol} (hS : S ∈ U) : vnsStep cost nbrBridge nbrExchange nbrReloc S ∈ U := by
  rcases vnsStep_cases cost nbrBridge nbrExchange nbrReloc S with ⟨heq, _⟩ | ⟨_, h1 | h2 | h3⟩
  · rwa [heq]
  · exact (hclosed S hS).1 _ h1
  · exact (hclosed S hS).2.1 _ h2
  · exact (hclosed S hS).2.2 _ h3
/-- Fuel-bounded VNS procedure, returning the terminal solution and the
list of strictly improving visited states. -/
noncomputable def vnsLoop {Sol : Type*} (cost : Sol → ℝ)
    (nbrBridge nbrExchange nbrReloc : Sol → List Sol) : ℕ → Sol → Sol × List Sol
  | 0, S => (S, [S])
  | fuel + 1, S =>
      let S' := vnsStep cost nbrBridge nbrExchange nbrReloc S
      @ite (Sol × List Sol) (S' = S) (Classical.propDecidable _) (S, [S])
        (let res := vnsLoop cost nbrBridge nbrExchange nbrReloc fuel S'; (res.1, S :: res.2))
@[simp, grind =] theorem vnsLoop_zero {Sol : Type*} (cost : Sol → ℝ)
    (nbrBridge nbrExchange nbrReloc : Sol → List Sol) (S : Sol) :
    vnsLoop cost nbrBridge nbrExchange nbrReloc 0 S = (S, [S]) := rfl
@[simp, grind =] theorem vnsLoop_succ {Sol : Type*} (cost : Sol → ℝ)
    (nbrBridge nbrExchange nbrReloc : Sol → List Sol) (fuel : ℕ) (S : Sol) :
    vnsLoop cost nbrBridge nbrExchange nbrReloc (fuel + 1) S =
      let S' := vnsStep cost nbrBridge nbrExchange nbrReloc S
      @ite (Sol × List Sol) (S' = S) (Classical.propDecidable _) (S, [S])
        (let res := vnsLoop cost nbrBridge nbrExchange nbrReloc fuel S'; (res.1, S :: res.2)) := rfl
private lemma vnsLoop_invariant {Sol : Type*} (cost : Sol → ℝ)
    (nbrBridge nbrExchange nbrReloc : Sol → List Sol) (fuel : ℕ) (S : Sol) :
    let res := vnsLoop cost nbrBridge nbrExchange nbrReloc fuel S
    res.2.Pairwise (fun a b ↦ cost b < cost a) ∧ (∀ x ∈ res.2, cost x ≤ cost S) ∧
      cost res.1 ≤ cost S ∧
      (IsVnsLocalMin cost nbrBridge nbrExchange nbrReloc res.1 ∨ res.2.length = fuel + 1) := by
  induction fuel generalizing S with
  | zero => simp
  | succ k ih =>
    rw [vnsLoop_succ]; dsimp only; split_ifs with hfix
    · refine ⟨List.pairwise_singleton _ _, fun x hx ↦ (List.mem_singleton.mp hx) ▸ le_rfl,
        le_rfl, Or.inl ((vnsStep_eq_self_iff_isVnsLocalMin cost _ _ _ S).mp hfix)⟩
    · have hlt := vnsStep_lt_of_ne cost nbrBridge nbrExchange nbrReloc hfix
      obtain ⟨hpw, hle_all, hle_res, hterm⟩ := ih (vnsStep cost nbrBridge nbrExchange nbrReloc S)
      exact ⟨List.pairwise_cons.mpr ⟨fun x hx ↦ lt_of_le_of_lt (hle_all x hx) hlt, hpw⟩,
        fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ le_rfl) (fun h ↦ le_trans (hle_all x h) hlt.le),
        le_trans hle_res hlt.le, hterm.imp id fun hlen ↦ by simp [hlen]⟩
private lemma vnsLoop_mem_closed {Sol : Type*} (cost : Sol → ℝ)
    (nbrBridge nbrExchange nbrReloc : Sol → List Sol) {U : Finset Sol}
    (hclosed : ∀ S ∈ U, (∀ S' ∈ nbrBridge S, S' ∈ U) ∧
      (∀ S' ∈ nbrExchange S, S' ∈ U) ∧ (∀ S' ∈ nbrReloc S, S' ∈ U))
    (fuel : ℕ) {S : Sol} (hS : S ∈ U) :
    (vnsLoop cost nbrBridge nbrExchange nbrReloc fuel S).1 ∈ U ∧
      ∀ x ∈ (vnsLoop cost nbrBridge nbrExchange nbrReloc fuel S).2, x ∈ U := by
  induction fuel generalizing S with
  | zero =>
    rw [vnsLoop_zero]
    exact ⟨hS, fun x hx ↦ (List.mem_singleton.mp hx) ▸ hS⟩
  | succ k ih =>
    rw [vnsLoop_succ]; dsimp only; split_ifs with hfix
    · exact ⟨hS, fun x hx ↦ (List.mem_singleton.mp hx) ▸ hS⟩
    · obtain ⟨h1, h2⟩ := ih (vnsStep_mem_of_closed cost nbrBridge nbrExchange nbrReloc hclosed hS)
      exact ⟨h1, fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ hS) (h2 x)⟩
/-- No-cycling property of VNS Algorithm 1: the trace of visited states has strictly decreasing
costs and contains no duplicate solutions. -/
theorem vnsLoop_no_cycling {Sol : Type*} (cost : Sol → ℝ)
    (nbrBridge nbrExchange nbrReloc : Sol → List Sol) (fuel : ℕ) (S₀ : Sol) :
    (vnsLoop cost nbrBridge nbrExchange nbrReloc fuel S₀).2.Pairwise (fun a b ↦ cost b < cost a) ∧
      (vnsLoop cost nbrBridge nbrExchange nbrReloc fuel S₀).2.Nodup := by
  have hpw := (vnsLoop_invariant cost nbrBridge nbrExchange nbrReloc fuel S₀).1
  exact ⟨hpw, List.nodup_iff_pairwise_ne.mpr (hpw.imp fun {a b} hlt heq ↦ by
    subst heq; exact lt_irrefl _ hlt)⟩
/-- Finite-space termination of VNS Algorithm 1: over any finite closed search space `U`,
running `vnsLoop` with fuel `U.card` terminates at a VNS local minimum inside `U` with cost
at most `cost S₀` and a duplicate-free improving trace. -/
theorem vnsLoop_terminates_localMin_of_finite {Sol : Type*} (cost : Sol → ℝ)
    (nbrBridge nbrExchange nbrReloc : Sol → List Sol) (U : Finset Sol) {S₀ : Sol} (hS₀ : S₀ ∈ U)
    (hclosed : ∀ S ∈ U, (∀ S' ∈ nbrBridge S, S' ∈ U) ∧
      (∀ S' ∈ nbrExchange S, S' ∈ U) ∧ (∀ S' ∈ nbrReloc S, S' ∈ U)) :
    let res := vnsLoop cost nbrBridge nbrExchange nbrReloc U.card S₀
    res.1 ∈ U ∧ cost res.1 ≤ cost S₀ ∧
      IsVnsLocalMin cost nbrBridge nbrExchange nbrReloc res.1 ∧ res.2.Nodup := by
  classical
  obtain ⟨_, _, hcost, hterm⟩ := vnsLoop_invariant cost nbrBridge nbrExchange nbrReloc U.card S₀
  obtain ⟨hmem1, hmem_all⟩ :=
    vnsLoop_mem_closed cost nbrBridge nbrExchange nbrReloc hclosed U.card hS₀
  have hnodup := (vnsLoop_no_cycling cost nbrBridge nbrExchange nbrReloc U.card S₀).2
  refine ⟨hmem1, hcost, hterm.resolve_right fun hlen ↦ ?_, hnodup⟩
  have hcard : (vnsLoop cost nbrBridge nbrExchange nbrReloc U.card S₀).2.length ≤ U.card := by
    rw [← List.toFinset_card_of_nodup hnodup]
    exact Finset.card_le_card fun x hx ↦ hmem_all x (List.mem_toFinset.mp hx)
  omega
/-- Specialization of `vnsLoop_terminates_localMin_of_finite` to any `[Fintype Sol]`. -/
theorem vnsLoop_terminates_localMin_fintype {Sol : Type*} [Fintype Sol]
    (cost : Sol → ℝ) (nbrBridge nbrExchange nbrReloc : Sol → List Sol) (S₀ : Sol) :
    let res := vnsLoop cost nbrBridge nbrExchange nbrReloc (Fintype.card Sol) S₀
    cost res.1 ≤ cost S₀ ∧
      IsVnsLocalMin cost nbrBridge nbrExchange nbrReloc res.1 ∧ res.2.Nodup := by
  have h := vnsLoop_terminates_localMin_of_finite cost nbrBridge nbrExchange nbrReloc
    (Finset.univ : Finset Sol) (Finset.mem_univ S₀) fun _ _ ↦
      ⟨fun _ _ ↦ Finset.mem_univ _, fun _ _ ↦ Finset.mem_univ _, fun _ _ ↦ Finset.mem_univ _⟩
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩
private def witnessEdgeDist (f₁ f₂ : Fin 3) : ℕ :=
  if f₁.val == f₂.val then 0 else if f₁.val == 2 || f₂.val == 2 then 3 else 5
private def witnessRouteDist (f₀ : Fin 3) : List (RouteNode (Fin 3) (Fin 2)) → ℕ
  | [] => 0 | n :: ns => witnessEdgeDist f₀ n.factory + witnessRouteDist n.factory ns
private def witnessCostNat (R : FleetRoutes (Fin 3) (Fin 2) (Fin 2)) : ℕ :=
  witnessRouteDist 0 (R 0).nodes + witnessRouteDist 1 (R 1).nodes
private noncomputable def witnessFleetCost (R : FleetRoutes (Fin 3) (Fin 2) (Fin 2)) : ℝ :=
  (witnessCostNat R : ℝ)
private def witnessR₀ : FleetRoutes (Fin 3) (Fin 2) (Fin 2)
  | 0 => ⟨[], [⟨.pickup 0, 0⟩, ⟨.delivery 0, 2⟩, ⟨.pickup 1, 1⟩, ⟨.delivery 1, 2⟩]⟩ | 1 => ⟨[], []⟩
private def witnessR₁ : FleetRoutes (Fin 3) (Fin 2) (Fin 2) :=
  relocateBlockFleet 0 1 2 3 0 witnessR₀
private def witnessDisjointB (R : FleetRoutes (Fin 3) (Fin 2) (Fin 2)) (v₁ v₂ : Fin 2) : Bool :=
  let o₁ := (R v₁).carried ++ (R v₁).nodes.map fun n ↦ n.event.orderOf
  let o₂ := (R v₂).carried ++ (R v₂).nodes.map fun n ↦ n.event.orderOf
  o₁.all fun x ↦ !(o₂.contains x)
private def isBlockB (evs : List (SignedOrder (Fin 2))) (i j : ℕ) : Bool :=
  i < j && match evs[i]?, evs[j]? with
  | some (.pickup o₁), some (.delivery o₂) => o₁ == o₂ | _, _ => false
private def isBridgeB (nodes : List (RouteNode (Fin 3) (Fin 2))) (lStart len rStart : ℕ) : Bool :=
  1 ≤ len && lStart + len ≤ rStart && rStart + len ≤ nodes.length &&
    match nodes[lStart]?, nodes[rStart]? with
    | some nL, some nR => (List.range len).all fun k ↦
        match nodes[lStart + k]?, nodes[rStart + (len - 1 - k)]? with
        | some ⟨.pickup o₁, fL⟩, some ⟨.delivery o₂, fR⟩ =>
          o₁ == o₂ && fL == nL.factory && fR == nR.factory
        | _, _ => false
    | _, _ => false
private def isMaxBridgeB (nodes : List (RouteNode (Fin 3) (Fin 2))) (lStart len rStart : ℕ) :
    Bool := isBridgeB nodes lStart len rStart &&
  (lStart == 0 || !isBridgeB nodes (lStart - 1) (len + 1) rStart) &&
  (rStart == 0 || !isBridgeB nodes lStart (len + 1) (rStart - 1))
private def witnessBlocks (r : NodeRoute (Fin 3) (Fin 2)) : List (ℕ × ℕ) :=
  (List.range r.nodes.length).flatMap fun i ↦
    ((List.range r.nodes.length).filter fun j ↦ isBlockB r.events i j).map (i, ·)
private def witnessBridges (r : NodeRoute (Fin 3) (Fin 2)) : List (ℕ × ℕ × ℕ) :=
  let n := r.nodes.length
  (List.range n).flatMap fun l ↦ ((List.range (n / 2 + 1)).filter (1 ≤ ·)).flatMap fun k ↦
    ((List.range n).filter fun rs ↦ isMaxBridgeB r.nodes l k rs).map (l, k, ·)
private def witnessBridgeNbr (R : FleetRoutes (Fin 3) (Fin 2) (Fin 2)) :
    List (FleetRoutes (Fin 3) (Fin 2) (Fin 2)) :=
  ([0, 1] : List (Fin 2)).flatMap fun v₁ ↦ (witnessBridges (R v₁)).flatMap fun (l, k, r) ↦
    (([0, 1] : List (Fin 2)).filter fun v₂ ↦ v₁ == v₂ || witnessDisjointB R v₁ v₂).flatMap fun v₂ ↦
      let m := if v₁ == v₂ then (R v₁).nodes.length - 2 * k else (R v₂).nodes.length
      (List.range (m + 1)).map fun p ↦ relocateBridgeFleet v₁ v₂ l k r p R
private def witnessExchangeNbr (R : FleetRoutes (Fin 3) (Fin 2) (Fin 2)) :
    List (FleetRoutes (Fin 3) (Fin 2) (Fin 2)) :=
  ([0, 1] : List (Fin 2)).flatMap fun v₁ ↦ (witnessBlocks (R v₁)).flatMap fun (i₁, j₁) ↦
    (([0, 1] : List (Fin 2)).filter fun v₂ ↦ v₁ == v₂ || witnessDisjointB R v₁ v₂).flatMap fun v₂ ↦
      ((witnessBlocks (R v₂)).filter fun (i₂, j₂) ↦
        if v₁ == v₂ then j₁ < i₂ || j₂ < i₁ else true).map
        fun (i₂, j₂) ↦ blockExchangeFleet v₁ v₂ i₁ j₁ i₂ j₂ R
private def witnessRelocNbr (R : FleetRoutes (Fin 3) (Fin 2) (Fin 2)) :
    List (FleetRoutes (Fin 3) (Fin 2) (Fin 2)) :=
  ([0, 1] : List (Fin 2)).flatMap fun v₁ ↦ (witnessBlocks (R v₁)).flatMap fun (i, j) ↦
    (([0, 1] : List (Fin 2)).filter fun v₂ ↦ v₁ == v₂ || witnessDisjointB R v₁ v₂).flatMap fun v₂ ↦
      let m := if v₁ == v₂ then (R v₁).nodes.length - (j + 1 - i) else (R v₂).nodes.length
      (List.range (m + 1)).map fun p ↦ relocateBlockFleet v₁ v₂ i j p R
private lemma witnessFleet_ext {R₁ R₂ : FleetRoutes (Fin 3) (Fin 2) (Fin 2)}
    (h0 : R₁ 0 = R₂ 0) (h1 : R₁ 1 = R₂ 1) : R₁ = R₂ :=
  funext fun v ↦ by fin_cases v <;> [exact h0; exact h1]
private lemma witnessStep_R₀ :
    vnsStep witnessFleetCost witnessBridgeNbr witnessExchangeNbr witnessRelocNbr witnessR₀ =
      witnessR₁ := by
  have hb0 : witnessBridges (witnessR₀ 0) = [(0, 1, 1), (2, 1, 3)] := by decide
  have hb1 : witnessBridges (witnessR₀ 1) = [] := by decide
  have hd : (([0, 1] : List (Fin 2)).filter
      fun v₂ ↦ (0 : Fin 2) == v₂ || witnessDisjointB witnessR₀ 0 v₂) = [0, 1] := by decide
  have hnbr : witnessBridgeNbr witnessR₀ =
      [relocateBridgeFleet 0 0 0 1 1 0 witnessR₀, relocateBridgeFleet 0 0 0 1 1 1 witnessR₀,
       relocateBridgeFleet 0 0 0 1 1 2 witnessR₀, relocateBridgeFleet 0 1 0 1 1 0 witnessR₀,
       relocateBridgeFleet 0 0 2 1 3 0 witnessR₀, relocateBridgeFleet 0 0 2 1 3 1 witnessR₀,
       relocateBridgeFleet 0 0 2 1 3 2 witnessR₀, relocateBridgeFleet 0 1 2 1 3 0 witnessR₀] := by
    simp only [witnessBridgeNbr, hb0, hb1, hd, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]; rfl
  have hrel : relocateBridgeFleet 0 1 2 1 3 0 witnessR₀ = witnessR₁ := witnessFleet_ext rfl rfl
  have hmem : witnessR₁ ∈ witnessBridgeNbr witnessR₀ := by rw [hnbr, hrel]; simp
  have hall : ∀ R' ∈ witnessBridgeNbr witnessR₀,
      R' = witnessR₁ ∨ (6 : ℝ) < witnessFleetCost R' := by
    rw [hnbr]; intro R' hR'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hR'
    rcases hR' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact Or.inl hrel |
        exact Or.inr (by simpa [witnessFleetCost] using (Nat.cast_lt (α := ℝ)).mpr (by decide))
  have hc1_nat : witnessCostNat witnessR₁ = 6 := by decide
  have hc0_nat : witnessCostNat witnessR₀ = 9 := by decide
  have hc1 : witnessFleetCost witnessR₁ = 6 := by simp [witnessFleetCost, hc1_nat]
  have hc0 : witnessFleetCost witnessR₀ = 9 := by simp [witnessFleetCost, hc0_nat]
  cases hbest : bestStrictImprover witnessFleetCost witnessR₀ (witnessBridgeNbr witnessR₀) with
  | none =>
    have hle := (bestStrictImprover_eq_none_iff witnessFleetCost witnessR₀ _).mp hbest _ hmem
    linarith
  | some R_star =>
    rw [vnsStep_def, hbest]
    obtain ⟨hmem_s, _, hmin_s⟩ := bestStrictImprover_spec witnessFleetCost witnessR₀ hbest
    rcases hall R_star hmem_s with rfl | hgt
    · rfl
    · exfalso; have hle := hmin_s witnessR₁ hmem; linarith
/-- Concrete multi-vehicle VNS instantiation on `Fin 2` vehicles and `Fin 2` orders using
`relocateBridgeFleet`, `blockExchangeFleet`, and `relocateBlockFleet`: starting from a
LIFO-feasible solution `R₀` of cost `9`, `vnsLoop` strictly improves to the LIFO-feasible
inter-route relocation `R₁` of cost `6` and terminates at `IsVnsLocalMin`. -/
theorem vns_twoVehicle_localMin_witness :
    ∃ (cost : FleetRoutes (Fin 3) (Fin 2) (Fin 2) → ℝ)
      (nbrBridge nbrExchange nbrReloc :
        FleetRoutes (Fin 3) (Fin 2) (Fin 2) → List (FleetRoutes (Fin 3) (Fin 2) (Fin 2)))
      (R₀ R₁ : FleetRoutes (Fin 3) (Fin 2) (Fin 2)),
      R₁ = relocateBlockFleet 0 1 2 3 0 R₀ ∧ FleetLifoFeasible R₀ ∧ FleetLifoFeasible R₁ ∧
      cost R₁ < cost R₀ ∧ vnsLoop cost nbrBridge nbrExchange nbrReloc 2 R₀ = (R₁, [R₀, R₁]) ∧
      IsVnsLocalMin cost nbrBridge nbrExchange nbrReloc R₁ ∧ ([R₀, R₁] : List _).Nodup := by
  refine ⟨witnessFleetCost, witnessBridgeNbr, witnessExchangeNbr, witnessRelocNbr,
    witnessR₀, witnessR₁, rfl, ?_⟩
  have hc1_nat : witnessCostNat witnessR₁ = 6 := by decide
  have hc1 : witnessFleetCost witnessR₁ = 6 := by simp [witnessFleetCost, hc1_nat]
  have hb0 : witnessBridges (witnessR₁ 0) = [(0, 1, 1)] := by decide
  have hb1 : witnessBridges (witnessR₁ 1) = [(0, 1, 1)] := by decide
  have hk0 : witnessBlocks (witnessR₁ 0) = [(0, 1)] := by decide
  have hk1 : witnessBlocks (witnessR₁ 1) = [(0, 1)] := by decide
  have hf0 : (([0, 1] : List (Fin 2)).filter
      fun v₂ ↦ (0 : Fin 2) == v₂ || witnessDisjointB witnessR₁ 0 v₂) = [0, 1] := by decide
  have hf1 : (([0, 1] : List (Fin 2)).filter
      fun v₂ ↦ (1 : Fin 2) == v₂ || witnessDisjointB witnessR₁ 1 v₂) = [0, 1] := by decide
  have hl0 : (witnessR₁ 0).nodes.length = 2 := by decide
  have hl1 : (witnessR₁ 1).nodes.length = 2 := by decide
  have hnbrB : witnessBridgeNbr witnessR₁ =
      [relocateBridgeFleet 0 0 0 1 1 0 witnessR₁, relocateBridgeFleet 0 1 0 1 1 0 witnessR₁,
       relocateBridgeFleet 0 1 0 1 1 1 witnessR₁, relocateBridgeFleet 0 1 0 1 1 2 witnessR₁,
       relocateBridgeFleet 1 0 0 1 1 0 witnessR₁, relocateBridgeFleet 1 0 0 1 1 1 witnessR₁,
       relocateBridgeFleet 1 0 0 1 1 2 witnessR₁, relocateBridgeFleet 1 1 0 1 1 0 witnessR₁] := by
    simp only [witnessBridgeNbr, hb0, hb1, hf0, hf1, hl0, hl1, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]; rfl
  have hnbrE : witnessExchangeNbr witnessR₁ =
      [blockExchangeFleet 0 1 0 1 0 1 witnessR₁, blockExchangeFleet 1 0 0 1 0 1 witnessR₁] := by
    simp only [witnessExchangeNbr, hk0, hk1, hf0, hf1, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]; rfl
  have hnbrR : witnessRelocNbr witnessR₁ =
      [relocateBlockFleet 0 0 0 1 0 witnessR₁, relocateBlockFleet 0 1 0 1 0 witnessR₁,
       relocateBlockFleet 0 1 0 1 1 witnessR₁, relocateBlockFleet 0 1 0 1 2 witnessR₁,
       relocateBlockFleet 1 0 0 1 0 witnessR₁, relocateBlockFleet 1 0 0 1 1 witnessR₁,
       relocateBlockFleet 1 0 0 1 2 witnessR₁, relocateBlockFleet 1 1 0 1 0 witnessR₁] := by
    simp only [witnessRelocNbr, hk0, hk1, hf0, hf1, hl0, hl1, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]; rfl
  have hmin1 : IsVnsLocalMin witnessFleetCost witnessBridgeNbr witnessExchangeNbr witnessRelocNbr
      witnessR₁ := by
    have lowerNat : ∀ {xs : List (FleetRoutes (Fin 3) (Fin 2) (Fin 2))},
        (∀ R' ∈ xs, 6 ≤ witnessCostNat R') →
        ∀ R' ∈ xs, witnessFleetCost witnessR₁ ≤ witnessFleetCost R' := fun hxs R' hR' ↦ by
      rw [hc1, witnessFleetCost]; exact (Nat.cast_le (α := ℝ)).mpr (hxs R' hR')
    rw [isVnsLocalMin_iff]
    refine ⟨lowerNat fun R' hR' ↦ ?_, lowerNat fun R' hR' ↦ ?_, lowerNat fun R' hR' ↦ ?_⟩
    · rw [hnbrB] at hR'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hR'
      rcases hR' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · rw [hnbrE] at hR'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hR'
      rcases hR' with rfl | rfl <;> decide
    · rw [hnbrR] at hR'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hR'
      rcases hR' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hstep1 := (vnsStep_eq_self_iff_isVnsLocalMin witnessFleetCost witnessBridgeNbr
    witnessExchangeNbr witnessRelocNbr witnessR₁).mpr hmin1
  have hne01 : witnessR₁ ≠ witnessR₀ := fun heq ↦ by
    have : (witnessR₁ 1).nodes.length = (witnessR₀ 1).nodes.length :=
      congrArg (fun R ↦ (R 1).nodes.length) heq
    simp [witnessR₁, witnessR₀, relocateBlockFleet_def] at this
  have hres : vnsLoop witnessFleetCost witnessBridgeNbr witnessExchangeNbr witnessRelocNbr 2
      witnessR₀ = (witnessR₁, [witnessR₀, witnessR₁]) := by
    rw [vnsLoop_succ]; dsimp only; rw [witnessStep_R₀, ite_eq_right hne01]
    rw [vnsLoop_succ]; dsimp only; rw [hstep1, ite_eq_left rfl]
  have hfeas0 : FleetLifoFeasible witnessR₀ := by
    rw [fleetLifoFeasible_iff]; intro v
    fin_cases v <;> rw [NodeRoute.isLifoFeasible_iff_runLifoStack] <;> refine ⟨?_, by decide⟩ <;>
      rw [isWellFormedSignedTrace_iff] <;> refine ⟨by decide, by decide, fun o ho ↦ ?_⟩
    · fin_cases o <;> simp_all [witnessR₀, NodeRoute.events_def, fullSignedTrace_def]
    · simp [witnessR₀, NodeRoute.events_def, fullSignedTrace_def] at ho
  have hfeas1 : FleetLifoFeasible witnessR₁ :=
    relocateBlockFleet_preserves_lifo hfeas0 (o := 1) (by rw [isRouteBlock_iff]; decide)
      fun _ ↦ by simp [witnessR₀, NodeRoute.events_def]
  have hlt : witnessFleetCost witnessR₁ < witnessFleetCost witnessR₀ := by
    simp only [witnessFleetCost]; exact (Nat.cast_lt (α := ℝ)).mpr (by decide)
  exact ⟨hfeas0, hfeas1, hlt, hres, hmin1, by simp [hne01.symm]⟩
end VnsProcedure
end Papers.arxiv_2405_01915
