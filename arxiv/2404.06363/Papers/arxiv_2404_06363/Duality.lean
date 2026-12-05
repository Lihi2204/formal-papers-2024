/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Albin, Joan Lind, Anna Melikyan,
   Pietro Poggi‐Corradini, "Minimizing the Determinant of the Graph Laplacian",
   arXiv:2404.06363, https://arxiv.org/abs/2404.06363v1, DOI: https://doi.org/10.1002/jgt.23275.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06363.Defs

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Lagrangian Duality and the Usage Cone

Log-transformed primal convex reformulation, Lagrangian convex duality, Slater strong duality,
the spanning-tree usage cone `𝒰_β`, cone-nontriviality characterization of `β`-homogeneity, and
the reduced dual objective `φ̃` for the parameterized minimum Laplacian determinant problem on
finite multigraphs (`Graph α β`) in `arXiv:2404.06363`. All results in this module are proved
under standard Lean axioms.

## Main declarations

- `logMinDetFeasible`, `sInf_logMinDetFeasible_eq_minDetInf`: feasible set of the log-transformed
  convex problem (`r ∈ ℝ^E, τ ∈ ℝ^Γ`) and equivalence of its infimum with `minDetInf`.
- `lagrangian`, `dualObj`, `usageCone`, `treeSupport`, `IsUsageConeNontrivial`, `reducedDualObj`:
  Lagrangian `ℒ(r, τ, u, t)`, `EReal` dual objective `φ(u, t)`, usage cone `𝒰_β`, tree support,
  cone nontriviality, and reduced dual objective `φ̃`.
- `dualObj_le_minDetInf`, `exists_dualObj_maximizer_eq_minDetInf`,
  `dualObj_eq_bot_of_exists_edgeUsage_ne`, `dualObj_eq_reducedDualObj`,
  `dualObj_maximizer_eq_and_mem_usageCone`, `finsum_usageCone_mul_finsum_eq`,
  `isUsageConeNontrivial_iff_isBetaHomogeneous`, `sSup_dualObj_eq_sSup_reducedDualObj`,
  `exists_isMaxOn_reducedDualObj_eq_minDetInf`: weak/strong Slater duality, dual maximizer
  structure, subset usage identity, cone nontriviality iff `β`-homogeneity, and reduced dual `φ̃`.

## Source correspondence

`main.tex`:
- `\label{sec:dual-entropy}`, `\label{eq:min-det-equiv}` (639--672): `logMinDetFeasible`,
  `sInf_logMinDetFeasible_eq_minDetInf`, `lagrangian`, `lagrangian_eq`, `dualObj`.
- `\label{lem:slater-applied}` (673--707): `dualObj_le_minDetInf`,
  `exists_dualObj_maximizer_eq_minDetInf`.
- `\label{lem:u-star-beta}`, `\label{eq:cone-ubeta}` (709--734): `usageCone`,
  `dualObj_eq_bot_of_exists_edgeUsage_ne`, `dualObj_eq_reducedDualObj`,
  `dualObj_maximizer_eq_and_mem_usageCone`.
- `\label{lem:u-beta}`, `\label{lem:homogeneous-char-U}` (736--765): `treeSupport`,
  `IsUsageConeNontrivial`, `finsum_usageCone_mul_finsum_eq`,
  `isUsageConeNontrivial_iff_isBetaHomogeneous`.
- `\label{lem:dual-rewritten}` (767--778): `reducedDualObj`,
  `sSup_dualObj_eq_sSup_reducedDualObj`, `exists_isMaxOn_reducedDualObj_eq_minDetInf`.

## Formalization Notes

None.
-/

public section

open Filter Graph Set Topology
open scoped Graph

universe u v

namespace Papers.arxiv_2404_06363

/-! ### 1. Log-Transformed Primal Problem, Lagrangian, Dual Objective, and Usage Cone `𝒰_β` -/

section LagrangianAndCone
variable {α : Type u} {β : Type v} {G : Graph α β}

private lemma finsum_trees (G : Graph α β) [Finite E(G)] (f : Set β → ℝ) :
    (∑ᶠ γ ∈ G.spanningTreeSets, f γ) = ∑ γ ∈ G.finite_spanningTreeSets.toFinset, f γ :=
  finsum_mem_eq_finite_toFinset_sum f G.finite_spanningTreeSets

private lemma finsum_edges (G : Graph α β) [Finite E(G)] (f : β → ℝ) :
    (∑ᶠ e ∈ E(G), f e) = ∑ e ∈ (Set.toFinite E(G)).toFinset, f e :=
  finsum_mem_eq_finite_toFinset_sum f (Set.toFinite E(G))

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Feasible set of the log-transformed convex minimum determinant problem (`r ∈ ℝ^E, τ ∈ ℝ^Γ`
satisfying `∑_{e ∈ E(G)} β(e) r(e) = 0` and `∑_{e ∈ E(G)} 𝒩(γ, e) r(e) ≤ τ(γ)` for `γ ∈ Γ`). -/
def logMinDetFeasible (G : Graph α β) (βw : β → ℝ) : Set ((β → ℝ) × (Set β → ℝ)) :=
  {p | (∑ᶠ e ∈ E(G), βw e * p.1 e = 0) ∧
    ∀ γ ∈ G.spanningTreeSets, ∑ᶠ e ∈ E(G), edgeUsageMatrix G γ e * p.1 e ≤ p.2 γ}

/-- Definitional expansion of `logMinDetFeasible`. -/
theorem logMinDetFeasible_def (G : Graph α β) (βw : β → ℝ) :
    logMinDetFeasible G βw = {p | (∑ᶠ e ∈ E(G), βw e * p.1 e = 0) ∧
      ∀ γ ∈ G.spanningTreeSets, ∑ᶠ e ∈ E(G), edgeUsageMatrix G γ e * p.1 e ≤ p.2 γ} := by rfl

@[simp, grind =] theorem mem_logMinDetFeasible_iff (G : Graph α β) (βw : β → ℝ)
    (p : (β → ℝ) × (Set β → ℝ)) :
    p ∈ logMinDetFeasible G βw ↔ (∑ᶠ e ∈ E(G), βw e * p.1 e = 0) ∧
      ∀ γ ∈ G.spanningTreeSets, ∑ᶠ e ∈ E(G), edgeUsageMatrix G γ e * p.1 e ≤ p.2 γ := by rfl

/-- **Equivalence of the log-transformed convex problem with the minimum determinant problem.**
Minimizing `∑_{γ ∈ Γ} exp(τ(γ))` over `(r, τ) ∈ logMinDetFeasible G βw` equals `minDetInf G βw`. -/
theorem sInf_logMinDetFeasible_eq_minDetInf (G : Graph α β) [Finite E(G)] (βw : β → ℝ) :
    sInf ((fun p : (β → ℝ) × (Set β → ℝ) ↦
      ∑ᶠ γ ∈ G.spanningTreeSets, Real.exp (p.2 γ)) '' logMinDetFeasible G βw) =
      minDetInf G βw := by
  let obj : (β → ℝ) × (Set β → ℝ) → ℝ := fun p ↦ ∑ᶠ γ ∈ G.spanningTreeSets, Real.exp (p.2 γ)
  have hne : (logMinDetFeasible G βw).Nonempty := ⟨(0, 0), by simp⟩
  have hbdd : BddBelow (obj '' logMinDetFeasible G βw) :=
    ⟨0, by rintro _ ⟨p, -, rfl⟩; exact finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦
      (Real.exp_pos _).le⟩
  rw [minDetInf_def]; refine le_antisymm ?_ ?_
  · refine le_csInf ((minDetFeasible_nonempty G βw).image (treeWeightSum G)) ?_
    rintro _ ⟨σ, hσ, rfl⟩; have hΓfin := G.finite_spanningTreeSets
    let p : (β → ℝ) × (Set β → ℝ) := (fun e ↦ Real.log (σ e), fun γ ↦ Real.log (treeWeight G σ γ))
    have hp : p ∈ logMinDetFeasible G βw :=
      ⟨(isBetaNormalized_iff_finsum_mul_log_eq_zero (G := G) hσ.1).mp hσ.2,
        fun γ hγ ↦ (log_treeWeight_eq_finsum (G := G) hσ.1 hγ).symm.le⟩
    have hval : obj p = treeWeightSum G σ := by
      dsimp only [obj, p]; rw [treeWeightSum_def, finsum_trees G, finsum_trees G]
      exact Finset.sum_congr rfl fun γ hγ ↦ Real.exp_log
        (treeWeight_pos (G := G) hσ.1 (mem_spanningTreeSets_iff.mp (hΓfin.mem_toFinset.mp hγ)).1)
    exact csInf_le hbdd ⟨p, hp, hval⟩
  · refine le_csInf (hne.image obj) ?_
    rintro _ ⟨⟨r, τ⟩, ⟨hr, hτ⟩, rfl⟩; have hΓfin := G.finite_spanningTreeSets
    let σ : β → ℝ := fun e ↦ Real.exp (r e)
    have hσ_pos : IsPosEdgeWeights G σ := fun e _ ↦ Real.exp_pos (r e)
    have hσ_feas : σ ∈ minDetFeasible G βw := ⟨hσ_pos,
      (isBetaNormalized_iff_finsum_mul_log_eq_zero (G := G) hσ_pos).mpr
        (by simp_rw [σ, Real.log_exp]; exact hr)⟩
    refine (csInf_le (bddBelow_image_treeWeightSum_minDetFeasible G βw) ⟨σ, hσ_feas, rfl⟩).trans ?_
    dsimp only [obj]; rw [treeWeightSum_def, finsum_trees G, finsum_trees G]
    refine Finset.sum_le_sum fun γ hγ ↦ ?_; have hγ_mem := hΓfin.mem_toFinset.mp hγ
    rw [← Real.exp_log (treeWeight_pos (G := G) hσ_pos (mem_spanningTreeSets_iff.mp hγ_mem).1)]
    refine Real.exp_le_exp.mpr ?_
    rw [log_treeWeight_eq_finsum (G := G) hσ_pos hγ_mem]; simp_rw [σ, Real.log_exp]
    exact hτ γ hγ_mem

/-- Lagrangian function `ℒ(r, τ, u, t)` of the log-transformed minimum determinant problem. -/
noncomputable def lagrangian (G : Graph α β) (βw r : β → ℝ) (τ u : Set β → ℝ) (t : ℝ) : ℝ :=
  ∑ᶠ γ ∈ G.spanningTreeSets, Real.exp (τ γ) +
    ∑ᶠ γ ∈ G.spanningTreeSets, u γ * ((∑ᶠ e ∈ E(G), edgeUsageMatrix G γ e * r e) - τ γ) -
    t * ∑ᶠ e ∈ E(G), βw e * r e

/-- Definitional expansion of `lagrangian`. -/
theorem lagrangian_def (G : Graph α β) (βw r : β → ℝ) (τ u : Set β → ℝ) (t : ℝ) :
    lagrangian G βw r τ u t = ∑ᶠ γ ∈ G.spanningTreeSets, Real.exp (τ γ) +
      ∑ᶠ γ ∈ G.spanningTreeSets, u γ * ((∑ᶠ e ∈ E(G), edgeUsageMatrix G γ e * r e) - τ γ) -
      t * ∑ᶠ e ∈ E(G), βw e * r e := by rfl

/-- Rearranged form of `lagrangian G` separating the `τ`-sum from the `r`-linear edge sum. -/
theorem lagrangian_eq [Finite E(G)] (βw r : β → ℝ) (τ u : Set β → ℝ) (t : ℝ) :
    lagrangian G βw r τ u t = ∑ᶠ γ ∈ G.spanningTreeSets, Real.exp (τ γ) -
      ∑ᶠ γ ∈ G.spanningTreeSets, u γ * τ γ +
      ∑ᶠ e ∈ E(G), r e * (edgeUsage G u e - t * βw e) := by
  rw [lagrangian_def, finsum_trees G, finsum_trees G, finsum_edges G, finsum_trees G,
    finsum_edges G]
  have hmid : ∑ γ ∈ G.finite_spanningTreeSets.toFinset,
      u γ * ((∑ᶠ e ∈ E(G), edgeUsageMatrix G γ e * r e) - τ γ) =
      (∑ e ∈ (Set.toFinite E(G)).toFinset, r e * edgeUsage G u e) -
        ∑ γ ∈ G.finite_spanningTreeSets.toFinset, u γ * τ γ := by
    have hexp : ∀ γ ∈ G.finite_spanningTreeSets.toFinset,
        u γ * ((∑ᶠ e ∈ E(G), edgeUsageMatrix G γ e * r e) - τ γ) =
          (∑ e ∈ (Set.toFinite E(G)).toFinset, r e * (edgeUsageMatrix G γ e * u γ)) -
            u γ * τ γ :=
      fun γ _ ↦ by
        rw [finsum_edges G, mul_sub, Finset.mul_sum]; congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_sub_distrib, Finset.sum_comm]; congr 1
    exact Finset.sum_congr rfl fun e _ ↦ by
      rw [← Finset.mul_sum, ← finsum_trees G, ← edgeUsage_def]
  rw [hmid, Finset.mul_sum]
  have hr : (∑ e ∈ (Set.toFinite E(G)).toFinset, r e * edgeUsage G u e) -
      (∑ e ∈ (Set.toFinite E(G)).toFinset, t * (βw e * r e)) =
      ∑ e ∈ (Set.toFinite E(G)).toFinset, r e * (edgeUsage G u e - t * βw e) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- Extended-real Lagrangian dual objective `φ(u, t) = inf_{r, τ} ℒ(r, τ, u, t)` in `EReal`. -/
noncomputable def dualObj (G : Graph α β) (βw : β → ℝ) (u : Set β → ℝ) (t : ℝ) : EReal :=
  ⨅ (r : β → ℝ) (τ : Set β → ℝ), (lagrangian G βw r τ u t : EReal)

/-- Definitional expansion of `dualObj`. -/
theorem dualObj_def (G : Graph α β) (βw : β → ℝ) (u : Set β → ℝ) (t : ℝ) :
    dualObj G βw u t = ⨅ (r : β → ℝ) (τ : Set β → ℝ), (lagrangian G βw r τ u t : EReal) := by rfl

/-- Convex cone `𝒰_β` of nonnegative spanning-tree weight vectors `u` whose marginal edge usage
satisfies `η_u(e) = (|V(G)| - 1) u(Γ) β(e)` for every `e ∈ E(G)`. -/
def usageCone (G : Graph α β) (βw : β → ℝ) : Set (Set β → ℝ) :=
  {u | (∀ γ ∈ G.spanningTreeSets, 0 ≤ u γ) ∧
    ∀ e ∈ E(G), edgeUsage G u e =
      ((V(G).ncard : ℝ) - 1) * (∑ᶠ γ ∈ G.spanningTreeSets, u γ) * βw e}

/-- Definitional expansion of `usageCone`. -/
theorem usageCone_def (G : Graph α β) (βw : β → ℝ) :
    usageCone G βw = {u | (∀ γ ∈ G.spanningTreeSets, 0 ≤ u γ) ∧ ∀ e ∈ E(G),
      edgeUsage G u e =
        ((V(G).ncard : ℝ) - 1) * (∑ᶠ γ ∈ G.spanningTreeSets, u γ) * βw e} := by rfl

@[simp, grind =] theorem mem_usageCone_iff (G : Graph α β) (βw : β → ℝ) (u : Set β → ℝ) :
    u ∈ usageCone G βw ↔ (∀ γ ∈ G.spanningTreeSets, 0 ≤ u γ) ∧ ∀ e ∈ E(G),
      edgeUsage G u e =
        ((V(G).ncard : ℝ) - 1) * (∑ᶠ γ ∈ G.spanningTreeSets, u γ) * βw e := by rfl

/-- The zero vector always belongs to `usageCone G βw`. -/
theorem zero_mem_usageCone (G : Graph α β) (βw : β → ℝ) : (0 : Set β → ℝ) ∈ usageCone G βw :=
  ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ by simp [edgeUsage_def]⟩

/-- `usageCone G βw` is closed under addition on finite-edge multigraphs. -/
theorem add_mem_usageCone [Finite E(G)] {βw : β → ℝ} {u v : Set β → ℝ}
    (hu : u ∈ usageCone G βw) (hv : v ∈ usageCone G βw) : u + v ∈ usageCone G βw := by
  refine ⟨fun γ hγ ↦ add_nonneg (hu.1 γ hγ) (hv.1 γ hγ), fun e he ↦ ?_⟩
  have heu : edgeUsage G (u + v) e = edgeUsage G u e + edgeUsage G v e := by
    rw [edgeUsage_def, edgeUsage_def, edgeUsage_def, finsum_trees G, finsum_trees G,
      finsum_trees G, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Pi.add_apply, mul_add]
  have hsum : (∑ᶠ γ ∈ G.spanningTreeSets, (u + v) γ) =
      (∑ᶠ γ ∈ G.spanningTreeSets, u γ) + ∑ᶠ γ ∈ G.spanningTreeSets, v γ := by
    rw [finsum_trees G, finsum_trees G, finsum_trees G, ← Finset.sum_add_distrib]; rfl
  rw [heu, hsum, hu.2 e he, hv.2 e he]; ring

/-- `usageCone G βw` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_usageCone [Finite E(G)] {βw : β → ℝ} {c : ℝ} (hc : 0 ≤ c) {u : Set β → ℝ}
    (hu : u ∈ usageCone G βw) : c • u ∈ usageCone G βw := by
  refine ⟨fun γ hγ ↦ mul_nonneg hc (hu.1 γ hγ), fun e he ↦ ?_⟩
  have heu : edgeUsage G (c • u) e = c * edgeUsage G u e := by
    rw [edgeUsage_def, edgeUsage_def, finsum_trees G, finsum_trees G, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Pi.smul_apply, smul_eq_mul]; ring
  have hsum : (∑ᶠ γ ∈ G.spanningTreeSets, (c • u) γ) = c * ∑ᶠ γ ∈ G.spanningTreeSets, u γ := by
    rw [finsum_trees G, finsum_trees G, Finset.mul_sum]; rfl
  rw [heu, hsum, hu.2 e he]; ring

/-- Support `{γ ∈ Γ | u(γ) ≠ 0}` of a spanning-tree function `u` within `G.spanningTreeSets`. -/
def treeSupport (G : Graph α β) (u : Set β → ℝ) : Set (Set β) := {γ ∈ G.spanningTreeSets | u γ ≠ 0}

/-- Definitional expansion of `treeSupport`. -/
theorem treeSupport_def (G : Graph α β) (u : Set β → ℝ) :
    treeSupport G u = {γ ∈ G.spanningTreeSets | u γ ≠ 0} := by rfl

@[simp, grind =] theorem mem_treeSupport_iff (G : Graph α β) (u : Set β → ℝ) (γ : Set β) :
    γ ∈ treeSupport G u ↔ γ ∈ G.spanningTreeSets ∧ u γ ≠ 0 := by rfl

/-- `treeSupport G u` is always a subset of `G.spanningTreeSets`. -/
theorem treeSupport_subset_spanningTreeSets (G : Graph α β) (u : Set β → ℝ) :
    treeSupport G u ⊆ G.spanningTreeSets := fun _ h ↦ h.1

/-- The usage cone `𝒰_β` is nontrivial if some `u ∈ 𝒰_β` has nonempty support on `Γ`. -/
def IsUsageConeNontrivial (G : Graph α β) (βw : β → ℝ) : Prop :=
  ∃ u ∈ usageCone G βw, (treeSupport G u).Nonempty

@[simp, grind =] theorem isUsageConeNontrivial_iff (G : Graph α β) (βw : β → ℝ) :
    IsUsageConeNontrivial G βw ↔ ∃ u ∈ usageCone G βw, (treeSupport G u).Nonempty := by rfl

end LagrangianAndCone

/-! ### 2. Slater Strong Duality, Reduced Dual Objective `φ̃`, and Usage Cone Characterizations -/

section SlaterAndReducedDual
variable {α : Type u} {β : Type v} {G : Graph α β}

private lemma ereal_eq_bot_of_forall_le {x : EReal} (h : ∀ M : ℝ, x ≤ (M : EReal)) : x = ⊥ := by
  induction x with
  | bot => rfl
  | coe a => linarith [EReal.coe_le_coe_iff.mp (h (a - 1))]
  | top => have h0 := h 0; simp at h0

private lemma ereal_le_coe_of_forall_pos_le_add {x : EReal} {b : ℝ} (hne_top : x ≠ ⊤)
    (h : ∀ ε : ℝ, 0 < ε → x ≤ ((b + ε : ℝ) : EReal)) : x ≤ (b : EReal) := by
  induction x with
  | bot => exact bot_le
  | coe a =>
    exact EReal.coe_le_coe_iff.mpr
      (le_of_forall_pos_le_add fun ε hε ↦ EReal.coe_le_coe_iff.mp (h ε hε))
  | top => exact (hne_top rfl).elim

private lemma finsum_edgeUsage_eq_ncard_sub_one_mul [Finite V(G)] [Finite E(G)] (u : Set β → ℝ) :
    ∑ᶠ e ∈ E(G), edgeUsage G u e =
      ((V(G).ncard : ℝ) - 1) * ∑ᶠ γ ∈ G.spanningTreeSets, u γ := by
  have hEfin : E(G).Finite := Set.toFinite E(G); have hΓfin := G.finite_spanningTreeSets
  rw [finsum_edges G, Finset.sum_congr rfl fun e _ ↦ by rw [edgeUsage_def, finsum_trees G],
    Finset.sum_comm]
  have htree : ∀ γ ∈ hΓfin.toFinset,
      ∑ e ∈ hEfin.toFinset, edgeUsageMatrix G γ e * u γ = ((V(G).ncard : ℝ) - 1) * u γ :=
    fun γ hγ ↦ by
      rw [← Finset.sum_mul]
      obtain ⟨hTE, -, hcard⟩ :=
        G.mem_spanningTreeSets_iff_connected_and_ncard.mp (hΓfin.mem_toFinset.mp hγ)
      have hγfin : γ.Finite := hEfin.subset hTE
      rw [← Finset.sum_subset (fun e he ↦ hEfin.mem_toFinset.mpr (hTE (hγfin.mem_toFinset.mp he)))
        (fun e _ he ↦ by simp [show e ∉ γ from fun h ↦ he (hγfin.mem_toFinset.mpr h)]),
        Finset.sum_congr rfl (fun e he ↦ by simp [hγfin.mem_toFinset.mp he] :
          ∀ e ∈ hγfin.toFinset, edgeUsageMatrix G γ e = 1),
        Finset.sum_const, nsmul_eq_mul, mul_one, ← Set.ncard_eq_toFinset_card γ hγfin]
      have hcast : (γ.ncard : ℝ) + 1 = (V(G).ncard : ℝ) := by exact_mod_cast hcard
      congr 1; linarith
  rw [Finset.sum_congr rfl htree, ← Finset.mul_sum, ← finsum_trees G]

/-- Reduced dual objective `φ̃(u) = ∑_{γ ∈ Γ} u(γ) - ∑_{γ ∈ Γ} u(γ) log u(γ)`. -/
noncomputable def reducedDualObj (G : Graph α β) (u : Set β → ℝ) : ℝ :=
  ∑ᶠ γ ∈ G.spanningTreeSets, u γ - ∑ᶠ γ ∈ G.spanningTreeSets, u γ * Real.log (u γ)

/-- Definitional expansion of `reducedDualObj`. -/
theorem reducedDualObj_def (G : Graph α β) (u : Set β → ℝ) :
    reducedDualObj G u =
      ∑ᶠ γ ∈ G.spanningTreeSets, u γ - ∑ᶠ γ ∈ G.spanningTreeSets, u γ * Real.log (u γ) := by rfl

@[simp] theorem reducedDualObj_zero (G : Graph α β) : reducedDualObj G 0 = 0 := by
  simp [reducedDualObj_def]

/-- If `η_u(e) ≠ t * β(e)` for some edge `e ∈ E(G)`, the dual objective `φ(u, t)` is `-∞` (`⊥`). -/
theorem dualObj_eq_bot_of_exists_edgeUsage_ne [Finite E(G)] {βw : β → ℝ} {u : Set β → ℝ} {t : ℝ}
    (h : ∃ e ∈ E(G), edgeUsage G u e ≠ t * βw e) : dualObj G βw u t = ⊥ := by
  classical
  obtain ⟨e₀, he₀, hne⟩ := h; have hEfin : E(G).Finite := Set.toFinite E(G)
  set δ : ℝ := edgeUsage G u e₀ - t * βw e₀; have hδ : δ ≠ 0 := sub_ne_zero.mpr hne
  set C₀ : ℝ := ∑ᶠ γ ∈ G.spanningTreeSets, Real.exp 0
  refine ereal_eq_bot_of_forall_le fun M ↦ ?_
  let r : β → ℝ := fun e ↦ if e = e₀ then (M - C₀) / δ else 0
  have hL : lagrangian G βw r 0 u t = M := by
    rw [lagrangian_eq (G := G) βw r 0 u t, finsum_edges G,
      Finset.sum_eq_single e₀ (fun e _ hee₀ ↦ by simp [r, hee₀])
        (fun hmem ↦ (hmem (hEfin.mem_toFinset.mpr he₀)).elim)]
    simp only [Pi.zero_apply, mul_zero, finsum_zero, sub_zero, r, ↓reduceIte]
    change C₀ + (M - C₀) / δ * δ = M; rw [div_mul_cancel₀ _ hδ]; ring
  rw [dualObj_def]; exact iInf₂_le_of_le r 0 (by rw [hL])

/-- When `u ≥ 0` on `Γ` and `η_u(e) = t * β(e)` on `E(G)`, `φ(u, t)` equals `φ̃(u)`. -/
theorem dualObj_eq_reducedDualObj [Finite E(G)] {βw : β → ℝ} {u : Set β → ℝ} {t : ℝ}
    (hu : ∀ γ ∈ G.spanningTreeSets, 0 ≤ u γ) (he : ∀ e ∈ E(G), edgeUsage G u e = t * βw e) :
    dualObj G βw u t = (reducedDualObj G u : EReal) := by
  classical
  have hEfin : E(G).Finite := Set.toFinite E(G); have hΓfin := G.finite_spanningTreeSets
  have hLag : ∀ (r : β → ℝ) (τ : Set β → ℝ),
      lagrangian G βw r τ u t = ∑ γ ∈ hΓfin.toFinset, (Real.exp (τ γ) - u γ * τ γ) := fun r τ ↦ by
    have h0 : ∑ e ∈ hEfin.toFinset, r e * (edgeUsage G u e - t * βw e) = 0 :=
      Finset.sum_eq_zero fun e he' ↦ by rw [he e (hEfin.mem_toFinset.mp he'), sub_self, mul_zero]
    rw [lagrangian_eq (G := G) βw r τ u t, finsum_trees G, finsum_trees G, finsum_edges G, h0,
      add_zero, ← Finset.sum_sub_distrib]
  have hRed : reducedDualObj G u = ∑ γ ∈ hΓfin.toFinset, (u γ - u γ * Real.log (u γ)) := by
    rw [reducedDualObj_def, finsum_trees G, finsum_trees G, ← Finset.sum_sub_distrib]
  refine le_antisymm ?_ ?_
  · have hne_top : dualObj G βw u t ≠ ⊤ := by
      rw [dualObj_def]
      exact ne_top_of_le_ne_top (EReal.coe_ne_top _) (iInf₂_le (0 : β → ℝ) (0 : Set β → ℝ))
    refine ereal_le_coe_of_forall_pos_le_add hne_top fun ε hε ↦ ?_
    by_cases hempty : hΓfin.toFinset = ∅
    · rw [dualObj_def]; refine iInf₂_le_of_le 0 0 (EReal.coe_le_coe_iff.mpr ?_)
      simp [hLag 0 0, hRed, hempty, hε.le]
    · have hcard_pos : 0 < (hΓfin.toFinset.card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hempty))
      let δ : ℝ := ε / (hΓfin.toFinset.card : ℝ); have hδ_pos : 0 < δ := div_pos hε hcard_pos
      let τ : Set β → ℝ := fun γ ↦ if u γ = 0 then Real.log δ else Real.log (u γ)
      rw [dualObj_def]; refine iInf₂_le_of_le 0 τ (EReal.coe_le_coe_iff.mpr ?_); rw [hLag 0 τ]
      have hterm : ∀ γ ∈ hΓfin.toFinset,
          Real.exp (τ γ) - u γ * τ γ ≤ (u γ - u γ * Real.log (u γ)) + δ := fun γ hγ ↦ by
        by_cases hu0 : u γ = 0; · simp [τ, hu0, Real.exp_log hδ_pos]
        have hpos : 0 < u γ := lt_of_le_of_ne (hu γ (hΓfin.mem_toFinset.mp hγ)) (Ne.symm hu0)
        simp only [τ, ite_eq_right hu0, Real.exp_log hpos]; linarith
      calc ∑ γ ∈ hΓfin.toFinset, (Real.exp (τ γ) - u γ * τ γ)
          ≤ ∑ γ ∈ hΓfin.toFinset, ((u γ - u γ * Real.log (u γ)) + δ) := Finset.sum_le_sum hterm
        _ = (∑ γ ∈ hΓfin.toFinset, (u γ - u γ * Real.log (u γ))) +
              (hΓfin.toFinset.card : ℝ) * δ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        _ = reducedDualObj G u + ε := by rw [← hRed, mul_div_cancel₀ _ hcard_pos.ne']
  · rw [dualObj_def]; refine le_iInf₂ fun r τ ↦ EReal.coe_le_coe_iff.mpr ?_
    rw [hRed, hLag r τ]; refine Finset.sum_le_sum fun γ hγ ↦ ?_
    rcases eq_or_lt_of_le (hu γ (hΓfin.mem_toFinset.mp hγ)) with hu0 | hpos
    · rw [← hu0]; simp [(Real.exp_pos (τ γ)).le]
    · have hexp : Real.exp (τ γ) = u γ * Real.exp (τ γ - Real.log (u γ)) := by
        rw [← Real.exp_log hpos, ← Real.exp_add, Real.log_exp]; ring_nf
      linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (τ γ - Real.log (u γ))) hpos.le]

/-- **Weak Lagrangian duality.** On any finite-edge multigraph, the dual objective is bounded above
by `minDetInf G βw` for all `u` and `t`. -/
theorem dualObj_le_minDetInf [Finite E(G)] (βw : β → ℝ) (u : Set β → ℝ) (t : ℝ) :
    dualObj G βw u t ≤ (minDetInf G βw : EReal) := by
  have hle_tw : ∀ σ ∈ minDetFeasible G βw, dualObj G βw u t ≤ (treeWeightSum G σ : EReal) := by
    intro σ hσ; have hΓfin := G.finite_spanningTreeSets
    let r : β → ℝ := fun e ↦ Real.log (σ e)
    let τ : Set β → ℝ := fun γ ↦ Real.log (treeWeight G σ γ)
    have h0 : ∑ γ ∈ hΓfin.toFinset,
        u γ * ((∑ᶠ e ∈ E(G), edgeUsageMatrix G γ e * r e) - τ γ) = 0 :=
      Finset.sum_eq_zero fun γ hγ ↦ by
        rw [← log_treeWeight_eq_finsum (G := G) hσ.1 (hΓfin.mem_toFinset.mp hγ), sub_self,
          mul_zero]
    have hL : lagrangian G βw r τ u t = treeWeightSum G σ := by
      rw [lagrangian_def, treeWeightSum_def, finsum_trees G, finsum_trees G, finsum_trees G, h0,
        add_zero, (isBetaNormalized_iff_finsum_mul_log_eq_zero (G := G) hσ.1).mp hσ.2, mul_zero,
        sub_zero]
      exact Finset.sum_congr rfl fun γ hγ ↦ Real.exp_log (treeWeight_pos (G := G) hσ.1
        (mem_spanningTreeSets_iff.mp (hΓfin.mem_toFinset.mp hγ)).1)
    rw [dualObj_def]; exact iInf₂_le_of_le r τ (by rw [hL])
  induction hval : dualObj G βw u t with
  | bot => exact bot_le
  | coe a =>
    refine EReal.coe_le_coe_iff.mpr
      (le_csInf ((minDetFeasible_nonempty G βw).image (treeWeightSum G)) ?_)
    rintro _ ⟨σ, hσ, rfl⟩; exact EReal.coe_le_coe_iff.mp (hval ▸ hle_tw σ hσ)
  | top =>
    obtain ⟨σ₀, hσ₀⟩ := minDetFeasible_nonempty G βw
    have htop := hval ▸ hle_tw σ₀ hσ₀; simp at htop

private def slaterEpigraph (G : Graph α β) (βw : β → ℝ) (sE : Finset β) (sΓ : Finset (Set β)) :
    Set (ℝ × (sΓ → ℝ) × ℝ) :=
  {w | ∃ (r : β → ℝ) (τ : Set β → ℝ),
    (∑ γ ∈ sΓ, Real.exp (τ γ) < w.1) ∧
    (∀ γ : sΓ, (∑ e ∈ sE, edgeUsageMatrix G γ.1 e * r e) - τ γ.1 < w.2.1 γ) ∧
    (∑ e ∈ sE, βw e * r e = w.2.2)}

private lemma slaterEpigraph_convex_and_open (G : Graph α β) {βw : β → ℝ} (sE : Finset β)
    (sΓ : Finset (Set β)) {e₀ : β} (he₀ : e₀ ∈ sE) (hβe₀ : 0 < βw e₀) :
    Convex ℝ (slaterEpigraph G βw sE sΓ) ∧ IsOpen (slaterEpigraph G βw sE sΓ) := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨α₁, y₁, s₁⟩ ⟨r₁, τ₁, hα₁, hy₁, hs₁⟩ ⟨α₂, y₂, s₂⟩ ⟨r₂, τ₂, hα₂, hy₂, hs₂⟩ a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_smul, zero_add] at hab ⊢; subst hab; simp only [one_smul]
      exact ⟨r₂, τ₂, hα₂, hy₂, hs₂⟩
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp only [zero_smul, add_zero] at hab ⊢; subst hab; simp only [one_smul]
      exact ⟨r₁, τ₁, hα₁, hy₁, hs₁⟩
    refine ⟨a • r₁ + b • r₂, a • τ₁ + b • τ₂, ?_, ?_, ?_⟩
    · have hle : ∑ γ ∈ sΓ, Real.exp (a * τ₁ γ + b * τ₂ γ) ≤
          a * (∑ γ ∈ sΓ, Real.exp (τ₁ γ)) + b * (∑ γ ∈ sΓ, Real.exp (τ₂ γ)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun γ _ ↦ convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab
      exact lt_of_le_of_lt hle
        (add_lt_add (mul_lt_mul_of_pos_left hα₁ ha_pos) (mul_lt_mul_of_pos_left hα₂ hb_pos))
    · intro γ
      have hsum_eq : ∑ e ∈ sE, edgeUsageMatrix G γ.1 e * (a * r₁ e + b * r₂ e) =
          a * (∑ e ∈ sE, edgeUsageMatrix G γ.1 e * r₁ e) +
            b * (∑ e ∈ sE, edgeUsageMatrix G γ.1 e * r₂ e) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      change (∑ e ∈ sE, edgeUsageMatrix G γ.1 e * (a * r₁ e + b * r₂ e)) -
          (a * τ₁ γ.1 + b * τ₂ γ.1) < a * y₁ γ + b * y₂ γ
      rw [show (∑ e ∈ sE, edgeUsageMatrix G γ.1 e * (a * r₁ e + b * r₂ e)) -
          (a * τ₁ γ.1 + b * τ₂ γ.1) = a * ((∑ e ∈ sE, edgeUsageMatrix G γ.1 e * r₁ e) - τ₁ γ.1) +
            b * ((∑ e ∈ sE, edgeUsageMatrix G γ.1 e * r₂ e) - τ₂ γ.1) by rw [hsum_eq]; ring]
      exact add_lt_add (mul_lt_mul_of_pos_left (hy₁ γ) ha_pos)
        (mul_lt_mul_of_pos_left (hy₂ γ) hb_pos)
    · dsimp only at hs₁ hs₂; change ∑ e ∈ sE, βw e * (a * r₁ e + b * r₂ e) = a * s₁ + b * s₂
      rw [← hs₁, ← hs₂, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [isOpen_iff_mem_nhds]; rintro ⟨α₀, y₀, s₀⟩ ⟨r₀, τ₀, hα₀, hy₀, hs₀⟩
    let rPert : ℝ → β → ℝ := fun s' e ↦ r₀ e + if e = e₀ then (s' - s₀) / βw e₀ else 0
    let U : Set (ℝ × (sΓ → ℝ) × ℝ) := {w | ∑ γ ∈ sΓ, Real.exp (τ₀ γ) < w.1} ∩
      ⋂ γ : sΓ, {w | (∑ e ∈ sE, edgeUsageMatrix G γ.1 e * rPert w.2.2 e) - τ₀ γ.1 < w.2.1 γ}
    have hU_open : IsOpen U := by
      refine (isOpen_lt continuous_const continuous_fst).inter (isOpen_iInter_of_finite fun γ ↦ ?_)
      refine isOpen_lt ?_ ((continuous_apply γ).comp (continuous_fst.comp continuous_snd))
      refine (continuous_sum_finset sE fun e _ ↦ continuous_const.mul ?_).sub continuous_const
      refine continuous_const.add ?_; by_cases h : e = e₀
      · simp only [ite_eq_left h]
        exact ((continuous_snd.comp continuous_snd).sub continuous_const).div_const _
      · simp only [ite_eq_right h]; exact continuous_const
    have hmemU : (α₀, y₀, s₀) ∈ U := ⟨hα₀, mem_iInter.mpr fun γ ↦ by
      have hr0 : rPert s₀ = r₀ := by funext e; simp [rPert]
      simpa [hr0] using hy₀ γ⟩
    refine mem_of_superset (hU_open.mem_nhds hmemU) ?_
    rintro ⟨α', y', s'⟩ ⟨hα', hy'⟩; refine ⟨rPert s', τ₀, hα', fun γ ↦ mem_iInter.mp hy' γ, ?_⟩
    dsimp only [rPert]; simp_rw [mul_add, Finset.sum_add_distrib, hs₀]
    rw [Finset.sum_eq_single e₀ (fun e _ hne ↦ by simp [hne]) (fun h ↦ (h he₀).elim)]
    simp [mul_div_cancel₀ _ hβe₀.ne']

private lemma slater_dual_attain_aux [Finite E(G)] {βw : β → ℝ} (hβ : IsPosEdgePMF G βw) :
    ∃ (uStar : Set β → ℝ) (tStar : ℝ), (∀ γ ∈ G.spanningTreeSets, 0 ≤ uStar γ) ∧
      (minDetInf G βw : EReal) ≤ dualObj G βw uStar tStar := by
  classical
  have hEfin : E(G).Finite := Set.toFinite E(G); have hΓfin := G.finite_spanningTreeSets
  let sE := hEfin.toFinset; let sΓ := hΓfin.toFinset
  obtain ⟨e₀, he₀⟩ := hβ.isEdgePMF.edgeSet_nonempty; set pStar : ℝ := minDetInf G βw
  let W := ℝ × (sΓ → ℝ) × ℝ; let C : Set W := slaterEpigraph G βw sE sΓ
  obtain ⟨hC_conv, hC_open⟩ :=
    slaterEpigraph_convex_and_open G sE sΓ (hEfin.mem_toFinset.mpr he₀) (hβ.1 e₀ he₀)
  have hnotMem : ((pStar, 0, 0) : W) ∉ C := by
    rintro ⟨r, τ, hα, hy, hs⟩; let σ : β → ℝ := fun e ↦ Real.exp (r e)
    have hσ_pos : IsPosEdgeWeights G σ := fun e _ ↦ Real.exp_pos (r e)
    have hσ_feas : σ ∈ minDetFeasible G βw := ⟨hσ_pos,
      (isBetaNormalized_iff_finsum_mul_log_eq_zero (G := G) hσ_pos).mpr
        (by rw [finsum_edges G]; simpa [σ, sE] using hs)⟩
    have htw_le : treeWeightSum G σ ≤ ∑ γ ∈ sΓ, Real.exp (τ γ) := by
      rw [treeWeightSum_def, finsum_trees G]; refine Finset.sum_le_sum fun γ hγ ↦ ?_
      have hγ_mem := hΓfin.mem_toFinset.mp hγ
      have hlog : Real.log (treeWeight G σ γ) < τ γ := by
        rw [log_treeWeight_eq_finsum (G := G) hσ_pos hγ_mem, finsum_edges G]
        simpa [σ, sE] using sub_neg.mp (hy ⟨γ, hγ⟩)
      rw [← Real.exp_log (treeWeight_pos (G := G) hσ_pos (mem_spanningTreeSets_iff.mp hγ_mem).1)]
      exact (Real.exp_lt_exp.mpr hlog).le
    linarith [minDetInf_le_of_mem_minDetFeasible hσ_feas]
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hC_conv hC_open hnotMem
  let lam : ℝ := f (1, 0, 0); let u₀ : sΓ → ℝ := fun γ ↦ f (0, Pi.single γ 1, 0)
  let t₀ : ℝ := -f (0, 0, 1)
  let φY : (sΓ → ℝ) →+ ℝ :=
    { toFun := fun y ↦ f (0, y, 0), map_zero' := f.map_zero
      map_add' := fun y₁ y₂ ↦ by
        rw [show ((0, y₁ + y₂, 0) : W) = (0, y₁, 0) + (0, y₂, 0) by ext <;> simp, f.map_add] }
  have hf_decomp : ∀ (α : ℝ) (y : sΓ → ℝ) (s : ℝ),
      f (α, y, s) = lam * α + (∑ γ : sΓ, u₀ γ * y γ) - t₀ * s := fun α y s ↦ by
    have hw : ((α, y, s) : W) = α • ((1, 0, 0) : W) + (0, y, 0) + s • ((0, 0, 1) : W) := by
      ext <;> simp
    have hy_sum : y = ∑ γ : sΓ, y γ • Pi.single γ 1 := by
      ext γ'; simp [Finset.sum_apply, Pi.single_apply]
    have hφY : f (0, y, 0) = ∑ γ : sΓ, u₀ γ * y γ := by
      change φY y = _; conv_lhs => rw [hy_sum, map_sum φY]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      change f (0, y γ • Pi.single γ 1, 0) = u₀ γ * y γ
      rw [show ((0, y γ • Pi.single γ 1, 0) : W) = y γ • ((0, Pi.single γ 1, 0) : W) by
        ext <;> simp, f.map_smul, smul_eq_mul, mul_comm]
    rw [hw, f.map_add, f.map_add, f.map_smul, f.map_smul, hφY]
    simp only [smul_eq_mul, lam, t₀]; ring
  have hf_sep : ∀ (α : ℝ) (y : sΓ → ℝ) (s : ℝ),
      (α, y, s) ∈ C → lam * pStar < lam * α + (∑ γ : sΓ, u₀ γ * y γ) - t₀ * s := fun α y s hm ↦ by
    have h := hf (α, y, s) hm; rw [hf_decomp pStar 0 0, hf_decomp α y s] at h; simpa using h
  let S0 : ℝ := ∑ _γ ∈ sΓ, (1 : ℝ)
  have hlam_nn : 0 ≤ lam := by
    by_contra hneg; push Not at hneg; let Usum : ℝ := ∑ γ : sΓ, u₀ γ
    let α_big : ℝ := max (S0 + 1) ((lam * pStar - Usum - 1) / lam)
    have hα_lt : ∑ _γ ∈ sΓ, Real.exp 0 < α_big := by
      rw [Real.exp_zero]; exact lt_of_lt_of_le (by linarith : S0 < S0 + 1) (le_max_left _ _)
    have hsep := hf_sep α_big (fun _ ↦ 1) 0 ⟨0, 0, hα_lt, fun _ ↦ by simp, by simp⟩
    have hle_div : (lam * pStar - Usum - 1) / lam ≤ α_big := le_max_right _ _
    have hmul := mul_le_mul_of_nonpos_left hle_div hneg.le
    rw [mul_div_cancel₀ _ hneg.ne] at hmul; simp only [mul_one, mul_zero, sub_zero] at hsep
    linarith
  have hu₀_nn : ∀ γ : sΓ, 0 ≤ u₀ γ := fun γ₀ ↦ by
    by_contra hneg; push Not at hneg
    let Rrest : ℝ := lam * (S0 + 1) + ∑ γ ∈ Finset.univ.erase γ₀, u₀ γ
    let M : ℝ := max 1 ((lam * pStar - Rrest - 1) / u₀ γ₀)
    let yM : sΓ → ℝ := Function.update (fun _ ↦ 1) γ₀ M
    have hmem : ((S0 + 1, yM, 0) : W) ∈ C := ⟨0, 0, by simp [S0], fun γ ↦ by
      by_cases h : γ = γ₀
      · subst h; simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero, yM,
          Function.update_self]; exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      · simp [yM, h], by simp⟩
    have hsep := hf_sep (S0 + 1) yM 0 hmem
    have hsum_yM : (∑ γ : sΓ, u₀ γ * yM γ) = u₀ γ₀ * M + ∑ γ ∈ Finset.univ.erase γ₀, u₀ γ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ γ₀)]
      simp only [yM, Function.update_self, add_right_inj]
      exact Finset.sum_congr rfl fun γ hγ ↦ by
        simp [Function.update_of_ne (Finset.mem_erase.mp hγ).1]
    have hle_div : (lam * pStar - Rrest - 1) / u₀ γ₀ ≤ M := le_max_right _ _
    have hmul := mul_le_mul_of_nonpos_left hle_div hneg.le
    rw [mul_div_cancel₀ _ hneg.ne] at hmul; dsimp only [Rrest] at hmul
    rw [hsum_yM, mul_zero, sub_zero] at hsep; linarith
  have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_nn fun hzero ↦ by
    let Se : ℝ := ∑ _γ ∈ sΓ, Real.exp 1
    have hsep := hf_sep (Se + 1) 0 0 ⟨0, fun _ ↦ 1, by linarith, fun _ ↦ by simp, by simp⟩
    rw [← hzero] at hsep; simp at hsep
  let uStar : Set β → ℝ := fun γ ↦
    @dite ℝ (γ ∈ sΓ) (Classical.propDecidable _) (fun hγ ↦ u₀ ⟨γ, hγ⟩ / lam) (fun _ ↦ 0)
  let tStar : ℝ := t₀ / lam
  have huStar_nn : ∀ γ ∈ G.spanningTreeSets, 0 ≤ uStar γ := fun γ hγ ↦ by
    have hγ' : γ ∈ sΓ := hΓfin.mem_toFinset.mpr hγ
    dsimp only [uStar]; rw [dite_eq_left hγ']; exact div_nonneg (hu₀_nn ⟨γ, hγ'⟩) hlam_pos.le
  refine ⟨uStar, tStar, huStar_nn, ?_⟩; rw [dualObj_def]
  refine le_iInf₂ fun r τ ↦ EReal.coe_le_coe_iff.mpr (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  let U1 : ℝ := 1 + ∑ γ ∈ sΓ, uStar γ
  have hU1_pos : 0 < U1 := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun γ hγ ↦ huStar_nn γ (hΓfin.mem_toFinset.mp hγ))
  let δ : ℝ := ε / U1; have hδ_pos : 0 < δ := div_pos hε hU1_pos
  let α' : ℝ := (∑ γ ∈ sΓ, Real.exp (τ γ)) + δ
  let y' : sΓ → ℝ := fun γ ↦ (∑ e ∈ sE, edgeUsageMatrix G γ.1 e * r e) - τ γ.1 + δ
  let s' : ℝ := ∑ e ∈ sE, βw e * r e
  have hdiv := (div_lt_div_iff_of_pos_right hlam_pos).mpr
    (hf_sep α' y' s' ⟨r, τ, by linarith, fun γ ↦ by dsimp only [y']; linarith, rfl⟩)
  rw [mul_div_cancel_left₀ _ hlam_pos.ne'] at hdiv
  have hL_eq : (lam * α' + (∑ γ : sΓ, u₀ γ * y' γ) - t₀ * s') / lam =
      lagrangian G βw r τ uStar tStar + δ * U1 := by
    rw [lagrangian_def, finsum_trees G, finsum_trees G, finsum_edges G]
    have hu_sum : (∑ γ : sΓ, u₀ γ * y' γ) / lam =
        (∑ γ ∈ sΓ, uStar γ * ((∑ᶠ e ∈ E(G), edgeUsageMatrix G γ e * r e) - τ γ)) +
          δ * ∑ γ ∈ sΓ, uStar γ := by
      rw [Finset.sum_div, ← Finset.sum_coe_sort sΓ, ← Finset.sum_coe_sort sΓ, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_; rw [finsum_edges G]
      have hu_val : uStar γ.1 = u₀ γ / lam := by dsimp only [uStar]; rw [dite_eq_left γ.2]
      rw [hu_val]; dsimp only [y', sE]; ring
    have hsplit : (lam * α' + (∑ γ : sΓ, u₀ γ * y' γ) - t₀ * s') / lam =
        α' + (∑ γ : sΓ, u₀ γ * y' γ) / lam - tStar * s' := by
      dsimp only [tStar]; field_simp [hlam_pos.ne']
    rw [hsplit, hu_sum]; dsimp only [α', s', U1, sΓ, sE]; ring
  linarith [div_mul_cancel₀ ε hU1_pos.ne']

/-- **Slater strong duality for the minimum determinant problem.** On a finite-edge multigraph with
a strictly positive edge PMF `βw`, the dual supremum over `u ≥ 0` on `Γ` and `t ∈ ℝ` is attained
and equals `minDetInf G βw`. -/
theorem exists_dualObj_maximizer_eq_minDetInf [Finite E(G)] {βw : β → ℝ} (hβ : IsPosEdgePMF G βw) :
    ∃ (uStar : Set β → ℝ) (tStar : ℝ), (∀ γ ∈ G.spanningTreeSets, 0 ≤ uStar γ) ∧
      dualObj G βw uStar tStar = (minDetInf G βw : EReal) ∧
      dualObj G βw uStar tStar =
        ⨆ (u : Set β → ℝ) (_ : ∀ γ ∈ G.spanningTreeSets, 0 ≤ u γ) (t : ℝ), dualObj G βw u t := by
  have hsup_le : (⨆ (u : Set β → ℝ) (_ : ∀ γ ∈ G.spanningTreeSets, 0 ≤ u γ) (t : ℝ),
      dualObj G βw u t) ≤ (minDetInf G βw : EReal) :=
    iSup₂_le fun u _ ↦ iSup_le fun t ↦ dualObj_le_minDetInf (G := G) βw u t
  obtain ⟨uStar, tStar, huStar, hp_le⟩ := slater_dual_attain_aux hβ
  have hdual_eq : dualObj G βw uStar tStar = (minDetInf G βw : EReal) :=
    le_antisymm (dualObj_le_minDetInf (G := G) βw uStar tStar) hp_le
  have hle_sup : dualObj G βw uStar tStar ≤
      ⨆ (u : Set β → ℝ) (_ : ∀ γ ∈ G.spanningTreeSets, 0 ≤ u γ) (t : ℝ), dualObj G βw u t :=
    le_iSup₂_of_le uStar huStar (le_iSup (fun t ↦ dualObj G βw uStar t) tStar)
  exact ⟨uStar, tStar, huStar, hdual_eq, le_antisymm hle_sup (hdual_eq ▸ hsup_le)⟩

/-- If `(uStar, tStar)` with `uStar ≥ 0` on `Γ` maximizes `dualObj G βw`, then
`tStar = (|V(G)| - 1) uStar(Γ)`, `η_{uStar}(e) = tStar * βw(e)` on `E(G)`, and
`uStar ∈ usageCone G βw`. -/
theorem dualObj_maximizer_eq_and_mem_usageCone [Finite V(G)] [Finite E(G)] {βw : β → ℝ}
    (hβ : IsEdgePMF G βw) {uStar : Set β → ℝ} {tStar : ℝ}
    (huStar : ∀ γ ∈ G.spanningTreeSets, 0 ≤ uStar γ)
    (hmax : ∀ u, (∀ γ ∈ G.spanningTreeSets, 0 ≤ u γ) → ∀ t,
      dualObj G βw u t ≤ dualObj G βw uStar tStar) :
    tStar = ((V(G).ncard : ℝ) - 1) * (∑ᶠ γ ∈ G.spanningTreeSets, uStar γ) ∧
      (∀ e ∈ E(G), edgeUsage G uStar e = tStar * βw e) ∧ uStar ∈ usageCone G βw := by
  have h0 : dualObj G βw 0 0 = (0 : EReal) := by
    rw [dualObj_eq_reducedDualObj (G := G) (u := 0) (t := 0) (fun _ _ ↦ le_rfl)
      (fun _ _ ↦ by simp [edgeUsage_def])]; simp
  have hne_bot : dualObj G βw uStar tStar ≠ ⊥ := fun hbot ↦ by
    have hle := hmax 0 (fun _ _ ↦ le_rfl) 0; rw [h0, hbot] at hle; simp at hle
  have heq : ∀ e ∈ E(G), edgeUsage G uStar e = tStar * βw e := fun e he ↦ by
    by_contra hne; exact hne_bot (dualObj_eq_bot_of_exists_edgeUsage_ne ⟨e, he, hne⟩)
  have hEfin : E(G).Finite := Set.toFinite E(G)
  have ht : tStar = ((V(G).ncard : ℝ) - 1) * ∑ᶠ γ ∈ G.spanningTreeSets, uStar γ := by
    have hsum := finsum_edgeUsage_eq_ncard_sub_one_mul (G := G) uStar
    rw [finsum_edges G, Finset.sum_congr rfl fun e he ↦ heq e (hEfin.mem_toFinset.mp he),
      ← Finset.mul_sum, ← finsum_edges G, hβ.2, mul_one] at hsum; exact hsum
  exact ⟨ht, heq, huStar, fun e he ↦ by rw [heq e he, ht]⟩

/-- **Subset edge-usage identity on `𝒰_β`.** For `u ∈ usageCone G βw` and `E' ⊆ E(G)`,
`u(Γ) β(E') = (|V(G)| - 1)⁻¹ ∑_{γ ∈ Γ} |γ ∩ E'| u(γ)`. -/
theorem finsum_usageCone_mul_finsum_eq [Finite V(G)] [Finite E(G)] [G.Loopless] (hG : G.Connected)
    {βw : β → ℝ} (hβ : IsEdgePMF G βw) {u : Set β → ℝ} (hu : u ∈ usageCone G βw)
    {E' : Set β} (hE' : E' ⊆ E(G)) :
    (∑ᶠ γ ∈ G.spanningTreeSets, u γ) * (∑ᶠ e ∈ E', βw e) =
      ((V(G).ncard : ℝ) - 1)⁻¹ * ∑ᶠ γ ∈ G.spanningTreeSets, ((γ ∩ E').ncard : ℝ) * u γ := by
  have hpos := hβ.ncard_vertexSet_sub_one_pos hG
  have hE'fin : E'.Finite := (Set.toFinite E(G)).subset hE'
  have hsum : ∑ e ∈ hE'fin.toFinset, edgeUsage G u e =
      ((V(G).ncard : ℝ) - 1) * (∑ᶠ γ ∈ G.spanningTreeSets, u γ) * ∑ᶠ e ∈ E', βw e := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hE'fin, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e he ↦ hu.2 e (hE' (hE'fin.mem_toFinset.mp he))
  have hlhs : ∑ e ∈ hE'fin.toFinset, edgeUsage G u e =
      ∑ᶠ γ ∈ G.spanningTreeSets, ((γ ∩ E').ncard : ℝ) * u γ := by
    rw [Finset.sum_congr rfl fun e _ ↦ by rw [edgeUsage_def, finsum_trees G],
      Finset.sum_comm, finsum_trees G]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_; rw [← Finset.sum_mul]; congr 1
    have hγE'fin : (γ ∩ E').Finite := hE'fin.subset inter_subset_right
    rw [← Finset.sum_subset (fun e he ↦ hE'fin.mem_toFinset.mpr (hγE'fin.mem_toFinset.mp he).2)
        (fun e he hnot ↦ by
          have he' : e ∈ E' := hE'fin.mem_toFinset.mp he
          simp [show e ∉ γ from fun h ↦ hnot (hγE'fin.mem_toFinset.mpr ⟨h, he'⟩)]),
      Finset.sum_congr rfl (fun e he ↦ by simp [(hγE'fin.mem_toFinset.mp he).1] :
        ∀ e ∈ hγE'fin.toFinset, edgeUsageMatrix G γ e = 1),
      Finset.sum_const, nsmul_eq_mul, mul_one, Set.ncard_eq_toFinset_card _ hγE'fin]
  rw [hlhs] at hsum
  calc (∑ᶠ γ ∈ G.spanningTreeSets, u γ) * (∑ᶠ e ∈ E', βw e)
      = ((V(G).ncard : ℝ) - 1)⁻¹ *
          (((V(G).ncard : ℝ) - 1) * (∑ᶠ γ ∈ G.spanningTreeSets, u γ) * ∑ᶠ e ∈ E', βw e) := by
        field_simp [hpos.ne']
    _ = ((V(G).ncard : ℝ) - 1)⁻¹ *
          ∑ᶠ γ ∈ G.spanningTreeSets, ((γ ∩ E').ncard : ℝ) * u γ := by rw [← hsum]

/-- **Characterization of cone nontriviality.** On a finite connected loopless multigraph with edge
PMF `βw`, `usageCone G βw` is nontrivial if and only if `G` is `βw`-homogeneous. -/
theorem isUsageConeNontrivial_iff_isBetaHomogeneous [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hG : G.Connected) {βw : β → ℝ} (hβ : IsEdgePMF G βw) :
    IsUsageConeNontrivial G βw ↔ IsBetaHomogeneous G βw := by
  have hpos := hβ.ncard_vertexSet_sub_one_pos hG; have hΓfin := G.finite_spanningTreeSets
  refine ⟨fun ⟨u, hu, γ₀, hγ₀⟩ ↦ ?_, fun ⟨_, μ, hμ, heq⟩ ↦ ?_⟩
  · have huγ₀ : 0 < u γ₀ := lt_of_le_of_ne (hu.1 γ₀ hγ₀.1) (Ne.symm hγ₀.2)
    set S : ℝ := ∑ᶠ γ ∈ G.spanningTreeSets, u γ
    have hS_pos : 0 < S := by
      dsimp only [S]; rw [finsum_trees G]
      exact lt_of_lt_of_le huγ₀ (Finset.single_le_sum
        (fun γ hγ ↦ hu.1 γ (hΓfin.mem_toFinset.mp hγ)) (hΓfin.mem_toFinset.mpr hγ₀.1))
    let μ : Set β → ℝ := S⁻¹ • u
    have hμ_cone : μ ∈ usageCone G βw := smul_mem_usageCone (inv_nonneg.mpr hS_pos.le) hu
    have hμ_sum : ∑ᶠ γ ∈ G.spanningTreeSets, μ γ = 1 := by
      dsimp only [μ]; rw [finsum_trees G]
      simp_rw [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← finsum_trees G]
      exact inv_mul_cancel₀ hS_pos.ne'
    refine ⟨hβ, μ, ⟨hμ_cone.1, hμ_sum⟩, fun e he ↦ ?_⟩
    rw [hμ_cone.2 e he, hμ_sum, mul_one, mul_div_cancel_left₀ _ hpos.ne']
  · have hμ_cone : μ ∈ usageCone G βw := ⟨hμ.1, fun e he ↦ by
      rw [hμ.2, mul_one, mul_comm]; exact (div_eq_iff hpos.ne').mp (heq e he)⟩
    refine ⟨μ, hμ_cone, ?_⟩; by_contra hempty
    have h0 : ∑ᶠ γ ∈ G.spanningTreeSets, μ γ = 0 := by
      rw [finsum_trees G]; refine Finset.sum_eq_zero fun γ hγ ↦ ?_
      by_contra hne; exact hempty ⟨γ, hΓfin.mem_toFinset.mp hγ, hne⟩
    exact zero_ne_one (h0 ▸ hμ.2)

private lemma bddAbove_reducedDualObj_usageCone [Finite E(G)] (βw : β → ℝ) :
    BddAbove (reducedDualObj G '' usageCone G βw) := by
  have hΓfin := G.finite_spanningTreeSets; refine ⟨(hΓfin.toFinset.card : ℝ), ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  rw [reducedDualObj_def, finsum_trees G, finsum_trees G, ← Finset.sum_sub_distrib]
  calc ∑ γ ∈ hΓfin.toFinset, (u γ - u γ * Real.log (u γ))
      ≤ ∑ _γ ∈ hΓfin.toFinset, (1 : ℝ) := Finset.sum_le_sum fun γ hγ ↦ by
          linarith [Real.self_sub_one_le_mul_log (hu.1 γ (hΓfin.mem_toFinset.mp hγ))]
    _ = (hΓfin.toFinset.card : ℝ) := by simp

/-- **Equivalence of full and reduced dual supremum.** Maximizing `φ(u, t)` over `u ≥ 0` on `Γ` and
`t ∈ ℝ` coincides with maximizing `φ̃(u)` over `u ∈ usageCone G βw`. -/
theorem sSup_dualObj_eq_sSup_reducedDualObj [Finite V(G)] [Finite E(G)] {βw : β → ℝ}
    (hβ : IsEdgePMF G βw) :
    (⨆ (u : Set β → ℝ) (_ : ∀ γ ∈ G.spanningTreeSets, 0 ≤ u γ) (t : ℝ), dualObj G βw u t) =
      ((sSup (reducedDualObj G '' usageCone G βw) : ℝ) : EReal) := by
  have hEfin : E(G).Finite := Set.toFinite E(G)
  have hbdd := bddAbove_reducedDualObj_usageCone (G := G) βw
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun u hu ↦ iSup_le fun t ↦ ?_
    by_cases hex : ∃ e ∈ E(G), edgeUsage G u e ≠ t * βw e
    · rw [dualObj_eq_bot_of_exists_edgeUsage_ne hex]; exact bot_le
    · push Not at hex
      have ht : t = ((V(G).ncard : ℝ) - 1) * ∑ᶠ γ ∈ G.spanningTreeSets, u γ := by
        have hsum := finsum_edgeUsage_eq_ncard_sub_one_mul (G := G) u
        rw [finsum_edges G, Finset.sum_congr rfl fun e he ↦ hex e (hEfin.mem_toFinset.mp he),
          ← Finset.mul_sum, ← finsum_edges G, hβ.2, mul_one] at hsum; exact hsum
      rw [dualObj_eq_reducedDualObj (G := G) hu hex]
      exact EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨u, ⟨hu, fun e he ↦ by rw [hex e he, ht]⟩, rfl⟩)
  · set L := ⨆ (u : Set β → ℝ) (_ : ∀ γ ∈ G.spanningTreeSets, 0 ≤ u γ) (t : ℝ), dualObj G βw u t
    have hle_L : ∀ u ∈ usageCone G βw, (reducedDualObj G u : EReal) ≤ L := fun u hu ↦ by
      let t : ℝ := ((V(G).ncard : ℝ) - 1) * ∑ᶠ γ ∈ G.spanningTreeSets, u γ
      rw [← dualObj_eq_reducedDualObj (G := G) (t := t) hu.1 (fun e he ↦ hu.2 e he)]
      exact le_iSup₂_of_le u hu.1 (le_iSup (fun t' ↦ dualObj G βw u t') t)
    induction hL : L with
    | bot => have h0 := hL ▸ hle_L 0 (zero_mem_usageCone G βw); simp at h0
    | coe b =>
      refine EReal.coe_le_coe_iff.mpr
        (csSup_le ⟨0, 0, zero_mem_usageCone G βw, reducedDualObj_zero G⟩ ?_)
      rintro _ ⟨u, hu, rfl⟩; exact EReal.coe_le_coe_iff.mp (hL ▸ hle_L u hu)
    | top => exact le_top

/-- **Attainment of the reduced dual maximum.** For any strictly positive edge PMF `βw`, some
`uStar ∈ usageCone G βw` maximizes `reducedDualObj G` on `usageCone G βw` with value `minDetInf`. -/
theorem exists_isMaxOn_reducedDualObj_eq_minDetInf [Finite V(G)] [Finite E(G)] {βw : β → ℝ}
    (hβ : IsPosEdgePMF G βw) : ∃ uStar ∈ usageCone G βw,
      (∀ u ∈ usageCone G βw, reducedDualObj G u ≤ reducedDualObj G uStar) ∧
        reducedDualObj G uStar = minDetInf G βw := by
  obtain ⟨uStar, tStar, huStar, hval, hsup⟩ := exists_dualObj_maximizer_eq_minDetInf hβ
  have hmax : ∀ u, (∀ γ ∈ G.spanningTreeSets, 0 ≤ u γ) → ∀ t,
      dualObj G βw u t ≤ dualObj G βw uStar tStar := fun u hu t ↦ by
    rw [hsup]; exact le_iSup₂_of_le u hu (le_iSup (fun t' ↦ dualObj G βw u t') t)
  obtain ⟨_, heq, hcone⟩ := dualObj_maximizer_eq_and_mem_usageCone hβ.isEdgePMF huStar hmax
  have hred : reducedDualObj G uStar = minDetInf G βw :=
    EReal.coe_eq_coe_iff.mp ((dualObj_eq_reducedDualObj (G := G) huStar heq).symm.trans hval)
  refine ⟨uStar, hcone, fun u hu ↦ ?_, hred⟩
  let t : ℝ := ((V(G).ncard : ℝ) - 1) * ∑ᶠ γ ∈ G.spanningTreeSets, u γ
  have hle :=
    (dualObj_eq_reducedDualObj (G := G) (t := t) hu.1 (fun e he ↦ hu.2 e he)).symm.trans_le
      (hmax u hu.1 t)
  rw [hval, ← hred] at hle; exact EReal.coe_le_coe_iff.mp hle

end SlaterAndReducedDual

end Papers.arxiv_2404_06363

end
