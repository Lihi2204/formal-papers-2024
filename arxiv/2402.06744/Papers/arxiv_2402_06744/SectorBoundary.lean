module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cecilia De Vita, Julián Fernández Bonder,
   Pablo Groisman, "The energy landscape of the Kuramoto model in random geometric graphs in a
   circle", arXiv:2402.06744, https://arxiv.org/abs/2402.06744, DOI:
   https://doi.org/10.1137/24m1642111. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_06744.GraphConcentration
public import Papers.arxiv_2402_06744.PoissonDePoissonization

import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Sector-Boundary Energy Divergence and Deterministic Twisted Equilibrium Bridge

Deterministic sector-boundary energy lower bounds, finite-`n` tail estimates, in-probability and
almost-sure boundary energy divergence, deterministic twisted-state asymptotic-stability bridge,
unsorted-graph permutation transport, and circle-RGG common-neighbor sharpness counterexample for
De Vita, Fernández Bonder, and Groisman, *The energy landscape of the Kuramoto model in random
geometric graphs in a circle* (`arXiv:2402.06744`), under standard Lean axioms.

## Main declarations

- `sortedOpenGeometricGraph`, `ncard_commonNeighbors_sortedOpenGeometricGraph`,
  `forall_adj_commonNeighbors_sortedOpenGeometricGraph_iff`,
  `frontier_kuramotoTorusEnergy_ge_of_good`,
  `frontier_kuramotoTorusEnergy_ge_one_div_eight_of_good`.
- `sectorBoundaryInfEnergy`, `measureReal_exists_frontier_kuramotoTorusEnergy_lt_le`,
  `measureReal_exists_frontier_kuramotoTorusEnergy_le_one_div_eight_le`,
  `tendsto_measureReal_sectorBoundaryInfEnergy_le`,
  `tendsto_measureReal_exists_frontier_kuramotoTorusEnergy_le`,
  `ae_eventually_forall_frontier_kuramotoTorusEnergy_ge`,
  `ae_tendsto_sInf_frontier_kuramotoTorusEnergy_atTop`.
- `torusCyclicGap_sortedAngleSample`, `exists_asymptoticallyStableKuramotoEq_sorted_of_good`,
  `asymptoticallyStableKuramotoEq_unsorted_of_sorted`,
  `exists_openGeometricGraph_geodesicDist_ge_pi_div_two_kuramotoEnergy_lt`.

## Source correspondence & errata

- `main_arxiv.tex`, lines 584–658.
- Proof-internal constant at line 642
  (`exists_openGeometricGraph_geodesicDist_ge_pi_div_two_kuramotoEnergy_lt`): on a 5-vertex circle
  RGG `openGeometricGraph ω r`, an adjacent pair at geodesic distance `π / 2` with `3` common
  neighbors at midpoint phase realizes energy `(7 - 3 * √2) * κ < 3 * κ`, so the sharp prefactor
  is `(2 - √2) * κ` rather than `κ`. Since `2 - √2 > 1 / 2 > 0`, the main theorem is unaffected.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_06744

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal Topology ProbabilityTheory

/-! ### 1. Sorted circle geometric graphs and deterministic sector-boundary energy bounds -/

section SortedGoodGraph

/-- Open-ball geometric graph on `Fin n` built from `sortedCircleSample ω` at threshold `r`. -/
def sortedOpenGeometricGraph {n : ℕ} (ω : Fin n → AddCircle (2 * Real.pi)) (r : ℝ) :
    SimpleGraph (Fin n) := openGeometricGraph (sortedCircleSample ω) r

/-- Definitional unfolding of `sortedOpenGeometricGraph`. -/
theorem sortedOpenGeometricGraph_def {n : ℕ} (ω : Fin n → AddCircle (2 * Real.pi)) (r : ℝ) :
    sortedOpenGeometricGraph ω r = openGeometricGraph (sortedCircleSample ω) r := by rfl

/-- Adjacency in `sortedOpenGeometricGraph ω r` is distinctness plus circle distance `< r` on
`sortedCircleSample ω`. -/
@[simp, grind =]
theorem sortedOpenGeometricGraph_adj {n : ℕ} (ω : Fin n → AddCircle (2 * Real.pi)) (r : ℝ)
    (i j : Fin n) : (sortedOpenGeometricGraph ω r).Adj i j ↔
      i ≠ j ∧ dist (sortedCircleSample ω i) (sortedCircleSample ω j) < r := by
  rw [sortedOpenGeometricGraph_def, openGeometricGraph_adj]

/-- Classical decidability of adjacency in `sortedOpenGeometricGraph`. -/
instance instDecidableRelSortedOpenGeometricGraphAdj {n : ℕ}
    (ω : Fin n → AddCircle (2 * Real.pi)) (r : ℝ) :
    DecidableRel (sortedOpenGeometricGraph ω r).Adj := Classical.decRel _

/-- Adjacency in `sortedOpenGeometricGraph ω r` corresponds to adjacency in
`openGeometricGraph ω r` under `circleSortPerm ω`. -/
theorem sortedOpenGeometricGraph_adj_iff {n : ℕ} (ω : Fin n → AddCircle (2 * Real.pi)) (r : ℝ)
    (i j : Fin n) : (sortedOpenGeometricGraph ω r).Adj i j ↔
      (openGeometricGraph ω r).Adj (circleSortPerm ω i) (circleSortPerm ω j) := by
  have hiso := (openGeometricGraphSortedIso ω r).map_rel_iff (a := i) (b := j)
  rw [openGeometricGraphSortedIso_apply, openGeometricGraphSortedIso_apply,
    ← sortedOpenGeometricGraph_def] at hiso
  exact hiso.symm

/-- On `SimpleGraph (Fin n)`, `(G.commonNeighbors i j).ncard` coincides with the cardinality of
`G.neighborFinset i ∩ G.neighborFinset j`. -/
theorem ncard_commonNeighbors_eq_card_neighborFinset_inter {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (i j : Fin n) :
    (G.commonNeighbors i j).ncard = #(G.neighborFinset i ∩ G.neighborFinset j) := by
  rw [show G.commonNeighbors i j = ↑(G.neighborFinset i ∩ G.neighborFinset j) by
    ext k; simp [SimpleGraph.mem_commonNeighbors], Set.ncard_coe_finset]

/-- Real-cast form of `ncard_commonNeighbors_eq_card_neighborFinset_inter`. -/
theorem cast_ncard_commonNeighbors_eq_card_neighborFinset_inter {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (i j : Fin n) :
    ((G.commonNeighbors i j).ncard : ℝ) = (#(G.neighborFinset i ∩ G.neighborFinset j) : ℝ) :=
  congrArg Nat.cast (ncard_commonNeighbors_eq_card_neighborFinset_inter G i j)

/-- Common-neighbor count in `sortedOpenGeometricGraph ω r` equals the neighbor-finset
intersection cardinality at the corresponding unsorted vertices under `circleSortPerm ω`. -/
theorem ncard_commonNeighbors_sortedOpenGeometricGraph {n : ℕ}
    (ω : Fin n → AddCircle (2 * Real.pi)) (r : ℝ) (i j : Fin n) :
    ((sortedOpenGeometricGraph ω r).commonNeighbors i j).ncard =
      #((openGeometricGraph ω r).neighborFinset (circleSortPerm ω i) ∩
        (openGeometricGraph ω r).neighborFinset (circleSortPerm ω j)) := by
  rw [← ncard_commonNeighbors_eq_card_neighborFinset_inter]
  have himg : (circleSortPerm ω) '' ((sortedOpenGeometricGraph ω r).commonNeighbors i j) =
      (openGeometricGraph ω r).commonNeighbors (circleSortPerm ω i) (circleSortPerm ω j) := by
    ext k
    simp only [Set.mem_image, SimpleGraph.mem_commonNeighbors, sortedOpenGeometricGraph_adj_iff]
    exact ⟨by rintro ⟨m, hm, rfl⟩; exact hm,
      fun hk ↦ ⟨(circleSortPerm ω).symm k, by simpa using hk, by simp⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ (circleSortPerm ω).injective]

/-- Lower bounds on common-neighbor counts over all edges of `sortedOpenGeometricGraph ω r` are
equivalent to the same lower bounds on `openGeometricGraph ω r`. -/
theorem forall_adj_commonNeighbors_sortedOpenGeometricGraph_iff {n : ℕ}
    (ω : Fin n → AddCircle (2 * Real.pi)) (r c : ℝ) :
    (∀ i j : Fin n, (sortedOpenGeometricGraph ω r).Adj i j →
      c ≤ (((sortedOpenGeometricGraph ω r).commonNeighbors i j).ncard : ℝ)) ↔
      ∀ i j : Fin n, (openGeometricGraph ω r).Adj i j →
        c ≤ (#((openGeometricGraph ω r).neighborFinset i ∩
          (openGeometricGraph ω r).neighborFinset j) : ℝ) := by
  refine ⟨fun h i j hadj ↦ ?_, fun h i j hadj ↦ ?_⟩
  · have hadj' : (sortedOpenGeometricGraph ω r).Adj
        ((circleSortPerm ω).symm i) ((circleSortPerm ω).symm j) := by
      rw [sortedOpenGeometricGraph_adj_iff]; simpa using hadj
    have hle := h ((circleSortPerm ω).symm i) ((circleSortPerm ω).symm j) hadj'
    rwa [ncard_commonNeighbors_sortedOpenGeometricGraph, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply] at hle
  · rw [ncard_commonNeighbors_sortedOpenGeometricGraph]
    exact h (circleSortPerm ω i) (circleSortPerm ω j)
      ((sortedOpenGeometricGraph_adj_iff ω r i j).mp hadj)

/-- **Deterministic sector-boundary energy lower bound on good circle-RGG samples**: if `0 < r`,
every consecutive cyclic pair `(k, ODE.cyclicPrev k)` is adjacent in
`sortedOpenGeometricGraph ω r`, and every adjacent pair has at least `n * r / (4 * π)` common
neighbors, then every `z ∈ frontier (torusSector n q)` has energy `≥ 1 / (2 * n * r ^ 2)`. -/
theorem frontier_kuramotoTorusEnergy_ge_of_good {n : ℕ} [NeZero n]
    {ω : Fin n → AddCircle (2 * Real.pi)} {r : ℝ} (hr : 0 < r)
    (hadj : ∀ k : Fin n, (sortedOpenGeometricGraph ω r).Adj k (ODE.cyclicPrev k))
    (hcn : ∀ i j : Fin n, (sortedOpenGeometricGraph ω r).Adj i j →
      (n : ℝ) * r / (4 * Real.pi) ≤
        (((sortedOpenGeometricGraph ω r).commonNeighbors i j).ncard : ℝ))
    {q : ℤ} {z : Fin n → Circle} (hz : z ∈ frontier (torusSector n q)) :
    1 / (2 * (n : ℝ) * r ^ 2) ≤
      kuramotoTorusEnergy (sortedOpenGeometricGraph ω r) (kuramotoScale n r) z := by
  have hz_not : z ∉ torusIndexDomain n := ((frontier_torusSector_eq n q).subset hz).2
  have hκ_pos : 0 < kuramotoScale n r := kuramotoScale_pos (NeZero.ne n) hr
  obtain ⟨k, _, hle⟩ := exists_two_mul_ncard_commonNeighbors_le_of_notMem_torusIndexDomain
    (sortedOpenGeometricGraph ω r) hκ_pos.le hz_not
  have hadj_k : (sortedOpenGeometricGraph ω r).Adj k (k - 1) := by
    simpa [cyclicPrev_eq_sub_one] using hadj k
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  calc 1 / (2 * (n : ℝ) * r ^ 2)
      = 2 * kuramotoScale n r * ((n : ℝ) * r / (4 * Real.pi)) := by
        rw [kuramotoScale_def]; field_simp [hn_ne, hr.ne', Real.pi_ne_zero]; ring
    _ ≤ 2 * kuramotoScale n r *
          (((sortedOpenGeometricGraph ω r).commonNeighbors k (k - 1)).ncard : ℝ) :=
        mul_le_mul_of_nonneg_left (hcn k (k - 1) hadj_k) (by positivity)
    _ ≤ kuramotoTorusEnergy (sortedOpenGeometricGraph ω r) (kuramotoScale n r) z := hle

/-- Paper-constant corollary (`1 / (8 * n * r ^ 2)`) of
`frontier_kuramotoTorusEnergy_ge_of_good`. -/
theorem frontier_kuramotoTorusEnergy_ge_one_div_eight_of_good {n : ℕ} [NeZero n]
    {ω : Fin n → AddCircle (2 * Real.pi)} {r : ℝ} (hr : 0 < r)
    (hadj : ∀ k : Fin n, (sortedOpenGeometricGraph ω r).Adj k (ODE.cyclicPrev k))
    (hcn : ∀ i j : Fin n, (sortedOpenGeometricGraph ω r).Adj i j →
      (n : ℝ) * r / (4 * Real.pi) ≤
        (((sortedOpenGeometricGraph ω r).commonNeighbors i j).ncard : ℝ))
    {q : ℤ} {z : Fin n → Circle} (hz : z ∈ frontier (torusSector n q)) :
    1 / (8 * (n : ℝ) * r ^ 2) ≤
      kuramotoTorusEnergy (sortedOpenGeometricGraph ω r) (kuramotoScale n r) z := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hden2 : 0 < 2 * (n : ℝ) * r ^ 2 := mul_pos (mul_pos zero_lt_two hn_pos) (sq_pos_of_pos hr)
  exact (one_div_lt_one_div_of_lt hden2 (by linarith)).le.trans
    (frontier_kuramotoTorusEnergy_ge_of_good hr hadj hcn hz)

end SortedGoodGraph

/-! ### 2. Sector-boundary infimum carrier, finite-`n` tail bounds, and divergence -/

section BoundaryDivergence

private abbrev Circle2Pi : Type := AddCircle (2 * Real.pi)

/-- Infimum of `kuramotoTorusEnergy` over `frontier (torusSector n q)` on the sorted circle RGG of
`ω` at radius `r` and scale `kuramotoScale n r` (`0` when `n = 0`). -/
def sectorBoundaryInfEnergy (n : ℕ) (r : ℝ) (q : ℤ) (ω : Fin n → AddCircle (2 * Real.pi)) : ℝ :=
  if hn : n = 0 then 0 else
    sInf (kuramotoTorusEnergy (sortedOpenGeometricGraph ω r) (kuramotoScale n r) ''
      @frontier _ _ (@torusSector n ⟨hn⟩ q))

/-- Definitional unfolding of `sectorBoundaryInfEnergy`. -/
theorem sectorBoundaryInfEnergy_def (n : ℕ) (r : ℝ) (q : ℤ)
    (ω : Fin n → AddCircle (2 * Real.pi)) : sectorBoundaryInfEnergy n r q ω =
      if hn : n = 0 then 0 else
        sInf (kuramotoTorusEnergy (sortedOpenGeometricGraph ω r) (kuramotoScale n r) ''
          @frontier _ _ (@torusSector n ⟨hn⟩ q)) := by rfl

/-- At `n = 0`, `sectorBoundaryInfEnergy` defaults to `0`. -/
@[simp]
theorem sectorBoundaryInfEnergy_zero (r : ℝ) (q : ℤ) (ω : Fin 0 → AddCircle (2 * Real.pi)) :
    sectorBoundaryInfEnergy 0 r q ω = 0 := by simp [sectorBoundaryInfEnergy_def]

/-- Evaluation of `sectorBoundaryInfEnergy` when `[NeZero n]`. -/
theorem sectorBoundaryInfEnergy_of_neZero {n : ℕ} [NeZero n] (r : ℝ) (q : ℤ)
    (ω : Fin n → AddCircle (2 * Real.pi)) : sectorBoundaryInfEnergy n r q ω =
      sInf (kuramotoTorusEnergy (sortedOpenGeometricGraph ω r) (kuramotoScale n r) ''
        frontier (torusSector n q)) := by simp [sectorBoundaryInfEnergy_def, NeZero.ne n]

private lemma frontier_torusSector_nonempty_of_ge {n : ℕ} [NeZero n] {q : ℤ}
    (hn : 2 * q.natAbs + 2 ≤ n) : (frontier (torusSector n q)).Nonempty := by
  have habs : |q| = (q.natAbs : ℤ) := Int.abs_eq_natAbs q
  exact frontier_torusSector_nonempty (by omega) (by omega)

private lemma exists_mem_frontier_eq_sectorBoundaryInfEnergy {n : ℕ} [NeZero n] (r : ℝ) {q : ℤ}
    (hne : (frontier (torusSector n q)).Nonempty) (ω : Fin n → Circle2Pi) :
    ∃ z₀ ∈ frontier (torusSector n q),
      kuramotoTorusEnergy (sortedOpenGeometricGraph ω r) (kuramotoScale n r) z₀ =
        sectorBoundaryInfEnergy n r q ω ∧
      ∀ z ∈ frontier (torusSector n q),
        kuramotoTorusEnergy (sortedOpenGeometricGraph ω r) (kuramotoScale n r) z₀ ≤
          kuramotoTorusEnergy (sortedOpenGeometricGraph ω r) (kuramotoScale n r) z := by
  let E := kuramotoTorusEnergy (sortedOpenGeometricGraph ω r) (kuramotoScale n r)
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := (isCompact_frontier_torusSector n q).exists_isMinOn hne
    (continuous_kuramotoTorusEnergy _ _).continuousOn
  have hleast : IsLeast (E '' frontier (torusSector n q)) (E z₀) :=
    ⟨Set.mem_image_of_mem E hz₀_mem, by rintro _ ⟨z, hz, rfl⟩; exact hz₀_min hz⟩
  rw [sectorBoundaryInfEnergy_of_neZero]
  exact ⟨z₀, hz₀_mem, hleast.csInf_eq.symm, fun z hz ↦ hz₀_min hz⟩

private def badGraphEvent {n : ℕ} [NeZero n] (r : ℝ) : Set (Fin n → Circle2Pi) :=
  {ω | ∃ i j : Fin n, (openGeometricGraph ω r).Adj i j ∧
      (#((openGeometricGraph ω r).neighborFinset i ∩
        (openGeometricGraph ω r).neighborFinset j) : ℝ) < (n : ℝ) * r / (4 * Real.pi)} ∪
    {ω | ∃ j : Fin n, ¬ (openGeometricGraph (sortedCircleSample ω) r).Adj j (ODE.cyclicPrev j)}

private lemma measurableSet_circleSortPerm_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurableSet {ω : Fin n → Circle2Pi | circleSortPerm ω = σ} := by
  have heq : {ω : Fin n → Circle2Pi | circleSortPerm ω = σ} =
      (⋂ i : Fin n, ⋂ j : Fin n, {ω | i ≤ j → angleRep (ω (σ i)) ≤ angleRep (ω (σ j))}) ∩
      (⋂ i : Fin n, ⋂ j : Fin n,
        {ω | angleRep (ω i) = angleRep (ω j) → (i ≤ j ↔ σ⁻¹ i ≤ σ⁻¹ j)}) := by
    ext ω; simp only [Set.mem_ofPred_eq, circleSortPerm_def, eq_comm (a := Tuple.sort _),
      Tuple.eq_sort_iff, Tuple.isStable_iff, Monotone, Function.comp_apply, Set.mem_inter_iff,
      Set.mem_iInter]
  rw [heq]
  have hm : ∀ k : Fin n, Measurable (fun ω : Fin n → Circle2Pi ↦ angleRep (ω k)) :=
    fun k ↦ measurable_angleRep.comp (measurable_pi_apply k)
  refine (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_).inter
    (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_)
  · by_cases hij : i ≤ j
    · convert measurableSet_le (hm (σ i)) (hm (σ j)) using 1; ext ω; simp [hij]
    · convert MeasurableSet.univ using 1; ext ω; simp [hij]
  · by_cases hp : (i ≤ j ↔ σ⁻¹ i ≤ σ⁻¹ j)
    · convert MeasurableSet.univ using 1; ext ω; exact iff_of_true (fun _ ↦ hp) trivial
    · convert (measurableSet_eq_fun (hm i) (hm j)).compl using 1
      ext ω; exact ⟨fun h heq' ↦ hp (h heq'), fun hne heq' ↦ absurd heq' hne⟩

private lemma measurableSet_badGraphEvent {n : ℕ} [NeZero n] (r : ℝ) :
    MeasurableSet (badGraphEvent (n := n) r) := by
  classical
  have hm_c : ∀ k : Fin n, Measurable (fun ω : Fin n → Circle2Pi ↦ ω k) := measurable_pi_apply
  have hm_adj : ∀ i j : Fin n, MeasurableSet {ω : Fin n → Circle2Pi |
      (openGeometricGraph ω r).Adj i j} := fun i j ↦ by
    by_cases hij : i = j
    · convert MeasurableSet.empty using 1; ext ω; simp [hij]
    · convert measurableSet_lt ((hm_c i).dist (hm_c j)) (measurable_const (a := r)) using 1
      ext ω; simp [openGeometricGraph_adj, hij]
  have hm_inter : ∀ i j : Fin n, Measurable (fun ω : Fin n → Circle2Pi ↦
      (#((openGeometricGraph ω r).neighborFinset i ∩
        (openGeometricGraph ω r).neighborFinset j) : ℝ)) := fun i j ↦ by
    have heq : (fun ω : Fin n → Circle2Pi ↦ (#((openGeometricGraph ω r).neighborFinset i ∩
        (openGeometricGraph ω r).neighborFinset j) : ℝ)) = fun ω ↦ ∑ k : Fin n,
        if (openGeometricGraph ω r).Adj i k ∧ (openGeometricGraph ω r).Adj j k then (1 : ℝ)
        else 0 := by
      ext ω
      rw [show (openGeometricGraph ω r).neighborFinset i ∩
          (openGeometricGraph ω r).neighborFinset j = Finset.univ.filter
            (fun k : Fin n ↦ (openGeometricGraph ω r).Adj i k ∧
              (openGeometricGraph ω r).Adj j k) by ext k; simp [SimpleGraph.mem_neighborFinset],
        Finset.card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [heq]; exact Finset.measurable_sum _ fun k _ ↦
      Measurable.ite ((hm_adj i k).inter (hm_adj j k)) measurable_const measurable_const
  have hm_cn : MeasurableSet {ω : Fin n → Circle2Pi | ∃ i j : Fin n,
      (openGeometricGraph ω r).Adj i j ∧ (#((openGeometricGraph ω r).neighborFinset i ∩
        (openGeometricGraph ω r).neighborFinset j) : ℝ) < (n : ℝ) * r / (4 * Real.pi)} := by
    simp only [Set.ofPred_exists, Set.ofPred_and]
    exact MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦
      (hm_adj i j).inter (measurableSet_lt (hm_inter i j) measurable_const)
  have hm_cyc : MeasurableSet {ω : Fin n → Circle2Pi |
      ∃ j : Fin n, ¬ (openGeometricGraph (sortedCircleSample ω) r).Adj j (ODE.cyclicPrev j)} := by
    rw [show {ω : Fin n → Circle2Pi | ∃ j : Fin n,
          ¬ (openGeometricGraph (sortedCircleSample ω) r).Adj j (ODE.cyclicPrev j)} =
        ⋃ σ : Equiv.Perm (Fin n), {ω | circleSortPerm ω = σ} ∩ ⋃ j : Fin n,
          {ω | ¬ (j ≠ ODE.cyclicPrev j ∧ dist (ω (σ j)) (ω (σ (ODE.cyclicPrev j))) < r)} by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
        openGeometricGraph_adj, sortedCircleSample_apply]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨circleSortPerm ω, rfl, j, hj⟩, fun ⟨_, hσ, j, hj⟩ ↦ ⟨j, hσ ▸ hj⟩⟩]
    refine MeasurableSet.iUnion fun σ ↦ (measurableSet_circleSortPerm_eq σ).inter
      (MeasurableSet.iUnion fun j ↦ ?_)
    by_cases hj : j = ODE.cyclicPrev j
    · convert MeasurableSet.univ using 1; ext ω; exact iff_of_true (fun h ↦ h.1 hj) trivial
    · convert (measurableSet_lt ((hm_c (σ j)).dist (hm_c (σ (ODE.cyclicPrev j))))
        (measurable_const (a := r))).compl using 1; ext ω; simp [hj]
  exact hm_cn.union hm_cyc

private lemma measureReal_badGraphEvent_le {n : ℕ} [NeZero n] (hn : 8 ≤ n) {r : ℝ}
    (hr : r ∈ Set.Ioc 0 Real.pi) : (circleSampleMeasure n).real (badGraphEvent (n := n) r) ≤
      (n : ℝ) ^ 2 * Real.exp (-(1 / (48 * Real.pi)) * (n : ℝ) * r) * (r / Real.pi) +
        (n : ℝ) * (1 - r / (2 * Real.pi)) ^ (n - 1) :=
  (measureReal_union_le _ _).trans <|
    add_le_add (measureReal_exists_adj_and_commonNeighbors_lt_le hn hr)
      (measureReal_exists_not_adj_cyclicPrev_le (by omega : 2 ≤ n) hr)

private lemma frontier_ge_of_notMem_badGraphEvent {n : ℕ} [NeZero n] {r : ℝ} (hr : 0 < r)
    {ω : Fin n → Circle2Pi} (hgood : ω ∉ badGraphEvent (n := n) r)
    {q : ℤ} {z : Fin n → Circle} (hz : z ∈ frontier (torusSector n q)) :
    1 / (2 * (n : ℝ) * r ^ 2) ≤
      kuramotoTorusEnergy (sortedOpenGeometricGraph ω r) (kuramotoScale n r) z := by
  simp only [badGraphEvent, Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and,
    not_lt, not_not] at hgood
  exact frontier_kuramotoTorusEnergy_ge_of_good hr hgood.2
    ((forall_adj_commonNeighbors_sortedOpenGeometricGraph_iff ω r _).mpr hgood.1) hz

/-- **Finite-`n` sector-boundary energy tail bound**: for `8 ≤ n` (`[NeZero n]`),
`r ∈ Set.Ioc 0 Real.pi`, and `q : ℤ`, the probability under `circleSampleMeasure n` that some
configuration on `frontier (torusSector n q)` has energy strictly below `1 / (2 * n * r ^ 2)` is
at most `n ^ 2 * exp (-(1 / (48 * π)) * n * r) * (r / π) + n * (1 - r / (2 * π)) ^ (n - 1)`. -/
theorem measureReal_exists_frontier_kuramotoTorusEnergy_lt_le {n : ℕ} [NeZero n] (hn : 8 ≤ n)
    {r : ℝ} (hr : r ∈ Set.Ioc 0 Real.pi) (q : ℤ) :
    (circleSampleMeasure n).real
        {ω | ∃ z ∈ frontier (torusSector n q),
          kuramotoTorusEnergy (sortedOpenGeometricGraph ω r) (kuramotoScale n r) z <
            1 / (2 * (n : ℝ) * r ^ 2)} ≤
      (n : ℝ) ^ 2 * Real.exp (-(1 / (48 * Real.pi)) * (n : ℝ) * r) * (r / Real.pi) +
        (n : ℝ) * (1 - r / (2 * Real.pi)) ^ (n - 1) := by
  have hsub : {ω : Fin n → Circle2Pi | ∃ z ∈ frontier (torusSector n q),
      kuramotoTorusEnergy (sortedOpenGeometricGraph ω r) (kuramotoScale n r) z <
        1 / (2 * (n : ℝ) * r ^ 2)} ⊆ badGraphEvent (n := n) r :=
    fun _ ⟨_, hz, hlt⟩ ↦ by_contra fun hgood ↦
      hlt.not_ge (frontier_ge_of_notMem_badGraphEvent hr.1 hgood hz)
  exact (measureReal_mono hsub).trans (measureReal_badGraphEvent_le hn hr)

/-- Paper-constant (`≤ 1 / (8 * n * r ^ 2)`) corollary of
`measureReal_exists_frontier_kuramotoTorusEnergy_lt_le`. -/
theorem measureReal_exists_frontier_kuramotoTorusEnergy_le_one_div_eight_le {n : ℕ} [NeZero n]
    (hn : 8 ≤ n) {r : ℝ} (hr : r ∈ Set.Ioc 0 Real.pi) (q : ℤ) :
    (circleSampleMeasure n).real
        {ω | ∃ z ∈ frontier (torusSector n q),
          kuramotoTorusEnergy (sortedOpenGeometricGraph ω r) (kuramotoScale n r) z ≤
            1 / (8 * (n : ℝ) * r ^ 2)} ≤
      (n : ℝ) ^ 2 * Real.exp (-(1 / (48 * Real.pi)) * (n : ℝ) * r) * (r / Real.pi) +
        (n : ℝ) * (1 - r / (2 * Real.pi)) ^ (n - 1) := by
  have hden2 : 0 < 2 * (n : ℝ) * r ^ 2 :=
    mul_pos (mul_pos zero_lt_two (Nat.cast_pos.mpr (NeZero.pos n))) (sq_pos_of_pos hr.1)
  have hlt : 1 / (8 * (n : ℝ) * r ^ 2) < 1 / (2 * (n : ℝ) * r ^ 2) :=
    one_div_lt_one_div_of_lt hden2 (by linarith)
  have hsub : {ω : Fin n → Circle2Pi | ∃ z ∈ frontier (torusSector n q),
      kuramotoTorusEnergy (sortedOpenGeometricGraph ω r) (kuramotoScale n r) z ≤
        1 / (8 * (n : ℝ) * r ^ 2)} ⊆ {ω | ∃ z ∈ frontier (torusSector n q),
      kuramotoTorusEnergy (sortedOpenGeometricGraph ω r) (kuramotoScale n r) z <
        1 / (2 * (n : ℝ) * r ^ 2)} := fun _ ⟨z, hz, hle⟩ ↦ ⟨z, hz, hle.trans_lt hlt⟩
  exact (measureReal_mono hsub).trans
    (measureReal_exists_frontier_kuramotoTorusEnergy_lt_le hn hr q)

private def boundaryTailSeq (ε : ℕ → ℝ) (n : ℕ) : ℝ :=
  if 8 ≤ n ∧ ε n ∈ Set.Ioc 0 Real.pi then
    (n : ℝ) ^ 2 * Real.exp (-(1 / (48 * Real.pi)) * (n : ℝ) * ε n) * (ε n / Real.pi) +
      (n : ℝ) * (1 - ε n / (2 * Real.pi)) ^ (n - 1) else 0

private lemma boundaryTailSeq_nonneg (ε : ℕ → ℝ) (n : ℕ) : 0 ≤ boundaryTailSeq ε n := by
  dsimp only [boundaryTailSeq]; split_ifs with h
  · have hbase_nn : 0 ≤ 1 - ε n / (2 * Real.pi) :=
      sub_nonneg.mpr ((div_le_one Real.two_pi_pos).mpr (by linarith [h.2.2, Real.pi_pos]))
    exact add_nonneg (mul_nonneg (by positivity) (div_nonneg h.2.1.le Real.pi_pos.le))
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hbase_nn _))
  · exact le_rfl

private lemma eventually_mem_Ioc_pi_of_regime {ε : ℕ → ℝ}
    (hε_sq : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 2) atTop (𝓝 0))
    (hε_log : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n / Real.log (n : ℝ)) atTop atTop) :
    ∀ᶠ n : ℕ in atTop, ε n ∈ Set.Ioc 0 Real.pi := by
  filter_upwards [eventually_pos_of_regime hε_log,
    (tendsto_zero_of_regime hε_sq).eventually (gt_mem_nhds Real.pi_pos)] with n hpos hlt
  exact ⟨hpos, hlt.le⟩

private lemma tendsto_one_div_two_mul_sq_atTop_of_regime {ε : ℕ → ℝ}
    (hε_sq : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 2) atTop (𝓝 0))
    (hε_log : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n / Real.log (n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦ 1 / (2 * (n : ℝ) * ε n ^ 2)) atTop atTop := by
  rw [tendsto_atTop]; intro b
  let B : ℝ := max b 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right b 1)
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_pos_of_regime hε_log,
    hε_sq.eventually (gt_mem_nhds (by positivity : 0 < 1 / (2 * B)))] with n hn hε_pos hlt
  have hden_pos : 0 < 2 * (n : ℝ) * ε n ^ 2 := by positivity
  have hmul := mul_lt_mul_of_pos_right hlt (by positivity : 0 < 2 * B)
  have hrhs : 1 / (2 * B) * (2 * B) = 1 := one_div_mul_cancel (by positivity)
  exact (le_max_left b 1).trans ((le_div_iff₀' hden_pos).mpr (by linarith))

private lemma summable_boundaryTailSeq_of_regime {ε : ℕ → ℝ}
    (hε_sq : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 2) atTop (𝓝 0))
    (hε_log : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n / Real.log (n : ℝ)) atTop atTop) :
    Summable (boundaryTailSeq ε) := by
  have hdom : Summable (fun n : ℕ ↦
      (n : ℝ) ^ 2 * Real.exp (-(1 / (48 * Real.pi)) * (n : ℝ) * ε n) +
        (n : ℝ) * (1 - ε n / (2 * Real.pi)) ^ (n - 1)) :=
    (summable_pow_mul_exp_neg_mul_of_regime hε_log (by positivity) 2).add
      (summable_mul_one_sub_div_two_pi_pow_of_regime hε_sq hε_log)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 8).and (eventually_mem_Ioc_pi_of_regime hε_sq hε_log))
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun m ↦ boundaryTailSeq_nonneg ε (m + N)) (fun m ↦ ?_)
    ((summable_nat_add_iff N).mpr hdom)
  have hm := hN (m + N) (Nat.le_add_left N m)
  dsimp only [boundaryTailSeq]; simp only [hm, and_self, ↓reduceIte]
  exact add_le_add
    (mul_le_of_le_one_right (by positivity) ((div_le_one Real.pi_pos).mpr hm.2.2)) le_rfl

/-- **In-probability divergence of `sectorBoundaryInfEnergy`** (indexed directly by `n : ℕ`):
under `n * ε n ^ 2 → 0` and `n * ε n / log n → +∞`, `(circleSampleMeasure n).real {ω |
sectorBoundaryInfEnergy n (ε n) q ω ≤ M} → 0` for every `q : ℤ` and `M : ℝ`. -/
theorem tendsto_measureReal_sectorBoundaryInfEnergy_le {ε : ℕ → ℝ}
    (hε_sq : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 2) atTop (𝓝 0))
    (hε_log : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n / Real.log (n : ℝ)) atTop atTop)
    (q : ℤ) (M : ℝ) : Tendsto (fun n : ℕ ↦
      (circleSampleMeasure n).real
        {ω | sectorBoundaryInfEnergy n (ε n) q ω ≤ M}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (summable_boundaryTailSeq_of_regime hε_sq hε_log).tendsto_atTop_zero
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop (max 8 (2 * q.natAbs + 2)),
    eventually_mem_Ioc_pi_of_regime hε_sq hε_log,
    (tendsto_one_div_two_mul_sq_atTop_of_regime hε_sq hε_log).eventually_gt_atTop M] with
    n hn_max hε_mem hM_lt
  have hn8 : 8 ≤ n := (le_max_left _ _).trans hn_max
  have hn_q : 2 * q.natAbs + 2 ≤ n := (le_max_right _ _).trans hn_max
  let : NeZero n := ⟨by omega⟩
  have hne := frontier_torusSector_nonempty_of_ge (q := q) hn_q
  have hsub : {ω : Fin n → Circle2Pi | sectorBoundaryInfEnergy n (ε n) q ω ≤ M} ⊆
      {ω | ∃ z ∈ frontier (torusSector n q),
        kuramotoTorusEnergy (sortedOpenGeometricGraph ω (ε n)) (kuramotoScale n (ε n)) z <
          1 / (2 * (n : ℝ) * ε n ^ 2)} := fun ω hle ↦ by
    obtain ⟨z₀, hz₀_mem, hz₀_eq, _⟩ := exists_mem_frontier_eq_sectorBoundaryInfEnergy (ε n) hne ω
    exact ⟨z₀, hz₀_mem, (hz₀_eq.trans_le hle).trans_lt hM_lt⟩
  dsimp only [boundaryTailSeq]; simp only [hn8, hε_mem, and_self, ↓reduceIte]
  exact (measureReal_mono hsub).trans
    (measureReal_exists_frontier_kuramotoTorusEnergy_lt_le hn8 hε_mem q)

/-- **In-probability sector-boundary energy divergence** (indexed by `n + 1`): under
`n * ε n ^ 2 → 0` and `n * ε n / log n → +∞`, for every `q : ℤ` and `M : ℝ`, the probability
that some `z ∈ frontier (torusSector (n + 1) q)` has energy `≤ M` tends to `0` as `n → ∞`. -/
theorem tendsto_measureReal_exists_frontier_kuramotoTorusEnergy_le {ε : ℕ → ℝ}
    (hε_sq : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 2) atTop (𝓝 0))
    (hε_log : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n / Real.log (n : ℝ)) atTop atTop)
    (q : ℤ) (M : ℝ) : Tendsto (fun n : ℕ ↦
      (circleSampleMeasure (n + 1)).real {ω | ∃ z ∈ frontier (torusSector (n + 1) q),
        kuramotoTorusEnergy (sortedOpenGeometricGraph ω (ε (n + 1)))
          (kuramotoScale (n + 1) (ε (n + 1))) z ≤ M}) atTop (𝓝 0) := by
  refine ((tendsto_measureReal_sectorBoundaryInfEnergy_le hε_sq hε_log q M).comp
    (tendsto_add_atTop_nat 1)).congr' ?_
  filter_upwards [eventually_ge_atTop (2 * q.natAbs + 1)] with n hn
  dsimp only [Function.comp_def]; congr 1; ext ω; simp only [Set.mem_ofPred_eq]
  have hne := frontier_torusSector_nonempty_of_ge (n := n + 1) (q := q) (by omega)
  obtain ⟨z₀, hz₀_mem, hz₀_eq, hz₀_min⟩ :=
    exists_mem_frontier_eq_sectorBoundaryInfEnergy (ε (n + 1)) hne ω
  exact ⟨fun h ↦ ⟨z₀, hz₀_mem, hz₀_eq.trans_le h⟩,
    fun ⟨z, hz, hle⟩ ↦ (hz₀_eq.symm.trans_le (hz₀_min z hz)).trans hle⟩

private lemma ae_eventually_notMem_badGraphEvent {ε : ℕ → ℝ}
    (hε_sq : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 2) atTop (𝓝 0))
    (hε_log : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n / Real.log (n : ℝ)) atTop atTop) :
    ∀ᵐ x ∂infiniteCircleMeasure, ∀ᶠ n : ℕ in atTop,
      ∀ (hn : NeZero n), (fun i : Fin n ↦ x i.val) ∉ @badGraphEvent n hn (ε n) := by
  let s : ℕ → Set (ℕ → Circle2Pi) := fun n ↦ if h : 8 ≤ n ∧ ε n ∈ Set.Ioc 0 Real.pi then
      (fun (x : ℕ → Circle2Pi) (i : Fin n) ↦ x i.val) ⁻¹' @badGraphEvent n ⟨by omega⟩ (ε n) else ∅
  have hs_le : ∀ n : ℕ,
      infiniteCircleMeasure (s n) ≤ ENNReal.ofReal (boundaryTailSeq ε n) := fun n ↦ by
    dsimp only [s, boundaryTailSeq]; split_ifs with h
    · let : NeZero n := ⟨by omega⟩
      rw [(measurePreserving_prefix_infiniteCircleMeasure n).measure_preimage
          (measurableSet_badGraphEvent (ε n)).nullMeasurableSet,
        ← ENNReal.ofReal_toReal (measure_ne_top (circleSampleMeasure n) _), ← measureReal_def]
      exact ENNReal.ofReal_le_ofReal (measureReal_badGraphEvent_le h.1 h.2)
    · simp
  have htsum_ne_top : (∑' n : ℕ, infiniteCircleMeasure (s n)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hs_le)
    rw [← ENNReal.ofReal_tsum_of_nonneg (boundaryTailSeq_nonneg ε)
      (summable_boundaryTailSeq_of_regime hε_sq hε_log)]
    exact ENNReal.ofReal_ne_top
  have hev_param : ∀ᶠ n : ℕ in atTop, 8 ≤ n ∧ ε n ∈ Set.Ioc 0 Real.pi :=
    (eventually_ge_atTop 8).and (eventually_mem_Ioc_pi_of_regime hε_sq hε_log)
  refine (MeasureTheory.ae_eventually_notMem htsum_ne_top).mono fun x hx ↦ ?_
  filter_upwards [hx, hev_param] with n hnotMem hparam hn
  exact fun hbad ↦ hnotMem (by dsimp only [s]; simpa [hparam] using hbad)

/-- **Quantifier-explicit almost-sure sector-boundary energy lower bound**: under
`n * ε n ^ 2 → 0` and `n * ε n / log n → +∞`, for every `q : ℤ` and
`infiniteCircleMeasure`-a.e. `x : ℕ → AddCircle (2 * Real.pi)`, eventually in `n`,
every `z ∈ frontier (torusSector n q)` has energy at least `1 / (2 * n * ε n ^ 2)`. -/
theorem ae_eventually_forall_frontier_kuramotoTorusEnergy_ge {ε : ℕ → ℝ}
    (hε_sq : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 2) atTop (𝓝 0))
    (hε_log : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n / Real.log (n : ℝ)) atTop atTop) (q : ℤ) :
    ∀ᵐ x ∂infiniteCircleMeasure, ∀ᶠ n : ℕ in atTop, ∀ (hn : NeZero n),
      ∀ z ∈ @frontier _ _ (@torusSector n hn q), 1 / (2 * (n : ℝ) * ε n ^ 2) ≤
        kuramotoTorusEnergy (sortedOpenGeometricGraph (fun i : Fin n ↦ x i.val) (ε n))
          (kuramotoScale n (ε n)) z := by
  have hpos := eventually_pos_of_regime hε_log
  refine (ae_eventually_notMem_badGraphEvent hε_sq hε_log).mono fun x hx ↦ ?_
  filter_upwards [hx, hpos] with n hgood hε_pos hn z hz
  let : NeZero n := hn
  exact frontier_ge_of_notMem_badGraphEvent hε_pos (hgood hn) hz

/-- **Almost-sure sector-boundary energy divergence**: under
`n * ε n ^ 2 → 0` and `n * ε n / log n → +∞`, for every `q : ℤ` and
`infiniteCircleMeasure`-almost every sequence `x : ℕ → AddCircle (2 * Real.pi)`,
`sectorBoundaryInfEnergy n (ε n) q (fun i : Fin n ↦ x i.val) → +∞` as `n → ∞`. -/
theorem ae_tendsto_sInf_frontier_kuramotoTorusEnergy_atTop {ε : ℕ → ℝ}
    (hε_sq : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 2) atTop (𝓝 0))
    (hε_log : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n / Real.log (n : ℝ)) atTop atTop) (q : ℤ) :
    ∀ᵐ x ∂infiniteCircleMeasure, Tendsto (fun n : ℕ ↦
      sectorBoundaryInfEnergy n (ε n) q (fun i : Fin n ↦ x i.val)) atTop atTop := by
  have hdiv := tendsto_one_div_two_mul_sq_atTop_of_regime hε_sq hε_log
  refine (ae_eventually_forall_frontier_kuramotoTorusEnergy_ge hε_sq hε_log q).mono fun x hx ↦ ?_
  refine tendsto_atTop_mono' atTop ?_ hdiv
  filter_upwards [hx, eventually_ge_atTop (2 * q.natAbs + 2)] with n hlb hn_q
  let : NeZero n := ⟨by omega⟩
  have hne := frontier_torusSector_nonempty_of_ge (q := q) hn_q
  obtain ⟨z₀, hz₀_mem, hz₀_eq, _⟩ := exists_mem_frontier_eq_sectorBoundaryInfEnergy (ε n) hne
    (fun i : Fin n ↦ x i.val)
  rw [← hz₀_eq]; exact hlb ⟨by omega⟩ z₀ hz₀_mem

end BoundaryDivergence

/-! ### 3. Deterministic twisted-state equilibrium bridge and unsorted graph transport -/

section TwistedEquilibriumBridge

/-- `torusCyclicGap` of `sortedAngleSample ω` coincides with `cyclicAngleGap ω`. -/
@[simp, grind =]
theorem torusCyclicGap_sortedAngleSample {n : ℕ} [NeZero n]
    (ω : Fin n → AddCircle (2 * Real.pi)) (j : Fin n) :
    torusCyclicGap (sortedAngleSample ω) j = cyclicAngleGap ω j := by
  rw [torusCyclicGap_def, cyclicAngleGap_def]

/-- **Deterministic twisted-state equilibrium bridge on `sortedOpenGeometricGraph`**: if `0 < r`,
`|(q : ℝ)| * r < π`, every consecutive cyclic angle gap lies in `(0, r)`,
`sortedOpenGeometricGraph ω r` is connected with consecutive cyclic edges and common-neighbor
lower bound `n * r / (4 * π)`, and the sampled `q`-twisted state has energy strictly below
`(2 - √2) / (4 * n * r ^ 2)`, then `sortedOpenGeometricGraph ω r` admits an asymptotically stable
equilibrium `uStar` in sector `q` with energy at most `sampleKuramotoEnergy n r (q * ·) ω`. -/
theorem exists_asymptoticallyStableKuramotoEq_sorted_of_good {n : ℕ} [NeZero n]
    {r : ℝ} (hr : 0 < r) {q : ℤ} (hq : |(q : ℝ)| * r < Real.pi)
    {ω : Fin n → AddCircle (2 * Real.pi)}
    (hgap : ∀ j : Fin n, cyclicAngleGap ω j ∈ Set.Ioo 0 r)
    (hadj : ∀ j : Fin n, (sortedOpenGeometricGraph ω r).Adj j (ODE.cyclicPrev j))
    (hconn : (sortedOpenGeometricGraph ω r).Connected)
    (hcn : ∀ i j : Fin n, (sortedOpenGeometricGraph ω r).Adj i j →
      (n : ℝ) * r / (4 * Real.pi) ≤
        (((sortedOpenGeometricGraph ω r).commonNeighbors i j).ncard : ℝ))
    (henergy : sampleKuramotoEnergy n r (fun x : ℝ ↦ (q : ℝ) * x) ω <
      (2 - Real.sqrt 2) / (4 * (n : ℝ) * r ^ 2)) :
    ∃ uStar : EuclideanSpace ℝ (Fin n),
      IsAsymptoticallyStableKuramotoEq (sortedOpenGeometricGraph ω r)
        (kuramotoScale n r) q uStar ∧
      kuramotoEnergy (sortedOpenGeometricGraph ω r) (kuramotoScale n r) uStar ≤
        sampleKuramotoEnergy n r (fun x : ℝ ↦ (q : ℝ) * x) ω := by
  let z₀ : Fin n → Circle := fun j ↦ Circle.exp ((q : ℝ) * sortedAngleSample ω j)
  have hz₀_sec : z₀ ∈ torusSector n q := by
    refine twistedExp_mem_torusSector fun j ↦ ?_
    rcases hgap j with ⟨hpos, hlt⟩
    rw [torusCyclicGap_sortedAngleSample, abs_mul, abs_of_pos hpos]
    exact (mul_le_mul_of_nonneg_left hlt.le (abs_nonneg _)).trans_lt hq
  have hz₀_phase : z₀ =
      phaseToTorus (sampledPhaseVec (fun x : ℝ ↦ (q : ℝ) * x) (sortedCircleSample ω)) := by
    ext j; simp [z₀, phaseToTorus_apply, sampledPhaseVec_apply, sortedAngleSample_apply]
  have hz₀_energy :
      kuramotoTorusEnergy (sortedOpenGeometricGraph ω r) (kuramotoScale n r) z₀ =
        sampleKuramotoEnergy n r (fun x : ℝ ↦ (q : ℝ) * x) ω := by
    rw [hz₀_phase, kuramotoTorusEnergy_phaseToTorus, sortedOpenGeometricGraph_def,
      ← sampleKuramotoEnergy_def, sampleKuramotoEnergy_sortedCircleSample]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hκ_pos : 0 < kuramotoScale n r := kuramotoScale_pos (NeZero.ne n) hr
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsqrt2_lt_two : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' zero_lt_two]; norm_num
  have hnr2_pos : 0 < (n : ℝ) * r ^ 2 := mul_pos hn_pos (sq_pos_of_pos hr)
  have hfront : ∀ z ∈ frontier (torusSector n q),
      kuramotoTorusEnergy (sortedOpenGeometricGraph ω r) (kuramotoScale n r) z₀ <
        kuramotoTorusEnergy (sortedOpenGeometricGraph ω r) (kuramotoScale n r) z := fun z hz ↦ by
    have hge := frontier_kuramotoTorusEnergy_ge_of_good hr hadj hcn hz
    have hcmp : (2 - Real.sqrt 2) / (4 * (n : ℝ) * r ^ 2) < 1 / (2 * (n : ℝ) * r ^ 2) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
    exact (hz₀_energy.trans_lt (henergy.trans hcmp)).trans_le hge
  have hcn_bound : ∀ i j : Fin n, (sortedOpenGeometricGraph ω r).Adj i j →
      kuramotoTorusEnergy (sortedOpenGeometricGraph ω r) (kuramotoScale n r) z₀ <
        (2 - Real.sqrt 2) * kuramotoScale n r *
          (((sortedOpenGeometricGraph ω r).commonNeighbors i j).ncard : ℝ) := fun i j hadj_ij ↦ by
    have hmul_le : (2 - Real.sqrt 2) / (4 * (n : ℝ) * r ^ 2) ≤ (2 - Real.sqrt 2) *
        kuramotoScale n r * (((sortedOpenGeometricGraph ω r).commonNeighbors i j).ncard : ℝ) := by
      rw [show (2 - Real.sqrt 2) / (4 * (n : ℝ) * r ^ 2) =
        (2 - Real.sqrt 2) * kuramotoScale n r * ((n : ℝ) * r / (4 * Real.pi)) by
          rw [kuramotoScale_def]; field_simp [hn_pos.ne', hr.ne', Real.pi_ne_zero]]
      exact mul_le_mul_of_nonneg_left (hcn i j hadj_ij)
        (mul_nonneg (sub_nonneg.mpr hsqrt2_lt_two.le) hκ_pos.le)
    exact (hz₀_energy.trans_lt henergy).trans_le hmul_le
  obtain ⟨uStar, hstab, hle⟩ :=
    exists_asymptoticallyStableKuramotoEq_of_sector_bounds hconn hκ_pos hz₀_sec hfront hcn_bound
  exact ⟨uStar, hstab, hz₀_energy ▸ hle⟩

private def permEuclidCLM {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp <|
    ContinuousLinearMap.pi fun i : Fin n ↦
      (EuclideanSpace.proj (σ.symm i) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)

@[simp] private lemma permEuclidCLM_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (u : EuclideanSpace ℝ (Fin n)) (i : Fin n) : permEuclidCLM σ u i = u (σ.symm i) := rfl

private lemma permEuclidCLM_symm_comp {n : ℕ} (σ : Equiv.Perm (Fin n))
    (u : EuclideanSpace ℝ (Fin n)) : permEuclidCLM σ.symm (permEuclidCLM σ u) = u := by
  ext i; simp

private lemma permEuclidCLM_comp_symm {n : ℕ} (σ : Equiv.Perm (Fin n))
    (u : EuclideanSpace ℝ (Fin n)) : permEuclidCLM σ (permEuclidCLM σ.symm u) = u := by
  ext i; simp

private lemma norm_permEuclidCLM {n : ℕ} (σ : Equiv.Perm (Fin n))
    (u : EuclideanSpace ℝ (Fin n)) : ‖permEuclidCLM σ u‖ = ‖u‖ := by
  have hsq : ‖permEuclidCLM σ u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    exact Equiv.sum_comp σ.symm fun i ↦ (u i) ^ 2
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma mem_kuramotoZeroSumSubspace_permEuclidCLM {n : ℕ} (σ : Equiv.Perm (Fin n))
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ kuramotoZeroSumSubspace n) :
    permEuclidCLM σ u ∈ kuramotoZeroSumSubspace n := by
  rw [mem_kuramotoZeroSumSubspace_iff] at hu ⊢; exact (Equiv.sum_comp σ.symm fun i ↦ u i).trans hu

private lemma kuramotoVectorField_unsorted_eq {n : ℕ} (ω : Fin n → AddCircle (2 * Real.pi))
    (r κ : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    kuramotoVectorField (openGeometricGraph ω r) κ (permEuclidCLM (circleSortPerm ω) u) =
      permEuclidCLM (circleSortPerm ω)
        (kuramotoVectorField (sortedOpenGeometricGraph ω r) κ u) := by
  classical
  let σ := circleSortPerm ω
  ext i; simp only [kuramotoVectorField_apply, permEuclidCLM_apply]; congr 1
  refine Fintype.sum_equiv σ.symm _ _ fun j ↦ ?_
  have hadj : (openGeometricGraph ω r).Adj i j ↔
      (sortedOpenGeometricGraph ω r).Adj (σ.symm i) (σ.symm j) := by
    rw [sortedOpenGeometricGraph_adj_iff]; simp [σ]
  simp only [hadj]; rfl

/-- **Unsorted-graph asymptotic-stability transport**: if `uStar` satisfies
`IsAsymptoticallyStableKuramotoEq (sortedOpenGeometricGraph ω r) κ q uStar`, then relabeling
coordinates via `(circleSortPerm ω).symm` produces an asymptotically stable equilibrium
`uUnsorted := WithLp.toLp 2 (fun i ↦ uStar ((circleSortPerm ω).symm i))` of
`kuramotoVectorField (openGeometricGraph ω r) κ` on `kuramotoZeroSumSubspace n` whose
counterclockwise sorted torus projection `(phaseToTorus uUnsorted) ∘ circleSortPerm ω` equals
`phaseToTorus uStar ∈ torusSector n q` and preserves `kuramotoEnergy`. -/
theorem asymptoticallyStableKuramotoEq_unsorted_of_sorted {n : ℕ} [NeZero n]
    (ω : Fin n → AddCircle (2 * Real.pi)) (r κ : ℝ) (q : ℤ) {uStar : EuclideanSpace ℝ (Fin n)}
    (hstab : IsAsymptoticallyStableKuramotoEq (sortedOpenGeometricGraph ω r) κ q uStar) :
    let uUnsorted : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (fun i ↦ uStar ((circleSortPerm ω).symm i))
    uUnsorted ∈ kuramotoZeroSumSubspace n ∧
      (phaseToTorus uUnsorted) ∘ circleSortPerm ω = phaseToTorus uStar ∧
      (phaseToTorus uUnsorted) ∘ circleSortPerm ω ∈ torusSector n q ∧
      kuramotoEnergy (openGeometricGraph ω r) κ uUnsorted =
        kuramotoEnergy (sortedOpenGeometricGraph ω r) κ uStar ∧
      kuramotoVectorField (openGeometricGraph ω r) κ uUnsorted = 0 ∧
      (∀ ε > 0, ∃ δ > 0, ∀ u₀ ∈ kuramotoZeroSumSubspace n, ‖u₀ - uUnsorted‖ < δ →
        ∀ u : ℝ → EuclideanSpace ℝ (Fin n), u 0 = u₀ →
          (∀ t ∈ Set.Ici (0 : ℝ),
            HasDerivWithinAt u (kuramotoVectorField (openGeometricGraph ω r) κ (u t))
              (Set.Ici 0) t) → ∀ t ∈ Set.Ici (0 : ℝ), ‖u t - uUnsorted‖ < ε) ∧
      (∃ δ > 0, ∀ u₀ ∈ kuramotoZeroSumSubspace n, ‖u₀ - uUnsorted‖ < δ →
        (∃ u : ℝ → EuclideanSpace ℝ (Fin n), u 0 = u₀ ∧ ∀ t ∈ Set.Ici (0 : ℝ),
          u t ∈ kuramotoZeroSumSubspace n ∧
            HasDerivAt u (kuramotoVectorField (openGeometricGraph ω r) κ (u t)) t) ∧
        ∀ u : ℝ → EuclideanSpace ℝ (Fin n), u 0 = u₀ →
          (∀ t ∈ Set.Ici (0 : ℝ),
            HasDerivWithinAt u (kuramotoVectorField (openGeometricGraph ω r) κ (u t))
              (Set.Ici 0) t) → Tendsto u atTop (𝓝 uUnsorted)) := by
  classical
  rw [isAsymptoticallyStableKuramotoEq_iff] at hstab
  obtain ⟨hu_sub, hu_sec, hu_eq, hlyap, ⟨δ₁, hδ₁_pos, hattr⟩⟩ := hstab
  let σ := circleSortPerm ω; let L := permEuclidCLM σ; let Linv := permEuclidCLM σ.symm
  have htoLp : WithLp.toLp 2 (fun i : Fin n ↦ uStar (σ.symm i)) = L uStar := by ext i; rfl
  dsimp only; rw [htoLp]
  have hnorm_sub : ∀ x : EuclideanSpace ℝ (Fin n), ‖Linv x - uStar‖ = ‖x - L uStar‖ := fun x ↦ by
    rw [← norm_permEuclidCLM σ (Linv x - uStar), map_sub, permEuclidCLM_comp_symm]
  have hphase : (phaseToTorus (L uStar)) ∘ σ = phaseToTorus uStar := by
    ext j; simp [L, phaseToTorus_apply, σ]
  have henergy : kuramotoEnergy (openGeometricGraph ω r) κ (L uStar) =
      kuramotoEnergy (sortedOpenGeometricGraph ω r) κ uStar := by
    rw [kuramotoEnergy_def, kuramotoEnergy_def]; congr 1
    refine Fintype.sum_equiv σ.symm _ _ fun i ↦ Fintype.sum_equiv σ.symm _ _ fun j ↦ ?_
    have hadj : (openGeometricGraph ω r).Adj i j ↔
        (sortedOpenGeometricGraph ω r).Adj (σ.symm i) (σ.symm j) := by
      rw [sortedOpenGeometricGraph_adj_iff]; simp [σ]
    simp only [hadj, L, permEuclidCLM_apply]
  have hvf_eq : kuramotoVectorField (openGeometricGraph ω r) κ (L uStar) = 0 := by
    rw [kuramotoVectorField_unsorted_eq, hu_eq, map_zero]
  have hsol_pull : ∀ {u : ℝ → EuclideanSpace ℝ (Fin n)},
      (∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt u (kuramotoVectorField (openGeometricGraph ω r) κ (u t)) (Set.Ici 0) t) →
      ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt (fun s ↦ Linv (u s))
          (kuramotoVectorField (sortedOpenGeometricGraph ω r) κ (Linv (u t))) (Set.Ici 0) t :=
    fun {u} hu t ht ↦ by
      have hd := Linv.hasFDerivAt.comp_hasDerivWithinAt t (hu t ht)
      have hvf : Linv (kuramotoVectorField (openGeometricGraph ω r) κ (u t)) =
          kuramotoVectorField (sortedOpenGeometricGraph ω r) κ (Linv (u t)) := by
        conv_lhs => rw [← permEuclidCLM_comp_symm σ (u t), kuramotoVectorField_unsorted_eq,
          permEuclidCLM_symm_comp]
      rwa [hvf] at hd
  refine ⟨mem_kuramotoZeroSumSubspace_permEuclidCLM σ hu_sub, hphase, hphase ▸ hu_sec,
    henergy, hvf_eq, ?_, ?_⟩
  · intro ε hε; obtain ⟨δ, hδ_pos, hδ⟩ := hlyap ε hε
    refine ⟨δ, hδ_pos, fun u₀ hu₀_sub hu₀_lt u hu0 hu t ht ↦ ?_⟩
    rw [← hnorm_sub] at hu₀_lt ⊢
    exact hδ (Linv u₀) (mem_kuramotoZeroSumSubspace_permEuclidCLM σ.symm hu₀_sub) hu₀_lt
      (fun s ↦ Linv (u s)) (congrArg Linv hu0) (hsol_pull hu) t ht
  · refine ⟨δ₁, hδ₁_pos, fun u₀ hu₀_sub hu₀_lt ↦ ?_⟩
    rw [← hnorm_sub] at hu₀_lt
    obtain ⟨⟨w, hw0, hw⟩, hw_lim⟩ := hattr (Linv u₀)
      (mem_kuramotoZeroSumSubspace_permEuclidCLM σ.symm hu₀_sub) hu₀_lt
    refine ⟨⟨fun t ↦ L (w t), by dsimp only; rw [hw0, permEuclidCLM_comp_symm], fun t ht ↦ ?_⟩,
      fun u hu0 hu ↦ ?_⟩
    · refine ⟨mem_kuramotoZeroSumSubspace_permEuclidCLM σ (hw t ht).1, ?_⟩
      have hd := L.hasFDerivAt.comp_hasDerivAt t (hw t ht).2
      rwa [← kuramotoVectorField_unsorted_eq] at hd
    · exact ((L.continuous.tendsto uStar).comp
        (hw_lim (fun s ↦ Linv (u s)) (congrArg Linv hu0) (hsol_pull hu))).congr
        fun t ↦ permEuclidCLM_comp_symm σ (u t)

end TwistedEquilibriumBridge

/-! ### 4. Circle-RGG sharpness counterexample for the quarter-turn common-neighbor constant -/

section SharpnessCounterexample

/-- **Circle-RGG sharpness counterexample for line 642**: there exist `5` pairwise distinct circle
points `ω : Fin 5 → AddCircle (2 * Real.pi)`, a threshold `r ∈ Set.Ioc 0 Real.pi` with connected
circle geometric graph `G = openGeometricGraph ω r`, a zero-sum phase configuration
`u ∈ kuramotoZeroSumSubspace 5`, and adjacent vertices `k, ℓ : Fin 5` with geodesic separation
`π / 2 ≤ Circle.geodesicDist (phaseToTorus u k) (phaseToTorus u ℓ)` such that
`kuramotoEnergy G (kuramotoScale 5 r) u < kuramotoScale 5 r * (G.commonNeighbors k ℓ).ncard`. -/
theorem exists_openGeometricGraph_geodesicDist_ge_pi_div_two_kuramotoEnergy_lt :
    ∃ (ω : Fin 5 → AddCircle (2 * Real.pi)) (r : ℝ)
      (u : EuclideanSpace ℝ (Fin 5)) (k ℓ : Fin 5),
      r ∈ Set.Ioc 0 Real.pi ∧ Pairwise (fun i j : Fin 5 ↦ ω i ≠ ω j) ∧
      (openGeometricGraph ω r).Connected ∧ u ∈ kuramotoZeroSumSubspace 5 ∧
      (openGeometricGraph ω r).Adj k ℓ ∧
      Real.pi / 2 ≤ Circle.geodesicDist (phaseToTorus u k) (phaseToTorus u ℓ) ∧
      kuramotoEnergy (openGeometricGraph ω r) (kuramotoScale 5 r) u <
        kuramotoScale 5 r * (((openGeometricGraph ω r).commonNeighbors k ℓ).ncard : ℝ) := by
  let θ : Fin 5 → ℝ := fun i ↦ (i.val : ℝ) / 10
  let ω : Fin 5 → AddCircle (2 * Real.pi) := fun i ↦ (θ i : AddCircle (2 * Real.pi))
  let u : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 fun i : Fin 5 ↦
    if i = 0 then -(Real.pi / 4) else if i = 1 then Real.pi / 4 else 0
  have hu : ∀ i : Fin 5, u i =
      if i = 0 then -(Real.pi / 4) else if i = 1 then Real.pi / 4 else 0 := fun _ ↦ rfl
  have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hθ_mem : ∀ i : Fin 5, θ i ∈ Set.Ico 0 (2 * Real.pi) := fun i ↦ by
    have hi_le : (i.val : ℝ) ≤ 4 := by exact_mod_cast (show i.val ≤ 4 by omega)
    dsimp only [θ]; exact ⟨by positivity, by linarith⟩
  have hpair : Pairwise (fun i j : Fin 5 ↦ ω i ≠ ω j) := fun i j hij hω ↦ by
    have hang := congrArg angleRep hω
    rw [angleRep_coe_of_mem (hθ_mem i), angleRep_coe_of_mem (hθ_mem j)] at hang
    exact hij (Fin.ext (Nat.cast_injective (by dsimp only [θ] at hang; linarith :
      (i.val : ℝ) = (j.val : ℝ))))
  have hG_top : openGeometricGraph ω 1 = ⊤ := by
    ext i j; simp only [openGeometricGraph_adj, SimpleGraph.top_adj, and_iff_left_iff_imp]
    intro _
    have hdiff : ω i - ω j = (((θ i - θ j : ℝ)) : AddCircle (2 * Real.pi)) := by
      dsimp only [ω]; rw [← QuotientAddGroup.mk_sub]
    have habs_lt : |θ i - θ j| < 1 := by
      have hi4 : (i.val : ℝ) ≤ 4 := by exact_mod_cast (show i.val ≤ 4 by omega)
      have hj4 : (j.val : ℝ) ≤ 4 := by exact_mod_cast (show j.val ≤ 4 by omega)
      dsimp only [θ]; rw [abs_lt]
      exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) i.val],
        by linarith [Nat.cast_nonneg (α := ℝ) j.val]⟩
    rw [dist_eq_norm, hdiff,
      (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) Real.two_pi_pos.ne').2]
    exacts [habs_lt, by rw [abs_of_pos Real.two_pi_pos]; linarith]
  have hu_zero : u ∈ kuramotoZeroSumSubspace 5 := by
    rw [mem_kuramotoZeroSumSubspace_iff]; simp only [Fin.sum_univ_five, Fin.isValue, hu]; norm_num
  have hdist01 : Real.pi / 2 ≤ Circle.geodesicDist (phaseToTorus u 0) (phaseToTorus u 1) := by
    rw [← re_mul_inv_nonpos_iff_pi_div_two_le_geodesicDist, phaseToTorus_apply,
      phaseToTorus_apply, re_exp_mul_inv_exp]
    simp only [hu, Fin.isValue, ↓reduceIte, show (1 : Fin 5) ≠ 0 by decide,
      show Real.pi / 4 - -(Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two, le_rfl]
  refine ⟨ω, 1, u, 0, 1, ⟨zero_lt_one, by linarith⟩, hpair, hG_top ▸ SimpleGraph.connected_top,
    hu_zero, by rw [hG_top]; decide, hdist01, ?_⟩
  have hcn : (openGeometricGraph ω 1).commonNeighbors 0 1 = ({2, 3, 4} : Set (Fin 5)) := by
    rw [hG_top]; ext k; fin_cases k <;> simp [SimpleGraph.mem_commonNeighbors]
  have hncard : ((openGeometricGraph ω 1).commonNeighbors 0 1).ncard = 3 := by rw [hcn]; simp
  have hE1 : kuramotoEnergy (openGeometricGraph ω 1) 1 u < 3 := by
    rw [hG_top, kuramotoEnergy_def]
    have hsum : (∑ i : Fin 5, ∑ j : Fin 5,
        @ite ℝ ((⊤ : SimpleGraph (Fin 5)).Adj i j) (Classical.propDecidable _)
          (1 - Real.cos (u j - u i)) 0) = 14 - 6 * Real.sqrt 2 := by
      have hite : (∑ i : Fin 5, ∑ j : Fin 5,
          @ite ℝ ((⊤ : SimpleGraph (Fin 5)).Adj i j) (Classical.propDecidable _)
            (1 - Real.cos (u j - u i)) 0) =
          ∑ i : Fin 5, ∑ j : Fin 5, if i ≠ j then 1 - Real.cos (u j - u i) else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
          simp [SimpleGraph.top_adj]
      rw [hite]; simp only [Fin.sum_univ_five, Fin.isValue, ne_eq, hu]
      norm_num [show Real.pi / 4 - -(Real.pi / 4) = Real.pi / 2 by ring,
        show -(Real.pi / 4) - Real.pi / 4 = -(Real.pi / 2) by ring,
        show (0 : ℝ) - -(Real.pi / 4) = Real.pi / 4 by ring,
        show -(Real.pi / 4) - 0 = -(Real.pi / 4) by ring,
        show (0 : ℝ) - Real.pi / 4 = -(Real.pi / 4) by ring,
        show Real.pi / 4 - 0 = Real.pi / 4 by ring, Real.cos_pi_div_two, Real.cos_pi_div_four]
      ring
    rw [hsum]
    have hsq : (4 : ℝ) ^ 2 < (3 * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hscale : kuramotoEnergy (openGeometricGraph ω 1) (kuramotoScale 5 1) u =
      kuramotoScale 5 1 * kuramotoEnergy (openGeometricGraph ω 1) 1 u := by
    simpa using kuramotoEnergy_mul_scale (openGeometricGraph ω 1) (kuramotoScale 5 1) 1 u
  rw [hncard, Nat.cast_ofNat, hscale]
  exact mul_lt_mul_of_pos_left hE1 (kuramotoScale_pos (by decide) zero_lt_one)

end SharpnessCounterexample

end Papers.arxiv_2402_06744
