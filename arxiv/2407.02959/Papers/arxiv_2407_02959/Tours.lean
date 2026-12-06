module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Álvarez-Miranda, Markus Sinnl,
   Kübra Tanınmış, "Competing for the most profitable tour: The orienteering interdiction game",
   arXiv:2407.02959, https://arxiv.org/abs/2407.02959. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphCurvature.SimpleCycle
public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.PairCutCapacity

import PaperLib.Combinatorics.SimpleGraph.Eulerian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Feasible Tours, Subtour Elimination Constraints, and Value Function for the OIG

This module formalizes the combinatorial tour model, edge and vertex incidence indicators,
subtour elimination constraints `(SEC.1)`–`(SEC.3)`, instance data, leader feasibility, follower
distance budget, tour profits, and follower value function $\Phi(\mathbf{z})$ for the orienteering
interdiction game (`OIG`) of Eduardo Álvarez-Miranda, Markus Sinnl, and Kübra Tanınmış
(`arXiv:2407.02959`).

## Main declarations

- **Tour vertex sets & indicators**: `tourVertSet`, `tourVertSet_def`, `mem_tourVertSet_iff`,
  `tourVertSet_nonempty`, `card_tourVertSet_eq_length`, `three_le_card_tourVertSet`,
  `tourEdgeInd`, `tourEdgeInd_def`, `tourEdgeInd_apply`, `tourEdgeInd_diag`,
  `tourEdgeInd_eq_zero_of_isDiag`, `isBinaryVec_tourEdgeInd`, `tourVertInd`, `tourVertInd_def`,
  `tourVertInd_apply`, `isBinaryVec_tourVertInd`.
- **Subtour elimination constraints**: `SatisfiesSEC1`, `SatisfiesSEC2`, `SatisfiesSEC3`,
  `SatisfiesSEC`, `satisfiesSEC_tourInd`, `existsUnique_simpleCycle_of_satisfiesSEC`,
  `satisfiesSEC_iff_existsUnique_simpleCycle`.
- **OIG instance, feasibility, and value function**: `OIGInstance`,
  `OIGInstance.LeaderFeasible`, `OIGInstance.leaderFeasible_zero`,
  `OIGInstance.leaderFeasible_iff_zero_of_leaderBudget_eq_zero`, `OIGInstance.tourDist`,
  `OIGInstance.SatisfiesDBudget`, `OIGInstance.satisfiesDBudget_tourEdgeInd_iff`,
  `OIGInstance.FeasibleTour`, `OIGInstance.feasibleTourFinset`,
  `OIGInstance.SatisfiesSEPBinary`, `OIGInstance.tourProfit`,
  `OIGInstance.tourProfit_eq_sum_mul_tourVertInd`, `OIGInstance.valueFn`,
  `OIGInstance.valueFn_eq_sup'`, `OIGInstance.tourProfit_le_valueFn`,
  `OIGInstance.exists_feasibleTour_tourProfit_eq_valueFn`, `OIGInstance.le_valueFn_iff`,
  `OIGInstance.valueFn_le_iff`, `OIGInstance.valueFn_antitone_of_le`,
  `OIGInstance.valueFn_mono_distBudget`.

## Source correspondence

Corresponds to Section 1 (Definition 1) and Section 2 (formulation `OIGB`, subtour elimination
constraints `SEC.1`–`SEC.3`, distance budget `DBUDGET`, interdiction budget `IBUDGET`, and follower
value function $\Phi(\mathbf{z})$) of `IOG.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_02959

/-! ### Tour vertex sets and incidence indicators -/

section TourIndicators

variable {V : Type*} {G : SimpleGraph V}

/-- The finite set of vertices visited by an unoriented simple cycle `γ`. -/
@[expose] noncomputable def tourVertSet (γ : SimpleGraph.SimpleCycle G) : Finset V := by
  classical exact γ.edges.biUnion Sym2.toFinset

/-- Definitional expansion of `tourVertSet`. -/
lemma tourVertSet_def (γ : SimpleGraph.SimpleCycle G) :
    tourVertSet γ = by classical exact γ.edges.biUnion Sym2.toFinset := rfl

lemma tourVertSet_eq_biUnion [DecidableEq V] (γ : SimpleGraph.SimpleCycle G) :
    tourVertSet γ = γ.edges.biUnion Sym2.toFinset := by
  classical
  rw [tourVertSet_def]
  congr!

/-- A vertex belongs to `tourVertSet γ` iff it is incident to some edge of `γ`. -/
@[grind =]
lemma mem_tourVertSet_iff (γ : SimpleGraph.SimpleCycle G) (v : V) :
    v ∈ tourVertSet γ ↔ ∃ e ∈ γ.edges, v ∈ e := by
  classical
  rw [tourVertSet_def, Finset.mem_biUnion]
  simp only [Sym2.mem_toFinset]

/-- Every unoriented simple cycle visits at least one vertex. -/
lemma tourVertSet_nonempty (γ : SimpleGraph.SimpleCycle G) : (tourVertSet γ).Nonempty := by
  obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  cases c with
  | nil => exact (hc.ne_nil rfl).elim
  | @cons _ w _ _ _ =>
    exact ⟨u, (mem_tourVertSet_iff _ u).mpr
      ⟨s(u, w), List.mem_cons_self .., Sym2.mem_mk_left u w⟩⟩

private lemma mem_support_of_mem_edges_of_mem {u w : V} {p : G.Walk u w} {e : Sym2 V}
    (he : e ∈ p.edges) {v : V} (hv : v ∈ e) : v ∈ p.support := by
  induction e using Sym2.ind with
  | _ a b =>
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact p.fst_mem_support_of_mem_edges he
    · exact p.snd_mem_support_of_mem_edges he

/-- The number of vertices in `tourVertSet γ` equals the length `γ.length` of the cycle. -/
theorem card_tourVertSet_eq_length (γ : SimpleGraph.SimpleCycle G) :
    (tourVertSet γ).card = γ.length := by
  classical
  obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  have hset : tourVertSet (SimpleGraph.SimpleCycle.ofWalk c hc) = c.support.tail.toFinset := by
    ext v
    rw [mem_tourVertSet_iff, List.mem_toFinset]
    constructor
    · rintro ⟨e, he, hve⟩
      have hvs : v ∈ c.support :=
        mem_support_of_mem_edges_of_mem
          ((SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff c hc e).mp he) hve
      by_cases hvu : v = u
      · exact hvu ▸ c.end_mem_tail_support hc.not_nil
      · have hcons := List.cons_head_tail c.support_ne_nil
        rw [c.head_support] at hcons
        rcases List.mem_cons.mp (hcons ▸ hvs) with rfl | hmem
        · exact (hvu rfl).elim
        · exact hmem
    · intro hvtail
      have hvs : v ∈ c.support := List.mem_of_mem_tail hvtail
      obtain ⟨e, he, hve⟩ :=
        (c.mem_support_iff_exists_mem_edges_of_not_nil hc.not_nil).mp hvs
      exact ⟨e, (SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff c hc e).mpr he, hve⟩
  rw [hset, List.toFinset_card_of_nodup hc.support_nodup, List.length_tail,
    c.length_support, Nat.add_sub_cancel, SimpleGraph.SimpleCycle.length_ofWalk]

/-- Every unoriented simple cycle visits at least `3` distinct vertices. -/
theorem three_le_card_tourVertSet (γ : SimpleGraph.SimpleCycle G) :
    3 ≤ (tourVertSet γ).card := by
  rw [card_tourVertSet_eq_length]
  exact γ.three_le_length

/-- Real `0`/`1` edge-incidence indicator of an unoriented simple cycle `γ`. -/
@[expose] noncomputable def tourEdgeInd (γ : SimpleGraph.SimpleCycle G) (e : Sym2 V) : ℝ := by
  classical exact if e ∈ γ.edges then 1 else 0

lemma tourEdgeInd_def (γ : SimpleGraph.SimpleCycle G) (e : Sym2 V) :
    tourEdgeInd γ e = by classical exact if e ∈ γ.edges then 1 else 0 := rfl

@[simp, grind =]
lemma tourEdgeInd_apply (γ : SimpleGraph.SimpleCycle G) (e : Sym2 V)
    [Decidable (e ∈ γ.edges)] : tourEdgeInd γ e = if e ∈ γ.edges then 1 else 0 := by
  classical rw [tourEdgeInd_def]; split_ifs <;> rfl

lemma tourEdgeInd_eq_one_iff (γ : SimpleGraph.SimpleCycle G) (e : Sym2 V) :
    tourEdgeInd γ e = 1 ↔ e ∈ γ.edges := by
  classical rw [tourEdgeInd_apply]; split_ifs with h <;> simp [h]

lemma tourEdgeInd_eq_zero_iff (γ : SimpleGraph.SimpleCycle G) (e : Sym2 V) :
    tourEdgeInd γ e = 0 ↔ e ∉ γ.edges := by
  classical rw [tourEdgeInd_apply]; split_ifs with h <;> simp [h]

lemma tourEdgeInd_of_mem {γ : SimpleGraph.SimpleCycle G} {e : Sym2 V} (he : e ∈ γ.edges) :
    tourEdgeInd γ e = 1 :=
  (tourEdgeInd_eq_one_iff γ e).mpr he

lemma tourEdgeInd_of_notMem {γ : SimpleGraph.SimpleCycle G} {e : Sym2 V} (he : e ∉ γ.edges) :
    tourEdgeInd γ e = 0 :=
  (tourEdgeInd_eq_zero_iff γ e).mpr he

/-- Diagonal pairs always have edge indicator `0` on any simple cycle. -/
lemma tourEdgeInd_diag (γ : SimpleGraph.SimpleCycle G) (v : V) :
    tourEdgeInd γ s(v, v) = 0 :=
  tourEdgeInd_of_notMem fun h ↦ γ.not_isDiag_of_mem_edges h (Sym2.mk_isDiag_iff.mpr rfl)

/-- Any diagonal pair has edge indicator `0` on any simple cycle. -/
lemma tourEdgeInd_eq_zero_of_isDiag (γ : SimpleGraph.SimpleCycle G) {e : Sym2 V}
    (he : e.IsDiag) : tourEdgeInd γ e = 0 :=
  tourEdgeInd_of_notMem fun h ↦ γ.not_isDiag_of_mem_edges h he

/-- The edge indicator of any simple cycle is a binary vector. -/
theorem isBinaryVec_tourEdgeInd (γ : SimpleGraph.SimpleCycle G) :
    Optimization.IsBinaryVec (tourEdgeInd γ) := fun e ↦ by
  classical rw [tourEdgeInd_apply]; exact Optimization.isBinary_ite (e ∈ γ.edges)

/-- Real `0`/`1` vertex-incidence indicator of an unoriented simple cycle `γ`. -/
@[expose] noncomputable def tourVertInd (γ : SimpleGraph.SimpleCycle G) (v : V) : ℝ := by
  classical exact if v ∈ tourVertSet γ then 1 else 0

lemma tourVertInd_def (γ : SimpleGraph.SimpleCycle G) (v : V) :
    tourVertInd γ v = by classical exact if v ∈ tourVertSet γ then 1 else 0 := rfl

@[simp, grind =]
lemma tourVertInd_apply (γ : SimpleGraph.SimpleCycle G) (v : V)
    [Decidable (v ∈ tourVertSet γ)] :
    tourVertInd γ v = if v ∈ tourVertSet γ then 1 else 0 := by
  classical rw [tourVertInd_def]; split_ifs <;> rfl

lemma tourVertInd_eq_one_iff (γ : SimpleGraph.SimpleCycle G) (v : V) :
    tourVertInd γ v = 1 ↔ v ∈ tourVertSet γ := by
  classical rw [tourVertInd_apply]; split_ifs with h <;> simp [h]

lemma tourVertInd_eq_zero_iff (γ : SimpleGraph.SimpleCycle G) (v : V) :
    tourVertInd γ v = 0 ↔ v ∉ tourVertSet γ := by
  classical rw [tourVertInd_apply]; split_ifs with h <;> simp [h]

lemma tourVertInd_of_mem {γ : SimpleGraph.SimpleCycle G} {v : V} (hv : v ∈ tourVertSet γ) :
    tourVertInd γ v = 1 :=
  (tourVertInd_eq_one_iff γ v).mpr hv

lemma tourVertInd_of_notMem {γ : SimpleGraph.SimpleCycle G} {v : V} (hv : v ∉ tourVertSet γ) :
    tourVertInd γ v = 0 :=
  (tourVertInd_eq_zero_iff γ v).mpr hv

/-- The vertex indicator of any simple cycle is a binary vector. -/
theorem isBinaryVec_tourVertInd (γ : SimpleGraph.SimpleCycle G) :
    Optimization.IsBinaryVec (tourVertInd γ) := fun v ↦ by
  classical rw [tourVertInd_apply]; exact Optimization.isBinary_ite (v ∈ tourVertSet γ)

end TourIndicators

/-! ### Subtour elimination constraints and tour equivalence -/

section SubtourElimination

variable {V : Type*} [Fintype V]

/-- Degree-balance constraint for a pair of edge and vertex vectors `(x, y)`: every vertex `j` has
incident cut capacity `2 * y j`. -/
@[expose] def SatisfiesSEC1 (x : Sym2 V → ℝ) (y : V → ℝ) : Prop :=
  ∀ j : V, TauCeti.pairCutCapacity x {j} = 2 * y j

lemma satisfiesSEC1_def (x : Sym2 V → ℝ) (y : V → ℝ) :
    SatisfiesSEC1 x y = ∀ j : V, TauCeti.pairCutCapacity x {j} = 2 * y j := rfl

@[grind =]
lemma satisfiesSEC1_iff (x : Sym2 V → ℝ) (y : V → ℝ) :
    SatisfiesSEC1 x y ↔ ∀ j : V, TauCeti.pairCutCapacity x {j} = 2 * y j := Iff.rfl

/-- Generalized subtour elimination constraint (GSEC) relative to `depot`: for every vertex subset
`S` containing `depot` and every vertex `j ∉ S`, the cut capacity across `S` is at least
`2 * y j`. -/
@[expose] def SatisfiesSEC2 (depot : V) (x : Sym2 V → ℝ) (y : V → ℝ) : Prop :=
  ∀ S : Finset V, depot ∈ S → ∀ j : V, j ∉ S → 2 * y j ≤ TauCeti.pairCutCapacity x S

lemma satisfiesSEC2_def (depot : V) (x : Sym2 V → ℝ) (y : V → ℝ) :
    SatisfiesSEC2 depot x y =
      ∀ S : Finset V, depot ∈ S → ∀ j : V, j ∉ S → 2 * y j ≤ TauCeti.pairCutCapacity x S :=
  rfl

@[grind =]
lemma satisfiesSEC2_iff (depot : V) (x : Sym2 V → ℝ) (y : V → ℝ) :
    SatisfiesSEC2 depot x y ↔
      ∀ S : Finset V, depot ∈ S → ∀ j : V, j ∉ S → 2 * y j ≤ TauCeti.pairCutCapacity x S :=
  Iff.rfl

/-- Depot visit constraint: `y depot = 1`. -/
@[expose] def SatisfiesSEC3 {V : Type*} (depot : V) (y : V → ℝ) : Prop :=
  y depot = 1

lemma satisfiesSEC3_def {V : Type*} (depot : V) (y : V → ℝ) :
    SatisfiesSEC3 depot y = (y depot = 1) := rfl

@[simp, grind =]
lemma satisfiesSEC3_iff {V : Type*} (depot : V) (y : V → ℝ) :
    SatisfiesSEC3 depot y ↔ y depot = 1 := Iff.rfl

/-- Combined subtour elimination system for a pair `(x, y)` with base vertex `depot`. -/
@[expose] def SatisfiesSEC (depot : V) (x : Sym2 V → ℝ) (y : V → ℝ) : Prop :=
  SatisfiesSEC1 x y ∧ SatisfiesSEC2 depot x y ∧ SatisfiesSEC3 depot y

lemma satisfiesSEC_def (depot : V) (x : Sym2 V → ℝ) (y : V → ℝ) :
    SatisfiesSEC depot x y =
      (SatisfiesSEC1 x y ∧ SatisfiesSEC2 depot x y ∧ SatisfiesSEC3 depot y) := rfl

@[grind =]
lemma satisfiesSEC_iff (depot : V) (x : Sym2 V → ℝ) (y : V → ℝ) :
    SatisfiesSEC depot x y ↔
      SatisfiesSEC1 x y ∧ SatisfiesSEC2 depot x y ∧ SatisfiesSEC3 depot y := Iff.rfl

omit [Fintype V] in
private lemma crosses_singleton_iff_of_mem_edges {G : SimpleGraph V}
    {γ : SimpleGraph.SimpleCycle G} {j : V} {p : Sym2 V} (hp : p ∈ γ.edges) :
    p.Crosses ({j} : Set V) ↔ j ∈ p := by
  have hnd : ¬ p.IsDiag := γ.not_isDiag_of_mem_edges hp
  induction p using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hnd
    rw [Sym2.crosses_mk_iff, Sym2.mem_iff]
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> simp
    · rintro (rfl | rfl)
      · exact Or.inl ⟨rfl, hab.symm⟩
      · exact Or.inr ⟨rfl, hab⟩

private lemma pairCutCapacity_tourEdgeInd_eq_card {G : SimpleGraph V}
    (γ : SimpleGraph.SimpleCycle G) (S : Finset V) [DecidablePred (Sym2.Crosses · (S : Set V))] :
    TauCeti.pairCutCapacity (tourEdgeInd γ) S =
      ((γ.edges.filter fun e ↦ e.Crosses (S : Set V)).card : ℝ) := by
  classical
  rw [TauCeti.pairCutCapacity_def]
  have hsum :
      (∑ p : Sym2 V, if p.Crosses (S : Set V) then tourEdgeInd γ p else 0) =
        ∑ p : Sym2 V,
          if p ∈ γ.edges.filter (fun e ↦ e.Crosses (S : Set V)) then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hpc : p.Crosses (S : Set V) <;> by_cases hpe : p ∈ γ.edges <;>
      simp [hpc, hpe, Finset.mem_filter]
  have hfilt :
      Finset.univ.filter (· ∈ γ.edges.filter fun e ↦ e.Crosses (S : Set V)) =
        γ.edges.filter fun e ↦ e.Crosses (S : Set V) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hsum, Finset.sum_boole, hfilt]

/-- The edge and vertex indicator vectors `(tourEdgeInd γ, tourVertInd γ)` of any simple cycle `γ`
visiting `depot` satisfy all three subtour elimination constraints `SatisfiesSEC`. -/
theorem satisfiesSEC_tourInd {depot : V} {γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)}
    (hdepot : depot ∈ tourVertSet γ) :
    SatisfiesSEC depot (tourEdgeInd γ) (tourVertInd γ) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro j
    have hcap :
        TauCeti.pairCutCapacity (tourEdgeInd γ) {j} =
          ((γ.edges.filter fun e ↦ j ∈ e).card : ℝ) := by
      rw [pairCutCapacity_tourEdgeInd_eq_card]
      have hfilt :
          (γ.edges.filter fun e ↦ e.Crosses (({j} : Finset V) : Set V)) =
            γ.edges.filter fun e ↦ j ∈ e := by
        ext e
        simp only [Finset.mem_filter, Finset.coe_singleton]
        exact and_congr_right fun he ↦ crosses_singleton_iff_of_mem_edges he
      rw [hfilt]
    rw [hcap, tourVertInd_apply]
    by_cases hj : j ∈ tourVertSet γ
    · have hinc : (γ.edges.filter fun e ↦ j ∈ e).card = 2 :=
        γ.card_edges_incident_of_mem ((mem_tourVertSet_iff γ j).mp hj)
      simp [hj, hinc]
    · have hno : ¬ ∃ e ∈ γ.edges, j ∈ e := by rwa [← mem_tourVertSet_iff γ j]
      have hempty : (γ.edges.filter fun e ↦ j ∈ e) = ∅ := by
        ext e
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro he hje
        exact hno ⟨e, he, hje⟩
      simp [hj, hempty]
  · intro S hdepotS j hjS
    by_cases hj : j ∈ tourVertSet γ
    · rw [tourVertInd_of_mem hj, mul_one, pairCutCapacity_tourEdgeInd_eq_card]
      obtain ⟨u, c₀, hc₀, hγ⟩ := γ.exists_ofWalk_eq
      obtain ⟨e₀, he₀, hde₀⟩ : ∃ e ∈ c₀.edges, depot ∈ e := by
        simpa [← hγ] using (mem_tourVertSet_iff γ depot).mp hdepot
      have hdepot_supp : depot ∈ c₀.support := mem_support_of_mem_edges_of_mem he₀ hde₀
      let c : (⊤ : SimpleGraph V).Walk depot depot := c₀.rotate depot hdepot_supp
      have hc : c.IsCycle := hc₀.rotate hdepot_supp
      have hγ_rot : SimpleGraph.SimpleCycle.ofWalk c hc = γ :=
        (SimpleGraph.SimpleCycle.ofWalk_rotate c₀ hc₀ hdepot_supp).trans hγ
      obtain ⟨ej, hej, hjej⟩ : ∃ e ∈ c.edges, j ∈ e := by
        simpa [← hγ_rot] using (mem_tourVertSet_iff γ j).mp hj
      have hj_supp : j ∈ c.support := mem_support_of_mem_edges_of_mem hej hjej
      let p₁ := c.takeUntil j hj_supp
      let p₂ := c.dropUntil j hj_supp
      obtain ⟨d₁, hd₁, hd₁_in, hd₁_out⟩ := p₁.exists_boundary_dart (S : Set V) hdepotS hjS
      obtain ⟨d₂, hd₂, hd₂_out, hd₂_in⟩ :=
        p₂.exists_boundary_dart (S : Set V)ᶜ (by simpa using hjS) (by simpa using hdepotS)
      have he₁_mem : d₁.edge ∈ γ.edges := by
        rw [← hγ_rot, SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff]
        exact c.edges_takeUntil_subset_edges hj_supp (List.mem_map.mpr ⟨d₁, hd₁, rfl⟩)
      have he₂_mem : d₂.edge ∈ γ.edges := by
        rw [← hγ_rot, SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff]
        exact c.edges_dropUntil_subset_edges hj_supp (List.mem_map.mpr ⟨d₂, hd₂, rfl⟩)
      have hne : d₁.edge ≠ d₂.edge := fun heq ↦
        hc.isTrail.disjoint_edges_takeUntil_dropUntil hj_supp
          (List.mem_map.mpr ⟨d₁, hd₁, rfl⟩) (heq ▸ List.mem_map.mpr ⟨d₂, hd₂, rfl⟩)
      have hcross₁ : d₁.edge.Crosses (S : Set V) := by
        change s(d₁.fst, d₁.snd).Crosses (S : Set V)
        rw [Sym2.crosses_mk_iff]; exact Or.inl ⟨hd₁_in, hd₁_out⟩
      have hcross₂ : d₂.edge.Crosses (S : Set V) := by
        change s(d₂.fst, d₂.snd).Crosses (S : Set V)
        rw [Sym2.crosses_mk_iff]; exact Or.inr ⟨by simpa using hd₂_in, by simpa using hd₂_out⟩
      have hsub : {d₁.edge, d₂.edge} ⊆ γ.edges.filter (fun e ↦ e.Crosses (S : Set V)) := by
        intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨he₁_mem, hcross₁⟩
        · exact Finset.mem_filter.mpr ⟨he₂_mem, hcross₂⟩
      have hcard : 2 ≤ (γ.edges.filter (fun e ↦ e.Crosses (S : Set V))).card := by
        simpa [Finset.card_pair hne] using Finset.card_le_card hsub
      exact_mod_cast hcard
    · rw [tourVertInd_of_notMem hj, mul_zero, pairCutCapacity_tourEdgeInd_eq_card]
      exact Nat.cast_nonneg _
  · exact tourVertInd_of_mem hdepot

/-- Conversely, any binary pair `(x, y)` with zero diagonal on `x` that satisfies `SatisfiesSEC`
relative to `depot` is uniquely realized as `(tourEdgeInd γ, tourVertInd γ)` for a simple cycle
`γ` visiting `depot`. -/
theorem existsUnique_simpleCycle_of_satisfiesSEC {depot : V} {x : Sym2 V → ℝ} {y : V → ℝ}
    (hx : Optimization.IsBinaryVec x) (hy : Optimization.IsBinaryVec y)
    (hdiag : ∀ v : V, x s(v, v) = 0) (hsec : SatisfiesSEC depot x y) :
    ∃! γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V),
      depot ∈ tourVertSet γ ∧ tourEdgeInd γ = x ∧ tourVertInd γ = y := by
  classical
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet {e : Sym2 V | x e = 1}
  let Vy : Finset V := Finset.univ.filter fun v ↦ y v = 1
  have hH_adj : ∀ u v : V, H.Adj u v ↔ x s(u, v) = 1 := fun u v ↦ by
    rw [SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.1, fun h1 ↦ ⟨h1, fun heq ↦ by
      subst heq; rw [hdiag] at h1; exact zero_ne_one h1⟩⟩
  have hH_edgeSet : ∀ e : Sym2 V, e ∈ H.edgeSet ↔ x e = 1 := fun e ↦ by
    induction e using Sym2.ind with | _ a b => rw [SimpleGraph.mem_edgeSet, hH_adj]
  have hH_edgeFinset : ∀ e : Sym2 V, e ∈ H.edgeFinset ↔ x e = 1 := fun e ↦ by
    rw [SimpleGraph.mem_edgeFinset, hH_edgeSet]
  have hH_inc : ∀ v : V, ∀ e : Sym2 V,
      e ∈ H.incidenceFinset v ↔ e.Crosses ({v} : Set V) ∧ x e = 1 := fun v e ↦ by
    rw [SimpleGraph.incidenceFinset_eq_filter, Finset.mem_filter, hH_edgeFinset]
    constructor
    · rintro ⟨hx1, hve⟩
      have hnd : ¬ e.IsDiag := H.not_isDiag_of_mem_edgeSet ((hH_edgeSet e).mpr hx1)
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hnd
        rw [Sym2.crosses_mk_iff]
        rcases Sym2.mem_iff.mp hve with rfl | rfl
        · exact ⟨Or.inl ⟨rfl, hab.symm⟩, hx1⟩
        · exact ⟨Or.inr ⟨rfl, hab⟩, hx1⟩
    · rintro ⟨hcross, hx1⟩
      refine ⟨hx1, ?_⟩
      induction e using Sym2.ind with
      | _ a b =>
        rw [Sym2.crosses_mk_iff] at hcross
        rcases hcross with ⟨ha, _⟩ | ⟨hb, _⟩
        · rw [Set.mem_singleton_iff] at ha; subst ha; exact Sym2.mem_mk_left _ _
        · rw [Set.mem_singleton_iff] at hb; subst hb; exact Sym2.mem_mk_right _ _
  have hcap_deg : ∀ v : V, TauCeti.pairCutCapacity x {v} = (H.degree v : ℝ) := by
    intro v
    rw [TauCeti.pairCutCapacity_def]; simp only [Finset.coe_singleton]
    have hsum :
        (∑ p : Sym2 V, if p.Crosses ({v} : Set V) then x p else 0) =
          ∑ p : Sym2 V, if p ∈ H.incidenceFinset v then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hc : p.Crosses ({v} : Set V)
      · by_cases hx1 : x p = 1
        · simp [hc, hx1, (hH_inc v p).mpr ⟨hc, hx1⟩]
        · have hmem : p ∉ H.incidenceFinset v := fun hm ↦ hx1 ((hH_inc v p).mp hm).2
          simp [hc, (hx p).eq_zero_of_ne_one hx1, hmem]
      · have hmem : p ∉ H.incidenceFinset v := fun hm ↦ hc ((hH_inc v p).mp hm).1
        simp [hc, hmem]
    rw [hsum, Finset.sum_boole]
    have hcard :
        (Finset.univ.filter (· ∈ H.incidenceFinset v)).card = (H.incidenceFinset v).card := by
      congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hcard, SimpleGraph.card_incidenceFinset_eq_degree]
  have hdeg_vy : ∀ v ∈ Vy, H.degree v = 2 := fun v hv ↦ by
    have hy1 : y v = 1 := (Finset.mem_filter.mp hv).2
    have hEq : (H.degree v : ℝ) = 2 := by rw [← hcap_deg v, hsec.1 v, hy1, mul_one]
    exact_mod_cast hEq
  have hdeg_not_vy : ∀ v ∉ Vy, H.degree v = 0 := fun v hv ↦ by
    have hy0 : y v = 0 :=
      (hy v).eq_zero_of_ne_one fun h1 ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    have hEq : (H.degree v : ℝ) = 0 := by rw [← hcap_deg v, hsec.1 v, hy0, mul_zero]
    exact_mod_cast hEq
  have heven : ∀ v : V, Even (H.degree v) := fun v ↦ by
    by_cases hv : v ∈ Vy
    · rw [hdeg_vy v hv]; exact even_two
    · rw [hdeg_not_vy v hv]; exact Even.zero
  have hnot_iso_iff : ∀ v : V, ¬ H.IsIsolated v ↔ v ∈ Vy := fun v ↦ by
    rw [← SimpleGraph.exists_adj_iff_not_isIsolated, ← H.degree_pos_iff_exists_adj]
    by_cases hv : v ∈ Vy <;> simp [hv, hdeg_vy, hdeg_not_vy]
  have hdepot_vy : depot ∈ Vy := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsec.2.2⟩
  have hdepot_not_iso : ¬ H.IsIsolated depot := (hnot_iso_iff depot).mpr hdepot_vy
  have hreach_vy : ∀ v ∈ Vy, H.Reachable depot v := by
    let S : Finset V := Finset.univ.filter fun v ↦ H.Reachable depot v
    have hdepotS : depot ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl depot⟩
    intro v hv; by_contra hvS
    have hvS' : v ∉ S := fun h ↦ hvS (Finset.mem_filter.mp h).2
    have hle := hsec.2.1 S hdepotS v hvS'
    have hy1 : y v = 1 := (Finset.mem_filter.mp hv).2
    rw [hy1, mul_one, TauCeti.pairCutCapacity_def] at hle
    have hzero : (∑ p : Sym2 V, if p.Crosses (S : Set V) then x p else 0) = 0 := by
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      split_ifs with hcross
      · by_contra hx0
        have hx1 : x p = 1 := (hx p).eq_one_of_ne_zero hx0
        induction p using Sym2.ind with
        | _ a b =>
          have hadj : H.Adj a b := (hH_adj a b).mpr hx1
          rw [Sym2.crosses_mk_iff] at hcross
          rcases hcross with ⟨haS, hbS⟩ | ⟨hbS, haS⟩
          · exact hbS (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp haS).2.trans hadj.reachable⟩)
          · exact haS (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp hbS).2.trans hadj.symm.reachable⟩)
      · rfl
    linarith
  have hact : H.IsActiveConnected := fun u v hu hv ↦
    (hreach_vy u ((hnot_iso_iff u).mp hu)).symm.trans (hreach_vy v ((hnot_iso_iff v).mp hv))
  obtain ⟨t, ht⟩ :=
    SimpleGraph.exists_closed_isEulerian_iff.mpr ⟨hact, heven, Or.inr hdepot_not_iso⟩
  have ht_trail : t.IsTrail := ht.isTrail
  have ht_ne_nil : t ≠ SimpleGraph.Walk.nil := by
    intro hnil
    have hbot : H = ⊥ := ht.nil_iff.mp (by simpa using hnil)
    have hdeg0 : H.degree depot = 0 := by simp [hbot]
    have hdeg2 : H.degree depot = 2 := hdeg_vy depot hdepot_vy
    omega
  have hdeg_sum : (∑ v : V, H.degree v) = 2 * Vy.card := by
    have hcongr : (∑ v : V, H.degree v) = ∑ v : V, if v ∈ Vy then 2 else 0 :=
      Finset.sum_congr rfl fun v _ ↦ by by_cases hv : v ∈ Vy <;> simp [hv, hdeg_vy, hdeg_not_vy]
    rw [hcongr, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_comm]
  have ht_len : t.length = Vy.card := by
    have hhs2 : 2 * Vy.card = 2 * ht_trail.edgesFinset.card := by
      rw [← hdeg_sum, H.sum_degrees_eq_twice_card_edges]
      congr 1; congr 1; ext e
      rw [@SimpleGraph.mem_edgeFinset V H e H.fintypeEdgeSet]
      exact ht.mem_edges_iff.symm
    have hlen_edges : ht_trail.edgesFinset.card = t.length := by
      rw [← t.length_edges, ← List.toFinset_card_of_nodup ht_trail.edges_nodup]
      congr 1; ext e; simp [SimpleGraph.Walk.IsTrail.edgesFinset]
    omega
  have hvy_sub : Vy ⊆ t.support.tail.toFinset := by
    intro v hv; rw [List.mem_toFinset]
    have hv_supp : v ∈ t.support := ht.mem_support_of_not_isIsolated ((hnot_iso_iff v).mpr hv)
    by_cases hvd : v = depot
    · exact hvd ▸ t.end_mem_tail_support (by simpa using ht_ne_nil)
    · have hcons := List.cons_head_tail t.support_ne_nil
      rw [t.head_support] at hcons
      rcases List.mem_cons.mp (hcons ▸ hv_supp) with rfl | hmem
      · exact (hvd rfl).elim
      · exact hmem
  have ht_nodup : t.support.tail.Nodup := by
    have hlen_tail : t.support.tail.length = Vy.card := by
      rw [List.length_tail, t.length_support, Nat.add_sub_cancel, ht_len]
    have hcard_le : Vy.card ≤ t.support.tail.toFinset.card := Finset.card_le_card hvy_sub
    have hto_le : t.support.tail.toFinset.card ≤ t.support.tail.length := List.toFinset_card_le _
    have hcard_eq : t.support.tail.toFinset.card = t.support.tail.length := by omega
    exact Multiset.toFinset_card_eq_card_iff_nodup.mp hcard_eq
  have ht_cyc : t.IsCycle := ⟨⟨ht_trail, ht_ne_nil⟩, ht_nodup⟩
  let c : (⊤ : SimpleGraph V).Walk depot depot := t.mapLe le_top
  have hc : c.IsCycle := ht_cyc.mapLe le_top
  let γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V) := SimpleGraph.SimpleCycle.ofWalk c hc
  have hγ_edges : ∀ e : Sym2 V, e ∈ γ.edges ↔ x e = 1 := fun e ↦ by
    rw [SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff]
    change e ∈ (t.mapLe le_top).edges ↔ x e = 1
    rw [SimpleGraph.Walk.edges_mapLe_eq_edges, ht.mem_edges_iff, hH_edgeSet]
  have hγ_depot : depot ∈ tourVertSet γ := by
    rw [mem_tourVertSet_iff]
    obtain ⟨e, he, hde⟩ :=
      (c.mem_support_iff_exists_mem_edges_of_not_nil hc.not_nil).mp c.start_mem_support
    exact ⟨e, (SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff c hc e).mpr he, hde⟩
  have hγ_x : tourEdgeInd γ = x := by
    funext e; rw [tourEdgeInd_apply]
    by_cases hx1 : x e = 1
    · simp [hx1, (hγ_edges e).mpr hx1]
    · have hne : e ∉ γ.edges := fun he ↦ hx1 ((hγ_edges e).mp he)
      simp [hne, (hx e).eq_zero_of_ne_one hx1]
  have hγ_y : tourVertInd γ = y := by
    funext v; rw [tourVertInd_apply]
    have hv_iff : v ∈ tourVertSet γ ↔ y v = 1 := by
      rw [mem_tourVertSet_iff]; simp_rw [hγ_edges, ← hH_edgeSet]
      rw [SimpleGraph.not_isIsolated_iff_exists_edgeSet_mem.symm, hnot_iso_iff v,
        Finset.mem_filter]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩
    by_cases hy1 : y v = 1
    · simp [hy1, hv_iff.mpr hy1]
    · have hnv : v ∉ tourVertSet γ := fun hv ↦ hy1 (hv_iff.mp hv)
      simp [hnv, (hy v).eq_zero_of_ne_one hy1]
  refine ⟨γ, ⟨hγ_depot, hγ_x, hγ_y⟩, ?_⟩
  rintro γ' ⟨_, hγ'x, _⟩
  apply SimpleGraph.SimpleCycle.ext; ext e
  rw [← tourEdgeInd_eq_one_iff γ' e, ← tourEdgeInd_eq_one_iff γ e, hγ'x, hγ_x]

/-- Equivalence between binary solutions `(x, y)` (with zero diagonal on `x`) of `SatisfiesSEC`
and unique simple cycles visiting `depot`. -/
theorem satisfiesSEC_iff_existsUnique_simpleCycle {depot : V} {x : Sym2 V → ℝ} {y : V → ℝ}
    (hx : Optimization.IsBinaryVec x) (hy : Optimization.IsBinaryVec y)
    (hdiag : ∀ v : V, x s(v, v) = 0) :
    SatisfiesSEC depot x y ↔
      ∃! γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V),
        depot ∈ tourVertSet γ ∧ tourEdgeInd γ = x ∧ tourVertInd γ = y := by
  refine ⟨existsUnique_simpleCycle_of_satisfiesSEC hx hy hdiag, ?_⟩
  rintro ⟨γ, ⟨hdepot, hγx, hγy⟩, -⟩
  simpa [hγx, hγy] using satisfiesSEC_tourInd hdepot

end SubtourElimination

/-! ### Orienteering interdiction game instances, feasible tours, and value function -/

/-- Instance data of an orienteering interdiction game (`OIG`) on a finite vertex set `V`. -/
@[ext]
structure OIGInstance (V : Type*) [Fintype V] where
  /-- Follower's depot vertex. -/
  depot : V
  /-- Positive prize associated with each vertex. -/
  prize : V → ℝ
  /-- Distance associated with each unordered vertex pair. -/
  dist : Sym2 V → ℝ
  /-- Leader's interdiction cardinality budget. -/
  leaderBudget : ℝ
  /-- Follower's total tour distance budget. -/
  distBudget : ℝ
  /-- Every vertex carries a strictly positive prize. -/
  prize_pos : ∀ v : V, 0 < prize v
  /-- The leader's interdiction budget is nonnegative. -/
  leaderBudget_nonneg : 0 ≤ leaderBudget

namespace OIGInstance

variable {V : Type*} [Fintype V]

/-- Leader feasibility: `z` is a binary interdiction vector whose total cardinality does not
exceed `inst.leaderBudget`. -/
@[expose] def LeaderFeasible (inst : OIGInstance V) (z : V → ℝ) : Prop :=
  Optimization.IsBinaryVec z ∧ ∑ v : V, z v ≤ inst.leaderBudget

lemma leaderFeasible_def (inst : OIGInstance V) (z : V → ℝ) :
    inst.LeaderFeasible z = (Optimization.IsBinaryVec z ∧ ∑ v : V, z v ≤ inst.leaderBudget) := rfl

@[grind =]
lemma leaderFeasible_iff (inst : OIGInstance V) (z : V → ℝ) :
    inst.LeaderFeasible z ↔ Optimization.IsBinaryVec z ∧ ∑ v : V, z v ≤ inst.leaderBudget :=
  Iff.of_eq (inst.leaderFeasible_def z)

/-- The zero interdiction vector is always leader-feasible. -/
theorem leaderFeasible_zero (inst : OIGInstance V) : inst.LeaderFeasible 0 :=
  ⟨Optimization.isBinaryVec_zero, by simp [inst.leaderBudget_nonneg]⟩

/-- When the leader's interdiction budget is `0`, the only leader-feasible decision is `0`. -/
theorem leaderFeasible_iff_zero_of_leaderBudget_eq_zero (inst : OIGInstance V)
    (h0 : inst.leaderBudget = 0) (z : V → ℝ) :
    inst.LeaderFeasible z ↔ z = 0 := by
  refine ⟨fun ⟨hz_bin, hz_sum⟩ ↦ ?_, fun hz ↦ hz ▸ inst.leaderFeasible_zero⟩
  rw [h0] at hz_sum
  have hnonneg : ∀ v ∈ (Finset.univ : Finset V), 0 ≤ z v := fun v _ ↦ (hz_bin v).nonneg
  have hsum0 : ∑ v : V, z v = 0 := le_antisymm hz_sum (Finset.sum_nonneg hnonneg)
  funext v
  exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 v (Finset.mem_univ v)

/-- Total distance of a simple cycle `γ` under `inst.dist`. -/
@[expose]
def tourDist (inst : OIGInstance V) (γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) : ℝ :=
  ∑ e ∈ γ.edges, inst.dist e

lemma tourDist_def (inst : OIGInstance V) (γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) :
    inst.tourDist γ = ∑ e ∈ γ.edges, inst.dist e := rfl

@[simp, grind =]
lemma tourDist_apply (inst : OIGInstance V) (γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) :
    inst.tourDist γ = ∑ e ∈ γ.edges, inst.dist e := rfl

/-- Follower distance-budget constraint on an edge vector `x`. -/
@[expose] def SatisfiesDBudget (inst : OIGInstance V) (x : Sym2 V → ℝ) : Prop := by
  classical exact ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset, inst.dist e * x e ≤ inst.distBudget

lemma satisfiesDBudget_def (inst : OIGInstance V) (x : Sym2 V → ℝ) :
    inst.SatisfiesDBudget x = by
      classical
      exact ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset, inst.dist e * x e ≤ inst.distBudget := rfl

@[simp, grind =]
lemma satisfiesDBudget_iff [DecidableEq V] (inst : OIGInstance V) (x : Sym2 V → ℝ) :
    inst.SatisfiesDBudget x ↔
      ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset, inst.dist e * x e ≤ inst.distBudget := by
  classical rw [inst.satisfiesDBudget_def]; congr!

/-- On the edge indicator of a simple cycle `γ`, `SatisfiesDBudget` holds iff `tourDist γ` is
at most `inst.distBudget`. -/
theorem satisfiesDBudget_tourEdgeInd_iff (inst : OIGInstance V)
    (γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) :
    inst.SatisfiesDBudget (tourEdgeInd γ) ↔ inst.tourDist γ ≤ inst.distBudget := by
  classical
  rw [satisfiesDBudget_iff, tourDist_def]
  have hsub : γ.edges ⊆ (⊤ : SimpleGraph V).edgeFinset := fun e he ↦
    SimpleGraph.mem_edgeFinset.mpr (γ.edges_subset_edgeSet he)
  have hsum :
      ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset, inst.dist e * tourEdgeInd γ e =
        ∑ e ∈ γ.edges, inst.dist e := by
    calc
      ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset, inst.dist e * tourEdgeInd γ e
          = ∑ e ∈ γ.edges, inst.dist e * tourEdgeInd γ e := by
            symm
            exact Finset.sum_subset hsub fun e _ he ↦ by rw [tourEdgeInd_of_notMem he, mul_zero]
      _ = ∑ e ∈ γ.edges, inst.dist e :=
            Finset.sum_congr rfl fun e he ↦ by rw [tourEdgeInd_of_mem he, mul_one]
  rw [hsum]

/-- A simple cycle `γ` in the complete graph is a feasible follower tour for `inst` if it
visits `inst.depot` and has total distance at most `inst.distBudget`. -/
@[expose]
def FeasibleTour (inst : OIGInstance V) (γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) :
    Prop :=
  inst.depot ∈ tourVertSet γ ∧ inst.tourDist γ ≤ inst.distBudget

lemma feasibleTour_def (inst : OIGInstance V) (γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) :
    inst.FeasibleTour γ = (inst.depot ∈ tourVertSet γ ∧ inst.tourDist γ ≤ inst.distBudget) := rfl

@[grind =]
lemma feasibleTour_iff (inst : OIGInstance V) (γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) :
    inst.FeasibleTour γ ↔ inst.depot ∈ tourVertSet γ ∧ inst.tourDist γ ≤ inst.distBudget :=
  Iff.of_eq (inst.feasibleTour_def γ)

/-- Canonical finite set of all feasible follower tours for `inst`. -/
@[expose] noncomputable def feasibleTourFinset (inst : OIGInstance V) :
    Finset (SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) := by
  classical exact (⊤ : SimpleGraph V).allSimpleCycles.filter fun γ ↦ inst.FeasibleTour γ

lemma feasibleTourFinset_def (inst : OIGInstance V) :
    inst.feasibleTourFinset = by
      classical
      exact (⊤ : SimpleGraph V).allSimpleCycles.filter fun γ ↦ inst.FeasibleTour γ := rfl

@[simp, grind =]
lemma mem_feasibleTourFinset_iff (inst : OIGInstance V)
    (γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) :
    γ ∈ inst.feasibleTourFinset ↔ inst.FeasibleTour γ := by
  classical simp [inst.feasibleTourFinset_def]

/-- Binary MIP feasibility for the follower separation subproblem: `(x, y)` are binary vectors,
`x` vanishes on the diagonal, and `(x, y)` satisfies the distance budget and subtour elimination
constraints relative to `inst.depot`. -/
@[expose] def SatisfiesSEPBinary (inst : OIGInstance V) (x : Sym2 V → ℝ) (y : V → ℝ) : Prop :=
  Optimization.IsBinaryVec x ∧ Optimization.IsBinaryVec y ∧ (∀ v : V, x s(v, v) = 0) ∧
    inst.SatisfiesDBudget x ∧ SatisfiesSEC inst.depot x y

lemma satisfiesSEPBinary_def (inst : OIGInstance V) (x : Sym2 V → ℝ) (y : V → ℝ) :
    inst.SatisfiesSEPBinary x y =
      (Optimization.IsBinaryVec x ∧ Optimization.IsBinaryVec y ∧ (∀ v : V, x s(v, v) = 0) ∧
        inst.SatisfiesDBudget x ∧ SatisfiesSEC inst.depot x y) := rfl

@[grind =]
lemma satisfiesSEPBinary_iff (inst : OIGInstance V) (x : Sym2 V → ℝ) (y : V → ℝ) :
    inst.SatisfiesSEPBinary x y ↔
      Optimization.IsBinaryVec x ∧ Optimization.IsBinaryVec y ∧ (∀ v : V, x s(v, v) = 0) ∧
        inst.SatisfiesDBudget x ∧ SatisfiesSEC inst.depot x y :=
  Iff.of_eq (inst.satisfiesSEPBinary_def x y)

/-- The edge and vertex indicators of any feasible follower tour satisfy `SatisfiesSEPBinary`. -/
theorem satisfiesSEPBinary_tourInd (inst : OIGInstance V)
    {γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)} (hγ : inst.FeasibleTour γ) :
    inst.SatisfiesSEPBinary (tourEdgeInd γ) (tourVertInd γ) :=
  ⟨isBinaryVec_tourEdgeInd γ, isBinaryVec_tourVertInd γ, tourEdgeInd_diag γ,
    (inst.satisfiesDBudget_tourEdgeInd_iff γ).mpr hγ.2, satisfiesSEC_tourInd hγ.1⟩

/-- Every binary solution `(x, y)` of `SatisfiesSEPBinary` corresponds to a unique feasible
follower tour `γ`. -/
theorem existsUnique_feasibleTour_of_satisfiesSEPBinary (inst : OIGInstance V)
    {x : Sym2 V → ℝ} {y : V → ℝ} (hsep : inst.SatisfiesSEPBinary x y) :
    ∃! γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V),
      inst.FeasibleTour γ ∧ tourEdgeInd γ = x ∧ tourVertInd γ = y := by
  obtain ⟨γ, ⟨hdep, hγx, hγy⟩, huniq⟩ :=
    existsUnique_simpleCycle_of_satisfiesSEC hsep.1 hsep.2.1 hsep.2.2.1 hsep.2.2.2.2
  have hdist : inst.tourDist γ ≤ inst.distBudget := by
    rw [← inst.satisfiesDBudget_tourEdgeInd_iff γ, hγx]
    exact hsep.2.2.2.1
  exact ⟨γ, ⟨⟨hdep, hdist⟩, hγx, hγy⟩, fun γ' ⟨hγ', hx', hy'⟩ ↦ huniq γ' ⟨hγ'.1, hx', hy'⟩⟩

/-- Total prize collected by the follower along tour `γ` under leader interdiction vector `z`. -/
@[expose] noncomputable def tourProfit (inst : OIGInstance V) (z : V → ℝ)
    (γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) : ℝ :=
  ∑ v ∈ tourVertSet γ, inst.prize v * (1 - z v)

lemma tourProfit_def (inst : OIGInstance V) (z : V → ℝ)
    (γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) :
    inst.tourProfit z γ = ∑ v ∈ tourVertSet γ, inst.prize v * (1 - z v) := rfl

@[simp, grind =]
lemma tourProfit_apply (inst : OIGInstance V) (z : V → ℝ)
    (γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) :
    inst.tourProfit z γ = ∑ v ∈ tourVertSet γ, inst.prize v * (1 - z v) := rfl

/-- Bilinear reformulation of `tourProfit` as a full sum over `V` against `tourVertInd γ`. -/
theorem tourProfit_eq_sum_mul_tourVertInd (inst : OIGInstance V) (z : V → ℝ)
    (γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)) :
    inst.tourProfit z γ = ∑ v : V, inst.prize v * (1 - z v) * tourVertInd γ v := by
  classical
  rw [tourProfit_def]
  calc
    ∑ v ∈ tourVertSet γ, inst.prize v * (1 - z v)
        = ∑ v ∈ tourVertSet γ, inst.prize v * (1 - z v) * tourVertInd γ v :=
          Finset.sum_congr rfl fun v hv ↦ by rw [tourVertInd_of_mem hv, mul_one]
    _ = ∑ v : V, inst.prize v * (1 - z v) * tourVertInd γ v :=
          Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ by
            rw [tourVertInd_of_notMem hv, mul_zero]

/-- Follower's optimal-tour value function $\Phi(\mathbf{z})$ for interdiction decision `z`. -/
@[expose] noncomputable def valueFn (inst : OIGInstance V) (z : V → ℝ) : ℝ :=
  sSup (inst.tourProfit z '' {γ | inst.FeasibleTour γ})

lemma valueFn_def (inst : OIGInstance V) (z : V → ℝ) :
    inst.valueFn z = sSup (inst.tourProfit z '' {γ | inst.FeasibleTour γ}) := rfl

/-- When the feasible tour set is nonempty, `valueFn` equals the finite `Finset.sup'` maximum over
`inst.feasibleTourFinset`. -/
theorem valueFn_eq_sup' (inst : OIGInstance V) (z : V → ℝ)
    (hft : inst.feasibleTourFinset.Nonempty) :
    inst.valueFn z = inst.feasibleTourFinset.sup' hft (inst.tourProfit z) := by
  rw [valueFn_def]
  obtain ⟨γ₀, hγ₀⟩ := id hft
  let S : Set ℝ := inst.tourProfit z '' {γ | inst.FeasibleTour γ}
  have hS_ne : S.Nonempty :=
    ⟨inst.tourProfit z γ₀, γ₀, (inst.mem_feasibleTourFinset_iff γ₀).mp hγ₀, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨inst.feasibleTourFinset.sup' hft (inst.tourProfit z), ?_⟩
    rintro r ⟨γ, hγ, rfl⟩
    exact Finset.le_sup' (inst.tourProfit z) ((inst.mem_feasibleTourFinset_iff γ).mpr hγ)
  refine le_antisymm ?_ ?_
  · refine csSup_le hS_ne ?_
    rintro r ⟨γ, hγ, rfl⟩
    exact Finset.le_sup' (inst.tourProfit z) ((inst.mem_feasibleTourFinset_iff γ).mpr hγ)
  · refine Finset.sup'_le hft (inst.tourProfit z) fun γ hγ ↦ ?_
    exact le_csSup hS_bdd ⟨γ, (inst.mem_feasibleTourFinset_iff γ).mp hγ, rfl⟩

/-- The profit of any feasible follower tour is at most `inst.valueFn z`. -/
theorem tourProfit_le_valueFn (inst : OIGInstance V) {z : V → ℝ}
    {γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V)} (hγ : inst.FeasibleTour γ) :
    inst.tourProfit z γ ≤ inst.valueFn z := by
  have hft : inst.feasibleTourFinset.Nonempty := ⟨γ, (inst.mem_feasibleTourFinset_iff γ).mpr hγ⟩
  rw [inst.valueFn_eq_sup' z hft]
  exact Finset.le_sup' (inst.tourProfit z) ((inst.mem_feasibleTourFinset_iff γ).mpr hγ)

/-- Whenever `inst.feasibleTourFinset` is nonempty, the value `inst.valueFn z` is attained by a
feasible follower tour. -/
theorem exists_feasibleTour_tourProfit_eq_valueFn (inst : OIGInstance V) (z : V → ℝ)
    (hft : inst.feasibleTourFinset.Nonempty) :
    ∃ γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V),
      inst.FeasibleTour γ ∧ inst.tourProfit z γ = inst.valueFn z := by
  obtain ⟨γ, hγ, hsup⟩ := Finset.exists_mem_eq_sup' hft (inst.tourProfit z)
  exact ⟨γ, (inst.mem_feasibleTourFinset_iff γ).mp hγ, by rw [inst.valueFn_eq_sup' z hft, hsup]⟩

/-- Lower-bound characterization of `inst.valueFn z`: `t ≤ inst.valueFn z` iff some feasible tour
achieves profit at least `t`. -/
theorem le_valueFn_iff (inst : OIGInstance V) {z : V → ℝ}
    (hft : inst.feasibleTourFinset.Nonempty) {t : ℝ} :
    t ≤ inst.valueFn z ↔
      ∃ γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V),
        inst.FeasibleTour γ ∧ t ≤ inst.tourProfit z γ := by
  constructor
  · intro h
    obtain ⟨γ, hγ, heq⟩ := inst.exists_feasibleTour_tourProfit_eq_valueFn z hft
    exact ⟨γ, hγ, heq ▸ h⟩
  · rintro ⟨γ, hγ, hle⟩
    exact hle.trans (inst.tourProfit_le_valueFn hγ)

/-- Upper-bound characterization of `inst.valueFn z`: `inst.valueFn z ≤ t` iff every feasible
tour has profit at most `t`. -/
theorem valueFn_le_iff (inst : OIGInstance V) {z : V → ℝ}
    (hft : inst.feasibleTourFinset.Nonempty) {t : ℝ} :
    inst.valueFn z ≤ t ↔
      ∀ γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph V),
        inst.FeasibleTour γ → inst.tourProfit z γ ≤ t := by
  rw [inst.valueFn_eq_sup' z hft, Finset.sup'_le_iff]
  exact ⟨fun h γ hγ ↦ h γ ((inst.mem_feasibleTourFinset_iff γ).mpr hγ),
    fun h γ hγ ↦ h γ ((inst.mem_feasibleTourFinset_iff γ).mp hγ)⟩

/-- Antitonicity of `inst.valueFn`: increasing interdiction `z₁ ≤ z₂` never increases the
follower's optimal profit. -/
theorem valueFn_antitone_of_le (inst : OIGInstance V)
    (hft : inst.feasibleTourFinset.Nonempty) {z₁ z₂ : V → ℝ} (hz : z₁ ≤ z₂) :
    inst.valueFn z₂ ≤ inst.valueFn z₁ := by
  rw [inst.valueFn_le_iff hft]
  intro γ hγ
  have hprof : inst.tourProfit z₂ γ ≤ inst.tourProfit z₁ γ := by
    rw [tourProfit_def, tourProfit_def]
    exact Finset.sum_le_sum fun v _ ↦
      mul_le_mul_of_nonneg_left (sub_le_sub_left (hz v) 1) (inst.prize_pos v).le
  exact hprof.trans (inst.tourProfit_le_valueFn hγ)

/-- Monotonicity of `valueFn` in the follower's distance budget. -/
theorem valueFn_mono_distBudget {inst₁ inst₂ : OIGInstance V}
    (hdepot : inst₁.depot = inst₂.depot) (hprize : inst₁.prize = inst₂.prize)
    (hdist : inst₁.dist = inst₂.dist) (hB : inst₁.distBudget ≤ inst₂.distBudget)
    (hft₁ : inst₁.feasibleTourFinset.Nonempty) (z : V → ℝ) :
    inst₁.valueFn z ≤ inst₂.valueFn z := by
  rw [inst₁.valueFn_le_iff hft₁]
  intro γ hγ₁
  have hγ₂ : inst₂.FeasibleTour γ := by
    refine ⟨hdepot ▸ hγ₁.1, ?_⟩
    have hdeq : inst₂.tourDist γ = inst₁.tourDist γ := by simp [hdist]
    linarith [hγ₁.2]
  have hpeq : inst₁.tourProfit z γ = inst₂.tourProfit z γ := by simp [hprize]
  rw [hpeq]
  exact inst₂.tourProfit_le_valueFn hγ₂

end OIGInstance

/-! ### Non-vacuity witnesses -/

section NonVacuityWitnesses

private def triWalkFin4 : (⊤ : SimpleGraph (Fin 4)).Walk 0 0 :=
  SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 1)
    (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 1 2)
      (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 2 0)
        SimpleGraph.Walk.nil))

private lemma isCycle_triWalkFin4 : triWalkFin4.IsCycle := by
  classical
  exact (SimpleGraph.Walk.cons_isCycle_iff _ _).mpr
    ⟨SimpleGraph.Walk.IsPath.mk' (by decide), by decide⟩

private def triCycleFin4 : SimpleGraph.SimpleCycle (⊤ : SimpleGraph (Fin 4)) :=
  SimpleGraph.SimpleCycle.ofWalk triWalkFin4 isCycle_triWalkFin4

private def sampleOIGFin4 : OIGInstance (Fin 4) where
  depot := 0
  prize v := (v.val : ℝ) + 1
  dist _ := 1
  leaderBudget := 1
  distBudget := 3
  prize_pos v := by positivity
  leaderBudget_nonneg := by norm_num

/-- Non-vacuity and non-tautology witnesses on a 4-vertex complete graph instance: there exist an
`OIGInstance` on `Fin 4`, a feasible follower tour `γ` of vertex cardinality `3`, and a leader
interdiction vector `z` satisfying `SatisfiesSEC`, `SatisfiesSEPBinary`, `LeaderFeasible`,
concrete profit values, and negative witnesses for over-budget interdiction and unvisited depot. -/
theorem exists_oig_tour_witnesses :
    ∃ (inst : OIGInstance (Fin 4)) (γ : SimpleGraph.SimpleCycle (⊤ : SimpleGraph (Fin 4)))
      (z : Fin 4 → ℝ),
      inst.depot ∈ tourVertSet γ ∧
      (tourVertSet γ).card = 3 ∧
      SatisfiesSEC inst.depot (tourEdgeInd γ) (tourVertInd γ) ∧
      ¬ SatisfiesSEC (3 : Fin 4) (tourEdgeInd γ) (tourVertInd γ) ∧
      inst.FeasibleTour γ ∧
      inst.SatisfiesSEPBinary (tourEdgeInd γ) (tourVertInd γ) ∧
      inst.LeaderFeasible z ∧
      ¬ inst.LeaderFeasible (fun _ ↦ 1) ∧
      inst.tourProfit 0 γ = 6 ∧
      inst.tourProfit z γ = 3 ∧
      inst.tourProfit z γ ≤ inst.valueFn z := by
  let z : Fin 4 → ℝ := fun v ↦ if v = 2 then 1 else 0
  have h0 : (0 : Fin 4) ∈ tourVertSet triCycleFin4 := by
    rw [mem_tourVertSet_iff]
    exact ⟨s(0, 1), by simp [triCycleFin4, triWalkFin4], Sym2.mem_mk_left 0 1⟩
  have hcard : (tourVertSet triCycleFin4).card = 3 := by
    rw [card_tourVertSet_eq_length]
    simp [triCycleFin4, triWalkFin4]
  have hvis : tourVertSet triCycleFin4 = ({0, 1, 2} : Finset (Fin 4)) := by
    ext v
    simp only [mem_tourVertSet_iff, triCycleFin4, triWalkFin4,
      SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff, SimpleGraph.Walk.edges_cons,
      SimpleGraph.Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
    fin_cases v <;> decide
  have hnsec3 :
      ¬ SatisfiesSEC (3 : Fin 4) (tourEdgeInd triCycleFin4) (tourVertInd triCycleFin4) := by
    intro hsec3
    have hy1 : tourVertInd triCycleFin4 3 = 1 := hsec3.2.2
    have h3 : (3 : Fin 4) ∈ tourVertSet triCycleFin4 := (tourVertInd_eq_one_iff _ _).mp hy1
    rw [hvis] at h3
    revert h3
    decide
  have hdist : sampleOIGFin4.tourDist triCycleFin4 = 3 := by
    rw [OIGInstance.tourDist_def]
    have hed : triCycleFin4.edges = {s(0, 1), s(1, 2), s(2, 0)} := by
      ext e
      simp [triCycleFin4, triWalkFin4]
    rw [hed]
    have h1 : s((0 : Fin 4), 1) ∉ ({s((1 : Fin 4), 2), s(2, 0)} : Finset _) := by decide
    have h2 : s((1 : Fin 4), 2) ∉ ({s((2 : Fin 4), 0)} : Finset _) := by decide
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
    norm_num [sampleOIGFin4]
  have hfeas : sampleOIGFin4.FeasibleTour triCycleFin4 := ⟨h0, by
    rw [hdist]; dsimp [sampleOIGFin4]; norm_num⟩
  have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  have hlead : sampleOIGFin4.LeaderFeasible z := by
    refine ⟨fun v ↦ Optimization.isBinary_ite (v = 2), ?_⟩
    rw [huniv]
    dsimp [z, sampleOIGFin4]
    norm_num
  have hnlead : ¬ sampleOIGFin4.LeaderFeasible (fun _ ↦ 1) := by
    intro h
    have hle := h.2
    rw [huniv] at hle
    dsimp [sampleOIGFin4] at hle
    norm_num at hle
  have hprof0 : sampleOIGFin4.tourProfit 0 triCycleFin4 = 6 := by
    rw [OIGInstance.tourProfit_def, hvis]
    norm_num [sampleOIGFin4]
  have hprof2 : sampleOIGFin4.tourProfit z triCycleFin4 = 3 := by
    rw [OIGInstance.tourProfit_def, hvis]
    dsimp [z, sampleOIGFin4]
    norm_num
  exact ⟨sampleOIGFin4, triCycleFin4, z, h0, hcard, satisfiesSEC_tourInd h0, hnsec3, hfeas,
    sampleOIGFin4.satisfiesSEPBinary_tourInd hfeas, hlead, hnlead, hprof0, hprof2,
    sampleOIGFin4.tourProfit_le_valueFn hfeas⟩

end NonVacuityWitnesses

end Papers.arxiv_2407_02959
