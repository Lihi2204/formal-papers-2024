module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guilherme D. da Fonseca, Yan Gerard,
   "Shadoks Approach to Knapsack Polygonal Packing", arXiv:2403.20123,
   https://arxiv.org/abs/2403.20123, DOI: https://doi.org/10.4230/LIPIcs.SoCG.2024.84. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2403_20123.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Max

/-!
# Integer Programming Approach, Conflict Graphs, and Grid Partitioning (§2.1)

This module formalizes Section 2.1 of da Fonseca and Gerard (`arXiv:2403.20123`,
`main.tex:98-108`):

1. **Conflict graphs and Maximum Weight Independent Set (`main.tex:100-101`)**: given a finite
   candidate set `V` of translated items inside the container, type-1 edges connect overlapping
   translated items and type-2 cliques `C_i` connect copies of item `i`. When every `q_i = 1`,
   restricted feasible packings coincide with independent sets of the combined conflict graph.
2. **General-quantity binary integer program (`main.tex:101-103`)**: binary variables `x_v ∈ {0,1}`
   subject to `x_u + x_v ≤ 1` on type-1 edges and `∑_{v ∈ C_i} x_v ≤ q_i` on item cliques stand in
   objective-preserving bijection with feasible packings contained in `V`.
3. **Iterated perturbation refinement (`main.tex:105`)**: because the perturbation set `N` contains
   the zero vector, the current solution `S` remains feasible in the refined candidate graph, so
   optimal IP values are monotonically non-decreasing across iterations.
4. **Grid container and item partitioning (`main.tex:107`)**: solving independent subproblems on
   interior-disjoint sub-cells with partitioned item quantities produces a globally feasible packing
   with additive total value.

## Main definitions

- `Papers.arxiv_2403_20123.overlapGraph`, `conflictGraph`, `itemClique`
- `Papers.arxiv_2403_20123.IsFeasibleIP`, `ipObjective`, `packingToIP`, `ipToPacking`
- `Papers.arxiv_2403_20123.perturbationCandidates`
- `Papers.arxiv_2403_20123.IsCellFeasiblePacking`

## Main results

- `Papers.arxiv_2403_20123.isIndepSet_overlapGraph_iff`
- `Papers.arxiv_2403_20123.isFeasiblePacking_iff_isIndepSet_of_unit_quantity`
- `Papers.arxiv_2403_20123.exists_optimal_mwis_eq_optimal_restricted_packing`
- `Papers.arxiv_2403_20123.packingEquivIP`
- `Papers.arxiv_2403_20123.perturbation_refinement_monotone`
- `Papers.arxiv_2403_20123.grid_partition_union_feasible`
-/

public section

namespace Papers.arxiv_2403_20123

open Finset

/-! ### Conflict Graphs and Unit-Quantity MWIS Equivalence (`main.tex:100-101`) -/

/-- Lift a subset of candidate vertices `S : Finset V` to a `Finset (Placement ι)`. -/
public def liftCandidateSet {ι : Type*} {V : Finset (Placement ι)} (S : Finset V) :
    Finset (Placement ι) :=
  S.map ⟨Subtype.val, Subtype.val_injective⟩

/-- Membership in `liftCandidateSet`. -/
public theorem mem_liftCandidateSet_iff {ι : Type*} {V : Finset (Placement ι)}
    {S : Finset V} {p : Placement ι} :
    p ∈ liftCandidateSet S ↔ ∃ hp : p ∈ V, (⟨p, hp⟩ : V) ∈ S := by
  simp only [liftCandidateSet, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨q, hq⟩, hmem, rfl⟩
    exact ⟨hq, hmem⟩
  · rintro ⟨hp, hmem⟩
    exact ⟨⟨p, hp⟩, hmem, rfl⟩

/-- `liftCandidateSet S` is always a subset of `V`. -/
public theorem liftCandidateSet_subset {ι : Type*} {V : Finset (Placement ι)} (S : Finset V) :
    liftCandidateSet S ⊆ V := by
  intro p hp
  rcases mem_liftCandidateSet_iff.mp hp with ⟨hpV, _⟩
  exact hpV

/-- Total value of a lifted candidate subset equals the sum of vertex weights. -/
public theorem totalValue_liftCandidateSet {ι : Type*} (I : PackingInstance ι)
    {V : Finset (Placement ι)} (S : Finset V) :
    totalValue I (liftCandidateSet S) = ∑ v ∈ S, I.value v.1.item := by
  rw [totalValue_eq_sum, liftCandidateSet, Finset.sum_map]
  rfl

/-- The type-1 overlap graph on candidate placements `V`: two distinct vertices are adjacent iff
their translated item interiors overlap (`main.tex:100`). -/
public def overlapGraph {ι : Type*} (I : PackingInstance ι) (V : Finset (Placement ι)) :
    SimpleGraph V where
  Adj u v := u ≠ v ∧ ItemsOverlap I u.1 v.1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, itemsOverlap_symm h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- The clique `C_i` of all candidate vertices in `V` corresponding to item type `i`
(`main.tex:100`). -/
public def itemClique {ι : Type*} [DecidableEq ι] (V : Finset (Placement ι)) (i : ι) : Finset V :=
  Finset.univ.filter (fun v : V ↦ v.1.item = i)

/-- The combined conflict graph on `V` including both type-1 overlap edges and type-2 same-item
clique edges (`main.tex:100-101`). -/
public def conflictGraph {ι : Type*} (I : PackingInstance ι) (V : Finset (Placement ι)) :
    SimpleGraph V where
  Adj u v := u ≠ v ∧ (ItemsOverlap I u.1 v.1 ∨ u.1.item = v.1.item)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.elim (fun ho ↦ Or.inl (itemsOverlap_symm ho))
    (fun heq ↦ Or.inr heq.symm)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Type-1 independent sets correspond exactly to pairwise non-overlapping placements
(`main.tex:100`: "Hence, an independent set will not contain overlapping items."). -/
public theorem isIndepSet_overlapGraph_iff {ι : Type*} (I : PackingInstance ι)
    {V : Finset (Placement ι)} (S : Finset V) :
    (overlapGraph I V).IsIndepSet (S : Set V) ↔
      (liftCandidateSet S : Set (Placement ι)).Pairwise (fun p q ↦ ¬ ItemsOverlap I p q) := by
  rw [SimpleGraph.isIndepSet_iff]
  constructor
  · intro hind p hp q hq hpq
    rcases mem_liftCandidateSet_iff.mp hp with ⟨hpV, hpS⟩
    rcases mem_liftCandidateSet_iff.mp hq with ⟨hqV, hqS⟩
    have hne : (⟨p, hpV⟩ : V) ≠ ⟨q, hqV⟩ := fun h ↦ hpq (congrArg Subtype.val h)
    have hnadj := hind hpS hqS hne
    intro hover
    exact hnadj ⟨hne, hover⟩
  · intro hpair u hu v hv huv hadj
    have hu' : u.1 ∈ liftCandidateSet S := mem_liftCandidateSet_iff.mpr ⟨u.2, hu⟩
    have hv' : v.1 ∈ liftCandidateSet S := mem_liftCandidateSet_iff.mpr ⟨v.2, hv⟩
    have hne : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
    exact hpair hu' hv' hne hadj.2

/-- Every `itemClique V i` is indeed a clique in `conflictGraph I V` (`main.tex:100`). -/
public theorem isClique_itemClique {ι : Type*} [DecidableEq ι] (I : PackingInstance ι)
    (V : Finset (Placement ι)) (i : ι) :
    (conflictGraph I V).IsClique (itemClique V i : Set V) := by
  intro u hu v hv huv
  simp only [Finset.mem_coe, itemClique, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  exact ⟨huv, Or.inr (hu.trans hv.symm)⟩

/-- Cardinality of `itemClique V i ∩ S` equals `itemCount (liftCandidateSet S) i`. -/
public theorem card_inter_itemClique_eq_itemCount {ι : Type*} [DecidableEq ι]
    {V : Finset (Placement ι)} (S : Finset V) (i : ι) :
    (S ∩ itemClique V i).card = itemCount (liftCandidateSet S) i := by
  rw [itemCount_eq_card_filter, liftCandidateSet, Finset.filter_map, Finset.card_map]
  congr 1
  ext v
  simp [itemClique]

/-- Unit-quantity MWIS equivalence (`main.tex:101`): when all candidate placements in `V` fit inside
the container and all item quantities equal `1`, a subset `S ⊆ V` forms a feasible packing iff it is
an independent set of `conflictGraph I V`. -/
public theorem isFeasiblePacking_iff_isIndepSet_of_unit_quantity {ι : Type*} [DecidableEq ι]
    (I : PackingInstance ι) {V : Finset (Placement ι)}
    (hV : ∀ p ∈ V, FitsInContainer I p)
    (hq : ∀ i : ι, I.quantity i = 1)
    (S : Finset V) :
    IsFeasiblePacking I (liftCandidateSet S) ↔ (conflictGraph I V).IsIndepSet (S : Set V) := by
  rw [isFeasiblePacking_iff, SimpleGraph.isIndepSet_iff]
  constructor
  · intro hfeas u hu v hv huv hadj
    rcases hadj.2 with hover | hsame
    · exact hfeas.2.1 (mem_liftCandidateSet_iff.mpr ⟨u.2, hu⟩)
        (mem_liftCandidateSet_iff.mpr ⟨v.2, hv⟩) (fun h ↦ huv (Subtype.ext h)) hover
    · have hcard_le : (S ∩ itemClique V u.1.item).card ≤ 1 := by
        rw [card_inter_itemClique_eq_itemCount, ← hq u.1.item]
        exact hfeas.2.2 u.1.item
      have hu_in : u ∈ S ∩ itemClique V u.1.item :=
        Finset.mem_inter.mpr ⟨Finset.mem_coe.mp hu, by simp [itemClique]⟩
      have hv_in : v ∈ S ∩ itemClique V u.1.item :=
        Finset.mem_inter.mpr ⟨Finset.mem_coe.mp hv, by simp [itemClique, hsame.symm]⟩
      have hpair_sub : ({u, v} : Finset V) ⊆ S ∩ itemClique V u.1.item := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      have htwo : 2 ≤ (S ∩ itemClique V u.1.item).card := by
        have hle := Finset.card_le_card hpair_sub
        rw [Finset.card_pair huv] at hle
        exact hle
      omega
  · intro hind
    refine ⟨fun p hp ↦ hV p (liftCandidateSet_subset S hp), ?_, ?_⟩
    · exact (isIndepSet_overlapGraph_iff I S).mp (by
        rw [SimpleGraph.isIndepSet_iff]
        intro u hu v hv huv hadj
        exact hind hu hv huv ⟨huv, Or.inl hadj.2⟩)
    · intro i
      rw [hq i, ← card_inter_itemClique_eq_itemCount S i]
      refine Finset.card_le_one.mpr ?_
      intro u hu v hv
      simp only [Finset.mem_inter, itemClique, Finset.mem_filter, Finset.mem_univ, true_and]
        at hu hv
      by_contra huv
      exact hind hu.1 hv.1 huv ⟨huv, Or.inr (hu.2.trans hv.2.symm)⟩

/-- Optimal restricted packing under unit quantities coincides with a maximum weight independent set
in `conflictGraph I V` (`main.tex:101`). -/
public theorem exists_optimal_mwis_eq_optimal_restricted_packing {ι : Type*} [DecidableEq ι]
    (I : PackingInstance ι) {V : Finset (Placement ι)}
    (hV : ∀ p ∈ V, FitsInContainer I p)
    (hq : ∀ i : ι, I.quantity i = 1) :
    ∃ S : Finset V,
      (conflictGraph I V).IsIndepSet (S : Set V) ∧
      IsFeasiblePacking I (liftCandidateSet S) ∧
      (∀ T : Finset V, (conflictGraph I V).IsIndepSet (T : Set V) →
        ∑ v ∈ T, I.value v.1.item ≤ ∑ v ∈ S, I.value v.1.item) ∧
      (∀ P : Finset (Placement ι), P ⊆ V → IsFeasiblePacking I P →
        totalValue I P ≤ totalValue I (liftCandidateSet S)) := by
  classical
  let indepSets : Finset (Finset V) :=
    Finset.univ.filter (fun T : Finset V ↦ (conflictGraph I V).IsIndepSet (T : Set V))
  have hne : indepSets.Nonempty := ⟨∅, by simp [indepSets]⟩
  obtain ⟨S, hSm, hmax⟩ := Finset.exists_max_image indepSets
    (fun T : Finset V ↦ ∑ v ∈ T, I.value v.1.item) hne
  have hS_indep : (conflictGraph I V).IsIndepSet (S : Set V) :=
    (Finset.mem_filter.mp hSm).2
  have hS_feas : IsFeasiblePacking I (liftCandidateSet S) :=
    (isFeasiblePacking_iff_isIndepSet_of_unit_quantity I hV hq S).mpr hS_indep
  refine ⟨S, hS_indep, hS_feas, ?_, ?_⟩
  · intro T hT
    exact hmax T (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT⟩)
  · intro P hPV hPfeas
    let T : Finset V := Finset.univ.filter (fun v : V ↦ v.1 ∈ P)
    have hlift : liftCandidateSet T = P := by
      ext p
      rw [mem_liftCandidateSet_iff]
      constructor
      · rintro ⟨_, hmem⟩
        exact (Finset.mem_filter.mp hmem).2
      · intro hpP
        exact ⟨hPV hpP, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpP⟩⟩
    have hT_indep : (conflictGraph I V).IsIndepSet (T : Set V) := by
      rw [← isFeasiblePacking_iff_isIndepSet_of_unit_quantity I hV hq T, hlift]
      exact hPfeas
    rw [← hlift, totalValue_liftCandidateSet, totalValue_liftCandidateSet]
    exact hmax T (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT_indep⟩)

/-! ### General-Quantity Binary Integer Program (`main.tex:101-103`) -/

/-- Feasibility of a binary integer programming assignment `x : V → ℤ` for candidate placements `V`:
binary variables `x_v ∈ {0, 1}`, type-1 overlap constraints `x_u + x_v ≤ 1`, and item-clique
quantity constraints `∑_{v ∈ C_i} x_v ≤ q_i` (`main.tex:103`). -/
public def IsFeasibleIP {ι : Type*} [DecidableEq ι] (I : PackingInstance ι)
    (V : Finset (Placement ι)) (x : V → ℤ) : Prop :=
  (∀ v : V, x v = 0 ∨ x v = 1) ∧
    (∀ u v : V, (overlapGraph I V).Adj u v → x u + x v ≤ 1) ∧
    (∀ i : ι, ∑ v ∈ itemClique V i, x v ≤ (I.quantity i : ℤ))

/-- Linear objective function `∑_{v ∈ V} value(v) · x_v` of the binary integer program
(`main.tex:100,103`). -/
public def ipObjective {ι : Type*} (I : PackingInstance ι) (V : Finset (Placement ι))
    (x : V → ℤ) : ℤ :=
  ∑ v : V, I.value v.1.item * x v

/-- Indicator binary vector corresponding to a restricted packing `S ⊆ V`. -/
public def packingToIP {ι : Type*} [DecidableEq ι] (V : Finset (Placement ι))
    (S : Finset (Placement ι)) : V → ℤ :=
  fun v ↦ if v.1 ∈ S then 1 else 0

/-- Packing decoded from a binary IP vector `x : V → ℤ` by taking all vertices with `x v = 1`. -/
public def ipToPacking {ι : Type*} (V : Finset (Placement ι)) (x : V → ℤ) :
    Finset (Placement ι) :=
  liftCandidateSet (Finset.univ.filter (fun v : V ↦ x v = 1))

/-- `ipToPacking V x` is always a subset of `V`. -/
public theorem ipToPacking_subset {ι : Type*} (V : Finset (Placement ι)) (x : V → ℤ) :
    ipToPacking V x ⊆ V :=
  liftCandidateSet_subset _

/-- Membership characterization for `ipToPacking`. -/
public theorem mem_ipToPacking_iff {ι : Type*} {V : Finset (Placement ι)} {x : V → ℤ}
    {p : Placement ι} :
    p ∈ ipToPacking V x ↔ ∃ hp : p ∈ V, x ⟨p, hp⟩ = 1 := by
  simp [ipToPacking, mem_liftCandidateSet_iff]

/-- Left inverse: decoding `packingToIP V S` recovers `S` whenever `S ⊆ V`. -/
public theorem ipToPacking_packingToIP {ι : Type*} [DecidableEq ι] {V S : Finset (Placement ι)}
    (hSV : S ⊆ V) : ipToPacking V (packingToIP V S) = S := by
  ext p
  rw [mem_ipToPacking_iff]
  constructor
  · rintro ⟨_, hx⟩
    simp only [packingToIP] at hx
    split_ifs at hx with h
    · exact h
    · omega
  · intro hp
    exact ⟨hSV hp, by simp [packingToIP, hp]⟩

/-- Right inverse: encoding `ipToPacking V x` recovers `x` for any binary vector `x`. -/
public theorem packingToIP_ipToPacking {ι : Type*} [DecidableEq ι] {V : Finset (Placement ι)}
    {x : V → ℤ} (hbin : ∀ v : V, x v = 0 ∨ x v = 1) :
    packingToIP V (ipToPacking V x) = x := by
  funext v
  simp only [packingToIP, mem_ipToPacking_iff]
  rcases hbin v with h0 | h1
  · split_ifs with h
    · rcases h with ⟨hv, h1'⟩
      have heq : (⟨v.1, hv⟩ : V) = v := Subtype.ext rfl
      rw [heq] at h1'
      omega
    · exact h0.symm
  · split_ifs with h
    · exact h1.symm
    · exfalso
      exact h ⟨v.2, h1⟩

/-- Objective value is preserved by `packingToIP`. -/
public theorem ipObjective_packingToIP {ι : Type*} [DecidableEq ι] (I : PackingInstance ι)
    {V S : Finset (Placement ι)} (hSV : S ⊆ V) :
    ipObjective I V (packingToIP V S) = totalValue I S := by
  rw [totalValue_eq_sum]
  unfold ipObjective packingToIP
  have hsum : ∑ v : V, I.value v.1.item * (if v.1 ∈ S then (1 : ℤ) else 0) =
      ∑ v ∈ Finset.univ.filter (fun v : V ↦ v.1 ∈ S), I.value v.1.item := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> ring
  rw [hsum]
  have hmap : (Finset.univ.filter (fun v : V ↦ v.1 ∈ S)).map ⟨Subtype.val, Subtype.val_injective⟩ =
      S := by
    ext p
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv
    · intro hp
      exact ⟨⟨p, hSV hp⟩, hp, rfl⟩
  conv_rhs => rw [← hmap]
  rw [Finset.sum_map]
  rfl

/-- Objective value is preserved by `ipToPacking` for binary vectors. -/
public theorem totalValue_ipToPacking {ι : Type*} (I : PackingInstance ι)
    {V : Finset (Placement ι)} {x : V → ℤ} (hbin : ∀ v : V, x v = 0 ∨ x v = 1) :
    totalValue I (ipToPacking V x) = ipObjective I V x := by
  classical
  have h := ipObjective_packingToIP I (ipToPacking_subset V x)
  rw [packingToIP_ipToPacking hbin] at h
  exact h.symm

/-- Every feasible packing `S ⊆ V` maps to a feasible binary IP solution (`main.tex:103`). -/
public theorem packingToIP_feasible {ι : Type*} [DecidableEq ι] (I : PackingInstance ι)
    {V S : Finset (Placement ι)} (hSV : S ⊆ V) (hS : IsFeasiblePacking I S) :
    IsFeasibleIP I V (packingToIP V S) := by
  have hS' := isFeasiblePacking_iff.mp hS
  refine ⟨fun v ↦ by simp only [packingToIP]; split_ifs <;> simp, ?_, ?_⟩
  · intro u v huv
    simp only [packingToIP]
    split_ifs with hu hv
    · exfalso
      have hne : u.1 ≠ v.1 := fun h ↦ huv.1 (Subtype.ext h)
      exact hS'.2.1 hu hv hne huv.2
    · omega
    · omega
    · omega
  · intro i
    have hsum : ∑ v ∈ itemClique V i, packingToIP V S v = (itemCount S i : ℤ) := by
      rw [itemCount_eq_card_filter]
      unfold packingToIP
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      have hmap : ((itemClique V i).filter (fun v : V ↦ v.1 ∈ S)).map
          ⟨Subtype.val, Subtype.val_injective⟩ = S.filter (fun p ↦ p.item = i) := by
        ext p
        simp only [Finset.mem_map, Finset.mem_filter, itemClique, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨v, ⟨hvi, hvS⟩, rfl⟩
          exact ⟨hvS, hvi⟩
        · rintro ⟨hpS, hpi⟩
          exact ⟨⟨p, hSV hpS⟩, ⟨hpi, hpS⟩, rfl⟩
      rw [← hmap, Finset.card_map]
    rw [hsum]
    exact_mod_cast hS'.2.2 i

/-- Every feasible binary IP solution on a container-valid candidate set `V` decodes to a feasible
packing (`main.tex:103`). -/
public theorem ipToPacking_feasible {ι : Type*} [DecidableEq ι] (I : PackingInstance ι)
    {V : Finset (Placement ι)} (hV : ∀ p ∈ V, FitsInContainer I p)
    {x : V → ℤ} (hx : IsFeasibleIP I V x) :
    IsFeasiblePacking I (ipToPacking V x) := by
  rw [isFeasiblePacking_iff]
  refine ⟨fun p hp ↦ hV p (ipToPacking_subset V x hp), ?_, ?_⟩
  · intro p hp q hq hpq hover
    rcases mem_ipToPacking_iff.mp hp with ⟨hpV, hxp⟩
    rcases mem_ipToPacking_iff.mp hq with ⟨hqV, hxq⟩
    have hne : (⟨p, hpV⟩ : V) ≠ ⟨q, hqV⟩ := fun h ↦ hpq (congrArg Subtype.val h)
    have hle := hx.2.1 ⟨p, hpV⟩ ⟨q, hqV⟩ ⟨hne, hover⟩
    omega
  · intro i
    have hcard : (itemCount (ipToPacking V x) i : ℤ) = ∑ v ∈ itemClique V i, x v := by
      have h1 := card_inter_itemClique_eq_itemCount
        (Finset.univ.filter (fun v : V ↦ x v = 1)) i
      unfold ipToPacking
      rw [← h1]
      have hinter : Finset.univ.filter (fun v : V ↦ x v = 1) ∩ itemClique V i =
          (itemClique V i).filter (fun v : V ↦ x v = 1) := by
        ext v
        simp [and_comm]
      rw [hinter]
      have hsum : ∑ v ∈ itemClique V i, x v =
          ∑ v ∈ (itemClique V i).filter (fun v : V ↦ x v = 1), (1 : ℤ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rcases hx.1 v with h0 | h1'
        · simp [h0]
        · simp [h1']
      rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hle : (itemCount (ipToPacking V x) i : ℤ) ≤ (I.quantity i : ℤ) := by
      rw [hcard]
      exact hx.2.2 i
    exact_mod_cast hle

/-- Exact bijection between feasible packings restricted to `V` and feasible binary IP solutions on
`V` (`main.tex:103`). -/
public def packingEquivIP {ι : Type*} [DecidableEq ι] (I : PackingInstance ι)
    {V : Finset (Placement ι)} (hV : ∀ p ∈ V, FitsInContainer I p) :
    { S : Finset (Placement ι) // S ⊆ V ∧ IsFeasiblePacking I S } ≃
      { x : V → ℤ // IsFeasibleIP I V x } where
  toFun S := ⟨packingToIP V S.1, packingToIP_feasible I S.2.1 S.2.2⟩
  invFun x := ⟨ipToPacking V x.1, ipToPacking_subset V x.1, ipToPacking_feasible I hV x.2⟩
  left_inv S := Subtype.ext (ipToPacking_packingToIP S.2.1)
  right_inv x := Subtype.ext (packingToIP_ipToPacking x.2.1)

/-- The bijection `packingEquivIP` preserves the objective value (`main.tex:103`). -/
public theorem ipObjective_packingEquivIP {ι : Type*} [DecidableEq ι] (I : PackingInstance ι)
    {V : Finset (Placement ι)} (hV : ∀ p ∈ V, FitsInContainer I p)
    (S : { S : Finset (Placement ι) // S ⊆ V ∧ IsFeasiblePacking I S }) :
    ipObjective I V (packingEquivIP I hV S).1 = totalValue I S.1 :=
  ipObjective_packingToIP I S.2.1

/-- An optimal binary IP solution exists on any valid candidate set `V`, and its decoded packing is
optimal among all feasible packings contained in `V` (`main.tex:103`). -/
public theorem exists_optimal_ip_eq_optimal_restricted_packing {ι : Type*} [DecidableEq ι]
    (I : PackingInstance ι) {V : Finset (Placement ι)}
    (hV : ∀ p ∈ V, FitsInContainer I p) :
    ∃ x : V → ℤ, IsFeasibleIP I V x ∧
      (∀ y : V → ℤ, IsFeasibleIP I V y → ipObjective I V y ≤ ipObjective I V x) ∧
      IsFeasiblePacking I (ipToPacking V x) ∧
      (∀ S : Finset (Placement ι), S ⊆ V → IsFeasiblePacking I S →
        totalValue I S ≤ totalValue I (ipToPacking V x)) := by
  classical
  let feasP : Finset (Finset (Placement ι)) :=
    V.powerset.filter (fun S ↦ IsFeasiblePacking I S)
  have hne : feasP.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset V), isFeasiblePacking_empty I⟩⟩
  obtain ⟨S, hSm, hmax⟩ := Finset.exists_max_image feasP (totalValue I) hne
  have hSV : S ⊆ V := Finset.mem_powerset.mp (Finset.mem_filter.mp hSm).1
  have hSfeas : IsFeasiblePacking I S := (Finset.mem_filter.mp hSm).2
  refine ⟨packingToIP V S, packingToIP_feasible I hSV hSfeas, ?_, ?_, ?_⟩
  · intro y hy
    rw [← totalValue_ipToPacking I hy.1, ipObjective_packingToIP I hSV]
    exact hmax (ipToPacking V y) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (ipToPacking_subset V y), ipToPacking_feasible I hV hy⟩)
  · rw [ipToPacking_packingToIP hSV]
    exact hSfeas
  · intro T hTV hTfeas
    rw [ipToPacking_packingToIP hSV]
    exact hmax T (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTV, hTfeas⟩)

/-! ### Iterated Perturbation Refinement Monotonicity (`main.tex:105`) -/

/-- Candidate set `V'` generated in an IP refinement iteration from a current packing `S`, a set of
integer perturbation vectors `N`, and additional candidate placements `R`, filtered to placements
fitting inside the container (`main.tex:105`). -/
public noncomputable def perturbationCandidates {ι : Type*} [DecidableEq ι]
    (I : PackingInstance ι) (S : Finset (Placement ι)) (N : Finset (ℤ × ℤ))
    (R : Finset (Placement ι)) : Finset (Placement ι) := by
  classical
  exact ((S.biUnion fun p ↦ N.image fun δ ↦ Placement.mk p.item (p.shift + δ)) ∪ R).filter
    (fun q ↦ FitsInContainer I q)

/-- Every placement in `perturbationCandidates` fits inside the container (`main.tex:105`). -/
public theorem fitsInContainer_of_mem_perturbationCandidates {ι : Type*} [DecidableEq ι]
    (I : PackingInstance ι) {S R : Finset (Placement ι)} {N : Finset (ℤ × ℤ)}
    {q : Placement ι} (hq : q ∈ perturbationCandidates I S N R) :
    FitsInContainer I q := by
  classical
  unfold perturbationCandidates at hq
  exact (Finset.mem_filter.mp hq).2

/-- When `N` contains the zero vector `(0, 0)`, every placement of a feasible packing `S` belongs to
the refined candidate set `perturbationCandidates I S N R` (`main.tex:105`). -/
public theorem subset_perturbationCandidates_of_zero_mem {ι : Type*} [DecidableEq ι]
    (I : PackingInstance ι) {S : Finset (Placement ι)} {N : Finset (ℤ × ℤ)}
    (R : Finset (Placement ι))
    (hS : IsFeasiblePacking I S) (h0 : (0, 0) ∈ N) :
    S ⊆ perturbationCandidates I S N R := by
  classical
  have hS' := isFeasiblePacking_iff.mp hS
  intro p hp
  unfold perturbationCandidates
  refine Finset.mem_filter.mpr ⟨Finset.mem_union_left R ?_, hS'.1 p hp⟩
  refine Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image.mpr ⟨(0, 0), h0, ?_⟩⟩
  ext <;> simp

/-- Iterated IP refinement monotonicity (`main.tex:105`): when `(0, 0) ∈ N`, any optimal binary IP
solution on the refined candidate set has objective value at least `totalValue I S`. -/
public theorem perturbation_refinement_monotone {ι : Type*} [DecidableEq ι]
    (I : PackingInstance ι) {S R : Finset (Placement ι)} {N : Finset (ℤ × ℤ)}
    (hS : IsFeasiblePacking I S) (h0 : (0, 0) ∈ N)
    {x : perturbationCandidates I S N R → ℤ}
    (hopt : ∀ y : perturbationCandidates I S N R → ℤ,
      IsFeasibleIP I (perturbationCandidates I S N R) y →
      ipObjective I (perturbationCandidates I S N R) y ≤
        ipObjective I (perturbationCandidates I S N R) x) :
    totalValue I S ≤ ipObjective I (perturbationCandidates I S N R) x := by
  have hsub := subset_perturbationCandidates_of_zero_mem I R hS h0
  rw [← ipObjective_packingToIP I hsub]
  exact hopt (packingToIP (perturbationCandidates I S N R) S)
    (packingToIP_feasible I hsub hS)

/-! ### Grid Container and Item Partitioning Decomposition (`main.tex:107`) -/

/-- Local feasibility of a packing `S` inside a sub-cell `cell ⊆ polyClosed I.container` with local
item quantity budget `q`. -/
public def IsCellFeasiblePacking {ι : Type*} [DecidableEq ι] (I : PackingInstance ι)
    (cell : Set ℂ) (q : ι → ℕ) (S : Finset (Placement ι)) : Prop :=
  (∀ p ∈ S, translatedClosed (I.shape p.item) p.shift ⊆ cell) ∧
    (S : Set (Placement ι)).Pairwise (fun p q ↦ ¬ ItemsOverlap I p q) ∧
    (∀ i : ι, itemCount S i ≤ q i)

/-- Characterization of `IsCellFeasiblePacking`. -/
public theorem isCellFeasiblePacking_iff {ι : Type*} [DecidableEq ι] {I : PackingInstance ι}
    {cell : Set ℂ} {q : ι → ℕ} {S : Finset (Placement ι)} :
    IsCellFeasiblePacking I cell q S ↔
      (∀ p ∈ S, translatedClosed (I.shape p.item) p.shift ⊆ cell) ∧
      (S : Set (Placement ι)).Pairwise (fun p q ↦ ¬ ItemsOverlap I p q) ∧
      (∀ i : ι, itemCount S i ≤ q i) := by
  rfl

/-- Grid partitioning soundness (`main.tex:107`): if the container is partitioned into cells with
pairwise disjoint interiors and item quantities are partitioned across cells, then the union of
locally feasible cell packings is globally feasible and its total value is the sum of cell
values. -/
public theorem grid_partition_union_feasible {ι α : Type*} [DecidableEq ι] [Fintype α]
    (I : PackingInstance ι) (cell : α → Set ℂ) (q : α → ι → ℕ)
    (S : α → Finset (Placement ι))
    (hcell_sub : ∀ a : α, cell a ⊆ polyClosed I.container)
    (hcell_disj : Pairwise fun a b : α ↦ Disjoint (interior (cell a)) (interior (cell b)))
    (hq_sum : ∀ i : ι, ∑ a : α, q a i ≤ I.quantity i)
    (hlocal : ∀ a : α, IsCellFeasiblePacking I (cell a) (q a) (S a)) :
    (∀ a b : α, a ≠ b → Disjoint (S a) (S b)) ∧
      IsFeasiblePacking I (Finset.univ.biUnion S) ∧
      totalValue I (Finset.univ.biUnion S) = ∑ a : α, totalValue I (S a) := by
  classical
  have hcross_no_overlap : ∀ a b : α, a ≠ b → ∀ p ∈ S a, ∀ r ∈ S b, ¬ ItemsOverlap I p r := by
    intro a b hab p hp r hr hover
    have hp_int : translatedInterior (I.shape p.item) p.shift ⊆ interior (cell a) := by
      rw [← interior_translatedClosed_eq]
      exact interior_mono ((hlocal a).1 p hp)
    have hr_int : translatedInterior (I.shape r.item) r.shift ⊆ interior (cell b) := by
      rw [← interior_translatedClosed_eq]
      exact interior_mono ((hlocal b).1 r hr)
    exact (itemsOverlap_iff.mp hover) ((hcell_disj hab).mono hp_int hr_int)
  have hdisj_sets : ∀ a b : α, a ≠ b → Disjoint (S a) (S b) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro p hpSa hpSb
    exact hcross_no_overlap a b hab p hpSa p hpSb (itemsOverlap_self I p)
  have hpair_disj : ((Finset.univ : Finset α) : Set α).PairwiseDisjoint S := fun a _ b _ hab ↦
    hdisj_sets a b hab
  have hfeas : IsFeasiblePacking I (Finset.univ.biUnion S) := by
    rw [isFeasiblePacking_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨a, _, hpSa⟩
      rw [fitsInContainer_iff]
      exact ((hlocal a).1 p hpSa).trans (hcell_sub a)
    · intro p hp r hr hpr
      rcases Finset.mem_biUnion.mp hp with ⟨a, _, hpSa⟩
      rcases Finset.mem_biUnion.mp hr with ⟨b, _, hrSb⟩
      by_cases hab : a = b
      · subst hab
        exact (hlocal a).2.1 hpSa hrSb hpr
      · exact hcross_no_overlap a b hab p hpSa r hrSb
    · intro i
      rw [itemCount_biUnion hpair_disj i]
      refine le_trans ?_ (hq_sum i)
      exact Finset.sum_le_sum fun a _ ↦ (hlocal a).2.2 i
  have hval : totalValue I (Finset.univ.biUnion S) = ∑ a : α, totalValue I (S a) :=
    totalValue_biUnion I hpair_disj
  exact ⟨hdisj_sets, hfeas, hval⟩

end Papers.arxiv_2403_20123
