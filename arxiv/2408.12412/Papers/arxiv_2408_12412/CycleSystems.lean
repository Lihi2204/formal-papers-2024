module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Buratti, Anita Pasotti, "More Heffter
   Spaces via finite fields", arXiv:2408.12412, https://arxiv.org/abs/2408.12412. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marco Buratti and Anita Pasotti,
"More Heffter Spaces via finite fields", arXiv:2408.12412 (v1),
https://arxiv.org/abs/2408.12412. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2408_12412/README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Eulerian
public import Papers.arxiv_2408_12412.Defs

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Mutually Orthogonal `k`-Cycle Systems from Simple Heffter Spaces

Formalization of Section 4 (`\section{Connections with orthogonal cycle systems}`) of
Marco Buratti and Anita Pasotti, *More Heffter Spaces via finite fields* (`arXiv:2408.12412v1`):
`k`-cycles, `k`-cycle systems, orthogonality, cycle-decomposition and containment bridges, the
Buratti–Pasotti construction turning any simple `(v, k; r)` Heffter space into `r` mutually
orthogonal `k`-cycle systems of `K_{2v+1}`, and a concrete `(3, 7, 1)` witness over `ZMod 7`.

## Main declarations

- **Cycle systems and orthogonality**:
  - `IsKCycle`, `IsKCycle.three_le`, `IsKCycle.card_eq`,
    `IsKCycle.subset_edgeSet`, `isKCycle_iff_exists_fin_injective`,
    `IsKCycle.isContained_cycleGraph`,
    `IsKCycle.nonempty_cycleGraph_embedding_fromEdgeSet`,
    `IsKCycle.nonempty_cycleGraph_embedding_of_three`.
  - `IsCycleSystem`, `IsCycleSystem.hasCycleDecomposition`.
  - `OrthogonalCycleSystems`, `OrthogonalCycleSystems.symm`,
    `orthogonalCycleSystems_iff_card_inter_le_one`,
    `not_orthogonalCycleSystems_self`.
  - `ExistsMutuallyOrthogonalCycleSystems`,
    `existsMutuallyOrthogonalCycleSystems_of_fintype`,
    `existsMutuallyOrthogonalCycleSystems_of_finite`.
- **Buratti–Pasotti construction and benchmark (`HeffterSpace`)**:
  - `HeffterSpace.IsSimple.exists_orthogonal_cycleSystems_top`: every simple `(v, k; r)` Heffter
    space over `G` yields `r` mutually orthogonal `k`-cycle systems of `(⊤ : SimpleGraph G)`.
  - `HeffterSpace.IsSimple.existsMutuallyOrthogonalCycleSystems`: every simple `(v, k; r)`
    Heffter space yields `ExistsMutuallyOrthogonalCycleSystems k (2 * v + 1) r`.
  - `HeffterSpace.exists_isCycleSystem_top_zmodSeven`,
    `HeffterSpace.existsMutuallyOrthogonalCycleSystems_three_seven_one`: concrete Steiner triple
    system witness on `K_7` from `HeffterSpace.zmodSevenHeffterSpace`.

## Source correspondence

- Section 4 (`\section{Connections with orthogonal cycle systems}`), lines 593–602 of
  `main.tex` (`arXiv:2408.12412v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_12412

open SimpleGraph

/-! ### 1. `k`-Cycles, `k`-Cycle Systems, and Orthogonality on `SimpleGraph V` -/

section KCycleDefs
variable {V : Type*}

/-- A finite edge set `C : Finset (Sym2 V)` is a *`k`-cycle* of `G` if it is the edge set of a
closed simple cycle walk `w : G.Walk u u` of length `k`. -/
def IsKCycle (G : SimpleGraph V) (k : ℕ) (C : Finset (Sym2 V)) : Prop :=
  ∃ (u : V) (w : G.Walk u u), w.IsCycle ∧ w.length = k ∧ (C : Set (Sym2 V)) = w.edgeSet
lemma isKCycle_def (G : SimpleGraph V) (k : ℕ) (C : Finset (Sym2 V)) :
    IsKCycle G k C = ∃ (u : V) (w : G.Walk u u),
      w.IsCycle ∧ w.length = k ∧ (C : Set (Sym2 V)) = w.edgeSet := rfl
@[simp, grind =] lemma isKCycle_iff {G : SimpleGraph V} {k : ℕ} {C : Finset (Sym2 V)} :
    IsKCycle G k C ↔ ∃ (u : V) (w : G.Walk u u),
      w.IsCycle ∧ w.length = k ∧ (C : Set (Sym2 V)) = w.edgeSet := Iff.rfl

/-- Every `k`-cycle has length at least `3`. -/
theorem IsKCycle.three_le {G : SimpleGraph V} {k : ℕ} {C : Finset (Sym2 V)}
    (h : IsKCycle G k C) : 3 ≤ k := by
  obtain ⟨_, w, hcyc, rfl, _⟩ := h
  exact hcyc.three_le_length

/-- Every `k`-cycle has exactly `k` edges. -/
theorem IsKCycle.card_eq {G : SimpleGraph V} {k : ℕ} {C : Finset (Sym2 V)}
    (h : IsKCycle G k C) : C.card = k := by
  obtain ⟨_, w, hcyc, rfl, hset⟩ := h
  have hfin : (hcyc.isTrail.edgesFinset : Set (Sym2 V)) = (C : Set (Sym2 V)) := by
    rw [hset]; ext e; simp [Walk.IsTrail.edgesFinset, Walk.mem_edgeSet]
  rw [← Finset.coe_injective hfin]
  change (Multiset.ofList w.edges).card = w.length
  simp

/-- The edge finset of a `k`-cycle is contained in `G.edgeSet`. -/
theorem IsKCycle.subset_edgeSet {G : SimpleGraph V} {k : ℕ} {C : Finset (Sym2 V)}
    (h : IsKCycle G k C) : (C : Set (Sym2 V)) ⊆ G.edgeSet := by
  obtain ⟨_, w, _, _, hset⟩ := h
  exact hset ▸ w.edgeSet_subset_edgeSet

private lemma edgeSet_cycleGraph_cycle (m : ℕ) :
    (cycleGraph.cycle m).edgeSet = Set.range (fun i : Fin (m + 3) ↦ s(i, i + 1)) := by
  ext e
  induction e using Sym2.ind with | _ a b =>
  rw [Walk.mem_edgeSet, Walk.mk_mem_edges_iff_exists, cycleGraph.length_cycle]
  constructor
  · rintro ⟨t, ht, hst⟩
    have hadj : (cycleGraph (m + 3)).Adj ((cycleGraph.cycle m).getVert t)
        ((cycleGraph.cycle m).getVert (t + 1)) :=
      (cycleGraph.cycle m).adj_getVert_succ (by simpa [cycleGraph.length_cycle] using ht)
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h1 | h1
    · exact ⟨(cycleGraph.cycle m).getVert t, by dsimp; rw [← h1]; exact hst⟩
    · exact ⟨(cycleGraph.cycle m).getVert (t + 1), by dsimp; rw [← h1, Sym2.eq_swap]; exact hst⟩
  · rintro ⟨i, hi⟩
    by_cases hlt : i.1 + 1 < m + 3
    · refine ⟨m + 3 - (i.1 + 1), by omega, ?_⟩
      have hv1 : (cycleGraph.cycle m).getVert (m + 3 - (i.1 + 1)) = i + 1 := by
        rw [cycleGraph.getVert_cycle (by omega)]
        ext; simp only [Fin.val_add, Fin.val_one]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hlt]; omega
      have hv2 : (cycleGraph.cycle m).getVert (m + 3 - (i.1 + 1) + 1) = i := by
        rw [cycleGraph.getVert_cycle (by omega)]
        ext; simp only [Nat.mod_eq_of_lt (by omega : m + 3 - (m + 3 - (i.1 + 1) + 1) < m + 3)]
        omega
      rw [hv1, hv2, Sym2.eq_swap]; exact hi
    · have hi_last : i.1 + 1 = m + 3 := by omega
      refine ⟨0, by omega, ?_⟩
      have hv0 : (cycleGraph.cycle m).getVert 0 = i + 1 := by
        rw [Walk.getVert_zero]; ext; simp [Fin.val_add, hi_last]
      have hv1 : (cycleGraph.cycle m).getVert 1 = i := by
        rw [cycleGraph.getVert_cycle (by omega)]
        ext; simp only [Nat.mod_eq_of_lt (by omega : m + 3 - 1 < m + 3)]; omega
      rw [hv0, hv1, Sym2.eq_swap]; exact hi

/-- Cyclic vertex parametrization equivalence for `k`-cycles (`3 ≤ k`). -/
theorem isKCycle_iff_exists_fin_injective {G : SimpleGraph V} {k : ℕ} [NeZero k] (hk : 3 ≤ k)
    {C : Finset (Sym2 V)} :
    IsKCycle G k C ↔
      ∃ e : Fin k → V, Function.Injective e ∧ (∀ i : Fin k, G.Adj (e i) (e (i + 1))) ∧
        (C : Set (Sym2 V)) = Set.range (fun i : Fin k ↦ s(e i, e (i + 1))) := by
  constructor
  · rintro ⟨u, w, hcyc, hlen, hset⟩
    refine ⟨fun i ↦ w.getVert i.1, fun i j hij ↦ Fin.ext ?_, fun i ↦ ?_, ?_⟩
    · exact hcyc.getVert_injOn' (by rw [hlen]; exact Nat.le_sub_one_of_lt i.2)
        (by rw [hlen]; exact Nat.le_sub_one_of_lt j.2) hij
    · by_cases hlt : i.1 + 1 < k
      · have hval : (i + 1).1 = i.1 + 1 := by simp [Fin.val_add, Nat.mod_eq_of_lt hlt]
        dsimp only; rw [hval]; exact w.adj_getVert_succ (by omega)
      · have hlast : i.1 + 1 = k := by omega
        have hzero : i + 1 = 0 := Fin.ext (by simp [Fin.val_add, hlast])
        dsimp only; rw [hzero]; simp only [Fin.val_zero, Walk.getVert_zero]
        have hpen : w.getVert i.1 = w.penultimate := by
          simp [Walk.penultimate, hlen, show k - 1 = i.1 by omega]
        rw [hpen]; exact w.adj_penultimate hcyc.not_nil
    · rw [hset]
      ext x
      induction x using Sym2.ind with | _ a b =>
      rw [Walk.mem_edgeSet, Walk.mk_mem_edges_iff_exists, Set.mem_range]
      constructor
      · rintro ⟨t, ht, hst⟩
        refine ⟨⟨t, hlen ▸ ht⟩, ?_⟩
        by_cases hlt : t + 1 < k
        · have hval : ((⟨t, hlen ▸ ht⟩ : Fin k) + 1).1 = t + 1 := by
            simp [Fin.val_add, Nat.mod_eq_of_lt hlt]
          dsimp only; rw [hval]; exact hst
        · have hlast : t + 1 = k := by omega
          have hzero : (⟨t, hlen ▸ ht⟩ : Fin k) + 1 = 0 :=
            Fin.ext (by simp [Fin.val_add, hlast])
          have hgt : w.getVert (t + 1) = w.getVert 0 := by
            rw [Walk.getVert_zero, show t + 1 = w.length by omega, Walk.getVert_length]
          dsimp only; rw [hzero, Fin.val_zero, ← hgt]; exact hst
      · rintro ⟨i, hi⟩
        refine ⟨i.1, hlen ▸ i.2, ?_⟩
        by_cases hlt : i.1 + 1 < k
        · have hval : (i + 1).1 = i.1 + 1 := by simp [Fin.val_add, Nat.mod_eq_of_lt hlt]
          dsimp only at hi; rwa [← hval]
        · have hlast : i.1 + 1 = k := by omega
          have hzero : i + 1 = 0 := Fin.ext (by simp [Fin.val_add, hlast])
          have hgt : w.getVert (i.1 + 1) = w.getVert 0 := by
            rw [Walk.getVert_zero, show i.1 + 1 = w.length by omega, Walk.getVert_length]
          dsimp only at hi; rw [hgt, ← @Fin.val_zero k, ← hzero]; exact hi
  · rintro ⟨e, he, hadj, hC⟩
    have hcast : k - 3 + 3 = k := by omega
    let e' : Fin (k - 3 + 3) → V := fun i ↦ e (i.cast hcast)
    have he' : Function.Injective e' := he.comp (Fin.cast_injective hcast)
    have hcast_succ : ∀ i : Fin (k - 3 + 3), (i + 1).cast hcast = i.cast hcast + 1 := fun i ↦ by
      ext; simp [Fin.val_add, hcast]
    have hadj' : ∀ i : Fin (k - 3 + 3), G.Adj (e' i) (e' (i + 1)) := fun i ↦ by
      dsimp [e']; rw [hcast_succ]; exact hadj (i.cast hcast)
    let f : cycleGraph (k - 3 + 3) →g G :=
      { toFun := e'
        map_rel' := fun hij ↦ by
          rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hij with rfl | rfl
          · exact hadj' _
          · exact (hadj' _).symm }
    refine ⟨e' 0, (cycleGraph.cycle (k - 3)).map f, cycleGraph.isCycle_cycle.map he', ?_, ?_⟩
    · simp [cycleGraph.length_cycle, hcast]
    · rw [hC, Walk.edgeSet_map, edgeSet_cycleGraph_cycle]
      ext x
      simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i.cast hcast.symm, by simp [e', f, hcast_succ]⟩
      · rintro ⟨i, rfl⟩
        exact ⟨i.cast hcast, by simp [e', f, hcast_succ]⟩

/-- Every `k`-cycle in `G` embeds `cycleGraph k` as a subgraph copy (`cycleGraph k ⊑ G`, i.e.,
`Nonempty (SimpleGraph.Copy (SimpleGraph.cycleGraph k) G)`). -/
theorem IsKCycle.isContained_cycleGraph {G : SimpleGraph V} {k : ℕ} {C : Finset (Sym2 V)}
    (h : IsKCycle G k C) : SimpleGraph.cycleGraph k ⊑ G := by
  have hk : 2 < k := by have := h.three_le; omega
  obtain ⟨u, w, hcyc, hlen, _⟩ := h
  exact (SimpleGraph.cycleGraph_isContained_iff hk).mpr ⟨u, w, hcyc, hlen⟩

/-- Every `k`-cycle `C` embeds `cycleGraph k` as an induced subgraph into `fromEdgeSet C`. -/
theorem IsKCycle.nonempty_cycleGraph_embedding_fromEdgeSet {G : SimpleGraph V} {k : ℕ}
    {C : Finset (Sym2 V)} (h : IsKCycle G k C) :
    Nonempty (SimpleGraph.cycleGraph k ↪g SimpleGraph.fromEdgeSet (C : Set (Sym2 V))) := by
  have hk := h.three_le
  have : NeZero k := ⟨by omega⟩
  obtain ⟨e, he, _, hC⟩ := (isKCycle_iff_exists_fin_injective hk).mp h
  refine ⟨⟨⟨e, he⟩, ?_⟩⟩
  intro i j
  simp only [SimpleGraph.fromEdgeSet_adj, hC, Set.mem_range, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨m, hm⟩, _⟩
    have hm' : (m = i ∧ m + 1 = j) ∨ (m = j ∧ m + 1 = i) := by
      rcases Sym2.eq_iff.mp hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨he h1, he h2⟩
      · exact Or.inr ⟨he h1, he h2⟩
    rcases hm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact TauCeti.cycleGraph_adj_add_one hk m
    · exact (TauCeti.cycleGraph_adj_add_one hk m).symm
  · intro hij
    refine ⟨?_, he.ne hij.ne⟩
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hij with rfl | rfl
    · exact ⟨i, rfl⟩
    · exact ⟨j, Sym2.eq_swap⟩

/-- Every `3`-cycle in `G` induces a graph embedding `cycleGraph 3 ↪g G`. -/
theorem IsKCycle.nonempty_cycleGraph_embedding_of_three {G : SimpleGraph V} {C : Finset (Sym2 V)}
    (h : IsKCycle G 3 C) : Nonempty (SimpleGraph.cycleGraph 3 ↪g G) := by
  obtain ⟨e, he, hadj, _⟩ := (isKCycle_iff_exists_fin_injective (by omega : 3 ≤ 3)).mp h
  refine ⟨⟨⟨e, he⟩, ?_⟩⟩
  intro i j
  constructor
  · intro hG
    have hij : i ≠ j := fun h' ↦ G.ne_of_adj hG (h' ▸ rfl)
    rw [cycleGraph_three_eq_top, top_adj]; exact hij
  · intro hij
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hij with rfl | rfl
    · exact hadj i
    · exact (hadj j).symm

end KCycleDefs

section CycleSystemAndOrthogonality
variable {V W : Type*}

/-- A *`k`-cycle system* of `G` is a finite collection `𝒞` of pairwise edge-disjoint `k`-cycles
partitioning `G.edgeSet`. -/
def IsCycleSystem (G : SimpleGraph V) (k : ℕ) (𝒞 : Finset (Finset (Sym2 V))) : Prop :=
  (∀ C ∈ 𝒞, IsKCycle G k C) ∧
    (𝒞 : Set (Finset (Sym2 V))).PairwiseDisjoint (fun C ↦ (C : Set (Sym2 V))) ∧
    (⋃ C ∈ (𝒞 : Set (Finset (Sym2 V))), (C : Set (Sym2 V))) = G.edgeSet
lemma isCycleSystem_def (G : SimpleGraph V) (k : ℕ) (𝒞 : Finset (Finset (Sym2 V))) :
    IsCycleSystem G k 𝒞 = ((∀ C ∈ 𝒞, IsKCycle G k C) ∧
      (𝒞 : Set (Finset (Sym2 V))).PairwiseDisjoint (fun C ↦ (C : Set (Sym2 V))) ∧
      (⋃ C ∈ (𝒞 : Set (Finset (Sym2 V))), (C : Set (Sym2 V))) = G.edgeSet) := rfl
@[simp, grind =] lemma isCycleSystem_iff {G : SimpleGraph V} {k : ℕ}
    {𝒞 : Finset (Finset (Sym2 V))} : IsCycleSystem G k 𝒞 ↔
      (∀ C ∈ 𝒞, IsKCycle G k C) ∧
      (𝒞 : Set (Finset (Sym2 V))).PairwiseDisjoint (fun C ↦ (C : Set (Sym2 V))) ∧
      (⋃ C ∈ (𝒞 : Set (Finset (Sym2 V))), (C : Set (Sym2 V))) = G.edgeSet := Iff.rfl

/-- Every `k`-cycle system of `G` witnesses `G.HasCycleDecomposition`. -/
theorem IsCycleSystem.hasCycleDecomposition {G : SimpleGraph V} {k : ℕ}
    {𝒞 : Finset (Finset (Sym2 V))} (h𝒞 : IsCycleSystem G k 𝒞) : G.HasCycleDecomposition := by
  classical
  let e : Fin 𝒞.card ≃ ↥𝒞 := (Fintype.equivFinOfCardEq (Fintype.card_coe 𝒞)).symm
  have hw : ∀ i : Fin 𝒞.card, ∃ (u : V) (w : G.Walk u u),
      w.IsCycle ∧ ((e i).1 : Set (Sym2 V)) = w.edgeSet := fun i ↦ by
    obtain ⟨u, w, hcyc, _, hset⟩ := h𝒞.1 (e i).1 (e i).2
    exact ⟨u, w, hcyc, hset⟩
  refine (hasCycleDecomposition_iff).mpr ⟨𝒞.card, fun i ↦ (hw i).choose,
    fun i ↦ (hw i).choose_spec.choose, fun i ↦ (hw i).choose_spec.choose_spec.1,
    fun i j hij ↦ ?_, ?_⟩
  · dsimp only
    have hne : (e i).1 ≠ (e j).1 := fun heq ↦ hij (e.injective (Subtype.ext heq))
    rw [← (hw i).choose_spec.choose_spec.2, ← (hw j).choose_spec.choose_spec.2]
    exact h𝒞.2.1 (e i).2 (e j).2 hne
  · ext x
    simp only [Set.mem_iUnion]
    rw [← h𝒞.2.2]
    simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨(e i).1, (e i).2, ?_⟩
      change x ∈ ((e i).1 : Set (Sym2 V))
      rw [(hw i).choose_spec.choose_spec.2]
      exact hi
    · rintro ⟨C, hC, hxC⟩
      obtain ⟨i, hi⟩ := e.surjective ⟨C, hC⟩
      have hsub : C = (e i).1 := (congrArg Subtype.val hi).symm
      rw [hsub, ← Finset.mem_coe, (hw i).choose_spec.choose_spec.2] at hxC
      exact ⟨i, hxC⟩

/-- Two cycle systems `𝒞₁` and `𝒞₂` are *orthogonal* if no cycle of `𝒞₁` shares more than one edge
with any cycle of `𝒞₂`. -/
def OrthogonalCycleSystems (𝒞₁ 𝒞₂ : Finset (Finset (Sym2 V))) : Prop :=
  ∀ C₁ ∈ 𝒞₁, ∀ C₂ ∈ 𝒞₂, ((C₁ : Set (Sym2 V)) ∩ (C₂ : Set (Sym2 V))).Subsingleton
lemma orthogonalCycleSystems_def (𝒞₁ 𝒞₂ : Finset (Finset (Sym2 V))) :
    OrthogonalCycleSystems 𝒞₁ 𝒞₂ = ∀ C₁ ∈ 𝒞₁, ∀ C₂ ∈ 𝒞₂,
      ((C₁ : Set (Sym2 V)) ∩ (C₂ : Set (Sym2 V))).Subsingleton := rfl
@[simp, grind =] lemma orthogonalCycleSystems_iff {𝒞₁ 𝒞₂ : Finset (Finset (Sym2 V))} :
    OrthogonalCycleSystems 𝒞₁ 𝒞₂ ↔ ∀ C₁ ∈ 𝒞₁, ∀ C₂ ∈ 𝒞₂,
      ((C₁ : Set (Sym2 V)) ∩ (C₂ : Set (Sym2 V))).Subsingleton := Iff.rfl

/-- Symmetry of cycle-system orthogonality. -/
lemma OrthogonalCycleSystems.symm {𝒞₁ 𝒞₂ : Finset (Finset (Sym2 V))}
    (h : OrthogonalCycleSystems 𝒞₁ 𝒞₂) : OrthogonalCycleSystems 𝒞₂ 𝒞₁ :=
  fun C₂ h₂ C₁ h₁ ↦ by rw [Set.inter_comm]; exact h C₁ h₁ C₂ h₂

/-- Cardinality characterization of cycle-system orthogonality when `[DecidableEq V]`. -/
lemma orthogonalCycleSystems_iff_card_inter_le_one [DecidableEq V]
    {𝒞₁ 𝒞₂ : Finset (Finset (Sym2 V))} :
    OrthogonalCycleSystems 𝒞₁ 𝒞₂ ↔ ∀ C₁ ∈ 𝒞₁, ∀ C₂ ∈ 𝒞₂, (C₁ ∩ C₂).card ≤ 1 := by
  refine ⟨fun h C₁ h₁ C₂ h₂ ↦ ?_, fun h C₁ h₁ C₂ h₂ ↦ ?_⟩
  · exact Finset.card_le_one.mpr fun a ha b hb ↦
      h C₁ h₁ C₂ h₂ (Finset.mem_inter.mp ha) (Finset.mem_inter.mp hb)
  · intro a ha b hb
    exact Finset.card_le_one.mp (h C₁ h₁ C₂ h₂) a (Finset.mem_inter.mpr ha) b
      (Finset.mem_inter.mpr hb)

/-- No nonempty cycle system whose cycles have at least `2` edges is orthogonal to itself. -/
theorem not_orthogonalCycleSystems_self {𝒞 : Finset (Finset (Sym2 V))}
    (hne : 𝒞.Nonempty) (h2 : ∀ C ∈ 𝒞, 2 ≤ C.card) : ¬ OrthogonalCycleSystems 𝒞 𝒞 := by
  intro h
  obtain ⟨C, hC⟩ := hne
  obtain ⟨e₁, he₁, e₂, he₂, hne_e⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide) (h2 C hC))
  exact hne_e (h C hC C hC ⟨he₁, he₁⟩ ⟨he₂, he₂⟩)

/-- Existence of `m` mutually orthogonal `k`-cycle systems of the complete graph on `q` vertices. -/
def ExistsMutuallyOrthogonalCycleSystems (k q m : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (ℱ : Finset (Finset (Finset (Sym2 V)))),
    Fintype.card V = q ∧ m ≤ ℱ.card ∧
      (∀ 𝒞 ∈ ℱ, IsCycleSystem (⊤ : SimpleGraph V) k 𝒞) ∧
      (ℱ : Set (Finset (Finset (Sym2 V)))).Pairwise OrthogonalCycleSystems
lemma existsMutuallyOrthogonalCycleSystems_def (k q m : ℕ) :
    ExistsMutuallyOrthogonalCycleSystems k q m =
      ∃ (V : Type) (_ : Fintype V) (ℱ : Finset (Finset (Finset (Sym2 V)))),
        Fintype.card V = q ∧ m ≤ ℱ.card ∧
          (∀ 𝒞 ∈ ℱ, IsCycleSystem (⊤ : SimpleGraph V) k 𝒞) ∧
          (ℱ : Set (Finset (Finset (Sym2 V)))).Pairwise OrthogonalCycleSystems := rfl

/-- Construct `ExistsMutuallyOrthogonalCycleSystems k q m` directly from a `[Fintype V]` in
`Type`. -/
theorem existsMutuallyOrthogonalCycleSystems_of_fintype {V : Type} [Fintype V] {k q m : ℕ}
    (hcard : Fintype.card V = q) {ℱ : Finset (Finset (Finset (Sym2 V)))} (hm : m ≤ ℱ.card)
    (hsys : ∀ 𝒞 ∈ ℱ, IsCycleSystem (⊤ : SimpleGraph V) k 𝒞)
    (horth : (ℱ : Set (Finset (Finset (Sym2 V)))).Pairwise OrthogonalCycleSystems) :
    ExistsMutuallyOrthogonalCycleSystems k q m :=
  ⟨V, inferInstance, ℱ, hcard, hm, hsys, horth⟩

private noncomputable def mapCycle {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (C : Finset (Sym2 V)) : Finset (Sym2 W) :=
  C.map φ.toEquiv.toEmbedding.sym2Map

private lemma mem_mapCycle_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {C : Finset (Sym2 V)} {e : Sym2 W} :
    e ∈ mapCycle φ C ↔ e.map φ.symm ∈ C := by
  rw [mapCycle, Finset.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa [Function.Embedding.sym2Map_apply, Sym2.map_map] using hx
  · intro hx
    exact ⟨e.map φ.symm, hx, by simp [Function.Embedding.sym2Map_apply, Sym2.map_map]⟩

private lemma iso_isKCycle {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) {k : ℕ}
    {C : Finset (Sym2 V)} (h : IsKCycle G k C) : IsKCycle H k (mapCycle φ C) := by
  obtain ⟨u, w, hcyc, hlen, hset⟩ := h
  refine ⟨φ u, w.map φ.toHom, hcyc.map φ.injective, by simpa using hlen, ?_⟩
  ext e
  rw [Finset.mem_coe, mem_mapCycle_iff, ← Finset.mem_coe, hset, Walk.edgeSet_map]
  constructor
  · intro hx; exact ⟨e.map φ.symm, hx, by simp [Sym2.map_map]⟩
  · rintro ⟨x, hx, rfl⟩; simpa [Sym2.map_map] using hx

private lemma mapCycle_injective {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    Function.Injective (mapCycle φ) := by
  intro C₁ C₂ h
  ext x
  have hx : x.map φ ∈ mapCycle φ C₁ ↔ x.map φ ∈ mapCycle φ C₂ := by rw [h]
  simpa [mem_mapCycle_iff, Sym2.map_map] using hx

private noncomputable def mapCycleSystem {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (𝒞 : Finset (Finset (Sym2 V))) : Finset (Finset (Sym2 W)) :=
  𝒞.map ⟨mapCycle φ, mapCycle_injective φ⟩

private lemma mapCycleSystem_injective {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    Function.Injective (mapCycleSystem φ) := by
  intro 𝒞₁ 𝒞₂ h
  ext C
  have hC : mapCycle φ C ∈ mapCycleSystem φ 𝒞₁ ↔ mapCycle φ C ∈ mapCycleSystem φ 𝒞₂ := by rw [h]
  simpa [mapCycleSystem, Finset.mem_map, (mapCycle_injective φ).eq_iff] using hC

private lemma iso_isCycleSystem {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) {k : ℕ}
    {𝒞 : Finset (Finset (Sym2 V))} (h : IsCycleSystem G k 𝒞) :
    IsCycleSystem H k (mapCycleSystem φ 𝒞) := by
  refine ⟨?_, ?_, ?_⟩
  · intro C hC
    rw [mapCycleSystem, Finset.mem_map] at hC
    obtain ⟨C₀, hC₀, rfl⟩ := hC
    exact iso_isKCycle φ (h.1 C₀ hC₀)
  · intro C₁ h₁ C₂ h₂ hne
    rw [Finset.mem_coe, mapCycleSystem, Finset.mem_map] at h₁ h₂
    obtain ⟨C₁', h₁', rfl⟩ := h₁
    obtain ⟨C₂', h₂', rfl⟩ := h₂
    have hne' : C₁' ≠ C₂' := fun heq ↦ hne (congrArg _ heq)
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro e he₁ he₂
    change e ∈ mapCycle φ C₁' at he₁
    change e ∈ mapCycle φ C₂' at he₂
    rw [mem_mapCycle_iff] at he₁ he₂
    exact Set.disjoint_left.mp (h.2.1 h₁' h₂' hne') he₁ he₂
  · ext e
    simp only [Set.mem_iUnion, Finset.mem_coe, mapCycleSystem, Finset.mem_map, exists_prop]
    have hmem : e.map φ.symm ∈ G.edgeSet ↔ e ∈ H.edgeSet := by
      induction e using Sym2.ind with | _ a b =>
      simp [H.mem_edgeSet, G.mem_edgeSet, ← φ.symm.map_adj_iff]
    rw [← hmem, ← h.2.2]
    simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop]
    constructor
    · rintro ⟨_, ⟨C₀, hC₀, rfl⟩, he⟩
      exact ⟨C₀, hC₀, (mem_mapCycle_iff φ).mp he⟩
    · rintro ⟨C₀, hC₀, he⟩
      exact ⟨mapCycle φ C₀, ⟨C₀, hC₀, rfl⟩, (mem_mapCycle_iff φ).mpr he⟩

private lemma iso_orthogonalCycleSystems {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {𝒞₁ 𝒞₂ : Finset (Finset (Sym2 V))} (h : OrthogonalCycleSystems 𝒞₁ 𝒞₂) :
    OrthogonalCycleSystems (mapCycleSystem φ 𝒞₁) (mapCycleSystem φ 𝒞₂) := by
  intro C₁ h₁ C₂ h₂ e₁ he₁ e₂ he₂
  rw [mapCycleSystem, Finset.mem_map] at h₁ h₂
  obtain ⟨C₁', h₁', rfl⟩ := h₁
  obtain ⟨C₂', h₂', rfl⟩ := h₂
  have he₁' : e₁.map φ.symm ∈ (C₁' : Set (Sym2 V)) ∩ (C₂' : Set (Sym2 V)) :=
    ⟨(mem_mapCycle_iff φ).mp he₁.1, (mem_mapCycle_iff φ).mp he₁.2⟩
  have he₂' : e₂.map φ.symm ∈ (C₁' : Set (Sym2 V)) ∩ (C₂' : Set (Sym2 V)) :=
    ⟨(mem_mapCycle_iff φ).mp he₂.1, (mem_mapCycle_iff φ).mp he₂.2⟩
  have hsub := h C₁' h₁' C₂' h₂' he₁' he₂'
  have hinj : Function.Injective (Sym2.map φ.symm) := Sym2.map.injective φ.symm.injective
  exact hinj hsub

/-- Construct `ExistsMutuallyOrthogonalCycleSystems k q m` from any finite vertex type `V : Type*`
(in an arbitrary universe) of cardinality `q`. -/
theorem existsMutuallyOrthogonalCycleSystems_of_finite {V : Type*} [Finite V] {k q m : ℕ}
    (hcard : Nat.card V = q) {ℱ : Finset (Finset (Finset (Sym2 V)))} (hm : m ≤ ℱ.card)
    (hsys : ∀ 𝒞 ∈ ℱ, IsCycleSystem (⊤ : SimpleGraph V) k 𝒞)
    (horth : (ℱ : Set (Finset (Finset (Sym2 V)))).Pairwise OrthogonalCycleSystems) :
    ExistsMutuallyOrthogonalCycleSystems k q m := by
  let e : V ≃ Fin q := Finite.equivFinOfCardEq hcard
  let φ : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph (Fin q)) :=
    { toEquiv := e, map_rel_iff' := by simp [top_adj] }
  refine existsMutuallyOrthogonalCycleSystems_of_fintype (V := Fin q) (Fintype.card_fin q)
    (ℱ := ℱ.map ⟨mapCycleSystem φ, mapCycleSystem_injective φ⟩) ?_ ?_ ?_
  · rw [Finset.card_map]; exact hm
  · intro 𝒞 h𝒞
    rw [Finset.mem_map] at h𝒞
    obtain ⟨𝒞₀, h𝒞₀, rfl⟩ := h𝒞
    exact iso_isCycleSystem φ (hsys 𝒞₀ h𝒞₀)
  · intro 𝒞₁ h₁ 𝒞₂ h₂ hne
    rw [Finset.mem_coe, Finset.mem_map] at h₁ h₂
    obtain ⟨𝒞₁', h₁', rfl⟩ := h₁
    obtain ⟨𝒞₂', h₂', rfl⟩ := h₂
    exact iso_orthogonalCycleSystems φ (horth h₁' h₂' fun heq ↦ hne (congrArg _ heq))

end CycleSystemAndOrthogonality

/-! ### 2. Buratti–Pasotti Construction: Simple Heffter Spaces to Orthogonal Cycle Systems -/

namespace HeffterSpace

section BurattiPasottiConstruction

open HalfSet IncidenceConfig SimpleGraph

section EdgeLengths
variable {G : Type*} [AddCommGroup G]

private noncomputable def pairLength (V : Finset G) (x y : G) : G := by
  classical exact if x - y ∈ V then x - y else y - x

private lemma pairLength_symm {V : Finset G} (hV : IsHalfSet V) {x y : G} (hxy : x ≠ y) :
    pairLength V x y = pairLength V y x := by
  classical
  simp only [pairLength]
  have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  rcases hV.existsUnique_mem_or_neg_mem hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h2' : y - x ∉ V := by simpa [neg_sub] using h2
    simp [h1, h2']
  · have h1' : y - x ∈ V := by simpa [neg_sub] using h1
    simp [h1', h2]

private noncomputable def edgeLength {V : Finset G} (hV : IsHalfSet V) (e : Sym2 G) : G :=
  e.lift ⟨fun x y ↦ by classical exact if x = y then 0 else pairLength V x y, fun x y ↦ by
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy, Ne.symm hxy, pairLength_symm hV hxy]⟩

private lemma edgeLength_mk {V : Finset G} (hV : IsHalfSet V) {x y : G} (hxy : x ≠ y) :
    edgeLength hV s(x, y) = by classical exact if x - y ∈ V then x - y else y - x := by
  classical
  simp [edgeLength, pairLength, hxy]

private lemma edgeLength_mem_of_ne {V : Finset G} (hV : IsHalfSet V) {x y : G} (hxy : x ≠ y) :
    edgeLength hV s(x, y) ∈ V := by
  classical
  rw [edgeLength_mk hV hxy]
  split_ifs with h
  · exact h
  · rcases hV.mem_or_neg_mem_of_ne_zero (sub_ne_zero.mpr hxy) with hx | hnx
    · exact absurd hx h
    · simpa [neg_sub] using hnx

private lemma edgeLength_eq_of_sub_mem {V : Finset G} (hV : IsHalfSet V) {x y : G}
    (hyx : y - x ∈ V) : edgeLength hV s(x, y) = y - x := by
  classical
  have hne : x ≠ y := fun h ↦ hV.zero_notMem (by simpa [h] using hyx)
  have hnot : x - y ∉ V := by
    have := hV.neg_notMem_of_mem hyx
    simpa [neg_sub] using this
  rw [edgeLength_mk hV hne, ite_eq_right]
  intro h; exact absurd h hnot

private lemma edgeLength_eq_of_mk_eq {V : Finset G} (hV : IsHalfSet V) {e : Sym2 G}
    {d : G} (hd : d ∈ V) (he : edgeLength hV e = d) :
    ∃ g : G, e = s(g, g + d) := by
  induction e using Sym2.ind with | _ x y =>
  have hxy : x ≠ y := by
    intro h; subst h
    have h0 : edgeLength hV s(x, x) = 0 := by simp [edgeLength]
    rw [h0] at he; exact hV.zero_notMem (he ▸ hd)
  classical
  rw [edgeLength_mk hV hxy] at he
  split_ifs at he with h
  · refine ⟨y, ?_⟩; rw [← he, add_sub_cancel, Sym2.eq_swap]
  · refine ⟨x, ?_⟩; rw [← he, add_sub_cancel]

private lemma mk_add_injective {V : Finset G} (hV : IsHalfSet V) {d : G} (hd : d ∈ V) :
    Function.Injective (fun g : G ↦ s(g, g + d)) := by
  intro g₁ g₂ heq
  rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact h1
  · have hsum : d + d = 0 := by
      have : g₁ + d = g₂ := h2
      rw [← this, add_assoc] at h1
      exact add_eq_left.mp h1.symm
    exact absurd hsum (hV.two_nsmul_ne_zero fun h0 ↦ hV.zero_notMem (h0 ▸ hd))

end EdgeLengths

section SimpleBlockCycles

private lemma partialSums_diff {G : Type*} [AddCommGroup G] {k : ℕ} [NeZero k]
    {B : Finset G} (hsum : ∑ x ∈ B, x = 0) {b : Fin k → G} (hb_inj : Function.Injective b)
    (hb_range : Set.range b = (B : Set G)) (j : Fin k) :
    (∑ i ∈ Finset.Iic (j + 1), b i) - (∑ i ∈ Finset.Iic j, b i) = b (j + 1) := by
  classical
  have hsum_fin : ∑ i : Fin k, b i = 0 := by
    have himg : Finset.univ.image b = B := by
      ext x; simp [← Finset.mem_coe, ← hb_range]
    rw [← himg, Finset.sum_image (fun x _ y _ h ↦ hb_inj h)] at hsum
    exact hsum
  by_cases hlt : j.1 + 1 < k
  · have hval : (j + 1).1 = j.1 + 1 := by simp [Fin.val_add, Nat.mod_eq_of_lt hlt]
    have hIic : Finset.Iic (j + 1) = insert (j + 1) (Finset.Iic j) := by
      ext i; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_iff_val_le_val, Fin.ext_iff]
      rw [hval]; omega
    have hnot : j + 1 ∉ Finset.Iic j := by
      simp only [Finset.mem_Iic, Fin.le_iff_val_le_val]; rw [hval]; omega
    rw [hIic, Finset.sum_insert hnot, add_sub_cancel_right]
  · have hlast : j.1 + 1 = k := by omega
    have hzero : j + 1 = 0 := Fin.ext (by simp [Fin.val_add, hlast])
    have hIic0 : Finset.Iic (0 : Fin k) = {0} := by
      ext i
      simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero]
      exact ⟨fun h ↦ Nat.eq_zero_of_le_zero (Fin.le_iff_val_le_val.mp h),
        fun h ↦ Fin.le_iff_val_le_val.mpr (by simp [h])⟩
    have hIicj : Finset.Iic j = Finset.univ := by
      ext i
      simp only [Finset.mem_Iic, Finset.mem_univ, iff_true]
      exact Fin.le_iff_val_le_val.mpr (by omega)
    rw [hzero, hIic0, Finset.sum_singleton, hIicj, hsum_fin, sub_zero]

private noncomputable def simpleBlockCycle {G : Type*} [AddCommGroup G] {k : ℕ} [NeZero k]
    (s : Fin k → G) (g : G) : Finset (Sym2 G) := by
  classical exact Finset.univ.image fun j : Fin k ↦ s(g + s j, g + s (j + 1))

private lemma mem_simpleBlockCycle_iff {G : Type*} [AddCommGroup G] {k : ℕ} [NeZero k]
    {s : Fin k → G} {g : G} {e : Sym2 G} :
    e ∈ simpleBlockCycle s g ↔ ∃ j : Fin k, s(g + s j, g + s (j + 1)) = e := by
  classical simp [simpleBlockCycle]

private lemma isKCycle_simpleBlockCycle {G : Type*} [AddCommGroup G] {k : ℕ} [NeZero k]
    (hk : 3 ≤ k) {s : Fin k → G} (hs_inj : Function.Injective s) (g : G) :
    IsKCycle (⊤ : SimpleGraph G) k (simpleBlockCycle s g) := by
  refine (isKCycle_iff_exists_fin_injective hk).mpr ?_
  refine ⟨fun j ↦ g + s j, fun i j hij ↦ hs_inj (add_left_cancel hij), fun i ↦ ?_, ?_⟩
  · rw [top_adj]
    intro heq
    have hsucc : i = i + 1 := hs_inj (add_left_cancel heq)
    have : (1 : Fin k) = 0 := by simpa using congrArg (· - i) hsucc.symm
    have h1 : (1 : Fin k).1 = 0 := congrArg Fin.val this
    simp [Nat.mod_eq_of_lt (by omega : 1 < k)] at h1
  · ext e; simp [mem_simpleBlockCycle_iff]

end SimpleBlockCycles

section MainTheorems
variable {G : Type*} [AddCommGroup G] {v k r : ℕ}

/-- **Buratti–Pasotti theorem**: every simple `(v, k; r)` Heffter space over `G` yields `r`
mutually orthogonal `k`-cycle systems of the complete graph `⊤ : SimpleGraph G`. -/
theorem IsSimple.exists_orthogonal_cycleSystems_top {H : HeffterSpace G v k r} (hS : H.IsSimple) :
    ∃ ℱ : Finset (Finset (Finset (Sym2 G))),
      ℱ.card = r ∧
      (∀ 𝒞 ∈ ℱ, IsCycleSystem (⊤ : SimpleGraph G) k 𝒞) ∧
      (ℱ : Set (Finset (Finset (Sym2 G)))).Pairwise OrthogonalCycleSystems := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨∅, rfl, fun _ h ↦ absurd h (Finset.notMem_empty _), by simp⟩
  have hk : 3 ≤ k := H.three_le_of_pos hr
  have : NeZero k := ⟨by omega⟩
  have : Finite G := H.isHalfSet.finite_group
  cases nonempty_fintype G
  have hS_spec : ∀ B ∈ H.blocks, ∃ b : Fin k → G, Function.Injective b ∧
      Set.range b = (B : Set G) ∧
      Function.Injective (fun j : Fin k ↦ ∑ i ∈ Finset.Iic j, b i) := fun B hB ↦
    (isSimpleBlock_iff_of_card_eq (H.card_block B hB)).mp (isSimple_iff.mp hS B hB)
  let bOf : ∀ B ∈ H.blocks, Fin k → G := fun B hB ↦ (hS_spec B hB).choose
  let sOf : ∀ B ∈ H.blocks, Fin k → G := fun B hB j ↦ ∑ i ∈ Finset.Iic j, bOf B hB i
  have hb_inj : ∀ B (hB : B ∈ H.blocks), Function.Injective (bOf B hB) :=
    fun B hB ↦ (hS_spec B hB).choose_spec.1
  have hb_range : ∀ B (hB : B ∈ H.blocks), Set.range (bOf B hB) = (B : Set G) :=
    fun B hB ↦ (hS_spec B hB).choose_spec.2.1
  have hs_inj : ∀ B (hB : B ∈ H.blocks), Function.Injective (sOf B hB) :=
    fun B hB ↦ (hS_spec B hB).choose_spec.2.2
  have hs_diff : ∀ B (hB : B ∈ H.blocks) (j : Fin k) (g : G),
      (g + sOf B hB (j + 1)) - (g + sOf B hB j) = bOf B hB (j + 1) := by
    intro B hB j g
    rw [add_sub_add_left_eq_sub]
    exact partialSums_diff (H.zero_sum B hB) (hb_inj B hB) (hb_range B hB) j
  have hlen_edge : ∀ B (hB : B ∈ H.blocks) (g : G) (j : Fin k),
      edgeLength H.isHalfSet s(g + sOf B hB j, g + sOf B hB (j + 1)) = bOf B hB (j + 1) := by
    intro B hB g j
    rw [← hs_diff B hB j g]
    apply edgeLength_eq_of_sub_mem H.isHalfSet
    rw [hs_diff B hB j g]
    exact (isPartialLinearSpace_iff.mp H.isPartialLinear).1 B hB
      (by rw [← hb_range B hB]; exact ⟨j + 1, rfl⟩)
  have hmem_len : ∀ B (hB : B ∈ H.blocks) (g : G) {e : Sym2 G},
      e ∈ simpleBlockCycle (sOf B hB) g → edgeLength H.isHalfSet e ∈ B := by
    intro B hB g e he
    obtain ⟨j, rfl⟩ := mem_simpleBlockCycle_iff.mp he
    rw [hlen_edge B hB g j, ← Finset.mem_coe, ← hb_range B hB]
    exact ⟨j + 1, rfl⟩
  let cycSystem : Finset (Finset G) → Finset (Finset (Sym2 G)) := fun P ↦
    (P.attach.product (Finset.univ : Finset G)).image fun x ↦
      if hB : x.1.1 ∈ H.blocks then simpleBlockCycle (sOf x.1.1 hB) x.2 else ∅
  have hmem_cycSystem : ∀ P ∈ H.resolution, ∀ C : Finset (Sym2 G),
      C ∈ cycSystem P ↔ ∃ B ∈ P, ∃ hB : B ∈ H.blocks, ∃ g : G,
        C = simpleBlockCycle (sOf B hB) g := by
    intro P hP C
    have hPsub : (P : Set (Finset G)) ⊆ (H.blocks : Set (Finset G)) :=
      ((isResolution_iff.mp H.isResolution).2.1 P hP).1 |> (isParallelClass_iff.mp ·) |>.1
    simp only [cycSystem, Finset.mem_image, Prod.exists, Subtype.exists]
    constructor
    · rintro ⟨B, hBP, g, -, hC⟩
      have hB : B ∈ H.blocks := hPsub hBP
      refine ⟨B, hBP, hB, g, ?_⟩
      rw [← hC]; simp [hB]
    · rintro ⟨B, hBP, hB, g, rfl⟩
      refine ⟨B, hBP, g, ⟨Finset.mem_product.mpr ⟨Finset.mem_attach P ⟨B, hBP⟩,
        Finset.mem_univ g⟩, ?_⟩⟩
      simp [hB]
  have hcycSys_is : ∀ P ∈ H.resolution, IsCycleSystem (⊤ : SimpleGraph G) k (cycSystem P) := by
    intro P hP
    have hpc := isParallelClass_iff.mp ((isResolution_iff.mp H.isResolution).2.1 P hP).1
    refine ⟨?_, ?_, ?_⟩
    · intro C hC
      obtain ⟨B, -, hB, g, rfl⟩ := (hmem_cycSystem P hP C).mp hC
      exact isKCycle_simpleBlockCycle hk (hs_inj B hB) g
    · intro C₁ h₁ C₂ h₂ hne
      obtain ⟨B₁, hB₁P, hB₁, g₁, rfl⟩ := (hmem_cycSystem P hP C₁).mp h₁
      obtain ⟨B₂, hB₂P, hB₂, g₂, rfl⟩ := (hmem_cycSystem P hP C₂).mp h₂
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      intro e he₁ he₂
      have hl₁ : edgeLength H.isHalfSet e ∈ B₁ := hmem_len B₁ hB₁ g₁ he₁
      have hl₂ : edgeLength H.isHalfSet e ∈ B₂ := hmem_len B₂ hB₂ g₂ he₂
      have hBeq : B₁ = B₂ := by
        by_contra hBne
        exact Set.disjoint_left.mp (hpc.2.2.1 hB₁P hB₂P hBne) hl₁ hl₂
      subst hBeq
      obtain ⟨j₁, rfl⟩ := mem_simpleBlockCycle_iff.mp he₁
      obtain ⟨j₂, hj₂⟩ := mem_simpleBlockCycle_iff.mp he₂
      have hj_eq : j₁ = j₂ := by
        have h1 : bOf B₁ hB₁ (j₁ + 1) = bOf B₁ hB₁ (j₂ + 1) := by
          rw [← hlen_edge B₁ hB₁ g₁ j₁, ← hlen_edge B₁ hB₁ g₂ j₂, hj₂]
        exact add_right_cancel (hb_inj B₁ hB₁ h1)
      subst hj_eq
      have hd_mem : bOf B₁ hB₁ (j₁ + 1) ∈ H.points :=
        (isPartialLinearSpace_iff.mp H.isPartialLinear).1 B₁ hB₁
          (by rw [← hb_range B₁ hB₁]; exact ⟨j₁ + 1, rfl⟩)
      have heq1 : s(g₁ + sOf B₁ hB₁ j₁, (g₁ + sOf B₁ hB₁ j₁) + bOf B₁ hB₁ (j₁ + 1)) =
          s(g₂ + sOf B₁ hB₁ j₁, (g₂ + sOf B₁ hB₁ j₁) + bOf B₁ hB₁ (j₁ + 1)) := by
        have ha1 : (g₁ + sOf B₁ hB₁ j₁) + bOf B₁ hB₁ (j₁ + 1) = g₁ + sOf B₁ hB₁ (j₁ + 1) := by
          rw [← hs_diff B₁ hB₁ j₁ g₁]; abel
        have ha2 : (g₂ + sOf B₁ hB₁ j₁) + bOf B₁ hB₁ (j₁ + 1) = g₂ + sOf B₁ hB₁ (j₁ + 1) := by
          rw [← hs_diff B₁ hB₁ j₁ g₂]; abel
        rw [ha1, ha2]; exact hj₂.symm
      have hg_eq : g₁ = g₂ := add_right_cancel (mk_add_injective H.isHalfSet hd_mem heq1)
      exact hne (by subst hg_eq; rfl)
    · ext e
      simp only [Set.mem_iUnion, Finset.mem_coe]
      constructor
      · rintro ⟨C, hC, heC⟩
        obtain ⟨B, -, hB, g, rfl⟩ := (hmem_cycSystem P hP C).mp hC
        exact (isKCycle_simpleBlockCycle hk (hs_inj B hB) g).subset_edgeSet heC
      · intro he
        induction e using Sym2.ind with | _ x y =>
        have hxy : x ≠ y := (⊤ : SimpleGraph G).ne_of_adj he
        have hd : edgeLength H.isHalfSet s(x, y) ∈ H.points := edgeLength_mem_of_ne H.isHalfSet hxy
        have hU : edgeLength H.isHalfSet s(x, y) ∈ ⋃ B ∈ (P : Set (Finset G)), (B : Set G) := by
          rw [hpc.2.2.2]; exact hd
        simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop] at hU
        obtain ⟨B, hBP, hdB⟩ := hU
        have hB : B ∈ H.blocks := hpc.1 hBP
        have hBm : edgeLength H.isHalfSet s(x, y) ∈ Set.range (bOf B hB) :=
          (hb_range B hB).symm ▸ hdB
        obtain ⟨m, hm⟩ := hBm
        let j : Fin k := m - 1
        have hj : bOf B hB (j + 1) = edgeLength H.isHalfSet s(x, y) := by
          dsimp [j]; rw [sub_add_cancel]; exact hm
        obtain ⟨g₀, hg₀⟩ := edgeLength_eq_of_mk_eq H.isHalfSet hd rfl
        let g : G := g₀ - sOf B hB j
        refine ⟨simpleBlockCycle (sOf B hB) g,
          (hmem_cycSystem P hP _).mpr ⟨B, hBP, hB, g, rfl⟩, ?_⟩
        rw [hg₀]
        refine mem_simpleBlockCycle_iff.mpr ⟨j, ?_⟩
        have h1 : g + sOf B hB j = g₀ := sub_add_cancel g₀ (sOf B hB j)
        have h2 : g + sOf B hB (j + 1) = g₀ + edgeLength H.isHalfSet s(x, y) := by
          have : g + sOf B hB (j + 1) = (g + sOf B hB j) + bOf B hB (j + 1) := by
            rw [← hs_diff B hB j g]; abel
          rw [this, h1, hj]
        rw [h1, h2]
  have horth_pairs : ∀ P₁ ∈ H.resolution, ∀ P₂ ∈ H.resolution, P₁ ≠ P₂ →
      OrthogonalCycleSystems (cycSystem P₁) (cycSystem P₂) := by
    intro P₁ hP₁ P₂ hP₂ hneP C₁ hC₁ C₂ hC₂ e₁ he₁ e₂ he₂
    obtain ⟨B₁, hB₁P, hB₁, g₁, rfl⟩ := (hmem_cycSystem P₁ hP₁ C₁).mp hC₁
    obtain ⟨B₂, hB₂P, hB₂, g₂, rfl⟩ := (hmem_cycSystem P₂ hP₂ C₂).mp hC₂
    by_contra hne_e
    have hl₁_1 : edgeLength H.isHalfSet e₁ ∈ B₁ := hmem_len B₁ hB₁ g₁ he₁.1
    have hl₁_2 : edgeLength H.isHalfSet e₁ ∈ B₂ := hmem_len B₂ hB₂ g₂ he₁.2
    have hl₂_1 : edgeLength H.isHalfSet e₂ ∈ B₁ := hmem_len B₁ hB₁ g₁ he₂.1
    have hl₂_2 : edgeLength H.isHalfSet e₂ ∈ B₂ := hmem_len B₂ hB₂ g₂ he₂.2
    have hl_ne : edgeLength H.isHalfSet e₁ ≠ edgeLength H.isHalfSet e₂ := by
      obtain ⟨j₁, rfl⟩ := mem_simpleBlockCycle_iff.mp he₁.1
      obtain ⟨j₂, rfl⟩ := mem_simpleBlockCycle_iff.mp he₂.1
      rw [hlen_edge B₁ hB₁ g₁ j₁, hlen_edge B₁ hB₁ g₁ j₂]
      intro hbeq
      have hj : j₁ = j₂ := add_right_cancel (hb_inj B₁ hB₁ hbeq)
      exact hne_e (hj ▸ rfl)
    have hBeq : B₁ = B₂ := H.isPartialLinear.eq_of_mem hl_ne hB₁ hB₂ hl₁_1 hl₂_1 hl₁_2 hl₂_2
    have hdisj : Disjoint (P₁ : Set (Finset G)) (P₂ : Set (Finset G)) :=
      (isResolution_iff.mp H.isResolution).2.2.1 hP₁ hP₂ hneP
    exact Set.disjoint_left.mp hdisj hB₁P (hBeq ▸ hB₂P)
  have hinj_sys : Set.InjOn cycSystem (H.resolution : Set (Finset (Finset G))) := by
    intro P₁ hP₁ P₂ hP₂ heq
    by_contra hneP
    have horth_self : OrthogonalCycleSystems (cycSystem P₁) (cycSystem P₁) := by
      simpa [heq] using horth_pairs P₁ hP₁ P₂ hP₂ hneP
    have hne_sys : (cycSystem P₁).Nonempty := by
      obtain ⟨B, hBP⟩ := ((isResolution_iff.mp H.isResolution).2.1 P₁ hP₁).2
      have hB : B ∈ H.blocks :=
        (isParallelClass_iff.mp ((isResolution_iff.mp H.isResolution).2.1 P₁ hP₁).1).1 hBP
      exact ⟨simpleBlockCycle (sOf B hB) 0, (hmem_cycSystem P₁ hP₁ _).mpr ⟨B, hBP, hB, 0, rfl⟩⟩
    have h2 : ∀ C ∈ cycSystem P₁, 2 ≤ C.card := fun C hC ↦
      le_trans (by omega) ((hcycSys_is P₁ hP₁).1 C hC).card_eq.ge
    exact not_orthogonalCycleSystems_self hne_sys h2 horth_self
  refine ⟨H.resolution.image cycSystem, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj_sys, (isResolution_iff.mp H.isResolution).1]
  · intro 𝒞 h𝒞
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp h𝒞
    exact hcycSys_is P hP
  · intro 𝒞₁ h₁ 𝒞₂ h₂ hne
    rw [Finset.mem_coe, Finset.mem_image] at h₁ h₂
    obtain ⟨P₁, hP₁, rfl⟩ := h₁
    obtain ⟨P₂, hP₂, rfl⟩ := h₂
    exact horth_pairs P₁ hP₁ P₂ hP₂ fun heq ↦ hne (congrArg cycSystem heq)

/-- Every simple `(v, k; r)` Heffter space determines `r` mutually orthogonal `k`-cycle systems
of `K_{2v+1}`. -/
theorem IsSimple.existsMutuallyOrthogonalCycleSystems {H : HeffterSpace G v k r}
    (hS : H.IsSimple) : ExistsMutuallyOrthogonalCycleSystems k (2 * v + 1) r := by
  have : Finite G := H.isHalfSet.finite_group
  obtain ⟨ℱ, hcard, hsys, horth⟩ := hS.exists_orthogonal_cycleSystems_top
  exact existsMutuallyOrthogonalCycleSystems_of_finite H.natCard_group
    (le_of_eq hcard.symm) hsys horth

end MainTheorems

end BurattiPasottiConstruction

/-! ### 3. Concrete Steiner Triple System Benchmark over `ZMod 7` -/

/-- The explicit simple `(3, 3; 1)` Heffter space over `ZMod 7` yields a `3`-cycle system
(Steiner triple system) of `K_7 = (⊤ : SimpleGraph (ZMod 7))`. -/
theorem exists_isCycleSystem_top_zmodSeven :
    ∃ 𝒞 : Finset (Finset (Sym2 (ZMod 7))),
      IsCycleSystem (⊤ : SimpleGraph (ZMod 7)) 3 𝒞 := by
  obtain ⟨ℱ, hcard, hsys, _⟩ := isSimple_zmodSevenHeffterSpace.exists_orthogonal_cycleSystems_top
  obtain ⟨𝒞, h𝒞⟩ := Finset.card_pos.mp (by omega : 0 < ℱ.card)
  exact ⟨𝒞, hsys 𝒞 h𝒞⟩

/-- The explicit simple `(3, 3; 1)` Heffter space over `ZMod 7` witnesses
`ExistsMutuallyOrthogonalCycleSystems 3 7 1`. -/
theorem existsMutuallyOrthogonalCycleSystems_three_seven_one :
    ExistsMutuallyOrthogonalCycleSystems 3 7 1 :=
  isSimple_zmodSevenHeffterSpace.existsMutuallyOrthogonalCycleSystems

end HeffterSpace

end Papers.arxiv_2408_12412

end
