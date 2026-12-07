module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Galindo, Jessica McDonald, "On
   graphs with chromatic number and maximum degree both equal to nine", arXiv:2408.12693 (v1),
   https://arxiv.org/abs/2408.12693v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_12693.ForbiddenSubstructures
public import Papers.arxiv_2408_12693.Partition233

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Shared Swap Sequences, Symmetry, and Low-Neighbor Forcing for `(2, 3, 3)`-Partitions

Shared structural infrastructure used across Sections 3 and 4 of Rachel Galindo and Jessica
McDonald, *"On graphs with chromatic number and maximum degree both equal to nine"*
(`arXiv:2408.12693`):

1. **Clique-part symmetry (`swapCliqueParts`)**: swapping parts `1` (`Y`) and `2` (`Z`) of a
   `(2, 3, 3)`-partition while preserving optimality, properness, and active components.
2. **Initial proper partition (`exists_proper_partition233_of_not_containsF`)**: Claim 1 of
   Section 3, showing that a `9`-vertex-critical graph with `Δ(G) = 9` and no `F` admits a
   proper `(2, 3, 3)`-partition.
3. **Canonical `R`-configurations and low-neighbor forcing**: extracting an `R`-configuration from
   any proper `(2, 3, 3)`-partition and deducing low-neighbor existence from forbidding `R₁`, `R₂`,
   `R₃`, `R₄`, `R₅`, `R₇`, `R₈`, `R₉`, and `R₁₀`.
4. **Finite swap traces (`SwapTrace`)**: non-repeating sequences of proper low-neighbor swaps,
   movement tracking (`MovedAt`), part-membership dynamics across steps, and cardinality-bounded
   termination (`exists_maximal_swapTrace`).

## Source correspondence

- Claim 1 (`main.tex:280`): `exists_proper_partition233_of_not_containsF`.
- Low-neighbor forcing for Algorithms 1–3 and Case 2 of Theorem 3 (`main.tex:160`):
  `exists_low_neighbor_of_not_containsR1`, `exists_low_clique_neighbor_of_not_containsR2`,
  `exists_low_cycle_neighbor_of_clique_low_of_not_containsR7`,
  `exists_low_cycle_neighbor_of_no_other_clique_low_of_not_containsR10`,
  `exists_low_other_clique_neighbor_of_clique_low_of_not_containsR5`,
  `exists_low_clique_neighbor_of_cycle_low_of_not_containsR3`,
  `exists_two_low_clique_neighbors_of_not_containsR4589`.

## Formalization notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2408_12693

/-! ### 1. Symmetry of Clique Parts `1` and `2` -/

section CliqueSymmetry

/-- Involution on `Fin 3` fixing `0` (the cycle part `X`) and swapping `1` (`Y`) with `2` (`Z`).
-/
@[expose] def swapIdx (i : Fin 3) : Fin 3 :=
  match i with
  | 0 => 0
  | 1 => 2
  | 2 => 1

@[simp]
theorem swapIdx_zero : swapIdx 0 = 0 := by decide

@[simp]
theorem swapIdx_one : swapIdx 1 = 2 := by decide

@[simp]
theorem swapIdx_two : swapIdx 2 = 1 := by decide

@[simp]
theorem swapIdx_involutive : Function.Involutive swapIdx := by
  intro i
  fin_cases i <;> decide

theorem swapIdx_injective : Function.Injective swapIdx :=
  swapIdx_involutive.injective

theorem swapIdx_surjective : Function.Surjective swapIdx :=
  swapIdx_involutive.surjective

@[simp]
theorem t233_swapIdx (i : Fin 3) : t233 (swapIdx i) = t233 i := by
  fin_cases i <;> decide

/-- Swap the two clique parts `P.part 1` and `P.part 2` of a `(2, 3, 3)`-partition `P`. -/
@[expose] def swapCliqueParts {V : Type*} {G : SimpleGraph V}
    (P : Partition233 G) : Partition233 G where
  special := P.special
  part := fun i ↦ P.part (swapIdx i)
  special_notMem := fun i ↦ P.special_notMem (swapIdx i)
  pairwise_disjoint := fun _ _ hij ↦
    P.pairwise_disjoint (fun h ↦ hij (swapIdx_injective h))
  iUnion_eq := (swapIdx_surjective.iUnion_comp P.part).trans P.iUnion_eq
  chromaticNumber_part := fun i ↦
    (P.chromaticNumber_part (swapIdx i)).trans (congrArg Nat.cast (t233_swapIdx i))

@[simp]
theorem swapCliqueParts_special {V : Type*} {G : SimpleGraph V} (P : Partition233 G) :
    (swapCliqueParts P).special = P.special := rfl

@[simp]
theorem swapCliqueParts_part {V : Type*} {G : SimpleGraph V} (P : Partition233 G) (i : Fin 3) :
    (swapCliqueParts P).part i = P.part (swapIdx i) := rfl

@[simp]
theorem swapCliqueParts_involutive {V : Type*} {G : SimpleGraph V} (P : Partition233 G) :
    swapCliqueParts (swapCliqueParts P) = P := by
  ext1
  · rfl
  · funext i
    dsimp [swapCliqueParts]
    rw [swapIdx_involutive]

@[simp]
theorem swapCliqueParts_partCompSet {V : Type*} {G : SimpleGraph V}
    (P : Partition233 G) (i : Fin 3) :
    (swapCliqueParts P).partCompSet i = P.partCompSet (swapIdx i) := rfl

theorem swapCliqueParts_edgeWeight {V : Type*} {G : SimpleGraph V} (P : Partition233 G) :
    (swapCliqueParts P).edgeWeight = P.edgeWeight := by
  simp only [SimpleGraph.MozhanPartition.edgeWeight_def, swapCliqueParts_part]
  exact Equiv.sum_comp swapIdx_involutive.toPerm
    fun i ↦ (G.induce (P.part i)).edgeSet.ncard

@[simp]
theorem swapCliqueParts_isOptimal {V : Type*} {G : SimpleGraph V} (P : Partition233 G) :
    (swapCliqueParts P).IsOptimal ↔ P.IsOptimal := by
  simp only [SimpleGraph.MozhanPartition.isOptimal_iff, swapCliqueParts_edgeWeight]

@[simp]
theorem swapCliqueParts_isProper {V : Type*} {G : SimpleGraph V} (P : Partition233 G) :
    (swapCliqueParts P).IsProper ↔ P.IsProper := by
  simp only [SimpleGraph.MozhanPartition.isProper_iff, swapCliqueParts_isOptimal,
    swapCliqueParts_special]

end CliqueSymmetry

/-! ### 2. Proper Partition Existence (`Claim 1`) and Active-Component Helpers -/

section ProperExistence

private lemma exists_low_in_finset {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsVertexCritical 9) (hΔ : G.maxDegree = 9)
    (S : Finset V) (hnot : ¬ ∀ u ∈ S, G.degree u = G.maxDegree) :
    ∃ u ∈ S, G.IsLowVertex u := by
  push Not at hnot
  obtain ⟨u, huS, hne⟩ := hnot
  refine ⟨u, huS, (isLowVertex_iff_degree_eq_eight hG).mpr ?_⟩
  rcases degree_eq_eight_or_nine hG hΔ u with h8 | h9
  · exact h8
  · exact absurd (h9.trans hΔ.symm) hne

/-- Every finite `9`-vertex-critical simple graph `G` with `G.maxDegree = 9` and
`¬ ContainsF G` admits a proper `(2, 3, 3)`-partition. -/
theorem exists_proper_partition233_of_not_containsF {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsVertexCritical 9) (hΔ : G.maxDegree = 9)
    (hnotF : ¬ ContainsF G) :
    ∃ P : Partition233 G, P.IsProper := by
  obtain ⟨P, hopt⟩ := exists_optimal_partition233 hG
  by_cases hlow : G.IsLowVertex P.special
  · exact ⟨P, hopt, hlow⟩
  · have hdegv : G.degree P.special = G.maxDegree :=
      ((not_isLowVertex_iff_degree_eq_nine hG hΔ).mp hlow).trans hΔ.symm
    have hsum := sum_partDegree_partition233 P
    have hge0 := le_partDegree_partition233 hG P 0
    have hge1 := le_partDegree_partition233 hG P 1
    have hge2 := le_partDegree_partition233 hG P 2
    rw [t233_zero] at hge0
    rw [t233_one] at hge1
    rw [t233_two] at hge2
    have hdegv9 : G.degree P.special = 9 := hdegv.trans hΔ
    have hex_parts : ∃ j_cyc j_cl : Fin 3,
        j_cyc ≠ j_cl ∧ t233 j_cl = 3 ∧
        G.partDegree P.special (P.part j_cyc) = t233 j_cyc ∧
        G.partDegree P.special (P.part j_cl) = 3 := by
      by_cases h1 : G.partDegree P.special (P.part 1) = 3
      · by_cases h0 : G.partDegree P.special (P.part 0) = 2
        · exact ⟨0, 1, by decide, rfl, h0, h1⟩
        · have ht2 : t233 2 = 3 := rfl
          exact ⟨2, 1, by decide, rfl, by omega, h1⟩
      · have ht0 : t233 0 = 2 := rfl
        have ht2 : t233 2 = 3 := rfl
        exact ⟨0, 2, by decide, rfl, by omega, by omega⟩
    obtain ⟨j_cyc, j_cl, hj_ne, hj_cl3, hd_cyc, hd_cl⟩ := hex_parts
    obtain ⟨c₁, c₂, c₃, hnodup_c, _, _, hnbr_c, hcl_c⟩ :=
      partCompSet_clique_of_partDegree_eq_three hG P hopt j_cl hj_cl3 hd_cl
    have hc_mem : c₁ ∈ P.part j_cl ∧ c₂ ∈ P.part j_cl ∧ c₃ ∈ P.part j_cl := by
      have h1 : c₁ ∈ ({c₁, c₂, c₃} : Set V) := by simp
      have h2 : c₂ ∈ ({c₁, c₂, c₃} : Set V) := by simp
      have h3 : c₃ ∈ ({c₁, c₂, c₃} : Set V) := by simp
      rw [← hnbr_c] at h1 h2 h3
      exact ⟨h1.2, h2.2, h3.2⟩
    have hex_cyc : ∃ a₁ a₂ : V,
        a₁ ≠ a₂ ∧ a₁ ∈ P.part j_cyc ∧ a₂ ∈ P.part j_cyc ∧
        OnInducedOddCycle G a₁ P.special a₂ := by
      fin_cases j_cyc
      · obtain ⟨a₁, a₂, m, e, ha12, _, _, rfl, he1, rfl, _, hnbr_a⟩ :=
          partCompSet_oddCycle_of_partDegree_eq_two hG P hopt hd_cyc
        have ha1 : e 0 ∈ P.part 0 := (hnbr_a.symm.subset (by simp)).2
        have ha2 : e 2 ∈ P.part 0 := (hnbr_a.symm.subset (by simp)).2
        exact ⟨e 0, e 2, ha12, ha1, ha2, ⟨m, e, rfl, he1, rfl⟩⟩
      · obtain ⟨a₁, a₂, a₃, hnodup_a, _, _, hnbr_a, hcl_a⟩ :=
          partCompSet_clique_of_partDegree_eq_three hG P hopt 1 rfl hd_cyc
        have ha12 : a₁ ≠ a₂ := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, and_true] at hnodup_a
          exact hnodup_a.2.1.1
        have ha1 : a₁ ∈ P.part 1 := (hnbr_a.symm.subset (by simp)).2
        have ha2 : a₂ ∈ P.part 1 := (hnbr_a.symm.subset (by simp)).2
        have h1s : G.Adj a₁ P.special := hcl_a (by simp) (by simp) (P.ne_special_of_mem_part ha1)
        have hs2 : G.Adj P.special a₂ :=
          hcl_a (by simp) (by simp) (P.ne_special_of_mem_part ha2).symm
        have h12 : G.Adj a₁ a₂ := hcl_a (by simp) (by simp) ha12
        exact ⟨a₁, a₂, ha12, ha1, ha2, onInducedOddCycle_of_triangle h1s hs2 h12⟩
      · obtain ⟨a₁, a₂, a₃, hnodup_a, _, _, hnbr_a, hcl_a⟩ :=
          partCompSet_clique_of_partDegree_eq_three hG P hopt 2 rfl hd_cyc
        have ha12 : a₁ ≠ a₂ := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, and_true] at hnodup_a
          exact hnodup_a.2.1.1
        have ha1 : a₁ ∈ P.part 2 := (hnbr_a.symm.subset (by simp)).2
        have ha2 : a₂ ∈ P.part 2 := (hnbr_a.symm.subset (by simp)).2
        have h1s : G.Adj a₁ P.special := hcl_a (by simp) (by simp) (P.ne_special_of_mem_part ha1)
        have hs2 : G.Adj P.special a₂ :=
          hcl_a (by simp) (by simp) (P.ne_special_of_mem_part ha2).symm
        have h12 : G.Adj a₁ a₂ := hcl_a (by simp) (by simp) ha12
        exact ⟨a₁, a₂, ha12, ha1, ha2, onInducedOddCycle_of_triangle h1s hs2 h12⟩
    obtain ⟨a₁, a₂, ha12, ha1, ha2, hcyc⟩ := hex_cyc
    have hdisj := fun {x y : V} (hx : x ∈ P.part j_cyc) (hy : y ∈ P.part j_cl) ↦
      P.ne_of_mem_part_of_mem_part hj_ne hx hy
    have ha1v : a₁ ≠ P.special := P.ne_special_of_mem_part ha1
    have ha2v : a₂ ≠ P.special := P.ne_special_of_mem_part ha2
    classical
    have hnodupF : [a₁, a₂, P.special, c₁, c₂, c₃].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true] at hnodup_c ⊢
      have d1 := hdisj ha1 hc_mem.1
      have d2 := hdisj ha1 hc_mem.2.1
      have d3 := hdisj ha1 hc_mem.2.2
      have d4 := hdisj ha2 hc_mem.1
      have d5 := hdisj ha2 hc_mem.2.1
      have d6 := hdisj ha2 hc_mem.2.2
      tauto
    have hF : IsFConfig G a₁ a₂ P.special c₁ c₂ c₃ := ⟨hnodupF, hcyc, hcl_c⟩
    have hnot_all : ¬ ∀ u ∈ ({a₁, a₂, c₁, c₂, c₃} : Finset V), G.degree u = G.maxDegree := by
      intro hall
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hall
      exact hnotF ⟨a₁, a₂, P.special, c₁, c₂, c₃, hF,
        hall.1, hall.2.1, hdegv, hall.2.2.1, hall.2.2.2.1, hall.2.2.2.2⟩
    obtain ⟨w, hwS, hw_low⟩ := exists_low_in_finset hG hΔ {a₁, a₂, c₁, c₂, c₃} hnot_all
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwS
    have hd_cl' : G.partDegree P.special (P.part j_cl) = t233 j_cl := hd_cl.trans hj_cl3.symm
    rcases hwS with h | h | h | h | h <;> rw [h] at hw_low
    · have hw_mem : a₁ ∈ P.partCompSet j_cyc \ {P.special} :=
        mem_partCompSet_of_mem_part_adj P ha1 hcyc.adj_left.symm
      exact ⟨swap233 hG P hopt j_cyc hd_cyc hw_mem,
        swap233_isOptimal hG P hopt j_cyc hd_cyc hw_mem, hw_low⟩
    · have hw_mem : a₂ ∈ P.partCompSet j_cyc \ {P.special} :=
        mem_partCompSet_of_mem_part_adj P ha2 hcyc.adj_right
      exact ⟨swap233 hG P hopt j_cyc hd_cyc hw_mem,
        swap233_isOptimal hG P hopt j_cyc hd_cyc hw_mem, hw_low⟩
    · have hw_mem : c₁ ∈ P.partCompSet j_cl \ {P.special} :=
        mem_partCompSet_of_mem_part_adj P hc_mem.1
          (hcl_c (by simp) (by simp) (P.ne_special_of_mem_part hc_mem.1).symm)
      exact ⟨swap233 hG P hopt j_cl hd_cl' hw_mem,
        swap233_isOptimal hG P hopt j_cl hd_cl' hw_mem, hw_low⟩
    · have hw_mem : c₂ ∈ P.partCompSet j_cl \ {P.special} :=
        mem_partCompSet_of_mem_part_adj P hc_mem.2.1
          (hcl_c (by simp) (by simp) (P.ne_special_of_mem_part hc_mem.2.1).symm)
      exact ⟨swap233 hG P hopt j_cl hd_cl' hw_mem,
        swap233_isOptimal hG P hopt j_cl hd_cl' hw_mem, hw_low⟩
    · have hw_mem : c₃ ∈ P.partCompSet j_cl \ {P.special} :=
        mem_partCompSet_of_mem_part_adj P hc_mem.2.2
          (hcl_c (by simp) (by simp) (P.ne_special_of_mem_part hc_mem.2.2).symm)
      exact ⟨swap233 hG P hopt j_cl hd_cl' hw_mem,
        swap233_isOptimal hG P hopt j_cl hd_cl' hw_mem, hw_low⟩

/-- In a proper `(2, 3, 3)`-partition `P`, every vertex in a clique active component
`P.partCompSet j \ {P.special}` (`j ∈ {1, 2}`) lies in `P.part j` and is adjacent to `P.special`.
-/
theorem mem_part_and_adj_of_mem_clique_partCompSet {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexCritical 9) (P : Partition233 G) (hP : P.IsProper)
    {j : Fin 3} (hj : j = 1 ∨ j = 2) {w : V} (hw : w ∈ P.partCompSet j \ {P.special}) :
    w ∈ P.part j ∧ G.Adj P.special w := by
  have hj3 : t233 j = 3 := hj.elim (fun h ↦ h ▸ rfl) (fun h ↦ h ▸ rfl)
  obtain ⟨u₁, u₂, u₃, _, _, hS, hnbr, _⟩ := partCompSet_clique_of_isProper hG P hP j hj3
  rw [hS, ← hnbr] at hw
  exact ⟨hw.2, hw.1⟩

/-- In a proper `(2, 3, 3)`-partition `P` with `j ∈ {1, 2}`, membership in
`P.partCompSet j \ {P.special}` is equivalent to belonging to `P.part j` and being adjacent to
`P.special`. -/
theorem mem_clique_partCompSet_sdiff_iff {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexCritical 9) (P : Partition233 G) (hP : P.IsProper)
    {j : Fin 3} (hj : j = 1 ∨ j = 2) {w : V} :
    w ∈ P.partCompSet j \ {P.special} ↔ w ∈ P.part j ∧ G.Adj P.special w :=
  ⟨mem_part_and_adj_of_mem_clique_partCompSet hG P hP hj,
    fun ⟨hw, hadj⟩ ↦ mem_partCompSet_of_mem_part_adj P hw hadj⟩

end ProperExistence

/-! ### 3. Canonical `R`-Configurations and Low-Neighbor Forcing -/

section RForcing

private theorem IsRConfig.symm_cycle {V : Type*} {G : SimpleGraph V}
    {v1 v2 v3 v4 v5 v6 v7 v8 v9 : V}
    (h : IsRConfig G v1 v2 v3 v4 v5 v6 v7 v8 v9) :
    IsRConfig G v2 v1 v3 v4 v5 v6 v7 v8 v9 := by
  rcases h with ⟨hnodup, hcyc, hcl1, hcl2⟩
  refine ⟨?_, hcyc.symm, hcl1, hcl2⟩
  rw [List.nodup_cons] at hnodup ⊢
  rcases hnodup with ⟨h1, hnodup'⟩
  rw [List.nodup_cons] at hnodup' ⊢
  rcases hnodup' with ⟨h2, hrest⟩
  simp only [List.mem_cons, not_or] at h1 h2 ⊢
  exact ⟨⟨Ne.symm h1.1, h2⟩, h1.2, hrest⟩

private theorem IsRConfig.symm_cliques {V : Type*} {G : SimpleGraph V}
    {v1 v2 v3 v4 v5 v6 v7 v8 v9 : V}
    (h : IsRConfig G v1 v2 v3 v4 v5 v6 v7 v8 v9) :
    IsRConfig G v1 v2 v7 v8 v9 v6 v3 v4 v5 := by
  rcases h with ⟨hnodup, hcyc, hcl1, hcl2⟩
  refine ⟨?_, hcyc, hcl2, hcl1⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnodup ⊢
  tauto

private theorem IsRConfig.cycle_clique1 {V : Type*} {G : SimpleGraph V}
    {v1 v2 v3 v4 v5 v6 v7 v8 v9 : V}
    (h : IsRConfig G v1 v2 v3 v4 v5 v6 v7 v8 v9) :
    IsRConfig G v1 v2 v4 v5 v3 v6 v7 v8 v9 := by
  rcases h with ⟨hnodup, hcyc, hcl1, hcl2⟩
  have hcl1' : G.IsClique {v6, v4, v5, v3} :=
    hcl1.subset (fun x hx ↦ by rcases hx with rfl | rfl | rfl | rfl <;> simp)
  refine ⟨?_, hcyc, hcl1', hcl2⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnodup ⊢
  tauto

private theorem IsRConfig.cycle_clique2 {V : Type*} {G : SimpleGraph V}
    {v1 v2 v3 v4 v5 v6 v7 v8 v9 : V}
    (h : IsRConfig G v1 v2 v3 v4 v5 v6 v7 v8 v9) :
    IsRConfig G v1 v2 v3 v4 v5 v6 v8 v9 v7 :=
  h.symm_cliques.cycle_clique1.symm_cliques

/-- Every proper `(2, 3, 3)`-partition `P` induces a canonical `R`-configuration centered at
`v6 = P.special` with `(v1, v6, v2)` on `P.partCompSet 0`, `{v6, v3, v4, v5} = P.partCompSet 1`,
and `{v6, v7, v8, v9} = P.partCompSet 2`. -/
theorem isRConfig_of_proper233 {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexCritical 9) (P : Partition233 G) (hP : P.IsProper) :
    ∃ x₁ x₂ y₁ y₂ y₃ z₁ z₂ z₃ : V,
      IsRConfig G x₁ x₂ y₁ y₂ y₃ P.special z₁ z₂ z₃ ∧
      G.neighborSet P.special ∩ P.part 0 = {x₁, x₂} ∧
      G.neighborSet P.special ∩ P.part 1 = {y₁, y₂, y₃} ∧
      G.neighborSet P.special ∩ P.part 2 = {z₁, z₂, z₃} ∧
      P.partCompSet 1 = {P.special, y₁, y₂, y₃} ∧
      P.partCompSet 2 = {P.special, z₁, z₂, z₃} := by
  obtain ⟨x₁, x₂, m, e, hx12, hx1s, hx2s, rfl, he1, rfl, _, hnbr0⟩ :=
    partCompSet_oddCycle_of_isProper hG P hP
  obtain ⟨y₁, y₂, y₃, hnodup_y, hcomp1, _, hnbr1, hcl1⟩ :=
    partCompSet_clique_of_isProper hG P hP 1 rfl
  obtain ⟨z₁, z₂, z₃, hnodup_z, hcomp2, _, hnbr2, hcl2⟩ :=
    partCompSet_clique_of_isProper hG P hP 2 rfl
  have hx1_mem : e 0 ∈ P.part 0 := (hnbr0.symm.subset (by simp)).2
  have hx2_mem : e 2 ∈ P.part 0 := (hnbr0.symm.subset (by simp)).2
  have hy1_mem : y₁ ∈ P.part 1 := (hnbr1.symm.subset (by simp)).2
  have hy2_mem : y₂ ∈ P.part 1 := (hnbr1.symm.subset (by simp)).2
  have hy3_mem : y₃ ∈ P.part 1 := (hnbr1.symm.subset (by simp)).2
  have hz1_mem : z₁ ∈ P.part 2 := (hnbr2.symm.subset (by simp)).2
  have hz2_mem : z₂ ∈ P.part 2 := (hnbr2.symm.subset (by simp)).2
  have hz3_mem : z₃ ∈ P.part 2 := (hnbr2.symm.subset (by simp)).2
  have d01 : ∀ {a b}, a ∈ P.part 0 → b ∈ P.part 1 → a ≠ b :=
    P.ne_of_mem_part_of_mem_part (by decide)
  have d02 : ∀ {a b}, a ∈ P.part 0 → b ∈ P.part 2 → a ≠ b :=
    P.ne_of_mem_part_of_mem_part (by decide)
  have d12 : ∀ {a b}, a ∈ P.part 1 → b ∈ P.part 2 → a ≠ b :=
    P.ne_of_mem_part_of_mem_part (by decide)
  have hnodup : [e 0, e 2, y₁, y₂, y₃, P.special, z₁, z₂, z₃].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnodup_y hnodup_z ⊢
    have a01 := d01 hx1_mem hy1_mem; have a02 := d01 hx1_mem hy2_mem
    have a03 := d01 hx1_mem hy3_mem; have a04 := d01 hx2_mem hy1_mem
    have a05 := d01 hx2_mem hy2_mem; have a06 := d01 hx2_mem hy3_mem
    have b01 := d02 hx1_mem hz1_mem; have b02 := d02 hx1_mem hz2_mem
    have b03 := d02 hx1_mem hz3_mem; have b04 := d02 hx2_mem hz1_mem
    have b05 := d02 hx2_mem hz2_mem; have b06 := d02 hx2_mem hz3_mem
    have c01 := d12 hy1_mem hz1_mem; have c02 := d12 hy1_mem hz2_mem
    have c03 := d12 hy1_mem hz3_mem; have c04 := d12 hy2_mem hz1_mem
    have c05 := d12 hy2_mem hz2_mem; have c06 := d12 hy2_mem hz3_mem
    have c07 := d12 hy3_mem hz1_mem; have c08 := d12 hy3_mem hz2_mem
    have c09 := d12 hy3_mem hz3_mem
    tauto
  exact ⟨e 0, e 2, y₁, y₂, y₃, z₁, z₂, z₃,
    ⟨hnodup, ⟨m, e, rfl, he1, rfl⟩, hcl1, hcl2⟩, hnbr0, hnbr1, hnbr2, hcomp1, hcomp2⟩

private lemma degree_sub_one_of_isLowVertex {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsVertexCritical 9) (hΔ : G.maxDegree = 9)
    {u : V} (hu : G.IsLowVertex u) : G.degree u = G.maxDegree - 1 := by
  rw [hΔ]
  exact (isLowVertex_iff_degree_eq_eight hG).mp hu

private lemma forall_degree_eq_maxDegree_of_no_low {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsVertexCritical 9) (hΔ : G.maxDegree = 9)
    {u : V} {S : Set V} (hno : ∀ x ∈ S, G.Adj u x → ¬ G.IsLowVertex x) :
    ∀ x ∈ G.neighborSet u ∩ S, G.degree x = G.maxDegree := fun x ⟨hadj, hx⟩ ↦
  ((not_isLowVertex_iff_degree_eq_nine hG hΔ).mp (hno x hx hadj)).trans hΔ.symm

/-- Forbidding `R₁` ensures that `P.special` in a proper `(2, 3, 3)`-partition has at least one
low neighbor in some part `j : Fin 3`. -/
theorem exists_low_neighbor_of_not_containsR1 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsVertexCritical 9) (hΔ : G.maxDegree = 9)
    (hnotR1 : ¬ ContainsR1 G) (P : Partition233 G) (hP : P.IsProper) :
    ∃ j : Fin 3, ∃ w ∈ P.part j, G.Adj P.special w ∧ G.IsLowVertex w := by
  obtain ⟨x₁, x₂, y₁, y₂, y₃, z₁, z₂, z₃, hR, hnbr0, hnbr1, hnbr2, _, _⟩ :=
    isRConfig_of_proper233 hG P hP
  by_contra hall
  push Not at hall
  have hh : ∀ j : Fin 3, ∀ w ∈ G.neighborSet P.special ∩ P.part j, G.degree w = G.maxDegree :=
    fun j ↦ forall_degree_eq_maxDegree_of_no_low hG hΔ (hall j)
  have hdv := degree_sub_one_of_isLowVertex hG hΔ hP.isLowVertex
  exact hnotR1 ⟨x₁, x₂, y₁, y₂, y₃, P.special, z₁, z₂, z₃, hR,
    hh 0 x₁ (hnbr0.symm.subset (by simp)), hh 0 x₂ (hnbr0.symm.subset (by simp)),
    hh 1 y₁ (hnbr1.symm.subset (by simp)), hh 1 y₂ (hnbr1.symm.subset (by simp)),
    hh 1 y₃ (hnbr1.symm.subset (by simp)),
    hh 2 z₁ (hnbr2.symm.subset (by simp)), hh 2 z₂ (hnbr2.symm.subset (by simp)),
    hh 2 z₃ (hnbr2.symm.subset (by simp)), hdv⟩

/-- Forbidding `R₂` ensures that `P.special` in a proper `(2, 3, 3)`-partition has at least one
low neighbor in one of the clique parts `j ∈ {1, 2}`. -/
theorem exists_low_clique_neighbor_of_not_containsR2 {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsVertexCritical 9) (hΔ : G.maxDegree = 9)
    (hnotR2 : ¬ ContainsR2 G) (P : Partition233 G) (hP : P.IsProper) :
    ∃ j : Fin 3, (j = 1 ∨ j = 2) ∧ ∃ w ∈ P.part j, G.Adj P.special w ∧ G.IsLowVertex w := by
  obtain ⟨x₁, x₂, y₁, y₂, y₃, z₁, z₂, z₃, hR, _, hnbr1, hnbr2, _, _⟩ :=
    isRConfig_of_proper233 hG P hP
  by_contra hall
  push Not at hall
  have hh1 := forall_degree_eq_maxDegree_of_no_low hG hΔ (hall 1 (Or.inl rfl))
  have hh2 := forall_degree_eq_maxDegree_of_no_low hG hΔ (hall 2 (Or.inr rfl))
  have hdv := degree_sub_one_of_isLowVertex hG hΔ hP.isLowVertex
  exact hnotR2 ⟨x₁, x₂, y₁, y₂, y₃, P.special, z₁, z₂, z₃, hR,
    hh1 y₁ (hnbr1.symm.subset (by simp)), hh1 y₂ (hnbr1.symm.subset (by simp)),
    hh1 y₃ (hnbr1.symm.subset (by simp)),
    hh2 z₁ (hnbr2.symm.subset (by simp)), hh2 z₂ (hnbr2.symm.subset (by simp)),
    hh2 z₃ (hnbr2.symm.subset (by simp)), hdv⟩

/-- Forbidding `R₇` ensures that whenever `P.special` in a proper `(2, 3, 3)`-partition has a low
neighbor in one of the clique parts `j ∈ {1, 2}`, it also has a low neighbor in `P.part 0`. -/
theorem exists_low_cycle_neighbor_of_clique_low_of_not_containsR7 {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsVertexCritical 9) (hΔ : G.maxDegree = 9)
    (hnotR7 : ¬ ContainsR7 G) (P : Partition233 G) (hP : P.IsProper)
    (jcl : Fin 3) (hjcl : jcl = 1 ∨ jcl = 2)
    (wcl : V) (hwcl_part : wcl ∈ P.part jcl) (hwcl_adj : G.Adj P.special wcl)
    (hwcl_low : G.IsLowVertex wcl) :
    ∃ x ∈ P.part 0, G.Adj P.special x ∧ G.IsLowVertex x := by
  by_contra hno0
  push Not at hno0
  have hdv := degree_sub_one_of_isLowVertex hG hΔ hP.isLowVertex
  have hdwcl := degree_sub_one_of_isLowVertex hG hΔ hwcl_low
  have hh0 := forall_degree_eq_maxDegree_of_no_low hG hΔ hno0
  rcases hjcl with rfl | rfl
  · obtain ⟨x₁, x₂, y₁, y₂, y₃, z₁, z₂, z₃, hR, hnbr0, hnbr1, _, _, _⟩ :=
      isRConfig_of_proper233 hG P hP
    have hw_mem : wcl ∈ ({y₁, y₂, y₃} : Set V) := hnbr1 ▸ ⟨hwcl_adj, hwcl_part⟩
    rcases hw_mem with h | h | h <;> rw [h] at hdwcl
    · exact hnotR7 ⟨x₁, x₂, z₁, z₂, z₃, P.special, y₁, y₂, y₃, hR.symm_cliques,
        hh0 x₁ (hnbr0.symm.subset (by simp)), hh0 x₂ (hnbr0.symm.subset (by simp)), hdv, hdwcl⟩
    · exact hnotR7 ⟨x₁, x₂, z₁, z₂, z₃, P.special, y₂, y₃, y₁, hR.symm_cliques.cycle_clique2,
        hh0 x₁ (hnbr0.symm.subset (by simp)), hh0 x₂ (hnbr0.symm.subset (by simp)), hdv, hdwcl⟩
    · exact hnotR7 ⟨x₁, x₂, z₁, z₂, z₃, P.special, y₃, y₁, y₂,
        hR.symm_cliques.cycle_clique2.cycle_clique2,
        hh0 x₁ (hnbr0.symm.subset (by simp)), hh0 x₂ (hnbr0.symm.subset (by simp)), hdv, hdwcl⟩
  · obtain ⟨x₁, x₂, y₁, y₂, y₃, z₁, z₂, z₃, hR, hnbr0, _, hnbr2, _, _⟩ :=
      isRConfig_of_proper233 hG P hP
    have hw_mem : wcl ∈ ({z₁, z₂, z₃} : Set V) := hnbr2 ▸ ⟨hwcl_adj, hwcl_part⟩
    rcases hw_mem with h | h | h <;> rw [h] at hdwcl
    · exact hnotR7 ⟨x₁, x₂, y₁, y₂, y₃, P.special, z₁, z₂, z₃, hR,
        hh0 x₁ (hnbr0.symm.subset (by simp)), hh0 x₂ (hnbr0.symm.subset (by simp)), hdv, hdwcl⟩
    · exact hnotR7 ⟨x₁, x₂, y₁, y₂, y₃, P.special, z₂, z₃, z₁, hR.cycle_clique2,
        hh0 x₁ (hnbr0.symm.subset (by simp)), hh0 x₂ (hnbr0.symm.subset (by simp)), hdv, hdwcl⟩
    · exact hnotR7 ⟨x₁, x₂, y₁, y₂, y₃, P.special, z₃, z₁, z₂, hR.cycle_clique2.cycle_clique2,
        hh0 x₁ (hnbr0.symm.subset (by simp)), hh0 x₂ (hnbr0.symm.subset (by simp)), hdv, hdwcl⟩

/-- Forbidding `R₁₀` ensures that if `P.special` in a proper `(2, 3, 3)`-partition has a low
neighbor in clique part `jcl ∈ {1, 2}` and no low neighbor in the opposite clique part
`swapIdx jcl`, then `P.special` has a low neighbor in `P.part 0`. -/
theorem exists_low_cycle_neighbor_of_no_other_clique_low_of_not_containsR10 {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsVertexCritical 9)
    (hΔ : G.maxDegree = 9) (hnotR10 : ¬ ContainsR10 G) (P : Partition233 G) (hP : P.IsProper)
    (jcl : Fin 3) (hjcl : jcl = 1 ∨ jcl = 2)
    (wcl : V) (hwcl_part : wcl ∈ P.part jcl) (hwcl_adj : G.Adj P.special wcl)
    (hwcl_low : G.IsLowVertex wcl)
    (hno_other : ∀ w ∈ P.part (swapIdx jcl), G.Adj P.special w → ¬ G.IsLowVertex w) :
    ∃ x ∈ P.part 0, G.Adj P.special x ∧ G.IsLowVertex x := by
  by_contra hno0
  push Not at hno0
  have hdv := degree_sub_one_of_isLowVertex hG hΔ hP.isLowVertex
  have hdwcl := degree_sub_one_of_isLowVertex hG hΔ hwcl_low
  have hh0 := forall_degree_eq_maxDegree_of_no_low hG hΔ hno0
  rcases hjcl with rfl | rfl
  · obtain ⟨x₁, x₂, y₁, y₂, y₃, z₁, z₂, z₃, hR, hnbr0, hnbr1, hnbr2, _, _⟩ :=
      isRConfig_of_proper233 hG P hP
    have hh2 := forall_degree_eq_maxDegree_of_no_low hG hΔ hno_other
    have hw_mem : wcl ∈ ({y₁, y₂, y₃} : Set V) := hnbr1 ▸ ⟨hwcl_adj, hwcl_part⟩
    rcases hw_mem with h | h | h <;> rw [h] at hdwcl
    · exact hnotR10 ⟨x₁, x₂, z₁, z₂, z₃, P.special, y₁, y₂, y₃, hR.symm_cliques,
        hh0 x₁ (hnbr0.symm.subset (by simp)), hh0 x₂ (hnbr0.symm.subset (by simp)),
        hh2 z₁ (hnbr2.symm.subset (by simp)), hh2 z₂ (hnbr2.symm.subset (by simp)),
        hh2 z₃ (hnbr2.symm.subset (by simp)), hdv, hdwcl⟩
    · exact hnotR10 ⟨x₁, x₂, z₁, z₂, z₃, P.special, y₂, y₃, y₁, hR.symm_cliques.cycle_clique2,
        hh0 x₁ (hnbr0.symm.subset (by simp)), hh0 x₂ (hnbr0.symm.subset (by simp)),
        hh2 z₁ (hnbr2.symm.subset (by simp)), hh2 z₂ (hnbr2.symm.subset (by simp)),
        hh2 z₃ (hnbr2.symm.subset (by simp)), hdv, hdwcl⟩
    · exact hnotR10 ⟨x₁, x₂, z₁, z₂, z₃, P.special, y₃, y₁, y₂,
        hR.symm_cliques.cycle_clique2.cycle_clique2,
        hh0 x₁ (hnbr0.symm.subset (by simp)), hh0 x₂ (hnbr0.symm.subset (by simp)),
        hh2 z₁ (hnbr2.symm.subset (by simp)), hh2 z₂ (hnbr2.symm.subset (by simp)),
        hh2 z₃ (hnbr2.symm.subset (by simp)), hdv, hdwcl⟩
  · obtain ⟨x₁, x₂, y₁, y₂, y₃, z₁, z₂, z₃, hR, hnbr0, hnbr1, hnbr2, _, _⟩ :=
      isRConfig_of_proper233 hG P hP
    have hh1 := forall_degree_eq_maxDegree_of_no_low hG hΔ hno_other
    have hw_mem : wcl ∈ ({z₁, z₂, z₃} : Set V) := hnbr2 ▸ ⟨hwcl_adj, hwcl_part⟩
    rcases hw_mem with h | h | h <;> rw [h] at hdwcl
    · exact hnotR10 ⟨x₁, x₂, y₁, y₂, y₃, P.special, z₁, z₂, z₃, hR,
        hh0 x₁ (hnbr0.symm.subset (by simp)), hh0 x₂ (hnbr0.symm.subset (by simp)),
        hh1 y₁ (hnbr1.symm.subset (by simp)), hh1 y₂ (hnbr1.symm.subset (by simp)),
        hh1 y₃ (hnbr1.symm.subset (by simp)), hdv, hdwcl⟩
    · exact hnotR10 ⟨x₁, x₂, y₁, y₂, y₃, P.special, z₂, z₃, z₁, hR.cycle_clique2,
        hh0 x₁ (hnbr0.symm.subset (by simp)), hh0 x₂ (hnbr0.symm.subset (by simp)),
        hh1 y₁ (hnbr1.symm.subset (by simp)), hh1 y₂ (hnbr1.symm.subset (by simp)),
        hh1 y₃ (hnbr1.symm.subset (by simp)), hdv, hdwcl⟩
    · exact hnotR10 ⟨x₁, x₂, y₁, y₂, y₃, P.special, z₃, z₁, z₂, hR.cycle_clique2.cycle_clique2,
        hh0 x₁ (hnbr0.symm.subset (by simp)), hh0 x₂ (hnbr0.symm.subset (by simp)),
        hh1 y₁ (hnbr1.symm.subset (by simp)), hh1 y₂ (hnbr1.symm.subset (by simp)),
        hh1 y₃ (hnbr1.symm.subset (by simp)), hdv, hdwcl⟩

/-- Forbidding `R₅` ensures that whenever `P.special` in a proper `(2, 3, 3)`-partition has a low
neighbor in clique part `jcl ∈ {1, 2}`, it also has a low neighbor in the opposite clique part
`swapIdx jcl`. -/
theorem exists_low_other_clique_neighbor_of_clique_low_of_not_containsR5 {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsVertexCritical 9)
    (hΔ : G.maxDegree = 9) (hnotR5 : ¬ ContainsR5 G) (P : Partition233 G) (hP : P.IsProper)
    (jcl : Fin 3) (hjcl : jcl = 1 ∨ jcl = 2)
    (wcl : V) (hwcl_part : wcl ∈ P.part jcl) (hwcl_adj : G.Adj P.special wcl)
    (hwcl_low : G.IsLowVertex wcl) :
    ∃ z ∈ P.part (swapIdx jcl), G.Adj P.special z ∧ G.IsLowVertex z := by
  by_contra hno_other
  push Not at hno_other
  have hdv := degree_sub_one_of_isLowVertex hG hΔ hP.isLowVertex
  have hdwcl := degree_sub_one_of_isLowVertex hG hΔ hwcl_low
  rcases hjcl with rfl | rfl
  · obtain ⟨x₁, x₂, y₁, y₂, y₃, z₁, z₂, z₃, hR, _, hnbr1, hnbr2, _, _⟩ :=
      isRConfig_of_proper233 hG P hP
    have hh2 := forall_degree_eq_maxDegree_of_no_low hG hΔ hno_other
    have hw_mem : wcl ∈ ({y₁, y₂, y₃} : Set V) := hnbr1 ▸ ⟨hwcl_adj, hwcl_part⟩
    rcases hw_mem with h | h | h <;> rw [h] at hdwcl
    · exact hnotR5 ⟨x₁, x₂, z₁, z₂, z₃, P.special, y₁, y₂, y₃, hR.symm_cliques,
        hh2 z₁ (hnbr2.symm.subset (by simp)), hh2 z₂ (hnbr2.symm.subset (by simp)),
        hh2 z₃ (hnbr2.symm.subset (by simp)), hdv, hdwcl⟩
    · exact hnotR5 ⟨x₁, x₂, z₁, z₂, z₃, P.special, y₂, y₃, y₁, hR.symm_cliques.cycle_clique2,
        hh2 z₁ (hnbr2.symm.subset (by simp)), hh2 z₂ (hnbr2.symm.subset (by simp)),
        hh2 z₃ (hnbr2.symm.subset (by simp)), hdv, hdwcl⟩
    · exact hnotR5 ⟨x₁, x₂, z₁, z₂, z₃, P.special, y₃, y₁, y₂,
        hR.symm_cliques.cycle_clique2.cycle_clique2,
        hh2 z₁ (hnbr2.symm.subset (by simp)), hh2 z₂ (hnbr2.symm.subset (by simp)),
        hh2 z₃ (hnbr2.symm.subset (by simp)), hdv, hdwcl⟩
  · obtain ⟨x₁, x₂, y₁, y₂, y₃, z₁, z₂, z₃, hR, _, hnbr1, hnbr2, _, _⟩ :=
      isRConfig_of_proper233 hG P hP
    have hh1 := forall_degree_eq_maxDegree_of_no_low hG hΔ hno_other
    have hw_mem : wcl ∈ ({z₁, z₂, z₃} : Set V) := hnbr2 ▸ ⟨hwcl_adj, hwcl_part⟩
    rcases hw_mem with h | h | h <;> rw [h] at hdwcl
    · exact hnotR5 ⟨x₁, x₂, y₁, y₂, y₃, P.special, z₁, z₂, z₃, hR,
        hh1 y₁ (hnbr1.symm.subset (by simp)), hh1 y₂ (hnbr1.symm.subset (by simp)),
        hh1 y₃ (hnbr1.symm.subset (by simp)), hdv, hdwcl⟩
    · exact hnotR5 ⟨x₁, x₂, y₁, y₂, y₃, P.special, z₂, z₃, z₁, hR.cycle_clique2,
        hh1 y₁ (hnbr1.symm.subset (by simp)), hh1 y₂ (hnbr1.symm.subset (by simp)),
        hh1 y₃ (hnbr1.symm.subset (by simp)), hdv, hdwcl⟩
    · exact hnotR5 ⟨x₁, x₂, y₁, y₂, y₃, P.special, z₃, z₁, z₂, hR.cycle_clique2.cycle_clique2,
        hh1 y₁ (hnbr1.symm.subset (by simp)), hh1 y₂ (hnbr1.symm.subset (by simp)),
        hh1 y₃ (hnbr1.symm.subset (by simp)), hdv, hdwcl⟩

/-- Forbidding `R₃` ensures that whenever `P.special` in a proper `(2, 3, 3)`-partition has a low
neighbor in `P.part 0`, it also has a low neighbor in one of the clique parts `j ∈ {1, 2}`. -/
theorem exists_low_clique_neighbor_of_cycle_low_of_not_containsR3 {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsVertexCritical 9) (hΔ : G.maxDegree = 9)
    (hnotR3 : ¬ ContainsR3 G) (P : Partition233 G) (hP : P.IsProper)
    (x0 : V) (hx0_part : x0 ∈ P.part 0) (hx0_adj : G.Adj P.special x0)
    (hx0_low : G.IsLowVertex x0) :
    ∃ j : Fin 3, (j = 1 ∨ j = 2) ∧ ∃ w ∈ P.part j, G.Adj P.special w ∧ G.IsLowVertex w := by
  by_contra hno
  push Not at hno
  obtain ⟨x₁, x₂, y₁, y₂, y₃, z₁, z₂, z₃, hR, hnbr0, hnbr1, hnbr2, _, _⟩ :=
    isRConfig_of_proper233 hG P hP
  have hh1 : ∀ y ∈ G.neighborSet P.special ∩ P.part 1, G.degree y = G.maxDegree := by
    intro y ⟨hadj, hy_part⟩
    exact ((not_isLowVertex_iff_degree_eq_nine hG hΔ).mp
      (hno 1 (Or.inl rfl) y hy_part hadj)).trans hΔ.symm
  have hh2 : ∀ z ∈ G.neighborSet P.special ∩ P.part 2, G.degree z = G.maxDegree := by
    intro z ⟨hadj, hz_part⟩
    exact ((not_isLowVertex_iff_degree_eq_nine hG hΔ).mp
      (hno 2 (Or.inr rfl) z hz_part hadj)).trans hΔ.symm
  have hdv : G.degree P.special = G.maxDegree - 1 := by
    rw [hΔ]
    exact (isLowVertex_iff_degree_eq_eight hG).mp hP.isLowVertex
  have hdx0 : G.degree x0 = G.maxDegree - 1 := by
    rw [hΔ]
    exact (isLowVertex_iff_degree_eq_eight hG).mp hx0_low
  have hx_mem : x0 ∈ ({x₁, x₂} : Set V) := hnbr0 ▸ ⟨hx0_adj, hx0_part⟩
  rcases hx_mem with h | h <;> rw [h] at hdx0
  · exact hnotR3 ⟨x₁, x₂, y₁, y₂, y₃, P.special, z₁, z₂, z₃, hR,
      hh1 y₁ (hnbr1.symm.subset (by simp)), hh1 y₂ (hnbr1.symm.subset (by simp)),
      hh1 y₃ (hnbr1.symm.subset (by simp)), hh2 z₁ (hnbr2.symm.subset (by simp)),
      hh2 z₂ (hnbr2.symm.subset (by simp)), hh2 z₃ (hnbr2.symm.subset (by simp)), hdx0, hdv⟩
  · exact hnotR3 ⟨x₂, x₁, y₁, y₂, y₃, P.special, z₁, z₂, z₃, hR.symm_cycle,
      hh1 y₁ (hnbr1.symm.subset (by simp)), hh1 y₂ (hnbr1.symm.subset (by simp)),
      hh1 y₃ (hnbr1.symm.subset (by simp)), hh2 z₁ (hnbr2.symm.subset (by simp)),
      hh2 z₂ (hnbr2.symm.subset (by simp)), hh2 z₃ (hnbr2.symm.subset (by simp)), hdx0, hdv⟩

/-- In a proper `(2, 3, 3)`-partition `P` of a graph forbidding `R₄, R₅, R₈, R₉`, if `P.special`
has a low neighbor outside `P.part 1`, then `P.special` has at least two distinct low neighbors
in `P.part 1`. -/
theorem exists_two_low_clique_neighbors_of_not_containsR4589 {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsVertexCritical 9) (hΔ : G.maxDegree = 9)
    (hnotR4 : ¬ ContainsR4 G) (hnotR5 : ¬ ContainsR5 G)
    (hnotR8 : ¬ ContainsR8 G) (hnotR9 : ¬ ContainsR9 G)
    (P : Partition233 G) (hP : P.IsProper)
    (jout : Fin 3) (hjout : jout ≠ 1)
    (wout : V) (hwout_part : wout ∈ P.part jout) (hwout_adj : G.Adj P.special wout)
    (hwout_low : G.IsLowVertex wout) :
    ∃ a' b' : V, a' ≠ b' ∧ a' ∈ P.part 1 ∧ b' ∈ P.part 1 ∧
      G.Adj P.special a' ∧ G.Adj P.special b' ∧ G.IsLowVertex a' ∧ G.IsLowVertex b' := by
  obtain ⟨x₁, x₂, y₁, y₂, y₃, z₁, z₂, z₃, hR, hnbr0, hnbr1, hnbr2, _, _⟩ :=
    isRConfig_of_proper233 hG P hP
  have hy1_mem : y₁ ∈ P.part 1 := (hnbr1.symm.subset (by simp)).2
  have hy2_mem : y₂ ∈ P.part 1 := (hnbr1.symm.subset (by simp)).2
  have hy3_mem : y₃ ∈ P.part 1 := (hnbr1.symm.subset (by simp)).2
  have hy1_adj : G.Adj P.special y₁ := (hnbr1.symm.subset (by simp)).1
  have hy2_adj : G.Adj P.special y₂ := (hnbr1.symm.subset (by simp)).1
  have hy3_adj : G.Adj P.special y₃ := (hnbr1.symm.subset (by simp)).1
  have hnodup := hR.1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnodup
  rcases hnodup with ⟨_, _, ⟨hy12, hy13, _⟩, ⟨hy23, _⟩, _⟩
  by_cases h1 : G.IsLowVertex y₁ <;> by_cases h2 : G.IsLowVertex y₂ <;>
    by_cases h3 : G.IsLowVertex y₃
  · exact ⟨y₁, y₂, hy12, hy1_mem, hy2_mem, hy1_adj, hy2_adj, h1, h2⟩
  · exact ⟨y₁, y₂, hy12, hy1_mem, hy2_mem, hy1_adj, hy2_adj, h1, h2⟩
  · exact ⟨y₁, y₃, hy13, hy1_mem, hy3_mem, hy1_adj, hy3_adj, h1, h3⟩
  · have hd1 : G.degree y₁ = G.maxDegree - 1 := by
      rw [hΔ]; exact (isLowVertex_iff_degree_eq_eight hG).mp h1
    have hd2 : G.degree y₂ = G.maxDegree :=
      ((not_isLowVertex_iff_degree_eq_nine hG hΔ).mp h2).trans hΔ.symm
    have hd3 : G.degree y₃ = G.maxDegree :=
      ((not_isLowVertex_iff_degree_eq_nine hG hΔ).mp h3).trans hΔ.symm
    have hdv : G.degree P.special = G.maxDegree - 1 := by
      rw [hΔ]; exact (isLowVertex_iff_degree_eq_eight hG).mp hP.isLowVertex
    have hdw : G.degree wout = G.maxDegree - 1 := by
      rw [hΔ]; exact (isLowVertex_iff_degree_eq_eight hG).mp hwout_low
    fin_cases jout
    · have hx_mem : wout ∈ ({x₁, x₂} : Set V) := hnbr0 ▸ ⟨hwout_adj, hwout_part⟩
      rcases hx_mem with h | h <;> rw [h] at hdw
      · exact False.elim (hnotR8 ⟨x₁, x₂, y₂, y₃, y₁, P.special, z₁, z₂, z₃, hR.cycle_clique1,
          hd2, hd3, hdw, hd1, hdv⟩)
      · exact False.elim (hnotR8 ⟨x₂, x₁, y₂, y₃, y₁, P.special, z₁, z₂, z₃,
          hR.cycle_clique1.symm_cycle, hd2, hd3, hdw, hd1, hdv⟩)
    · exact absurd rfl hjout
    · have hz_mem : wout ∈ ({z₁, z₂, z₃} : Set V) := hnbr2 ▸ ⟨hwout_adj, hwout_part⟩
      rcases hz_mem with h | h | h <;> rw [h] at hdw
      · exact False.elim (hnotR9 ⟨x₁, x₂, y₂, y₃, y₁, P.special, z₁, z₂, z₃, hR.cycle_clique1,
          hd2, hd3, hd1, hdv, hdw⟩)
      · exact False.elim (hnotR9 ⟨x₁, x₂, y₂, y₃, y₁, P.special, z₂, z₃, z₁,
          hR.cycle_clique1.cycle_clique2, hd2, hd3, hd1, hdv, hdw⟩)
      · exact False.elim (hnotR9 ⟨x₁, x₂, y₂, y₃, y₁, P.special, z₃, z₁, z₂,
          hR.cycle_clique1.cycle_clique2.cycle_clique2, hd2, hd3, hd1, hdv, hdw⟩)
  · exact ⟨y₂, y₃, hy23, hy2_mem, hy3_mem, hy2_adj, hy3_adj, h2, h3⟩
  · have hd1 : G.degree y₁ = G.maxDegree :=
      ((not_isLowVertex_iff_degree_eq_nine hG hΔ).mp h1).trans hΔ.symm
    have hd2 : G.degree y₂ = G.maxDegree - 1 := by
      rw [hΔ]; exact (isLowVertex_iff_degree_eq_eight hG).mp h2
    have hd3 : G.degree y₃ = G.maxDegree :=
      ((not_isLowVertex_iff_degree_eq_nine hG hΔ).mp h3).trans hΔ.symm
    have hdv : G.degree P.special = G.maxDegree - 1 := by
      rw [hΔ]; exact (isLowVertex_iff_degree_eq_eight hG).mp hP.isLowVertex
    have hdw : G.degree wout = G.maxDegree - 1 := by
      rw [hΔ]; exact (isLowVertex_iff_degree_eq_eight hG).mp hwout_low
    fin_cases jout
    · have hx_mem : wout ∈ ({x₁, x₂} : Set V) := hnbr0 ▸ ⟨hwout_adj, hwout_part⟩
      rcases hx_mem with h | h <;> rw [h] at hdw
      · exact False.elim (hnotR8 ⟨x₁, x₂, y₃, y₁, y₂, P.special, z₁, z₂, z₃,
          hR.cycle_clique1.cycle_clique1, hd3, hd1, hdw, hd2, hdv⟩)
      · exact False.elim (hnotR8 ⟨x₂, x₁, y₃, y₁, y₂, P.special, z₁, z₂, z₃,
          hR.cycle_clique1.cycle_clique1.symm_cycle, hd3, hd1, hdw, hd2, hdv⟩)
    · exact absurd rfl hjout
    · have hz_mem : wout ∈ ({z₁, z₂, z₃} : Set V) := hnbr2 ▸ ⟨hwout_adj, hwout_part⟩
      rcases hz_mem with h | h | h <;> rw [h] at hdw
      · exact False.elim (hnotR9 ⟨x₁, x₂, y₃, y₁, y₂, P.special, z₁, z₂, z₃,
          hR.cycle_clique1.cycle_clique1, hd3, hd1, hd2, hdv, hdw⟩)
      · exact False.elim (hnotR9 ⟨x₁, x₂, y₃, y₁, y₂, P.special, z₂, z₃, z₁,
          hR.cycle_clique1.cycle_clique1.cycle_clique2, hd3, hd1, hd2, hdv, hdw⟩)
      · exact False.elim (hnotR9 ⟨x₁, x₂, y₃, y₁, y₂, P.special, z₃, z₁, z₂,
          hR.cycle_clique1.cycle_clique1.cycle_clique2.cycle_clique2, hd3, hd1, hd2, hdv, hdw⟩)
  · have hd1 : G.degree y₁ = G.maxDegree :=
      ((not_isLowVertex_iff_degree_eq_nine hG hΔ).mp h1).trans hΔ.symm
    have hd2 : G.degree y₂ = G.maxDegree :=
      ((not_isLowVertex_iff_degree_eq_nine hG hΔ).mp h2).trans hΔ.symm
    have hd3 : G.degree y₃ = G.maxDegree - 1 := by
      rw [hΔ]; exact (isLowVertex_iff_degree_eq_eight hG).mp h3
    have hdv : G.degree P.special = G.maxDegree - 1 := by
      rw [hΔ]; exact (isLowVertex_iff_degree_eq_eight hG).mp hP.isLowVertex
    have hdw : G.degree wout = G.maxDegree - 1 := by
      rw [hΔ]; exact (isLowVertex_iff_degree_eq_eight hG).mp hwout_low
    fin_cases jout
    · have hx_mem : wout ∈ ({x₁, x₂} : Set V) := hnbr0 ▸ ⟨hwout_adj, hwout_part⟩
      rcases hx_mem with h | h <;> rw [h] at hdw
      · exact False.elim (hnotR8 ⟨x₁, x₂, y₁, y₂, y₃, P.special, z₁, z₂, z₃, hR,
          hd1, hd2, hdw, hd3, hdv⟩)
      · exact False.elim (hnotR8 ⟨x₂, x₁, y₁, y₂, y₃, P.special, z₁, z₂, z₃, hR.symm_cycle,
          hd1, hd2, hdw, hd3, hdv⟩)
    · exact absurd rfl hjout
    · have hz_mem : wout ∈ ({z₁, z₂, z₃} : Set V) := hnbr2 ▸ ⟨hwout_adj, hwout_part⟩
      rcases hz_mem with h | h | h <;> rw [h] at hdw
      · exact False.elim (hnotR9 ⟨x₁, x₂, y₁, y₂, y₃, P.special, z₁, z₂, z₃, hR,
          hd1, hd2, hd3, hdv, hdw⟩)
      · exact False.elim (hnotR9 ⟨x₁, x₂, y₁, y₂, y₃, P.special, z₂, z₃, z₁, hR.cycle_clique2,
          hd1, hd2, hd3, hdv, hdw⟩)
      · exact False.elim (hnotR9 ⟨x₁, x₂, y₁, y₂, y₃, P.special, z₃, z₁, z₂,
          hR.cycle_clique2.cycle_clique2, hd1, hd2, hd3, hdv, hdw⟩)
  · have hd1 : G.degree y₁ = G.maxDegree :=
      ((not_isLowVertex_iff_degree_eq_nine hG hΔ).mp h1).trans hΔ.symm
    have hd2 : G.degree y₂ = G.maxDegree :=
      ((not_isLowVertex_iff_degree_eq_nine hG hΔ).mp h2).trans hΔ.symm
    have hd3 : G.degree y₃ = G.maxDegree :=
      ((not_isLowVertex_iff_degree_eq_nine hG hΔ).mp h3).trans hΔ.symm
    have hdv : G.degree P.special = G.maxDegree - 1 := by
      rw [hΔ]; exact (isLowVertex_iff_degree_eq_eight hG).mp hP.isLowVertex
    have hdw : G.degree wout = G.maxDegree - 1 := by
      rw [hΔ]; exact (isLowVertex_iff_degree_eq_eight hG).mp hwout_low
    fin_cases jout
    · have hx_mem : wout ∈ ({x₁, x₂} : Set V) := hnbr0 ▸ ⟨hwout_adj, hwout_part⟩
      rcases hx_mem with h | h <;> rw [h] at hdw
      · exact False.elim (hnotR4 ⟨x₁, x₂, y₁, y₂, y₃, P.special, z₁, z₂, z₃, hR,
          hd1, hd2, hd3, hdw, hdv⟩)
      · exact False.elim (hnotR4 ⟨x₂, x₁, y₁, y₂, y₃, P.special, z₁, z₂, z₃, hR.symm_cycle,
          hd1, hd2, hd3, hdw, hdv⟩)
    · exact absurd rfl hjout
    · have hz_mem : wout ∈ ({z₁, z₂, z₃} : Set V) := hnbr2 ▸ ⟨hwout_adj, hwout_part⟩
      rcases hz_mem with h | h | h <;> rw [h] at hdw
      · exact False.elim (hnotR5 ⟨x₁, x₂, y₁, y₂, y₃, P.special, z₁, z₂, z₃, hR,
          hd1, hd2, hd3, hdv, hdw⟩)
      · exact False.elim (hnotR5 ⟨x₁, x₂, y₁, y₂, y₃, P.special, z₂, z₃, z₁, hR.cycle_clique2,
          hd1, hd2, hd3, hdv, hdw⟩)
      · exact False.elim (hnotR5 ⟨x₁, x₂, y₁, y₂, y₃, P.special, z₃, z₁, z₂,
          hR.cycle_clique2.cycle_clique2, hd1, hd2, hd3, hdv, hdw⟩)

end RForcing

/-! ### 4. Finite Non-Repeating Swap Traces (`SwapTrace`) -/

section SwapTraces

/-- A finite non-repeating sequence of proper low-neighbor swaps starting from a proper
`(2, 3, 3)`-partition `partAt 0`. -/
structure SwapTrace {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsVertexCritical 9) where
  /-- Number of swaps performed. -/
  len : ℕ
  /-- Partition `P_{k+1}` after `k` swaps (`0 ≤ k ≤ len`). -/
  partAt : ℕ → Partition233 G
  /-- Every intermediate partition `P_{k+1}` (`0 ≤ k ≤ len`) is proper. -/
  properAt : ∀ k, k ≤ len → (partAt k).IsProper
  /-- Part index (`0 = X`, `1 = Y`, `2 = Z`) swapped into at step `s` (`0 ≤ s < len`). -/
  dirAt : ℕ → Fin 3
  /-- Target vertex swapped with `(partAt s).special` at step `s` (`0 ≤ s < len`). -/
  targetAt : ℕ → V
  /-- `targetAt s` lies in `(partAt s).part (dirAt s)`. -/
  targetPart : ∀ s, s < len → targetAt s ∈ (partAt s).part (dirAt s)
  /-- `targetAt s` is adjacent to `(partAt s).special`. -/
  targetAdj : ∀ s, s < len → G.Adj (partAt s).special (targetAt s)
  /-- `targetAt s` is a low vertex of `G`. -/
  targetLow : ∀ s, s < len → G.IsLowVertex (targetAt s)
  /-- Each step swaps `(partAt s).special` with `targetAt s` in part `dirAt s`. -/
  stepEq : ∀ s, (hs : s < len) →
    partAt (s + 1) = swap233 hG (partAt s) (properAt s hs.le).isOptimal (dirAt s)
      (partDegree_eq_of_isProper hG (partAt s) (properAt s hs.le) (dirAt s))
      (mem_partCompSet_of_mem_part_adj (partAt s) (targetPart s hs) (targetAdj s hs))
  /-- No target vertex ever equals the initial special vertex `(partAt 0).special`. -/
  fresh_ne_init : ∀ s, s < len → targetAt s ≠ (partAt 0).special
  /-- Target vertices at distinct steps are pairwise distinct. -/
  fresh_lt : ∀ r s, r < s → s < len → targetAt r ≠ targetAt s

namespace SwapTrace

variable {V : Type*} [Finite V] {G : SimpleGraph V} {hG : G.IsVertexCritical 9}

/-- Active-component membership of `targetAt s` at step `s`. -/
theorem targetMemComp (T : SwapTrace hG) {s : ℕ} (hs : s < T.len) :
    T.targetAt s ∈ (T.partAt s).partCompSet (T.dirAt s) \ {(T.partAt s).special} :=
  mem_partCompSet_of_mem_part_adj (T.partAt s) (T.targetPart s hs) (T.targetAdj s hs)

/-- After step `s`, the special vertex becomes `T.targetAt s`. -/
theorem special_succ (T : SwapTrace hG) {s : ℕ} (hs : s < T.len) :
    (T.partAt (s + 1)).special = T.targetAt s := by
  rw [T.stepEq s hs, swap233_special]

/-- Part `dirAt s` after step `s`. -/
theorem part_succ_self (T : SwapTrace hG) {s : ℕ} (hs : s < T.len) :
    (T.partAt (s + 1)).part (T.dirAt s) =
      insert (T.partAt s).special ((T.partAt s).part (T.dirAt s) \ {T.targetAt s}) := by
  rw [T.stepEq s hs, swap233_part_self]

/-- Parts other than `dirAt s` are unchanged by step `s`. -/
theorem part_succ_ne (T : SwapTrace hG) {s : ℕ} (hs : s < T.len) {j : Fin 3}
    (hj : j ≠ T.dirAt s) :
    (T.partAt (s + 1)).part j = (T.partAt s).part j := by
  rw [T.stepEq s hs, swap233_part_ne _ _ _ _ _ _ hj]

/-- Initial zero-step trace starting at a proper partition `P₀`. -/
@[expose] def init (hG : G.IsVertexCritical 9) (P₀ : Partition233 G) (hP₀ : P₀.IsProper) :
    SwapTrace hG where
  len := 0
  partAt := fun _ ↦ P₀
  properAt := fun _ _ ↦ hP₀
  dirAt := fun _ ↦ 0
  targetAt := fun _ ↦ P₀.special
  targetPart := fun _ hs ↦ absurd hs (Nat.not_lt_zero _)
  targetAdj := fun _ hs ↦ absurd hs (Nat.not_lt_zero _)
  targetLow := fun _ hs ↦ absurd hs (Nat.not_lt_zero _)
  stepEq := fun _ hs ↦ absurd hs (Nat.not_lt_zero _)
  fresh_ne_init := fun _ hs ↦ absurd hs (Nat.not_lt_zero _)
  fresh_lt := fun _ _ _ hs ↦ absurd hs (Nat.not_lt_zero _)

/-- Extend a `SwapTrace` by one additional swap into part `j` with low neighbor `w`. -/
@[expose] noncomputable def snoc (T : SwapTrace hG) (j : Fin 3) (w : V)
    (hw_part : w ∈ (T.partAt T.len).part j)
    (hw_adj : G.Adj (T.partAt T.len).special w)
    (hw_low : G.IsLowVertex w)
    (hne0 : w ≠ (T.partAt 0).special)
    (hner : ∀ r, r < T.len → T.targetAt r ≠ w) : SwapTrace hG :=
  let P_last := T.partAt T.len
  let hP_last := T.properAt T.len le_rfl
  let P_next := swap233 hG P_last hP_last.isOptimal j
    (partDegree_eq_of_isProper hG P_last hP_last j)
    (mem_partCompSet_of_mem_part_adj P_last hw_part hw_adj)
  { len := T.len + 1
    partAt := fun k ↦ if k ≤ T.len then T.partAt k else P_next
    properAt := fun k hk ↦ by
      by_cases hk' : k ≤ T.len
      · simp only [hk', ↓reduceIte]
        exact T.properAt k hk'
      · have hkeq : k = T.len + 1 := by omega
        subst hkeq
        have hnot : ¬ T.len + 1 ≤ T.len := by omega
        simp only [hnot, ↓reduceIte]
        exact swap233_isProper hG P_last hP_last j
          (mem_partCompSet_of_mem_part_adj P_last hw_part hw_adj) hw_low
    dirAt := fun s ↦ if s < T.len then T.dirAt s else j
    targetAt := fun s ↦ if s < T.len then T.targetAt s else w
    targetPart := fun s hs ↦ by
      by_cases hs' : s < T.len
      · simp only [hs', hs'.le, ↓reduceIte]
        exact T.targetPart s hs'
      · have hseq : s = T.len := by omega
        subst hseq
        simp only [lt_irrefl, ↓reduceIte, le_rfl]
        exact hw_part
    targetAdj := fun s hs ↦ by
      by_cases hs' : s < T.len
      · simp only [hs', hs'.le, ↓reduceIte]
        exact T.targetAdj s hs'
      · have hseq : s = T.len := by omega
        subst hseq
        simp only [lt_irrefl, ↓reduceIte, le_rfl]
        exact hw_adj
    targetLow := fun s hs ↦ by
      by_cases hs' : s < T.len
      · simp only [hs', ↓reduceIte]
        exact T.targetLow s hs'
      · have hseq : s = T.len := by omega
        subst hseq
        simp only [lt_irrefl, ↓reduceIte]
        exact hw_low
    stepEq := fun s hs ↦ by
      by_cases hs' : s < T.len
      · have hs1 : s + 1 ≤ T.len := hs'
        simp only [hs1, hs'.le, hs', ↓reduceIte]
        exact T.stepEq s hs'
      · have hseq : s = T.len := by omega
        subst hseq
        have hnot : ¬ T.len + 1 ≤ T.len := by omega
        simp only [hnot, le_rfl, lt_irrefl, ↓reduceIte]
        rfl
    fresh_ne_init := fun s hs ↦ by
      have h0 : (0 : ℕ) ≤ T.len := Nat.zero_le _
      simp only [h0, ↓reduceIte]
      by_cases hs' : s < T.len
      · simp only [hs', ↓reduceIte]
        exact T.fresh_ne_init s hs'
      · have hseq : s = T.len := by omega
        subst hseq
        simp only [lt_irrefl, ↓reduceIte]
        exact hne0
    fresh_lt := fun r s hrs hs ↦ by
      have hr' : r < T.len := by omega
      simp only [hr', ↓reduceIte]
      by_cases hs' : s < T.len
      · simp only [hs', ↓reduceIte]
        exact T.fresh_lt r s hrs hs'
      · have hseq : s = T.len := by omega
        subst hseq
        simp only [lt_irrefl, ↓reduceIte]
        exact hner r hr' }

/-- Vertex `u` has moved before partition `k` (`0 ≤ k ≤ T.len`), i.e., during swaps
`0, 1, ..., k - 1`. -/
@[expose] def MovedAt (T : SwapTrace hG) (k : ℕ) (u : V) : Prop :=
  0 < k ∧ (u = (T.partAt 0).special ∨ ∃ s, s < k ∧ T.targetAt s = u)

theorem movedAt_zero (T : SwapTrace hG) (u : V) : ¬ T.MovedAt 0 u := by
  rintro ⟨h0, _⟩
  omega

theorem movedAt_mono (T : SwapTrace hG) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {u : V}
    (h : T.MovedAt k₁ u) : T.MovedAt k₂ u := by
  rcases h with ⟨hk1, rfl | ⟨s, hs, rfl⟩⟩
  · exact ⟨by omega, Or.inl rfl⟩
  · exact ⟨by omega, Or.inr ⟨s, by omega, rfl⟩⟩

theorem not_movedAt_target (T : SwapTrace hG) {s : ℕ} (hs : s < T.len) :
    ¬ T.MovedAt s (T.targetAt s) := by
  rintro ⟨_, h0 | ⟨r, hr, heq⟩⟩
  · exact T.fresh_ne_init s hs h0
  · exact T.fresh_lt r s hr hs heq

theorem movedAt_target (T : SwapTrace hG) {s k : ℕ} (hsk : s < k) :
    T.MovedAt k (T.targetAt s) :=
  ⟨by omega, Or.inr ⟨s, hsk, rfl⟩⟩

theorem movedAt_special_of_pos (T : SwapTrace hG) {k : ℕ} (hk : 0 < k) (hklen : k ≤ T.len) :
    T.MovedAt k (T.partAt k).special := by
  obtain ⟨s, rfl⟩ : ∃ s, k = s + 1 := ⟨k - 1, by omega⟩
  rw [T.special_succ hklen]
  exact T.movedAt_target (Nat.lt_succ_self s)

theorem movedAt_init_special_of_pos (T : SwapTrace hG) {k : ℕ} (hk : 0 < k) :
    T.MovedAt k (T.partAt 0).special :=
  ⟨hk, Or.inl rfl⟩

/-- Distinct time indices `0 ≤ k₁, k₂ ≤ T.len` have distinct special vertices. -/
theorem special_inj (T : SwapTrace hG) {k₁ k₂ : ℕ} (h1 : k₁ ≤ T.len) (h2 : k₂ ≤ T.len)
    (heq : (T.partAt k₁).special = (T.partAt k₂).special) : k₁ = k₂ := by
  rcases eq_or_ne k₁ 0 with rfl | hk1 <;> rcases eq_or_ne k₂ 0 with rfl | hk2
  · rfl
  · obtain ⟨s, rfl⟩ : ∃ s, k₂ = s + 1 := ⟨k₂ - 1, by omega⟩
    rw [T.special_succ h2] at heq
    exact absurd heq.symm (T.fresh_ne_init s h2)
  · obtain ⟨s, rfl⟩ : ∃ s, k₁ = s + 1 := ⟨k₁ - 1, by omega⟩
    rw [T.special_succ h1] at heq
    exact absurd heq (T.fresh_ne_init s h1)
  · obtain ⟨s₁, rfl⟩ : ∃ s₁, k₁ = s₁ + 1 := ⟨k₁ - 1, by omega⟩
    obtain ⟨s₂, rfl⟩ : ∃ s₂, k₂ = s₂ + 1 := ⟨k₂ - 1, by omega⟩
    rw [T.special_succ h1, T.special_succ h2] at heq
    rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
    · exact absurd heq (T.fresh_lt s₁ s₂ hlt h2)
    · rfl
    · exact absurd heq.symm (T.fresh_lt s₂ s₁ hgt h1)

end SwapTrace

namespace SwapTrace

/-- In any finite graph, a `SwapTrace` has `T.len + 1 ≤ Fintype.card V`. -/
theorem card_le {V : Type*} [Fintype V] {G : SimpleGraph V} {hG : G.IsVertexCritical 9}
    (T : SwapTrace hG) : T.len + 1 ≤ Fintype.card V := by
  have hinj : Set.InjOn (fun k ↦ (T.partAt k).special) (Finset.range (T.len + 1) : Set ℕ) := by
    intro k₁ hk1 k₂ hk2 heq
    rw [Finset.mem_coe, Finset.mem_range] at hk1 hk2
    exact T.special_inj (by omega) (by omega) heq
  have hle := Finset.card_le_card_of_injOn (fun k ↦ (T.partAt k).special)
    (fun k _ ↦ Finset.mem_univ _) hinj
  simpa using hle

end SwapTrace

namespace SwapTrace

variable {V : Type*} [Finite V] {G : SimpleGraph V} {hG : G.IsVertexCritical 9}

/-- If `u` has not moved by step `k ≤ T.len`, then for every `r ≤ k` and `j : Fin 3`,
`u ∈ (T.partAt r).part j ↔ u ∈ (T.partAt 0).part j`. -/
theorem unmoved_mem_part_iff (T : SwapTrace hG) {k : ℕ} (hk : k ≤ T.len) {u : V}
    (hunm : ¬ T.MovedAt k u) :
    ∀ r ≤ k, ∀ j : Fin 3, u ∈ (T.partAt r).part j ↔ u ∈ (T.partAt 0).part j := by
  intro r hr j
  induction r with
  | zero => rfl
  | succ s ih =>
    have hs : s < T.len := by omega
    have hsp_ne : u ≠ (T.partAt s).special := by
      rcases eq_or_ne s 0 with rfl | hs0
      · intro h
        exact hunm ⟨by omega, Or.inl h⟩
      · obtain ⟨q, rfl⟩ : ∃ q, s = q + 1 := ⟨s - 1, by omega⟩
        rw [T.special_succ hs.le]
        intro h
        exact hunm ⟨by omega, Or.inr ⟨q, by omega, h.symm⟩⟩
    have htarg_ne : u ≠ T.targetAt s := fun h ↦
      hunm ⟨by omega, Or.inr ⟨s, by omega, h.symm⟩⟩
    by_cases hj : j = T.dirAt s
    · subst hj
      rw [T.part_succ_self hs]
      simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, hsp_ne, false_or,
        htarg_ne, not_false_eq_true, and_true]
      exact ih (by omega)
    · rw [T.part_succ_ne hs hj]
      exact ih (by omega)

/-- Any vertex `u` that has not moved by step `k ≤ T.len` lies in the exact same parts at step `k`
as at step `0`. -/
theorem unmoved_mem_part_iff_zero (T : SwapTrace hG) {k : ℕ} (hk : k ≤ T.len) {u : V}
    (hunm : ¬ T.MovedAt k u) (j : Fin 3) :
    u ∈ (T.partAt k).part j ↔ u ∈ (T.partAt 0).part j :=
  T.unmoved_mem_part_iff hk hunm k le_rfl j

/-- When `(T.partAt s).special` swaps into part `T.dirAt s` at step `s < T.len`, it remains in
part `T.dirAt s` for every later partition `k` with `s + 1 ≤ k ≤ T.len`. -/
theorem special_enters_part_and_stays (T : SwapTrace hG) {s : ℕ} (hs : s < T.len) :
    ∀ k, s + 1 ≤ k → k ≤ T.len → (T.partAt s).special ∈ (T.partAt k).part (T.dirAt s) := by
  intro k hsk hklen
  induction k with
  | zero => omega
  | succ r ih =>
    rcases eq_or_lt_of_le hsk with heq | hlt
    · have hrs : r = s := by omega
      subst hrs
      rw [T.part_succ_self hs]
      exact Set.mem_insert _ _
    · have hrlen : r < T.len := by omega
      have hmem := ih (by omega) hrlen.le
      have hsp_ne : (T.partAt s).special ≠ (T.partAt r).special := fun h ↦ by
        have := T.special_inj hs.le hrlen.le h
        omega
      have htarg_ne : (T.partAt s).special ≠ T.targetAt r := fun h ↦ by
        have h1 : (T.partAt s).special = (T.partAt (r + 1)).special := by
          rw [T.special_succ hrlen, h]
        have := T.special_inj hs.le hklen h1
        omega
      by_cases hj : T.dirAt r = T.dirAt s
      · rw [← hj, T.part_succ_self hrlen]
        rw [hj]
        exact Set.mem_insert_of_mem _ ⟨hmem, htarg_ne⟩
      · rw [T.part_succ_ne hrlen (Ne.symm hj)]
        exact hmem

/-- Every target vertex `T.targetAt s` (`s < T.len`) belongs to `(T.partAt r).part (T.dirAt s)`
for every step `r ≤ s` before it swaps out. -/
theorem target_mem_part_before (T : SwapTrace hG) {s : ℕ} (hs : s < T.len) {r : ℕ} (hrs : r ≤ s) :
    T.targetAt s ∈ (T.partAt r).part (T.dirAt s) := by
  have hunm := T.not_movedAt_target hs
  rw [T.unmoved_mem_part_iff hs.le hunm r hrs (T.dirAt s)]
  exact (T.unmoved_mem_part_iff hs.le hunm s le_rfl (T.dirAt s)).mp (T.targetPart s hs)

/-- **Moved-vertex origin theorem**: if `u ∈ (T.partAt k).part j` (`k ≤ T.len`) and `u` has
moved before step `k`, then `0 < k` and either:
1. `u = (T.partAt 0).special`, `T.dirAt 0 = j`, `G.Adj u (T.targetAt 0)`,
   `T.targetAt 0 ∈ (T.partAt 0).part j`, and `u` remains in `part j` for all `1 ≤ r ≤ k`; or
2. there exists `s` with `s + 1 < k` and `u = T.targetAt s` such that
   `(T.partAt (s + 1)).special = u`, `u ∈ (T.partAt r).part (T.dirAt s)` for all `r ≤ s`,
   `G.Adj (T.partAt s).special u`, `T.dirAt (s + 1) = j`, `G.Adj u (T.targetAt (s + 1))`,
   `T.targetAt (s + 1) ∈ (T.partAt (s + 1)).part j`, and `u` remains in `part j` for
   `s + 2 ≤ r ≤ k`. -/
theorem moved_mem_part_cases (T : SwapTrace hG) {k : ℕ} (hk : k ≤ T.len) {j : Fin 3} {u : V}
    (hu_part : u ∈ (T.partAt k).part j) (hu_mov : T.MovedAt k u) :
    0 < k ∧
    ((u = (T.partAt 0).special ∧ T.dirAt 0 = j ∧ G.Adj u (T.targetAt 0) ∧
        T.targetAt 0 ∈ (T.partAt 0).part j ∧
        ∀ r, 1 ≤ r → r ≤ k → u ∈ (T.partAt r).part j) ∨
      (∃ s, s + 1 < k ∧ u = T.targetAt s ∧ (T.partAt (s + 1)).special = u ∧
        (∀ r ≤ s, u ∈ (T.partAt r).part (T.dirAt s)) ∧ G.Adj (T.partAt s).special u ∧
        T.dirAt (s + 1) = j ∧ G.Adj u (T.targetAt (s + 1)) ∧
        T.targetAt (s + 1) ∈ (T.partAt (s + 1)).part j ∧
        ∀ r, s + 2 ≤ r → r ≤ k → u ∈ (T.partAt r).part j)) := by
  rcases hu_mov with ⟨hkpos, rfl | ⟨s, hsk, rfl⟩⟩
  · have h0len : 0 < T.len := by omega
    have hstays := T.special_enters_part_and_stays h0len k hkpos hk
    have hj : T.dirAt 0 = j := by
      by_contra hne
      exact Set.disjoint_left.mp ((T.partAt k).pairwise_disjoint hne) hstays hu_part
    refine ⟨hkpos, Or.inl ⟨rfl, hj, T.targetAdj 0 h0len, hj ▸ T.targetPart 0 h0len,
      fun r hr1 hrk ↦ hj ▸ T.special_enters_part_and_stays h0len r hr1 (hrk.trans hk)⟩⟩
  · have hs1_ne : s + 1 ≠ k := by
      rintro rfl
      have hsp := T.special_succ hk
      exact (T.partAt (s + 1)).special_notMem j (hsp ▸ hu_part)
    have hs1_lt : s + 1 < k := by omega
    have hs_lt : s < T.len := by omega
    have hs1_len : s + 1 < T.len := by omega
    have hsp_eq : (T.partAt (s + 1)).special = T.targetAt s := T.special_succ hs_lt
    have hstays := T.special_enters_part_and_stays hs1_len k hs1_lt hk
    rw [hsp_eq] at hstays
    have hj : T.dirAt (s + 1) = j := by
      by_contra hne
      exact Set.disjoint_left.mp ((T.partAt k).pairwise_disjoint hne) hstays hu_part
    refine ⟨hkpos, Or.inr ⟨s, hs1_lt, rfl, hsp_eq,
      fun r hrs ↦ T.target_mem_part_before hs_lt hrs,
      T.targetAdj s hs_lt, hj, ?_, ?_, ?_⟩⟩
    · have hadj1 := T.targetAdj (s + 1) hs1_len
      rw [hsp_eq] at hadj1
      exact hadj1
    · have hpart1 := T.targetPart (s + 1) hs1_len
      rw [hj] at hpart1
      exact hpart1
    · intro r hr2 hrk
      have hst := T.special_enters_part_and_stays hs1_len r hr2 (hrk.trans hk)
      rw [hsp_eq, hj] at hst
      exact hst

/-- Any vertex `u ∈ (T.partAt k).part j` (`k ≤ T.len`) that has moved before step `k` was the
special vertex `(T.partAt k_u).special` at some step `k_u < k` where `T.dirAt k_u = j` and
`T.targetAt k_u ∈ (T.partAt k_u).part j` is the vertex it swapped out of part `j`! -/
theorem exists_special_when_entered_part (T : SwapTrace hG) {k : ℕ} (hk : k ≤ T.len)
    {j : Fin 3} {u : V} (hu_part : u ∈ (T.partAt k).part j) (hu_mov : T.MovedAt k u) :
    ∃ k_u : ℕ, k_u < k ∧ (T.partAt k_u).special = u ∧ T.dirAt k_u = j ∧
      G.Adj u (T.targetAt k_u) ∧ T.targetAt k_u ∈ (T.partAt k_u).part j ∧
      ∀ r, k_u + 1 ≤ r → r ≤ k → u ∈ (T.partAt r).part j := by
  obtain ⟨hkpos, ⟨rfl, hj, hadj, htpart, hstays⟩ |
      ⟨s, hs1, rfl, hsp, _, _, hj, hadj, htpart, hstays⟩⟩ :=
    T.moved_mem_part_cases hk hu_part hu_mov
  · exact ⟨0, hkpos, rfl, hj, hadj, htpart, hstays⟩
  · exact ⟨s + 1, hs1, hsp, hj, hadj, htpart, hstays⟩

/-- Any vertex `u` that has moved before step `k ≤ T.len` and is NOT equal to `(T.partAt k).special`
was the special vertex `(T.partAt k_u).special` at some step `k_u < k` (and has already
completed its swap out of special before step `k`). -/
theorem exists_special_of_moved_ne_special (T : SwapTrace hG) {k : ℕ} (hk : k ≤ T.len)
    {u : V} (hu_mov : T.MovedAt k u) (hne : u ≠ (T.partAt k).special) :
    ∃ j : Fin 3, ∃ k_u : ℕ, k_u < k ∧ (T.partAt k_u).special = u ∧ T.dirAt k_u = j ∧
      G.Adj u (T.targetAt k_u) ∧ T.targetAt k_u ∈ (T.partAt k_u).part j ∧
      ∀ r, k_u + 1 ≤ r → r ≤ k → u ∈ (T.partAt r).part j := by
  obtain ⟨j, hj⟩ := (T.partAt k).mem_part_iff_ne.mpr hne
  exact ⟨j, T.exists_special_when_entered_part hk hj hu_mov⟩

/-- Maximal `SwapTrace` existence: given a predicate `Valid : SwapTrace hG → Prop` and a stopping
condition `Stop : SwapTrace hG → Prop` such that `Valid (SwapTrace.init hG P₀ hP₀)` holds and
every non-stopping `Valid` trace admits a single-step extension preserving `Valid`, there exists
a `SwapTrace` satisfying `Valid T ∧ Stop T`. -/
theorem exists_maximal_swapTrace (P₀ : Partition233 G) (hP₀ : P₀.IsProper)
    (Valid : SwapTrace hG → Prop) (Stop : SwapTrace hG → Prop)
    (hinit : Valid (SwapTrace.init hG P₀ hP₀))
    (hext : ∀ T : SwapTrace hG, Valid T → ¬ Stop T →
      ∃ (j : Fin 3) (w : V) (hw_part : w ∈ (T.partAt T.len).part j)
        (hw_adj : G.Adj (T.partAt T.len).special w) (hw_low : G.IsLowVertex w)
        (hne0 : w ≠ (T.partAt 0).special) (hner : ∀ r, r < T.len → T.targetAt r ≠ w),
        Valid (T.snoc j w hw_part hw_adj hw_low hne0 hner)) :
    ∃ T : SwapTrace hG, Valid T ∧ Stop T := by
  have := Fintype.ofFinite V
  classical
  have hex : ∃ n : ℕ, ∃ T : SwapTrace hG, Valid T ∧ Fintype.card V - T.len = n :=
    ⟨Fintype.card V, SwapTrace.init hG P₀ hP₀, hinit, by simp [SwapTrace.init]⟩
  obtain ⟨T, hvalid, hn⟩ := Nat.find_spec hex
  refine ⟨T, hvalid, ?_⟩
  by_contra hstop
  obtain ⟨j, w, hw_part, hw_adj, hw_low, hne0, hner, hvalid'⟩ := hext T hvalid hstop
  let T' := T.snoc j w hw_part hw_adj hw_low hne0 hner
  have hcard1 := T.card_le
  have hcard2 := T'.card_le
  have hlen' : T'.len = T.len + 1 := rfl
  have hlt : Fintype.card V - T'.len < Nat.find hex := by omega
  exact Nat.find_min hex hlt ⟨T', hvalid', rfl⟩

end SwapTrace

end SwapTraces

end Papers.arxiv_2408_12693

end
