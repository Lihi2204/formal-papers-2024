module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhifei Yan, "The chromatic number of very
   dense random graphs", arXiv:2405.13914 (v1), https://arxiv.org/abs/2405.13914v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TrianglePacking.Basic
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.DegreeExtremum
public import Mathlib.Combinatorics.Colex
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Hall

/-!
# Core Definitions, Hall Near-Perfect Matchings, and Deterministic Chromatic Sandwich

This module establishes the foundational graph-theoretic definitions and deterministic reductions
for the chromatic number of very dense random graphs `G(Fin n, p)` (`arXiv:2405.13914v2`):

1. **Finite chromatic number bridge (`chromaticNum`)**:
   `ℕ`-valued chromatic number on finite simple graphs, exact cast bridge to Mathlib's
   `SimpleGraph.chromaticNumber`, colorability characterizations, isomorphism invariance, and
   measurability/integrability/`MemLp` helpers under `SimpleGraph.binomialRandom`.
2. **External neighborhoods, equipartitions, and Hall's near-perfect matching criterion**:
   external neighborhood sets and finsets (`extNeighborSet`, `extNeighbors`), equipartitions
   (`IsEquipartition`), near-perfect matchings (`IsNearPerfectMatching`,
   `HasNearPerfectMatching`), and both directions of the bipartite Hall criterion on
   equipartitions together with its general graph corollary.
3. **Clique matchings, canonical largest clique-matching vertices, and chromatic sandwich**:
   `r`-clique and triangle matchings (`IsCliqueMatching`, `IsTriangleMatching`), maximum matching
   cardinalities (`maxCliqueMatchingSize`, `maxTriangleMatchingSize`), vertex Lipschitz,
   sprinkling difference, and intersecting-triangle bounds (`interTriangleCount`), the canonical
   colexicographically minimal vertex set `S_r(G)` / `S(G)` (`maxCliqueMatchingVerts`,
   `maxTriangleMatchingVerts`) and induced remainder graph `G - S(G)` (`remainderGraph`), and the
   deterministic upper, lower, and exact `K₄`-free formulas for `chromaticNum Gᶜ`.

## Main declarations

- `Papers.«arxiv-2405.13914».chromaticNum`, `Papers.«arxiv-2405.13914».natCast_chromaticNum`
- `Papers.«arxiv-2405.13914».extNeighborSet`, `Papers.«arxiv-2405.13914».extNeighbors`,
  `Papers.«arxiv-2405.13914».IsEquipartition`, `Papers.«arxiv-2405.13914».IsNearPerfectMatching`,
  `Papers.«arxiv-2405.13914».HasNearPerfectMatching`,
  `Papers.«arxiv-2405.13914».hasNearPerfectMatching_iff_forall_subset_ncard_le`,
  `Papers.«arxiv-2405.13914».hasNearPerfectMatching_of_isEquipartition`
- `Papers.«arxiv-2405.13914».IsCliqueMatching`, `Papers.«arxiv-2405.13914».IsTriangleMatching`,
  `Papers.«arxiv-2405.13914».maxCliqueMatchingSize`,
  `Papers.«arxiv-2405.13914».maxTriangleMatchingSize`,
  `Papers.«arxiv-2405.13914».interTriangleCount`,
  `Papers.«arxiv-2405.13914».maxCliqueMatchingVerts`,
  `Papers.«arxiv-2405.13914».maxTriangleMatchingVerts`,
  `Papers.«arxiv-2405.13914».remainderCliqueGraph`, `Papers.«arxiv-2405.13914».remainderGraph`
- `Papers.«arxiv-2405.13914».colorable_compl_of_hasNearPerfectMatching_remainderGraph`,
  `Papers.«arxiv-2405.13914».chromaticNum_compl_le_of_hasNearPerfectMatching_remainderGraph`,
  `Papers.«arxiv-2405.13914».div_two_le_chromaticNum_compl_add_cliqueCount`,
  `Papers.«arxiv-2405.13914».chromaticNum_compl_eq_of_cliqueFree_four`

## Source correspondence

- Section 1 (`\label{chi}`): `maxTriangleMatchingVerts`, `remainderGraph`,
  `chromaticNum_compl_eq_of_cliqueFree_four`, `chromaticNumber_compl_eq_ceil_six`.
- Section 2 (`\label{Hall}`, `\label{chi}`): `extNeighborSet`, `IsEquipartition`,
  `IsNearPerfectMatching`, `HasNearPerfectMatching`,
  `hasNearPerfectMatching_iff_forall_subset_ncard_le`, `maxTriangleMatchingSize`,
  `div_two_le_chromaticNum_compl_add_cliqueCount`.
-/

@[expose] public section

namespace Papers.arxiv_2405_13914

open Filter MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory

/-! ### 1. Finite chromatic number bridge and random-graph integrability -/

/-- The `ℕ`-valued chromatic number of a finite simple graph `G`, defined as the infimum of all
`k : ℕ` for which `G` is `k`-colorable. -/
noncomputable def chromaticNum {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical exact Nat.find ⟨Fintype.card V, G.colorable_of_fintype⟩

/-- Unfolding lemma for `chromaticNum`. -/
theorem chromaticNum_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    chromaticNum G = sInf {k : ℕ | G.Colorable k} := by
  classical
  exact (Nat.sInf_def (s := {k : ℕ | G.Colorable k}) ⟨Fintype.card V, G.colorable_of_fintype⟩).symm

/-- On a finite vertex type, casting `chromaticNum G` to `ℕ∞` recovers `G.chromaticNumber`. -/
@[simp, grind =]
theorem natCast_chromaticNum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (chromaticNum G : ℕ∞) = G.chromaticNumber := by
  rw [chromaticNum_def]
  exact G.colorable_of_fintype.chromaticNumber_eq_sInf.symm

/-- Every finite simple graph is colorable in `chromaticNum G` colors. -/
theorem colorable_chromaticNum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.Colorable (chromaticNum G) :=
  G.chromaticNumber_le_iff_colorable.mp (natCast_chromaticNum G).symm.le

/-- Upper bound characterization of `chromaticNum`: `chromaticNum G ≤ k` iff `G.Colorable k`. -/
@[simp]
theorem chromaticNum_le_iff_colorable {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ} :
    chromaticNum G ≤ k ↔ G.Colorable k := by
  rw [← Nat.cast_le (α := ℕ∞), natCast_chromaticNum, G.chromaticNumber_le_iff_colorable]

/-- Lower bound characterization of `chromaticNum`. -/
theorem le_chromaticNum_iff_colorable {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ} :
    k ≤ chromaticNum G ↔ ∀ m : ℕ, G.Colorable m → k ≤ m := by
  refine ⟨fun hk m hm ↦ hk.trans ((chromaticNum_le_iff_colorable G).mpr hm), fun h ↦ ?_⟩
  exact h (chromaticNum G) (colorable_chromaticNum G)

/-- The chromatic number of a finite simple graph is at most the number of vertices. -/
theorem chromaticNum_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    chromaticNum G ≤ Fintype.card V :=
  (chromaticNum_le_iff_colorable G).mpr G.colorable_of_fintype

/-- On an empty vertex type, `chromaticNum` vanishes. -/
@[simp, grind =]
theorem chromaticNum_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    chromaticNum G = 0 := by
  have h := natCast_chromaticNum G
  rw [chromaticNumber_eq_zero_of_isEmpty, Nat.cast_eq_zero] at h
  exact h

/-- On an empty vertex type, `chromaticNum ⊥ = 0`. -/
theorem chromaticNum_bot_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V] :
    chromaticNum (⊥ : SimpleGraph V) = 0 :=
  chromaticNum_of_isEmpty ⊥

/-- On a nonempty finite vertex type, the edgeless graph has `chromaticNum ⊥ = 1`. -/
@[simp, grind =]
theorem chromaticNum_bot {V : Type*} [Fintype V] [Nonempty V] :
    chromaticNum (⊥ : SimpleGraph V) = 1 := by
  have h := natCast_chromaticNum (⊥ : SimpleGraph V)
  rw [chromaticNumber_bot, Nat.cast_eq_one] at h
  exact h

/-- On a finite vertex type, the complete graph has `chromaticNum ⊤ = Fintype.card V`. -/
@[simp, grind =]
theorem chromaticNum_top {V : Type*} [Fintype V] :
    chromaticNum (⊤ : SimpleGraph V) = Fintype.card V := by
  have h := natCast_chromaticNum (⊤ : SimpleGraph V)
  rw [chromaticNumber_top, Nat.cast_inj] at h
  exact h

/-- Monotonicity of `chromaticNum` with respect to the subgraph order. -/
@[gcongr, mono]
theorem chromaticNum_mono {V : Type*} [Fintype V] {G H : SimpleGraph V} (h : G ≤ H) :
    chromaticNum G ≤ chromaticNum H :=
  (chromaticNum_le_iff_colorable G).mpr ((colorable_chromaticNum H).mono_left h)

/-- Graph isomorphisms preserve `chromaticNum`. -/
theorem chromaticNum_congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    chromaticNum G = chromaticNum H := by
  rw [← Nat.cast_inj (R := ℕ∞), natCast_chromaticNum, natCast_chromaticNum]
  exact chromaticNumber_congr e

/-- Every observable on `SimpleGraph V` for finite `V` into a second-countable normed additive
group belongs to `MemLp` of every exponent `q` under `G(V, p)`. -/
theorem memLp_binomialRandom_of_finite {V E : Type*} [Finite V] [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    (f : SimpleGraph V → E) (q : ℝ≥0∞) (p : unitInterval) :
    MemLp f q G(V, p) := by
  cases nonempty_fintype V
  have _ : Finite (SimpleGraph V) := inferInstance
  obtain ⟨C, hC⟩ := Finite.exists_le (fun G : SimpleGraph V ↦ ‖f G‖)
  exact MemLp.of_bound (measurable_of_fintype_simpleGraph f).aestronglyMeasurable C
    (Filter.Eventually.of_forall hC)

/-- Measurability of the real-valued chromatic number observable on `SimpleGraph V`. -/
@[fun_prop]
theorem measurable_chromaticNum_real {V : Type*} [Fintype V] :
    Measurable (fun G : SimpleGraph V ↦ (chromaticNum G : ℝ)) :=
  measurable_of_fintype_simpleGraph _

/-- Bochner integrability of `(chromaticNum G : ℝ)` under `G(V, p)`. -/
theorem integrable_chromaticNum_binomialRandom {V : Type*} [Fintype V] (p : unitInterval) :
    Integrable (fun G : SimpleGraph V ↦ (chromaticNum G : ℝ)) G(V, p) :=
  integrable_binomialRandom_of_finite _ p

/-- `MemLp` membership of `(chromaticNum G : ℝ)` under `G(V, p)`. -/
theorem memLp_chromaticNum_binomialRandom {V : Type*} [Fintype V]
    (q : ℝ≥0∞) (p : unitInterval) :
    MemLp (fun G : SimpleGraph V ↦ (chromaticNum G : ℝ)) q G(V, p) :=
  memLp_binomialRandom_of_finite _ q p

/-! ### 2. External neighborhoods, equipartitions, near-perfect matchings, and Hall's theorem -/

/-- The external neighborhood `N_G(T)` of a vertex set `T` in `G`: all vertices outside `T`
adjacent in `G` to at least one vertex of `T`. -/
def extNeighborSet {V : Type*} (G : SimpleGraph V) (T : Set V) : Set V :=
  (⋃ x ∈ T, G.neighborSet x) \ T

/-- Unfolding lemma for `extNeighborSet`. -/
theorem extNeighborSet_def {V : Type*} (G : SimpleGraph V) (T : Set V) :
    extNeighborSet G T = (⋃ x ∈ T, G.neighborSet x) \ T := rfl

/-- Membership characterization for `extNeighborSet`. -/
@[simp, grind =]
theorem mem_extNeighborSet {V : Type*} {G : SimpleGraph V} {T : Set V} {v : V} :
    v ∈ extNeighborSet G T ↔ v ∉ T ∧ ∃ u ∈ T, G.Adj u v := by
  simp [extNeighborSet, and_comm]

/-- The external neighborhood of the empty set is empty. -/
@[simp, grind =]
theorem extNeighborSet_empty {V : Type*} (G : SimpleGraph V) :
    extNeighborSet G (∅ : Set V) = ∅ := by
  ext v; simp

/-- In the edgeless graph, every external neighborhood is empty. -/
@[simp, grind =]
theorem extNeighborSet_bot {V : Type*} (T : Set V) :
    extNeighborSet (⊥ : SimpleGraph V) T = ∅ := by
  ext v; simp

/-- A vertex set `T` is disjoint from its external neighborhood `extNeighborSet G T`. -/
theorem disjoint_extNeighborSet {V : Type*} (G : SimpleGraph V) (T : Set V) :
    Disjoint T (extNeighborSet G T) :=
  Set.disjoint_left.mpr fun _ hv hmem ↦ (mem_extNeighborSet.mp hmem).1 hv

/-- `T ∪ extNeighborSet G T` equals `T` union all neighbors of vertices in `T`. -/
theorem union_extNeighborSet_eq {V : Type*} (G : SimpleGraph V) (T : Set V) :
    T ∪ extNeighborSet G T = T ∪ ⋃ x ∈ T, G.neighborSet x := by
  ext v
  simp only [Set.mem_union, mem_extNeighborSet, Set.mem_iUnion, mem_neighborSet]
  by_cases hv : v ∈ T <;> simp [hv]

/-- Monotonicity of `T ∪ extNeighborSet G T` with respect to `T`. -/
theorem extNeighborSet_mono_union {V : Type*} (G : SimpleGraph V) {T₁ T₂ : Set V}
    (h : T₁ ⊆ T₂) : T₁ ∪ extNeighborSet G T₁ ⊆ T₂ ∪ extNeighborSet G T₂ := by
  rw [union_extNeighborSet_eq, union_extNeighborSet_eq]
  intro v hv
  simp only [Set.mem_union, Set.mem_iUnion, mem_neighborSet] at hv ⊢
  rcases hv with hv | ⟨u, hu, hadj⟩
  · exact Or.inl (h hv)
  · exact Or.inr ⟨u, h hu, hadj⟩

/-- Subgraph monotonicity of `extNeighborSet` at a fixed set `T`. -/
@[gcongr]
theorem extNeighborSet_mono_graph {V : Type*} {G H : SimpleGraph V} (h : G ≤ H) (T : Set V) :
    extNeighborSet G T ⊆ extNeighborSet H T := by
  intro v hv
  rw [mem_extNeighborSet] at hv ⊢
  exact ⟨hv.1, hv.2.imp fun _ hu ↦ ⟨hu.1, h hu.2⟩⟩

/-- Finite-set external neighborhood `N_G(T)` of `T : Finset V` on a finite vertex type `V`. -/
noncomputable def extNeighbors {V : Type*} [Fintype V] (G : SimpleGraph V) (T : Finset V) :
    Finset V :=
  by classical exact Finset.univ.filter fun v ↦ v ∉ T ∧ ∃ u ∈ T, G.Adj u v

/-- Unfolding characterization of `extNeighbors` via `extNeighborSet`. -/
theorem coe_extNeighbors {V : Type*} [Fintype V] (G : SimpleGraph V) (T : Finset V) :
    (extNeighbors G T : Set V) = extNeighborSet G (T : Set V) := by
  classical
  ext v
  simp [extNeighbors]

/-- Unfolding lemma for `extNeighbors`. -/
theorem extNeighbors_def {V : Type*} [Fintype V] (G : SimpleGraph V) (T : Finset V) :
    extNeighbors G T =
      (Set.toFinite (extNeighborSet G (T : Set V))).toFinset := by
  ext v
  rw [← Finset.mem_coe, coe_extNeighbors, Set.Finite.mem_toFinset]

/-- Membership characterization for `extNeighbors`. -/
@[simp, grind =]
theorem mem_extNeighbors {V : Type*} [Fintype V] {G : SimpleGraph V} {T : Finset V} {v : V} :
    v ∈ extNeighbors G T ↔ v ∉ T ∧ ∃ u ∈ T, G.Adj u v := by
  rw [← Finset.mem_coe, coe_extNeighbors, mem_extNeighborSet]
  simp

/-- The external neighborhood finset of `∅` is `∅`. -/
@[simp, grind =]
theorem extNeighbors_empty {V : Type*} [Fintype V] (G : SimpleGraph V) :
    extNeighbors G ∅ = ∅ := by
  ext v; simp

/-- In `⊥`, `extNeighbors` is empty. -/
@[simp, grind =]
theorem extNeighbors_bot {V : Type*} [Fintype V] (T : Finset V) :
    extNeighbors (⊥ : SimpleGraph V) T = ∅ := by
  ext v; simp

/-- `T` and `extNeighbors G T` are disjoint finsets. -/
theorem disjoint_extNeighbors {V : Type*} [Fintype V] (G : SimpleGraph V) (T : Finset V) :
    Disjoint T (extNeighbors G T) :=
  Finset.disjoint_left.mpr fun _ hv hmem ↦ (mem_extNeighbors.mp hmem).1 hv

/-- Cardinality bridge between `extNeighbors` and `extNeighborSet`. -/
@[simp]
theorem card_extNeighbors {V : Type*} [Fintype V] (G : SimpleGraph V) (T : Finset V) :
    #(extNeighbors G T) = (extNeighborSet G (T : Set V)).ncard := by
  rw [← coe_extNeighbors, Set.ncard_coe_finset]

/-- Monotonicity of `T ∪ extNeighbors G T` with respect to `T`. -/
theorem extNeighbors_mono_union {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {T₁ T₂ : Finset V} (h : T₁ ⊆ T₂) :
    T₁ ∪ extNeighbors G T₁ ⊆ T₂ ∪ extNeighbors G T₂ := by
  rw [← Finset.coe_subset, Finset.coe_union, Finset.coe_union, coe_extNeighbors, coe_extNeighbors]
  exact extNeighborSet_mono_union G (Finset.coe_subset.mpr h)

/-- Subgraph monotonicity of `extNeighbors`. -/
theorem extNeighbors_mono_graph {V : Type*} [Fintype V] {G H : SimpleGraph V} (h : G ≤ H)
    (T : Finset V) : extNeighbors G T ⊆ extNeighbors H T := by
  rw [← Finset.coe_subset, coe_extNeighbors, coe_extNeighbors]
  exact extNeighborSet_mono_graph h (T : Set V)

/-- Image of the external neighborhood in an induced subgraph `G.induce Sᶜ`: for `T ⊆ Sᶜ`,
vertices in `extNeighborSet (G.induce Sᶜ) T` correspond to `extNeighborSet G (val '' T) \ S`. -/
theorem image_val_extNeighborSet_induce_compl {V : Type*} (G : SimpleGraph V) (S : Set V)
    (T : Set {v : V // v ∉ S}) :
    Subtype.val '' extNeighborSet (G.induce Sᶜ) T =
      extNeighborSet G (Subtype.val '' T) \ S := by
  ext v
  constructor
  · rintro ⟨⟨w, hwS⟩, hwext, rfl⟩
    rw [mem_extNeighborSet] at hwext
    obtain ⟨hwT, ⟨u, huS⟩, huT, hadj⟩ := hwext
    rw [induce_adj] at hadj
    refine ⟨mem_extNeighborSet.mpr ⟨?_, u, ⟨⟨u, huS⟩, huT, rfl⟩, hadj⟩, hwS⟩
    rintro ⟨⟨z, hzS⟩, hzT, rfl⟩
    exact hwT hzT
  · rintro ⟨hvext, hvS⟩
    rw [mem_extNeighborSet] at hvext
    obtain ⟨hvT, u, ⟨⟨u', hu'S⟩, hu'T, rfl⟩, hadj⟩ := hvext
    refine ⟨⟨v, hvS⟩, mem_extNeighborSet.mpr ⟨?_, ⟨u', hu'S⟩, hu'T, hadj⟩, rfl⟩
    intro hvT'
    exact hvT ⟨⟨v, hvS⟩, hvT', rfl⟩

/-- Cardinality of `extNeighborSet` in `G.induce Sᶜ` equals `(extNeighborSet G (val '' T) \ S)`. -/
theorem ncard_extNeighborSet_induce_compl {V : Type*} (G : SimpleGraph V) (S : Set V)
    (T : Set {v : V // v ∉ S}) :
    (extNeighborSet (G.induce Sᶜ) T).ncard =
      (extNeighborSet G (Subtype.val '' T) \ S).ncard := by
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective,
    image_val_extNeighborSet_induce_compl]

/-- Two finite sets `A, B ⊆ V` form an equipartition of `V` if `A` and `B` are disjoint,
`A ∪ B = Set.univ`, and `|A| ≤ |B| ≤ |A| + 1`. -/
def IsEquipartition {V : Type*} (A B : Set V) : Prop :=
  Disjoint A B ∧ A ∪ B = Set.univ ∧ A.Finite ∧ B.Finite ∧
    A.ncard ≤ B.ncard ∧ B.ncard ≤ A.ncard + 1

/-- Unfolding lemma for `IsEquipartition`. -/
theorem isEquipartition_def {V : Type*} (A B : Set V) :
    IsEquipartition A B ↔
      Disjoint A B ∧ A ∪ B = Set.univ ∧ A.Finite ∧ B.Finite ∧
        A.ncard ≤ B.ncard ∧ B.ncard ≤ A.ncard + 1 := Iff.rfl

/-- Characterization of `IsEquipartition` on a finite vertex type `V`. -/
theorem isEquipartition_iff {V : Type*} [Finite V] (A B : Set V) :
    IsEquipartition A B ↔
      Disjoint A B ∧ A ∪ B = Set.univ ∧ A.ncard ≤ B.ncard ∧ B.ncard ≤ A.ncard + 1 := by
  simp [IsEquipartition, Set.toFinite]

/-- Cardinality formulas for an equipartition `(A, B)` of a `Fintype V`:
`|A| = |V| / 2`, `|B| = (|V| + 1) / 2`, and `|A| + |B| = |V|`. -/
theorem IsEquipartition.ncard_eq {V : Type*} [Fintype V] {A B : Set V}
    (hAB : IsEquipartition A B) :
    A.ncard = Fintype.card V / 2 ∧ B.ncard = (Fintype.card V + 1) / 2 ∧
      A.ncard + B.ncard = Fintype.card V := by
  obtain ⟨hdisj, huniv, _, _, hle1, hle2⟩ := hAB
  have hsum : A.ncard + B.ncard = Fintype.card V := by
    rw [← Set.ncard_union_eq hdisj, huniv, Set.ncard_univ, Nat.card_eq_fintype_card]
  omega

/-- Every finite type admits an equipartition. -/
theorem exists_isEquipartition (V : Type*) [Finite V] :
    ∃ A B : Set V, IsEquipartition A B := by
  cases nonempty_fintype V
  let e := Fintype.equivFin V
  let k := Fintype.card V / 2
  have hdisj : Disjoint {v : V | (e v : ℕ) < k} {v : V | k ≤ (e v : ℕ)} :=
    Set.disjoint_left.mpr fun _ hv1 hv2 ↦ Nat.not_le_of_lt hv1 hv2
  have huniv : {v : V | (e v : ℕ) < k} ∪ {v : V | k ≤ (e v : ℕ)} = Set.univ := by
    ext v; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; omega
  refine ⟨{v | (e v : ℕ) < k}, {v | k ≤ (e v : ℕ)}, hdisj, huniv, Set.toFinite _, Set.toFinite _,
    ?_⟩
  have hA : {v : V | (e v : ℕ) < k}.ncard = k := by
    have heq : {v : V | (e v : ℕ) < k} = e.symm '' {i : Fin (Fintype.card V) | (i : ℕ) < k} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      exact ⟨fun h ↦ ⟨e v, h, e.symm_apply_apply v⟩, fun ⟨i, hi, hvi⟩ ↦ hvi ▸ by simpa using hi⟩
    rw [heq, Set.ncard_image_of_injective _ e.symm.injective]
    have hfin : {i : Fin (Fintype.card V) | (i : ℕ) < k} =
        ((Finset.univ.filter fun i : Fin (Fintype.card V) ↦ (i : ℕ) < k) : Set _) := by
      ext i; simp
    rw [hfin, Set.ncard_coe_finset]
    have hbij : #(Finset.univ.filter fun i : Fin (Fintype.card V) ↦ (i : ℕ) < k) =
        #(Finset.range k) := by
      refine Finset.card_bij (fun i _ ↦ (i : ℕ)) (fun i hi ↦ ?_) (fun _ _ _ _ hij ↦ Fin.ext hij)
        (fun m hm ↦ ?_)
      · simpa using (Finset.mem_filter.mp hi).2
      · have hm_lt : m < Fintype.card V := by
          have hm_k : m < k := Finset.mem_range.mp hm
          omega
        exact ⟨⟨m, hm_lt⟩, by simp [Finset.mem_range.mp hm], rfl⟩
    rw [hbij, Finset.card_range]
  have hsum : {v : V | (e v : ℕ) < k}.ncard + {v : V | k ≤ (e v : ℕ)}.ncard = Fintype.card V := by
    rw [← Set.ncard_union_eq hdisj, huniv, Set.ncard_univ, Nat.card_eq_fintype_card]
  omega

/-- A subgraph `M` of a simple graph `G` is a near-perfect matching if `M` is a matching and at
most one vertex of `V` lies outside `M.verts`. -/
def IsNearPerfectMatching {V : Type*} {G : SimpleGraph V} (M : G.Subgraph) : Prop :=
  M.IsMatching ∧ (Set.univ \ M.verts).Subsingleton

/-- Unfolding lemma for `IsNearPerfectMatching`. -/
theorem isNearPerfectMatching_def {V : Type*} {G : SimpleGraph V} (M : G.Subgraph) :
    IsNearPerfectMatching M ↔ M.IsMatching ∧ (Set.univ \ M.verts).Subsingleton := Iff.rfl

/-- Cardinality characterization of `IsNearPerfectMatching` on a finite vertex type `V`. -/
theorem isNearPerfectMatching_iff_ncard_le_one {V : Type*} [Finite V] {G : SimpleGraph V}
    (M : G.Subgraph) :
    IsNearPerfectMatching M ↔ M.IsMatching ∧ (Set.univ \ M.verts).ncard ≤ 1 := by
  rw [isNearPerfectMatching_def, Set.ncard_le_one_iff]
  exact and_congr_right' ⟨fun h a b ha hb ↦ h ha hb, fun h a ha b hb ↦ h ha hb⟩

/-- A simple graph `G` has a near-perfect matching if it contains a subgraph satisfying
`IsNearPerfectMatching`. -/
def HasNearPerfectMatching {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ M : G.Subgraph, IsNearPerfectMatching M

/-- Unfolding lemma for `HasNearPerfectMatching`. -/
theorem hasNearPerfectMatching_def {V : Type*} (G : SimpleGraph V) :
    HasNearPerfectMatching G ↔ ∃ M : G.Subgraph, IsNearPerfectMatching M := Iff.rfl

/-- On an empty or subsingleton vertex type, every graph has a near-perfect matching (`⊥`). -/
theorem hasNearPerfectMatching_of_subsingleton {V : Type*} [Subsingleton V]
    (G : SimpleGraph V) : HasNearPerfectMatching G :=
  ⟨⊥, fun v hv ↦ by simp at hv, fun a _ b _ ↦ Subsingleton.elim a b⟩

/-- Monotonicity of `HasNearPerfectMatching` with respect to the subgraph order `G ≤ H`. -/
theorem HasNearPerfectMatching.mono {V : Type*} {G H : SimpleGraph V}
    (hGH : G ≤ H) : HasNearPerfectMatching G → HasNearPerfectMatching H := by
  rintro ⟨M, hM, hsub⟩
  refine ⟨M.map (Hom.ofLE hGH), hM.map_ofLE hGH, ?_⟩
  simpa [Subgraph.map_verts] using hsub

/-- Graph isomorphisms preserve `HasNearPerfectMatching`. -/
theorem HasNearPerfectMatching.map_iso {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    HasNearPerfectMatching G → HasNearPerfectMatching H := by
  rintro ⟨M, hM, hsub⟩
  refine ⟨M.map e.toHom, (Subgraph.Iso.isMatching_map e).mpr hM, ?_⟩
  have himg : (Set.univ : Set W) \ (M.map e.toHom).verts = e '' (Set.univ \ M.verts) := by
    ext w
    simp only [Subgraph.map_verts, Set.mem_sdiff, Set.mem_univ, Set.mem_image, true_and]
    constructor
    · intro hw
      exact ⟨e.symm w, fun hm ↦ hw ⟨e.symm w, hm, e.apply_symm_apply w⟩, e.apply_symm_apply w⟩
    · rintro ⟨v, hv, rfl⟩ ⟨v', hv', heq⟩
      exact hv (e.injective heq ▸ hv')
  rw [himg]
  exact hsub.image e

/-- Equivalence of `HasNearPerfectMatching` across a graph isomorphism `G ≃g H`. -/
theorem hasNearPerfectMatching_congr {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    HasNearPerfectMatching G ↔ HasNearPerfectMatching H :=
  ⟨HasNearPerfectMatching.map_iso e, HasNearPerfectMatching.map_iso e.symm⟩

private lemma ncard_add_ncard_sdiff_univ {V : Type*} [Fintype V] (S : Set V) :
    S.ncard + (Set.univ \ S).ncard = Fintype.card V := by
  have hunion : S ∪ (Set.univ \ S) = Set.univ := by
    ext v; by_cases hv : v ∈ S <;> simp
  rw [← Set.ncard_union_eq disjoint_sdiff_self_right, hunion, Set.ncard_univ,
    Nat.card_eq_fintype_card]

/-- Parity and edge-count identity for any near-perfect matching `M` on a finite vertex type `V`:
`M` covers `2 * (|V| / 2)` vertices and has exactly `|V| / 2` edges. -/
theorem IsNearPerfectMatching.ncard_verts_and_edgeSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    {M : G.Subgraph} (hM : IsNearPerfectMatching M) :
    M.verts.ncard = 2 * (Fintype.card V / 2) ∧ M.edgeSet.ncard = Fintype.card V / 2 := by
  classical
  obtain ⟨hm, hmiss⟩ := (isNearPerfectMatching_iff_ncard_le_one M).mp hM
  let _ : Fintype M.edgeSet := Fintype.ofFinite _
  have h1 := hm.card_unmatchedVertices_add_two_mul_card_edgeSet
  have hunm : #(G.unmatchedVertices M) = (Set.univ \ M.verts).ncard := by
    have heq : (G.unmatchedVertices M : Set V) = Set.univ \ M.verts := by
      ext v; simp [hm.mem_unmatchedVertices_iff]
    rw [← Set.ncard_coe_finset, heq]
  have hedg : #M.edgeSet.toFinset = M.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, Set.coe_toFinset]
  have hsum := ncard_add_ncard_sdiff_univ M.verts
  omega

/-- If `G` has a near-perfect matching, then its complement `Gᶜ` is colorable in
`(Fintype.card V + 1) / 2` colors (each matched edge gives a `2`-element independent set in `Gᶜ`,
and the at most one unmatched vertex uses one additional color when `|V|` is odd). -/
theorem HasNearPerfectMatching.colorable_compl {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : HasNearPerfectMatching G) :
    Gᶜ.Colorable ((Fintype.card V + 1) / 2) := by
  classical
  obtain ⟨M, hM⟩ := hG
  obtain ⟨hverts, hedges⟩ := hM.ncard_verts_and_edgeSet
  have hm := hM.1
  let _ : Fintype M.edgeSet := Fintype.ofFinite _
  let _ : Fintype (Set.univ \ M.verts : Set V) := Fintype.ofFinite _
  let C : Gᶜ.Coloring (M.edgeSet ⊕ (Set.univ \ M.verts : Set V)) :=
    Coloring.mk
      (fun v ↦ if hv : v ∈ M.verts then Sum.inl (hm.toEdge ⟨v, hv⟩)
        else Sum.inr ⟨v, ⟨Set.mem_univ v, hv⟩⟩)
      (by
        intro u v hadj heq
        rw [compl_adj] at hadj
        obtain ⟨hne, hnotadj⟩ := hadj
        by_cases hu : u ∈ M.verts <;> by_cases hv : v ∈ M.verts
        · simp only [hu, hv, ↓reduceDIte, Sum.inl.injEq] at heq
          have hu_mem := hm.mem_coe_toEdge hu
          have hv_mem := hm.mem_coe_toEdge hv
          rw [heq] at hu_mem
          obtain ⟨x, y, hxy⟩ : ∃ x y, (hm.toEdge ⟨v, hv⟩ : Sym2 V) = s(x, y) := by
            rcases (hm.toEdge ⟨v, hv⟩ : Sym2 V) with ⟨x, y⟩
            exact ⟨x, y, rfl⟩
          have hMxy : M.Adj x y := by
            have prop := (hm.toEdge ⟨v, hv⟩).property
            rwa [hxy, Subgraph.mem_edgeSet] at prop
          rw [hxy, Sym2.mem_iff] at hu_mem hv_mem
          rcases hu_mem with rfl | rfl <;> rcases hv_mem with rfl | rfl
          · exact hne rfl
          · exact hnotadj (M.adj_sub hMxy)
          · exact hnotadj (M.adj_sub hMxy.symm)
          · exact hne rfl
        · simp [hu, hv] at heq
        · simp [hu, hv] at heq
        · simp only [hu, hv, ↓reduceDIte, Sum.inr.injEq] at heq
          exact hne (Subtype.mk.inj heq))
  have hcard_sum : Fintype.card (M.edgeSet ⊕ (Set.univ \ M.verts : Set V)) ≤
      (Fintype.card V + 1) / 2 := by
    rw [Fintype.card_sum, Set.fintypeCard_eq_ncard, Set.fintypeCard_eq_ncard]
    have hsum := ncard_add_ncard_sdiff_univ M.verts
    omega
  exact C.colorable.mono hcard_sum

/-- **Hall's Theorem for Near-Perfect Matchings on Equipartitions** (both directions):
if `(A, B)` is an equipartition of a finite vertex set `V` and `H` is bipartite between `A` and
`B`, then `H` has a near-perfect matching if and only if `|T| ≤ |N_H(T)|` for every `T ⊆ A`. -/
theorem hasNearPerfectMatching_iff_forall_subset_ncard_le {V : Type*} [Finite V]
    {H : SimpleGraph V} {A B : Set V} (hAB : IsEquipartition A B)
    (hbip : ∀ ⦃u v : V⦄, H.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) :
    HasNearPerfectMatching H ↔ ∀ T ⊆ A, T.ncard ≤ (extNeighborSet H T).ncard := by
  cases nonempty_fintype V
  classical
  have hBipWith : H.IsBipartiteWith A B := ⟨hAB.1, hbip⟩
  obtain ⟨hA_card, hB_card, hAB_sum⟩ := hAB.ncard_eq
  constructor
  · rintro ⟨M, hM⟩ T hTA
    obtain ⟨hverts, hedges⟩ := hM.ncard_verts_and_edgeSet
    have hm := hM.1
    let partner : {v : V // v ∈ M.verts} → V := fun v ↦ (hm v.2).choose
    have hpartner_adj : ∀ v : {v : V // v ∈ M.verts}, M.Adj v (partner v) :=
      fun v ↦ (hm v.2).choose_spec.1
    have hpartner_H : ∀ v : {v : V // v ∈ M.verts}, H.Adj v (partner v) :=
      fun v ↦ M.adj_sub (hpartner_adj v)
    have hpartner_inj : Function.Injective partner := by
      intro x y hxy
      have hx := hpartner_adj x
      have hy := hpartner_adj y
      rw [hxy] at hx
      exact Subtype.ext (hm.eq_of_adj_right hx hy)
    have hMA_to_MB : partner '' {v : {v : V // v ∈ M.verts} | (v : V) ∈ A} ⊆ M.verts ∩ B := by
      rintro w ⟨⟨u, huM⟩, huA, rfl⟩
      exact ⟨M.edge_vert (hpartner_adj ⟨u, huM⟩).symm,
        hBipWith.mem_of_mem_adj huA (hpartner_H ⟨u, huM⟩)⟩
    have hMB_to_MA : partner '' {v : {v : V // v ∈ M.verts} | (v : V) ∈ B} ⊆ M.verts ∩ A := by
      rintro w ⟨⟨u, huM⟩, huB, rfl⟩
      exact ⟨M.edge_vert (hpartner_adj ⟨u, huM⟩).symm,
        hBipWith.mem_of_mem_adj' huB (hpartner_H ⟨u, huM⟩).symm⟩
    have hcard_MA_le_MB : (M.verts ∩ A).ncard ≤ (M.verts ∩ B).ncard := by
      have heq1 : Subtype.val '' {v : {v : V // v ∈ M.verts} | (v : V) ∈ A} = M.verts ∩ A := by
        ext x; simp [and_comm]
      rw [← heq1, Set.ncard_image_of_injective _ Subtype.val_injective,
        ← Set.ncard_image_of_injective _ hpartner_inj]
      exact Set.ncard_le_ncard hMA_to_MB
    have hcard_MB_le_MA : (M.verts ∩ B).ncard ≤ (M.verts ∩ A).ncard := by
      have heq1 : Subtype.val '' {v : {v : V // v ∈ M.verts} | (v : V) ∈ B} = M.verts ∩ B := by
        ext x; simp [and_comm]
      rw [← heq1, Set.ncard_image_of_injective _ Subtype.val_injective,
        ← Set.ncard_image_of_injective _ hpartner_inj]
      exact Set.ncard_le_ncard hMB_to_MA
    have hMA_eq_MB : (M.verts ∩ A).ncard = (M.verts ∩ B).ncard :=
      le_antisymm hcard_MA_le_MB hcard_MB_le_MA
    have hverts_split : M.verts.ncard = (M.verts ∩ A).ncard + (M.verts ∩ B).ncard := by
      have hunion : (M.verts ∩ A) ∪ (M.verts ∩ B) = M.verts := by
        rw [← Set.inter_union_distrib_left, hAB.2.1, Set.inter_univ]
      have hdisj' : Disjoint (M.verts ∩ A) (M.verts ∩ B) :=
        hAB.1.mono Set.inter_subset_right Set.inter_subset_right
      rw [← Set.ncard_union_eq hdisj', hunion]
    have hMA_card : (M.verts ∩ A).ncard = A.ncard := by omega
    have hA_sub_M : A ⊆ M.verts := by
      have heq : M.verts ∩ A = A :=
        Set.eq_of_subset_of_ncard_le Set.inter_subset_right (by omega)
      intro x hx; rw [← heq] at hx; exact hx.1
    let f : T → V := fun x ↦ partner ⟨x.1, hA_sub_M (hTA x.2)⟩
    have hf_inj : Function.Injective f := fun x y hxy ↦ by
      have hsub := hpartner_inj hxy
      exact Subtype.ext (Subtype.mk.inj hsub)
    have hf_mem : Set.range f ⊆ extNeighborSet H T := by
      rintro w ⟨x, rfl⟩
      rw [mem_extNeighborSet]
      have hxA : (x : V) ∈ A := hTA x.2
      have hadj : H.Adj x (f x) := hpartner_H ⟨x.1, hA_sub_M hxA⟩
      have hfxB : f x ∈ B := hBipWith.mem_of_mem_adj hxA hadj
      refine ⟨fun hfxT ↦ Set.disjoint_left.mp hAB.1 (hTA hfxT) hfxB, x.1, x.2, hadj⟩
    have hrange_card : (Set.range f).ncard = T.ncard := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hf_inj, Set.ncard_univ,
        Nat.card_coe_set_eq]
    rw [← hrange_card]
    exact Set.ncard_le_ncard hf_mem
  · intro hHall
    have hHall' : ∀ s ⊆ A, s.ncard ≤ (⋃ x ∈ s, H.neighborSet x).ncard := by
      intro s hsA
      have heq : (⋃ x ∈ s, H.neighborSet x) = extNeighborSet H s := by
        ext v
        simp only [Set.mem_iUnion, mem_neighborSet, mem_extNeighborSet]
        refine ⟨fun ⟨u, hus, hadj⟩ ↦ ⟨?_, u, hus, hadj⟩, fun ⟨_, u, hus, hadj⟩ ↦ ⟨u, hus, hadj⟩⟩
        have hvB : v ∈ B := hBipWith.mem_of_mem_adj (hsA hus) hadj
        exact fun hvs ↦ Set.disjoint_left.mp hAB.1 (hsA hvs) hvB
      rw [heq]
      exact hHall s hsA
    obtain ⟨M, hAM, hMmatch⟩ := exists_isMatching_of_forall_ncard_le hBipWith hHall'
    refine ⟨M, (isNearPerfectMatching_iff_ncard_le_one M).mpr ⟨hMmatch, ?_⟩⟩
    let partner : A → V := fun x ↦ (hMmatch (hAM x.2)).choose
    have hp_mem : Set.range partner ⊆ M.verts ∩ B := by
      rintro w ⟨x, rfl⟩
      have hadj : M.Adj x (partner x) := (hMmatch (hAM x.2)).choose_spec.1
      exact ⟨M.edge_vert hadj.symm, hBipWith.mem_of_mem_adj x.2 (M.adj_sub hadj)⟩
    have hp_inj : Function.Injective partner := by
      intro x y hxy
      have hx : M.Adj x (partner x) := (hMmatch (hAM x.2)).choose_spec.1
      have hy : M.Adj y (partner y) := (hMmatch (hAM y.2)).choose_spec.1
      rw [hxy] at hx
      exact Subtype.ext (hMmatch.eq_of_adj_right hx hy)
    have hMB_ge : A.ncard ≤ (M.verts ∩ B).ncard := by
      have hr : (Set.range partner).ncard = A.ncard := by
        rw [← Set.image_univ, Set.ncard_image_of_injective _ hp_inj, Set.ncard_univ,
          Nat.card_coe_set_eq]
      rw [← hr]
      exact Set.ncard_le_ncard hp_mem
    have hverts_ge : 2 * A.ncard ≤ M.verts.ncard := by
      have hsub : A ∪ (M.verts ∩ B) ⊆ M.verts :=
        Set.union_subset hAM Set.inter_subset_left
      have hdisj' : Disjoint A (M.verts ∩ B) :=
        hAB.1.mono_right Set.inter_subset_right
      have hcard_u : (A ∪ (M.verts ∩ B)).ncard = A.ncard + (M.verts ∩ B).ncard :=
        Set.ncard_union_eq hdisj'
      have hle := Set.ncard_le_ncard hsub
      omega
    have hsum := ncard_add_ncard_sdiff_univ M.verts
    omega

/-- Sufficient Hall criterion on an arbitrary finite graph `G`: if `V` admits an equipartition
`(A, B)` such that `|T| ≤ |N_G(T) ∩ B|` for every `T ⊆ A`, then `G` has a near-perfect matching
(obtained by applying Hall's theorem to the bipartite spanning subgraph `G.between A B`). -/
theorem hasNearPerfectMatching_of_isEquipartition {V : Type*} [Finite V] {G : SimpleGraph V}
    {A B : Set V} (hAB : IsEquipartition A B)
    (hHall : ∀ T ⊆ A, T.ncard ≤ (extNeighborSet G T ∩ B).ncard) :
    HasNearPerfectMatching G := by
  have hbip : ∀ ⦃u v : V⦄, (G.between A B).Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) :=
    fun _ _ h ↦ h.2
  have hH : HasNearPerfectMatching (G.between A B) := by
    rw [hasNearPerfectMatching_iff_forall_subset_ncard_le hAB hbip]
    intro T hTA
    have heq : extNeighborSet (G.between A B) T = extNeighborSet G T ∩ B := by
      ext v
      simp only [mem_extNeighborSet, between_adj, Set.mem_inter_iff]
      constructor
      · rintro ⟨hvT, u, huT, hadj, (⟨_, hvB⟩ | ⟨huB, _⟩)⟩
        · exact ⟨⟨hvT, u, huT, hadj⟩, hvB⟩
        · exact False.elim (Set.disjoint_left.mp hAB.1 (hTA huT) huB)
      · rintro ⟨⟨hvT, u, huT, hadj⟩, hvB⟩
        exact ⟨hvT, u, huT, hadj, Or.inl ⟨hTA huT, hvB⟩⟩
    rw [heq]
    exact hHall T hTA
  exact hH.mono G.between_le

/-! ### 3. Clique matchings, canonical `S_r(G)` / `S(G)`, and deterministic chromatic bounds -/

/-- A family `M : Finset (Finset V)` is a `K_r`-matching in `G` if its members are pairwise
vertex-disjoint `r`-cliques of `G`. -/
def IsCliqueMatching {V : Type*} (r : ℕ) (G : SimpleGraph V) (M : Finset (Finset V)) : Prop :=
  (M : Set (Finset V)).PairwiseDisjoint id ∧ ∀ t ∈ M, G.IsNClique r t

/-- Unfolding lemma for `IsCliqueMatching`. -/
theorem isCliqueMatching_def {V : Type*} (r : ℕ) (G : SimpleGraph V) (M : Finset (Finset V)) :
    IsCliqueMatching r G M ↔
      (M : Set (Finset V)).PairwiseDisjoint id ∧ ∀ t ∈ M, G.IsNClique r t := Iff.rfl

/-- The empty family is always a `K_r`-matching. -/
@[simp]
theorem isCliqueMatching_empty {V : Type*} (r : ℕ) (G : SimpleGraph V) :
    IsCliqueMatching r G ∅ :=
  ⟨by simp, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩

/-- Subset closure of `IsCliqueMatching`. -/
theorem IsCliqueMatching.subset {V : Type*} {r : ℕ} {G : SimpleGraph V}
    {M₁ M₂ : Finset (Finset V)} (h : IsCliqueMatching r G M₂) (hsub : M₁ ⊆ M₂) :
    IsCliqueMatching r G M₁ :=
  ⟨h.1.subset (Finset.coe_subset.mpr hsub), fun t ht ↦ h.2 t (hsub ht)⟩

/-- Subgraph monotonicity of `IsCliqueMatching`. -/
theorem IsCliqueMatching.mono {V : Type*} {r : ℕ} {G H : SimpleGraph V}
    {M : Finset (Finset V)} (hGH : G ≤ H) (h : IsCliqueMatching r G M) :
    IsCliqueMatching r H M :=
  ⟨h.1, fun t ht ↦ (h.2 t ht).mono hGH⟩

/-- Cardinality of the vertex union of a `K_r`-matching equals `r * #M`. -/
theorem IsCliqueMatching.card_biUnion {V : Type*} [DecidableEq V] {r : ℕ} {G : SimpleGraph V}
    {M : Finset (Finset V)} (h : IsCliqueMatching r G M) :
    #(M.biUnion id) = r * #M := by
  rw [Finset.card_biUnion h.1]
  have hsum : ∑ t ∈ M, #(id t) = ∑ _ ∈ M, r :=
    Finset.sum_congr rfl fun t ht ↦ (h.2 t ht).card_eq
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]

/-- A triangle-matching in `G` is a `K_3`-matching (`IsCliqueMatching 3 G M`). -/
abbrev IsTriangleMatching {V : Type*} (G : SimpleGraph V) (M : Finset (Finset V)) : Prop :=
  IsCliqueMatching 3 G M

/-- Unfolding lemma for `IsTriangleMatching`. -/
theorem isTriangleMatching_def {V : Type*} (G : SimpleGraph V) (M : Finset (Finset V)) :
    IsTriangleMatching G M ↔ IsCliqueMatching 3 G M := Iff.rfl

/-- The empty family is a triangle-matching. -/
theorem isTriangleMatching_empty {V : Type*} (G : SimpleGraph V) :
    IsTriangleMatching G ∅ :=
  isCliqueMatching_empty 3 G

/-- Maximum cardinality of a `K_r`-matching in a finite simple graph `G`. -/
noncomputable def maxCliqueMatchingSize {V : Type*} [Fintype V] (r : ℕ) (G : SimpleGraph V) :
    ℕ := by
  classical
  exact ((G.cliqueFinset r).powerset.filter (IsCliqueMatching r G)).sup Finset.card

/-- Unfolding lemma for `maxCliqueMatchingSize`. -/
theorem maxCliqueMatchingSize_def {V : Type*} [Fintype V] [DecidableEq V] (r : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidablePred (IsCliqueMatching r G)] :
    maxCliqueMatchingSize r G =
      ((G.cliqueFinset r).powerset.filter (IsCliqueMatching r G)).sup Finset.card := by
  classical
  unfold maxCliqueMatchingSize
  convert rfl

/-- Any `K_r`-matching `M` in `G` has `#M ≤ maxCliqueMatchingSize r G`. -/
theorem IsCliqueMatching.card_le_maxCliqueMatchingSize {V : Type*} [Fintype V] {r : ℕ}
    {G : SimpleGraph V} {M : Finset (Finset V)} (h : IsCliqueMatching r G M) :
    #M ≤ maxCliqueMatchingSize r G := by
  classical
  unfold maxCliqueMatchingSize
  refine Finset.le_sup (f := Finset.card) ?_
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun t ht ↦ G.mem_cliqueFinset_iff.mpr (h.2 t ht), h⟩

/-- Existence of a `K_r`-matching achieving `maxCliqueMatchingSize r G`. -/
theorem exists_isCliqueMatching_card_eq_maxCliqueMatchingSize {V : Type*} [Fintype V]
    (r : ℕ) (G : SimpleGraph V) :
    ∃ M : Finset (Finset V), IsCliqueMatching r G M ∧ #M = maxCliqueMatchingSize r G := by
  classical
  let F := (G.cliqueFinset r).powerset.filter (IsCliqueMatching r G)
  have hne : F.Nonempty := ⟨∅, by simp [F]⟩
  obtain ⟨M, hMF, hMsup⟩ := Finset.exists_mem_eq_sup F hne Finset.card
  have heq : maxCliqueMatchingSize r G = F.sup Finset.card := rfl
  exact ⟨M, (Finset.mem_filter.mp hMF).2, hMsup.symm.trans heq.symm⟩

/-- For `2 ≤ r`, the edgeless graph has `maxCliqueMatchingSize r ⊥ = 0`. -/
@[simp, grind =]
theorem maxCliqueMatchingSize_bot {V : Type*} [Fintype V] {r : ℕ} (hr : 2 ≤ r) :
    maxCliqueMatchingSize r (⊥ : SimpleGraph V) = 0 := by
  obtain ⟨M, hM, hcard⟩ :=
    exists_isCliqueMatching_card_eq_maxCliqueMatchingSize r (⊥ : SimpleGraph V)
  have hempty : M = ∅ := by
    ext t
    simp only [Finset.notMem_empty, iff_false]
    intro ht
    exact cliqueFree_bot hr t (hM.2 t ht)
  rw [← hcard, hempty, Finset.card_empty]

/-- On an empty vertex type, `maxCliqueMatchingSize r G = 0` for `1 ≤ r`. -/
@[simp]
theorem maxCliqueMatchingSize_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V] {r : ℕ}
    (hr : 1 ≤ r) (G : SimpleGraph V) :
    maxCliqueMatchingSize r G = 0 := by
  obtain ⟨M, hM, hcard⟩ := exists_isCliqueMatching_card_eq_maxCliqueMatchingSize r G
  have hempty : M = ∅ := by
    ext t
    simp only [Finset.notMem_empty, iff_false]
    intro ht
    have hc := (hM.2 t ht).card_eq
    rw [Finset.eq_empty_of_isEmpty t, Finset.card_empty] at hc
    omega
  rw [← hcard, hempty, Finset.card_empty]

/-- Monotonicity of `maxCliqueMatchingSize` under subgraph inclusion `G ≤ H`. -/
@[gcongr]
theorem maxCliqueMatchingSize_mono {V : Type*} [Fintype V] (r : ℕ) {G H : SimpleGraph V}
    (hGH : G ≤ H) : maxCliqueMatchingSize r G ≤ maxCliqueMatchingSize r H := by
  obtain ⟨M, hM, hcard⟩ := exists_isCliqueMatching_card_eq_maxCliqueMatchingSize r G
  rw [← hcard]
  exact (hM.mono hGH).card_le_maxCliqueMatchingSize

private lemma maxCliqueMatchingSize_le_of_iso {V W : Type*} [Fintype V] [Fintype W] (r : ℕ)
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    maxCliqueMatchingSize r G ≤ maxCliqueMatchingSize r H := by
  classical
  obtain ⟨M, hM, hcard⟩ := exists_isCliqueMatching_card_eq_maxCliqueMatchingSize r G
  let emb : Finset V ↪ Finset W :=
    ⟨Finset.map f.toEquiv.toEmbedding, Finset.map_injective _⟩
  have hM' : IsCliqueMatching r H (M.map emb) := by
    refine ⟨?_, ?_⟩
    · intro s hs t ht hne
      rw [Finset.mem_coe, Finset.mem_map] at hs ht
      obtain ⟨s₀, hs₀, rfl⟩ := hs
      obtain ⟨t₀, ht₀, rfl⟩ := ht
      have hdisj := hM.1 hs₀ ht₀ (fun h ↦ hne (congrArg emb h))
      exact Finset.disjoint_left.mpr fun x hx hy ↦ by
        simp only [id_eq, emb, Function.Embedding.coeFn_mk, Finset.mem_map,
          RelIso.coe_fn_toEquiv] at hx hy
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨b, hb, hab⟩ := hy
        exact Finset.disjoint_left.mp hdisj ha (f.injective hab ▸ hb)
    · intro t ht
      rw [Finset.mem_map] at ht
      obtain ⟨s₀, hs₀, rfl⟩ := ht
      have hcl := hM.2 s₀ hs₀
      refine ⟨?_, by simp [emb, hcl.card_eq]⟩
      intro x hx y hy hxy
      simp only [emb, Function.Embedding.coeFn_mk, Finset.coe_map,
        RelIso.coe_fn_toEquiv, Set.mem_image] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact f.map_rel_iff.mpr (hcl.isClique ha hb (fun hab ↦ hxy (congrArg f hab)))
  rw [← hcard, ← Finset.card_map emb]
  exact hM'.card_le_maxCliqueMatchingSize

/-- Graph isomorphisms preserve `maxCliqueMatchingSize`. -/
theorem maxCliqueMatchingSize_eq_of_iso {V W : Type*} [Fintype V] [Fintype W] (r : ℕ)
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    maxCliqueMatchingSize r G = maxCliqueMatchingSize r H :=
  le_antisymm (maxCliqueMatchingSize_le_of_iso r e) (maxCliqueMatchingSize_le_of_iso r e.symm)

/-- Total vertex bound: `r * maxCliqueMatchingSize r G ≤ Fintype.card V`. -/
theorem mul_maxCliqueMatchingSize_le_card {V : Type*} [Fintype V] (r : ℕ) (G : SimpleGraph V) :
    r * maxCliqueMatchingSize r G ≤ Fintype.card V := by
  classical
  obtain ⟨M, hM, hcard⟩ := exists_isCliqueMatching_card_eq_maxCliqueMatchingSize r G
  rw [← hcard, ← hM.card_biUnion]
  exact Finset.card_le_univ _

/-- Maximum triangle-matching size `s(G)` in a finite simple graph `G`. -/
noncomputable def maxTriangleMatchingSize {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  maxCliqueMatchingSize 3 G

/-- Unfolding lemma for `maxTriangleMatchingSize`. -/
theorem maxTriangleMatchingSize_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    maxTriangleMatchingSize G = maxCliqueMatchingSize 3 G := rfl

/-- In the edgeless graph, `maxTriangleMatchingSize ⊥ = 0`. -/
@[simp, grind =]
theorem maxTriangleMatchingSize_bot {V : Type*} [Fintype V] :
    maxTriangleMatchingSize (⊥ : SimpleGraph V) = 0 :=
  maxCliqueMatchingSize_bot (by decide)

/-- On an empty vertex type, `maxTriangleMatchingSize G = 0`. -/
@[simp]
theorem maxTriangleMatchingSize_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V]
    (G : SimpleGraph V) : maxTriangleMatchingSize G = 0 :=
  maxCliqueMatchingSize_of_isEmpty (by decide) G

/-- Any triangle-matching in `G` has cardinality at most `maxTriangleMatchingSize G`. -/
theorem IsTriangleMatching.card_le_maxTriangleMatchingSize {V : Type*} [Fintype V]
    {G : SimpleGraph V} {M : Finset (Finset V)} (h : IsTriangleMatching G M) :
    #M ≤ maxTriangleMatchingSize G :=
  IsCliqueMatching.card_le_maxCliqueMatchingSize h

/-- Existence of a triangle-matching achieving `maxTriangleMatchingSize G`. -/
theorem exists_isTriangleMatching_card_eq_maxTriangleMatchingSize {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    ∃ M : Finset (Finset V), IsTriangleMatching G M ∧ #M = maxTriangleMatchingSize G :=
  exists_isCliqueMatching_card_eq_maxCliqueMatchingSize 3 G

/-- Subgraph monotonicity of `maxTriangleMatchingSize`. -/
@[gcongr, mono]
theorem maxTriangleMatchingSize_mono {V : Type*} [Fintype V] {G H : SimpleGraph V}
    (hGH : G ≤ H) : maxTriangleMatchingSize G ≤ maxTriangleMatchingSize H :=
  maxCliqueMatchingSize_mono 3 hGH

/-- Graph isomorphisms preserve `maxTriangleMatchingSize`. -/
theorem maxTriangleMatchingSize_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    maxTriangleMatchingSize G = maxTriangleMatchingSize H :=
  maxCliqueMatchingSize_eq_of_iso 3 e

/-- `3 * maxTriangleMatchingSize G ≤ Fintype.card V`. -/
theorem three_mul_maxTriangleMatchingSize_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    3 * maxTriangleMatchingSize G ≤ Fintype.card V :=
  mul_maxCliqueMatchingSize_le_card 3 G

/-- `maxTriangleMatchingSize G` is bounded above by `G.triangleCount`. -/
theorem maxTriangleMatchingSize_le_triangleCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    maxTriangleMatchingSize G ≤ G.triangleCount := by
  obtain ⟨M, hM, hcard⟩ := exists_isTriangleMatching_card_eq_maxTriangleMatchingSize G
  rw [← hcard, G.triangleCount_def]
  exact Finset.card_le_card fun t ht ↦ G.mem_cliqueFinset_iff.mpr (hM.2 t ht)

/-- Classical version of `maxTriangleMatchingSize G ≤ #(G.cliqueFinset 3)`. -/
theorem maxTriangleMatchingSize_le_card_cliqueFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    maxTriangleMatchingSize G ≤ #(G.cliqueFinset 3) :=
  maxTriangleMatchingSize_le_triangleCount G

/-- Measurability of `(maxTriangleMatchingSize G : ℝ)` on `SimpleGraph V`. -/
@[fun_prop]
theorem measurable_maxTriangleMatchingSize_real {V : Type*} [Fintype V] :
    Measurable (fun G : SimpleGraph V ↦ (maxTriangleMatchingSize G : ℝ)) :=
  measurable_of_fintype_simpleGraph _

/-- Bochner integrability of `(maxTriangleMatchingSize G : ℝ)` under `G(V, p)`. -/
theorem integrable_maxTriangleMatchingSize_binomialRandom {V : Type*} [Fintype V]
    (p : unitInterval) :
    Integrable (fun G : SimpleGraph V ↦ (maxTriangleMatchingSize G : ℝ)) G(V, p) :=
  integrable_binomialRandom_of_finite _ p

/-- `MemLp` membership of `(maxTriangleMatchingSize G : ℝ)` under `G(V, p)`. -/
theorem memLp_maxTriangleMatchingSize_binomialRandom {V : Type*} [Fintype V]
    (q : ℝ≥0∞) (p : unitInterval) :
    MemLp (fun G : SimpleGraph V ↦ (maxTriangleMatchingSize G : ℝ)) q G(V, p) :=
  memLp_binomialRandom_of_finite _ q p

/-- **Vertex Lipschitz bound for `maxTriangleMatchingSize`**: if `G₁` and `G₂` agree on all pairs
of vertices not involving `v₀`, then `maxTriangleMatchingSize` changes by at most `1`. -/
theorem maxTriangleMatchingSize_le_succ_of_adj_eq_off_vertex {V : Type*} [Fintype V]
    {G₁ G₂ : SimpleGraph V} (v₀ : V)
    (hoff : ∀ u w : V, u ≠ v₀ → w ≠ v₀ → (G₁.Adj u w ↔ G₂.Adj u w)) :
    maxTriangleMatchingSize G₁ ≤ maxTriangleMatchingSize G₂ + 1 := by
  classical
  obtain ⟨M, hM, hcard⟩ := exists_isTriangleMatching_card_eq_maxTriangleMatchingSize G₁
  let M' := M.filter (v₀ ∉ ·)
  have hM' : IsTriangleMatching G₂ M' := by
    refine ⟨hM.1.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)), fun t ht ↦ ?_⟩
    obtain ⟨htM, hv₀t⟩ := Finset.mem_filter.mp ht
    have hcl := hM.2 t htM
    refine ⟨?_, hcl.card_eq⟩
    intro u hu w hw huw
    exact (hoff u w (fun h ↦ hv₀t (h ▸ hu)) (fun h ↦ hv₀t (h ▸ hw))).mp (hcl.isClique hu hw huw)
  have hhit_le : #(M.filter (v₀ ∈ ·)) ≤ 1 := by
    rw [Finset.card_le_one_iff]
    intro t₁ t₂ ht₁ ht₂
    obtain ⟨ht₁M, hv₁⟩ := Finset.mem_filter.mp ht₁
    obtain ⟨ht₂M, hv₂⟩ := Finset.mem_filter.mp ht₂
    by_contra hne
    exact Finset.disjoint_left.mp (hM.1 ht₁M ht₂M hne) hv₁ hv₂
  have hpart : #(M.filter (v₀ ∈ ·)) + #M' = #M :=
    Finset.card_filter_add_card_filter_not (v₀ ∈ ·)
  have hle := hM'.card_le_maxTriangleMatchingSize
  omega

/-- Integer Vertex Lipschitz inequality `|s(G₁) - s(G₂)| ≤ 1` when `G₁` and `G₂` agree outside
a single vertex `v₀`. -/
theorem abs_sub_maxTriangleMatchingSize_int_le_one {V : Type*} [Fintype V]
    {G₁ G₂ : SimpleGraph V} (v₀ : V)
    (hoff : ∀ u w : V, u ≠ v₀ → w ≠ v₀ → (G₁.Adj u w ↔ G₂.Adj u w)) :
    |(maxTriangleMatchingSize G₁ : ℤ) - (maxTriangleMatchingSize G₂ : ℤ)| ≤ 1 := by
  have h1 := maxTriangleMatchingSize_le_succ_of_adj_eq_off_vertex v₀ hoff
  have h2 := maxTriangleMatchingSize_le_succ_of_adj_eq_off_vertex v₀
    (fun u w hu hw ↦ (hoff u w hu hw).symm)
  rw [abs_le]
  omega

/-- Real Vertex Lipschitz inequality `|s(G₁) - s(G₂)| ≤ 1` when `G₁` and `G₂` agree outside
a single vertex `v₀`. -/
theorem abs_sub_maxTriangleMatchingSize_real_le_one {V : Type*} [Fintype V]
    {G₁ G₂ : SimpleGraph V} (v₀ : V)
    (hoff : ∀ u w : V, u ≠ v₀ → w ≠ v₀ → (G₁.Adj u w ↔ G₂.Adj u w)) :
    |(maxTriangleMatchingSize G₁ : ℝ) - (maxTriangleMatchingSize G₂ : ℝ)| ≤ 1 := by
  have hint := abs_sub_maxTriangleMatchingSize_int_le_one v₀ hoff
  exact_mod_cast hint

/-- **Sprinkling / subgraph triangle-difference bound**: `s(G) ≤ s(H) + |K₃(G) \ K₃(H)|`. -/
theorem maxTriangleMatchingSize_le_add_card_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    {H G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj] :
    maxTriangleMatchingSize G ≤
      maxTriangleMatchingSize H + #(G.cliqueFinset 3 \ H.cliqueFinset 3) := by
  obtain ⟨M, hM, hcard⟩ := exists_isTriangleMatching_card_eq_maxTriangleMatchingSize G
  let M' := M ∩ H.cliqueFinset 3
  have hM' : IsTriangleMatching H M' := by
    refine ⟨hM.1.subset (Finset.coe_subset.mpr Finset.inter_subset_left), fun t ht ↦ ?_⟩
    exact H.mem_cliqueFinset_iff.mp (Finset.mem_inter.mp ht).2
  have hsub : M \ H.cliqueFinset 3 ⊆ G.cliqueFinset 3 \ H.cliqueFinset 3 := by
    intro t ht
    rw [Finset.mem_sdiff] at ht ⊢
    exact ⟨G.mem_cliqueFinset_iff.mpr (hM.2 t ht.1), ht.2⟩
  have hcard_sdiff : #(M \ H.cliqueFinset 3) ≤ #(G.cliqueFinset 3 \ H.cliqueFinset 3) :=
    Finset.card_le_card hsub
  have hpart : #(M \ H.cliqueFinset 3) + #M' = #M :=
    Finset.card_sdiff_add_card_inter M (H.cliqueFinset 3)
  have hle := hM'.card_le_maxTriangleMatchingSize
  omega

/-- The number `y(G)` of triangles in a finite simple graph `G` that share at least one vertex
with another distinct triangle of `G`. -/
noncomputable def interTriangleCount {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact #((G.cliqueFinset 3).filter fun t ↦
    ∃ t' ∈ G.cliqueFinset 3, t' ≠ t ∧ (t ∩ t').Nonempty)

/-- Unfolding lemma for `interTriangleCount`. -/
theorem interTriangleCount_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    interTriangleCount G = #((G.cliqueFinset 3).filter fun t ↦
      ∃ t' ∈ G.cliqueFinset 3, t' ≠ t ∧ (t ∩ t').Nonempty) := by
  classical
  unfold interTriangleCount
  convert rfl

/-- In the edgeless graph, `interTriangleCount ⊥ = 0`. -/
@[simp, grind =]
theorem interTriangleCount_bot {V : Type*} [Fintype V] :
    interTriangleCount (⊥ : SimpleGraph V) = 0 := by
  classical
  rw [interTriangleCount_def, (cliqueFree_bot (by decide : 2 ≤ 3)).cliqueFinset,
    Finset.filter_empty, Finset.card_empty]

/-- **Isolated-triangle lower bound (`x(G) ≤ s(G) + y(G)`)**. -/
theorem card_cliqueFinset_three_le_maxTriangleMatchingSize_add_interTriangleCount
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    #(G.cliqueFinset 3) ≤ maxTriangleMatchingSize G + interTriangleCount G := by
  let P : Finset V → Prop := fun t ↦ ∃ t' ∈ G.cliqueFinset 3, t' ≠ t ∧ (t ∩ t').Nonempty
  let _ : DecidablePred P := Classical.decPred P
  let M_iso := (G.cliqueFinset 3).filter (fun t ↦ ¬ P t)
  have hM_iso : IsTriangleMatching G M_iso := by
    refine ⟨?_, fun t ht ↦ G.mem_cliqueFinset_iff.mp (Finset.mem_filter.mp ht).1⟩
    intro t₁ ht₁ t₂ ht₂ hne
    rw [Finset.mem_coe, Finset.mem_filter] at ht₁ ht₂
    rw [Function.onFun, id_def, Finset.disjoint_iff_inter_eq_empty,
      ← Finset.not_nonempty_iff_eq_empty]
    intro hnonemp
    exact ht₁.2 ⟨t₂, ht₂.1, hne.symm, hnonemp⟩
  have hpart : #((G.cliqueFinset 3).filter P) + #M_iso = #(G.cliqueFinset 3) :=
    Finset.card_filter_add_card_filter_not P
  have heq_inter : #((G.cliqueFinset 3).filter P) = interTriangleCount G := by
    rw [interTriangleCount_def]
    congr! 2
  have hle := hM_iso.card_le_maxTriangleMatchingSize
  omega

/-- Version of `x(G) ≤ s(G) + y(G)` phrased with `G.triangleCount`. -/
theorem triangleCount_le_maxTriangleMatchingSize_add_interTriangleCount
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.triangleCount ≤ maxTriangleMatchingSize G + interTriangleCount G := by
  rw [G.triangleCount_def]
  exact card_cliqueFinset_three_le_maxTriangleMatchingSize_add_interTriangleCount G

/-- Canonical deterministic vertex set `S_r(G)` on `Fin n`: the colexicographically minimum
vertex union `M.biUnion id` among all `K_r`-matchings `M` of `G` achieving the maximum size. -/
noncomputable def maxCliqueMatchingVerts {n : ℕ} (r : ℕ) (G : SimpleGraph (Fin n)) :
    Finset (Fin n) := by
  classical
  let F : Finset (Colex (Finset (Fin n))) :=
    (((G.cliqueFinset r).powerset.filter fun M ↦
      IsCliqueMatching r G M ∧ #M = maxCliqueMatchingSize r G).image
        (fun M ↦ toColex (M.biUnion id)))
  exact if hF : F.Nonempty then ofColex (F.min' hF) else ∅

/-- Unfolding characterization: there exists a maximum-size `K_r`-matching of `G` whose vertex
union equals `maxCliqueMatchingVerts r G`, and it is colex-minimal among all such unions. -/
theorem exists_isCliqueMatching_biUnion_eq_maxCliqueMatchingVerts {n : ℕ} (r : ℕ)
    (G : SimpleGraph (Fin n)) :
    (∃ M : Finset (Finset (Fin n)),
      IsCliqueMatching r G M ∧ #M = maxCliqueMatchingSize r G ∧
        M.biUnion id = maxCliqueMatchingVerts r G) ∧
    (∀ M : Finset (Finset (Fin n)),
      IsCliqueMatching r G M → #M = maxCliqueMatchingSize r G →
        toColex (maxCliqueMatchingVerts r G) ≤ toColex (M.biUnion id)) := by
  classical
  let Mset := (G.cliqueFinset r).powerset.filter fun M ↦
    IsCliqueMatching r G M ∧ #M = maxCliqueMatchingSize r G
  let F : Finset (Colex (Finset (Fin n))) := Mset.image (fun M ↦ toColex (M.biUnion id))
  obtain ⟨M₀, hM₀, hcard₀⟩ := exists_isCliqueMatching_card_eq_maxCliqueMatchingSize r G
  have hM₀_mem : M₀ ∈ Mset := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun t ht ↦ G.mem_cliqueFinset_iff.mpr (hM₀.2 t ht), hM₀, hcard₀⟩
  have hF : F.Nonempty := ⟨toColex (M₀.biUnion id), Finset.mem_image_of_mem _ hM₀_mem⟩
  have hdef : maxCliqueMatchingVerts r G = ofColex (F.min' hF) := by
    unfold maxCliqueMatchingVerts
    simp only [F, Mset, hF, ↓reduceDIte]
  constructor
  · have hmin_mem : F.min' hF ∈ F := Finset.min'_mem F hF
    obtain ⟨M, hM_mem, hMeq⟩ := Finset.mem_image.mp hmin_mem
    obtain ⟨_, hM_match, hM_card⟩ := Finset.mem_filter.mp hM_mem
    refine ⟨M, hM_match, hM_card, ?_⟩
    rw [hdef, ← hMeq, ofColex_toColex]
  · intro M hM hcard
    have hM_mem : M ∈ Mset := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun t ht ↦ G.mem_cliqueFinset_iff.mpr (hM.2 t ht), hM, hcard⟩
    rw [hdef, toColex_ofColex]
    exact Finset.min'_le F _ (Finset.mem_image_of_mem _ hM_mem)

/-- Unfolding lemma for `maxCliqueMatchingVerts`. -/
theorem maxCliqueMatchingVerts_def {n : ℕ} (r : ℕ) (G : SimpleGraph (Fin n)) :
    ∃ M : Finset (Finset (Fin n)),
      IsCliqueMatching r G M ∧ #M = maxCliqueMatchingSize r G ∧
        M.biUnion id = maxCliqueMatchingVerts r G :=
  (exists_isCliqueMatching_biUnion_eq_maxCliqueMatchingVerts r G).1

/-- Cardinality of `maxCliqueMatchingVerts r G` equals `r * maxCliqueMatchingSize r G`. -/
@[simp, grind =]
theorem card_maxCliqueMatchingVerts {n r : ℕ} (G : SimpleGraph (Fin n)) :
    #(maxCliqueMatchingVerts r G) = r * maxCliqueMatchingSize r G := by
  obtain ⟨M, hM, hcard, hbi⟩ := maxCliqueMatchingVerts_def r G
  rw [← hbi, hM.card_biUnion, hcard]

/-- For `2 ≤ r`, `maxCliqueMatchingVerts r ⊥ = ∅`. -/
@[simp]
theorem maxCliqueMatchingVerts_bot {n r : ℕ} (hr : 2 ≤ r) :
    maxCliqueMatchingVerts r (⊥ : SimpleGraph (Fin n)) = ∅ := by
  rw [← Finset.card_eq_zero, card_maxCliqueMatchingVerts, maxCliqueMatchingSize_bot hr, mul_zero]

/-- Canonical deterministic vertex set `S(G)` of a maximum-size triangle-matching of `G` on
`Fin n`. -/
noncomputable def maxTriangleMatchingVerts {n : ℕ} (G : SimpleGraph (Fin n)) :
    Finset (Fin n) :=
  maxCliqueMatchingVerts 3 G

/-- Unfolding lemma for `maxTriangleMatchingVerts`. -/
theorem maxTriangleMatchingVerts_def {n : ℕ} (G : SimpleGraph (Fin n)) :
    maxTriangleMatchingVerts G = maxCliqueMatchingVerts 3 G := rfl

/-- Existence of a maximum-size triangle-matching whose vertex union is
`maxTriangleMatchingVerts G`. -/
theorem exists_isTriangleMatching_biUnion_eq_maxTriangleMatchingVerts {n : ℕ}
    (G : SimpleGraph (Fin n)) :
    ∃ M : Finset (Finset (Fin n)),
      IsTriangleMatching G M ∧ #M = maxTriangleMatchingSize G ∧
        M.biUnion id = maxTriangleMatchingVerts G :=
  maxCliqueMatchingVerts_def 3 G

/-- `#(maxTriangleMatchingVerts G) = 3 * maxTriangleMatchingSize G`. -/
@[simp, grind =]
theorem card_maxTriangleMatchingVerts {n : ℕ} (G : SimpleGraph (Fin n)) :
    #(maxTriangleMatchingVerts G) = 3 * maxTriangleMatchingSize G :=
  card_maxCliqueMatchingVerts G

/-- `maxTriangleMatchingVerts ⊥ = ∅`. -/
@[simp]
theorem maxTriangleMatchingVerts_bot {n : ℕ} :
    maxTriangleMatchingVerts (⊥ : SimpleGraph (Fin n)) = ∅ :=
  maxCliqueMatchingVerts_bot (by decide)

/-- Every vertex in `maxTriangleMatchingVerts G` belongs to a `3`-clique of `G`. -/
theorem mem_maxTriangleMatchingVerts_imp_exists_is3Clique {n : ℕ} {G : SimpleGraph (Fin n)}
    {v : Fin n} (hv : v ∈ maxTriangleMatchingVerts G) :
    ∃ t : Finset (Fin n), G.IsNClique 3 t ∧ v ∈ t := by
  obtain ⟨M, hM, _, hbi⟩ := exists_isTriangleMatching_biUnion_eq_maxTriangleMatchingVerts G
  rw [← hbi, Finset.mem_biUnion] at hv
  obtain ⟨t, htM, hvt⟩ := hv
  exact ⟨t, hM.2 t htM, hvt⟩

/-- Induced remainder graph `G - S_r(G)` on `{v : Fin n // v ∉ maxCliqueMatchingVerts r G}`. -/
noncomputable def remainderCliqueGraph {n : ℕ} (r : ℕ) (G : SimpleGraph (Fin n)) :
    SimpleGraph {v : Fin n // v ∉ maxCliqueMatchingVerts r G} :=
  G.induce ((maxCliqueMatchingVerts r G : Set (Fin n))ᶜ)

/-- Unfolding lemma for `remainderCliqueGraph`. -/
theorem remainderCliqueGraph_def {n : ℕ} (r : ℕ) (G : SimpleGraph (Fin n)) :
    remainderCliqueGraph r G = G.induce ((maxCliqueMatchingVerts r G : Set (Fin n))ᶜ) := rfl

/-- Adjacency in `remainderCliqueGraph r G`. -/
@[simp, grind =]
theorem remainderCliqueGraph_adj {n : ℕ} (r : ℕ) (G : SimpleGraph (Fin n))
    (u v : {x : Fin n // x ∉ maxCliqueMatchingVerts r G}) :
    (remainderCliqueGraph r G).Adj u v ↔ G.Adj u.1 v.1 := Iff.rfl

/-- Induced remainder graph `G - S(G)` after removing the vertices of the canonical largest
triangle-matching of `G`. -/
noncomputable def remainderGraph {n : ℕ} (G : SimpleGraph (Fin n)) :
    SimpleGraph {v : Fin n // v ∉ maxTriangleMatchingVerts G} :=
  remainderCliqueGraph 3 G

/-- Unfolding lemma for `remainderGraph`. -/
theorem remainderGraph_def {n : ℕ} (G : SimpleGraph (Fin n)) :
    remainderGraph G = G.induce ((maxTriangleMatchingVerts G : Set (Fin n))ᶜ) := rfl

/-- Adjacency in `remainderGraph G`. -/
@[simp, grind =]
theorem remainderGraph_adj {n : ℕ} (G : SimpleGraph (Fin n))
    (u v : {x : Fin n // x ∉ maxTriangleMatchingVerts G}) :
    (remainderGraph G).Adj u v ↔ G.Adj u.1 v.1 := Iff.rfl

/-- The remainder graph `G - S_r(G)` is `K_r`-free. -/
theorem cliqueFree_remainderCliqueGraph {n : ℕ} {r : ℕ} (hr : 1 ≤ r)
    (G : SimpleGraph (Fin n)) :
    (remainderCliqueGraph r G).CliqueFree r := by
  classical
  intro t ht
  rw [remainderCliqueGraph_def, isNClique_induce_iff] at ht
  obtain ⟨M, hM, hcard, hbi⟩ := maxCliqueMatchingVerts_def r G
  let emb : {v : Fin n // v ∉ maxCliqueMatchingVerts r G} ↪ Fin n := Function.Embedding.subtype _
  let t' : Finset (Fin n) := t.map emb
  have ht'_disj : ∀ s ∈ M, Disjoint s t' := by
    intro s hs
    refine Finset.disjoint_right.mpr fun x hxt' hxs ↦ ?_
    rw [Finset.mem_map] at hxt'
    obtain ⟨⟨y, hynot⟩, _, rfl⟩ := hxt'
    apply hynot
    rw [← hbi, Finset.mem_biUnion]
    exact ⟨s, hs, hxs⟩
  have ht'_notMem : t' ∉ M := by
    intro ht'M
    have hdisj := ht'_disj t' ht'M
    rw [Finset.disjoint_self_iff_empty] at hdisj
    have hct' : #t' = r := ht.card_eq
    rw [hdisj, Finset.card_empty] at hct'
    omega
  have hM_ins : IsCliqueMatching r G (insert t' M) := by
    refine ⟨?_, fun s hs ↦ ?_⟩
    · rw [Finset.coe_insert]
      exact hM.1.insert fun s hs _ ↦ (ht'_disj s hs).symm
    · rcases Finset.mem_insert.mp hs with rfl | hsM
      · exact ht
      · exact hM.2 s hsM
  have hle := hM_ins.card_le_maxCliqueMatchingSize
  rw [Finset.card_insert_of_notMem ht'_notMem, hcard] at hle
  omega

/-- The remainder graph `G - S(G)` is triangle-free (`CliqueFree 3`). -/
theorem cliqueFree_three_remainderGraph {n : ℕ} (G : SimpleGraph (Fin n)) :
    (remainderGraph G).CliqueFree 3 :=
  cliqueFree_remainderCliqueGraph (by decide) G

/-- **Deterministic chromatic upper bound**: if the remainder graph `G - S(G)` has a near-perfect
matching, then `Gᶜ` is colorable in `(n - s(G) + 1) / 2` colors. -/
theorem colorable_compl_of_hasNearPerfectMatching_remainderGraph {n : ℕ}
    {G : SimpleGraph (Fin n)} (hM : HasNearPerfectMatching (remainderGraph G)) :
    Gᶜ.Colorable ((n - maxTriangleMatchingSize G + 1) / 2) := by
  classical
  obtain ⟨M, hM_tri, hM_card, hM_bi⟩ :=
    exists_isTriangleMatching_biUnion_eq_maxTriangleMatchingVerts G
  have hrem_card : Fintype.card {v : Fin n // v ∉ maxTriangleMatchingVerts G} =
      n - 3 * maxTriangleMatchingSize G := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe,
      card_maxTriangleMatchingVerts]
  have hcol_rem : (remainderGraph G)ᶜ.Colorable
      ((n - 3 * maxTriangleMatchingSize G + 1) / 2) := by
    have hc := hM.colorable_compl
    rwa [hrem_card] at hc
  obtain ⟨C_rem⟩ := hcol_rem
  let k_rem := (n - 3 * maxTriangleMatchingSize G + 1) / 2
  have hex_tri : ∀ v : {x : Fin n // x ∈ maxTriangleMatchingVerts G},
      ∃ t : {t // t ∈ M}, v.1 ∈ t.1 := by
    intro ⟨v, hv⟩
    rw [← hM_bi, Finset.mem_biUnion] at hv
    obtain ⟨t, htM, hvt⟩ := hv
    exact ⟨⟨t, htM⟩, hvt⟩
  let C : Gᶜ.Coloring ({t // t ∈ M} ⊕ Fin k_rem) :=
    Coloring.mk
      (fun v ↦ if hv : v ∈ maxTriangleMatchingVerts G
        then Sum.inl (hex_tri ⟨v, hv⟩).choose
        else Sum.inr (C_rem ⟨v, hv⟩))
      (by
        intro u v hadj heq
        rw [compl_adj] at hadj
        obtain ⟨hne, hnotadj⟩ := hadj
        by_cases hu : u ∈ maxTriangleMatchingVerts G <;>
          by_cases hv : v ∈ maxTriangleMatchingVerts G
        · simp only [hu, hv, ↓reduceDIte, Sum.inl.injEq] at heq
          let t := (hex_tri ⟨v, hv⟩).choose
          have hu_t : u ∈ t.1 := by
            have hu_mem : u ∈ (hex_tri ⟨u, hu⟩).choose.1 := (hex_tri ⟨u, hu⟩).choose_spec
            rwa [heq] at hu_mem
          have hv_t : v ∈ t.1 := (hex_tri ⟨v, hv⟩).choose_spec
          exact hnotadj ((hM_tri.2 t.1 t.2).isClique hu_t hv_t hne)
        · simp [hu, hv] at heq
        · simp [hu, hv] at heq
        · simp only [hu, hv, ↓reduceDIte, Sum.inr.injEq] at heq
          have hadj_rem : (remainderGraph G)ᶜ.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
            rw [compl_adj]
            exact ⟨Subtype.coe_ne_coe.mp hne, hnotadj⟩
          exact C_rem.valid hadj_rem heq)
  have h3s : 3 * maxTriangleMatchingSize G ≤ n := by
    simpa [Fintype.card_fin] using three_mul_maxTriangleMatchingSize_le_card G
  have htot : Fintype.card ({t // t ∈ M} ⊕ Fin k_rem) =
      (n - maxTriangleMatchingSize G + 1) / 2 := by
    rw [Fintype.card_sum, Fintype.card_coe, hM_card, Fintype.card_fin]
    omega
  exact htot ▸ C.colorable

/-- Upper bound on `chromaticNum Gᶜ` when `remainderGraph G` has a near-perfect matching. -/
theorem chromaticNum_compl_le_of_hasNearPerfectMatching_remainderGraph {n : ℕ}
    {G : SimpleGraph (Fin n)} (hM : HasNearPerfectMatching (remainderGraph G)) :
    chromaticNum Gᶜ ≤ (n - maxTriangleMatchingSize G + 1) / 2 :=
  (chromaticNum_le_iff_colorable Gᶜ).mpr
    (colorable_compl_of_hasNearPerfectMatching_remainderGraph hM)

private lemma nat_r_le_two_add_ite_add_choose_four (r : ℕ) :
    r + (if 4 ≤ r then 1 else 0) ≤
      2 + (if 3 ≤ r then 1 else 0) + 2 * r.choose 4 := by
  match r with
  | 0 | 1 | 2 | 3 => decide
  | r + 4 =>
    have hch : r + 1 ≤ (r + 4).choose 4 := by
      induction r with
      | zero => decide
      | succ m ihm =>
        have hstep : (m + 1 + 4).choose 4 = (m + 4).choose 3 + (m + 4).choose 4 :=
          Nat.choose_succ_succ (m + 4) 3
        have hpos : 1 ≤ (m + 4).choose 3 := Nat.choose_pos (by omega)
        omega
    have h3 : (if 3 ≤ r + 4 then 1 else 0) = 1 := by simp
    have h4 : (if 4 ≤ r + 4 then 1 else 0) = 1 := by simp
    omega

/-- **Deterministic chromatic lower bound** (unconditional for every `G : SimpleGraph (Fin n)`):
`(n - maxTriangleMatchingSize G + 1) / 2 ≤ chromaticNum Gᶜ + #(G.cliqueFinset 4)`. -/
theorem div_two_le_chromaticNum_compl_add_cliqueCount {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    (n - maxTriangleMatchingSize G + 1) / 2 ≤ chromaticNum Gᶜ + #(G.cliqueFinset 4) := by
  let k := chromaticNum Gᶜ
  obtain ⟨C⟩ := colorable_chromaticNum Gᶜ
  let cls : Fin k → Finset (Fin n) := fun i ↦ Finset.univ.filter (fun v ↦ C v = i)
  have hcls_disj : (Set.univ : Set (Fin k)).PairwiseDisjoint cls := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun v hvi hvj ↦ hij ?_
    rw [Finset.mem_filter] at hvi hvj
    exact hvi.2.symm.trans hvj.2
  have hcls_clique : ∀ i : Fin k, G.IsClique (cls i : Set (Fin n)) := by
    intro i u hu v hv huv
    rw [Finset.mem_coe, Finset.mem_filter] at hu hv
    by_contra hnotadj
    exact C.valid ⟨huv, hnotadj⟩ (hu.2.trans hv.2.symm)
  have hsum_card : ∑ i : Fin k, #(cls i) = n := by
    have hbi : Finset.univ.biUnion cls = Finset.univ := by ext v; simp [cls]
    rw [← Finset.card_biUnion (fun i _ j _ hij ↦ hcls_disj trivial trivial hij), hbi,
      Finset.card_fin]
  let I3 : Finset (Fin k) := Finset.univ.filter (fun i ↦ 3 ≤ #(cls i))
  have hex3 : ∀ i : I3, ∃ t : Finset (Fin n), t ⊆ cls i.1 ∧ #t = 3 :=
    fun i ↦ Finset.exists_subset_card_eq (Finset.mem_filter.mp i.2).2
  let pick3 : I3 → Finset (Fin n) := fun i ↦ (hex3 i).choose
  have hpick3_sub : ∀ i : I3, pick3 i ⊆ cls i.1 := fun i ↦ (hex3 i).choose_spec.1
  have hpick3_card : ∀ i : I3, #(pick3 i) = 3 := fun i ↦ (hex3 i).choose_spec.2
  have hpick3_inj : Function.Injective pick3 := by
    intro i j hij
    by_contra hne
    have hdisj := hcls_disj trivial trivial (Subtype.coe_ne_coe.mpr hne)
    have hemp : pick3 i = ∅ := by
      rw [← Finset.disjoint_self_iff_empty]
      exact hdisj.mono (hpick3_sub i) (hij ▸ hpick3_sub j)
    have hc := hpick3_card i
    rw [hemp, Finset.card_empty] at hc
    omega
  let M3 : Finset (Finset (Fin n)) := Finset.univ.image pick3
  have hM3 : IsTriangleMatching G M3 := by
    refine ⟨?_, ?_⟩
    · intro s hs t ht hst
      rw [Finset.mem_coe, Finset.mem_image] at hs ht
      obtain ⟨i, _, rfl⟩ := hs
      obtain ⟨j, _, rfl⟩ := ht
      have hij : i.1 ≠ j.1 := fun h ↦ hst (congrArg pick3 (Subtype.ext h))
      exact (hcls_disj trivial trivial hij).mono (hpick3_sub i) (hpick3_sub j)
    · intro t ht
      rw [Finset.mem_image] at ht
      obtain ⟨i, _, rfl⟩ := ht
      exact ⟨(hcls_clique i.1).subset (Finset.coe_subset.mpr (hpick3_sub i)), hpick3_card i⟩
  have hI3_le : #I3 ≤ maxTriangleMatchingSize G := by
    have hcard_M3 : #M3 = #I3 := by
      rw [Finset.card_image_of_injective _ hpick3_inj, Finset.card_univ, Fintype.card_coe]
    rw [← hcard_M3]
    exact hM3.card_le_maxTriangleMatchingSize
  have h4_sub : Finset.univ.biUnion (fun i : Fin k ↦ (cls i).powersetCard 4) ⊆
      G.cliqueFinset 4 := by
    intro t ht
    rw [Finset.mem_biUnion] at ht
    obtain ⟨i, _, hti⟩ := ht
    rw [Finset.mem_powersetCard] at hti
    exact G.mem_cliqueFinset_iff.mpr
      ⟨(hcls_clique i).subset (Finset.coe_subset.mpr hti.1), hti.2⟩
  have h4_disj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
      (fun i : Fin k ↦ (cls i).powersetCard 4) := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun t hti htj ↦ ?_
    rw [Finset.mem_powersetCard] at hti htj
    have hemp : t = ∅ := by
      rw [← Finset.disjoint_self_iff_empty]
      exact (hcls_disj trivial trivial hij).mono hti.1 htj.1
    rw [hemp, Finset.card_empty] at hti
    omega
  have hsum_choose4 : ∑ i : Fin k, (#(cls i)).choose 4 ≤ #(G.cliqueFinset 4) := by
    calc
      ∑ i : Fin k, (#(cls i)).choose 4
        = ∑ i : Fin k, #((cls i).powersetCard 4) :=
          Finset.sum_congr rfl fun i _ ↦ (Finset.card_powersetCard 4 (cls i)).symm
      _ = #(Finset.univ.biUnion (fun i : Fin k ↦ (cls i).powersetCard 4)) :=
          (Finset.card_biUnion (fun i _ j _ hij ↦ h4_disj (by simp) (by simp) hij)).symm
      _ ≤ #(G.cliqueFinset 4) := Finset.card_le_card h4_sub
  have hpt : ∑ i : Fin k, (#(cls i) + if 4 ≤ #(cls i) then 1 else 0) ≤
      ∑ i : Fin k, (2 + (if 3 ≤ #(cls i) then 1 else 0) + 2 * (#(cls i)).choose 4) :=
    Finset.sum_le_sum fun i _ ↦ nat_r_le_two_add_ite_add_choose_four #(cls i)
  have hsum_3 : (∑ i : Fin k, if 3 ≤ #(cls i) then 1 else 0) = #I3 := by simp [I3]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, ← Finset.mul_sum] at hpt
  rw [hsum_card, hsum_3] at hpt
  have h4_le_sum4 : (∑ i : Fin k, if 4 ≤ #(cls i) then 1 else 0) ≤
      ∑ i : Fin k, (#(cls i)).choose 4 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases h4 : 4 ≤ #(cls i)
    · have hch : 1 ≤ (#(cls i)).choose 4 := Nat.choose_pos h4
      simp [h4, hch]
    · simp [h4]
  omega

/-- Classical wrapper for `div_two_le_chromaticNum_compl_add_cliqueCount`. -/
theorem div_two_le_chromaticNum_compl_of_cliqueFree_four {n : ℕ} {G : SimpleGraph (Fin n)}
    (hK4 : G.CliqueFree 4) :
    (n - maxTriangleMatchingSize G + 1) / 2 ≤ chromaticNum Gᶜ := by
  classical
  have h := div_two_le_chromaticNum_compl_add_cliqueCount G
  rw [hK4.cliqueFinset, Finset.card_empty, add_zero] at h
  exact h

/-- **Exact deterministic chromatic formula** when `G` is `K₄`-free and `G - S(G)` admits a
near-perfect matching: `chromaticNum Gᶜ = (n - maxTriangleMatchingSize G + 1) / 2`. -/
theorem chromaticNum_compl_eq_of_cliqueFree_four {n : ℕ} {G : SimpleGraph (Fin n)}
    (hK4 : G.CliqueFree 4) (hM : HasNearPerfectMatching (remainderGraph G)) :
    chromaticNum Gᶜ = (n - maxTriangleMatchingSize G + 1) / 2 :=
  le_antisymm
    (chromaticNum_compl_le_of_hasNearPerfectMatching_remainderGraph hM)
    (div_two_le_chromaticNum_compl_of_cliqueFree_four hK4)

private lemma nat_ceil_sub_div_two {a b : ℕ} (hb : b ≤ a) :
    ⌈((a : ℝ) - (b : ℝ)) / 2⌉₊ = (a - b + 1) / 2 := by
  have hsub : (a : ℝ) - (b : ℝ) = ((a - b : ℕ) : ℝ) := (Nat.cast_sub hb).symm
  rw [hsub]
  set m := a - b
  by_cases hm : m = 0
  · rw [hm]; norm_num
  · refine (Nat.ceil_eq_iff (by omega)).mpr ⟨?_, ?_⟩
    · have hnat : 2 * ((m + 1) / 2 - 1) < m := by omega
      have hreal : (2 : ℝ) * (((m + 1) / 2 - 1 : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast hnat
      linarith
    · have hnat : m ≤ 2 * ((m + 1) / 2) := by omega
      have hreal : (m : ℝ) ≤ (2 : ℝ) * (((m + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith

/-- Exact `ℕ∞` chromatic number formula `χ(Gᶜ) = ⌈(n - s(G)) / 2⌉₊` when `G` is `K₄`-free and
`G - S(G)` has a near-perfect matching. -/
theorem chromaticNumber_compl_eq_ceil_two {n : ℕ} {G : SimpleGraph (Fin n)}
    (hK4 : G.CliqueFree 4) (hM : HasNearPerfectMatching (remainderGraph G)) :
    Gᶜ.chromaticNumber = (⌈((n : ℝ) - (maxTriangleMatchingSize G : ℝ)) / 2⌉₊ : ℕ∞) := by
  have hs_le : maxTriangleMatchingSize G ≤ n := by
    have h3 := three_mul_maxTriangleMatchingSize_le_card G
    rw [Fintype.card_fin] at h3
    omega
  rw [← natCast_chromaticNum, chromaticNum_compl_eq_of_cliqueFree_four hK4 hM,
    nat_ceil_sub_div_two hs_le]

/-- Exact `ℕ∞` chromatic number formula `χ(Gᶜ) = ⌈(3n - |S(G)|) / 6⌉₊` when `G` is `K₄`-free and
`G - S(G)` has a near-perfect matching. -/
theorem chromaticNumber_compl_eq_ceil_six {n : ℕ} {G : SimpleGraph (Fin n)}
    (hK4 : G.CliqueFree 4) (hM : HasNearPerfectMatching (remainderGraph G)) :
    Gᶜ.chromaticNumber =
      (⌈(3 * (n : ℝ) - (#(maxTriangleMatchingVerts G) : ℝ)) / 6⌉₊ : ℕ∞) := by
  rw [chromaticNumber_compl_eq_ceil_two hK4 hM, card_maxTriangleMatchingVerts, Nat.cast_mul,
    Nat.cast_ofNat]
  congr 2
  ring

end Papers.arxiv_2405_13914
