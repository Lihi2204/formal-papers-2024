module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tithi Dwary, K. V. Krishna,
   "Word-Representability of Graphs with respect to Split Recomposition", arXiv:2401.01954 (v1),
   https://arxiv.org/abs/2401.01954. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.WordRepresentable.Basic
public import PaperLib.Combinatorics.WordRepresentable.Comparability
public import Papers.arxiv_2401_01954.SplitDecompositionTree
public import Papers.arxiv_2401_01954.ParityGraphs
public import Papers.arxiv_2401_01954.PrnIrreducibleRecomposition

/-!
# Bridge to Canonical `PaperLib` Word-Representability Carriers

This module establishes exact equivalences between the paper-internal word-representability and
permutation-representation predicates of `Papers.arxiv_2401_01954` and the canonical reusable
carriers in `PaperLib.Combinatorics.WordRepresentable.{Basic,Comparability}`, and restates the
headline theorems of Tithi Dwary and K. V. Krishna, *Word-Representability of Graphs with respect
to Split Recomposition* (`arXiv:2401.01954v1`), directly on those canonical carriers using
standard Lean axioms.

## Main declarations

- **Part 1 — Exact equivalences with canonical `PaperLib` carriers**:
  - `Papers.arxiv_2401_01954.alternates_iff_alternatesIn`,
    `Papers.arxiv_2401_01954.isKUniform_iff_list_isKUniform`,
    `Papers.arxiv_2401_01954.isWordRepresentedBy_iff_wordRepresents`,
    `Papers.arxiv_2401_01954.isKWordRepresentable_iff_canonical`,
    `Papers.arxiv_2401_01954.isWordRepresentable_iff_canonical`,
    `Papers.arxiv_2401_01954.repNumber_eq_repNum`.
  - `Papers.arxiv_2401_01954.isPermutationWord_iff_isPermWord`,
    `Papers.arxiv_2401_01954.isPermutationallyRepresentable_iff_isPermKRepresentable`,
    `Papers.arxiv_2401_01954.prn_eq_permRepNum`,
    `Papers.arxiv_2401_01954.prn_eq_zero_of_isEmpty`,
    `Papers.arxiv_2401_01954.permRepNum_eq_one_of_isEmpty`.
  - `Papers.arxiv_2401_01954.crownGraphIsoCanonical`: graph isomorphism between the paper's
    crown graph carrier and `SimpleGraph.crownGraph n`.
- **Part 2 — Headline paper results on canonical `PaperLib` carriers**:
  - `Papers.arxiv_2401_01954.splitCompLeft_isWordRepresentable_canonical`,
    `Papers.arxiv_2401_01954.splitCompRight_isWordRepresentable_canonical`,
    `Papers.arxiv_2401_01954.isKWordRepresentable_splitRecomp_canonical`,
    `Papers.arxiv_2401_01954.repNum_splitRecomp`,
    `Papers.arxiv_2401_01954.SplitDecompTree.AllLeavesCanonicalWordRepresentable`,
    `Papers.arxiv_2401_01954.SplitDecompTree.maxLeafRepNum`,
    `Papers.arxiv_2401_01954.SplitDecompTree.isWordRepresentable_iff_canonical`,
    `Papers.arxiv_2401_01954.SplitDecompTree.repNum_eq`,
    `Papers.arxiv_2401_01954.SplitDecompTree.HasNonCanonicalWordRepresentablePerfectLeaf`,
    `Papers.arxiv_2401_01954.not_isWordRepresentable_iff_exists_prime_component_canonical`,
    `Papers.arxiv_2401_01954.IsParityGraph.isWordRepresentable_canonical`.
  - `Papers.arxiv_2401_01954.permRepNum_edgeJoin`,
    `Papers.arxiv_2401_01954.permRepNum_splitRecomp_of_source_sink`,
    `Papers.arxiv_2401_01954.permRepNum_splitRecomp_of_bipartite`,
    `Papers.arxiv_2401_01954.permRepNum_splitRecomp_of_allAdjacent`,
    `Papers.arxiv_2401_01954.main_charc_permRepNum`,
    `Papers.arxiv_2401_01954.permRepNum_pendantExt`.
  - `Papers.arxiv_2401_01954.isKPrnIrreducible_iff_permRepNum`,
    `Papers.arxiv_2401_01954.isPrnIrreducible_canonical_crownGraph`,
    `Papers.arxiv_2401_01954.permRepNum_evenCycle`,
    `Papers.arxiv_2401_01954.permRepNum_splitRecomp_irreducible`,
    `Papers.arxiv_2401_01954.permRepNum_splitRecomp_canonical_crownGraph`,
    `Papers.arxiv_2401_01954.permRepNum_splitRecomp_evenCycle`.

## Source correspondence

Using the `llncs` per-environment numbering of `paper.tex`:
- **Remark 2** (`\label{Remark_i}`, line 116):
  `splitCompLeft_isWordRepresentable_canonical`, `splitCompRight_isWordRepresentable_canonical`.
- **Theorem 1** (`\label{Theorem_1}`, line 120): `isKWordRepresentable_splitRecomp_canonical`.
- **Corollary 1** (line 138): `repNum_splitRecomp`.
- **Theorem 2** (`\label{Theorem_2}`, line 148):
  `SplitDecompTree.isWordRepresentable_iff_canonical`, `SplitDecompTree.repNum_eq`.
- **Corollary 2** (`\label{perfectgraphs}`, line 154):
  `not_isWordRepresentable_iff_exists_prime_component_canonical`.
- **Corollary 3** (`\label{parity_graphs}`, line 161):
  `IsParityGraph.isWordRepresentable_canonical`.
- **Theorem 5** (`\label{lemma_4}`, line 352): `permRepNum_edgeJoin`.
- **Theorem 6** (`\label{theorem_7}`, line 395): `permRepNum_splitRecomp_of_source_sink`.
- **Corollary 5** (`\label{coro_3}`, line 439): `permRepNum_splitRecomp_of_bipartite`.
- **Theorem 7** (`\label{th_all_adjacent}`, line 505): `permRepNum_splitRecomp_of_allAdjacent`.
- **Theorem 10** (`\label{main_charc}`, line 559): `main_charc_permRepNum`.
- **Corollary 6** (line 575): `permRepNum_pendantExt`.
- **Definition 1** (line 597): `isKPrnIrreducible_iff_permRepNum`.
- **Example 3** (line 606): `isPrnIrreducible_canonical_crownGraph`.
- **Example 4** (line 610): `permRepNum_evenCycle`.
- **Theorem 11** (`\label{theorem_8}`, line 633): `permRepNum_splitRecomp_irreducible`.
- **Example 5** (line 678): `permRepNum_splitRecomp_canonical_crownGraph`.
- **Example 6** (line 682): `permRepNum_splitRecomp_evenCycle`.
-/

public section

namespace Papers.arxiv_2401_01954

open SimpleGraph

/-! ### Part 1: Exact Equivalences with Canonical `PaperLib` Carriers -/

section CanonicalEquivalences

private lemma subword_pair_eq_filter {V : Type*} [DecidableEq V] (w : List V) (a b : V) :
    subword w {a, b} = w.filter (fun x ↦ decide (x = a ∨ x = b)) := by
  rw [subword_def]
  refine List.filter_congr fun x _ ↦ ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]

private lemma two_le_length_of_mem_pair {V : Type*} {u : List V} {a b : V}
    (hab : a ≠ b) (ha : a ∈ u) (hb : b ∈ u) : 2 ≤ u.length := by
  cases u with
  | nil => simp at ha
  | cons x xs =>
    cases xs with
    | nil =>
      simp only [List.mem_singleton] at ha hb
      exact absurd (ha.trans hb.symm) hab
    | cons y ys => simp

/-- Exact equivalence between the paper's alternation predicate `Alternates` and the canonical
`List.AlternatesIn`. -/
theorem alternates_iff_alternatesIn {V : Type*} {w : List V} {a b : V} :
    Alternates w a b ↔ w.AlternatesIn a b := by
  classical
  rw [alternates_def, List.alternatesIn_iff_filter, ← subword_pair_eq_filter]
  refine ⟨fun ⟨hab, ha, hb, hch⟩ ↦ ?_, fun ⟨hlen, hch⟩ ↦ ?_⟩
  · refine ⟨two_le_length_of_mem_pair hab ?_ ?_, hch⟩
    · exact mem_subword_iff.mpr ⟨ha, Or.inl rfl⟩
    · exact mem_subword_iff.mpr ⟨hb, Or.inr rfl⟩
  · have halt : w.AlternatesIn a b := by
      rw [List.alternatesIn_iff_filter, ← subword_pair_eq_filter]
      exact ⟨hlen, hch⟩
    exact ⟨halt.ne, halt.mem_left, halt.mem_right, hch⟩

/-- Exact equivalence between the paper's $k$-uniform word predicate `IsKUniform` and the canonical
`List.IsKUniform`. -/
theorem isKUniform_iff_list_isKUniform {V : Type*} {w : List V} {k : ℕ} :
    IsKUniform w k ↔ w.IsKUniform k := by
  classical
  rw [isKUniform_iff, List.isKUniform_iff_count]

/-- Exact equivalence between `IsWordRepresentedBy` and the canonical `SimpleGraph.WordRepresents`.
-/
theorem isWordRepresentedBy_iff_wordRepresents {V : Type*} {G : SimpleGraph V} {w : List V} :
    IsWordRepresentedBy G w ↔ G.WordRepresents w := by
  rw [SimpleGraph.wordRepresents_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun a b ↦ imp_congr_right fun _ ↦ ?_
  rw [alternates_iff_alternatesIn]

/-- Exact equivalence between `IsKWordRepresentable` and the canonical
`SimpleGraph.IsKWordRepresentable`. -/
theorem isKWordRepresentable_iff_canonical {V : Type*} {G : SimpleGraph V} {k : ℕ} :
    IsKWordRepresentable G k ↔ G.IsKWordRepresentable k := by
  rw [SimpleGraph.isKWordRepresentable_iff]
  refine and_congr_right fun _ ↦ exists_congr fun w ↦ ?_
  rw [isKUniform_iff_list_isKUniform, isWordRepresentedBy_iff_wordRepresents]

/-- On finite vertex types, `IsWordRepresentable` is equivalent to the canonical
`SimpleGraph.IsWordRepresentable` (via the existence of a $k$-uniform representing word). -/
theorem isWordRepresentable_iff_canonical {V : Type*} [Finite V] {G : SimpleGraph V} :
    IsWordRepresentable G ↔ G.IsWordRepresentable := by
  rw [SimpleGraph.isWordRepresentable_iff]
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ (isKWordRepresentable_iff_canonical.mpr hk).isWordRepresentable⟩
  obtain ⟨k, hk⟩ := h.exists_isKWordRepresentable
  exact ⟨k, isKWordRepresentable_iff_canonical.mp hk⟩

/-- On every finite vertex type (including empty vertex types and non-word-representable graphs),
the paper's `repNumber` coincides identically with the canonical `SimpleGraph.repNum`. -/
theorem repNumber_eq_repNum {V : Type*} [Finite V] (G : SimpleGraph V) :
    repNumber G = G.repNum := by
  by_cases hG : IsWordRepresentable G
  · have hG' : G.IsWordRepresentable := isWordRepresentable_iff_canonical.mp hG
    refine le_antisymm ?_ ?_
    · exact (repNumber_le_iff hG).mpr
        (isKWordRepresentable_iff_canonical.mpr hG'.exists_isKWordRepresentable_repNum)
    · exact hG'.repNum_le_iff.mpr
        (isKWordRepresentable_iff_canonical.mp (isKWordRepresentable_repNumber hG))
  · have hG' : ¬ G.IsWordRepresentable := fun h ↦ hG (isWordRepresentable_iff_canonical.mpr h)
    have hrep_zero : repNumber G = 0 := by
      classical
      have hn : ¬ ∃ k, IsKWordRepresentable G k := fun ⟨_, hk⟩ ↦ hG hk.isWordRepresentable
      exact dite_eq_right fun h ↦ absurd h hn
    have htop : G.repNumENat = ⊤ := by
      rw [SimpleGraph.repNumENat_def]
      simp only [iInf_eq_top]
      intro k hk
      exact absurd ⟨k, hk⟩ hG'
    rw [hrep_zero, SimpleGraph.repNum_def, htop, ENat.toNat_top]

/-- Exact equivalence between `IsPermutationWord` and the canonical `List.IsPermWord`. -/
theorem isPermutationWord_iff_isPermWord {V : Type*} {p : List V} :
    IsPermutationWord V p ↔ p.IsPermWord := by
  rw [List.isPermWord_iff]
  rfl

/-- For every `k ≥ 1`, `IsPermutationallyRepresentable G k` is equivalent to the canonical
`SimpleGraph.IsPermKRepresentable k`. -/
theorem isPermutationallyRepresentable_iff_isPermKRepresentable {V : Type*}
    {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k) :
    IsPermutationallyRepresentable G k ↔ G.IsPermKRepresentable k := by
  rw [SimpleGraph.isPermKRepresentable_iff]
  refine ⟨fun ⟨ps, hperm, hrep⟩ ↦ ⟨hk, ps, fun i ↦ (isPermutationWord_iff_isPermWord).mp (hperm i),
      isWordRepresentedBy_iff_wordRepresents.mp hrep⟩,
    fun ⟨_, ps, hperm, hrep⟩ ↦ ⟨ps, fun i ↦ (isPermutationWord_iff_isPermWord).mpr (hperm i),
      isWordRepresentedBy_iff_wordRepresents.mpr hrep⟩⟩

/-- On an empty vertex type, `prn G = 0` because `IsPermutationallyRepresentable G 0` holds
vacuously. -/
theorem prn_eq_zero_of_isEmpty {V : Type*} [IsEmpty V] (G : SimpleGraph V) :
    prn G = 0 := by
  have h0 : IsPermutationallyRepresentable G 0 :=
    ⟨Fin.elim0, fun i ↦ Fin.elim0 i,
      ⟨fun v ↦ IsEmpty.elim ‹IsEmpty V› v, fun a ↦ IsEmpty.elim ‹IsEmpty V› a⟩⟩
  exact Nat.eq_zero_of_le_zero h0.prn_le

/-- On an empty vertex type, the canonical `SimpleGraph.permRepNum` equals `1` because
`SimpleGraph.IsPermKRepresentable` requires `1 ≤ k` and the unique graph equals `⊤`. -/
theorem permRepNum_eq_one_of_isEmpty {V : Type*} [IsEmpty V] (G : SimpleGraph V) :
    G.permRepNum = 1 := by
  have htop : G = ⊤ := by
    ext a
    exact IsEmpty.elim ‹IsEmpty V› a
  rw [htop]
  exact SimpleGraph.permRepNum_top

/-- On every nonempty vertex type (including non-comparability graphs, where both equal `0`),
`prn G` coincides identically with the canonical `SimpleGraph.permRepNum`. The `[Nonempty V]`
hypothesis is sharp: when `IsEmpty V`, `prn G = 0` whereas `G.permRepNum = 1`. -/
theorem prn_eq_permRepNum {V : Type*} [Nonempty V] (G : SimpleGraph V) :
    prn G = G.permRepNum := by
  by_cases hex : ∃ k, IsPermutationallyRepresentable G k
  · have hperm : G.IsPermRepresentable := by
      obtain ⟨k, hk⟩ := hex
      exact ⟨k, (isPermutationallyRepresentable_iff_isPermKRepresentable hk.pos).mp hk⟩
    refine le_antisymm ?_ ?_
    · exact (prn_le_iff hex).mpr
        ((isPermutationallyRepresentable_iff_isPermKRepresentable hperm.one_le_permRepNum).mpr
          hperm.exists_isPermKRepresentable_permRepNum)
    · exact hperm.permRepNum_le_iff.mpr
        ((isPermutationallyRepresentable_iff_isPermKRepresentable (prn_pos hex)).mp
          (isPermutationallyRepresentable_prn hex))
  · have hperm : ¬ G.IsPermRepresentable := by
      rintro ⟨k, hk⟩
      exact hex ⟨k, (isPermutationallyRepresentable_iff_isPermKRepresentable hk.1).mpr hk⟩
    have htop : G.permRepNumENat = ⊤ := by
      rw [SimpleGraph.permRepNumENat_def]
      simp only [iInf_eq_top]
      intro k hk
      exact absurd ⟨k, hk⟩ hperm
    rw [prn_eq_zero_of_not_exists hex, SimpleGraph.permRepNum_def, htop, ENat.toNat_top]

/-- Graph isomorphism between the paper's crown graph `crownGraph n` on `Order.StandardExample n`
and the canonical crown graph `SimpleGraph.crownGraph n` on `Fin 2 × Fin n`. -/
def crownGraphIsoCanonical (n : ℕ) : crownGraph n ≃g SimpleGraph.crownGraph n :=
  (SimpleGraph.crownGraphIsoComparabilityStandardExample n).symm

@[simp]
theorem crownGraphIsoCanonical_atom (n : ℕ) (i : Fin n) :
    crownGraphIsoCanonical n (Order.StandardExample.atom i) = (0, i) :=
  SimpleGraph.crownGraphIsoComparabilityStandardExample_symm_atom n i

@[simp]
theorem crownGraphIsoCanonical_coatom (n : ℕ) (j : Fin n) :
    crownGraphIsoCanonical n (Order.StandardExample.coatom j) = (1, j) :=
  SimpleGraph.crownGraphIsoComparabilityStandardExample_symm_coatom n j

@[simp]
theorem crownGraphIsoCanonical_symm_zero (n : ℕ) (i : Fin n) :
    (crownGraphIsoCanonical n).symm (0, i) = Order.StandardExample.atom i :=
  SimpleGraph.crownGraphIsoComparabilityStandardExample_zero n i

@[simp]
theorem crownGraphIsoCanonical_symm_one (n : ℕ) (j : Fin n) :
    (crownGraphIsoCanonical n).symm (1, j) = Order.StandardExample.coatom j :=
  SimpleGraph.crownGraphIsoComparabilityStandardExample_one n j

end CanonicalEquivalences

/-! ### Part 2: Headline Paper Theorems on Canonical `PaperLib` Carriers -/

section CanonicalWordRepresentability

/-- If a connected graph `G` is word-representable in the canonical
`SimpleGraph.IsWordRepresentable` sense, then its left split component `splitCompLeft G V₁ V₂` is
also word-representable. -/
theorem splitCompLeft_isWordRepresentable_canonical {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (hG : G.IsWordRepresentable) {V₁ V₂ : Set V} (h : IsSplit G V₁ V₂) :
    (splitCompLeft G V₁ V₂).IsWordRepresentable := by
  obtain ⟨k, hk⟩ := hG
  obtain ⟨b₀, hb₀⟩ := h.openNeighbors_left_nonempty hconn
  exact ⟨k, isKWordRepresentable_iff_canonical.mp
    ((isKWordRepresentable_iff_canonical.mpr hk).of_embedding
      ((splitCompLeft_iso_induce h hb₀).toEmbedding.trans (Embedding.induce _)))⟩

/-- If a connected graph `G` is word-representable in the canonical
`SimpleGraph.IsWordRepresentable` sense, then its right split component `splitCompRight G V₁ V₂`
is also word-representable. -/
theorem splitCompRight_isWordRepresentable_canonical {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (hG : G.IsWordRepresentable) {V₁ V₂ : Set V} (h : IsSplit G V₁ V₂) :
    (splitCompRight G V₁ V₂).IsWordRepresentable :=
  splitCompLeft_isWordRepresentable_canonical hconn hG h.symm

/-- If `G` and `G'` are both `k`-word-representable in the canonical
`SimpleGraph.IsKWordRepresentable` sense, then their split recomposition `splitRecomp G G'` is
also `k`-word-representable. -/
theorem isKWordRepresentable_splitRecomp_canonical {V V' : Type*}
    {G : SimpleGraph (V ⊕ Unit)} {G' : SimpleGraph (V' ⊕ Unit)} {k : ℕ}
    (hG : G.IsKWordRepresentable k) (hG' : G'.IsKWordRepresentable k) :
    (splitRecomp G G').IsKWordRepresentable k :=
  isKWordRepresentable_iff_canonical.mp
    ((isKWordRepresentable_iff_canonical.mpr hG).splitRecomp
      (isKWordRepresentable_iff_canonical.mpr hG'))

/-- For finite word-representable graphs `G` and `G'` whose marked vertices have nonempty
neighborhoods, the canonical representation number of `splitRecomp G G'` equals
`max G.repNum G'.repNum`. -/
theorem repNum_splitRecomp {V V' : Type*} [Finite V] [Finite V']
    {G : SimpleGraph (V ⊕ Unit)} {G' : SimpleGraph (V' ⊕ Unit)}
    (hG : G.IsWordRepresentable) (hG' : G'.IsWordRepresentable)
    (hb : ∃ b : V, G.Adj (.inl b) (.inr ()))
    (hb' : ∃ b' : V', G'.Adj (.inl b') (.inr ())) :
    (splitRecomp G G').repNum = max G.repNum G'.repNum := by
  rw [← repNumber_eq_repNum, ← repNumber_eq_repNum G, ← repNumber_eq_repNum G']
  exact repNumber_splitRecomp (isWordRepresentable_iff_canonical.mpr hG)
    (isWordRepresentable_iff_canonical.mpr hG') hb hb'

universe u

/-- Predicate asserting that every leaf component in a split-decomposition tree satisfies the
canonical `SimpleGraph.IsWordRepresentable`. -/
def SplitDecompTree.AllLeavesCanonicalWordRepresentable :
    {V : Type u} → {G : SimpleGraph V} → SplitDecompTree G → Prop
  | _, G, .leaf _ => G.IsWordRepresentable
  | _, _, .node _ _ _ left right =>
    left.AllLeavesCanonicalWordRepresentable ∧ right.AllLeavesCanonicalWordRepresentable

@[simp]
theorem SplitDecompTree.allLeavesCanonicalWordRepresentable_leaf {V : Type u}
    (G : SimpleGraph V) :
    (SplitDecompTree.leaf G).AllLeavesCanonicalWordRepresentable ↔ G.IsWordRepresentable :=
  Iff.rfl

@[simp]
theorem SplitDecompTree.allLeavesCanonicalWordRepresentable_node {V : Type u}
    {G : SimpleGraph V} (V₁ V₂ : Set V) (hsplit : IsSplit G V₁ V₂)
    (left : SplitDecompTree (splitCompLeft G V₁ V₂))
    (right : SplitDecompTree (splitCompRight G V₁ V₂)) :
    (SplitDecompTree.node V₁ V₂ hsplit left right).AllLeavesCanonicalWordRepresentable ↔
      left.AllLeavesCanonicalWordRepresentable ∧ right.AllLeavesCanonicalWordRepresentable :=
  Iff.rfl

/-- The maximum canonical representation number `SimpleGraph.repNum` over all leaf components in
a split-decomposition tree. -/
noncomputable def SplitDecompTree.maxLeafRepNum :
    {V : Type u} → {G : SimpleGraph V} → SplitDecompTree G → ℕ
  | _, G, .leaf _ => G.repNum
  | _, _, .node _ _ _ left right =>
    max left.maxLeafRepNum right.maxLeafRepNum

@[simp]
theorem SplitDecompTree.maxLeafRepNum_leaf {V : Type u} (G : SimpleGraph V) :
    (SplitDecompTree.leaf G).maxLeafRepNum = G.repNum := by
  rfl

@[simp]
theorem SplitDecompTree.maxLeafRepNum_node {V : Type u} {G : SimpleGraph V}
    (V₁ V₂ : Set V) (hsplit : IsSplit G V₁ V₂)
    (left : SplitDecompTree (splitCompLeft G V₁ V₂))
    (right : SplitDecompTree (splitCompRight G V₁ V₂)) :
    (SplitDecompTree.node V₁ V₂ hsplit left right).maxLeafRepNum =
      max left.maxLeafRepNum right.maxLeafRepNum := by
  rfl

private lemma allLeavesWordRepresentable_iff_canonical {V : Type u} [Finite V]
    {G : SimpleGraph V} (T : SplitDecompTree G) :
    T.AllLeavesWordRepresentable ↔ T.AllLeavesCanonicalWordRepresentable := by
  revert ‹Finite V›
  induction T with
  | leaf H =>
    intro _
    exact Papers.arxiv_2401_01954.isWordRepresentable_iff_canonical
  | @node V' G' V₁ V₂ hsplit left right ihL ihR =>
    intro _
    have : Finite V₁ := Subtype.finite
    have : Finite V₂ := Subtype.finite
    exact and_congr ihL ihR

private lemma maxLeafRepNumber_eq_maxLeafRepNum {V : Type u} [Finite V]
    {G : SimpleGraph V} (T : SplitDecompTree G) :
    T.maxLeafRepNumber = T.maxLeafRepNum := by
  revert ‹Finite V›
  induction T with
  | leaf H =>
    intro _
    exact repNumber_eq_repNum H
  | @node V' G' V₁ V₂ hsplit left right ihL ihR =>
    intro _
    have : Finite V₁ := Subtype.finite
    have : Finite V₂ := Subtype.finite
    exact congrArg₂ max ihL ihR

/-- A finite connected graph `G` satisfies the canonical `SimpleGraph.IsWordRepresentable` if and
only if every leaf component in a split-decomposition tree of `G` satisfies
`SimpleGraph.IsWordRepresentable`. -/
theorem SplitDecompTree.isWordRepresentable_iff_canonical {V : Type u} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (T : SplitDecompTree G) :
    G.IsWordRepresentable ↔ T.AllLeavesCanonicalWordRepresentable := by
  rw [← Papers.arxiv_2401_01954.isWordRepresentable_iff_canonical,
    T.isWordRepresentable_iff hconn, allLeavesWordRepresentable_iff_canonical]

/-- For a finite connected word-representable graph `G`, its canonical representation number
`G.repNum` equals the maximum of `H.repNum` over all leaf components `H` of any
split-decomposition tree `T` of `G`. -/
theorem SplitDecompTree.repNum_eq {V : Type u} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hG : G.IsWordRepresentable) (T : SplitDecompTree G) :
    G.repNum = T.maxLeafRepNum := by
  rw [← repNumber_eq_repNum,
    T.repNumber_eq hconn (Papers.arxiv_2401_01954.isWordRepresentable_iff_canonical.mpr hG),
    maxLeafRepNumber_eq_maxLeafRepNum]

/-- Predicate asserting that some leaf component of a split-decomposition tree is a perfect graph
that is not word-representable in the canonical `SimpleGraph.IsWordRepresentable` sense. -/
def SplitDecompTree.HasNonCanonicalWordRepresentablePerfectLeaf :
    {V : Type u} → {G : SimpleGraph V} → SplitDecompTree G → Prop
  | _, G, .leaf _ => G.IsPerfect ∧ ¬ G.IsWordRepresentable
  | _, _, .node _ _ _ left right =>
    left.HasNonCanonicalWordRepresentablePerfectLeaf ∨
      right.HasNonCanonicalWordRepresentablePerfectLeaf

@[simp]
theorem SplitDecompTree.hasNonCanonicalWordRepresentablePerfectLeaf_leaf {V : Type u}
    (G : SimpleGraph V) :
    (SplitDecompTree.leaf G).HasNonCanonicalWordRepresentablePerfectLeaf ↔
      G.IsPerfect ∧ ¬ G.IsWordRepresentable := Iff.rfl

@[simp]
theorem SplitDecompTree.hasNonCanonicalWordRepresentablePerfectLeaf_node {V : Type u}
    {G : SimpleGraph V} (V₁ V₂ : Set V) (hsplit : IsSplit G V₁ V₂)
    (left : SplitDecompTree (splitCompLeft G V₁ V₂))
    (right : SplitDecompTree (splitCompRight G V₁ V₂)) :
    (SplitDecompTree.node V₁ V₂ hsplit left right).HasNonCanonicalWordRepresentablePerfectLeaf ↔
      left.HasNonCanonicalWordRepresentablePerfectLeaf ∨
        right.HasNonCanonicalWordRepresentablePerfectLeaf := Iff.rfl

private lemma hasNonWordRepresentablePerfectLeaf_iff_canonical {V : Type u} [Finite V]
    {G : SimpleGraph V} (T : SplitDecompTree G) :
    T.HasNonWordRepresentablePerfectLeaf ↔ T.HasNonCanonicalWordRepresentablePerfectLeaf := by
  revert ‹Finite V›
  induction T with
  | leaf H =>
    intro _
    exact and_congr Iff.rfl (not_congr Papers.arxiv_2401_01954.isWordRepresentable_iff_canonical)
  | @node V' G' V₁ V₂ hsplit left right ihL ihR =>
    intro _
    have : Finite V₁ := Subtype.finite
    have : Finite V₂ := Subtype.finite
    exact or_congr ihL ihR

/-- **Corollary 2 (`\label{perfectgraphs}`, canonical carrier)**: every finite connected perfect
graph `G` admits a complete split-decomposition tree whose prime components witness failure of
canonical `SimpleGraph.IsWordRepresentable`. -/
theorem not_isWordRepresentable_iff_exists_prime_component_canonical {V : Type u} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (hperf : G.IsPerfect) :
    ∃ T : SplitDecompTree G, T.IsCompleteDecomp ∧
      (¬ G.IsWordRepresentable ↔ T.HasNonCanonicalWordRepresentablePerfectLeaf) := by
  obtain ⟨T, hT, hiff⟩ := not_isWordRepresentable_iff_exists_prime_component hconn hperf
  refine ⟨T, hT, ?_⟩
  rw [← Papers.arxiv_2401_01954.isWordRepresentable_iff_canonical, hiff,
    hasNonWordRepresentablePerfectLeaf_iff_canonical]

/-- **Corollary 3 (`\label{parity_graphs}`, canonical carrier)**: every finite parity graph is
word-representable in the canonical `SimpleGraph.IsWordRepresentable` sense. -/
theorem IsParityGraph.isWordRepresentable_canonical {V : Type u} [Finite V] {G : SimpleGraph V}
    (hpar : IsParityGraph G) : G.IsWordRepresentable :=
  Papers.arxiv_2401_01954.isWordRepresentable_iff_canonical.mp hpar.isWordRepresentable

end CanonicalWordRepresentability

section CanonicalPermutationRepresentation

/-- If `edgeJoin G G'` is a comparability graph on finite vertex types, then its canonical
permutation representation number equals `max G.permRepNum G'.permRepNum` or
`1 + max G.permRepNum G'.permRepNum`. -/
theorem permRepNum_edgeJoin {V V' : Type*} [Finite V] [Finite V']
    {G : SimpleGraph (V ⊕ Unit)} {G' : SimpleGraph (V' ⊕ Unit)}
    (hH : (edgeJoin G G').IsComparabilityGraph) :
    (edgeJoin G G').permRepNum = max G.permRepNum G'.permRepNum ∨
      (edgeJoin G G').permRepNum = 1 + max G.permRepNum G'.permRepNum := by
  rw [← prn_eq_permRepNum, ← prn_eq_permRepNum G, ← prn_eq_permRepNum G']
  exact prn_edgeJoin hH

/-- If `G` and `G'` are finite comparability graphs with active marked vertices that are source
and sink (or sink and source) in some transitive orientations, then `(splitRecomp G G').permRepNum`
equals `max G.permRepNum G'.permRepNum` or `1 + max G.permRepNum G'.permRepNum`. -/
theorem permRepNum_splitRecomp_of_source_sink {V V' : Type*} [Finite V] [Finite V']
    {G : SimpleGraph (V ⊕ Unit)} {G' : SimpleGraph (V' ⊕ Unit)}
    (hN : ∃ a : V, G.Adj (.inr ()) (.inl a)) (hN' : ∃ a' : V', G'.Adj (.inr ()) (.inl a'))
    (hss : (HasSourceOrientation G (.inr ()) ∧ HasSinkOrientation G' (.inr ())) ∨
      (HasSinkOrientation G (.inr ()) ∧ HasSourceOrientation G' (.inr ()))) :
    (splitRecomp G G').permRepNum = max G.permRepNum G'.permRepNum ∨
      (splitRecomp G G').permRepNum = 1 + max G.permRepNum G'.permRepNum := by
  have : Nonempty (V ⊕ V') := let ⟨a, _⟩ := hN; ⟨.inl a⟩
  rw [← prn_eq_permRepNum, ← prn_eq_permRepNum G, ← prn_eq_permRepNum G']
  exact prn_splitRecomp_of_source_sink hN hN' hss

/-- If `G` and `G'` are finite bipartite graphs with active marked vertices, then
`(splitRecomp G G').permRepNum` equals `max G.permRepNum G'.permRepNum` or
`1 + max G.permRepNum G'.permRepNum`. -/
theorem permRepNum_splitRecomp_of_bipartite {V V' : Type*} [Finite V] [Finite V']
    {G : SimpleGraph (V ⊕ Unit)} {G' : SimpleGraph (V' ⊕ Unit)}
    (hG : G.IsBipartite) (hG' : G'.IsBipartite)
    (hN : ∃ a : V, G.Adj (.inr ()) (.inl a)) (hN' : ∃ a' : V', G'.Adj (.inr ()) (.inl a')) :
    (splitRecomp G G').permRepNum = max G.permRepNum G'.permRepNum ∨
      (splitRecomp G G').permRepNum = 1 + max G.permRepNum G'.permRepNum := by
  have : Nonempty (V ⊕ V') := let ⟨a, _⟩ := hN; ⟨.inl a⟩
  rw [← prn_eq_permRepNum, ← prn_eq_permRepNum G, ← prn_eq_permRepNum G']
  exact IsBipartite.prn_splitRecomp hG hG' hN hN'

/-- If `G` and `G'` are finite comparability graphs on nonempty `V`, `V'` and at least one marked
vertex is all-adjacent, then `(splitRecomp G G').permRepNum = max G.permRepNum G'.permRepNum`. -/
theorem permRepNum_splitRecomp_of_allAdjacent {V V' : Type*} [Finite V] [Finite V']
    [Nonempty V] [Nonempty V']
    {G : SimpleGraph (V ⊕ Unit)} {G' : SimpleGraph (V' ⊕ Unit)}
    (hG : G.IsComparabilityGraph) (hG' : G'.IsComparabilityGraph)
    (hall : IsAllAdjacent G (.inr ()) ∨ IsAllAdjacent G' (.inr ())) :
    (splitRecomp G G').permRepNum = max G.permRepNum G'.permRepNum := by
  rw [← prn_eq_permRepNum, ← prn_eq_permRepNum G, ← prn_eq_permRepNum G']
  exact prn_splitRecomp_of_allAdjacent hG hG' hall

/-- If `G` and `G'` are finite connected comparability graphs ($V, V' \ne \emptyset$) and
`splitRecomp G G'` is a comparability graph, then `(splitRecomp G G').permRepNum` equals
`max G.permRepNum G'.permRepNum` or `1 + max G.permRepNum G'.permRepNum`. -/
theorem main_charc_permRepNum {V V' : Type*} [Finite V] [Finite V']
    [Nonempty V] [Nonempty V']
    {G : SimpleGraph (V ⊕ Unit)} {G' : SimpleGraph (V' ⊕ Unit)}
    (hG : G.IsComparabilityGraph) (hG' : G'.IsComparabilityGraph)
    (hG_conn : G.Connected) (hG'_conn : G'.Connected)
    (hcomp : (splitRecomp G G').IsComparabilityGraph) :
    (splitRecomp G G').permRepNum = max G.permRepNum G'.permRepNum ∨
      (splitRecomp G G').permRepNum = 1 + max G.permRepNum G'.permRepNum := by
  rw [← prn_eq_permRepNum, ← prn_eq_permRepNum G, ← prn_eq_permRepNum G']
  exact main_charc_prn hG hG' hG_conn hG'_conn hcomp

/-- If the pendant extension `pendantExt G (.inr ())` of a finite graph `G` is a comparability
graph, then its canonical permutation representation number equals `G.permRepNum` or
`1 + G.permRepNum`. -/
theorem permRepNum_pendantExt {V : Type*} [Finite V] {G : SimpleGraph (V ⊕ Unit)}
    (hGm : (pendantExt G (.inr ())).IsComparabilityGraph) :
    (pendantExt G (.inr ())).permRepNum = G.permRepNum ∨
      (pendantExt G (.inr ())).permRepNum = 1 + G.permRepNum := by
  rw [← prn_eq_permRepNum, ← prn_eq_permRepNum G]
  exact prn_pendantExt hGm

private lemma nontrivial_of_two_le_prn {V : Type*} [Finite V] (C : SimpleGraph V)
    (h : 2 ≤ prn C) : Nontrivial V := by
  by_contra hnt
  rw [not_nontrivial_iff_subsingleton] at hnt
  have htop : C = ⊤ := by
    ext u v
    cases Subsingleton.elim u v
    simp
  have hle : prn C ≤ 1 := (IsPermutationallyRepresentable.of_top htop).prn_le
  omega

private lemma nontrivial_of_two_le_permRepNum {V : Type*} [Finite V] (C : SimpleGraph V)
    (h : 2 ≤ C.permRepNum) : Nontrivial V := by
  by_contra hnt
  rw [not_nontrivial_iff_subsingleton] at hnt
  have htop : C = ⊤ := by
    ext u v
    cases Subsingleton.elim u v
    simp
  rw [htop, SimpleGraph.permRepNum_top] at h
  omega

/-- Exact characterization of `k`-prn-irreducibility (`IsKPrnIrreducible`) directly in terms of
the canonical permutation representation number `SimpleGraph.permRepNum`. -/
theorem isKPrnIrreducible_iff_permRepNum {V : Type*} [Finite V] (C : SimpleGraph V) (k : ℕ) :
    IsKPrnIrreducible C k ↔
      2 ≤ k ∧ C.IsComparabilityGraph ∧ C.permRepNum = k ∧
        ∀ a : V, (C.induce {v : V | v ≠ a}).permRepNum = k - 1 := by
  refine ⟨fun ⟨hk, hcomp, hprn, hdel⟩ ↦ ?_, fun ⟨hk, hcomp, hprn, hdel⟩ ↦ ?_⟩
  · have hnt : Nontrivial V := nontrivial_of_two_le_prn C (by omega)
    have : Nonempty V := inferInstance
    refine ⟨hk, hcomp, (prn_eq_permRepNum C).symm.trans hprn, fun a ↦ ?_⟩
    obtain ⟨b, hba⟩ := exists_ne a
    have : Nonempty {v : V | v ≠ a} := ⟨⟨b, hba⟩⟩
    exact (prn_eq_permRepNum _).symm.trans (hdel a)
  · have hnt : Nontrivial V := nontrivial_of_two_le_permRepNum C (by omega)
    have : Nonempty V := inferInstance
    refine ⟨hk, hcomp, (prn_eq_permRepNum C).trans hprn, fun a ↦ ?_⟩
    obtain ⟨b, hba⟩ := exists_ne a
    have : Nonempty {v : V | v ≠ a} := ⟨⟨b, hba⟩⟩
    exact (prn_eq_permRepNum _).trans (hdel a)

private lemma isKPrnIrreducible_of_iso {V W : Type*}
    {C : SimpleGraph V} {D : SimpleGraph W} (e : C ≃g D) {k : ℕ}
    (hC : IsKPrnIrreducible C k) : IsKPrnIrreducible D k := by
  obtain ⟨hk, hcomp, hprn, hdel⟩ := hC
  refine ⟨hk, (IsComparabilityGraph.congr e).mp hcomp, (prn_congr e).symm.trans hprn, fun a ↦ ?_⟩
  let eDel : D.induce {w : W | w ≠ a} ≃g C.induce {v : V | v ≠ e.symm a} :=
    { toEquiv :=
        { toFun := fun ⟨w, hw⟩ ↦ ⟨e.symm w, fun h ↦ hw (e.symm.injective h)⟩
          invFun := fun ⟨v, hv⟩ ↦ ⟨e v, fun h ↦ hv (by rw [← h, e.symm_apply_apply])⟩
          left_inv := fun ⟨w, _⟩ ↦ Subtype.ext (e.apply_symm_apply w)
          right_inv := fun ⟨v, _⟩ ↦ Subtype.ext (e.symm_apply_apply v) }
      map_rel_iff' := e.symm.map_rel_iff }
  exact (prn_congr eDel).trans (hdel (e.symm a))

/-- For every `n ≥ 3`, the canonical crown graph `SimpleGraph.crownGraph n` is
`n`-prn-irreducible. -/
theorem isPrnIrreducible_canonical_crownGraph {n : ℕ} (hn : 3 ≤ n) :
    IsKPrnIrreducible (SimpleGraph.crownGraph n) n :=
  isKPrnIrreducible_of_iso (crownGraphIsoCanonical n) (isPrnIrreducible_crownGraph hn)

/-- For every `n ≥ 3`, the even cycle `cycleGraph (2 * n)` has canonical permutation
representation number `3`. -/
theorem permRepNum_evenCycle {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph (2 * n)).permRepNum = 3 := by
  have : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
  rw [← prn_eq_permRepNum]
  exact prn_evenCycle hn

/-- For `k, k' ≥ 3`, if `G` and `G'` are finite connected `k`- and `k'`-prn-irreducible graphs
whose split recomposition `splitRecomp G G'` is a comparability graph, then
`(splitRecomp G G').permRepNum = max k k'`. -/
theorem permRepNum_splitRecomp_irreducible {V V' : Type*} [Finite V] [Finite V']
    {G : SimpleGraph (V ⊕ Unit)} {G' : SimpleGraph (V' ⊕ Unit)} {k k' : ℕ}
    (hk : 3 ≤ k) (hk' : 3 ≤ k')
    (hG_conn : G.Connected) (hG'_conn : G'.Connected)
    (hG : IsKPrnIrreducible G k) (hG' : IsKPrnIrreducible G' k')
    (hcomp : (splitRecomp G G').IsComparabilityGraph) :
    (splitRecomp G G').permRepNum = max k k' := by
  have hnt : Nontrivial (V ⊕ Unit) := nontrivial_of_two_le_prn G (by have := hG.2.2.1; omega)
  obtain ⟨x, hx⟩ := exists_ne (Sum.inr () : V ⊕ Unit)
  have : Nonempty (V ⊕ V') := by
    cases x with
    | inl v => exact ⟨.inl v⟩
    | inr u => cases u; exact absurd rfl hx
  rw [← prn_eq_permRepNum]
  exact hG.prn_splitRecomp hk hk' hG_conn hG'_conn hG' hcomp

private lemma nonempty_left_of_equiv_nontrivial {V W : Type*} [Nontrivial W]
    (e : V ⊕ Unit ≃ W) : Nonempty V := by
  obtain ⟨w, hw⟩ := exists_ne (e (.inr ()))
  cases hx : e.symm w with
  | inl v => exact ⟨v⟩
  | inr u =>
    cases u
    exfalso
    exact hw (by rw [← e.apply_symm_apply w, hx])

/-- For `k, k' ≥ 3`, the split recomposition of two graphs isomorphic to the canonical crown graphs
`SimpleGraph.crownGraph k` and `SimpleGraph.crownGraph k'` (with respect to any marked vertices)
has canonical permutation representation number `max k k'`. -/
theorem permRepNum_splitRecomp_canonical_crownGraph {k k' : ℕ} (hk : 3 ≤ k) (hk' : 3 ≤ k')
    {V V' : Type*} [Finite V] [Finite V']
    {G : SimpleGraph (V ⊕ Unit)} {G' : SimpleGraph (V' ⊕ Unit)}
    (hiso : G ≃g SimpleGraph.crownGraph k) (hiso' : G' ≃g SimpleGraph.crownGraph k') :
    (splitRecomp G G').permRepNum = max k k' := by
  have : Nontrivial (Fin 2 × Fin k) :=
    ⟨(0, ⟨0, by omega⟩), (1, ⟨0, by omega⟩), by simp⟩
  have hV : Nonempty V := nonempty_left_of_equiv_nontrivial hiso.toEquiv
  have : Nonempty (V ⊕ V') := ⟨.inl hV.some⟩
  rw [← prn_eq_permRepNum]
  exact prn_splitRecomp_crownGraph hk hk'
    (hiso.trans (crownGraphIsoCanonical k).symm)
    (hiso'.trans (crownGraphIsoCanonical k').symm)

/-- For `k, k' ≥ 3`, the split recomposition of two graphs isomorphic to even cycles
`cycleGraph (2 * k)` and `cycleGraph (2 * k')` (with respect to any marked vertices) has canonical
permutation representation number `3`. -/
theorem permRepNum_splitRecomp_evenCycle {k k' : ℕ} (hk : 3 ≤ k) (hk' : 3 ≤ k')
    {V V' : Type*} [Finite V] [Finite V']
    {G : SimpleGraph (V ⊕ Unit)} {G' : SimpleGraph (V' ⊕ Unit)}
    (hiso : G ≃g cycleGraph (2 * k)) (hiso' : G' ≃g cycleGraph (2 * k')) :
    (splitRecomp G G').permRepNum = 3 := by
  have : Nontrivial (Fin (2 * k)) :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  have hV : Nonempty V := nonempty_left_of_equiv_nontrivial hiso.toEquiv
  have : Nonempty (V ⊕ V') := ⟨.inl hV.some⟩
  rw [← prn_eq_permRepNum]
  exact prn_splitRecomp_evenCycle hk hk' hiso hiso'

end CanonicalPermutationRepresentation

end Papers.arxiv_2401_01954
