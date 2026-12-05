module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Joó, "Hindrance from a wasteful
   partial linkage", arXiv:2410.19583v1, https://arxiv.org/abs/2410.19583. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19583.Trails
public import PaperLib.Combinatorics.InfiniteMatching.CantorBernstein
public import PaperLib.Combinatorics.InfiniteMatroid.Hindrance
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.VertexCover

/-!
# Webs, Hindrances, Alternating Trails, and Bipartite Hindrances

Core definitions and structural APIs for webs, separators, hindrances, partial linkages,
reversed digraphs, alternating/augmenting trails, popular vs. unpopular vertices, and bipartite
hindrances for Attila Joó, *Hindrance from a wasteful partial linkage* (`arXiv:2410.19583v1`,
Sections 1, 2, and 4), formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_19583.Web`, `IsSeparator`, `IsHindrance`, `IsHindered`,
  `IsPartialLinkage`, `IsWasteful`, `PartiallyLinkedWeb`, `PartiallyLinkedWeb.hatA`,
  `PartiallyLinkedWeb.hatB`: webs, separators, hindrances, and wasteful partial linkages.
- `Papers.arxiv_2410_19583.PartiallyLinkedWeb.revDigraph`, `IsAlternatingTrail`,
  `StronglyDisjointPair`, `AreStronglyDisjoint`, `IsAugmentingTrail`, `popularSet`,
  `unpopularSet`: reversed digraph $D^*$, alternating/augmenting trails, and popular vs.
  unpopular vertices.
- `Papers.arxiv_2410_19583.IsBipartiteHindranceSet`, `IsBipartiteHindered`,
  `IsSimpleBipartiteHindranceSet`, `IsSimpleBipartiteHindered`: bipartite hindrance predicates
  with the infinite complete bipartite benchmark on `ℕ`.
- `Papers.arxiv_2410_19583.wastefulHindranceConjecture_implies_finitary_pair_hindered`:
  instantiation of the canonical open conjecture `Matroid.WastefulHindranceConjecture`
  (`PaperLib.Combinatorics.InfiniteMatroid.Hindrance`) for Section 4 (`arXiv:2410.19583v1`,
  lines 778–788).

## Source correspondence

- Section 1 (`arXiv:2410.19583v1`): bipartite hindrances (`IsBipartiteHindranceSet`,
  `IsBipartiteHindered`, `IsSimpleBipartiteHindered`), infinite complete bipartite benchmark
  (`isBipartiteHindranceSet_completeGraph_nat`), subset-separator characterization of hindered
  webs (`isHindered_of_subset_separator`), and cardinality criterion for wastefulness
  (`isWasteful_of_card_B_lt_card_A`).
- Section 2 (`arXiv:2410.19583v1`): webs and hindrances (`Web`, `IsSeparator`, `IsHindrance`,
  `IsHindered`), partial linkages (`IsPartialLinkage`, `IsWasteful`, `PartiallyLinkedWeb`,
  `hatA`, `hatB`), reversed digraph and alternating trails (`revDigraph`, `IsAlternatingTrail`,
  `StronglyDisjointPair`, `AreStronglyDisjoint`, `IsAugmentingTrail`, `popularSet`,
  `unpopularSet`).
- Section 4 (`arXiv:2410.19583v1`): canonical matroid waves, hindrances, and wasteful hindrance
  conjecture (`Matroid.IsWaveSet`, `Matroid.IsHindrance`, `Matroid.IsHindered`,
  `Matroid.WastefulHindranceConjecture` in `PaperLib.Combinatorics.InfiniteMatroid.Hindrance`),
  and `wastefulHindranceConjecture_implies_finitary_pair_hindered`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_19583

open Cardinal Set

universe u

/-! ### 1. Webs, Separators, Hindrances, and Partial Linkages -/

section Webs

/-- A web $\mathcal{W} = (D, A, B)$ consists of an oriented (loopless, asymmetric) digraph `D`
and vertex subsets `A, B ⊆ V` such that vertices in `A` have no ingoing arcs and vertices in `B`
have no outgoing arcs. -/
@[ext]
structure Web (V : Type u) where
  /-- The underlying digraph `D` of the web. -/
  D : Digraph V
  /-- The source vertex set `A`. -/
  A : Set V
  /-- The target vertex set `B`. -/
  B : Set V
  /-- `D` has no symmetric pair of arcs (and in particular no self-loops). -/
  isOriented : D.IsOriented
  /-- Vertices in `A` have no ingoing arcs in `D`. -/
  no_in_A : ∀ ⦃u v : V⦄, v ∈ A → ¬ D.Adj u v
  /-- Vertices in `B` have no outgoing arcs in `D`. -/
  no_out_B : ∀ ⦃u v : V⦄, u ∈ B → ¬ D.Adj u v

variable {V : Type u}

/-- An $XY$-separator in a digraph `D` is a vertex set `S` meeting every $XY$-path in `D`. -/
def IsSeparator (D : Digraph V) (X Y S : Set V) : Prop :=
  ∀ P : Trail V, IsXYPath D X Y P → (P.vertSet ∩ S).Nonempty

/-- Definitional unfolding of `IsSeparator`. -/
lemma isSeparator_def (D : Digraph V) (X Y S : Set V) :
    IsSeparator D X Y S = ∀ P : Trail V, IsXYPath D X Y P → (P.vertSet ∩ S).Nonempty := rfl

/-- Separators are upward closed with respect to `S` and downward closed in `D`. -/
theorem IsSeparator.mono {D₁ D₂ : Digraph V} {X Y S₁ S₂ : Set V}
    (hsep : IsSeparator D₂ X Y S₁) (hD : D₁ ≤ D₂) (hS : S₁ ⊆ S₂) :
    IsSeparator D₁ X Y S₂ := by
  intro P hP
  obtain ⟨v, hvP, hvS⟩ := hsep P (hP.mono hD)
  exact ⟨v, hvP, hS hvS⟩

/-- A hindrance in a web `W` is a set `ℋ` of disjoint $AS$-paths where `S` is an $AB$-separator
and `ℋ` links a proper subset of `W.A` onto `S`. -/
def IsHindrance (W : Web V) (ℋ : Set (Trail V)) : Prop :=
  ∃ S : Set V, IsSeparator W.D W.A W.B S ∧ (∀ P ∈ ℋ, IsXYPath W.D W.A S P) ∧
    AreDisjoint ℋ ∧ inSet ℋ ⊂ W.A ∧ terSet ℋ = S

/-- Definitional unfolding of `IsHindrance`. -/
lemma isHindrance_def (W : Web V) (ℋ : Set (Trail V)) :
    IsHindrance W ℋ =
      (∃ S : Set V, IsSeparator W.D W.A W.B S ∧ (∀ P ∈ ℋ, IsXYPath W.D W.A S P) ∧
        AreDisjoint ℋ ∧ inSet ℋ ⊂ W.A ∧ terSet ℋ = S) := rfl

/-- A web `W` is hindered if it admits a hindrance `ℋ`. -/
def IsHindered (W : Web V) : Prop := ∃ ℋ : Set (Trail V), IsHindrance W ℋ

/-- Definitional unfolding of `IsHindered`. -/
lemma isHindered_def (W : Web V) :
    IsHindered W = ∃ ℋ : Set (Trail V), IsHindrance W ℋ := rfl

/-- A web `W` is hindered whenever there exist `X ⊆ W.A`, an $XB$-separator `S`, and a disjoint
family `ℋ` of $XS$-paths with `inSet ℋ ⊂ X` and `terSet ℋ = S` (obtained by adding the trivial
paths for `W.A \ X` and replacing `S` with `S ∪ (W.A \ X)`). -/
theorem isHindered_of_subset_separator (W : Web V) {X S : Set V} (hXA : X ⊆ W.A)
    (hsep : IsSeparator W.D X W.B S) {ℋ : Set (Trail V)}
    (hℋ : ∀ P ∈ ℋ, IsXYPath W.D X S P) (hdisj : AreDisjoint ℋ)
    (hin : inSet ℋ ⊂ X) (hter : terSet ℋ = S) :
    IsHindered W := by
  let ℋ' : Set (Trail V) := ℋ ∪ Trail.trivial '' (W.A \ X)
  let S' : Set V := S ∪ (W.A \ X)
  have hno_diff : ∀ P ∈ ℋ, Disjoint P.vertSet (W.A \ X) := by
    intro P hP
    rw [Set.disjoint_left]
    intro v hvP ⟨hvA, hvX⟩
    have hP_xy := isXYPath_iff.mp (hℋ P hP)
    rcases List.mem_iff_getElem.mp hvP with ⟨i, hi, hiv⟩
    by_cases hi0 : i = 0
    · subst hi0
      have hvin : v = P.inVert := by simpa [Trail.inVert_eq_verts_zero] using hiv.symm
      exact hvX (hvin ▸ hP_xy.2.1)
    · have hi_pos : 0 < i := Nat.pos_of_ne_zero hi0
      have hadj : W.D.Adj P.verts[i - 1] P.verts[i] := by
        have hch := List.isChain_iff_getElem.mp hP_xy.1.1.1 (i - 1) (by omega)
        simpa [Nat.sub_add_cancel hi_pos] using hch
      exact W.no_in_A hvA (hiv ▸ hadj)
  refine ⟨ℋ', S', ?_, ?_, ?_, ?_, ?_⟩
  · intro P hP
    rcases (isXYPath_iff.mp hP) with ⟨hpath, hinA, hterB, hint⟩
    by_cases hinX : P.inVert ∈ X
    · have hPXB : IsXYPath W.D X W.B P := by
        refine isXYPath_iff.mpr ⟨hpath, hinX, hterB, fun x hx ↦ ?_⟩
        rintro (hxX | hxB)
        · exact hint x hx (Or.inl (hXA hxX))
        · exact hint x hx (Or.inr hxB)
      obtain ⟨v, hvP, hvS⟩ := hsep P hPXB
      exact ⟨v, hvP, Or.inl hvS⟩
    · exact ⟨P.inVert, P.inVert_mem_vertSet, Or.inr ⟨hinA, hinX⟩⟩
  · rintro P (hP | ⟨a, ha, rfl⟩)
    · rcases isXYPath_iff.mp (hℋ P hP) with ⟨hpath, hinX, hterS, hint⟩
      refine isXYPath_iff.mpr ⟨hpath, hXA hinX, Or.inl hterS, fun x hx ↦ ?_⟩
      rintro (hxA | hxS')
      · by_cases hxX : x ∈ X
        · exact hint x hx (Or.inl hxX)
        · exact Set.disjoint_left.mp (hno_diff P hP) (Trail.interiorVerts_subset_verts hx)
            ⟨hxA, hxX⟩
      · rcases hxS' with hxS | hxDiff
        · exact hint x hx (Or.inr hxS)
        · exact Set.disjoint_left.mp (hno_diff P hP) (Trail.interiorVerts_subset_verts hx) hxDiff
    · exact isXYPath_iff.mpr ⟨isPath_trivial W.D a, ha.1, Or.inr ha, fun x hx ↦ by simp at hx⟩
  · intro R hR T hT hne
    rcases hR with hR | ⟨a, ha, rfl⟩ <;> rcases hT with hT | ⟨b, hb, rfl⟩
    · exact hdisj hR hT hne
    · simp only [Trail.vertSet_trivial, Set.disjoint_singleton_right]
      intro hbR
      exact Set.disjoint_left.mp (hno_diff R hR) hbR hb
    · simp only [Trail.vertSet_trivial, Set.disjoint_singleton_left]
      intro haT
      exact Set.disjoint_left.mp (hno_diff T hT) haT ha
    · simp only [Trail.vertSet_trivial, Set.disjoint_singleton]
      exact fun heq ↦ hne (congrArg Trail.trivial heq)
  · have hin_eq : inSet ℋ' = inSet ℋ ∪ (W.A \ X) := by
      ext v
      simp only [ℋ', mem_inSet_iff, Set.mem_union, Set.mem_image]
      constructor
      · rintro ⟨T, hT | ⟨a, ha, rfl⟩, rfl⟩
        · exact Or.inl ⟨T, hT, rfl⟩
        · exact Or.inr ha
      · rintro (⟨T, hT, rfl⟩ | hv)
        · exact ⟨T, Or.inl hT, rfl⟩
        · exact ⟨Trail.trivial v, Or.inr ⟨v, hv, rfl⟩, rfl⟩
    rw [hin_eq]
    refine ⟨Set.union_subset (hin.subset.trans hXA) Set.sdiff_subset, fun hsub ↦ ?_⟩
    obtain ⟨x, hxX, hxn⟩ := Set.exists_of_ssubset hin
    rcases hsub (hXA hxX) with hx_in | ⟨_, hx_not⟩
    · exact hxn hx_in
    · exact hx_not hxX
  · ext v
    simp only [ℋ', S', mem_terSet_iff, Set.mem_union, Set.mem_sdiff, Set.mem_image]
    constructor
    · rintro ⟨T, hT | ⟨a, ha, rfl⟩, rfl⟩
      · exact Or.inl (hter ▸ ⟨T, hT, rfl⟩)
      · exact Or.inr ha
    · rintro (hvS | ha)
      · rw [← hter] at hvS
        rcases hvS with ⟨T, hT, rfl⟩
        exact ⟨T, Or.inl hT, rfl⟩
      · exact ⟨Trail.trivial v, Or.inr ⟨v, ha, rfl⟩, rfl⟩

/-- A partial linkage in a web `W` is a set `P` of pairwise vertex-disjoint $AB$-paths. -/
def IsPartialLinkage (W : Web V) (P : Set (Trail V)) : Prop :=
  (∀ T ∈ P, IsXYPath W.D W.A W.B T) ∧ AreDisjoint P

/-- Definitional unfolding of `IsPartialLinkage`. -/
lemma isPartialLinkage_def (W : Web V) (P : Set (Trail V)) :
    IsPartialLinkage W P = ((∀ T ∈ P, IsXYPath W.D W.A W.B T) ∧ AreDisjoint P) := rfl

/-- The empty family is a partial linkage in every web `W`. -/
@[simp] theorem isPartialLinkage_empty (W : Web V) : IsPartialLinkage W ∅ :=
  ⟨fun _ h ↦ False.elim h, Set.pairwise_empty _⟩

/-- A partial linkage `P` in `W` is wasteful if $|A \setminus \mathsf{in}(P)| >
|B \setminus \mathsf{ter}(P)|$. -/
def IsWasteful (W : Web V) (P : Set (Trail V)) : Prop :=
  #(↥(W.B \ terSet P)) < #(↥(W.A \ inSet P))

/-- Definitional unfolding of `IsWasteful`. -/
lemma isWasteful_def (W : Web V) (P : Set (Trail V)) :
    IsWasteful W P = (#(↥(W.B \ terSet P)) < #(↥(W.A \ inSet P))) := rfl

/-- If $|B| < |A|$, then every partial linkage in `W` is wasteful. -/
theorem isWasteful_of_card_B_lt_card_A {W : Web V} {P : Set (Trail V)}
    (hBA : #↥W.B < #↥W.A) (hP : IsPartialLinkage W P) : IsWasteful W P := by
  have hin_sub : inSet P ⊆ W.A := by
    rintro v ⟨T, hT, rfl⟩; exact (isXYPath_iff.mp (hP.1 T hT)).2.1
  have hter_sub : terSet P ⊆ W.B := by
    rintro v ⟨T, hT, rfl⟩; exact (isXYPath_iff.mp (hP.1 T hT)).2.2.1
  have hcardA : #(↥(W.A \ inSet P)) + #↥P = #↥W.A := by
    rw [← hP.2.card_inSet_eq]
    have hdisj : Disjoint (W.A \ inSet P) (inSet P) := disjoint_sdiff_self_left
    have hunion := Cardinal.mk_union_of_disjoint hdisj
    rw [Set.sdiff_union_of_subset hin_sub] at hunion
    exact hunion.symm
  have hcardB : #(↥(W.B \ terSet P)) + #↥P = #↥W.B := by
    rw [← hP.2.card_terSet_eq]
    have hdisj : Disjoint (W.B \ terSet P) (terSet P) := disjoint_sdiff_self_left
    have hunion := Cardinal.mk_union_of_disjoint hdisj
    rw [Set.sdiff_union_of_subset hter_sub] at hunion
    exact hunion.symm
  by_contra hle
  rw [isWasteful_def, not_lt] at hle
  have hle' : #↥W.A ≤ #↥W.B := by
    calc
      #↥W.A = #(↥(W.A \ inSet P)) + #↥P := hcardA.symm
      _ ≤ #(↥(W.B \ terSet P)) + #↥P := add_le_add_left hle (#↥P)
      _ = #↥W.B := hcardB
  exact hBA.not_ge hle'

/-- A partially linked web $\mathcal{L} = (D, A, B, \mathcal{P})$ consists of a web `(D, A, B)`
equipped with a partial linkage `P`. -/
@[ext]
structure PartiallyLinkedWeb (V : Type u) extends Web V where
  /-- The partial linkage $\mathcal{P}$ of disjoint $AB$-paths. -/
  P : Set (Trail V)
  /-- Proof that `P` is a partial linkage in `toWeb`. -/
  isPartialLinkage : IsPartialLinkage toWeb P

namespace PartiallyLinkedWeb

/-- The set $\widehat{A}_{\mathcal{L}} := A \setminus \mathsf{in}(\mathcal{P})$ of uncovered
vertices in `A`. -/
def hatA (L : PartiallyLinkedWeb V) : Set V := L.A \ inSet L.P

/-- Definitional unfolding of `PartiallyLinkedWeb.hatA`. -/
lemma hatA_def (L : PartiallyLinkedWeb V) : L.hatA = L.A \ inSet L.P := rfl

/-- Membership characterization for `PartiallyLinkedWeb.hatA`. -/
@[simp, grind =] theorem mem_hatA_iff {L : PartiallyLinkedWeb V} {v : V} :
    v ∈ L.hatA ↔ v ∈ L.A ∧ v ∉ inSet L.P := Iff.rfl

/-- `L.hatA ⊆ L.A`. -/
theorem hatA_subset_A (L : PartiallyLinkedWeb V) : L.hatA ⊆ L.A := Set.sdiff_subset

/-- The set $\widehat{B}_{\mathcal{L}} := B \setminus \mathsf{ter}(\mathcal{P})$ of uncovered
vertices in `B`. -/
def hatB (L : PartiallyLinkedWeb V) : Set V := L.B \ terSet L.P

/-- Definitional unfolding of `PartiallyLinkedWeb.hatB`. -/
lemma hatB_def (L : PartiallyLinkedWeb V) : L.hatB = L.B \ terSet L.P := rfl

/-- Membership characterization for `PartiallyLinkedWeb.hatB`. -/
@[simp, grind =] theorem mem_hatB_iff {L : PartiallyLinkedWeb V} {v : V} :
    v ∈ L.hatB ↔ v ∈ L.B ∧ v ∉ terSet L.P := Iff.rfl

/-- `L.hatB ⊆ L.B`. -/
theorem hatB_subset_B (L : PartiallyLinkedWeb V) : L.hatB ⊆ L.B := Set.sdiff_subset

/-- Every path in `L.P` meets `L.A` solely at its initial vertex, hence
`trailVertSet L.P ∩ L.A = inSet L.P`. -/
theorem trailVertSet_inter_A_eq_inSet (L : PartiallyLinkedWeb V) :
    trailVertSet L.P ∩ L.A = inSet L.P := by
  ext v
  simp only [Set.mem_inter_iff, mem_trailVertSet_iff, mem_inSet_iff]
  constructor
  · rintro ⟨⟨P, hP, hvP⟩, hvA⟩
    have hP_xy := isXYPath_iff.mp (L.isPartialLinkage.1 P hP)
    rcases List.mem_iff_getElem.mp hvP with ⟨i, hi, hiv⟩
    by_cases hi0 : i = 0
    · subst hi0
      exact ⟨P, hP, by simpa [Trail.inVert_eq_verts_zero] using hiv⟩
    · have hi_pos : 0 < i := Nat.pos_of_ne_zero hi0
      have hadj : L.D.Adj P.verts[i - 1] P.verts[i] := by
        have hch := List.isChain_iff_getElem.mp hP_xy.1.1.1 (i - 1) (by omega)
        simpa [Nat.sub_add_cancel hi_pos] using hch
      exact (L.no_in_A hvA (hiv ▸ hadj)).elim
  · rintro ⟨P, hP, rfl⟩
    exact ⟨⟨P, hP, P.inVert_mem_vertSet⟩, (isXYPath_iff.mp (L.isPartialLinkage.1 P hP)).2.1⟩

/-- Every path in `L.P` meets `L.B` solely at its terminal vertex, hence
`trailVertSet L.P ∩ L.B = terSet L.P`. -/
theorem trailVertSet_inter_B_eq_terSet (L : PartiallyLinkedWeb V) :
    trailVertSet L.P ∩ L.B = terSet L.P := by
  ext v
  simp only [Set.mem_inter_iff, mem_trailVertSet_iff, mem_terSet_iff]
  constructor
  · rintro ⟨⟨P, hP, hvP⟩, hvB⟩
    have hP_xy := isXYPath_iff.mp (L.isPartialLinkage.1 P hP)
    rcases List.mem_iff_getElem.mp hvP with ⟨i, hi, hiv⟩
    by_cases hilast : i + 1 = P.verts.length
    · refine ⟨P, hP, ?_⟩
      rw [Trail.terVert_eq_getLast_idx, ← hiv]
      congr 1; omega
    · have hi_lt : i + 1 < P.verts.length := by omega
      have hadj : L.D.Adj P.verts[i] P.verts[i + 1] :=
        List.isChain_iff_getElem.mp hP_xy.1.1.1 i hi_lt
      exact (L.no_out_B hvB (hiv ▸ hadj)).elim
  · rintro ⟨P, hP, rfl⟩
    exact ⟨⟨P, hP, P.terVert_mem_vertSet⟩, (isXYPath_iff.mp (L.isPartialLinkage.1 P hP)).2.2.1⟩

/-- `L.hatA` is disjoint from `trailVertSet L.P`. -/
theorem disjoint_hatA_trailVertSet (L : PartiallyLinkedWeb V) :
    Disjoint L.hatA (trailVertSet L.P) := by
  rw [Set.disjoint_left]
  intro v hvA hvP
  have hmem : v ∈ trailVertSet L.P ∩ L.A := ⟨hvP, hvA.1⟩
  rw [L.trailVertSet_inter_A_eq_inSet] at hmem
  exact hvA.2 hmem

/-- `L.hatB` is disjoint from `trailVertSet L.P`. -/
theorem disjoint_hatB_trailVertSet (L : PartiallyLinkedWeb V) :
    Disjoint L.hatB (trailVertSet L.P) := by
  rw [Set.disjoint_left]
  intro v hvB hvP
  have hmem : v ∈ trailVertSet L.P ∩ L.B := ⟨hvP, hvB.1⟩
  rw [L.trailVertSet_inter_B_eq_terSet] at hmem
  exact hvB.2 hmem

/-- Every vertex in `trailVertSet L.P` belongs to a unique path in `L.P`. -/
theorem existsUnique_mem_of_mem_trailVertSet (L : PartiallyLinkedWeb V) {v : V}
    (hv : v ∈ trailVertSet L.P) : ∃! P : Trail V, P ∈ L.P ∧ v ∈ P.vertSet := by
  rcases mem_trailVertSet_iff.mp hv with ⟨P, hP, hvP⟩
  refine ⟨P, ⟨hP, hvP⟩, fun Q ⟨hQ, hvQ⟩ ↦ ?_⟩
  by_contra hne
  exact (Set.disjoint_left.mp (L.isPartialLinkage.2 hQ hP hne) hvQ) hvP

end PartiallyLinkedWeb

end Webs

/-! ### 2. Reversed Digraph $D^*$, Alternating Trails, Augmenting Trails, $O$, and $U$ -/

section AlternatingTrails

variable {V : Type u}

namespace PartiallyLinkedWeb

/-- The reversed digraph $D^* = (V, E^*)$ obtained from `L.D` by reversing all arcs in
`trailArcSet L.P`. -/
def revDigraph (L : PartiallyLinkedWeb V) : Digraph V where
  Adj u v := (L.D.Adj u v ∧ (u, v) ∉ trailArcSet L.P) ∨ (v, u) ∈ trailArcSet L.P

/-- Definitional unfolding of `PartiallyLinkedWeb.revDigraph`. -/
lemma revDigraph_def (L : PartiallyLinkedWeb V) :
    L.revDigraph =
      ⟨fun u v ↦ (L.D.Adj u v ∧ (u, v) ∉ trailArcSet L.P) ∨ (v, u) ∈ trailArcSet L.P⟩ := rfl

/-- Adjacency characterization for `L.revDigraph`. -/
@[simp, grind =] theorem revDigraph_adj (L : PartiallyLinkedWeb V) (u v : V) :
    L.revDigraph.Adj u v ↔
      (L.D.Adj u v ∧ (u, v) ∉ trailArcSet L.P) ∨ (v, u) ∈ trailArcSet L.P := Iff.rfl

/-- Every arc in `trailArcSet L.P` is an arc of `L.D`. -/
theorem adj_of_mem_trailArcSet (L : PartiallyLinkedWeb V) {u v : V}
    (huv : (u, v) ∈ trailArcSet L.P) : L.D.Adj u v := by
  rcases mem_trailArcSet_iff.mp huv with ⟨P, hP, he⟩
  exact (L.isPartialLinkage.1 P hP).1.1.adj_of_mem_arcSet he

/-- `L.revDigraph` is oriented (asymmetric and loopless). -/
theorem isOriented_revDigraph (L : PartiallyLinkedWeb V) : L.revDigraph.IsOriented := by
  intro u v huv hvu
  rcases huv with ⟨huvD, huvP⟩ | hvuP
  · rcases hvu with ⟨hvuD, _⟩ | huvP'
    · exact L.isOriented huvD hvuD
    · exact huvP huvP'
  · rcases hvu with ⟨hvuD, hvuP'⟩ | huvP
    · exact hvuP' hvuP
    · exact L.isOriented (L.adj_of_mem_trailArcSet huvP) (L.adj_of_mem_trailArcSet hvuP)

/-- Forward edges $E^* \cap E$ of `L.revDigraph` are precisely arcs of `L.D` not in
`trailArcSet L.P`. -/
theorem revDigraph_forward_iff (L : PartiallyLinkedWeb V) (u v : V) :
    (L.revDigraph.Adj u v ∧ L.D.Adj u v) ↔ L.D.Adj u v ∧ (u, v) ∉ trailArcSet L.P := by
  constructor
  · rintro ⟨⟨h1, h2⟩ | hrev, huv⟩
    · exact ⟨h1, h2⟩
    · exact (L.isOriented huv (L.adj_of_mem_trailArcSet hrev)).elim
  · rintro ⟨h1, h2⟩
    exact ⟨Or.inl ⟨h1, h2⟩, h1⟩

/-- Backward edges $E^* \setminus E$ of `L.revDigraph` are precisely reversals of arcs in
`trailArcSet L.P`. -/
theorem revDigraph_backward_iff (L : PartiallyLinkedWeb V) (u v : V) :
    (L.revDigraph.Adj u v ∧ ¬ L.D.Adj u v) ↔ (v, u) ∈ trailArcSet L.P := by
  constructor
  · rintro ⟨⟨h1, _⟩ | hrev, hn⟩
    · exact (hn h1).elim
    · exact hrev
  · intro hrev
    exact ⟨Or.inr hrev, fun huv ↦ L.isOriented huv (L.adj_of_mem_trailArcSet hrev)⟩

/-- Vertices in `L.hatA` have no ingoing edges in `L.revDigraph`. -/
theorem not_revDigraph_adj_of_mem_hatA (L : PartiallyLinkedWeb V) {u v : V} (hv : v ∈ L.hatA) :
    ¬ L.revDigraph.Adj u v := by
  rintro (⟨huv, _⟩ | hvu)
  · exact L.no_in_A hv.1 huv
  · rcases mem_trailArcSet_iff.mp hvu with ⟨P, hP, he⟩
    have hvP : v ∈ trailVertSet L.P :=
      mem_trailVertSet_iff.mpr ⟨P, hP, (Trail.vertSet_of_mem_arcSet he).1⟩
    exact Set.disjoint_left.mp L.disjoint_hatA_trailVertSet hv hvP

/-- Vertices in `L.hatB` have no outgoing edges in `L.revDigraph`. -/
theorem not_revDigraph_adj_of_mem_hatB (L : PartiallyLinkedWeb V) {u v : V} (hu : u ∈ L.hatB) :
    ¬ L.revDigraph.Adj u v := by
  rintro (⟨huv, _⟩ | hvu)
  · exact L.no_out_B hu.1 huv
  · rcases mem_trailArcSet_iff.mp hvu with ⟨P, hP, he⟩
    have huP : u ∈ trailVertSet L.P :=
      mem_trailVertSet_iff.mpr ⟨P, hP, (Trail.vertSet_of_mem_arcSet he).2⟩
    exact Set.disjoint_left.mp L.disjoint_hatB_trailVertSet hu huP

end PartiallyLinkedWeb

/-- Repetition constraint (property 3) for an alternating trail `T` in `L`:
if `T.verts[i] = T.verts[j]` with `i < j`, then `T.verts[i] ∈ trailVertSet L.P` and
`j ≠ T.verts.length - 1`. -/
def AltRepeatCond (L : PartiallyLinkedWeb V) (T : Trail V) : Prop :=
  ∀ (i j : ℕ) (hi : i < T.verts.length) (hj : j < T.verts.length),
    i < j → T.verts[i] = T.verts[j] →
      T.verts[i] ∈ trailVertSet L.P ∧ j ≠ T.verts.length - 1

/-- Alternation constraint (property 4) for an alternating trail `T` in `L`:
upon arriving at `vᵢ ∈ trailVertSet L.P` via a forward edge $v_{i-1}v_i \in E^* \cap E$
with `i + 1 < T.verts.length`, the next edge $v_i v_{i+1}$ must be a backward edge in
$E^* \setminus E$. -/
def AltGoBackCond (L : PartiallyLinkedWeb V) (T : Trail V) : Prop :=
  ∀ (i : ℕ) (hi : 0 < i) (hi' : i + 1 < T.verts.length),
    T.verts[i] ∈ trailVertSet L.P →
    (L.revDigraph.Adj T.verts[i - 1] T.verts[i] ∧ L.D.Adj T.verts[i - 1] T.verts[i]) →
    (L.revDigraph.Adj T.verts[i] T.verts[i + 1] ∧ ¬ L.D.Adj T.verts[i] T.verts[i + 1])

/-- An `L`-alternating trail: either a trivial trail at a vertex of `L.hatA`, or a non-trivial
trail in `L.revDigraph` starting in `L.hatA` and satisfying `AltRepeatCond` and `AltGoBackCond`. -/
def IsAlternatingTrail (L : PartiallyLinkedWeb V) (T : Trail V) : Prop :=
  (T.IsTrivial ∧ T.inVert ∈ L.hatA) ∨
    (IsNontrivialTrail L.revDigraph T ∧ T.inVert ∈ L.hatA ∧
      AltRepeatCond L T ∧ AltGoBackCond L T)

/-- Definitional unfolding of `IsAlternatingTrail`. -/
lemma isAlternatingTrail_def (L : PartiallyLinkedWeb V) (T : Trail V) :
    IsAlternatingTrail L T =
      ((T.IsTrivial ∧ T.inVert ∈ L.hatA) ∨
        (IsNontrivialTrail L.revDigraph T ∧ T.inVert ∈ L.hatA ∧
          AltRepeatCond L T ∧ AltGoBackCond L T)) := rfl

/-- Unified characterization of `IsAlternatingTrail`: equivalent to `IsTrail L.revDigraph T`,
`T.inVert ∈ L.hatA`, `AltRepeatCond L T`, and `AltGoBackCond L T`. -/
theorem isAlternatingTrail_iff {L : PartiallyLinkedWeb V} {T : Trail V} :
    IsAlternatingTrail L T ↔
      IsTrail L.revDigraph T ∧ T.inVert ∈ L.hatA ∧ AltRepeatCond L T ∧ AltGoBackCond L T := by
  constructor
  · rintro (⟨htriv, hin⟩ | ⟨hnt, hin, hrep, hback⟩)
    · refine ⟨(isTrail_iff_trivial_or_nontrivial L.revDigraph T).mpr (Or.inl htriv), hin, ?_, ?_⟩
      · intro i j hi hj hij; rw [htriv] at hj; omega
      · intro i hi0 hi'; rw [htriv] at hi'; omega
    · exact ⟨(isTrail_iff_trivial_or_nontrivial L.revDigraph T).mpr (Or.inr hnt),
        hin, hrep, hback⟩
  · rintro ⟨htr, hin, hrep, hback⟩
    rcases (isTrail_iff_trivial_or_nontrivial L.revDigraph T).mp htr with htriv | hnt
    · exact Or.inl ⟨htriv, hin⟩
    · exact Or.inr ⟨hnt, hin, hrep, hback⟩

/-- A trivial trail `Trail.trivial v` is `L`-alternating iff `v ∈ L.hatA`. -/
@[simp] theorem isAlternatingTrail_trivial_iff {L : PartiallyLinkedWeb V} {v : V} :
    IsAlternatingTrail L (Trail.trivial v) ↔ v ∈ L.hatA := by
  rw [isAlternatingTrail_iff]
  simp only [isTrail_trivial, Trail.inVert_trivial, true_and]
  refine ⟨fun h ↦ h.1, fun hv ↦ ⟨hv, ?_, ?_⟩⟩
  · intro i j hi hj hij; simp at hj; omega
  · intro i hi0 hi'; simp at hi'

/-- Every `L`-alternating trail is a trail in `L.revDigraph`. -/
theorem IsAlternatingTrail.isTrail {L : PartiallyLinkedWeb V} {T : Trail V}
    (h : IsAlternatingTrail L T) : IsTrail L.revDigraph T :=
  (isAlternatingTrail_iff.mp h).1

/-- Every `L`-alternating trail starts in `L.hatA`. -/
theorem IsAlternatingTrail.inVert_mem_hatA {L : PartiallyLinkedWeb V} {T : Trail V}
    (h : IsAlternatingTrail L T) : T.inVert ∈ L.hatA :=
  (isAlternatingTrail_iff.mp h).2.1

/-- Every `L`-alternating trail satisfies the repetition condition `AltRepeatCond`. -/
theorem IsAlternatingTrail.repeatCond {L : PartiallyLinkedWeb V} {T : Trail V}
    (h : IsAlternatingTrail L T) : AltRepeatCond L T :=
  (isAlternatingTrail_iff.mp h).2.2.1

/-- Every `L`-alternating trail satisfies the go-back condition `AltGoBackCond`. -/
theorem IsAlternatingTrail.goBackCond {L : PartiallyLinkedWeb V} {T : Trail V}
    (h : IsAlternatingTrail L T) : AltGoBackCond L T :=
  (isAlternatingTrail_iff.mp h).2.2.2

/-- The terminal vertex of an `L`-alternating trail never appears at an earlier index. -/
theorem IsAlternatingTrail.terVert_not_repeated {L : PartiallyLinkedWeb V} {T : Trail V}
    (h : IsAlternatingTrail L T) {i : ℕ} (hi : i + 1 < T.verts.length) :
    T.verts[i] ≠ T.terVert := by
  intro heq
  have hlast : T.verts.length - 1 < T.verts.length :=
    Nat.sub_lt T.verts_pos_length Nat.one_pos
  have hilast : i < T.verts.length - 1 := by omega
  rw [Trail.terVert_eq_getLast_idx] at heq
  exact (h.repeatCond i (T.verts.length - 1) (by omega) hlast hilast heq).2 rfl

/-- No strictly positive index of an `L`-alternating trail can belong to `L.hatA`. -/
theorem IsAlternatingTrail.notMem_hatA_of_pos {L : PartiallyLinkedWeb V} {T : Trail V}
    (h : IsAlternatingTrail L T) {i : ℕ} (hi0 : 0 < i) (hi : i < T.verts.length) :
    T.verts[i] ∉ L.hatA := by
  intro hmem
  have hadj : L.revDigraph.Adj T.verts[i - 1] T.verts[i] := by
    have hch := List.isChain_iff_getElem.mp h.isTrail.1 (i - 1) (by omega)
    simpa [Nat.sub_add_cancel hi0] using hch
  exact L.not_revDigraph_adj_of_mem_hatA hmem hadj

/-- No non-terminal index of an `L`-alternating trail can belong to `L.hatB`. -/
theorem IsAlternatingTrail.notMem_hatB_of_lt_last {L : PartiallyLinkedWeb V} {T : Trail V}
    (h : IsAlternatingTrail L T) {i : ℕ} (hi : i + 1 < T.verts.length) :
    T.verts[i] ∉ L.hatB := by
  intro hmem
  have hadj : L.revDigraph.Adj T.verts[i] T.verts[i + 1] :=
    List.isChain_iff_getElem.mp h.isTrail.1 i hi
  exact L.not_revDigraph_adj_of_mem_hatB hmem hadj

/-- The initial segment of an `L`-alternating trail `T` up to its first vertex in a set `S` is
again an `L`-alternating trail. -/
theorem IsAlternatingTrail.initialSegmentTo {L : PartiallyLinkedWeb V} {T : Trail V}
    (h : IsAlternatingTrail L T) {S : Set V} (hne : (T.vertSet ∩ S).Nonempty) :
    IsAlternatingTrail L (T.initialSegmentTo S hne) := by
  rw [isAlternatingTrail_iff]
  set k := T.firstIndexIn S hne
  have hk_lt : k < T.verts.length := T.firstIndexIn_lt S hne
  have hlen : (T.initialSegmentTo S hne).verts.length = k + 1 := by
    rw [Trail.initialSegmentTo_def, Trail.verts_prefixUpTo, List.length_take]
    omega
  refine ⟨h.isTrail.initialSegmentTo hne, by simpa using h.inVert_mem_hatA, ?_, ?_⟩
  · intro i j hi hj hij heq
    rw [hlen] at hi hj
    have hiT : i < T.verts.length := by omega
    have hjT : j < T.verts.length := by omega
    have hget_i : (T.initialSegmentTo S hne).verts[i] = T.verts[i] := by
      simp [Trail.initialSegmentTo_def, Trail.verts_prefixUpTo, List.getElem_take]
    have hget_j : (T.initialSegmentTo S hne).verts[j] = T.verts[j] := by
      simp [Trail.initialSegmentTo_def, Trail.verts_prefixUpTo, List.getElem_take]
    rw [hget_i, hget_j] at heq
    have hjk : j ≠ k := by
      rintro rfl
      have hmem : T.verts[k] ∈ S := T.verts_firstIndexIn_mem S hne
      have hnot : T.verts[i] ∉ S := T.verts_notMem_of_lt_firstIndexIn S hne (by omega)
      exact hnot (heq ▸ hmem)
    refine ⟨?_, by rw [hlen]; omega⟩
    rw [hget_i]
    exact (h.repeatCond i j hiT hjT hij heq).1
  · intro i hi0 hi' hvP hfwd
    rw [hlen] at hi'
    have hiT : i + 1 < T.verts.length := by omega
    have hget_im1 : (T.initialSegmentTo S hne).verts[i - 1] = T.verts[i - 1] := by
      simp [Trail.initialSegmentTo_def, Trail.verts_prefixUpTo, List.getElem_take]
    have hget_i : (T.initialSegmentTo S hne).verts[i] = T.verts[i] := by
      simp [Trail.initialSegmentTo_def, Trail.verts_prefixUpTo, List.getElem_take]
    have hget_ip1 : (T.initialSegmentTo S hne).verts[i + 1] = T.verts[i + 1] := by
      simp [Trail.initialSegmentTo_def, Trail.verts_prefixUpTo, List.getElem_take]
    rw [hget_im1, hget_i] at hfwd
    rw [hget_i] at hvP
    rw [hget_i, hget_ip1]
    exact h.goBackCond i hi0 hiT hvP hfwd

/-- Two trails `R` and `T` are strongly disjoint in `L` if they are vertex-disjoint and no
path `P ∈ L.P` intersects both `R` and `T`. -/
def StronglyDisjointPair (L : PartiallyLinkedWeb V) (R T : Trail V) : Prop :=
  Disjoint R.vertSet T.vertSet ∧
    ¬ ∃ P ∈ L.P, (R.vertSet ∩ P.vertSet).Nonempty ∧ (T.vertSet ∩ P.vertSet).Nonempty

/-- Definitional unfolding of `StronglyDisjointPair`. -/
lemma stronglyDisjointPair_def (L : PartiallyLinkedWeb V) (R T : Trail V) :
    StronglyDisjointPair L R T =
      (Disjoint R.vertSet T.vertSet ∧
        ¬ ∃ P ∈ L.P, (R.vertSet ∩ P.vertSet).Nonempty ∧ (T.vertSet ∩ P.vertSet).Nonempty) := rfl

/-- `StronglyDisjointPair L` is symmetric. -/
theorem StronglyDisjointPair.symm {L : PartiallyLinkedWeb V} {R T : Trail V}
    (h : StronglyDisjointPair L R T) : StronglyDisjointPair L T R :=
  ⟨h.1.symm, fun ⟨P, hP, hTP, hRP⟩ ↦ h.2 ⟨P, hP, hRP, hTP⟩⟩

/-- A set `𝒯` of trails is strongly disjoint in `L` if its distinct members are pairwise strongly
disjoint. -/
def AreStronglyDisjoint (L : PartiallyLinkedWeb V) (𝒯 : Set (Trail V)) : Prop :=
  𝒯.Pairwise (StronglyDisjointPair L)

/-- Definitional unfolding of `AreStronglyDisjoint`. -/
lemma areStronglyDisjoint_def (L : PartiallyLinkedWeb V) (𝒯 : Set (Trail V)) :
    AreStronglyDisjoint L 𝒯 = 𝒯.Pairwise (StronglyDisjointPair L) := rfl

/-- Every strongly disjoint trail family is pairwise vertex-disjoint. -/
theorem AreStronglyDisjoint.areDisjoint {L : PartiallyLinkedWeb V} {𝒯 : Set (Trail V)}
    (h : AreStronglyDisjoint L 𝒯) : AreDisjoint 𝒯 :=
  fun _ hR _ hT hne ↦ (h hR hT hne).1

/-- Subsets of a strongly disjoint trail family remain strongly disjoint. -/
theorem AreStronglyDisjoint.mono {L : PartiallyLinkedWeb V} {𝒯₁ 𝒯₂ : Set (Trail V)}
    (h : AreStronglyDisjoint L 𝒯₂) (hsub : 𝒯₁ ⊆ 𝒯₂) : AreStronglyDisjoint L 𝒯₁ :=
  Set.Pairwise.mono hsub h

/-- An `L`-augmenting trail is an `L`-alternating trail terminating in `L.hatB`. -/
def IsAugmentingTrail (L : PartiallyLinkedWeb V) (T : Trail V) : Prop :=
  IsAlternatingTrail L T ∧ T.terVert ∈ L.hatB

/-- Definitional unfolding of `IsAugmentingTrail`. -/
lemma isAugmentingTrail_def (L : PartiallyLinkedWeb V) (T : Trail V) :
    IsAugmentingTrail L T = (IsAlternatingTrail L T ∧ T.terVert ∈ L.hatB) := rfl

/-- A trivial trail `Trail.trivial v` is `L`-augmenting iff `v ∈ L.hatA ∩ L.hatB`. -/
@[simp] theorem isAugmentingTrail_trivial_iff {L : PartiallyLinkedWeb V} {v : V} :
    IsAugmentingTrail L (Trail.trivial v) ↔ v ∈ L.hatA ∩ L.hatB := by
  simp [IsAugmentingTrail]

namespace PartiallyLinkedWeb

/-- The set $O_{\mathcal{L}}$ of popular vertices: vertices `v ∈ L.hatB` admitting an
`|L.hatA|`-sized family of `v`-joint `L`-augmenting trails. -/
def popularSet (L : PartiallyLinkedWeb V) : Set V :=
  {v ∈ L.hatB | ∃ 𝒯 : Set (Trail V),
    #↥𝒯 = #↥L.hatA ∧ (∀ T ∈ 𝒯, IsAugmentingTrail L T) ∧ IsVJoint v 𝒯}

/-- Definitional unfolding of `popularSet`. -/
lemma popularSet_def (L : PartiallyLinkedWeb V) :
    L.popularSet =
      {v ∈ L.hatB | ∃ 𝒯 : Set (Trail V),
        #↥𝒯 = #↥L.hatA ∧ (∀ T ∈ 𝒯, IsAugmentingTrail L T) ∧ IsVJoint v 𝒯} := rfl

/-- Membership characterization for `popularSet`. -/
@[simp, grind =] theorem mem_popularSet_iff {L : PartiallyLinkedWeb V} {v : V} :
    v ∈ L.popularSet ↔ v ∈ L.hatB ∧ ∃ 𝒯 : Set (Trail V),
      #↥𝒯 = #↥L.hatA ∧ (∀ T ∈ 𝒯, IsAugmentingTrail L T) ∧ IsVJoint v 𝒯 := Iff.rfl

/-- The set $U_{\mathcal{L}} := \widehat{B} \setminus O_{\mathcal{L}}$ of unpopular vertices. -/
def unpopularSet (L : PartiallyLinkedWeb V) : Set V := L.hatB \ L.popularSet

/-- Definitional unfolding of `unpopularSet`. -/
lemma unpopularSet_def (L : PartiallyLinkedWeb V) :
    L.unpopularSet = L.hatB \ L.popularSet := rfl

/-- Membership characterization for `unpopularSet`. -/
@[simp, grind =] theorem mem_unpopularSet_iff {L : PartiallyLinkedWeb V} {v : V} :
    v ∈ L.unpopularSet ↔ v ∈ L.hatB ∧ v ∉ L.popularSet := Iff.rfl

/-- `L.popularSet ⊆ L.hatB`. -/
theorem popularSet_subset_hatB (L : PartiallyLinkedWeb V) : L.popularSet ⊆ L.hatB :=
  fun _ hv ↦ hv.1

/-- `L.unpopularSet ⊆ L.hatB`. -/
theorem unpopularSet_subset_hatB (L : PartiallyLinkedWeb V) : L.unpopularSet ⊆ L.hatB :=
  Set.sdiff_subset

/-- `L.popularSet ∪ L.unpopularSet = L.hatB`. -/
@[simp] theorem popularSet_union_unpopularSet (L : PartiallyLinkedWeb V) :
    L.popularSet ∪ L.unpopularSet = L.hatB := by
  ext v; simp [unpopularSet_def]; tauto

/-- `L.popularSet` and `L.unpopularSet` are disjoint. -/
theorem popularSet_disjoint_unpopularSet (L : PartiallyLinkedWeb V) :
    Disjoint L.popularSet L.unpopularSet :=
  Set.disjoint_left.mpr fun _ hv hnv ↦ hnv.2 hv

/-- Whenever `1 < #↥L.hatA`, no popular vertex can lie in `L.hatA`. -/
theorem disjoint_popularSet_hatA {L : PartiallyLinkedWeb V} (hcard : 1 < #↥L.hatA) :
    Disjoint L.popularSet L.hatA := by
  rw [Set.disjoint_left]
  intro v hvO hvA
  obtain ⟨_, 𝒯, h𝒯card, h𝒯aug, h𝒯joint⟩ := hvO
  have hsub : 𝒯 ⊆ {Trail.trivial v} := by
    intro T hT
    have haug := h𝒯aug T hT
    have hter : T.terVert = v := h𝒯joint.1 T hT
    have htriv : T.IsTrivial := by
      by_contra hnt
      have hlen : 2 ≤ T.verts.length := by
        have hpos := T.verts_pos_length
        rw [Trail.isTrivial_def] at hnt
        omega
      have hpos_idx : 0 < T.verts.length - 1 := by omega
      have hlt_idx : T.verts.length - 1 < T.verts.length := by omega
      have hnotA := haug.1.notMem_hatA_of_pos hpos_idx hlt_idx
      rw [← Trail.terVert_eq_getLast_idx, hter] at hnotA
      exact hnotA hvA
    obtain ⟨w, rfl⟩ := (Trail.isTrivial_iff_exists T).mp htriv
    simp only [Trail.terVert_trivial] at hter
    simp [hter]
  have hle1 : #↥𝒯 ≤ 1 := by
    calc
      #↥𝒯 ≤ #(↥({Trail.trivial v} : Set (Trail V))) := Cardinal.mk_le_mk_of_subset hsub
      _ = 1 := Cardinal.mk_singleton _
  rw [h𝒯card] at hle1
  exact hcard.not_ge hle1

end PartiallyLinkedWeb

end AlternatingTrails

/-! ### 3. Bipartite Hindrances and Infinite Complete Bipartite Benchmark -/

section BipartiteHindrance

section BipartitePartForm

variable {A B : Type u}

/-- The set of top-part vertices covered by a matching `M : Set (A × B)`. -/
def bipMatchedLeft (M : Set (A × B)) : Set A := Prod.fst '' M

/-- Definitional unfolding of `bipMatchedLeft`. -/
lemma bipMatchedLeft_def (M : Set (A × B)) : bipMatchedLeft M = Prod.fst '' M := rfl

/-- Membership characterization for `bipMatchedLeft`. -/
@[simp, grind =] theorem mem_bipMatchedLeft_iff {M : Set (A × B)} {a : A} :
    a ∈ bipMatchedLeft M ↔ ∃ b : B, (a, b) ∈ M := by
  simp [bipMatchedLeft_def]

/-- The set of bottom-part vertices covered by a matching `M : Set (A × B)`. -/
def bipMatchedRight (M : Set (A × B)) : Set B := Prod.snd '' M

/-- Definitional unfolding of `bipMatchedRight`. -/
lemma bipMatchedRight_def (M : Set (A × B)) : bipMatchedRight M = Prod.snd '' M := rfl

/-- Membership characterization for `bipMatchedRight`. -/
@[simp, grind =] theorem mem_bipMatchedRight_iff {M : Set (A × B)} {b : B} :
    b ∈ bipMatchedRight M ↔ ∃ a : A, (a, b) ∈ M := by
  simp [bipMatchedRight_def]

/-- The bipartite neighbourhood $N_G(X) := \{b \in B \mid \exists a \in X, G.\mathrm{Adj}\ a\ b\}$
of `X : Set A`. -/
def bipNeighborSet (G : BipartiteGraph A B) (X : Set A) : Set B :=
  {b : B | ∃ a ∈ X, G.Adj a b}

/-- Definitional unfolding of `bipNeighborSet`. -/
lemma bipNeighborSet_def (G : BipartiteGraph A B) (X : Set A) :
    bipNeighborSet G X = {b : B | ∃ a ∈ X, G.Adj a b} := rfl

/-- Membership characterization for `bipNeighborSet`. -/
@[simp, grind =] theorem mem_bipNeighborSet_iff {G : BipartiteGraph A B} {X : Set A} {b : B} :
    b ∈ bipNeighborSet G X ↔ ∃ a ∈ X, G.Adj a b := Iff.rfl

/-- A set `X : Set A` is a bipartite hindrance in `G : BipartiteGraph A B` if `bipNeighborSet G X`
can be matched into a proper subset of `X`. -/
def IsBipartiteHindranceSet (G : BipartiteGraph A B) (X : Set A) : Prop :=
  ∃ M' : Set (A × B), G.IsMatching M' ∧
    bipMatchedRight M' = bipNeighborSet G X ∧ bipMatchedLeft M' ⊂ X

/-- Definitional unfolding of `IsBipartiteHindranceSet`. -/
lemma isBipartiteHindranceSet_def (G : BipartiteGraph A B) (X : Set A) :
    IsBipartiteHindranceSet G X =
      (∃ M' : Set (A × B), G.IsMatching M' ∧
        bipMatchedRight M' = bipNeighborSet G X ∧ bipMatchedLeft M' ⊂ X) := rfl

/-- A bipartite graph `G : BipartiteGraph A B` is hindered if it admits a bipartite hindrance
set `X : Set A`. -/
def IsBipartiteHindered (G : BipartiteGraph A B) : Prop :=
  ∃ X : Set A, IsBipartiteHindranceSet G X

/-- Definitional unfolding of `IsBipartiteHindered`. -/
lemma isBipartiteHindered_def (G : BipartiteGraph A B) :
    IsBipartiteHindered G = ∃ X : Set A, IsBipartiteHindranceSet G X := rfl

/-- Benchmark example: in the complete bipartite graph `BipartiteGraph.completeGraph ℕ ℕ`
($|A| = |B| = \aleph_0$), every infinite subset `X : Set ℕ` is a bipartite hindrance, even though
the graph admits a perfect matching covering `ℕ`. -/
theorem isBipartiteHindranceSet_completeGraph_nat {X : Set ℕ} (hX : X.Infinite) :
    IsBipartiteHindranceSet (BipartiteGraph.completeGraph ℕ ℕ) X ∧
      ∃ M : Set (ℕ × ℕ), (BipartiteGraph.completeGraph ℕ ℕ).IsPerfectMatching M := by
  have hinf : Infinite ↥X := hX.to_subtype
  let e : ℕ ≃o ↥X := Nat.Subtype.orderIsoOfNat X
  let M' : Set (ℕ × ℕ) := Set.range fun n : ℕ ↦ ((e (n + 1) : ℕ), n)
  refine ⟨⟨M', ?_, ?_, ?_⟩, Set.range fun n : ℕ ↦ (n, n), ?_⟩
  · refine ⟨fun _ _ ↦ trivial, ?_, ?_⟩
    · rintro a b₁ b₂ ⟨n₁, h1⟩ ⟨n₂, h2⟩
      simp only [Prod.mk.injEq] at h1 h2
      have heq : n₁ + 1 = n₂ + 1 := e.injective (Subtype.ext (h1.1.trans h2.1.symm))
      have hn : n₁ = n₂ := by omega
      exact h1.2.symm.trans (hn ▸ h2.2)
    · rintro a₁ a₂ b ⟨n₁, h1⟩ ⟨n₂, h2⟩
      simp only [Prod.mk.injEq] at h1 h2
      have hn : n₁ = n₂ := h1.2.trans h2.2.symm
      exact h1.1.symm.trans (hn ▸ h2.1)
  · ext b
    simp only [M', mem_bipMatchedRight_iff, mem_bipNeighborSet_iff,
      BipartiteGraph.completeGraph_adj, and_true, Set.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨a, n, _, _⟩
      exact ⟨(e 0 : ℕ), (e 0).2⟩
    · rintro ⟨_, _⟩
      exact ⟨(e (b + 1) : ℕ), b, rfl, rfl⟩
  · refine ⟨?_, fun hsub ↦ ?_⟩
    · rintro a ⟨⟨n, m⟩, ⟨k, hk⟩, hfst⟩
      have hfst' : n = a := hfst
      have hk' : (e (k + 1) : ℕ) = n := (Prod.ext_iff.mp hk).1
      rw [← hfst', ← hk']
      exact (e (k + 1)).2
    · have hmem : (e 0 : ℕ) ∈ bipMatchedLeft M' := hsub (e 0).2
      rw [mem_bipMatchedLeft_iff] at hmem
      rcases hmem with ⟨b, n, hn⟩
      have h0 : n + 1 = 0 := e.injective (Subtype.ext (Prod.ext_iff.mp hn).1)
      omega
  · rw [BipartiteGraph.isPerfectMatching_iff]
    refine ⟨⟨fun _ _ ↦ trivial, ?_, ?_⟩, fun s _ ↦ ⟨s, s, rfl⟩, fun t _ ↦ ⟨t, t, rfl⟩⟩
    · rintro a b₁ b₂ ⟨n₁, h1⟩ ⟨n₂, h2⟩
      simp only [Prod.mk.injEq] at h1 h2; omega
    · rintro a₁ a₂ b ⟨n₁, h1⟩ ⟨n₂, h2⟩
      simp only [Prod.mk.injEq] at h1 h2; omega

end BipartitePartForm

section SimpleGraphForm

variable {V : Type u}

/-- The neighbourhood $N_G(X) := \{y \in V \mid \exists x \in X, G.\mathrm{Adj}\ x\ y\}$ of `X`
in a simple graph `G`. -/
def simpleNeighborSet (G : SimpleGraph V) (X : Set V) : Set V :=
  {y : V | ∃ x ∈ X, G.Adj x y}

/-- Definitional unfolding of `simpleNeighborSet`. -/
lemma simpleNeighborSet_def (G : SimpleGraph V) (X : Set V) :
    simpleNeighborSet G X = {y : V | ∃ x ∈ X, G.Adj x y} := rfl

/-- Membership characterization for `simpleNeighborSet`. -/
@[simp, grind =] theorem mem_simpleNeighborSet_iff {G : SimpleGraph V} {X : Set V} {y : V} :
    y ∈ simpleNeighborSet G X ↔ ∃ x ∈ X, G.Adj x y := Iff.rfl

/-- A set `X ⊆ A` is a bipartite hindrance in `(G, A, B)` if there is a matching `M' : G.Subgraph`
matching `simpleNeighborSet G X` onto `M'.verts ∩ B` and into a proper subset `M'.verts ∩ A ⊂ X`. -/
def IsSimpleBipartiteHindranceSet (G : SimpleGraph V) (A B X : Set V) : Prop :=
  X ⊆ A ∧ ∃ M' : G.Subgraph, M'.IsMatching ∧
    M'.verts ∩ B = simpleNeighborSet G X ∧ M'.verts ∩ A ⊂ X

/-- Definitional unfolding of `IsSimpleBipartiteHindranceSet`. -/
lemma isSimpleBipartiteHindranceSet_def (G : SimpleGraph V) (A B X : Set V) :
    IsSimpleBipartiteHindranceSet G A B X =
      (X ⊆ A ∧ ∃ M' : G.Subgraph, M'.IsMatching ∧
        M'.verts ∩ B = simpleNeighborSet G X ∧ M'.verts ∩ A ⊂ X) := rfl

/-- A simple graph `G` with bipartition `(A, B)` is hindered if some `X ⊆ A` is a bipartite
hindrance. -/
def IsSimpleBipartiteHindered (G : SimpleGraph V) (A B : Set V) : Prop :=
  ∃ X : Set V, IsSimpleBipartiteHindranceSet G A B X

/-- Definitional unfolding of `IsSimpleBipartiteHindered`. -/
lemma isSimpleBipartiteHindered_def (G : SimpleGraph V) (A B : Set V) :
    IsSimpleBipartiteHindered G A B =
      ∃ X : Set V, IsSimpleBipartiteHindranceSet G A B X := rfl

/-- Equivalence between `IsSimpleBipartiteHindranceSet G A B X` (for `X ⊆ A` in a bipartite
simple graph `G.IsBipartiteWith A B`) and `IsBipartiteHindranceSet` on
`BipartiteGraph.betweenParts G A B`. -/
theorem isSimpleBipartiteHindranceSet_iff_bipartiteGraph {G : SimpleGraph V} {A B X : Set V}
    (hAB : G.IsBipartiteWith A B) (hXA : X ⊆ A) :
    IsSimpleBipartiteHindranceSet G A B X ↔
      IsBipartiteHindranceSet (BipartiteGraph.betweenParts G A B) (Subtype.val ⁻¹' X) := by
  constructor
  · rintro ⟨_, M', hM', hMB, hMA⟩
    let Mset : Set (A × B) := {p : A × B | M'.Adj p.1.1 p.2.1}
    refine ⟨Mset, ?_, ?_, ?_⟩
    · refine ⟨fun ⟨a, b⟩ hab ↦ ?_, ?_, ?_⟩
      · rw [BipartiteGraph.mem_edgeSet_iff, BipartiteGraph.betweenParts_adj]
        exact M'.adj_sub hab
      · rintro a b₁ b₂ h₁ h₂
        exact Subtype.ext (hM'.eq_of_adj_left h₁ h₂)
      · rintro a₁ a₂ b h₁ h₂
        exact Subtype.ext (hM'.eq_of_adj_right h₁ h₂)
    · ext b
      simp only [Mset, mem_bipMatchedRight_iff, Set.mem_ofPred_eq, mem_bipNeighborSet_iff,
        BipartiteGraph.betweenParts_adj]
      constructor
      · rintro ⟨a, hab⟩
        have hadj : M'.Adj a.1 b.1 := hab
        have hbM : b.1 ∈ M'.verts ∩ B := ⟨hadj.snd_mem, b.2⟩
        rw [hMB] at hbM
        rcases hbM with ⟨x, hxX, hxb⟩
        exact ⟨⟨x, hXA hxX⟩, hxX, hxb⟩
      · rintro ⟨a, haX, hab⟩
        have hbM : b.1 ∈ M'.verts ∩ B := by
          rw [hMB]; exact ⟨a.1, haX, hab⟩
        obtain ⟨u, huM⟩ := hM' hbM.1
        have huA : u ∈ A := by
          rcases hAB.mem_of_adj (M'.adj_sub huM.1) with ⟨hbA, _⟩ | ⟨_, huA⟩
          · exact (Set.disjoint_left.mp hAB.disjoint hbA b.2).elim
          · exact huA
        exact ⟨⟨u, huA⟩, huM.1.symm⟩
    · refine ⟨?_, fun hsub ↦ ?_⟩
      · rintro a ⟨b, hmem, hfst⟩
        have haM : M'.Adj a.1 b.2.1 := hfst ▸ hmem
        exact hMA.subset ⟨haM.fst_mem, a.2⟩
      · obtain ⟨x, hxX, hxn⟩ := Set.exists_of_ssubset hMA
        have hxA : (⟨x, hXA hxX⟩ : A) ∈ bipMatchedLeft Mset := hsub hxX
        rw [mem_bipMatchedLeft_iff] at hxA
        rcases hxA with ⟨b, hxb⟩
        have hxM : M'.Adj x b.1 := hxb
        exact hxn ⟨hxM.fst_mem, hXA hxX⟩
  · rintro ⟨M', hM', hMB, hMA⟩
    refine ⟨hXA, ?_⟩
    let Msub : G.Subgraph :=
      { verts := (Subtype.val '' bipMatchedLeft M') ∪ (Subtype.val '' bipMatchedRight M')
        Adj := fun u v ↦ ∃ a : A, ∃ b : B, (a, b) ∈ M' ∧
          ((u = a.1 ∧ v = b.1) ∨ (u = b.1 ∧ v = a.1))
        adj_sub := by
          rintro u v ⟨a, b, hab, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact hM'.adj hab
          · exact (hM'.adj hab).symm
        edge_vert := by
          rintro u v ⟨a, b, hab, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact Or.inl ⟨a, mem_bipMatchedLeft_iff.mpr ⟨b, hab⟩, rfl⟩
          · exact Or.inr ⟨b, mem_bipMatchedRight_iff.mpr ⟨a, hab⟩, rfl⟩
        symm := by
          refine ⟨fun u v ⟨a, b, hab, h⟩ ↦ ?_⟩
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨a, b, hab, Or.inr ⟨rfl, rfl⟩⟩
          · exact ⟨a, b, hab, Or.inl ⟨rfl, rfl⟩⟩ }
    refine ⟨Msub, ?_, ?_, ?_⟩
    · rintro v (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
      · rw [mem_bipMatchedLeft_iff] at ha
        rcases ha with ⟨b, hab⟩
        refine ⟨b.1, ⟨a, b, hab, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
        rintro w ⟨a', b', ha'b', ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
        · have ha_eq : a' = a := Subtype.ext h1.symm
          subst ha_eq
          exact congrArg Subtype.val (hM'.eq_of_left ha'b' hab)
        · exact (Set.disjoint_left.mp hAB.disjoint a.2 (h1 ▸ b'.2)).elim
      · rw [mem_bipMatchedRight_iff] at hb
        rcases hb with ⟨a, hab⟩
        refine ⟨a.1, ⟨a, b, hab, Or.inr ⟨rfl, rfl⟩⟩, ?_⟩
        rintro w ⟨a', b', ha'b', ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
        · exact (Set.disjoint_left.mp hAB.disjoint a'.2 (h1.symm ▸ b.2)).elim
        · have hb_eq : b' = b := Subtype.ext h1.symm
          subst hb_eq
          exact congrArg Subtype.val (hM'.eq_of_right ha'b' hab)
    · ext y
      simp only [Msub, Set.mem_inter_iff, Set.mem_union, Set.mem_image,
        mem_simpleNeighborSet_iff]
      constructor
      · rintro ⟨⟨a, _, rfl⟩ | ⟨b, hbR, rfl⟩, hyB⟩
        · exact (Set.disjoint_left.mp hAB.disjoint a.2 hyB).elim
        · rw [hMB] at hbR
          rcases hbR with ⟨a, haX, hab⟩
          exact ⟨a.1, haX, hab⟩
      · rintro ⟨x, hxX, hxy⟩
        have hyB : y ∈ B := hAB.mem_of_mem_adj (hXA hxX) hxy
        have hyN : (⟨y, hyB⟩ : B) ∈ bipNeighborSet (BipartiteGraph.betweenParts G A B)
            (Subtype.val ⁻¹' X) := ⟨⟨x, hXA hxX⟩, hxX, hxy⟩
        rw [← hMB] at hyN
        exact ⟨Or.inr ⟨⟨y, hyB⟩, hyN, rfl⟩, hyB⟩
    · constructor
      · rintro x ⟨⟨a, haL, rfl⟩ | ⟨b, _, rfl⟩, hxA⟩
        · exact hMA.subset haL
        · exact (Set.disjoint_left.mp hAB.disjoint hxA b.2).elim
      · intro hsub
        obtain ⟨a, haX, han⟩ := Set.exists_of_ssubset hMA
        have hmem := hsub haX
        rcases hmem with ⟨⟨a', ha'L, haeq⟩ | ⟨b', _, hbeq⟩, _⟩
        · have ha_eq : a' = a := Subtype.ext haeq
          exact han (ha_eq ▸ ha'L)
        · exact (Set.disjoint_left.mp hAB.disjoint a.2 (hbeq ▸ b'.2)).elim

end SimpleGraphForm

end BipartiteHindrance

/-! ### 4. Section 4 Matroid Hindrances and the Wasteful Hindrance Conjecture -/

section MatroidConjecture

/-- Conditional corollary of the canonical open conjecture `Matroid.WastefulHindranceConjecture`
(`PaperLib.Combinatorics.InfiniteMatroid.Hindrance`, corresponding to `arXiv:2410.19583v1`,
Section 4, lines 778–788): assuming `Matroid.WastefulHindranceConjecture.{u}`, any finitary
matroids `M, N : Matroid α` (`α : Type u`) on a common ground set `M.E = N.E` admitting a common
independent set `I` with `(M.contract I).cRank < (N.contract I).cRank` satisfy
`M.IsHindered N`. -/
theorem wastefulHindranceConjecture_implies_finitary_pair_hindered {α : Type u}
    (hconj : Matroid.WastefulHindranceConjecture.{u}) (M N : Matroid α) [M.Finitary] [N.Finitary]
    (hE : M.E = N.E) {I : Set α} (hIM : M.Indep I) (hIN : N.Indep I)
    (hrank : (M.contract I).cRank < (N.contract I).cRank) :
    M.IsHindered N :=
  Matroid.wastefulHindranceConjecture_iff.mp hconj α M N hE ⟨I, hIM, hIN, hrank⟩

end MatroidConjecture

end Papers.arxiv_2410_19583
