module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Cai, Bo Zhou, "Spectral conditions for
   graphs in which every edge belongs to a factor", arXiv:2401.12984 (v1),
   https://arxiv.org/abs/2401.12984v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Tutte
public import Mathlib.Data.Nat.ModEq

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Edge-Covering Matchings, $1$-Factors, and the Little–Grant–Holton Tutte Characterization

This module formalizes matchings of prescribed or lower-bounded size containing any given edge,
$1$-factors containing any given edge, deleted-vertex odd-component counts $o(G - S)$, the
Little–Grant–Holton Tutte-type characterization under standard Lean axioms via `SimpleGraph.tutte`
on the auxiliary join $G \vee K_k$, and the violator extraction and component-coalescing partition
used in the spectral proofs.

## Main declarations

- `Papers.arxiv_2401_12984.IsMatchingOfSize`: predicate that a subgraph `M` of `G` is a matching
  with `M.edgeSet.ncard = m`.
- `Papers.arxiv_2401_12984.HasMatchingContainingEveryEdge`: predicate that `G` possesses a
  matching of size `m` and every edge of `G` belongs to a matching of `G` of size `m`.
- `Papers.arxiv_2401_12984.HasMatchingAtLeastContainingEveryEdge`: predicate that `G` possesses a
  matching of size at least `m` and every edge of `G` belongs to a matching of `G` of size at least
  `m`.
- `Papers.arxiv_2401_12984.HasOneFactorContainingEveryEdge`: predicate that `G` possesses a
  perfect matching ($1$-factor) and every edge of `G` belongs to a perfect matching of `G`.
- `Papers.arxiv_2401_12984.hasOneFactorContainingEveryEdge_iff_hasMatchingContainingEveryEdge`:
  equivalence between $1$-factors containing every edge and matchings of size $|V|/2$ containing
  every edge when $|V|$ is even.
- `Papers.arxiv_2401_12984.hasMatchingContainingEveryEdge_iff_atLeast`: equivalence between exact
  size `m` and size at least `m` for edge-covering matchings whenever `1 ≤ m`.
- `Papers.arxiv_2401_12984.oddCompCount`: deleted-set odd-component count $o(G - S)$, with
  bridges to `SimpleGraph.IsTutteViolator` and `G.induce (S : Set V)ᶜ`, plus parity and cardinality
  lemmas.
- `Papers.arxiv_2401_12984.hasMatchingAtLeastContainingEveryEdge_iff`: Little–Grant–Holton
  characterization for matchings of size at least $(n - k)/2$ containing any given edge for all
  $0 \le k \le n$ with $k \equiv n \pmod 2$.
- `Papers.arxiv_2401_12984.hasMatchingContainingEveryEdge_iff`: Little–Grant–Holton
  characterization for matchings of exact size $(n - k)/2$ containing any given edge for all
  $0 \le k < n$ with $k \equiv n \pmod 2$.
- `Papers.arxiv_2401_12984.top_fin_two_boundary_at_k_eq_n`: concrete $K_2$ witness at $n = k = 2$
  illustrating the boundary between exact size $0$ and size at least $0$.
- `Papers.arxiv_2401_12984.exists_coalesced_partition_of_le_oddCompCount` and
  `Papers.arxiv_2401_12984.exists_violator_of_not_hasMatchingContainingEveryEdge`: violator set
  and monotone component-coalescing partition of $V \setminus S$.

## Source correspondence

Corresponds to `main.tex` (Jin Cai and Bo Zhou,
`arXiv:2401.12984v1`):
- Preliminaries (`main.tex` lines 50–55, 158): `IsMatchingOfSize`,
  `HasMatchingContainingEveryEdge`, `HasMatchingAtLeastContainingEveryEdge`,
  `HasOneFactorContainingEveryEdge`, `oddCompCount`.
- Lemma 3.1 (`\label{matching}`, citing Little, Grant, and Holton, *Discrete Math.* **13** (1975),
  41–54): `hasMatchingContainingEveryEdge_iff` and `hasMatchingAtLeastContainingEveryEdge_iff`.
- Proof setup of Theorems 1.1 and 1.2 (`\label{Cai1}`, `main.tex` lines 228–232 and
  367–371): `exists_coalesced_partition_of_le_oddCompCount` and
  `exists_violator_of_not_hasMatchingContainingEveryEdge`.

## Formalization Notes

In `arXiv:2401.12984v1`, Section 1 (`main.tex` line 54) introduces matchings *"of size (at least)
$\frac{n - k}{2}$ for $0 \le k \le n$"*, whereas Lemma 3.1 (`\label{matching}`, lines 166–170)
states $0 \le k \le n$ with $k \equiv n \pmod 2$ without repeating *"(at least)"*. Under the
at-least wording of line 54, the equivalence holds for all $0 \le k \le n$
(`hasMatchingAtLeastContainingEveryEdge_iff`). Under the exact-size wording, when $k < n$
(including all parameters in Theorems 1.1 and 1.2, where $n \ge 5k + 6$) any matching of size at
least $(n - k)/2 \ge 1$ containing a given edge $e$ can be pruned to exact size $(n - k)/2$ while
retaining $e$ (`hasMatchingContainingEveryEdge_iff_atLeast`, `hasMatchingContainingEveryEdge_iff`),
whereas at $k = n$ ($(n - k)/2 = 0$) no matching of exact size $0$ can contain an edge when
$E(G) \ne \emptyset$ (`top_fin_two_boundary_at_k_eq_n` on $K_2$ at $n = k = 2$). See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2401_12984

/-! ### Edge-covering matchings and $1$-factors -/

section Definitions

variable {V W : Type*}

/-- A subgraph `M` of `G` is a **matching of size `m`** if `M` is a matching and `M.edgeSet` has
cardinality `m`. -/
@[expose]
def IsMatchingOfSize (G : SimpleGraph V) (m : ℕ) (M : G.Subgraph) : Prop :=
  M.IsMatching ∧ M.edgeSet.ncard = m

theorem isMatchingOfSize_def (G : SimpleGraph V) (m : ℕ) (M : G.Subgraph) :
    IsMatchingOfSize G m M = (M.IsMatching ∧ M.edgeSet.ncard = m) := rfl

@[simp, grind =]
theorem isMatchingOfSize_iff {G : SimpleGraph V} {m : ℕ} {M : G.Subgraph} :
    IsMatchingOfSize G m M ↔ M.IsMatching ∧ M.edgeSet.ncard = m := Iff.rfl

/-- A graph `G` **has a matching of size `m` containing any given edge** if `G` possesses a
matching of size `m` and every edge of `G` belongs to some matching of `G` of size `m`. -/
@[expose]
def HasMatchingContainingEveryEdge (G : SimpleGraph V) (m : ℕ) : Prop :=
  (∃ M : G.Subgraph, IsMatchingOfSize G m M) ∧
    ∀ ⦃u v : V⦄, G.Adj u v → ∃ M : G.Subgraph, IsMatchingOfSize G m M ∧ M.Adj u v

theorem hasMatchingContainingEveryEdge_def (G : SimpleGraph V) (m : ℕ) :
    HasMatchingContainingEveryEdge G m =
      ((∃ M : G.Subgraph, IsMatchingOfSize G m M) ∧
        ∀ ⦃u v : V⦄, G.Adj u v → ∃ M : G.Subgraph, IsMatchingOfSize G m M ∧ M.Adj u v) := rfl

/-- A graph `G` **has a matching of size at least `m` containing any given edge** if `G` possesses
a matching with at least `m` edges and every edge of `G` belongs to some matching of `G` with at
least `m` edges. -/
@[expose]
def HasMatchingAtLeastContainingEveryEdge (G : SimpleGraph V) (m : ℕ) : Prop :=
  (∃ M : G.Subgraph, M.IsMatching ∧ m ≤ M.edgeSet.ncard) ∧
    ∀ ⦃u v : V⦄, G.Adj u v → ∃ M : G.Subgraph, M.IsMatching ∧ m ≤ M.edgeSet.ncard ∧ M.Adj u v

theorem hasMatchingAtLeastContainingEveryEdge_def (G : SimpleGraph V) (m : ℕ) :
    HasMatchingAtLeastContainingEveryEdge G m =
      ((∃ M : G.Subgraph, M.IsMatching ∧ m ≤ M.edgeSet.ncard) ∧
        ∀ ⦃u v : V⦄, G.Adj u v →
          ∃ M : G.Subgraph, M.IsMatching ∧ m ≤ M.edgeSet.ncard ∧ M.Adj u v) := rfl

/-- A graph `G` **has a $1$-factor containing any given edge** if `G` possesses a perfect matching
and every edge of `G` belongs to some perfect matching of `G`. -/
@[expose]
def HasOneFactorContainingEveryEdge (G : SimpleGraph V) : Prop :=
  (∃ M : G.Subgraph, M.IsPerfectMatching) ∧
    ∀ ⦃u v : V⦄, G.Adj u v → ∃ M : G.Subgraph, M.IsPerfectMatching ∧ M.Adj u v

theorem hasOneFactorContainingEveryEdge_def (G : SimpleGraph V) :
    HasOneFactorContainingEveryEdge G =
      ((∃ M : G.Subgraph, M.IsPerfectMatching) ∧
        ∀ ⦃u v : V⦄, G.Adj u v → ∃ M : G.Subgraph, M.IsPerfectMatching ∧ M.Adj u v) := rfl

/-- Transporting a matching of size `m` along a graph isomorphism. -/
theorem isMatchingOfSize_map_iso {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    {m : ℕ} {M : G.Subgraph} :
    IsMatchingOfSize G' m (M.map e.toHom) ↔ IsMatchingOfSize G m M := by
  have hinj : Function.Injective e.toHom := e.injective
  rw [isMatchingOfSize_iff, isMatchingOfSize_iff, SimpleGraph.Subgraph.Iso.isMatching_map,
    SimpleGraph.Subgraph.edgeSet_map, Set.ncard_image_of_injective _ (Sym2.map.injective hinj)]

private lemma hasMatchingContainingEveryEdge_map_iso {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') {m : ℕ} (h : HasMatchingContainingEveryEdge G m) :
    HasMatchingContainingEveryEdge G' m := by
  obtain ⟨⟨M₀, hM₀⟩, hedge⟩ := h
  refine ⟨⟨M₀.map e.toHom, (isMatchingOfSize_map_iso e).mpr hM₀⟩, fun u' v' huv' ↦ ?_⟩
  obtain ⟨M, hM, hadj⟩ := hedge ((e.symm.map_adj_iff).mpr huv')
  exact ⟨M.map e.toHom, (isMatchingOfSize_map_iso e).mpr hM,
    ⟨e.symm u', e.symm v', hadj, e.apply_symm_apply u', e.apply_symm_apply v'⟩⟩

/-- Isomorphism invariance of `HasMatchingContainingEveryEdge`. -/
theorem hasMatchingContainingEveryEdge_congr {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (m : ℕ) :
    HasMatchingContainingEveryEdge G m ↔ HasMatchingContainingEveryEdge G' m :=
  ⟨hasMatchingContainingEveryEdge_map_iso e, hasMatchingContainingEveryEdge_map_iso e.symm⟩

private lemma hasMatchingAtLeastContainingEveryEdge_map_iso {G : SimpleGraph V}
    {G' : SimpleGraph W} (e : G ≃g G') {m : ℕ}
    (h : HasMatchingAtLeastContainingEveryEdge G m) :
    HasMatchingAtLeastContainingEveryEdge G' m := by
  obtain ⟨⟨M₀, hM₀, hcard₀⟩, hedge⟩ := h
  have hinj : Function.Injective e.toHom := e.injective
  have hncard : ∀ M : G.Subgraph, (M.map e.toHom).edgeSet.ncard = M.edgeSet.ncard := fun M ↦ by
    rw [SimpleGraph.Subgraph.edgeSet_map,
      Set.ncard_image_of_injective _ (Sym2.map.injective hinj)]
  refine ⟨⟨M₀.map e.toHom, (SimpleGraph.Subgraph.Iso.isMatching_map e).mpr hM₀,
    by rwa [hncard]⟩, fun u' v' huv' ↦ ?_⟩
  obtain ⟨M, hM, hcard, hadj⟩ := hedge ((e.symm.map_adj_iff).mpr huv')
  exact ⟨M.map e.toHom, (SimpleGraph.Subgraph.Iso.isMatching_map e).mpr hM,
    by rwa [hncard], ⟨e.symm u', e.symm v', hadj, e.apply_symm_apply u', e.apply_symm_apply v'⟩⟩

/-- Isomorphism invariance of `HasMatchingAtLeastContainingEveryEdge`. -/
theorem hasMatchingAtLeastContainingEveryEdge_congr {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (m : ℕ) :
    HasMatchingAtLeastContainingEveryEdge G m ↔ HasMatchingAtLeastContainingEveryEdge G' m :=
  ⟨hasMatchingAtLeastContainingEveryEdge_map_iso e,
    hasMatchingAtLeastContainingEveryEdge_map_iso e.symm⟩

private lemma hasOneFactorContainingEveryEdge_map_iso {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (h : HasOneFactorContainingEveryEdge G) :
    HasOneFactorContainingEveryEdge G' := by
  have hpm : ∀ {M : G.Subgraph}, M.IsPerfectMatching → (M.map e.toHom).IsPerfectMatching := by
    rintro M ⟨hM, hspan⟩
    exact ⟨(SimpleGraph.Subgraph.Iso.isMatching_map e).mpr hM,
      fun x ↦ ⟨e.symm x, hspan (e.symm x), e.apply_symm_apply x⟩⟩
  obtain ⟨⟨M₀, hM₀⟩, hedge⟩ := h
  refine ⟨⟨M₀.map e.toHom, hpm hM₀⟩, fun u' v' huv' ↦ ?_⟩
  obtain ⟨M, hM, hadj⟩ := hedge ((e.symm.map_adj_iff).mpr huv')
  exact ⟨M.map e.toHom, hpm hM,
    ⟨e.symm u', e.symm v', hadj, e.apply_symm_apply u', e.apply_symm_apply v'⟩⟩

/-- Isomorphism invariance of `HasOneFactorContainingEveryEdge`. -/
theorem hasOneFactorContainingEveryEdge_congr {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') :
    HasOneFactorContainingEveryEdge G ↔ HasOneFactorContainingEveryEdge G' :=
  ⟨hasOneFactorContainingEveryEdge_map_iso e, hasOneFactorContainingEveryEdge_map_iso e.symm⟩

end Definitions

/-! ### Matching cardinalities, pruning, and $1$-factor equivalence -/

section MatchingCard

variable {V : Type*}

private lemma isMatching_verts_ncard_eq_two_mul [Finite V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) : M.verts.ncard = 2 * M.edgeSet.ncard := by
  classical
  cases nonempty_fintype V
  have hdisj : (M.edgeSet.toFinset : Set (Sym2 V)).PairwiseDisjoint
      (fun e : Sym2 V ↦ (e : Set V).toFinset) := by
    intro e₁ he₁ e₂ he₂ hne
    rw [Finset.mem_coe, Set.mem_toFinset] at he₁ he₂
    change Disjoint (e₁ : Set V).toFinset (e₂ : Set V).toFinset
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Set.mem_toFinset] at hx₁ hx₂
    obtain ⟨w₁, hw₁⟩ := Sym2.mem_iff_exists.mp hx₁
    obtain ⟨w₂, hw₂⟩ := Sym2.mem_iff_exists.mp hx₂
    have hadj₁ : M.Adj x w₁ := by rwa [hw₁, SimpleGraph.Subgraph.mem_edgeSet] at he₁
    have hadj₂ : M.Adj x w₂ := by rwa [hw₂, SimpleGraph.Subgraph.mem_edgeSet] at he₂
    have hw : w₁ = w₂ := hM.eq_of_adj_left hadj₁ hadj₂
    exact hne (hw₁.trans (hw ▸ hw₂.symm))
  have hbi : M.verts.toFinset =
      M.edgeSet.toFinset.biUnion (fun e : Sym2 V ↦ (e : Set V).toFinset) := by
    ext v
    simp [hM.verts_eq_biUnion_edgeSet]
  have hcard2 : ∀ e ∈ M.edgeSet.toFinset, ((e : Set V).toFinset).card = 2 := by
    intro e he
    rw [Set.mem_toFinset] at he
    refine Sym2.ind (fun u v huv ↦ ?_) e he
    have hset : ((s(u, v) : Sym2 V) : Set V) = {u, v} := by ext x; simp
    rw [← Set.ncard_eq_toFinset_card', hset, Set.ncard_pair huv.ne]
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card', hbi, Finset.card_biUnion hdisj,
    Finset.sum_congr rfl hcard2, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma exists_submatching_of_subset_edgeSet {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) {E : Set (Sym2 V)} (hE : E ⊆ M.edgeSet) :
    ∃ M' : G.Subgraph, M'.IsMatching ∧ M'.edgeSet = E ∧ ∀ u v, M'.Adj u v ↔ s(u, v) ∈ E := by
  let N : G.Subgraph := M.deleteEdges Eᶜ
  let M' : G.Subgraph := N.induce N.support
  have hadjN : ∀ u v, N.Adj u v ↔ s(u, v) ∈ E := fun u v ↦ by
    simp only [N, SimpleGraph.Subgraph.deleteEdges_adj, Set.mem_compl_iff, not_not]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hE h, h⟩⟩
  have hadjM' : ∀ u v, M'.Adj u v ↔ s(u, v) ∈ E := fun u v ↦ by
    simp only [M', SimpleGraph.Subgraph.induce_adj, SimpleGraph.Subgraph.mem_support, hadjN]
    refine ⟨fun h ↦ h.2.2, fun h ↦ ⟨⟨v, h⟩, ⟨u, ?_⟩, h⟩⟩
    rwa [Sym2.eq_swap]
  refine ⟨M', ?_, ?_, hadjM'⟩
  · intro v hv
    obtain ⟨w, hvw⟩ := (SimpleGraph.Subgraph.mem_support N).mp hv
    rw [hadjN] at hvw
    refine ⟨w, (hadjM' v w).mpr hvw, fun y hy ↦ ?_⟩
    exact hM.eq_of_adj_left (hE ((hadjM' v y).mp hy)) (hE hvw)
  · ext e
    refine Sym2.ind (fun u v ↦ ?_) e
    exact hadjM' u v

private lemma exists_isMatchingOfSize_of_le {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) {m : ℕ} (hm : m ≤ M.edgeSet.ncard) :
    ∃ M' : G.Subgraph, IsMatchingOfSize G m M' := by
  obtain ⟨E, hEM, hEcard⟩ := Set.exists_subset_card_eq hm
  obtain ⟨M', hM', hEdge, -⟩ := exists_submatching_of_subset_edgeSet hM hEM
  exact ⟨M', hM', (congrArg Set.ncard hEdge).trans hEcard⟩

private lemma exists_isMatchingOfSize_adj_of_le [Finite V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) {u v : V} (huv : M.Adj u v) {m : ℕ}
    (hm1 : 1 ≤ m) (hm : m ≤ M.edgeSet.ncard) :
    ∃ M' : G.Subgraph, IsMatchingOfSize G m M' ∧ M'.Adj u v := by
  have he_mem : s(u, v) ∈ M.edgeSet := huv
  have hfin : M.edgeSet.Finite := Set.toFinite M.edgeSet
  have hdiff_card : m - 1 ≤ (M.edgeSet \ {s(u, v)}).ncard := by
    have h1 := Set.ncard_sdiff_singleton_of_mem he_mem
    omega
  obtain ⟨E₀, hE₀sub, hE₀card⟩ := Set.exists_subset_card_eq hdiff_card
  let E : Set (Sym2 V) := insert s(u, v) E₀
  have hEsub : E ⊆ M.edgeSet := Set.insert_subset he_mem (hE₀sub.trans Set.sdiff_subset)
  have hnotMem : s(u, v) ∉ E₀ := fun h ↦ (hE₀sub h).2 rfl
  have hEcard : E.ncard = m := by
    rw [Set.ncard_insert_of_notMem hnotMem (hfin.subset (hE₀sub.trans Set.sdiff_subset)), hE₀card]
    omega
  obtain ⟨M', hM', hEdge, hadj⟩ := exists_submatching_of_subset_edgeSet hM hEsub
  exact ⟨M', ⟨hM', (congrArg Set.ncard hEdge).trans hEcard⟩, (hadj u v).mpr (Set.mem_insert _ _)⟩

/-- For `1 ≤ m` on a finite vertex type, having a matching of exact size `m` containing every edge
is equivalent to having a matching of size at least `m` containing every edge. -/
theorem hasMatchingContainingEveryEdge_iff_atLeast [Finite V] {G : SimpleGraph V} {m : ℕ}
    (hm : 1 ≤ m) :
    HasMatchingContainingEveryEdge G m ↔ HasMatchingAtLeastContainingEveryEdge G m := by
  constructor
  · rintro ⟨⟨M₀, hM₀, hcard₀⟩, hedge⟩
    refine ⟨⟨M₀, hM₀, hcard₀.symm.le⟩, fun u v huv ↦ ?_⟩
    obtain ⟨M, ⟨hM, hcard⟩, hadj⟩ := hedge huv
    exact ⟨M, hM, hcard.symm.le, hadj⟩
  · rintro ⟨⟨M₀, hM₀, hcard₀⟩, hedge⟩
    refine ⟨exists_isMatchingOfSize_of_le hM₀ hcard₀, fun u v huv ↦ ?_⟩
    obtain ⟨M, hM, hcard, hadj⟩ := hedge huv
    exact exists_isMatchingOfSize_adj_of_le hM hadj hm hcard

/-- On an even-order finite graph, a subgraph is a perfect matching if and only if it is a matching
of size `Fintype.card V / 2`. -/
theorem isPerfectMatching_iff_isMatchingOfSize [Fintype V] {G : SimpleGraph V}
    (hEven : Even (Fintype.card V)) {M : G.Subgraph} :
    M.IsPerfectMatching ↔ IsMatchingOfSize G (Fintype.card V / 2) M := by
  constructor
  · rintro ⟨hM, hspan⟩
    refine ⟨hM, ?_⟩
    have hverts : M.verts.ncard = Fintype.card V := by
      rw [hspan.verts_eq_univ, Set.ncard_univ, Nat.card_eq_fintype_card]
    have h2 := isMatching_verts_ncard_eq_two_mul hM
    omega
  · rintro ⟨hM, hcard⟩
    refine ⟨hM, SimpleGraph.Subgraph.isSpanning_iff.mpr ?_⟩
    have hverts : M.verts.ncard = (Set.univ : Set V).ncard := by
      rw [isMatching_verts_ncard_eq_two_mul hM, hcard, Set.ncard_univ, Nat.card_eq_fintype_card]
      obtain ⟨r, hr⟩ := hEven
      omega
    exact Set.eq_of_subset_of_ncard_le (Set.subset_univ _) hverts.ge Set.finite_univ

/-- On an even-order finite graph, `HasOneFactorContainingEveryEdge G` is equivalent to
`HasMatchingContainingEveryEdge G (Fintype.card V / 2)`. -/
theorem hasOneFactorContainingEveryEdge_iff_hasMatchingContainingEveryEdge [Fintype V]
    {G : SimpleGraph V} (hEven : Even (Fintype.card V)) :
    HasOneFactorContainingEveryEdge G ↔
      HasMatchingContainingEveryEdge G (Fintype.card V / 2) := by
  simp_rw [HasOneFactorContainingEveryEdge, HasMatchingContainingEveryEdge,
    isPerfectMatching_iff_isMatchingOfSize hEven]

end MatchingCard

/-! ### Deleted-vertex odd-component count $o(G - S)$ -/

section OddCompCount

variable {V : Type*}

/-- The number `o(G - S)` of odd connected components of the graph `G - S` obtained by deleting
`S` from `G`. -/
@[expose]
noncomputable def oddCompCount (G : SimpleGraph V) (S : Finset V) : ℕ :=
  ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.oddComponents.ncard

theorem oddCompCount_def (G : SimpleGraph V) (S : Finset V) :
    oddCompCount G S = ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.oddComponents.ncard := rfl

/-- `S` is a Tutte violator of `G` if and only if `S.card < oddCompCount G S`. -/
theorem isTutteViolator_coe_iff (G : SimpleGraph V) (S : Finset V) :
    G.IsTutteViolator (S : Set V) ↔ S.card < oddCompCount G S := by
  rw [SimpleGraph.IsTutteViolator, Set.ncard_coe_finset, oddCompCount]

private lemma oddComponents_ncard_congr {U₁ U₂ : Type*} {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂}
    (φ : H₁ ≃g H₂) : H₁.oddComponents.ncard = H₂.oddComponents.ncard := by
  have hsupp : ∀ c : H₁.ConnectedComponent,
      (φ.connectedComponentEquiv c).supp.ncard = c.supp.ncard := fun c ↦ by
    simp only [SimpleGraph.ConnectedComponent.ncard_supp]
    exact (Nat.card_congr (SimpleGraph.ConnectedComponent.isoEquivSupp φ c)).symm
  have himg : φ.connectedComponentEquiv '' H₁.oddComponents = H₂.oddComponents := by
    ext c₂
    simp only [Set.mem_image, SimpleGraph.oddComponents, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨c₁, hc₁, rfl⟩
      rwa [hsupp]
    · intro hc₂
      refine ⟨φ.connectedComponentEquiv.symm c₂, ?_, φ.connectedComponentEquiv.apply_symm_apply c₂⟩
      have h := hsupp (φ.connectedComponentEquiv.symm c₂)
      rw [φ.connectedComponentEquiv.apply_symm_apply] at h
      rwa [← h]
  rw [← himg, Set.ncard_image_of_injective _ φ.connectedComponentEquiv.injective]

/-- `oddCompCount G S` coincides with the `ncard` of `oddComponents` of `G.induce (S : Set V)ᶜ`. -/
theorem oddCompCount_eq_induce_compl (G : SimpleGraph V) (S : Finset V) :
    oddCompCount G S = (G.induce (S : Set V)ᶜ).oddComponents.ncard := by
  let φ : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe ≃g G.induce (S : Set V)ᶜ :=
    { toFun := fun x ↦ ⟨x.1, x.2.2⟩
      invFun := fun x ↦ ⟨x.1, ⟨Set.mem_univ x.1, x.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {a b} ↦ by simp [a.2.2, b.2.2] }
  exact oddComponents_ncard_congr φ

/-- Deleting the empty vertex set leaves `G.oddComponents.ncard` odd components. -/
@[simp]
theorem oddCompCount_empty (G : SimpleGraph V) :
    oddCompCount G ∅ = G.oddComponents.ncard := by
  rw [oddCompCount, Finset.coe_empty]
  let φ : ((⊤ : G.Subgraph).deleteVerts (∅ : Set V)).coe ≃g G :=
    { toFun := fun x ↦ x.1
      invFun := fun v ↦ ⟨v, by simp⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by simp }
  exact oddComponents_ncard_congr φ

/-- Deleting all vertices of a finite graph leaves zero odd components. -/
@[simp]
theorem oddCompCount_univ [Fintype V] (G : SimpleGraph V) :
    oddCompCount G Finset.univ = 0 := by
  rw [oddCompCount, Finset.coe_univ]
  have hempty : IsEmpty ((⊤ : G.Subgraph).deleteVerts (Set.univ : Set V)).verts :=
    ⟨fun x ↦ x.2.2 (Set.mem_univ x.1)⟩
  rw [Set.eq_empty_of_isEmpty
    ((⊤ : G.Subgraph).deleteVerts (Set.univ : Set V)).coe.oddComponents, Set.ncard_empty]

private lemma natCard_deleteVerts [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    Nat.card ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts = Fintype.card V - S.card := by
  rw [Nat.card_coe_set_eq, SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top,
    Set.ncard_sdiff (Set.subset_univ _) (S.finite_toSet), Set.ncard_univ,
    Nat.card_eq_fintype_card, Set.ncard_coe_finset]

/-- Deleting `S` leaves at most `Fintype.card V - S.card` odd components, so
`S.card + oddCompCount G S ≤ Fintype.card V`. -/
theorem card_add_oddCompCount_le [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    S.card + oddCompCount G S ≤ Fintype.card V := by
  let H := ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe
  let rep : H.ConnectedComponent → ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts :=
    fun c ↦ (c.nonempty_supp).some
  have hinj : Function.Injective rep := by
    intro c₁ c₂ h
    have hmem₁ : rep c₁ ∈ c₁.supp := (c₁.nonempty_supp).some_mem
    have hmem₂ : rep c₁ ∈ c₂.supp := h ▸ (c₂.nonempty_supp).some_mem
    exact SimpleGraph.ConnectedComponent.eq_of_common_vertex hmem₁ hmem₂
  have hle1 : oddCompCount G S ≤ Nat.card H.ConnectedComponent := by
    rw [oddCompCount, ← Set.ncard_univ H.ConnectedComponent]
    exact Set.ncard_le_ncard (Set.subset_univ _)
  have hle2 : Nat.card H.ConnectedComponent ≤
      Nat.card ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts :=
    Nat.card_le_card_of_injective rep hinj
  rw [natCard_deleteVerts G S] at hle2
  have hScard : S.card ≤ Fintype.card V := Finset.card_le_univ S
  omega

/-- Parity identity `oddCompCount G S ≡ Fintype.card V - S.card [MOD 2]`. -/
theorem oddCompCount_modEq_sub [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    oddCompCount G S ≡ Fintype.card V - S.card [MOD 2] := by
  have hodd : Odd (oddCompCount G S) ↔ Odd (Fintype.card V - S.card) := by
    rw [oddCompCount, SimpleGraph.odd_ncard_oddComponents, natCard_deleteVerts]
  rw [Nat.odd_iff, Nat.odd_iff] at hodd
  rw [Nat.ModEq]
  omega

/-- Parity identity `oddCompCount G S ≡ S.card + k [MOD 2]` whenever
`Fintype.card V ≡ k [MOD 2]`. -/
theorem oddCompCount_modEq_add [Fintype V] (G : SimpleGraph V) (S : Finset V) {k : ℕ}
    (hk : Fintype.card V ≡ k [MOD 2]) :
    oddCompCount G S ≡ S.card + k [MOD 2] := by
  have h1 := oddCompCount_modEq_sub G S
  have hS : S.card ≤ Fintype.card V := Finset.card_le_univ S
  rw [Nat.ModEq] at h1 hk ⊢
  omega

end OddCompCount

/-! ### Auxiliary join $G \vee K_k$ and Little–Grant–Holton characterization -/

section JoinTutte

variable {V : Type*}

/-- Internal auxiliary graph join $G \vee K_k$ on vertex type `V ⊕ Fin k`. -/
private def joinClique (G : SimpleGraph V) (k : ℕ) : SimpleGraph (V ⊕ Fin k) where
  Adj
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | Sum.inr i, Sum.inr j => i ≠ j
  symm.symm
    | Sum.inl _, Sum.inl _, h => G.adj_symm h
    | Sum.inl _, Sum.inr _, h => h
    | Sum.inr _, Sum.inl _, h => h
    | Sum.inr _, Sum.inr _, h => h.symm
  loopless.irrefl
    | Sum.inl u, h => G.loopless.irrefl u h
    | Sum.inr _, h => h rfl

private def joinCliqueInlEmb (G : SimpleGraph V) (k : ℕ) : G ↪g joinClique G k where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

private lemma joinClique_not_isTutteViolator_of_not_range_subset [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (hEven : Even (Fintype.card V + k))
    {U : Set (V ⊕ Fin k)} (hU : ¬ Set.range Sum.inr ⊆ U) :
    ¬ (joinClique G k).IsTutteViolator U := by
  classical
  obtain ⟨y, ⟨i, rfl⟩, hiU⟩ := Set.not_subset.mp hU
  let H := joinClique G k
  let K := ((⊤ : H.Subgraph).deleteVerts U).coe
  let x₀ : ((⊤ : H.Subgraph).deleteVerts U).verts := ⟨Sum.inr i, ⟨Set.mem_univ _, hiU⟩⟩
  have huniv : K.IsUniversal x₀ := by
    intro z hz
    have hne : (Sum.inr i : V ⊕ Fin k) ≠ z.1 := fun h ↦ hz (Subtype.ext h)
    refine ⟨x₀.2, z.2, ?_⟩
    rcases z with ⟨u | j, hzmem⟩
    · trivial
    · exact fun hij ↦ hne (congrArg Sum.inr hij)
  have hconn : K.Connected := SimpleGraph.Connected.of_isUniversal huniv
  have hcard1 : Nat.card K.ConnectedComponent = 1 :=
    SimpleGraph.card_connectedComponent_eq_one_iff.mpr hconn
  have hle1 : K.oddComponents.ncard ≤ 1 := by
    calc K.oddComponents.ncard
        ≤ (Set.univ : Set K.ConnectedComponent).ncard := Set.ncard_le_ncard (Set.subset_univ _)
      _ = Nat.card K.ConnectedComponent := Set.ncard_univ _
      _ = 1 := hcard1
  rw [SimpleGraph.IsTutteViolator, not_lt]
  change K.oddComponents.ncard ≤ U.ncard
  by_cases hU0 : U.ncard = 0
  · have hUemp : U = ∅ := (Set.ncard_eq_zero (Set.toFinite U)).mp hU0
    have hKcard : Nat.card ((⊤ : H.Subgraph).deleteVerts U).verts = Fintype.card V + k := by
      rw [hUemp, Nat.card_coe_set_eq, SimpleGraph.Subgraph.deleteVerts_verts,
        SimpleGraph.Subgraph.verts_top, Set.sdiff_empty, Set.ncard_univ,
        Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
    have hnodd : ¬ Odd K.oddComponents.ncard := by
      rw [SimpleGraph.odd_ncard_oddComponents, hKcard]
      exact Nat.not_odd_iff_even.mpr hEven
    have hK0 : K.oddComponents.ncard = 0 := by
      have : K.oddComponents.ncard = 0 ∨ K.oddComponents.ncard = 1 := by omega
      rcases this with h0 | h1
      · exact h0
      · exfalso; exact hnodd (h1 ▸ odd_one)
    omega
  · omega

private def joinCliqueDeleteIso (G : SimpleGraph V) (k : ℕ) (S : Finset V) :
    ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe ≃g
      ((⊤ : (joinClique G k).Subgraph).deleteVerts
        ((Sum.inl '' (S : Set V)) ∪ Set.range Sum.inr)).coe where
  toFun x := ⟨Sum.inl x.1, ⟨Set.mem_univ _, by
    rintro (⟨v, hvS, heq⟩ | ⟨i, ⟨⟩⟩)
    exact x.2.2 (Sum.inl_injective heq ▸ hvS)⟩⟩
  invFun y := ⟨match y.1, y.2 with
    | Sum.inl v, _ => v
    | Sum.inr i, hy => False.elim (hy.2 (Or.inr ⟨i, rfl⟩)), by
    rcases y with ⟨v | i, hy⟩
    · refine ⟨Set.mem_univ v, fun hvS ↦ hy.2 (Or.inl ⟨v, hvS, rfl⟩)⟩
    · exact False.elim (hy.2 (Or.inr ⟨i, rfl⟩))⟩
  left_inv x := by ext; rfl
  right_inv y := by
    rcases y with ⟨v | i, hy⟩
    · rfl
    · exact False.elim (hy.2 (Or.inr ⟨i, rfl⟩))
  map_rel_iff' {a b} := by
    refine ⟨fun h ↦ ⟨a.2, b.2, h.2.2⟩, fun h ↦ ⟨⟨Set.mem_univ _, ?_⟩, ⟨Set.mem_univ _, ?_⟩, h.2.2⟩⟩
    · rintro (⟨v, hvS, heq⟩ | ⟨i, ⟨⟩⟩)
      exact a.2.2 (Sum.inl_injective heq ▸ hvS)
    · rintro (⟨v, hvS, heq⟩ | ⟨i, ⟨⟩⟩)
      exact b.2.2 (Sum.inl_injective heq ▸ hvS)

private lemma joinClique_ub_ncard (k : ℕ) (S : Finset V) :
    ((Sum.inl '' (S : Set V) : Set (V ⊕ Fin k)) ∪ Set.range Sum.inr).ncard = S.card + k := by
  have hdisj : Disjoint (Sum.inl '' (S : Set V) : Set (V ⊕ Fin k)) (Set.range Sum.inr) := by
    rw [Set.disjoint_left]
    rintro _ ⟨v, -, rfl⟩ ⟨i, ⟨⟩⟩
  rw [Set.ncard_union_eq hdisj ((S.finite_toSet).image _) (Set.finite_range _),
    Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_coe_finset,
    Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma joinClique_exists_isPerfectMatching_iff [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (hEven : Even (Fintype.card V + k)) :
    (∃ M' : (joinClique G k).Subgraph, M'.IsPerfectMatching) ↔
      ∀ S : Finset V, oddCompCount G S ≤ S.card + k := by
  classical
  rw [SimpleGraph.tutte]
  constructor
  · intro h S
    let U : Set (V ⊕ Fin k) := (Sum.inl '' (S : Set V)) ∪ Set.range Sum.inr
    have hnot := h U
    rw [SimpleGraph.IsTutteViolator, joinClique_ub_ncard,
      ← oddComponents_ncard_congr (joinCliqueDeleteIso G k S), not_lt] at hnot
    exact hnot
  · intro h U
    by_cases hU : Set.range Sum.inr ⊆ U
    · let S : Finset V := Finset.univ.filter (fun v ↦ Sum.inl v ∈ U)
      have hUeq : U = (Sum.inl '' (S : Set V)) ∪ Set.range Sum.inr := by
        ext x
        rcases x with v | i
        · simp [S]
        · simp only [Set.mem_union, Set.mem_image, reduceCtorEq, and_false, exists_false,
            Set.mem_range, Sum.inr.injEq, exists_eq, or_true, iff_true]
          exact hU ⟨i, rfl⟩
      rw [hUeq, SimpleGraph.IsTutteViolator, joinClique_ub_ncard,
        ← oddComponents_ncard_congr (joinCliqueDeleteIso G k S), not_lt]
      exact h S
    · exact joinClique_not_isTutteViolator_of_not_range_subset G k hEven hU

private lemma restrict_isPerfectMatching_joinClique [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {M' : (joinClique G k).Subgraph} (hM' : M'.IsPerfectMatching) :
    ∃ M : G.Subgraph, M.IsMatching ∧ (Fintype.card V - k) / 2 ≤ M.edgeSet.ncard := by
  let M : G.Subgraph :=
    { verts := {v : V | ∃ w : V, M'.Adj (Sum.inl v) (Sum.inl w)}
      Adj := fun u v ↦ M'.Adj (Sum.inl u) (Sum.inl v)
      adj_sub := fun h ↦ M'.adj_sub h
      edge_vert := fun {u v} h ↦ ⟨v, h⟩
      symm := ⟨fun _ _ h ↦ h.symm⟩ }
  have hM : M.IsMatching := by
    rintro v ⟨w, hvw⟩
    refine ⟨w, hvw, fun y hy ↦ ?_⟩
    change M'.Adj (Sum.inl v) (Sum.inl y) at hy
    exact Sum.inl_injective (hM'.1.eq_of_adj_left hy hvw)
  have hexp : ∀ v : ↑(M.vertsᶜ), ∃ i : Fin k, M'.Adj (Sum.inl v.1) (Sum.inr i) := by
    rintro ⟨v, hv⟩
    obtain ⟨z, hz, -⟩ := hM'.1 (hM'.2 (Sum.inl v))
    rcases z with w | i
    · exact False.elim (hv ⟨w, hz⟩)
    · exact ⟨i, hz⟩
  choose f hf using hexp
  have hfinj : Function.Injective f := fun a b hab ↦ by
    have h1 := hf a
    have h2 : M'.Adj (Sum.inl b.1) (Sum.inr (f a)) := hab ▸ hf b
    exact Subtype.ext (Sum.inl_injective (hM'.1.eq_of_adj_right h1 h2))
  have hcompl_le : (M.vertsᶜ).ncard ≤ k := by
    rw [← Nat.card_coe_set_eq]
    calc Nat.card ↑(M.vertsᶜ)
        ≤ Nat.card (Fin k) := Nat.card_le_card_of_injective f hfinj
      _ = k := by simp
  have hsum : M.verts.ncard + (M.vertsᶜ).ncard = Fintype.card V := by
    have h := Set.ncard_add_ncard_compl M.verts
    rwa [Nat.card_eq_fintype_card] at h
  have hverts := isMatching_verts_ncard_eq_two_mul hM
  exact ⟨M, hM, by omega⟩

private def joinBipartite (V : Type*) (k : ℕ) : SimpleGraph (V ⊕ Fin k) where
  Adj
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | _, _ => False
  symm.symm
    | Sum.inl _, Sum.inl _, h => h
    | Sum.inl _, Sum.inr _, h => h
    | Sum.inr _, Sum.inl _, h => h
    | Sum.inr _, Sum.inr _, h => h
  loopless.irrefl
    | Sum.inl _, h => h
    | Sum.inr _, h => h

private lemma joinBipartite_le_joinClique (G : SimpleGraph V) (k : ℕ) :
    joinBipartite V k ≤ joinClique G k := by
  rintro (u | i) (v | j) h
  · exact False.elim h
  · trivial
  · trivial
  · exact False.elim h

private lemma extend_isMatching_to_joinClique [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : k ≤ Fintype.card V) (hmod : k ≡ Fintype.card V [MOD 2])
    {M : G.Subgraph} (hM : M.IsMatching)
    (hcard : (Fintype.card V - k) / 2 ≤ M.edgeSet.ncard) :
    ∃ M' : (joinClique G k).Subgraph,
      M'.IsPerfectMatching ∧ ∀ u v : V, M'.Adj (Sum.inl u) (Sum.inl v) ↔ M.Adj u v := by
  let H := joinClique G k
  have hverts := isMatching_verts_ncard_eq_two_mul hM
  have hsum : M.verts.ncard + (M.vertsᶜ).ncard = Fintype.card V := by
    have h := Set.ncard_add_ncard_compl M.verts
    rwa [Nat.card_eq_fintype_card] at h
  have hmod' : k % 2 = Fintype.card V % 2 := hmod
  have hexp_le : (M.vertsᶜ).ncard ≤ (Set.univ : Set (Fin k)).ncard := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  obtain ⟨T, -, hTcard⟩ := Set.exists_subset_card_eq hexp_le
  let sL : Set (V ⊕ Fin k) := Sum.inl '' M.vertsᶜ
  let sR : Set (V ⊕ Fin k) := Sum.inr '' T
  have hsL_card : sL.ncard = (M.vertsᶜ).ncard :=
    Set.ncard_image_of_injective _ Sum.inl_injective
  have hsR_card : sR.ncard = T.ncard :=
    Set.ncard_image_of_injective _ Sum.inr_injective
  have heq_card : sL.ncard = sR.ncard := by rw [hsL_card, hsR_card, hTcard]
  obtain ⟨eLR⟩ : Nonempty (sL ≃ sR) := by
    rw [← Cardinal.eq, ← sL.cast_ncard (Set.toFinite sL), ← sR.cast_ncard (Set.toFinite sR),
      heq_card]
  have hdisjLR : Disjoint sL sR := by
    rw [Set.disjoint_left]
    rintro _ ⟨v, -, rfl⟩ ⟨i, -, ⟨⟩⟩
  have hadjLR : ∀ x : sL, (joinBipartite V k).Adj x.1 (eLR x).1 := by
    rintro ⟨_, ⟨v, hv, rfl⟩⟩
    obtain ⟨_, ⟨i, -, rfl⟩⟩ := eLR ⟨Sum.inl v, ⟨v, hv, rfl⟩⟩
    trivial
  obtain ⟨M₂₀, hM₂₀verts, hM₂₀⟩ :=
    SimpleGraph.Subgraph.IsMatching.exists_of_disjoint_sets_of_equiv hdisjLR eLR hadjLR
  let M₂ : H.Subgraph := M₂₀.map (SimpleGraph.Hom.ofLE (joinBipartite_le_joinClique G k))
  have hM₂ : M₂.IsMatching := hM₂₀.map_ofLE (joinBipartite_le_joinClique G k)
  have hM₂verts : M₂.verts = sL ∪ sR := by
    simp [M₂, hM₂₀verts]
  let sC : Set (V ⊕ Fin k) := Sum.inr '' Tᶜ
  have hcliqueC : H.IsClique sC := by
    rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩ hne
    exact fun hij ↦ hne (congrArg Sum.inr hij)
  have hTsum : T.ncard + (Tᶜ).ncard = k := by
    have h := Set.ncard_add_ncard_compl T
    rwa [Nat.card_eq_fintype_card, Fintype.card_fin] at h
  have hevenC : Even sC.ncard := by
    rw [Set.ncard_image_of_injective _ Sum.inr_injective]
    refine Nat.even_iff.mpr ?_
    omega
  obtain ⟨M₃, hM₃verts, hM₃⟩ :=
    (hcliqueC.even_iff_exists_isMatching (Set.toFinite sC)).mp hevenC
  let M₁ : H.Subgraph := M.map (joinCliqueInlEmb G k).toHom
  have hM₁ : M₁.IsMatching := hM.map (joinCliqueInlEmb G k).toHom Sum.inl_injective
  have hM₁verts : M₁.verts = Sum.inl '' M.verts := rfl
  have hdisj12 : Disjoint M₁.support M₂.support := by
    rw [hM₁.support_eq_verts, hM₂.support_eq_verts, hM₁verts, hM₂verts, Set.disjoint_left]
    rintro _ ⟨v, hv, rfl⟩ (⟨w, hw, hw'⟩ | ⟨i, -, ⟨⟩⟩)
    exact hw (Sum.inl_injective hw' ▸ hv)
  have hM12 : (M₁ ⊔ M₂).IsMatching := hM₁.sup hM₂ hdisj12
  have hdisj123 : Disjoint (M₁ ⊔ M₂).support M₃.support := by
    rw [hM12.support_eq_verts, hM₃.support_eq_verts, SimpleGraph.Subgraph.verts_sup,
      hM₁verts, hM₂verts, hM₃verts, Set.disjoint_left]
    rintro _ (⟨v, -, rfl⟩ | (⟨v, -, rfl⟩ | ⟨i, hi, rfl⟩)) ⟨j, hj, heq⟩
    · nomatch heq
    · nomatch heq
    · exact hj (Sum.inr_injective heq ▸ hi)
  refine ⟨(M₁ ⊔ M₂) ⊔ M₃, ⟨hM12.sup hM₃ hdisj123, ?_⟩, fun u v ↦ ?_⟩
  · rw [SimpleGraph.Subgraph.isSpanning_iff, SimpleGraph.Subgraph.verts_sup,
      SimpleGraph.Subgraph.verts_sup, hM₁verts, hM₂verts, hM₃verts]
    ext x
    simp only [Set.mem_univ, iff_true]
    rcases x with v | i
    · by_cases hv : v ∈ M.verts
      · exact Or.inl (Or.inl ⟨v, hv, rfl⟩)
      · exact Or.inl (Or.inr (Or.inl ⟨v, hv, rfl⟩))
    · by_cases hi : i ∈ T
      · exact Or.inl (Or.inr (Or.inr ⟨i, hi, rfl⟩))
      · exact Or.inr ⟨i, hi, rfl⟩
  · simp only [SimpleGraph.Subgraph.sup_adj]
    constructor
    · rintro ((h1 | h2) | h3)
      · rcases h1 with ⟨u', v', huv', hu', hv'⟩
        rwa [← Sum.inl_injective hu', ← Sum.inl_injective hv']
      · exfalso
        rcases h2 with ⟨x, y, hxy, hx, hy⟩
        have hbip : (joinBipartite V k).Adj (Sum.inl u) (Sum.inl v) :=
          hx ▸ hy ▸ M₂₀.adj_sub hxy
        exact hbip
      · exfalso
        have hu : Sum.inl u ∈ M₃.verts := h3.fst_mem
        rw [hM₃verts] at hu
        rcases hu with ⟨i, -, ⟨⟩⟩
    · intro huv
      exact Or.inl (Or.inl ⟨u, v, huv, rfl, rfl⟩)

private lemma oddCompCount_lt_of_matching_adj_mem [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : k ≤ Fintype.card V) (hmod : k ≡ Fintype.card V [MOD 2])
    {S : Finset V} {u v : V} (huS : u ∈ S) (hvS : v ∈ S)
    {M : G.Subgraph} (hM : M.IsMatching)
    (hcard : (Fintype.card V - k) / 2 ≤ M.edgeSet.ncard) (hadj : M.Adj u v) :
    oddCompCount G S < S.card + k := by
  obtain ⟨M', hM', hM'inl⟩ := extend_isMatching_to_joinClique hk hmod hM hcard
  have hM'uv : M'.Adj (Sum.inl u) (Sum.inl v) := (hM'inl u v).mpr hadj
  let H := joinClique G k
  let U : Set (V ⊕ Fin k) := (Sum.inl '' (S : Set V)) ∪ Set.range Sum.inr
  have huU : Sum.inl u ∈ U := Or.inl ⟨u, huS, rfl⟩
  have hvU : Sum.inl v ∈ U := Or.inl ⟨v, hvS, rfl⟩
  have huv_ne : (Sum.inl u : V ⊕ Fin k) ≠ Sum.inl v := fun h ↦ hadj.ne (Sum.inl_injective h)
  choose f hf g hgf hg using
    SimpleGraph.ConnectedComponent.odd_matches_node_outside hM' (u := U)
  have hfinj : Function.Injective f := fun c d hcd ↦ by
    have hgeq : g c = g d :=
      Subtype.val_injective <| hM'.1.eq_of_adj_right (hgf c) (hcd ▸ hgf d)
    exact Subtype.val_injective <|
      SimpleGraph.ConnectedComponent.eq_of_common_vertex (hg c) (hgeq ▸ hg d)
  have hf_not_uv : ∀ c, f c ∈ U \ {Sum.inl u, Sum.inl v} := fun c ↦ by
    refine ⟨hf c, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨fun hfu ↦ ?_, fun hfv ↦ ?_⟩
    · have hgc : (g c).1 = Sum.inl v :=
        (hM'.1.eq_of_adj_left hM'uv (hfu ▸ (hgf c).symm)).symm
      exact (g c).2.2 (hgc ▸ hvU)
    · have hgc : (g c).1 = Sum.inl u :=
        (hM'.1.eq_of_adj_left hM'uv.symm (hfv ▸ (hgf c).symm)).symm
      exact (g c).2.2 (hgc ▸ huU)
  have hle_diff : ((⊤ : H.Subgraph).deleteVerts U).coe.oddComponents.ncard ≤
      (U \ {Sum.inl u, Sum.inl v}).ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective (fun c ↦ ⟨f c, hf_not_uv c⟩)
      (fun c d h ↦ hfinj (congrArg Subtype.val h))
  have hpair_sub : ({Sum.inl u, Sum.inl v} : Set (V ⊕ Fin k)) ⊆ U := by
    rintro x (rfl | rfl) <;> assumption
  have hdiff_card : (U \ {Sum.inl u, Sum.inl v}).ncard + 2 = S.card + k := by
    have h1 := Set.ncard_sdiff_add_ncard_of_subset hpair_sub (Set.toFinite U)
    rw [Set.ncard_pair huv_ne, joinClique_ub_ncard] at h1
    exact h1
  have hodd_eq : oddCompCount G S =
      ((⊤ : H.Subgraph).deleteVerts U).coe.oddComponents.ncard :=
    oddComponents_ncard_congr (joinCliqueDeleteIso G k S)
  omega

private lemma deletePair_oddCompCount_eq [DecidableEq V] (G : SimpleGraph V) {u v : V}
    (S₀ : Finset {w : V // w ≠ u ∧ w ≠ v}) :
    oddCompCount (G.induce {w : V | w ≠ u ∧ w ≠ v}) S₀ =
      oddCompCount G (S₀.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ {u, v}) := by
  let V₀ := {w : V | w ≠ u ∧ w ≠ v}
  let G₀ := G.induce V₀
  let S : Finset V := S₀.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ {u, v}
  have hmem_to : ∀ x : ((⊤ : G₀.Subgraph).deleteVerts (S₀ : Set V₀)).verts,
      x.1.1 ∉ (S : Set V) := by
    intro x hxS
    rw [Finset.mem_coe, Finset.mem_union] at hxS
    rcases hxS with hxmap | hxuv
    · obtain ⟨y, hyS₀, hyval⟩ := Finset.mem_map.mp hxmap
      exact x.2.2 (Subtype.ext hyval.symm ▸ hyS₀)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hxuv
      rcases hxuv with hxu | hxv
      · exact x.1.2.1 hxu
      · exact x.1.2.2 hxv
  have hmem_inv : ∀ y : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts,
      (y.1 ≠ u ∧ y.1 ≠ v) ∧ ∀ (huv' : y.1 ≠ u ∧ y.1 ≠ v), (⟨y.1, huv'⟩ : V₀) ∉ (S₀ : Set V₀) := by
    intro y
    refine ⟨⟨fun hyu ↦ y.2.2 ?_, fun hyv ↦ y.2.2 ?_⟩, fun huv' hyS₀ ↦ y.2.2 ?_⟩
    · exact Finset.mem_coe.mpr (Finset.mem_union_right _ (by simp [hyu]))
    · exact Finset.mem_coe.mpr (Finset.mem_union_right _ (by simp [hyv]))
    · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨_, hyS₀, rfl⟩))
  let φ : ((⊤ : G₀.Subgraph).deleteVerts (S₀ : Set V₀)).coe ≃g
      ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe :=
    { toFun := fun x ↦ ⟨x.1.1, ⟨Set.mem_univ _, hmem_to x⟩⟩
      invFun := fun y ↦ ⟨⟨y.1, (hmem_inv y).1⟩, ⟨Set.mem_univ _, (hmem_inv y).2 (hmem_inv y).1⟩⟩
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl
      map_rel_iff' := fun {a b} ↦ by
        refine ⟨fun h ↦ ⟨a.2, b.2, h.2.2⟩,
          fun h ↦ ⟨⟨Set.mem_univ _, hmem_to a⟩, ⟨Set.mem_univ _, hmem_to b⟩, h.2.2⟩⟩ }
  exact oddComponents_ncard_congr φ

/-- **Little–Grant–Holton characterization** for matchings of size at least `(n - k) / 2`
containing any given edge, valid for all `0 ≤ k ≤ n` with `k ≡ n [MOD 2]`. -/
theorem hasMatchingAtLeastContainingEveryEdge_iff [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : k ≤ Fintype.card V) (hmod : k ≡ Fintype.card V [MOD 2]) :
    HasMatchingAtLeastContainingEveryEdge G ((Fintype.card V - k) / 2) ↔
      ∀ S : Finset V, S ⊂ Finset.univ →
        oddCompCount G S ≤ S.card + k ∧
          (oddCompCount G S = S.card + k → G.IsIndepSet (S : Set V)) := by
  classical
  have hEven : Even (Fintype.card V + k) := by
    rw [Nat.even_iff]
    have hm : k % 2 = Fintype.card V % 2 := hmod
    omega
  constructor
  · rintro ⟨⟨M₀, hM₀, hcard₀⟩, hedge⟩ S _
    obtain ⟨M₀', hM₀', -⟩ := extend_isMatching_to_joinClique hk hmod hM₀ hcard₀
    have hle : oddCompCount G S ≤ S.card + k :=
      (joinClique_exists_isPerfectMatching_iff G k hEven).mp ⟨M₀', hM₀'⟩ S
    refine ⟨hle, fun heq u huS v hvS _ huv ↦ ?_⟩
    obtain ⟨M, hM, hcard, hadj⟩ := hedge huv
    have hlt := oddCompCount_lt_of_matching_adj_mem hk hmod huS hvS hM hcard hadj
    omega
  · intro hRHS
    have hAll : ∀ S : Finset V,
        oddCompCount G S ≤ S.card + k ∧
          (oddCompCount G S = S.card + k → G.IsIndepSet (S : Set V)) := fun S ↦ by
      by_cases hS : S = Finset.univ
      · subst hS
        rw [oddCompCount_univ]
        refine ⟨Nat.zero_le _, fun h0 ↦ ?_⟩
        have hempty : (Finset.univ : Finset V).card = 0 := by omega
        rw [Finset.card_eq_zero.mp hempty]
        simp
      · exact hRHS S (Finset.ssubset_univ_iff.mpr hS)
    obtain ⟨M₀', hM₀'⟩ :=
      (joinClique_exists_isPerfectMatching_iff G k hEven).mpr (fun S ↦ (hAll S).1)
    obtain ⟨M₀, hM₀, hcard₀⟩ := restrict_isPerfectMatching_joinClique hM₀'
    refine ⟨⟨M₀, hM₀, hcard₀⟩, fun u v huv ↦ ?_⟩
    by_cases hkn : k = Fintype.card V
    · refine ⟨G.subgraphOfAdj huv, SimpleGraph.Subgraph.IsMatching.subgraphOfAdj huv, ?_, ?_⟩
      · simp [hkn]
      · simp
    · have hklt : k < Fintype.card V := lt_of_le_of_ne hk hkn
      have hmod' : k % 2 = Fintype.card V % 2 := hmod
      have hk2 : k + 2 ≤ Fintype.card V := by omega
      let V₀ := {w : V | w ≠ u ∧ w ≠ v}
      let G₀ : SimpleGraph V₀ := G.induce V₀
      have hcardV₀ : Fintype.card V₀ = Fintype.card V - 2 := by
        have huv_ne : u ≠ v := huv.ne
        rw [Fintype.card_of_subtype (Finset.univ \ {u, v}) (by intro w; simp [V₀, not_or]),
          Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Finset.card_pair huv_ne]
      have hEven₀ : Even (Fintype.card V₀ + k) := by
        rw [hcardV₀, Nat.even_iff]
        omega
      have hTutte₀ : ∀ S₀ : Finset V₀, oddCompCount G₀ S₀ ≤ S₀.card + k := fun S₀ ↦ by
        let S : Finset V := S₀.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ {u, v}
        have hdisjS₀ :
            Disjoint (S₀.map ⟨Subtype.val, Subtype.val_injective⟩) ({u, v} : Finset V) := by
          rw [Finset.disjoint_left]
          intro x hx hxuv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxuv
          obtain ⟨⟨w, hw⟩, -, rfl⟩ := Finset.mem_map.mp hx
          rcases hxuv with hwu | hwv
          · exact hw.1 hwu
          · exact hw.2 hwv
        have hScard : S.card = S₀.card + 2 := by
          rw [Finset.card_union_of_disjoint hdisjS₀, Finset.card_map, Finset.card_pair huv.ne]
        have hnindep : ¬ G.IsIndepSet (S : Set V) := fun hind ↦
          hind (Finset.mem_union_right _ (by simp)) (Finset.mem_union_right _ (by simp)) huv.ne huv
        have hleS := (hAll S).1
        have hneS : oddCompCount G S ≠ S.card + k := fun heq ↦ hnindep ((hAll S).2 heq)
        have hparS := oddCompCount_modEq_add G S hmod.symm
        rw [Nat.ModEq] at hparS
        have hocc_eq : oddCompCount G₀ S₀ = oddCompCount G S := deletePair_oddCompCount_eq G S₀
        omega
      obtain ⟨M₀'', hM₀''⟩ := (joinClique_exists_isPerfectMatching_iff G₀ k hEven₀).mpr hTutte₀
      obtain ⟨N₀, hN₀, hN₀card⟩ := restrict_isPerfectMatching_joinClique hM₀''
      let emb₀ : G₀ ↪g G := SimpleGraph.Embedding.induce V₀
      let N₁ : G.Subgraph := N₀.map emb₀.toHom
      let Euv : G.Subgraph := G.subgraphOfAdj huv
      have hN₁ : N₁.IsMatching := hN₀.map emb₀.toHom Subtype.val_injective
      have hEuv : Euv.IsMatching := SimpleGraph.Subgraph.IsMatching.subgraphOfAdj huv
      have hdisj : Disjoint N₁.verts Euv.verts := by
        rw [Set.disjoint_left]
        intro x hx hxuv
        rcases hx with ⟨⟨w, hw⟩, -, rfl⟩
        simp only [Euv, SimpleGraph.subgraphOfAdj_verts, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hxuv
        rcases hxuv with hwu | hwv
        · exact hw.1 hwu
        · exact hw.2 hwv
      have hdisj_supp : Disjoint N₁.support Euv.support := by
        rwa [hN₁.support_eq_verts, hEuv.support_eq_verts]
      have hsup_match : (N₁ ⊔ Euv).IsMatching := hN₁.sup hEuv hdisj_supp
      have hN₁edge : N₁.edgeSet.ncard = N₀.edgeSet.ncard := by
        have hinj : Function.Injective emb₀.toHom := emb₀.injective
        rw [SimpleGraph.Subgraph.edgeSet_map,
          Set.ncard_image_of_injective _ (Sym2.map.injective hinj)]
      have hEuv_edge : Euv.edgeSet = {s(u, v)} := by
        ext e
        refine Sym2.ind (fun a b ↦ ?_) e
        simp [Euv, Eq.comm]
      have huv_notMem : s(u, v) ∉ N₁.edgeSet := by
        intro hmem
        have huN₁ : u ∈ N₁.verts := SimpleGraph.Subgraph.Adj.fst_mem hmem
        exact Set.disjoint_left.mp hdisj huN₁ (by simp [Euv])
      have hsup_card : (N₁ ⊔ Euv).edgeSet.ncard = N₀.edgeSet.ncard + 1 := by
        rw [SimpleGraph.Subgraph.edgeSet_sup, hEuv_edge, Set.union_singleton,
          Set.ncard_insert_of_notMem huv_notMem (Set.toFinite _), hN₁edge]
      refine ⟨N₁ ⊔ Euv, hsup_match, ?_, SimpleGraph.Subgraph.sup_adj.mpr (Or.inr (by simp [Euv]))⟩
      rw [hsup_card]
      rw [hcardV₀] at hN₀card
      omega

/-- Unconditional all-finsets version of `hasMatchingAtLeastContainingEveryEdge_iff`. -/
theorem hasMatchingAtLeastContainingEveryEdge_iff_forall_finset [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (hk : k ≤ Fintype.card V) (hmod : k ≡ Fintype.card V [MOD 2]) :
    HasMatchingAtLeastContainingEveryEdge G ((Fintype.card V - k) / 2) ↔
      ∀ S : Finset V,
        oddCompCount G S ≤ S.card + k ∧
          (oddCompCount G S = S.card + k → G.IsIndepSet (S : Set V)) := by
  classical
  rw [hasMatchingAtLeastContainingEveryEdge_iff G hk hmod]
  refine ⟨fun h S ↦ ?_, fun h S _ ↦ h S⟩
  by_cases hS : S = Finset.univ
  · subst hS
    rw [oddCompCount_univ]
    refine ⟨Nat.zero_le _, fun h0 ↦ ?_⟩
    have hempty : (Finset.univ : Finset V).card = 0 := by omega
    rw [Finset.card_eq_zero.mp hempty]
    simp
  · exact h S (Finset.ssubset_univ_iff.mpr hS)

/-- **Little–Grant–Holton characterization** for matchings of exact size `(n - k) / 2` containing
any given edge, valid for all `0 ≤ k < n` with `k ≡ n [MOD 2]`. -/
theorem hasMatchingContainingEveryEdge_iff [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : k < Fintype.card V) (hmod : k ≡ Fintype.card V [MOD 2]) :
    HasMatchingContainingEveryEdge G ((Fintype.card V - k) / 2) ↔
      ∀ S : Finset V, S ⊂ Finset.univ →
        oddCompCount G S ≤ S.card + k ∧
          (oddCompCount G S = S.card + k → G.IsIndepSet (S : Set V)) := by
  have hm1 : 1 ≤ (Fintype.card V - k) / 2 := by
    have hmod' : k % 2 = Fintype.card V % 2 := hmod
    omega
  rw [hasMatchingContainingEveryEdge_iff_atLeast hm1,
    hasMatchingAtLeastContainingEveryEdge_iff G hk.le hmod]

/-- All-finsets version of `hasMatchingContainingEveryEdge_iff` for `k < Fintype.card V`. -/
theorem hasMatchingContainingEveryEdge_iff_forall_finset [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : k < Fintype.card V) (hmod : k ≡ Fintype.card V [MOD 2]) :
    HasMatchingContainingEveryEdge G ((Fintype.card V - k) / 2) ↔
      ∀ S : Finset V,
        oddCompCount G S ≤ S.card + k ∧
          (oddCompCount G S = S.card + k → G.IsIndepSet (S : Set V)) := by
  have hm1 : 1 ≤ (Fintype.card V - k) / 2 := by
    have hmod' : k % 2 = Fintype.card V % 2 := hmod
    omega
  rw [hasMatchingContainingEveryEdge_iff_atLeast hm1,
    hasMatchingAtLeastContainingEveryEdge_iff_forall_finset G hk.le hmod]

/-- **Little–Grant–Holton $1$-factor characterization**: an even-order finite graph `G` has a
$1$-factor containing any given edge if and only if for every proper subset `S ⊂ V`,
`o(G - S) ≤ |S|` and equality `o(G - S) = |S|` implies `S` is an independent set. -/
theorem hasOneFactorContainingEveryEdge_iff [Fintype V] (G : SimpleGraph V)
    (hEven : Even (Fintype.card V)) :
    HasOneFactorContainingEveryEdge G ↔
      ∀ S : Finset V, S ⊂ Finset.univ →
        oddCompCount G S ≤ S.card ∧
          (oddCompCount G S = S.card → G.IsIndepSet (S : Set V)) := by
  rw [hasOneFactorContainingEveryEdge_iff_hasMatchingContainingEveryEdge hEven]
  by_cases hn0 : Fintype.card V = 0
  · have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
    rw [hn0]
    refine ⟨fun _ S hS ↦ False.elim ?_,
      fun _ ↦ ⟨⟨⊥, fun _ hv ↦ False.elim hv, ?_⟩, fun u ↦ hempty.elim u⟩⟩
    · simp at hS
    · simp
  · have hpos : 0 < Fintype.card V := Nat.pos_of_ne_zero hn0
    have hmod : 0 ≡ Fintype.card V [MOD 2] := by
      rw [Nat.ModEq, Nat.zero_mod]
      exact (Nat.even_iff.mp hEven).symm
    simpa using hasMatchingContainingEveryEdge_iff G hpos hmod

end JoinTutte

/-! ### Component coalescing and violator extraction -/

section ViolatorExtraction

variable {V : Type*}

private lemma exists_sorted_oddComponent_finsets [Finite V] (G : SimpleGraph V) (S : Finset V) :
    ∃ B : Fin (oddCompCount G S) → Finset V,
      Monotone (fun j ↦ (B j).card) ∧
      (∀ j, Disjoint (B j) S) ∧
      Pairwise (fun j₁ j₂ ↦ Disjoint (B j₁) (B j₂)) ∧
      (∀ j, 1 ≤ (B j).card) ∧
      (∀ j {u v : V}, u ∈ B j → v ∉ S → G.Adj u v → v ∈ B j) := by
  classical
  cases nonempty_fintype V
  let H := ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe
  set t := oddCompCount G S
  have ht_card : Fintype.card H.oddComponents = t := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    rfl
  let e₀ : Fin t ≃ H.oddComponents := (Fintype.equivFinOfCardEq ht_card).symm
  let B₀ : Fin t → Finset V := fun j ↦ (Subtype.val '' (e₀ j).1.supp).toFinset
  let σ : Equiv.Perm (Fin t) := Tuple.sort (fun j ↦ (B₀ j).card)
  refine ⟨fun j ↦ B₀ (σ j), Tuple.monotone_sort (fun j ↦ (B₀ j).card), ?_, ?_, ?_, ?_⟩
  · intro j
    rw [Finset.disjoint_left]
    intro v hv
    simp only [B₀, Set.mem_toFinset, Set.mem_image] at hv
    obtain ⟨x, -, rfl⟩ := hv
    exact x.2.2
  · intro j₁ j₂ hj
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [B₀, Set.mem_toFinset, Set.mem_image] at hv₁ hv₂
    obtain ⟨x₁, hx₁, rfl⟩ := hv₁
    obtain ⟨x₂, hx₂, heq⟩ := hv₂
    have hx : x₁ = x₂ := Subtype.ext heq.symm
    have hcomp : (e₀ (σ j₁)).1 = (e₀ (σ j₂)).1 :=
      SimpleGraph.ConnectedComponent.eq_of_common_vertex hx₁ (hx ▸ hx₂)
    exact hj (σ.injective (e₀.injective (Subtype.ext hcomp)))
  · intro j
    have hodd : Odd (e₀ (σ j)).1.supp.ncard := (e₀ (σ j)).2
    have hcard : (B₀ (σ j)).card = (e₀ (σ j)).1.supp.ncard := by
      simp only [B₀, ← Set.ncard_coe_finset, Set.coe_toFinset,
        Set.ncard_image_of_injective _ Subtype.val_injective]
    obtain ⟨q, hq⟩ := hodd
    rw [hcard, hq]
    omega
  · intro j u v hu hvS huv
    simp only [B₀, Set.mem_toFinset, Set.mem_image] at hu ⊢
    obtain ⟨x, hx, rfl⟩ := hu
    let y : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts := ⟨v, ⟨Set.mem_univ v, hvS⟩⟩
    have hadjH : H.Adj x y := ⟨x.2, y.2, huv⟩
    exact ⟨y, (e₀ (σ j)).1.mem_supp_of_adj_mem_supp hx hadjH, rfl⟩

/-- Given `1 ≤ r ≤ oddCompCount G S`, the complement `V \ S` admits a partition into `r`
pairwise-disjoint nonempty `Finset`s `C 0, ..., C (r - 1)` with no `G`-edges between distinct
parts and monotone cardinalities `m 0 ≤ ⋯ ≤ m (r - 1)` summing to `Fintype.card V - S.card`,
formed by taking the `r - 1` smallest odd components of `G - S` and coalescing all remaining
components of `G - S` into `C (r - 1)`. -/
theorem exists_coalesced_partition_of_le_oddCompCount [Fintype V] (G : SimpleGraph V)
    (S : Finset V) {r : ℕ} (hr1 : 1 ≤ r) (hrt : r ≤ oddCompCount G S) :
    ∃ (m : Fin r → ℕ) (C : Fin r → Finset V),
      (∀ i, Disjoint (C i) S) ∧
      Pairwise (fun i j ↦ Disjoint (C i) (C j)) ∧
      (⋃ i, (C i : Set V)) = (S : Set V)ᶜ ∧
      (∀ i j, i ≠ j → ∀ u ∈ C i, ∀ v ∈ C j, ¬ G.Adj u v) ∧
      (∀ i, (C i).card = m i) ∧
      (∀ i, 1 ≤ m i) ∧
      Monotone m ∧
      ∑ i, m i = Fintype.card V - S.card := by
  classical
  obtain ⟨B, hB_mono, hB_disjS, hB_pair, hB_pos, hB_closed⟩ :=
    exists_sorted_oddComponent_finsets G S
  let U₀ : Finset V := Finset.univ.biUnion (fun k : Fin (r - 1) ↦ B ⟨k.val, by omega⟩)
  let C : Fin r → Finset V := fun i ↦
    if hi : i.val + 1 < r then B ⟨i.val, by omega⟩ else (Finset.univ \ S) \ U₀
  have hCi_sub_U₀ : ∀ {i : Fin r} (hi : i.val + 1 < r), B ⟨i.val, by omega⟩ ⊆ U₀ := by
    intro i hi
    exact Finset.subset_biUnion_of_mem (fun k : Fin (r - 1) ↦ B ⟨k.val, by omega⟩)
      (Finset.mem_univ (⟨i.val, by omega⟩ : Fin (r - 1)))
  have hC_disjS : ∀ i, Disjoint (C i) S := fun i ↦ by
    dsimp only [C]
    split_ifs with hi
    · exact hB_disjS ⟨i.val, by omega⟩
    · exact Disjoint.mono_left Finset.sdiff_subset Finset.sdiff_disjoint
  have hC_pair : Pairwise (fun i j ↦ Disjoint (C i) (C j)) := by
    intro i j hij
    dsimp only [C]
    split_ifs with hi hj hj
    · refine hB_pair ?_
      intro heq
      have hval : i.val = j.val := congrArg (Fin.val (n := oddCompCount G S)) heq
      exact hij (Fin.ext hval)
    · exact Disjoint.mono_left (hCi_sub_U₀ hi) Finset.disjoint_sdiff
    · exact (Disjoint.mono_left (hCi_sub_U₀ hj) Finset.disjoint_sdiff).symm
    · exfalso
      have hi_eq : i.val = r - 1 := by omega
      have hj_eq : j.val = r - 1 := by omega
      exact hij (Fin.ext (hi_eq.trans hj_eq.symm))
  have hC_union : (⋃ i, (C i : Set V)) = (S : Set V)ᶜ := by
    ext v
    simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_compl_iff]
    constructor
    · rintro ⟨i, hvi⟩
      exact Finset.disjoint_left.mp (hC_disjS i) hvi
    · intro hvS
      by_cases hvU : v ∈ U₀
      · obtain ⟨k, -, hvk⟩ := Finset.mem_biUnion.mp hvU
        have hklt : k.val + 1 < r := by omega
        refine ⟨⟨k.val, by omega⟩, ?_⟩
        simp only [C, hklt, dite_true]
        exact hvk
      · refine ⟨⟨r - 1, by omega⟩, ?_⟩
        have hnot : ¬ ((r - 1) + 1 < r) := by omega
        simp only [C, hnot, dite_false, Finset.mem_sdiff, Finset.mem_univ, true_and]
        exact ⟨hvS, hvU⟩
  have hC_noadj : ∀ i j, i ≠ j → ∀ u ∈ C i, ∀ v ∈ C j, ¬ G.Adj u v := by
    intro i j hij u hu v hv huv
    have hvS : v ∉ S := Finset.disjoint_left.mp (hC_disjS j) hv
    have huS : u ∉ S := Finset.disjoint_left.mp (hC_disjS i) hu
    by_cases hi : i.val + 1 < r
    · have huB : u ∈ B ⟨i.val, by omega⟩ := by simpa [C, hi] using hu
      have hvB : v ∈ B ⟨i.val, by omega⟩ := hB_closed ⟨i.val, by omega⟩ huB hvS huv
      have hvCi : v ∈ C i := by simpa [C, hi] using hvB
      exact Finset.disjoint_left.mp (hC_pair hij) hvCi hv
    · have hj : j.val + 1 < r := by
        by_contra hj
        have hi_eq : i.val = r - 1 := by omega
        have hj_eq : j.val = r - 1 := by omega
        exact hij (Fin.ext (hi_eq.trans hj_eq.symm))
      have hvB : v ∈ B ⟨j.val, by omega⟩ := by simpa [C, hj] using hv
      have huB : u ∈ B ⟨j.val, by omega⟩ := hB_closed ⟨j.val, by omega⟩ hvB huS huv.symm
      have huCj : u ∈ C j := by simpa [C, hj] using huB
      exact Finset.disjoint_left.mp (hC_pair hij) hu huCj
  have hBr_sub_last : B ⟨r - 1, by omega⟩ ⊆ (Finset.univ \ S) \ U₀ := by
    intro v hv
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ v, Finset.disjoint_left.mp (hB_disjS ⟨r - 1, by omega⟩) hv⟩, ?_⟩
    intro hvU
    obtain ⟨k, -, hvk⟩ := Finset.mem_biUnion.mp hvU
    have hne : (⟨k.val, by omega⟩ : Fin (oddCompCount G S)) ≠ ⟨r - 1, by omega⟩ := by
      intro heq
      have hval : k.val = r - 1 := congrArg Fin.val heq
      omega
    exact Finset.disjoint_left.mp (hB_pair hne) hvk hv
  have hBr_le_last : (B ⟨r - 1, by omega⟩).card ≤ ((Finset.univ \ S) \ U₀).card :=
    Finset.card_le_card hBr_sub_last
  let m : Fin r → ℕ := fun i ↦ (C i).card
  have hm_pos : ∀ i, 1 ≤ m i := fun i ↦ by
    dsimp only [m, C]
    split_ifs with hi
    · exact hB_pos ⟨i.val, by omega⟩
    · exact (hB_pos ⟨r - 1, by omega⟩).trans hBr_le_last
  have hm_mono : Monotone m := by
    intro i j hij
    dsimp only [m, C]
    split_ifs with hi hj hj
    · have hij' : (⟨i.val, by omega⟩ : Fin (oddCompCount G S)) ≤ ⟨j.val, by omega⟩ := hij
      exact hB_mono hij'
    · have hir : (⟨i.val, by omega⟩ : Fin (oddCompCount G S)) ≤ ⟨r - 1, by omega⟩ := by
        change i.val ≤ r - 1
        omega
      exact (hB_mono hir).trans hBr_le_last
    · exfalso
      have : i.val ≤ j.val := hij
      omega
    · exact le_rfl
  have hbiUnion_eq : Finset.univ.biUnion C = Finset.univ \ S := by
    ext v
    have hu := Set.ext_iff.mp hC_union v
    simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_compl_iff] at hu
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff, hu.symm]
  have hm_sum : ∑ i, m i = Fintype.card V - S.card := by
    dsimp only [m]
    rw [← Finset.card_biUnion (fun i _ j _ hij ↦ hC_pair hij), hbiUnion_eq,
      Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
  exact ⟨m, C, hC_disjS, hC_pair, hC_union, hC_noadj, fun _ ↦ rfl, hm_pos, hm_mono, hm_sum⟩

/-- Structural violator and coalesced-component extraction when `G` does not have a matching of
size `(Fintype.card V - k) / 2` containing any given edge (`k < Fintype.card V` and
`Fintype.card V ≡ k [MOD 2]`). -/
theorem exists_violator_of_not_hasMatchingContainingEveryEdge [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (hk : k < Fintype.card V) (hmod : Fintype.card V ≡ k [MOD 2])
    (hnot : ¬ HasMatchingContainingEveryEdge G ((Fintype.card V - k) / 2)) :
    ∃ S : Finset V,
      S ⊂ Finset.univ ∧
      S.card + oddCompCount G S ≤ Fintype.card V ∧
      oddCompCount G S ≡ S.card + k [MOD 2] ∧
      (((∃ u ∈ S, ∃ v ∈ S, G.Adj u v) ∧ S.card + k ≤ oddCompCount G S) ∨
        ((∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) ∧ S.card + k + 2 ≤ oddCompCount G S)) ∧
      2 ≤ oddCompCount G S ∧
      ∃ (m : Fin (oddCompCount G S) → ℕ) (C : Fin (oddCompCount G S) → Finset V),
        (∀ i, Disjoint (C i) S) ∧
        Pairwise (fun i j ↦ Disjoint (C i) (C j)) ∧
        (⋃ i, (C i : Set V)) = (S : Set V)ᶜ ∧
        (∀ i j, i ≠ j → ∀ u ∈ C i, ∀ v ∈ C j, ¬ G.Adj u v) ∧
        (∀ i, (C i).card = m i) ∧
        (∀ i, 1 ≤ m i) ∧
        Monotone m ∧
        ∑ i, m i = Fintype.card V - S.card := by
  classical
  rw [hasMatchingContainingEveryEdge_iff G hk hmod.symm] at hnot
  push Not at hnot
  obtain ⟨S, hSsub, hviol⟩ := hnot
  have hsum_le := card_add_oddCompCount_le G S
  have hpar := oddCompCount_modEq_add G S hmod
  have hcases : (((∃ u ∈ S, ∃ v ∈ S, G.Adj u v) ∧ S.card + k ≤ oddCompCount G S) ∨
      ((∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) ∧ S.card + k + 2 ≤ oddCompCount G S)) ∧
      2 ≤ oddCompCount G S := by
    by_cases hedge : ∃ u ∈ S, ∃ v ∈ S, G.Adj u v
    · obtain ⟨u, huS, v, hvS, huv⟩ := hedge
      have hScard2 : 2 ≤ S.card :=
        Finset.one_lt_card.mpr ⟨u, huS, v, hvS, huv.ne⟩
      have hge : S.card + k ≤ oddCompCount G S := by
        by_cases hle : oddCompCount G S ≤ S.card + k
        · exact (hviol hle).1.symm.le
        · omega
      exact ⟨Or.inl ⟨⟨u, huS, v, hvS, huv⟩, hge⟩, by omega⟩
    · push Not at hedge
      have hindep : G.IsIndepSet (S : Set V) := fun u hu v hv _ ↦ hedge u hu v hv
      have hgt : S.card + k < oddCompCount G S := by
        by_contra hle
        push Not at hle
        exact (hviol hle).2 hindep
      have hpar' : oddCompCount G S % 2 = (S.card + k) % 2 := hpar
      have hge2 : S.card + k + 2 ≤ oddCompCount G S := by omega
      exact ⟨Or.inr ⟨hedge, hge2⟩, by omega⟩
  refine ⟨S, hSsub, hsum_le, hpar, hcases.1, hcases.2,
    exists_coalesced_partition_of_le_oddCompCount G S (by omega) le_rfl⟩

end ViolatorExtraction

/-! ### Concrete witnesses and the $k = n$ boundary on $K_2$ -/

section Witnesses

/-- At the boundary $n = k = 2$ on $G = K_2$ (`(⊤ : SimpleGraph (Fin 2))`), the Little–Grant–Holton
condition holds and $K_2$ has a matching of size at least $(2 - 2)/2 = 0$ containing every edge,
yet $K_2$ has no matching of exact size $0$ containing its edge. -/
theorem top_fin_two_boundary_at_k_eq_n :
    let G : SimpleGraph (Fin 2) := ⊤
    (∀ S : Finset (Fin 2), S ⊂ Finset.univ →
      oddCompCount G S ≤ S.card + 2 ∧
        (oddCompCount G S = S.card + 2 → G.IsIndepSet (S : Set (Fin 2)))) ∧
    HasMatchingAtLeastContainingEveryEdge G ((Fintype.card (Fin 2) - 2) / 2) ∧
    ¬ HasMatchingContainingEveryEdge G ((Fintype.card (Fin 2) - 2) / 2) := by
  intro G
  have hRHS : ∀ S : Finset (Fin 2), S ⊂ Finset.univ →
      oddCompCount G S ≤ S.card + 2 ∧
        (oddCompCount G S = S.card + 2 → G.IsIndepSet (S : Set (Fin 2))) := by
    intro S _
    have hsum := card_add_oddCompCount_le G S
    rw [Fintype.card_fin] at hsum
    refine ⟨by omega, fun heq ↦ ?_⟩
    have hS0 : S.card = 0 := by omega
    rw [Finset.card_eq_zero.mp hS0]
    simp
  have hatLeast : HasMatchingAtLeastContainingEveryEdge G ((Fintype.card (Fin 2) - 2) / 2) :=
    (hasMatchingAtLeastContainingEveryEdge_iff G (by simp) (by simp [Nat.ModEq])).mpr hRHS
  refine ⟨hRHS, hatLeast, ?_⟩
  rintro ⟨-, hedge⟩
  have hadj01 : G.Adj 0 1 := by decide
  obtain ⟨M, ⟨-, hcard⟩, hadjM⟩ := hedge hadj01
  simp only [Fintype.card_fin, Nat.sub_self, Nat.zero_div] at hcard
  have hmem : s((0 : Fin 2), 1) ∈ M.edgeSet := hadjM
  have hpos : 1 ≤ M.edgeSet.ncard :=
    (Set.ncard_pos (Set.toFinite M.edgeSet)).mpr ⟨s(0, 1), hmem⟩
  omega

/-- The edgeless graph on two vertices has no $1$-factor containing every edge, even though its
edge set is empty. -/
theorem not_hasOneFactorContainingEveryEdge_bot_fin_two :
    ¬ HasOneFactorContainingEveryEdge (⊥ : SimpleGraph (Fin 2)) := by
  rintro ⟨⟨M, hM⟩, -⟩
  obtain ⟨w, hw, -⟩ := hM.1 (hM.2 0)
  exact M.adj_sub hw

/-- The complete graph $K_4$ (`(⊤ : SimpleGraph (Fin 4))`) has a $1$-factor containing any given
edge. -/
theorem hasOneFactorContainingEveryEdge_top_fin_four :
    HasOneFactorContainingEveryEdge (⊤ : SimpleGraph (Fin 4)) := by
  let G : SimpleGraph (Fin 4) := ⊤
  rw [hasOneFactorContainingEveryEdge_iff G (by decide)]
  intro S hS
  have hScard_lt : S.card < 4 := by
    simpa using Finset.card_lt_card hS
  by_cases hS3 : S.card = 3
  · have hle := card_add_oddCompCount_le G S
    rw [Fintype.card_fin] at hle
    refine ⟨by omega, fun heq ↦ by omega⟩
  · have hle1 : oddCompCount G S ≤ 1 := by
      have hex : ∃ x : Fin 4, x ∉ S := by
        by_contra hall
        push Not at hall
        have : S = Finset.univ := Finset.eq_univ_of_forall hall
        exact hS.ne this
      obtain ⟨x, hx⟩ := hex
      let H := ((⊤ : G.Subgraph).deleteVerts (S : Set (Fin 4))).coe
      let x₀ : ((⊤ : G.Subgraph).deleteVerts (S : Set (Fin 4))).verts :=
        ⟨x, ⟨Set.mem_univ x, hx⟩⟩
      have huniv : H.IsUniversal x₀ := fun y hy ↦
        ⟨x₀.2, y.2, fun hxy ↦ hy (Subtype.ext hxy)⟩
      have hconn : H.Connected := SimpleGraph.Connected.of_isUniversal huniv
      have hcard1 : Nat.card H.ConnectedComponent = 1 :=
        SimpleGraph.card_connectedComponent_eq_one_iff.mpr hconn
      calc oddCompCount G S
          ≤ (Set.univ : Set H.ConnectedComponent).ncard := Set.ncard_le_ncard (Set.subset_univ _)
        _ = Nat.card H.ConnectedComponent := Set.ncard_univ _
        _ = 1 := hcard1
    have hpar := oddCompCount_modEq_add G S (k := 0) (by decide)
    rw [Nat.ModEq] at hpar
    refine ⟨by omega, fun heq ↦ ?_⟩
    have hS1 : S.card ≤ 1 := by omega
    intro u hu v hv huv
    have h2 : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨u, hu, v, hv, huv⟩
    omega

end Witnesses

end Papers.arxiv_2401_12984
