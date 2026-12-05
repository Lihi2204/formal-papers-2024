module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Reiher, "Obligatory hypergraphs",
   arXiv:2403.11223, https://arxiv.org/abs/2403.11223v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Interval
public import Mathlib.ModelTheory.ElementarySubstructures
public import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
public import Papers.arxiv_2403_11223.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.ModelTheory.Skolem
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.FundamentalSequence

/-!
# Delta Systems, Root Hypergraphs, and Continuous Elementary Submodel Chains

This module formalizes the delta-system reduction and the continuous elementary submodel chain for
Section 2 of Christian Reiher's *"Obligatory hypergraphs"* (`arXiv:2403.11223v1`):

1. **Delta systems and root hypergraphs** (`IsDeltaSystem`, `rootHypergraph`,
   `rootHypergraph_isUniform`, `rootContainingEdges`, `allRootContainingEdges`): `t`-element
   sunflowers in `E(H)` and the `ℓ`-uniform hypergraph $H^{(\ell)}$ formed by their `ℓ`-element
   roots.
2. **Countable colorability of root hypergraphs** (`claim_2_1_rootHypergraph_countable`,
   `claim_2_1_upper_edges_countable`): assuming $K^{(\ell)}_{n,n}$ is `ℓ`-obligatory (`2 ≤ ℓ < k`)
   and `H` is `k`-uniform and $K^{(k)}_{n,n}$-free, setting `t = k * n ^ 2 + 1` forces
   `χ(H^{(ℓ)}) ≤ ℵ₀`, and hence `χ(V(H), E_ℓ) ≤ ℵ₀` and `χ(V(H), E') ≤ ℵ₀`.
3. **First-order hypergraph language and continuous elementary chains** (`hypergraphLang`,
   `hypergraphStructure`, `exists_continuous_elementary_chain`): for every uncountable cardinal `κ`
   and `k`-uniform hypergraph `H` on a type `V` with `#V = κ`, there exists a continuous monotone
   chain `(M_i)_{i < cf(κ)}` exhausting `V` with `M_0 = ∅`, `#(M_i) < κ`, and `M_i` carrying an
   elementary substructure of `(V, E(H))` for `1 ≤ i < cf(κ)`.
4. **Large intersection with elementary chain layers** (`claim_2_2_large_layer_intersection`): every
   hyperedge `e ∈ E(H) \ E'` intersects some layer `I_i = M_{i+1} \ M_i` (`i < cf(κ)`) in at least
   `k - 1` vertices.

## Main declarations

- `Papers.arxiv_2403_11223.IsDeltaSystem`, `Papers.arxiv_2403_11223.rootHypergraph`,
  `Papers.arxiv_2403_11223.rootHypergraph_isUniform`
- `Papers.arxiv_2403_11223.rootContainingEdges`,
  `Papers.arxiv_2403_11223.allRootContainingEdges`
- `Papers.arxiv_2403_11223.claim_2_1_rootHypergraph_countable`,
  `Papers.arxiv_2403_11223.claim_2_1_upper_edges_countable`
- `Papers.arxiv_2403_11223.hypergraphLang`, `Papers.arxiv_2403_11223.hypergraphStructure`,
  `Papers.arxiv_2403_11223.exists_continuous_elementary_chain`
- `Papers.arxiv_2403_11223.claim_2_2_large_layer_intersection`

## Source correspondence

- `main.tex` L493–500: `IsDeltaSystem`, `rootHypergraph`,
  `rootHypergraph_isUniform`.
- `main.tex` L501–537 (`Claim clm:21`):
  `claim_2_1_rootHypergraph_countable`.
- `main.tex` L539–547: `rootContainingEdges`,
  `allRootContainingEdges`, `claim_2_1_upper_edges_countable`.
- `main.tex` L549–553: `hypergraphLang`, `hypergraphStructure`,
  `exists_continuous_elementary_chain`, `disjoint_layer_of_monotone`.
- `main.tex` L555–578 (`Claim clm:22`):
  `claim_2_2_large_layer_intersection`.

## Formalization Notes

None.
-/

public section

open Cardinal FirstOrder Order Ordinal Set
open scoped Hypergraph

namespace Papers.arxiv_2403_11223

section DeltaSystems

universe u
variable {V : Type u}

/-- A family `D ⊆ E` is a `t`-element *delta system* with *root* `d` if `D` is finite of
cardinality `t`, the total intersection `⋂ e ∈ D, e` equals `d`, and every pair of distinct
hyperedges in `D` intersects in `d`. -/
@[expose] def IsDeltaSystem (E : Set (Set V)) (t : ℕ) (D : Set (Set V)) (d : Set V) : Prop :=
  D ⊆ E ∧ D.Finite ∧ D.ncard = t ∧ (⋂ e ∈ D, e) = d ∧
    ∀ e ∈ D, ∀ e' ∈ D, e ≠ e' → e ∩ e' = d

/-- Definitional unfolding of `IsDeltaSystem`. -/
theorem isDeltaSystem_def (E : Set (Set V)) (t : ℕ) (D : Set (Set V)) (d : Set V) :
    IsDeltaSystem E t D d =
      (D ⊆ E ∧ D.Finite ∧ D.ncard = t ∧ (⋂ e ∈ D, e) = d ∧
        ∀ e ∈ D, ∀ e' ∈ D, e ≠ e' → e ∩ e' = d) := rfl

@[simp, grind =]
theorem isDeltaSystem_iff {E : Set (Set V)} {t : ℕ} {D : Set (Set V)} {d : Set V} :
    IsDeltaSystem E t D d ↔
      D ⊆ E ∧ D.Finite ∧ D.ncard = t ∧ (⋂ e ∈ D, e) = d ∧
        ∀ e ∈ D, ∀ e' ∈ D, e ≠ e' → e ∩ e' = d := Iff.rfl

/-- Every member of a delta system contains its root. -/
theorem IsDeltaSystem.subset_of_mem {E : Set (Set V)} {t : ℕ} {D : Set (Set V)} {d e : Set V}
    (hD : IsDeltaSystem E t D d) (he : e ∈ D) : d ⊆ e :=
  hD.2.2.2.1 ▸ Set.biInter_subset_of_mem he

/-- When `2 ≤ t`, pairwise intersection `e ∩ e' = d` on `D` automatically forces
`⋂ e ∈ D, e = d`. -/
private theorem isDeltaSystem_of_pairwise_inter {E : Set (Set V)} {t : ℕ} (ht : 2 ≤ t)
    {D : Set (Set V)} {d : Set V} (hsub : D ⊆ E) (hfin : D.Finite) (hcard : D.ncard = t)
    (hpair : ∀ e ∈ D, ∀ e' ∈ D, e ≠ e' → e ∩ e' = d) :
    IsDeltaSystem E t D d := by
  refine ⟨hsub, hfin, hcard, ?_, hpair⟩
  have h1 : 1 < D.ncard := by omega
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := (Set.one_lt_ncard hfin).mp h1
  apply Set.Subset.antisymm
  · intro x hx
    rw [← hpair e₁ he₁ e₂ he₂ hne]
    exact ⟨Set.mem_iInter₂.mp hx e₁ he₁, Set.mem_iInter₂.mp hx e₂ he₂⟩
  · intro x hx
    rw [Set.mem_iInter₂]
    intro e he
    by_cases h : e = e₁
    · subst h
      have hx' : x ∈ e ∩ e₂ := (hpair e he e₂ he₂ hne).symm ▸ hx
      exact hx'.1
    · have hx' : x ∈ e ∩ e₁ := (hpair e he e₁ he₁ h).symm ▸ hx
      exact hx'.1

/-- The *root hypergraph* $H^{(\ell)}$ on `V(H)` whose hyperedges are the `ℓ`-element subsets of
`V(H)` that are roots of `t`-element delta systems in `E(H)`. -/
@[expose] def rootHypergraph (H : Hypergraph V) (t ℓ : ℕ) : Hypergraph V where
  vertexSet := V(H)
  edgeSet := {d : Set V |
    d ⊆ V(H) ∧ d.Finite ∧ d.ncard = ℓ ∧ ∃ D : Set (Set V), IsDeltaSystem E(H) t D d}
  subset_vertexSet_of_mem_edgeSet' _ hd := hd.1

/-- Definitional unfolding of `rootHypergraph`. -/
theorem rootHypergraph_def (H : Hypergraph V) (t ℓ : ℕ) :
    rootHypergraph H t ℓ =
      { vertexSet := V(H)
        edgeSet := {d : Set V |
          d ⊆ V(H) ∧ d.Finite ∧ d.ncard = ℓ ∧ ∃ D : Set (Set V), IsDeltaSystem E(H) t D d}
        subset_vertexSet_of_mem_edgeSet' := fun _ hd ↦ hd.1 } := rfl

@[simp]
theorem rootHypergraph_vertexSet (H : Hypergraph V) (t ℓ : ℕ) :
    V(rootHypergraph H t ℓ) = V(H) := rfl

@[simp, grind =]
theorem mem_rootHypergraph_edgeSet_iff {H : Hypergraph V} {t ℓ : ℕ} {d : Set V} :
    d ∈ E(rootHypergraph H t ℓ) ↔
      d ⊆ V(H) ∧ d.Finite ∧ d.ncard = ℓ ∧ ∃ D : Set (Set V), IsDeltaSystem E(H) t D d := Iff.rfl

/-- For all `t ℓ : ℕ`, `rootHypergraph H t ℓ` is `ℓ`-uniform. -/
theorem rootHypergraph_isUniform (H : Hypergraph V) (t ℓ : ℕ) :
    (rootHypergraph H t ℓ).IsUniform ℓ :=
  fun _ hd ↦ ⟨hd.2.1, hd.2.2.1⟩

/-- The set $E_\ell$ of hyperedges of `H` containing some `ℓ`-element delta-system root
`f ∈ E(rootHypergraph H t ℓ)`. -/
@[expose] def rootContainingEdges (H : Hypergraph V) (t ℓ : ℕ) : Set (Set V) :=
  {e ∈ E(H) | ∃ f ∈ E(rootHypergraph H t ℓ), f ⊆ e}

/-- Definitional unfolding of `rootContainingEdges`. -/
theorem rootContainingEdges_def (H : Hypergraph V) (t ℓ : ℕ) :
    rootContainingEdges H t ℓ = {e ∈ E(H) | ∃ f ∈ E(rootHypergraph H t ℓ), f ⊆ e} := rfl

@[simp, grind =]
theorem mem_rootContainingEdges_iff {H : Hypergraph V} {t ℓ : ℕ} {d : Set V} :
    d ∈ rootContainingEdges H t ℓ ↔ d ∈ E(H) ∧ ∃ f ∈ E(rootHypergraph H t ℓ), f ⊆ d := Iff.rfl

/-- Every hyperedge in `rootContainingEdges H t ℓ` belongs to `E(H)`. -/
theorem rootContainingEdges_subset_edgeSet (H : Hypergraph V) (t ℓ : ℕ) :
    rootContainingEdges H t ℓ ⊆ E(H) :=
  fun _ he ↦ he.1

/-- The union $E' = \bigcup_{\ell \in [2, k)} E_\ell$ of hyperedges of `H` containing a
delta-system root of size `ℓ` with `2 ≤ ℓ < k`. -/
@[expose] def allRootContainingEdges (H : Hypergraph V) (t k : ℕ) : Set (Set V) :=
  ⋃ ℓ ∈ Finset.Ico 2 k, rootContainingEdges H t ℓ

/-- Definitional unfolding of `allRootContainingEdges`. -/
theorem allRootContainingEdges_def (H : Hypergraph V) (t k : ℕ) :
    allRootContainingEdges H t k = ⋃ ℓ ∈ Finset.Ico 2 k, rootContainingEdges H t ℓ := rfl

@[simp, grind =]
theorem mem_allRootContainingEdges_iff {H : Hypergraph V} {t k : ℕ} {e : Set V} :
    e ∈ allRootContainingEdges H t k ↔
      ∃ ℓ ∈ Finset.Ico 2 k, e ∈ rootContainingEdges H t ℓ := by
  simp only [allRootContainingEdges_def, Set.mem_iUnion, exists_prop]

/-- Every hyperedge in `allRootContainingEdges H t k` belongs to `E(H)`. -/
theorem allRootContainingEdges_subset_edgeSet (H : Hypergraph V) (t k : ℕ) :
    allRootContainingEdges H t k ⊆ E(H) := by
  intro e he
  obtain ⟨ℓ, -, heℓ⟩ := mem_allRootContainingEdges_iff.mp he
  exact heℓ.1

end DeltaSystems

section Claim21

universe u
variable {V : Type u}

/-- `Hypergraph.mapSet` commutes with binary intersection. -/
private lemma mapSet_inter {α β : Type*} {G : Hypergraph α} {H : Hypergraph β}
    (e : V(G) ≃ V(H)) (s₁ s₂ : Set α) :
    Hypergraph.mapSet e (s₁ ∩ s₂) = Hypergraph.mapSet e s₁ ∩ Hypergraph.mapSet e s₂ := by
  ext y
  simp only [Hypergraph.mem_mapSet_iff, Set.mem_inter_iff]
  refine ⟨fun ⟨x, ⟨hx₁, hx₂⟩, hxy⟩ ↦ ⟨⟨x, hx₁, hxy⟩, ⟨x, hx₂, hxy⟩⟩, ?_⟩
  rintro ⟨⟨x₁, hx₁, hxy₁⟩, ⟨x₂, hx₂, hxy₂⟩⟩
  have hx_eq : x₁ = x₂ := e.injective (Subtype.ext (hxy₁.trans hxy₂.symm))
  exact ⟨x₁, ⟨hx₁, hx_eq ▸ hx₂⟩, hxy₁⟩

/-- Canonical bijection between `Fin (n ^ 2)` and the edge set of
`completeBipartiteGraph (Fin n) (Fin n)`. -/
private noncomputable def completeBipartiteEdgeEquiv (n : ℕ) :
    Fin (n ^ 2) ≃ (completeBipartiteGraph (Fin n) (Fin n)).edgeSet :=
  (finCongr (sq n)).trans <| finProdFinEquiv.symm.trans <|
    Equiv.ofBijective
      (fun x : Fin n × Fin n ↦
        ⟨s(Sum.inl x.1, Sum.inr x.2), by simp [SimpleGraph.edgeSet_completeBipartiteGraph]⟩)
      ⟨fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hEq ↦ by
        have hsym : (s(Sum.inl a₁, Sum.inr b₁) : Sym2 (Fin n ⊕ Fin n)) =
            s(Sum.inl a₂, Sum.inr b₂) := Subtype.mk.inj hEq
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨ha, hb⟩ | ⟨ha, -⟩
        · exact Prod.ext (Sum.inl.inj ha) (Sum.inr.inj hb)
        · exact (Sum.inl_ne_inr ha).elim,
       fun ⟨e, he⟩ ↦ by
        rw [SimpleGraph.edgeSet_completeBipartiteGraph] at he
        obtain ⟨x, rfl⟩ := he
        exact ⟨x, rfl⟩⟩

/-- Every vertex of `completeBipartiteGraph (Fin n) (Fin n)` with `1 ≤ n` lies in at least one
edge. -/
private lemma exists_completeBipartiteEdge_mem {n : ℕ} (hn : 1 ≤ n) (w : Fin n ⊕ Fin n) :
    ∃ p : (completeBipartiteGraph (Fin n) (Fin n)).edgeSet, w ∈ (p.1 : Set (Fin n ⊕ Fin n)) := by
  let z : Fin n := ⟨0, hn⟩
  cases w with
  | inl a =>
    exact ⟨⟨s(Sum.inl a, Sum.inr z), by simp [SimpleGraph.edgeSet_completeBipartiteGraph]⟩,
      by simp⟩
  | inr b =>
    exact ⟨⟨s(Sum.inl z, Sum.inr b), by simp [SimpleGraph.edgeSet_completeBipartiteGraph]⟩,
      by simp⟩

/-- Natural cardinality bound for an indexed union over `Fin N` of finite sets of size at most
`k`. -/
private lemma ncard_iUnion_fin_le {N k : ℕ} (h : Fin N → Set V)
    (hfin : ∀ i : Fin N, (h i).Finite) (hcard : ∀ i : Fin N, (h i).ncard ≤ k) :
    (⋃ i : Fin N, h i).Finite ∧ (⋃ i : Fin N, h i).ncard ≤ k * N := by
  classical
  have hu_fin : (⋃ i : Fin N, h i).Finite := Set.finite_iUnion hfin
  refine ⟨hu_fin, ?_⟩
  have hto : hu_fin.toFinset = Finset.univ.biUnion fun i : Fin N ↦ (hfin i).toFinset := by
    ext x
    simp
  rw [Set.ncard_eq_toFinset_card _ hu_fin, hto]
  calc
    (Finset.univ.biUnion fun i : Fin N ↦ (hfin i).toFinset).card
        ≤ ∑ i : Fin N, ((hfin i).toFinset).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin N, k := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simpa [Set.ncard_eq_toFinset_card (h i) (hfin i)] using hcard i
    _ = k * N := by simp [Nat.mul_comm]

/-- Pigeonhole selection inside a `t`-element delta system avoiding a finite set of cardinality
strictly below `t`. -/
private lemma IsDeltaSystem.exists_inter_eq_of_ncard_lt {E : Set (Set V)} {t : ℕ}
    {D : Set (Set V)} {d g : Set V} (hD : IsDeltaSystem E t D d) (hdg : d ⊆ g)
    (hg_fin : g.Finite) (hg_lt : g.ncard < t) :
    ∃ e ∈ D, g ∩ e = d := by
  rcases hD with ⟨_, _, hD_card, hd_eq, hD_pair⟩
  by_contra hno
  push Not at hno
  have hmeet : ∀ e : D, ((e.1 \ d) ∩ g).Nonempty := by
    intro ⟨e, he⟩
    rw [Set.nonempty_iff_ne_empty]
    intro hemp
    apply hno e he
    apply Set.Subset.antisymm
    · intro x ⟨hxg, hxe⟩
      by_contra hxd
      have hmem : x ∈ (e \ d) ∩ g := ⟨⟨hxe, hxd⟩, hxg⟩
      rw [hemp] at hmem
      exact hmem
    · exact Set.subset_inter hdg (hd_eq ▸ Set.biInter_subset_of_mem he)
  choose pick hpick using hmeet
  let toG : D → g := fun e ↦ ⟨pick e, (hpick e).2⟩
  have hinj : Function.Injective toG := by
    intro e₁ e₂ hEq
    by_contra hne
    have hne_val : e₁.1 ≠ e₂.1 := fun h ↦ hne (Subtype.ext h)
    have hp₁ : pick e₁ ∈ e₁.1 \ d := (hpick e₁).1
    have hp₂ : pick e₁ ∈ e₂.1 \ d := by
      have : pick e₁ = pick e₂ := congrArg Subtype.val hEq
      exact this ▸ (hpick e₂).1
    have hin : pick e₁ ∈ e₁.1 ∩ e₂.1 := ⟨hp₁.1, hp₂.1⟩
    rw [hD_pair e₁.1 e₁.2 e₂.1 e₂.2 hne_val] at hin
    exact hp₁.2 hin
  have _ : Finite g := hg_fin.to_subtype
  have hle : Nat.card D ≤ Nat.card g := Nat.card_le_card_of_injective toG hinj
  have hD_nat : Nat.card D = t := by
    rw [Nat.card_coe_set_eq, hD_card]
  have hg_nat : Nat.card g = g.ncard := Nat.card_coe_set_eq g
  omega

/-- Inductive extension of `n ^ 2` roots `f i` to `k`-edges `e i ∈ E(H)` preserving pairwise
intersections. -/
private lemma exists_extended_edges_of_roots {H : Hypergraph V} {k n ℓ : ℕ}
    (hu : ∀ e ∈ E(H), e.Finite ∧ e.ncard = k)
    (hℓk : ℓ < k) (f : Fin (n ^ 2) → Set V)
    (hf_fin : ∀ i, (f i).Finite) (hf_card : ∀ i, (f i).ncard = ℓ)
    (hf_delta : ∀ i, ∃ D, IsDeltaSystem E(H) (k * n ^ 2 + 1) D (f i)) :
    ∃ e : Fin (n ^ 2) → Set V,
      (∀ i, e i ∈ E(H)) ∧ (∀ i, f i ⊆ e i) ∧
      (∀ i j, i ≠ j → e i ∩ e j = f i ∩ f j) := by
  let N := n ^ 2
  suffices hstep : ∀ m : ℕ, (hm : m ≤ N) →
      ∃ em : Fin m → Set V,
        (∀ r : Fin m, em r ∈ E(H)) ∧
        (∀ r : Fin m, f (Fin.castLE hm r) ⊆ em r) ∧
        (∀ r s : Fin m, r ≠ s →
          em r ∩ em s = f (Fin.castLE hm r) ∩ f (Fin.castLE hm s)) ∧
        (∀ (r : Fin m) (q : Fin N), m ≤ q.1 →
          em r ∩ f q = f (Fin.castLE hm r) ∩ f q) by
    obtain ⟨e, he_mem, he_sub, he_inter, -⟩ := hstep N le_rfl
    exact ⟨e, he_mem, fun i ↦ by simpa using he_sub i,
      fun i j hij ↦ by simpa using he_inter i j hij⟩
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨Fin.elim0, fun r ↦ r.elim0, fun r ↦ r.elim0, fun r ↦ r.elim0, fun r ↦ r.elim0⟩
  | succ m ih =>
    intro hm
    have hm_le : m ≤ N := Nat.le_of_succ_le hm
    obtain ⟨em, hem_mem, hem_sub, hem_inter, hem_fut⟩ := ih hm_le
    let i₀ : Fin N := ⟨m, hm⟩
    let h : Fin N → Set V := fun q ↦ if hq : q.1 < m then em ⟨q.1, hq⟩ else f q
    have hh_fin : ∀ q : Fin N, (h q).Finite := by
      intro q
      dsimp [h]
      split_ifs with hq
      · exact (hu _ (hem_mem ⟨q.1, hq⟩)).1
      · exact hf_fin q
    have hh_card : ∀ q : Fin N, (h q).ncard ≤ k := by
      intro q
      dsimp [h]
      split_ifs with hq
      · exact ((hu _ (hem_mem ⟨q.1, hq⟩)).2).le
      · have := hf_card q
        omega
    let g : Set V := ⋃ q : Fin N, h q
    obtain ⟨hg_fin, hg_card⟩ := ncard_iUnion_fin_le h hh_fin hh_card
    change g.ncard ≤ k * (n ^ 2) at hg_card
    have hfi₀_sub_g : f i₀ ⊆ g := by
      have hi₀ : h i₀ = f i₀ := by simp [h, i₀]
      exact hi₀ ▸ Set.subset_iUnion h i₀
    obtain ⟨D, hD⟩ := hf_delta i₀
    obtain ⟨e_star, he_star_D, hge_star⟩ :=
      hD.exists_inter_eq_of_ncard_lt hfi₀_sub_g hg_fin (by omega)
    have he_star_E : e_star ∈ E(H) := hD.1 he_star_D
    have hfi₀_sub : f i₀ ⊆ e_star := hD.subset_of_mem he_star_D
    refine ⟨Fin.snoc em e_star, ?_, ?_, ?_, ?_⟩
    · intro r
      refine Fin.lastCases ?_ (fun r' ↦ ?_) r
      · simpa using he_star_E
      · simpa using hem_mem r'
    · intro r
      refine Fin.lastCases ?_ (fun r' ↦ ?_) r
      · simp only [Fin.snoc_last]
        exact hfi₀_sub
      · simp only [Fin.snoc_castSucc, Fin.castLE_castSucc]
        exact hem_sub r'
    · intro r
      refine Fin.lastCases ?_ (fun r' ↦ ?_) r
      · intro s
        refine Fin.lastCases ?_ (fun s' ↦ ?_) s
        · intro hrs
          exact (hrs rfl).elim
        · intro _
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          have hs'_sub_g : em s' ⊆ g := by
            let q : Fin N := Fin.castLE hm_le s'
            have hq : h q = em s' := by simp [h, q, s'.2]
            exact hq ▸ Set.subset_iUnion h q
          have hstep1 : e_star ∩ em s' = em s' ∩ (g ∩ e_star) := by
            ext x
            exact ⟨fun ⟨hx₁, hx₂⟩ ↦ ⟨hx₂, hs'_sub_g hx₂, hx₁⟩,
              fun ⟨hx₁, _, hx₂⟩ ↦ ⟨hx₂, hx₁⟩⟩
          rw [hstep1, hge_star, hem_fut s' i₀ le_rfl, Set.inter_comm]
          rfl
      · intro s
        refine Fin.lastCases ?_ (fun s' ↦ ?_) s
        · intro _
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          have hr'_sub_g : em r' ⊆ g := by
            let q : Fin N := Fin.castLE hm_le r'
            have hq : h q = em r' := by simp [h, q, r'.2]
            exact hq ▸ Set.subset_iUnion h q
          have hstep1 : em r' ∩ e_star = em r' ∩ (g ∩ e_star) := by
            ext x
            exact ⟨fun ⟨hx₁, hx₂⟩ ↦ ⟨hx₁, hr'_sub_g hx₁, hx₂⟩,
              fun ⟨hx₁, _, hx₂⟩ ↦ ⟨hx₁, hx₂⟩⟩
          rw [hstep1, hge_star, hem_fut r' i₀ le_rfl]
          rfl
        · intro hrs
          simp only [Fin.snoc_castSucc]
          exact hem_inter r' s' fun hEq ↦ hrs (congrArg Fin.castSucc hEq)
    · intro r
      refine Fin.lastCases ?_ (fun r' ↦ ?_) r
      · intro q hmq
        simp only [Fin.snoc_last]
        have hfq_sub_g : f q ⊆ g := by
          have hq_not : ¬ q.1 < m := by omega
          have hq : h q = f q := by simp [h, hq_not]
          exact hq ▸ Set.subset_iUnion h q
        have hstep1 : e_star ∩ f q = (g ∩ e_star) ∩ f q := by
          ext x
          exact ⟨fun ⟨hx₁, hx₂⟩ ↦ ⟨⟨hfq_sub_g hx₂, hx₁⟩, hx₂⟩,
            fun ⟨⟨_, hx₁⟩, hx₂⟩ ↦ ⟨hx₁, hx₂⟩⟩
        rw [hstep1, hge_star]
        rfl
      · intro q hmq
        simp only [Fin.snoc_castSucc]
        exact hem_fut r' q (by omega)

/-- Given an injective core embedding `coreImg : Fin n ⊕ Fin n → V` into `V(H)` and `n ^ 2`
hyperedges `e i ∈ E(H)` of a `k`-uniform hypergraph `H` (`1 ≤ n`) whose pairwise intersections
equal the images of the corresponding bipartite core edges, `H` contains a subhypergraph isomorphic
to `completeBipartiteExpansion n k`. -/
private lemma exists_completeBipartiteExpansion_iso_of_extended {k n : ℕ} (hn : 1 ≤ n)
    {H : Hypergraph V} (hu : H.IsUniform k) (coreImg : Fin n ⊕ Fin n → V)
    (hcore_inj : Function.Injective coreImg) (hcore_memV : ∀ w, coreImg w ∈ V(H))
    (e : Fin (n ^ 2) → Set V) (he_mem : ∀ i, e i ∈ E(H))
    (hc_sub_e : ∀ i,
      coreImg '' (((completeBipartiteEdgeEquiv n i).1 : Set (Fin n ⊕ Fin n))) ⊆ e i)
    (he_inter_c : ∀ i j, i ≠ j → e i ∩ e j =
      (coreImg '' (((completeBipartiteEdgeEquiv n i).1 : Set (Fin n ⊕ Fin n)))) ∩
      (coreImg '' (((completeBipartiteEdgeEquiv n j).1 : Set (Fin n ⊕ Fin n))))) :
    ∃ H'' : Hypergraph V,
      H''.IsSubhypergraph H ∧ Nonempty ((completeBipartiteExpansion n k).Iso H'') := by
  classical
  let G := completeBipartiteGraph (Fin n) (Fin n)
  let idx := completeBipartiteEdgeEquiv n
  let c : Fin (n ^ 2) → Set V := fun i ↦ coreImg '' ((idx i).1 : Set (Fin n ⊕ Fin n))
  have hcore_in_e : ∀ (i : Fin (n ^ 2)) (w : Fin n ⊕ Fin n),
      coreImg w ∈ e i ↔ w ∈ ((idx i).1 : Set (Fin n ⊕ Fin n)) := by
    intro i w
    refine ⟨fun hwe ↦ ?_, fun hw ↦ hc_sub_e i ⟨w, hw, rfl⟩⟩
    by_contra hwnot
    obtain ⟨p, hwp⟩ := exists_completeBipartiteEdge_mem hn w
    let j := idx.symm p
    have hwp' : w ∈ ((idx j).1 : Set _) := by simpa [j] using hwp
    have hij : i ≠ j := fun hEq ↦ hwnot (hEq ▸ hwp')
    have hwj : coreImg w ∈ e j := hc_sub_e j ⟨w, hwp', rfl⟩
    have hwc : coreImg w ∈ c i ∩ c j := he_inter_c i j hij ▸ ⟨hwe, hwj⟩
    obtain ⟨w', hw', hEq⟩ := hwc.1
    cases hcore_inj hEq
    exact hwnot hw'
  let priv : Fin (n ^ 2) → Set V := fun i ↦ e i \ c i
  have hc_fin_card : ∀ i, (c i).Finite ∧ (c i).ncard = 2 := by
    intro i
    have hidx : ∃ s_edge hs_edge, idx i = ⟨s_edge, hs_edge⟩ := ⟨(idx i).1, (idx i).2, rfl⟩
    obtain ⟨s_edge, hs_edge, hidx_eq⟩ := hidx
    refine Sym2.ind (fun u v huv ↦ ?_) s_edge hs_edge hidx_eq
    intro hidx_uv
    have huv_ne : u ≠ v := (G.mem_edgeSet.mp huv).ne
    have hci : c i = coreImg '' ({u, v} : Set (Fin n ⊕ Fin n)) := by
      dsimp [c]
      rw [hidx_uv]
      ext z
      simp
    rw [hci]
    refine ⟨(Set.toFinite {u, v}).image coreImg, ?_⟩
    rw [Set.ncard_image_of_injective _ hcore_inj, Set.ncard_pair huv_ne]
  have hpriv_card : ∀ i, (priv i).Finite ∧ (priv i).ncard = k - 2 := by
    intro i
    have he_fin := (hu _ (he_mem i)).1
    refine ⟨he_fin.sdiff, ?_⟩
    rw [Set.ncard_sdiff' (hc_sub_e i) he_fin, (hu _ (he_mem i)).2, (hc_fin_card i).2]
  have hpriv_equiv : ∀ i, Nonempty (Fin (k - 2) ≃ priv i) := by
    intro i
    have _ : Finite (priv i) := (hpriv_card i).1.to_subtype
    have hnat : Nat.card (priv i) = k - 2 := by
      rw [Nat.card_coe_set_eq, (hpriv_card i).2]
    exact ⟨(Finite.equivFinOfCardEq hnat).symm⟩
  let privEquiv : ∀ i, Fin (k - 2) ≃ priv i := fun i ↦ Classical.choice (hpriv_equiv i)
  let emb : (Fin n ⊕ Fin n) ⊕ G.edgeSet × Fin (k - 2) → V :=
    Sum.elim coreImg (fun p ↦ (privEquiv (idx.symm p.1) p.2).1)
  have hemb_inj : Function.Injective emb := by
    rintro (w₁ | ⟨p₁, r₁⟩) (w₂ | ⟨p₂, r₂⟩) hEq
    · exact congrArg Sum.inl (hcore_inj hEq)
    · dsimp [emb] at hEq
      have hmem : coreImg w₁ ∈ priv (idx.symm p₂) :=
        hEq ▸ (privEquiv (idx.symm p₂) r₂).2
      have hw : w₁ ∈ ((idx (idx.symm p₂)).1 : Set _) :=
        (hcore_in_e (idx.symm p₂) w₁).mp hmem.1
      exact (hmem.2 ⟨w₁, hw, rfl⟩).elim
    · dsimp [emb] at hEq
      have hmem : coreImg w₂ ∈ priv (idx.symm p₁) :=
        hEq.symm ▸ (privEquiv (idx.symm p₁) r₁).2
      have hw : w₂ ∈ ((idx (idx.symm p₁)).1 : Set _) :=
        (hcore_in_e (idx.symm p₁) w₂).mp hmem.1
      exact (hmem.2 ⟨w₂, hw, rfl⟩).elim
    · dsimp [emb] at hEq
      let i₁ := idx.symm p₁
      let i₂ := idx.symm p₂
      have hm₁ : (privEquiv i₁ r₁).1 ∈ priv i₁ := (privEquiv i₁ r₁).2
      have hm₂ : (privEquiv i₁ r₁).1 ∈ priv i₂ := hEq ▸ (privEquiv i₂ r₂).2
      have hi_eq : i₁ = i₂ := by
        by_contra hne
        have hin : (privEquiv i₁ r₁).1 ∈ c i₁ ∩ c i₂ :=
          he_inter_c i₁ i₂ hne ▸ ⟨hm₁.1, hm₂.1⟩
        exact hm₁.2 hin.1
      have hp_eq : p₁ = p₂ := idx.symm.injective hi_eq
      subst hp_eq
      have hr_eq : r₁ = r₂ := (privEquiv i₁).injective (Subtype.ext hEq)
      subst hr_eq
      rfl
  have hemb_edge : ∀ p : G.edgeSet,
      emb '' graphExpansionEdge G k p = e (idx.symm p) := by
    intro p
    let i := idx.symm p
    have hp : p = idx i := (idx.apply_symm_apply p).symm
    ext x
    simp only [graphExpansionEdge_def, Set.image_union, Set.mem_union]
    have hleft : emb '' (Sum.inl '' (p.1 : Set (Fin n ⊕ Fin n))) = c i := by
      rw [hp, ← Set.image_comp]
      rfl
    have hright : emb '' (Set.range fun r : Fin (k - 2) ↦
        (Sum.inr (p, r) : (Fin n ⊕ Fin n) ⊕ G.edgeSet × Fin (k - 2))) = priv i := by
      ext y
      simp only [Set.mem_image, Set.mem_range, emb]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
        exact (privEquiv i r).2
      · intro hy
        exact ⟨Sum.inr (p, (privEquiv i).symm ⟨y, hy⟩), ⟨_, rfl⟩, by simp [i]⟩
    rw [hleft, hright]
    change x ∈ c i ∨ x ∈ e i \ c i ↔ x ∈ e i
    exact ⟨fun h ↦ h.elim (fun hxc ↦ hc_sub_e i hxc) (fun hx ↦ hx.1),
      fun hxe ↦ by by_cases hxc : x ∈ c i <;> [exact Or.inl hxc; exact Or.inr ⟨hxe, hxc⟩]⟩
  let H'' : Hypergraph V :=
    { vertexSet := Set.range emb
      edgeSet := Set.range e
      subset_vertexSet_of_mem_edgeSet' := by
        rintro _ ⟨i, rfl⟩ x hx
        have hx' : x ∈ emb '' graphExpansionEdge G k (idx i) := by
          simpa [hemb_edge (idx i)] using hx
        obtain ⟨z, -, rfl⟩ := hx'
        exact Set.mem_range_self z }
  have hH''sub : H''.IsSubhypergraph H := by
    refine Hypergraph.isSubhypergraph_iff.mpr ⟨?_, ?_⟩
    · rintro _ ⟨w | ⟨p, r⟩, rfl⟩
      · exact hcore_memV w
      · exact H.mem_vertexSet_of_mem_edgeSet (he_mem (idx.symm p))
          (privEquiv (idx.symm p) r).2.1
    · rintro _ ⟨i, rfl⟩
      exact he_mem i
  let toEquiv : V(completeBipartiteExpansion n k) ≃ V(H'') :=
    (Equiv.Set.univ _).trans (Equiv.ofInjective emb hemb_inj)
  refine ⟨H'', hH''sub, ⟨⟨toEquiv, ?_⟩⟩⟩
  ext s
  simp only [Hypergraph.mapSet_def, Set.mem_image, mem_graphExpansion_edgeSet_iff, H'',
    Set.mem_range]
  have hmap : ∀ p : G.edgeSet,
      (Subtype.val '' (toEquiv '' (Subtype.val ⁻¹' graphExpansionEdge G k p :
        Set V(completeBipartiteExpansion n k)))) = emb '' graphExpansionEdge G k p := by
    intro p
    ext x
    simp only [Set.mem_image, Set.mem_preimage]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨u, hu_p, rfl⟩, rfl⟩
      exact ⟨u.1, hu_p, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨toEquiv ⟨z, Set.mem_univ z⟩, ⟨⟨z, Set.mem_univ z⟩, hz, rfl⟩, rfl⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
    exact ⟨idx.symm p, ((hmap p).trans (hemb_edge p)).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨graphExpansionEdge G k (idx i), ⟨idx i, rfl⟩,
      (hmap (idx i)).trans (by simpa using hemb_edge (idx i))⟩

/-- If `K^{(ℓ)}_{n,n}` is `ℓ`-obligatory (`1 ≤ n`, `ℓ < k`) and `H` is a `k`-uniform hypergraph
containing no subhypergraph isomorphic to `K^{(k)}_{n,n}`, then the root hypergraph
`rootHypergraph H (k * n ^ 2 + 1) ℓ` has at most countable cardinal chromatic number. -/
theorem claim_2_1_rootHypergraph_countable {k n ℓ : ℕ} (hn : 1 ≤ n) (hℓk : ℓ < k)
    (hobl : IsObligatory.{u} ℓ (completeBipartiteExpansion n ℓ))
    {H : Hypergraph V} (hu : H.IsUniform k)
    (hfree : ¬ ∃ H' : Hypergraph V,
      H'.IsSubhypergraph H ∧ Nonempty ((completeBipartiteExpansion n k).Iso H')) :
    cardinalChromaticNumber (rootHypergraph H (k * n ^ 2 + 1) ℓ) ≤ (ℵ₀ : Cardinal.{u}) := by
  classical
  let t := k * n ^ 2 + 1
  by_contra hgt
  push Not at hgt
  have hχ : Cardinal.aleph 1 ≤ cardinalChromaticNumber (rootHypergraph H t ℓ) :=
    Cardinal.aleph_one_le_iff.mpr hgt
  obtain ⟨H', hH'sub, ⟨φ⟩⟩ := hobl V (rootHypergraph H t ℓ) (rootHypergraph_isUniform H t ℓ) hχ
  let G := completeBipartiteGraph (Fin n) (Fin n)
  let idx := completeBipartiteEdgeEquiv n
  let coreImg : Fin n ⊕ Fin n → V := fun w ↦ (φ.toEquiv ⟨Sum.inl w, Set.mem_univ _⟩).1
  have hcore_inj : Function.Injective coreImg := fun w₁ w₂ hEq ↦
    Sum.inl.inj (Subtype.mk.inj (φ.toEquiv.injective (Subtype.ext hEq)))
  have hcore_memV : ∀ w, coreImg w ∈ V(H) := fun w ↦
    hH'sub.1 (φ.toEquiv ⟨Sum.inl w, Set.mem_univ _⟩).2
  have hmap_inl : ∀ S : Set (Fin n ⊕ Fin n),
      Hypergraph.mapSet φ.toEquiv (Sum.inl '' S) = coreImg '' S := by
    intro S
    ext x
    simp only [Hypergraph.mem_mapSet_iff, Set.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨w | p, _⟩, ⟨w', hw', hEq⟩, rfl⟩
      · cases Sum.inl.inj hEq
        exact ⟨w, hw', rfl⟩
      · exact (Sum.inl_ne_inr hEq).elim
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨Sum.inl w, Set.mem_univ _⟩, ⟨w, hw, rfl⟩, rfl⟩
  let f : Fin (n ^ 2) → Set V := fun i ↦
    Hypergraph.mapSet φ.toEquiv (graphExpansionEdge G ℓ (idx i))
  have hf_root : ∀ i, f i ∈ E(rootHypergraph H t ℓ) := by
    intro i
    apply hH'sub.2
    rw [← φ.map_edgeSet]
    exact Set.mem_image_of_mem _ (mem_graphExpansion_edgeSet_iff.mpr ⟨idx i, rfl⟩)
  let c : Fin (n ^ 2) → Set V := fun i ↦ coreImg '' ((idx i).1 : Set (Fin n ⊕ Fin n))
  have hc_sub_f : ∀ i, c i ⊆ f i := by
    intro i x hx
    have hx' : x ∈ Hypergraph.mapSet φ.toEquiv (Sum.inl '' ((idx i).1 : Set _)) := by
      rwa [hmap_inl]
    obtain ⟨u, hu_mem, rfl⟩ := (Hypergraph.mem_mapSet_iff φ.toEquiv).mp hx'
    exact (Hypergraph.val_mem_mapSet_iff φ.toEquiv u).mpr
      (graphExpansion_edge_subset G ℓ (idx i) hu_mem)
  have hf_inter : ∀ i j, i ≠ j → f i ∩ f j = c i ∩ c j := by
    intro i j hij
    have hp_ne : idx i ≠ idx j := fun hEq ↦ hij (idx.injective hEq)
    calc
      f i ∩ f j = Hypergraph.mapSet φ.toEquiv
          (graphExpansionEdge G ℓ (idx i) ∩ graphExpansionEdge G ℓ (idx j)) :=
        (mapSet_inter φ.toEquiv _ _).symm
      _ = Hypergraph.mapSet φ.toEquiv
          (Sum.inl '' (((idx i).1 : Set _) ∩ ((idx j).1 : Set _))) := by
        have h := graphExpansion_edge_inter (F := G) (k := ℓ) hp_ne
        simpa using congrArg (Hypergraph.mapSet φ.toEquiv) h
      _ = coreImg '' (((idx i).1 : Set _) ∩ ((idx j).1 : Set _)) := hmap_inl _
      _ = c i ∩ c j := Set.image_inter hcore_inj
  obtain ⟨e, he_mem, hfe_sub, he_inter⟩ := exists_extended_edges_of_roots
    (fun s hs ↦ hu s hs) hℓk f
    (fun i ↦ (hf_root i).2.1) (fun i ↦ (hf_root i).2.2.1) (fun i ↦ (hf_root i).2.2.2)
  exact hfree (exists_completeBipartiteExpansion_iso_of_extended hn hu coreImg hcore_inj
    hcore_memV e he_mem (fun i ↦ (hc_sub_f i).trans (hfe_sub i))
    (fun i j hij ↦ (he_inter i j hij).trans (hf_inter i j hij)))

/-- A finite product of cardinals each bounded by `ℵ₀` is at most `ℵ₀`. -/
private lemma cardinal_prod_le_aleph0_of_finite {ι : Type u} [Finite ι] (f : ι → Cardinal.{u})
    (hf : ∀ i, f i ≤ (ℵ₀ : Cardinal.{u})) :
    Cardinal.prod f ≤ (ℵ₀ : Cardinal.{u}) := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have hrec : ∀ (r : ℕ) (g : Fin r → Cardinal.{u}),
      (∀ j, g j ≤ (ℵ₀ : Cardinal.{u})) → (∏ j : Fin r, g j) ≤ (ℵ₀ : Cardinal.{u}) := by
    intro r
    induction r with
    | zero =>
      intro _ _
      simp [Cardinal.one_le_aleph0]
    | succ r ih =>
      intro g hg
      rw [Fin.prod_univ_succ]
      calc
        g 0 * ∏ j : Fin r, g j.succ ≤ (ℵ₀ : Cardinal.{u}) * ℵ₀ :=
          mul_le_mul' (hg 0) (ih (fun j ↦ g j.succ) (fun j ↦ hg j.succ))
        _ = ℵ₀ := by simp
  have _ : Fintype ι := Fintype.ofEquiv (Fin m) e.symm
  rw [Cardinal.prod_eq_of_fintype, Cardinal.lift_id, ← e.symm.prod_comp f]
  exact hrec m (f ∘ e.symm) (fun j ↦ hf (e.symm j))

/-- If `K^{(ℓ)}_{n,n}` is `ℓ`-obligatory for every `2 ≤ ℓ < k` (`1 ≤ n`, `2 ≤ k`) and `H` is a
`k`-uniform hypergraph containing no subhypergraph isomorphic to `K^{(k)}_{n,n}`, then each
spanning subhypergraph on `rootContainingEdges H (k * n ^ 2 + 1) ℓ` (`2 ≤ ℓ < k`) as well as their
union `allRootContainingEdges H (k * n ^ 2 + 1) k` has cardinal chromatic number at most `ℵ₀`. -/
theorem claim_2_1_upper_edges_countable {k n : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (hobl : ∀ ℓ, 2 ≤ ℓ → ℓ < k → IsObligatory.{u} ℓ (completeBipartiteExpansion n ℓ))
    {H : Hypergraph V} (hu : H.IsUniform k)
    (hfree : ¬ ∃ H' : Hypergraph V,
      H'.IsSubhypergraph H ∧ Nonempty ((completeBipartiteExpansion n k).Iso H')) :
    (∀ ℓ, 2 ≤ ℓ → ℓ < k →
      cardinalChromaticNumber
        (H.spanningSub (rootContainingEdges H (k * n ^ 2 + 1) ℓ)) ≤ (ℵ₀ : Cardinal.{u})) ∧
    cardinalChromaticNumber
      (H.spanningSub (allRootContainingEdges H (k * n ^ 2 + 1) k)) ≤ (ℵ₀ : Cardinal.{u}) := by
  let t := k * n ^ 2 + 1
  have h2H : HasTwoLeEdges H := hasTwoLeEdges_of_isUniform hu hk
  have hsingle : ∀ ℓ, 2 ≤ ℓ → ℓ < k →
      cardinalChromaticNumber (H.spanningSub (rootContainingEdges H t ℓ)) ≤
        (ℵ₀ : Cardinal.{u}) := by
    intro ℓ hℓ hℓk
    have hroot_le := claim_2_1_rootHypergraph_countable hn hℓk (hobl ℓ hℓ hℓk) hu hfree
    have h2root : HasTwoLeEdges (rootHypergraph H t ℓ) :=
      hasTwoLeEdges_of_isUniform (rootHypergraph_isUniform H t ℓ) hℓ
    obtain ⟨c, hc⟩ := cardinalColorable_aleph0_iff_isProperColoring.mp
      (h2root.cardinalChromaticNumber_le_iff.mp hroot_le)
    have h2sub : HasTwoLeEdges (H.spanningSub (rootContainingEdges H t ℓ)) :=
      h2H.of_isSubhypergraph (Hypergraph.isSubhypergraph_spanningSub H _)
    refine h2sub.cardinalChromaticNumber_le_iff.mpr
      (cardinalColorable_aleph0_iff_isProperColoring.mpr ⟨c, fun e he ↦ ?_⟩)
    rcases he with ⟨⟨-, f, hf_mem, hfe⟩, -⟩
    obtain ⟨u, huf, v, hvf, hne⟩ := hc f hf_mem
    exact ⟨u, hfe huf, v, hfe hvf, hne⟩
  refine ⟨hsingle, ?_⟩
  let E' := allRootContainingEdges H t k
  let H' := H.spanningSub E'
  have h2H' : HasTwoLeEdges H' :=
    h2H.of_isSubhypergraph (Hypergraph.isSubhypergraph_spanningSub H _)
  let ι := ULift.{u} (Finset.Ico 2 k)
  let F : ι → Set (Set V) := fun i ↦ rootContainingEdges H t i.down.1
  have hcov : E(H') = ⋃ i : ι, F i := by
    ext e
    simp only [H', Hypergraph.spanningSub_edgeSet, E', allRootContainingEdges_def,
      Set.mem_inter_iff, Set.mem_iUnion, ι, F, ULift.exists, Subtype.exists]
    refine ⟨fun ⟨he, _⟩ ↦ ?_, fun ⟨ℓ, hℓ, heℓ⟩ ↦ ⟨⟨ℓ, hℓ, heℓ⟩, heℓ.1⟩⟩
    simpa using he
  have hspan_eq : ∀ i : ι, H'.spanningSub (F i) = H.spanningSub (F i) := by
    intro i
    ext x
    · rfl
    · simp only [H', Hypergraph.spanningSub_edgeSet, Set.mem_inter_iff, F, E']
      exact ⟨fun ⟨h₁, _, h₃⟩ ↦ ⟨h₁, h₃⟩,
        fun ⟨h₁, h₂⟩ ↦ ⟨h₁, Set.mem_biUnion i.down.2 h₁, h₂⟩⟩
  calc
    cardinalChromaticNumber H'
        ≤ Cardinal.prod (fun i : ι ↦ cardinalChromaticNumber (H'.spanningSub (F i))) :=
      zykov_product h2H' F hcov
    _ = Cardinal.prod (fun i : ι ↦ cardinalChromaticNumber (H.spanningSub (F i))) := by
      congr 1; funext i; rw [hspan_eq i]
    _ ≤ (ℵ₀ : Cardinal.{u}) := by
      refine cardinal_prod_le_aleph0_of_finite _ fun i ↦ ?_
      obtain ⟨hℓ₁, hℓ₂⟩ := Finset.mem_Ico.mp i.down.2
      exact hsingle i.down.1 hℓ₁ hℓ₂

end Claim21

section ElementaryChain

universe u
variable {V : Type u}

/-- The relational first-order language of `k`-uniform hypergraphs, with no function symbols and a
single `k`-ary hyperedge relation symbol. -/
@[expose] def hypergraphLang (k : ℕ) : FirstOrder.Language.{0, 0} where
  Functions _ := Empty
  Relations m := if m = k then Unit else Empty

/-- Definitional unfolding of `hypergraphLang`. -/
theorem hypergraphLang_def (k : ℕ) :
    hypergraphLang k =
      { Functions := fun _ ↦ Empty
        Relations := fun m ↦ if m = k then Unit else Empty } := rfl

/-- The unique `k`-ary hyperedge relation symbol of `hypergraphLang k`. -/
@[expose] def hyperedgeRel (k : ℕ) : (hypergraphLang k).Relations k :=
  cast (by simp [hypergraphLang]) ()

/-- Canonical `(hypergraphLang k)`-structure on `V` determined by a hypergraph `H : Hypergraph V`,
interpreting the `k`-ary relation on `x : Fin k → V` by `Set.range x ∈ E(H)`. -/
@[expose, instance_reducible] def hypergraphStructure (k : ℕ) (H : Hypergraph V) :
    (hypergraphLang k).Structure V where
  funMap f := Empty.elim f
  RelMap _ x := Set.range x ∈ E(H)

@[simp]
theorem hypergraphStructure_relMap {k : ℕ} (H : Hypergraph V)
    {m : ℕ} (r : (hypergraphLang k).Relations m) (x : Fin m → V) :
    @FirstOrder.Language.Structure.RelMap (hypergraphLang k) V (hypergraphStructure k H) m r x ↔
      Set.range x ∈ E(H) := Iff.rfl

/-- `hypergraphLang k` has countable symbol cardinality. -/
private lemma card_hypergraphLang_le_aleph0 (k : ℕ) :
    (hypergraphLang k).card ≤ (ℵ₀ : Cardinal.{0}) := by
  have hfn : ∀ n : ℕ, Finite ((hypergraphLang k).Functions n) := fun _ ↦
    inferInstanceAs (Finite Empty)
  have hrel : ∀ n : ℕ, Finite ((hypergraphLang k).Relations n) := by
    intro n
    dsimp [hypergraphLang]
    split_ifs <;> infer_instance
  have _ : ∀ n : ℕ, Finite ((hypergraphLang k).Functions n ⊕ (hypergraphLang k).Relations n) :=
    fun n ↦ @Finite.instSum _ _ (hfn n) (hrel n)
  exact Cardinal.mk_le_aleph0

/-- Cardinality bound for Skolem closures in `(hypergraphLang k).sum (hypergraphLang k).skolem₁`. -/
private lemma card_skolem_closure_lt (k : ℕ) (H : Hypergraph V) [Nonempty V]
    {κ : Cardinal.{u}} (hκ : (ℵ₀ : Cardinal.{u}) < κ) {s : Set V} (hs : #s < κ) :
    let _ : (hypergraphLang k).Structure V := hypergraphStructure k H
    #(((FirstOrder.Language.Substructure.closure
        ((hypergraphLang k).sum (hypergraphLang k).skolem₁) s :
      ((hypergraphLang k).sum (hypergraphLang k).skolem₁).Substructure V) : Set V)) < κ := by
  intro _
  let L := hypergraphLang k
  let L' := L.sum L.skolem₁
  have hfun0 : #(Σ i, L'.Functions i) ≤ (ℵ₀ : Cardinal.{0}) :=
    (FirstOrder.Language.card_functions_sum_skolem₁_le (L := L)).trans
      (max_le le_rfl (card_hypergraphLang_le_aleph0 k))
  have hfun : Cardinal.lift.{u, 0} #(Σ i, L'.Functions i) ≤ (ℵ₀ : Cardinal.{u}) := by
    simpa using Cardinal.lift_le.{u}.mpr hfun0
  have hcl := FirstOrder.Language.Substructure.lift_card_closure_le (L := L') (s := s)
  simp only [Cardinal.lift_uzero] at hcl
  change #(FirstOrder.Language.Substructure.closure L' s) < κ
  refine lt_of_le_of_lt hcl ?_
  refine max_lt hκ ?_
  exact lt_of_le_of_lt (add_le_add_right hfun #s)
    (Cardinal.add_lt_of_lt hκ.le hs hκ)

/-- For every infinite cardinal `κ`, `κ.ord.cof.ord` is a successor-limit ordinal. -/
private lemma isSuccLimit_ord_cof_ord {κ : Cardinal.{u}} (hκ : (ℵ₀ : Cardinal.{u}) ≤ κ) :
    Order.IsSuccLimit κ.ord.cof.ord :=
  Cardinal.isSuccLimit_ord (Cardinal.isRegular_cof (Cardinal.isSuccLimit_ord hκ)).aleph0_le

/-- Layers `M (i + 1) \ M i` of any monotone ordinal-indexed family `M` are pairwise disjoint. -/
theorem disjoint_layer_of_monotone {M : Ordinal.{u} → Set V} (hMono : Monotone M)
    {i j : Ordinal.{u}} (hij : i ≠ j) :
    Disjoint (M (i + 1) \ M i) (M (j + 1) \ M j) := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact hx₂.2 (hMono (Order.add_one_le_iff.mpr hlt) hx₁.1)
  · exact (hij rfl).elim
  · rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact hx₁.2 (hMono (Order.add_one_le_iff.mpr hgt) hx₂.1)

/-- Transfinite Skolem-closure chain indexed by ordinals, starting at `closure L' (A 0)`, stepping
by `closure L' (S r ∪ A (r + 1))`, and taking directed suprema at successor-limit ordinals. -/
private lemma exists_skolem_substructure_chain (k : ℕ) (H : Hypergraph V) [Nonempty V]
    {κ : Cardinal.{u}} (hκ : (ℵ₀ : Cardinal.{u}) < κ)
    (A : Ordinal.{u} → Set V) (hA_card : ∀ i, #(A i) < κ) :
    let _ : (hypergraphLang k).Structure V := hypergraphStructure k H
    ∃ S : Ordinal.{u} → ((hypergraphLang k).sum (hypergraphLang k).skolem₁).Substructure V,
      Monotone S ∧
      (∀ r, A (r + 1) ⊆ (S (r + 1) : Set V)) ∧
      (∀ j, Order.IsSuccLimit j → (S j : Set V) = ⋃ i < j, (S i : Set V)) ∧
      (∀ i < κ.ord.cof.ord, #(S i : Set V) < κ) := by
  classical
  intro _
  have hκ0 : (ℵ₀ : Cardinal.{u}) ≤ κ := hκ.le
  let θ : Ordinal.{u} := κ.ord.cof.ord
  let L := hypergraphLang k
  let L' := L.sum L.skolem₁
  let S : Ordinal.{u} → L'.Substructure V := fun i ↦
    Ordinal.limitRecOn i
      (FirstOrder.Language.Substructure.closure L' (A 0))
      (fun r Sr ↦ FirstOrder.Language.Substructure.closure L' ((Sr : Set V) ∪ A (r + 1)))
      (fun j _ Sj ↦ ⨆ x : Set.Iio j, Sj x.1 x.2)
  have hS_zero : S 0 = FirstOrder.Language.Substructure.closure L' (A 0) := by
    simp [S]
  have hS_succ : ∀ r, S (r + 1) =
      FirstOrder.Language.Substructure.closure L' ((S r : Set V) ∪ A (r + 1)) := by
    intro r
    simp [S]
  have hS_lim : ∀ j, Order.IsSuccLimit j → S j = ⨆ x : Set.Iio j, S x.1 := by
    intro j hj
    exact Ordinal.limitRecOn_limit j _ _ _ hj
  have hS_mono : Monotone S := by
    suffices ∀ j i, i ≤ j → S i ≤ S j from fun i j hij ↦ this j i hij
    intro j
    induction j using Ordinal.limitRecOn with
    | zero =>
      intro i hi
      obtain rfl : i = 0 := le_bot_iff.mp hi
      exact le_rfl
    | add_one r ih =>
      intro i hi
      rcases lt_or_eq_of_le hi with hlt | rfl
      · have hir : i ≤ r := Order.lt_add_one_iff.mp hlt
        refine (ih i hir).trans ?_
        rw [hS_succ r]
        exact Set.Subset.trans Set.subset_union_left
          FirstOrder.Language.Substructure.subset_closure
      · exact le_rfl
    | limit j hj _ =>
      intro i hi
      rcases lt_or_eq_of_le hi with hlt | rfl
      · rw [hS_lim j hj]
        exact le_iSup (fun x : Set.Iio j ↦ S x.1) ⟨i, hlt⟩
      · exact le_rfl
  have hS_subA : ∀ r, A (r + 1) ⊆ (S (r + 1) : Set V) := by
    intro r
    rw [hS_succ r]
    exact Set.Subset.trans Set.subset_union_right
      FirstOrder.Language.Substructure.subset_closure
  have hS_lim_coe : ∀ j, Order.IsSuccLimit j →
      (S j : Set V) = ⋃ i < j, (S i : Set V) := by
    intro j hj
    have hj0 : j ≠ 0 := fun h0 ↦ hj.not_isMin (h0 ▸ isMin_bot)
    have hj_pos : 0 < j := bot_lt_iff_ne_bot.mpr hj0
    have _ : Nonempty (Set.Iio j) := ⟨⟨0, hj_pos⟩⟩
    have hdir : Directed (· ≤ ·) (fun x : Set.Iio j ↦ S x.1) :=
      Monotone.directed_le fun a b (hab : a ≤ b) ↦ hS_mono hab
    ext v
    rw [hS_lim j hj, SetLike.mem_coe,
      FirstOrder.Language.Substructure.mem_iSup_of_directed hdir]
    simp
  have hS_card : ∀ i < θ, #(S i : Set V) < κ := by
    intro i
    induction i using Ordinal.limitRecOn with
    | zero =>
      intro _
      rw [hS_zero]
      exact card_skolem_closure_lt k H hκ (hA_card 0)
    | add_one r ih =>
      intro hr1
      have hr : r < θ := (Order.lt_succ r).trans hr1
      rw [hS_succ r]
      let U : Set V := (S r : Set V) ∪ A (r + 1)
      have hunion : #U < κ :=
        lt_of_le_of_lt (Cardinal.mk_union_le _ _)
          (Cardinal.add_lt_of_lt hκ0 (ih hr) (hA_card (r + 1)))
      exact card_skolem_closure_lt k H hκ hunion
    | limit j hj ih =>
      intro hjθ
      let r_j : j.ToType → j.ToType → Prop := (· < ·)
      have htype_j : Ordinal.type r_j = j := Ordinal.type_toType j
      let T : j.ToType → Set V := fun x ↦ (S (Ordinal.typein r_j x) : Set V)
      have hco : (S j : Set V) = ⋃ x : j.ToType, T x := by
        rw [hS_lim_coe j hj]
        ext v
        simp only [Set.mem_iUnion, T]
        refine ⟨?_, ?_⟩
        · rintro ⟨i, hij, hvi⟩
          let x : j.ToType := Ordinal.enum r_j ⟨i, htype_j.symm ▸ hij⟩
          have hx : Ordinal.typein r_j x = i := Ordinal.typein_enum r_j _
          exact ⟨x, hx.symm ▸ hvi⟩
        · rintro ⟨x, hvx⟩
          exact ⟨Ordinal.typein r_j x, (Ordinal.typein_lt_type r_j x).trans_eq htype_j, hvx⟩
      rw [hco]
      have hj_cof : #(j.ToType) < κ.ord.cof := by
        rw [Cardinal.mk_toType]
        exact Cardinal.lt_ord.mp hjθ
      have hj_lt_κ : #(j.ToType) < κ := hj_cof.trans_le (Ordinal.cof_ord_le κ)
      have hT_lt : ∀ x : j.ToType, #(T x) < κ := fun x ↦ by
        have hx_lt : Ordinal.typein r_j x < j := (Ordinal.typein_lt_type r_j x).trans_eq htype_j
        exact ih (Ordinal.typein r_j x) hx_lt (hx_lt.trans hjθ)
      have hsup_lt : (⨆ x : j.ToType, #(T x)) < κ :=
        Cardinal.iSup_lt_of_lt_cof_ord hj_cof hT_lt
      calc
        #(⋃ x : j.ToType, T x) ≤ Cardinal.sum (fun x : j.ToType ↦ #(T x)) :=
          Cardinal.mk_iUnion_le_sum_mk
        _ ≤ #(j.ToType) * ⨆ x : j.ToType, #(T x) := Cardinal.sum_le_mk_mul_iSup _
        _ < κ := Cardinal.mul_lt_of_lt hκ0 hj_lt_κ hsup_lt
  exact ⟨S, hS_mono, hS_subA, hS_lim_coe, hS_card⟩

/-- For every uncountable cardinal `κ : Cardinal.{u}` (`ℵ₀ < κ`) and hypergraph `H : Hypergraph V`
with `#V = κ`, letting `θ := κ.ord.cof.ord`, there exists a continuous monotone chain
`M : Ordinal.{u} → Set V` exhausting `V` with `M 0 = ∅`, `#(M i) < κ` for `i < θ`, and `M i`
carrying an elementary substructure of `(V, E(H))` for `1 ≤ i < θ`. -/
theorem exists_continuous_elementary_chain (k : ℕ) (H : Hypergraph V)
    {κ : Cardinal.{u}} (hκ : (ℵ₀ : Cardinal.{u}) < κ) (hV : #V = κ) :
    let _ : (hypergraphLang k).Structure V := hypergraphStructure k H
    let θ : Ordinal.{u} := κ.ord.cof.ord
    ∃ M : Ordinal.{u} → Set V,
      M 0 = ∅ ∧
      (∀ i, 1 ≤ i → i < θ →
        ∃ S : (hypergraphLang k).ElementarySubstructure V, (S : Set V) = M i) ∧
      Monotone M ∧
      (∀ i < θ, #(M i) < κ) ∧
      (∀ j < θ, Order.IsSuccLimit j → M j = ⋃ i < j, M i) ∧
      (⋃ i < θ, M i) = Set.univ := by
  classical
  intro _ θ
  have hκ0 : (ℵ₀ : Cardinal.{u}) ≤ κ := hκ.le
  have _ : Nonempty V := Cardinal.mk_ne_zero_iff.mp (by
    rw [hV]
    exact (Cardinal.aleph0_pos.trans hκ).ne')
  have hθ_lim : Order.IsSuccLimit θ := isSuccLimit_ord_cof_ord hκ0
  have hreg_cof : κ.ord.cof.IsRegular := Cardinal.isRegular_cof (Cardinal.isSuccLimit_ord hκ0)
  have h1θ : (1 : Ordinal.{u}) < θ := by
    have h0θ : (0 : Ordinal.{u}) < θ := hreg_cof.ord_pos
    simpa using hθ_lim.add_one_lt h0θ
  obtain ⟨f, hf⟩ := Ordinal.exists_isFundamentalSeq (o := κ.ord) (a := θ) rfl
  have hV_eq : #(κ.ord.ToType) = #V := by simp [hV]
  obtain ⟨enumV⟩ := Cardinal.eq.mp hV_eq
  let r_ord : κ.ord.ToType → κ.ord.ToType → Prop := (· < ·)
  let seg : Ordinal.{u} → Set V := fun β ↦
    enumV '' {x : κ.ord.ToType | Ordinal.typein r_ord x < β}
  have hseg_card : ∀ β < κ.ord, #(seg β) < κ := by
    intro β hβ
    let D := {x : κ.ord.ToType | Ordinal.typein r_ord x < β}
    let r_beta : β.ToType → β.ToType → Prop := (· < ·)
    have htype_b : Ordinal.type r_beta = β := Ordinal.type_toType β
    let injBeta : D → β.ToType := fun x ↦
      Ordinal.enum r_beta ⟨Ordinal.typein r_ord x.1, htype_b.symm ▸ x.2⟩
    have hinj : Function.Injective injBeta := by
      intro x₁ x₂ hEq
      have hsub := (Ordinal.enum r_beta).injective hEq
      have ht : Ordinal.typein r_ord x₁.1 = Ordinal.typein r_ord x₂.1 := Subtype.mk.inj hsub
      exact Subtype.ext ((Ordinal.typein_inj r_ord).mp ht)
    calc
      #(seg β) ≤ #D := Cardinal.mk_image_le
      _ ≤ #(β.ToType) := Cardinal.mk_le_of_injective hinj
      _ = β.card := Cardinal.mk_toType β
      _ < κ := Cardinal.lt_ord.mp hβ
  let A : Ordinal.{u} → Set V := fun i ↦ if hi : i < θ then seg (f ⟨i, hi⟩).1 else ∅
  have hA_card : ∀ i, #(A i) < κ := by
    intro i
    dsimp [A]
    split_ifs with hi
    · exact hseg_card (f ⟨i, hi⟩).1 (f ⟨i, hi⟩).2
    · simp [(Cardinal.aleph0_pos.trans hκ)]
  obtain ⟨S, hS_mono, hS_subA, hS_lim_coe, hS_card⟩ :=
    exists_skolem_substructure_chain k H hκ A hA_card
  let M : Ordinal.{u} → Set V := fun i ↦ if i = 0 then ∅ else (S i : Set V)
  refine ⟨M, by simp [M], ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi1 _
    have hi0 : i ≠ 0 := by
      intro h0
      rw [h0] at hi1
      exact not_lt_of_ge hi1 zero_lt_one
    refine ⟨(S i).elementarySkolem₁Reduct, ?_⟩
    simp only [M, hi0, ↓reduceIte]
    rfl
  · intro i j hij
    dsimp [M]
    split_ifs with hi hj hj
    · exact Set.Subset.rfl
    · exact Set.empty_subset _
    · subst hj
      exact (hi (le_bot_iff.mp hij)).elim
    · exact hS_mono hij
  · intro i hi
    dsimp [M]
    split_ifs with hi0
    · simp [(Cardinal.aleph0_pos.trans hκ)]
    · exact hS_card i hi
  · intro j _ hj
    have hj0 : j ≠ 0 := fun h0 ↦ hj.not_isMin (h0 ▸ isMin_bot)
    have hj_pos : 0 < j := bot_lt_iff_ne_bot.mpr hj0
    have h1j : (1 : Ordinal.{u}) < j := by simpa using hj.add_one_lt hj_pos
    have hMj : M j = (S j : Set V) := by simp [M, hj0]
    rw [hMj, hS_lim_coe j hj]
    ext v
    simp only [Set.mem_iUnion]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hij, hvi⟩
      by_cases hi0 : i = 0
      · subst hi0
        exact ⟨1, h1j, by simp only [M, one_ne_zero, ↓reduceIte]; exact hS_mono zero_le_one hvi⟩
      · exact ⟨i, hij, by simpa [M, hi0] using hvi⟩
    · rintro ⟨i, hij, hvi⟩
      by_cases hi0 : i = 0
      · simp [M, hi0] at hvi
      · exact ⟨i, hij, by simpa [M, hi0] using hvi⟩
  · ext v
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    let x := enumV.symm v
    have hx_sup : Ordinal.typein r_ord x < ⨆ i : Set.Iio θ, (f i).1 :=
      (Ordinal.typein_lt_type r_ord x).trans_eq
        ((Ordinal.type_toType κ.ord).trans (hf.iSup_eq h1θ).symm)
    obtain ⟨i, hxi⟩ := Ordinal.lt_iSup_iff.mp hx_sup
    have hi1_lt : i.1 + 1 < θ := hθ_lim.add_one_lt i.2
    have hxi1 : Ordinal.typein r_ord x < (f ⟨i.1 + 1, hi1_lt⟩).1 :=
      hxi.trans (hf.strictMono (Order.lt_succ i.1))
    have hvA : v ∈ A (i.1 + 1) := by
      simp only [A, hi1_lt, ↓reduceDIte]
      exact ⟨x, hxi1, enumV.apply_symm_apply v⟩
    have hvS : v ∈ (S (i.1 + 1) : Set V) := hS_subA i.1 hvA
    have hne0 : i.1 + 1 ≠ 0 := Order.succ_ne_bot i.1
    exact ⟨i.1 + 1, hi1_lt, by simpa [M, hne0] using hvS⟩

end ElementaryChain

section Claim22

universe u
variable {V : Type u}

/-- Every element of `V` belongs to a unique successor difference `M (i + 1) \ M i` (`i < θ`) of a
continuous monotone chain starting at `∅` and exhausting `V`. -/
private lemma exists_mem_chain_layer {θ : Ordinal.{u}} {M : Ordinal.{u} → Set V}
    (hM0 : M 0 = ∅) (hLim : ∀ j < θ, Order.IsSuccLimit j → M j = ⋃ i < j, M i)
    (hUniv : (⋃ i < θ, M i) = Set.univ) (v : V) :
    ∃ i < θ, v ∈ M (i + 1) \ M i := by
  have hv_univ : v ∈ ⋃ i < θ, M i := hUniv ▸ Set.mem_univ v
  obtain ⟨j₁, hj₁_lt, hvj₁⟩ := Set.mem_iUnion₂.mp hv_univ
  let S : Set Ordinal.{u} := {j | v ∈ M j}
  have hS_ne : S.Nonempty := ⟨j₁, hvj₁⟩
  have hj₀_mem : v ∈ M (sInf S) := csInf_mem hS_ne
  have hj₀_le : sInf S ≤ j₁ := csInf_le (OrderBot.bddBelow S) hvj₁
  have hj₀_lt : sInf S < θ := hj₀_le.trans_lt hj₁_lt
  have hj₀_min : ∀ r < sInf S, v ∉ M r := fun r hr hvr ↦
    not_lt_of_ge (csInf_le (OrderBot.bddBelow S) hvr) hr
  generalize sInf S = j₀ at hj₀_mem hj₀_lt hj₀_min
  induction j₀ using Ordinal.limitRecOn with
  | zero =>
    rw [hM0] at hj₀_mem
    exact hj₀_mem.elim
  | add_one i _ =>
    exact ⟨i, (Order.lt_succ i).trans hj₀_lt, hj₀_mem, hj₀_min i (Order.lt_succ i)⟩
  | limit j hj _ =>
    rw [hLim j hj₀_lt hj] at hj₀_mem
    obtain ⟨r, hrj, hvr⟩ := Set.mem_iUnion₂.mp hj₀_mem
    exact (hj₀_min r hrj hvr).elim

/-- Elementary-submodel reflection for a hyperedge `e ∈ E(H)` intersecting an elementary
substructure `S` in `e ∩ S`: given finitely many hyperedges `seq j ⊆ S` containing `e ∩ S`, there
exists a hyperedge `e_star ∈ E(H)` with `e_star ⊆ S`, `e ∩ S ⊆ e_star`, and
`e_star ∩ seq j = e ∩ S` for all `j`. -/
private lemma exists_disjoint_edge_in_elementarySubstructure {k s : ℕ}
    {H : Hypergraph V} (hu : H.IsUniform k) {e : Set V} (he : e ∈ E(H)) :
    let _ : (hypergraphLang k).Structure V := hypergraphStructure k H
    ∀ (S : (hypergraphLang k).ElementarySubstructure V)
      (seq : Fin s → Set V),
      (∀ j : Fin s, seq j ∈ E(H) ∧ seq j ⊆ (S : Set V) ∧ e ∩ (S : Set V) ⊆ seq j) →
      ∃ e_star : Set V,
        e_star ∈ E(H) ∧ e_star ⊆ (S : Set V) ∧ e ∩ (S : Set V) ⊆ e_star ∧
        ∀ j : Fin s, e_star ∩ seq j = e ∩ (S : Set V) := by
  classical
  intro _ S seq hseq
  have he_fin : e.Finite := hu.finite_of_mem he
  have he_card : e.ncard = k := hu.ncard_eq he
  let f : Set V := e ∩ (S : Set V)
  have hf_fin : f.Finite := he_fin.subset Set.inter_subset_left
  let B : Set V := f ∪ ⋃ j : Fin s, seq j
  have hB_fin : B.Finite :=
    hf_fin.union (Set.finite_iUnion fun j ↦ hu.finite_of_mem (hseq j).1)
  have hB_sub : B ⊆ (S : Set V) :=
    Set.union_subset Set.inter_subset_right (Set.iUnion_subset fun j ↦ (hseq j).2.1)
  have _ : Finite B := hB_fin.to_subtype
  let m := Nat.card B
  let bEquiv : Fin m ≃ B := (Finite.equivFin B).symm
  let x : Fin m → S := fun r ↦ ⟨(bEquiv r).1, hB_sub (bEquiv r).2⟩
  let F_idx : Finset (Fin m) := Finset.univ.filter fun r ↦ (x r : V) ∈ f
  let Rest_idx : Finset (Fin m) := Finset.univ.filter fun r ↦ (x r : V) ∉ f
  let L := hypergraphLang k
  let ψ : L.BoundedFormula (Fin m) k :=
    (hyperedgeRel k).boundedFormula (fun q : Fin k ↦ FirstOrder.Language.Term.var (Sum.inr q)) ⊓
    FirstOrder.Language.BoundedFormula.iInf (fun r : F_idx ↦
      FirstOrder.Language.BoundedFormula.iSup (fun q : Fin k ↦
        (FirstOrder.Language.Term.var (Sum.inr q)).bdEqual
          (FirstOrder.Language.Term.var (Sum.inl r.1)))) ⊓
    FirstOrder.Language.BoundedFormula.iInf (fun r : Rest_idx ↦
      FirstOrder.Language.BoundedFormula.iInf (fun q : Fin k ↦
        ((FirstOrder.Language.Term.var (Sum.inr q)).bdEqual
          (FirstOrder.Language.Term.var (Sum.inl r.1))).not))
  let φ : L.Formula (Fin m) := ψ.exs
  have hreal_V : φ.Realize (((↑) : S → V) ∘ x) := by
    have _ : Finite e := he_fin.to_subtype
    have he_nat : Nat.card e = k := by rw [Nat.card_coe_set_eq, he_card]
    let eEquiv : Fin k ≃ e := (Finite.equivFinOfCardEq he_nat).symm
    let y : Fin k → V := fun q ↦ (eEquiv q).1
    have hy_range : Set.range y = e := by
      ext z
      simp only [Set.mem_range, y]
      exact ⟨fun ⟨q, hq⟩ ↦ hq ▸ (eEquiv q).2,
        fun hz ↦ ⟨eEquiv.symm ⟨z, hz⟩, by simp⟩⟩
    rw [FirstOrder.Language.BoundedFormula.realize_exs]
    refine ⟨y, ?_⟩
    simp only [ψ, FirstOrder.Language.BoundedFormula.realize_inf,
      FirstOrder.Language.BoundedFormula.realize_rel,
      FirstOrder.Language.BoundedFormula.realize_iInf,
      FirstOrder.Language.BoundedFormula.realize_iSup,
      FirstOrder.Language.BoundedFormula.realize_not,
      FirstOrder.Language.BoundedFormula.realize_bdEqual,
      FirstOrder.Language.Term.realize_var, Sum.elim_inr, Sum.elim_inl, Function.comp_apply]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change Set.range y ∈ E(H)
      rw [hy_range]
      exact he
    · intro ⟨r, hr⟩
      have hxr_f : (x r : V) ∈ f := (Finset.mem_filter.mp hr).2
      have hxr_e : (x r : V) ∈ Set.range y := hy_range ▸ hxr_f.1
      exact Set.mem_range.mp hxr_e
    · intro ⟨r, hr⟩ q hEq
      have hxr_not_f : (x r : V) ∉ f := (Finset.mem_filter.mp hr).2
      have hyq_e : y q ∈ e := (eEquiv q).2
      exact hxr_not_f ⟨hEq ▸ hyq_e, (x r).2⟩
  have hreal_S : φ.Realize x := (S.isElementary φ x).mp hreal_V
  rw [FirstOrder.Language.BoundedFormula.realize_exs] at hreal_S
  obtain ⟨yS, hyS⟩ := hreal_S
  simp only [ψ, FirstOrder.Language.BoundedFormula.realize_inf,
    FirstOrder.Language.BoundedFormula.realize_rel,
    FirstOrder.Language.BoundedFormula.realize_iInf,
    FirstOrder.Language.BoundedFormula.realize_iSup,
    FirstOrder.Language.BoundedFormula.realize_not,
    FirstOrder.Language.BoundedFormula.realize_bdEqual,
    FirstOrder.Language.Term.realize_var, Sum.elim_inr, Sum.elim_inl] at hyS
  rcases hyS with ⟨⟨hyS_edge, hyS_f⟩, hyS_disj⟩
  let e_star : Set V := Set.range fun q : Fin k ↦ (yS q : V)
  have he_star_sub : e_star ⊆ (S : Set V) := by
    rintro _ ⟨q, rfl⟩
    exact (yS q).2
  have hf_sub_star : f ⊆ e_star := by
    intro z hz
    have hzB : z ∈ B := Or.inl hz
    let r : Fin m := bEquiv.symm ⟨z, hzB⟩
    have hxr : (x r : V) = z := by simp [x, r]
    have hrF : r ∈ F_idx := by simp [F_idx, hxr, hz]
    obtain ⟨q, hq⟩ := hyS_f ⟨r, hrF⟩
    exact ⟨q, (congrArg Subtype.val hq).trans hxr⟩
  refine ⟨e_star, hyS_edge, he_star_sub, hf_sub_star, fun j ↦ ?_⟩
  apply Set.Subset.antisymm
  · intro z ⟨hz_star, hz_seq⟩
    by_contra hzf
    change z ∉ f at hzf
    have hzB : z ∈ B := Or.inr (Set.mem_iUnion.mpr ⟨j, hz_seq⟩)
    let r : Fin m := bEquiv.symm ⟨z, hzB⟩
    have hxr : (x r : V) = z := by simp [x, r]
    have hrR : r ∈ Rest_idx := by simp [Rest_idx, hxr, hzf]
    obtain ⟨q, hq⟩ := hz_star
    exact hyS_disj ⟨r, hrR⟩ q (Subtype.ext (hq.trans hxr.symm))
  · exact Set.subset_inter hf_sub_star (hseq j).2.2

/-- For any `k`-uniform hypergraph `H` (`2 ≤ k`), integer `2 ≤ t`, and continuous monotone chain
`M` of elementary submodels of `(V, E(H))` exhausting `V`, every hyperedge
`e ∈ E(H) \ allRootContainingEdges H t k` intersects some layer `M (i + 1) \ M i` (`i < θ`) in at
least `k - 1` vertices. -/
theorem claim_2_2_large_layer_intersection {k t : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t)
    {H : Hypergraph V} (hu : H.IsUniform k)
    {θ : Ordinal.{u}} {M : Ordinal.{u} → Set V}
    (hM0 : M 0 = ∅)
    (hElem : let _ : (hypergraphLang k).Structure V := hypergraphStructure k H
      ∀ i, 1 ≤ i → i < θ →
        ∃ S : (hypergraphLang k).ElementarySubstructure V, (S : Set V) = M i)
    (hMono : Monotone M)
    (hLim : ∀ j < θ, Order.IsSuccLimit j → M j = ⋃ i < j, M i)
    (hUniv : (⋃ i < θ, M i) = Set.univ)
    {e : Set V} (he : e ∈ E(H)) (he_not : e ∉ allRootContainingEdges H t k) :
    ∃ i < θ, k - 1 ≤ (e ∩ (M (i + 1) \ M i)).ncard := by
  classical
  let _ : (hypergraphLang k).Structure V := hypergraphStructure k H
  have he_fin : e.Finite := hu.finite_of_mem he
  have he_card : e.ncard = k := hu.ncard_eq he
  have he_ne : e.Nonempty := (Set.ncard_pos he_fin).mp (by omega)
  choose layerIdx hlayer_lt hlayer_mem using exists_mem_chain_layer hM0 hLim hUniv
  let idxFinset : Finset Ordinal.{u} := he_fin.toFinset.image layerIdx
  have hidx_ne : idxFinset.Nonempty := by
    obtain ⟨v₀, hv₀⟩ := he_ne
    exact ⟨layerIdx v₀, Finset.mem_image.mpr ⟨v₀, he_fin.mem_toFinset.mpr hv₀, rfl⟩⟩
  let i : Ordinal.{u} := idxFinset.max' hidx_ne
  have hi_mem : i ∈ idxFinset := Finset.max'_mem idxFinset hidx_ne
  obtain ⟨v₀, hv₀_to, hv₀_eq⟩ := Finset.mem_image.mp hi_mem
  have hv₀_e : v₀ ∈ e := he_fin.mem_toFinset.mp hv₀_to
  have hi_lt : i < θ := hv₀_eq ▸ hlayer_lt v₀
  let I_i : Set V := M (i + 1) \ M i
  refine ⟨i, hi_lt, ?_⟩
  have he_sub_Mi1 : e ⊆ M (i + 1) := by
    intro v hv
    have hle : layerIdx v ≤ i :=
      Finset.le_max' idxFinset (layerIdx v)
        (Finset.mem_image.mpr ⟨v, he_fin.mem_toFinset.mpr hv, rfl⟩)
    have hle1 : layerIdx v + 1 ≤ i + 1 := by
      rcases lt_or_eq_of_le hle with hlt' | heq
      · exact (Order.add_one_le_iff.mpr hlt').trans (Order.le_succ i)
      · rw [heq]
    exact hMono hle1 (hlayer_mem v).1
  have hv₀_I : v₀ ∈ I_i := by
    dsimp [I_i]
    rw [← hv₀_eq]
    exact hlayer_mem v₀
  have hv₀_inter : v₀ ∈ e ∩ I_i := ⟨hv₀_e, hv₀_I⟩
  let f : Set V := e ∩ M i
  have hf_fin : f.Finite := he_fin.subset Set.inter_subset_left
  have heI_fin : (e ∩ I_i).Finite := he_fin.subset Set.inter_subset_left
  have hdisj : Disjoint (e ∩ I_i) f := by
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact hx₁.2.2 hx₂.2
  have hunion : (e ∩ I_i) ∪ f = e := by
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff, I_i, f, Set.mem_sdiff]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hxe ↦ ?_⟩
    by_cases hxM : x ∈ M i
    · exact Or.inr ⟨hxe, hxM⟩
    · exact Or.inl ⟨hxe, he_sub_Mi1 hxe, hxM⟩
  have hsum : (e ∩ I_i).ncard + f.ncard = k := by
    rw [← Set.ncard_union_eq hdisj heI_fin hf_fin, hunion, he_card]
  have heI_pos : 1 ≤ (e ∩ I_i).ncard :=
    (Set.ncard_pos heI_fin).mpr ⟨v₀, hv₀_inter⟩
  by_contra hlt
  push Not at hlt
  change (e ∩ I_i).ncard < k - 1 at hlt
  let ℓ := f.ncard
  change (e ∩ I_i).ncard + ℓ = k at hsum
  have hℓ2 : 2 ≤ ℓ := by omega
  have hℓk : ℓ < k := by omega
  have hi1 : 1 ≤ i := by
    have hf_ne : f.Nonempty := (Set.ncard_pos hf_fin).mp (by change 0 < ℓ; omega)
    obtain ⟨w, -, hwM⟩ := hf_ne
    have hi_ne : i ≠ 0 := by
      intro hi0
      rw [hi0, hM0] at hwM
      exact hwM
    have hi_pos : (0 : Ordinal.{u}) < i := bot_lt_iff_ne_bot.mpr hi_ne
    simpa using Order.add_one_le_iff.mpr hi_pos
  obtain ⟨S, hS_coe⟩ := hElem i hi1 hi_lt
  have hf_not_delta : ¬ ∃ D : Set (Set V), IsDeltaSystem E(H) t D f := by
    rintro ⟨D, hD⟩
    apply he_not
    rw [mem_allRootContainingEdges_iff]
    refine ⟨ℓ, Finset.mem_Ico.mpr ⟨hℓ2, hℓk⟩, he, f, ?_, Set.inter_subset_left⟩
    exact ⟨Set.inter_subset_left.trans (H.subset_vertexSet_of_mem_edgeSet he),
      hf_fin, rfl, D, hD⟩
  let P : ℕ → Prop := fun s ↦
    ∃ seq : Fin s → Set V,
      (∀ j : Fin s, seq j ∈ E(H) ∧ seq j ⊆ M i ∧ f ⊆ seq j) ∧
      (∀ j j' : Fin s, j ≠ j' → seq j ∩ seq j' = f)
  have hP0 : P 0 := ⟨Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0⟩
  have hnotPt : ¬ P t := by
    rintro ⟨seq, hseq, hpair⟩
    have hseq_inj : Function.Injective seq := by
      intro j j' hEq
      by_contra hne
      have hf_eq : seq j = f := by
        calc
          seq j = seq j ∩ seq j' := by rw [hEq, Set.inter_self]
          _ = f := hpair j j' hne
      have hcard_j : (seq j).ncard = k := hu.ncard_eq (hseq j).1
      rw [hf_eq] at hcard_j
      change ℓ = k at hcard_j
      omega
    refine hf_not_delta ⟨Set.range seq, isDeltaSystem_of_pairwise_inter ht ?_ ?_ ?_ ?_⟩
    · rintro _ ⟨j, rfl⟩
      exact (hseq j).1
    · exact Set.finite_range seq
    · rw [Set.ncard_range_of_injective hseq_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
    · rintro _ ⟨j, rfl⟩ _ ⟨j', rfl⟩ hne
      exact hpair j j' (fun hEq ↦ hne (congrArg seq hEq))
  let m₀ := Nat.find (⟨t, hnotPt⟩ : ∃ s, ¬ P s)
  have hm₀_spec : ¬ P m₀ := Nat.find_spec (⟨t, hnotPt⟩ : ∃ s, ¬ P s)
  have hm₀_ne : m₀ ≠ 0 := fun h0 ↦ hm₀_spec (h0 ▸ hP0)
  let s := m₀ - 1
  have hs_eq : s + 1 = m₀ := by omega
  have hPs : P s := by
    by_contra hns
    exact Nat.find_min (⟨t, hnotPt⟩ : ∃ s, ¬ P s) (by omega : s < m₀) hns
  have hnotPs1 : ¬ P (s + 1) := hs_eq ▸ hm₀_spec
  obtain ⟨seq, hseq, hpair⟩ := hPs
  obtain ⟨e_star, he_star_E, he_star_sub, hf_sub_star, hstar_inter⟩ :=
    exists_disjoint_edge_in_elementarySubstructure hu he S seq fun j ↦
      ⟨(hseq j).1, hS_coe.symm ▸ (hseq j).2.1, by simpa [hS_coe] using (hseq j).2.2⟩
  refine hnotPs1 ⟨Fin.snoc seq e_star, ?_, ?_⟩
  · intro j
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · exact ⟨by simpa using he_star_E, by simpa [hS_coe] using he_star_sub,
        by simpa [hS_coe] using hf_sub_star⟩
    · simpa using hseq j'
  · intro j₁
    refine Fin.lastCases ?_ (fun j₁' ↦ ?_) j₁
    · intro j₂
      refine Fin.lastCases ?_ (fun j₂' ↦ ?_) j₂
      · intro hne
        exact (hne rfl).elim
      · intro _
        simpa [hS_coe] using hstar_inter j₂'
    · intro j₂
      refine Fin.lastCases ?_ (fun j₂' ↦ ?_) j₂
      · intro _
        simpa [Set.inter_comm, hS_coe] using hstar_inter j₁'
      · intro hne
        simp only [Fin.snoc_castSucc]
        exact hpair j₁' j₂' fun hEq ↦ hne (congrArg Fin.castSucc hEq)

end Claim22

end Papers.arxiv_2403_11223
