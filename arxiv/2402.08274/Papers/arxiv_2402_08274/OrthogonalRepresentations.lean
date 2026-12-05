module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dror Chawin, Ishay Haviv, "Nearly
   Orthogonal Sets over Finite Fields", arXiv:2402.08274, https://arxiv.org/abs/2402.08274.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Dror Chawin, Ishay Haviv,
"Nearly Orthogonal Sets over Finite Fields", arXiv:2402.08274 (v1),
https://arxiv.org/abs/2402.08274. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2402_08274/README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.CliqueCover
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2402_08274.ErdosCliqueCover
public import Papers.arxiv_2402_08274.GeneralFields
public import Papers.arxiv_2402_08274.Preliminaries

import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orthogonal Representations of Graphs, Clique Covers, and Biclique-Free Graphs

This module formalizes Section 4.4 (*Orthogonal Representations*) of
Dror Chawin and Ishay Haviv, *Nearly Orthogonal Sets over Finite Fields* (`arXiv:2402.08274v1`)
under standard Lean axioms:

1. **Orthogonal representations and minimum orthogonal dimension $\xi_{\mathbb{F}}(G)$**:
   `IsOrthogonalRep`, `orthoDim`, `orthoDim_le_card`, `exists_isOrthogonalRep_orthoDim`,
   `one_le_orthoDim_of_nonempty`, `SimpleGraph.Iso.orthoDim_eq`, and the canonical
   $d$-dimensional orthogonal representation of `nonOrthogonalityGraph` and
   `finNonOrthogonalityGraph`.
2. **Clique cover lower bound and $K_{k,k}$-freeness**:
   `card_le_cliqueCoverNumber_toNat_mul_of_cliqueFree` and
   `div_le_cliqueCoverNumber_toNat_of_cliqueFree` for `G.cliqueCoverNumber.toNat` (from
   `PaperLib.Combinatorics.SimpleGraph.CliqueCover`), together with
   `not_isContained_completeBipartiteGraph_nonOrthogonalityGraph` and
   `not_isContained_completeBipartiteGraph_finNonOrthogonalityGraph` for
   `¬ (completeBipartiteGraph (Fin k) (Fin k) ⊑ G)`.
3. **Theorem 4.8 and Theorem 4.9**:
   `exists_bicliqueFree_orthoDim_le_of_bipartiteBound` and `exists_bicliqueFree_orthoDim_le`
   producing infinitely many $K_{k,k}$-free graphs $G$ on $n \ge 2$ vertices with
   $\xi_{\mathbb{F}}(G) \le n^{c \log_2 k / k^{1/(p-1)}}$, and
   `exists_cliqueCoverNumber_div_orthoDim_ge_of_bound` and
   `exists_cliqueCoverNumber_div_orthoDim_ge` producing infinitely many graphs $G$ on $n \ge 2$
   vertices with $\overline{\chi}(G) / \xi_{\mathbb{F}}(G) \ge c \cdot n / (\log_2 n)^p$.
4. **Remark 4.10**:
   `card_le_of_isIndepSet_of_isOrthogonalRep`, `card_le_orthoDim_of_isIndepSet`,
   `indepNum_le_orthoDim` ($\alpha(G) \le \xi_{\mathbb{F}}(G)$),
   `exists_const_cliqueCoverNumber_div_orthoDim_le` (universal $O(n / (\log_2 n)^2)$ upper bound),
   and `exists_consts_char_two_cliqueCoverNumber_div_orthoDim_tight` (tightness for $p = 2$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_08274

open scoped SimpleGraph

/-! ### 1. Orthogonal Representations and Minimum Dimension $\xi_{\mathbb{F}}(G)$ -/

section OrthogonalRep

/-- A `d`-dimensional orthogonal representation of a simple graph `G : SimpleGraph V` over a
semiring `F` is an assignment `u : V → Fin d → F` of a non-self-orthogonal vector to each vertex
such that `u x ⬝ᵥ u y = 0` whenever `x` and `y` are distinct non-adjacent vertices of `G`. -/
def IsOrthogonalRep {V : Type*} {d : ℕ} {F : Type*} [Semiring F]
    (G : SimpleGraph V) (u : V → Fin d → F) : Prop :=
  (∀ x : V, IsNonSelfOrthogonalVec (u x)) ∧
    ∀ x y : V, x ≠ y → ¬ G.Adj x y → u x ⬝ᵥ u y = 0

/-- Definitional unfolding of `IsOrthogonalRep`. -/
lemma isOrthogonalRep_def {V : Type*} {d : ℕ} {F : Type*} [Semiring F]
    (G : SimpleGraph V) (u : V → Fin d → F) :
    IsOrthogonalRep G u =
      ((∀ x : V, IsNonSelfOrthogonalVec (u x)) ∧
        ∀ x y : V, x ≠ y → ¬ G.Adj x y → u x ⬝ᵥ u y = 0) := by rfl

/-- Characterization of `IsOrthogonalRep`. -/
@[simp, grind =]
lemma isOrthogonalRep_iff {V : Type*} {d : ℕ} {F : Type*} [Semiring F]
    (G : SimpleGraph V) (u : V → Fin d → F) :
    IsOrthogonalRep G u ↔
      (∀ x : V, IsNonSelfOrthogonalVec (u x)) ∧
        ∀ x y : V, x ≠ y → ¬ G.Adj x y → u x ⬝ᵥ u y = 0 := by rfl

/-- The minimum dimension `ξ_F(G)` (`orthoDim F G`) of an orthogonal representation of a simple
graph `G : SimpleGraph V` over `F`. -/
noncomputable def orthoDim (F : Type*) [Semiring F] {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {d : ℕ | ∃ u : V → Fin d → F, IsOrthogonalRep G u}

/-- Definitional unfolding of `orthoDim`. -/
lemma orthoDim_def (F : Type*) [Semiring F] {V : Type*} (G : SimpleGraph V) :
    orthoDim F G = sInf {d : ℕ | ∃ u : V → Fin d → F, IsOrthogonalRep G u} := by rfl

/-- Any `d`-dimensional orthogonal representation of `G` over `F` witnesses `orthoDim F G ≤ d`. -/
theorem orthoDim_le_of_isOrthogonalRep {V : Type*} {d : ℕ} {F : Type*} [Semiring F]
    {G : SimpleGraph V} {u : V → Fin d → F} (hu : IsOrthogonalRep G u) :
    orthoDim F G ≤ d :=
  Nat.sInf_le ⟨u, hu⟩

/-- Over any nontrivial semiring `F`, every simple graph `G` on a `Fintype` vertex type `V` admits
a standard-basis orthogonal representation of dimension `Fintype.card V`. -/
theorem exists_isOrthogonalRep_card (F : Type*) [Semiring F] [Nontrivial F]
    {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ u : V → Fin (Fintype.card V) → F, IsOrthogonalRep G u := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let u : V → Fin (Fintype.card V) → F := fun x i ↦ if i = e x then 1 else 0
  refine ⟨u, fun x ↦ (isNonSelfOrthogonalVec_iff _).mpr ?_, fun x y hxy _ ↦ ?_⟩
  · have hdot : u x ⬝ᵥ u x = 1 := by
      simp only [dotProduct, u]
      rw [Finset.sum_eq_single (e x)]
      · simp
      · intro i _ hne; simp [hne]
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
    exact hdot ▸ one_ne_zero
  · simp only [dotProduct, u]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hix : i = e x <;> simp [hix, e.injective.ne hxy]

/-- For any finite graph `G : SimpleGraph V` and nontrivial semiring `F`,
`orthoDim F G ≤ Fintype.card V`. -/
theorem orthoDim_le_card (F : Type*) [Semiring F] [Nontrivial F]
    {V : Type*} [Fintype V] (G : SimpleGraph V) :
    orthoDim F G ≤ Fintype.card V :=
  let ⟨_, hu⟩ := exists_isOrthogonalRep_card F G
  orthoDim_le_of_isOrthogonalRep hu

/-- Every finite graph `G : SimpleGraph V` over a nontrivial semiring `F` admits an orthogonal
representation of minimum dimension `orthoDim F G`. -/
theorem exists_isOrthogonalRep_orthoDim (F : Type*) [Semiring F] [Nontrivial F]
    {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ u : V → Fin (orthoDim F G) → F, IsOrthogonalRep G u := by
  cases nonempty_fintype V
  exact Nat.sInf_mem (s := {d : ℕ | ∃ u : V → Fin d → F, IsOrthogonalRep G u})
    ⟨Fintype.card V, exists_isOrthogonalRep_card F G⟩

/-- For any nonempty finite graph `G : SimpleGraph V` over a nontrivial semiring `F`,
`1 ≤ orthoDim F G`. -/
theorem one_le_orthoDim_of_nonempty (F : Type*) [Semiring F] [Nontrivial F]
    {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ orthoDim F G := by
  obtain ⟨u, hu⟩ := exists_isOrthogonalRep_orthoDim F G
  obtain ⟨x₀⟩ := ‹Nonempty V›
  by_contra hlt
  have hzero : orthoDim F G = 0 := by omega
  have hns : u x₀ ⬝ᵥ u x₀ ≠ 0 := (isNonSelfOrthogonalVec_iff (u x₀)).mp (hu.1 x₀)
  exact hns (Finset.sum_eq_zero fun i _ ↦ Fin.elim0 (Fin.cast hzero i))

/-- Transport of an orthogonal representation along a graph isomorphism `e : G ≃g G'`. -/
theorem IsOrthogonalRep.comp_iso {V W : Type*} {d : ℕ} {F : Type*} [Semiring F]
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    {u : W → Fin d → F} (hu : IsOrthogonalRep G' u) :
    IsOrthogonalRep G (u ∘ e) :=
  ⟨fun x ↦ hu.1 (e x), fun x y hxy hnotadj ↦
    hu.2 (e x) (e y) (e.injective.ne hxy) (by rwa [e.map_rel_iff])⟩

/-- Graph-isomorphic simple graphs have equal orthogonal representation dimension `orthoDim`. -/
theorem SimpleGraph.Iso.orthoDim_eq {V W : Type*} {F : Type*} [Semiring F]
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    orthoDim F G = orthoDim F G' := by
  rw [orthoDim_def, orthoDim_def]
  congr 1
  ext d
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u ∘ e.symm, hu.comp_iso e.symm⟩,
    fun ⟨u, hu⟩ ↦ ⟨u ∘ e, hu.comp_iso e⟩⟩

/-- The non-orthogonality simple graph on `Fin S.card` induced by a finite set of vectors
`S : Finset (Fin d → F)` via `S.equivFin`. -/
noncomputable def finNonOrthogonalityGraph {d : ℕ} {F : Type*} [Semiring F]
    (S : Finset (Fin d → F)) : SimpleGraph (Fin S.card) :=
  (nonOrthogonalityGraph S).comap S.equivFin.symm

/-- Definitional unfolding of `finNonOrthogonalityGraph`. -/
lemma finNonOrthogonalityGraph_def {d : ℕ} {F : Type*} [Semiring F]
    (S : Finset (Fin d → F)) :
    finNonOrthogonalityGraph S = (nonOrthogonalityGraph S).comap S.equivFin.symm := by rfl

/-- Canonical graph isomorphism between `finNonOrthogonalityGraph S` and
`nonOrthogonalityGraph S`. -/
noncomputable def finNonOrthogonalityGraphIso {d : ℕ} {F : Type*} [Semiring F]
    (S : Finset (Fin d → F)) :
    finNonOrthogonalityGraph S ≃g nonOrthogonalityGraph S where
  toEquiv := S.equivFin.symm
  map_rel_iff' := Iff.rfl

/-- Adjacency characterization in `finNonOrthogonalityGraph S` over a commutative semiring. -/
@[simp, grind =]
lemma finNonOrthogonalityGraph_adj {d : ℕ} {F : Type*} [CommSemiring F]
    (S : Finset (Fin d → F)) (i j : Fin S.card) :
    (finNonOrthogonalityGraph S).Adj i j ↔
      i ≠ j ∧ (S.equivFin.symm i).1 ⬝ᵥ (S.equivFin.symm j).1 ≠ 0 := by
  change (nonOrthogonalityGraph S).Adj (S.equivFin.symm i) (S.equivFin.symm j) ↔ _
  rw [nonOrthogonalityGraph_adj]
  simp [S.equivFin.symm.injective.ne_iff]

/-- If every vector in `S : Finset (Fin d → F)` is non-self-orthogonal, then the subtype inclusion
`Subtype.val : S → Fin d → F` is a `d`-dimensional orthogonal representation of
`nonOrthogonalityGraph S`. -/
theorem isOrthogonalRep_nonOrthogonalityGraph {d : ℕ} {F : Type*} [CommSemiring F]
    {S : Finset (Fin d → F)} (hns : ∀ x ∈ S, IsNonSelfOrthogonalVec x) :
    IsOrthogonalRep (nonOrthogonalityGraph S) (fun x : S ↦ x.1) :=
  ⟨fun x ↦ hns x.1 x.2, fun x y hxy hnotadj ↦
    by_contra fun hne ↦ hnotadj ((nonOrthogonalityGraph_adj S x y).mpr ⟨hxy, hne⟩)⟩

/-- If every vector in `S : Finset (Fin d → F)` is non-self-orthogonal, then
`orthoDim F (nonOrthogonalityGraph S) ≤ d`. -/
theorem orthoDim_nonOrthogonalityGraph_le {d : ℕ} {F : Type*} [CommSemiring F]
    {S : Finset (Fin d → F)} (hns : ∀ x ∈ S, IsNonSelfOrthogonalVec x) :
    orthoDim F (nonOrthogonalityGraph S) ≤ d :=
  orthoDim_le_of_isOrthogonalRep (isOrthogonalRep_nonOrthogonalityGraph hns)

/-- If every vector in `S : Finset (Fin d → F)` is non-self-orthogonal, then
`fun i ↦ (S.equivFin.symm i).1` is a `d`-dimensional orthogonal representation of
`finNonOrthogonalityGraph S`. -/
theorem isOrthogonalRep_finNonOrthogonalityGraph {d : ℕ} {F : Type*} [CommSemiring F]
    {S : Finset (Fin d → F)} (hns : ∀ x ∈ S, IsNonSelfOrthogonalVec x) :
    IsOrthogonalRep (finNonOrthogonalityGraph S) (fun i : Fin S.card ↦ (S.equivFin.symm i).1) :=
  (isOrthogonalRep_nonOrthogonalityGraph hns).comp_iso (finNonOrthogonalityGraphIso S)

/-- If every vector in `S : Finset (Fin d → F)` is non-self-orthogonal, then
`orthoDim F (finNonOrthogonalityGraph S) ≤ d`. -/
theorem orthoDim_finNonOrthogonalityGraph_le {d : ℕ} {F : Type*} [CommSemiring F]
    {S : Finset (Fin d → F)} (hns : ∀ x ∈ S, IsNonSelfOrthogonalVec x) :
    orthoDim F (finNonOrthogonalityGraph S) ≤ d :=
  orthoDim_le_of_isOrthogonalRep (isOrthogonalRep_finNonOrthogonalityGraph hns)

end OrthogonalRep

/-! ### 2. Clique Cover Lower Bounds and $K_{k,k}$-Freeness -/

section CliqueCoverAndBiclique

/-- Every clique `s : Finset V` in a `(k + 1)`-clique-free graph `G` has cardinality at most `k`. -/
theorem card_le_of_isClique_of_cliqueFree {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hcf : G.CliqueFree (k + 1)) {s : Finset V} (hs : G.IsClique (s : Set V)) :
    s.card ≤ k := by
  by_contra hgt
  obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq (by omega : k + 1 ≤ s.card)
  exact hcf t ⟨fun x hx y hy hxy ↦ hs (hts hx) (hts hy) hxy, htcard⟩

/-- If a finite simple graph `G : SimpleGraph V` is `(k + 1)`-clique-free, then
`Fintype.card V ≤ G.cliqueCoverNumber.toNat * k`. -/
theorem card_le_cliqueCoverNumber_toNat_mul_of_cliqueFree {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hcf : G.CliqueFree (k + 1)) :
    Fintype.card V ≤ G.cliqueCoverNumber.toNat * k := by
  classical
  obtain ⟨c⟩ :=
    (SimpleGraph.isCliqueCoverable_iff).mp G.isCliqueCoverable_toNat_cliqueCoverNumber
  let classOf : Fin G.cliqueCoverNumber.toNat → Finset V :=
    fun i ↦ Finset.univ.filter (fun v ↦ c v = i)
  have hclique : ∀ i, G.IsClique ((classOf i : Finset V) : Set V) := by
    intro i x hx y hy hxy
    have hcx : c x = i := (Finset.mem_filter.mp hx).2
    have hcy : c y = i := (Finset.mem_filter.mp hy).2
    by_contra hnadj
    exact c.valid ((SimpleGraph.compl_adj G x y).mpr ⟨hxy, hnadj⟩) (hcx.trans hcy.symm)
  have hcov : (Finset.univ : Finset V) ⊆ Finset.univ.biUnion classOf := fun v _ ↦
    Finset.mem_biUnion.mpr ⟨c v, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  calc Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
    _ ≤ (Finset.univ.biUnion classOf).card := Finset.card_le_card hcov
    _ ≤ ∑ i : Fin G.cliqueCoverNumber.toNat, (classOf i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin G.cliqueCoverNumber.toNat, k :=
        Finset.sum_le_sum fun i _ ↦ card_le_of_isClique_of_cliqueFree hcf (hclique i)
    _ = G.cliqueCoverNumber.toNat * k := by simp

/-- If a finite simple graph `G : SimpleGraph V` is `(k + 1)`-clique-free with `0 < k`, then
`(Fintype.card V : ℝ) / (k : ℝ) ≤ (G.cliqueCoverNumber.toNat : ℝ)`. -/
theorem div_le_cliqueCoverNumber_toNat_of_cliqueFree {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hk : 0 < k) (hcf : G.CliqueFree (k + 1)) :
    (Fintype.card V : ℝ) / (k : ℝ) ≤ (G.cliqueCoverNumber.toNat : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hk)]
  exact_mod_cast card_le_cliqueCoverNumber_toNat_mul_of_cliqueFree hcf

/-- Over any commutative semiring `F`, the non-orthogonality graph of a `k`-nearly orthogonal
finite set `S : Finset (Fin d → F)` is `(k + 1)`-clique-free. -/
theorem nonOrthogonalityGraph_cliqueFree_of_isNearlyOrthogonalFinset
    {d k : ℕ} {F : Type*} [CommSemiring F] {S : Finset (Fin d → F)}
    (hS : IsNearlyOrthogonalFinset k S) :
    (nonOrthogonalityGraph S).CliqueFree (k + 1) := by
  rw [isNearlyOrthogonalFinset_iff] at hS
  intro T hT
  let U : Finset (Fin d → F) := T.map (.subtype _)
  have hUsub : U ⊆ S := fun x hx ↦ let ⟨u, _, hu⟩ := Finset.mem_map.mp hx; hu ▸ u.2
  obtain ⟨x, hxU, y, hyU, hxy, hdot⟩ :=
    hS.2 U hUsub (by rw [Finset.card_map, hT.card_eq])
  obtain ⟨u, huT, rfl⟩ := Finset.mem_map.mp hxU
  obtain ⟨v, hvT, rfl⟩ := Finset.mem_map.mp hyU
  exact ((nonOrthogonalityGraph_adj S u v).mp
    (hT.isClique huT hvT (fun h ↦ hxy (congrArg Subtype.val h)))).2 hdot

/-- Over any commutative semiring `F`, `finNonOrthogonalityGraph S` is `(k + 1)`-clique-free
whenever `IsNearlyOrthogonalFinset k S`. -/
theorem finNonOrthogonalityGraph_cliqueFree_of_isNearlyOrthogonalFinset
    {d k : ℕ} {F : Type*} [CommSemiring F] {S : Finset (Fin d → F)}
    (hS : IsNearlyOrthogonalFinset k S) :
    (finNonOrthogonalityGraph S).CliqueFree (k + 1) :=
  (nonOrthogonalityGraph_cliqueFree_of_isNearlyOrthogonalFinset hS).comap
    (finNonOrthogonalityGraphIso S).isContained

/-- For any `k`-nearly orthogonal `S : Finset (Fin d → F)` over a commutative semiring `F` with
`0 < k`, `(S.card : ℝ) / (k : ℝ) ≤ ((finNonOrthogonalityGraph S).cliqueCoverNumber.toNat : ℝ)`. -/
theorem div_le_cliqueCoverNumber_finNonOrthogonalityGraph
    {d k : ℕ} {F : Type*} [CommSemiring F] {S : Finset (Fin d → F)}
    (hk : 0 < k) (hS : IsNearlyOrthogonalFinset k S) :
    (S.card : ℝ) / (k : ℝ) ≤ ((finNonOrthogonalityGraph S).cliqueCoverNumber.toNat : ℝ) := by
  have h := div_le_cliqueCoverNumber_toNat_of_cliqueFree hk
    (finNonOrthogonalityGraph_cliqueFree_of_isNearlyOrthogonalFinset hS)
  simpa using h

/-- If `S : Finset (Fin d → F)` is a bipartite `k`-nearly orthogonal set over a commutative
semiring `F`, then `nonOrthogonalityGraph S` contains no `K_{k, k}` subgraph. -/
theorem not_isContained_completeBipartiteGraph_nonOrthogonalityGraph
    {d k : ℕ} {F : Type*} [CommSemiring F] {S : Finset (Fin d → F)}
    (hS : IsBipartiteNearlyOrthogonalFinset k S) :
    ¬ (completeBipartiteGraph (Fin k) (Fin k) ⊑ nonOrthogonalityGraph S) := by
  rw [isBipartiteNearlyOrthogonalFinset_iff] at hS
  rw [SimpleGraph.completeBipartiteGraph_isContained_iff]
  rintro ⟨left, right, hleft, hright, hcomp⟩
  let G₁ : Finset (Fin d → F) := left.map (.subtype _)
  let G₂ : Finset (Fin d → F) := right.map (.subtype _)
  have hG₁sub : G₁ ⊆ S := fun x hx ↦ let ⟨u, _, hu⟩ := Finset.mem_map.mp hx; hu ▸ u.2
  have hG₂sub : G₂ ⊆ S := fun x hx ↦ let ⟨u, _, hu⟩ := Finset.mem_map.mp hx; hu ▸ u.2
  obtain ⟨v₁, hv₁, v₂, hv₂, hdot⟩ := hS.2 G₁ G₂ hG₁sub hG₂sub
    (by simpa [G₁] using hleft) (by simpa [G₂] using hright)
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hv₁
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hv₂
  exact ((nonOrthogonalityGraph_adj S x y).mp (hcomp hx hy)).2 hdot

/-- If `S : Finset (Fin d → F)` is a bipartite `k`-nearly orthogonal set over a commutative
semiring `F`, then `finNonOrthogonalityGraph S` contains no `K_{k, k}` subgraph. -/
theorem not_isContained_completeBipartiteGraph_finNonOrthogonalityGraph
    {d k : ℕ} {F : Type*} [CommSemiring F] {S : Finset (Fin d → F)}
    (hS : IsBipartiteNearlyOrthogonalFinset k S) :
    ¬ (completeBipartiteGraph (Fin k) (Fin k) ⊑ finNonOrthogonalityGraph S) :=
  fun h ↦ not_isContained_completeBipartiteGraph_nonOrthogonalityGraph hS
    (h.trans (finNonOrthogonalityGraphIso S).isContained)

end CliqueCoverAndBiclique

/-! ### 3. Theorem 4.8, Theorem 4.9, and Remark 4.10 -/

section MainTheorems

private lemma le_rpow_of_rpow_le {x y a b : ℝ} (hx : 0 ≤ x) (hb : 0 < b) (hab : a * b = 1)
    (h : x ^ a ≤ y) : x ≤ y ^ b := by
  calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
    _ = x ^ (a * b) := by rw [hab]
    _ = (x ^ a) ^ b := Real.rpow_mul hx a b
    _ ≤ y ^ b := Real.rpow_le_rpow (Real.rpow_nonneg hx a) h hb.le

/-- **Theorem 4.8 — Reduction from Bipartite Nearly Orthogonal Sets to
$K_{k,k}$-Free Orthogonal Representations**:
Given a prime `p`, a constant `δ > 0`, a commutative semiring `F`, and an integer `k ≥ 2` such that
for every integer `d ≥ k ^ (1 / (p - 1))` there exists a bipartite `k`-nearly orthogonal set
`S : Finset (Fin d → F)` of cardinality at least `d ^ (δ * k ^ (1 / (p - 1)) / log₂ k)`, the
constant `c = 1 / δ > 0` satisfies: there are infinitely many `n ≥ 2` admitting a `K_{k, k}`-free
graph `G : SimpleGraph (Fin n)` with
`(orthoDim F G : ℝ) ≤ (n : ℝ) ^ (c * Real.logb 2 (k : ℝ) / (k : ℝ) ^ (1 / (p - 1 : ℝ)))`. -/
theorem exists_bicliqueFree_orthoDim_le_of_bipartiteBound
    (p : ℕ) {F : Type*} [CommSemiring F]
    {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : 2 ≤ k)
    (hbip : ∀ d : ℕ, (k : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) ≤ (d : ℝ) →
      ∃ S : Finset (Fin d → F),
        IsBipartiteNearlyOrthogonalFinset k S ∧
        (d : ℝ) ^ (δ * (k : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) / Real.logb 2 (k : ℝ)) ≤
          (S.card : ℝ)) :
    let c : ℝ := 1 / δ
    0 < c ∧
      Set.Infinite {n : ℕ | 2 ≤ n ∧
        ∃ G : SimpleGraph (Fin n),
          ¬ (completeBipartiteGraph (Fin k) (Fin k) ⊑ G) ∧
          (orthoDim F G : ℝ) ≤
            (n : ℝ) ^ (c * Real.logb 2 (k : ℝ) /
              (k : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1)))} := by
  intro c
  have hc_pos : 0 < c := one_div_pos.mpr hδ
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hlogk_pos : 0 < Real.logb 2 (k : ℝ) := Real.logb_pos (by norm_num) hk_gt1
  have hrpow_pos : 0 < (k : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) :=
    Real.rpow_pos_of_pos (zero_lt_one.trans hk_gt1) _
  set E : ℝ := δ * (k : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) / Real.logb 2 (k : ℝ)
  set Einv : ℝ := c * Real.logb 2 (k : ℝ) / (k : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1))
  have hEEinv : E * Einv = 1 := by
    dsimp only [E, Einv, c]
    field_simp [hlogk_pos.ne', hrpow_pos.ne', hδ.ne']
  have hex : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧
      ∃ G : SimpleGraph (Fin n),
        ¬ (completeBipartiteGraph (Fin k) (Fin k) ⊑ G) ∧
        (orthoDim F G : ℝ) ≤ (n : ℝ) ^ Einv := by
    intro N
    let m : ℕ := max N 2
    let d₀ : ℕ := Nat.ceil ((k : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1)))
    let d : ℕ := max 1 (max d₀ (Nat.ceil ((m : ℝ) ^ Einv)))
    have hd_ge_k : (k : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) ≤ (d : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left d₀ _).trans (le_max_right 1 _)))
    have hd_ge_m : (m : ℝ) ^ Einv ≤ (d : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right d₀ _).trans (le_max_right 1 _)))
    obtain ⟨S, hS_bip, hS_card⟩ := hbip d hd_ge_k
    have hm_le_dE : (m : ℝ) ≤ (d : ℝ) ^ E :=
      le_rpow_of_rpow_le (Nat.cast_nonneg m) (by positivity) (mul_comm Einv E ▸ hEEinv) hd_ge_m
    have hm_le_S : m ≤ S.card := by exact_mod_cast hm_le_dE.trans hS_card
    refine ⟨S.card, (le_max_left N 2).trans hm_le_S, (le_max_right N 2).trans hm_le_S,
      finNonOrthogonalityGraph S,
      not_isContained_completeBipartiteGraph_finNonOrthogonalityGraph hS_bip, ?_⟩
    have hortho_le : (orthoDim F (finNonOrthogonalityGraph S) : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast orthoDim_finNonOrthogonalityGraph_le
        ((isBipartiteNearlyOrthogonalFinset_iff k S).mp hS_bip).1
    exact hortho_le.trans
      (le_rpow_of_rpow_le (Nat.cast_nonneg d) (by positivity) hEEinv hS_card)
  exact ⟨hc_pos, Set.infinite_iff_exists_gt.mpr fun a ↦
    let ⟨n, _, h2n, G, hG⟩ := hex (a + 1); ⟨n, ⟨h2n, G, hG⟩, by omega⟩⟩

/-- **Theorem 4.8**: For every prime `p`, there exists a constant `c > 0`
such that for every field `F` of characteristic `p` and every integer `k ≥ 2`, there are
infinitely many integers `n ≥ 2` admitting a `K_{k, k}`-free graph `G : SimpleGraph (Fin n)` with
`orthoDim F G ≤ n ^ (c * log₂ k / k ^ (1 / (p - 1)))`. -/
theorem exists_bicliqueFree_orthoDim_le (p : ℕ) [Fact p.Prime] :
    ∃ c : ℝ, 0 < c ∧
      ∀ (F : Type*) [Field F] [CharP F p] (k : ℕ), 2 ≤ k →
        Set.Infinite {n : ℕ | 2 ≤ n ∧
          ∃ G : SimpleGraph (Fin n),
            ¬ (completeBipartiteGraph (Fin k) (Fin k) ⊑ G) ∧
            (orthoDim F G : ℝ) ≤
              (n : ℝ) ^ (c * Real.logb 2 (k : ℝ) /
                (k : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1)))} := by
  obtain ⟨δ, hδ, hthm⟩ := exists_bipartiteNearlyOrthogonalFinset_card_ge p
  refine ⟨1 / δ, one_div_pos.mpr hδ, fun F _ _ k hk ↦ ?_⟩
  exact (exists_bicliqueFree_orthoDim_le_of_bipartiteBound p hδ hk
    (fun d hd ↦ hthm F k d hk hd)).2

/-- **Theorem 4.9 — Reduction from Nearly Orthogonal Sets to Large
$\overline{\chi}(G) / \xi_{\mathbb{F}}(G)$ Ratio**:
Given a prime `p`, a constant `δ > 0`, and a nontrivial commutative semiring `F` such that for
every integer `k ≥ 2` and `d ≥ k ^ (1 / (p - 1))` there exists a `k`-nearly orthogonal set
`S : Finset (Fin d → F)` of cardinality at least `d ^ (δ * k ^ (1 / (p - 1)) / log₂ k)`, the
constant `c = (δ / (p - 1)) ^ p > 0` satisfies: there are infinitely many integers `n ≥ 2`
admitting a graph `G : SimpleGraph (Fin n)` such that
`c * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ p ≤ (G.cliqueCoverNumber.toNat : ℝ) / (orthoDim F G : ℝ)`. -/
theorem exists_cliqueCoverNumber_div_orthoDim_ge_of_bound
    (p : ℕ) [Fact p.Prime] {F : Type*} [CommSemiring F] [Nontrivial F]
    {δ : ℝ} (hδ : 0 < δ)
    (hnearly : ∀ k : ℕ, 2 ≤ k → ∀ d : ℕ, (k : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) ≤ (d : ℝ) →
      ∃ S : Finset (Fin d → F),
        IsNearlyOrthogonalFinset k S ∧
        (d : ℝ) ^ (δ * (k : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) / Real.logb 2 (k : ℝ)) ≤
          (S.card : ℝ)) :
    let c : ℝ := (δ / ((p : ℝ) - 1)) ^ p
    0 < c ∧
      Set.Infinite {n : ℕ | 2 ≤ n ∧
        ∃ G : SimpleGraph (Fin n),
          c * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ p ≤
            (G.cliqueCoverNumber.toNat : ℝ) / (orthoDim F G : ℝ)} := by
  intro c
  have hp : p.Prime := Fact.out
  have hp1_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  have hα_pos : 0 < δ / ((p : ℝ) - 1) := div_pos hδ hp1_pos
  have hc_pos : 0 < c := pow_pos hα_pos p
  have hex : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧
      ∃ G : SimpleGraph (Fin n),
        c * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ p ≤
          (G.cliqueCoverNumber.toNat : ℝ) / (orthoDim F G : ℝ) := by
    intro N
    let m : ℕ := max N 2
    let d : ℕ := max 2 (Nat.ceil ((m : ℝ) / (δ / ((p : ℝ) - 1))))
    have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
    have hd_pos : (0 : ℝ) < (d : ℝ) := zero_lt_one.trans hd_gt1
    have hm_le_αd : (m : ℝ) ≤ (δ / ((p : ℝ) - 1)) * (d : ℝ) :=
      ((div_le_iff₀ hα_pos).mp ((Nat.le_ceil _).trans
        (Nat.cast_le.mpr (le_max_right 2 _)))).trans_eq (mul_comm _ _)
    let k : ℕ := d ^ (p - 1)
    have hk2 : 2 ≤ k :=
      (le_max_left 2 _).trans (Nat.le_self_pow (Nat.sub_ne_zero_of_lt hp.one_lt) d)
    have hk_pos : 0 < k := by omega
    have hkR_eq : (k : ℝ) = (d : ℝ) ^ ((p : ℝ) - 1) := by
      dsimp only [k]; rw [← hp1_cast, Real.rpow_natCast, Nat.cast_pow]
    have hkrpow_eq : (k : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) = (d : ℝ) := by
      rw [hkR_eq, ← Real.rpow_mul hd_pos.le, mul_one_div_cancel hp1_pos.ne', Real.rpow_one]
    obtain ⟨S, hS_nearly, hS_card⟩ := hnearly k hk2 d hkrpow_eq.le
    have hlogd_pos : 0 < Real.logb 2 (d : ℝ) := Real.logb_pos (by norm_num) hd_gt1
    have hlogk_eq : Real.logb 2 (k : ℝ) = ((p : ℝ) - 1) * Real.logb 2 (d : ℝ) :=
      hkR_eq ▸ Real.logb_rpow_eq_mul_logb_of_pos hd_pos
    have hexp_eq :
        δ * (k : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) / Real.logb 2 (k : ℝ) =
          (δ / ((p : ℝ) - 1)) * (d : ℝ) / Real.logb 2 (d : ℝ) := by
      rw [hkrpow_eq, hlogk_eq, div_mul_eq_div_div, mul_div_right_comm]
    have hdrpow_eq :
        (d : ℝ) ^ (δ * (k : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) / Real.logb 2 (k : ℝ)) =
          (2 : ℝ) ^ ((δ / ((p : ℝ) - 1)) * (d : ℝ)) := by
      have hd_base : (d : ℝ) = (2 : ℝ) ^ (Real.logb 2 (d : ℝ)) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hd_pos).symm
      rw [hexp_eq]
      conv_lhs => arg 1; rw [hd_base]
      rw [← Real.rpow_mul (by norm_num), mul_div_cancel₀ _ hlogd_pos.ne']
    have h2pow_le_n : (2 : ℝ) ^ ((δ / ((p : ℝ) - 1)) * (d : ℝ)) ≤ (S.card : ℝ) :=
      hdrpow_eq ▸ hS_card
    have hm_le_n : m ≤ S.card := by
      refine Nat.cast_le.mp (le_trans ?_ h2pow_le_n)
      calc (m : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self.le
        _ = (2 : ℝ) ^ (m : ℝ) := by rw [Real.rpow_natCast]; norm_num
        _ ≤ (2 : ℝ) ^ ((δ / ((p : ℝ) - 1)) * (d : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hm_le_αd
    have hαd_le_logn : (δ / ((p : ℝ) - 1)) * (d : ℝ) ≤ Real.logb 2 (S.card : ℝ) :=
      (Real.logb_rpow (by norm_num) (by norm_num)).symm.trans_le
        (Real.logb_le_logb_of_le (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _) h2pow_le_n)
    have hckd_le_lognp : c * ((k : ℝ) * (d : ℝ)) ≤ (Real.logb 2 (S.card : ℝ)) ^ p := by
      have hkd_eq_dp : (k : ℝ) * (d : ℝ) = (d : ℝ) ^ p := by
        have hnat : k * d = d ^ p := by
          dsimp only [k]; rw [← pow_succ, Nat.sub_add_cancel hp.one_lt.le]
        exact_mod_cast hnat
      rw [hkd_eq_dp, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hαd_le_logn p
    refine ⟨S.card, (le_max_left N 2).trans hm_le_n, (le_max_right N 2).trans hm_le_n,
      finNonOrthogonalityGraph S, ?_⟩
    let G := finNonOrthogonalityGraph S
    have : Nonempty (Fin S.card) := ⟨⟨0, by omega⟩⟩
    have hortho_pos : (0 : ℝ) < (orthoDim F G : ℝ) := by
      exact_mod_cast one_le_orthoDim_of_nonempty F G
    have hortho_le : (orthoDim F G : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast orthoDim_finNonOrthogonalityGraph_le
        ((isNearlyOrthogonalFinset_iff k S).mp hS_nearly).1
    have hclique_ge : (S.card : ℝ) / (k : ℝ) ≤ (G.cliqueCoverNumber.toNat : ℝ) :=
      div_le_cliqueCoverNumber_finNonOrthogonalityGraph hk_pos hS_nearly
    calc c * (S.card : ℝ) / (Real.logb 2 (S.card : ℝ)) ^ p
        ≤ c * (S.card : ℝ) / (c * ((k : ℝ) * (d : ℝ))) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hc_pos (by positivity)) hckd_le_lognp
      _ = (S.card : ℝ) / ((k : ℝ) * (d : ℝ)) :=
          mul_div_mul_left (S.card : ℝ) ((k : ℝ) * (d : ℝ)) hc_pos.ne'
      _ = ((S.card : ℝ) / (k : ℝ)) / (d : ℝ) := (div_div _ _ _).symm
      _ ≤ (G.cliqueCoverNumber.toNat : ℝ) / (d : ℝ) :=
          div_le_div_of_nonneg_right hclique_ge hd_pos.le
      _ ≤ (G.cliqueCoverNumber.toNat : ℝ) / (orthoDim F G : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hortho_pos hortho_le
  exact ⟨hc_pos, Set.infinite_iff_exists_gt.mpr fun a ↦
    let ⟨n, _, h2n, G, hG⟩ := hex (a + 1); ⟨n, ⟨h2n, G, hG⟩, by omega⟩⟩

/-- **Theorem 4.9**: For every prime `p`, there exists a constant `c > 0`
such that for every field `F` of characteristic `p`, there are infinitely many integers `n ≥ 2`
admitting a graph `G : SimpleGraph (Fin n)` with
`c * n / (log₂ n) ^ p ≤ G.cliqueCoverNumber.toNat / orthoDim F G`. -/
theorem exists_cliqueCoverNumber_div_orthoDim_ge (p : ℕ) [Fact p.Prime] :
    ∃ c : ℝ, 0 < c ∧
      ∀ (F : Type*) [Field F] [CharP F p],
        Set.Infinite {n : ℕ | 2 ≤ n ∧
          ∃ G : SimpleGraph (Fin n),
            c * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ p ≤
              (G.cliqueCoverNumber.toNat : ℝ) / (orthoDim F G : ℝ)} := by
  obtain ⟨δ, hδ, hthm⟩ := exists_nearlyOrthogonalFinset_card_ge_of_charP p
  have hp : p.Prime := Fact.out
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  refine ⟨(δ / ((p : ℝ) - 1)) ^ p, pow_pos (div_pos hδ hp1_pos) p, fun F _ _ ↦ ?_⟩
  exact (exists_cliqueCoverNumber_div_orthoDim_ge_of_bound p (F := F) hδ
    (fun k hk d hd ↦ hthm F k d hk hd)).2

/-- In any `d`-dimensional orthogonal representation `u : V → Fin d → F` of `G` over a field `F`,
every independent set `S : Finset V` of `G` has cardinality at most `d`. -/
theorem card_le_of_isIndepSet_of_isOrthogonalRep {V : Type*} {d : ℕ} {F : Type*} [Field F]
    {G : SimpleGraph V} {u : V → Fin d → F} (hu : IsOrthogonalRep G u)
    {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    S.card ≤ d := by
  classical
  have hinj : Set.InjOn u (S : Set V) := by
    intro x hx y hy hxy
    by_contra hne
    have hdot : u x ⬝ᵥ u y = 0 := hu.2 x y hne (hS hx hy hne)
    rw [← hxy] at hdot
    exact (isNonSelfOrthogonalVec_iff (u x)).mp (hu.1 x) hdot
  rw [← Finset.card_image_of_injOn hinj]
  refine card_le_of_pairwise_orthogonal_nonSelfOrthogonal ?_ ?_
  · intro v hv; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv; exact hu.1 x
  · intro v₁ hv₁ v₂ hv₂ hvne
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv₁
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv₂
    exact hu.2 x y (fun h ↦ hvne (congrArg u h)) (hS hx hy (fun h ↦ hvne (congrArg u h)))

/-- For any finite simple graph `G : SimpleGraph V`, any field `F`, and any independent set
`S : Finset V` of `G`, `S.card ≤ orthoDim F G`. -/
theorem card_le_orthoDim_of_isIndepSet (F : Type*) [Field F] {V : Type*} [Finite V]
    {G : SimpleGraph V} {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    S.card ≤ orthoDim F G :=
  let ⟨_, hu⟩ := exists_isOrthogonalRep_orthoDim F G
  card_le_of_isIndepSet_of_isOrthogonalRep hu hS

/-- **Remark 4.10, Part 1**: For every field `F` and every finite simple
graph `G : SimpleGraph V`, the independence number `G.indepNum` is at most `orthoDim F G`. -/
theorem indepNum_le_orthoDim (F : Type*) [Field F] {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    G.indepNum ≤ orthoDim F G :=
  let ⟨_, hS⟩ := G.exists_isNIndepSet_indepNum
  hS.card_eq ▸ card_le_orthoDim_of_isIndepSet F hS.isIndepSet

/-- **Remark 4.10, Part 2**: There exists an absolute constant `C > 0`
such that for every field `F`, every `n ≥ 2`, and every `G : SimpleGraph (Fin n)`,
`G.cliqueCoverNumber.toNat / orthoDim F G ≤ C * n / (log₂ n)²`. -/
theorem exists_const_cliqueCoverNumber_div_orthoDim_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type*) [Field F] (n : ℕ), 2 ≤ n → ∀ G : SimpleGraph (Fin n),
        (G.cliqueCoverNumber.toNat : ℝ) / (orthoDim F G : ℝ) ≤
          C * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2 := by
  obtain ⟨C, hC, hErdos⟩ := exists_const_cliqueCoverNumber_div_indepNum_le
  refine ⟨C, hC, fun F _ n hn G ↦ ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (by exact_mod_cast one_le_indepNum_of_nonempty G)
    (by exact_mod_cast indepNum_le_orthoDim F G)).trans (hErdos n hn G)

/-- **Remark 4.10, Part 3**: Tightness for characteristic `2`: there exist
constants `0 < c₁ ≤ c₂` such that `G.cliqueCoverNumber.toNat / orthoDim F G ≤ c₂ * n / (log₂ n)²`
holds universally for all fields `F` and `n ≥ 2`, while for every field `F` of characteristic `2`
there are infinitely many `n ≥ 2` admitting `G : SimpleGraph (Fin n)` with
`c₁ * n / (log₂ n)² ≤ G.cliqueCoverNumber.toNat / orthoDim F G`. -/
theorem exists_consts_char_two_cliqueCoverNumber_div_orthoDim_tight :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      (∀ (F : Type*) [Field F] (n : ℕ), 2 ≤ n → ∀ G : SimpleGraph (Fin n),
        (G.cliqueCoverNumber.toNat : ℝ) / (orthoDim F G : ℝ) ≤
          c₂ * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2) ∧
      (∀ (F : Type*) [Field F] [CharP F 2],
        Set.Infinite {n : ℕ | 2 ≤ n ∧
          ∃ G : SimpleGraph (Fin n),
            c₁ * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2 ≤
              (G.cliqueCoverNumber.toNat : ℝ) / (orthoDim F G : ℝ)}) := by
  obtain ⟨c₁, hc₁, hlower⟩ := exists_cliqueCoverNumber_div_orthoDim_ge 2
  obtain ⟨C, _, hupper⟩ := exists_const_cliqueCoverNumber_div_orthoDim_le
  refine ⟨c₁, max C c₁, hc₁, le_max_right C c₁, fun F _ n hn G ↦ (hupper F n hn G).trans
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C c₁) (Nat.cast_nonneg n)) (sq_nonneg _)),
    by simpa using hlower⟩

end MainTheorems

end Papers.arxiv_2402_08274
