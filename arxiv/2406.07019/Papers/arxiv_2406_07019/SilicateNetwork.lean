module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Prabhu, T. Jenifer Janany, "Edge Metric
   Dimension of Silicate Networks", arXiv:2406.07019 (v1), https://arxiv.org/abs/2406.07019.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.FaultTolerantMetric
public import PaperLib.Combinatorics.SimpleGraph.OnePointUnion.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases

/-!
# Silicate Networks, Tetrahedra, and Twin Tetrahedra

Formalizes the silicate tetrahedron (`SiO_4` as `K_4`), the edge-to-tetrahedron network
construction `edgeTetrahedronNetwork`, degree and cardinality formulas, tetrahedron and
twin-tetrahedron isomorphisms, and the structural predicates (`IsCubicVertex`, `cubicSet`,
`IsTetrahedron`, `IsTwinTetrahedron`, `IsTypeITetrahedron`, `IsTypeIITetrahedron`) from
Prabhu--Janany (`arXiv:2406.07019v1`).

## Main declarations

* `silicateTetrahedron`: the silicate tetrahedron $K_4$ (`⊤ : SimpleGraph (Fin 4)`), with
  `card_silicateTetrahedron_edgeSet` (`= 6`) and `edgeMetricDim_silicateTetrahedron` (`= 3`).
* `EdgeTetrahedronVertex`, `edgeTetrahedronNetwork`: replacing each edge of a base graph `H` by
  a tetrahedron $K_4$, with vertex/edge count formulas, connectedness, degree formulas, induced
  tetrahedron isomorphisms, and `onePointUnionPair` twin-tetrahedron isomorphism.
* `IsCubicVertex`, `cubicSet`, `IsTetrahedron`, `IsTwinTetrahedron`, `IsTypeITetrahedron`,
  `IsTypeIITetrahedron`: Section 3 structural predicates and their characterizations on
  `edgeTetrahedronNetwork H`.

## Source correspondence

* `silicate_arxiv.tex` (`arXiv:2406.07019v1`):
  * Section 2 (label `silicate`): `silicateTetrahedron`, `edgeTetrahedronNetwork`.
  * Section 3 (labels `tt`, `k4`): `IsCubicVertex`, `cubicSet`, `IsTetrahedron`,
    `IsTwinTetrahedron`, `IsTypeITetrahedron`, `IsTypeIITetrahedron`.
-/

namespace Papers.arxiv_2406_07019

open SimpleGraph

/-! ### 1. The Silicate Tetrahedron $K_4$ -/

public section

/-- The silicate tetrahedron `SiO_4`, modeled as the complete graph $K_4$ on `Fin 4`. -/
def silicateTetrahedron : SimpleGraph (Fin 4) := ⊤

theorem silicateTetrahedron_def : silicateTetrahedron = (⊤ : SimpleGraph (Fin 4)) := by rfl

@[simp, grind =] theorem silicateTetrahedron_adj (u v : Fin 4) :
    silicateTetrahedron.Adj u v ↔ u ≠ v := by
  rw [silicateTetrahedron_def]; exact Iff.rfl

/-- Explicit `DecidableRel` instance for `silicateTetrahedron.Adj`. -/
instance instDecidableRelSilicateTetrahedronAdj : DecidableRel silicateTetrahedron.Adj :=
  fun u v ↦ decidable_of_iff' (u ≠ v) (silicateTetrahedron_adj u v)

/-- The silicate tetrahedron is connected. -/
theorem silicateTetrahedron_connected : silicateTetrahedron.Connected := by
  rw [silicateTetrahedron_def]
  exact connected_top

/-- The silicate tetrahedron has `6` edges. -/
theorem card_silicateTetrahedron_edgeSet : Fintype.card silicateTetrahedron.edgeSet = 6 := by
  classical
  have hE : Fintype.card silicateTetrahedron.edgeSet = silicateTetrahedron.edgeFinset.card := by
    rw [edgeFinset, Set.toFinset_card]
  have hdeg : ∀ v : Fin 4, silicateTetrahedron.degree v = 3 := fun v ↦ by
    have eN : silicateTetrahedron.neighborSet v ≃ (Finset.univ.erase v : Finset (Fin 4)) :=
      { toFun := fun ⟨w, hw⟩ ↦ ⟨w, Finset.mem_erase.mpr
          ⟨((silicateTetrahedron_adj v w).mp hw).symm, Finset.mem_univ w⟩⟩
        invFun := fun ⟨w, hw⟩ ↦ ⟨w, (silicateTetrahedron_adj v w).mpr
          (Finset.mem_erase.mp hw).1.symm⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [← card_neighborSet_eq_degree, Fintype.card_congr eN, Fintype.card_coe,
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  have h2 : 2 * Fintype.card silicateTetrahedron.edgeSet = 12 := by
    rw [hE, ← sum_degrees_eq_twice_card_edges]
    simp [hdeg]
  omega

private lemma exists_mem_notMem_pair_of_card_le_two {S : Finset (Fin 4)} (hcard : S.card ≤ 2) :
    ∃ v₀ p q : Fin 4, p ≠ q ∧ v₀ ≠ p ∧ v₀ ≠ q ∧ p ∉ S ∧ q ∉ S := by
  have hc : (Finset.univ \ S).card ≥ 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ S).card)
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hp hq
  have hex : (Finset.univ \ {p, q} : Finset (Fin 4)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, Finset.card_pair hpq]
    omega
  obtain ⟨v₀, hv₀⟩ := hex
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    not_or, true_and] at hv₀
  exact ⟨v₀, p, q, hpq, hv₀.1, hv₀.2, hp, hq⟩

private lemma silicateTetrahedron_edist (u v : Fin 4) :
    silicateTetrahedron.edist u v = if u = v then 0 else 1 := by
  by_cases huv : u = v
  · simp [huv]
  · simp [huv, edist_eq_one_iff_adj.mpr ((silicateTetrahedron_adj u v).mpr huv)]

/-- The edge metric dimension of the silicate tetrahedron $K_4$ is `3`. -/
theorem edgeMetricDim_silicateTetrahedron : silicateTetrahedron.edgeMetricDim = 3 := by
  apply le_antisymm
  · have hgen : silicateTetrahedron.IsEdgeMetricGenerator
        (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
      intro e₁ e₂ hne
      by_contra hnot; push Not at hnot
      have hmem : ∀ u : Fin 4, u ∈ ({0, 1, 2} : Set (Fin 4)) → (u ∈ e₁.1 ↔ u ∈ e₂.1) := by
        intro u hu
        have hEq := hnot u (by simpa using hu)
        rw [← silicateTetrahedron.edgeEDist_eq_zero_iff (v := u) (e := e₁.1),
          ← silicateTetrahedron.edgeEDist_eq_zero_iff (v := u) (e := e₂.1), hEq]
      rcases e₁ with ⟨s₁, hs₁⟩; rcases e₂ with ⟨s₂, hs₂⟩
      induction s₁ using Sym2.ind with
      | _ a b =>
        induction s₂ using Sym2.ind with
        | _ c d =>
          have hab : a ≠ b := (silicateTetrahedron_adj a b).mp hs₁
          have hcd : c ≠ d := (silicateTetrahedron_adj c d).mp hs₂
          have hsub : s(a, b) ≠ s(c, d) := fun h ↦ hne (Subtype.ext h)
          have h0 := hmem 0 (by simp)
          have h1 := hmem 1 (by simp)
          have h2 := hmem 2 (by simp)
          simp only [Sym2.mem_iff] at h0 h1 h2
          fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all
    exact (edgeMetricDim_le_of_isEdgeMetricGenerator hgen).trans_eq (by decide)
  · obtain ⟨S, hcard, hS⟩ := silicateTetrahedron.exists_finset_card_eq_edgeMetricDim
    by_contra hlt
    have hle : S.card ≤ 2 := by omega
    obtain ⟨v₀, p, q, hpq, hv₀p, hv₀q, hpS, hqS⟩ := exists_mem_notMem_pair_of_card_le_two hle
    have he1 : silicateTetrahedron.Adj v₀ p := (silicateTetrahedron_adj v₀ p).mpr hv₀p
    have he2 : silicateTetrahedron.Adj v₀ q := (silicateTetrahedron_adj v₀ q).mpr hv₀q
    have hne : (⟨s(v₀, p), he1⟩ : silicateTetrahedron.edgeSet) ≠ ⟨s(v₀, q), he2⟩ := by
      intro h
      rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, rfl⟩ | ⟨h1, _⟩
      · exact hpq rfl
      · exact hv₀q h1
    obtain ⟨u, huS, hdiff⟩ := hS hne
    have hup : u ≠ p := fun h ↦ hpS (h ▸ huS)
    have huq : u ≠ q := fun h ↦ hqS (h ▸ huS)
    simp only [edgeEDist_mk, silicateTetrahedron_edist, hup, huq, ↓reduceIte] at hdiff
    split_ifs at hdiff <;> simp at hdiff

end

/-! ### 2. General Edge-to-Tetrahedron Silicate Networks -/

section EdgeTetrahedronNetwork

universe u

/-- Vertex type obtained by replacing each edge `e` of a base graph `H` by a tetrahedron
sharing the endpoints of `e` and adding two private degree-3 vertices `(e, 0)` and `(e, 1)`. -/
public abbrev EdgeTetrahedronVertex {W : Type u} (H : SimpleGraph W) : Type u :=
  W ⊕ (H.edgeSet × Fin 2)

end EdgeTetrahedronNetwork

public section

section EdgeTetrahedronAPI

variable {W : Type*} (H : SimpleGraph W)

/-- Silicate-like network obtained from a base simple graph `H` by replacing each edge
`e = s(u, v)` with a $K_4$ tetrahedron `{.inl u, .inl v, .inr (e, 0), .inr (e, 1)}`. -/
def edgeTetrahedronNetwork : SimpleGraph (EdgeTetrahedronVertex H) where
  Adj x y := match x, y with
    | .inl u, .inl v => H.Adj u v
    | .inl u, .inr p => u ∈ p.1.1
    | .inr p, .inl v => v ∈ p.1.1
    | .inr p, .inr q => p.1 = q.1 ∧ p.2 ≠ q.2
  symm := ⟨by
    rintro (u | p) (v | q) h
    · exact h.symm
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases x with u | p
    · exact H.loopless.irrefl u h
    · exact h.2 rfl⟩

@[simp, grind =] theorem edgeTetrahedronNetwork_adj_inl_inl (u v : W) :
    (edgeTetrahedronNetwork H).Adj (.inl u) (.inl v) ↔ H.Adj u v := Iff.rfl

@[simp, grind =] theorem edgeTetrahedronNetwork_adj_inl_inr (u : W) (p : H.edgeSet × Fin 2) :
    (edgeTetrahedronNetwork H).Adj (.inl u) (.inr p) ↔ u ∈ p.1.1 := Iff.rfl

@[simp, grind =] theorem edgeTetrahedronNetwork_adj_inr_inl (p : H.edgeSet × Fin 2) (v : W) :
    (edgeTetrahedronNetwork H).Adj (.inr p) (.inl v) ↔ v ∈ p.1.1 := Iff.rfl

@[simp, grind =] theorem edgeTetrahedronNetwork_adj_inr_inr (p q : H.edgeSet × Fin 2) :
    (edgeTetrahedronNetwork H).Adj (.inr p) (.inr q) ↔ p.1 = q.1 ∧ p.2 ≠ q.2 := Iff.rfl

/-- Explicit `DecidableRel` instance for `(edgeTetrahedronNetwork H).Adj`. -/
instance instDecidableRelEdgeTetrahedronNetworkAdj [DecidableEq W] [DecidableRel H.Adj] :
    DecidableRel (edgeTetrahedronNetwork H).Adj := by
  rintro (u | p) (v | q)
  · exact decidable_of_iff' _ (edgeTetrahedronNetwork_adj_inl_inl H u v)
  · exact decidable_of_iff' _ (edgeTetrahedronNetwork_adj_inl_inr H u q)
  · exact decidable_of_iff' _ (edgeTetrahedronNetwork_adj_inr_inl H p v)
  · exact decidable_of_iff' _ (edgeTetrahedronNetwork_adj_inr_inr H p q)

private lemma edgeTetrahedronNetwork_neighborSet_inr_mk {u v : W} (huv : H.Adj u v) (i : Fin 2) :
    (edgeTetrahedronNetwork H).neighborSet (.inr (⟨s(u, v), huv⟩, i)) =
      {(Sum.inl u : EdgeTetrahedronVertex H), .inl v, .inr (⟨s(u, v), huv⟩, 1 - i)} := by
  ext (w | ⟨e', j⟩)
  · simp [mem_neighborSet]
  · simp only [mem_neighborSet, edgeTetrahedronNetwork_adj_inr_inr, Set.mem_insert_iff,
      Set.mem_singleton_iff, reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq, false_or]
    constructor
    · rintro ⟨rfl, hij⟩
      refine ⟨rfl, ?_⟩
      fin_cases i <;> fin_cases j <;> simp_all
    · rintro ⟨rfl, rfl⟩
      refine ⟨rfl, ?_⟩
      fin_cases i <;> decide

private noncomputable def neighborEquivIncidentEdge (u : W) :
    H.neighborSet u ≃ {e : H.edgeSet // u ∈ e.1} where
  toFun v := ⟨⟨s(u, v.1), v.2⟩, by simp⟩
  invFun e := ⟨Sym2.Mem.other e.2, by
    have heq := Sym2.other_spec e.2
    have hmem := e.1.2
    rw [← heq] at hmem
    exact hmem⟩
  left_inv v := by
    ext
    have hne : u ≠ v.1 := v.2.ne
    have hspec := Sym2.other_spec (by simp : u ∈ s(u, v.1))
    rcases Sym2.eq_iff.mp hspec with ⟨_, h⟩ | ⟨h1, _⟩
    · exact h
    · exact (hne h1).elim
  right_inv e := by
    ext1; ext1
    exact Sym2.other_spec e.2

/-- `edgeTetrahedronNetwork H` is locally finite whenever `H` is locally finite. -/
noncomputable instance instLocallyFiniteEdgeTetrahedronNetwork [H.LocallyFinite] :
    (edgeTetrahedronNetwork H).LocallyFinite := by
  classical
  intro x
  rcases x with u | ⟨⟨e, he⟩, i⟩
  · have : Fintype {e : H.edgeSet // u ∈ e.1} := by
      let f : H.neighborSet u → {e : H.edgeSet // u ∈ e.1} := fun v ↦ ⟨⟨s(u, v.1), v.2⟩, by simp⟩
      refine Fintype.ofSurjective f fun ⟨⟨e', he'⟩, hu⟩ ↦ ?_
      induction e' using Sym2.ind with
      | _ a b =>
        rcases Sym2.mem_iff.mp hu with rfl | rfl
        · exact ⟨⟨b, he'⟩, Subtype.ext (Subtype.ext rfl)⟩
        · exact ⟨⟨a, he'.symm⟩, Subtype.ext (Subtype.ext Sym2.eq_swap)⟩
    let eqv : (edgeTetrahedronNetwork H).neighborSet (.inl u) ≃
        H.neighborSet u ⊕ ({e : H.edgeSet // u ∈ e.1} × Fin 2) :=
      { toFun := fun
          | ⟨.inl v, hv⟩ => .inl ⟨v, (edgeTetrahedronNetwork_adj_inl_inl H u v).mp hv⟩
          | ⟨.inr ⟨e, i⟩, he⟩ =>
              .inr ⟨⟨e, (edgeTetrahedronNetwork_adj_inl_inr H u (e, i)).mp he⟩, i⟩
        invFun := fun
          | .inl v => ⟨.inl v.1, (edgeTetrahedronNetwork_adj_inl_inl H u v.1).mpr v.2⟩
          | .inr ⟨e, i⟩ =>
              ⟨.inr (e.1, i), (edgeTetrahedronNetwork_adj_inl_inr H u (e.1, i)).mpr e.2⟩
        left_inv := fun y ↦ by rcases y with ⟨v | ⟨e, i⟩, h⟩ <;> rfl
        right_inv := fun y ↦ by rcases y with v | ⟨⟨e, he⟩, i⟩ <;> rfl }
    exact Fintype.ofEquiv _ eqv.symm
  · refine Set.Finite.fintype ?_
    induction e using Sym2.ind with
    | _ u v =>
      have hsub : (edgeTetrahedronNetwork H).neighborSet (.inr (⟨s(u, v), he⟩, i)) =
          {(Sum.inl u : EdgeTetrahedronVertex H), .inl v, .inr (⟨s(u, v), he⟩, 1 - i)} := by
        ext (w | ⟨e', j⟩)
        · simp [mem_neighborSet]
        · simp only [mem_neighborSet, edgeTetrahedronNetwork_adj_inr_inr, Set.mem_insert_iff,
            Set.mem_singleton_iff, reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq, false_or]
          refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, ?_⟩⟩
          · fin_cases i <;> fin_cases j <;> simp_all
          · subst h2; fin_cases i <;> decide
      rw [hsub]
      exact Set.toFinite _

/-- The vertex count of `edgeTetrahedronNetwork H` is `|W| + 2 * |E(H)|`. -/
theorem card_edgeTetrahedronVertex [Fintype W] [DecidableRel H.Adj] :
    Fintype.card (EdgeTetrahedronVertex H) = Fintype.card W + 2 * Fintype.card H.edgeSet := by
  classical
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, mul_comm]

/-- Every private vertex `.inr (e, i)` has degree `3` in `edgeTetrahedronNetwork H`. -/
theorem degree_inr_edgeTetrahedronNetwork [H.LocallyFinite] (p : H.edgeSet × Fin 2) :
    (edgeTetrahedronNetwork H).degree (.inr p) = 3 := by
  classical
  rcases p with ⟨⟨e, he⟩, i⟩
  induction e using Sym2.ind with
  | _ u v =>
    let S : Finset (EdgeTetrahedronVertex H) :=
      {(Sum.inl u : EdgeTetrahedronVertex H), .inl v, .inr (⟨s(u, v), he⟩, 1 - i)}
    have hns : (edgeTetrahedronNetwork H).neighborSet (.inr (⟨s(u, v), he⟩, i)) = (S : Set _) := by
      simpa [S] using edgeTetrahedronNetwork_neighborSet_inr_mk H he i
    have eqv : (edgeTetrahedronNetwork H).neighborSet (.inr (⟨s(u, v), he⟩, i)) ≃ S :=
      { toFun := fun ⟨y, hy⟩ ↦ ⟨y, by rw [← Finset.mem_coe, ← hns]; exact hy⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨y, by rw [hns, Finset.mem_coe]; exact hy⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [← card_neighborSet_eq_degree, Fintype.card_congr eqv, Fintype.card_coe]
    have hne : u ≠ v := he.ne
    rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_insert_of_notMem (by simp),
      Finset.card_singleton]

/-- Every base vertex `.inl u` has degree `3 * H.degree u` in `edgeTetrahedronNetwork H`. -/
theorem degree_inl_edgeTetrahedronNetwork [H.LocallyFinite] (u : W) :
    (edgeTetrahedronNetwork H).degree (.inl u) = 3 * H.degree u := by
  classical
  let eqv1 : (edgeTetrahedronNetwork H).neighborSet (.inl u) ≃
      H.neighborSet u ⊕ ({e : H.edgeSet // u ∈ e.1} × Fin 2) :=
    { toFun := fun
        | ⟨.inl v, hv⟩ => .inl ⟨v, hv⟩
        | ⟨.inr ⟨e, i⟩, he⟩ => .inr ⟨⟨e, he⟩, i⟩
      invFun := fun
        | .inl v => ⟨.inl v.1, v.2⟩
        | .inr ⟨e, i⟩ => ⟨.inr (e.1, i), e.2⟩
      left_inv := fun y ↦ by rcases y with ⟨v | ⟨e, i⟩, h⟩ <;> rfl
      right_inv := fun y ↦ by rcases y with v | ⟨⟨e, he⟩, i⟩ <;> rfl }
  have eAll : (edgeTetrahedronNetwork H).neighborSet (.inl u) ≃
      H.neighborSet u ⊕ (H.neighborSet u × Fin 2) :=
    eqv1.trans (Equiv.sumCongr (Equiv.refl _)
      (Equiv.prodCongr (neighborEquivIncidentEdge H u).symm (Equiv.refl _)))
  rw [← card_neighborSet_eq_degree, Fintype.card_congr eAll, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, card_neighborSet_eq_degree]
  omega

/-- The edge count of `edgeTetrahedronNetwork H` is `6 * |E(H)|`. -/
theorem card_edgeTetrahedronNetwork_edgeSet [Fintype W] [DecidableEq W] [DecidableRel H.Adj] :
    Fintype.card (edgeTetrahedronNetwork H).edgeSet = 6 * Fintype.card H.edgeSet := by
  classical
  have hE : Fintype.card (edgeTetrahedronNetwork H).edgeSet =
      (edgeTetrahedronNetwork H).edgeFinset.card := by
    rw [edgeFinset, Set.toFinset_card]
  have hEH : Fintype.card H.edgeSet = H.edgeFinset.card := by
    rw [edgeFinset, Set.toFinset_card]
  have h2 : 2 * Fintype.card (edgeTetrahedronNetwork H).edgeSet =
      12 * Fintype.card H.edgeSet := by
    rw [hE, ← sum_degrees_eq_twice_card_edges, Fintype.sum_sum_type]
    calc _ = (∑ a : W, 3 * H.degree a) + ∑ _ : H.edgeSet × Fin 2, 3 :=
          congrArg₂ (· + ·)
            (Finset.sum_congr rfl fun a _ ↦ by convert degree_inl_edgeTetrahedronNetwork H a)
            (Finset.sum_congr rfl fun p _ ↦ by convert degree_inr_edgeTetrahedronNetwork H p)
      _ = 12 * Fintype.card H.edgeSet := by
          rw [← Finset.mul_sum, sum_degrees_eq_twice_card_edges, ← hEH]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            smul_eq_mul]
          omega
  omega

/-- If `H` is connected, then `edgeTetrahedronNetwork H` is connected. -/
theorem edgeTetrahedronNetwork_connected_of_connected (hH : H.Connected) :
    (edgeTetrahedronNetwork H).Connected := by
  have : Nonempty (EdgeTetrahedronVertex H) := ⟨.inl hH.nonempty.some⟩
  refine ⟨fun x y ↦ ?_⟩
  have hreach_inl : ∀ u v : W,
      (edgeTetrahedronNetwork H).Reachable (.inl u) (.inl v) := by
    intro u v
    obtain ⟨w⟩ := hH u v
    exact ⟨w.map ⟨Sum.inl, fun h ↦ h⟩⟩
  have hreach_to_inl : ∀ z : EdgeTetrahedronVertex H,
      ∃ u : W, (edgeTetrahedronNetwork H).Reachable z (.inl u) := by
    rintro (u | ⟨⟨e, he⟩, i⟩)
    · exact ⟨u, Reachable.refl _⟩
    · induction e using Sym2.ind with
      | _ u v =>
        exact ⟨u, Adj.reachable (by simp)⟩
  obtain ⟨u, hu⟩ := hreach_to_inl x
  obtain ⟨v, hv⟩ := hreach_to_inl y
  exact hu.trans ((hreach_inl u v).trans hv.symm)

/-- The 4-element vertex set of the tetrahedron replacing edge `e : H.edgeSet`. -/
noncomputable def tetrahedronFinset (e : H.edgeSet) : Finset (EdgeTetrahedronVertex H) := by
  classical
  exact e.1.lift
    ⟨fun u v ↦ insert (.inl u) (insert (.inl v)
      (insert (.inr (e, 0)) {(.inr (e, 1) : EdgeTetrahedronVertex H)})),
    fun u v ↦ by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto⟩

/-- Membership characterization for `tetrahedronFinset H e`. -/
theorem mem_tetrahedronFinset {e : H.edgeSet} {x : EdgeTetrahedronVertex H} :
    x ∈ tetrahedronFinset H e ↔
      (∃ u : W, x = .inl u ∧ u ∈ e.1) ∨ (∃ i : Fin 2, x = .inr (e, i)) := by
  classical
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    simp only [tetrahedronFinset, Sym2.lift_mk, Finset.mem_insert, Finset.mem_singleton]
    rcases x with w | ⟨e', i⟩
    · simp only [Sum.inl.injEq, reduceCtorEq, exists_false, or_false, exists_eq_left',
        Sym2.mem_iff]
    · simp only [reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq, false_and, exists_false, false_or,
        exists_and_left]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨rfl, 0, rfl⟩
        · exact ⟨rfl, 1, rfl⟩
      · rintro ⟨rfl, j, hj⟩
        subst hj
        fin_cases i
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩

/-- Every tetrahedron `tetrahedronFinset H e` has `4` vertices. -/
theorem card_tetrahedronFinset (e : H.edgeSet) : (tetrahedronFinset H e).card = 4 := by
  classical
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    simp only [tetrahedronFinset, Sym2.lift_mk]
    rw [Finset.card_insert_of_notMem (by simp [he.ne]),
      Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)]

private lemma adj_of_mem_edgeSet {H : SimpleGraph W} {e : Sym2 W} (he : e ∈ H.edgeSet)
    {u v : W} (hu : u ∈ e) (hv : v ∈ e) (huv : u ≠ v) : H.Adj u v := by
  induction e using Sym2.ind with
  | _ a b =>
    rcases Sym2.mem_iff.mp hu with rfl | rfl <;> rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact absurd rfl huv
    · exact he
    · exact he.symm
    · exact absurd rfl huv

/-- Every `tetrahedronFinset H e` forms a `4`-clique in `edgeTetrahedronNetwork H`. -/
theorem isNClique_tetrahedronFinset (e : H.edgeSet) :
    (edgeTetrahedronNetwork H).IsNClique 4 (tetrahedronFinset H e) := by
  refine ⟨fun x hx y hy hxy ↦ ?_, card_tetrahedronFinset H e⟩
  rw [Finset.mem_coe, mem_tetrahedronFinset] at hx hy
  rcases hx with ⟨u, rfl, hu⟩ | ⟨i, rfl⟩ <;> rcases hy with ⟨v, rfl, hv⟩ | ⟨j, rfl⟩
  · have huv : u ≠ v := fun h ↦ hxy (congrArg Sum.inl h)
    exact (edgeTetrahedronNetwork_adj_inl_inl H u v).mpr (adj_of_mem_edgeSet e.2 hu hv huv)
  · exact (edgeTetrahedronNetwork_adj_inl_inr H u (e, j)).mpr hu
  · exact (edgeTetrahedronNetwork_adj_inr_inl H (e, i) v).mpr hv
  · have hij : i ≠ j := fun h ↦ hxy (by subst h; rfl)
    exact (edgeTetrahedronNetwork_adj_inr_inr H (e, i) (e, j)).mpr ⟨rfl, hij⟩

private lemma exists_endpoints_of_edge (e : H.edgeSet) :
    ∃ u v : W, H.Adj u v ∧ e.1 = s(u, v) := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v => exact ⟨u, v, he, rfl⟩

/-- Each tetrahedron `tetrahedronFinset H e` induces a subgraph isomorphic to
`silicateTetrahedron`. -/
noncomputable def tetrahedron_iso_silicateTetrahedron (e : H.edgeSet) :
    (edgeTetrahedronNetwork H).induce (tetrahedronFinset H e) ≃g silicateTetrahedron := by
  classical
  have hex := exists_endpoints_of_edge H e
  let u := hex.choose
  let v := hex.choose_spec.choose
  have huv : H.Adj u v := hex.choose_spec.choose_spec.1
  have heq : e.1 = s(u, v) := hex.choose_spec.choose_spec.2
  let b : Fin 4 → EdgeTetrahedronVertex H := fun
    | 0 => .inl u | 1 => .inl v | 2 => .inr (e, 0) | 3 => .inr (e, 1)
  have hb_mem : ∀ i : Fin 4, b i ∈ tetrahedronFinset H e := fun i ↦ by
    rw [mem_tetrahedronFinset]
    fin_cases i
    · exact Or.inl ⟨u, rfl, by rw [heq]; simp⟩
    · exact Or.inl ⟨v, rfl, by rw [heq]; simp⟩
    · exact Or.inr ⟨0, rfl⟩
    · exact Or.inr ⟨1, rfl⟩
  have hb_inj : Function.Injective b := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [b, huv.ne, huv.ne.symm]
  have hb_surj : Function.Surjective fun i : Fin 4 ↦
      (⟨b i, hb_mem i⟩ : (tetrahedronFinset H e : Set (EdgeTetrahedronVertex H))) := by
    rintro ⟨x, hx⟩
    rw [Finset.mem_coe, mem_tetrahedronFinset] at hx
    rcases hx with ⟨w, rfl, hw⟩ | ⟨j, rfl⟩
    · rw [heq, Sym2.mem_iff] at hw
      rcases hw with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · fin_cases j
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  let eqv := Equiv.ofBijective
    (fun i : Fin 4 ↦ (⟨b i, hb_mem i⟩ : (tetrahedronFinset H e : Set (EdgeTetrahedronVertex H))))
    ⟨fun _ _ h ↦ hb_inj (congrArg Subtype.val h), hb_surj⟩
  refine (RelIso.mk eqv ?_).symm
  intro i j
  have hclq := (isNClique_tetrahedronFinset H e).isClique
  refine ⟨fun h ↦ (silicateTetrahedron_adj i j).mpr fun hij ↦ h.ne (Subtype.ext (congrArg b hij)),
    fun h ↦ hclq (hb_mem i) (hb_mem j) (hb_inj.ne ((silicateTetrahedron_adj i j).mp h))⟩

/-- Every adjacent pair of tetrahedra `(e₁, e₂)` sharing `v₀` with non-adjacent opposite
endpoints induces a subgraph isomorphic to
`onePointUnionPair silicateTetrahedron silicateTetrahedron 0 0`. -/
noncomputable def twinTetrahedron_iso_onePointUnionPair {e₁ e₂ : H.edgeSet} (hne : e₁ ≠ e₂)
    {v₀ : W} (hv1 : v₀ ∈ e₁.1) (hv2 : v₀ ∈ e₂.1)
    (hnoTri : ¬ H.Adj (Sym2.Mem.other hv1) (Sym2.Mem.other hv2)) :
    (edgeTetrahedronNetwork H).induce
        ((tetrahedronFinset H e₁ : Set (EdgeTetrahedronVertex H)) ∪ tetrahedronFinset H e₂) ≃g
      onePointUnionPair silicateTetrahedron silicateTetrahedron 0 0 := by
  classical
  let w₁ := Sym2.Mem.other hv1
  let w₂ := Sym2.Mem.other hv2
  have hw1_eq : s(v₀, w₁) = e₁.1 := Sym2.other_spec hv1
  have hw2_eq : s(v₀, w₂) = e₂.1 := Sym2.other_spec hv2
  have hw1_adj : H.Adj v₀ w₁ := by have h := e₁.2; rwa [← hw1_eq] at h
  have hw2_adj : H.Adj v₀ w₂ := by have h := e₂.2; rwa [← hw2_eq] at h
  have hw1_ne : w₁ ≠ v₀ := hw1_adj.ne.symm
  have hw2_ne : w₂ ≠ v₀ := hw2_adj.ne.symm
  have hw12 : w₁ ≠ w₂ := fun h ↦ hne (Subtype.ext (hw1_eq.symm.trans (h ▸ hw2_eq)))
  let b1 : Fin 4 → EdgeTetrahedronVertex H := fun
    | 0 => .inl v₀ | 1 => .inl w₁ | 2 => .inr (e₁, 0) | 3 => .inr (e₁, 1)
  let b2 : Fin 4 → EdgeTetrahedronVertex H := fun
    | 0 => .inl v₀ | 1 => .inl w₂ | 2 => .inr (e₂, 0) | 3 => .inr (e₂, 1)
  let baseIso := onePointUnionPairIso silicateTetrahedron silicateTetrahedron (0 : Fin 4) 0
  let invF : GluingVertex baseIso → EdgeTetrahedronVertex H := onePointUnionPairLift b1 b2 rfl
  let S_twin : Set (EdgeTetrahedronVertex H) :=
    (tetrahedronFinset H e₁ : Set (EdgeTetrahedronVertex H)) ∪ tetrahedronFinset H e₂
  have hb1_inj : Function.Injective b1 := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [b1]
  have hb2_inj : Function.Injective b2 := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [b2]
  have hb12 : ∀ i j : Fin 4, b1 i = b2 j → i = 0 ∧ j = 0 := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [b1, b2]
  have hinv_mem : ∀ z : GluingVertex baseIso, invF z ∈ S_twin := by
    intro z
    obtain ⟨i, rfl⟩ | ⟨j, rfl⟩ := gluingVertex_eq_inl_or_inr baseIso z
    · refine Set.mem_union_left _ (Finset.mem_coe.mpr ((mem_tetrahedronFinset H).mpr ?_))
      dsimp only [invF]
      rw [onePointUnionPairLift_inl]
      fin_cases i
      · exact .inl ⟨v₀, rfl, hv1⟩
      · exact .inl ⟨w₁, rfl, hw1_eq ▸ by simp⟩
      · exact .inr ⟨0, rfl⟩
      · exact .inr ⟨1, rfl⟩
    · refine Set.mem_union_right _ (Finset.mem_coe.mpr ((mem_tetrahedronFinset H).mpr ?_))
      dsimp only [invF]
      rw [onePointUnionPairLift_inr]
      fin_cases j
      · exact .inl ⟨v₀, rfl, hv2⟩
      · exact .inl ⟨w₂, rfl, hw2_eq ▸ by simp⟩
      · exact .inr ⟨0, rfl⟩
      · exact .inr ⟨1, rfl⟩
  have hinv_inj : Function.Injective invF := by
    intro z₁ z₂ hz
    obtain ⟨i₁, rfl⟩ | ⟨j₁, rfl⟩ := gluingVertex_eq_inl_or_inr baseIso z₁ <;>
      obtain ⟨i₂, rfl⟩ | ⟨j₂, rfl⟩ := gluingVertex_eq_inl_or_inr baseIso z₂
    · dsimp only [invF] at hz
      rw [onePointUnionPairLift_inl, onePointUnionPairLift_inl] at hz
      rw [hb1_inj hz]
    · dsimp only [invF] at hz
      rw [onePointUnionPairLift_inl, onePointUnionPairLift_inr] at hz
      obtain ⟨rfl, rfl⟩ := hb12 i₁ j₂ hz
      exact gluingInl_onePointUnionPair_basepoint _ _ 0 0
    · dsimp only [invF] at hz
      rw [onePointUnionPairLift_inr, onePointUnionPairLift_inl] at hz
      obtain ⟨rfl, rfl⟩ := hb12 i₂ j₁ hz.symm
      exact (gluingInl_onePointUnionPair_basepoint _ _ 0 0).symm
    · dsimp only [invF] at hz
      rw [onePointUnionPairLift_inr, onePointUnionPairLift_inr] at hz
      rw [hb2_inj hz]
  have hinv_surj : Function.Surjective fun z ↦ (⟨invF z, hinv_mem z⟩ : S_twin) := by
    rintro ⟨x, hx⟩
    simp only [S_twin, Set.mem_union, Finset.mem_coe, mem_tetrahedronFinset] at hx
    rcases hx with (⟨u, rfl, hu⟩ | ⟨i, rfl⟩) | (⟨u, rfl, hu⟩ | ⟨i, rfl⟩)
    · rw [← hw1_eq, Sym2.mem_iff] at hu
      rcases hu with rfl | rfl
      · exact ⟨gluingInl baseIso 0, Subtype.ext rfl⟩
      · exact ⟨gluingInl baseIso 1, Subtype.ext rfl⟩
    · fin_cases i
      · exact ⟨gluingInl baseIso 2, Subtype.ext rfl⟩
      · exact ⟨gluingInl baseIso 3, Subtype.ext rfl⟩
    · rw [← hw2_eq, Sym2.mem_iff] at hu
      rcases hu with rfl | rfl
      · exact ⟨gluingInr baseIso 0, Subtype.ext rfl⟩
      · exact ⟨gluingInr baseIso 1, Subtype.ext rfl⟩
    · fin_cases i
      · exact ⟨gluingInr baseIso 2, Subtype.ext rfl⟩
      · exact ⟨gluingInr baseIso 3, Subtype.ext rfl⟩
  let eqv : GluingVertex baseIso ≃ S_twin := Equiv.ofBijective
    (fun z ↦ ⟨invF z, hinv_mem z⟩)
    ⟨fun _ _ h ↦ hinv_inj (congrArg Subtype.val h), hinv_surj⟩
  refine (RelIso.mk eqv ?_).symm
  have hb1_adj : ∀ a b : Fin 4, silicateTetrahedron.Adj a b ↔
      (edgeTetrahedronNetwork H).Adj (b1 a) (b1 b) := fun a b ↦ by
    fin_cases a <;> fin_cases b <;>
      simp [b1, hv1, hw1_eq ▸ Sym2.mem_mk_right v₀ w₁, hw1_adj, hw1_adj.symm]
  have hb2_adj : ∀ a b : Fin 4, silicateTetrahedron.Adj a b ↔
      (edgeTetrahedronNetwork H).Adj (b2 a) (b2 b) := fun a b ↦ by
    fin_cases a <;> fin_cases b <;>
      simp [b2, hv2, hw2_eq ▸ Sym2.mem_mk_right v₀ w₂, hw2_adj, hw2_adj.symm]
  have hw1_not_e2 : w₁ ∉ e₂.1 := by
    rw [← hw2_eq, Sym2.mem_iff]; push Not; exact ⟨hw1_ne, hw12⟩
  have hw2_not_e1 : w₂ ∉ e₁.1 := by
    rw [← hw1_eq, Sym2.mem_iff]; push Not; exact ⟨hw2_ne, hw12.symm⟩
  have hnoTri' : ¬ H.Adj w₁ w₂ := hnoTri
  have h12_adj : ∀ i j : Fin 4, (edgeTetrahedronNetwork H).Adj (b1 i) (b2 j) ↔
      (i = 0 ∧ silicateTetrahedron.Adj 0 j) ∨ (j = 0 ∧ silicateTetrahedron.Adj i 0) :=
    fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [b1, b2, hnoTri', hw1_not_e2, hw2_not_e1, hne, hv1, hv2,
          hw1_adj.symm, hw2_adj]
  have hEqv : ∀ z : GluingVertex baseIso, (eqv z).1 = invF z := fun _ ↦ rfl
  intro z₁ z₂
  change (edgeTetrahedronNetwork H).Adj (eqv z₁).1 (eqv z₂).1 ↔
    (onePointUnionPair silicateTetrahedron silicateTetrahedron 0 0).Adj z₁ z₂
  rw [hEqv z₁, hEqv z₂]
  dsimp only [invF]
  obtain ⟨i₁, rfl⟩ | ⟨j₁, rfl⟩ := gluingVertex_eq_inl_or_inr baseIso z₁ <;>
    obtain ⟨i₂, rfl⟩ | ⟨j₂, rfl⟩ := gluingVertex_eq_inl_or_inr baseIso z₂
  · rw [onePointUnionPairLift_inl, onePointUnionPairLift_inl, glue_adj_inl_inl, hb1_adj]
  · rw [onePointUnionPairLift_inl, onePointUnionPairLift_inr, onePointUnionPair_adj_inl_inr_iff,
      h12_adj]
  · rw [adj_comm, adj_comm (G := onePointUnionPair _ _ _ _), onePointUnionPairLift_inl,
      onePointUnionPairLift_inr, onePointUnionPair_adj_inl_inr_iff, h12_adj]
  · rw [onePointUnionPairLift_inr, onePointUnionPairLift_inr, glue_adj_inr_inr, hb2_adj]

end EdgeTetrahedronAPI

/-! ### 3. Cubic Vertices, Tetrahedra, and Twin-Tetrahedron Predicates -/

section SilicatePredicates

variable {V : Type*} (G : SimpleGraph V)

/-- A 4-element vertex subset `T` is a *tetrahedron* in `G` if it induces a $K_4$ clique. -/
def IsTetrahedron (T : Finset V) : Prop := G.IsNClique 4 T

theorem isTetrahedron_def (T : Finset V) : IsTetrahedron G T ↔ G.IsNClique 4 T := Iff.rfl

@[simp, grind =] theorem isTetrahedron_iff (T : Finset V) :
    IsTetrahedron G T ↔ G.IsNClique 4 T := Iff.rfl

/-- Two tetrahedra `T₁` and `T₂` form a *twin tetrahedron* intersecting at `v₀` if
`(T₁ : Set V) ∩ T₂ = {v₀}`. -/
def IsTwinTetrahedron (T₁ T₂ : Finset V) (v₀ : V) : Prop :=
  IsTetrahedron G T₁ ∧ IsTetrahedron G T₂ ∧ (T₁ : Set V) ∩ T₂ = {v₀}

theorem isTwinTetrahedron_def (T₁ T₂ : Finset V) (v₀ : V) :
    IsTwinTetrahedron G T₁ T₂ v₀ ↔
      IsTetrahedron G T₁ ∧ IsTetrahedron G T₂ ∧ (T₁ : Set V) ∩ T₂ = {v₀} := Iff.rfl

variable [G.LocallyFinite]

/-- A vertex `v` is *cubic* in `G` if its degree is `3`. -/
def IsCubicVertex (v : V) : Prop := G.degree v = 3

theorem isCubicVertex_def (v : V) : IsCubicVertex G v ↔ G.degree v = 3 := Iff.rfl

@[simp, grind =] theorem isCubicVertex_iff (v : V) : IsCubicVertex G v ↔ G.degree v = 3 := Iff.rfl

/-- The subset of cubic (degree-3) vertices contained in `S`. -/
def cubicSet (S : Set V) : Set V := {v ∈ S | IsCubicVertex G v}

theorem cubicSet_def (S : Set V) : cubicSet G S = {v ∈ S | IsCubicVertex G v} := by rfl

@[simp, grind =] theorem mem_cubicSet {S : Set V} {v : V} :
    v ∈ cubicSet G S ↔ v ∈ S ∧ IsCubicVertex G v := Iff.rfl

/-- A tetrahedron `T` is *Type I* if it has exactly `3` cubic vertices. -/
def IsTypeITetrahedron (T : Finset V) : Prop :=
  IsTetrahedron G T ∧ (cubicSet G (T : Set V)).ncard = 3

theorem isTypeITetrahedron_def (T : Finset V) :
    IsTypeITetrahedron G T ↔ IsTetrahedron G T ∧ (cubicSet G (T : Set V)).ncard = 3 := Iff.rfl

/-- A tetrahedron `T` is *Type II* if it has exactly `2` cubic vertices. -/
def IsTypeIITetrahedron (T : Finset V) : Prop :=
  IsTetrahedron G T ∧ (cubicSet G (T : Set V)).ncard = 2

theorem isTypeIITetrahedron_def (T : Finset V) :
    IsTypeIITetrahedron G T ↔ IsTetrahedron G T ∧ (cubicSet G (T : Set V)).ncard = 2 := Iff.rfl

end SilicatePredicates

section NetworkStructure

variable {W : Type*} (H : SimpleGraph W)

/-- Every `tetrahedronFinset H e` satisfies `IsTetrahedron` in `edgeTetrahedronNetwork H`. -/
theorem isTetrahedron_tetrahedronFinset (e : H.edgeSet) :
    IsTetrahedron (edgeTetrahedronNetwork H) (tetrahedronFinset H e) :=
  isNClique_tetrahedronFinset H e

/-- Every 4-clique in `edgeTetrahedronNetwork H` is `tetrahedronFinset H e` for some edge `e`
whenever `H.CliqueFree 4` (in particular whenever `H.CliqueFree 3`). -/
theorem exists_edge_eq_tetrahedronFinset_of_isTetrahedron {H : SimpleGraph W} (hcf : H.CliqueFree 4)
    {T : Finset (EdgeTetrahedronVertex H)}
    (hT : IsTetrahedron (edgeTetrahedronNetwork H) T) :
    ∃ e : H.edgeSet, T = tetrahedronFinset H e := by
  classical
  rw [isTetrahedron_iff] at hT
  have hprivate : ∃ p : H.edgeSet × Fin 2, (Sum.inr p : EdgeTetrahedronVertex H) ∈ T := by
    by_contra hnone; push Not at hnone
    let T' : Finset W := T.preimage Sum.inl Sum.inl_injective.injOn
    have hcard : T'.card = 4 := by
      have hinj : T'.image Sum.inl = T := by
        ext (u | p)
        · simp [T']
        · simp [T', hnone p]
      have h4 := hT.card_eq
      rw [← hinj, Finset.card_image_of_injective _ Sum.inl_injective] at h4
      exact h4
    have hclq : H.IsNClique 4 T' := by
      refine ⟨fun u hu v hv huv ↦ ?_, hcard⟩
      rw [Finset.mem_coe, Finset.mem_preimage] at hu hv
      exact (edgeTetrahedronNetwork_adj_inl_inl H u v).mp
        (hT.isClique hu hv (fun h ↦ huv (Sum.inl_injective h)))
    exact hcf T' hclq
  obtain ⟨⟨e, i⟩, hpT⟩ := hprivate
  refine ⟨e, Finset.eq_of_subset_of_card_le (fun x hxT ↦ ?_) ?_⟩
  · by_cases hxp : x = .inr (e, i)
    · rw [hxp, mem_tetrahedronFinset]; exact Or.inr ⟨i, rfl⟩
    · have hadj := hT.isClique hxT hpT hxp
      rcases x with u | ⟨e', j⟩
      · rw [mem_tetrahedronFinset]
        exact Or.inl ⟨u, rfl, (edgeTetrahedronNetwork_adj_inl_inr H u (e, i)).mp hadj⟩
      · have heq := ((edgeTetrahedronNetwork_adj_inr_inr H (e', j) (e, i)).mp hadj).1
        subst heq
        rw [mem_tetrahedronFinset]; exact Or.inr ⟨j, rfl⟩
  · rw [card_tetrahedronFinset, hT.card_eq]

/-- Every pair of distinct edges `e₁ ≠ e₂` of `H` sharing a vertex `v₀` forms a twin tetrahedron
in `edgeTetrahedronNetwork H`. -/
theorem isTwinTetrahedron_of_adjacent_edges {e₁ e₂ : H.edgeSet} (hne : e₁ ≠ e₂)
    {v₀ : W} (hv1 : v₀ ∈ e₁.1) (hv2 : v₀ ∈ e₂.1) :
    IsTwinTetrahedron (edgeTetrahedronNetwork H)
      (tetrahedronFinset H e₁) (tetrahedronFinset H e₂) (.inl v₀) := by
  refine ⟨isNClique_tetrahedronFinset H e₁, isNClique_tetrahedronFinset H e₂, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Finset.mem_coe, mem_tetrahedronFinset, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨u, rfl, hu⟩ | ⟨i, rfl⟩, ⟨v, hv, hv'⟩ | ⟨j, hj⟩⟩
    · cases hv
      by_cases huv₀ : u = v₀
      · exact congrArg Sum.inl huv₀
      · exfalso
        have h1 : e₁.1 = s(v₀, u) := (Sym2.mem_and_mem_iff fun h ↦ huv₀ h.symm).mp ⟨hv1, hu⟩
        have h2 : e₂.1 = s(v₀, u) := (Sym2.mem_and_mem_iff fun h ↦ huv₀ h.symm).mp ⟨hv2, hv'⟩
        exact hne (Subtype.ext (h1.trans h2.symm))
    · simp at hj
    · simp at hv
    · have : e₁ = e₂ := (Prod.mk.inj (Sum.inr.inj hj)).1
      exact (hne this).elim
  · rintro rfl
    exact ⟨Or.inl ⟨v₀, rfl, hv1⟩, Or.inl ⟨v₀, rfl, hv2⟩⟩

variable [H.LocallyFinite]

/-- Every private vertex `.inr p` is cubic in `edgeTetrahedronNetwork H`. -/
theorem isCubicVertex_inr_edgeTetrahedronNetwork (p : H.edgeSet × Fin 2) :
    IsCubicVertex (edgeTetrahedronNetwork H) (.inr p) :=
  degree_inr_edgeTetrahedronNetwork H p

/-- A base vertex `.inl u` is cubic in `edgeTetrahedronNetwork H` iff `H.degree u = 1`. -/
theorem isCubicVertex_inl_edgeTetrahedronNetwork_iff (u : W) :
    IsCubicVertex (edgeTetrahedronNetwork H) (.inl u) ↔ H.degree u = 1 := by
  rw [isCubicVertex_iff, degree_inl_edgeTetrahedronNetwork H u]
  omega

end NetworkStructure

end

end Papers.arxiv_2406_07019
