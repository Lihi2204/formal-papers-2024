module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierrette Cassou-Noguès, Daniel Daigle,
   "Decorated trees", arXiv:2409.11559v1, https://arxiv.org/abs/2409.11559. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_11559.Basic
public import Papers.arxiv_2409_11559.Defs

import Mathlib.Tactic.Ring
import Papers.arxiv_2409_11559.Simplifications

/-!
# Decorated Trees: Good Pairs and Leaf Attachment Helpers

This module formalizes good pairs `(z, v)` of decorated trees, the vanishing of the cell
multiplicities $N_{\alpha_0}$ and $N_z$ and of their combined contribution to $M(\mathcal{T})$,
together with tree-preservation helpers for attaching leaf vertices used by edge splitting, under
standard Lean axioms, following Cassou-Noguès and Daigle (`arXiv:2409.11559v1`).

## Main declarations

* `Papers.arxiv_2409_11559.DecoratedTree.IsGoodPair`,
  `Papers.arxiv_2409_11559.DecoratedTree.isGoodPair_iff`,
  `Papers.arxiv_2409_11559.DecoratedTree.IsGoodPair.zeroArrow`,
  `Papers.arxiv_2409_11559.DecoratedTree.IsGoodPair.valency_ge_two`,
  `Papers.arxiv_2409_11559.DecoratedTree.IsGoodPair.mult_zeroArrow_eq_zero`,
  `Papers.arxiv_2409_11559.DecoratedTree.IsGoodPair.mult_eq_zero`,
  `Papers.arxiv_2409_11559.DecoratedTree.IsGoodPair.M_contrib_eq_zero`,
  `Papers.arxiv_2409_11559.DecoratedTree.IsGoodPair.M_eq_neg_sum_erase`: good pairs `(z, v)`
  and the vanishing of $N_{\alpha_0}$, $N_z$, and their contribution to $M(\mathcal{T})$.
* `Papers.arxiv_2409_11559.DecoratedTree.attachLeaves`,
  `Papers.arxiv_2409_11559.DecoratedTree.attachLeaves_is_tree`,
  `Papers.arxiv_2409_11559.DecoratedTree.splitCellEquiv`,
  `Papers.arxiv_2409_11559.DecoratedTree.sym2_map_injective`: leaf-attachment graph construction
  and equivalence helpers used to construct edge splittings.

## Source correspondence

* Good pairs and vanishing multiplicities (`5bwfj9gxjqk2cybwowc4ygr`,
  `filledcirclegoodpair9283479837489`, `o987543wwwm2kokqwdftxz8gij0i`) —
  `DecoratedTree.IsGoodPair`, `IsGoodPair.valency_ge_two`, `IsGoodPair.mult_zeroArrow_eq_zero`,
  `IsGoodPair.mult_eq_zero`, `IsGoodPair.M_contrib_eq_zero`, `IsGoodPair.M_eq_neg_sum_erase`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_11559

universe u

namespace DecoratedTree

/-! ### Good pairs and vanishing of cell multiplicities -/

section GoodPairs

variable {V A : Type u} [Fintype V] [Fintype A]

/-- An ordered pair `(z, v)` with `z : V` and `v : V ⊕ A` is a *good pair* of `T` if:
1. `{z, v}` is an edge of `T`;
2. there is a unique arrow `α₀ ∈ T.zeroArrows` with `.inr α₀ ≠ v` adjacent to `z`;
3. every neighbor `w` of `z` distinct from `v` and `.inr α₀` is an arrow `α` with `f(α) = 1` and
   `q({z, α}, z) = 1`;
4. `q(e, z) * (δ_z - 2) + p(z, e) = 0`, where `e = {z, v}`. -/
def IsGoodPair (T : DecoratedTree V A) (z : V) (v : V ⊕ A) : Prop :=
  T.graph.Adj (.inl z) v ∧
  (∃! α₀ : A, α₀ ∈ T.zeroArrows ∧ (.inr α₀ : V ⊕ A) ≠ v ∧ T.graph.Adj (.inl z) (.inr α₀)) ∧
  (∀ w : V ⊕ A, T.graph.Adj (.inl z) w → w ≠ v →
    (∀ α₀ ∈ T.zeroArrows, (.inr α₀ : V ⊕ A) ≠ v → T.graph.Adj (.inl z) (.inr α₀) → w ≠ .inr α₀) →
    ∃ α : A, w = .inr α ∧ T.f α = 1 ∧ ∀ hadj : T.graph.Adj (.inl z) (.inr α), T.adjDec hadj = 1) ∧
  (∀ hadj : T.graph.Adj (.inl z) v,
    T.adjDec hadj * ((T.valency (.inl z) : ℤ) - 2) + T.pVal (.inl z) s(.inl z, v) = 0)

theorem isGoodPair_iff (T : DecoratedTree V A) (z : V) (v : V ⊕ A) :
    T.IsGoodPair z v ↔
      T.graph.Adj (.inl z) v ∧
      (∃! α₀ : A, α₀ ∈ T.zeroArrows ∧ (.inr α₀ : V ⊕ A) ≠ v ∧ T.graph.Adj (.inl z) (.inr α₀)) ∧
      (∀ w : V ⊕ A, T.graph.Adj (.inl z) w → w ≠ v →
        (∀ α₀ ∈ T.zeroArrows, (.inr α₀ : V ⊕ A) ≠ v →
          T.graph.Adj (.inl z) (.inr α₀) → w ≠ .inr α₀) →
        ∃ α : A, w = .inr α ∧ T.f α = 1 ∧
          ∀ hadj : T.graph.Adj (.inl z) (.inr α), T.adjDec hadj = 1) ∧
      (∀ hadj : T.graph.Adj (.inl z) v,
        T.adjDec hadj * ((T.valency (.inl z) : ℤ) - 2) + T.pVal (.inl z) s(.inl z, v) = 0) := by
  rfl

theorem IsGoodPair.adj {T : DecoratedTree V A} {z : V} {v : V ⊕ A} (h : T.IsGoodPair z v) :
    T.graph.Adj (.inl z) v := h.1

theorem IsGoodPair.existsUnique_zeroArrow {T : DecoratedTree V A} {z : V} {v : V ⊕ A}
    (h : T.IsGoodPair z v) :
    ∃! α₀ : A, α₀ ∈ T.zeroArrows ∧ (.inr α₀ : V ⊕ A) ≠ v ∧ T.graph.Adj (.inl z) (.inr α₀) :=
  h.2.1

/-- The unique `0`-decorated arrow `α₀ ≠ v` adjacent to `z` in a good pair `(z, v)`. -/
noncomputable def IsGoodPair.zeroArrow {T : DecoratedTree V A} {z : V} {v : V ⊕ A}
    (h : T.IsGoodPair z v) : A :=
  h.existsUnique_zeroArrow.choose

theorem IsGoodPair.zeroArrow_mem_zeroArrows {T : DecoratedTree V A} {z : V} {v : V ⊕ A}
    (h : T.IsGoodPair z v) : h.zeroArrow ∈ T.zeroArrows :=
  h.existsUnique_zeroArrow.choose_spec.1.1

theorem IsGoodPair.inr_zeroArrow_ne {T : DecoratedTree V A} {z : V} {v : V ⊕ A}
    (h : T.IsGoodPair z v) : (.inr h.zeroArrow : V ⊕ A) ≠ v :=
  h.existsUnique_zeroArrow.choose_spec.1.2.1

theorem IsGoodPair.adj_zeroArrow {T : DecoratedTree V A} {z : V} {v : V ⊕ A}
    (h : T.IsGoodPair z v) : T.graph.Adj (.inl z) (.inr h.zeroArrow) :=
  h.existsUnique_zeroArrow.choose_spec.1.2.2

theorem IsGoodPair.eq_zeroArrow_of_mem_zeroArrows {T : DecoratedTree V A} {z : V} {v : V ⊕ A}
    (h : T.IsGoodPair z v) {α₀ : A} (hα₀ : α₀ ∈ T.zeroArrows) (hne : (.inr α₀ : V ⊕ A) ≠ v)
    (hadj : T.graph.Adj (.inl z) (.inr α₀)) : α₀ = h.zeroArrow :=
  h.existsUnique_zeroArrow.choose_spec.2 α₀ ⟨hα₀, hne, hadj⟩

theorem IsGoodPair.other_neighbor {T : DecoratedTree V A} {z : V} {v w : V ⊕ A}
    (h : T.IsGoodPair z v) (hw : T.graph.Adj (.inl z) w) (hwv : w ≠ v)
    (hwα : w ≠ .inr h.zeroArrow) :
    ∃ α : A, w = .inr α ∧ T.f α = 1 ∧ ∀ hadj : T.graph.Adj (.inl z) (.inr α), T.adjDec hadj = 1 :=
  h.2.2.1 w hw hwv fun α₀ hα₀ hne hadj ↦ by
    rwa [h.eq_zeroArrow_of_mem_zeroArrows hα₀ hne hadj]

theorem IsGoodPair.adjDec_mul_valency_sub_two_add_pVal {T : DecoratedTree V A} {z : V} {v : V ⊕ A}
    (h : T.IsGoodPair z v) :
    T.adjDec h.adj * ((T.valency (.inl z) : ℤ) - 2) + T.pVal (.inl z) s(.inl z, v) = 0 :=
  h.2.2.2 h.adj

/-- In any good pair `(z, v)`, the vertex `z` has valency at least `2` since `v` and
`.inr h.zeroArrow` are two distinct neighbors of `.inl z`. -/
theorem IsGoodPair.valency_ge_two {T : DecoratedTree V A} {z : V} {v : V ⊕ A}
    (h : T.IsGoodPair z v) : 2 ≤ T.valency (.inl z) := by
  classical
  rw [T.valency_eq_ncard_neighborSet]
  have hsub : ({v, .inr h.zeroArrow} : Set (V ⊕ A)) ⊆ T.graph.neighborSet (.inl z) := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx'
    · exact h.adj
    · rw [Set.mem_singleton_iff.mp hx']; exact h.adj_zeroArrow
  exact Set.ncard_pair h.inr_zeroArrow_ne.symm ▸ Set.ncard_le_ncard hsub (Set.toFinite _)

private theorem uniquePath_inr_cons_of_adj {T : DecoratedTree V A} {α₀ β : A} {z : V}
    (h₀ : T.graph.Adj (.inl z) (.inr α₀)) (hα₀_ne : α₀ ≠ β) :
    T.uniquePath (.inr α₀) (.inr β) = .cons h₀.symm (T.uniquePath (.inl z) (.inr β)) := by
  have hnot : s(.inl z, .inr α₀) ∉ (T.uniquePath (.inl z) (.inr β)).edges := fun hm ↦ by
    have hsupp := (T.uniquePath (.inl z) (.inr β)).snd_mem_support_of_mem_edges hm
    rcases T.eq_endpoints_of_inr_mem_support (T.uniquePath_isPath (.inl z) (.inr β)) hsupp with
      h1 | h2
    · exact Sum.inl_ne_inr h1.symm
    · exact hα₀_ne (Sum.inr.inj h2)
  rcases T.adj_uniquePath_dichotomy h₀ (.inr β) with ⟨_, _, h1, _⟩ | ⟨hwalk, _, _, _⟩
  · exact (hnot h1).elim
  · exact hwalk

private theorem xVal_inr_eq_pathBigQ_mul_xHatVal_inl {T : DecoratedTree V A} {α₀ β : A} {z : V}
    (h₀ : T.graph.Adj (.inl z) (.inr α₀)) (hα₀_ne : α₀ ≠ β) :
    T.xVal (.inr α₀) β (Sum.inr_injective.ne hα₀_ne) =
      T.pathBigQ (T.uniquePath (.inr α₀) (.inr β)) (.inl z) *
        T.xHatVal (.inl z) β Sum.inl_ne_inr := by
  rw [T.xVal_eq_adjBigQ_mul_xHatVal, T.adjBigQ_inr, one_mul,
    T.xHatVal_eq_f_mul_pathQStar, T.xHatVal_eq_f_mul_pathQStar]
  let q := T.uniquePath (.inl z) (.inr β)
  let p := T.uniquePath (.inr α₀) (.inr β)
  have hp_eq : p = .cons h₀.symm q := uniquePath_inr_cons_of_adj h₀ hα₀_ne
  have hq_pos : 0 < q.length :=
    SimpleGraph.Walk.not_nil_iff_lt_length.mp (SimpleGraph.Walk.not_nil_of_ne Sum.inl_ne_inr)
  have hp_len : p.length = q.length + 1 := by rw [hp_eq, SimpleGraph.Walk.length_cons]
  have hIoo : Finset.Ioo 0 p.length = insert 1 ((Finset.Ioo 0 q.length).image (· + 1)) := by
    ext i; simp only [Finset.mem_Ioo, Finset.mem_insert, Finset.mem_image, hp_len]
    exact ⟨fun ⟨h1, h2⟩ ↦ if h3 : i = 1 then Or.inl h3 else Or.inr ⟨i - 1, ⟨by omega, by omega⟩,
      by omega⟩, fun h ↦ by rcases h with rfl | ⟨j, ⟨_, _⟩, rfl⟩ <;> omega⟩
  have h1_not : (1 : ℕ) ∉ (Finset.Ioo 0 q.length).image (· + 1) := by
    simp only [Finset.mem_image, Finset.mem_Ioo]; rintro ⟨j, ⟨_, _⟩, _⟩; omega
  have hprod : T.pathQStar p = T.pathBigQ p (.inl z) * T.pathQStar q := by
    rw [T.pathQStar_def, T.pathQStar_def]
    change (∏ i ∈ Finset.Ioo 0 p.length, T.pathBigQ p (p.getVert i)) =
      T.pathBigQ p (.inl z) * ∏ j ∈ Finset.Ioo 0 q.length, T.pathBigQ q (q.getVert j)
    rw [hIoo, Finset.prod_insert h1_not, Finset.prod_image (fun _ _ _ _ h ↦ by omega)]
    have hv1 : p.getVert 1 = .inl z := by
      rw [hp_eq, SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero]
    rw [hv1]; congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ioo] at hj
    have hvj : p.getVert (j + 1) = q.getVert j := by rw [hp_eq, SimpleGraph.Walk.getVert_cons_succ]
    rw [hvj, T.pathBigQ_eq_prod_neighbors, T.pathBigQ_eq_prod_neighbors]
    refine Finset.prod_congr (Finset.ext fun w ↦ ?_) (fun _ _ ↦ rfl)
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hp_eq, SimpleGraph.Walk.edges_cons,
      List.mem_cons, not_or]
    refine ⟨fun hw ↦ hw.2, fun hw ↦ ⟨fun heq ↦ ?_, hw⟩⟩
    have hmem_z : (.inl z : V ⊕ A) ∈ s(q.getVert j, w.1) := by
      rw [heq]; exact Sym2.mem_mk_right _ _
    rcases Sym2.mem_iff.mp hmem_z with hz1 | hz2
    · have hp_q : q.IsPath := T.uniquePath_isPath _ _
      have hinj := @List.Nodup.getElem_inj_iff _ _ hp_q.support_nodup
        0 (by rw [SimpleGraph.Walk.length_support]; omega)
        j (by rw [SimpleGraph.Walk.length_support]; omega)
      rw [SimpleGraph.Walk.support_getElem_eq_getVert,
        SimpleGraph.Walk.support_getElem_eq_getVert, q.getVert_zero] at hinj
      exact hj.1.ne (hinj.mp hz1)
    · have hα_mem : (.inr α₀ : V ⊕ A) ∈ s(q.getVert j, w.1) := by
        rw [heq]; exact Sym2.mem_mk_left _ _
      rcases Sym2.mem_iff.mp hα_mem with hα1 | hα2
      · obtain ⟨u, hu⟩ := T.exists_inl_getVert_of_isPath (T.uniquePath_isPath _ _) hj.1 hj.2
        exact Sum.inl_ne_inr (hu.symm.trans hα1.symm)
      · exact Sum.inl_ne_inr (hz2.trans hα2.symm)
  rw [hprod]; ring

private theorem mem_arrowDirCompl_goodPair_iff {T : DecoratedTree V A} {z : V} {v : V ⊕ A}
    (h : T.IsGoodPair z v) (β : A) :
    β ∈ T.arrowDirCompl (.inl z) s(.inl z, v) ↔
      T.graph.Adj (.inl z) (.inr β) ∧ (.inr β : V ⊕ A) ≠ v ∧ β ≠ h.zeroArrow := by
  rw [T.mem_arrowDirCompl]
  refine ⟨fun ⟨hβ_nz, hβ_not⟩ ↦ ?_, fun ⟨hadj_β, hne_v, hne_α₀⟩ ↦ ?_⟩
  · have hα₀_ne : h.zeroArrow ≠ β := fun heq ↦
      T.mem_nonZeroArrows.mp hβ_nz (heq ▸ T.mem_zeroArrows.mp h.zeroArrow_mem_zeroArrows)
    let q := T.uniquePath (.inl z) (.inr β)
    have hnil : ¬q.Nil := SimpleGraph.Walk.not_nil_of_ne Sum.inl_ne_inr
    have hsnd_adj : T.graph.Adj (.inl z) q.snd := q.adj_snd hnil
    have hsnd_ne_v : q.snd ≠ v := fun hv ↦ hβ_not (hv ▸
      (q.edge_firstDart hnil ▸ List.mem_map_of_mem (q.firstDart_mem_darts hnil)))
    have hsnd_ne_α₀ : q.snd ≠ .inr h.zeroArrow := fun hα ↦ by
      have hsupp : (.inr h.zeroArrow : V ⊕ A) ∈ q.support := hα ▸ q.getVert_mem_support 1
      rcases T.eq_endpoints_of_inr_mem_support (T.uniquePath_isPath _ _) hsupp with h1 | h2
      · exact Sum.inl_ne_inr h1.symm
      · exact hα₀_ne (Sum.inr.inj h2)
    obtain ⟨γ, hγ_eq, _, _⟩ := h.other_neighbor hsnd_adj hsnd_ne_v hsnd_ne_α₀
    have hγ_supp : (.inr γ : V ⊕ A) ∈ q.support := hγ_eq ▸ q.getVert_mem_support 1
    rcases T.eq_endpoints_of_inr_mem_support (T.uniquePath_isPath _ _) hγ_supp with h1 | h2
    · exact (Sum.inl_ne_inr h1.symm).elim
    · have hβ_snd : (.inr β : V ⊕ A) = q.snd := h2.symm.trans hγ_eq.symm
      exact ⟨hβ_snd ▸ hsnd_adj, hβ_snd ▸ hsnd_ne_v, hα₀_ne.symm⟩
  · obtain ⟨γ, hγ_eq, hγ_f, _⟩ := h.other_neighbor hadj_β hne_v (Sum.inr_injective.ne hne_α₀)
    cases Sum.inr.inj hγ_eq
    refine ⟨T.mem_nonZeroArrows.mpr (by omega), ?_⟩
    rw [T.uniquePath_adj hadj_β, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
      List.mem_singleton]
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hne_v h2.symm
    · exact Sum.inl_ne_inr h1

/-- For any good pair `(z, v)`, the dead-end arrow `α₀ = h.zeroArrow` has multiplicity `0`:
$N_{\alpha_0} = q(e, z)(\delta_z - 2) + p(z, e) = 0$. -/
theorem IsGoodPair.mult_zeroArrow_eq_zero {T : DecoratedTree V A} {z : V} {v : V ⊕ A}
    (h : T.IsGoodPair z v) : T.mult (.inr h.zeroArrow) = 0 := by
  classical
  let α₀ := h.zeroArrow
  have hα₀_zero : α₀ ∈ T.zeroArrows := h.zeroArrow_mem_zeroArrows
  have h₀ : T.graph.Adj (.inl z) (.inr α₀) := h.adj_zeroArrow
  rw [T.mult_eq_sum_nonZeroArrows (T.isZeroCell_inr.mpr hα₀_zero)]
  have hpart : T.nonZeroArrows =
      T.arrowDir (.inl z) s(.inl z, v) ∪ T.arrowDirCompl (.inl z) s(.inl z, v) := by
    ext β; simp only [Finset.mem_union, T.mem_arrowDir, T.mem_arrowDirCompl]; tauto
  have hdisj : Disjoint (T.arrowDir (.inl z) s(.inl z, v))
      (T.arrowDirCompl (.inl z) s(.inl z, v)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (T.mem_arrowDirCompl.mp h2).2 (T.mem_arrowDir.mp h1).2
  let g : A → ℤ := fun β ↦ if hne : (.inr α₀ : V ⊕ A) ≠ .inr β then T.xVal (.inr α₀) β hne else 0
  have hsum_eq : (∑ β ∈ T.nonZeroArrows.attach,
      T.xVal (.inr α₀) β.1 (T.ne_inr_of_isZeroCell_of_mem_nonZeroArrows
        (T.isZeroCell_inr.mpr hα₀_zero) β.2)) = ∑ β ∈ T.nonZeroArrows, g β := by
    rw [← Finset.sum_attach T.nonZeroArrows g]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hne := T.ne_inr_of_isZeroCell_of_mem_nonZeroArrows (T.isZeroCell_inr.mpr hα₀_zero) β.2
    exact (dite_eq_left_iff.mpr fun hc ↦ (hc hne).elim).symm
  rw [hsum_eq, hpart, Finset.sum_union hdisj]
  have hsum_dir : (∑ β ∈ T.arrowDir (.inl z) s(.inl z, v), g β) = T.pVal (.inl z) s(.inl z, v) := by
    rw [T.pVal_def, ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    obtain ⟨hβ_nz, hβ_edge⟩ := T.mem_arrowDir.mp β.2
    have hα₀_ne : α₀ ≠ β.1 := fun heq ↦
      T.mem_nonZeroArrows.mp hβ_nz (heq ▸ T.mem_zeroArrows.mp hα₀_zero)
    have hne : (.inr α₀ : V ⊕ A) ≠ .inr β.1 := Sum.inr_injective.ne hα₀_ne
    have hg : g β.1 = T.xVal (.inr α₀) β.1 hne := dite_eq_left_iff.mpr fun hc ↦ (hc hne).elim
    rw [hg, xVal_inr_eq_pathBigQ_mul_xHatVal_inl h₀ hα₀_ne]
    have hp_eq := uniquePath_inr_cons_of_adj h₀ hα₀_ne
    have hbig1 : T.pathBigQ (T.uniquePath (.inr α₀) (.inr β.1)) (.inl z) = 1 := by
      rw [T.pathBigQ_eq_prod_neighbors]
      refine Finset.prod_eq_one fun w hw ↦ ?_
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hw
      have hw_v : w.1 ≠ v := fun hv ↦ hw (by
        rw [hp_eq, SimpleGraph.Walk.edges_cons]; exact List.mem_cons_of_mem _ (hv ▸ hβ_edge))
      have hw_α₀ : w.1 ≠ .inr α₀ := fun hα ↦ hw (by
        rw [hp_eq, SimpleGraph.Walk.edges_cons, hα, Sym2.eq_swap]; exact List.mem_cons_self)
      obtain ⟨γ, hγ_eq, _, hγ_dec⟩ := h.other_neighbor w.2 hw_v hw_α₀
      have hadj_γ : T.graph.Adj (.inl z) (.inr γ) := hγ_eq ▸ w.2
      exact (T.adjDec_congr rfl hγ_eq w.2 hadj_γ).trans (hγ_dec hadj_γ)
    rw [hbig1, one_mul]
  let Nrest := ((Set.toFinite (T.graph.neighborSet (.inl z))).toFinset.erase v).erase (.inr α₀)
  have hsum_compl : (∑ β ∈ T.arrowDirCompl (.inl z) s(.inl z, v), g β) =
      T.adjDec h.adj * ((T.valency (.inl z) : ℤ) - 2) := by
    have hbij : (∑ β ∈ T.arrowDirCompl (.inl z) s(.inl z, v), g β) =
        ∑ _w ∈ Nrest, T.adjDec h.adj := by
      refine Finset.sum_bij (fun β _ ↦ .inr β)
        (fun β hβ ↦ by
          obtain ⟨hadj_β, hne_v, hne_α₀⟩ := (mem_arrowDirCompl_goodPair_iff h β).mp hβ
          rw [Finset.mem_erase, Finset.mem_erase, Set.Finite.mem_toFinset,
            SimpleGraph.mem_neighborSet]
          exact ⟨Sum.inr_injective.ne hne_α₀, hne_v, hadj_β⟩)
        (fun _ _ _ _ heq ↦ Sum.inr.inj heq)
        (fun w hw ↦ by
          rw [Finset.mem_erase, Finset.mem_erase, Set.Finite.mem_toFinset,
            SimpleGraph.mem_neighborSet] at hw
          obtain ⟨γ, rfl, _, _⟩ := h.other_neighbor hw.2.2 hw.2.1 hw.1
          exact ⟨γ, (mem_arrowDirCompl_goodPair_iff h γ).mpr
            ⟨hw.2.2, hw.2.1, fun heq ↦ hw.1 (congrArg Sum.inr heq)⟩, rfl⟩)
        (fun β hβ ↦ by
          obtain ⟨hadj_β, hne_v, hne_α₀⟩ := (mem_arrowDirCompl_goodPair_iff h β).mp hβ
          obtain ⟨γ, hγ_eq, hγ_f, _⟩ :=
            h.other_neighbor hadj_β hne_v (Sum.inr_injective.ne hne_α₀)
          cases Sum.inr.inj hγ_eq
          have hne : (.inr α₀ : V ⊕ A) ≠ .inr β := Sum.inr_injective.ne hne_α₀.symm
          have hg : g β = T.xVal (.inr α₀) β hne := dite_eq_left_iff.mpr fun hc ↦ (hc hne).elim
          have hq_adj := T.uniquePath_adj hadj_β
          have hxhat1 : T.xHatVal (.inl z) β Sum.inl_ne_inr = 1 := by
            rw [T.xHatVal_eq_f_mul_pathQStar, hγ_f, one_mul, T.pathQStar_def, hq_adj]; rfl
          rw [hg, xVal_inr_eq_pathBigQ_mul_xHatVal_inl h₀ hne_α₀.symm, hxhat1, mul_one,
            T.pathBigQ_eq_prod_neighbors]
          have hp_eq : T.uniquePath (.inr α₀) (.inr β) = .cons h₀.symm (.cons hadj_β .nil) :=
            (uniquePath_inr_cons_of_adj h₀ hne_α₀.symm).trans (congrArg _ hq_adj)
          let Sw := (Set.toFinite { w : { w : V ⊕ A // T.graph.Adj (.inl z) w } |
            s(.inl z, w.1) ∉ (T.uniquePath (.inr α₀) (.inr β)).edges }).toFinset
          have hv_mem : (⟨v, h.adj⟩ : { w : V ⊕ A // T.graph.Adj (.inl z) w }) ∈ Sw := by
            rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; dsimp only
            rw [hp_eq, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_cons,
              SimpleGraph.Walk.edges_nil, List.mem_cons, List.mem_singleton, not_or]
            refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
            · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact Sum.inl_ne_inr h1
              · exact h.inr_zeroArrow_ne h2.symm
            · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact hne_v h2.symm
              · exact Sum.inl_ne_inr h1
          rw [← Finset.mul_prod_erase Sw (fun w ↦ T.adjDec w.2) hv_mem]
          suffices h1 : (∏ w ∈ Sw.erase ⟨v, h.adj⟩, T.adjDec w.2) = 1 by rw [h1, mul_one]
          refine Finset.prod_eq_one fun w hw ↦ ?_
          obtain ⟨hw_ne_v, hw_Sw⟩ := Finset.mem_erase.mp hw
          rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hw_Sw
          have hw_v : w.1 ≠ v := fun hv ↦ hw_ne_v (Subtype.ext hv)
          have hw_α₀ : w.1 ≠ .inr α₀ := fun hα ↦ hw_Sw (by
            rw [hp_eq, SimpleGraph.Walk.edges_cons, hα, Sym2.eq_swap]; exact List.mem_cons_self)
          obtain ⟨δ, hδ_eq, _, hδ_dec⟩ := h.other_neighbor w.2 hw_v hw_α₀
          have hadj_δ : T.graph.Adj (.inl z) (.inr δ) := hδ_eq ▸ w.2
          exact (T.adjDec_congr rfl hδ_eq w.2 hadj_δ).trans (hδ_dec hadj_δ))
    rw [hbij, Finset.sum_const, nsmul_eq_mul, mul_comm]; congr 1
    let Nall := (Set.toFinite (T.graph.neighborSet (.inl z))).toFinset
    have hc1 : (Nall.erase v).card + 1 = Nall.card :=
      Finset.card_erase_add_one ((Set.Finite.mem_toFinset _).mpr h.adj)
    have hc2 : Nrest.card + 1 = (Nall.erase v).card := Finset.card_erase_add_one
      (Finset.mem_erase.mpr ⟨h.inr_zeroArrow_ne, (Set.Finite.mem_toFinset _).mpr h₀⟩)
    have hval : Nall.card = T.valency (.inl z) := by
      rw [T.valency_eq_ncard_neighborSet, ← Set.ncard_coe_finset Nall]; congr 1; ext x; simp [Nall]
    omega
  rw [hsum_dir, hsum_compl, add_comm]
  exact h.adjDec_mul_valency_sub_two_add_pVal

/-- Binder-explicit form of `IsGoodPair.mult_zeroArrow_eq_zero` for the unique `0`-arrow `α₀ ≠ v`
adjacent to `z`. -/
theorem IsGoodPair.mult_inr_eq_zero_of_mem_zeroArrows {T : DecoratedTree V A} {z : V} {v : V ⊕ A}
    (h : T.IsGoodPair z v) {α₀ : A} (hα₀ : α₀ ∈ T.zeroArrows) (hne : (.inr α₀ : V ⊕ A) ≠ v)
    (hadj : T.graph.Adj (.inl z) (.inr α₀)) : T.mult (.inr α₀) = 0 := by
  rw [h.eq_zeroArrow_of_mem_zeroArrows hα₀ hne hadj]; exact h.mult_zeroArrow_eq_zero

/-- For any good pair `(z, v)`, the vertex `z` has multiplicity $N_z = 0$. -/
theorem IsGoodPair.mult_eq_zero {T : DecoratedTree V A} {z : V} {v : V ⊕ A}
    (h : T.IsGoodPair z v) : T.mult (.inl z) = 0 := by
  rw [T.mult_inl_eq_adjDec_mul_mult_inr h.adj_zeroArrow h.zeroArrow_mem_zeroArrows,
    h.mult_zeroArrow_eq_zero, mul_zero]

/-- For any good pair `(z, v)`, the combined contribution of `z` and `h.zeroArrow` to
$M(\mathcal{T})$ vanishes: $-N_z(\delta_z - 2) - N_{\alpha_0}(\delta_{\alpha_0} - 2) = 0$. -/
theorem IsGoodPair.M_contrib_eq_zero {T : DecoratedTree V A} {z : V} {v : V ⊕ A}
    (h : T.IsGoodPair z v) :
    -T.mult (.inl z) * ((T.valency (.inl z) : ℤ) - 2) -
      T.mult (.inr h.zeroArrow) * ((T.valency (.inr h.zeroArrow) : ℤ) - 2) = 0 := by
  rw [h.mult_eq_zero, h.mult_zeroArrow_eq_zero]; ring

/-- For any good pair `(z, v)`, $M(\mathcal{T})$ equals the sum over
$(\mathcal{V} \cup \mathcal{A}_0) \setminus \{z, \alpha_0\}$. -/
theorem IsGoodPair.M_eq_neg_sum_erase [DecidableEq (V ⊕ A)] {T : DecoratedTree V A} {z : V}
    {v : V ⊕ A} (h : T.IsGoodPair z v) :
    T.M = -∑ w ∈ (T.zeroCells.erase (.inl z)).erase (.inr h.zeroArrow),
      T.mult w * ((T.valency w : ℤ) - 2) := by
  have hz_mem : (.inl z : V ⊕ A) ∈ T.zeroCells := T.mem_zeroCells.mpr (T.isZeroCell_inl z)
  have hα_mem : (.inr h.zeroArrow : V ⊕ A) ∈ T.zeroCells.erase (.inl z) :=
    Finset.mem_erase.mpr ⟨Sum.inr_ne_inl,
      T.mem_zeroCells.mpr (T.isZeroCell_inr.mpr h.zeroArrow_mem_zeroArrows)⟩
  rw [T.M_def, ← Finset.add_sum_erase _ _ hz_mem, h.mult_eq_zero, zero_mul, zero_add,
    ← Finset.add_sum_erase _ _ hα_mem, h.mult_zeroArrow_eq_zero, zero_mul, zero_add]

end GoodPairs

/-! ### Leaf attachment graph helpers for edge splitting -/

section LeafAttachmentHelpers

/-- Attach a family `L` of leaf vertices to a base vertex `z₀` of a simple graph `G₀`. -/
@[expose] def attachLeaves {X L : Type*} (G₀ : SimpleGraph X) (z₀ : X) : SimpleGraph (X ⊕ L) where
  Adj a b :=
    match a, b with
    | .inl x, .inl y => G₀.Adj x y
    | .inl x, .inr _ => x = z₀
    | .inr _, .inl y => y = z₀
    | .inr _, .inr _ => False
  symm := ⟨fun a b h ↦ by
    rcases a with x | l <;> rcases b with y | l'
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun a h ↦ by rcases a with x | l <;> [exact G₀.loopless.irrefl x h; exact h]⟩

@[simp] theorem attachLeaves_adj_inl_inl {X L : Type*} (G₀ : SimpleGraph X) (z₀ x y : X) :
    (attachLeaves (L := L) G₀ z₀).Adj (.inl x) (.inl y) ↔ G₀.Adj x y := Iff.rfl

@[simp] theorem attachLeaves_adj_inl_inr {X L : Type*} (G₀ : SimpleGraph X) (z₀ x : X) (l : L) :
    (attachLeaves (L := L) G₀ z₀).Adj (.inl x) (.inr l) ↔ x = z₀ := Iff.rfl

@[simp] theorem attachLeaves_adj_inr_inl {X L : Type*} (G₀ : SimpleGraph X) (z₀ y : X) (l : L) :
    (attachLeaves (L := L) G₀ z₀).Adj (.inr l) (.inl y) ↔ y = z₀ := Iff.rfl

@[simp] theorem attachLeaves_adj_inr_inr {X L : Type*} (G₀ : SimpleGraph X) (z₀ : X) (l l' : L) :
    ¬(attachLeaves (L := L) G₀ z₀).Adj (.inr l) (.inr l') := id

private def attachLeavesInlHom {X : Type*} (L : Type*) (G₀ : SimpleGraph X) (z₀ : X) :
    G₀ →g attachLeaves (L := L) G₀ z₀ :=
  ⟨Sum.inl, fun h ↦ h⟩

/-- Attaching any family `L` of leaves to a vertex `z₀` of a tree preserves unique paths. -/
theorem attachLeaves_is_tree {X L : Type*} (G₀ : SimpleGraph X) (z₀ : X)
    (hG₀ : ∀ x y : X, ∃! p : G₀.Walk x y, p.IsPath) :
    ∀ a b : X ⊕ L, ∃! p : (attachLeaves (L := L) G₀ z₀).Walk a b, p.IsPath := by
  obtain ⟨hconn₀, hacyc₀⟩ := (existsUnique_isPath_iff_preconnected_and_isAcyclic G₀).mp hG₀
  rw [existsUnique_isPath_iff_preconnected_and_isAcyclic]
  refine ⟨?_, ?_⟩
  · have hfrom_z₀ : ∀ a : X ⊕ L, (attachLeaves (L := L) G₀ z₀).Reachable (.inl z₀) a := by
      rintro (x | l)
      · obtain ⟨w⟩ := hconn₀ z₀ x; exact ⟨w.map (attachLeavesInlHom L G₀ z₀)⟩
      · exact SimpleGraph.Adj.reachable
          (show (attachLeaves (L := L) G₀ z₀).Adj (.inl z₀) (.inr l) from rfl)
    exact fun a b ↦ (hfrom_z₀ a).symm.trans (hfrom_z₀ b)
  · intro a c hc
    have hno_leaf : ∀ l : L, (.inr l : X ⊕ L) ∉ c.support := by
      intro l hl
      by_cases ha_eq : a = .inr l
      · subst ha_eq
        have hlen : 3 ≤ c.length := hc.three_le_length
        cases c with
        | nil => simp at hlen
        | @cons _ b₁ _ h₁ r =>
          have hb₁ : b₁ = .inl z₀ := by
            cases b₁ with | inl x => exact congrArg Sum.inl h₁ | inr _ => cases h₁
          subst hb₁
          have hnil_r : ¬r.Nil := SimpleGraph.Walk.not_nil_iff_lt_length.mpr (by
            rw [SimpleGraph.Walk.length_cons] at hlen; omega)
          have hpen : r.penultimate = .inl z₀ := by
            have hadj2 := r.adj_penultimate hnil_r
            rcases h_p : r.penultimate with x | l' <;> rw [h_p] at hadj2
            · exact congrArg Sum.inl hadj2
            · cases hadj2
          have hlast : (r.lastDart hnil_r).edge ∈ r.edges :=
            List.mem_map_of_mem (r.lastDart_mem_darts hnil_r)
          rw [r.edge_lastDart hnil_r, hpen, Sym2.eq_swap] at hlast
          have hnd := hc.edges_nodup
          rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
          exact hnd.1 hlast
      · obtain ⟨p₁, p₂, rfl⟩ := SimpleGraph.Walk.mem_support_iff_exists_append.mp hl
        have hnil₁ : ¬p₁.Nil := SimpleGraph.Walk.not_nil_of_ne ha_eq
        have hnil₂ : ¬p₂.Nil := SimpleGraph.Walk.not_nil_of_ne (Ne.symm ha_eq)
        have hpen₁ : p₁.penultimate = .inl z₀ := by
          have hadj1 := p₁.adj_penultimate hnil₁
          rcases h_p : p₁.penultimate with x | l' <;> rw [h_p] at hadj1
          · exact congrArg Sum.inl hadj1
          · cases hadj1
        have hsnd₂ : p₂.snd = .inl z₀ := by
          have hadj2 := p₂.adj_snd hnil₂
          rcases h_s : p₂.snd with x | l' <;> rw [h_s] at hadj2
          · exact congrArg Sum.inl hadj2
          · cases hadj2
        have hm₁ : (p₁.lastDart hnil₁).edge ∈ p₁.edges :=
          List.mem_map_of_mem (p₁.lastDart_mem_darts hnil₁)
        rw [p₁.edge_lastDart hnil₁, hpen₁] at hm₁
        have hm₂ : (p₂.firstDart hnil₂).edge ∈ p₂.edges :=
          List.mem_map_of_mem (p₂.firstDart_mem_darts hnil₂)
        rw [p₂.edge_firstDart hnil₂, hsnd₂, Sym2.eq_swap] at hm₂
        have hnd := hc.edges_nodup
        rw [SimpleGraph.Walk.edges_append, List.nodup_append] at hnd
        exact hnd.2.2 _ hm₁ _ hm₂ rfl
    have hlift : ∀ (u w : X ⊕ L) (r : (attachLeaves (L := L) G₀ z₀).Walk u w),
        (∀ t ∈ r.support, ∀ l : L, t ≠ .inr l) →
        ∀ (u₀ w₀ : X) (hu : u = .inl u₀) (hw : w = .inl w₀),
          ∃ r₀ : G₀.Walk u₀ w₀, r.copy hu hw = r₀.map (attachLeavesInlHom L G₀ z₀) := by
      intro u w r
      induction r with
      | nil =>
        intro _ u₀ w₀ hu hw
        cases Sum.inl.inj (hu.symm.trans hw)
        subst hu
        exact ⟨.nil, rfl⟩
      | @cons u₁ m w₁ hm r' ih =>
        intro hsupp u₀ w₀ hu hw
        subst hu hw
        cases m with
        | inl m₀ =>
          obtain ⟨r₀, hr₀⟩ := ih
            (fun t ht l ↦ hsupp t (List.mem_cons_of_mem _ ht) l) m₀ w₀ rfl rfl
          exact ⟨.cons hm r₀, congrArg (SimpleGraph.Walk.cons hm) hr₀⟩
        | inr l =>
          exact (hsupp (.inr l) (List.mem_cons_of_mem _ r'.start_mem_support) l rfl).elim
    cases a with
    | inl a₀ =>
      obtain ⟨c₀, hc₀_eq⟩ := hlift (.inl a₀) (.inl a₀) c
        (fun t ht l heq ↦ hno_leaf l (heq ▸ ht)) a₀ a₀ rfl rfl
      change c = c₀.map (attachLeavesInlHom L G₀ z₀) at hc₀_eq
      subst hc₀_eq
      have hc' : (c₀.map (attachLeavesInlHom L G₀ z₀)).IsCycle := hc
      refine hacyc₀ c₀ ⟨⟨⟨?_⟩, fun hnil ↦ hc'.ne_nil (by cases hnil; rfl)⟩, ?_⟩
      · have hnd_e := hc'.edges_nodup
        rw [SimpleGraph.Walk.edges_map] at hnd_e
        exact hnd_e.of_map _
      · have hnd := hc'.support_nodup
        rw [SimpleGraph.Walk.support_map, ← List.map_tail] at hnd
        exact hnd.of_map _
    | inr l => exact hno_leaf l c.start_mem_support

/-- Reassociation equivalence between `((W ⊕ Unit) ⊕ (B ⊕ L))` and `((W ⊕ (B ⊕ Unit)) ⊕ L)` used
to relate `splitLeft` cells to `cutBranch` cells with attached leaves. -/
@[expose] def splitCellEquiv {W B L : Type*} : ((W ⊕ Unit) ⊕ (B ⊕ L)) ≃ ((W ⊕ (B ⊕ Unit)) ⊕ L) where
  toFun
    | .inl (.inl v) => .inl (.inl v)
    | .inl (.inr ()) => .inl (.inr (.inr ()))
    | .inr (.inl α) => .inl (.inr (.inl α))
    | .inr (.inr γ) => .inr γ
  invFun
    | .inl (.inl v) => .inl (.inl v)
    | .inl (.inr (.inl α)) => .inr (.inl α)
    | .inl (.inr (.inr ())) => .inl (.inr ())
    | .inr γ => .inr (.inr γ)
  left_inv x := by rcases x with (v | ⟨⟩) | (α | γ) <;> rfl
  right_inv y := by rcases y with (v | (α | ⟨⟩)) | γ <;> rfl

@[simp] theorem splitCellEquiv_inl_inl {W B L : Type*} (v : W) :
    (splitCellEquiv : ((W ⊕ Unit) ⊕ (B ⊕ L)) ≃ _) (.inl (.inl v)) = .inl (.inl v) := rfl

@[simp] theorem splitCellEquiv_inl_inr {W B L : Type*} (u : Unit) :
    (splitCellEquiv : ((W ⊕ Unit) ⊕ (B ⊕ L)) ≃ _) (.inl (.inr u)) = .inl (.inr (.inr ())) := rfl

@[simp] theorem splitCellEquiv_inr_inl {W B L : Type*} (α : B) :
    (splitCellEquiv : ((W ⊕ Unit) ⊕ (B ⊕ L)) ≃ _) (.inr (.inl α)) = .inl (.inr (.inl α)) := rfl

@[simp] theorem splitCellEquiv_inr_inr {W B L : Type*} (γ : L) :
    (splitCellEquiv : ((W ⊕ Unit) ⊕ (B ⊕ L)) ≃ _) (.inr (.inr γ)) = .inr γ := rfl

/-- Injectivity of `Sym2.map f` for an injective function `f`. -/
theorem sym2_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro a b h; induction a with | h a₁ a₂ => induction b with | h b₁ b₂ =>
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hf h1, hf h2]
  · rw [hf h1, hf h2, Sym2.eq_swap]

end LeafAttachmentHelpers

end DecoratedTree

end Papers.arxiv_2409_11559
