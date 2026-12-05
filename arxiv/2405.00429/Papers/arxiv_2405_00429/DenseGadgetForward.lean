module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katarzyna Paluch, Mateusz Wasylkiewicz,
   "Clique-free t-matchings in degree-bounded graphs", arXiv:2405.00429 (v1),
   https://arxiv.org/abs/2405.00429v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00429.DenseGadgetSlices

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Forward Reduction: $K^p_2$-Covering Co-Matchings to $(l, b)$-Matchings ($q = 2$)

This module formalizes the forward optimality reduction (`thm:partite-2-opt-to-matching` upper
bound) transforming any $K^p_2$-covering co-$(2p-2)$-matching of a $(2p-2)$-bounded graph $G$
($p \ge 3$) under $K^p_2$-vertex-induced edge weights into an $(l, b)$-matching of
`denseAuxGraph G p w` of at most equal weight, from Paluch and Wasylkiewicz (`arXiv:2405.00429v1`).

## Main declarations

- `Papers.arxiv_2405_00429.edgeDegree_two_erase_insert_sym`,
  `Papers.arxiv_2405_00429.isDenseGadgetChoice_comm`,
  `Papers.arxiv_2405_00429.exists_denseGadget_of_good_adj`.
- `Papers.arxiv_2405_00429.DenseCoveringRes`,
  `Papers.arxiv_2405_00429.denseCoveringRes_def`,
  `Papers.arxiv_2405_00429.denseCoveringRes_iff`,
  `Papers.arxiv_2405_00429.denseCoveringRes_of_choice`,
  `Papers.arxiv_2405_00429.active_dense_covering_to_gadget`,
  `Papers.arxiv_2405_00429.dense_covering_to_matching_le`.

## Source correspondence

`partite.tex` (Subsection 5.2, proof of
`thm:partite-2-opt-to-matching`) (`arXiv:2405.00429v1`). All results are proved under standard
Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_00429

open SimpleGraph PaperLib.SimpleGraph Graph Finset

/-! ### 1. Forward Reduction: $K^p_2$-Covering Co-Matchings to $(l, b)$-Matchings -/

section CoveringToMatching

variable {V : Type*}

/-- Replacing two disjoint edges `s(u, v)` and `s(c_A, v')` by `s(v, v')` decreases
`edgeDegree` at `c_A` and `u` by `1` each while preserving `edgeDegree` at all other vertices. -/
theorem edgeDegree_two_erase_insert_sym [DecidableEq V] {E : Finset (Sym2 V)}
    {u v v' c_A : V} (he₁ : s(u, v) ∈ E) (he₂ : s(c_A, v') ∈ E) (hne₁₂ : s(u, v) ≠ s(c_A, v'))
    (hvv'_not : s(v, v') ∉ E) (huv : u ≠ v) (hcv' : c_A ≠ v') (huc : u ≠ c_A) (hvc : v ≠ c_A)
    (hv'v : v' ≠ v) (huv' : u ≠ v') (x : V) :
    SimpleGraph.edgeDegree (insert s(v, v') ((E.erase s(u, v)).erase s(c_A, v'))) x +
      ((if x = c_A then 1 else 0) + (if x = u then 1 else 0)) =
      SimpleGraph.edgeDegree E x := by
  have he₂' : s(c_A, v') ∈ E.erase s(u, v) := Finset.mem_erase.mpr ⟨hne₁₂.symm, he₂⟩
  have hnot : s(v, v') ∉ (E.erase s(u, v)).erase s(c_A, v') :=
    fun hm ↦ hvv'_not (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
  rw [edgeDegree_insert_of_notMem hnot x, edgeDegree_erase_of_mem he₂' x,
    edgeDegree_erase_of_mem he₁ x]
  by_cases hxu : x = u
  · subst hxu
    have hpos := edgeDegree_pos_iff.mpr ⟨s(x, v), he₁, Sym2.mem_mk_left _ _⟩
    have n1 : x ∉ s(v, v') := by simp [Sym2.mem_iff, huv, huv']
    have n2 : x ∉ s(c_A, v') := by simp [Sym2.mem_iff, huc, huv']
    simp [huc, n1, n2] at hpos ⊢; omega
  · by_cases hxc : x = c_A
    · have hpos := edgeDegree_pos_iff.mpr ⟨s(c_A, v'), he₂, Sym2.mem_mk_left _ _⟩
      have n1 : c_A ∉ s(v, v') := by simp [Sym2.mem_iff, hvc.symm, hcv']
      have n2 : c_A ∉ s(u, v) := by simp [Sym2.mem_iff, huc.symm, hvc.symm]
      rw [hxc]; simp [huc.symm, n1, n2] at hpos ⊢; omega
    · by_cases hxv : x = v
      · subst hxv
        have hpos := edgeDegree_pos_iff.mpr ⟨s(u, x), he₁, Sym2.mem_mk_right _ _⟩
        have n2 : x ∉ s(c_A, v') := by simp [Sym2.mem_iff, hxc, hv'v.symm]
        simp [hxu, hxc, n2] at hpos ⊢; omega
      · by_cases hxv' : x = v'
        · subst hxv'
          have hpos := edgeDegree_pos_iff.mpr ⟨s(c_A, x), he₂, Sym2.mem_mk_right _ _⟩
          have n2 : x ∉ s(u, v) := by simp [Sym2.mem_iff, hxu, hxv]
          simp [hxu, hxc, n2] at hpos ⊢; omega
        · have n1 : x ∉ s(v, v') := by simp [Sym2.mem_iff, hxv, hxv']
          have n2 : x ∉ s(c_A, v') := by simp [Sym2.mem_iff, hxc, hxv']
          have n3 : x ∉ s(u, v) := by simp [Sym2.mem_iff, hxu, hxv]
          simp [hxu, hxc, n1, n2, n3]

variable {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  {p : ℕ} {w : Sym2 V → ℝ}

private lemma exists_perfectMatching_even_clique :
    ∀ (k : ℕ) {S : Finset V}, S.card = 2 * k → G.IsClique (S : Set V) →
      ∃ P : Finset (Sym2 V), P ⊆ inducedEdges G S ∧ ∀ x ∈ S, SimpleGraph.edgeDegree P x = 1
  | 0, S, hcard, _ => by
      rw [Nat.mul_zero, Finset.card_eq_zero] at hcard; subst hcard
      exact ⟨∅, Finset.empty_subset _, fun _ hx ↦ nomatch hx⟩
  | k + 1, S, hcard, hcl => by
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      let S' := (S.erase u).erase v
      have hcard' : S'.card = 2 * k := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv⟩),
          Finset.card_erase_of_mem hu] at *; omega
      have hsub' : S' ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      obtain ⟨P', hP'sub, hP'deg⟩ := exists_perfectMatching_even_clique k hcard'
        (hcl.subset (Finset.coe_subset.mpr hsub'))
      have hnot : s(u, v) ∉ P' := fun hm ↦ (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase
        ((mk_mem_inducedEdges.mp (hP'sub hm)).2.1))) rfl
      refine ⟨insert s(u, v) P', Finset.insert_subset
        (mk_mem_inducedEdges.mpr ⟨hcl hu hv huv, hu, hv⟩)
        (hP'sub.trans fun _ he ↦ mem_inducedEdges_iff.mpr ⟨(mem_inducedEdges_iff.mp he).1,
          fun z hz ↦ hsub' ((mem_inducedEdges_iff.mp he).2 z hz)⟩),
        fun x hx ↦ ?_⟩
      rw [edgeDegree_insert_of_notMem hnot x]
      by_cases hxu : x = u
      · subst hxu; rw [edgeDegree_eq_zero_of_subset_inducedEdges hP'sub
          (fun hm ↦ Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm) rfl)]; simp
      · by_cases hxv : x = v
        · subst hxv; rw [edgeDegree_eq_zero_of_subset_inducedEdges hP'sub
            (fun hm ↦ Finset.ne_of_mem_erase hm rfl)]; simp
        · have hxS' : x ∈ S' := Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hxu, hx⟩⟩
          simp [hP'deg x hxS', show x ∉ s(u, v) by simp [Sym2.mem_iff, hxu, hxv]]

/-- Symmetry of `IsDenseGadgetChoice` in its two half-edge endpoints. -/
theorem isDenseGadgetChoice_comm {A : Finset V} (hA : A ∈ activeDenseSets G p w)
    {F : Finset E(denseAuxGraph G p w)} {u₁ u₂ : V} (h : IsDenseGadgetChoice A hA F u₁ u₂) :
    IsDenseGadgetChoice A hA F u₂ u₁ := by
  rw [isDenseGadgetChoice_iff] at h ⊢
  exact ⟨h.1, h.2.1, by rw [h.2.2.1, add_comm], fun v ↦ by rw [h.2.2.2.1 v, add_comm], h.2.2.2.2⟩

/-- Existence of a dense-gadget slice realizing any adjacent pair `(u₁, u₂)` inside
`(A \ denseCore G p A) ∪ {c_A}`. -/
theorem exists_denseGadget_of_good_adj (hb : IsBoundedGraph G (2 * p - 2))
    {A : Finset V} (hA : A ∈ activeDenseSets G p w) {u₁ u₂ : V} (hadj : G.Adj u₁ u₂)
    (hu₁ : u₁ ∈ (A \ denseCore G p A) ∪ {activeDenseCenter G p w A hA})
    (hu₂ : u₂ ∈ (A \ denseCore G p A) ∪ {activeDenseCenter G p w A hA}) :
    ∃ F, IsDenseGadgetChoice A hA F u₁ u₂ := by
  have hAd := (mem_activeDenseSets_iff.mp hA).1; have hne := G.ne_of_adj hadj
  simp only [Finset.mem_union, Finset.mem_singleton] at hu₁ hu₂
  rcases hu₁ with hu₁s | rfl <;> rcases hu₂ with hu₂s | rfl
  · obtain ⟨c₁, hc₁, hm₁⟩ := exists_mem_denseNonCoreClasses_of_mem_sdiff hb hAd hu₁s
    obtain ⟨c₂, hc₂, hm₂⟩ := exists_mem_denseNonCoreClasses_of_mem_sdiff hb hAd hu₂s
    exact exists_denseGadget_twoClass hA hc₁ hc₂
      (fun h ↦ not_adj_of_mem_denseNonCoreClasses hb hAd hc₁ hm₁ (h ▸ hm₂) hadj) hm₁ hm₂
  · obtain ⟨c₁, hc₁, hm₁⟩ := exists_mem_denseNonCoreClasses_of_mem_sdiff hb hAd hu₁s
    obtain ⟨F, hF⟩ := exists_denseGadget_centerClass hA hc₁ hm₁
    exact ⟨F, isDenseGadgetChoice_comm hA hF⟩
  · obtain ⟨c₂, hc₂, hm₂⟩ := exists_mem_denseNonCoreClasses_of_mem_sdiff hb hAd hu₂s
    exact exists_denseGadget_centerClass hA hc₂ hm₂
  · exact absurd rfl hne

/-- Local forward-reduction invariant for an active dense set `A`: replacement original edges
`E'_A ⊆ inducedEdges G A` and gadget slice `Fd ⊆ denseGadgetAll A` matching gadget capacities,
not increasing weight relative to `E_A`, preserving non-core degrees, and keeping core degrees in
`[1, G.degree x]`. -/
def DenseCoveringRes (A : Finset V) (hA : A ∈ activeDenseSets G p w)
    (E_A E'_A : Finset (Sym2 V)) (Fd : Finset E(denseAuxGraph G p w)) : Prop :=
  E'_A ⊆ inducedEdges G A ∧ Fd ⊆ denseGadgetAll A ∧
  (∀ (c) (hc : c ∈ denseNonCoreClasses G p A),
    (denseAuxGraph G p w).edgeIncCard Fd (denseVertMk (.denseClassSub A hA c hc)) = 1) ∧
  (denseAuxGraph G p w).edgeIncCard Fd (denseVertMk (.denseCenterSub A hA)) = 2 ∧
  (denseAuxGraph G p w).edgeIncCard Fd (denseVertMk (.denseGlob A hA)) =
    (denseNonCoreClasses G p A).card ∧
  SimpleGraph.edgeSetWeight w E'_A +
    (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) Fd ≤
    SimpleGraph.edgeSetWeight w E_A ∧
  (∀ x, x ∉ denseCore G p A → SimpleGraph.edgeDegree E'_A x +
    (denseAuxGraph G p w).edgeIncCard Fd (denseVertMk (.orig x)) =
    SimpleGraph.edgeDegree E_A x) ∧
  (∀ x ∈ denseCore G p A,
    1 ≤ SimpleGraph.edgeDegree E'_A x +
      (denseAuxGraph G p w).edgeIncCard Fd (denseVertMk (.orig x)) ∧
    SimpleGraph.edgeDegree E'_A x +
      (denseAuxGraph G p w).edgeIncCard Fd (denseVertMk (.orig x)) ≤ G.degree x)

/-- Definitional unfolding of `DenseCoveringRes`. -/
theorem denseCoveringRes_def (A : Finset V) (hA : A ∈ activeDenseSets G p w)
    (E_A E'_A : Finset (Sym2 V)) (Fd : Finset E(denseAuxGraph G p w)) :
    DenseCoveringRes A hA E_A E'_A Fd =
      (E'_A ⊆ inducedEdges G A ∧ Fd ⊆ denseGadgetAll A ∧
      (∀ (c) (hc : c ∈ denseNonCoreClasses G p A),
        (denseAuxGraph G p w).edgeIncCard Fd (denseVertMk (.denseClassSub A hA c hc)) = 1) ∧
      (denseAuxGraph G p w).edgeIncCard Fd (denseVertMk (.denseCenterSub A hA)) = 2 ∧
      (denseAuxGraph G p w).edgeIncCard Fd (denseVertMk (.denseGlob A hA)) =
        (denseNonCoreClasses G p A).card ∧
      SimpleGraph.edgeSetWeight w E'_A +
        (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) Fd ≤
        SimpleGraph.edgeSetWeight w E_A ∧
      (∀ x, x ∉ denseCore G p A → SimpleGraph.edgeDegree E'_A x +
        (denseAuxGraph G p w).edgeIncCard Fd (denseVertMk (.orig x)) =
        SimpleGraph.edgeDegree E_A x) ∧
      (∀ x ∈ denseCore G p A,
        1 ≤ SimpleGraph.edgeDegree E'_A x +
          (denseAuxGraph G p w).edgeIncCard Fd (denseVertMk (.orig x)) ∧
        SimpleGraph.edgeDegree E'_A x +
          (denseAuxGraph G p w).edgeIncCard Fd (denseVertMk (.orig x)) ≤ G.degree x)) := by
  unfold DenseCoveringRes; rfl

/-- Characterization of `DenseCoveringRes`. -/
@[simp] theorem denseCoveringRes_iff (A : Finset V) (hA : A ∈ activeDenseSets G p w)
    (E_A E'_A : Finset (Sym2 V)) (Fd : Finset E(denseAuxGraph G p w)) :
    DenseCoveringRes A hA E_A E'_A Fd ↔
      (E'_A ⊆ inducedEdges G A ∧ Fd ⊆ denseGadgetAll A ∧
      (∀ (c) (hc : c ∈ denseNonCoreClasses G p A),
        (denseAuxGraph G p w).edgeIncCard Fd (denseVertMk (.denseClassSub A hA c hc)) = 1) ∧
      (denseAuxGraph G p w).edgeIncCard Fd (denseVertMk (.denseCenterSub A hA)) = 2 ∧
      (denseAuxGraph G p w).edgeIncCard Fd (denseVertMk (.denseGlob A hA)) =
        (denseNonCoreClasses G p A).card ∧
      SimpleGraph.edgeSetWeight w E'_A +
        (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) Fd ≤
        SimpleGraph.edgeSetWeight w E_A ∧
      (∀ x, x ∉ denseCore G p A → SimpleGraph.edgeDegree E'_A x +
        (denseAuxGraph G p w).edgeIncCard Fd (denseVertMk (.orig x)) =
        SimpleGraph.edgeDegree E_A x) ∧
      (∀ x ∈ denseCore G p A,
        1 ≤ SimpleGraph.edgeDegree E'_A x +
          (denseAuxGraph G p w).edgeIncCard Fd (denseVertMk (.orig x)) ∧
        SimpleGraph.edgeDegree E'_A x +
          (denseAuxGraph G p w).edgeIncCard Fd (denseVertMk (.orig x)) ≤ G.degree x)) := by
  rw [denseCoveringRes_def]

/-- Packaging a dense-gadget choice `IsDenseGadgetChoice A hA Fd u₁ u₂` and matching edge
replacement `E'_A` into `DenseCoveringRes`. -/
theorem denseCoveringRes_of_choice {A : Finset V} (hA : A ∈ activeDenseSets G p w)
    {E_A E'_A : Finset (Sym2 V)} {Fd : Finset E(denseAuxGraph G p w)} {u₁ u₂ : V}
    (hsub : E'_A ⊆ inducedEdges G A) (hF : IsDenseGadgetChoice A hA Fd u₁ u₂)
    (hwt : SimpleGraph.edgeSetWeight w E'_A +
      (densePotential G p w A u₁ + densePotential G p w A u₂) ≤ SimpleGraph.edgeSetWeight w E_A)
    (hout : ∀ x, x ∉ denseCore G p A → SimpleGraph.edgeDegree E'_A x +
      ((if x = u₁ then 1 else 0) + (if x = u₂ then 1 else 0)) = SimpleGraph.edgeDegree E_A x)
    (hin : ∀ x ∈ denseCore G p A, 1 ≤ SimpleGraph.edgeDegree E'_A x +
        ((if x = u₁ then 1 else 0) + (if x = u₂ then 1 else 0)) ∧
      SimpleGraph.edgeDegree E'_A x +
        ((if x = u₁ then 1 else 0) + (if x = u₂ then 1 else 0)) ≤ G.degree x) :
    ∃ E'' Fd', DenseCoveringRes A hA E_A E'' Fd' := by
  rw [isDenseGadgetChoice_iff] at hF
  exact ⟨E'_A, Fd, hsub, hF.1, hF.2.2.2.2.1, hF.2.2.2.2.2.1, hF.2.2.2.2.2.2,
    by rwa [hF.2.2.1], fun x hx ↦ by rw [hF.2.2.2.1 x]; exact hout x hx,
    fun x hx ↦ by rw [hF.2.2.2.1 x]; exact hin x hx⟩

/-- Local forward-reduction step on an active dense set `A`: any covering edge set
`E_A ⊆ inducedEdges G A` with `edgeDegree E_A x ≥ 1` on the core admits a gadget realization
`DenseCoveringRes A hA E_A E'_A Fd`. -/
theorem active_dense_covering_to_gadget (hp : 3 ≤ p) (hb : IsBoundedGraph G (2 * p - 2))
    (hw_ind : IsPartiteVertexInduced G p 2 w) {A : Finset V} (hA : A ∈ activeDenseSets G p w)
    {E_A : Finset (Sym2 V)} (hEA_sub : E_A ⊆ inducedEdges G A)
    (hEA_deg : ∀ x ∈ denseCore G p A, 1 ≤ SimpleGraph.edgeDegree E_A x)
    (hEA_cov : ∀ H : G.EquipartiteSubgraph p 2, H.verts = A → (H.edges ∩ E_A).Nonempty) :
    ∃ (E'_A : Finset (Sym2 V)) (Fd : Finset E(denseAuxGraph G p w)),
      DenseCoveringRes A hA E_A E'_A Fd := by
  classical
  have hAd := (mem_activeDenseSets_iff.mp hA).1
  set C_A := denseCore G p A; set c_A := activeDenseCenter G p w A hA
  have hcA_mem : c_A ∈ C_A := activeDenseCenter_mem hA
  have hrA := densePotential_isPotentialOn hp hb hw_ind hAd
  have hw_edge : ∀ {x y : V}, x ∈ A → y ∈ A → G.Adj x y →
      w s(x, y) = densePotential G p w A x + densePotential G p w A y := fun hx hy hadj ↦
    (G.isPotentialOn_iff w A _).mp hrA _ hx _ hy hadj
  have hEA_le_deg : ∀ x : V, SimpleGraph.edgeDegree E_A x ≤ G.degree x := fun x ↦
    SimpleGraph.edgeDegree_edgeFinset G (v := x) ▸
      edgeDegree_mono (hEA_sub.trans (inducedEdges_subset A)) x
  by_cases hCase1 : ∃ e ∈ E_A, ∀ x ∈ e, x ∈ (A \ C_A) ∪ {c_A}
  · obtain ⟨e, heEA, hboth⟩ := hCase1
    induction e using Sym2.ind with | _ u₁ u₂ =>
      obtain ⟨hadj, hu₁A, hu₂A⟩ := mk_mem_inducedEdges.mp (hEA_sub heEA)
      obtain ⟨Fd, hFd⟩ := exists_denseGadget_of_good_adj hb hA hadj
        (hboth u₁ (Sym2.mem_mk_left _ _)) (hboth u₂ (Sym2.mem_mk_right _ _))
      have hdeg := edgeDegree_erase_mk_add heEA (G.ne_of_adj hadj)
      exact denseCoveringRes_of_choice hA ((Finset.erase_subset _ _).trans hEA_sub) hFd
        (by rw [edgeSetWeight_erase_of_mem w heEA, hw_edge hu₁A hu₂A hadj]; linarith)
        (fun x _ ↦ hdeg x) (fun x hxC ↦ by rw [hdeg x]; exact ⟨hEA_deg x hxC, hEA_le_deg x⟩)
  · by_cases hCase2 : ∃ e ∈ E_A, ∃ u ∈ e, u ∈ A \ C_A
    · obtain ⟨e, heEA, u, hue, huAC⟩ := hCase2
      obtain ⟨v, rfl⟩ := Sym2.mem_iff_exists.mp hue
      obtain ⟨hadj_uv, huA, hvA⟩ := mk_mem_inducedEdges.mp (hEA_sub heEA)
      have hv_not_good : v ∉ (A \ C_A) ∪ {c_A} := fun hv ↦ hCase1 ⟨s(u, v), heEA, fun x hx ↦ by
        rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact Finset.mem_union_left _ huAC
        · exact hv⟩
      have hvC : v ∈ C_A := by_contra fun hnot ↦
        hv_not_good (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvA, hnot⟩))
      have hv_ne_cA : v ≠ c_A := fun h ↦ hv_not_good (Finset.mem_union_right _ (by simp [h]))
      have hu_ne_cA : u ≠ c_A := fun h ↦ (Finset.mem_sdiff.mp huAC).2 (h ▸ hcA_mem)
      obtain ⟨cu, hcu, hucu⟩ := exists_mem_denseNonCoreClasses_of_mem_sdiff hb hAd huAC
      obtain ⟨Fd, hFd⟩ := exists_denseGadget_centerClass hA hcu hucu
      have hcAu_not : s(c_A, u) ∉ E_A := fun hm ↦ hCase1 ⟨s(c_A, u), hm, fun x hx ↦ by
        rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
        · exact Finset.mem_union_left _ huAC⟩
      have hcAu_edge : s(c_A, u) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr
        (adj_of_mem_denseCore hAd.1 hcA_mem huA hu_ne_cA.symm)
      by_cases hdeg2 : 2 ≤ SimpleGraph.edgeDegree E_A v
      · refine denseCoveringRes_of_choice hA (E'_A := E_A.erase s(u, v)) (Fd := Fd)
          (u₁ := activeDenseCenter G p w A hA) (u₂ := u)
          ((Finset.erase_subset _ _).trans hEA_sub) hFd ?_ (fun x hxNotC ↦ ?_) (fun x hxC ↦ ?_)
        · rw [edgeSetWeight_erase_of_mem w heEA, hw_edge huA hvA hadj_uv]
          have hle := densePotential_activeDenseCenter_le hA hvC; linarith
        · rw [edgeDegree_erase_of_mem heEA x]
          have hxc : x ≠ activeDenseCenter G p w A hA := fun h ↦ hxNotC (h ▸ hcA_mem)
          have hxv : x ≠ v := fun h ↦ hxNotC (h ▸ hvC)
          by_cases hxu : x = u
          · subst hxu; have hpos := edgeDegree_pos_iff.mpr ⟨s(x, v), heEA, Sym2.mem_mk_left _ _⟩
            simp [hxc]; omega
          · simp [hxc, hxu, show x ∉ s(u, v) by simp [Sym2.mem_iff, hxu, hxv]]
        · rw [edgeDegree_erase_of_mem heEA x]
          have hxu : x ≠ u := fun h ↦ (Finset.mem_sdiff.mp huAC).2 (h ▸ hxC)
          by_cases hxc : x = c_A
          · subst hxc
            have hcnot : c_A ∉ s(u, v) := by simp [Sym2.mem_iff, hu_ne_cA.symm, hv_ne_cA.symm]
            have hins : SimpleGraph.edgeDegree (insert s(c_A, u) E_A) c_A ≤ G.degree c_A :=
              SimpleGraph.edgeDegree_edgeFinset G (v := c_A) ▸ edgeDegree_mono
                (Finset.insert_subset hcAu_edge (hEA_sub.trans (inducedEdges_subset A))) c_A
            rw [edgeDegree_insert_of_notMem hcAu_not c_A] at hins
            simp only [Sym2.mem_mk_left, ↓reduceIte] at hins
            simp only [hcnot, ↓reduceIte, Nat.sub_zero, hxu, add_zero]
            change 1 ≤ SimpleGraph.edgeDegree E_A c_A + (if c_A = c_A then 1 else 0) ∧
              SimpleGraph.edgeDegree E_A c_A + (if c_A = c_A then 1 else 0) ≤ G.degree c_A
            simp only [↓reduceIte]; exact ⟨by omega, hins⟩
          · have hxc' : x ≠ activeDenseCenter G p w A hA := hxc
            by_cases hxv : x = v
            · subst hxv; have hv_le := hEA_le_deg x
              simp only [Sym2.mem_mk_right, ↓reduceIte, hxc', hxu, add_zero]; omega
            · have hxnot : x ∉ s(u, v) := by simp [Sym2.mem_iff, hxu, hxv]
              simp only [hxnot, ↓reduceIte, Nat.sub_zero, hxc', hxu, add_zero]
              exact ⟨hEA_deg x hxC, hEA_le_deg x⟩
      · have hdegv1 : SimpleGraph.edgeDegree E_A v = 1 := le_antisymm (by omega) (hEA_deg v hvC)
        obtain ⟨e', he'EA, hcAe'⟩ := edgeDegree_pos_iff.mp (hEA_deg c_A hcA_mem)
        obtain ⟨v', rfl⟩ := Sym2.mem_iff_exists.mp hcAe'
        obtain ⟨hadj_cv', _, hv'A⟩ := mk_mem_inducedEdges.mp (hEA_sub he'EA)
        have hv'_ne_cA : v' ≠ c_A := (G.ne_of_adj hadj_cv').symm
        have hv'C : v' ∈ C_A := by_contra fun hnot ↦ hCase1 ⟨s(c_A, v'), he'EA, fun x hx ↦ by
          rcases Sym2.mem_iff.mp hx with rfl | rfl
          · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv'A, hnot⟩)⟩
        have he_ne_e' : s(u, v) ≠ s(c_A, v') := fun h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hu_ne_cA rfl
          · exact (Finset.mem_sdiff.mp huAC).2 hv'C
        have hv'_ne_v : v' ≠ v := fun h ↦ by
          subst h
          have hsub2 : ({s(u, v'), s(c_A, v')} : Finset (Sym2 V)) ⊆ E_A.filter (fun d ↦ v' ∈ d) :=
            fun d hd ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hd
              rcases hd with rfl | rfl <;> exact Finset.mem_filter.mpr
                ⟨by assumption, Sym2.mem_mk_right _ _⟩
          have h2 : 2 ≤ SimpleGraph.edgeDegree E_A v' := by
            rw [SimpleGraph.edgeDegree_def]
            simpa [Finset.card_pair he_ne_e'] using Finset.card_le_card hsub2
          omega
        have hvv'_not_EA : s(v, v') ∉ E_A := fun hm ↦ by
          have hne_uv : s(u, v) ≠ s(v, v') := fun h ↦ by
            rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
              [exact (Finset.mem_sdiff.mp huAC).2 hvC; exact (Finset.mem_sdiff.mp huAC).2 hv'C]
          have hsub2 : ({s(u, v), s(v, v')} : Finset (Sym2 V)) ⊆ E_A.filter (fun d ↦ v ∈ d) :=
            fun d hd ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hd
              rcases hd with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨heEA, Sym2.mem_mk_right _ _⟩
              · exact Finset.mem_filter.mpr ⟨hm, Sym2.mem_mk_left _ _⟩
          have h2 : 2 ≤ SimpleGraph.edgeDegree E_A v := by
            rw [SimpleGraph.edgeDegree_def]
            simpa [Finset.card_pair hne_uv] using Finset.card_le_card hsub2
          omega
        let E'_A := insert s(v, v') ((E_A.erase s(u, v)).erase s(c_A, v'))
        have he'_E₁ : s(c_A, v') ∈ E_A.erase s(u, v) := Finset.mem_erase.mpr ⟨he_ne_e'.symm, he'EA⟩
        have hvv'_not_E₂ : s(v, v') ∉ (E_A.erase s(u, v)).erase s(c_A, v') :=
          fun hm ↦ hvv'_not_EA (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
        have hadj_vv' : G.Adj v v' := denseCore_isClique hAd.1 hvC hv'C hv'_ne_v.symm
        have hE'_sub : E'_A ⊆ inducedEdges G A := Finset.insert_subset
          (mk_mem_inducedEdges.mpr ⟨hadj_vv', hvA, hv'A⟩)
          (((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)).trans hEA_sub)
        have hdeg_eq := edgeDegree_two_erase_insert_sym heEA he'EA he_ne_e' hvv'_not_EA
          (G.ne_of_adj hadj_uv) hv'_ne_cA.symm hu_ne_cA hv_ne_cA hv'_ne_v
          (fun h ↦ (Finset.mem_sdiff.mp huAC).2 (h ▸ hv'C))
        refine denseCoveringRes_of_choice hA hE'_sub hFd ?_ (fun x _ ↦ hdeg_eq x)
          (fun x hxC ↦ by rw [hdeg_eq x]; exact ⟨hEA_deg x hxC, hEA_le_deg x⟩)
        rw [edgeSetWeight_insert_of_notMem w hvv'_not_E₂, edgeSetWeight_erase_of_mem w he'_E₁,
          edgeSetWeight_erase_of_mem w heEA, hw_edge hvA hv'A hadj_vv',
          hw_edge (denseCore_subset A hcA_mem) hv'A hadj_cv', hw_edge huA hvA hadj_uv]
        linarith
    · push Not at hCase2
      have hEA_core : E_A ⊆ inducedEdges G C_A := fun e he ↦
        mem_inducedEdges_iff.mpr ⟨(mem_inducedEdges_iff.mp (hEA_sub he)).1, fun x hxe ↦
          by_contra fun hnot ↦ hCase2 e he x hxe
            (Finset.mem_sdiff.mpr ⟨(mem_inducedEdges_iff.mp (hEA_sub he)).2 x hxe, hnot⟩)⟩
      have htfae := (partite2_edges_tfae hb hAd
        (fun e he ↦ ⟨SimpleGraph.mem_edgeFinset.mp (mem_inducedEdges_iff.mp (hEA_sub he)).1,
          (mem_inducedEdges_iff.mp (hEA_sub he)).2⟩) hEA_deg).out 1 3
      obtain ⟨v₀, hv₀C, hv₀deg⟩ : ∃ v₀ ∈ C_A, 2 ≤ SimpleGraph.edgeDegree E_A v₀ := by
        rcases htfae.mp hEA_cov with h | ⟨e, he, u, hue, huAC⟩
        · exact h
        · exact absurd huAC (hCase2 e he u hue)
      have hrA_core : G.IsPotentialOn w C_A (densePotential G p w A) :=
        (G.isPotentialOn_iff w C_A _).mpr fun x hx y hy hadj ↦
          hw_edge (denseCore_subset A hx) (denseCore_subset A hy) hadj
      have hEA_wt : SimpleGraph.edgeSetWeight w E_A =
          (∑ x ∈ C_A, densePotential G p w A x) +
          ∑ x ∈ C_A, ((SimpleGraph.edgeDegree E_A x - 1 : ℕ) : ℝ) *
            densePotential G p w A x := by
        rw [edgeSetWeight_eq_sum_edgeDegree_mul hrA_core hEA_core, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x hx ↦ ?_; have h1 := hEA_deg x hx
        have hn : (SimpleGraph.edgeDegree E_A x : ℝ) =
            1 + ((SimpleGraph.edgeDegree E_A x - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
        rw [hn]; ring
      have hr_nonneg : ∀ x ∈ C_A, 0 ≤ densePotential G p w A x := fun x hx ↦
        (densePotential_activeDenseCenter_nonneg hA).trans
          (densePotential_activeDenseCenter_le hA hx)
      obtain ⟨⟨k, hk⟩, h4⟩ := denseCore_even_and_four_le hp hb hAd
      have hCA_even : C_A.card = 2 * k := by change C_A.card = k + k at hk; omega
      obtain ⟨Fd, hFd⟩ := exists_denseGadget_doubleCenter hA
      by_cases hdeg3 : ∃ v₁ ∈ C_A, 3 ≤ SimpleGraph.edgeDegree E_A v₁
      · obtain ⟨v₁, hv₁C, hv₁deg⟩ := hdeg3
        obtain ⟨E'_A, hE'_core, hE'_deg⟩ :=
          exists_perfectMatching_even_clique k hCA_even (denseCore_isClique hAd.1)
        have hE'_sub : E'_A ⊆ inducedEdges G A := hE'_core.trans fun _ he ↦
          mem_inducedEdges_iff.mpr ⟨(mem_inducedEdges_iff.mp he).1,
            fun z hz ↦ denseCore_subset A ((mem_inducedEdges_iff.mp he).2 z hz)⟩
        refine denseCoveringRes_of_choice hA hE'_sub hFd ?_ (fun x hxNotC ↦ ?_) (fun x hxC ↦ ?_)
        · rw [edgeSetWeight_eq_sum_edgeDegree_mul hrA_core hE'_core, hEA_wt]
          have h1 : ∑ x ∈ C_A, (SimpleGraph.edgeDegree E'_A x : ℝ) * densePotential G p w A x =
              ∑ x ∈ C_A, densePotential G p w A x :=
            Finset.sum_congr rfl fun x hx ↦ by rw [hE'_deg x hx]; simp
          have h2 : 2 * densePotential G p w A c_A ≤
              ((SimpleGraph.edgeDegree E_A v₁ - 1 : ℕ) : ℝ) * densePotential G p w A v₁ := by
            have hle := densePotential_activeDenseCenter_le hA hv₁C
            have h0 := hr_nonneg v₁ hv₁C
            have hge2 : (2 : ℝ) ≤ ((SimpleGraph.edgeDegree E_A v₁ - 1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega)
            nlinarith
          have h3 : ((SimpleGraph.edgeDegree E_A v₁ - 1 : ℕ) : ℝ) * densePotential G p w A v₁ ≤
              ∑ x ∈ C_A, ((SimpleGraph.edgeDegree E_A x - 1 : ℕ) : ℝ) *
                densePotential G p w A x :=
            Finset.single_le_sum (f := fun x ↦
                ((SimpleGraph.edgeDegree E_A x - 1 : ℕ) : ℝ) * densePotential G p w A x)
              (fun x hx ↦ mul_nonneg (Nat.cast_nonneg _) (hr_nonneg x hx)) hv₁C
          linarith
        · have hxc : x ≠ activeDenseCenter G p w A hA := fun h ↦ hxNotC (h ▸ hcA_mem)
          rw [edgeDegree_eq_zero_of_subset_inducedEdges hE'_core hxNotC,
            edgeDegree_eq_zero_of_subset_inducedEdges hEA_core hxNotC]; simp [hxc]
        · rw [hE'_deg x hxC]
          have hdeg_x : G.degree x = 2 * p - 1 := (mem_denseCore_iff.mp hxC).2.2
          change 1 ≤ 1 + ((if x = c_A then 1 else 0) + if x = c_A then 1 else 0) ∧
            1 + ((if x = c_A then 1 else 0) + if x = c_A then 1 else 0) ≤ G.degree x
          by_cases hxc : x = c_A <;> simp [hxc, hdeg_x] <;> omega
      · push Not at hdeg3
        have hv₀_eq2 : SimpleGraph.edgeDegree E_A v₀ = 2 :=
          le_antisymm (by have := hdeg3 v₀ hv₀C; omega) hv₀deg
        have hex_v₁ : ∃ v₁ ∈ C_A.erase v₀, SimpleGraph.edgeDegree E_A v₁ = 2 := by
          by_contra hnone; push Not at hnone
          have hsum := two_mul_card_eq_sum_edgeDegree hEA_core
          rw [← Finset.add_sum_erase C_A _ hv₀C, hv₀_eq2] at hsum
          have hrest :
              ∑ x ∈ C_A.erase v₀, SimpleGraph.edgeDegree E_A x = (C_A.erase v₀).card := by
            rw [Finset.sum_congr rfl fun x hx ↦ show SimpleGraph.edgeDegree E_A x = 1 from by
              have h1 := hEA_deg x (Finset.mem_of_mem_erase hx)
              have h2 := hdeg3 x (Finset.mem_of_mem_erase hx)
              have hne2 := hnone x hx; omega, Finset.sum_const, smul_eq_mul, mul_one]
          rw [hrest, Finset.card_erase_of_mem hv₀C] at hsum; omega
        obtain ⟨v₁, hv₁er, hv₁_eq2⟩ := hex_v₁
        have hv10 := Finset.ne_of_mem_erase hv₁er; have hv₁C := Finset.mem_of_mem_erase hv₁er
        have hCer_ne : (C_A.erase c_A).Nonempty :=
          Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hcA_mem]; omega)
        obtain ⟨c'_A, hc'er, hc'min⟩ :=
          (C_A.erase c_A).exists_min_image (densePotential G p w A) hCer_ne
        have hc'C := Finset.mem_of_mem_erase hc'er; have hc'ne := Finset.ne_of_mem_erase hc'er
        have hpair_le : densePotential G p w A c_A + densePotential G p w A c'_A ≤
            densePotential G p w A v₀ + densePotential G p w A v₁ := by
          by_cases hv₀c : v₀ = c_A
          · subst hv₀c; have := hc'min v₁ (Finset.mem_erase.mpr ⟨hv10, hv₁C⟩); linarith
          · have h1 := hc'min v₀ (Finset.mem_erase.mpr ⟨hv₀c, hv₀C⟩)
            have h2 := densePotential_activeDenseCenter_le hA hv₁C; linarith
        have hC2_gt1 : 1 < ((C_A.erase c_A).erase c'_A).card := by
          rw [Finset.card_erase_of_mem hc'er, Finset.card_erase_of_mem hcA_mem]; omega
        obtain ⟨y₁, hy₁m, y₂, hy₂m, hy12⟩ := Finset.one_lt_card.mp hC2_gt1
        let R := (((C_A.erase c_A).erase c'_A).erase y₁).erase y₂
        have hR_sub : R ⊆ C_A :=
          (((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)).trans
            (Finset.erase_subset _ _)).trans (Finset.erase_subset _ _)
        have hR_card : R.card = 2 * (k - 2) := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hy12.symm, hy₂m⟩),
            Finset.card_erase_of_mem hy₁m, Finset.card_erase_of_mem hc'er,
            Finset.card_erase_of_mem hcA_mem]; omega
        obtain ⟨P_rem, hP_sub, hP_deg⟩ := exists_perfectMatching_even_clique (k - 2) hR_card
          ((denseCore_isClique hAd.1).subset (Finset.coe_subset.mpr hR_sub))
        have hy₁C := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy₁m)
        have hy₂C := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy₂m)
        have hy₁_ne_c' := Finset.ne_of_mem_erase hy₁m
        have hy₂_ne_c' := Finset.ne_of_mem_erase hy₂m
        have hy₁_ne_c := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hy₁m)
        have hy₂_ne_c := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hy₂m)
        let E'_A := insert s(c'_A, y₁) (insert s(c'_A, y₂) P_rem)
        have hcy₂_not : s(c'_A, y₂) ∉ P_rem := fun hm ↦
          Finset.ne_of_mem_erase ((mk_mem_inducedEdges.mp (hP_sub hm)).2.2) rfl
        have hcy₁_not : s(c'_A, y₁) ∉ insert s(c'_A, y₂) P_rem := by
          rw [Finset.mem_insert]; rintro (heq | hm)
          · rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact hy12 h; exact hy₁_ne_c' h]
          · exact Finset.ne_of_mem_erase (Finset.mem_of_mem_erase
              ((mk_mem_inducedEdges.mp (hP_sub hm)).2.2)) rfl
        have hE'_core : E'_A ⊆ inducedEdges G C_A := Finset.insert_subset
          (mk_mem_inducedEdges.mpr
            ⟨denseCore_isClique hAd.1 hc'C hy₁C hy₁_ne_c'.symm, hc'C, hy₁C⟩)
          (Finset.insert_subset
            (mk_mem_inducedEdges.mpr
              ⟨denseCore_isClique hAd.1 hc'C hy₂C hy₂_ne_c'.symm, hc'C, hy₂C⟩)
            (hP_sub.trans fun _ he ↦ mem_inducedEdges_iff.mpr ⟨(mem_inducedEdges_iff.mp he).1,
              fun z hz ↦ hR_sub ((mem_inducedEdges_iff.mp he).2 z hz)⟩))
        have hE'_sub : E'_A ⊆ inducedEdges G A := hE'_core.trans fun _ he ↦
          mem_inducedEdges_iff.mpr ⟨(mem_inducedEdges_iff.mp he).1,
            fun z hz ↦ denseCore_subset A ((mem_inducedEdges_iff.mp he).2 z hz)⟩
        have hE'_degC : ∀ x ∈ C_A, SimpleGraph.edgeDegree E'_A x =
            if x = c_A then 0 else if x = c'_A then 2 else 1 := fun x hxC ↦ by
          rw [edgeDegree_insert_of_notMem hcy₁_not x, edgeDegree_insert_of_notMem hcy₂_not x]
          by_cases hxc : x = c_A
          · rw [edgeDegree_eq_zero_of_subset_inducedEdges hP_sub fun hm ↦
              Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
                (Finset.mem_of_mem_erase (hxc ▸ hm)))) rfl]
            simp [hxc, hc'ne.symm, hy₁_ne_c.symm, hy₂_ne_c.symm]
          · by_cases hxc' : x = c'_A
            · rw [edgeDegree_eq_zero_of_subset_inducedEdges hP_sub fun hm ↦
                Finset.ne_of_mem_erase (Finset.mem_of_mem_erase
                  (Finset.mem_of_mem_erase (hxc' ▸ hm))) rfl]
              simp [hxc', hc'ne]
            · by_cases hxy₁ : x = y₁
              · rw [edgeDegree_eq_zero_of_subset_inducedEdges hP_sub fun hm ↦
                  Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (hxy₁ ▸ hm)) rfl]
                simp [hxy₁, hy₁_ne_c, hy₁_ne_c', hy12]
              · by_cases hxy₂ : x = y₂
                · rw [edgeDegree_eq_zero_of_subset_inducedEdges hP_sub fun hm ↦
                    Finset.ne_of_mem_erase (hxy₂ ▸ hm) rfl]
                  simp [hxy₂, hy₂_ne_c, hy₂_ne_c', hy12.symm]
                · have hxR : x ∈ R := Finset.mem_erase.mpr ⟨hxy₂, Finset.mem_erase.mpr
                    ⟨hxy₁, Finset.mem_erase.mpr ⟨hxc', Finset.mem_erase.mpr ⟨hxc, hxC⟩⟩⟩⟩
                  simp [hP_deg x hxR, hxc, hxc',
                    show x ∉ s(c'_A, y₁) by simp [Sym2.mem_iff, hxc', hxy₁],
                    show x ∉ s(c'_A, y₂) by simp [Sym2.mem_iff, hxc', hxy₂]]
        refine denseCoveringRes_of_choice hA hE'_sub hFd ?_ (fun x hxNotC ↦ ?_) (fun x hxC ↦ ?_)
        · rw [edgeSetWeight_eq_sum_edgeDegree_mul hrA_core hE'_core, hEA_wt]
          have hsum_E' :
              ∑ x ∈ C_A, (SimpleGraph.edgeDegree E'_A x : ℝ) * densePotential G p w A x =
              (∑ x ∈ C_A, densePotential G p w A x) - densePotential G p w A c_A +
                densePotential G p w A c'_A := by
            rw [← Finset.add_sum_erase C_A _ hcA_mem,
              ← Finset.add_sum_erase (C_A.erase c_A) _ hc'er]
            conv_rhs =>
              rw [← Finset.add_sum_erase C_A _ hcA_mem,
                ← Finset.add_sum_erase (C_A.erase c_A) _ hc'er]
            rw [hE'_degC c_A hcA_mem, hE'_degC c'_A hc'C]
            simp only [↓reduceIte, hc'ne, Nat.cast_zero, zero_mul, Nat.cast_ofNat]
            have hrest : ∑ x ∈ (C_A.erase c_A).erase c'_A,
                (SimpleGraph.edgeDegree E'_A x : ℝ) * densePotential G p w A x =
                ∑ x ∈ (C_A.erase c_A).erase c'_A, densePotential G p w A x :=
              Finset.sum_congr rfl fun x hx ↦ by
                rw [hE'_degC x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))]
                simp [Finset.ne_of_mem_erase hx,
                  Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)]
            rw [hrest]; ring
          have htwo_le : densePotential G p w A v₀ + densePotential G p w A v₁ ≤
              ∑ x ∈ C_A, ((SimpleGraph.edgeDegree E_A x - 1 : ℕ) : ℝ) *
                densePotential G p w A x := by
            rw [← Finset.add_sum_erase C_A _ hv₀C, ← Finset.add_sum_erase (C_A.erase v₀) _ hv₁er,
              hv₀_eq2, hv₁_eq2]
            have hnn : 0 ≤ ∑ x ∈ (C_A.erase v₀).erase v₁,
                ((SimpleGraph.edgeDegree E_A x - 1 : ℕ) : ℝ) * densePotential G p w A x :=
              Finset.sum_nonneg fun x hx ↦ mul_nonneg (Nat.cast_nonneg _)
                (hr_nonneg x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
            norm_num at *; linarith
          linarith
        · have hxc : x ≠ activeDenseCenter G p w A hA := fun h ↦ hxNotC (h ▸ hcA_mem)
          rw [edgeDegree_eq_zero_of_subset_inducedEdges hE'_core hxNotC,
            edgeDegree_eq_zero_of_subset_inducedEdges hEA_core hxNotC]; simp [hxc]
        · rw [hE'_degC x hxC]
          have hdeg_x : G.degree x = 2 * p - 1 := (mem_denseCore_iff.mp hxC).2.2
          change 1 ≤ (if x = c_A then 0 else if x = c'_A then 2 else 1) +
              ((if x = c_A then 1 else 0) + if x = c_A then 1 else 0) ∧
            (if x = c_A then 0 else if x = c'_A then 2 else 1) +
              ((if x = c_A then 1 else 0) + if x = c_A then 1 else 0) ≤ G.degree x
          by_cases hxc : x = c_A <;> by_cases hxc' : x = c'_A
          · exact absurd (hxc'.symm.trans hxc) hc'ne
          · subst hxc; simp [hdeg_x]; omega
          · subst hxc'; simp [hxc, hdeg_x]; omega
          · simp [hxc, hxc', hdeg_x]; omega

/-- Every `K^p_2`-covering co-`(2 * p - 2)`-matching `Mbar` of a `(2 * p - 2)`-bounded graph `G`
(`3 ≤ p`) under `K^p_2`-vertex-induced weights `w` transforms into an `(l, b)`-matching `M'` of
`denseAuxGraph G p w` of weight at most `edgeSetWeight w Mbar`. -/
theorem dense_covering_to_matching_le (hp : 3 ≤ p) (hb : IsBoundedGraph G (2 * p - 2))
    (hw_ind : IsPartiteVertexInduced G p 2 w) {Mbar : Finset (Sym2 V)}
    (hMbar : G.IsPartiteCoveringCoTMatching p 2 (2 * p - 2) Mbar) :
    ∃ M' : Finset E(denseAuxGraph G p w),
      (denseAuxGraph G p w).IsIntervalMatching (denseLower G p w) (denseUpper G p w) M' ∧
      (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) M' ≤
        SimpleGraph.edgeSetWeight w Mbar := by
  classical
  obtain ⟨hMbar_co, hMbar_cov⟩ :=
    (SimpleGraph.isPartiteCoveringCoTMatching_iff G p 2 (2 * p - 2) Mbar).mp hMbar
  have ⟨hMbar_sub, hMbar_deg⟩ :=
    (SimpleGraph.isCoTMatching_iff_of_degree_le G
      ((isBoundedGraph_iff G (2 * p - 2)).mp hb) Mbar).mp hMbar_co
  have hprob_loc : ∀ H : {H // H ∈ probKptFinset G p w},
      ∃ (Ep : Finset (Sym2 V)) (Fp : Finset E(denseAuxGraph G p w)),
        Ep ⊆ inducedEdges G H.1.verts ∧ Fp ⊆ probGadgetAll H.1 ∧
        (∀ (c) (hc : c ∈ H.1.classes),
          (denseAuxGraph G p w).edgeIncCard Fp (denseVertMk (.probSub H.1 H.2 c hc)) = 1) ∧
        (denseAuxGraph G p w).edgeIncCard Fp (denseVertMk (.probGlob H.1 H.2)) = p - 2 ∧
        SimpleGraph.edgeSetWeight w Ep +
          (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) Fp =
          SimpleGraph.edgeSetWeight w (Mbar ∩ inducedEdges G H.1.verts) ∧
        ∀ v : V, SimpleGraph.edgeDegree Ep v +
          (denseAuxGraph G p w).edgeIncCard Fp (denseVertMk (.orig v)) =
          SimpleGraph.edgeDegree (Mbar ∩ inducedEdges G H.1.verts) v := fun H ↦ by
    obtain ⟨e, heH, heM⟩ := hMbar_cov H.1
    induction e using Sym2.ind with | _ u₁ u₂ =>
      obtain ⟨c₁, hc₁, c₂, hc₂, hne, hu₁, hu₂⟩ := EquipartiteSubgraph.mk_mem_edges.mp heH
      have he_ind : s(u₁, u₂) ∈ Mbar ∩ inducedEdges G H.1.verts :=
        Finset.mem_inter.mpr ⟨heM, edges_subset_inducedEdges H.1 heH⟩
      have hsp := mkProbGadget_spec hp H.2 hc₁ hc₂ hne hu₁ hu₂
      have hu12 := G.ne_of_adj (H.1.adj_of_ne c₁ hc₁ c₂ hc₂ hne u₁ hu₁ u₂ hu₂)
      have hr :=
        H.1.isPotential_extractPotential ((isPartiteVertexInduced_def G p 2 w ▸ hw_ind) H.1)
      have hw_e := (H.1.isPotential_iff w _).mp hr c₁ hc₁ c₂ hc₂ hne u₁ hu₁ u₂ hu₂
      refine ⟨(Mbar ∩ inducedEdges G H.1.verts).erase s(u₁, u₂),
        mkProbGadget H.2 hc₁ hc₂ hu₁ hu₂,
        (Finset.erase_subset _ _).trans Finset.inter_subset_right,
        hsp.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2, ?_, fun v ↦ ?_⟩
      · rw [edgeSetWeight_erase_of_mem w he_ind, hsp.2.2.1, ← hw_e]; ring
      · rw [hsp.2.2.2.1 v]; exact edgeDegree_erase_mk_add he_ind hu12 v
  have hdense_loc : ∀ A : {A // A ∈ activeDenseSets G p w},
      ∃ (Ed : Finset (Sym2 V)) (Fd : Finset E(denseAuxGraph G p w)),
        DenseCoveringRes A.1 A.2 (Mbar ∩ inducedEdges G A.1) Ed Fd :=
    fun A ↦ active_dense_covering_to_gadget hp hb hw_ind A.2 Finset.inter_subset_right
      (fun x hxC ↦ by
        rw [edgeDegree_inter_inducedEdges_of_mem_denseCore hMbar_sub hxC]
        exact hMbar_deg x (by have := (mem_denseCore_iff.mp hxC).2.2; omega))
      (fun H hH ↦ by
        obtain ⟨e, heH, heM⟩ := hMbar_cov H
        exact ⟨e, Finset.mem_inter.mpr ⟨heH, Finset.mem_inter.mpr
          ⟨heM, hH ▸ edges_subset_inducedEdges H heH⟩⟩⟩)
  let Ep : G.EquipartiteSubgraph p 2 → Finset (Sym2 V) := fun H ↦
    if hH : H ∈ probKptFinset G p w then (hprob_loc ⟨H, hH⟩).choose else ∅
  let Fp : G.EquipartiteSubgraph p 2 → Finset E(denseAuxGraph G p w) := fun H ↦
    if hH : H ∈ probKptFinset G p w then (hprob_loc ⟨H, hH⟩).choose_spec.choose else ∅
  let Ed : Finset V → Finset (Sym2 V) := fun A ↦
    if hA : A ∈ activeDenseSets G p w then (hdense_loc ⟨A, hA⟩).choose else ∅
  let Fd : Finset V → Finset E(denseAuxGraph G p w) := fun A ↦
    if hA : A ∈ activeDenseSets G p w then (hdense_loc ⟨A, hA⟩).choose_spec.choose else ∅
  have hEp_sub : ∀ H ∈ probKptFinset G p w, Ep H ⊆ inducedEdges G H.verts := fun H hH ↦ by
    simp only [Ep, hH, ↓reduceDIte]; exact (hprob_loc ⟨H, hH⟩).choose_spec.choose_spec.1
  have hEd_sub : ∀ A ∈ activeDenseSets G p w, Ed A ⊆ inducedEdges G A := fun A hA ↦ by
    simp only [Ed, hA, ↓reduceDIte]; exact (hdense_loc ⟨A, hA⟩).choose_spec.choose_spec.1
  let U := ((probKptFinset G p w).biUnion fun H ↦ inducedEdges G H.verts) ∪
    ((activeDenseSets G p w).biUnion fun A ↦ inducedEdges G A)
  let E_new := (Mbar \ U) ∪ (probKptFinset G p w).biUnion Ep ∪ (activeDenseSets G p w).biUnion Ed
  obtain ⟨hEnew_sub_imp, hEnew_wt, hEnew_deg⟩ :=
    reassemble_orig_edges (G := G) (w := w) hp hb hw_ind Mbar hEp_sub hEd_sub
  obtain ⟨_, hMbar_wt_part, hMbar_deg_part⟩ :=
    reassemble_orig_edges (G := G) (p := p) (w := w) hp hb hw_ind Mbar
      (Ep := fun H ↦ Mbar ∩ inducedEdges G H.verts) (Ed := fun A ↦ Mbar ∩ inducedEdges G A)
      (fun H (_ : H ∈ probKptFinset G p w) ↦ Finset.inter_subset_right)
      (fun A (_ : A ∈ activeDenseSets G p w) ↦ Finset.inter_subset_right)
  have hMbar_eq := orig_partition_self (G := G) (p := p) (w := w) Mbar
  have hFp_ok : ∀ H (hH : H ∈ probKptFinset G p w), Fp H ⊆ probGadgetAll H ∧
      (∀ (c) (hc : c ∈ H.classes),
        (denseAuxGraph G p w).edgeIncCard (Fp H) (denseVertMk (.probSub H hH c hc)) = 1) ∧
      (denseAuxGraph G p w).edgeIncCard (Fp H) (denseVertMk (.probGlob H hH)) = p - 2 :=
    fun H hH ↦ by
      simp only [Fp, hH, ↓reduceDIte]
      have hs := (hprob_loc ⟨H, hH⟩).choose_spec.choose_spec; exact ⟨hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
  have hFd_ok : ∀ A (hA : A ∈ activeDenseSets G p w), Fd A ⊆ denseGadgetAll A ∧
      (∀ (c) (hc : c ∈ denseNonCoreClasses G p A),
        (denseAuxGraph G p w).edgeIncCard (Fd A) (denseVertMk (.denseClassSub A hA c hc)) = 1) ∧
      (denseAuxGraph G p w).edgeIncCard (Fd A) (denseVertMk (.denseCenterSub A hA)) = 2 ∧
      (denseAuxGraph G p w).edgeIncCard (Fd A) (denseVertMk (.denseGlob A hA)) =
        (denseNonCoreClasses G p A).card := fun A hA ↦ by
    simp only [Fd, hA, ↓reduceDIte]
    have hs := (hdense_loc ⟨A, hA⟩).choose_spec.choose_spec
    exact ⟨hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1⟩
  refine ⟨combDenseEdges E_new Fp Fd,
    combDenseEdges_isIntervalMatching (hEnew_sub_imp hMbar_sub) hFp_ok hFd_ok fun v ↦ ?_, ?_⟩
  · dsimp only; rw [hEnew_deg v]
    have hprob_sum : (∑ H ∈ probKptFinset G p w, SimpleGraph.edgeDegree (Ep H) v) +
        (∑ H ∈ probKptFinset G p w,
          (denseAuxGraph G p w).edgeIncCard (Fp H) (denseVertMk (.orig v))) =
        ∑ H ∈ probKptFinset G p w, SimpleGraph.edgeDegree (Mbar ∩ inducedEdges G H.verts) v := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun H hH ↦ ?_
      simp only [Ep, Fp, hH, ↓reduceDIte]
      exact (hprob_loc ⟨H, hH⟩).choose_spec.choose_spec.2.2.2.2.2 v
    by_cases hvCore : ∃ A ∈ activeDenseSets G p w, v ∈ denseCore G p A
    · obtain ⟨A₀, hA₀, hvC₀⟩ := hvCore
      have hrest0 : SimpleGraph.edgeDegree (Mbar \ U) v = 0 := by
        rw [SimpleGraph.edgeDegree_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e he hve
        exact (Finset.mem_sdiff.mp he).2 (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨A₀, hA₀,
            mem_inducedEdges_of_mem_denseCore hvC₀ (hMbar_sub (Finset.mem_sdiff.mp he).1) hve⟩))
      have hprob0 : ∑ H ∈ probKptFinset G p w,
          SimpleGraph.edgeDegree (Mbar ∩ inducedEdges G H.verts) v = 0 :=
        Finset.sum_eq_zero fun H hH ↦ edgeDegree_eq_zero_of_subset_inducedEdges
          Finset.inter_subset_right fun hvH ↦ Finset.disjoint_left.mp
            (dense_disjoint_problematic hp hb (mem_activeDenseSets_iff.mp hA₀).1 hw_ind
              (mem_probKptFinset_iff.mp hH)) hvH (denseCore_subset A₀ hvC₀)
      have hdense_s : (∑ A ∈ activeDenseSets G p w, SimpleGraph.edgeDegree (Ed A) v) +
          (∑ A ∈ activeDenseSets G p w,
            (denseAuxGraph G p w).edgeIncCard (Fd A) (denseVertMk (.orig v))) =
          SimpleGraph.edgeDegree (Ed A₀) v +
            (denseAuxGraph G p w).edgeIncCard (Fd A₀) (denseVertMk (.orig v)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_single A₀ (fun A' hA' hne ↦ ?_) (fun hnot ↦ absurd hA₀ hnot)
        have hvNotA' : v ∉ A' := fun hvA' ↦ Finset.disjoint_left.mp
          (dense_disjoint_of_ne hp hb (mem_activeDenseSets_iff.mp hA₀).1
            (mem_activeDenseSets_iff.mp hA').1 hne.symm) (denseCore_subset A₀ hvC₀) hvA'
        simp only [Ed, Fd, hA', ↓reduceDIte]
        rw [(hdense_loc ⟨A', hA'⟩).choose_spec.choose_spec.2.2.2.2.2.2.1 v
          fun hc' ↦ hvNotA' (denseCore_subset A' hc')]
        exact edgeDegree_eq_zero_of_subset_inducedEdges Finset.inter_subset_right hvNotA'
      have hbnd :=
        (hdense_loc ⟨A₀, hA₀⟩).choose_spec.choose_spec.2.2.2.2.2.2.2 v hvC₀
      have hdeg_eq : SimpleGraph.edgeDegree (Mbar \ U) v +
          ∑ H ∈ probKptFinset G p w, SimpleGraph.edgeDegree (Ep H) v +
          ∑ A ∈ activeDenseSets G p w, SimpleGraph.edgeDegree (Ed A) v +
          ∑ H ∈ probKptFinset G p w,
            (denseAuxGraph G p w).edgeIncCard (Fp H) (denseVertMk (.orig v)) +
          ∑ A ∈ activeDenseSets G p w,
            (denseAuxGraph G p w).edgeIncCard (Fd A) (denseVertMk (.orig v)) =
          SimpleGraph.edgeDegree (Ed A₀) v +
            (denseAuxGraph G p w).edgeIncCard (Fd A₀) (denseVertMk (.orig v)) := by
        linarith [hrest0, hprob0, hprob_sum, hdense_s]
      dsimp only [Ed, Fd] at hdeg_eq ⊢; simp only [hA₀, ↓reduceDIte] at hdeg_eq ⊢
      rw [origLower_def, origUpper_def, hdeg_eq]; split_ifs <;> omega
    · push Not at hvCore
      have hdense_sum : (∑ A ∈ activeDenseSets G p w, SimpleGraph.edgeDegree (Ed A) v) +
          (∑ A ∈ activeDenseSets G p w,
            (denseAuxGraph G p w).edgeIncCard (Fd A) (denseVertMk (.orig v))) =
          ∑ A ∈ activeDenseSets G p w, SimpleGraph.edgeDegree (Mbar ∩ inducedEdges G A) v := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun A hA ↦ ?_
        simp only [Ed, Fd, hA, ↓reduceDIte]
        exact (hdense_loc ⟨A, hA⟩).choose_spec.choose_spec.2.2.2.2.2.2.1 v (hvCore A hA)
      have hMbar_U := hMbar_deg_part v
      have hMeq' : Mbar = (Mbar \ U) ∪
          (probKptFinset G p w).biUnion (fun H ↦ Mbar ∩ inducedEdges G H.verts) ∪
          (activeDenseSets G p w).biUnion (fun A ↦ Mbar ∩ inducedEdges G A) := hMbar_eq
      rw [← hMeq'] at hMbar_U
      have hdeg_eq : SimpleGraph.edgeDegree (Mbar \ U) v +
          ∑ H ∈ probKptFinset G p w, SimpleGraph.edgeDegree (Ep H) v +
          ∑ A ∈ activeDenseSets G p w, SimpleGraph.edgeDegree (Ed A) v +
          ∑ H ∈ probKptFinset G p w,
            (denseAuxGraph G p w).edgeIncCard (Fp H) (denseVertMk (.orig v)) +
          ∑ A ∈ activeDenseSets G p w,
            (denseAuxGraph G p w).edgeIncCard (Fd A) (denseVertMk (.orig v)) =
          SimpleGraph.edgeDegree Mbar v := by
        linarith [hprob_sum, hdense_sum, hMbar_U]
      rw [origLower_def, origUpper_def, hdeg_eq]
      refine ⟨?_, SimpleGraph.edgeDegree_edgeFinset G (v := v) ▸ edgeDegree_mono hMbar_sub v⟩
      split_ifs with hdeg
      · exact hMbar_deg v hdeg
      · exact Nat.zero_le _
  · rw [combDenseEdges_weight (hEnew_sub_imp hMbar_sub) (fun H hH ↦ (hFp_ok H hH).1)
        (fun A hA ↦ (hFd_ok A hA).1), hEnew_wt]
    have hMwt := hMbar_wt_part; rw [← hMbar_eq] at hMwt
    have hp_wt : (∑ H ∈ probKptFinset G p w, SimpleGraph.edgeSetWeight w (Ep H)) +
        (∑ H ∈ probKptFinset G p w,
          (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) (Fp H)) =
        ∑ H ∈ probKptFinset G p w,
          SimpleGraph.edgeSetWeight w (Mbar ∩ inducedEdges G H.verts) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun H hH ↦ ?_
      simp only [Ep, Fp, hH, ↓reduceDIte]
      exact (hprob_loc ⟨H, hH⟩).choose_spec.choose_spec.2.2.2.2.1
    have hd_wt : (∑ A ∈ activeDenseSets G p w, SimpleGraph.edgeSetWeight w (Ed A)) +
        (∑ A ∈ activeDenseSets G p w,
          (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) (Fd A)) ≤
        ∑ A ∈ activeDenseSets G p w, SimpleGraph.edgeSetWeight w (Mbar ∩ inducedEdges G A) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun A hA ↦ ?_
      simp only [Ed, Fd, hA, ↓reduceDIte]
      exact (hdense_loc ⟨A, hA⟩).choose_spec.choose_spec.2.2.2.2.2.1
    linarith

end CoveringToMatching

end Papers.arxiv_2405_00429
