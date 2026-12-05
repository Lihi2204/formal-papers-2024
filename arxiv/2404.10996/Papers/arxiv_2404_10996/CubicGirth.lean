module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshimi Egawa, Michitaka Furuya, "Forbidden
   subgraphs generating a finite set of graphs with minimum degree three and large girth",
   arXiv:2404.10996, https://arxiv.org/abs/2404.10996v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import PaperLib.Combinatorics.SimpleGraph.Fragment
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Infinitely Many 3-Connected Cubic Graphs of Arbitrarily Large Girth

This module establishes under standard Lean axioms that for every integer `g ≥ 3`, there exist
infinitely many pairwise non-isomorphic finite `3`-vertex-connected `3`-regular simple graphs with
girth at least `g`.

The proof proceeds in two self-contained stages:

1. **Vertex-transitive cubic connectivity**: Every finite connected vertex-transitive `3`-regular
   graph of extended girth at least `5` is `3`-vertex-connected
   (`isVertexConnected_three_of_isVertexTransitive_of_isRegularOfDegree_three`). First,
   vertex-transitivity and existence of a vertex maximizing eccentricity exclude cut vertices,
   yielding `2`-vertex-connectivity. If vertex connectivity were `2`, Mader's crossing argument on
   minimum-order fragments shows that distinct minimum-order fragments are disjoint, partitioning
   the vertex set by automorphism invariance; double-counting external edges across a `2`-vertex
   separator then forces fragment size `2` and exhibits a `4`-cycle, contradicting `5 ≤ egirth`.
2. **Finite Coxeter matrix Cayley graphs**: Evaluating the Tits reflection representation of the
   three-generator universal Coxeter group `⟨s₀, s₁, s₂ | sᵢ² = 1⟩` on `(1, 1, 1) ∈ ℤ³` shows that
   every non-empty reduced word `w` has positive integer entries bounded by `4 ^ |w|` with maximum
   entry at least `3`. Reducing modulo `N = 4 ^ g' + 4` inside `(Matrix (Fin 3) (Fin 3) (ZMod N))ˣ`
   produces a finite connected vertex-transitive `3`-regular Cayley graph with no cycles shorter
   than `g'`.

## Main declarations

* `isVertexConnected_three_of_isVertexTransitive_of_isRegularOfDegree_three`: every finite
  connected vertex-transitive `3`-regular graph with `5 ≤ G.egirth` is `3`-vertex-connected.
* `exists_cubic_three_vertexConnected_girth_ge`: for every `g ≥ 3` and `M : ℕ`, there exists a
  `3`-vertex-connected `3`-regular graph on `Fin n` (`M ≤ n`) with girth at least `g`.
* `exists_infinite_cubic_three_vertexConnected_girth_ge`: for every `g ≥ 3`, there exists a
  strictly increasing sequence of orders `n : ℕ → ℕ` and pairwise non-isomorphic
  `3`-vertex-connected `3`-regular graphs on `Fin (n k)` of girth at least `g`.

## Source correspondence

* `main.tex`, `\label{lem-nec-1}`:
  `exists_cubic_three_vertexConnected_girth_ge`,
  `exists_infinite_cubic_three_vertexConnected_girth_ge`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_10996

open SimpleGraph

/-! ### 1. 3-Connectivity of Finite Vertex-Transitive Cubic Graphs of Girth at Least Five -/

section VertexTransitiveCubic

variable {V : Type*}

private lemma isVertexConnected_two_of_isVertexTransitive [Finite V] {G : SimpleGraph V}
    (hcard : 3 ≤ ENat.card V) (hconn : G.Connected) (hvt : G.IsVertexTransitive) :
    G.IsVertexConnected 2 := by
  classical
  let x : V := hconn.nonempty.some
  obtain ⟨y, hy_ecc⟩ := exists_edist_eq_eccent_of_finite (G := G) x
  have hwalk_avoid : ∀ z : V, z ≠ y → ∃ p : G.Walk x z, y ∉ p.support := by
    intro z hzy
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_edist x z
    refine ⟨p, fun hy_mem ↦ ?_⟩
    let q := p.takeUntil y hy_mem
    let r := p.dropUntil y hy_mem
    have happend : q.append r = p := p.take_spec hy_mem
    have hr_pos : 0 < r.length := by
      cases r with
      | nil => exact False.elim (hzy rfl)
      | cons _ _ => simp
    have hq_lt : q.length < p.length := by
      have hlen := congrArg Walk.length happend
      rw [Walk.length_append] at hlen
      omega
    have hed_le : G.edist x y ≤ q.length := q.edist_le
    have hp_le : (p.length : ℕ∞) ≤ G.edist x y := by
      rw [hp, hy_ecc]
      exact edist_le_eccent
    have hlt_coe : (q.length : ℕ∞) < (p.length : ℕ∞) := Nat.cast_lt.mpr hq_lt
    exact (hlt_coe.trans_le (hp_le.trans hed_le)).false
  have hnot_cut_y : ¬ G.IsCutVertex y := by
    rw [isCutVertex_iff_exists_forall_walk_mem_support]
    rintro ⟨u, w, huy, hwy, -, hall⟩
    obtain ⟨pu, hpu⟩ := hwalk_avoid u huy
    obtain ⟨pw, hpw⟩ := hwalk_avoid w hwy
    have hmem := hall (pu.reverse.append pw)
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hmem
    exact hmem.elim hpu hpw
  refine isVertexConnected_two_iff.mpr ⟨hcard, hconn, fun v hv ↦ hnot_cut_y ?_⟩
  obtain ⟨φ, hφ⟩ := isVertexTransitive_iff.mp hvt y v
  rw [isCutVertex_iff_exists_forall_walk_mem_support] at hv ⊢
  obtain ⟨u, w, huv, hwv, _, hall⟩ := hv
  refine ⟨φ.symm u, φ.symm w,
    fun h ↦ huv (by rw [← φ.apply_symm_apply u, h, hφ]),
    fun h ↦ hwv (by rw [← φ.apply_symm_apply w, h, hφ]),
    hconn _ _, fun q ↦ ?_⟩
  let q' : G.Walk u w := (q.map φ.toHom).copy (φ.apply_symm_apply u) (φ.apply_symm_apply w)
  have hv_mem : v ∈ q'.support := hall q'
  rw [Walk.support_copy, Walk.support_map, List.mem_map] at hv_mem
  obtain ⟨z, hz, hφz⟩ := hv_mem
  exact φ.injective (hφz.trans hφ.symm) ▸ hz

private lemma ncard_inter_semifragment_partition [Finite V] {S F : Set V}
    (hFS : Disjoint F S) (X : Set V) :
    (X ∩ F).ncard + (X ∩ S).ncard + (X ∩ (S ∪ F)ᶜ).ncard = X.ncard := by
  have hd1 : Disjoint (X ∩ F) (X ∩ S) :=
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ Set.disjoint_left.mp hFS hx₁.2 hx₂.2
  have hd2 : Disjoint ((X ∩ F) ∪ (X ∩ S)) (X ∩ (S ∪ F)ᶜ) := by
    refine Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ ?_
    rcases hx₁ with ⟨_, hF⟩ | ⟨_, hS⟩
    · exact hx₂.2 (Or.inr hF)
    · exact hx₂.2 (Or.inl hS)
  have hunion : ((X ∩ F) ∪ (X ∩ S)) ∪ (X ∩ (S ∪ F)ᶜ) = X := by
    ext z
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
    by_cases hzS : z ∈ S <;> by_cases hzF : z ∈ F <;> tauto
  calc
    (X ∩ F).ncard + (X ∩ S).ncard + (X ∩ (S ∪ F)ᶜ).ncard
      = ((X ∩ F) ∪ (X ∩ S)).ncard + (X ∩ (S ∪ F)ᶜ).ncard := by
          rw [Set.ncard_union_eq hd1 (Set.toFinite _) (Set.toFinite _)]
    _ = (((X ∩ F) ∪ (X ∩ S)) ∪ (X ∩ (S ∪ F)ᶜ)).ncard := by
          rw [Set.ncard_union_eq hd2 (Set.toFinite _) (Set.toFinite _)]
    _ = X.ncard := by rw [hunion]

private lemma ncard_union_three_le (A B C : Set V) :
    (A ∪ B ∪ C).ncard ≤ A.ncard + B.ncard + C.ncard :=
  (Set.ncard_union_le (A ∪ B) C).trans (Nat.add_le_add_right (Set.ncard_union_le A B) _)

private lemma eq_of_inter_nonempty_of_isFragment_min [Finite V] {G : SimpleGraph V}
    (hvc : G.vertexConnectivity = 2) {m : ℕ}
    (hmin : ∀ S F : Set V, G.IsFragment S F → m ≤ F.ncard)
    {S₁ F₁ S₂ F₂ : Set V} (h₁ : G.IsFragment S₁ F₁) (h₂ : G.IsFragment S₂ F₂)
    (hm₁ : F₁.ncard = m) (hm₂ : F₂.ncard = m) (hne : (F₁ ∩ F₂).Nonempty) :
    F₁ = F₂ := by
  by_contra hneq
  have hnot_sub : ¬ (F₁ ⊆ F₂) := fun hsub ↦
    hneq (Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite F₂))
  have hssub : F₁ ∩ F₂ ⊂ F₁ := ⟨Set.inter_subset_left, fun hsup ↦
    hnot_sub (hsup.trans Set.inter_subset_right)⟩
  have hlt_m : (F₁ ∩ F₂).ncard < m := hm₁ ▸ Set.ncard_lt_ncard hssub (Set.toFinite F₁)
  have hpos_in : 1 ≤ (F₁ ∩ F₂).ncard := (Set.ncard_pos (Set.toFinite _)).mpr hne
  let T_in : Set V := (S₁ ∩ F₂) ∪ (S₁ ∩ S₂) ∪ (F₁ ∩ S₂)
  have hsemi_in : G.IsSemifragment T_in (F₁ ∩ F₂) := h₁.1.inter h₂.1 hne
  have hT_in_ge : 2 ≤ T_in.ncard := by
    have hle := hsemi_in.isVertexCut.vertexConnectivity_le
    rw [hvc, ← (Set.toFinite T_in).cast_ncard_eq] at hle
    exact_mod_cast hle
  have hT_in_ne : T_in.ncard ≠ 2 := by
    intro heq
    have hfrag : G.IsFragment T_in (F₁ ∩ F₂) := by
      rw [isFragment_def]
      refine ⟨hsemi_in, ?_⟩
      rw [hvc, ← (Set.toFinite T_in).cast_ncard_eq, heq]
      rfl
    exact (hmin T_in (F₁ ∩ F₂) hfrag).not_gt hlt_m
  have hT_in_sum : 3 ≤ (S₁ ∩ F₂).ncard + (S₁ ∩ S₂).ncard + (F₁ ∩ S₂).ncard :=
    (by omega : 3 ≤ T_in.ncard).trans (ncard_union_three_le _ _ _)
  let B₁ : Set V := (S₁ ∪ F₁)ᶜ
  let B₂ : Set V := (S₂ ∪ F₂)ᶜ
  have hB₁_ge : m ≤ B₁.ncard := hmin S₁ B₁ h₁.compl
  have hS₁_card : S₁.ncard = 2 := h₁.ncard_eq_of_vertexConnectivity_eq hvc
  have hS₂_card : S₂.ncard = 2 := h₂.ncard_eq_of_vertexConnectivity_eq hvc
  have hp_S₁ : (S₁ ∩ F₂).ncard + (S₁ ∩ S₂).ncard + (S₁ ∩ B₂).ncard = 2 :=
    (ncard_inter_semifragment_partition h₂.1.1 S₁).trans hS₁_card
  have hp_S₂ : (F₁ ∩ S₂).ncard + (S₁ ∩ S₂).ncard + (B₁ ∩ S₂).ncard = 2 := by
    simpa only [Set.inter_comm S₂] using
      (ncard_inter_semifragment_partition h₁.1.1 S₂).trans hS₂_card
  have hp_F₂ : (F₁ ∩ F₂).ncard + (S₁ ∩ F₂).ncard + (B₁ ∩ F₂).ncard = m := by
    simpa only [Set.inter_comm F₂] using (ncard_inter_semifragment_partition h₁.1.1 F₂).trans hm₂
  have hp_B₁ : (B₁ ∩ F₂).ncard + (B₁ ∩ S₂).ncard + (B₁ ∩ B₂).ncard = B₁.ncard :=
    ncard_inter_semifragment_partition h₂.1.1 B₁
  have hB_inter_pos : 0 < (B₁ ∩ B₂).ncard := by omega
  have hB_ne : (B₁ ∩ B₂).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  let T_out : Set V := (S₁ ∩ B₂) ∪ (S₁ ∩ S₂) ∪ (B₁ ∩ S₂)
  have hsemi_out : G.IsSemifragment T_out (B₁ ∩ B₂) := h₁.compl.1.inter h₂.compl.1 hB_ne
  have hT_out_ge : 2 ≤ T_out.ncard := by
    have hle := hsemi_out.isVertexCut.vertexConnectivity_le
    rw [hvc, ← (Set.toFinite T_out).cast_ncard_eq] at hle
    exact_mod_cast hle
  have hT_out_sum : 2 ≤ (S₁ ∩ B₂).ncard + (S₁ ∩ S₂).ncard + (B₁ ∩ S₂).ncard :=
    hT_out_ge.trans (ncard_union_three_le _ _ _)
  omega

private lemma egirth_le_four_of_four_cycle {G : SimpleGraph V} {x y s₁ s₂ : V}
    (hxy : x ≠ y) (hs : s₁ ≠ s₂) (hxs₁ : x ≠ s₁) (hxs₂ : x ≠ s₂)
    (hys₁ : y ≠ s₁) (hys₂ : y ≠ s₂)
    (hadj₁ : G.Adj x s₁) (hadj₂ : G.Adj s₁ y) (hadj₃ : G.Adj y s₂) (hadj₄ : G.Adj s₂ x) :
    G.egirth ≤ 4 := by
  let p : G.Walk s₁ x := .cons hadj₂ (.cons hadj₃ (.cons hadj₄ .nil))
  have hp_path : p.IsPath := by
    rw [Walk.isPath_def]
    simp only [p, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false]
    refine ⟨?_, ?_, ?_, not_false, List.nodup_nil⟩
    · rintro (h | h | h)
      · exact hys₁ h.symm
      · exact hs h
      · exact hxs₁ h.symm
    · rintro (h | h)
      · exact hys₂ h
      · exact hxy h.symm
    · exact hxs₂.symm
  have hnot_edge : s(x, s₁) ∉ p.edges := by
    simp only [p, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
    rintro (h | h | h)
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hxs₁ h1
      · exact hxy h1
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hxy h1
      · exact hxs₂ h1
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hxs₂ h1
      · exact hs h2
  have hcyc : (Walk.cons hadj₁ p).IsCycle :=
    (Walk.cons_isCycle_iff p hadj₁).mpr ⟨hp_path, hnot_edge⟩
  exact hcyc.egirth_le_length.trans (by simp [p])

/-- Every finite connected vertex-transitive `3`-regular simple graph of extended girth at least `5`
is `3`-vertex-connected. -/
theorem isVertexConnected_three_of_isVertexTransitive_of_isRegularOfDegree_three
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hvt : G.IsVertexTransitive) (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree 3) (hgirth : 5 ≤ G.egirth) :
    G.IsVertexConnected 3 := by
  classical
  by_contra hnot3
  have hne_V : Nonempty V := hconn.nonempty
  let v₀ : V := hne_V.some
  have hcard_V : 4 ≤ Fintype.card V := by
    have hlt := G.degree_lt_card_verts v₀
    have hd := hreg v₀
    omega
  have hecard_V : 4 ≤ ENat.card V := by
    rw [ENat.card_eq_coe_fintype_card]
    exact_mod_cast hcard_V
  have hne_top : G ≠ ⊤ := by
    rintro rfl
    have hgtop := egirth_top (le_trans (by decide : (3 : ℕ∞) ≤ 4) hecard_V)
    rw [hgtop] at hgirth
    exact (by decide : ¬ ((5 : ℕ∞) ≤ 3)) hgirth
  have hvc2 : G.IsVertexConnected 2 :=
    isVertexConnected_two_of_isVertexTransitive
      (le_trans (by decide : (3 : ℕ∞) ≤ 4) hecard_V) hconn hvt
  have hvc_eq : G.vertexConnectivity = 2 := by
    have hge : 2 ≤ G.vertexConnectivity :=
      (isVertexConnected_iff_le_vertexConnectivity (G := G) (k := 2)).mp hvc2
    have hnot_le : ¬ (3 ≤ G.vertexConnectivity) :=
      mt (isVertexConnected_iff_le_vertexConnectivity (G := G) (k := 3)).mpr hnot3
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp G.vertexConnectivity_ne_top
    rw [← hk] at hge hnot_le ⊢
    norm_cast at hge hnot_le ⊢
    omega
  have hex_frag : ∃ n : ℕ, ∃ S F : Set V, G.IsFragment S F ∧ F.ncard = n := by
    obtain ⟨S, F, hF⟩ := exists_isFragment_of_ne_top (G := G) hne_top
    exact ⟨F.ncard, S, F, hF, rfl⟩
  let m : ℕ := Nat.find hex_frag
  have hm_spec : ∃ S F : Set V, G.IsFragment S F ∧ F.ncard = m := Nat.find_spec hex_frag
  have hm_min : ∀ S F : Set V, G.IsFragment S F → m ≤ F.ncard := fun S F hF ↦
    Nat.find_min' hex_frag ⟨S, F, hF, rfl⟩
  obtain ⟨S_base, F_base, hF_base, hm_base⟩ := hm_spec
  have hm_ge_two : 2 ≤ m := by
    by_contra! hlt
    have hpos : 1 ≤ F_base.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hF_base.1.2.1
    have hcard1 : F_base.ncard = 1 := by omega
    obtain ⟨u, rfl⟩ := Set.ncard_eq_one.mp hcard1
    have hS_eq : G.neighborSet u = S_base := by
      rw [← externalNeighborSet_singleton, hF_base.externalNeighborSet_eq (Set.toFinite _)]
    have hdeg_u : (G.neighborSet u).ncard = 3 := by rw [ncard_neighborSet, hreg u]
    have hS_card : S_base.ncard = 2 := hF_base.ncard_eq_of_vertexConnectivity_eq hvc_eq
    rw [hS_eq] at hdeg_u
    omega
  let isAtom (F : Set V) : Prop := (∃ S : Set V, G.IsFragment S F) ∧ F.ncard = m
  have hatom_eq : ∀ {F₁ F₂ : Set V}, isAtom F₁ → isAtom F₂ → (F₁ ∩ F₂).Nonempty → F₁ = F₂ := by
    rintro F₁ F₂ ⟨⟨S₁, h₁⟩, hm₁⟩ ⟨⟨S₂, h₂⟩, hm₂⟩ hne
    exact eq_of_inter_nonempty_of_isFragment_min hvc_eq hm_min h₁ h₂ hm₁ hm₂ hne
  have hatom_iso : ∀ (φ : G ≃g G) {F : Set V}, isAtom F → isAtom (φ '' F) := by
    rintro φ F ⟨⟨S, hF⟩, hmF⟩
    exact ⟨⟨φ '' S, (φ.isFragment_iff S F).mpr hF⟩,
      (Set.ncard_image_of_injective F φ.injective).trans hmF⟩
  obtain ⟨a₀, ha₀⟩ := hF_base.1.2.1
  have hex_atom : ∀ v : V, ∃ F : Set V, isAtom F ∧ v ∈ F := by
    intro v
    obtain ⟨φ, rfl⟩ := isVertexTransitive_iff.mp hvt a₀ v
    exact ⟨φ '' F_base, hatom_iso φ ⟨⟨S_base, hF_base⟩, hm_base⟩, ⟨a₀, ha₀, rfl⟩⟩
  let atomOf (v : V) : Set V := (hex_atom v).choose
  have hatomOf_isAtom : ∀ v : V, isAtom (atomOf v) := fun v ↦ (hex_atom v).choose_spec.1
  have hmem_atomOf : ∀ v : V, v ∈ atomOf v := fun v ↦ (hex_atom v).choose_spec.2
  have hatomOf_unique : ∀ {v : V} {F : Set V}, isAtom F → v ∈ F → F = atomOf v :=
    fun {v F} hF hv ↦ hatom_eq hF (hatomOf_isAtom v) ⟨v, hv, hmem_atomOf v⟩
  have hatomOf_map : ∀ (φ : G ≃g G) (u : V), atomOf (φ u) = φ '' atomOf u := fun φ u ↦
    (hatomOf_unique (hatom_iso φ (hatomOf_isAtom u)) ⟨u, hmem_atomOf u, rfl⟩).symm
  let extFinset (v : V) : Finset V := G.neighborFinset v \ (atomOf v).toFinset
  let extDeg (v : V) : ℕ := (extFinset v).card
  have hextDeg_map : ∀ (φ : G ≃g G) (u : V), extDeg (φ u) = extDeg u := by
    intro φ u
    symm
    refine Finset.card_bij (fun z _ ↦ φ z) (fun z hz ↦ ?_) (fun z₁ _ z₂ _ h ↦ φ.injective h)
      (fun w hw ↦ ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩)
    · simp only [extFinset, Finset.mem_sdiff, mem_neighborFinset, Set.mem_toFinset] at hz ⊢
      rw [hatomOf_map, φ.map_adj_iff]
      exact ⟨hz.1, fun ⟨x, hx, hxeq⟩ ↦ hz.2 (φ.injective hxeq ▸ hx)⟩
    · simp only [extFinset, Finset.mem_sdiff, mem_neighborFinset, Set.mem_toFinset] at hw ⊢
      rw [hatomOf_map] at hw
      have hadj_uw : G.Adj u (φ.symm w) := by
        rw [← φ.map_adj_iff, φ.apply_symm_apply]
        exact hw.1
      refine ⟨hadj_uw, fun hmem ↦ hw.2 ?_⟩
      exact ⟨φ.symm w, hmem, φ.apply_symm_apply w⟩
  let c : ℕ := extDeg v₀
  have hextDeg_const : ∀ v : V, extDeg v = c := by
    intro v
    obtain ⟨φ, rfl⟩ := isVertexTransitive_iff.mp hvt v₀ v
    exact hextDeg_map φ v₀
  let F₀ : Set V := atomOf v₀
  obtain ⟨S₀', hF₀'⟩ := (hatomOf_isAtom v₀).1
  have hS₀'_eq : G.externalNeighborSet F₀ = S₀' := hF₀'.externalNeighborSet_eq (Set.toFinite _)
  let S₀ : Set V := G.externalNeighborSet F₀
  have hF₀ : G.IsFragment S₀ F₀ := by
    change G.IsFragment (G.externalNeighborSet F₀) F₀
    rwa [hS₀'_eq]
  have hS₀_card : S₀.toFinset.card = 2 := by
    rw [← Set.ncard_eq_toFinset_card']
    exact hF₀.ncard_eq_of_vertexConnectivity_eq hvc_eq
  have hF₀_card : F₀.toFinset.card = m := by
    rw [← Set.ncard_eq_toFinset_card']
    exact (hatomOf_isAtom v₀).2
  have hext_eq_filter : ∀ a ∈ F₀, extFinset a = S₀.toFinset.filter (G.Adj a) := by
    intro a ha
    have ha_atom : atomOf a = F₀ := (hatomOf_unique (hatomOf_isAtom v₀) ha).symm
    ext z
    simp only [extFinset, ha_atom, Finset.mem_sdiff, mem_neighborFinset, Set.mem_toFinset,
      Finset.mem_filter, S₀, mem_externalNeighborSet_iff]
    exact ⟨fun ⟨hadj, hzF⟩ ↦ ⟨⟨hzF, a, ha, hadj⟩, hadj⟩, fun ⟨⟨hzF, _⟩, hadj⟩ ↦ ⟨hadj, hzF⟩⟩
  have hc_pos : 1 ≤ c := by
    have hS₀_ne : S₀.toFinset.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨s, hs⟩ := hS₀_ne
    rw [Set.mem_toFinset, mem_externalNeighborSet_iff] at hs
    obtain ⟨hsF, a, ha, hadj⟩ := hs
    rw [← hextDeg_const a]
    refine Finset.card_pos.mpr ⟨s, ?_⟩
    rw [hext_eq_filter a ha, Finset.mem_filter, Set.mem_toFinset]
    exact ⟨⟨hsF, a, ha, hadj⟩, hadj⟩
  let E : Finset (V × V) := (F₀.toFinset ×ˢ S₀.toFinset).filter (fun p ↦ G.Adj p.1 p.2)
  have hE_left : E.card = m * c := by
    rw [Finset.card_filter, Finset.sum_product]
    have hrow : ∀ a ∈ F₀.toFinset,
        (∑ s ∈ S₀.toFinset, if G.Adj a s then 1 else 0) = c := by
      intro a ha
      rw [← Finset.card_filter, ← hext_eq_filter a (Set.mem_toFinset.mp ha)]
      exact hextDeg_const a
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, hF₀_card, smul_eq_mul]
  have hE_right : E.card ≤ 2 * c := by
    rw [Finset.card_filter, Finset.sum_product_right]
    have hcol : ∀ s ∈ S₀.toFinset,
        (∑ a ∈ F₀.toFinset, if G.Adj a s then 1 else 0) ≤ c := by
      intro s hs
      rw [← Finset.card_filter, ← hextDeg_const s]
      refine Finset.card_le_card fun a ha ↦ ?_
      rw [Finset.mem_filter, Set.mem_toFinset] at ha
      have hs_mem : s ∈ G.externalNeighborSet F₀ := Set.mem_toFinset.mp hs
      rw [mem_externalNeighborSet_iff] at hs_mem
      have hs_not : s ∉ F₀ := hs_mem.1
      have ha_not : a ∉ atomOf s := by
        intro has
        have heq_atom : F₀ = atomOf s :=
          hatom_eq (hatomOf_isAtom v₀) (hatomOf_isAtom s) ⟨a, ha.1, has⟩
        exact hs_not (heq_atom.symm ▸ hmem_atomOf s)
      simp only [extFinset, Finset.mem_sdiff, mem_neighborFinset, Set.mem_toFinset]
      exact ⟨ha.2.symm, ha_not⟩
    calc
      ∑ s ∈ S₀.toFinset, ∑ a ∈ F₀.toFinset, (if G.Adj a s then 1 else 0)
        ≤ ∑ _s ∈ S₀.toFinset, c := Finset.sum_le_sum hcol
      _ = 2 * c := by rw [Finset.sum_const, hS₀_card, smul_eq_mul]
  have hm_eq_two : m = 2 := by
    have hmc : m * c ≤ 2 * c := hE_left ▸ hE_right
    have hm_le : m ≤ 2 := Nat.le_of_mul_le_mul_right hmc (by omega)
    omega
  obtain ⟨x, y, hxy, hF₀_pair⟩ := Finset.card_eq_two.mp (hF₀_card.trans hm_eq_two)
  obtain ⟨s₁, s₂, hs, hS₀_pair⟩ := Finset.card_eq_two.mp hS₀_card
  have hdisj_FS : Disjoint F₀.toFinset S₀.toFinset := Set.disjoint_toFinset.mpr hF₀.1.1
  have hxF : x ∈ F₀ := Set.mem_toFinset.mp (by rw [hF₀_pair]; simp)
  have hyF : y ∈ F₀ := Set.mem_toFinset.mp (by rw [hF₀_pair]; simp)
  have hs₁_mem : s₁ ∈ S₀.toFinset := by rw [hS₀_pair]; simp
  have hs₂_mem : s₂ ∈ S₀.toFinset := by rw [hS₀_pair]; simp
  have hxs₁ : x ≠ s₁ := fun h ↦
    Finset.disjoint_left.mp hdisj_FS (Set.mem_toFinset.mpr hxF) (h ▸ hs₁_mem)
  have hxs₂ : x ≠ s₂ := fun h ↦
    Finset.disjoint_left.mp hdisj_FS (Set.mem_toFinset.mpr hxF) (h ▸ hs₂_mem)
  have hys₁ : y ≠ s₁ := fun h ↦
    Finset.disjoint_left.mp hdisj_FS (Set.mem_toFinset.mpr hyF) (h ▸ hs₁_mem)
  have hys₂ : y ≠ s₂ := fun h ↦
    Finset.disjoint_left.mp hdisj_FS (Set.mem_toFinset.mpr hyF) (h ▸ hs₂_mem)
  have hnb_sub : ∀ {u v : V}, u ∈ F₀ → u ≠ v → (F₀.toFinset = {u, v}) →
      G.neighborFinset u = {v, s₁, s₂} := by
    intro u v huF huv hpair
    have hsub : G.neighborFinset u ⊆ {v, s₁, s₂} := by
      intro z hz
      rw [mem_neighborFinset] at hz
      have hne_uz : z ≠ u := hz.ne'
      rcases hF₀.1.mem_or_mem_of_adj huF hz with hzF | hzS
      · have hz_mem : z ∈ ({u, v} : Finset V) := hpair ▸ Set.mem_toFinset.mpr hzF
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz_mem ⊢
        exact Or.inl (hz_mem.resolve_left hne_uz)
      · have hz_mem : z ∈ ({s₁, s₂} : Finset V) := hS₀_pair ▸ Set.mem_toFinset.mpr hzS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz_mem ⊢
        exact Or.inr hz_mem
    have hcard_le : ({v, s₁, s₂} : Finset V).card ≤ 3 :=
      (Finset.card_insert_le v {s₁, s₂}).trans (Nat.add_le_add_right (Finset.card_le_two) 1)
    have hcard_nb : (G.neighborFinset u).card = 3 := hreg u
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  have hnb_x : G.neighborFinset x = {y, s₁, s₂} := hnb_sub hxF hxy hF₀_pair
  have hnb_y : G.neighborFinset y = {x, s₁, s₂} :=
    hnb_sub hyF hxy.symm (by rw [hF₀_pair, Finset.pair_comm])
  have hadj_xs₁ : G.Adj x s₁ := (mem_neighborFinset G x s₁).mp (by rw [hnb_x]; simp)
  have hadj_xs₂ : G.Adj x s₂ := (mem_neighborFinset G x s₂).mp (by rw [hnb_x]; simp)
  have hadj_ys₁ : G.Adj y s₁ := (mem_neighborFinset G y s₁).mp (by rw [hnb_y]; simp)
  have hadj_ys₂ : G.Adj y s₂ := (mem_neighborFinset G y s₂).mp (by rw [hnb_y]; simp)
  have hg4 : G.egirth ≤ 4 :=
    egirth_le_four_of_four_cycle hxy hs hxs₁ hxs₂ hys₁ hys₂
      hadj_xs₁ hadj_ys₁.symm hadj_ys₂ hadj_xs₂.symm
  exact (by decide : ¬ ((5 : ℕ∞) ≤ 4)) (hgirth.trans hg4)

end VertexTransitiveCubic

/-! ### 2. Explicit Three-Generator Coxeter Matrix Cayley Graphs Modulo `N` -/

section CoxeterCayley

private def coxeterMat (i : Fin 3) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun r c ↦ if r = i then (if c = i then -1 else 2) else (if r = c then 1 else 0)

private lemma coxeterMat_mul_self (i : Fin 3) : coxeterMat i * coxeterMat i = 1 := by
  ext r c
  fin_cases i <;> fin_cases r <;> fin_cases c <;>
    simp [coxeterMat, Matrix.mul_apply, Fin.sum_univ_three]

private lemma coxeterMat_mulVec_apply (i r : Fin 3) (v : Fin 3 → ℤ) :
    (coxeterMat i).mulVec v r =
      if r = i then 2 * (v 0 + v 1 + v 2) - 3 * v i else v r := by
  fin_cases i <;> fin_cases r <;>
    simp [coxeterMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

private def oneVec : Fin 3 → ℤ := fun _ ↦ 1

private def evalWord (w : List (Fin 3)) : Fin 3 → ℤ :=
  w.foldr (fun i v ↦ (coxeterMat i).mulVec v) oneVec

private lemma evalWord_eq_prod_mulVec (w : List (Fin 3)) :
    evalWord w = (w.map coxeterMat).prod.mulVec oneVec := by
  induction w with
  | nil => simp [evalWord, Matrix.one_mulVec]
  | cons i rest ih =>
    simp only [evalWord, List.foldr_cons, List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec]
    rw [← ih]
    rfl

private lemma coxeterStep_bounds {i₀ i₁ : Fin 3} (hne : i₀ ≠ i₁) {v : Fin 3 → ℤ} {B : ℤ}
    (hv1 : ∀ j : Fin 3, 1 ≤ v j)
    (hv2 : ∀ j : Fin 3, j ≠ i₁ → v j + 2 ≤ v i₁)
    (hv3 : ∀ j : Fin 3, v j ≤ B) :
    (∀ j : Fin 3, 1 ≤ (coxeterMat i₀).mulVec v j) ∧
    (∀ j : Fin 3, j ≠ i₀ → (coxeterMat i₀).mulVec v j + 2 ≤ (coxeterMat i₀).mulVec v i₀) ∧
    (∀ j : Fin 3, (coxeterMat i₀).mulVec v j ≤ 4 * B) := by
  have hex_k : ∃ k : Fin 3, k ≠ i₀ ∧ k ≠ i₁ ∧ v 0 + v 1 + v 2 = v i₀ + v i₁ + v k ∧
      ∀ j : Fin 3, j ≠ i₀ → j = i₁ ∨ j = k := by
    fin_cases i₀ <;> fin_cases i₁
    · exact False.elim (hne rfl)
    · refine ⟨2, by decide, by decide, ?_, fun j hj ↦ ?_⟩
      · change v 0 + v 1 + v 2 = v 0 + v 1 + v 2; ring
      · fin_cases j <;> [exact False.elim (hj rfl); exact Or.inl rfl; exact Or.inr rfl]
    · refine ⟨1, by decide, by decide, ?_, fun j hj ↦ ?_⟩
      · change v 0 + v 1 + v 2 = v 0 + v 2 + v 1; ring
      · fin_cases j <;> [exact False.elim (hj rfl); exact Or.inr rfl; exact Or.inl rfl]
    · refine ⟨2, by decide, by decide, ?_, fun j hj ↦ ?_⟩
      · change v 0 + v 1 + v 2 = v 1 + v 0 + v 2; ring
      · fin_cases j <;> [exact Or.inl rfl; exact False.elim (hj rfl); exact Or.inr rfl]
    · exact False.elim (hne rfl)
    · refine ⟨0, by decide, by decide, ?_, fun j hj ↦ ?_⟩
      · change v 0 + v 1 + v 2 = v 1 + v 2 + v 0; ring
      · fin_cases j <;> [exact Or.inr rfl; exact False.elim (hj rfl); exact Or.inl rfl]
    · refine ⟨1, by decide, by decide, ?_, fun j hj ↦ ?_⟩
      · change v 0 + v 1 + v 2 = v 2 + v 0 + v 1; ring
      · fin_cases j <;> [exact Or.inl rfl; exact Or.inr rfl; exact False.elim (hj rfl)]
    · refine ⟨0, by decide, by decide, ?_, fun j hj ↦ ?_⟩
      · change v 0 + v 1 + v 2 = v 2 + v 1 + v 0; ring
      · fin_cases j <;> [exact Or.inr rfl; exact Or.inl rfl; exact False.elim (hj rfl)]
    · exact False.elim (hne rfl)
  obtain ⟨k, -, -, hsum, hj_or⟩ := hex_k
  have hi₀_eq : (coxeterMat i₀).mulVec v i₀ = 2 * v i₁ + 2 * v k - v i₀ := by
    rw [coxeterMat_mulVec_apply, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl), hsum]
    ring
  have h01 : v i₀ + 2 ≤ v i₁ := hv2 i₀ hne
  have hk_1 : 1 ≤ v k := hv1 k
  have hi₀_1 : 1 ≤ v i₀ := hv1 i₀
  have hi₁_B : v i₁ ≤ B := hv3 i₁
  have hk_B : v k ≤ B := hv3 k
  refine ⟨fun j ↦ ?_, fun j hj ↦ ?_, fun j ↦ ?_⟩
  · by_cases hj : j = i₀
    · rw [hj, hi₀_eq]; omega
    · rw [coxeterMat_mulVec_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hj h)]
      exact hv1 j
  · rw [coxeterMat_mulVec_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hj h), hi₀_eq]
    rcases hj_or j hj with rfl | rfl <;> omega
  · by_cases hj : j = i₀
    · rw [hj, hi₀_eq]; omega
    · rw [coxeterMat_mulVec_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hj h)]
      have hj_B := hv3 j
      have hB_pos : 1 ≤ B := (hv1 0).trans (hv3 0)
      omega

private lemma evalWord_bounds :
    ∀ {i₀ : Fin 3} {rest : List (Fin 3)}, (i₀ :: rest).IsChain (· ≠ ·) →
      (∀ j : Fin 3, 1 ≤ evalWord (i₀ :: rest) j) ∧
      (∀ j : Fin 3, j ≠ i₀ → evalWord (i₀ :: rest) j + 2 ≤ evalWord (i₀ :: rest) i₀) ∧
      (∀ j : Fin 3, evalWord (i₀ :: rest) j ≤ (4 : ℤ) ^ (i₀ :: rest).length)
  | i₀, [], _ => by
    refine ⟨fun j ↦ ?_, fun j hj ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i₀ <;> fin_cases j <;> simp [evalWord, oneVec, coxeterMat_mulVec_apply]
    · fin_cases i₀ <;> fin_cases j <;> simp_all [evalWord, oneVec, coxeterMat_mulVec_apply]
    · fin_cases i₀ <;> fin_cases j <;> simp [evalWord, oneVec, coxeterMat_mulVec_apply]
  | i₀, i₁ :: rest, hchain => by
    obtain ⟨hne, hrest⟩ := List.isChain_cons_cons.mp hchain
    obtain ⟨hv1, hv2, hv3⟩ := evalWord_bounds hrest
    have hpow : 4 * (4 : ℤ) ^ (i₁ :: rest).length = (4 : ℤ) ^ (i₀ :: i₁ :: rest).length := by
      simp [pow_succ, mul_comm]
    simpa only [evalWord, List.foldr_cons, hpow] using coxeterStep_bounds hne hv1 hv2 hv3

private def coxeterUnit (N : ℕ) (i : Fin 3) : (Matrix (Fin 3) (Fin 3) (ZMod N))ˣ :=
  let φ := (Int.castRingHom (ZMod N)).mapMatrix (m := Fin 3)
  let M := φ (coxeterMat i)
  have hsq : M * M = 1 := by rw [← map_mul, coxeterMat_mul_self, map_one]
  ⟨M, M, hsq, hsq⟩

private lemma coxeterUnit_mul_self (N : ℕ) (i : Fin 3) :
    coxeterUnit N i * coxeterUnit N i = 1 := by
  ext r c
  exact congrFun (congrFun (coxeterUnit N i).val_inv r) c

private lemma neg_one_ne_one_zmod {N : ℕ} (hN : 4 ≤ N) : (-1 : ZMod N) ≠ (1 : ZMod N) := by
  intro heq
  have htwo : ((2 : ℕ) : ZMod N) = 0 := by
    have hadd : (-1 : ZMod N) + 1 = (1 : ZMod N) + 1 := congrArg (· + 1) heq
    rw [neg_add_cancel] at hadd
    exact_mod_cast hadd.symm
  have hdvd : N ∣ 2 := (ZMod.natCast_eq_zero_iff 2 N).mp htwo
  have hle : N ≤ 2 := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma coxeterUnit_val_apply (N : ℕ) (i r c : Fin 3) :
    (coxeterUnit N i).val r c =
      if r = i then (if c = i then -1 else 2) else (if r = c then 1 else 0) := by
  change (Int.castRingHom (ZMod N)) (coxeterMat i r c) = _
  fin_cases i <;> fin_cases r <;> fin_cases c <;> simp [coxeterMat]

private lemma coxeterUnit_ne_one {N : ℕ} (hN : 4 ≤ N) (i : Fin 3) : coxeterUnit N i ≠ 1 := by
  intro heq
  have hentry : (coxeterUnit N i).val i i = (1 : Matrix (Fin 3) (Fin 3) (ZMod N)) i i :=
    congrArg (fun u : (Matrix (Fin 3) (Fin 3) (ZMod N))ˣ ↦ u.val i i) heq
  rw [coxeterUnit_val_apply, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl),
    ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl), Matrix.one_apply_eq] at hentry
  exact neg_one_ne_one_zmod hN hentry

private lemma coxeterUnit_injective {N : ℕ} (hN : 4 ≤ N) : Function.Injective (coxeterUnit N) := by
  intro i j hij
  by_contra hne
  have hentry : (coxeterUnit N i).val i i = (coxeterUnit N j).val i i :=
    congrArg (fun u : (Matrix (Fin 3) (Fin 3) (ZMod N))ˣ ↦ u.val i i) hij
  have hleft : (coxeterUnit N i).val i i = -1 := by simp [coxeterUnit_val_apply]
  have hright : (coxeterUnit N j).val i i = 1 := by simp [coxeterUnit_val_apply, hne]
  exact neg_one_ne_one_zmod hN (hleft ▸ hright ▸ hentry)

private abbrev coxeterSubgroup (N : ℕ) : Subgroup (Matrix (Fin 3) (Fin 3) (ZMod N))ˣ :=
  Subgroup.closure (Set.range (coxeterUnit N))

private lemma coxeterUnit_mem (N : ℕ) (i : Fin 3) : coxeterUnit N i ∈ coxeterSubgroup N :=
  Subgroup.subset_closure ⟨i, rfl⟩

private def coxeterGen (N : ℕ) (i : Fin 3) : coxeterSubgroup N :=
  ⟨coxeterUnit N i, coxeterUnit_mem N i⟩

private lemma coxeterGen_mul_self (N : ℕ) (i : Fin 3) : coxeterGen N i * coxeterGen N i = 1 :=
  Subtype.ext (coxeterUnit_mul_self N i)

private def coxeterCayleyGraph {N : ℕ} (hN : 4 ≤ N) : SimpleGraph (coxeterSubgroup N) where
  Adj x y := ∃ i : Fin 3, y = x * coxeterGen N i
  symm := ⟨by
    intro x y ⟨i, hy⟩
    exact ⟨i, by rw [hy, mul_assoc, coxeterGen_mul_self, mul_one]⟩⟩
  loopless := ⟨by
    intro x ⟨i, hx⟩
    have hone : coxeterGen N i = 1 := mul_left_cancel (hx.symm.trans (mul_one x).symm)
    exact coxeterUnit_ne_one hN i (congrArg Subtype.val hone)⟩

private lemma coxeterCayleyGraph_adj {N : ℕ} (hN : 4 ≤ N) (x y : coxeterSubgroup N) :
    (coxeterCayleyGraph hN).Adj x y ↔ ∃ i : Fin 3, y = x * coxeterGen N i := Iff.rfl

private def coxeterLeftMulIso {N : ℕ} (hN : 4 ≤ N) (a : coxeterSubgroup N) :
    coxeterCayleyGraph hN ≃g coxeterCayleyGraph hN where
  toEquiv := Equiv.mulLeft a
  map_rel_iff' {x y} := by
    change (∃ i : Fin 3, a * y = (a * x) * coxeterGen N i) ↔ ∃ i : Fin 3, y = x * coxeterGen N i
    simp_rw [mul_assoc, mul_right_inj]

private lemma coxeterCayleyGraph_isVertexTransitive {N : ℕ} (hN : 4 ≤ N) :
    (coxeterCayleyGraph hN).IsVertexTransitive :=
  isVertexTransitive_iff.mpr fun u v ↦
    ⟨coxeterLeftMulIso hN (v * u⁻¹), by change (v * u⁻¹) * u = v; exact inv_mul_cancel_right v u⟩

private lemma coxeterCayleyGraph_connected {N : ℕ} (hN : 4 ≤ N) :
    (coxeterCayleyGraph hN).Connected := by
  have hreach_one : ∀ x : coxeterSubgroup N, (coxeterCayleyGraph hN).Reachable 1 x := by
    rintro ⟨g, hg⟩
    refine Subgroup.closure_induction (p := fun g hg ↦
      (coxeterCayleyGraph hN).Reachable 1 ⟨g, hg⟩) ?_ .rfl ?_ ?_ hg
    · rintro _ ⟨i, rfl⟩
      exact Adj.reachable ⟨i, by ext; simp [coxeterGen]⟩
    · intro x y hx hy hrx hry
      let φ := (coxeterLeftMulIso hN ⟨x, hx⟩).toHom
      have hry' : (coxeterCayleyGraph hN).Reachable (φ 1) (φ ⟨y, hy⟩) := hry.map φ
      have hφ1 : φ 1 = ⟨x, hx⟩ := by ext; simp [φ, coxeterLeftMulIso]
      have hφy : φ ⟨y, hy⟩ = ⟨x * y, mul_mem hx hy⟩ := by ext; simp [φ, coxeterLeftMulIso]
      rw [hφ1, hφy] at hry'
      exact hrx.trans hry'
    · intro x hx hrx
      let φ := (coxeterLeftMulIso hN ⟨x⁻¹, inv_mem hx⟩).toHom
      have hrx' : (coxeterCayleyGraph hN).Reachable (φ 1) (φ ⟨x, hx⟩) := hrx.map φ
      have hφ1 : φ 1 = ⟨x⁻¹, inv_mem hx⟩ := by ext; simp [φ, coxeterLeftMulIso]
      have hφx : φ ⟨x, hx⟩ = 1 := by ext; simp [φ, coxeterLeftMulIso]
      rw [hφ1, hφx] at hrx'
      exact hrx'.symm
  exact ⟨fun u v ↦ (hreach_one u).symm.trans (hreach_one v)⟩

private lemma coxeterCayleyGraph_degree {N : ℕ} (hN : 4 ≤ N) (x : coxeterSubgroup N)
    [Fintype ((coxeterCayleyGraph hN).neighborSet x)] :
    (coxeterCayleyGraph hN).degree x = 3 := by
  rw [← card_neighborSet_eq_degree]
  let f : Fin 3 → (coxeterCayleyGraph hN).neighborSet x := fun i ↦ ⟨x * coxeterGen N i, ⟨i, rfl⟩⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun i j hij ↦ ?_, fun ⟨y, i, hy⟩ ↦ ⟨i, Subtype.ext hy.symm⟩⟩
    have hgen : coxeterGen N i = coxeterGen N j :=
      mul_left_cancel (congrArg Subtype.val hij)
    exact coxeterUnit_injective hN (congrArg Subtype.val hgen)
  exact (Fintype.card_of_bijective hf_bij).symm.trans (Fintype.card_fin 3)

private noncomputable def adjGen {N : ℕ} {hN : 4 ≤ N} {x y : coxeterSubgroup N}
    (hadj : (coxeterCayleyGraph hN).Adj x y) : Fin 3 :=
  ((coxeterCayleyGraph_adj hN x y).mp hadj).choose

private lemma adjGen_spec {N : ℕ} {hN : 4 ≤ N} {x y : coxeterSubgroup N}
    (hadj : (coxeterCayleyGraph hN).Adj x y) :
    y = x * coxeterGen N (adjGen hadj) :=
  ((coxeterCayleyGraph_adj hN x y).mp hadj).choose_spec

private noncomputable def walkWord {N : ℕ} {hN : 4 ≤ N} :
    ∀ {u v : coxeterSubgroup N}, (coxeterCayleyGraph hN).Walk u v → List (Fin 3)
  | _, _, .nil => []
  | _, _, .cons hadj rest => adjGen hadj :: walkWord rest

private lemma walkWord_length {N : ℕ} {hN : 4 ≤ N} {u v : coxeterSubgroup N}
    (p : (coxeterCayleyGraph hN).Walk u v) :
    (walkWord p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [walkWord, ih]

private lemma walkWord_prod {N : ℕ} {hN : 4 ≤ N} {u v : coxeterSubgroup N}
    (p : (coxeterCayleyGraph hN).Walk u v) :
    v = u * ((walkWord p).map (coxeterGen N)).prod := by
  induction p with
  | nil => simp [walkWord]
  | @cons x y z hadj rest ih =>
    rw [walkWord, List.map_cons, List.prod_cons, ← mul_assoc, ← adjGen_spec hadj]
    exact ih

private lemma walkWord_isChain {N : ℕ} {hN : 4 ≤ N} :
    ∀ {u v : coxeterSubgroup N} (p : (coxeterCayleyGraph hN).Walk u v),
      p.edges.Nodup → (walkWord p).IsChain (· ≠ ·)
  | _, _, .nil, _ => .nil
  | _, _, .cons _ .nil, _ => .singleton _
  | x, _, .cons (v := y) h₁ (.cons (v := z) h₂ rest), hnodup => by
    rw [Walk.edges_cons, Walk.edges_cons, List.nodup_cons] at hnodup
    obtain ⟨hnot_mem, hnodup'⟩ := hnodup
    have ih := walkWord_isChain (.cons h₂ rest) hnodup'
    refine List.isChain_cons_cons.mpr ⟨fun heq ↦ ?_, ih⟩
    let i := adjGen h₁
    have hy : y = x * coxeterGen N i := adjGen_spec h₁
    have hz : z = y * coxeterGen N i := by
      have hz' := adjGen_spec h₂
      rwa [← heq] at hz'
    have hzx : z = x := by rw [hz, hy, mul_assoc, coxeterGen_mul_self, mul_one]
    have hedge : s(x, y) = s(y, z) := by rw [hzx, Sym2.eq_swap]
    exact hnot_mem (List.mem_cons.mpr (Or.inl hedge))

private lemma coxeterGen_prod_val (N : ℕ) (w : List (Fin 3)) :
    ((w.map (coxeterGen N)).prod : coxeterSubgroup N).val.val =
      (Int.castRingHom (ZMod N)).mapMatrix ((w.map coxeterMat).prod) := by
  induction w with
  | nil => simp
  | cons i rest ih =>
    simp only [List.map_cons, List.prod_cons, Subgroup.coe_mul, Units.val_mul, map_mul, ← ih]
    rfl

private lemma egirth_coxeterCayleyGraph_ge (g' : ℕ) :
    (g' : ℕ∞) ≤ (coxeterCayleyGraph (Nat.le_add_left 4 (4 ^ g'))).egirth := by
  let hN : 4 ≤ 4 ^ g' + 4 := Nat.le_add_left 4 (4 ^ g')
  rw [le_egirth]
  intro x p hp
  by_contra! hlt
  have hp_len : p.length < g' := Nat.cast_lt.mp hlt
  have hp_ge3 : 3 ≤ p.length := hp.three_le_length
  have hw_len : (walkWord p).length = p.length := walkWord_length p
  cases hw_eq : walkWord p with
  | nil =>
    rw [hw_eq, List.length_nil] at hw_len
    omega
  | cons i₀ rest =>
    have hchain : (i₀ :: rest).IsChain (· ≠ ·) := hw_eq ▸ walkWord_isChain p hp.edges_nodup
    obtain ⟨hv1, hv2, hv3⟩ := evalWord_bounds hchain
    have heval_ge3 : 3 ≤ evalWord (i₀ :: rest) i₀ := by
      obtain ⟨j, hj⟩ : ∃ j : Fin 3, j ≠ i₀ := by
        fin_cases i₀ <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
      have h1 := hv1 j
      have h2 := hv2 j hj
      omega
    have heval_le : evalWord (i₀ :: rest) i₀ ≤ (4 : ℤ) ^ g' := by
      refine (hv3 i₀).trans (pow_le_pow_right₀ (by omega) ?_)
      rw [← hw_eq, hw_len]
      omega
    have hprod_one : ((i₀ :: rest).map (coxeterGen (4 ^ g' + 4))).prod = 1 := by
      have hp_prod := walkWord_prod p
      rw [hw_eq] at hp_prod
      exact mul_left_cancel (hp_prod.symm.trans (mul_one x).symm)
    let N := 4 ^ g' + 4
    let φ := Int.castRingHom (ZMod N)
    have hmat_eq : φ.mapMatrix (((i₀ :: rest).map coxeterMat).prod) = 1 := by
      rw [← coxeterGen_prod_val N (i₀ :: rest), hprod_one]
      rfl
    have hcast_eq_one : (evalWord (i₀ :: rest) i₀ : ZMod N) = 1 := by
      have hsum : evalWord (i₀ :: rest) i₀ =
          ∑ c : Fin 3, ((i₀ :: rest).map coxeterMat).prod i₀ c := by
        rw [evalWord_eq_prod_mulVec]
        simp [Matrix.mulVec, dotProduct, oneVec]
      rw [hsum, Int.cast_sum]
      have hentry : ∀ c : Fin 3,
          (((i₀ :: rest).map coxeterMat).prod i₀ c : ZMod N) =
            (1 : Matrix (Fin 3) (Fin 3) (ZMod N)) i₀ c := fun c ↦
        congrFun (congrFun hmat_eq i₀) c
      simp_rw [hentry, Matrix.one_apply]
      simp
    have hsub_zero : ((evalWord (i₀ :: rest) i₀ - 1 : ℤ) : ZMod N) = 0 := by
      rw [Int.cast_sub, Int.cast_one, hcast_eq_one, sub_self]
    have hdvd : (N : ℤ) ∣ (evalWord (i₀ :: rest) i₀ - 1) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp hsub_zero
    have hle_N : (N : ℤ) ≤ evalWord (i₀ :: rest) i₀ - 1 := Int.le_of_dvd (by omega) hdvd
    have hN_def : (N : ℤ) = (4 : ℤ) ^ g' + 4 := by simp [N]
    omega

end CoxeterCayley

/-! ### 3. Infinitely Many Finite 3-Connected Cubic Graphs of Large Girth -/

/-- For every integer `g ≥ 3` and lower bound `M : ℕ`, there exists a finite simple graph `G` on
`Fin n` with `M ≤ n` that is connected, `3`-vertex-connected, `3`-regular, non-acyclic, and of
girth at least `g` (both in `ℕ` and in `ℕ∞`). -/
theorem exists_cubic_three_vertexConnected_girth_ge (g : ℕ) (hg : 3 ≤ g) (M : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      M ≤ n ∧ G.Connected ∧ G.IsVertexConnected 3 ∧ G.IsRegularOfDegree 3 ∧ ¬ G.IsAcyclic ∧
        g ≤ G.girth ∧ (g : ℕ∞) ≤ G.egirth := by
  classical
  let g' : ℕ := max (g + 2) M
  have hg'_ge5 : 5 ≤ g' := (Nat.add_le_add_right hg 2).trans (le_max_left _ M)
  have hg'_ge_g : g ≤ g' := (Nat.le_add_right g 2).trans (le_max_left _ M)
  have hg'_ge_M : M ≤ g' := le_max_right (g + 2) M
  let N : ℕ := 4 ^ g' + 4
  have hN : 4 ≤ N := Nat.le_add_left 4 (4 ^ g')
  have : NeZero N := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 4) hN)⟩
  let H := coxeterSubgroup N
  let instFinH : Fintype H := Fintype.ofFinite H
  let G₀ : SimpleGraph H := coxeterCayleyGraph hN
  have hG₀_conn : G₀.Connected := coxeterCayleyGraph_connected hN
  have hG₀_vt : G₀.IsVertexTransitive := coxeterCayleyGraph_isVertexTransitive hN
  have hG₀_reg : G₀.IsRegularOfDegree 3 := fun x ↦ coxeterCayleyGraph_degree hN x
  have hG₀_egirth : (g' : ℕ∞) ≤ G₀.egirth := egirth_coxeterCayleyGraph_ge g'
  have hG₀_egirth5 : 5 ≤ G₀.egirth :=
    le_trans (by exact_mod_cast hg'_ge5 : (5 : ℕ∞) ≤ g') hG₀_egirth
  have hG₀_vc3 : G₀.IsVertexConnected 3 :=
    isVertexConnected_three_of_isVertexTransitive_of_isRegularOfDegree_three
      hG₀_vt hG₀_conn hG₀_reg hG₀_egirth5
  have hG₀_nt : Nontrivial H :=
    (isVertexConnected_one.mp (hG₀_vc3.anti (by decide : (1 : ℕ∞) ≤ 3))).2
  have hG₀_not_acyc : ¬ G₀.IsAcyclic := by
    intro hacyc
    have htree : G₀.IsTree := ⟨hG₀_conn, hacyc⟩
    obtain ⟨v, hv⟩ := htree.exists_vert_degree_one_of_nontrivial
    have hd := hG₀_reg v
    omega
  have hG₀_girth : g' ≤ G₀.girth := by
    have hne_top : G₀.egirth ≠ ⊤ := egirth_eq_top.not.mpr hG₀_not_acyc
    have hle := ENat.toNat_le_toNat hG₀_egirth hne_top
    simpa [girth] using hle
  obtain ⟨u₀, c₀, hc₀, hlen₀⟩ := exists_girth_eq_length.mpr hG₀_not_acyc
  have hc₀_le_card : c₀.length ≤ Fintype.card H := by
    have hnodup : c₀.support.tail.Nodup := hc₀.support_nodup
    have hlen_tail : c₀.support.tail.length = c₀.length := by
      rw [List.length_tail, c₀.length_support, Nat.add_sub_cancel]
    exact hlen_tail ▸ hnodup.length_le_card
  let n : ℕ := Fintype.card H
  have hM_le_n : M ≤ n := hg'_ge_M.trans (hG₀_girth.trans (hlen₀ ▸ hc₀_le_card))
  let e : H ≃ Fin n := Fintype.equivFin H
  let G : SimpleGraph (Fin n) := G₀.comap e.symm
  let φ : G₀ ≃g G :=
    { toEquiv := e
      map_rel_iff' := by intro x y; simp [G] }
  refine ⟨n, G, Classical.decRel G.Adj, hM_le_n, φ.connected_iff.mp hG₀_conn,
    (φ.isVertexConnected_iff (k := 3)).mpr hG₀_vc3, ?_, φ.isAcyclic_iff.not.mp hG₀_not_acyc,
    hg'_ge_g.trans (φ.girth_eq ▸ hG₀_girth),
    le_trans (by exact_mod_cast hg'_ge_g : (g : ℕ∞) ≤ g') (φ.egirth_eq ▸ hG₀_egirth)⟩
  intro x
  have hx := φ.symm.degree_eq x
  rw [hG₀_reg (φ.symm x)] at hx
  exact hx.symm

/-- For every integer `g ≥ 3`, there exists a strictly increasing sequence of vertex counts
`n : ℕ → ℕ` and a sequence of pairwise non-isomorphic finite simple graphs `G k` on `Fin (n k)`
that are connected, `3`-vertex-connected, `3`-regular, non-acyclic, and of girth at least `g`. -/
theorem exists_infinite_cubic_three_vertexConnected_girth_ge (g : ℕ) (hg : 3 ≤ g) :
    ∃ (n : ℕ → ℕ) (G : ∀ k, SimpleGraph (Fin (n k))) (_ : ∀ k, DecidableRel (G k).Adj),
      StrictMono n ∧
      (∀ k, (G k).Connected ∧ (G k).IsVertexConnected 3 ∧ (G k).IsRegularOfDegree 3 ∧
        ¬ (G k).IsAcyclic ∧ g ≤ (G k).girth ∧ (g : ℕ∞) ≤ (G k).egirth) ∧
      Pairwise (fun k₁ k₂ ↦ IsEmpty (G k₁ ≃g G k₂)) := by
  let step := fun M ↦ exists_cubic_three_vertexConnected_girth_ge g hg M
  let nextN : ℕ → ℕ := fun M ↦ (step M).choose
  let nextG : ∀ M, SimpleGraph (Fin (nextN M)) := fun M ↦ (step M).choose_spec.choose
  let nextDec : ∀ M, DecidableRel (nextG M).Adj :=
    fun M ↦ (step M).choose_spec.choose_spec.choose
  have nextSpec : ∀ M, M ≤ nextN M ∧ (nextG M).Connected ∧ (nextG M).IsVertexConnected 3 ∧
      (nextG M).IsRegularOfDegree 3 ∧ ¬ (nextG M).IsAcyclic ∧
      g ≤ (nextG M).girth ∧ (g : ℕ∞) ≤ (nextG M).egirth :=
    fun M ↦ (step M).choose_spec.choose_spec.choose_spec
  let m : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ nextN prev + 1)
  let n : ℕ → ℕ := fun k ↦ nextN (m k)
  let G : ∀ k, SimpleGraph (Fin (n k)) := fun k ↦ nextG (m k)
  let dec : ∀ k, DecidableRel (G k).Adj := fun k ↦ nextDec (m k)
  have hn_mono : StrictMono n := strictMono_nat_of_lt_succ fun k ↦ (nextSpec (m (k + 1))).1
  refine ⟨n, G, dec, hn_mono, fun k ↦ (nextSpec (m k)).2, fun k₁ k₂ hne ↦ ⟨fun ψ ↦ hne ?_⟩⟩
  have hcard : n k₁ = n k₂ := by
    simpa [Fintype.card_fin] using Fintype.card_congr ψ.toEquiv
  exact hn_mono.injective hcard

end Papers.arxiv_2404_10996
