module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: LeRoy B. Beasley, "Graph Cordiality --
   Extremes and Preservers", arXiv:2408.13853, https://arxiv.org/abs/2408.13853. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_13853/README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge
public import Papers.arxiv_2408_13853.Orientations
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Small Cordial and $(2,3)$-Orientable Graphs

Formalizes Sections 3.1.1, 3.2.1, and 3.3.1 (including Figures 1 and 2) of *Graph Cordiality --
Extremes and Preservers* (`arXiv:2408.13853`), classifying all small graphs up to 4 edges under
$(\mathbb{Z}_2, +)$-cordiality, $(\mathbb{Z}_2, \times)$-cordiality, and $(2,3)$-orientability.

## Main declarations

- Canonical small graphs: `k3DisjointEdge`, `p3DisjointEdge`, `threeK2Graph` (reusing
  `SimpleGraph.pawGraph` from `PaperLib.Combinatorics.SimpleGraph.CoTreeBridge`)
- Section 3.1.1 (`main.tex:162`): `isAddCordial_of_card_edgeFinset_eq_one`,
  `isAddCordial_pathGraph_three`, `isAddCordial_of_card_edgeFinset_eq_two_of_connected_support`,
  `isAddCordial_iff_not_disjoint_of_card_edgeFinset_eq_two`,
  `isAddCordial_of_card_edgeFinset_eq_three`, `not_isAddCordial_completeGraph_fin4`
- Section 3.2.1 (`main.tex:180`): `isProdCordial_of_card_edgeFinset_le_three`,
  `not_isProdCordial_cycleGraph_four`, `not_isProdCordial_pawGraph`,
  `not_isProdCordial_k3DisjointEdge`, `isProdCordial_of_card_edgeFinset_eq_four_iff`,
  `isProdCordial_of_card_edgeFinset_eq_four_of_connected`
- Section 3.3.1 (`main.tex:185-265`, Figures 1 and 2):
  `isTwoThreeOrientable_of_card_edgeFinset_le_two`, `isTwoThreeOrientable_completeGraph_fin3`,
  `isTwoThreeOrientable_pathGraph_four`, `isTwoThreeOrientable_starGraph_fin4`,
  `isTwoThreeOrientable_p3DisjointEdge`, `not_friendly_printed_p3DisjointEdge_fig1`,
  `not_isTwoThreeOrientable_threeK2Graph`, `isTwoThreeOrientable_of_card_edgeFinset_eq_three_iff`

## Formalization Notes

- Section 3.2.1 (`main.tex:180`): the source claims there are only two 4-edge graphs that are not
  `(ZMod 2, ×)`-cordial (`C₄` and the paw graph), omitting `K₃ ⊔ K₂` (`k3DisjointEdge`), which
  is also not `(ZMod 2, ×)`-cordial (`not_isProdCordial_k3DisjointEdge`). Adding
  `(G.induce G.support).Connected` yields `isProdCordial_of_card_edgeFinset_eq_four_of_connected`.
- Figure 1 bottom-right (`main.tex:220`): the printed TikZ vertex `x2k-4` carries label `1`,
  yielding `0` monochromatic edges (`not_friendly_printed_p3DisjointEdge_fig1`). Flipping `x2k-4`
  (or `x2k`) to `0` repairs the witness (`isTwoThreeOrientable_p3DisjointEdge`).
-/

public section

namespace Papers.arxiv_2408_13853

open Finset Function SimpleGraph

/-! ### 1. Canonical Small Graphs -/

section SmallGraphDefs

/-- The 5-vertex, 4-edge graph `K₃ ⊔ K₂` (`K₃` on `{0, 1, 2}` plus disjoint edge `{3, 4}`). -/
@[expose] def k3DisjointEdge : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel (fun i j : Fin 5 ↦
    (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) ∨ (i = 3 ∧ j = 4))

/-- Decidable adjacency for `k3DisjointEdge`. -/
instance instDecidableRelK3DisjointEdgeAdj : DecidableRel k3DisjointEdge.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel (fun i j : Fin 5 ↦
    (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) ∨ (i = 3 ∧ j = 4))).Adj)

/-- The 5-vertex, 3-edge graph `P₃ ⊔ K₂` (`P₃` on `{0, 2, 4}` centered at `0` plus disjoint edge
`{1, 3}`), corresponding to Figure 1 bottom-right of `main.tex`. -/
@[expose] def p3DisjointEdge : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel (fun i j : Fin 5 ↦
    (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 4) ∨ (i = 1 ∧ j = 3))

/-- Decidable adjacency for `p3DisjointEdge`. -/
instance instDecidableRelP3DisjointEdgeAdj : DecidableRel p3DisjointEdge.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel (fun i j : Fin 5 ↦
    (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 4) ∨ (i = 1 ∧ j = 3))).Adj)

/-- The 6-vertex, 3-edge graph `3K₂` with edges `{0, 1}`, `{2, 3}`, and `{4, 5}`, corresponding
to Figure 2 of `main.tex`. -/
@[expose] def threeK2Graph : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel (fun i j : Fin 6 ↦
    (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 4 ∧ j = 5))

/-- Decidable adjacency for `threeK2Graph`. -/
instance instDecidableRelThreeK2GraphAdj : DecidableRel threeK2Graph.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel (fun i j : Fin 6 ↦
    (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 4 ∧ j = 5))).Adj)

end SmallGraphDefs

/-! ### 2. Support, Cardinality, and Labeling Helpers -/

section Helpers

variable {V : Type*}

private def vec4 {α : Type*} (a b c d : α) : Fin 4 → α
  | 0 => a | 1 => b | 2 => c | 3 => d

private def vec5 {α : Type*} (a b c d e : α) : Fin 5 → α
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e

private def vec6 {α : Type*} (a b c d p q : α) : Fin 6 → α
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => p | 5 => q

private lemma vec4_injective {α : Type*} {v0 v1 v2 v3 : α}
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h23 : v2 ≠ v3) :
    Injective (vec4 v0 v1 v2 v3) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> dsimp only [vec4] at hij <;>
    first | rfl | exact absurd hij h01 | exact absurd hij h02 | exact absurd hij h03 |
      exact absurd hij h12 | exact absurd hij h13 | exact absurd hij h23 |
      exact absurd hij h01.symm | exact absurd hij h02.symm | exact absurd hij h03.symm |
      exact absurd hij h12.symm | exact absurd hij h13.symm | exact absurd hij h23.symm

private lemma four_distinct_ne {α : Type*} {v0 v1 v2 v3 : α}
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h23 : v2 ≠ v3) :
    v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v2 ≠ v3 ∧
    v1 ≠ v0 ∧ v2 ≠ v0 ∧ v3 ≠ v0 ∧ v2 ≠ v1 ∧ v3 ≠ v1 ∧ v3 ≠ v2 :=
  ⟨h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm⟩

private def supportFinset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter fun v ↦ ∃ w, G.Adj v w

private lemma mem_supportFinset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} :
    v ∈ supportFinset G ↔ v ∈ G.support := by
  simp [supportFinset, SimpleGraph.mem_support]

private lemma mem_supportFinset_iff_exists_mem_edgeFinset [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {v : V} :
    v ∈ supportFinset G ↔ ∃ e ∈ G.edgeFinset, v ∈ e := by
  rw [mem_supportFinset, SimpleGraph.mem_support]; constructor
  · rintro ⟨w, hvw⟩; exact ⟨s(v, w), G.mem_edgeFinset.mpr hvw, Sym2.mem_mk_left v w⟩
  · rintro ⟨e, he, hve⟩; induction e using Sym2.inductionOn with
    | _ x y =>
      have hxy : G.Adj x y := G.mem_edgeFinset.mp he
      rcases Sym2.mem_iff.mp hve with rfl | rfl <;> [exact ⟨y, hxy⟩; exact ⟨x, hxy.symm⟩]

private lemma mem_support_of_mem_edgeFinset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {e : Sym2 V} (he : e ∈ G.edgeFinset) {v : V} (hv : v ∈ e) : v ∈ G.support :=
  (mem_supportFinset G).mp ((mem_supportFinset_iff_exists_mem_edgeFinset G).mpr ⟨e, he, hv⟩)

private lemma supportFinset_eq_two_edges [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {a b c d : V} (hed : G.edgeFinset = {s(a, b), s(c, d)}) :
    supportFinset G = {a, b, c, d} := by
  ext z; rw [mem_supportFinset_iff_exists_mem_edgeFinset, hed]
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
    exists_eq_left, Sym2.mem_iff]
  tauto

private lemma supportFinset_eq_three_edges [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {a b c d p q : V} (hed : G.edgeFinset = {s(a, b), s(c, d), s(p, q)}) :
    supportFinset G = {a, b, c, d, p, q} := by
  ext z; rw [mem_supportFinset_iff_exists_mem_edgeFinset, hed]
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
    exists_eq_left, Sym2.mem_iff]
  tauto

private lemma sym2_pair_ne_of_ne_right {u v w : V} (huv : u ≠ v) (hvw : v ≠ w) :
    s(u, v) ≠ s(u, w) := by
  intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩
  · exact hvw h2
  · exact huv h2.symm

private lemma single_edge_structure [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : #G.edgeFinset = 1) :
    ∃ u v : V, G.Adj u v ∧ G.edgeFinset = {s(u, v)} ∧
      supportFinset G = {u, v} ∧ #(supportFinset G) = 2 := by
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp h
  induction e using Sym2.inductionOn with
  | _ u v =>
    have huv : G.Adj u v := G.mem_edgeFinset.mp (he ▸ Finset.mem_singleton_self _)
    have hsup : supportFinset G = {u, v} := by
      ext z; rw [mem_supportFinset_iff_exists_mem_edgeFinset, he]; simp [Sym2.mem_iff]
    exact ⟨u, v, huv, he, hsup, by rw [hsup, Finset.card_pair huv.ne]⟩

private lemma incident_two_support [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v w : V} (huv : G.Adj u v) (huw : G.Adj u w) (hvw : v ≠ w)
    (hed : G.edgeFinset = {s(u, v), s(u, w)}) :
    supportFinset G = {u, v, w} ∧ #(supportFinset G) = 3 := by
  have hsup : supportFinset G = {u, v, w} := by
    rw [supportFinset_eq_two_edges G hed]; ext z; simp; tauto
  exact ⟨hsup, by
    rw [hsup, Finset.card_insert_of_notMem (by simp [huv.ne, huw.ne]), Finset.card_pair hvw]⟩

private lemma card_finset_four [DecidableEq V] {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    #({a, b, c, d} : Finset V) = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]

private lemma card_finset_le_four [DecidableEq V] (a b c d : V) :
    #({a, b, c, d} : Finset V) ≤ 4 :=
  (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))

private lemma exists_extra_edge_of_subset {α : Type*} [DecidableEq α] {E S : Finset α}
    (hsub : S ⊆ E) (hcard : #E = #S + 1) : ∃ e, e ∈ E ∧ e ∉ S ∧ E = insert e S := by
  have hdiff : #(E \ S) = 1 := by rw [Finset.card_sdiff_of_subset hsub, hcard]; omega
  obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hdiff
  obtain ⟨heE, heS⟩ := Finset.mem_sdiff.mp (he_eq ▸ Finset.mem_singleton_self _)
  refine ⟨e, heE, heS, ?_⟩
  ext x; constructor
  · intro hx; by_cases hxS : x ∈ S
    · exact Finset.mem_insert_of_mem hxS
    · have hxs : x ∈ E \ S := Finset.mem_sdiff.mpr ⟨hx, hxS⟩
      rw [he_eq, Finset.mem_singleton] at hxs; exact Finset.mem_insert.mpr (Or.inl hxs)
  · intro hx; rcases Finset.mem_insert.mp hx with rfl | hxS <;> [exact heE; exact hsub hxS]

private lemma card_supportFinset_eq [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    #(supportFinset G) = Fintype.card G.support := by
  classical
  rw [← Fintype.card_coe (supportFinset G)]
  exact Fintype.card_congr
    { toFun := fun v ↦ ⟨v.1, (mem_supportFinset G).mp v.2⟩
      invFun := fun v ↦ ⟨v.1, (mem_supportFinset G).mpr v.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma isFriendly_indicator_support [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {T : Finset V} (hT : T ⊆ supportFinset G)
    (hcard : #(supportFinset G) ≤ 2 * #T + 1 ∧ 2 * #T ≤ #(supportFinset G) + 1) :
    IsFriendly (fun v : G.support ↦ if v.1 ∈ T then (1 : ZMod 2) else 0) := by
  classical
  let f : V → ZMod 2 := fun v ↦ if v ∈ T then 1 else 0
  change IsFriendly (fun v : G.support ↦ f v.1)
  have h1 : labelCount (fun v : G.support ↦ f v.1) 1 = #T := by
    rw [labelCount_eq_card_filter]
    refine Finset.card_bij (fun v _ ↦ v.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · intro v hv; rw [Finset.mem_filter] at hv; have hfv : f v.1 = 1 := hv.2
      dsimp only [f] at hfv; split_ifs at hfv with h <;> [exact h; exact absurd hfv (by decide)]
    · intro v hv; exact ⟨⟨v, (mem_supportFinset G).mp (hT hv)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [f, hv]⟩, rfl⟩
  have hsum := labelCount_zmod2_sum (fun v : G.support ↦ f v.1)
  rw [h1, ← card_supportFinset_eq G] at hsum; rw [isFriendly_zmod2_iff, h1]; omega

private lemma isFriendly_indicator_singleton [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u : V} (hu : u ∈ supportFinset G)
    (hcard : #(supportFinset G) = 2 ∨ #(supportFinset G) = 3) :
    IsFriendly (fun v : G.support ↦ if v.1 ∈ ({u} : Finset V) then (1 : ZMod 2) else 0) :=
  isFriendly_indicator_support G (Finset.singleton_subset_iff.mpr hu)
    (by rw [Finset.card_singleton]; omega)

private lemma isFriendly_indicator_pair [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {a b : V} (hab : a ≠ b) (ha : a ∈ supportFinset G)
    (hb : b ∈ supportFinset G)
    (hcard : #(supportFinset G) = 3 ∨ #(supportFinset G) = 4 ∨ #(supportFinset G) = 5) :
    IsFriendly (fun v : G.support ↦ if v.1 ∈ ({a, b} : Finset V) then (1 : ZMod 2) else 0) :=
  isFriendly_indicator_support G
    (by intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact ha
        · rw [Finset.mem_singleton.mp hz']; exact hb)
    (by rw [Finset.card_pair hab]; omega)

private def relIsoOfFin {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : W → G.support) (inv : G.support → W)
    (hleft : ∀ i, inv (f i) = i) (hright : ∀ v, f (inv v) = v)
    (hadj : ∀ i j : W, G.Adj (f i).1 (f j).1 ↔ H.Adj i j) : G.induce G.support ≃g H :=
  { toEquiv := ⟨inv, f, hright, hleft⟩
    map_rel_iff' := fun {u v} ↦ by
      obtain ⟨i, rfl⟩ : ∃ i, f i = u := ⟨inv u, hright u⟩
      obtain ⟨j, rfl⟩ : ∃ j, f j = v := ⟨inv v, hright v⟩
      simp only [Equiv.coe_fn_mk, hleft, SimpleGraph.induce_adj]; exact (hadj i j).symm }

private lemma support_eq_univ_of_adj {n : ℕ} (G : SimpleGraph (Fin n))
    (h : ∀ i : Fin n, ∃ j, G.Adj i j) : G.support = Set.univ := by
  ext i; simp only [SimpleGraph.mem_support, Set.mem_univ, iff_true]; exact h i

private lemma isFriendly_fin_support_iff {n : ℕ} (G : SimpleGraph (Fin n))
    (hsup : G.support = Set.univ) (f : Fin n → ZMod 2) :
    IsFriendly (fun v : G.support ↦ f v.1) ↔
      #(Finset.univ.filter fun z : Fin n ↦ f z = 0) ≤
        #(Finset.univ.filter fun z : Fin n ↦ f z = 1) + 1 ∧
      #(Finset.univ.filter fun z : Fin n ↦ f z = 1) ≤
        #(Finset.univ.filter fun z : Fin n ↦ f z = 0) + 1 := by
  let eS : G.support ≃ Fin n :=
    { toFun := fun v ↦ v.1
      invFun := fun i ↦ ⟨i, (Set.ext_iff.mp hsup i).mpr (Set.mem_univ i)⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hcomp : (fun v : G.support ↦ f v.1) = f ∘ eS := rfl
  rw [hcomp, isFriendly_comp_equiv_iff, isFriendly_zmod2_iff,
    labelCount_eq_card_filter, labelCount_eq_card_filter]

private lemma isTwoThreeOrientable_of_fin_witness {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hsup : G.support = Set.univ) (f : Fin n → ZMod 2)
    (hfv : #(Finset.univ.filter fun z : Fin n ↦ f z = 0) ≤
        #(Finset.univ.filter fun z : Fin n ↦ f z = 1) + 1 ∧
      #(Finset.univ.filter fun z : Fin n ↦ f z = 1) ≤
        #(Finset.univ.filter fun z : Fin n ↦ f z = 0) + 1)
    (hfe : let s := #(G.edgeFinset.filter fun e ↦
        Sym2.lift ⟨(· == ·), sym2_zmod2_beq_comm⟩ (e.map f))
      let d := #G.edgeFinset - s
      (d + 1) / 2 ≤ s + 1 ∧ s ≤ d / 2 + 1) : IsTwoThreeOrientable G :=
  (isTwoThreeOrientable_iff_counts G).mpr
    ⟨f, (isFriendly_fin_support_iff G hsup f).mpr hfv, hfe⟩

private lemma not_isProdCordial_of_fin4_exhaust (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj]
    (hsup : G.support = Set.univ)
    (hex : ∀ a0 a1 a2 a3 : ZMod 2,
      let f : Fin 4 → ZMod 2 := ![a0, a1, a2, a3]
      let c1 := #(G.edgeFinset.filter fun e ↦ Sym2.lift ⟨(· * ·), mul_comm⟩ (e.map f) = 1)
      let c0 := #G.edgeFinset - c1
      (#(Finset.univ.filter fun z : Fin 4 ↦ f z = 0) ≤
          #(Finset.univ.filter fun z : Fin 4 ↦ f z = 1) + 1 ∧
        #(Finset.univ.filter fun z : Fin 4 ↦ f z = 1) ≤
          #(Finset.univ.filter fun z : Fin 4 ↦ f z = 0) + 1) →
        ¬(c0 ≤ c1 + 1 ∧ c1 ≤ c0 + 1)) : ¬ IsProdCordial G := by
  rw [isProdCordial_iff_counts]; rintro ⟨f, hfv, hfe⟩; dsimp only at hfe
  rw [isFriendly_fin_support_iff G hsup] at hfv
  have hf_eq : f = ![f 0, f 1, f 2, f 3] := by ext i; fin_cases i <;> rfl
  rw [hf_eq] at hfv hfe; exact hex (f 0) (f 1) (f 2) (f 3) hfv hfe

private lemma edgeFriendly_op_of_card_two_or_three [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcard : #G.edgeFinset = 2 ∨ #G.edgeFinset = 3)
    (op : ZMod 2 → ZMod 2 → ZMod 2) (hop : ∀ a b, op a b = op b a) (val : ZMod 2)
    (f : V → ZMod 2) (hyes : ∃ u v, G.Adj u v ∧ op (f u) (f v) = val)
    (hno : ∃ u v, G.Adj u v ∧ op (f u) (f v) ≠ val) :
    let c := #(G.edgeFinset.filter fun e ↦ Sym2.lift ⟨op, hop⟩ (e.map f) = val)
    let c' := #G.edgeFinset - c
    c ≤ c' + 1 ∧ c' ≤ c + 1 := by
  dsimp only; rcases hyes with ⟨u0, v0, hadj0, hop0⟩; rcases hno with ⟨u1, v1, hadj1, hop1⟩
  have hge1 : 1 ≤ #(G.edgeFinset.filter fun e ↦ Sym2.lift ⟨op, hop⟩ (e.map f) = val) :=
    Finset.card_pos.mpr ⟨s(u0, v0), Finset.mem_filter.mpr
      ⟨G.mem_edgeFinset.mpr hadj0, by simp [hop0]⟩⟩
  have hlt : #(G.edgeFinset.filter fun e ↦
      Sym2.lift ⟨op, hop⟩ (e.map f) = val) < #G.edgeFinset := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩)
    have hmem : s(u1, v1) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj1
    rw [← heq, Finset.mem_filter] at hmem; exact hop1 (by simpa using hmem.2)
  rcases hcard with h2 | h3 <;> omega

private lemma sum_degrees_supportFinset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ v ∈ supportFinset G, G.degree v = 2 * #G.edgeFinset := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
  rw [mem_supportFinset, SimpleGraph.mem_support, not_exists] at hv
  rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw; rw [SimpleGraph.mem_neighborFinset] at hw; exact hv w hw

private lemma degree_pos_of_mem_supportFinset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {v : V} (hv : v ∈ supportFinset G) : 1 ≤ G.degree v := by
  rcases (mem_supportFinset G).mp hv with ⟨w, hvw⟩
  exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset _ _).mpr hvw⟩

private lemma card_supportFinset_le_two_mul_edges [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : #(supportFinset G) ≤ 2 * #G.edgeFinset := by
  calc #(supportFinset G) = ∑ _v ∈ supportFinset G, 1 := by simp
    _ ≤ ∑ v ∈ supportFinset G, G.degree v :=
        Finset.sum_le_sum fun v hv ↦ degree_pos_of_mem_supportFinset G hv
    _ = 2 * #G.edgeFinset := sum_degrees_supportFinset G

private lemma degree_eq_one_of_card_supportFinset_eq_two_mul_edges [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : #(supportFinset G) = 2 * #G.edgeFinset) :
    ∀ v ∈ supportFinset G, G.degree v = 1 := by
  classical
  intro v hv; by_contra hne
  have hv2 : 2 ≤ G.degree v := by have := degree_pos_of_mem_supportFinset G hv; omega
  have hsum : #(supportFinset G) + 1 ≤ ∑ x ∈ supportFinset G, G.degree x := by
    rw [← Finset.add_sum_erase _ _ hv]
    have hrest : #((supportFinset G).erase v) ≤ ∑ x ∈ (supportFinset G).erase v, G.degree x :=
      (by simp : #((supportFinset G).erase v) = ∑ _x ∈ (supportFinset G).erase v, 1).trans_le
        (Finset.sum_le_sum fun x hx ↦
          degree_pos_of_mem_supportFinset G (Finset.mem_of_mem_erase hx))
    have := Finset.card_erase_of_mem hv; omega
  rw [sum_degrees_supportFinset, h] at hsum; omega

private lemma two_mul_edges_le_supportFinset_mul_pred [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : 2 * #G.edgeFinset ≤ #(supportFinset G) * (#(supportFinset G) - 1) := by
  classical
  have hdeg : ∀ v ∈ supportFinset G, G.degree v ≤ #(supportFinset G) - 1 := fun v hv ↦ by
    have hsub : G.neighborFinset v ⊆ (supportFinset G).erase v := fun w hw ↦ by
      rw [SimpleGraph.mem_neighborFinset] at hw
      exact Finset.mem_erase.mpr ⟨hw.ne.symm, (mem_supportFinset G).mpr ⟨v, hw.symm⟩⟩
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hv)
  calc 2 * #G.edgeFinset = ∑ v ∈ supportFinset G, G.degree v := (sum_degrees_supportFinset G).symm
    _ ≤ ∑ _v ∈ supportFinset G, (#(supportFinset G) - 1) := Finset.sum_le_sum hdeg
    _ = #(supportFinset G) * (#(supportFinset G) - 1) := by simp

private lemma exists_degree_ge_two_of_supportFinset_lt [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hlt : #(supportFinset G) < 2 * #G.edgeFinset) :
    ∃ u ∈ supportFinset G, 2 ≤ G.degree u := by
  by_contra hno; push Not at hno
  have hle : ∑ v ∈ supportFinset G, G.degree v ≤ ∑ _v ∈ supportFinset G, (1 : ℕ) :=
    Finset.sum_le_sum fun v hv ↦ by have := hno v hv; omega
  rw [Finset.sum_const, smul_eq_mul, mul_one, sum_degrees_supportFinset] at hle; omega

private lemma exists_two_adj_of_degree_ge_two [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u : V} (hu : 2 ≤ G.degree u) : ∃ v w, G.Adj u v ∧ G.Adj u w ∧ v ≠ w := by
  obtain ⟨v, hv, w, hw, hvw⟩ := Finset.one_lt_card.mp hu
  rw [SimpleGraph.mem_neighborFinset] at hv hw; exact ⟨v, w, hv, hw, hvw⟩

private lemma edgeFinset_eq_pair_of_incident [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcard : #G.edgeFinset = 2) {u v w : V}
    (huv : G.Adj u v) (huw : G.Adj u w) (hvw : v ≠ w) : G.edgeFinset = {s(u, v), s(u, w)} := by
  have hne := sym2_pair_ne_of_ne_right huv.ne hvw
  symm; refine Finset.eq_of_subset_of_card_le (fun e he ↦ ?_) (by rw [Finset.card_pair hne, hcard])
  rcases Finset.mem_insert.mp he with rfl | he'
  · exact G.mem_edgeFinset.mpr huv
  · rw [Finset.mem_singleton] at he'; subst he'; exact G.mem_edgeFinset.mpr huw

private lemma exists_incident_edges_or_disjoint_two [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : #G.edgeFinset = 2) :
    (∃ u v w : V, G.Adj u v ∧ G.Adj u w ∧ v ≠ w) ∨
      (∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        G.edgeFinset = {s(a, b), s(c, d)}) := by
  obtain ⟨e₁, e₂, hne, hed⟩ := Finset.card_eq_two.mp hcard
  induction e₁ using Sym2.inductionOn with
  | _ a b => induction e₂ using Sym2.inductionOn with
    | _ c d =>
      have hab : G.Adj a b := G.mem_edgeFinset.mp (hed ▸ Finset.mem_insert_self _ _)
      have hcd : G.Adj c d := G.mem_edgeFinset.mp (hed ▸ Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _))
      by_cases h : a = c ∨ a = d ∨ b = c ∨ b = d
      · left; rcases h with rfl | rfl | rfl | rfl
        · exact ⟨a, b, d, hab, hcd, fun h ↦ hne (by subst h; rfl)⟩
        · exact ⟨a, b, c, hab, hcd.symm, fun h ↦ hne (by subst h; exact Sym2.eq_swap)⟩
        · exact ⟨b, a, d, hab.symm, hcd, fun h ↦ hne (by subst h; exact Sym2.eq_swap)⟩
        · exact ⟨b, a, c, hab.symm, hcd.symm, fun h ↦ hne (by subst h; rfl)⟩
      · simp only [not_or] at h
        exact Or.inr ⟨a, b, c, d, hab.ne, h.1, h.2.1, h.2.2.1, h.2.2.2, hcd.ne, hed⟩

private structure DisjointThree (V : Type*) where
  (a b c d p q : V)
  (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hap : a ≠ p) (haq : a ≠ q)
  (hbc : b ≠ c) (hbd : b ≠ d) (hbp : b ≠ p) (hbq : b ≠ q)
  (hcd : c ≠ d) (hcp : c ≠ p) (hcq : c ≠ q) (hdp : d ≠ p) (hdq : d ≠ q) (hpq : p ≠ q)

private lemma DisjointThree.all_ne (t : DisjointThree V) :
    t.a ≠ t.b ∧ t.a ≠ t.c ∧ t.a ≠ t.d ∧ t.a ≠ t.p ∧ t.a ≠ t.q ∧
    t.b ≠ t.c ∧ t.b ≠ t.d ∧ t.b ≠ t.p ∧ t.b ≠ t.q ∧
    t.c ≠ t.d ∧ t.c ≠ t.p ∧ t.c ≠ t.q ∧ t.d ≠ t.p ∧ t.d ≠ t.q ∧ t.p ≠ t.q :=
  ⟨t.hab, t.hac, t.had, t.hap, t.haq, t.hbc, t.hbd, t.hbp, t.hbq,
   t.hcd, t.hcp, t.hcq, t.hdp, t.hdq, t.hpq⟩

private lemma three_edges_incident_or_disjoint [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcard : #G.edgeFinset = 3) :
    (∃ u v w : V, G.Adj u v ∧ G.Adj u w ∧ v ≠ w) ∨
      (∃ t : DisjointThree V, G.edgeFinset = {s(t.a, t.b), s(t.c, t.d), s(t.p, t.q)}) := by
  by_cases hinc : ∃ u v w : V, G.Adj u v ∧ G.Adj u w ∧ v ≠ w
  · exact Or.inl hinc
  · right; obtain ⟨e₁, e₂, e₃, h12, h13, h23, hed⟩ := Finset.card_eq_three.mp hcard
    induction e₁ using Sym2.inductionOn with
    | _ a b => induction e₂ using Sym2.inductionOn with
      | _ c d => induction e₃ using Sym2.inductionOn with
        | _ p q =>
          have hmem : s(a, b) ∈ G.edgeFinset ∧ s(c, d) ∈ G.edgeFinset ∧
              s(p, q) ∈ G.edgeFinset := by rw [hed]; simp
          have hab : G.Adj a b := G.mem_edgeFinset.mp hmem.1
          have hcd : G.Adj c d := G.mem_edgeFinset.mp hmem.2.1
          have hpq : G.Adj p q := G.mem_edgeFinset.mp hmem.2.2
          have no_shared : ∀ {x y z w : V}, G.Adj x y → G.Adj z w → s(x, y) ≠ s(z, w) →
              x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w := by
            intro x y z w hxy hzw hne; refine ⟨?_, ?_, ?_, ?_⟩
            · rintro rfl; exact hinc ⟨x, y, w, hxy, hzw, fun h ↦ hne (by subst h; rfl)⟩
            · rintro rfl
              exact hinc ⟨x, y, z, hxy, hzw.symm, fun h ↦ hne (by subst h; exact Sym2.eq_swap)⟩
            · rintro rfl
              exact hinc ⟨y, x, w, hxy.symm, hzw, fun h ↦ hne (by subst h; exact Sym2.eq_swap)⟩
            · rintro rfl; exact hinc ⟨y, x, z, hxy.symm, hzw.symm, fun h ↦ hne (by subst h; rfl)⟩
          have s12 := no_shared hab hcd h12; have s13 := no_shared hab hpq h13
          have s23 := no_shared hcd hpq h23
          exact ⟨⟨a, b, c, d, p, q, hab.ne, s12.1, s12.2.1, s13.1, s13.2.1,
            s12.2.2.1, s12.2.2.2, s13.2.2.1, s13.2.2.2,
            hcd.ne, s23.1, s23.2.1, s23.2.2.1, s23.2.2.2, hpq.ne⟩, hed⟩

private lemma triangle_edges_card [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) :
    ({s(a, b), s(b, c), s(a, c)} : Finset (Sym2 V)) ⊆ G.edgeFinset ∧
      ({s(a, b), s(b, c), s(a, c)} : Finset (Sym2 V)).card = 3 := by
  have h12 : s(a, b) ≠ s(b, c) := by
    intro hq; rcases Sym2.eq_iff.mp hq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hab.ne h1; exact hac.ne h1]
  have h13 := sym2_pair_ne_of_ne_right hab.ne hbc.ne
  have h23 : s(b, c) ≠ s(a, c) := by
    intro hq; rcases Sym2.eq_iff.mp hq with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      [exact hab.ne h1.symm; exact hbc.ne h1]
  refine ⟨fun e he ↦ ?_,
    by rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl <;> exact G.mem_edgeFinset.mpr ‹_›

private lemma k3DisjointEdge_adj_iff (u v : Fin 5) : k3DisjointEdge.Adj u v ↔
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) := by
  fin_cases u <;> fin_cases v <;> decide

private lemma threeK2Graph_adj_iff (u v : Fin 6) : threeK2Graph.Adj u v ↔
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
    (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) := by
  fin_cases u <;> fin_cases v <;> decide

end Helpers

/-! ### 3. Section 3.3.1 Core 3-Edge Orientability and Figure Witnesses -/

section Section331

variable {V : Type*}

private lemma isTwoThreeOrientable_of_one_mono_of_card_three [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : #G.edgeFinset = 3)
    {T : Finset V} (hT : T ⊆ supportFinset G)
    (hvert : #(supportFinset G) ≤ 2 * #T + 1 ∧ 2 * #T ≤ #(supportFinset G) + 1)
    (e0 : Sym2 V) (he0 : e0 ∈ G.edgeFinset)
    (hmono : ∀ e ∈ G.edgeFinset,
      (Sym2.lift ⟨(· == ·), sym2_zmod2_beq_comm⟩
        (e.map fun v ↦ if v ∈ T then (1 : ZMod 2) else 0) = true) ↔ e = e0) :
    IsTwoThreeOrientable G := by
  rw [isTwoThreeOrientable_iff_counts]
  let f : V → ZMod 2 := fun v ↦ if v ∈ T then 1 else 0
  refine ⟨f, isFriendly_indicator_support G hT hvert, ?_⟩
  have hfilt : G.edgeFinset.filter (fun e ↦
      Sym2.lift ⟨(· == ·), sym2_zmod2_beq_comm⟩ (e.map f)) = {e0} := by
    ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨he, hm⟩ ↦ (hmono e he).mp hm, fun h ↦ h ▸ ⟨he0, (hmono _ he0).mpr rfl⟩⟩
  dsimp only; rw [hfilt, Finset.card_singleton, hcard]; decide

private lemma isTwoThreeOrientable_of_two_incident_of_card_three [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : #G.edgeFinset = 3)
    (hinc : ∃ u v w : V, G.Adj u v ∧ G.Adj u w ∧ v ≠ w) : IsTwoThreeOrientable G := by
  classical
  rcases hinc with ⟨u, v, w, huv, huw, hvw⟩
  have he1 : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr huv
  have he2 : s(u, w) ∈ G.edgeFinset := G.mem_edgeFinset.mpr huw
  have he12 := sym2_pair_ne_of_ne_right huv.ne hvw
  have hsub : ({s(u, v), s(u, w)} : Finset (Sym2 V)) ⊆ G.edgeFinset := by
    intro e he; rcases Finset.mem_insert.mp he with rfl | he
    · exact he1
    · rw [Finset.mem_singleton] at he; subst he; exact he2
  obtain ⟨e3, he3_mem, he3_not, hedge_eq⟩ := exists_extra_edge_of_subset hsub
    (by rw [Finset.card_pair he12, hcard])
  have he3_ne : e3 ≠ s(u, v) ∧ e3 ≠ s(u, w) := by
    simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using he3_not
  induction e3 using Sym2.inductionOn with
  | _ x y =>
    have hxy : G.Adj x y := G.mem_edgeFinset.mp he3_mem
    have hsup5 : supportFinset G = {u, v, w, x, y} := by
      ext z; rw [mem_supportFinset_iff_exists_mem_edgeFinset, hedge_eq]
      simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
        exists_eq_left, Sym2.mem_iff]
      tauto
    have mono_check : ∀ (T : Finset V) (a b : V),
        (Sym2.lift ⟨(· == ·), sym2_zmod2_beq_comm⟩
          (s(a, b).map fun z ↦ if z ∈ T then (1 : ZMod 2) else 0) = true) ↔
            (a ∈ T ↔ b ∈ T) := by
      intro T a b; by_cases ha : a ∈ T <;> by_cases hb : b ∈ T <;> simp [ha, hb]
    have half_case : ∀ (x' y' : V), s(x', y') = s(x, y) → x' ∈ ({u, v, w} : Finset V) →
        y' ∉ ({u, v, w} : Finset V) → IsTwoThreeOrientable G := by
      intro x' y' hsxy hx' hy'
      have hsup4 : supportFinset G = {u, v, w, y'} := by
        rw [hsup5]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
        rcases Sym2.eq_iff.mp hsxy.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hx' with h | h | h <;> subst h <;> simp [or_comm, or_left_comm]
      have hyn : y' ≠ u ∧ y' ≠ v ∧ y' ≠ w := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy'; exact hy'
      have hcard4 : #(supportFinset G) = 4 := by
        rw [hsup4]; exact card_finset_four huv.ne huw.ne hyn.1.symm hvw hyn.2.1.symm hyn.2.2.symm
      have check_pq : ∀ (p q : V), p ∈ ({v, w} : Finset V) → q ∈ ({v, w} : Finset V) →
          p ≠ q → x' ≠ q → s(u, p) ∈ G.edgeFinset → IsTwoThreeOrientable G := by
        intro p q hp hq hpq hxq hep
        have hsub_qy : ({q, y'} : Finset V) ⊆ supportFinset G := by
          intro z hz; rw [hsup4]; simp only [Finset.mem_insert, Finset.mem_singleton] at hq hz ⊢
          rcases hq with rfl | rfl <;> rcases hz with rfl | rfl <;> simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
        have hyp : y' ≠ p := by rcases hp with rfl | rfl <;> [exact hyn.2.1; exact hyn.2.2]
        have hyq : y' ≠ q := by rcases hq with rfl | rfl <;> [exact hyn.2.1; exact hyn.2.2]
        have huq : u ≠ q := by rcases hq with rfl | rfl <;> [exact huv.ne; exact huw.ne]
        have hu_not : u ∉ ({q, y'} : Finset V) := by simp [huq, hyn.1.symm]
        have hq_mem : q ∈ ({q, y'} : Finset V) := by simp
        have hfalse_br : ¬(u ∈ ({q, y'} : Finset V) ↔ q ∈ ({q, y'} : Finset V)) :=
          fun h ↦ hu_not (h.2 hq_mem)
        have htrue_br : u ∈ ({q, y'} : Finset V) ↔ p ∈ ({q, y'} : Finset V) :=
          ⟨fun h ↦ absurd h hu_not, fun h ↦ absurd h (by simp [hpq, hyp.symm])⟩
        have edge_uv_case : ∀ z ∈ ({v, w} : Finset V),
            (Sym2.lift ⟨(· == ·), sym2_zmod2_beq_comm⟩
              (s(u, z).map fun a ↦ if a ∈ ({q, y'} : Finset V) then (1 : ZMod 2) else 0) = true) ↔
              s(u, z) = s(u, p) := by
          intro z hz; rw [mono_check]; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
            first | exact absurd rfl hpq | exact iff_of_true htrue_br rfl |
              exact iff_of_false hfalse_br he12 | exact iff_of_false hfalse_br he12.symm
        refine isTwoThreeOrientable_of_one_mono_of_card_three G hcard (T := {q, y'}) hsub_qy
          (by rw [hcard4, Finset.card_pair hyq.symm]; omega) s(u, p) hep fun e he ↦ ?_
        rw [hedge_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · rw [← hsxy, mono_check]
          simp only [Finset.mem_insert, Finset.mem_singleton, hxq, hyq, false_or, or_true, iff_true]
          have hx'y' : x' ≠ y' := by
            rcases Sym2.eq_iff.mp hsxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              [exact hxy.ne; exact hxy.ne.symm]
          refine ⟨fun h ↦ absurd h hx'y', fun h ↦ ?_⟩
          rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact absurd h2 hyp
          · exact absurd h2 hyn.1
        · exact edge_uv_case v (by simp)
        · exact edge_uv_case w (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
      rcases hx' with h | h | h
      · exact check_pq w v (by simp) (by simp) hvw.symm (h ▸ huv.ne) he2
      · exact check_pq v w (by simp) (by simp) hvw (h ▸ hvw) he1
      · exact check_pq w v (by simp) (by simp) hvw.symm (h ▸ hvw.symm) he2
    by_cases hx : x ∈ ({u, v, w} : Finset V) <;> by_cases hy : y ∈ ({u, v, w} : Finset V)
    · have hsxy : s(x, y) = s(v, w) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          first | exact absurd rfl hxy.ne | exact absurd rfl he3_ne.1 |
            exact absurd rfl he3_ne.2 | exact absurd Sym2.eq_swap he3_ne.1 |
            exact absurd Sym2.eq_swap he3_ne.2 | rfl | exact Sym2.eq_swap
      have hsup3 : supportFinset G = {u, v, w} := by
        rw [hsup5]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
        rcases hx with h1 | h1 | h1 <;> rcases hy with h2 | h2 | h2 <;>
          subst h1 <;> subst h2 <;> simp [or_comm, or_left_comm]
      have hcard3 : #(supportFinset G) = 3 := by
        rw [hsup3, Finset.card_insert_of_notMem (by simp [huv.ne, huw.ne]), Finset.card_pair hvw]
      refine isTwoThreeOrientable_of_one_mono_of_card_three G hcard (T := {w})
        (fun _ hz ↦ by rw [Finset.mem_singleton.mp hz, hsup3]; simp)
        (by rw [hcard3, Finset.card_singleton]; omega) s(u, v) he1 fun e he ↦ ?_
      rw [hedge_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · rw [hsxy, mono_check]; simp [hvw, hvw.symm, huv.ne.symm, huw.ne.symm]
      · rw [mono_check]; simp [huw.ne, hvw]
      · rw [mono_check]; simp [huw.ne, he12.symm]
    · exact half_case x y rfl hx hy
    · exact half_case y x Sym2.eq_swap hy hx
    · have hxn : x ≠ u ∧ x ≠ v ∧ x ≠ w := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx; exact hx
      have hyn : y ≠ u ∧ y ≠ v ∧ y ≠ w := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy; exact hy
      have hcard5 : #(supportFinset G) = 5 := by
        rw [hsup5, Finset.card_insert_of_notMem (by simp [huv.ne, huw.ne, hxn.1.symm, hyn.1.symm]),
            Finset.card_insert_of_notMem (by simp [hvw, hxn.2.1.symm, hyn.2.1.symm]),
            Finset.card_insert_of_notMem (by simp [hxn.2.2.symm, hyn.2.2.symm]),
            Finset.card_pair hxy.ne]
      refine isTwoThreeOrientable_of_one_mono_of_card_three G hcard (T := {w, y})
        (fun _ hz ↦ by
          rw [hsup5]; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          rcases hz with rfl | rfl <;> simp)
        (by rw [hcard5, Finset.card_pair hyn.2.2.symm]; omega) s(u, v) he1 fun e he ↦ ?_
      rw [hedge_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> rw [mono_check] <;>
        simp [hxn.2.2, hxy.ne, he3_ne.1, huw.ne, hvw, hyn.1.symm, hyn.2.1.symm, he12.symm]

/-- Section 3.3.1 (`main.tex:187`): every finite simple graph with at most `2` edges is
`(2,3)`-orientable. -/
theorem isTwoThreeOrientable_of_card_edgeFinset_le_two [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : #G.edgeFinset ≤ 2) : IsTwoThreeOrientable G := by
  classical
  rcases (by omega : #G.edgeFinset = 0 ∨ #G.edgeFinset = 1 ∨ #G.edgeFinset = 2) with h0 | h1 | h2
  · rw [SimpleGraph.edgeFinset_eq_empty.mp (Finset.card_eq_zero.mp h0)]
    exact isTwoThreeOrientable_bot
  · obtain ⟨u, v, _, _, hsup, hcard2⟩ := single_edge_structure G h1
    rw [isTwoThreeOrientable_iff_counts]
    let f : V → ZMod 2 := fun x ↦ if x ∈ ({u} : Finset V) then 1 else 0
    refine ⟨f, isFriendly_indicator_singleton G (by rw [hsup]; simp) (Or.inl hcard2), ?_⟩
    dsimp only
    have := (Finset.card_filter_le
      (p := fun e ↦ Sym2.lift ⟨(· == ·), sym2_zmod2_beq_comm⟩ (e.map f))
      G.edgeFinset).trans_eq h1; omega
  · rw [isTwoThreeOrientable_iff_counts]
    have card_filter_lt : ∀ (f : V → ZMod 2) (e : Sym2 V), e ∈ G.edgeFinset →
        (Sym2.lift ⟨(· == ·), sym2_zmod2_beq_comm⟩ (e.map f) = false) →
        #(G.edgeFinset.filter fun s ↦
          Sym2.lift ⟨(· == ·), sym2_zmod2_beq_comm⟩ (s.map f)) < #G.edgeFinset := by
      intro f e he hfalse
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩)
      rw [← heq, Finset.mem_filter] at he; rw [he.2] at hfalse; exact absurd hfalse (by decide)
    rcases exists_incident_edges_or_disjoint_two G h2 with
        ⟨u, v, w, huv, huw, hvw⟩ | ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hed⟩
    · obtain ⟨hsup, hcard3⟩ :=
        incident_two_support G huv huw hvw (edgeFinset_eq_pair_of_incident G h2 huv huw hvw)
      let f : V → ZMod 2 := fun x ↦ if x ∈ ({w} : Finset V) then 1 else 0
      refine ⟨f, isFriendly_indicator_singleton G (by rw [hsup]; simp) (Or.inr hcard3), ?_⟩
      dsimp only
      have hslt := card_filter_lt f s(u, w) (G.mem_edgeFinset.mpr huw) (by simp [f, huw.ne])
      omega
    · have hsup := supportFinset_eq_two_edges G hed
      let f : V → ZMod 2 := fun x ↦ if x ∈ ({a, c} : Finset V) then 1 else 0
      refine ⟨f, isFriendly_indicator_pair G hac (by rw [hsup]; simp) (by rw [hsup]; simp)
        (Or.inr (Or.inl (by rw [hsup]; exact card_finset_four hab hac had hbc hbd hcd))), ?_⟩
      dsimp only
      have hslt := card_filter_lt f s(a, b) (by rw [hed]; simp) (by simp [f, hab.symm, hbc])
      omega

/-- Figure 1 top-left (`main.tex:197-207`): `K₃` (`⊤ : SimpleGraph (Fin 3)`) is
`(2,3)`-orientable. -/
theorem isTwoThreeOrientable_completeGraph_fin3 :
    IsTwoThreeOrientable (⊤ : SimpleGraph (Fin 3)) :=
  isTwoThreeOrientable_of_fin_witness (⊤ : SimpleGraph (Fin 3))
    (support_eq_univ_of_adj _ (by decide)) ![0, 0, 1] (by decide) (by decide)

/-- Figure 1 top-right (`main.tex:200-210`): `P₄` (`SimpleGraph.pathGraph 4`) is
`(2,3)`-orientable. -/
theorem isTwoThreeOrientable_pathGraph_four :
    IsTwoThreeOrientable (SimpleGraph.pathGraph 4) :=
  isTwoThreeOrientable_of_fin_witness (SimpleGraph.pathGraph 4)
    (support_eq_univ_of_adj _ (by decide)) ![1, 0, 0, 1] (by decide) (by decide)

/-- Figure 1 bottom-left (`main.tex:212-224`): the 4-vertex star `K₁,₃`
(`SimpleGraph.starGraph (0 : Fin 4)`) is `(2,3)`-orientable. -/
theorem isTwoThreeOrientable_starGraph_fin4 :
    IsTwoThreeOrientable (SimpleGraph.starGraph (0 : Fin 4)) :=
  isTwoThreeOrientable_of_fin_witness (SimpleGraph.starGraph (0 : Fin 4))
    (support_eq_univ_of_adj _ (by decide)) ![0, 0, 1, 1] (by decide) (by decide)

private lemma p3DisjointEdge_support : p3DisjointEdge.support = Set.univ :=
  support_eq_univ_of_adj _ (by decide)

/-- Figure 1 bottom-right (`main.tex:216-227`, repaired): `P₃ ⊔ K₂` (`p3DisjointEdge`) is
`(2,3)`-orientable using the corrected vertex labeling `![0, 0, 1, 1, 0]` (`x2k-4` labeled `0`). -/
theorem isTwoThreeOrientable_p3DisjointEdge : IsTwoThreeOrientable p3DisjointEdge :=
  isTwoThreeOrientable_of_fin_witness p3DisjointEdge p3DisjointEdge_support
    ![0, 0, 1, 1, 0] (by decide) (by decide)

/-- Figure 1 bottom-right TikZ typo (`main.tex:220`): the printed labeling `![0, 0, 1, 1, 1]`
(with `x2k-4` set to `1`) is vertex-friendly on `p3DisjointEdge.support`, produces `0`
monochromatic edges, and fails `(2,3)`-cordial arc friendliness under every orientation of
`p3DisjointEdge`. -/
theorem not_friendly_printed_p3DisjointEdge_fig1 :
    let f : Fin 5 → ZMod 2 := ![0, 0, 1, 1, 1]
    IsFriendly (fun v : p3DisjointEdge.support ↦ f v.1) ∧
      #(p3DisjointEdge.edgeFinset.filter fun e ↦
        Sym2.lift ⟨(· == ·), sym2_zmod2_beq_comm⟩ (e.map f)) = 0 ∧
      ∀ D : Digraph (Fin 5), D.IsOrientationOf p3DisjointEdge →
        ¬ IsFriendly (fun a : D.arcSet ↦ twoThreeArcOp (f a.1.1) (f a.1.2)) := by
  classical
  dsimp only; let f : Fin 5 → ZMod 2 := ![0, 0, 1, 1, 1]
  refine ⟨(isFriendly_fin_support_iff p3DisjointEdge p3DisjointEdge_support f).mpr (by decide),
    by decide, fun D hD hfa ↦ ?_⟩
  let _ : Fintype D.arcSet := Subtype.fintype _
  have hne : ∀ u v : Fin 5, p3DisjointEdge.Adj u v → f u ≠ f v := by decide
  let g : D.arcSet → ZMod 3 := fun a ↦ twoThreeArcOp (f a.1.1) (f a.1.2)
  have hg0 : labelCount g 0 = 0 := by
    rw [labelCount_def, Set.ncard_eq_zero]; ext a
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    intro h0; exact hne a.1.1 a.1.2 (hD.adj_of_adj a.2) ((twoThreeArcOp_eq_zero_iff _ _).mp h0)
  have hcard : Fintype.card D.arcSet = 3 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← D.arcCount_eq_ncard,
      hD.arcCount_eq_card_edgeFinset]; decide
  have hsum := labelCount_zmod3_sum g; rw [hcard, hg0] at hsum
  rw [isFriendly_zmod3_iff] at hfa
  change labelCount g 0 ≤ labelCount g 1 + 1 ∧ labelCount g 1 ≤ labelCount g 0 + 1 ∧
    labelCount g 0 ≤ labelCount g 2 + 1 ∧ labelCount g 2 ≤ labelCount g 0 + 1 ∧
    labelCount g 1 ≤ labelCount g 2 + 1 ∧ labelCount g 2 ≤ labelCount g 1 + 1 at hfa
  omega

private lemma threeK2Graph_support : threeK2Graph.support = Set.univ :=
  support_eq_univ_of_adj _ (by decide)

private lemma fin6_threeK2_exhaust : ∀ a0 a1 a2 a3 a4 a5 : ZMod 2,
    let f : Fin 6 → ZMod 2 := ![a0, a1, a2, a3, a4, a5]
    let s := #(threeK2Graph.edgeFinset.filter fun e ↦
      Sym2.lift ⟨(· == ·), sym2_zmod2_beq_comm⟩ (e.map f))
    let d := #threeK2Graph.edgeFinset - s
    (#(Finset.univ.filter fun z : Fin 6 ↦ f z = 0) ≤
        #(Finset.univ.filter fun z : Fin 6 ↦ f z = 1) + 1 ∧
      #(Finset.univ.filter fun z : Fin 6 ↦ f z = 1) ≤
        #(Finset.univ.filter fun z : Fin 6 ↦ f z = 0) + 1) →
      ¬((d + 1) / 2 ≤ s + 1 ∧ s ≤ d / 2 + 1) := by decide

/-- Figure 2 (`main.tex:187, 240-264`): `3K₂` (`threeK2Graph`) is not `(2,3)`-orientable. -/
theorem not_isTwoThreeOrientable_threeK2Graph : ¬ IsTwoThreeOrientable threeK2Graph := by
  rw [isTwoThreeOrientable_iff_counts]; rintro ⟨f, hfv, hfe⟩; dsimp only at hfe
  rw [isFriendly_fin_support_iff threeK2Graph threeK2Graph_support] at hfv
  have hf_eq : f = ![f 0, f 1, f 2, f 3, f 4, f 5] := by ext i; fin_cases i <;> rfl
  rw [hf_eq] at hfv hfe; exact fin6_threeK2_exhaust (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) hfv hfe

private lemma iso_threeK2Graph_of_disjoint_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : DisjointThree V)
    (hed : G.edgeFinset = {s(t.a, t.b), s(t.c, t.d), s(t.p, t.q)}) :
    Nonempty (G.induce G.support ≃g threeK2Graph) := by
  have hmem : s(t.a, t.b) ∈ G.edgeFinset ∧ s(t.c, t.d) ∈ G.edgeFinset ∧
      s(t.p, t.q) ∈ G.edgeFinset := by rw [hed]; simp
  have hmem_all : ∀ v : G.support, v.1 = t.a ∨ v.1 = t.b ∨ v.1 = t.c ∨ v.1 = t.d ∨
      v.1 = t.p ∨ v.1 = t.q := by
    intro v; have hv := (mem_supportFinset G).mpr v.2
    rw [supportFinset_eq_three_edges G hed] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv; exact hv
  let f : Fin 6 → G.support := vec6
    ⟨t.a, mem_support_of_mem_edgeFinset G hmem.1 (Sym2.mem_mk_left _ _)⟩
    ⟨t.b, mem_support_of_mem_edgeFinset G hmem.1 (Sym2.mem_mk_right _ _)⟩
    ⟨t.c, mem_support_of_mem_edgeFinset G hmem.2.1 (Sym2.mem_mk_left _ _)⟩
    ⟨t.d, mem_support_of_mem_edgeFinset G hmem.2.1 (Sym2.mem_mk_right _ _)⟩
    ⟨t.p, mem_support_of_mem_edgeFinset G hmem.2.2 (Sym2.mem_mk_left _ _)⟩
    ⟨t.q, mem_support_of_mem_edgeFinset G hmem.2.2 (Sym2.mem_mk_right _ _)⟩
  let inv : G.support → Fin 6 := fun v ↦
    if v.1 = t.a then 0 else if v.1 = t.b then 1 else if v.1 = t.c then 2 else
      if v.1 = t.d then 3 else if v.1 = t.p then 4 else 5
  have hne := t.all_ne
  refine ⟨relIsoOfFin f inv ?_ ?_ ?_⟩
  · intro i; fin_cases i <;> simp [f, vec6, inv, hne, Ne.symm]
  · intro v; rcases hmem_all v with h | h | h | h | h | h <;>
      apply Subtype.ext <;> simp [f, vec6, inv, h, hne, Ne.symm]
  · intro i j
    have hadj_iff : ∀ u v : V, G.Adj u v ↔ s(u, v) = s(t.a, t.b) ∨ s(u, v) = s(t.c, t.d) ∨
        s(u, v) = s(t.p, t.q) := by
      intro u v; rw [← G.mem_edgeSet, ← G.mem_edgeFinset, hed]; simp
    fin_cases i <;> fin_cases j <;>
      dsimp only [f, vec6] <;> rw [hadj_iff, threeK2Graph_adj_iff] <;>
      simp only [Sym2.eq_iff] <;> simp [hne, Ne.symm]

/-- Section 3.3.1 (`main.tex:187`): a finite simple graph with `3` edges is `(2,3)`-orientable
if and only if its non-isolated support is not isomorphic to `3K₂` (`threeK2Graph`). -/
theorem isTwoThreeOrientable_of_card_edgeFinset_eq_three_iff [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : #G.edgeFinset = 3) :
    IsTwoThreeOrientable G ↔ ¬ Nonempty (G.induce G.support ≃g threeK2Graph) := by
  classical
  constructor
  · intro hO ⟨φ⟩
    exact not_isTwoThreeOrientable_threeK2Graph
      ((iso_isTwoThreeOrientable_iff φ).mp ((induce_support_isTwoThreeOrientable_iff G).mpr hO))
  · intro hnot
    rcases three_edges_incident_or_disjoint G h with hinc | ⟨t, hed⟩
    · exact isTwoThreeOrientable_of_two_incident_of_card_three G h hinc
    · exact absurd (iso_threeK2Graph_of_disjoint_three G t hed) hnot

end Section331

/-! ### 4. Section 3.1.1: Small $(\mathbb{Z}_2, +)$-Cordial Graphs -/

section Section311

variable {V : Type*}

/-- Section 3.1.1 (`main.tex:162`): every finite simple graph with `1` edge is
`(ZMod 2, +)`-cordial. -/
theorem isAddCordial_of_card_edgeFinset_eq_one [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : #G.edgeFinset = 1) : IsAddCordial G := by
  classical
  obtain ⟨u, v, huv, he, hsup, hcard2⟩ := single_edge_structure G h
  rw [isAddCordial_iff_counts]
  let f : V → ZMod 2 := fun x ↦ if x ∈ ({u} : Finset V) then 1 else 0
  refine ⟨f, isFriendly_indicator_singleton G (by rw [hsup]; simp) (Or.inl hcard2), ?_⟩
  dsimp only
  rw [he, Finset.filter_singleton, ite_eq_right_iff.mpr (by simp [f, huv.ne.symm])]; simp

/-- Section 3.1.1 (`main.tex:162`): the 2-edge path `P₃` (`SimpleGraph.pathGraph 3`) is
`(ZMod 2, +)`-cordial. -/
theorem isAddCordial_pathGraph_three : IsAddCordial (SimpleGraph.pathGraph 3) := by
  rw [isAddCordial_iff_counts]
  let f : Fin 3 → ZMod 2 := ![0, 0, 1]
  refine ⟨f, (isFriendly_fin_support_iff (SimpleGraph.pathGraph 3)
    (support_eq_univ_of_adj _ (by decide)) f).mpr (by decide), by decide⟩

private lemma isAddCordial_of_incident_two [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : #G.edgeFinset = 2) (hinc : ∃ u v w : V, G.Adj u v ∧ G.Adj u w ∧ v ≠ w) :
    IsAddCordial G := by
  classical
  rcases hinc with ⟨u, v, w, huv, huw, hvw⟩
  obtain ⟨hsup, hcard3⟩ :=
    incident_two_support G huv huw hvw (edgeFinset_eq_pair_of_incident G h huv huw hvw)
  rw [isAddCordial_iff_counts]
  let f : V → ZMod 2 := fun x ↦ if x ∈ ({w} : Finset V) then 1 else 0
  refine ⟨f, isFriendly_indicator_singleton G (by rw [hsup]; simp) (Or.inr hcard3), ?_⟩
  refine edgeFriendly_op_of_card_two_or_three G (Or.inl h) (· + ·) add_comm 0 f ?_ ?_
  · exact ⟨u, v, huv, by simp [f, huw.ne, hvw]⟩
  · exact ⟨u, w, huw, by simp [f, huw.ne]⟩

/-- Section 3.1.1 (`main.tex:162`): a finite simple graph with `2` edges is `(ZMod 2, +)`-cordial
iff its two edges share a vertex (equivalently, it is not `2K₂` on its non-isolated support). -/
theorem isAddCordial_iff_not_disjoint_of_card_edgeFinset_eq_two [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : #G.edgeFinset = 2) :
    IsAddCordial G ↔ ∃ u v w : V, G.Adj u v ∧ G.Adj u w ∧ v ≠ w := by
  classical
  constructor
  · intro hadd; by_contra hno
    rcases exists_incident_edges_or_disjoint_two G h with
        hinc | ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hed⟩
    · exact hno hinc
    · have hmem_e : s(a, b) ∈ G.edgeFinset ∧ s(c, d) ∈ G.edgeFinset := by rw [hed]; simp
      have hmem : ∀ v : G.support, v.1 = a ∨ v.1 = b ∨ v.1 = c ∨ v.1 = d := by
        intro v; have hv := (mem_supportFinset G).mpr v.2
        rw [supportFinset_eq_two_edges G hed] at hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv; exact hv
      let f : Fin 2 ⊕ Fin 2 → G.support
        | .inl 0 => ⟨a, mem_support_of_mem_edgeFinset G hmem_e.1 (Sym2.mem_mk_left _ _)⟩
        | .inl 1 => ⟨b, mem_support_of_mem_edgeFinset G hmem_e.1 (Sym2.mem_mk_right _ _)⟩
        | .inr 0 => ⟨c, mem_support_of_mem_edgeFinset G hmem_e.2 (Sym2.mem_mk_left _ _)⟩
        | .inr 1 => ⟨d, mem_support_of_mem_edgeFinset G hmem_e.2 (Sym2.mem_mk_right _ _)⟩
      let inv : G.support → Fin 2 ⊕ Fin 2 := fun v ↦
        if v.1 = a then .inl 0 else if v.1 = b then .inl 1
        else if v.1 = c then .inr 0 else .inr 1
      let φ : G.induce G.support ≃g SimpleGraph.twoK2Graph :=
        relIsoOfFin f inv
          (fun x ↦ by
            rcases x with i | i <;> fin_cases i <;>
              simp [f, inv, hab, hac, had, hbc, hbd, hcd, Ne.symm])
          (fun v ↦ by
            rcases hmem v with hv | hv | hv | hv <;> apply Subtype.ext <;>
              simp [f, inv, hv, hab, hac, had, hbc, hbd, hcd, Ne.symm])
          (fun x y ↦ by
            have hadj : ∀ u v : V, G.Adj u v ↔ s(u, v) = s(a, b) ∨ s(u, v) = s(c, d) := by
              intro u v; rw [← G.mem_edgeSet, ← G.mem_edgeFinset, hed]; simp
            rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
              dsimp only [f] <;>
              simp only [SimpleGraph.twoK2Graph_adj_inl, SimpleGraph.twoK2Graph_adj_inr,
                SimpleGraph.not_twoK2Graph_adj_inl_inr,
                SimpleGraph.not_twoK2Graph_adj_inr_inl] <;>
              rw [hadj] <;> simp only [Sym2.eq_iff] <;>
              simp [hab, hac, had, hbc, hbd, hcd, Ne.symm])
      exact not_isAddCordial_twoK2
        ((iso_isAddCordial_iff φ).mp ((induce_support_isAddCordial_iff G).mpr hadd))
  · exact isAddCordial_of_incident_two G h

/-- Section 3.1.1 (`main.tex:162`): if `#G.edgeFinset = 2` and the induced graph on `G.support`
is connected, then `G` is `(ZMod 2, +)`-cordial. -/
theorem isAddCordial_of_card_edgeFinset_eq_two_of_connected_support [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : #G.edgeFinset = 2)
    (hconn : (G.induce G.support).Connected) : IsAddCordial G := by
  classical
  rw [isAddCordial_iff_not_disjoint_of_card_edgeFinset_eq_two G h]; by_contra hno
  rcases exists_incident_edges_or_disjoint_two G h with
      hinc | ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hed⟩
  · exact hno hinc
  · have hmem_e : s(a, b) ∈ G.edgeFinset ∧ s(c, d) ∈ G.edgeFinset := by rw [hed]; simp
    obtain ⟨w⟩ := hconn.preconnected
      ⟨a, mem_support_of_mem_edgeFinset G hmem_e.1 (Sym2.mem_mk_left _ _)⟩
      ⟨c, mem_support_of_mem_edgeFinset G hmem_e.2 (Sym2.mem_mk_left _ _)⟩
    have hinv : ∀ {x y : G.support} (p : (G.induce G.support).Walk x y),
        (x.1 = a ∨ x.1 = b) → (y.1 = a ∨ y.1 = b) := by
      intro x y p hx; induction p with
      | nil => exact hx
      | @cons x y z hxy _ ih =>
        apply ih; have hadj : G.Adj x.1 y.1 := hxy
        rw [← G.mem_edgeSet, ← G.mem_edgeFinset, hed] at hadj
        simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hadj
        rcases hx with hx | hx <;>
          rcases hadj with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
          rw [hx] at h1 <;>
          first | exact Or.inl h2 | exact Or.inr h2 | exact absurd h1 hac |
            exact absurd h1 had | exact absurd h1 hbc | exact absurd h1 hbd
    rcases hinv w (Or.inl rfl) with hca | hcb <;> [exact hac hca.symm; exact hbc hcb.symm]

/-- Section 3.1.1 (`main.tex:162`): every finite simple graph with `3` edges is
`(ZMod 2, +)`-cordial. -/
theorem isAddCordial_of_card_edgeFinset_eq_three [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : #G.edgeFinset = 3) : IsAddCordial G := by
  classical
  rcases three_edges_incident_or_disjoint G h with hinc | ⟨t, hed⟩
  · have hO := isTwoThreeOrientable_of_two_incident_of_card_three G h hinc
    rw [isTwoThreeOrientable_iff_counts] at hO
    rcases hO with ⟨f, hfv, hs⟩; dsimp only at hs; rw [h] at hs
    have hs1 : #(G.edgeFinset.filter fun e ↦
        Sym2.lift ⟨(· == ·), sym2_zmod2_beq_comm⟩ (e.map f)) = 1 := by omega
    rw [isAddCordial_iff_counts]; refine ⟨f, hfv, ?_⟩
    have heq : (G.edgeFinset.filter fun e ↦
        Sym2.lift ⟨(· + ·), add_comm⟩ (e.map f) = 0) =
        (G.edgeFinset.filter fun e ↦
        Sym2.lift ⟨(· == ·), sym2_zmod2_beq_comm⟩ (e.map f)) := by
      ext e; simp only [Finset.mem_filter]; refine and_congr_right fun _ ↦ ?_
      induction e using Sym2.inductionOn with
      | _ u v =>
        change f u + f v = 0 ↔ (f u == f v) = true
        rcases zmod2_eq_zero_or_one (f u) with hu | hu <;>
          rcases zmod2_eq_zero_or_one (f v) with hv | hv <;> rw [hu, hv] <;> decide
    dsimp only; rw [heq, hs1, h]; decide
  · have hsup := supportFinset_eq_three_edges G hed
    have hne := t.all_ne
    have hcard6 : #(supportFinset G) = 6 := by
      rw [hsup, Finset.card_insert_of_notMem (by simp [hne]),
          Finset.card_insert_of_notMem (by simp [hne]),
          Finset.card_insert_of_notMem (by simp [hne]),
          Finset.card_insert_of_notMem (by simp [hne]), Finset.card_pair t.hpq]
    have hmem_e : s(t.a, t.b) ∈ G.edgeFinset ∧ s(t.c, t.d) ∈ G.edgeFinset := by rw [hed]; simp
    let T : Finset V := {t.d, t.p, t.q}
    have hTcard : #T = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_pair t.hpq]
    rw [isAddCordial_iff_counts]
    let f : V → ZMod 2 := fun x ↦ if x ∈ T then 1 else 0
    refine ⟨f, isFriendly_indicator_support G (T := T)
      (fun _ hz ↦ by
        rw [hsup]; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto)
      (by rw [hcard6, hTcard]; omega), ?_⟩
    refine edgeFriendly_op_of_card_two_or_three G (Or.inr h) (· + ·) add_comm 0 f ?_ ?_
    · exact ⟨t.a, t.b, G.mem_edgeFinset.mp hmem_e.1, by simp [f, T, hne]⟩
    · exact ⟨t.c, t.d, G.mem_edgeFinset.mp hmem_e.2, by simp [f, T, hne, Ne.symm]⟩

private lemma fin4_top_add_exhaust : ∀ a0 a1 a2 a3 : ZMod 2,
    let f : Fin 4 → ZMod 2 := ![a0, a1, a2, a3]
    let c0 := #((⊤ : SimpleGraph (Fin 4)).edgeFinset.filter fun e ↦
      Sym2.lift ⟨(· + ·), add_comm⟩ (e.map f) = 0)
    let c1 := #(⊤ : SimpleGraph (Fin 4)).edgeFinset - c0
    (#(Finset.univ.filter fun z : Fin 4 ↦ f z = 0) ≤
        #(Finset.univ.filter fun z : Fin 4 ↦ f z = 1) + 1 ∧
      #(Finset.univ.filter fun z : Fin 4 ↦ f z = 1) ≤
        #(Finset.univ.filter fun z : Fin 4 ↦ f z = 0) + 1) →
      ¬(c0 ≤ c1 + 1 ∧ c1 ≤ c0 + 1) := by decide

/-- Section 3.1.1 (`main.tex:162`): `K₄` (`⊤ : SimpleGraph (Fin 4)`) is not
`(ZMod 2, +)`-cordial. -/
theorem not_isAddCordial_completeGraph_fin4 : ¬ IsAddCordial (⊤ : SimpleGraph (Fin 4)) := by
  rw [isAddCordial_iff_counts]; rintro ⟨f, hfv, hfe⟩; dsimp only at hfe
  rw [isFriendly_fin_support_iff (⊤ : SimpleGraph (Fin 4))
    (support_eq_univ_of_adj _ (by decide))] at hfv
  have hf_eq : f = ![f 0, f 1, f 2, f 3] := by ext i; fin_cases i <;> rfl
  rw [hf_eq] at hfv hfe; exact fin4_top_add_exhaust (f 0) (f 1) (f 2) (f 3) hfv hfe

end Section311

/-! ### 5. Section 3.2.1: Small $(\mathbb{Z}_2, \times)$-Cordial Graphs and Erratum 1 -/

section Section321

variable {V : Type*}

/-- Section 3.2.1 (`main.tex:180`): every finite simple graph with at most `3` edges is
`(ZMod 2, ×)`-cordial. -/
theorem isProdCordial_of_card_edgeFinset_le_three [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : #G.edgeFinset ≤ 3) : IsProdCordial G := by
  classical
  rcases (by omega : #G.edgeFinset = 0 ∨ #G.edgeFinset = 1 ∨ #G.edgeFinset = 2 ∨
      #G.edgeFinset = 3) with h0 | h1 | h2 | h3
  · rw [SimpleGraph.edgeFinset_eq_empty.mp (Finset.card_eq_zero.mp h0)]; exact isProdCordial_bot
  · obtain ⟨u, v, huv, he, hsup, hcard2⟩ := single_edge_structure G h1
    rw [isProdCordial_iff_counts]
    let f : V → ZMod 2 := fun x ↦ if x ∈ ({u} : Finset V) then 1 else 0
    refine ⟨f, isFriendly_indicator_singleton G (by rw [hsup]; simp) (Or.inl hcard2), ?_⟩
    dsimp only
    rw [he, Finset.filter_singleton, ite_eq_right_iff.mpr (by simp [f, huv.ne.symm])]; simp
  · rw [isProdCordial_iff_counts]
    rcases exists_incident_edges_or_disjoint_two G h2 with
        ⟨u, v, w, huv, huw, hvw⟩ | ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hed⟩
    · obtain ⟨hsup, hcard3⟩ :=
        incident_two_support G huv huw hvw (edgeFinset_eq_pair_of_incident G h2 huv huw hvw)
      let f : V → ZMod 2 := fun x ↦ if x ∈ ({u, v} : Finset V) then 1 else 0
      refine ⟨f, isFriendly_indicator_pair G huv.ne (by rw [hsup]; simp) (by rw [hsup]; simp)
        (Or.inl hcard3), ?_⟩
      refine (edgeFriendly_op_of_card_two_or_three G (Or.inl h2) (· * ·) mul_comm 1 f ?_ ?_).symm
      · exact ⟨u, v, huv, by simp [f]⟩
      · exact ⟨u, w, huw, by simp [f, huw.ne.symm, hvw.symm]⟩
    · have hsup := supportFinset_eq_two_edges G hed
      have hmem_e : s(a, b) ∈ G.edgeFinset ∧ s(c, d) ∈ G.edgeFinset := by rw [hed]; simp
      let f : V → ZMod 2 := fun x ↦ if x ∈ ({a, b} : Finset V) then 1 else 0
      refine ⟨f, isFriendly_indicator_pair G hab (by rw [hsup]; simp) (by rw [hsup]; simp)
        (Or.inr (Or.inl (by rw [hsup]; exact card_finset_four hab hac had hbc hbd hcd))), ?_⟩
      refine (edgeFriendly_op_of_card_two_or_three G (Or.inl h2) (· * ·) mul_comm 1 f ?_ ?_).symm
      · exact ⟨a, b, G.mem_edgeFinset.mp hmem_e.1, by simp [f]⟩
      · exact ⟨c, d, G.mem_edgeFinset.mp hmem_e.2, by simp [f, hac.symm, hbc.symm]⟩
  · rw [isProdCordial_iff_counts]
    obtain ⟨e1, he1⟩ := Finset.card_pos.mp (by omega : 0 < #G.edgeFinset)
    obtain ⟨e2, he2'⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem he1, h3]; omega : 0 < #(G.edgeFinset.erase e1))
    have he2 : e2 ∈ G.edgeFinset := (Finset.mem_erase.mp he2').2
    have hne12 : e2 ≠ e1 := (Finset.mem_erase.mp he2').1
    induction e1 using Sym2.inductionOn with
    | _ a b => induction e2 using Sym2.inductionOn with
      | _ u v =>
        have hab : G.Adj a b := G.mem_edgeFinset.mp he1
        have huv : G.Adj u v := G.mem_edgeFinset.mp he2
        have hnot_both : ¬(u ∈ ({a, b} : Finset V) ∧ v ∈ ({a, b} : Finset V)) := by
          rintro ⟨hu, hv⟩; simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
            first | exact huv.ne rfl | exact hne12 rfl | exact hne12 Sym2.eq_swap
        have hsup_le6 : #(supportFinset G) ≤ 6 := by
          have := card_supportFinset_le_two_mul_edges G; omega
        have hsup_ge3 : 3 ≤ #(supportFinset G) := by
          by_contra hlt; have hsum := two_mul_edges_le_supportFinset_mul_pred G
          have hm_lt : #(supportFinset G) ≤ 2 := by omega
          interval_cases hm_v : #(supportFinset G) <;> simp_all
        by_cases h6 : #(supportFinset G) = 6
        · rcases three_edges_incident_or_disjoint G h3 with
              ⟨x, y, z, hxy, hxz, hyz⟩ | ⟨t, hed⟩
          · exfalso
            have hdeg1 := degree_eq_one_of_card_supportFinset_eq_two_mul_edges G (by omega)
              x ((mem_supportFinset G).mpr ⟨y, hxy⟩)
            have hsub : ({y, z} : Finset V) ⊆ G.neighborFinset x := by
              intro w hw; rcases Finset.mem_insert.mp hw with hwy | hw'
              · rw [hwy]; exact (G.mem_neighborFinset x y).mpr hxy
              · rw [Finset.mem_singleton.mp hw']; exact (G.mem_neighborFinset x z).mpr hxz
            have := (Finset.card_pair hyz).symm.trans_le (Finset.card_le_card hsub)
            change 2 ≤ G.degree x at this; omega
          · have hsup := supportFinset_eq_three_edges G hed
            have hne := t.all_ne
            have hmem_e : s(t.a, t.b) ∈ G.edgeFinset ∧ s(t.c, t.d) ∈ G.edgeFinset := by
              rw [hed]; simp
            let T : Finset V := {t.a, t.b, t.c}
            have hTcard : #T = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_pair t.hbc]
            let f : V → ZMod 2 := fun x ↦ if x ∈ T then 1 else 0
            refine ⟨f, isFriendly_indicator_support G (T := T)
              (fun _ hz ↦ by
                rw [hsup]; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto)
              (by rw [h6, hTcard]; omega), ?_⟩
            refine (edgeFriendly_op_of_card_two_or_three G (Or.inr h3)
              (· * ·) mul_comm 1 f ?_ ?_).symm
            · exact ⟨t.a, t.b, G.mem_edgeFinset.mp hmem_e.1, by simp [f, T]⟩
            · exact ⟨t.c, t.d, G.mem_edgeFinset.mp hmem_e.2, by simp [f, T, hne, Ne.symm]⟩
        · have hle5 : #(supportFinset G) ≤ 5 := by omega
          let f : V → ZMod 2 := fun x ↦ if x ∈ ({a, b} : Finset V) then 1 else 0
          refine ⟨f, isFriendly_indicator_pair G hab.ne ((mem_supportFinset G).mpr ⟨b, hab⟩)
            ((mem_supportFinset G).mpr ⟨a, hab.symm⟩) (by omega), ?_⟩
          refine (edgeFriendly_op_of_card_two_or_three G (Or.inr h3)
            (· * ·) mul_comm 1 f ?_ ?_).symm
          · exact ⟨a, b, hab, by simp [f]⟩
          · refine ⟨u, v, huv, ?_⟩
            rcases not_and_or.mp hnot_both with h | h <;>
              (simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; simp [f, h])

/-- Section 3.2.1 (`main.tex:180`): `C₄` (`SimpleGraph.cycleGraph 4`) is not
`(ZMod 2, ×)`-cordial. -/
theorem not_isProdCordial_cycleGraph_four : ¬ IsProdCordial (SimpleGraph.cycleGraph 4) :=
  not_isProdCordial_of_fin4_exhaust _ (support_eq_univ_of_adj _ (by decide)) (by decide)

/-- Section 3.2.1 (`main.tex:180`): the paw graph (`SimpleGraph.pawGraph`) is not
`(ZMod 2, ×)`-cordial. -/
theorem not_isProdCordial_pawGraph : ¬ IsProdCordial SimpleGraph.pawGraph :=
  not_isProdCordial_of_fin4_exhaust _ (support_eq_univ_of_adj _ (by decide)) (by decide)

private lemma fin5_k3DisjointEdge_prod_exhaust : ∀ a0 a1 a2 a3 a4 : ZMod 2,
    let f : Fin 5 → ZMod 2 := ![a0, a1, a2, a3, a4]
    let c1 := #(k3DisjointEdge.edgeFinset.filter fun e ↦
      Sym2.lift ⟨(· * ·), mul_comm⟩ (e.map f) = 1)
    let c0 := #k3DisjointEdge.edgeFinset - c1
    (#(Finset.univ.filter fun z : Fin 5 ↦ f z = 0) ≤
        #(Finset.univ.filter fun z : Fin 5 ↦ f z = 1) + 1 ∧
      #(Finset.univ.filter fun z : Fin 5 ↦ f z = 1) ≤
        #(Finset.univ.filter fun z : Fin 5 ↦ f z = 0) + 1) →
      ¬(c0 ≤ c1 + 1 ∧ c1 ≤ c0 + 1) := by decide

/-- Erratum 1 (`main.tex:180`): the disconnected 4-edge graph `K₃ ⊔ K₂` (`k3DisjointEdge`) is
also not `(ZMod 2, ×)`-cordial (a third 4-edge exception omitted in the source text). -/
theorem not_isProdCordial_k3DisjointEdge : ¬ IsProdCordial k3DisjointEdge := by
  rw [isProdCordial_iff_counts]; rintro ⟨f, hfv, hfe⟩; dsimp only at hfe
  rw [isFriendly_fin_support_iff k3DisjointEdge (support_eq_univ_of_adj _ (by decide))] at hfv
  have hf_eq : f = ![f 0, f 1, f 2, f 3, f 4] := by ext i; fin_cases i <;> rfl
  rw [hf_eq] at hfv hfe
  exact fin5_k3DisjointEdge_prod_exhaust (f 0) (f 1) (f 2) (f 3) (f 4) hfv hfe

private lemma card_supportFinset_le_five_of_triangle_of_card_four [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h4 : #G.edgeFinset = 4)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) :
    #(supportFinset G) ≤ 5 := by
  classical
  obtain ⟨hsub, hcard3⟩ := triangle_edges_card G hab hbc hac
  obtain ⟨e4, _, _, hed⟩ := exists_extra_edge_of_subset hsub (by rw [hcard3, h4])
  induction e4 using Sym2.inductionOn with
  | _ d e =>
    have hsub5 : supportFinset G ⊆ {a, b, c, d, e} := by
      intro z hz; rw [mem_supportFinset_iff_exists_mem_edgeFinset, hed] at hz
      rcases hz with ⟨s, hs, hzs⟩; simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢
      rcases hs with rfl | rfl | rfl | rfl <;> rcases Sym2.mem_iff.mp hzs with rfl | rfl <;> tauto
    exact (Finset.card_le_card hsub5).trans
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (card_finset_le_four b c d e)))

private lemma isProdCordial_of_card_four_support_four [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h4 : #G.edgeFinset = 4) (hm : #(supportFinset G) = 4) :
    Nonempty (G.induce G.support ≃g SimpleGraph.cycleGraph 4) ∨
      Nonempty (G.induce G.support ≃g SimpleGraph.pawGraph) := by
  classical
  have hcardS : Fintype.card G.support = 4 := by rw [← card_supportFinset_eq G, hm]
  let e : G.support ≃ Fin 4 := Fintype.equivFinOfCardEq hcardS
  let H : SimpleGraph (Fin 4) := (G.induce G.support).map e.toEmbedding
  have hiso : G.induce G.support ≃g H :=
    { toEquiv := e
      map_rel_iff' := fun {u v} ↦ by
        dsimp only [H]; rw [SimpleGraph.map_adj]; simp only [Equiv.coe_toEmbedding]
        exact ⟨fun ⟨x, y, hxy, hx, hy⟩ ↦ by rw [← e.injective hx, ← e.injective hy]; exact hxy,
          fun huv ↦ ⟨u, v, huv, rfl, rfl⟩⟩ }
  have hH_edges : #H.edgeFinset = 4 := by
    have h1 : #(G.induce G.support).edgeFinset = #G.edgeFinset := by
      refine Finset.card_bij (fun s _ ↦ s.map (Function.Embedding.subtype _))
        (fun s hs ↦ by induction s using Sym2.inductionOn with
          | _ u v => exact G.mem_edgeFinset.mpr ((G.induce G.support).mem_edgeFinset.mp hs))
        (fun _ _ _ _ hseq ↦ Sym2.map.injective Subtype.val_injective hseq)
        (fun s hs ↦ by induction s using Sym2.inductionOn with
          | _ u v => have huv : G.Adj u v := G.mem_edgeFinset.mp hs
                     exact ⟨s(⟨u, (SimpleGraph.mem_support _).mpr ⟨v, huv⟩⟩,
                       ⟨v, (SimpleGraph.mem_support _).mpr ⟨u, huv.symm⟩⟩),
                       mem_edgeFinset.mpr huv, rfl⟩)
    rw [SimpleGraph.edgeFinset_map, Finset.card_map, h1, h4]
  let missing : Finset (Sym2 (Fin 4)) := (⊤ : SimpleGraph (Fin 4)).edgeFinset \ H.edgeFinset
  have hsub : H.edgeFinset ⊆ (⊤ : SimpleGraph (Fin 4)).edgeFinset := by
    intro s hs; induction s using Sym2.inductionOn with
    | _ x y => rw [mem_edgeFinset] at hs ⊢; exact H.ne_of_adj hs
  have hmiss_card : #missing = 2 := by
    rw [Finset.card_sdiff_of_subset hsub,
      (by decide : #(⊤ : SimpleGraph (Fin 4)).edgeFinset = 6), hH_edges]
  obtain ⟨e1, e2, hne12, hmiss_eq⟩ := Finset.card_eq_two.mp hmiss_card
  have he1_top : e1 ∈ (⊤ : SimpleGraph (Fin 4)).edgeFinset :=
    (Finset.mem_sdiff.mp (hmiss_eq ▸ Finset.mem_insert_self _ _)).1
  have he2_top : e2 ∈ (⊤ : SimpleGraph (Fin 4)).edgeFinset :=
    (Finset.mem_sdiff.mp (hmiss_eq ▸ Finset.mem_insert_of_mem
      (Finset.mem_singleton_self _))).1
  have hH_iff : ∀ x y : Fin 4, H.Adj x y ↔ x ≠ y ∧ s(x, y) ≠ e1 ∧ s(x, y) ≠ e2 := by
    intro x y; constructor
    · intro hxy
      have hnot : s(x, y) ∉ missing :=
        fun hm ↦ (Finset.mem_sdiff.mp hm).2 (H.mem_edgeFinset.mpr hxy)
      rw [hmiss_eq, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact ⟨H.ne_of_adj hxy, hnot.1, hnot.2⟩
    · rintro ⟨hne, h1, h2⟩; by_contra hno
      have hnot : s(x, y) ∉ missing := by
        rw [hmiss_eq, Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h1, h2⟩
      exact hnot (Finset.mem_sdiff.mpr
        ⟨mem_edgeFinset.mpr hne, fun hm ↦ hno (H.mem_edgeFinset.mp hm)⟩)
  induction e1 using Sym2.inductionOn with
  | _ a b => induction e2 using Sym2.inductionOn with
    | _ c d =>
      have hab : a ≠ b := mem_edgeFinset.mp he1_top
      have hcd : c ≠ d := mem_edgeFinset.mp he2_top
      have mk_iso : ∀ (f : Fin 4 → Fin 4), Injective f → ∀ (K : SimpleGraph (Fin 4))
            (hK : ∀ x y : Fin 4, K.Adj x y ↔ x ≠ y ∧ s(f x, f y) ≠ s(a, b) ∧
              s(f x, f y) ≠ s(c, d)), Nonempty (G.induce G.support ≃g K) := by
        intro f hinj K hK
        have hbij : Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩
        exact ⟨hiso.trans
          { toEquiv := (Equiv.ofBijective f hbij).symm
            map_rel_iff' := fun {x y} ↦ by
              obtain ⟨i, rfl⟩ := hbij.2 x; obtain ⟨j, rfl⟩ := hbij.2 y
              simp only [Equiv.ofBijective_symm_apply_apply, hK, hH_iff, ne_eq, hinj.eq_iff] }⟩
      by_cases hshare : a = c ∨ a = d ∨ b = c ∨ b = d
      · right
        have shared_case : ∀ x y z : Fin 4, x ≠ y → x ≠ z →
            s(x, y) = s(a, b) ∧ s(x, z) = s(c, d) →
            Nonempty (G.induce G.support ≃g SimpleGraph.pawGraph) := by
          intro x y z hxy hxz ⟨h1, h2⟩
          have hyz : y ≠ z := fun h ↦ hne12 (by rw [← h1, ← h2, h])
          obtain ⟨p, hp⟩ : ∃ p : Fin 4, p ≠ x ∧ p ≠ y ∧ p ≠ z := by
            have hpos : 0 < #(Finset.univ \ ({x, y, z} : Finset (Fin 4))) := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin,
                Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]; omega
            obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
            exact ⟨p, by
              simpa [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] using hp⟩
          have hne_all := four_distinct_ne hxy hxz hp.1.symm hyz hp.2.1.symm hp.2.2.symm
          refine mk_iso (vec4 y z p x)
            (vec4_injective hyz hp.2.1.symm hxy.symm hp.2.2.symm hxz.symm hp.1)
            SimpleGraph.pawGraph (fun u v ↦ ?_)
          rw [← h1, ← h2]
          fin_cases u <;> fin_cases v <;> dsimp only [vec4] <;>
            simp only [Sym2.eq_iff, hne_all, ne_eq, not_false_eq_true, not_true_eq_false,
              and_self, and_false, and_true, or_false, or_true] <;> decide
        rcases hshare with rfl | rfl | rfl | rfl
        · exact shared_case a b d hab hcd ⟨rfl, rfl⟩
        · exact shared_case a b c hab hcd.symm ⟨rfl, Sym2.eq_swap⟩
        · exact shared_case b a d hab.symm hcd ⟨Sym2.eq_swap, rfl⟩
        · exact shared_case b a c hab.symm hcd.symm ⟨Sym2.eq_swap, Sym2.eq_swap⟩
      · left; simp only [not_or] at hshare
        rcases hshare with ⟨hac, had, hbc, hbd⟩
        have hne_all := four_distinct_ne hab hac had hbc hbd hcd
        refine mk_iso (vec4 a c b d)
          (vec4_injective hac hab had (Ne.symm hbc) hcd hbd)
          (SimpleGraph.cycleGraph 4) (fun u v ↦ ?_)
        fin_cases u <;> fin_cases v <;> dsimp only [vec4] <;>
          simp only [Sym2.eq_iff, hne_all, ne_eq, not_false_eq_true, not_true_eq_false,
            and_self, and_false, and_true, or_false, or_true] <;> decide

private lemma isProdCordial_of_card_four_triangle_free_mid [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h4 : #G.edgeFinset = 4)
    (hm : #(supportFinset G) = 5 ∨ #(supportFinset G) = 6 ∨ #(supportFinset G) = 7)
    (htf : ¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c) : IsProdCordial G := by
  classical
  have hlt : #(supportFinset G) < 2 * #G.edgeFinset := by omega
  obtain ⟨u, _, hdu⟩ := exists_degree_ge_two_of_supportFinset_lt G hlt
  obtain ⟨v, w, huv, huw, hvw⟩ := exists_two_adj_of_degree_ge_two G hdu
  have hnvw : ¬ G.Adj v w := fun hvw_adj ↦ htf ⟨u, v, w, huv, hvw_adj, huw⟩
  let T : Finset V := {u, v, w}
  have hTcard : #T = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [huv.ne, huw.ne]), Finset.card_pair hvw]
  have hTsub : T ⊆ supportFinset G := by
    intro x hx; rw [mem_supportFinset]; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> [exact ⟨v, huv⟩; exact ⟨u, huv.symm⟩; exact ⟨u, huw.symm⟩]
  let f : V → ZMod 2 := fun x ↦ if x ∈ T then 1 else 0
  rw [isProdCordial_iff_counts]
  refine ⟨f, isFriendly_indicator_support G hTsub (by rw [hTcard]; omega), ?_⟩
  have hfilt : G.edgeFinset.filter (fun e ↦
      Sym2.lift ⟨(· * ·), mul_comm⟩ (e.map f) = 1) = {s(u, v), s(u, w)} := by
    ext e; induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨he, hmul⟩; have hxy : G.Adj x y := G.mem_edgeFinset.mp he
        have hxT : x ∈ T := by by_contra hx; simp [f, hx] at hmul
        have hyT : y ∈ T := by by_contra hy; simp [f, hy] at hmul
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hxT hyT
        rcases hxT with rfl | rfl | rfl <;> rcases hyT with rfl | rfl | rfl <;>
          first | exact absurd rfl hxy.ne | exact absurd hxy hnvw |
            exact absurd hxy.symm hnvw | exact Or.inl rfl | exact Or.inr rfl |
            exact Or.inl Sym2.eq_swap | exact Or.inr Sym2.eq_swap
      · intro hmem; rcases hmem with hmem | hmem <;>
          rcases Sym2.eq_iff.mp hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          first | exact ⟨G.mem_edgeFinset.mpr huv, by simp [f, T]⟩ |
            exact ⟨G.mem_edgeFinset.mpr huv.symm, by simp [f, T]⟩ |
            exact ⟨G.mem_edgeFinset.mpr huw, by simp [f, T]⟩ |
            exact ⟨G.mem_edgeFinset.mpr huw.symm, by simp [f, T]⟩
  have hne_e := sym2_pair_ne_of_ne_right huv.ne hvw
  dsimp only; rw [hfilt, Finset.card_pair hne_e, h4]; decide

private lemma iso_k3DisjointEdge_of_triangle_support_five [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h4 : #G.edgeFinset = 4) (hm : #(supportFinset G) = 5)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) :
    Nonempty (G.induce G.support ≃g k3DisjointEdge) := by
  classical
  obtain ⟨hsub, hcard3⟩ := triangle_edges_card G hab hbc hac
  obtain ⟨e4, he4_mem, _, hed⟩ := exists_extra_edge_of_subset hsub (by rw [hcard3, h4])
  induction e4 using Sym2.inductionOn with
  | _ d e =>
    have hde : G.Adj d e := G.mem_edgeFinset.mp he4_mem
    have hdisj : d ∉ ({a, b, c} : Finset V) ∧ e ∉ ({a, b, c} : Finset V) := by
      have sub4 : ∀ u : V, (∀ s ∈ G.edgeFinset, ∀ z ∈ s, z ∈ ({a, b, c, u} : Finset V)) →
          #(supportFinset G) ≤ 4 := fun u hu ↦
        (Finset.card_le_card fun z hz ↦ by
          obtain ⟨s, hs, hzs⟩ := (mem_supportFinset_iff_exists_mem_edgeFinset G).mp hz
          exact hu s hs z hzs).trans (card_finset_le_four a b c u)
      by_contra hnot; rw [not_and_or, not_not, not_not] at hnot
      have hle4 : #(supportFinset G) ≤ 4 := by
        rcases hnot with hd | he <;>
          [refine sub4 e fun s hs z hzs ↦ ?_; refine sub4 d fun s hs z hzs ↦ ?_] <;>
          (rw [hed] at hs; simp only [Finset.mem_insert, Finset.mem_singleton] at *;
           rcases hs with rfl | rfl | rfl | rfl <;>
             rcases Sym2.mem_iff.mp hzs with rfl | rfl <;> tauto)
      omega
    have hdn : d ≠ a ∧ d ≠ b ∧ d ≠ c := by
      simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using hdisj.1
    have hen : e ≠ a ∧ e ≠ b ∧ e ≠ c := by
      simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using hdisj.2
    have hmem : ∀ v : G.support, v.1 = a ∨ v.1 = b ∨ v.1 = c ∨ v.1 = d ∨ v.1 = e := by
      intro v; have hv := (mem_supportFinset G).mpr v.2
      rw [mem_supportFinset_iff_exists_mem_edgeFinset, hed] at hv
      rcases hv with ⟨s, hs, hvs⟩; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> rcases Sym2.mem_iff.mp hvs with rfl | rfl <;> tauto
    let f : Fin 5 → G.support := vec5
      ⟨a, mem_support_of_mem_edgeFinset G (G.mem_edgeFinset.mpr hab) (Sym2.mem_mk_left _ _)⟩
      ⟨b, mem_support_of_mem_edgeFinset G (G.mem_edgeFinset.mpr hab) (Sym2.mem_mk_right _ _)⟩
      ⟨c, mem_support_of_mem_edgeFinset G (G.mem_edgeFinset.mpr hbc) (Sym2.mem_mk_right _ _)⟩
      ⟨d, mem_support_of_mem_edgeFinset G he4_mem (Sym2.mem_mk_left _ _)⟩
      ⟨e, mem_support_of_mem_edgeFinset G he4_mem (Sym2.mem_mk_right _ _)⟩
    let inv : G.support → Fin 5 := fun v ↦
      if v.1 = a then 0 else if v.1 = b then 1 else if v.1 = c then 2 else
        if v.1 = d then 3 else 4
    refine ⟨relIsoOfFin f inv ?_ ?_ ?_⟩
    · intro i; fin_cases i <;>
        simp [f, vec5, inv, hab.ne, hbc.ne, hac.ne, hde.ne, hdn, hen, Ne.symm]
    · intro v; rcases hmem v with hv | hv | hv | hv | hv <;> apply Subtype.ext <;>
        simp [f, vec5, inv, hv, hab.ne, hbc.ne, hac.ne, hde.ne, hdn, hen, Ne.symm]
    · intro i j
      have hadj : ∀ u v : V, G.Adj u v ↔ s(u, v) = s(d, e) ∨ s(u, v) = s(a, b) ∨
          s(u, v) = s(b, c) ∨ s(u, v) = s(a, c) := by
        intro u v; rw [← G.mem_edgeSet, ← G.mem_edgeFinset, hed]; simp
      fin_cases i <;> fin_cases j <;>
        dsimp only [f, vec5] <;> rw [hadj, k3DisjointEdge_adj_iff] <;>
        simp only [Sym2.eq_iff] <;> simp [hab.ne, hbc.ne, hac.ne, hde.ne, hdn, hen, Ne.symm]

private lemma isProdCordial_of_card_four_support_eight [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h4 : #G.edgeFinset = 4) (hm : #(supportFinset G) = 8) :
    IsProdCordial G := by
  classical
  have hdeg_one := degree_eq_one_of_card_supportFinset_eq_two_mul_edges G (by omega)
  obtain ⟨e1, he1⟩ := Finset.card_pos.mp (by rw [h4]; omega : 0 < #G.edgeFinset)
  obtain ⟨e2, he2'⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem he1, h4]; omega : 0 < #(G.edgeFinset.erase e1))
  have he2 : e2 ∈ G.edgeFinset := (Finset.mem_erase.mp he2').2
  have hne12 : e2 ≠ e1 := (Finset.mem_erase.mp he2').1
  induction e1 using Sym2.inductionOn with
  | _ a b => induction e2 using Sym2.inductionOn with
    | _ c d =>
      have hab : G.Adj a b := G.mem_edgeFinset.mp he1
      have hcd : G.Adj c d := G.mem_edgeFinset.mp he2
      have hdeg_unique : ∀ x y z : V, G.Adj x y → G.Adj x z → y = z := by
        intro x y z hxy hxz
        have h1 := hdeg_one x ((mem_supportFinset G).mpr ⟨y, hxy⟩)
        rw [SimpleGraph.degree, Finset.card_eq_one] at h1; obtain ⟨w, hw⟩ := h1
        exact (by simpa [hw] using (G.mem_neighborFinset x y).mpr hxy : y = w).trans
          (by simpa [hw] using (G.mem_neighborFinset x z).mpr hxz : z = w).symm
      have hac : a ≠ c := fun h ↦ hne12 (by subst h; rw [hdeg_unique a b d hab hcd])
      have had : a ≠ d := fun h ↦
        hne12 (by subst h; rw [hdeg_unique a b c hab hcd.symm]; exact Sym2.eq_swap)
      have hbc : b ≠ c := fun h ↦
        hne12 (by subst h; rw [hdeg_unique b a d hab.symm hcd]; exact Sym2.eq_swap)
      have hbd : b ≠ d := fun h ↦ hne12 (by subst h; rw [hdeg_unique b a c hab.symm hcd.symm])
      let T : Finset V := {a, b, c, d}
      have hTcard : #T = 4 := card_finset_four hab.ne hac had hbc hbd hcd.ne
      have hTsub : T ⊆ supportFinset G := by
        intro x hx; rw [mem_supportFinset]
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;>
          [exact ⟨b, hab⟩; exact ⟨a, hab.symm⟩; exact ⟨d, hcd⟩; exact ⟨c, hcd.symm⟩]
      let f : V → ZMod 2 := fun x ↦ if x ∈ T then 1 else 0
      rw [isProdCordial_iff_counts]
      refine ⟨f, isFriendly_indicator_support G hTsub (by rw [hm, hTcard]; omega), ?_⟩
      have hfilt : G.edgeFinset.filter (fun e ↦
          Sym2.lift ⟨(· * ·), mul_comm⟩ (e.map f) = 1) = {s(a, b), s(c, d)} := by
        ext e; induction e using Sym2.inductionOn with
        | _ x y =>
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨he, hmul⟩; have hxy : G.Adj x y := G.mem_edgeFinset.mp he
            have hxT : x ∈ T := by by_contra hx; simp [f, hx] at hmul
            have hyT : y ∈ T := by by_contra hy; simp [f, hy] at hmul
            simp only [T, Finset.mem_insert, Finset.mem_singleton] at hxT hyT
            rcases hxT with rfl | rfl | rfl | rfl
            · rw [← hdeg_unique x b y hab hxy]; exact Or.inl rfl
            · rw [← hdeg_unique x a y hab.symm hxy]; exact Or.inl Sym2.eq_swap
            · rw [← hdeg_unique x d y hcd hxy]; exact Or.inr rfl
            · rw [← hdeg_unique x c y hcd.symm hxy]; exact Or.inr Sym2.eq_swap
          · intro hmem; rcases hmem with hmem | hmem <;>
              rcases Sym2.eq_iff.mp hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              first | exact ⟨he1, by simp [f, T]⟩ |
                exact ⟨by rwa [Sym2.eq_swap], by simp [f, T]⟩ |
                exact ⟨he2, by simp [f, T]⟩
      dsimp only; rw [hfilt, Finset.card_pair hne12.symm, h4]; decide

/-- Section 3.2.1 (`main.tex:180`, repaired with Erratum 1): a finite simple graph with `4` edges
is `(ZMod 2, ×)`-cordial if and only if its non-isolated support is isomorphic to none of
`cycleGraph 4`, `SimpleGraph.pawGraph`, or `k3DisjointEdge`. -/
theorem isProdCordial_of_card_edgeFinset_eq_four_iff [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : #G.edgeFinset = 4) :
    IsProdCordial G ↔
      ¬ Nonempty (G.induce G.support ≃g SimpleGraph.cycleGraph 4) ∧
      ¬ Nonempty (G.induce G.support ≃g SimpleGraph.pawGraph) ∧
      ¬ Nonempty (G.induce G.support ≃g k3DisjointEdge) := by
  classical
  constructor
  · intro hp
    have hp' := (induce_support_isProdCordial_iff G).mpr hp
    exact ⟨fun ⟨φ⟩ ↦ not_isProdCordial_cycleGraph_four ((iso_isProdCordial_iff φ).mp hp'),
      fun ⟨φ⟩ ↦ not_isProdCordial_pawGraph ((iso_isProdCordial_iff φ).mp hp'),
      fun ⟨φ⟩ ↦ not_isProdCordial_k3DisjointEdge ((iso_isProdCordial_iff φ).mp hp')⟩
  · rintro ⟨hnC4, hnPaw, hnK3K2⟩
    have hm_le : #(supportFinset G) ≤ 8 := (card_supportFinset_le_two_mul_edges G).trans (by omega)
    have hm_ge : 4 ≤ #(supportFinset G) := by
      by_contra hlt; have hsum := two_mul_edges_le_supportFinset_mul_pred G
      have : #(supportFinset G) ≤ 3 := by omega
      interval_cases hm_v : #(supportFinset G) <;> simp_all
    have hntri_of_ge6 : 6 ≤ #(supportFinset G) →
        ¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c := by
      rintro hge ⟨a, b, c, hab, hbc, hac⟩
      have := card_supportFinset_le_five_of_triangle_of_card_four G h hab hbc hac; omega
    rcases (by omega : #(supportFinset G) = 4 ∨ #(supportFinset G) = 5 ∨
        #(supportFinset G) = 6 ∨ #(supportFinset G) = 7 ∨ #(supportFinset G) = 8) with
      h4 | h5 | h6 | h7 | h8
    · rcases isProdCordial_of_card_four_support_four G h h4 with hc4 | hpaw
      · exact absurd hc4 hnC4
      · exact absurd hpaw hnPaw
    · by_cases htri : ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c
      · rcases htri with ⟨a, b, c, hab, hbc, hac⟩
        exact absurd (iso_k3DisjointEdge_of_triangle_support_five G h h5 hab hbc hac) hnK3K2
      · exact isProdCordial_of_card_four_triangle_free_mid G h (Or.inl h5) htri
    · exact isProdCordial_of_card_four_triangle_free_mid G h (Or.inr (Or.inl h6))
        (hntri_of_ge6 (by omega))
    · exact isProdCordial_of_card_four_triangle_free_mid G h (Or.inr (Or.inr h7))
        (hntri_of_ge6 (by omega))
    · exact isProdCordial_of_card_four_support_eight G h h8

/-- Section 3.2.1 (`main.tex:180`, connected case): when `(G.induce G.support).Connected` and
`#G.edgeFinset = 4`, `G` is `(ZMod 2, ×)`-cordial if and only if `G.induce G.support` is not
isomorphic to `cycleGraph 4` or `SimpleGraph.pawGraph`. -/
theorem isProdCordial_of_card_edgeFinset_eq_four_of_connected [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : #G.edgeFinset = 4) (hconn : (G.induce G.support).Connected) :
    IsProdCordial G ↔
      ¬ Nonempty (G.induce G.support ≃g SimpleGraph.cycleGraph 4) ∧
      ¬ Nonempty (G.induce G.support ≃g SimpleGraph.pawGraph) := by
  rw [isProdCordial_of_card_edgeFinset_eq_four_iff G h]
  refine ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, fun ⟨φ⟩ ↦ ?_⟩⟩
  obtain ⟨w⟩ : k3DisjointEdge.Reachable 0 3 := by
    simpa using (hconn.preconnected (φ.symm 0) (φ.symm 3)).map φ.toHom
  have hinv : ∀ {x y : Fin 5} (p : k3DisjointEdge.Walk x y),
      (x = 0 ∨ x = 1 ∨ x = 2) → (y = 0 ∨ y = 1 ∨ y = 2) := by
    intro x y p hx; induction p with
    | nil => exact hx
    | @cons x y z hxy _ ih =>
      apply ih; have : k3DisjointEdge.Adj x y := hxy
      rcases hx with rfl | rfl | rfl <;> fin_cases y <;> revert this <;> decide
  rcases hinv w (Or.inl rfl) with h3 | h3 | h3 <;> revert h3 <;> decide

end Section321

end Papers.arxiv_2408_13853
