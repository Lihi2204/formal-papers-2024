module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: LeRoy B. Beasley, "Graph Cordiality --
   Extremes and Preservers", arXiv:2408.13853, https://arxiv.org/abs/2408.13853. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_13853/README.md.
-/

public import Papers.arxiv_2408_13853.LinearDefs
public import Papers.arxiv_2408_13853.SmallGraphs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Linear Preservers of Cordial and $(2,3)$-Orientable Graphs

Formalizes the $n = 4$ complementary-edge switch counterexample (`octahedronSwitch`), the
characterization of bijective $2$-star preservers for $n \neq 4$, and $2$-star preservation for
bijective strong preservers of $(ZMod\ 2, +)$-cordial, $(ZMod\ 2, \times)$-cordial, and
$(2,3)$-orientable graphs from Section 4 of *Graph Cordiality -- Extremes and Preservers*
(`arXiv:2408.13853`) under standard Lean axioms.

## Main declarations

- Counterexample at $n = 4$: `octahedronComplPair`, `octahedronSwitch`,
  `octahedronSwitch_involutive`, `bijective_octahedronSwitch`, `card_edgeFinset_octahedronSwitch`,
  `isTwoStar_octahedronSwitch`, `stronglyPreserves_addCordialSet_octahedronSwitch`,
  `stronglyPreserves_prodCordialSet_octahedronSwitch`, `not_isVertexPermutation_octahedronSwitch`
- Bijective $2$-star preservers for $n \neq 4$:
  `isVertexPermutation_of_bijective_twoStar`,
  `isVertexPermutation_of_bijective_twoStar_le_three`,
  `isVertexPermutation_of_bijective_twoStar_of_ne_four`
- $2$-star preservation for bijective strong preservers:
  `isTwoStar_apply_of_bijective_addCordialSet`,
  `isTwoStar_apply_of_bijective_prodCordialSet`,
  `isTwoStar_apply_of_bijective_twoThreeOrientableSet`
-/

public section

namespace Papers.arxiv_2408_13853

open Finset Function SimpleGraph

/-! ### 1. The `Fin 4` Complementary-Edge Switch (`octahedronSwitch`) -/

section OctahedronSwitch

/-- Maps unordered distinct pairs `{u, v}` in `Fin 4` to the complementary ordered pair `(a, b)`
with `{u, v, a, b} = Finset.univ`, and diagonal pairs `(u, u)` to `(u, u)`. -/
@[expose] def octahedronComplPair (u v : Fin 4) : Fin 4 × Fin 4 :=
  match u.1, v.1 with
  | 0, 1 | 1, 0 => (2, 3)
  | 0, 2 | 2, 0 => (1, 3)
  | 0, 3 | 3, 0 => (1, 2)
  | 1, 2 | 2, 1 => (0, 3)
  | 1, 3 | 3, 1 => (0, 2)
  | 2, 3 | 3, 2 => (0, 1)
  | _, _ => (u, u)

private lemma octahedronComplPair_symm (u v : Fin 4) :
    octahedronComplPair u v = octahedronComplPair v u := by
  fin_cases u <;> fin_cases v <;> rfl

private lemma octahedronComplPair_diag (u : Fin 4) :
    octahedronComplPair u u = (u, u) := by
  fin_cases u <;> rfl

private lemma octahedronComplPair_ne_of_ne {u v : Fin 4} (h : u ≠ v) :
    (octahedronComplPair u v).1 ≠ (octahedronComplPair u v).2 := by
  fin_cases u <;> fin_cases v <;> first | exact absurd rfl h | decide

/-- The Boolean linear operator on `SimpleGraph (Fin 4)` sending each edge `{u, v}` to its
complementary edge `Finset.univ \ {u, v}` (fixing `2K₂` and `P₃` up to isomorphism while swapping
`K₃ ⊔ K₁` and `K₁,₃`). -/
@[expose] def octahedronSwitch : LinearOp (Fin 4) where
  toFun G :=
    { Adj := fun u v ↦ G.Adj (octahedronComplPair u v).1 (octahedronComplPair u v).2
      symm := ⟨fun u v huv ↦ by rwa [octahedronComplPair_symm v u]⟩
      loopless := ⟨fun u hu ↦ by
        rw [octahedronComplPair_diag] at hu; exact G.loopless.irrefl u hu⟩ }
  map_sup' G H := by ext u v; rfl
  map_bot' := by ext u v; rfl

/-- Adjacency characterization of `octahedronSwitch G`. -/
@[simp] theorem octahedronSwitch_adj (G : SimpleGraph (Fin 4)) (u v : Fin 4) :
    (octahedronSwitch G).Adj u v ↔
      G.Adj (octahedronComplPair u v).1 (octahedronComplPair u v).2 := by rfl

/-- Decidable adjacency for `octahedronSwitch G` when `G.Adj` is decidable. -/
instance instDecidableRelOctahedronSwitchAdj (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj] :
    DecidableRel (octahedronSwitch G).Adj :=
  fun u v ↦ decidable_of_iff' _ (octahedronSwitch_adj G u v)

/-- `octahedronSwitch` is an involution on `SimpleGraph (Fin 4)`. -/
theorem octahedronSwitch_involutive : Involutive octahedronSwitch := by
  intro G
  ext u v
  simp only [octahedronSwitch_adj]
  fin_cases u <;> fin_cases v <;> dsimp [octahedronComplPair] <;>
    first | rfl | exact G.adj_comm _ _

/-- `octahedronSwitch` is bijective on `SimpleGraph (Fin 4)`. -/
theorem bijective_octahedronSwitch : Bijective octahedronSwitch :=
  octahedronSwitch_involutive.bijective

/-- `octahedronSwitch` preserves `#G.edgeFinset` on `Fin 4`. -/
theorem card_edgeFinset_octahedronSwitch (G : SimpleGraph (Fin 4))
    [DecidableRel G.Adj] [DecidableRel (octahedronSwitch G).Adj] :
    #(octahedronSwitch G).edgeFinset = #G.edgeFinset :=
  LinearOp.card_edgeFinset_apply_of_bijective bijective_octahedronSwitch G

private lemma octahedronSwitch_compl (G : SimpleGraph (Fin 4)) :
    (octahedronSwitch G)ᶜ = octahedronSwitch Gᶜ := by
  ext u v
  by_cases huv : u = v
  · subst huv; simp
  · have hne := octahedronComplPair_ne_of_ne huv
    simp [SimpleGraph.compl_adj, huv, hne]

private lemma fourth_fin4 {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ d : Fin 4, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧
      ∀ x y : Fin 4,
        (octahedronSwitch (SimpleGraph.fromEdgeSet {s(a, b), s(a, c)})).Adj x y ↔
          (SimpleGraph.fromEdgeSet {s(d, c), s(d, b)}).Adj x y := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc | decide

/-- `octahedronSwitch` maps every `2`-star on `Fin 4` to a `2`-star. -/
theorem isTwoStar_octahedronSwitch (G : SimpleGraph (Fin 4)) :
    IsTwoStar G → IsTwoStar (octahedronSwitch G) := by
  rw [isTwoStar_def, isTwoStar_def]
  rintro ⟨a, b, c, hab, hac, hbc, rfl⟩
  obtain ⟨d, _, hdb, hdc, hadj⟩ := fourth_fin4 hab hac hbc
  exact ⟨d, c, b, hdc, hdb, hbc.symm, SimpleGraph.ext (funext fun x ↦ funext fun y ↦
    propext (hadj x y))⟩

private lemma sym2_diag_ne_of_ne {α : Type*} (z : α) {u v : α} (huv : u ≠ v) :
    s(z, z) ≠ s(u, v) := by
  intro h
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact huv rfl

private lemma iso_octahedronSwitch_of_card_le_two (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj]
    (h : #G.edgeFinset ≤ 2) : Nonempty (G ≃g octahedronSwitch G) := by
  have mk_iso : ∀ σ : Equiv.Perm (Fin 4),
      (∀ x y : Fin 4, (octahedronSwitch G).Adj (σ x) (σ y) ↔ G.Adj x y) →
      Nonempty (G ≃g octahedronSwitch G) := fun σ hσ ↦
    ⟨{ toEquiv := σ, map_rel_iff' := hσ _ _ }⟩
  rcases (by omega : #G.edgeFinset = 0 ∨ #G.edgeFinset = 1 ∨ #G.edgeFinset = 2) with h0 | h1 | h2
  · rw [SimpleGraph.edgeFinset_eq_empty.mp (Finset.card_eq_zero.mp h0), map_bot]
    exact ⟨SimpleGraph.Iso.refl⟩
  · obtain ⟨e, he⟩ := Finset.card_eq_one.mp h1
    induction e using Sym2.inductionOn with
    | _ u v =>
      have huv : u ≠ v := G.ne_of_adj (G.mem_edgeFinset.mp (he ▸ Finset.mem_singleton_self _))
      have hadj : ∀ x y : Fin 4, G.Adj x y ↔ s(x, y) = s(u, v) := fun x y ↦ by
        rw [← G.mem_edgeSet, ← G.mem_edgeFinset, he, Finset.mem_singleton]
      obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin 4), ∀ x y : Fin 4,
          s((octahedronComplPair (σ x) (σ y)).1, (octahedronComplPair (σ x) (σ y)).2) = s(u, v) ∧
            σ x ≠ σ y ↔ s(x, y) = s(u, v) := by
        fin_cases u <;> fin_cases v <;> first | exact absurd rfl huv | decide
      refine mk_iso σ fun x y ↦ ?_
      rw [octahedronSwitch_adj, hadj, hadj]
      by_cases hxy : x = y
      · subst hxy
        simp [octahedronComplPair_diag, sym2_diag_ne_of_ne (σ x) huv, sym2_diag_ne_of_ne x huv]
      · exact (and_iff_left (σ.injective.ne hxy)).symm.trans (hσ x y)
  · obtain ⟨e₁, e₂, hne, he⟩ := Finset.card_eq_two.mp h2
    induction e₁ using Sym2.inductionOn with
    | _ a b => induction e₂ using Sym2.inductionOn with
      | _ c d =>
        have hab : a ≠ b := G.ne_of_adj (G.mem_edgeFinset.mp (he ▸ Finset.mem_insert_self _ _))
        have hcd : c ≠ d := G.ne_of_adj
          (G.mem_edgeFinset.mp (he ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        have hadj : ∀ x y : Fin 4, G.Adj x y ↔ s(x, y) = s(a, b) ∨ s(x, y) = s(c, d) :=
          fun x y ↦ by rw [← G.mem_edgeSet, ← G.mem_edgeFinset, he]; simp
        obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin 4), ∀ x y : Fin 4,
            (σ x ≠ σ y ∧
              (s((octahedronComplPair (σ x) (σ y)).1, (octahedronComplPair (σ x) (σ y)).2) =
                s(a, b) ∨
               s((octahedronComplPair (σ x) (σ y)).1, (octahedronComplPair (σ x) (σ y)).2) =
                s(c, d))) ↔
              (s(x, y) = s(a, b) ∨ s(x, y) = s(c, d)) := by
          fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
            first | exact absurd rfl hab | exact absurd rfl hcd | exact absurd rfl hne | decide
        refine mk_iso σ fun x y ↦ ?_
        rw [octahedronSwitch_adj, hadj, hadj]
        by_cases hxy : x = y
        · subst hxy
          simp [octahedronComplPair_diag, sym2_diag_ne_of_ne (σ x) hab,
            sym2_diag_ne_of_ne (σ x) hcd, sym2_diag_ne_of_ne x hab, sym2_diag_ne_of_ne x hcd]
        · exact (and_iff_right (σ.injective.ne hxy)).symm.trans (hσ x y)

private lemma iso_octahedronSwitch_of_card_ne_three (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj]
    (h : #G.edgeFinset ≠ 3) : Nonempty (G ≃g octahedronSwitch G) := by
  classical
  by_cases hle : #G.edgeFinset ≤ 2
  · exact iso_octahedronSwitch_of_card_le_two G hle
  · have hsum : #G.edgeFinset + #Gᶜ.edgeFinset = 6 := by
      have hunion : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph (Fin 4)).edgeFinset := by
        ext e; induction e using Sym2.inductionOn with
        | _ x y =>
          simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
            SimpleGraph.top_adj, SimpleGraph.compl_adj]
          by_cases hxy : x = y
          · subst hxy; simp
          · simp [hxy, em (G.Adj x y)]
      have hdisj : Disjoint G.edgeFinset Gᶜ.edgeFinset := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
        induction e using Sym2.inductionOn with
        | _ x y => exact (SimpleGraph.mem_edgeFinset.mp h2).2 (SimpleGraph.mem_edgeFinset.mp h1)
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
      decide
    obtain ⟨φ⟩ := iso_octahedronSwitch_of_card_le_two Gᶜ (by omega)
    rw [← octahedronSwitch_compl] at φ
    refine ⟨{ toEquiv := φ.toEquiv, map_rel_iff' := fun {x y} ↦ ?_ }⟩
    by_cases hxy : x = y
    · subst hxy; simp
    · have hφ := φ.map_rel_iff' (a := x) (b := y)
      simpa [SimpleGraph.compl_adj, φ.toEquiv.injective.eq_iff, hxy, not_iff_not] using hφ

/-- `octahedronSwitch` strongly preserves `(ZMod 2, +)`-cordiality on `Fin 4`. -/
theorem stronglyPreserves_addCordialSet_octahedronSwitch :
    StronglyPreserves octahedronSwitch (addCordialSet (Fin 4)) := by
  classical
  rw [stronglyPreserves_iff]
  intro G
  rw [mem_addCordialSet, mem_addCordialSet]
  by_cases h3 : #G.edgeFinset = 3
  · have h3' : #(octahedronSwitch G).edgeFinset = 3 := by
      rw [card_edgeFinset_octahedronSwitch, h3]
    exact iff_of_true (isAddCordial_of_card_edgeFinset_eq_three _ h3')
      (isAddCordial_of_card_edgeFinset_eq_three _ h3)
  · obtain ⟨φ⟩ := iso_octahedronSwitch_of_card_ne_three G h3
    exact (iso_isAddCordial_iff φ).symm

/-- `octahedronSwitch` strongly preserves `(ZMod 2, ×)`-cordiality on `Fin 4`. -/
theorem stronglyPreserves_prodCordialSet_octahedronSwitch :
    StronglyPreserves octahedronSwitch (prodCordialSet (Fin 4)) := by
  classical
  rw [stronglyPreserves_iff]
  intro G
  rw [mem_prodCordialSet, mem_prodCordialSet]
  by_cases h3 : #G.edgeFinset = 3
  · have h3' : #(octahedronSwitch G).edgeFinset = 3 := by
      rw [card_edgeFinset_octahedronSwitch, h3]
    exact iff_of_true (isProdCordial_of_card_edgeFinset_le_three _ h3'.le)
      (isProdCordial_of_card_edgeFinset_le_three _ h3.le)
  · obtain ⟨φ⟩ := iso_octahedronSwitch_of_card_ne_three G h3
    exact (iso_isProdCordial_iff φ).symm

/-- `octahedronSwitch` is not a vertex permutation on `Fin 4` (it maps `starGraph 3` with universal
apex `3` to the triangle on `{0, 1, 2}` plus isolated vertex `3`). -/
theorem not_isVertexPermutation_octahedronSwitch :
    ¬ IsVertexPermutation octahedronSwitch := by
  rw [isVertexPermutation_def]
  rintro ⟨σ, hσ⟩
  have hstar := hσ (SimpleGraph.starGraph (3 : Fin 4))
  have hadj : ∀ v : Fin 4, v ≠ σ 3 →
      (octahedronSwitch (SimpleGraph.starGraph (3 : Fin 4))).Adj (σ 3) v := by
    intro v hv
    rw [hstar, Equiv.simpleGraph_apply, SimpleGraph.comap_adj, σ.symm_apply_apply]
    have hne : σ.symm v ≠ 3 := fun h ↦ hv (by rw [← h, σ.apply_symm_apply])
    have hst : ∀ z : Fin 4, z ≠ 3 → (SimpleGraph.starGraph (3 : Fin 4)).Adj 3 z := by decide
    exact hst _ hne
  have hno : ∀ w : Fin 4, ∃ v : Fin 4, v ≠ w ∧
      ¬ (octahedronSwitch (SimpleGraph.starGraph (3 : Fin 4))).Adj w v := by decide
  obtain ⟨v, hvw, hnadj⟩ := hno (σ 3)
  exact hnadj (hadj v hvw)

end OctahedronSwitch

/-! ### 2. Bijective $2$-Star Preservers for $n \neq 4$ -/

section Verper

variable {V : Type*}

private lemma edgeSet_fromEdgeSet_of_not_diag {S : Set (Sym2 V)}
    (hS : ∀ e ∈ S, e ∉ Sym2.diagSet) :
    (SimpleGraph.fromEdgeSet S).edgeSet = S := by
  rw [SimpleGraph.edgeSet_fromEdgeSet]
  ext e
  simp only [Set.mem_sdiff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hS e h⟩⟩

private lemma fromEdgeSet_singleton_inj {e₁ e₂ : Sym2 V}
    (he₁ : e₁ ∈ (⊤ : SimpleGraph V).edgeSet) (he₂ : e₂ ∈ (⊤ : SimpleGraph V).edgeSet)
    (heq : SimpleGraph.fromEdgeSet {e₁} = SimpleGraph.fromEdgeSet {e₂}) : e₁ = e₂ := by
  have h1 := edgeSet_fromEdgeSet_of_not_diag (S := {e₁}) fun x hx ↦ by
    rw [Set.mem_singleton_iff.mp hx]; exact (⊤ : SimpleGraph V).not_isDiag_of_mem_edgeSet he₁
  have h2 := edgeSet_fromEdgeSet_of_not_diag (S := {e₂}) fun x hx ↦ by
    rw [Set.mem_singleton_iff.mp hx]; exact (⊤ : SimpleGraph V).not_isDiag_of_mem_edgeSet he₂
  have hset : ({e₁} : Set (Sym2 V)) = {e₂} := by rw [← h1, heq, h2]
  exact Set.singleton_eq_singleton_iff.mp hset

private lemma sym2_eq_of_two_mem {x y : V} (hxy : x ≠ y) {e : Sym2 V}
    (hx : x ∈ e) (hy : y ∈ e) : e = s(x, y) := by
  induction e using Sym2.inductionOn with
  | _ p q =>
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl
    · exact absurd rfl hxy
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hxy

private lemma isTwoStar_sup_singleton_iff {e₁ e₂ : Sym2 V}
    (he₁ : e₁ ∈ (⊤ : SimpleGraph V).edgeSet) (he₂ : e₂ ∈ (⊤ : SimpleGraph V).edgeSet) :
    IsTwoStar (SimpleGraph.fromEdgeSet {e₁} ⊔ SimpleGraph.fromEdgeSet {e₂}) ↔
      e₁ ≠ e₂ ∧ ∃ v : V, v ∈ e₁ ∧ v ∈ e₂ := by
  rw [← SimpleGraph.fromEdgeSet_union, Set.singleton_union, isTwoStar_def]
  have hd₁ : e₁ ∉ Sym2.diagSet := (⊤ : SimpleGraph V).not_isDiag_of_mem_edgeSet he₁
  have hd₂ : e₂ ∉ Sym2.diagSet := (⊤ : SimpleGraph V).not_isDiag_of_mem_edgeSet he₂
  constructor
  · rintro ⟨a, b, c, hab, hac, hbc, heq⟩
    have hset : ({e₁, e₂} : Set (Sym2 V)) = {s(a, b), s(a, c)} := by
      have hL := edgeSet_fromEdgeSet_of_not_diag (S := {e₁, e₂}) fun x hx ↦ by
        rcases hx with rfl | rfl <;> assumption
      have hR := edgeSet_fromEdgeSet_of_not_diag (S := {s(a, b), s(a, c)}) fun x hx ↦ by
        rcases hx with rfl | rfl <;>
          exact (⊤ : SimpleGraph V).not_isDiag_of_mem_edgeSet ‹_›
      rw [← hL, heq, hR]
    have hne_rhs : s(a, b) ≠ s(a, c) := fun hq ↦ by
      rcases Sym2.eq_iff.mp hq with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hbc h; exact hac h]
    have he12 : e₁ ≠ e₂ := by
      rintro rfl
      rw [Set.pair_eq_singleton] at hset
      have hb : s(a, b) = e₁ := Set.mem_singleton_iff.mp (hset ▸ Or.inl rfl)
      have hc : s(a, c) = e₁ := Set.mem_singleton_iff.mp (hset ▸ Or.inr rfl)
      exact hne_rhs (hb.trans hc.symm)
    refine ⟨he12, a, ?_, ?_⟩
    · rcases (hset ▸ Or.inl rfl : e₁ ∈ ({s(a, b), s(a, c)} : Set (Sym2 V))) with rfl | rfl <;>
        exact Sym2.mem_mk_left _ _
    · rcases (hset ▸ Or.inr rfl : e₂ ∈ ({s(a, b), s(a, c)} : Set (Sym2 V))) with rfl | rfl <;>
        exact Sym2.mem_mk_left _ _
  · rintro ⟨hne, v, hv₁, hv₂⟩
    obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.mp hv₁
    obtain ⟨c, rfl⟩ := Sym2.mem_iff_exists.mp hv₂
    exact ⟨v, b, c, he₁, he₂, fun h ↦ hne (by subst h; rfl), rfl⟩

private lemma exists_invLinearOp_twoStar [Finite V] {T : LinearOp V}
    (hbij : Bijective T) (hstar : ∀ G, IsTwoStar G → IsTwoStar (T G)) :
    ∃ S : LinearOp V, S.comp T = SupBotHom.id _ ∧ T.comp S = SupBotHom.id _ ∧
      ∀ G, IsTwoStar G → IsTwoStar (S G) := by
  have _ : Finite (SimpleGraph V) :=
    Finite.of_injective SimpleGraph.Adj fun _ _ ↦ SimpleGraph.ext
  obtain ⟨d, hd, hidem⟩ := exists_idempotent_iterate (T : SimpleGraph V → SimpleGraph V)
  have hid : (T^[d]) = id := bijective_idempotent_eq_id (hbij.iterate d) hidem
  have hiter_star : ∀ k G, IsTwoStar G → IsTwoStar (linearOpIter T k G) := fun k ↦ by
    induction k with
    | zero => intro G hG; simpa [linearOpIter_apply] using hG
    | succ k ih =>
      intro G hG
      rw [linearOpIter_apply, Function.iterate_succ_apply', ← linearOpIter_apply]
      exact hstar _ (ih G hG)
  have hd' : (d - 1).succ = d := by omega
  refine ⟨linearOpIter T (d - 1), DFunLike.ext _ _ fun G ↦ ?_,
    DFunLike.ext _ _ fun G ↦ ?_, hiter_star (d - 1)⟩
  · rw [SupBotHom.comp_apply, linearOpIter_apply, ← Function.iterate_succ_apply, hd', hid]; rfl
  · rw [SupBotHom.comp_apply, linearOpIter_apply,
      ← Function.iterate_succ_apply' (T : SimpleGraph V → SimpleGraph V) (d - 1) G, hd', hid]; rfl

private lemma mem_of_inter_three_star {x y z t : V} (hyz : y ≠ z) (hyt : y ≠ t) (hzt : z ≠ t)
    {g : Sym2 V} (h1 : ∃ w, w ∈ s(x, y) ∧ w ∈ g) (h2 : ∃ w, w ∈ s(x, z) ∧ w ∈ g)
    (h3 : ∃ w, w ∈ s(x, t) ∧ w ∈ g) : x ∈ g := by
  by_contra hx
  have other : ∀ {u : V}, (∃ w, w ∈ s(x, u) ∧ w ∈ g) → u ∈ g := by
    rintro u ⟨w, hw1, hwg⟩
    rcases Sym2.mem_iff.mp hw1 with rfl | rfl <;> [exact absurd hwg hx; exact hwg]
  have hy := other h1; have hz := other h2; have ht := other h3
  induction g using Sym2.inductionOn with
  | _ p q =>
    rcases Sym2.mem_iff.mp hy with rfl | rfl <;>
      rcases Sym2.mem_iff.mp hz with rfl | rfl <;>
      rcases Sym2.mem_iff.mp ht with rfl | rfl <;>
      first | exact hyz rfl | exact hyt rfl | exact hzt rfl

private lemma exists_star_center_of_ge_five [Fintype V] (hn : 5 ≤ Fintype.card V)
    (T : LinearOp V) (hbij : Bijective T) (hstar : ∀ G, IsTwoStar G → IsTwoStar (T G)) (v : V) :
    ∃ x : V, ∀ u : V, u ≠ v → ∃ y : V, y ≠ x ∧
      T (SimpleGraph.fromEdgeSet {s(v, u)}) = SimpleGraph.fromEdgeSet {s(x, y)} := by
  classical
  have edge_img : ∀ u : V, u ≠ v →
      ∃ e ∈ (⊤ : SimpleGraph V).edgeSet,
        T (SimpleGraph.fromEdgeSet {s(v, u)}) = SimpleGraph.fromEdgeSet {e} := fun u huv ↦
    (isEdgeGraph_def _).mp (LinearOp.isEdgeGraph_apply_of_bijective hbij
      ((isEdgeGraph_def _).mpr ⟨s(v, u), huv.symm, rfl⟩))
  let φ : {u : V // u ≠ v} → Sym2 V := fun u ↦ (edge_img u.1 u.2).choose
  have hφ_top : ∀ u, φ u ∈ (⊤ : SimpleGraph V).edgeSet :=
    fun u ↦ (edge_img u.1 u.2).choose_spec.1
  have hφ_eq : ∀ u : {u : V // u ≠ v},
      T (SimpleGraph.fromEdgeSet {s(v, u.1)}) = SimpleGraph.fromEdgeSet {φ u} :=
    fun u ↦ (edge_img u.1 u.2).choose_spec.2
  have hφ_inc : ∀ u₁ u₂ : {u : V // u ≠ v}, u₁ ≠ u₂ →
      φ u₁ ≠ φ u₂ ∧ ∃ w : V, w ∈ φ u₁ ∧ w ∈ φ u₂ := fun u₁ u₂ hne ↦ by
    have hvu : s(v, u₁.1) ≠ s(v, u₂.1) := fun hq ↦ by
      rcases Sym2.eq_iff.mp hq with ⟨_, h⟩ | ⟨h, _⟩
      · exact hne (Subtype.ext h)
      · exact u₂.2 h.symm
    have hT2s := hstar _ ((isTwoStar_sup_singleton_iff u₁.2.symm u₂.2.symm).mpr
      ⟨hvu, v, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩)
    rw [map_sup, hφ_eq u₁, hφ_eq u₂] at hT2s
    exact (isTwoStar_sup_singleton_iff (hφ_top u₁) (hφ_top u₂)).mp hT2s
  have hc : 4 ≤ Fintype.card ↑(Finset.univ.erase v) := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]; omega
  let eqv := Fintype.equivFin ↑(Finset.univ.erase v)
  let mkA : Fin 4 → {u : V // u ≠ v} := fun i ↦
    let w := eqv.symm ⟨i.1, by omega⟩
    ⟨w.1, (Finset.mem_erase.mp w.2).1⟩
  have mkA_ne : ∀ {i j : Fin 4}, i ≠ j → mkA i ≠ mkA j := fun {i j} hij h ↦ by
    have hw : eqv.symm ⟨i.1, by omega⟩ = eqv.symm ⟨j.1, by omega⟩ :=
      Subtype.ext (show (mkA i).1 = (mkA j).1 by rw [h])
    exact hij (Fin.ext (Fin.mk.inj (eqv.symm.injective hw)))
  let a₁ := mkA 0; let a₂ := mkA 1; let a₃ := mkA 2; let a₄ := mkA 3
  obtain ⟨f12_ne, x, hx1, hx2⟩ := hφ_inc a₁ a₂ (mkA_ne (by decide))
  obtain ⟨y, hf1⟩ := Sym2.mem_iff_exists.mp hx1
  obtain ⟨z, hf2⟩ := Sym2.mem_iff_exists.mp hx2
  have hyz : y ≠ z := fun h ↦ f12_ne (by rw [hf1, hf2, h])
  have or_yz : ∀ a : {u : V // u ≠ v}, a ≠ a₁ → a ≠ a₂ → x ∈ φ a ∨ φ a = s(y, z) := by
    intro a ha1 ha2
    by_cases hx : x ∈ φ a
    · exact Or.inl hx
    · right
      obtain ⟨_, w₁, hw1a, hw1b⟩ := hφ_inc a₁ a ha1.symm
      obtain ⟨_, w₂, hw2a, hw2b⟩ := hφ_inc a₂ a ha2.symm
      rw [hf1] at hw1a; rw [hf2] at hw2a
      have hy_in : y ∈ φ a := by
        rcases Sym2.mem_iff.mp hw1a with rfl | rfl <;> [exact absurd hw1b hx; exact hw1b]
      have hz_in : z ∈ φ a := by
        rcases Sym2.mem_iff.mp hw2a with rfl | rfl <;> [exact absurd hw2b hx; exact hw2b]
      exact sym2_eq_of_two_mem hyz hy_in hz_in
  have hex3 : ∃ a : {u : V // u ≠ v}, a ≠ a₁ ∧ a ≠ a₂ ∧ x ∈ φ a := by
    rcases or_yz a₃ (mkA_ne (by decide)) (mkA_ne (by decide)) with hx3 | h3yz
    · exact ⟨a₃, mkA_ne (by decide), mkA_ne (by decide), hx3⟩
    · rcases or_yz a₄ (mkA_ne (by decide)) (mkA_ne (by decide)) with hx4 | h4yz
      · exact ⟨a₄, mkA_ne (by decide), mkA_ne (by decide), hx4⟩
      · exact absurd (h3yz.trans h4yz.symm) (hφ_inc a₃ a₄ (mkA_ne (by decide))).1
  rcases hex3 with ⟨a₀, ha01, ha02, hx0⟩
  obtain ⟨t, hf0⟩ := Sym2.mem_iff_exists.mp hx0
  have hyt : y ≠ t := fun h ↦ (hφ_inc a₁ a₀ ha01.symm).1 (by rw [hf1, hf0, h])
  have hzt : z ≠ t := fun h ↦ (hφ_inc a₂ a₀ ha02.symm).1 (by rw [hf2, hf0, h])
  refine ⟨x, fun u huv ↦ ?_⟩
  let au : {u : V // u ≠ v} := ⟨u, huv⟩
  have hxu : x ∈ φ au := by
    by_cases h_eq1 : au = a₁
    · rw [h_eq1, hf1]; exact Sym2.mem_mk_left _ _
    · by_cases h_eq2 : au = a₂
      · rw [h_eq2, hf2]; exact Sym2.mem_mk_left _ _
      · by_cases h_eq0 : au = a₀
        · rw [h_eq0, hf0]; exact Sym2.mem_mk_left _ _
        · exact mem_of_inter_three_star hyz hyt hzt
            (by rw [← hf1]; exact (hφ_inc a₁ au (Ne.symm h_eq1)).2)
            (by rw [← hf2]; exact (hφ_inc a₂ au (Ne.symm h_eq2)).2)
            (by rw [← hf0]; exact (hφ_inc a₀ au (Ne.symm h_eq0)).2)
  obtain ⟨w, hfw⟩ := Sym2.mem_iff_exists.mp hxu
  have hxw : x ≠ w := by have h := hφ_top au; rwa [hfw] at h
  exact ⟨w, hxw.symm, by rw [hφ_eq au, hfw]⟩

private lemma isVertexPermutation_of_edge_map [Finite V] {T : LinearOp V} (σ : Equiv.Perm V)
    (hedge : ∀ u v : V, u ≠ v →
      T (SimpleGraph.fromEdgeSet {s(u, v)}) = SimpleGraph.fromEdgeSet {s(σ u, σ v)}) :
    IsVertexPermutation T := by
  classical
  cases nonempty_fintype V
  rw [isVertexPermutation_def]
  refine ⟨σ, fun G ↦ ?_⟩
  rw [LinearOp.sup_edgeFinset T G, ← vertexPermLinearOp_apply σ G,
    LinearOp.sup_edgeFinset (vertexPermLinearOp σ) G]
  refine Finset.sup_congr rfl fun e he ↦ ?_
  induction e using Sym2.inductionOn with
  | _ u v =>
    rw [hedge u v (G.mem_edgeFinset.mp he).ne, vertexPermLinearOp_apply, Equiv.simpleGraph_apply]
    ext x y
    simp [SimpleGraph.fromEdgeSet_adj, SimpleGraph.comap_adj, Equiv.symm_apply_eq,
      σ.symm.injective.eq_iff]

/-- For `5 ≤ Fintype.card V`, every bijective linear operator on `SimpleGraph V` that maps
`2`-stars to `2`-stars is a vertex permutation. -/
theorem isVertexPermutation_of_bijective_twoStar [Fintype V] (hn : 5 ≤ Fintype.card V)
    (T : LinearOp V) (hbij : Bijective T) (hstar : ∀ G, IsTwoStar G → IsTwoStar (T G)) :
    IsVertexPermutation T := by
  classical
  obtain ⟨S, hST, hTS, hSstar⟩ := exists_invLinearOp_twoStar hbij hstar
  have hSbij : Bijective S := by
    refine ⟨fun G H hGH ↦ ?_, fun G ↦ ⟨T G, DFunLike.congr_fun hST G⟩⟩
    have := congrArg T hGH
    rwa [← SupBotHom.comp_apply, ← SupBotHom.comp_apply, hTS, SupBotHom.id_apply,
      SupBotHom.id_apply] at this
  let σ : V → V := fun v ↦ (exists_star_center_of_ge_five hn T hbij hstar v).choose
  have hσ : ∀ v u : V, u ≠ v →
      ∃ y : V, y ≠ σ v ∧
        T (SimpleGraph.fromEdgeSet {s(v, u)}) = SimpleGraph.fromEdgeSet {s(σ v, y)} :=
    fun v ↦ (exists_star_center_of_ge_five hn T hbij hstar v).choose_spec
  let τ : V → V := fun x ↦ (exists_star_center_of_ge_five hn S hSbij hSstar x).choose
  have hτ : ∀ x y : V, y ≠ x →
      ∃ z : V, z ≠ τ x ∧
        S (SimpleGraph.fromEdgeSet {s(x, y)}) = SimpleGraph.fromEdgeSet {s(τ x, z)} :=
    fun x ↦ (exists_star_center_of_ge_five hn S hSbij hSstar x).choose_spec
  have left_inv_τσ : ∀ v : V, τ (σ v) = v := fun v ↦ by
    have hcard2 : 2 ≤ #(Finset.univ.erase v) := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]; omega
    obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < #(Finset.univ.erase v))
    have hv₁ : u₁ ≠ v := (Finset.mem_erase.mp hu₁).1
    have hv₂ : u₂ ≠ v := (Finset.mem_erase.mp hu₂).1
    obtain ⟨y₁, hy₁, hT1⟩ := hσ v u₁ hv₁
    obtain ⟨y₂, hy₂, hT2⟩ := hσ v u₂ hv₂
    obtain ⟨z₁, hz₁, hS1⟩ := hτ (σ v) y₁ hy₁
    obtain ⟨z₂, hz₂, hS2⟩ := hτ (σ v) y₂ hy₂
    have heq1 : SimpleGraph.fromEdgeSet {s(v, u₁)} = SimpleGraph.fromEdgeSet {s(τ (σ v), z₁)} := by
      rw [← hS1, ← hT1, ← SupBotHom.comp_apply, hST]; rfl
    have heq2 : SimpleGraph.fromEdgeSet {s(v, u₂)} = SimpleGraph.fromEdgeSet {s(τ (σ v), z₂)} := by
      rw [← hS2, ← hT2, ← SupBotHom.comp_apply, hST]; rfl
    have hm1 : τ (σ v) ∈ s(v, u₁) :=
      fromEdgeSet_singleton_inj hv₁.symm hz₁.symm heq1 ▸ Sym2.mem_mk_left _ _
    have hm2 : τ (σ v) ∈ s(v, u₂) :=
      fromEdgeSet_singleton_inj hv₂.symm hz₂.symm heq2 ▸ Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.mp hm1 with h1 | h1 <;> rcases Sym2.mem_iff.mp hm2 with h2 | h2
    · exact h1
    · exact h1
    · exact h2
    · exact absurd (h1.symm.trans h2) hu12
  have hinj_σ : Injective σ := LeftInverse.injective left_inv_τσ
  let eσ : Equiv.Perm V :=
    Equiv.ofBijective σ ((Fintype.bijective_iff_injective_and_card σ).mpr ⟨hinj_σ, rfl⟩)
  refine isVertexPermutation_of_edge_map eσ fun u v huv ↦ ?_
  obtain ⟨y₁, hy₁, h1⟩ := hσ u v huv.symm
  obtain ⟨y₂, hy₂, h2⟩ := hσ v u huv
  rw [Sym2.eq_swap] at h2
  have hs : s(σ u, y₁) = s(σ v, y₂) :=
    fromEdgeSet_singleton_inj hy₁.symm hy₂.symm (h1.symm.trans h2)
  rw [h1, sym2_eq_of_two_mem (hinj_σ.ne huv) (Sym2.mem_mk_left _ _) (hs ▸ Sym2.mem_mk_left _ _)]
  rfl

/-- For `Fintype.card V ≤ 3`, every bijective linear operator on `SimpleGraph V` is a vertex
permutation. -/
theorem isVertexPermutation_of_bijective_twoStar_le_three [Fintype V] (hn : Fintype.card V ≤ 3)
    (T : LinearOp V) (hbij : Bijective T) :
    IsVertexPermutation T := by
  classical
  have edge_img : ∀ {e : Sym2 V}, e ∈ (⊤ : SimpleGraph V).edgeSet →
      ∃ f ∈ (⊤ : SimpleGraph V).edgeSet,
        T (SimpleGraph.fromEdgeSet {e}) = SimpleGraph.fromEdgeSet {f} := fun {e} he ↦
    (isEdgeGraph_def _).mp
      (LinearOp.isEdgeGraph_apply_of_bijective hbij ((isEdgeGraph_def _).mpr ⟨e, he, rfl⟩))
  rcases (by omega : Fintype.card V ≤ 1 ∨ Fintype.card V = 2 ∨ Fintype.card V = 3) with
    h1 | h2 | h3
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp h1
    exact isVertexPermutation_of_edge_map (Equiv.refl V) fun u v huv ↦
      absurd (Subsingleton.elim u v) huv
  · refine isVertexPermutation_of_edge_map (Equiv.refl V) fun u v huv ↦ ?_
    obtain ⟨f, hf, hTf⟩ := edge_img (e := s(u, v)) huv
    obtain ⟨a, b, _, huniv⟩ := Finset.card_eq_two.mp
      (by simpa [Finset.card_univ] using h2 : #(Finset.univ : Finset V) = 2)
    have eq_ab : ∀ e : Sym2 V, e ∈ (⊤ : SimpleGraph V).edgeSet → e = s(a, b) := fun e he ↦ by
      induction e using Sym2.inductionOn with
      | _ x y =>
        have hx : x = a ∨ x = b := by simpa [huniv] using Finset.mem_univ x
        have hy : y = a ∨ y = b := by simpa [huniv] using Finset.mem_univ y
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          first | exact absurd rfl he | rfl | exact Sym2.eq_swap
    rw [hTf, eq_ab f hf, ← eq_ab s(u, v) huv]; rfl
  · let e3 : V ≃ Fin 3 := Fintype.equivFinOfCardEq h3
    have h01 : s(e3.symm 0, e3.symm 1) ∈ (⊤ : SimpleGraph V).edgeSet :=
      e3.symm.injective.ne (by decide)
    have h02 : s(e3.symm 0, e3.symm 2) ∈ (⊤ : SimpleGraph V).edgeSet :=
      e3.symm.injective.ne (by decide)
    have h12 : s(e3.symm 1, e3.symm 2) ∈ (⊤ : SimpleGraph V).edgeSet :=
      e3.symm.injective.ne (by decide)
    obtain ⟨f₁, hf₁, hTf₁⟩ := edge_img h01
    obtain ⟨f₂, hf₂, hTf₂⟩ := edge_img h02
    obtain ⟨f₃, hf₃, hTf₃⟩ := edge_img h12
    have map_ne : ∀ {s₁ s₂ : Sym2 V}, s₁ ≠ s₂ → s₁.map e3 ≠ s₂.map e3 := fun {s₁ s₂} h hq ↦ by
      induction s₁ using Sym2.inductionOn with
      | _ x₁ y₁ => induction s₂ using Sym2.inductionOn with
        | _ x₂ y₂ =>
          rcases Sym2.eq_iff.mp hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h (by rw [e3.injective h1, e3.injective h2])
          · exact h (by rw [e3.injective h1, e3.injective h2]; exact Sym2.eq_swap)
    have v_ne : ∀ {i j k l : Fin 3}, s(i, j) ≠ s(k, l) →
        s(e3.symm i, e3.symm j) ≠ s(e3.symm k, e3.symm l) := fun h hq ↦ by
      rcases Sym2.eq_iff.mp hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h (by rw [e3.symm.injective h1, e3.symm.injective h2])
      · exact h (by rw [e3.symm.injective h1, e3.symm.injective h2]; exact Sym2.eq_swap)
    have hne12 : f₁ ≠ f₂ := fun h ↦ v_ne (by decide : s((0 : Fin 3), 1) ≠ s(0, 2))
      (fromEdgeSet_singleton_inj h01 h02 (hbij.injective (hTf₁.trans (h ▸ hTf₂.symm))))
    have hne13 : f₁ ≠ f₃ := fun h ↦ v_ne (by decide : s((0 : Fin 3), 1) ≠ s(1, 2))
      (fromEdgeSet_singleton_inj h01 h12 (hbij.injective (hTf₁.trans (h ▸ hTf₃.symm))))
    have hne23 : f₂ ≠ f₃ := fun h ↦ v_ne (by decide : s((0 : Fin 3), 2) ≠ s(1, 2))
      (fromEdgeSet_singleton_inj h02 h12 (hbij.injective (hTf₂.trans (h ▸ hTf₃.symm))))
    have g_diag : ∀ {s : Sym2 V}, s ∈ (⊤ : SimpleGraph V).edgeSet →
        s.map e3 ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet := fun {s} hs ↦ by
      induction s using Sym2.inductionOn with | _ x y => exact e3.injective.ne hs
    obtain ⟨τ, hτ1, hτ2, hτ3⟩ : ∃ τ : Equiv.Perm (Fin 3),
        s(τ 0, τ 1) = f₁.map e3 ∧ s(τ 0, τ 2) = f₂.map e3 ∧ s(τ 1, τ 2) = f₃.map e3 := by
      generalize hg₁ : f₁.map e3 = g₁; generalize hg₂ : f₂.map e3 = g₂
      generalize hg₃ : f₃.map e3 = g₃
      have hd1 : g₁ ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet := hg₁ ▸ g_diag hf₁
      have hd2 : g₂ ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet := hg₂ ▸ g_diag hf₂
      have hd3 : g₃ ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet := hg₃ ▸ g_diag hf₃
      have gn12 : g₁ ≠ g₂ := hg₁ ▸ hg₂ ▸ map_ne hne12
      have gn13 : g₁ ≠ g₃ := hg₁ ▸ hg₃ ▸ map_ne hne13
      have gn23 : g₂ ≠ g₃ := hg₂ ▸ hg₃ ▸ map_ne hne23
      induction g₁ using Sym2.inductionOn with
      | _ a₁ b₁ => induction g₂ using Sym2.inductionOn with
        | _ a₂ b₂ => induction g₃ using Sym2.inductionOn with
          | _ a₃ b₃ =>
            have h1' : a₁ ≠ b₁ := hd1; have h2' : a₂ ≠ b₂ := hd2; have h3' : a₃ ≠ b₃ := hd3
            fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
              fin_cases a₃ <;> fin_cases b₃ <;>
              first | exact absurd rfl h1' | exact absurd rfl h2' | exact absurd rfl h3' |
                exact absurd rfl gn12 | exact absurd Sym2.eq_swap gn12 |
                exact absurd rfl gn13 | exact absurd Sym2.eq_swap gn13 |
                exact absurd rfl gn23 | exact absurd Sym2.eq_swap gn23 | decide
    let σ : Equiv.Perm V := e3.trans (τ.trans e3.symm)
    have unmap : ∀ i j : Fin 3, {f : Sym2 V} → s(τ i, τ j) = f.map e3 →
        f = s(σ (e3.symm i), σ (e3.symm j)) := fun i j {f} h ↦ by
      induction f using Sym2.inductionOn with
      | _ x y =>
        rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [show x = e3.symm (τ i) by rw [h1, e3.symm_apply_apply],
            show y = e3.symm (τ j) by rw [h2, e3.symm_apply_apply]]; simp [σ]
        · rw [show x = e3.symm (τ j) by rw [h2, e3.symm_apply_apply],
            show y = e3.symm (τ i) by rw [h1, e3.symm_apply_apply]]; simp [σ]
    refine isVertexPermutation_of_edge_map σ fun u v huv ↦ ?_
    have h3cases : ∀ i j : Fin 3, i ≠ j →
        s(i, j) = s(0, 1) ∨ s(i, j) = s(0, 2) ∨ s(i, j) = s(1, 2) := fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide
    have pair_uv : ∀ i j : Fin 3, s(e3 u, e3 v) = s(i, j) →
        s(u, v) = s(e3.symm i, e3.symm j) ∧ s(σ u, σ v) = s(σ (e3.symm i), σ (e3.symm j)) :=
      fun i j h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨hi, hj⟩ | ⟨hi, hj⟩
        · rw [show u = e3.symm i by rw [← hi, e3.symm_apply_apply],
            show v = e3.symm j by rw [← hj, e3.symm_apply_apply]]; exact ⟨rfl, rfl⟩
        · rw [show u = e3.symm j by rw [← hi, e3.symm_apply_apply],
            show v = e3.symm i by rw [← hj, e3.symm_apply_apply]]
          exact ⟨Sym2.eq_swap, Sym2.eq_swap⟩
    rcases h3cases (e3 u) (e3 v) (e3.injective.ne huv) with hc | hc | hc
    · obtain ⟨hL, hR⟩ := pair_uv 0 1 hc; rw [hL, hR, hTf₁, unmap 0 1 hτ1]
    · obtain ⟨hL, hR⟩ := pair_uv 0 2 hc; rw [hL, hR, hTf₂, unmap 0 2 hτ2]
    · obtain ⟨hL, hR⟩ := pair_uv 1 2 hc; rw [hL, hR, hTf₃, unmap 1 2 hτ3]

/-- Every bijective linear operator on `SimpleGraph V` mapping `2`-stars to `2`-stars is a vertex
permutation whenever `Fintype.card V ≠ 4`. -/
theorem isVertexPermutation_of_bijective_twoStar_of_ne_four [Fintype V] (hn : Fintype.card V ≠ 4)
    (T : LinearOp V) (hbij : Bijective T) (hstar : ∀ G, IsTwoStar G → IsTwoStar (T G)) :
    IsVertexPermutation T := by
  rcases (by omega : Fintype.card V ≤ 3 ∨ 5 ≤ Fintype.card V) with hle | hge
  · exact isVertexPermutation_of_bijective_twoStar_le_three hle T hbij
  · exact isVertexPermutation_of_bijective_twoStar hge T hbij hstar

end Verper

/-! ### 3. $2$-Star Preservation for Bijective Strong Preservers -/

section TwoStarPreservation

variable {V : Type*}

private lemma fromEdgeSet_pair_eq_sup (e₁ e₂ : Sym2 V) :
    SimpleGraph.fromEdgeSet {e₁, e₂} =
      SimpleGraph.fromEdgeSet {e₁} ⊔ SimpleGraph.fromEdgeSet {e₂} := by
  rw [← SimpleGraph.fromEdgeSet_union, Set.singleton_union]

private lemma fromEdgeSet_triple_eq_sup (e₁ e₂ e₃ : Sym2 V) :
    SimpleGraph.fromEdgeSet {e₁, e₂, e₃} =
      SimpleGraph.fromEdgeSet {e₁} ⊔ SimpleGraph.fromEdgeSet {e₂} ⊔
        SimpleGraph.fromEdgeSet {e₃} := by
  simp only [← SimpleGraph.fromEdgeSet_union]
  congr 1; ext s; simp; tauto

private lemma edgeFinset_eq_of_fromEdgeSet {G : SimpleGraph V}
    [Fintype G.edgeSet] {E : Finset (Sym2 V)}
    (hG : G = SimpleGraph.fromEdgeSet (E : Set (Sym2 V)))
    (hE : ∀ e ∈ E, e ∈ (⊤ : SimpleGraph V).edgeSet) :
    G.edgeFinset = E := by
  ext e
  rw [SimpleGraph.mem_edgeFinset, hG, edgeSet_fromEdgeSet_of_not_diag
    (fun x hx ↦ (⊤ : SimpleGraph V).not_isDiag_of_mem_edgeSet (hE x (Finset.mem_coe.mp hx))),
    Finset.mem_coe]

private lemma mem_support_of_fromEdgeSet {G : SimpleGraph V}
    {E : Finset (Sym2 V)} (hG : G = SimpleGraph.fromEdgeSet (E : Set (Sym2 V)))
    (hE : ∀ e ∈ E, e ∈ (⊤ : SimpleGraph V).edgeSet) {v : V} :
    v ∈ G.support ↔ ∃ e ∈ E, v ∈ e := by
  subst hG; rw [SimpleGraph.mem_support]
  constructor
  · rintro ⟨w, hvw⟩
    have he : s(v, w) ∈ (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).edgeSet := hvw
    rw [edgeSet_fromEdgeSet_of_not_diag
      (fun x hx ↦ (⊤ : SimpleGraph V).not_isDiag_of_mem_edgeSet (hE x (Finset.mem_coe.mp hx))),
      Finset.mem_coe] at he
    exact ⟨s(v, w), he, Sym2.mem_mk_left _ _⟩
  · rintro ⟨e, he, hve⟩
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
    exact ⟨w, Finset.mem_coe.mpr he, hE s(v, w) he⟩

private lemma exists_edgeImg_of_bijective [Finite V] {T : LinearOp V} (hbij : Bijective T) :
    ∃ φ : Sym2 V → Sym2 V,
      (∀ e ∈ (⊤ : SimpleGraph V).edgeSet,
        φ e ∈ (⊤ : SimpleGraph V).edgeSet ∧
           T (SimpleGraph.fromEdgeSet {e}) = SimpleGraph.fromEdgeSet {φ e}) ∧
      Set.InjOn φ (⊤ : SimpleGraph V).edgeSet := by
  classical
  have hex : ∀ e : Sym2 V, ∃ e' : Sym2 V,
      e ∈ (⊤ : SimpleGraph V).edgeSet →
        e' ∈ (⊤ : SimpleGraph V).edgeSet ∧
          T (SimpleGraph.fromEdgeSet {e}) = SimpleGraph.fromEdgeSet {e'} := fun e ↦ by
    by_cases he : e ∈ (⊤ : SimpleGraph V).edgeSet
    · obtain ⟨e', he', hTe⟩ := (isEdgeGraph_def _).mp
        (LinearOp.isEdgeGraph_apply_of_bijective hbij ((isEdgeGraph_def _).mpr ⟨e, he, rfl⟩))
      exact ⟨e', fun _ ↦ ⟨he', hTe⟩⟩
    · exact ⟨e, fun h ↦ absurd h he⟩
  let φ : Sym2 V → Sym2 V := fun e ↦ (hex e).choose
  refine ⟨φ, fun e he ↦ (hex e).choose_spec he, fun e₁ h₁ e₂ h₂ (hq : φ e₁ = φ e₂) ↦ ?_⟩
  have hT1 : T (SimpleGraph.fromEdgeSet {e₁}) = SimpleGraph.fromEdgeSet {φ e₁} :=
    ((hex e₁).choose_spec h₁).2
  have hT2 : T (SimpleGraph.fromEdgeSet {e₂}) = SimpleGraph.fromEdgeSet {φ e₂} :=
    ((hex e₂).choose_spec h₂).2
  rw [hq] at hT1
  exact fromEdgeSet_singleton_inj h₁ h₂ (hbij.injective (hT1.trans hT2.symm))

private lemma disjoint_two_edges_of_not_isTwoStar [Finite V] {T : LinearOp V}
    (hbij : Bijective T) {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hnot : ¬ IsTwoStar (T (SimpleGraph.fromEdgeSet {s(a, b), s(a, c)}))) :
    ∃ x₁ x₂ y₁ y₂ : V,
      x₁ ≠ x₂ ∧ x₁ ≠ y₁ ∧ x₁ ≠ y₂ ∧ x₂ ≠ y₁ ∧ x₂ ≠ y₂ ∧ y₁ ≠ y₂ ∧
      T (SimpleGraph.fromEdgeSet {s(a, b)}) = SimpleGraph.fromEdgeSet {s(x₁, x₂)} ∧
      T (SimpleGraph.fromEdgeSet {s(a, c)}) = SimpleGraph.fromEdgeSet {s(y₁, y₂)} := by
  obtain ⟨e₁, he₁, hTE⟩ := (isEdgeGraph_def _).mp
    (LinearOp.isEdgeGraph_apply_of_bijective hbij ((isEdgeGraph_def _).mpr ⟨s(a, b), hab, rfl⟩))
  obtain ⟨e₂, he₂, hTF⟩ := (isEdgeGraph_def _).mp
    (LinearOp.isEdgeGraph_apply_of_bijective hbij ((isEdgeGraph_def _).mpr ⟨s(a, c), hac, rfl⟩))
  have he12 : e₁ ≠ e₂ := fun h ↦ by
    have hq := hbij.injective (hTE.trans (h ▸ hTF.symm))
    have hs := fromEdgeSet_singleton_inj hab hac hq
    rcases Sym2.eq_iff.mp hs with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact hbc h2; exact hac h1]
  rw [fromEdgeSet_pair_eq_sup, map_sup, hTE, hTF, isTwoStar_sup_singleton_iff he₁ he₂,
    not_and, not_exists] at hnot
  have hdisj := hnot he12
  induction e₁ using Sym2.inductionOn with
  | _ x₁ x₂ => induction e₂ using Sym2.inductionOn with
    | _ y₁ y₂ =>
      have hx12 : x₁ ≠ x₂ := he₁
      have hy12 : y₁ ≠ y₂ := he₂
      refine ⟨x₁, x₂, y₁, y₂, hx12, ?_, ?_, ?_, ?_, hy12, hTE, hTF⟩
      · rintro rfl; exact hdisj x₁ ⟨Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
      · rintro rfl; exact hdisj x₁ ⟨Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩
      · rintro rfl; exact hdisj x₂ ⟨Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
      · rintro rfl; exact hdisj x₂ ⟨Sym2.mem_mk_right _ _, Sym2.mem_mk_right _ _⟩

private lemma isTwoStar_apply_of_no_disjoint_image [Finite V] {T : LinearOp V}
    (hbij : Bijective T) {G : SimpleGraph V} (hG : IsTwoStar G)
    (hno : ∀ a b c x₁ x₂ y₁ y₂ : V, a ≠ b → a ≠ c → b ≠ c →
      x₁ ≠ x₂ → x₁ ≠ y₁ → x₁ ≠ y₂ → x₂ ≠ y₁ → x₂ ≠ y₂ → y₁ ≠ y₂ →
      T (SimpleGraph.fromEdgeSet {s(a, b)}) = SimpleGraph.fromEdgeSet {s(x₁, x₂)} →
      T (SimpleGraph.fromEdgeSet {s(a, c)}) = SimpleGraph.fromEdgeSet {s(y₁, y₂)} → False) :
    IsTwoStar (T G) := by
  rw [isTwoStar_def] at hG
  rcases hG with ⟨a, b, c, hab, hac, hbc, rfl⟩
  by_contra hnot
  obtain ⟨x₁, x₂, y₁, y₂, hx12, hx1y1, hx1y2, hx2y1, hx2y2, hy12, hTE, hTF⟩ :=
    disjoint_two_edges_of_not_isTwoStar hbij hab hac hbc hnot
  exact hno a b c x₁ x₂ y₁ y₂ hab hac hbc hx12 hx1y1 hx1y2 hx2y1 hx2y2 hy12 hTE hTF

/-- Every bijective linear operator that strongly preserves `(ZMod 2, +)`-cordial graphs maps
`2`-stars to `2`-stars. -/
theorem isTwoStar_apply_of_bijective_addCordialSet [Finite V] {T : LinearOp V}
    (hbij : Bijective T) (hsp : StronglyPreserves T (addCordialSet V))
    {G : SimpleGraph V} (hG : IsTwoStar G) : IsTwoStar (T G) := by
  classical
  cases nonempty_fintype V
  refine isTwoStar_apply_of_no_disjoint_image hbij hG
    fun a b c x₁ x₂ y₁ y₂ hab hac hbc hx12 hx1y1 hx1y2 hx2y1 hx2y2 hy12 hTE hTF ↦ ?_
  generalize hG₀_def : SimpleGraph.fromEdgeSet ({s(a, b), s(a, c)} : Set (Sym2 V)) = G₀
  have hne_ab_ac : s(a, b) ≠ s(a, c) := fun hq ↦ by
    rcases Sym2.eq_iff.mp hq with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hbc h; exact hac h]
  have hG₀_edges : G₀.edgeFinset = {s(a, b), s(a, c)} :=
    edgeFinset_eq_of_fromEdgeSet (by rw [← hG₀_def]; simp) (by
      intro e he; rcases Finset.mem_insert.mp he with rfl | he'
      · exact hab
      · rw [Finset.mem_singleton.mp he']; exact hac)
  have hcard2 : #G₀.edgeFinset = 2 := by rw [hG₀_edges, Finset.card_pair hne_ab_ac]
  have haddG₀ : IsAddCordial G₀ := by
    refine (isAddCordial_iff_not_disjoint_of_card_edgeFinset_eq_two G₀ hcard2).mpr ?_
    rw [← hG₀_def]
    exact ⟨a, b, c, ⟨Or.inl rfl, hab⟩, ⟨Or.inr rfl, hac⟩, hbc⟩
  have hiff := stronglyPreserves_iff.mp hsp G₀
  rw [mem_addCordialSet, mem_addCordialSet] at hiff
  have haddTG₀ : IsAddCordial (T G₀) := hiff.mpr haddG₀
  have hTG₀_card : #(T G₀).edgeFinset = 2 := by
    rw [LinearOp.card_edgeFinset_apply_of_bijective hbij G₀, hcard2]
  have hTG₀_eq : T G₀ = SimpleGraph.fromEdgeSet {s(x₁, x₂), s(y₁, y₂)} := by
    rw [← hG₀_def, fromEdgeSet_pair_eq_sup, map_sup, hTE, hTF, ← fromEdgeSet_pair_eq_sup]
  obtain ⟨u, v, w, huv, huw, hvw⟩ :=
    (isAddCordial_iff_not_disjoint_of_card_edgeFinset_eq_two (T G₀) hTG₀_card).mp haddTG₀
  rw [hTG₀_eq, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff] at huv huw
  have hne_uv_uw : s(u, v) ≠ s(u, w) := fun hq ↦ by
    rcases Sym2.eq_iff.mp hq with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hvw h; exact huw.2 h]
  have hmem_both : u ∈ s(x₁, x₂) ∧ u ∈ s(y₁, y₂) := by
    rcases huv.1 with huv1 | huv2 <;> rcases huw.1 with huw1 | huw2
    · exact absurd (huv1.trans huw1.symm) hne_uv_uw
    · exact ⟨huv1 ▸ Sym2.mem_mk_left _ _, huw2 ▸ Sym2.mem_mk_left _ _⟩
    · exact ⟨huw1 ▸ Sym2.mem_mk_left _ _, huv2 ▸ Sym2.mem_mk_left _ _⟩
    · exact absurd (huv2.trans huw2.symm) hne_uv_uw
  rcases Sym2.mem_iff.mp hmem_both.1 with rfl | rfl <;>
    rcases Sym2.mem_iff.mp hmem_both.2 with h | h
  · exact hx1y1 h
  · exact hx1y2 h
  · exact hx2y1 h
  · exact hx2y2 h

private lemma not_isProdCordial_triangle_pendant [Finite V] {u u₁ u₂ w : V}
    (hu1 : u ≠ u₁) (hu2 : u ≠ u₂) (huw : u ≠ w) (h12 : u₁ ≠ u₂) (h1w : u₁ ≠ w) (h2w : u₂ ≠ w) :
    ¬ IsProdCordial
        (SimpleGraph.fromEdgeSet {s(u, u₁), s(u, u₂), s(u₁, u₂), s(u, w)}) := by
  classical
  cases nonempty_fintype V
  let H := SimpleGraph.fromEdgeSet ({s(u, u₁), s(u, u₂), s(u₁, u₂), s(u, w)} : Set (Sym2 V))
  have hsup : ∀ v : V, v ∈ H.support ↔ v = u ∨ v = u₁ ∨ v = u₂ ∨ v = w := fun v ↦ by
    rw [mem_support_of_fromEdgeSet (E := {s(u, u₁), s(u, u₂), s(u₁, u₂), s(u, w)}) (by simp [H])
      (fun e he ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl <;> assumption)]
    simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
      Sym2.mem_iff]; tauto
  let f : Fin 4 → H.support := fun i ↦
    match i.1 with
    | 0 => ⟨u₁, (hsup u₁).mpr (Or.inr (Or.inl rfl))⟩
    | 1 => ⟨u₂, (hsup u₂).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
    | 2 => ⟨u, (hsup u).mpr (Or.inl rfl)⟩
    | _ => ⟨w, (hsup w).mpr (Or.inr (Or.inr (Or.inr rfl)))⟩
  let inv : H.support → Fin 4 := fun v ↦
    if v.1 = u₁ then 0 else if v.1 = u₂ then 1 else if v.1 = u then 2 else 3
  have hpaw : ∀ i j : Fin 4, SimpleGraph.pawGraph.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
      (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have hlr : ∀ v, f (inv v) = v := fun v ↦ by
    rcases (hsup v.1).mp v.2 with hv | hv | hv | hv <;> apply Subtype.ext <;>
      simp [f, inv, hv, hu1, hu2, huw, h12, h1w, h2w, Ne.symm]
  have hli : ∀ k, inv (f k) = k := fun k ↦ by
    fin_cases k <;> simp [f, inv, hu1, hu2, huw, h12, h1w, h2w, Ne.symm]
  let φ : H.induce H.support ≃g SimpleGraph.pawGraph :=
    { toEquiv := ⟨inv, f, hlr, hli⟩
      map_rel_iff' := fun {x y} ↦ by
        obtain ⟨i, rfl⟩ : ∃ i, f i = x := ⟨inv x, hlr x⟩
        obtain ⟨j, rfl⟩ : ∃ j, f j = y := ⟨inv y, hlr y⟩
        simp only [Equiv.coe_fn_mk, hli, SimpleGraph.induce_adj, hpaw]
        fin_cases i <;> fin_cases j <;> dsimp [f, H] <;>
          simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
            Sym2.eq_iff] <;>
          simp [hu1, hu2, huw, h12, h1w, h2w, Ne.symm] }
  exact fun hpc ↦ not_isProdCordial_pawGraph
    ((iso_isProdCordial_iff φ).mp ((induce_support_isProdCordial_iff H).mpr hpc))

private lemma not_isProdCordial_triangle_sup_pendant [Finite V] {a b c u w : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hu : u = a ∨ u = b ∨ u = c) (hwa : w ≠ a) (hwb : w ≠ b) (hwc : w ≠ c) :
    ¬ IsProdCordial (SimpleGraph.fromEdgeSet {s(a, b), s(a, c), s(b, c)} ⊔
        SimpleGraph.fromEdgeSet {s(u, w)}) := by
  have eq4 : ∀ x y z : V,
      ({s(x, y), s(x, z), s(y, z)} : Set (Sym2 V)) = {s(a, b), s(a, c), s(b, c)} →
      SimpleGraph.fromEdgeSet {s(a, b), s(a, c), s(b, c)} ⊔ SimpleGraph.fromEdgeSet {s(x, w)} =
        SimpleGraph.fromEdgeSet {s(x, y), s(x, z), s(y, z), s(x, w)} := by
    intro x y z hset
    rw [← hset, ← SimpleGraph.fromEdgeSet_union]
    congr 1; ext s; simp; tauto
  have hba : s(b, a) = s(a, b) := Sym2.eq_swap
  have hca : s(c, a) = s(a, c) := Sym2.eq_swap
  have hcb : s(c, b) = s(b, c) := Sym2.eq_swap
  rcases hu with hu | hu | hu
  · rw [hu, eq4 a b c rfl]
    exact not_isProdCordial_triangle_pendant hab hac hwa.symm hbc hwb.symm hwc.symm
  · rw [hu, eq4 b a c (by rw [hba]; ext s; simp; tauto)]
    exact not_isProdCordial_triangle_pendant hab.symm hbc hwb.symm hac hwa.symm hwc.symm
  · rw [hu, eq4 c a b (by rw [hca, hcb]; ext s; simp; tauto)]
    exact not_isProdCordial_triangle_pendant hac.symm hbc.symm hwc.symm hab hwa.symm hwb.symm

private lemma triangle_in_sup_singleton_of_triangle_free {M : SimpleGraph V}
    (htf : ¬ ∃ a b c : V, M.Adj a b ∧ M.Adj b c ∧ M.Adj a c)
    {e' : Sym2 V} (htri : ∃ r₁ r₂ r₃ : V,
      (M ⊔ SimpleGraph.fromEdgeSet {e'}).Adj r₁ r₂ ∧
      (M ⊔ SimpleGraph.fromEdgeSet {e'}).Adj r₂ r₃ ∧
      (M ⊔ SimpleGraph.fromEdgeSet {e'}).Adj r₁ r₃) :
    ∃ u v w : V, M.Adj u v ∧ M.Adj u w ∧ v ≠ w ∧ e' = s(v, w) := by
  rcases htri with ⟨r₁, r₂, r₃, h12, h23, h13⟩
  have hr12 : r₁ ≠ r₂ := (M ⊔ SimpleGraph.fromEdgeSet {e'}).ne_of_adj h12
  have hr23 : r₂ ≠ r₃ := (M ⊔ SimpleGraph.fromEdgeSet {e'}).ne_of_adj h23
  have hr13 : r₁ ≠ r₃ := (M ⊔ SimpleGraph.fromEdgeSet {e'}).ne_of_adj h13
  simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at h12 h23 h13
  rcases h12 with m12 | ⟨e12, _⟩
  · rcases h23 with m23 | ⟨e23, _⟩
    · rcases h13 with m13 | ⟨e13, _⟩
      · exact absurd ⟨r₁, r₂, r₃, m12, m23, m13⟩ htf
      · exact ⟨r₂, r₁, r₃, m12.symm, m23, hr13, e13.symm⟩
    · rcases h13 with m13 | ⟨e13, _⟩
      · exact ⟨r₁, r₂, r₃, m12, m13, hr23, e23.symm⟩
      · rcases Sym2.eq_iff.mp (e23.trans e13.symm) with ⟨h, _⟩ | ⟨_, h⟩ <;>
          [exact absurd h.symm hr12; exact absurd h hr13.symm]
  · rcases h23 with m23 | ⟨e23, _⟩
    · rcases h13 with m13 | ⟨e13, _⟩
      · exact ⟨r₃, r₁, r₂, m13.symm, m23.symm, hr12, e12.symm⟩
      · rcases Sym2.eq_iff.mp (e12.trans e13.symm) with ⟨_, h⟩ | ⟨h, _⟩ <;>
          [exact absurd h hr23; exact absurd h hr13]
    · rcases Sym2.eq_iff.mp (e12.trans e23.symm) with ⟨h, _⟩ | ⟨h, _⟩ <;>
        [exact absurd h hr12; exact absurd h hr13]

private lemma mem_six_pairs_of_ne [DecidableEq V] {x₁ x₂ y₁ y₂ p q : V} (hpq : p ≠ q)
    (hp : p = x₁ ∨ p = x₂ ∨ p = y₁ ∨ p = y₂) (hq : q = x₁ ∨ q = x₂ ∨ q = y₁ ∨ q = y₂) :
    s(p, q) ∈ ({s(x₁, x₂), s(x₁, y₁), s(x₁, y₂), s(x₂, y₁), s(x₂, y₂), s(y₁, y₂)} :
      Finset (Sym2 V)) := by
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hpq | simp

private lemma card_le_four_of_not_isProdCordial_sup [Fintype V]
    {x₁ x₂ y₁ y₂ z₁ z₂ : V} (hx12 : x₁ ≠ x₂) (hx1y1 : x₁ ≠ y₁) (hx1y2 : x₁ ≠ y₂)
    (hx2y1 : x₂ ≠ y₁) (hx2y2 : x₂ ≠ y₂) (hy12 : y₁ ≠ y₂) (hz12 : z₁ ≠ z₂)
    (hzx : s(z₁, z₂) ≠ s(x₁, x₂)) (hzy : s(z₁, z₂) ≠ s(y₁, y₂))
    {M : SimpleGraph V} [DecidableRel M.Adj]
    (hM : M = SimpleGraph.fromEdgeSet {s(x₁, x₂), s(y₁, y₂), s(z₁, z₂)})
    {𝒥 : Finset (Sym2 V)}
    (h𝒥 : ∀ e' ∈ 𝒥, e' ∈ (⊤ : SimpleGraph V).edgeSet ∧ e' ∉ M.edgeFinset ∧
      ¬ IsProdCordial (M ⊔ SimpleGraph.fromEdgeSet {e'})) :
    #𝒥 ≤ 4 := by
  classical
  have hxy_ne : s(x₁, x₂) ≠ s(y₁, y₂) := fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hx1y1 h1; exact hx1y2 h1]
  have hM_edges : M.edgeFinset = {s(x₁, x₂), s(y₁, y₂), s(z₁, z₂)} :=
    edgeFinset_eq_of_fromEdgeSet
      (by rw [hM, Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton])
      (by intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl <;> assumption)
  have hM_card : #M.edgeFinset = 3 := by
    rw [hM_edges, Finset.card_insert_of_notMem (by simp [hxy_ne, hzx.symm]),
      Finset.card_pair hzy.symm]
  let S₀ : Finset V := {x₁, x₂, y₁, y₂}
  have hS₀_card : #S₀ = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hx12, hx1y1, hx1y2]),
      Finset.card_insert_of_notMem (by simp [hx2y1, hx2y2]), Finset.card_pair hy12]
  let U : Finset V := insert z₁ (insert z₂ S₀)
  have hS₀_sub : S₀ ⊆ U := (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  have hM_tf : ¬ ∃ p q r : V, M.Adj p q ∧ M.Adj q r ∧ M.Adj p r := by
    rintro ⟨p, q, r, hpq, hqr, hpr⟩
    have h1 : s(p, q) ≠ s(q, r) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩ <;> [exact hpq.ne h'; exact hpr.ne h']
    have h2 : s(p, q) ≠ s(p, r) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩ <;> [exact hqr.ne h'; exact hpr.ne h']
    have h3 : s(q, r) ≠ s(p, r) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩ <;> [exact hpq.ne h'.symm; exact hqr.ne h']
    have htri_eq : ({s(p, q), s(q, r), s(p, r)} : Finset (Sym2 V)) = M.edgeFinset := by
      refine Finset.eq_of_subset_of_card_le (fun e he ↦ ?_)
        (by rw [hM_card, Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3])
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;>
        exact M.mem_edgeFinset.mpr (show _ ∈ M.edgeSet from ‹_›)
    have hsub3 : S₀ ⊆ {p, q, r} := fun v hv ↦ by
      have hex : ∃ e ∈ M.edgeFinset, v ∈ e := by
        rw [hM_edges]; simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with hv | hv | hv | hv <;> rw [hv]
        · exact ⟨s(x₁, x₂), by simp, Sym2.mem_mk_left _ _⟩
        · exact ⟨s(x₁, x₂), by simp, Sym2.mem_mk_right _ _⟩
        · exact ⟨s(y₁, y₂), by simp, Sym2.mem_mk_left _ _⟩
        · exact ⟨s(y₁, y₂), by simp, Sym2.mem_mk_right _ _⟩
      rcases hex with ⟨e, he, hve⟩
      rw [← htri_eq] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he ⊢
      rcases he with rfl | rfl | rfl <;> rcases Sym2.mem_iff.mp hve with rfl | rfl <;> tauto
    have hle3 : #({p, q, r} : Finset V) ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
        (by simp)))
    have := (Finset.card_le_card hsub3).trans hle3; omega
  have h𝒥_cases : ∀ e' ∈ 𝒥,
      (#U = 4 ∧ ∀ v ∈ e', v ∈ S₀) ∨
      (#U = 5 ∧ ∃ u v w : V, M.Adj u v ∧ M.Adj u w ∧ v ≠ w ∧ e' = s(v, w)) := by
    intro e' he'
    obtain ⟨he'_top, he'_not, hnpc⟩ := h𝒥 e' he'
    induction e' using Sym2.inductionOn with
    | _ p q =>
      have hpq : p ≠ q := he'_top
      let E₄ : Finset (Sym2 V) := insert s(p, q) {s(x₁, x₂), s(y₁, y₂), s(z₁, z₂)}
      have hE₄_top : ∀ s ∈ E₄, s ∈ (⊤ : SimpleGraph V).edgeSet := by
        intro s hs; simp only [E₄, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl <;> assumption
      generalize hH'_def : M ⊔ SimpleGraph.fromEdgeSet {s(p, q)} = H'
      have hH'_from : H' = SimpleGraph.fromEdgeSet (E₄ : Set (Sym2 V)) := by
        rw [← hH'_def, hM, ← SimpleGraph.fromEdgeSet_union]; dsimp only [E₄]
        rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton]
        congr 1; ext s; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ((rfl | rfl | rfl) | rfl) <;> simp
        · rintro (rfl | rfl | rfl | rfl) <;> simp
      rw [hH'_def] at hnpc
      let _ : DecidableRel H'.Adj := Classical.decRel H'.Adj
      have hH'_card4 : #H'.edgeFinset = 4 := by
        rw [edgeFinset_eq_of_fromEdgeSet hH'_from hE₄_top,
          show E₄ = insert s(p, q) M.edgeFinset by rw [hM_edges],
          Finset.card_insert_of_notMem he'_not, hM_card]
      have hH'_sup : ∀ v : V, v ∈ H'.support ↔ v ∈ insert p (insert q U) := fun v ↦ by
        rw [mem_support_of_fromEdgeSet hH'_from hE₄_top]
        simp only [E₄, U, S₀, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
          exists_eq_left, Sym2.mem_iff]
        constructor
        · rintro ((rfl | rfl) | (rfl | rfl) | (rfl | rfl) | (rfl | rfl)) <;> simp
        · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
      have _ : Fintype H'.support := Fintype.ofFinite H'.support
      have hcard_sup : Fintype.card H'.support = #(insert p (insert q U)) := by
        rw [← Fintype.card_coe (insert p (insert q U))]
        exact Fintype.card_congr
          { toFun := fun v ↦ ⟨v.1, (hH'_sup v.1).mp v.2⟩
            invFun := fun v ↦ ⟨v.1, (hH'_sup v.1).mpr v.2⟩
            left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
      have hiff4 := isProdCordial_of_card_edgeFinset_eq_four_iff H' hH'_card4
      have h3iso : Nonempty (H'.induce H'.support ≃g SimpleGraph.cycleGraph 4) ∨
          Nonempty (H'.induce H'.support ≃g SimpleGraph.pawGraph) ∨
          Nonempty (H'.induce H'.support ≃g k3DisjointEdge) := by
        by_contra hnone; simp only [not_or] at hnone
        exact hnpc (hiff4.mpr ⟨hnone.1, hnone.2.1, hnone.2.2⟩)
      have case_card4 : Fintype.card H'.support = 4 → #U = 4 ∧ ∀ v ∈ s(p, q), v ∈ S₀ := by
        intro hc4; rw [hcard_sup] at hc4
        have hsub_all : S₀ ⊆ insert p (insert q U) :=
          hS₀_sub.trans ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
        have heq_S₀ : S₀ = insert p (insert q U) :=
          Finset.eq_of_subset_of_card_le hsub_all (by omega)
        have hU_eq : U = S₀ := Finset.Subset.antisymm
          (fun v hv ↦ heq_S₀ ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv)) hS₀_sub
        refine ⟨by rw [hU_eq, hS₀_card], fun v hv ↦ ?_⟩
        rw [heq_S₀]
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      rcases h3iso with hc4 | hpaw | hk3
      · obtain ⟨ψ⟩ := hc4
        exact Or.inl (case_card4 (by simpa using Fintype.card_congr ψ.toEquiv))
      · obtain ⟨ψ⟩ := hpaw
        exact Or.inl (case_card4 (by simpa using Fintype.card_congr ψ.toEquiv))
      · obtain ⟨ψ⟩ := hk3
        right
        have hc5 : #(insert p (insert q U)) = 5 := by
          rw [← hcard_sup]; simpa using Fintype.card_congr ψ.toEquiv
        have htri_H' : ∃ r₁ r₂ r₃ : V,
            (M ⊔ SimpleGraph.fromEdgeSet {s(p, q)}).Adj r₁ r₂ ∧
            (M ⊔ SimpleGraph.fromEdgeSet {s(p, q)}).Adj r₂ r₃ ∧
            (M ⊔ SimpleGraph.fromEdgeSet {s(p, q)}).Adj r₁ r₃ := by
          rw [hH'_def]
          exact ⟨(ψ.symm 0).1, (ψ.symm 1).1, (ψ.symm 2).1,
            ψ.symm.map_rel_iff'.mpr (by decide : k3DisjointEdge.Adj 0 1),
            ψ.symm.map_rel_iff'.mpr (by decide : k3DisjointEdge.Adj 1 2),
            ψ.symm.map_rel_iff'.mpr (by decide : k3DisjointEdge.Adj 0 2)⟩
        obtain ⟨u, v, w, huv, huw, hvw, he'_eq⟩ :=
          triangle_in_sup_singleton_of_triangle_free hM_tf htri_H'
        have adj_mem_U : ∀ x y : V, M.Adj x y → y ∈ U := fun x y hxy ↦ by
          have hmem : s(x, y) ∈ M.edgeFinset :=
            M.mem_edgeFinset.mpr (show s(x, y) ∈ M.edgeSet from hxy)
          rw [hM_edges] at hmem
          simp only [U, S₀, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
          rcases hmem with h | h | h <;>
            (rcases Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_right x y) with rfl | rfl <;> simp)
        have hpU : p ∈ U ∧ q ∈ U := by
          rcases Sym2.eq_iff.mp he'_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨adj_mem_U u p huv, adj_mem_U u q huw⟩
          · exact ⟨adj_mem_U u p huw, adj_mem_U u q huv⟩
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem hpU.1),
          Finset.insert_eq_of_mem hpU.2] at hc5
        exact ⟨hc5, u, v, w, huv, huw, hvw, he'_eq⟩
  by_cases hzS : z₁ ∈ S₀ ∧ z₂ ∈ S₀
  · let K₄ : Finset (Sym2 V) :=
      {s(x₁, x₂), s(x₁, y₁), s(x₁, y₂), s(x₂, y₁), s(x₂, y₂), s(y₁, y₂)}
    have hK₄_le : #K₄ ≤ 6 := by
      dsimp only [K₄]; repeat refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      simp
    have sub_K₄ : ∀ s : Sym2 V, s ∈ (⊤ : SimpleGraph V).edgeSet →
        (∀ v ∈ s, v ∈ S₀) → s ∈ K₄ := fun s hs hvS ↦ by
      induction s using Sym2.inductionOn with
      | _ p q =>
        exact mem_six_pairs_of_ne hs (by simpa [S₀] using hvS p (Sym2.mem_mk_left _ _))
          (by simpa [S₀] using hvS q (Sym2.mem_mk_right _ _))
    have hU4 : #U = 4 := by
      dsimp only [U]
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem hzS.1),
        Finset.insert_eq_of_mem hzS.2, hS₀_card]
    have h𝒥_sub : 𝒥 ⊆ K₄ := fun e' he' ↦ by
      rcases h𝒥_cases e' he' with ⟨_, hvS⟩ | ⟨hU5, _⟩
      · exact sub_K₄ e' (h𝒥 e' he').1 hvS
      · omega
    have hM_sub : M.edgeFinset ⊆ K₄ := fun e he ↦ by
      rw [hM_edges] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
      · exact sub_K₄ s(z₁, z₂) hz12 fun v hv ↦ by
          rcases Sym2.mem_iff.mp hv with rfl | rfl <;> [exact hzS.1; exact hzS.2]
    have hdisj : Disjoint 𝒥 M.edgeFinset :=
      Finset.disjoint_left.mpr fun e' he' hmem ↦ (h𝒥 e' he').2.1 hmem
    have hcard_u := (Finset.card_le_card (Finset.union_subset h𝒥_sub hM_sub)).trans hK₄_le
    rw [Finset.card_union_of_disjoint hdisj, hM_card] at hcard_u; omega
  · have hU_ge5 : 5 ≤ #U := by
      rw [not_and_or] at hzS; rcases hzS with hz1 | hz2
      · have hsub : insert z₁ S₀ ⊆ U := fun v hv ↦ by
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv')
        exact (by rw [Finset.card_insert_of_notMem hz1, hS₀_card] : #(insert z₁ S₀) = 5) ▸
          Finset.card_le_card hsub
      · exact (by rw [Finset.card_insert_of_notMem hz2, hS₀_card] : #(insert z₂ S₀) = 5) ▸
          Finset.card_le_card (Finset.subset_insert z₁ (insert z₂ S₀))
    obtain ⟨z_out, hz_mem, hz_out⟩ : ∃ z_out, z_out ∈ s(z₁, z₂) ∧ z_out ∉ S₀ := by
      rw [not_and_or] at hzS; rcases hzS with hz1 | hz2
      · exact ⟨z₁, Sym2.mem_mk_left _ _, hz1⟩
      · exact ⟨z₂, Sym2.mem_mk_right _ _, hz2⟩
    let C : Finset (Sym2 V) := {s(x₁, z_out), s(x₂, z_out), s(y₁, z_out), s(y₂, z_out)}
    have hC_le : #C ≤ 4 := by
      dsimp only [C]; repeat refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      simp
    have h𝒥_sub_C : 𝒥 ⊆ C := fun e' he' ↦ by
      rcases h𝒥_cases e' he' with ⟨hU4, _⟩ | ⟨_, u, v, w, huv, huw, hvw, rfl⟩
      · omega
      · have he1 : s(u, v) ∈ M.edgeFinset :=
          M.mem_edgeFinset.mpr (show s(u, v) ∈ M.edgeSet from huv)
        have he2 : s(u, w) ∈ M.edgeFinset :=
          M.mem_edgeFinset.mpr (show s(u, w) ∈ M.edgeSet from huw)
        have he12 : s(u, v) ≠ s(u, w) := fun hq ↦ by
          rcases Sym2.eq_iff.mp hq with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hvw h; exact huw.ne h]
        rw [hM_edges] at he1 he2
        have not_both_S₀ : ¬ ((s(u, v) = s(x₁, x₂) ∨ s(u, v) = s(y₁, y₂)) ∧
            (s(u, w) = s(x₁, x₂) ∨ s(u, w) = s(y₁, y₂))) := by
          rintro ⟨h1 | h1, h2 | h2⟩
          · exact he12 (h1.trans h2.symm)
          · rcases Sym2.mem_iff.mp (h1 ▸ Sym2.mem_mk_left u v) with rfl | rfl <;>
              rcases Sym2.mem_iff.mp (h2 ▸ Sym2.mem_mk_left u w) with h | h <;>
              first | exact hx1y1 h | exact hx1y2 h | exact hx2y1 h | exact hx2y2 h
          · rcases Sym2.mem_iff.mp (h2 ▸ Sym2.mem_mk_left u w) with rfl | rfl <;>
              rcases Sym2.mem_iff.mp (h1 ▸ Sym2.mem_mk_left u v) with h | h <;>
              first | exact hx1y1 h | exact hx1y2 h | exact hx2y1 h | exact hx2y2 h
          · exact he12 (h1.trans h2.symm)
        have mem_C_of : ∀ a' b' : V, (s(u, a') = s(x₁, x₂) ∨ s(u, a') = s(y₁, y₂)) →
            s(u, b') = s(z₁, z₂) → s(a', b') ∈ C := fun a' b' ha' hb' ↦ by
          have huS : u ∈ S₀ ∧ a' ∈ S₀ := by
            rcases ha' with h | h <;> rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              simp [S₀]
          have hb_eq : b' = z_out := by
            rcases Sym2.mem_iff.mp (hb'.symm ▸ hz_mem) with rfl | rfl
            · exact absurd huS.1 hz_out
            · rfl
          subst hb_eq; have haS := huS.2
          simp only [S₀, C, Finset.mem_insert, Finset.mem_singleton] at haS ⊢
          rcases haS with rfl | rfl | rfl | rfl <;> simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at he1 he2
        rcases he1 with h1 | h1 | h1 <;> rcases he2 with h2 | h2 | h2
        · exact absurd ⟨Or.inl h1, Or.inl h2⟩ not_both_S₀
        · exact absurd ⟨Or.inl h1, Or.inr h2⟩ not_both_S₀
        · exact mem_C_of v w (Or.inl h1) h2
        · exact absurd ⟨Or.inr h1, Or.inl h2⟩ not_both_S₀
        · exact absurd ⟨Or.inr h1, Or.inr h2⟩ not_both_S₀
        · exact mem_C_of v w (Or.inr h1) h2
        · rw [Sym2.eq_swap]; exact mem_C_of w v (Or.inl h2) h1
        · rw [Sym2.eq_swap]; exact mem_C_of w v (Or.inr h2) h1
        · exact absurd (h1.trans h2.symm) he12
    exact (Finset.card_le_card h𝒥_sub_C).trans hC_le

/-- For `5 ≤ Fintype.card V`, every bijective linear operator that strongly preserves
`(ZMod 2, ×)`-cordial graphs maps `2`-stars to `2`-stars. -/
theorem isTwoStar_apply_of_bijective_prodCordialSet [Fintype V] (hn : 5 ≤ Fintype.card V)
    {T : LinearOp V} (hbij : Bijective T) (hsp : StronglyPreserves T (prodCordialSet V))
    {G : SimpleGraph V} (hG : IsTwoStar G) : IsTwoStar (T G) := by
  classical
  refine isTwoStar_apply_of_no_disjoint_image hbij hG
    fun a b c x₁ x₂ y₁ y₂ hab hac hbc hx12 hx1y1 hx1y2 hx2y1 hx2y2 hy12 hTE hTF ↦ ?_
  obtain ⟨e₃, he₃, hTK⟩ := (isEdgeGraph_def _).mp
    (LinearOp.isEdgeGraph_apply_of_bijective hbij ((isEdgeGraph_def _).mpr ⟨s(b, c), hbc, rfl⟩))
  induction e₃ using Sym2.inductionOn with
  | _ z₁ z₂ =>
    have hzx : s(z₁, z₂) ≠ s(x₁, x₂) := fun h ↦ by
      have hs := fromEdgeSet_singleton_inj hbc hab (hbij.injective (hTK.trans (h ▸ hTE.symm)))
      rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact hab h1.symm; exact hac h2.symm]
    have hzy : s(z₁, z₂) ≠ s(y₁, y₂) := fun h ↦ by
      have hs := fromEdgeSet_singleton_inj hbc hac (hbij.injective (hTK.trans (h ▸ hTF.symm)))
      rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hab h1.symm; exact hbc h1]
    generalize hG₀_def : SimpleGraph.fromEdgeSet ({s(a, b), s(a, c), s(b, c)} : Set (Sym2 V)) = G₀
    have hTG₀ : T G₀ = SimpleGraph.fromEdgeSet {s(x₁, x₂), s(y₁, y₂), s(z₁, z₂)} := by
      rw [← hG₀_def, fromEdgeSet_triple_eq_sup, map_sup, map_sup, hTE, hTF, hTK,
        ← fromEdgeSet_triple_eq_sup]
    let A₃ : Finset V := {a, b, c}
    have hA₃_card : #A₃ = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
    have hrem2 : 2 ≤ #(Finset.univ \ A₃) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hA₃_card]; omega
    obtain ⟨w₁, hw₁, w₂, hw₂, hw12⟩ := Finset.one_lt_card.mp (by omega : 1 < #(Finset.univ \ A₃))
    let W₂ : Finset V := {w₁, w₂}
    have hW₂_not : ∀ w ∈ W₂, w ∉ A₃ := fun w hw ↦ by
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact (Finset.mem_sdiff.mp hw₁).2
      · rw [Finset.mem_singleton.mp hw']; exact (Finset.mem_sdiff.mp hw₂).2
    let ℐ : Finset (Sym2 V) := (A₃ ×ˢ W₂).image fun p ↦ s(p.1, p.2)
    have hℐ_card : #ℐ = 6 := by
      have hinj : Set.InjOn (fun p : V × V ↦ s(p.1, p.2)) ↑(A₃ ×ˢ W₂) := by
        rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hq
        rw [Finset.mem_coe, Finset.mem_product] at h₁ h₂
        rcases Sym2.eq_iff.mp hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact absurd h₁.1 (hW₂_not u₁ h₂.2)
      rw [Finset.card_image_of_injOn hinj, Finset.card_product, hA₃_card, Finset.card_pair hw12]
    have hℐ_top : ∀ m ∈ ℐ, m ∈ (⊤ : SimpleGraph V).edgeSet := fun m hm ↦ by
      obtain ⟨⟨u, w⟩, hp, rfl⟩ := Finset.mem_image.mp hm
      exact fun (h : u = w) ↦ hW₂_not w (Finset.mem_product.mp hp).2
        (h ▸ (Finset.mem_product.mp hp).1)
    have hℐ_paw : ∀ m ∈ ℐ, ¬ IsProdCordial (G₀ ⊔ SimpleGraph.fromEdgeSet {m}) := fun m hm ↦ by
      obtain ⟨⟨u, w⟩, hp, rfl⟩ := Finset.mem_image.mp hm
      rw [Finset.mem_product] at hp; dsimp only
      have hw_ne : w ≠ a ∧ w ≠ b ∧ w ≠ c := by
        simpa [A₃, Finset.mem_insert, Finset.mem_singleton, not_or] using hW₂_not w hp.2
      rw [← hG₀_def]
      exact not_isProdCordial_triangle_sup_pendant hab hac hbc
        (by simpa [A₃] using hp.1) hw_ne.1 hw_ne.2.1 hw_ne.2.2
    obtain ⟨φ, hφ, hφ_inj⟩ := exists_edgeImg_of_bijective hbij
    generalize h𝒥_def : ℐ.image φ = 𝒥
    have h𝒥_card : #𝒥 = 6 := by
      rw [← h𝒥_def, Finset.card_image_of_injOn
        (hφ_inj.mono fun m hm ↦ hℐ_top m (Finset.mem_coe.mp hm)), hℐ_card]
    have h𝒥_prop : ∀ e' ∈ 𝒥, e' ∈ (⊤ : SimpleGraph V).edgeSet ∧ e' ∉ (T G₀).edgeFinset ∧
        ¬ IsProdCordial (T G₀ ⊔ SimpleGraph.fromEdgeSet {e'}) := fun e' he' ↦ by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp (h𝒥_def ▸ he')
      obtain ⟨hφm_top, hφm_eq⟩ := hφ m (hℐ_top m hm)
      refine ⟨hφm_top, fun hmem ↦ ?_, ?_⟩
      · have hle' : SimpleGraph.fromEdgeSet {φ m} ≤ T G₀ :=
          (fromEdgeSet_singleton_le_iff hφm_top).mpr ((T G₀).mem_edgeFinset.mp hmem)
        rw [← hφm_eq, LinearOp.le_iff_le_of_bijective hbij, ← hG₀_def] at hle'
        have hm_3 : m ∈ ({s(a, b), s(a, c), s(b, c)} : Set (Sym2 V)) :=
          (SimpleGraph.edgeSet_fromEdgeSet _ ▸
            (fromEdgeSet_singleton_le_iff (hℐ_top m hm)).mp hle').1
        obtain ⟨⟨u, w⟩, hp, rfl⟩ := Finset.mem_image.mp hm
        dsimp only at hm_3; have hw_in : w ∈ s(u, w) := Sym2.mem_mk_right u w
        have hw_A₃ : w ∈ A₃ := by
          rcases hm_3 with hm_3 | hm_3 | hm_3 <;> rw [hm_3] at hw_in <;>
            rcases Sym2.mem_iff.mp hw_in with rfl | rfl <;> simp [A₃]
        exact hW₂_not w (Finset.mem_product.mp hp).2 hw_A₃
      · rw [← hφm_eq, ← map_sup]
        have hiff := stronglyPreserves_iff.mp hsp (G₀ ⊔ SimpleGraph.fromEdgeSet {m})
        rw [mem_prodCordialSet, mem_prodCordialSet] at hiff
        exact fun hpc ↦ hℐ_paw m hm (hiff.mp hpc)
    have hle4 := card_le_four_of_not_isProdCordial_sup hx12 hx1y1 hx1y2 hx2y1 hx2y2 hy12 he₃
      hzx hzy hTG₀ h𝒥_prop
    omega

private lemma not_isTwoThreeOrientable_three_disjoint [Finite V]
    {x₁ x₂ y₁ y₂ z₁ z₂ : V} (hx12 : x₁ ≠ x₂) (hx1y1 : x₁ ≠ y₁) (hx1y2 : x₁ ≠ y₂)
    (hx2y1 : x₂ ≠ y₁) (hx2y2 : x₂ ≠ y₂) (hy12 : y₁ ≠ y₂) (hz12 : z₁ ≠ z₂)
    (hz₁_ne : z₁ ≠ x₁ ∧ z₁ ≠ x₂ ∧ z₁ ≠ y₁ ∧ z₁ ≠ y₂)
    (hz₂_ne : z₂ ≠ x₁ ∧ z₂ ≠ x₂ ∧ z₂ ≠ y₁ ∧ z₂ ≠ y₂) :
    ¬ IsTwoThreeOrientable
        (SimpleGraph.fromEdgeSet ({s(x₁, x₂), s(y₁, y₂), s(z₁, z₂)} : Set (Sym2 V))) := by
  classical
  cases nonempty_fintype V
  let K := SimpleGraph.fromEdgeSet ({s(x₁, x₂), s(y₁, y₂), s(z₁, z₂)} : Set (Sym2 V))
  have hsup6 : ∀ v : V, v ∈ K.support ↔
      v = x₁ ∨ v = x₂ ∨ v = y₁ ∨ v = y₂ ∨ v = z₁ ∨ v = z₂ := fun v ↦ by
    rw [mem_support_of_fromEdgeSet (E := {s(x₁, x₂), s(y₁, y₂), s(z₁, z₂)}) (by simp [K])
      (fun s hs ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl <;> assumption)]
    simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
      Sym2.mem_iff, or_assoc]
  let f : Fin 6 → K.support := fun i ↦
    match i.1 with
    | 0 => ⟨x₁, (hsup6 x₁).mpr (Or.inl rfl)⟩
    | 1 => ⟨x₂, (hsup6 x₂).mpr (Or.inr (Or.inl rfl))⟩
    | 2 => ⟨y₁, (hsup6 y₁).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
    | 3 => ⟨y₂, (hsup6 y₂).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
    | 4 => ⟨z₁, (hsup6 z₁).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩
    | _ => ⟨z₂, (hsup6 z₂).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩
  let inv : K.support → Fin 6 := fun v ↦
    if v.1 = x₁ then 0 else if v.1 = x₂ then 1 else if v.1 = y₁ then 2 else
      if v.1 = y₂ then 3 else if v.1 = z₁ then 4 else 5
  have h3k2 : ∀ i j : Fin 6, threeK2Graph.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
      (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) := by intro i j; fin_cases i <;> fin_cases j <;> decide
  have hlr : ∀ v, f (inv v) = v := fun v ↦ by
    rcases (hsup6 v.1).mp v.2 with hv | hv | hv | hv | hv | hv <;> apply Subtype.ext <;>
      simp [f, inv, hv, hx12, hx1y1, hx1y2, hx2y1, hx2y2, hy12, hz12, hz₁_ne, hz₂_ne, Ne.symm]
  have hli : ∀ k, inv (f k) = k := fun k ↦ by
    fin_cases k <;>
      simp [f, inv, hx12, hx1y1, hx1y2, hx2y1, hx2y2, hy12, hz12, hz₁_ne, hz₂_ne, Ne.symm]
  let ψ : K.induce K.support ≃g threeK2Graph :=
    { toEquiv := ⟨inv, f, hlr, hli⟩
      map_rel_iff' := fun {u v} ↦ by
        obtain ⟨i, rfl⟩ : ∃ i, f i = u := ⟨inv u, hlr u⟩
        obtain ⟨j, rfl⟩ : ∃ j, f j = v := ⟨inv v, hlr v⟩
        simp only [Equiv.coe_fn_mk, hli, SimpleGraph.induce_adj, h3k2]
        fin_cases i <;> fin_cases j <;> dsimp [f, K] <;>
          simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
            Sym2.eq_iff] <;>
          simp [hx12, hx1y1, hx1y2, hx2y1, hx2y2, hy12, hz12, hz₁_ne, hz₂_ne, Ne.symm] }
  exact fun hO ↦ not_isTwoThreeOrientable_threeK2Graph
    ((iso_isTwoThreeOrientable_iff ψ).mp ((induce_support_isTwoThreeOrientable_iff K).mpr hO))

/-- For `6 ≤ Fintype.card V`, every bijective linear operator that strongly preserves
`(2,3)`-orientable graphs maps `2`-stars to `2`-stars. -/
theorem isTwoStar_apply_of_bijective_twoThreeOrientableSet [Fintype V] (hn : 6 ≤ Fintype.card V)
    {T : LinearOp V} (hbij : Bijective T) (hsp : StronglyPreserves T (twoThreeOrientableSet V))
    {G : SimpleGraph V} (hG : IsTwoStar G) : IsTwoStar (T G) := by
  classical
  refine isTwoStar_apply_of_no_disjoint_image hbij hG
    fun a b c x₁ x₂ y₁ y₂ hab hac hbc hx12 hx1y1 hx1y2 hx2y1 hx2y2 hy12 hTE hTF ↦ ?_
  have hle4 : #({x₁, x₂, y₁, y₂} : Finset V) ≤ 4 := by
    repeat refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    simp
  have hrem2 : 2 ≤ #(Finset.univ \ ({x₁, x₂, y₁, y₂} : Finset V)) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega
  obtain ⟨z₁, hz₁, z₂, hz₂, hz12⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < #(Finset.univ \ ({x₁, x₂, y₁, y₂} : Finset V)))
  have hz₁_ne : z₁ ≠ x₁ ∧ z₁ ≠ x₂ ∧ z₁ ≠ y₁ ∧ z₁ ≠ y₂ := by
    simpa [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] using hz₁
  have hz₂_ne : z₂ ≠ x₁ ∧ z₂ ≠ x₂ ∧ z₂ ≠ y₁ ∧ z₂ ≠ y₂ := by
    simpa [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] using hz₂
  obtain ⟨S, _, hTS⟩ := exists_invLinearOp_of_bijective hbij
  let H' := SimpleGraph.fromEdgeSet ({s(z₁, z₂)} : Set (Sym2 V))
  let H := S H'
  have hTH : T H = H' := DFunLike.congr_fun hTS H'
  obtain ⟨eH, heH, hH_eq⟩ := (isEdgeGraph_def H).mp
    ((LinearOp.isEdgeGraph_apply_iff_of_bijective hbij).mp
      (hTH.symm ▸ (isEdgeGraph_def H').mpr ⟨s(z₁, z₂), hz12, rfl⟩))
  induction eH using Sym2.inductionOn with
  | _ p q =>
    have hpq : p ≠ q := heH
    generalize hG₃_def : SimpleGraph.fromEdgeSet ({s(a, b), s(a, c), s(p, q)} : Set (Sym2 V)) = G₃
    have hTG₃ : T G₃ = SimpleGraph.fromEdgeSet {s(x₁, x₂), s(y₁, y₂), s(z₁, z₂)} := by
      rw [show G₃ = SimpleGraph.fromEdgeSet {s(a, b)} ⊔ SimpleGraph.fromEdgeSet {s(a, c)} ⊔ H by
        rw [← hG₃_def, hH_eq, fromEdgeSet_triple_eq_sup],
        map_sup, map_sup, hTE, hTF, hTH, ← fromEdgeSet_triple_eq_sup]
    have hxy_ne : s(x₁, x₂) ≠ s(y₁, y₂) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hx1y1 h1; exact hx1y2 h1]
    have hxz_ne : s(x₁, x₂) ≠ s(z₁, z₂) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩ <;>
        [exact hz₁_ne.1 h1.symm; exact hz₁_ne.2.1 h2.symm]
    have hyz_ne : s(y₁, y₂) ≠ s(z₁, z₂) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩ <;>
        [exact hz₁_ne.2.2.1 h1.symm; exact hz₁_ne.2.2.2 h2.symm]
    have hTG₃_edges : (T G₃).edgeFinset = {s(x₁, x₂), s(y₁, y₂), s(z₁, z₂)} :=
      edgeFinset_eq_of_fromEdgeSet (by rw [hTG₃]; simp) (by
        intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl <;> assumption)
    have hG₃_card : #G₃.edgeFinset = 3 := by
      rw [← LinearOp.card_edgeFinset_apply_of_bijective hbij G₃, hTG₃_edges,
        Finset.card_insert_of_notMem (by simp [hxy_ne, hxz_ne]), Finset.card_pair hyz_ne]
    have hG₃_sup_le5 : Fintype.card G₃.support ≤ 5 := by
      have hmem5 : ∀ v : G₃.support, v.1 ∈ ({a, b, c, p, q} : Finset V) := fun v ↦ by
        have hv := (mem_support_of_fromEdgeSet (E := {s(a, b), s(a, c), s(p, q)})
          (by rw [← hG₃_def]; simp) (fun s hs ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with rfl | rfl | rfl <;> assumption)).mp v.2
        rcases hv with ⟨s, hs, hvs⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢
        rcases hs with rfl | rfl | rfl <;> rcases Sym2.mem_iff.mp hvs with rfl | rfl <;> simp
      let toS5 : G₃.support → ↑({a, b, c, p, q} : Finset V) := fun v ↦ ⟨v.1, hmem5 v⟩
      have hle_coe : Fintype.card G₃.support ≤ Fintype.card ↑({a, b, c, p, q} : Finset V) :=
        Fintype.card_le_of_injective toS5 fun u w h ↦
          Subtype.ext (show (toS5 u).1 = (toS5 w).1 by rw [h])
      rw [Fintype.card_coe] at hle_coe
      refine hle_coe.trans ?_
      repeat refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      simp
    have hG₃_orient : IsTwoThreeOrientable G₃ := by
      rw [isTwoThreeOrientable_of_card_edgeFinset_eq_three_iff G₃ hG₃_card]
      rintro ⟨ψ⟩
      have h6 : Fintype.card G₃.support = 6 := by simpa using Fintype.card_congr ψ.toEquiv
      omega
    have hTG₃_not_orient : ¬ IsTwoThreeOrientable (T G₃) := by
      rw [hTG₃]
      exact not_isTwoThreeOrientable_three_disjoint hx12 hx1y1 hx1y2 hx2y1 hx2y2 hy12 hz12
        hz₁_ne hz₂_ne
    have hiff := stronglyPreserves_iff.mp hsp G₃
    rw [mem_twoThreeOrientableSet, mem_twoThreeOrientableSet] at hiff
    exact hTG₃_not_orient (hiff.mpr hG₃_orient)

/-- For `5 ≤ Fintype.card V`, every bijective linear operator strongly preserving `addCordialSet V`
is a vertex permutation. -/
theorem isVertexPermutation_of_bijective_addCordialSet [Fintype V] (hn : 5 ≤ Fintype.card V)
    {T : LinearOp V} (hbij : Bijective T) (hsp : StronglyPreserves T (addCordialSet V)) :
    IsVertexPermutation T :=
  isVertexPermutation_of_bijective_twoStar hn T hbij fun _ hG ↦
    isTwoStar_apply_of_bijective_addCordialSet hbij hsp hG

/-- For `5 ≤ Fintype.card V`, every bijective linear operator strongly preserving `prodCordialSet V`
is a vertex permutation. -/
theorem isVertexPermutation_of_bijective_prodCordialSet [Fintype V] (hn : 5 ≤ Fintype.card V)
    {T : LinearOp V} (hbij : Bijective T) (hsp : StronglyPreserves T (prodCordialSet V)) :
    IsVertexPermutation T :=
  isVertexPermutation_of_bijective_twoStar hn T hbij fun _ hG ↦
    isTwoStar_apply_of_bijective_prodCordialSet hn hbij hsp hG

/-- For `6 ≤ Fintype.card V`, every bijective linear operator strongly preserving
`twoThreeOrientableSet V` is a vertex permutation. -/
theorem isVertexPermutation_of_bijective_twoThreeOrientableSet [Fintype V] (hn : 6 ≤ Fintype.card V)
    {T : LinearOp V} (hbij : Bijective T) (hsp : StronglyPreserves T (twoThreeOrientableSet V)) :
    IsVertexPermutation T :=
  isVertexPermutation_of_bijective_twoStar (by omega) T hbij fun _ hG ↦
    isTwoStar_apply_of_bijective_twoThreeOrientableSet hn hbij hsp hG

/-! ### 4. Intended-Domain Non-Vacuity Witnesses -/

private lemma swap01_nontrivial_vertexPerm {n : ℕ} (hn : 3 ≤ n) :
    let σ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
    let T : LinearOp (Fin n) := vertexPermLinearOp σ
    T ≠ SupBotHom.id _ ∧ Bijective T ∧ IsVertexPermutation T := by
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩; let i₂ : Fin n := ⟨2, by omega⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap i₀ i₁
  let T : LinearOp (Fin n) := vertexPermLinearOp σ
  have hbij : Bijective T := ⟨fun G H hGH ↦ SimpleGraph.ext <| funext fun u ↦ funext fun v ↦ by
    simpa [T, Equiv.simpleGraph_apply] using
      congrArg (fun M : SimpleGraph (Fin n) ↦ M.Adj (σ u) (σ v)) hGH,
    fun G ↦ ⟨vertexPermLinearOp σ.symm G, by ext u v; simp [T, Equiv.simpleGraph_apply]⟩⟩
  have hne : T ≠ SupBotHom.id _ := fun heq ↦ by
    have hadj := congrArg (fun M : SimpleGraph (Fin n) ↦ M.Adj i₁ i₂)
      (DFunLike.congr_fun heq (SimpleGraph.fromEdgeSet {s(i₀, i₂)}))
    have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
    have h02 : i₀ ≠ i₂ := by simp [i₀, i₂, Fin.ext_iff]
    have h12 : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
    simp only [T, vertexPermLinearOp_apply, Equiv.simpleGraph_apply, SimpleGraph.comap_adj,
      SupBotHom.id_apply, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hadj
    rw [show σ.symm i₁ = i₀ by simp [σ],
      show σ.symm i₂ = i₂ from Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm] at hadj
    simp [h02, h01.symm, h12] at hadj
  exact ⟨hne, hbij, (isVertexPermutation_def T).mpr ⟨σ, vertexPermLinearOp_apply σ⟩⟩

/-- Non-identity vertex permutation on `Fin 5` jointly witnessing bijective strong preservation of
`addCordialSet (Fin 5)` and `prodCordialSet (Fin 5)`. -/
theorem exists_nontrivial_preserver_fin5 :
    ∃ T : LinearOp (Fin 5), T ≠ SupBotHom.id _ ∧ Bijective T ∧
      IsVertexPermutation T ∧
      StronglyPreserves T (addCordialSet (Fin 5)) ∧
      StronglyPreserves T (prodCordialSet (Fin 5)) := by
  obtain ⟨hne, hbij, hvp⟩ := swap01_nontrivial_vertexPerm (n := 5) (by omega)
  exact ⟨_, hne, hbij, hvp, hvp.stronglyPreserves_addCordialSet,
    hvp.stronglyPreserves_prodCordialSet⟩

/-- Non-identity vertex permutation on `Fin 6` jointly witnessing bijective strong preservation of
`twoThreeOrientableSet (Fin 6)`. -/
theorem exists_nontrivial_preserver_fin6 :
    ∃ T : LinearOp (Fin 6), T ≠ SupBotHom.id _ ∧ Bijective T ∧
      IsVertexPermutation T ∧
      StronglyPreserves T (twoThreeOrientableSet (Fin 6)) := by
  obtain ⟨hne, hbij, hvp⟩ := swap01_nontrivial_vertexPerm (n := 6) (by omega)
  exact ⟨_, hne, hbij, hvp, hvp.stronglyPreserves_twoThreeOrientableSet⟩

end TwoStarPreservation

end Papers.arxiv_2408_13853
