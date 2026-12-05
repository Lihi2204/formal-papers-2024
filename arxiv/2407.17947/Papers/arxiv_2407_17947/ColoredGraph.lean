module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Berkholz, Moritz Lichter, Harry
   Vinall-Smeeth, "Supercritical Size-Width Tree-Like Resolution Trade-Offs for Graph
   Isomorphism", arXiv:2407.17947, https://arxiv.org/abs/2407.17947. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.FirstOrder.FiniteVariable.Hintikka
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod

/-!
# Colored Graphs, Twinned Graphs, Finite-Variable Logic, and Pebble Games with Blocking

This module defines vertex-colored simple graphs, colored graph isomorphisms, color class size,
connected twins, the twinned graph construction `X(G)`, finite-variable first-order logic
`L_{k, r}` on colored graphs, the standard `k`-pebble game (bridging to
`CslibFrontier.Logics.FirstOrder.FiniteVariable`), and the `k`-pebble game with blocking from
Sections 2–4 of Christoph Berkholz, Moritz Lichter, and Harry Vinall-Smeeth, *Supercritical
Size-Width Tree-Like Resolution Trade-Offs for Graph Isomorphism* (`arXiv:2407.17947`).

## Main definitions

- `Papers.arxiv_2407_17947.ColoredGraph`: vertex-colored simple graph `(V, E, χ)`.
- `Papers.arxiv_2407_17947.ColoredGraph.Iso`: isomorphism of colored graphs.
- `Papers.arxiv_2407_17947.ColoredGraph.twinned`: the twinned graph `X(G)` on `V × Bool`.
- `Papers.arxiv_2407_17947.coloredGraphLang`: relational first-order language of colored graphs.
- `Papers.arxiv_2407_17947.FOEquiv`: `k`-variable rank-`r` first-order equivalence `G ≃^{k,r} H`.
- `Papers.arxiv_2407_17947.PebblePos`, `Papers.arxiv_2407_17947.SpoilerPebbleWins`,
  `Papers.arxiv_2407_17947.DuplicatorPebbleWins`: standard `r`-round `k`-pebble game.
- `Papers.arxiv_2407_17947.BlockingPos`, `Papers.arxiv_2407_17947.IsPartialIsoWithBlocking`,
  `Papers.arxiv_2407_17947.SpoilerBlockingWins`, `Papers.arxiv_2407_17947.BlockingEquiv`:
  the `k`-pebble game with blocking (`G ≃_B^{k,r} H`).

## Main results

- `Papers.arxiv_2407_17947.foEquiv_iff_duplicatorPebbleWins`: equivalence of `L_{k,r}`-equivalence
  and Duplicator winning the `r`-round `k`-pebble game (Part `(1) ↔ (2)` of Theorem
  `thm: logic_equiv`), proved via `Cslib.Logic.FO.pebbleWins_iff_forall_realize_iff`.
- `Papers.arxiv_2407_17947.BlockingEquiv.of_subset`: lifting pebbles preserves Duplicator's win.
- `Papers.arxiv_2407_17947.ColoredGraph.twinned_colorClassSize`: `X(G)` doubles color class sizes.
-/

public section

namespace Papers.arxiv_2407_17947

open FirstOrder Language Cslib.Logic.FO

/-! ### Colored graphs -/

/-- A vertex-colored simple graph `(V, E, χ)` with vertex coloring `χ : V → ℕ`. -/
@[ext]
structure ColoredGraph (V : Type*) where
  /-- The underlying simple graph. -/
  graph : SimpleGraph V
  /-- The vertex coloring `V → ℕ`. -/
  color : V → ℕ

namespace ColoredGraph

variable {V W U : Type*}

/-- Convenience predicate for adjacency in a colored graph. -/
@[expose] def Adj (G : ColoredGraph V) (u v : V) : Prop :=
  G.graph.Adj u v

/-- Characterization of adjacency in a colored graph. -/
theorem adj_iff {G : ColoredGraph V} {u v : V} : G.Adj u v ↔ G.graph.Adj u v :=
  Iff.rfl

/-- Adjacency in a colored graph is irreflexive. -/
theorem adj_irrefl (G : ColoredGraph V) (u : V) : ¬ G.Adj u u :=
  G.graph.loopless.irrefl u

/-- Adjacency in a colored graph is symmetric. -/
theorem adj_symm (G : ColoredGraph V) {u v : V} (h : G.Adj u v) : G.Adj v u :=
  G.graph.symm.symm _ _ h

/-- Adjacent vertices in a colored graph are distinct. -/
theorem ne_of_adj (G : ColoredGraph V) {u v : V} (h : G.Adj u v) : u ≠ v :=
  G.graph.ne_of_adj h

/-- A colored graph is ordered if its vertex coloring is injective. -/
def IsOrdered (G : ColoredGraph V) : Prop :=
  Function.Injective G.color

/-- The color class of color `c` in a finite colored graph. -/
noncomputable def colorClass [Fintype V] (G : ColoredGraph V) (c : ℕ) : Finset V :=
  Finset.univ.filter (fun v ↦ G.color v = c)

/-- Membership characterization for `colorClass`. -/
theorem mem_colorClass [Fintype V] (G : ColoredGraph V) {c : ℕ} {v : V} :
    v ∈ G.colorClass c ↔ G.color v = c := by
  simp [colorClass]

/-- The maximal cardinality of a color class of `G` (or `0` if `V` is empty). -/
noncomputable def colorClassSize [Fintype V] (G : ColoredGraph V) : ℕ :=
  Finset.univ.sup (fun v : V ↦ (G.colorClass (G.color v)).card)

/-- Every color class has cardinality at most `G.colorClassSize`. -/
theorem card_colorClass_le_colorClassSize [Fintype V] (G : ColoredGraph V) (c : ℕ) :
    (G.colorClass c).card ≤ G.colorClassSize := by
  by_cases hne : (G.colorClass c).Nonempty
  · obtain ⟨v, hv⟩ := hne
    rw [mem_colorClass] at hv
    rw [← hv]
    exact Finset.le_sup (f := fun u : V ↦ (G.colorClass (G.color u)).card) (Finset.mem_univ v)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- Bound on `colorClassSize` from a uniform upper bound on all color classes. -/
theorem colorClassSize_le [Fintype V] (G : ColoredGraph V) {b : ℕ}
    (hb : ∀ c, (G.colorClass c).card ≤ b) : G.colorClassSize ≤ b := by
  exact Finset.sup_le fun v _ ↦ hb (G.color v)

/-- If every vertex has color class size `b` and `V` is nonempty, `G.colorClassSize = b`. -/
theorem colorClassSize_eq_of_const [Fintype V] [Nonempty V] (G : ColoredGraph V) {b : ℕ}
    (hb : ∀ v : V, (G.colorClass (G.color v)).card = b) : G.colorClassSize = b := by
  apply le_antisymm
  · exact Finset.sup_le fun v _ ↦ (hb v).le
  · obtain ⟨v⟩ := ‹Nonempty V›
    rw [← hb v]
    exact Finset.le_sup (f := fun u : V ↦ (G.colorClass (G.color u)).card) (Finset.mem_univ v)

/-- An isomorphism between two colored graphs: a graph isomorphism preserving vertex colors. -/
structure Iso (G : ColoredGraph V) (H : ColoredGraph W) where
  /-- The underlying bijection of vertex sets. -/
  toEquiv : V ≃ W
  /-- Preservation and reflection of adjacency. -/
  map_adj_iff' : ∀ {u v : V}, H.Adj (toEquiv u) (toEquiv v) ↔ G.Adj u v
  /-- Preservation of vertex colors. -/
  map_color' : ∀ u : V, H.color (toEquiv u) = G.color u

/-- Reflexivity of colored graph isomorphism. -/
def Iso.refl (G : ColoredGraph V) : Iso G G where
  toEquiv := Equiv.refl V
  map_adj_iff' := Iff.rfl
  map_color' _ := rfl

/-- Underlying equivalence of `Iso.refl`. -/
@[simp] theorem Iso.refl_toEquiv (G : ColoredGraph V) :
    (Iso.refl G).toEquiv = Equiv.refl V := by
  rw [Iso.refl]

/-- Symmetry of colored graph isomorphism. -/
def Iso.symm {G : ColoredGraph V} {H : ColoredGraph W} (e : Iso G H) : Iso H G where
  toEquiv := e.toEquiv.symm
  map_adj_iff' {u v} := by
    have h := e.map_adj_iff' (u := e.toEquiv.symm u) (v := e.toEquiv.symm v)
    simp only [Equiv.apply_symm_apply] at h
    exact h.symm
  map_color' u := by
    have h := e.map_color' (e.toEquiv.symm u)
    simp only [Equiv.apply_symm_apply] at h
    exact h.symm

/-- Transitivity of colored graph isomorphism. -/
def Iso.trans {G : ColoredGraph V} {H : ColoredGraph W} {K : ColoredGraph U}
    (e₁ : Iso G H) (e₂ : Iso H K) : Iso G K where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_adj_iff' := (e₂.map_adj_iff').trans e₁.map_adj_iff'
  map_color' u := (e₂.map_color' (e₁.toEquiv u)).trans (e₁.map_color' u)

/-- Underlying equivalence of `Iso.trans`. -/
@[simp] theorem Iso.trans_toEquiv {G : ColoredGraph V} {H : ColoredGraph W} {K : ColoredGraph U}
    (e₁ : Iso G H) (e₂ : Iso H K) :
    (e₁.trans e₂).toEquiv = e₁.toEquiv.trans e₂.toEquiv := by
  rw [Iso.trans]

/-- Distinct vertices `u, v` are twins if they have the same neighbors outside `{u, v}`. -/
def AreTwins (G : ColoredGraph V) (u v : V) : Prop :=
  u ≠ v ∧ ∀ w : V, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w)

/-- Distinct vertices `u, v` are connected twins if they are adjacent twins. -/
def AreConnectedTwins (G : ColoredGraph V) (u v : V) : Prop :=
  G.AreTwins u v ∧ G.Adj u v

/-- A colored graph has no connected twins. -/
def NoConnectedTwins (G : ColoredGraph V) : Prop :=
  ∀ u v : V, ¬ G.AreConnectedTwins u v

/-- Characterization of `NoConnectedTwins`. -/
theorem noConnectedTwins_iff (G : ColoredGraph V) :
    G.NoConnectedTwins ↔
      ∀ u v : V, ¬ ((u ≠ v ∧ ∀ w : V, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w)) ∧ G.Adj u v) :=
  Iff.rfl

/-! ### The twinned graph construction `X(G)` (Section 4) -/

/-- The twinned graph `X(G)` replaces every vertex `u ∈ V` by a pair of connected twins
`(u, false)` and `(u, true)` inheriting the color of `u`. -/
def twinned (G : ColoredGraph V) : ColoredGraph (V × Bool) where
  graph :=
    { Adj := fun x y ↦ G.Adj x.1 y.1 ∨ (x.1 = y.1 ∧ x.2 ≠ y.2)
      symm := ⟨fun _ _ h ↦ by
        rcases h with h | ⟨h1, h2⟩
        · exact Or.inl (G.adj_symm h)
        · exact Or.inr ⟨h1.symm, h2.symm⟩⟩
      loopless := ⟨fun x h ↦ by
        rcases h with h | ⟨_, h2⟩
        · exact G.adj_irrefl x.1 h
        · exact h2 rfl⟩ }
  color x := G.color x.1

/-- Adjacency characterization in the twinned graph `X(G)`. -/
theorem twinned_adj_iff (G : ColoredGraph V) (x y : V × Bool) :
    G.twinned.Adj x y ↔ G.Adj x.1 y.1 ∨ (x.1 = y.1 ∧ x.2 ≠ y.2) :=
  Iff.rfl

/-- Color of a vertex in the twinned graph `X(G)`. -/
@[simp] theorem twinned_color (G : ColoredGraph V) (x : V × Bool) :
    G.twinned.color x = G.color x.1 := by
  rw [twinned]

/-- Flip a vertex in `X(G)` to its twin partner (`û`). -/
@[expose] def twinFlip {V : Type*} (x : V × Bool) : V × Bool :=
  (x.1, !x.2)

/-- `twinFlip` is an involution. -/
@[simp] theorem twinFlip_twinFlip (x : V × Bool) : twinFlip (twinFlip x) = x := by
  simp [twinFlip]

/-- `twinFlip x` is distinct from `x`. -/
theorem twinFlip_ne (x : V × Bool) : twinFlip x ≠ x := by
  intro h
  have := congrArg Prod.snd h
  cases hx : x.2 <;> simp [twinFlip, hx] at this

/-- Every vertex and its twin partner are adjacent in `X(G)`. -/
theorem twinned_adj_twinFlip (G : ColoredGraph V) (x : V × Bool) :
    G.twinned.Adj x (twinFlip x) :=
  Or.inr ⟨rfl, by cases hx : x.2 <;> simp [twinFlip, hx]⟩

/-- The color class of `c` in `X(G)` has twice the cardinality of that in `G`. -/
theorem card_twinned_colorClass [Fintype V] (G : ColoredGraph V) (c : ℕ) :
    (G.twinned.colorClass c).card = 2 * (G.colorClass c).card := by
  classical
  have h : G.twinned.colorClass c = G.colorClass c ×ˢ (Finset.univ : Finset Bool) := by
    ext ⟨v, b⟩
    simp [mem_colorClass]
  rw [h, Finset.card_product, Finset.card_univ, Fintype.card_bool, Nat.mul_comm]

/-- The color class size of `X(G)` is `2 * G.colorClassSize`. -/
theorem twinned_colorClassSize [Fintype V] (G : ColoredGraph V) :
    G.twinned.colorClassSize = 2 * G.colorClassSize := by
  classical
  apply le_antisymm
  · apply colorClassSize_le
    intro c
    rw [card_twinned_colorClass]
    exact Nat.mul_le_mul_left 2 (G.card_colorClass_le_colorClassSize c)
  · by_cases hne : Nonempty V
    · have : Nonempty V := hne
      obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_sup (s := (Finset.univ : Finset V))
        Finset.univ_nonempty (fun u ↦ (G.colorClass (G.color u)).card)
      have hle : 2 * (G.colorClass (G.color u)).card ≤ G.twinned.colorClassSize := by
        rw [← card_twinned_colorClass]
        exact G.twinned.card_colorClass_le_colorClassSize (G.color u)
      simpa [colorClassSize, hu] using hle
    · have : IsEmpty V := not_nonempty_iff.mp hne
      simp [colorClassSize]

/-- An isomorphism `G ≃ H` lifts to an isomorphism `X(G) ≃ X(H)`. -/
def Iso.twinned {G : ColoredGraph V} {H : ColoredGraph W} (e : Iso G H) :
    Iso G.twinned H.twinned where
  toEquiv := e.toEquiv.prodCongr (Equiv.refl Bool)
  map_adj_iff' {x y} := by
    simp only [twinned_adj_iff, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_fst,
      Prod.map_snd, e.map_adj_iff', e.toEquiv.injective.eq_iff]
  map_color' x := by
    simp [e.map_color']

/-- If `X(G) ≃ X(H)` and neither `G` nor `H` has connected twins, then `G ≃ H`. -/
theorem nonempty_iso_of_twinned_iso {G : ColoredGraph V} {H : ColoredGraph W}
    (hG : G.NoConnectedTwins) (hH : H.NoConnectedTwins)
    (e : Iso G.twinned H.twinned) : Nonempty (Iso G H) := by
  classical
  have htwin : ∀ u : V, (e.toEquiv (u, false)).1 = (e.toEquiv (u, true)).1 := by
    intro u
    by_contra hne
    set x := e.toEquiv (u, false)
    set y := e.toEquiv (u, true)
    have hadjX : H.twinned.Adj x y := e.map_adj_iff'.2 (Or.inr ⟨rfl, Bool.false_ne_true⟩)
    have hadjH : H.Adj x.1 y.1 := by
      rcases hadjX with h | ⟨h1, _⟩
      · exact h
      · exact absurd h1 hne
    have htwH : H.AreConnectedTwins x.1 y.1 := by
      refine ⟨⟨hne, fun w hwx hwy ↦ ?_⟩, hadjH⟩
      set z := e.toEquiv.symm (w, false)
      have hz_ne_f : z ≠ (u, false) := fun h ↦ hwx (by
        have := congrArg (Prod.fst ∘ e.toEquiv) h
        simpa [z, x] using this)
      have hz_ne_t : z ≠ (u, true) := fun h ↦ hwy (by
        have := congrArg (Prod.fst ∘ e.toEquiv) h
        simpa [z, y] using this)
      have hzu : z.1 ≠ u := by
        intro h1
        cases hz2 : z.2
        · exact hz_ne_f (Prod.ext h1 hz2)
        · exact hz_ne_t (Prod.ext h1 hz2)
      have h1 : H.Adj x.1 w ↔ G.twinned.Adj (u, false) z := by
        have := e.map_adj_iff' (u := (u, false)) (v := z)
        simp only [z, Equiv.apply_symm_apply] at this
        rw [← this, twinned_adj_iff]
        exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨heq, _⟩ ↦ absurd heq.symm hwx⟩
      have h2 : H.Adj y.1 w ↔ G.twinned.Adj (u, true) z := by
        have := e.map_adj_iff' (u := (u, true)) (v := z)
        simp only [z, Equiv.apply_symm_apply] at this
        rw [← this, twinned_adj_iff]
        exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨heq, _⟩ ↦ absurd heq.symm hwy⟩
      rw [h1, h2, twinned_adj_iff, twinned_adj_iff]
      have hne' : u ≠ z.1 := hzu.symm
      simp [hne']
    exact hH x.1 y.1 htwH
  have htwinInv : ∀ w : W, (e.toEquiv.symm (w, false)).1 = (e.toEquiv.symm (w, true)).1 := by
    intro w
    by_contra hne
    set x := e.toEquiv.symm (w, false)
    set y := e.toEquiv.symm (w, true)
    have hadjX : G.twinned.Adj x y := by
      rw [← e.map_adj_iff']
      simp only [x, y, Equiv.apply_symm_apply]
      exact Or.inr ⟨rfl, Bool.false_ne_true⟩
    have hadjG : G.Adj x.1 y.1 := by
      rcases hadjX with h | ⟨h1, _⟩
      · exact h
      · exact absurd h1 hne
    refine hG x.1 y.1 ⟨⟨hne, fun z hzx hzy ↦ ?_⟩, hadjG⟩
    set q := e.toEquiv (z, false)
    have hqw : q.1 ≠ w := by
      intro h1
      cases hq2 : q.2
      · have : (z, false) = x := by
          apply e.toEquiv.injective
          simp only [x, Equiv.apply_symm_apply]
          exact Prod.ext h1 hq2
        exact hzx (congrArg Prod.fst this)
      · have : (z, false) = y := by
          apply e.toEquiv.injective
          simp only [y, Equiv.apply_symm_apply]
          exact Prod.ext h1 hq2
        exact hzy (congrArg Prod.fst this)
    have h1 : G.Adj x.1 z ↔ H.twinned.Adj (w, false) q := by
      have := e.map_adj_iff' (u := x) (v := (z, false))
      simp only [x, Equiv.apply_symm_apply] at this
      rw [this, twinned_adj_iff]
      exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨heq, _⟩ ↦ absurd heq.symm hzx⟩
    have h2 : G.Adj y.1 z ↔ H.twinned.Adj (w, true) q := by
      have := e.map_adj_iff' (u := y) (v := (z, false))
      simp only [y, Equiv.apply_symm_apply] at this
      rw [this, twinned_adj_iff]
      exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨heq, _⟩ ↦ absurd heq.symm hzy⟩
    rw [h1, h2, twinned_adj_iff, twinned_adj_iff]
    simp [hqw.symm]
  let f : V → W := fun u ↦ (e.toEquiv (u, false)).1
  let g : W → V := fun w ↦ (e.toEquiv.symm (w, false)).1
  have hfg : ∀ w, f (g w) = w := by
    intro w
    dsimp [f, g]
    cases hb : (e.toEquiv.symm (w, false)).2
    · have hpair : ((e.toEquiv.symm (w, false)).1, false) = e.toEquiv.symm (w, false) :=
        Prod.ext rfl hb.symm
      rw [hpair, Equiv.apply_symm_apply]
    · rw [htwin]
      have hpair : ((e.toEquiv.symm (w, false)).1, true) = e.toEquiv.symm (w, false) :=
        Prod.ext rfl hb.symm
      rw [hpair, Equiv.apply_symm_apply]
  have hgf : ∀ u, g (f u) = u := by
    intro u
    dsimp [f, g]
    cases hb : (e.toEquiv (u, false)).2
    · have hpair : ((e.toEquiv (u, false)).1, false) = e.toEquiv (u, false) :=
        Prod.ext rfl hb.symm
      rw [hpair, Equiv.symm_apply_apply]
    · rw [htwinInv]
      have hpair : ((e.toEquiv (u, false)).1, true) = e.toEquiv (u, false) :=
        Prod.ext rfl hb.symm
      rw [hpair, Equiv.symm_apply_apply]
  refine ⟨⟨⟨f, g, hgf, hfg⟩, ?_, ?_⟩⟩
  · intro u v
    by_cases huv : u = v
    · subst huv
      simp [adj_irrefl]
    · have hne : f u ≠ f v := fun h ↦ huv (by simpa [hgf] using congrArg g h)
      have := e.map_adj_iff' (u := (u, false)) (v := (v, false))
      simp only [twinned_adj_iff] at this
      have hL : (H.Adj (f u) (f v) ∨
          f u = f v ∧ (e.toEquiv (u, false)).2 ≠ (e.toEquiv (v, false)).2) ↔
          H.Adj (f u) (f v) := by
        simp [hne]
      have hR : (G.Adj u v ∨ u = v ∧ false ≠ false) ↔ G.Adj u v := by
        simp [huv]
      exact hL.symm.trans (this.trans hR)
  · intro u
    exact e.map_color' (u, false)

end ColoredGraph

/-! ### First-order language of colored graphs and `FO^k` equivalence -/

/-- The relational first-order language of graphs colored by a color type `C`:
one binary edge relation `adj` and one unary color predicate `col c` for each `c : C`. -/
inductive ColoredGraphRel (C : Type*) : ℕ → Type _
  /-- The binary adjacency relation. -/
  | adj : ColoredGraphRel C 2
  /-- The unary predicate asserting a vertex has color `c`. -/
  | col (c : C) : ColoredGraphRel C 1

/-- The first-order language of `C`-colored graphs. -/
abbrev coloredGraphLang.{u} (C : Type u) : Language.{0, u} :=
  ⟨fun _ ↦ PEmpty.{1}, ColoredGraphRel C⟩

/-- `coloredGraphLang C` has no nullary relation symbols. -/
instance isEmpty_coloredGraphLang_relations_zero (C : Type*) :
    IsEmpty ((coloredGraphLang C).Relations 0) :=
  ⟨fun r ↦ nomatch r⟩

/-- `coloredGraphLang C` has finitely many relation symbols whenever `C` is finite. -/
instance finite_coloredGraphLang_relations (C : Type*) [Finite C] :
    Finite (Σ l, (coloredGraphLang C).Relations l) := by
  refine Finite.of_surjective
    (fun x : Option C ↦ match x with
      | none => (⟨2, ColoredGraphRel.adj⟩ : Σ l, (coloredGraphLang C).Relations l)
      | some c => ⟨1, ColoredGraphRel.col c⟩) ?_
  rintro ⟨l, r⟩
  cases r with
  | adj => exact ⟨none, rfl⟩
  | col c => exact ⟨some c, rfl⟩

/-- Interpret a colored graph `G` as a `coloredGraphLang ℕ`-structure. -/
@[instance_reducible] def ColoredGraph.toStructure {V : Type*} (G : ColoredGraph V) :
    (coloredGraphLang ℕ).Structure V where
  funMap f _ := PEmpty.elim f
  RelMap {n} r x :=
    match r with
    | .adj => G.Adj (x 0) (x 1)
    | .col c => G.color (x 0) = c

/-- Interpret a colored graph `G` as a `coloredGraphLang C`-structure for a finite subset
`C : Finset ℕ` of colors. -/
@[instance_reducible] def ColoredGraph.toFinStructure {V : Type*} (G : ColoredGraph V)
    (C : Finset ℕ) : (coloredGraphLang C).Structure V where
  funMap f _ := PEmpty.elim f
  RelMap {n} r x :=
    match r with
    | .adj => G.Adj (x 0) (x 1)
    | .col c => G.color (x 0) = c.1

/-- Two colored graphs `G, H` are `L_{k, r}`-equivalent (`G ≃^{k, r} H`) if they satisfy the same
`k`-variable first-order sentences of quantifier rank at most `r` over `coloredGraphLang ℕ`. -/
def FOEquiv {V W : Type*} (k r : ℕ) (G : ColoredGraph V) (H : ColoredGraph W) : Prop :=
  ∀ (φ : FiniteVariable.Formula (coloredGraphLang ℕ) k),
    φ.quantifierRank ≤ r → φ.freeVars = ∅ →
      ∀ (a : Fin k → V) (b : Fin k → W),
        (let _ := G.toStructure; φ.Realize a) ↔ (let _ := H.toStructure; φ.Realize b)

/-- Two colored graphs `G, H` are `L_k`-equivalent (`G ≃^k H`) if they are `L_{k, r}`-equivalent
for every `r : ℕ`. -/
def FOEquivAll {V W : Type*} (k : ℕ) (G : ColoredGraph V) (H : ColoredGraph W) : Prop :=
  ∀ r : ℕ, FOEquiv k r G H

/-! ### Standard `k`-pebble game on colored graphs -/

/-- A position in the `k`-pebble game on colored graphs `G` and `H`: a partial map from `Fin k`
to `V × W` represented by `Fin k → Option (V × W)`. -/
abbrev PebblePos (k : ℕ) (V W : Type*) := Fin k → Option (V × W)

/-- The initial empty pebble position. -/
@[expose] def PebblePos.empty {k : ℕ} {V W : Type*} : PebblePos k V W :=
  fun _ ↦ none

/-- Evaluation of the empty pebble position at any pebble index. -/
theorem PebblePos.empty_apply {k : ℕ} {V W : Type*} (i : Fin k) :
    PebblePos.empty (k := k) (V := V) (W := W) i = none :=
  rfl

/-- Update pebble `p` to `(u, v)`. -/
@[expose] def PebblePos.place {k : ℕ} {V W : Type*} (P : PebblePos k V W) (p : Fin k)
    (u : V) (v : W) : PebblePos k V W :=
  Function.update P p (some (u, v))

/-- Evaluation of `PebblePos.place` at a pebble index. -/
theorem PebblePos.place_apply {k : ℕ} {V W : Type*} (P : PebblePos k V W) (p : Fin k)
    (u : V) (v : W) (i : Fin k) :
    (P.place p u v) i = Function.update P p (some (u, v)) i :=
  rfl

/-- Remove pebble `p`. -/
@[expose] def PebblePos.remove {k : ℕ} {V W : Type*} (P : PebblePos k V W) (p : Fin k) :
    PebblePos k V W :=
  Function.update P p none

/-- Evaluation of `PebblePos.remove` at a pebble index. -/
theorem PebblePos.remove_apply {k : ℕ} {V W : Type*} (P : PebblePos k V W) (p i : Fin k) :
    (P.remove p) i = Function.update P p none i :=
  rfl

/-- A pebble position induces a partial isomorphism between colored graphs `G` and `H`. -/
def IsPartialIso {k : ℕ} {V W : Type*} (G : ColoredGraph V) (H : ColoredGraph W)
    (P : PebblePos k V W) : Prop :=
  (∀ i u v, P i = some (u, v) → G.color u = H.color v) ∧
  (∀ i j u₁ v₁ u₂ v₂, P i = some (u₁, v₁) → P j = some (u₂, v₂) →
    (u₁ = u₂ ↔ v₁ = v₂) ∧ (G.Adj u₁ u₂ ↔ H.Adj v₁ v₂))

/-- Characterization of `IsPartialIso`. -/
theorem isPartialIso_iff {k : ℕ} {V W : Type*} {G : ColoredGraph V} {H : ColoredGraph W}
    {P : PebblePos k V W} :
    IsPartialIso G H P ↔
      (∀ i u v, P i = some (u, v) → G.color u = H.color v) ∧
      (∀ i j u₁ v₁ u₂ v₂, P i = some (u₁, v₁) → P j = some (u₂, v₂) →
        (u₁ = u₂ ↔ v₁ = v₂) ∧ (G.Adj u₁ u₂ ↔ H.Adj v₁ v₂)) :=
  Iff.rfl

/-- Color preservation extracted from `IsPartialIso`. -/
theorem IsPartialIso.color_eq {k : ℕ} {V W : Type*} {G : ColoredGraph V} {H : ColoredGraph W}
    {P : PebblePos k V W} (h : IsPartialIso G H P) {i : Fin k} {u : V} {v : W}
    (hi : P i = some (u, v)) : G.color u = H.color v :=
  h.1 i u v hi

/-- Pairwise equality and adjacency preservation extracted from `IsPartialIso`. -/
theorem IsPartialIso.pair_iff {k : ℕ} {V W : Type*} {G : ColoredGraph V} {H : ColoredGraph W}
    {P : PebblePos k V W} (h : IsPartialIso G H P) {i j : Fin k} {u₁ u₂ : V} {v₁ v₂ : W}
    (hi : P i = some (u₁, v₁)) (hj : P j = some (u₂, v₂)) :
    (u₁ = u₂ ↔ v₁ = v₂) ∧ (G.Adj u₁ u₂ ↔ H.Adj v₁ v₂) :=
  h.2 i j u₁ v₁ u₂ v₂ hi hj

/-- The empty position is always a partial isomorphism. -/
theorem isPartialIso_empty {k : ℕ} {V W : Type*} (G : ColoredGraph V) (H : ColoredGraph W) :
    IsPartialIso G H (PebblePos.empty (k := k)) :=
  ⟨fun _ _ _ h ↦ by simp [PebblePos.empty] at h,
   fun _ _ _ _ _ _ h ↦ by simp [PebblePos.empty] at h⟩

/-- Duplicator wins the `r`-round `k`-pebble game on `G, H` from position `P`. -/
def DuplicatorPebbleWins {k : ℕ} {V W : Type*} (G : ColoredGraph V) (H : ColoredGraph W) :
    ℕ → PebblePos k V W → Prop
  | 0, P => IsPartialIso G H P
  | r + 1, P => IsPartialIso G H P ∧
      (∀ (p : Fin k) (u : V), ∃ v : W, DuplicatorPebbleWins G H r (P.place p u v)) ∧
      (∀ (p : Fin k) (v : W), ∃ u : V, DuplicatorPebbleWins G H r (P.place p u v))

/-- Spoiler wins the `r`-round `k`-pebble game on `G, H` from position `P`. -/
def SpoilerPebbleWins {k : ℕ} {V W : Type*} (G : ColoredGraph V) (H : ColoredGraph W)
    (r : ℕ) (P : PebblePos k V W) : Prop :=
  ¬ DuplicatorPebbleWins G H r P

/-- Characterization of `SpoilerPebbleWins`. -/
theorem spoilerPebbleWins_iff {k : ℕ} {V W : Type*} {G : ColoredGraph V} {H : ColoredGraph W}
    {r : ℕ} {P : PebblePos k V W} :
    SpoilerPebbleWins G H r P ↔ ¬ DuplicatorPebbleWins G H r P :=
  Iff.rfl

/-- Characterization of `DuplicatorPebbleWins` at `0` rounds. -/
theorem duplicatorPebbleWins_zero {k : ℕ} {V W : Type*} {G : ColoredGraph V}
    {H : ColoredGraph W} {P : PebblePos k V W} :
    DuplicatorPebbleWins G H 0 P ↔ IsPartialIso G H P :=
  Iff.rfl

/-- Characterization of `DuplicatorPebbleWins` at `r + 1` rounds. -/
theorem duplicatorPebbleWins_succ {k : ℕ} {V W : Type*} {G : ColoredGraph V}
    {H : ColoredGraph W} {r : ℕ} {P : PebblePos k V W} :
    DuplicatorPebbleWins G H (r + 1) P ↔
      IsPartialIso G H P ∧
      (∀ (p : Fin k) (u : V), ∃ v : W, DuplicatorPebbleWins G H r (P.place p u v)) ∧
      (∀ (p : Fin k) (v : W), ∃ u : V, DuplicatorPebbleWins G H r (P.place p u v)) :=
  Iff.rfl

/-- Every Duplicator-winning pebble position is a partial isomorphism. -/
theorem DuplicatorPebbleWins.partialIso {k : ℕ} {V W : Type*} {G : ColoredGraph V}
    {H : ColoredGraph W} {r : ℕ} {P : PebblePos k V W}
    (h : DuplicatorPebbleWins G H r P) : IsPartialIso G H P := by
  cases r with
  | zero => exact h
  | succ _ => exact h.1

/-- Extracting Duplicator's response to a move in `G`. -/
theorem DuplicatorPebbleWins.moveLeft {k : ℕ} {V W : Type*} {G : ColoredGraph V}
    {H : ColoredGraph W} {r : ℕ} {P : PebblePos k V W}
    (h : DuplicatorPebbleWins G H (r + 1) P) (p : Fin k) (u : V) :
    ∃ v : W, DuplicatorPebbleWins G H r (P.place p u v) :=
  h.2.1 p u

/-- Extracting Duplicator's response to a move in `H`. -/
theorem DuplicatorPebbleWins.moveRight {k : ℕ} {V W : Type*} {G : ColoredGraph V}
    {H : ColoredGraph W} {r : ℕ} {P : PebblePos k V W}
    (h : DuplicatorPebbleWins G H (r + 1) P) (p : Fin k) (v : W) :
    ∃ u : V, DuplicatorPebbleWins G H r (P.place p u v) :=
  h.2.2 p v

/-- Winning `n` rounds implies winning `m ≤ n` rounds. -/
theorem DuplicatorPebbleWins.mono {k : ℕ} {V W : Type*} {G : ColoredGraph V}
    {H : ColoredGraph W} : ∀ {m n : ℕ} {P : PebblePos k V W},
      m ≤ n → DuplicatorPebbleWins G H n P → DuplicatorPebbleWins G H m P
  | 0, 0, _, _, h => h
  | 0, _ + 1, _, _, h => h.1
  | _ + 1, 0, _, hmn, _ => absurd hmn (by omega)
  | m + 1, n + 1, _, hmn, ⟨hp, hf, hb⟩ =>
    ⟨hp, fun p u ↦ (hf p u).imp fun _ hv ↦ hv.mono (by omega),
         fun p v ↦ (hb p v).imp fun _ hu ↦ hu.mono (by omega)⟩

/-- Subposition relation for pebble positions: `P₁ ⊆ P₂` if every placed pebble of `P₁`
appears identically in `P₂`. -/
def PebblePos.SubPos {k : ℕ} {V W : Type*} (P₁ P₂ : PebblePos k V W) : Prop :=
  ∀ i x, P₁ i = some x → P₂ i = some x

/-- Characterization of `PebblePos.SubPos`. -/
theorem PebblePos.subPos_iff {k : ℕ} {V W : Type*} {P₁ P₂ : PebblePos k V W} :
    P₁.SubPos P₂ ↔ ∀ i x, P₁ i = some x → P₂ i = some x :=
  Iff.rfl

/-- Applying `PebblePos.SubPos` at a placed pebble. -/
theorem PebblePos.SubPos.apply {k : ℕ} {V W : Type*} {P₁ P₂ : PebblePos k V W}
    (h : P₁.SubPos P₂) {i : Fin k} {x : V × W} (hi : P₁ i = some x) : P₂ i = some x :=
  h i x hi

/-- Placing a pebble into an unplaced slot yields a super-position. -/
theorem PebblePos.subPos_place_of_none {k : ℕ} {V W : Type*} {P : PebblePos k V W} {p : Fin k}
    (hp : P p = none) (u : V) (v : W) : P.SubPos (P.place p u v) := by
  intro i x hi
  have hip : i ≠ p := fun h ↦ by rw [h, hp] at hi; simp at hi
  simpa [PebblePos.place, Function.update_of_ne hip] using hi

/-- `IsPartialIso` is downward-closed under `SubPos`. -/
theorem IsPartialIso.of_subPos {k : ℕ} {V W : Type*} {G : ColoredGraph V}
    {H : ColoredGraph W} {P₁ P₂ : PebblePos k V W} (hsub : P₁.SubPos P₂)
    (h : IsPartialIso G H P₂) : IsPartialIso G H P₁ :=
  ⟨fun i u v hi ↦ h.1 i u v (hsub i (u, v) hi),
   fun i j u₁ v₁ u₂ v₂ hi hj ↦ h.2 i j u₁ v₁ u₂ v₂ (hsub i _ hi) (hsub j _ hj)⟩

/-- `SubPos` is preserved by placing the same pebble pair at index `p`. -/
theorem PebblePos.SubPos.place {k : ℕ} {V W : Type*} {P₁ P₂ : PebblePos k V W}
    (hsub : P₁.SubPos P₂) (p : Fin k) (u : V) (v : W) :
    (P₁.place p u v).SubPos (P₂.place p u v) := by
  intro i x hi
  by_cases hip : i = p
  · subst hip
    simpa [PebblePos.place] using hi
  · simp only [PebblePos.place, Function.update_of_ne hip] at hi ⊢
    exact hsub i x hi

/-- `DuplicatorPebbleWins` is downward-closed under lifting pebbles (`SubPos`). -/
theorem DuplicatorPebbleWins.of_subPos {k : ℕ} {V W : Type*} {G : ColoredGraph V}
    {H : ColoredGraph W} : ∀ {r : ℕ} {P₁ P₂ : PebblePos k V W},
      P₁.SubPos P₂ → DuplicatorPebbleWins G H r P₂ → DuplicatorPebbleWins G H r P₁
  | 0, _, _, hsub, h => IsPartialIso.of_subPos hsub h
  | _ + 1, _, _, hsub, ⟨hp, hf, hb⟩ =>
    ⟨hp.of_subPos hsub,
     fun p u ↦ (hf p u).imp fun v hv ↦ hv.of_subPos (hsub.place p u v),
     fun p v ↦ (hb p v).imp fun u hu ↦ hu.of_subPos (hsub.place p u v)⟩

/-- Lifting a pebble preserves `DuplicatorPebbleWins`. -/
theorem DuplicatorPebbleWins.remove {k : ℕ} {V W : Type*} {G : ColoredGraph V}
    {H : ColoredGraph W} {r : ℕ} {P : PebblePos k V W} (h : DuplicatorPebbleWins G H r P)
    (p : Fin k) : DuplicatorPebbleWins G H r (P.remove p) := by
  refine h.of_subPos fun i x hi ↦ ?_
  by_cases hip : i = p
  · simp [PebblePos.remove, hip] at hi
  · simpa [PebblePos.remove, Function.update_of_ne hip] using hi

/-- Symmetry of `DuplicatorPebbleWins` under swapping `G` and `H`. -/
theorem DuplicatorPebbleWins.symm {k : ℕ} {V W : Type*} {G : ColoredGraph V}
    {H : ColoredGraph W} : ∀ {r : ℕ} {P : PebblePos k V W},
      DuplicatorPebbleWins G H r P →
      DuplicatorPebbleWins H G r (fun i ↦ (P i).map Prod.swap)
  | 0, P, h => by
    refine ⟨fun i v u hi ↦ ?_, fun i j v₁ u₁ v₂ u₂ hi hj ↦ ?_⟩
    · cases hPi : P i with
      | none => simp [hPi] at hi
      | some xy =>
        rcases xy with ⟨u', v'⟩
        simp only [hPi, Option.map_some, Option.some.injEq, Prod.swap_prod_mk, Prod.mk.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        exact (h.1 i u' v' hPi).symm
    · cases hPi : P i with
      | none => simp [hPi] at hi
      | some xy₁ =>
        rcases xy₁ with ⟨u₁', v₁'⟩
        cases hPj : P j with
        | none => simp [hPj] at hj
        | some xy₂ =>
          rcases xy₂ with ⟨u₂', v₂'⟩
          simp only [hPi, hPj, Option.map_some, Option.some.injEq, Prod.swap_prod_mk,
            Prod.mk.injEq] at hi hj
          obtain ⟨rfl, rfl⟩ := hi
          obtain ⟨rfl, rfl⟩ := hj
          have h2 := h.2 i j u₁' v₁' u₂' v₂' hPi hPj
          exact ⟨h2.1.symm, h2.2.symm⟩
  | r + 1, P, ⟨hp, hf, hb⟩ => by
    have hswapPlace : ∀ (p : Fin k) (u : V) (v : W),
        (fun i ↦ ((P.place p u v) i).map Prod.swap) =
          PebblePos.place (fun i ↦ (P i).map Prod.swap) p v u := by
      intro p u v; ext i
      by_cases hip : i = p <;> simp [PebblePos.place, hip]
    refine ⟨DuplicatorPebbleWins.symm (r := 0) hp, fun p v ↦ ?_, fun p u ↦ ?_⟩
    · obtain ⟨u, hu⟩ := hb p v
      exact ⟨u, hswapPlace p u v ▸ hu.symm⟩
    · obtain ⟨v, hv⟩ := hf p u
      exact ⟨v, hswapPlace p u v ▸ hv.symm⟩

/-! ### Bridge between `DuplicatorPebbleWins`, `Cslib.Logic.FO.PebbleWins`, and `FOEquiv` -/

private def restrictFormula {k : ℕ} (C : Finset ℕ) :
    FiniteVariable.Formula (coloredGraphLang ℕ) k →
      FiniteVariable.Formula (coloredGraphLang C) k
  | .falsum => .falsum
  | .equal i j => .equal i j
  | .rel .adj f => .rel .adj f
  | .rel (.col c) f =>
      if hc : c ∈ C then .rel (.col ⟨c, hc⟩) f else .falsum
  | .imp φ ψ => .imp (restrictFormula C φ) (restrictFormula C ψ)
  | .quant q i φ => .quant q i (restrictFormula C φ)

private def liftFormula {k : ℕ} (C : Finset ℕ) :
    FiniteVariable.Formula (coloredGraphLang C) k →
      FiniteVariable.Formula (coloredGraphLang ℕ) k
  | .falsum => .falsum
  | .equal i j => .equal i j
  | .rel .adj f => .rel .adj f
  | .rel (.col c) f => .rel (.col c.1) f
  | .imp φ ψ => .imp (liftFormula C φ) (liftFormula C ψ)
  | .quant q i φ => .quant q i (liftFormula C φ)

private theorem realize_restrictFormula {k : ℕ} {V : Type*} (G : ColoredGraph V)
    (C : Finset ℕ) (hC : ∀ v : V, G.color v ∈ C) :
    ∀ (φ : FiniteVariable.Formula (coloredGraphLang ℕ) k) (a : Fin k → V),
      (let _ := G.toFinStructure C; (restrictFormula C φ).Realize a) ↔
        (let _ := G.toStructure; φ.Realize a)
  | .falsum, a => by
    let := G.toFinStructure C; let := G.toStructure
    simp [restrictFormula]
  | .equal i j, a => by
    let := G.toFinStructure C; let := G.toStructure
    simp [restrictFormula]
  | .rel .adj f, a => by
    let := G.toFinStructure C; let := G.toStructure
    dsimp only [restrictFormula]
    rw [FiniteVariable.GenFormula.realize_rel, FiniteVariable.GenFormula.realize_rel]
    rfl
  | .rel (.col c) f, a => by
    let := G.toFinStructure C; let := G.toStructure
    by_cases hc : c ∈ C
    · simp only [restrictFormula, hc, dite_true]
      rw [FiniteVariable.GenFormula.realize_rel, FiniteVariable.GenFormula.realize_rel]
      rfl
    · simp only [restrictFormula, hc, dite_false, FiniteVariable.GenFormula.realize_falsum,
        false_iff]
      rw [FiniteVariable.GenFormula.realize_rel]
      intro heq
      exact hc (heq ▸ hC (a (f 0)))
  | .imp φ ψ, a => by
    let := G.toFinStructure C; let := G.toStructure
    simp only [restrictFormula, FiniteVariable.GenFormula.realize_imp]
    exact imp_congr (realize_restrictFormula G C hC φ a) (realize_restrictFormula G C hC ψ a)
  | .quant q i φ, a => by
    cases q
    let := G.toFinStructure C; let := G.toStructure
    simp only [restrictFormula, FiniteVariable.GenFormula.realize_quant,
      FiniteVariable.Quantifier.eval]
    exact exists_congr fun v ↦ realize_restrictFormula G C hC φ (Function.update a i v)

private theorem realize_liftFormula {k : ℕ} {V : Type*} (G : ColoredGraph V) (C : Finset ℕ) :
    ∀ (φ : FiniteVariable.Formula (coloredGraphLang C) k) (a : Fin k → V),
      (let _ := G.toStructure; (liftFormula C φ).Realize a) ↔
        (let _ := G.toFinStructure C; φ.Realize a)
  | .falsum, a => by
    let := G.toStructure; let := G.toFinStructure C
    simp [liftFormula]
  | .equal i j, a => by
    let := G.toStructure; let := G.toFinStructure C
    simp [liftFormula]
  | .rel .adj f, a => by
    let := G.toStructure; let := G.toFinStructure C
    dsimp only [liftFormula]
    rw [FiniteVariable.GenFormula.realize_rel, FiniteVariable.GenFormula.realize_rel]
    rfl
  | .rel (.col c) f, a => by
    let := G.toStructure; let := G.toFinStructure C
    dsimp only [liftFormula]
    rw [FiniteVariable.GenFormula.realize_rel, FiniteVariable.GenFormula.realize_rel]
    rfl
  | .imp φ ψ, a => by
    let := G.toStructure; let := G.toFinStructure C
    simp only [liftFormula, FiniteVariable.GenFormula.realize_imp]
    exact imp_congr (realize_liftFormula G C φ a) (realize_liftFormula G C ψ a)
  | .quant q i φ, a => by
    cases q
    let := G.toStructure; let := G.toFinStructure C
    simp only [liftFormula, FiniteVariable.GenFormula.realize_quant,
      FiniteVariable.Quantifier.eval]
    exact exists_congr fun v ↦ realize_liftFormula G C φ (Function.update a i v)

private theorem quantifierRank_restrictFormula {k : ℕ} (C : Finset ℕ) :
    ∀ (φ : FiniteVariable.Formula (coloredGraphLang ℕ) k),
      (restrictFormula C φ).quantifierRank = φ.quantifierRank
  | .falsum => by simp [restrictFormula]
  | .equal _ _ => by simp [restrictFormula]
  | .rel .adj _ => by
    dsimp only [restrictFormula]
    rw [FiniteVariable.GenFormula.quantifierRank_rel, FiniteVariable.GenFormula.quantifierRank_rel]
  | .rel (.col c) _ => by
    by_cases hc : c ∈ C
    · simp only [restrictFormula, hc, dite_true]
      rw [FiniteVariable.GenFormula.quantifierRank_rel,
        FiniteVariable.GenFormula.quantifierRank_rel]
    · simp only [restrictFormula, hc, dite_false, FiniteVariable.GenFormula.quantifierRank_falsum]
      rw [FiniteVariable.GenFormula.quantifierRank_rel]
  | .imp φ ψ => by
    simp [restrictFormula, quantifierRank_restrictFormula C φ, quantifierRank_restrictFormula C ψ]
  | .quant _ _ φ => by
    simp [restrictFormula, quantifierRank_restrictFormula C φ]

private theorem quantifierRank_liftFormula {k : ℕ} (C : Finset ℕ) :
    ∀ (φ : FiniteVariable.Formula (coloredGraphLang C) k),
      (liftFormula C φ).quantifierRank = φ.quantifierRank
  | .falsum => by simp [liftFormula]
  | .equal _ _ => by simp [liftFormula]
  | .rel .adj _ => by
    dsimp only [liftFormula]
    rw [FiniteVariable.GenFormula.quantifierRank_rel, FiniteVariable.GenFormula.quantifierRank_rel]
  | .rel (.col _) _ => by
    dsimp only [liftFormula]
    rw [FiniteVariable.GenFormula.quantifierRank_rel, FiniteVariable.GenFormula.quantifierRank_rel]
  | .imp φ ψ => by
    simp [liftFormula, quantifierRank_liftFormula C φ, quantifierRank_liftFormula C ψ]
  | .quant _ _ φ => by
    simp [liftFormula, quantifierRank_liftFormula C φ]

private theorem freeVars_restrictFormula_subset {k : ℕ} (C : Finset ℕ) :
    ∀ (φ : FiniteVariable.Formula (coloredGraphLang ℕ) k),
      (restrictFormula C φ).freeVars ⊆ φ.freeVars
  | .falsum => by simp [restrictFormula]
  | .equal _ _ => by simp [restrictFormula]
  | .rel .adj _ => by
    dsimp only [restrictFormula]
    rw [FiniteVariable.GenFormula.freeVars_rel, FiniteVariable.GenFormula.freeVars_rel]
  | .rel (.col c) _ => by
    by_cases hc : c ∈ C
    · simp only [restrictFormula, hc, dite_true]
      rw [FiniteVariable.GenFormula.freeVars_rel, FiniteVariable.GenFormula.freeVars_rel]
    · simp only [restrictFormula, hc, dite_false, FiniteVariable.GenFormula.freeVars_falsum]
      exact Finset.empty_subset _
  | .imp φ ψ => by
    simp only [restrictFormula, FiniteVariable.GenFormula.freeVars_imp]
    exact Finset.union_subset_union (freeVars_restrictFormula_subset C φ)
      (freeVars_restrictFormula_subset C ψ)
  | .quant _ i φ => by
    simp only [restrictFormula, FiniteVariable.GenFormula.freeVars_quant]
    exact Finset.erase_subset_erase i (freeVars_restrictFormula_subset C φ)

private theorem freeVars_liftFormula {k : ℕ} (C : Finset ℕ) :
    ∀ (φ : FiniteVariable.Formula (coloredGraphLang C) k),
      (liftFormula C φ).freeVars = φ.freeVars
  | .falsum => by simp [liftFormula]
  | .equal _ _ => by simp [liftFormula]
  | .rel .adj _ => by
    dsimp only [liftFormula]
    rw [FiniteVariable.GenFormula.freeVars_rel, FiniteVariable.GenFormula.freeVars_rel]
  | .rel (.col _) _ => by
    dsimp only [liftFormula]
    rw [FiniteVariable.GenFormula.freeVars_rel, FiniteVariable.GenFormula.freeVars_rel]
  | .imp φ ψ => by
    simp only [liftFormula, FiniteVariable.GenFormula.freeVars_imp,
      freeVars_liftFormula C φ, freeVars_liftFormula C ψ]
  | .quant _ i φ => by
    simp only [liftFormula, FiniteVariable.GenFormula.freeVars_quant,
      freeVars_liftFormula C φ]

private theorem partialIsoOn_toFinStructure_iff {k : ℕ} {V W : Type*}
    (G : ColoredGraph V) (H : ColoredGraph W) (C : Finset ℕ)
    (hCG : ∀ v : V, G.color v ∈ C)
    (S : Set (Fin k)) (a : Fin k → V) (b : Fin k → W) :
    (let _ := G.toFinStructure C; let _ := H.toFinStructure C
      PartialIsoOn (coloredGraphLang C) S a b) ↔
    IsPartialIso G H
      (fun i ↦ @ite _ (i ∈ S) (Classical.propDecidable _) (some (a i, b i)) none) := by
  classical
  let := G.toFinStructure C
  let := H.toFinStructure C
  constructor
  · intro h
    refine ⟨fun i u v hi ↦ ?_, fun i j u₁ v₁ u₂ v₂ hi hj ↦ ?_⟩
    · dsimp only at hi
      by_cases hiS : i ∈ S
      · simp only [hiS, ite_true, Option.some.injEq, Prod.mk.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        have hrel := h.relMap_iff (.col ⟨G.color (a i), hCG (a i)⟩) (fun _ ↦ i) (fun _ ↦ hiS)
        simp only [Structure.RelMap, Function.comp_apply] at hrel
        exact (hrel.1 trivial).symm
      · simp [hiS] at hi
    · dsimp only at hi hj
      by_cases hiS : i ∈ S <;> by_cases hjS : j ∈ S
      · simp only [hiS, hjS, ite_true, Option.some.injEq, Prod.mk.injEq] at hi hj
        obtain ⟨rfl, rfl⟩ := hi
        obtain ⟨rfl, rfl⟩ := hj
        refine ⟨h.eq_iff i hiS j hjS, ?_⟩
        have hrel := h.relMap_iff .adj ![i, j]
          (fun t ↦ match t with | ⟨0, _⟩ => hiS | ⟨1, _⟩ => hjS)
        simpa [Structure.RelMap] using hrel
      all_goals simp [hiS, hjS] at hi hj
  · rintro ⟨hcol, hpair⟩
    refine ⟨fun i hi j hj ↦ ?_, fun {l} R f hf ↦ ?_⟩
    · exact (hpair i j (a i) (b i) (a j) (b j) (by simp [hi]) (by simp [hj])).1
    · cases R with
      | adj =>
        have h2 := (hpair (f 0) (f 1) (a (f 0)) (b (f 0)) (a (f 1)) (b (f 1))
          (by simp [hf 0]) (by simp [hf 1])).2
        simpa [Structure.RelMap] using h2
      | col c =>
        have hc := hcol (f 0) (a (f 0)) (b (f 0)) (by simp [hf 0])
        simp [Structure.RelMap, hc]

private theorem pebbleWins_toFinStructure_iff {k : ℕ} {V W : Type*}
    (G : ColoredGraph V) (H : ColoredGraph W) (C : Finset ℕ)
    (hCG : ∀ v : V, G.color v ∈ C) :
    ∀ (r : ℕ) (S : Set (Fin k)) (a : Fin k → V) (b : Fin k → W),
      (let _ := G.toFinStructure C; let _ := H.toFinStructure C
        PebbleWins (coloredGraphLang C) r S a b) ↔
      DuplicatorPebbleWins G H r
        (fun i ↦ @ite _ (i ∈ S) (Classical.propDecidable _) (some (a i, b i)) none)
  | 0, S, a, b => by
    let := G.toFinStructure C
    let := H.toFinStructure C
    rw [pebbleWins_zero, duplicatorPebbleWins_zero]
    exact partialIsoOn_toFinStructure_iff G H C hCG S a b
  | r + 1, S, a, b => by
    classical
    let := G.toFinStructure C
    let := H.toFinStructure C
    have hupd : ∀ (p : Fin k) (u : V) (v : W),
        (fun i ↦ @ite _ (i ∈ insert p S) (Classical.propDecidable _)
          (some (Function.update a p u i, Function.update b p v i)) none) =
        PebblePos.place
          (fun i ↦ @ite _ (i ∈ S) (Classical.propDecidable _) (some (a i, b i)) none) p u v := by
      intro p u v; ext i
      by_cases hip : i = p
      · subst hip; simp [PebblePos.place]
      · by_cases hiS : i ∈ S <;> simp [PebblePos.place, hip, hiS]
    rw [pebbleWins_succ, duplicatorPebbleWins_succ,
      partialIsoOn_toFinStructure_iff G H C hCG S a b]
    refine and_congr Iff.rfl (and_congr ?_ ?_)
    · refine forall_congr' fun p ↦ forall_congr' fun u ↦ exists_congr fun v ↦ ?_
      rw [pebbleWins_toFinStructure_iff G H C hCG r]
      exact iff_of_eq (congrArg (DuplicatorPebbleWins G H r) (hupd p u v))
    · refine forall_congr' fun p ↦ forall_congr' fun v ↦ exists_congr fun u ↦ ?_
      rw [pebbleWins_toFinStructure_iff G H C hCG r]
      exact iff_of_eq (congrArg (DuplicatorPebbleWins G H r) (hupd p u v))

/-- **Theorem `thm: logic_equiv`, equivalence `(1) ↔ (2)`** (`arXiv:2407.17947`, Section 3;
Immerman 1982): for finite nonempty colored graphs `G` and `H`, `L_{k, r}`-equivalence coincides
with Duplicator having a winning strategy in the `r`-round `k`-pebble game. -/
theorem foEquiv_iff_duplicatorPebbleWins {V W : Type*} [Finite V] [Finite W]
    [Nonempty V] [Nonempty W] {k r : ℕ} (G : ColoredGraph V) (H : ColoredGraph W) :
    FOEquiv k r G H ↔ DuplicatorPebbleWins G H r (PebblePos.empty (k := k)) := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  let C : Finset ℕ := Finset.univ.image G.color ∪ Finset.univ.image H.color
  have hCG : ∀ v : V, G.color v ∈ C := fun v ↦
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  have hCH : ∀ w : W, H.color w ∈ C := fun w ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ w))
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨w₀⟩ := ‹Nonempty W›
  let a₀ : Fin k → V := fun _ ↦ v₀
  let b₀ : Fin k → W := fun _ ↦ w₀
  have hpw := pebbleWins_toFinStructure_iff G H C hCG r ∅ a₀ b₀
  have hemp : (fun i : Fin k ↦ @ite _ (i ∈ (∅ : Set (Fin k))) (Classical.propDecidable _)
      (some (a₀ i, b₀ i)) none) = PebblePos.empty := by
    ext i; simp [PebblePos.empty]
  rw [hemp] at hpw
  rw [← hpw]
  let := G.toFinStructure C
  let := H.toFinStructure C
  rw [pebbleWins_iff_forall_realize_iff]
  constructor
  · intro hFO φ hr hfv
    have hfv' : φ.freeVars = ∅ := Finset.coe_eq_empty.mp (Set.subset_empty_iff.mp hfv)
    have h1 := hFO (liftFormula C φ) (by rw [quantifierRank_liftFormula]; exact hr)
      (by rw [freeVars_liftFormula]; exact hfv') a₀ b₀
    rwa [realize_liftFormula, realize_liftFormula] at h1
  · intro hP φ hr hfv a b
    have hfvC : ↑(restrictFormula C φ).freeVars ⊆ (∅ : Set (Fin k)) := by
      have hsub := freeVars_restrictFormula_subset C φ
      rw [hfv, Finset.subset_empty] at hsub
      simp [hsub]
    have h1 := hP (restrictFormula C φ) (by rw [quantifierRank_restrictFormula]; exact hr) hfvC
    have hcongrG : (let _ := G.toFinStructure C; (restrictFormula C φ).Realize a ↔
        (restrictFormula C φ).Realize a₀) := by
      let := G.toFinStructure C
      exact FiniteVariable.GenFormula.realize_congr (fun i hi ↦ False.elim (hfvC hi))
    have hcongrH : (let _ := H.toFinStructure C; (restrictFormula C φ).Realize b ↔
        (restrictFormula C φ).Realize b₀) := by
      let := H.toFinStructure C
      exact FiniteVariable.GenFormula.realize_congr (fun i hi ↦ False.elim (hfvC hi))
    rw [← realize_restrictFormula G C hCG, ← realize_restrictFormula H C hCH]
    exact hcongrG.trans (h1.trans hcongrH.symm)

/-! ### The `k`-pebble game with blocking (Section 4) -/

/-- The mark of a placed pebble pair in the `k`-pebble game with blocking. -/
inductive PebbleMark : Type
  /-- A regular pebble pair (contributes to the partial isomorphism). -/
  | regular : PebbleMark
  /-- A blocking pebble pair (forbids regular pebbles from occupying the same vertex pair). -/
  | blocking : PebbleMark
  deriving DecidableEq

/-- A position `(α, β, c)` in the `k`-pebble game with blocking on `G` and `H`. -/
abbrev BlockingPos (k : ℕ) (V W : Type*) := Fin k → Option (V × W × PebbleMark)

/-- The initial empty position in the `k`-pebble game with blocking. -/
@[expose] def BlockingPos.empty {k : ℕ} {V W : Type*} : BlockingPos k V W :=
  fun _ ↦ none

/-- Evaluation of the empty blocking position at any pebble index. -/
theorem BlockingPos.empty_apply {k : ℕ} {V W : Type*} (i : Fin k) :
    BlockingPos.empty (k := k) (V := V) (W := W) i = none :=
  rfl

/-- Update pebble `p` in a blocking position to `(u, v)` with mark `m`. -/
@[expose] def BlockingPos.place {k : ℕ} {V W : Type*} (P : BlockingPos k V W) (p : Fin k)
    (u : V) (v : W) (m : PebbleMark) : BlockingPos k V W :=
  Function.update P p (some (u, v, m))

/-- Evaluation of `BlockingPos.place` at a pebble index. -/
theorem BlockingPos.place_apply {k : ℕ} {V W : Type*} (P : BlockingPos k V W) (p : Fin k)
    (u : V) (v : W) (m : PebbleMark) (i : Fin k) :
    (P.place p u v m) i = Function.update P p (some (u, v, m)) i :=
  rfl

/-- Remove pebble `p` from a blocking position. -/
@[expose] def BlockingPos.remove {k : ℕ} {V W : Type*} (P : BlockingPos k V W) (p : Fin k) :
    BlockingPos k V W :=
  Function.update P p none

/-- Subposition order on blocking positions. -/
def BlockingPos.SubPos {k : ℕ} {V W : Type*} (P₁ P₂ : BlockingPos k V W) : Prop :=
  ∀ i x, P₁ i = some x → P₂ i = some x

/-- Characterization of `BlockingPos.SubPos`. -/
theorem BlockingPos.subPos_iff {k : ℕ} {V W : Type*} {P₁ P₂ : BlockingPos k V W} :
    P₁.SubPos P₂ ↔ ∀ i x, P₁ i = some x → P₂ i = some x :=
  Iff.rfl

/-- `SubPos` is preserved by placing the same marked pebble pair. -/
theorem BlockingPos.SubPos.place {k : ℕ} {V W : Type*} {P₁ P₂ : BlockingPos k V W}
    (hsub : P₁.SubPos P₂) (p : Fin k) (u : V) (v : W) (m : PebbleMark) :
    (P₁.place p u v m).SubPos (P₂.place p u v m) := by
  intro i x hi
  by_cases hip : i = p
  · subst hip; simpa [BlockingPos.place] using hi
  · simp only [BlockingPos.place, Function.update_of_ne hip] at hi ⊢
    exact hsub i x hi

/-- Project a blocking position to its regular pebbles. -/
def BlockingPos.regularPart {k : ℕ} {V W : Type*} (P : BlockingPos k V W) : PebblePos k V W :=
  fun i ↦
    match P i with
    | some (u, v, .regular) => some (u, v)
    | _ => none

/-- Evaluation lemma for `BlockingPos.regularPart` on a regular pebble. -/
theorem BlockingPos.regularPart_eq_some {k : ℕ} {V W : Type*} {P : BlockingPos k V W}
    {i : Fin k} {u : V} {v : W} (h : P i = some (u, v, .regular)) :
    P.regularPart i = some (u, v) := by
  simp [BlockingPos.regularPart, h]

/-- Characterization of `P.regularPart i = some (u, v)`. -/
theorem BlockingPos.regularPart_eq_some_iff {k : ℕ} {V W : Type*} {P : BlockingPos k V W}
    {i : Fin k} {u : V} {v : W} :
    P.regularPart i = some (u, v) ↔ P i = some (u, v, .regular) := by
  dsimp [BlockingPos.regularPart]
  cases h : P i with
  | none => simp
  | some x =>
    rcases x with ⟨u', v', m⟩
    cases m <;> simp

/-- **Definition `def: pi_block` (Partial Isomorphism with Blocking)**:
the regular pebbles induce a partial isomorphism between `G` and `H`, and no regular pebble pair
coincides with a blocking pebble pair. -/
def IsPartialIsoWithBlocking {k : ℕ} {V W : Type*} (G : ColoredGraph V) (H : ColoredGraph W)
    (P : BlockingPos k V W) : Prop :=
  IsPartialIso G H P.regularPart ∧
  ∀ i j u v, P i = some (u, v, .regular) → P j = some (u, v, .blocking) → False

/-- Characterization of `IsPartialIsoWithBlocking`. -/
theorem isPartialIsoWithBlocking_iff {k : ℕ} {V W : Type*} {G : ColoredGraph V}
    {H : ColoredGraph W} {P : BlockingPos k V W} :
    IsPartialIsoWithBlocking G H P ↔
      IsPartialIso G H P.regularPart ∧
      ∀ i j u v, P i = some (u, v, .regular) → P j = some (u, v, .blocking) → False :=
  Iff.rfl

/-- Extract the regular-pebble partial isomorphism from `IsPartialIsoWithBlocking`. -/
theorem IsPartialIsoWithBlocking.regularPart_iso {k : ℕ} {V W : Type*} {G : ColoredGraph V}
    {H : ColoredGraph W} {P : BlockingPos k V W} (h : IsPartialIsoWithBlocking G H P) :
    IsPartialIso G H P.regularPart :=
  h.1

/-- Extract the blocking-disjointness condition from `IsPartialIsoWithBlocking`. -/
theorem IsPartialIsoWithBlocking.not_regular_and_blocking {k : ℕ} {V W : Type*}
    {G : ColoredGraph V} {H : ColoredGraph W} {P : BlockingPos k V W}
    (h : IsPartialIsoWithBlocking G H P) {i j : Fin k} {u : V} {v : W}
    (hi : P i = some (u, v, .regular)) (hj : P j = some (u, v, .blocking)) : False :=
  h.2 i j u v hi hj

/-- The empty blocking position induces a partial isomorphism with blocking. -/
theorem isPartialIsoWithBlocking_empty {k : ℕ} {V W : Type*}
    (G : ColoredGraph V) (H : ColoredGraph W) :
    IsPartialIsoWithBlocking G H (BlockingPos.empty (k := k)) := by
  refine ⟨?_, fun _ _ _ _ h ↦ by simp [BlockingPos.empty] at h⟩
  have : (BlockingPos.empty (k := k) (V := V) (W := W)).regularPart = PebblePos.empty := by
    ext i; rfl
  rw [this]
  exact isPartialIso_empty G H

/-- `IsPartialIsoWithBlocking` is downward-closed under lifting pebbles. -/
theorem IsPartialIsoWithBlocking.of_subPos {k : ℕ} {V W : Type*} {G : ColoredGraph V}
    {H : ColoredGraph W} {P₁ P₂ : BlockingPos k V W} (hsub : P₁.SubPos P₂)
    (h : IsPartialIsoWithBlocking G H P₂) : IsPartialIsoWithBlocking G H P₁ := by
  refine ⟨h.1.of_subPos ?_, fun i j u v hi hj ↦ h.2 i j u v (hsub i _ hi) (hsub j _ hj)⟩
  intro i ⟨u, v⟩ hi
  cases hP : P₁ i with
  | none => simp [BlockingPos.regularPart, hP] at hi
  | some x =>
    rcases x with ⟨u', v', m⟩
    cases m with
    | regular =>
      simp only [BlockingPos.regularPart, hP, Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      have h2 := hsub i (u', v', .regular) hP
      simp [BlockingPos.regularPart, h2]
    | blocking => simp [BlockingPos.regularPart, hP] at hi

/-- Spoiler's winning predicate in the `r`-round `k`-pebble game with blocking on `G, H` from
position `P`. A regular move ends a round (consuming `1` from `r`); a blocking move marked
`regular` ends a round, whereas a blocking move marked `blocking` continues the same round. -/
inductive SpoilerBlockingWins {k : ℕ} {V W : Type*} (G : ColoredGraph V) (H : ColoredGraph W) :
    ℕ → BlockingPos k V W → Prop
  /-- Spoiler wins immediately if `P` is not a partial isomorphism with blocking. -/
  | invalid {r : ℕ} {P : BlockingPos k V W} (h : ¬ IsPartialIsoWithBlocking G H P) :
      SpoilerBlockingWins G H r P
  /-- Spoiler makes a regular move in `G` on pebble `p`, winning for every reply of Duplicator. -/
  | regularLeft {r : ℕ} {P : BlockingPos k V W} (p : Fin k) (u : V)
      (h : ∀ v : W, SpoilerBlockingWins G H r (P.place p u v .regular)) :
      SpoilerBlockingWins G H (r + 1) P
  /-- Spoiler makes a regular move in `H` on pebble `p`, winning for every reply of Duplicator. -/
  | regularRight {r : ℕ} {P : BlockingPos k V W} (p : Fin k) (v : W)
      (h : ∀ u : V, SpoilerBlockingWins G H r (P.place p u v .regular)) :
      SpoilerBlockingWins G H (r + 1) P
  /-- Spoiler makes a blocking move `(p, u, v)`, winning both if Duplicator marks it `regular`
  (ending the round) and if Duplicator marks it `blocking` (continuing the same round). -/
  | blocking {r : ℕ} {P : BlockingPos k V W} (p : Fin k) (u : V) (v : W)
      (hreg : SpoilerBlockingWins G H r (P.place p u v .regular))
      (hblk : SpoilerBlockingWins G H (r + 1) (P.place p u v .blocking)) :
      SpoilerBlockingWins G H (r + 1) P

/-- Duplicator wins the `r`-round `k`-pebble game with blocking from position `P` (`G ≃_B^{k,r} H`
at `P = empty`). -/
def DuplicatorBlockingWins {k : ℕ} {V W : Type*} (G : ColoredGraph V) (H : ColoredGraph W)
    (r : ℕ) (P : BlockingPos k V W) : Prop :=
  ¬ SpoilerBlockingWins G H r P

/-- Characterization of `DuplicatorBlockingWins`. -/
theorem duplicatorBlockingWins_iff {k : ℕ} {V W : Type*} {G : ColoredGraph V}
    {H : ColoredGraph W} {r : ℕ} {P : BlockingPos k V W} :
    DuplicatorBlockingWins G H r P ↔ ¬ SpoilerBlockingWins G H r P :=
  Iff.rfl

/-- `G ≃_B^{k, r} H`: Duplicator has a winning strategy in the `r`-round `k`-pebble game with
blocking on `G` and `H` from the empty position. -/
def BlockingEquiv {V W : Type*} (k r : ℕ) (G : ColoredGraph V) (H : ColoredGraph W) : Prop :=
  DuplicatorBlockingWins G H r (BlockingPos.empty (k := k))

/-- Characterization of `BlockingEquiv`. -/
theorem blockingEquiv_iff {V W : Type*} {k r : ℕ} {G : ColoredGraph V} {H : ColoredGraph W} :
    BlockingEquiv k r G H ↔ DuplicatorBlockingWins G H r (BlockingPos.empty (k := k)) :=
  Iff.rfl

/-- `SpoilerBlockingWins` is monotone in the number of rounds. -/
theorem SpoilerBlockingWins.mono {k : ℕ} {V W : Type*} {G : ColoredGraph V}
    {H : ColoredGraph W} {m n : ℕ} {P : BlockingPos k V W}
    (h : SpoilerBlockingWins G H m P) (hmn : m ≤ n) : SpoilerBlockingWins G H n P := by
  induction h generalizing n with
  | invalid hi => exact .invalid hi
  | regularLeft p u _ ih =>
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    exact .regularLeft p u fun v ↦ ih v (by omega)
  | regularRight p v _ ih =>
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    exact .regularRight p v fun u ↦ ih u (by omega)
  | blocking p u v _ _ ihReg ihBlk =>
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    exact .blocking p u v (ihReg (by omega)) (ihBlk (by omega))

/-- `SpoilerBlockingWins` is upward-closed under adding pebbles (`SubPos`). -/
theorem SpoilerBlockingWins.of_subPos {k : ℕ} {V W : Type*} {G : ColoredGraph V}
    {H : ColoredGraph W} {r : ℕ} {P₁ P₂ : BlockingPos k V W}
    (h : SpoilerBlockingWins G H r P₁) (hsub : P₁.SubPos P₂) :
    SpoilerBlockingWins G H r P₂ := by
  induction h generalizing P₂ with
  | invalid hi => exact .invalid fun h2 ↦ hi (h2.of_subPos hsub)
  | regularLeft p u _ ih =>
    exact .regularLeft p u fun v ↦ ih v (hsub.place p u v .regular)
  | regularRight p v _ ih =>
    exact .regularRight p v fun u ↦ ih u (hsub.place p u v .regular)
  | blocking p u v _ _ ihReg ihBlk =>
    exact .blocking p u v (ihReg (hsub.place p u v .regular))
      (ihBlk (hsub.place p u v .blocking))

/-- Lifting pebbles preserves Duplicator's winning strategy in the blocking pebble game. -/
theorem DuplicatorBlockingWins.of_subPos {k : ℕ} {V W : Type*} {G : ColoredGraph V}
    {H : ColoredGraph W} {r : ℕ} {P₁ P₂ : BlockingPos k V W}
    (hsub : P₁.SubPos P₂) (h : DuplicatorBlockingWins G H r P₂) :
    DuplicatorBlockingWins G H r P₁ :=
  fun hS ↦ h (hS.of_subPos hsub)

/-- Monotonicity of `DuplicatorBlockingWins` in the number of rounds. -/
theorem DuplicatorBlockingWins.mono {k : ℕ} {V W : Type*} {G : ColoredGraph V}
    {H : ColoredGraph W} {m n : ℕ} {P : BlockingPos k V W} (hmn : m ≤ n)
    (h : DuplicatorBlockingWins G H n P) : DuplicatorBlockingWins G H m P :=
  fun hS ↦ h (hS.mono hmn)

/-- A Duplicator winning position is a partial isomorphism with blocking. -/
theorem DuplicatorBlockingWins.partialIso {k : ℕ} {V W : Type*} {G : ColoredGraph V}
    {H : ColoredGraph W} {r : ℕ} {P : BlockingPos k V W}
    (h : DuplicatorBlockingWins G H r P) : IsPartialIsoWithBlocking G H P := by
  by_contra hi
  exact h (.invalid hi)

/-- Extracting Duplicator's response to a regular move in `G`. -/
theorem DuplicatorBlockingWins.regularLeft {k : ℕ} {V W : Type*} {G : ColoredGraph V}
    {H : ColoredGraph W} {r : ℕ} {P : BlockingPos k V W}
    (h : DuplicatorBlockingWins G H (r + 1) P) (p : Fin k) (u : V) :
    ∃ v : W, DuplicatorBlockingWins G H r (P.place p u v .regular) := by
  by_contra hno
  push Not at hno
  simp only [DuplicatorBlockingWins, not_not] at hno
  exact h (.regularLeft p u hno)

/-- Extracting Duplicator's response to a regular move in `H`. -/
theorem DuplicatorBlockingWins.regularRight {k : ℕ} {V W : Type*} {G : ColoredGraph V}
    {H : ColoredGraph W} {r : ℕ} {P : BlockingPos k V W}
    (h : DuplicatorBlockingWins G H (r + 1) P) (p : Fin k) (v : W) :
    ∃ u : V, DuplicatorBlockingWins G H r (P.place p u v .regular) := by
  by_contra hno
  push Not at hno
  simp only [DuplicatorBlockingWins, not_not] at hno
  exact h (.regularRight p v hno)

/-- Extracting Duplicator's response to a blocking move `(p, u, v)`. -/
theorem DuplicatorBlockingWins.blocking {k : ℕ} {V W : Type*} {G : ColoredGraph V}
    {H : ColoredGraph W} {r : ℕ} {P : BlockingPos k V W}
    (h : DuplicatorBlockingWins G H (r + 1) P) (p : Fin k) (u : V) (v : W) :
    DuplicatorBlockingWins G H r (P.place p u v .regular) ∨
      DuplicatorBlockingWins G H (r + 1) (P.place p u v .blocking) := by
  by_contra hno
  push Not at hno
  simp only [DuplicatorBlockingWins, not_not] at hno
  exact h (.blocking p u v hno.1 hno.2)

/-- Coinductive-style invariant principle for proving `DuplicatorBlockingWins`:
a family `I r P` of valid positions closed under regular moves (dropping `r + 1` to `r`)
and blocking moves (either marking `regular` and dropping to `r`, or marking `blocking` and
staying at `r + 1`) guarantees `DuplicatorBlockingWins`. -/
theorem duplicatorBlockingWins_of_invariant {k : ℕ} {V W : Type*} {G : ColoredGraph V}
    {H : ColoredGraph W} (I : ℕ → BlockingPos k V W → Prop)
    (hvalid : ∀ r P, I r P → IsPartialIsoWithBlocking G H P)
    (hregL : ∀ r P, I (r + 1) P → ∀ p u, ∃ v, I r (P.place p u v .regular))
    (hregR : ∀ r P, I (r + 1) P → ∀ p v, ∃ u, I r (P.place p u v .regular))
    (hblk : ∀ r P, I (r + 1) P → ∀ p u v,
      I r (P.place p u v .regular) ∨ I (r + 1) (P.place p u v .blocking))
    {r : ℕ} {P : BlockingPos k V W} (hI : I r P) : DuplicatorBlockingWins G H r P := by
  intro hS
  induction hS with
  | invalid hi => exact hi (hvalid _ _ hI)
  | regularLeft p u _ ih =>
    obtain ⟨v, hv⟩ := hregL _ _ hI p u
    exact ih v hv
  | regularRight p v _ ih =>
    obtain ⟨u, hu⟩ := hregR _ _ hI p v
    exact ih u hu
  | blocking p u v _ _ ihReg ihBlk =>
    rcases hblk _ _ hI p u v with h1 | h2
    · exact ihReg h1
    · exact ihBlk h2

/-- If Duplicator wins the blocking pebble game, Duplicator wins the non-blocking pebble game. -/
theorem DuplicatorBlockingWins.toPebbleWins {k : ℕ} {V W : Type*} {G : ColoredGraph V}
    {H : ColoredGraph W} : ∀ {r : ℕ} {P : BlockingPos k V W},
      DuplicatorBlockingWins G H r P → DuplicatorPebbleWins G H r P.regularPart
  | 0, _, h => h.partialIso.1
  | r + 1, P, h => by
    have hregPlace : ∀ (p : Fin k) (u : V) (v : W),
        (P.place p u v .regular).regularPart = P.regularPart.place p u v := by
      intro p u v; ext i
      by_cases hip : i = p <;> simp [BlockingPos.place, PebblePos.place,
        BlockingPos.regularPart, hip]
    refine ⟨h.partialIso.1, fun p u ↦ ?_, fun p v ↦ ?_⟩
    · obtain ⟨v, hv⟩ := h.regularLeft p u
      exact ⟨v, hregPlace p u v ▸ hv.toPebbleWins⟩
    · obtain ⟨u, hu⟩ := h.regularRight p v
      exact ⟨u, hregPlace p u v ▸ hu.toPebbleWins⟩

end Papers.arxiv_2407_17947
