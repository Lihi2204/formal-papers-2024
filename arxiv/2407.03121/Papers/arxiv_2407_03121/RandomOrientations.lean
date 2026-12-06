module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dhruv Mubayi and Jacques Verstraëte, "Erdős-Rogers functions for arbitrary pairs of graphs",
arXiv:2407.03121 (v1), https://arxiv.org/abs/2407.03121. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import PaperLib.Combinatorics.Hypergraph.Girth
public import TauCeti.Combinatorics.Hypergraph.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Perm
import Papers.arxiv_2407_03121.HypergraphGirth
import Papers.arxiv_2407_03121.RandomHypergraph

/-!
# Twin-Clone Extension and Random Orientations in High-Girth Hypergraphs

This module formalizes the clone-graph construction and random orientation first-moment step from
Section 4 of Dhruv Mubayi and Jacques Verstraëte, *Erdős-Rogers functions for arbitrary pairs of
graphs* (`arXiv:2407.03121v1`, lines 397–431):

1. **Clone graph `G⁺`, `G* = G⁺ - {w}`, and `G** = G* - {v}`** (lines 397–399): given two
   distinct nonadjacent vertices `v, w` in `G`, `cloneGraph G v w` joins `{v, w}` completely to
   `N_G(v) ∪ N_G(w)` so that `G ≤ cloneGraph G v w` and `v, w` become twins; gluing two copies of
   `G*` that agree on `G**` across distinct external vertices `v₁ ≠ v₂` embeds `G`
   (`copy_cloneGraph_of_two_extensions`).
2. **Random orientation of `G*` inside hyperedges of `F*`** (Eq. (4), lines 406–431):
   placing a uniformly random copy of `G*` inside each edge of the high-girth `r`-uniform
   hypergraph `F*` from Proposition B yields a `G`-free graph `F := orientGraph Fstar Gstar π₀`
   such that every `s`-set `S` (`t ^ (1 - δ) ≤ s ≤ t - 1`, `δ = 1 / (5 r²)`) meets some hyperedge
   `e ∈ Fstar.edges` in `r - 1` vertices inducing `G**` while the unique vertex `e \ S` plays the
   role of `v` (`exists_orientGraph_sEdge_property`).

## Main declarations

- `cloneGraph`, `le_cloneGraph`, `not_cloneGraph_adj_self_pair`, `cloneGraph_adj_v_iff_w`,
  `copy_cloneGraph_of_two_extensions`
- `Orient`, `orientGraph`, `free_orientGraph_of_isVertexConnected_two`,
  `exists_orientGraph_sEdge_property`

## Source correspondence

- `main.tex` (`arXiv:2407.03121v1`, Section 4):
  - Lines 397–399 (`G⁺`, `G*`, `G**` and twin gluing):
    `cloneGraph`, `le_cloneGraph`, `not_cloneGraph_adj_self_pair`, `cloneGraph_adj_v_iff_w`,
    `copy_cloneGraph_of_two_extensions`.
  - Lines 406–431 and Eq. (4):
    `Orient`, `orientGraph`, `free_orientGraph_of_isVertexConnected_two`,
    `exists_orientGraph_sEdge_property`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2407_03121

open Finset SimpleGraph TauCeti TauCeti.UniformHypergraph

/-! ### 1. Twin-Clone Graph `G⁺` and Gluing Two Extensions of `G**` -/

section CloneGraph

/-- The clone extension `G⁺` obtained from `G` by joining both `v` and `w` to `N_G(v) ∪ N_G(w)`
while keeping `{v, w}` nonadjacent when `v ≠ w` and `¬ G.Adj v w`. -/
def cloneGraph {W : Type*} (G : SimpleGraph W) (v w : W) : SimpleGraph W where
  Adj x y := G.Adj x y ∨
    (x ≠ y ∧ ((x = v ∧ (G.Adj v y ∨ G.Adj w y)) ∨
              (x = w ∧ (G.Adj v y ∨ G.Adj w y)) ∨
              (y = v ∧ (G.Adj v x ∨ G.Adj w x)) ∨
              (y = w ∧ (G.Adj v x ∨ G.Adj w x))))
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | ⟨hne, h1 | h2 | h3 | h4⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨hne.symm, Or.inr (Or.inr (Or.inl h1))⟩
    · exact Or.inr ⟨hne.symm, Or.inr (Or.inr (Or.inr h2))⟩
    · exact Or.inr ⟨hne.symm, Or.inl h3⟩
    · exact Or.inr ⟨hne.symm, Or.inr (Or.inl h4)⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases h with h | ⟨hne, _⟩
    · exact G.loopless.irrefl x h
    · exact hne rfl⟩

/-- `G` is a spanning subgraph of `cloneGraph G v w`. -/
theorem le_cloneGraph {W : Type*} (G : SimpleGraph W) (v w : W) :
    G ≤ cloneGraph G v w := fun _ _ h ↦ Or.inl h

/-- If `v ≠ w` are nonadjacent in `G`, they remain nonadjacent in `cloneGraph G v w`. -/
theorem not_cloneGraph_adj_self_pair {W : Type*} {G : SimpleGraph W} {v w : W}
    (hne : v ≠ w) (hnadj : ¬ G.Adj v w) :
    ¬ (cloneGraph G v w).Adj v w := by
  rintro (h | ⟨_, ⟨_, h | h⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h | h⟩⟩)
  · exact hnadj h
  · exact hnadj h
  · exact G.loopless.irrefl w h
  · exact hne h1
  · exact hne h1.symm
  · exact G.loopless.irrefl v h
  · exact hnadj h.symm

/-- `v` and `w` have identical neighborhoods in `cloneGraph G v w`. -/
theorem cloneGraph_adj_v_iff_w {W : Type*} {G : SimpleGraph W} {v w : W}
    (hne : v ≠ w) (hnadj : ¬ G.Adj v w) (z : W) :
    (cloneGraph G v w).Adj v z ↔ (cloneGraph G v w).Adj w z := by
  constructor
  · rintro (h | ⟨hvz, ⟨_, h⟩ | ⟨h1, _⟩ | ⟨hzv, _⟩ | ⟨hzw, h1 | h2⟩⟩)
    · have hwz : w ≠ z := fun hEq ↦ hnadj (hEq ▸ h)
      exact Or.inr ⟨hwz, Or.inr (Or.inl ⟨rfl, Or.inl h⟩)⟩
    · have hwz : w ≠ z := by
        rintro rfl
        rcases h with h | h
        · exact hnadj h
        · exact G.loopless.irrefl w h
      exact Or.inr ⟨hwz, Or.inr (Or.inl ⟨rfl, h⟩)⟩
    · exact absurd h1 hne
    · exact absurd hzv.symm hvz
    · exact False.elim (G.loopless.irrefl v h1)
    · exact absurd h2.symm hnadj
  · rintro (h | ⟨hwz, ⟨h1, _⟩ | ⟨_, h⟩ | ⟨hzv, h1 | h2⟩ | ⟨hzw, _⟩⟩)
    · have hvz : v ≠ z := fun hEq ↦ hnadj (hEq ▸ h).symm
      exact Or.inr ⟨hvz, Or.inl ⟨rfl, Or.inr h⟩⟩
    · exact absurd h1 hne.symm
    · have hvz : v ≠ z := by
        rintro rfl
        rcases h with h | h
        · exact G.loopless.irrefl v h
        · exact hnadj h.symm
      exact Or.inr ⟨hvz, Or.inl ⟨rfl, h⟩⟩
    · exact absurd h1 hnadj
    · exact False.elim (G.loopless.irrefl w h2)
    · exact absurd hzw.symm hwz

/-- **Twin-clone gluing lemma**: let `v ≠ w` be nonadjacent in `G`, `G* = (cloneGraph G v w) - {w}`,
and `G** = G* - {v}`. If `H` contains an `(r - 1)`-vertex set `e'` and two distinct vertices
`v₁, v₂ ∉ e'` such that `e'` induces `G**` via a bijection `φ` and both `v₁` and `v₂` extend `φ`
to `G*`, then `G ⊑ H`. -/
theorem copy_cloneGraph_of_two_extensions {W V : Type*}
    {G : SimpleGraph W} {v w : W} (hne : v ≠ w) (hnadj : ¬ G.Adj v w)
    {H : SimpleGraph V} {e' : Finset V} {v₁ v₂ : V}
    (hv₁ : v₁ ∉ e') (hv₂ : v₂ ∉ e') (hv₁₂ : v₁ ≠ v₂)
    (φ : {y : {x : W // x ≠ w} // y ≠ ⟨v, hne⟩} ≃ e')
    (hGss : ∀ y₁ y₂,
      (((cloneGraph G v w).induce {x : W | x ≠ w}).induce
        {y : {x : W // x ≠ w} | y ≠ ⟨v, hne⟩}).Adj y₁ y₂ →
      H.Adj (φ y₁).1 (φ y₂).1)
    (hv₁_adj : ∀ y,
      ((cloneGraph G v w).induce {x : W | x ≠ w}).Adj ⟨v, hne⟩ y.1 →
      H.Adj v₁ (φ y).1)
    (hv₂_adj : ∀ y,
      ((cloneGraph G v w).induce {x : W | x ≠ w}).Adj ⟨v, hne⟩ y.1 →
      H.Adj v₂ (φ y).1) :
    G ⊑ H := by
  classical
  let Wstar := {x : W // x ≠ w}
  let vstar : Wstar := ⟨v, hne⟩
  let Wstarstar := {y : Wstar // y ≠ vstar}
  let ψ : W → V := fun x ↦
    if hxw : x = w then v₂
    else if hxv : x = v then v₁
    else (φ ⟨⟨x, hxw⟩, fun h ↦ hxv (congrArg Subtype.val h)⟩).1
  have hψ_inj : Function.Injective ψ := by
    intro x y hEq
    dsimp only [ψ] at hEq
    by_cases hxw : x = w
    · simp only [hxw, ↓reduceDIte] at hEq
      by_cases hyw : y = w
      · exact hxw.trans hyw.symm
      · simp only [hyw, ↓reduceDIte] at hEq
        by_cases hyv : y = v
        · simp only [hyv, ↓reduceDIte] at hEq
          exact absurd hEq.symm hv₁₂
        · simp only [hyv, ↓reduceDIte] at hEq
          exact absurd (hEq ▸ (φ _).2) hv₂
    · simp only [hxw, ↓reduceDIte] at hEq
      by_cases hxv : x = v
      · simp only [hxv, ↓reduceDIte] at hEq
        by_cases hyw : y = w
        · simp only [hyw, ↓reduceDIte] at hEq
          exact absurd hEq hv₁₂
        · simp only [hyw, ↓reduceDIte] at hEq
          by_cases hyv : y = v
          · exact hxv.trans hyv.symm
          · simp only [hyv, ↓reduceDIte] at hEq
            exact absurd (hEq ▸ (φ _).2) hv₁
      · simp only [hxv, ↓reduceDIte] at hEq
        by_cases hyw : y = w
        · simp only [hyw, ↓reduceDIte] at hEq
          exact absurd (hEq.symm ▸ (φ _).2) hv₂
        · simp only [hyw, ↓reduceDIte] at hEq
          by_cases hyv : y = v
          · simp only [hyv, ↓reduceDIte] at hEq
            exact absurd (hEq.symm ▸ (φ _).2) hv₁
          · simp only [hyv, ↓reduceDIte] at hEq
            have hsub : (⟨⟨x, hxw⟩, fun h ↦ hxv (congrArg Subtype.val h)⟩ : Wstarstar) =
                ⟨⟨y, hyw⟩, fun h ↦ hyv (congrArg Subtype.val h)⟩ :=
              φ.injective (Subtype.ext hEq)
            exact congrArg Subtype.val (congrArg Subtype.val hsub)
  refine ⟨⟨⟨ψ, fun {x y} hadj ↦ ?_⟩, hψ_inj⟩⟩
  have hadj_plus : (cloneGraph G v w).Adj x y := le_cloneGraph G v w hadj
  dsimp only [ψ]
  by_cases hxw : x = w
  · simp only [hxw, ↓reduceDIte]
    rw [hxw] at hadj_plus
    by_cases hyw : y = w
    · rw [hyw] at hadj_plus
      exact False.elim ((cloneGraph G v w).loopless.irrefl w hadj_plus)
    · simp only [hyw, ↓reduceDIte]
      by_cases hyv : y = v
      · rw [hyv] at hadj_plus
        exact False.elim (not_cloneGraph_adj_self_pair hne hnadj hadj_plus.symm)
      · simp only [hyv, ↓reduceDIte]
        have hadj_vy : (cloneGraph G v w).Adj v y :=
          (cloneGraph_adj_v_iff_w hne hnadj y).mpr hadj_plus
        exact hv₂_adj ⟨⟨y, hyw⟩, fun h ↦ hyv (congrArg Subtype.val h)⟩ hadj_vy
  · simp only [hxw, ↓reduceDIte]
    by_cases hxv : x = v
    · simp only [hxv, ↓reduceDIte]
      rw [hxv] at hadj_plus
      by_cases hyw : y = w
      · rw [hyw] at hadj_plus
        exact False.elim (not_cloneGraph_adj_self_pair hne hnadj hadj_plus)
      · simp only [hyw, ↓reduceDIte]
        by_cases hyv : y = v
        · rw [hyv] at hadj_plus
          exact False.elim ((cloneGraph G v w).loopless.irrefl v hadj_plus)
        · simp only [hyv, ↓reduceDIte]
          exact hv₁_adj ⟨⟨y, hyw⟩, fun h ↦ hyv (congrArg Subtype.val h)⟩ hadj_plus
    · simp only [hxv, ↓reduceDIte]
      by_cases hyw : y = w
      · simp only [hyw, ↓reduceDIte]
        rw [hyw] at hadj_plus
        have hadj_vx : (cloneGraph G v w).Adj v x :=
          (cloneGraph_adj_v_iff_w hne hnadj x).mpr hadj_plus.symm
        exact (hv₂_adj ⟨⟨x, hxw⟩, fun h ↦ hxv (congrArg Subtype.val h)⟩ hadj_vx).symm
      · simp only [hyw, ↓reduceDIte]
        by_cases hyv : y = v
        · simp only [hyv, ↓reduceDIte]
          rw [hyv] at hadj_plus
          exact (hv₁_adj ⟨⟨x, hxw⟩, fun h ↦ hxv (congrArg Subtype.val h)⟩
            hadj_plus.symm).symm
        · simp only [hyv, ↓reduceDIte]
          exact hGss ⟨⟨x, hxw⟩, fun h ↦ hxv (congrArg Subtype.val h)⟩
            ⟨⟨y, hyw⟩, fun h ↦ hyv (congrArg Subtype.val h)⟩ hadj_plus

end CloneGraph

/-! ### 2. Random Orientation of `G*` Inside Hyperedges of `F*` -/

section RandomOrient

/-- An orientation assignment placing a bijection `Wstar ≃ e` inside every hyperedge `e` of
`Fstar`. -/
abbrev Orient {r t : ℕ} (Fstar : UniformHypergraph r (Fin t)) (Wstar : Type*) :=
  ∀ e : Fstar.edges, Wstar ≃ e.1

/-- The graph on `Fin t` obtained by embedding `Gstar` inside each hyperedge `e ∈ Fstar.edges`
according to `π e : Wstar ≃ e.1`. -/
def orientGraph {r t : ℕ} {Wstar : Type*}
    (Fstar : UniformHypergraph r (Fin t)) (Gstar : SimpleGraph Wstar)
    (π : Orient Fstar Wstar) : SimpleGraph (Fin t) where
  Adj x y := ∃ (e : Fstar.edges) (hx : x ∈ e.1) (hy : y ∈ e.1),
    Gstar.Adj ((π e).symm ⟨x, hx⟩) ((π e).symm ⟨y, hy⟩)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨e, hx, hy, hadj⟩
    exact ⟨e, hy, hx, hadj.symm⟩⟩
  loopless := ⟨by
    rintro _ ⟨_, _, _, hadj⟩
    exact Gstar.loopless.irrefl _ hadj⟩

@[simp]
theorem orientGraph_adj {r t : ℕ} {Wstar : Type*}
    (Fstar : UniformHypergraph r (Fin t)) (Gstar : SimpleGraph Wstar)
    (π : Orient Fstar Wstar) (x y : Fin t) :
    (orientGraph Fstar Gstar π).Adj x y ↔
      ∃ (e : Fstar.edges) (hx : x ∈ e.1) (hy : y ∈ e.1),
        Gstar.Adj ((π e).symm ⟨x, hx⟩) ((π e).symm ⟨y, hy⟩) :=
  Iff.rfl

/-- If `Fstar` has extended Berge girth at least `r + 2` and `G` is `2`-vertex-connected on `r + 1`
vertices, then `orientGraph Fstar Gstar π` is `G`-free for every orientation `π`. -/
theorem free_orientGraph_of_isVertexConnected_two {r t : ℕ} {Wstar W : Type*} [Fintype W]
    (Fstar : UniformHypergraph r (Fin t)) (Gstar : SimpleGraph Wstar) (π : Orient Fstar Wstar)
    (hgirth : ((r + 2 : ℕ) : ℕ∞) ≤ Fstar.toHypergraph.egirth)
    {G : SimpleGraph W} (hG : G.IsVertexConnected 2) (hW : Fintype.card W = r + 1) :
    G.Free (orientGraph Fstar Gstar π) :=
  free_of_isVertexConnected_two_of_card_eq_add_one Fstar hgirth
    (fun _ _ h ↦ by rcases h with ⟨e, hx, hy, _⟩; exact ⟨e.1, e.2, hx, hy⟩) hG hW

private lemma card_equiv_eq_factorial {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (hcard : Fintype.card α = Fintype.card β) :
    Fintype.card (α ≃ β) = (Fintype.card α).factorial := by
  let e₀ : α ≃ β := Fintype.equivOfCardEq hcard
  exact Fintype.card_equiv e₀

private lemma card_fiber_apply_eq {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (a₀ : α) (y₁ y₂ : β) :
    #{σ : α ≃ β | σ a₀ = y₁} = #{σ : α ≃ β | σ a₀ = y₂} := by
  refine Finset.card_bij (fun σ _ ↦ σ.trans (Equiv.swap y₁ y₂)) ?_ ?_ ?_
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and, Equiv.coe_trans, Function.comp_apply] at hσ ⊢
    rw [hσ, Equiv.swap_apply_left]
  · intro σ₁ _ σ₂ _ hEq
    ext x
    have hx := congrArg (fun f : α ≃ β ↦ f x) hEq
    simp only [Equiv.coe_trans, Function.comp_apply] at hx
    exact (Equiv.swap y₁ y₂).injective hx
  · intro τ hτ
    simp only [mem_filter] at hτ
    refine ⟨τ.trans (Equiv.swap y₁ y₂), ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and, Equiv.coe_trans, Function.comp_apply, hτ.2,
        Equiv.swap_apply_right]
    · ext x; simp

private lemma mul_card_notMem_eq_card_equiv {r t : ℕ} {Wstar : Type*} [Fintype Wstar]
    [DecidableEq Wstar] (vstar : Wstar)
    (e : Finset (Fin t)) (he : #e = r) (S : Finset (Fin t)) (hdiff : #(e \ S) = 1) :
    r * #{σ : Wstar ≃ e | (σ vstar).1 ∉ S} = Fintype.card (Wstar ≃ e) := by
  obtain ⟨x₀, hx₀_eq⟩ := card_eq_one.mp hdiff
  have hx₀_mem_diff : x₀ ∈ e \ S := hx₀_eq.symm ▸ mem_singleton_self x₀
  have hx₀e : x₀ ∈ e := (mem_sdiff.mp hx₀_mem_diff).1
  let y₀ : e := ⟨x₀, hx₀e⟩
  have hfilter_eq : (univ : Finset (Wstar ≃ e)).filter (fun σ ↦ (σ vstar).1 ∉ S) =
      (univ : Finset (Wstar ≃ e)).filter (fun σ ↦ σ vstar = y₀) := by
    ext σ
    simp only [mem_filter]
    refine and_congr_right fun _ ↦ ?_
    constructor
    · intro hnot
      have hmem : (σ vstar).1 ∈ e \ S := mem_sdiff.mpr ⟨(σ vstar).2, hnot⟩
      rw [hx₀_eq, mem_singleton] at hmem
      exact Subtype.ext hmem
    · intro hEq
      rw [hEq]
      exact (mem_sdiff.mp hx₀_mem_diff).2
  rw [hfilter_eq]
  have hsum : ∑ y : e, #{σ : Wstar ≃ e | σ vstar = y} = Fintype.card (Wstar ≃ e) := by
    have hpart :
        (univ : Finset e).biUnion
            (fun y : e ↦ (univ : Finset (Wstar ≃ e)).filter (fun σ ↦ σ vstar = y)) =
          (univ : Finset (Wstar ≃ e)) := by
      ext σ; simp
    have hdisj :
        ((univ : Finset e) : Set e).PairwiseDisjoint
          (fun y : e ↦ (univ : Finset (Wstar ≃ e)).filter (fun σ ↦ σ vstar = y)) := by
      intro y₁ _ y₂ _ hy12
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro σ h1 h2
      exact hy12 ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    conv_rhs => rw [← card_univ (α := Wstar ≃ e), ← hpart]
    exact (card_biUnion hdisj).symm
  have hconst : ∑ y : e, #{σ : Wstar ≃ e | σ vstar = y} =
      r * #{σ : Wstar ≃ e | σ vstar = y₀} := by
    rw [sum_congr rfl (fun y _ ↦ card_fiber_apply_eq vstar y y₀), sum_const, card_univ,
      Fintype.card_coe, he, smul_eq_mul]
  omega

private lemma card_badOrient_le {r t : ℕ} {Wstar : Type*} [Fintype Wstar] [DecidableEq Wstar]
    (hr : 2 ≤ r) (vstar : Wstar)
    (Fstar : UniformHypergraph r (Fin t)) (S : Finset (Fin t)) :
    let E_S := (univ : Finset Fstar.edges).filter (fun e ↦ #(e.1 \ S) = 1)
    (#((univ : Finset (Orient Fstar Wstar)).filter (fun π ↦ ∀ e ∈ E_S, (π e vstar).1 ∈ S)) : ℝ) ≤
      (1 - 1 / (r : ℝ)) ^ (#E_S) * (Fintype.card (Orient Fstar Wstar) : ℝ) := by
  classical
  intro E_S
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  let GoodFiber : ∀ e : Fstar.edges, Finset (Wstar ≃ e.1) := fun e ↦
    if e ∈ E_S then univ.filter (fun σ ↦ (σ vstar).1 ∈ S) else univ
  have hpi_eq :
      (univ : Finset (Orient Fstar Wstar)).filter (fun π ↦ ∀ e ∈ E_S, (π e vstar).1 ∈ S) =
        Fintype.piFinset GoodFiber := by
    ext π
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, GoodFiber]
    constructor
    · intro hall e
      split_ifs with he
      · exact mem_filter.mpr ⟨mem_univ _, hall e he⟩
      · exact mem_univ _
    · intro hpi e he
      have hmem := hpi e
      simp only [he, ↓reduceIte, mem_filter] at hmem
      exact hmem.2
  rw [hpi_eq, Fintype.card_piFinset, Fintype.card_pi, Nat.cast_prod, Nat.cast_prod]
  have hfactor : ∀ e : Fstar.edges,
      (#(GoodFiber e) : ℝ) ≤
        (if e ∈ E_S then (1 - 1 / (r : ℝ)) else 1) * (Fintype.card (Wstar ≃ e.1) : ℝ) := by
    intro e
    dsimp only [GoodFiber]
    split_ifs with he
    · have hdiff : #(e.1 \ S) = 1 := (mem_filter.mp he).2
      have hnot := mul_card_notMem_eq_card_equiv vstar e.1 (Fstar.edge_card e.1 e.2) S hdiff
      have hsum_card :
          #{σ : Wstar ≃ e.1 | (σ vstar).1 ∈ S} + #{σ : Wstar ≃ e.1 | (σ vstar).1 ∉ S} =
            Fintype.card (Wstar ≃ e.1) := by
        rw [← card_univ (α := Wstar ≃ e.1),
          Finset.card_filter_add_card_filter_not (fun σ : Wstar ≃ e.1 ↦ (σ vstar).1 ∈ S)]
      have hnotR : (r : ℝ) * (#{σ : Wstar ≃ e.1 | (σ vstar).1 ∉ S} : ℝ) =
          (Fintype.card (Wstar ≃ e.1) : ℝ) := by exact_mod_cast hnot
      have hsumR : (#{σ : Wstar ≃ e.1 | (σ vstar).1 ∈ S} : ℝ) +
          (#{σ : Wstar ≃ e.1 | (σ vstar).1 ∉ S} : ℝ) = (Fintype.card (Wstar ≃ e.1) : ℝ) := by
        exact_mod_cast hsum_card
      have hnot_div : (#{σ : Wstar ≃ e.1 | (σ vstar).1 ∉ S} : ℝ) =
          (Fintype.card (Wstar ≃ e.1) : ℝ) / (r : ℝ) := by
        rw [eq_div_iff hr_pos.ne', mul_comm]; exact hnotR
      linarith [show (1 - 1 / (r : ℝ)) * (Fintype.card (Wstar ≃ e.1) : ℝ) =
        (Fintype.card (Wstar ≃ e.1) : ℝ) - (Fintype.card (Wstar ≃ e.1) : ℝ) / (r : ℝ) by ring]
    · simp
  calc (∏ e : Fstar.edges, (#(GoodFiber e) : ℝ))
      ≤ ∏ e : Fstar.edges,
          ((if e ∈ E_S then (1 - 1 / (r : ℝ)) else 1) * (Fintype.card (Wstar ≃ e.1) : ℝ)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) (fun e _ ↦ hfactor e)
    _ = (∏ e : Fstar.edges, (if e ∈ E_S then (1 - 1 / (r : ℝ)) else 1)) *
          (∏ e : Fstar.edges, (Fintype.card (Wstar ≃ e.1) : ℝ)) := prod_mul_distrib
    _ = (1 - 1 / (r : ℝ)) ^ (#E_S) * (∏ e : Fstar.edges, (Fintype.card (Wstar ≃ e.1) : ℝ)) := by
        congr 1
        rw [← prod_filter_mul_prod_filter_not (s := univ) (p := fun e : Fstar.edges ↦ e ∈ E_S)]
        have h1 : ∏ e ∈ univ.filter (fun e : Fstar.edges ↦ e ∈ E_S),
            (if e ∈ E_S then (1 - 1 / (r : ℝ)) else 1) = (1 - 1 / (r : ℝ)) ^ (#E_S) := by
          have hfeq : univ.filter (fun e : Fstar.edges ↦ e ∈ E_S) = E_S := by ext x; simp
          rw [hfeq, prod_congr rfl (fun e he ↦ by split_ifs; rfl), prod_const]
        have h2 : ∏ e ∈ univ.filter (fun e : Fstar.edges ↦ e ∉ E_S),
            (if e ∈ E_S then (1 - 1 / (r : ℝ)) else 1) = 1 := by
          refine prod_eq_one fun e he ↦ ?_
          split_ifs with h
          · exact absurd h (mem_filter.mp he).2
          · rfl
        rw [h1, h2, mul_one]

/-- **Existence of an orientation satisfying Eq. (4)** (`main.tex` lines 406–431):
for every `r ≥ 2` and `r`-element type `Wstar` with distinguished vertex `vstar : Wstar`, for all
sufficiently large `t` there exist a `t`-vertex `r`-uniform hypergraph `Fstar` of extended Berge
girth at least `r + 2` and an orientation `π₀ : Orient Fstar Wstar` such that for every `S ⊆ Fin t`
with `t ^ (1 - 1 / (5 r²)) ≤ #S ≤ t - 1`, some hyperedge `e ∈ Fstar.edges` satisfies `#(e \ S) = 1`
and `(π₀ e vstar).1 ∉ S`. -/
theorem exists_orientGraph_sEdge_property {r : ℕ} (hr : 2 ≤ r)
    {Wstar : Type*} [Fintype Wstar] (hWstar : Fintype.card Wstar = r) (vstar : Wstar) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀,
      ∃ (Fstar : UniformHypergraph r (Fin t)) (π₀ : Orient Fstar Wstar),
        ((r + 2 : ℕ) : ℕ∞) ≤ Fstar.toHypergraph.egirth ∧
        ∀ S : Finset (Fin t),
          (t : ℝ) ^ (1 - 1 / (5 * (r : ℝ) ^ 2)) ≤ (#S : ℝ) → #S ≤ t - 1 →
            ∃ e : Fstar.edges, #(e.1 \ S) = 1 ∧ (π₀ e vstar).1 ∉ S := by
  classical
  let δ : ℝ := 1 / (5 * (r : ℝ) ^ 2)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_lt : δ < 1 / 10 := by
    dsimp [δ]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨t₁, ht₁⟩ := exists_threshold_egirth_ge_and_sEdge_card_ge hr
  set α : ℝ := 3 / (20 * (r : ℝ))
  have hα_pos : 0 < α := by dsimp [α]; positivity
  set C : ℝ := (1 / 10) * ((1 / 2 : ℝ) ^ (r - 1) / ((r - 1).factorial : ℝ)) /
    (r.factorial : ℝ)
  have hC_pos : 0 < C := by
    dsimp [C]
    have hfac1 : (0 : ℝ) < ((r - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hfac2 : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  set M : ℝ := max 2 (max ((2 * (r : ℝ)) ^ (1 / (1 - δ))) ((4 / (α * C)) ^ (1 / α)))
  refine ⟨max t₁ (Nat.ceil M + 2), fun t ht ↦ ?_⟩
  have ht_t₁ : t₁ ≤ t := (le_max_left _ _).trans ht
  have ht_M : M ≤ (t : ℝ) := by
    have hceil : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
    have hle : Nat.ceil M + 2 ≤ t := (le_max_right _ _).trans ht
    have hleR : (Nat.ceil M : ℝ) + 2 ≤ (t : ℝ) := by exact_mod_cast hle
    linarith
  have ht_ge2 : (2 : ℝ) ≤ (t : ℝ) := (le_max_left _ _).trans ht_M
  have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
  have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by linarith
  obtain ⟨Fstar, hgirth, _, hsEdge⟩ := ht₁ t ht_t₁
  let ValidS : Finset (Finset (Fin t)) :=
    univ.powerset.filter (fun S ↦ (t : ℝ) ^ (1 - δ) ≤ (#S : ℝ) ∧ #S ≤ t - 1)
  let E_of : Finset (Fin t) → Finset Fstar.edges := fun S ↦
    (univ : Finset Fstar.edges).filter (fun e ↦ #(e.1 \ S) = 1)
  let BadFor : Finset (Fin t) → Finset (Orient Fstar Wstar) := fun S ↦
    (univ : Finset (Orient Fstar Wstar)).filter (fun π ↦ ∀ e ∈ E_of S, (π e vstar).1 ∈ S)
  have hN_pos : (0 : ℝ) < (Fintype.card (Orient Fstar Wstar) : ℝ) := by
    rw [Fintype.card_pi, Nat.cast_prod]
    refine prod_pos fun e _ ↦ ?_
    have hcard_e : Fintype.card Wstar = Fintype.card e.1 := by
      simp [hWstar, Fstar.edge_card e.1 e.2]
    rw [card_equiv_eq_factorial hcard_e]
    exact Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hES_bound : ∀ S ∈ ValidS,
      4 * ((t - #S : ℕ) : ℝ) * Real.log (t : ℝ) ≤ (#(E_of S) : ℝ) / (r.factorial : ℝ) := by
    intro S hS
    obtain ⟨_, hS_lo, hS_le⟩ := mem_filter.mp hS
    have hS_lt : #S < t := by omega
    obtain ⟨hge_cap, hdiff_eq⟩ := hsEdge S hS_lo hS_lt
    have hES_eq : #(E_of S) = #(Fstar.edges.filter fun e ↦ #(e \ S) = 1) := by
      dsimp only [E_of]
      refine Finset.card_bij (fun e _ ↦ e.1) (fun e he ↦ ?_)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun e he ↦ ?_)
      · exact mem_filter.mpr ⟨e.2, (mem_filter.mp he).2⟩
      · obtain ⟨heF, hcard⟩ := mem_filter.mp he
        exact ⟨⟨e, heF⟩, mem_filter.mpr ⟨mem_univ _, hcard⟩, rfl⟩
    have h2r_le_S : 2 * (r : ℝ) ≤ (#S : ℝ) := by
      have hM1 : (2 * (r : ℝ)) ^ (1 / (1 - δ)) ≤ (t : ℝ) :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans ht_M
      have h1 : 2 * (r : ℝ) ≤ (t : ℝ) ^ (1 - δ) := by
        calc 2 * (r : ℝ) = ((2 * (r : ℝ)) ^ (1 / (1 - δ))) ^ (1 - δ) := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one]
          _ ≤ (t : ℝ) ^ (1 - δ) := Real.rpow_le_rpow (by positivity) hM1 (by linarith)
      exact h1.trans hS_lo
    have h2r_nat : 2 * r ≤ #S := by exact_mod_cast h2r_le_S
    have hdesc_ge : ((#S : ℝ) / 2) ^ (r - 1) ≤ ((#S).descFactorial (r - 1) : ℝ) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      have hcard_range : #(range (r - 1)) = r - 1 := card_range (r - 1)
      calc ((#S : ℝ) / 2) ^ (r - 1)
          = ∏ _i ∈ range (r - 1), ((#S : ℝ) / 2) := by rw [prod_const, hcard_range]
        _ ≤ ∏ i ∈ range (r - 1), ((#S - i : ℕ) : ℝ) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
            rw [mem_range] at hi
            have hle_sub : #S ≤ 2 * (#S - i) := by omega
            have hle_subR : (#S : ℝ) ≤ 2 * ((#S - i : ℕ) : ℝ) := by exact_mod_cast hle_sub
            linarith
    have hchoose_ge :
        ((1 / 2 : ℝ) ^ (r - 1) / ((r - 1).factorial : ℝ)) *
            (t : ℝ) ^ ((1 - δ) * ((r : ℝ) - 1)) ≤
          ((#S).choose (r - 1) : ℝ) := by
      have hfac_pos : (0 : ℝ) < ((r - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hdesc_eq : (((r - 1).factorial : ℝ) * ((#S).choose (r - 1) : ℝ)) =
          ((#S).descFactorial (r - 1) : ℝ) := by
        exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose #S (r - 1)).symm
      have hS_pow : ((t : ℝ) ^ (1 - δ)) ^ (r - 1) ≤ (#S : ℝ) ^ (r - 1) :=
        pow_le_pow_left₀ (by positivity) hS_lo (r - 1)
      have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
      calc ((1 / 2 : ℝ) ^ (r - 1) / ((r - 1).factorial : ℝ)) *
              (t : ℝ) ^ ((1 - δ) * ((r : ℝ) - 1))
          = ((1 / 2 : ℝ) ^ (r - 1) * ((t : ℝ) ^ (1 - δ)) ^ (r - 1)) /
              ((r - 1).factorial : ℝ) := by
            rw [← Real.rpow_natCast ((t : ℝ) ^ (1 - δ)), ← Real.rpow_mul ht_pos.le, hr1_cast]
            ring
        _ ≤ ((1 / 2 : ℝ) ^ (r - 1) * (#S : ℝ) ^ (r - 1)) / ((r - 1).factorial : ℝ) := by
            gcongr
        _ = ((#S : ℝ) / 2) ^ (r - 1) / ((r - 1).factorial : ℝ) := by
            rw [div_pow, div_pow, one_pow]
            ring
        _ ≤ ((#S).descFactorial (r - 1) : ℝ) / ((r - 1).factorial : ℝ) := by gcongr
        _ = ((#S).choose (r - 1) : ℝ) := by rw [← hdesc_eq, mul_div_cancel_left₀ _ hfac_pos.ne']
    have hexp_ge : 2 * α ≤ (1 - δ) * ((r : ℝ) - 1) + ((1 : ℝ) - (r : ℝ) + 1 / (2 * (r : ℝ))) := by
      dsimp [α, δ]
      have h1 : ((r : ℝ) - 1) / (5 * (r : ℝ) ^ 2) ≤ (r : ℝ) / (5 * (r : ℝ) ^ 2) := by
        gcongr; linarith
      have h2 : (r : ℝ) / (5 * (r : ℝ) ^ 2) = 1 / (5 * (r : ℝ)) := by field_simp
      have hlin : (1 - 1 / (5 * (r : ℝ) ^ 2)) * ((r : ℝ) - 1) +
          ((1 : ℝ) - (r : ℝ) + 1 / (2 * (r : ℝ))) =
          1 / (2 * (r : ℝ)) - ((r : ℝ) - 1) / (5 * (r : ℝ) ^ 2) := by ring
      linarith [show 2 * (3 / (20 * (r : ℝ))) = 3 / (10 * (r : ℝ)) by ring,
        show 1 / (2 * (r : ℝ)) - 1 / (5 * (r : ℝ)) = 3 / (10 * (r : ℝ)) by ring]
    have hlog_le : Real.log (t : ℝ) ≤ (t : ℝ) ^ α / α := by
      have hlog1 : Real.log ((t : ℝ) ^ α) ≤ (t : ℝ) ^ α - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht_pos α)
      rw [Real.log_rpow ht_pos] at hlog1
      rw [le_div_iff₀ hα_pos]
      linarith
    have hC_tα : 4 / α ≤ C * (t : ℝ) ^ α := by
      have hM2 : (4 / (α * C)) ^ (1 / α) ≤ (t : ℝ) :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans ht_M
      have h1 : 4 / (α * C) ≤ (t : ℝ) ^ α := by
        calc 4 / (α * C) = ((4 / (α * C)) ^ (1 / α)) ^ α := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα_pos.ne', Real.rpow_one]
          _ ≤ (t : ℝ) ^ α := Real.rpow_le_rpow (by positivity) hM2 hα_pos.le
      calc 4 / α = C * (4 / (α * C)) := by field_simp
        _ ≤ C * (t : ℝ) ^ α := mul_le_mul_of_nonneg_left h1 hC_pos.le
    have h4log : 4 * Real.log (t : ℝ) ≤ C * (t : ℝ) ^ (2 * α) := by
      have h2α : (t : ℝ) ^ (2 * α) = (t : ℝ) ^ α * (t : ℝ) ^ α := by
        rw [two_mul, Real.rpow_add ht_pos]
      calc 4 * Real.log (t : ℝ)
          ≤ 4 * ((t : ℝ) ^ α / α) := mul_le_mul_of_nonneg_left hlog_le (by norm_num)
        _ = (4 / α) * (t : ℝ) ^ α := by ring
        _ ≤ (C * (t : ℝ) ^ α) * (t : ℝ) ^ α :=
            mul_le_mul_of_nonneg_right hC_tα (Real.rpow_nonneg ht_pos.le _)
        _ = C * (t : ℝ) ^ (2 * α) := by rw [h2α]; ring
    have hm_nonneg : (0 : ℝ) ≤ ((t - #S : ℕ) : ℝ) := Nat.cast_nonneg _
    have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [hES_eq, hdiff_eq]
    calc 4 * ((t - #S : ℕ) : ℝ) * Real.log (t : ℝ)
        = ((t - #S : ℕ) : ℝ) * (4 * Real.log (t : ℝ)) := by ring
      _ ≤ ((t - #S : ℕ) : ℝ) * (C * (t : ℝ) ^ (2 * α)) :=
          mul_le_mul_of_nonneg_left h4log hm_nonneg
      _ ≤ ((t - #S : ℕ) : ℝ) *
            (C * (t : ℝ) ^
              ((1 - δ) * ((r : ℝ) - 1) + ((1 : ℝ) - (r : ℝ) + 1 / (2 * (r : ℝ))))) := by
          gcongr
      _ = ((1 / 10) * (((1 / 2 : ℝ) ^ (r - 1) / ((r - 1).factorial : ℝ)) *
            (t : ℝ) ^ ((1 - δ) * ((r : ℝ) - 1))) * ((t - #S : ℕ) : ℝ) *
            (t : ℝ) ^ ((1 : ℝ) - (r : ℝ) + 1 / (2 * (r : ℝ)))) / (r.factorial : ℝ) := by
          dsimp [C]
          rw [Real.rpow_add ht_pos]
          ring
      _ ≤ ((1 / 10) * ((#S).choose (r - 1) : ℝ) * ((t - #S : ℕ) : ℝ) *
            (t : ℝ) ^ ((1 : ℝ) - (r : ℝ) + 1 / (2 * (r : ℝ)))) / (r.factorial : ℝ) := by
          gcongr
      _ ≤ (#(Fstar.edges.filter fun e ↦ #(e ∩ S) = r - 1) : ℝ) / (r.factorial : ℝ) := by
          gcongr
  have hsum_bad_lt :
      ∑ S ∈ ValidS, (#(BadFor S) : ℝ) < (Fintype.card (Orient Fstar Wstar) : ℝ) := by
    have hterm : ∀ S ∈ ValidS,
        (#(BadFor S) : ℝ) ≤
          (t : ℝ) ^ (-(4 : ℝ) * ((t - #S : ℕ) : ℝ)) * (Fintype.card (Orient Fstar Wstar) : ℝ) := by
      intro S hS
      have hbad1 := card_badOrient_le hr vstar Fstar S
      have h1sub : (1 - 1 / (r : ℝ)) ^ (#(E_of S)) ≤
          Real.exp (- ((#(E_of S) : ℝ) / (r.factorial : ℝ))) := by
        have hfac_ge : (r : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.self_le_factorial r
        have hle_exp : 1 - 1 / (r : ℝ) ≤ Real.exp (- (1 / (r : ℝ))) := by
          linarith [Real.add_one_le_exp (- (1 / (r : ℝ)))]
        calc (1 - 1 / (r : ℝ)) ^ (#(E_of S))
            ≤ (Real.exp (- (1 / (r : ℝ)))) ^ (#(E_of S)) :=
              pow_le_pow_left₀
                (by linarith [show 1 / (r : ℝ) ≤ 1 by rw [div_le_one hr_pos]; linarith])
                hle_exp _
          _ = Real.exp (- ((#(E_of S) : ℝ) / (r : ℝ))) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp (- ((#(E_of S) : ℝ) / (r.factorial : ℝ))) := by
              rw [Real.exp_le_exp]
              gcongr
      have hexp_le : Real.exp (- ((#(E_of S) : ℝ) / (r.factorial : ℝ))) ≤
          (t : ℝ) ^ (-(4 : ℝ) * ((t - #S : ℕ) : ℝ)) := by
        have h4 := hES_bound S hS
        calc Real.exp (- ((#(E_of S) : ℝ) / (r.factorial : ℝ)))
            ≤ Real.exp (-(4 * ((t - #S : ℕ) : ℝ) * Real.log (t : ℝ))) := by
              rw [Real.exp_le_exp]; linarith
          _ = Real.exp (Real.log (t : ℝ) * (-(4 : ℝ) * ((t - #S : ℕ) : ℝ))) := by congr 1; ring
          _ = (t : ℝ) ^ (-(4 : ℝ) * ((t - #S : ℕ) : ℝ)) := (Real.rpow_def_of_pos ht_pos _).symm
      exact hbad1.trans (mul_le_mul_of_nonneg_right (h1sub.trans hexp_le) hN_pos.le)
    have hfib : ∑ S ∈ ValidS, (t : ℝ) ^ (-(4 : ℝ) * ((t - #S : ℕ) : ℝ)) ≤
        ∑ m ∈ Icc 1 t,
          (#(ValidS.filter (fun S ↦ t - #S = m)) : ℝ) * (t : ℝ) ^ (-(4 : ℝ) * (m : ℝ)) := by
      rw [← sum_fiberwise_of_maps_to (g := fun S ↦ t - #S) (t := Icc 1 t)]
      · refine sum_le_sum fun m _ ↦ ?_
        rw [sum_congr rfl (fun S hS ↦ by rw [(mem_filter.mp hS).2]), sum_const, nsmul_eq_mul]
      · intro S hS
        obtain ⟨_, _, hSle⟩ := mem_filter.mp hS
        exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hfib_term : ∀ m ∈ Icc 1 t,
        (#(ValidS.filter (fun S ↦ t - #S = m)) : ℝ) * (t : ℝ) ^ (-(4 : ℝ) * (m : ℝ)) ≤
          (t : ℝ) ^ (-(2 : ℝ)) := by
      intro m hm
      obtain ⟨hm1, hmt⟩ := mem_Icc.mp hm
      have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have hsub_choose : #(ValidS.filter (fun S ↦ t - #S = m)) ≤ t.choose m := by
        have hsub : ValidS.filter (fun S ↦ t - #S = m) ⊆
            (univ : Finset (Fin t)).powersetCard (t - m) := by
          intro S hS
          obtain ⟨hSV, hdiff⟩ := mem_filter.mp hS
          obtain ⟨hSpow, _, hSle⟩ := mem_filter.mp hSV
          exact mem_powersetCard.mpr ⟨mem_powerset.mp hSpow, by omega⟩
        calc #(ValidS.filter (fun S ↦ t - #S = m))
            ≤ #((univ : Finset (Fin t)).powersetCard (t - m)) := card_le_card hsub
          _ = t.choose (t - m) := by rw [card_powersetCard, card_univ, Fintype.card_fin]
          _ = t.choose m := Nat.choose_symm hmt
      have hchoose_pow : (t.choose m : ℝ) ≤ (t : ℝ) ^ (m : ℝ) := by
        have hnat : t.choose m ≤ t ^ m := calc
          t.choose m ≤ m.factorial * t.choose m := Nat.le_mul_of_pos_left _ (Nat.factorial_pos m)
          _ = t.descFactorial m := (Nat.descFactorial_eq_factorial_mul_choose t m).symm
          _ ≤ t ^ m := Nat.descFactorial_le_pow t m
        rw [Real.rpow_natCast]
        exact_mod_cast hnat
      calc (#(ValidS.filter (fun S ↦ t - #S = m)) : ℝ) * (t : ℝ) ^ (-(4 : ℝ) * (m : ℝ))
          ≤ (t.choose m : ℝ) * (t : ℝ) ^ (-(4 : ℝ) * (m : ℝ)) := by gcongr
        _ ≤ (t : ℝ) ^ (m : ℝ) * (t : ℝ) ^ (-(4 : ℝ) * (m : ℝ)) := by gcongr
        _ = (t : ℝ) ^ ((m : ℝ) + -(4 : ℝ) * (m : ℝ)) := (Real.rpow_add ht_pos _ _).symm
        _ ≤ (t : ℝ) ^ (-(2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le ht_ge1 (by linarith)
    have hsum_Icc : ∑ m ∈ Icc 1 t, (t : ℝ) ^ (-(2 : ℝ)) < 1 := by
      rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      have hrpow2 : (t : ℝ) ^ (-(2 : ℝ)) = ((t : ℝ) ^ 2)⁻¹ := by
        rw [Real.rpow_neg ht_pos.le, Real.rpow_two]
      rw [hrpow2, ← div_eq_mul_inv, div_lt_one (by positivity)]
      nlinarith
    calc ∑ S ∈ ValidS, (#(BadFor S) : ℝ)
        ≤ ∑ S ∈ ValidS,
            (t : ℝ) ^ (-(4 : ℝ) * ((t - #S : ℕ) : ℝ)) * (Fintype.card (Orient Fstar Wstar) : ℝ) :=
          sum_le_sum hterm
      _ = (∑ S ∈ ValidS, (t : ℝ) ^ (-(4 : ℝ) * ((t - #S : ℕ) : ℝ))) *
            (Fintype.card (Orient Fstar Wstar) : ℝ) := (sum_mul _ _ _).symm
      _ ≤ (∑ m ∈ Icc 1 t,
            (#(ValidS.filter (fun S ↦ t - #S = m)) : ℝ) * (t : ℝ) ^ (-(4 : ℝ) * (m : ℝ))) *
            (Fintype.card (Orient Fstar Wstar) : ℝ) :=
          mul_le_mul_of_nonneg_right hfib hN_pos.le
      _ ≤ (∑ m ∈ Icc 1 t, (t : ℝ) ^ (-(2 : ℝ))) * (Fintype.card (Orient Fstar Wstar) : ℝ) :=
          mul_le_mul_of_nonneg_right (sum_le_sum hfib_term) hN_pos.le
      _ < 1 * (Fintype.card (Orient Fstar Wstar) : ℝ) :=
          mul_lt_mul_of_pos_right hsum_Icc hN_pos
      _ = (Fintype.card (Orient Fstar Wstar) : ℝ) := one_mul _
  have hunion_lt : #(ValidS.biUnion BadFor) < Fintype.card (Orient Fstar Wstar) := by
    have hcard_le : (#(ValidS.biUnion BadFor) : ℝ) ≤ ∑ S ∈ ValidS, (#(BadFor S) : ℝ) := by
      exact_mod_cast card_biUnion_le
    exact_mod_cast hcard_le.trans_lt hsum_bad_lt
  have hex_good : ((univ : Finset (Orient Fstar Wstar)) \ ValidS.biUnion BadFor).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset (subset_univ _), card_univ]
    omega
  obtain ⟨π₀, hπ₀⟩ := hex_good
  refine ⟨Fstar, π₀, hgirth, fun S hS_lo hS_le ↦ ?_⟩
  have hS_mem : S ∈ ValidS := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ S), hS_lo, hS_le⟩
  have hnot_bad : π₀ ∉ BadFor S := fun hbad ↦
    (mem_sdiff.mp hπ₀).2 (mem_biUnion.mpr ⟨S, hS_mem, hbad⟩)
  simp only [BadFor, mem_filter] at hnot_bad
  have hall_bad : ¬ ∀ e ∈ E_of S, (π₀ e vstar).1 ∈ S := fun hall ↦
    hnot_bad ⟨mem_univ _, hall⟩
  push Not at hall_bad
  obtain ⟨e, heES, henot⟩ := hall_bad
  exact ⟨e, (mem_filter.mp heES).2, henot⟩

end RandomOrient

end Papers.arxiv_2407_03121

end
