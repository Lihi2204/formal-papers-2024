module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnab Char, T. Karthick, "An optimal
   chromatic bound for ($P_2+P_3$, gem)-free graphs", arXiv:2405.17819,
   https://arxiv.org/abs/2405.17819v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ErdosHajnal.Basic
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph
public import TauCeti.Combinatorics.SimpleGraph.Sum

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Forbidden Subgraphs, Observations, and `C₅`-Free Perfection Bridge

Core definitions of `p2PlusP3Graph`, `gemGraph`, `IsP2P3GemFree`, observations `(a)` and `(b)`,
the `C₅`-free Berge/SPGT perfection bridge, `C₅` symmetries, and the special graphs `F₁`, `F₁'`,
`F₁''`, `F₂`, `F₃` from Arnab Char and T. Karthick, *An optimal chromatic bound for
($P_2+P_3$, gem)-free graphs* (`arXiv:2405.17819`,
`P2P3-Gem-27-05-Final.tex`, Section 1 and Section 4.4).

## Main declarations

- **Forbidden graphs and class**: `p2PlusP3Graph`, `gemGraph`, `IsP2P3GemFree`,
  `p2PlusP3EmbeddingOfVertices`, `gemEmbeddingOfVertices`, `diamondEmbeddingOfVertices`,
  `complP1PlusP3ComplIsoDiamondGraph`, `not_complP1PlusP3IsoDiamondGraph`.
- **Observations and Berge/`C₅`-free bridge**: `isCograph_of_pathGraph_three_free`,
  `isPerfect_of_pathGraph_three_free`, `isCograph_induce_neighborSet_of_gem_free`,
  `isPerfect_induce_neighborSet_of_gem_free`, `nonempty_p2PlusP3_embedding_cycleGraph`,
  `nonempty_gem_embedding_compl_cycleGraph`, `IsP2P3GemFree.isBerge_of_cycleFive_free`,
  `IsP2P3GemFree.isPerfect_of_cycleFive_free`.

## Source correspondence

- **Section 1, lines 85–90**: `p2PlusP3Graph`, `gemGraph`, `IsP2P3GemFree`.
- **Section 1, lines 179–193**: observations `(a)` and `(b)`.
- **Section 4.4**: `nonempty_p2PlusP3_embedding_cycleGraph`,
  `nonempty_gem_embedding_compl_cycleGraph`, `IsP2P3GemFree.isBerge_of_cycleFive_free`,
  `IsP2P3GemFree.isPerfect_of_cycleFive_free`.

## Formalization Notes

- **Line 88 (`\overline{P_1+P_3}` vs diamond)**: Section 1 (line 88) writes "A *diamond* is the
  complement graph of a $P_1+P_3$". However, $\overline{P_1+P_3}$ has $4$ edges (the paw graph),
  whereas the diamond graph $K_4 - e = \overline{P_1 + \overline{P_3}}$ used in Section 2
  (line 203, $E(D) = \{v_1 v_2, v_2 v_3, v_3 v_1, x v_2, x v_3\}$) has $5$ edges.
  We prove `not_complP1PlusP3IsoDiamondGraph` and `complP1PlusP3ComplIsoDiamondGraph`.
-/

public section

namespace Papers.arxiv_2405_17819

open SimpleGraph Function

/-! ### 1. Forbidden Graphs (`P_2 + P_3`, `gem`, `diamond`) and `(P_2+P_3, gem)`-Free Class -/

section ForbiddenGraphs

/-- The 5-vertex graph `P₂ + P₃` on `Fin 2 ⊕ Fin 3`. -/
@[expose] def p2PlusP3Graph : SimpleGraph (Fin 2 ⊕ Fin 3) :=
  pathGraph 2 ⊕g pathGraph 3

/-- Definitional expansion of `p2PlusP3Graph`. -/
lemma p2PlusP3Graph_def :
    p2PlusP3Graph = (pathGraph 2 ⊕g pathGraph 3) := rfl

/-- Decidable adjacency for `p2PlusP3Graph`. -/
instance instDecidableRelP2PlusP3Graph : DecidableRel p2PlusP3Graph.Adj :=
  TauCeti.instDecidableRelSumAdj (pathGraph 2) (pathGraph 3)

@[simp]
lemma p2PlusP3Graph_adj_inl {u v : Fin 2} :
    p2PlusP3Graph.Adj (.inl u) (.inl v) ↔ u ≠ v := by
  simp [p2PlusP3Graph_def, pathGraph_two_eq_top]

@[simp]
lemma p2PlusP3Graph_adj_inr {u v : Fin 3} :
    p2PlusP3Graph.Adj (.inr u) (.inr v) ↔ u.val + 1 = v.val ∨ v.val + 1 = u.val := by
  simp [p2PlusP3Graph_def, pathGraph_adj]

@[simp]
lemma not_p2PlusP3Graph_adj_inl_inr (u : Fin 2) (v : Fin 3) :
    ¬ p2PlusP3Graph.Adj (.inl u) (.inr v) := by
  simp [p2PlusP3Graph_def]

@[simp]
lemma not_p2PlusP3Graph_adj_inr_inl (u : Fin 3) (v : Fin 2) :
    ¬ p2PlusP3Graph.Adj (.inr u) (.inl v) := by
  simp [p2PlusP3Graph_def]

lemma p2PlusP3Graph_adj {x y : Fin 2 ⊕ Fin 3} :
    p2PlusP3Graph.Adj x y ↔
      (∃ u v : Fin 2, x = .inl u ∧ y = .inl v ∧ u ≠ v) ∨
      (∃ u v : Fin 3, x = .inr u ∧ y = .inr v ∧
        (u.val + 1 = v.val ∨ v.val + 1 = u.val)) := by
  cases x <;> cases y <;> simp

/-- Construct an induced embedding `p2PlusP3Graph ↪g G` from an edge `u₁u₂` and an induced path
`w₁w₂w₃` with no cross-edges between `{u₁, u₂}` and `{w₁, w₂, w₃}`. -/
@[expose] def p2PlusP3EmbeddingOfVertices {V : Type*} {G : SimpleGraph V}
    (u₁ u₂ w₁ w₂ w₃ : V)
    (hw₁₃ : w₁ ≠ w₃)
    (hu₁₂ : G.Adj u₁ u₂)
    (hw₁₂ : G.Adj w₁ w₂) (hw₂₃ : G.Adj w₂ w₃) (hnw₁₃ : ¬ G.Adj w₁ w₃)
    (h11 : ¬ G.Adj u₁ w₁) (h12 : ¬ G.Adj u₁ w₂) (h13 : ¬ G.Adj u₁ w₃)
    (h21 : ¬ G.Adj u₂ w₁) (h22 : ¬ G.Adj u₂ w₂) (h23 : ¬ G.Adj u₂ w₃) :
    p2PlusP3Graph ↪g G where
  toFun
    | .inl 0 => u₁
    | .inl 1 => u₂
    | .inr 0 => w₁
    | .inr 1 => w₂
    | .inr 2 => w₃
  inj' := by
    have h1w1 : u₁ ≠ w₁ := fun h ↦ h21 (h ▸ hu₁₂.symm)
    have h1w2 : u₁ ≠ w₂ := fun h ↦ h22 (h ▸ hu₁₂.symm)
    have h1w3 : u₁ ≠ w₃ := fun h ↦ h23 (h ▸ hu₁₂.symm)
    have h2w1 : u₂ ≠ w₁ := fun h ↦ h11 (h ▸ hu₁₂)
    have h2w2 : u₂ ≠ w₂ := fun h ↦ h12 (h ▸ hu₁₂)
    have h2w3 : u₂ ≠ w₃ := fun h ↦ h13 (h ▸ hu₁₂)
    rintro (a | a) (b | b) heq <;> fin_cases a <;> fin_cases b <;>
      first
      | rfl
      | exact absurd heq (by first
          | exact hu₁₂.ne | exact hu₁₂.ne.symm
          | exact hw₁₂.ne | exact hw₁₂.ne.symm
          | exact hw₂₃.ne | exact hw₂₃.ne.symm
          | exact hw₁₃ | exact hw₁₃.symm
          | exact h1w1 | exact h1w1.symm
          | exact h1w2 | exact h1w2.symm
          | exact h1w3 | exact h1w3.symm
          | exact h2w1 | exact h2w1.symm
          | exact h2w2 | exact h2w2.symm
          | exact h2w3 | exact h2w3.symm)
  map_rel_iff' {x y} := by
    have hu₂₁ := hu₁₂.symm; have hw₂₁ := hw₁₂.symm; have hw₃₂ := hw₂₃.symm
    have hnw₃₁ : ¬ G.Adj w₃ w₁ := fun h ↦ hnw₁₃ h.symm
    have hw11 : ¬ G.Adj w₁ u₁ := fun h ↦ h11 h.symm
    have hw21 : ¬ G.Adj w₂ u₁ := fun h ↦ h12 h.symm
    have hw31 : ¬ G.Adj w₃ u₁ := fun h ↦ h13 h.symm
    have hw12 : ¬ G.Adj w₁ u₂ := fun h ↦ h21 h.symm
    have hw22 : ¬ G.Adj w₂ u₂ := fun h ↦ h22 h.symm
    have hw32 : ¬ G.Adj w₃ u₂ := fun h ↦ h23 h.symm
    rcases x with a | a <;> rcases y with b | b <;> fin_cases a <;> fin_cases b <;>
      simp [hu₁₂, hu₂₁, hw₁₂, hw₂₁, hw₂₃, hw₃₂, hnw₁₃, hnw₃₁,
        h11, h12, h13, h21, h22, h23, hw11, hw21, hw31, hw12, hw22, hw32]

section P2PlusP3Simp
variable {V : Type*} {G : SimpleGraph V}
  (u₁ u₂ w₁ w₂ w₃ : V) (hw₁₃ : w₁ ≠ w₃)
  (hu₁₂ : G.Adj u₁ u₂) (hw₁₂ : G.Adj w₁ w₂) (hw₂₃ : G.Adj w₂ w₃) (hnw₁₃ : ¬ G.Adj w₁ w₃)
  (h11 : ¬ G.Adj u₁ w₁) (h12 : ¬ G.Adj u₁ w₂) (h13 : ¬ G.Adj u₁ w₃)
  (h21 : ¬ G.Adj u₂ w₁) (h22 : ¬ G.Adj u₂ w₂) (h23 : ¬ G.Adj u₂ w₃)

@[simp] lemma p2PlusP3EmbeddingOfVertices_inl_zero :
    p2PlusP3EmbeddingOfVertices u₁ u₂ w₁ w₂ w₃ hw₁₃ hu₁₂ hw₁₂ hw₂₃ hnw₁₃
      h11 h12 h13 h21 h22 h23 (.inl 0) = u₁ := rfl
@[simp] lemma p2PlusP3EmbeddingOfVertices_inl_one :
    p2PlusP3EmbeddingOfVertices u₁ u₂ w₁ w₂ w₃ hw₁₃ hu₁₂ hw₁₂ hw₂₃ hnw₁₃
      h11 h12 h13 h21 h22 h23 (.inl 1) = u₂ := rfl
@[simp] lemma p2PlusP3EmbeddingOfVertices_inr_zero :
    p2PlusP3EmbeddingOfVertices u₁ u₂ w₁ w₂ w₃ hw₁₃ hu₁₂ hw₁₂ hw₂₃ hnw₁₃
      h11 h12 h13 h21 h22 h23 (.inr 0) = w₁ := rfl
@[simp] lemma p2PlusP3EmbeddingOfVertices_inr_one :
    p2PlusP3EmbeddingOfVertices u₁ u₂ w₁ w₂ w₃ hw₁₃ hu₁₂ hw₁₂ hw₂₃ hnw₁₃
      h11 h12 h13 h21 h22 h23 (.inr 1) = w₂ := rfl
@[simp] lemma p2PlusP3EmbeddingOfVertices_inr_two :
    p2PlusP3EmbeddingOfVertices u₁ u₂ w₁ w₂ w₃ hw₁₃ hu₁₂ hw₁₂ hw₂₃ hnw₁₃
      h11 h12 h13 h21 h22 h23 (.inr 2) = w₃ := rfl
end P2PlusP3Simp

/-- The 5-vertex gem graph `(P₁ + P₄)ᶜ` on `Fin 1 ⊕ Fin 4`. -/
@[expose] def gemGraph : SimpleGraph (Fin 1 ⊕ Fin 4) :=
  (pathGraph 1 ⊕g pathGraph 4)ᶜ

/-- Definitional expansion of `gemGraph`. -/
lemma gemGraph_def :
    gemGraph = (pathGraph 1 ⊕g pathGraph 4)ᶜ := rfl

/-- Decidable adjacency for `gemGraph`. -/
instance instDecidableRelGemGraph : DecidableRel gemGraph.Adj := by
  let _ : DecidableRel (pathGraph 1 ⊕g pathGraph 4).Adj :=
    TauCeti.instDecidableRelSumAdj (pathGraph 1) (pathGraph 4)
  exact inferInstanceAs (DecidableRel (pathGraph 1 ⊕g pathGraph 4)ᶜ.Adj)

@[simp]
lemma not_gemGraph_adj_inl (u v : Fin 1) :
    ¬ gemGraph.Adj (.inl u) (.inl v) := by
  have huv : u = v := Subsingleton.elim u v
  subst huv
  simp [gemGraph_def]

@[simp]
lemma gemGraph_adj_inl_inr (u : Fin 1) (v : Fin 4) :
    gemGraph.Adj (.inl u) (.inr v) := by
  simp [gemGraph_def]

@[simp]
lemma gemGraph_adj_inr_inl (u : Fin 4) (v : Fin 1) :
    gemGraph.Adj (.inr u) (.inl v) := by
  simp [gemGraph_def]

@[simp]
lemma gemGraph_adj_inr {u v : Fin 4} :
    gemGraph.Adj (.inr u) (.inr v) ↔
      u ≠ v ∧ ¬ (u.val + 1 = v.val ∨ v.val + 1 = u.val) := by
  simp [gemGraph_def, compl_adj, pathGraph_adj]

lemma gemGraph_adj {x y : Fin 1 ⊕ Fin 4} :
    gemGraph.Adj x y ↔
      (∃ (u : Fin 1) (v : Fin 4), x = .inl u ∧ y = .inr v) ∨
      (∃ (u : Fin 4) (v : Fin 1), x = .inr u ∧ y = .inl v) ∨
      (∃ u v : Fin 4, x = .inr u ∧ y = .inr v ∧ u ≠ v ∧
        ¬ (u.val + 1 = v.val ∨ v.val + 1 = u.val)) := by
  cases x <;> cases y <;> simp

/-- Construct an induced embedding `gemGraph ↪g G` from a universal vertex `z` adjacent to an
induced path `a - b - c - d`.
Note: in `Fin 1 ⊕ Fin 4`, the complement `(pathGraph 4)ᶜ` has path `2 - 0 - 3 - 1`, so we map
`.inl 0 ↦ z`, `.inr 2 ↦ a`, `.inr 0 ↦ b`, `.inr 3 ↦ c`, `.inr 1 ↦ d`. -/
@[expose] def gemEmbeddingOfVertices {V : Type*} {G : SimpleGraph V}
    (z a b c d : V)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d)
    (hza : G.Adj z a) (hzb : G.Adj z b) (hzc : G.Adj z c) (hzd : G.Adj z d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hnac : ¬ G.Adj a c) (hnad : ¬ G.Adj a d) (hnbd : ¬ G.Adj b d) :
    gemGraph ↪g G where
  toFun
    | .inl 0 => z
    | .inr 0 => b
    | .inr 1 => d
    | .inr 2 => a
    | .inr 3 => c
  inj' := by
    rintro (u | u) (v | v) heq <;> fin_cases u <;> fin_cases v <;>
      first
      | rfl
      | exact absurd heq (by first
          | exact hza.ne | exact hza.ne.symm
          | exact hzb.ne | exact hzb.ne.symm
          | exact hzc.ne | exact hzc.ne.symm
          | exact hzd.ne | exact hzd.ne.symm
          | exact hab.ne | exact hab.ne.symm
          | exact hbc.ne | exact hbc.ne.symm
          | exact hcd.ne | exact hcd.ne.symm
          | exact hac | exact hac.symm
          | exact had | exact had.symm
          | exact hbd | exact hbd.symm)
  map_rel_iff' {x y} := by
    have haz := hza.symm; have hbz := hzb.symm; have hcz := hzc.symm; have hdz := hzd.symm
    have hba := hab.symm; have hcb := hbc.symm; have hdc := hcd.symm
    have hnca : ¬ G.Adj c a := fun h ↦ hnac h.symm
    have hnda : ¬ G.Adj d a := fun h ↦ hnad h.symm
    have hndb : ¬ G.Adj d b := fun h ↦ hnbd h.symm
    rcases x with u | u <;> rcases y with v | v <;> fin_cases u <;> fin_cases v <;>
      simp [hza, hzb, hzc, hzd, haz, hbz, hcz, hdz, hab, hbc, hcd, hba, hcb, hdc,
        hnac, hnad, hnbd, hnca, hnda, hndb]

section GemSimp
variable {V : Type*} {G : SimpleGraph V}
  (z a b c d : V)
  (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d)
  (hza : G.Adj z a) (hzb : G.Adj z b) (hzc : G.Adj z c) (hzd : G.Adj z d)
  (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
  (hnac : ¬ G.Adj a c) (hnad : ¬ G.Adj a d) (hnbd : ¬ G.Adj b d)

@[simp] lemma gemEmbeddingOfVertices_inl_zero :
    gemEmbeddingOfVertices z a b c d hac had hbd hza hzb hzc hzd hab hbc hcd hnac hnad hnbd
      (.inl 0) = z := rfl
@[simp] lemma gemEmbeddingOfVertices_inr_zero :
    gemEmbeddingOfVertices z a b c d hac had hbd hza hzb hzc hzd hab hbc hcd hnac hnad hnbd
      (.inr 0) = b := rfl
@[simp] lemma gemEmbeddingOfVertices_inr_one :
    gemEmbeddingOfVertices z a b c d hac had hbd hza hzb hzc hzd hab hbc hcd hnac hnad hnbd
      (.inr 1) = d := rfl
@[simp] lemma gemEmbeddingOfVertices_inr_two :
    gemEmbeddingOfVertices z a b c d hac had hbd hza hzb hzc hzd hab hbc hcd hnac hnad hnbd
      (.inr 2) = a := rfl
@[simp] lemma gemEmbeddingOfVertices_inr_three :
    gemEmbeddingOfVertices z a b c d hac had hbd hza hzb hzc hzd hab hbc hcd hnac hnad hnbd
      (.inr 3) = c := rfl
end GemSimp

/-- Construct an induced embedding `diamondGraph ↪g G` from `{v₁, v₂, v₃, x}` with triangle
`v₁v₂v₃` and `x` adjacent to `v₂, v₃` and nonadjacent to `v₁`. -/
@[expose] def diamondEmbeddingOfVertices {V : Type*} {G : SimpleGraph V}
    (v₁ v₂ v₃ x : V) (hv₁x : v₁ ≠ x)
    (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃) (h13 : G.Adj v₁ v₃)
    (hx2 : G.Adj x v₂) (hx3 : G.Adj x v₃) (hn1x : ¬ G.Adj v₁ x) :
    diamondGraph ↪g G :=
  let f : Fin 4 → V
    | 0 => v₁
    | 1 => v₂
    | 2 => v₃
    | 3 => x
  have hf_inj : Injective f := fun a b heq ↦ by
    fin_cases a <;> fin_cases b <;>
      first
      | rfl
      | exact absurd heq (by first
          | exact h12.ne | exact h12.ne.symm
          | exact h23.ne | exact h23.ne.symm
          | exact h13.ne | exact h13.ne.symm
          | exact hx2.ne | exact hx2.ne.symm
          | exact hx3.ne | exact hx3.ne.symm
          | exact hv₁x | exact hv₁x.symm)
  { toEmbedding := ⟨f, hf_inj⟩
    map_rel_iff' := fun {a b} ↦ by
      have h21 := h12.symm; have h32 := h23.symm; have h31 := h13.symm
      have h2x := hx2.symm; have h3x := hx3.symm
      have hnx1 : ¬ G.Adj x v₁ := fun h ↦ hn1x h.symm
      fin_cases a <;> fin_cases b <;>
        simp [f, diamondGraph_adj, h12, h23, h13, hx2, hx3, h21, h32, h31, h2x, h3x, hn1x, hnx1] }

@[simp]
lemma diamondEmbeddingOfVertices_apply_zero {V : Type*} {G : SimpleGraph V}
    (v₁ v₂ v₃ x : V) (hv₁x : v₁ ≠ x) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h13 : G.Adj v₁ v₃) (hx2 : G.Adj x v₂) (hx3 : G.Adj x v₃) (hn1x : ¬ G.Adj v₁ x) :
    diamondEmbeddingOfVertices v₁ v₂ v₃ x hv₁x h12 h23 h13 hx2 hx3 hn1x 0 = v₁ := rfl

@[simp]
lemma diamondEmbeddingOfVertices_apply_one {V : Type*} {G : SimpleGraph V}
    (v₁ v₂ v₃ x : V) (hv₁x : v₁ ≠ x) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h13 : G.Adj v₁ v₃) (hx2 : G.Adj x v₂) (hx3 : G.Adj x v₃) (hn1x : ¬ G.Adj v₁ x) :
    diamondEmbeddingOfVertices v₁ v₂ v₃ x hv₁x h12 h23 h13 hx2 hx3 hn1x 1 = v₂ := rfl

@[simp]
lemma diamondEmbeddingOfVertices_apply_two {V : Type*} {G : SimpleGraph V}
    (v₁ v₂ v₃ x : V) (hv₁x : v₁ ≠ x) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h13 : G.Adj v₁ v₃) (hx2 : G.Adj x v₂) (hx3 : G.Adj x v₃) (hn1x : ¬ G.Adj v₁ x) :
    diamondEmbeddingOfVertices v₁ v₂ v₃ x hv₁x h12 h23 h13 hx2 hx3 hn1x 2 = v₃ := rfl

@[simp]
lemma diamondEmbeddingOfVertices_apply_three {V : Type*} {G : SimpleGraph V}
    (v₁ v₂ v₃ x : V) (hv₁x : v₁ ≠ x) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h13 : G.Adj v₁ v₃) (hx2 : G.Adj x v₂) (hx3 : G.Adj x v₃) (hn1x : ¬ G.Adj v₁ x) :
    diamondEmbeddingOfVertices v₁ v₂ v₃ x hv₁x h12 h23 h13 hx2 hx3 hn1x 3 = x := rfl

/-- The diamond graph is isomorphic to `(P₁ + P₃ᶜ)ᶜ` (correcting the Section 1 prose typo
`\overline{P_1+P_3}`): `Fin 1 ⊕ Fin 3` under `(pathGraph 1 ⊕g (pathGraph 3)ᶜ)ᶜ` is isomorphic
to `SimpleGraph.diamondGraph`. -/
@[expose] def complP1PlusP3ComplIsoDiamondGraph :
    (pathGraph 1 ⊕g (pathGraph 3)ᶜ)ᶜ ≃g diamondGraph where
  toFun
    | .inl 0 => 1
    | .inr 0 => 0
    | .inr 1 => 2
    | .inr 2 => 3
  invFun
    | 0 => .inr 0
    | 1 => .inl 0
    | 2 => .inr 1
    | 3 => .inr 2
  left_inv x := by rcases x with u | u <;> fin_cases u <;> rfl
  right_inv y := by fin_cases y <;> rfl
  map_rel_iff' {x y} := by
    rcases x with u | u <;> rcases y with v | v <;> fin_cases u <;> fin_cases v <;>
      decide

/-- The complement `(P₁ + P₃)ᶜ` is the 4-edge paw graph, not the 5-edge `diamondGraph`. -/
theorem not_complP1PlusP3IsoDiamondGraph :
    IsEmpty ((pathGraph 1 ⊕g pathGraph 3)ᶜ ≃g diamondGraph) := by
  classical
  refine ⟨fun e ↦ ?_⟩
  have hcard : ((pathGraph 1 ⊕g pathGraph 3)ᶜ).edgeFinset.card = diamondGraph.edgeFinset.card :=
    Finset.card_bij (fun s _ ↦ Sym2.map e s)
      (fun s hs ↦ by
        induction s using Sym2.ind with | _ a b =>
        simpa [mem_edgeFinset] using e.map_adj_iff.mpr (mem_edgeFinset.mp hs))
      (fun s₁ _ s₂ _ h ↦ Sym2.map.injective e.injective h)
      (fun t ht ↦ by
        induction t using Sym2.ind with | _ a b =>
        refine ⟨s(e.symm a, e.symm b), ?_, by simp⟩
        simpa [mem_edgeFinset] using e.symm.map_adj_iff.mpr (mem_edgeFinset.mp ht))
  let _ : DecidableRel (pathGraph 1 ⊕g pathGraph 3).Adj :=
    TauCeti.instDecidableRelSumAdj (pathGraph 1) (pathGraph 3)
  have h4 : ((pathGraph 1 ⊕g pathGraph 3)ᶜ).edgeFinset.card = 4 := by decide
  have h5 : diamondGraph.edgeFinset.card = 5 := by decide
  omega

/-- A simple graph `G` is **$(P_2+P_3, \mathrm{gem})$-free** if it contains neither `p2PlusP3Graph`
nor `gemGraph` as an induced subgraph. -/
@[expose] def IsP2P3GemFree {V : Type*} (G : SimpleGraph V) : Prop :=
  G.IsInducedSubgraphFree p2PlusP3Graph ∧ G.IsInducedSubgraphFree gemGraph

lemma isP2P3GemFree_def {V : Type*} (G : SimpleGraph V) :
    IsP2P3GemFree G =
      (G.IsInducedSubgraphFree p2PlusP3Graph ∧ G.IsInducedSubgraphFree gemGraph) := rfl

@[grind =]
theorem isP2P3GemFree_iff {V : Type*} (G : SimpleGraph V) :
    IsP2P3GemFree G ↔
      G.IsInducedSubgraphFree p2PlusP3Graph ∧ G.IsInducedSubgraphFree gemGraph := Iff.rfl

lemma IsP2P3GemFree.isInducedSubgraphFree_p2PlusP3 {V : Type*} {G : SimpleGraph V}
    (hG : IsP2P3GemFree G) : G.IsInducedSubgraphFree p2PlusP3Graph := hG.1

lemma IsP2P3GemFree.isInducedSubgraphFree_gem {V : Type*} {G : SimpleGraph V}
    (hG : IsP2P3GemFree G) : G.IsInducedSubgraphFree gemGraph := hG.2

theorem IsP2P3GemFree.of_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hH : IsP2P3GemFree H) (f : G ↪g H) : IsP2P3GemFree G :=
  ⟨hH.1.of_embedding f, hH.2.of_embedding f⟩

theorem IsP2P3GemFree.induce {V : Type*} {G : SimpleGraph V}
    (hG : IsP2P3GemFree G) (S : Set V) : IsP2P3GemFree (G.induce S) :=
  ⟨hG.1.induce S, hG.2.induce S⟩

theorem IsP2P3GemFree.congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsP2P3GemFree G ↔ IsP2P3GemFree H :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

/-- Contradiction helper: no `(P₂ + P₃, gem)`-free graph contains an induced `P₂ + P₃`. -/
theorem IsP2P3GemFree.not_p2PlusP3 {V : Type*} {G : SimpleGraph V}
    (hG : IsP2P3GemFree G) {u₁ u₂ w₁ w₂ w₃ : V}
    (hw₁₃ : w₁ ≠ w₃)
    (hu₁₂ : G.Adj u₁ u₂)
    (hw₁₂ : G.Adj w₁ w₂) (hw₂₃ : G.Adj w₂ w₃) (hnw₁₃ : ¬ G.Adj w₁ w₃)
    (h11 : ¬ G.Adj u₁ w₁) (h12 : ¬ G.Adj u₁ w₂) (h13 : ¬ G.Adj u₁ w₃)
    (h21 : ¬ G.Adj u₂ w₁) (h22 : ¬ G.Adj u₂ w₂) (h23 : ¬ G.Adj u₂ w₃) : False :=
  ((isInducedSubgraphFree_iff G p2PlusP3Graph).mp hG.1).false
    (p2PlusP3EmbeddingOfVertices u₁ u₂ w₁ w₂ w₃ hw₁₃ hu₁₂ hw₁₂ hw₂₃ hnw₁₃
      h11 h12 h13 h21 h22 h23)

/-- Contradiction helper: no `(P₂ + P₃, gem)`-free graph contains an induced `gem`. -/
theorem IsP2P3GemFree.not_gem {V : Type*} {G : SimpleGraph V}
    (hG : IsP2P3GemFree G) {z a b c d : V}
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d)
    (hza : G.Adj z a) (hzb : G.Adj z b) (hzc : G.Adj z c) (hzd : G.Adj z d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hnac : ¬ G.Adj a c) (hnad : ¬ G.Adj a d) (hnbd : ¬ G.Adj b d) : False :=
  ((isInducedSubgraphFree_iff G gemGraph).mp hG.2).false
    (gemEmbeddingOfVertices z a b c d hac had hbd hza hzb hzc hzd hab hbc hcd hnac hnad hnbd)

end ForbiddenGraphs

/-! ### 2. Preliminary Observations `(a)`–`(b)` and `C₅`-Free Perfection Bridge -/

section ObservationsAndBridge

private def pathGraphThreeEmbeddingPathGraphFour : pathGraph 3 ↪g pathGraph 4 where
  toFun i := ⟨i.val, by omega⟩
  inj' _ _ hij := Fin.ext (Fin.mk.inj hij)
  map_rel_iff' {i j} := by fin_cases i <;> fin_cases j <;> decide

/-- Observation (a): every `P₃`-free graph is a cograph (`P₄`-free). -/
theorem isCograph_of_pathGraph_three_free {V : Type*} {G : SimpleGraph V}
    (hG : G.IsInducedSubgraphFree (pathGraph 3)) : G.IsCograph :=
  (isCograph_iff_isInducedSubgraphFree G).mpr
    (hG.mono_right ⟨pathGraphThreeEmbeddingPathGraphFour⟩)

/-- Observation (a): every `P₃`-free graph is perfect (under standard Lean axioms). -/
theorem isPerfect_of_pathGraph_three_free {V : Type*} {G : SimpleGraph V}
    (hG : G.IsInducedSubgraphFree (pathGraph 3)) : G.IsPerfect :=
  (isCograph_of_pathGraph_three_free hG).isPerfect

/-- Finite chromatic-clique equality for `P₃`-free graphs (under standard Lean axioms). -/
theorem chromaticNumber_eq_cliqueNum_of_pathGraph_three_free {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsInducedSubgraphFree (pathGraph 3)) :
    G.chromaticNumber = G.cliqueNum :=
  (isCograph_of_pathGraph_three_free hG).chromaticNumber_eq_cliqueNum

/-- Finite optimal colorability for `P₃`-free graphs (under standard Lean axioms). -/
theorem colorable_cliqueNum_of_pathGraph_three_free {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsInducedSubgraphFree (pathGraph 3)) :
    G.Colorable G.cliqueNum :=
  chromaticNumber_le_iff_colorable.mp
    (chromaticNumber_eq_cliqueNum_of_pathGraph_three_free hG).le

/-- Observation (b): in a gem-free graph, every open neighborhood `G[N(v)]` is a cograph. -/
theorem isCograph_induce_neighborSet_of_gem_free {V : Type*} {G : SimpleGraph V}
    (hG : G.IsInducedSubgraphFree gemGraph) (v : V) :
    (G.induce (G.neighborSet v)).IsCograph := by
  rw [isCograph_iff]
  refine ⟨fun f ↦ ?_⟩
  let a := (f 0).1
  let b := (f 1).1
  let c := (f 2).1
  let d := (f 3).1
  have hac : a ≠ c := fun h ↦
    have : (0 : Fin 4) = 2 := f.injective (Subtype.ext h)
    by contradiction
  have had : a ≠ d := fun h ↦
    have : (0 : Fin 4) = 3 := f.injective (Subtype.ext h)
    by contradiction
  have hbd : b ≠ d := fun h ↦
    have : (1 : Fin 4) = 3 := f.injective (Subtype.ext h)
    by contradiction
  have hza : G.Adj v a := (f 0).2
  have hzb : G.Adj v b := (f 1).2
  have hzc : G.Adj v c := (f 2).2
  have hzd : G.Adj v d := (f 3).2
  have hab : G.Adj a b := f.map_adj_iff.mpr (by decide : (pathGraph 4).Adj 0 1)
  have hbc : G.Adj b c := f.map_adj_iff.mpr (by decide : (pathGraph 4).Adj 1 2)
  have hcd : G.Adj c d := f.map_adj_iff.mpr (by decide : (pathGraph 4).Adj 2 3)
  have hnac : ¬ G.Adj a c :=
    mt (f.map_adj_iff (v := 0) (w := 2)).mp (by decide : ¬ (pathGraph 4).Adj 0 2)
  have hnad : ¬ G.Adj a d :=
    mt (f.map_adj_iff (v := 0) (w := 3)).mp (by decide : ¬ (pathGraph 4).Adj 0 3)
  have hnbd : ¬ G.Adj b d :=
    mt (f.map_adj_iff (v := 1) (w := 3)).mp (by decide : ¬ (pathGraph 4).Adj 1 3)
  exact ((isInducedSubgraphFree_iff G gemGraph).mp hG).false
    (gemEmbeddingOfVertices v a b c d hac had hbd hza hzb hzc hzd hab hbc hcd hnac hnad hnbd)

/-- Observation (b): in a gem-free graph, every open neighborhood `G[N(v)]` is perfect (in standard
Lean axioms). -/
theorem isPerfect_induce_neighborSet_of_gem_free {V : Type*} {G : SimpleGraph V}
    (hG : G.IsInducedSubgraphFree gemGraph) (v : V) :
    (G.induce (G.neighborSet v)).IsPerfect :=
  (isCograph_induce_neighborSet_of_gem_free hG v).isPerfect

/-- Finite chromatic-clique equality on `G[N(v)]` for gem-free graphs. -/
theorem chromaticNumber_induce_neighborSet_eq_cliqueNum_of_gem_free {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsInducedSubgraphFree gemGraph) (v : V) :
    (G.induce (G.neighborSet v)).chromaticNumber = (G.induce (G.neighborSet v)).cliqueNum :=
  (isCograph_induce_neighborSet_of_gem_free hG v).chromaticNumber_eq_cliqueNum

private lemma cycleGraph_adj_mk_iff {n a b : ℕ} (ha : a + 1 < n) (hb : b + 1 < n) :
    (cycleGraph n).Adj ⟨a, by omega⟩ ⟨b, by omega⟩ ↔ a + 1 = b ∨ b + 1 = a := by
  have hn2 : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  obtain ⟨k, rfl⟩ := hn2
  rw [cycleGraph_adj]
  have aux {x y : ℕ} (hx : x + 1 < k + 2) (hy : y + 1 < k + 2) :
      ((⟨x, by omega⟩ : Fin (k + 2)) - ⟨y, by omega⟩ = 1) ↔ x = y + 1 := by
    rw [Fin.ext_iff, Fin.val_sub]
    have h1 : (1 : Fin (k + 2)).val = 1 := by simp
    rw [h1]
    dsimp only
    constructor
    · intro h
      have hmod : (k + 2 - y + x) % (k + 2) = 1 := h
      rcases le_or_gt y x with hle | hlt
      · have hsplit : k + 2 - y + x = (x - y) + (k + 2) := by omega
        rw [hsplit, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod
        omega
      · have hlt2 : k + 2 - y + x < k + 2 := by omega
        rw [Nat.mod_eq_of_lt hlt2] at hmod
        omega
    · rintro rfl
      have hsplit : k + 2 - y + (y + 1) = 1 + (k + 2) := by omega
      rw [hsplit, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [aux ha hb, aux hb ha]
  omega

/-- Every cycle `C_n` with `n ≥ 7` contains an induced `P₂ + P₃`. -/
theorem nonempty_p2PlusP3_embedding_cycleGraph {n : ℕ} (hn : 7 ≤ n) :
    Nonempty (p2PlusP3Graph ↪g cycleGraph n) := by
  have h01 : (cycleGraph n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ :=
    (cycleGraph_adj_mk_iff (by omega) (by omega)).mpr (.inl rfl)
  have h34 : (cycleGraph n).Adj ⟨3, by omega⟩ ⟨4, by omega⟩ :=
    (cycleGraph_adj_mk_iff (by omega) (by omega)).mpr (.inl rfl)
  have h45 : (cycleGraph n).Adj ⟨4, by omega⟩ ⟨5, by omega⟩ :=
    (cycleGraph_adj_mk_iff (by omega) (by omega)).mpr (.inl rfl)
  have hn35 : ¬ (cycleGraph n).Adj ⟨3, by omega⟩ ⟨5, by omega⟩ := by
    rw [cycleGraph_adj_mk_iff (by omega) (by omega)]; omega
  have hn03 : ¬ (cycleGraph n).Adj ⟨0, by omega⟩ ⟨3, by omega⟩ := by
    rw [cycleGraph_adj_mk_iff (by omega) (by omega)]; omega
  have hn04 : ¬ (cycleGraph n).Adj ⟨0, by omega⟩ ⟨4, by omega⟩ := by
    rw [cycleGraph_adj_mk_iff (by omega) (by omega)]; omega
  have hn05 : ¬ (cycleGraph n).Adj ⟨0, by omega⟩ ⟨5, by omega⟩ := by
    rw [cycleGraph_adj_mk_iff (by omega) (by omega)]; omega
  have hn13 : ¬ (cycleGraph n).Adj ⟨1, by omega⟩ ⟨3, by omega⟩ := by
    rw [cycleGraph_adj_mk_iff (by omega) (by omega)]; omega
  have hn14 : ¬ (cycleGraph n).Adj ⟨1, by omega⟩ ⟨4, by omega⟩ := by
    rw [cycleGraph_adj_mk_iff (by omega) (by omega)]; omega
  have hn15 : ¬ (cycleGraph n).Adj ⟨1, by omega⟩ ⟨5, by omega⟩ := by
    rw [cycleGraph_adj_mk_iff (by omega) (by omega)]; omega
  exact ⟨p2PlusP3EmbeddingOfVertices ⟨0, by omega⟩ ⟨1, by omega⟩
    ⟨3, by omega⟩ ⟨4, by omega⟩ ⟨5, by omega⟩
    (Fin.ne_of_val_ne (by simp)) h01 h34 h45 hn35
    hn03 hn04 hn05 hn13 hn14 hn15⟩

/-- Every antihole `C_nᶜ` with `n ≥ 7` contains an induced `gem`. -/
theorem nonempty_gem_embedding_compl_cycleGraph {n : ℕ} (hn : 7 ≤ n) :
    Nonempty (gemGraph ↪g (cycleGraph n)ᶜ) := by
  refine ⟨Embedding.complEquiv ?_⟩
  let f : Fin 1 ⊕ Fin 4 → Fin n
    | .inl 0 => ⟨0, by omega⟩
    | .inr 0 => ⟨2, by omega⟩
    | .inr 1 => ⟨3, by omega⟩
    | .inr 2 => ⟨4, by omega⟩
    | .inr 3 => ⟨5, by omega⟩
  have hf_inj : Injective f := by
    rintro (a | a) (b | b) heq
    · fin_cases a; fin_cases b; rfl
    · fin_cases a; fin_cases b <;> exact absurd (congrArg Fin.val heq) (by simp [f])
    · fin_cases a <;> fin_cases b; all_goals exact absurd (congrArg Fin.val heq) (by simp [f])
    · fin_cases a <;> fin_cases b <;>
        first | rfl | exact absurd (congrArg Fin.val heq) (by simp [f])
  refine ⟨⟨f, hf_inj⟩, fun {x y} ↦ ?_⟩
  rcases x with a | a <;> rcases y with b | b <;> fin_cases a <;> fin_cases b <;>
    dsimp [f] <;>
    simp only [sum_adj, pathGraph_adj] <;>
    first
    | exact iff_of_false ((cycleGraph n).irrefl) (by simp)
    | (rw [cycleGraph_adj_mk_iff (by omega) (by omega)]; simp)

private def cycleFiveIsoCompl : cycleGraph 5 ≃g (cycleGraph 5)ᶜ where
  toEquiv :=
    { toFun := fun i ↦ 2 * i
      invFun := fun j ↦ 3 * j
      left_inv := fun i ↦ by fin_cases i <;> decide
      right_inv := fun j ↦ by fin_cases j <;> decide }
  map_rel_iff' {u v} := by fin_cases u <;> fin_cases v <;> decide

/-- A `(P₂ + P₃, gem)`-free graph containing no `C₅` is a Berge graph (in Lean with standard
axioms). -/
theorem IsP2P3GemFree.isBerge_of_cycleFive_free {V : Type*} {G : SimpleGraph V}
    (hG : IsP2P3GemFree G) (hC5 : G.IsInducedSubgraphFree (cycleGraph 5)) :
    PaperLib.SimpleGraph.IsBerge G := by
  rw [PaperLib.SimpleGraph.isBerge_iff_forall_isEmpty_cycleGraph_embedding]
  intro n hodd hn
  rcases eq_or_lt_of_le hn with rfl | hgt
  · constructor
    · exact (isInducedSubgraphFree_iff G (cycleGraph 5)).mp hC5
    · refine ⟨fun f ↦ ?_⟩
      let f' : cycleGraph 5 ↪g G :=
        ((compl_compl G ▸ Embedding.complEquiv f).comp cycleFiveIsoCompl.toEmbedding)
      exact ((isInducedSubgraphFree_iff G (cycleGraph 5)).mp hC5).false f'
  · have hn7 : 7 ≤ n := by
      obtain ⟨k, rfl⟩ := hodd
      omega
    constructor
    · refine ⟨fun f ↦ ?_⟩
      obtain ⟨e⟩ := nonempty_p2PlusP3_embedding_cycleGraph hn7
      exact ((isInducedSubgraphFree_iff G p2PlusP3Graph).mp hG.1).false (f.comp e)
    · refine ⟨fun f ↦ ?_⟩
      obtain ⟨e⟩ := nonempty_gem_embedding_compl_cycleGraph hn7
      have f' : (cycleGraph n)ᶜ ↪g G := compl_compl G ▸ Embedding.complEquiv f
      exact ((isInducedSubgraphFree_iff G gemGraph).mp hG.2).false (f'.comp e)

/-- A `C₅`-free `(P₂ + P₃, gem)`-free graph is perfect (via the Strong Perfect Graph Theorem). -/
theorem IsP2P3GemFree.isPerfect_of_cycleFive_free {V : Type*} {G : SimpleGraph V}
    (hG : IsP2P3GemFree G) (hC5 : G.IsInducedSubgraphFree (cycleGraph 5)) :
    G.IsPerfect :=
  (hG.isBerge_of_cycleFive_free hC5).isPerfect

/-- A finite `C₅`-free `(P₂ + P₃, gem)`-free graph satisfies `χ(G) = ω(G)` (via SPGT). -/
theorem IsP2P3GemFree.chromaticNumber_eq_cliqueNum_of_cycleFive_free {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : IsP2P3GemFree G) (hC5 : G.IsInducedSubgraphFree (cycleGraph 5)) :
    G.chromaticNumber = G.cliqueNum :=
  (hG.isBerge_of_cycleFive_free hC5).chromaticNumber_eq_cliqueNum

/-- A finite `C₅`-free `(P₂ + P₃, gem)`-free graph is `ω(G)`-colorable (via SPGT). -/
theorem IsP2P3GemFree.colorable_cliqueNum_of_cycleFive_free {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : IsP2P3GemFree G) (hC5 : G.IsInducedSubgraphFree (cycleGraph 5)) :
    G.Colorable G.cliqueNum :=
  (hG.isBerge_of_cycleFive_free hC5).colorable_cliqueNum

end ObservationsAndBridge

end Papers.arxiv_2405_17819

