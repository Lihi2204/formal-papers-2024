module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tara Abrishami, Marcin Briański, Jadwiga
   Czyżewska, Rose McCarty, Martin Milanič, Paweł Rzążewski, Bartosz Walczak, "Excluding a
   Clique or a Biclique in Graphs of Bounded Induced Matching Treewidth", arXiv:2405.04617,
   https://arxiv.org/abs/2405.04617, DOI: https://doi.org/10.1137/24m1659960. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ErdosHajnal.Basic
public import PaperLib.Combinatorics.Ramsey.DiagonalBounds
public import PaperLib.Combinatorics.SimpleGraph.InducedMatching
public import PaperLib.Combinatorics.SimpleGraph.MatchingNumber
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Data.Finset.Sort

/-!
# Auxiliary Ramsey Extraction Lemmas for Induced Matchings and Independent Sets

This module formalizes the multicolor Ramsey threshold bounds and extraction lemmas from
`ramsey.tex`, together with the three-color Ramsey lower bound used
in `chibdd.tex`:

1. **Multicolor clique Ramsey lower bounds**:
   - `one_le_multicolorCliqueRamsey_of_forall_pos`: positivity when all target clique sizes are at
     least `1`.
   - `two_le_multicolorCliqueRamsey_of_forall_two_le`: lower bound `2 ≤ R(k)` on any nonempty
     finite palette when `2 ≤ k c` for all colors `c`.
   - `six_le_multicolorCliqueRamsey_three_three_two`: `6 ≤ R(a, b, c)` whenever `3 ≤ a`, `3 ≤ b`,
     and `2 ≤ c`.
2. **Induced-matching extraction in bipartite graphs
   ($\mathsf{M}(s, t) = \mathsf{R}(2t, 2t, s+1)$)**:
   - `inducedMatchingRamseyBound`, positivity and `2 ≤` bounds, and exact evaluation at `(1, 1)`.
   - Indexed-matching extraction on two independent sets
     (`exists_biclique_or_isInducedMatching_of_isIndepSet` and
     `exists_biclique_or_isInducedMatching_of_isBipartiteWith`), `cliqueUnion` containment
     extraction, `matchingNumber` extraction on finite bipartite graphs, $K_{t,t}$-free
     specializations, and the existential threshold formulation.
3. **Simultaneous independent-set extraction in $K_{t,t}$-free graphs ($\mathsf{N}(s, t, m)$)**:
   - `IndepExtractColor` and `indepSetExtractionBound`.
   - `exists_isIndepSet_inter_ge_of_bicliqueFree`, its `[Finite V]` specialization, and the
     existential threshold formulation.
4. **Concrete non-vacuity witnesses**:
   - Extraction of a `2`-edge induced matching in the $K_{2,2}$-free bipartite graph
     $\mathsf{M}(1, 2) K_2$, and simultaneous independent-set extraction across two cross-adjacent
     independent sets in $\mathsf{N}(2, 2, 2) K_2$.

## Main declarations

- `Papers.arxiv_2405_04617.two_le_multicolorCliqueRamsey_of_forall_two_le`
- `Papers.arxiv_2405_04617.six_le_multicolorCliqueRamsey_three_three_two`
- `Papers.arxiv_2405_04617.inducedMatchingRamseyBound`
- `Papers.arxiv_2405_04617.exists_biclique_or_isInducedMatching_of_isIndepSet`
- `Papers.arxiv_2405_04617.exists_biclique_or_isInducedMatching_of_isBipartiteWith`
- `Papers.arxiv_2405_04617.exists_biclique_or_isInducedMatching_of_cliqueUnion`
- `Papers.arxiv_2405_04617.exists_biclique_or_isInducedMatching_of_matchingNumber_ge`
- `Papers.arxiv_2405_04617.exists_isInducedMatching_of_matchingNumber_ge_of_bicliqueFree`
- `Papers.arxiv_2405_04617.exists_bound_extract_induced_matching`
- `Papers.arxiv_2405_04617.IndepExtractColor`
- `Papers.arxiv_2405_04617.indepSetExtractionBound`
- `Papers.arxiv_2405_04617.exists_isIndepSet_inter_ge_of_bicliqueFree`
- `Papers.arxiv_2405_04617.exists_isIndepSet_inter_ge_of_bicliqueFree_of_finite`
- `Papers.arxiv_2405_04617.exists_bound_extract_independent_set`

## Source correspondence

- `ramsey.tex`, `\label{lem:extract-induced-matching}` (lines 4–29):
  `inducedMatchingRamseyBound`, `exists_biclique_or_isInducedMatching_of_isIndepSet`,
  `exists_biclique_or_isInducedMatching_of_isBipartiteWith`,
  `exists_biclique_or_isInducedMatching_of_cliqueUnion`,
  `exists_biclique_or_isInducedMatching_of_matchingNumber_ge`,
  `exists_isInducedMatching_of_cliqueUnion_of_bicliqueFree`,
  `exists_isInducedMatching_of_matchingNumber_ge_of_bicliqueFree`,
  `exists_bound_extract_induced_matching`.
- `ramsey.tex`, `\label{lem:extract-independent-set}` (lines 33–50):
  `IndepExtractColor`, `indepSetExtractionBound`,
  `exists_isIndepSet_inter_ge_of_bicliqueFree`,
  `exists_isIndepSet_inter_ge_of_bicliqueFree_of_finite`,
  `exists_bound_extract_independent_set`.
- `chibdd.tex` (line 117):
  `six_le_multicolorCliqueRamsey_three_three_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_04617

open SimpleGraph

universe u

/-! ### 1. General Multicolor Clique Ramsey Lower Bounds -/

/-- Over any finite color palette `κ`, if `1 ≤ k c` for every color `c : κ`, then
`1 ≤ SimpleGraph.multicolorCliqueRamsey k`. -/
theorem one_le_multicolorCliqueRamsey_of_forall_pos {κ : Type*} [Finite κ] {k : κ → ℕ}
    (hk : ∀ c, 1 ≤ k c) :
    1 ≤ SimpleGraph.multicolorCliqueRamsey k := by
  rw [Nat.add_one_le_iff, lt_multicolorCliqueRamsey_iff, isEdgeRamsey_iff]
  intro h
  let C : TopEdgeLabeling (Fin 0) κ := fun ⟨e, he⟩ ↦
    False.elim (Sym2.ind (fun x _ _ ↦ Fin.elim0 x) e he)
  obtain ⟨c, ⟨f⟩⟩ := h C
  exact Fin.elim0 (f ⟨0, hk c⟩)

/-- Over any nonempty finite color palette `κ`, if `2 ≤ k c` for every color `c : κ`, then
`2 ≤ SimpleGraph.multicolorCliqueRamsey k`. -/
theorem two_le_multicolorCliqueRamsey_of_forall_two_le {κ : Type*} [Finite κ] [Nonempty κ]
    {k : κ → ℕ} (hk : ∀ c, 2 ≤ k c) :
    2 ≤ SimpleGraph.multicolorCliqueRamsey k := by
  obtain ⟨c₀⟩ := ‹Nonempty κ›
  suffices hlt : 1 < SimpleGraph.multicolorCliqueRamsey k by omega
  rw [lt_multicolorCliqueRamsey_iff, isEdgeRamsey_iff]
  intro h
  obtain ⟨c, ⟨f⟩⟩ := h (fun _ ↦ c₀)
  have hcard := Fintype.card_le_of_injective f f.injective
  simp only [Fintype.card_fin] at hcard
  have hkc := hk c
  omega

/-- Any three-color clique Ramsey number `R(a, b, c)` with `3 ≤ a`, `3 ≤ b`, and `2 ≤ c` is at
least `6`. -/
theorem six_le_multicolorCliqueRamsey_three_three_two {a b c : ℕ}
    (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 2 ≤ c) :
    6 ≤ SimpleGraph.multicolorCliqueRamsey ![a, b, c] := by
  have hmono : SimpleGraph.multicolorCliqueRamsey ![3, 3, 2] ≤
      SimpleGraph.multicolorCliqueRamsey ![a, b, c] :=
    multicolorCliqueRamsey_mono fun i ↦ by
      fin_cases i <;> simp [ha, hb, hc]
  suffices h5 : 5 < SimpleGraph.multicolorCliqueRamsey ![3, 3, 2] by omega
  have hlt : 5 < SimpleGraph.cliqueRamsey 3 3 := by
    rw [cliqueRamsey_three_three]
    decide
  rw [lt_cliqueRamsey_iff, isEdgeRamsey₂_iff, not_forall] at hlt
  obtain ⟨C₂, hC₂⟩ := hlt
  rw [not_or] at hC₂
  obtain ⟨hC₀, hC₁⟩ := hC₂
  rw [lt_multicolorCliqueRamsey_iff, isEdgeRamsey_iff]
  intro hR
  let C₃ : TopEdgeLabeling (Fin 5) (Fin 3) := C₂.compRight Fin.castSucc
  have hlg : ∀ j : Fin 2, C₃.labelGraph j.castSucc = C₂.labelGraph j := fun j ↦
    C₂.labelGraph_compRight_of_injective (Fin.castSucc_injective 2) j
  obtain ⟨i, hi⟩ := hR C₃
  fin_cases i
  · change (⊤ : SimpleGraph (Fin 3)) ⊑ C₃.labelGraph (0 : Fin 2).castSucc at hi
    exact hC₀ (hlg 0 ▸ hi)
  · change (⊤ : SimpleGraph (Fin 3)) ⊑ C₃.labelGraph (1 : Fin 2).castSucc at hi
    exact hC₁ (hlg 1 ▸ hi)
  · change (⊤ : SimpleGraph (Fin 2)) ⊑ C₃.labelGraph 2 at hi
    obtain ⟨f⟩ := hi
    have hadj : (C₃.labelGraph 2).Adj (f 0) (f 1) :=
      f.toHom.map_adj (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1)
    obtain ⟨hne, hget⟩ := (TopEdgeLabeling.labelGraph_adj (f 0) (f 1)).mp hadj
    change (C₂.get (f 0) (f 1) hne).castSucc = 2 at hget
    have hval : (C₂.get (f 0) (f 1) hne).1 = 2 := congrArg Fin.val hget
    have hlt2 := (C₂.get (f 0) (f 1) hne).isLt
    omega

/-! ### 2. Induced-Matching Extraction in Bipartite Graphs -/

/-- The three-color Ramsey threshold $\mathsf{M}(s, t) = \mathsf{R}(2t, 2t, s + 1)$ governing
extraction of either an induced $K_{t,t}$ or an `(s + 1)`-edge induced matching in a bipartite
graph. -/
noncomputable def inducedMatchingRamseyBound (s t : ℕ) : ℕ :=
  SimpleGraph.multicolorCliqueRamsey ![2 * t, 2 * t, s + 1]

/-- Definitional unfolding of `inducedMatchingRamseyBound`. -/
lemma inducedMatchingRamseyBound_def (s t : ℕ) :
    inducedMatchingRamseyBound s t =
      SimpleGraph.multicolorCliqueRamsey ![2 * t, 2 * t, s + 1] :=
  rfl

/-- For `1 ≤ t`, `1 ≤ inducedMatchingRamseyBound s t`. -/
theorem inducedMatchingRamseyBound_pos {s t : ℕ} (ht : 1 ≤ t) :
    1 ≤ inducedMatchingRamseyBound s t := by
  rw [inducedMatchingRamseyBound_def]
  refine one_le_multicolorCliqueRamsey_of_forall_pos fun c ↦ ?_
  fin_cases c <;> simp <;> omega

/-- For `1 ≤ s` and `1 ≤ t`, `2 ≤ inducedMatchingRamseyBound s t`. -/
theorem two_le_inducedMatchingRamseyBound {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    2 ≤ inducedMatchingRamseyBound s t := by
  rw [inducedMatchingRamseyBound_def]
  refine two_le_multicolorCliqueRamsey_of_forall_two_le fun c ↦ ?_
  fin_cases c <;> simp <;> omega

/-- Exact evaluation `inducedMatchingRamseyBound 1 1 = 2`, since any `3`-coloring of the unique
edge of $K_2$ yields a monochromatic $K_2$. -/
theorem inducedMatchingRamseyBound_one_one : inducedMatchingRamseyBound 1 1 = 2 := by
  refine le_antisymm ?_ (two_le_inducedMatchingRamseyBound le_rfl le_rfl)
  rw [inducedMatchingRamseyBound_def, multicolorCliqueRamsey_le_iff, isEdgeRamsey_iff]
  intro C
  have h01 : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
  have hkc : ∀ c : Fin 3, ![2 * 1, 2 * 1, 1 + 1] c = 2 := fun c ↦ by fin_cases c <;> rfl
  refine ⟨C ⟨s(0, 1), h01⟩, ?_⟩
  rw [hkc]
  refine ⟨⟨⟨id, fun {x y} hxy ↦ ?_⟩, Function.injective_id⟩⟩
  fin_cases x <;> fin_cases y
  · exact (hxy rfl).elim
  · exact (TopEdgeLabeling.labelGraph_adj 0 1).mpr ⟨h01, rfl⟩
  · exact ((TopEdgeLabeling.labelGraph_adj 0 1).mpr ⟨h01, rfl⟩).symm
  · exact (hxy rfl).elim

private lemma isIndepSet_of_isBipartiteWith_left {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (h : G.IsBipartiteWith A B) : G.IsIndepSet A :=
  fun _ hx _ hy _ hadj ↦ Set.disjoint_left.mp h.disjoint hy (h.mem_of_mem_adj hx hadj)

private lemma isIndepSet_of_isBipartiteWith_right {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (h : G.IsBipartiteWith A B) : G.IsIndepSet B :=
  isIndepSet_of_isBipartiteWith_left h.symm

private def bicliqueEmbeddingOfIndexed {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (hA : G.IsIndepSet A) (hB : G.IsIndepSet B) {t : ℕ}
    {u v : Fin t → V} (hu_inj : Function.Injective u) (hv_inj : Function.Injective v)
    (hu : ∀ p, u p ∈ A) (hv : ∀ q, v q ∈ B) (hadj : ∀ p q, G.Adj (u p) (v q)) :
    completeBipartiteGraph (Fin t) (Fin t) ↪g G := by
  refine ⟨⟨Sum.elim u v, fun x y hxy ↦ ?_⟩, fun {x y} ↦ ?_⟩
  · cases x with
    | inl p₁ =>
      cases y with
      | inl p₂ => exact congrArg Sum.inl (hu_inj hxy)
      | inr q₂ => exact (G.ne_of_adj (hadj p₁ q₂) hxy).elim
    | inr q₁ =>
      cases y with
      | inl p₂ => exact (G.ne_of_adj (hadj p₂ q₁) hxy.symm).elim
      | inr q₂ => exact congrArg Sum.inr (hv_inj hxy)
  · change G.Adj (Sum.elim u v x) (Sum.elim u v y) ↔
      (completeBipartiteGraph (Fin t) (Fin t)).Adj x y
    cases x with
    | inl p₁ =>
      cases y with
      | inl p₂ =>
        dsimp only [Sum.elim_inl]
        refine ⟨fun h ↦ ?_, fun h ↦ by simp at h⟩
        by_cases hp : p₁ = p₂
        · subst hp; exact (G.irrefl h).elim
        · exact (hA (hu p₁) (hu p₂) (hu_inj.ne hp) h).elim
      | inr q₂ =>
        exact ⟨fun _ ↦ Or.inl ⟨rfl, rfl⟩, fun _ ↦ hadj p₁ q₂⟩
    | inr q₁ =>
      cases y with
      | inl p₂ =>
        exact ⟨fun _ ↦ Or.inr ⟨rfl, rfl⟩, fun _ ↦ (hadj p₂ q₁).symm⟩
      | inr q₂ =>
        dsimp only [Sum.elim_inr]
        refine ⟨fun h ↦ ?_, fun h ↦ by simp at h⟩
        by_cases hq : q₁ = q₂
        · subst hq; exact (G.irrefl h).elim
        · exact (hB (hv q₁) (hv q₂) (hv_inj.ne hq) h).elim

/-- **Indexed Ramsey extraction on two independent sets.** If `A` and `B` are independent sets in
`G` and `a, b : Fin (inducedMatchingRamseyBound s t) → V` are injective maps into `A` and `B` such
that `G.Adj (a i) (b i)` for every `i`, then `G` either contains an induced $K_{t,t}$ or admits a
subset `S` of `s + 1` indices whose matching edges `{s(a i, b i) | i ∈ S}` form an `(s + 1)`-edge
induced matching in `G`. -/
theorem exists_biclique_or_isInducedMatching_of_isIndepSet {V : Type*} {G : SimpleGraph V}
    {A B : Set V} (hA : G.IsIndepSet A) (hB : G.IsIndepSet B) {s t : ℕ}
    {a b : Fin (inducedMatchingRamseyBound s t) → V}
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (ha : ∀ i, a i ∈ A) (hb : ∀ i, b i ∈ B) (hadj : ∀ i, G.Adj (a i) (b i)) :
    completeBipartiteGraph (Fin t) (Fin t) ⊴ G ∨
      ∃ S : Finset (Fin (inducedMatchingRamseyBound s t)),
        S.card = s + 1 ∧
        G.IsInducedMatching ((fun i ↦ s(a i, b i)) '' (S : Set _)) ∧
        ((fun i ↦ s(a i, b i)) '' (S : Set _)).ncard = s + 1 := by
  classical
  let n : ℕ := inducedMatchingRamseyBound s t
  have hab_ne : ∀ i j : Fin n, a i ≠ b j := fun i j hij ↦
    hB (hij ▸ hb j) (hb i) (G.ne_of_adj (hadj i)) (hadj i)
  let col (x y : Fin n) : Fin 3 :=
    if G.Adj (a (min x y)) (b (max x y)) then 0
    else if G.Adj (a (max x y)) (b (min x y)) then 1
    else 2
  have col_symm (x y : Fin n) : col y x = col x y := by
    dsimp only [col]
    rw [min_comm y x, max_comm y x]
  let C : TopEdgeLabeling (Fin n) (Fin 3) :=
    EdgeLabeling.mk (fun x y _ ↦ col x y) (fun x y _ ↦ col_symm x y)
  have hRamsey : (⊤ : SimpleGraph (Fin n)).IsEdgeRamsey
      (fun c ↦ (⊤ : SimpleGraph (Fin (![2 * t, 2 * t, s + 1] c)))) := by
    have hR := isEdgeRamsey_top_multicolorCliqueRamsey ![2 * t, 2 * t, s + 1]
    rwa [← inducedMatchingRamseyBound_def] at hR
  obtain ⟨c, hc⟩ := isEdgeRamsey_iff.mp hRamsey C
  let k : ℕ := ![2 * t, 2 * t, s + 1] c
  let S : Finset (Fin n) := Finset.univ.map hc.some.toEmbedding
  have hS_ncl : (C.labelGraph c).IsNClique k S := by
    simpa [S] using isNClique_map_copy_top hc.some
  have hS_cl : (C.labelGraph c).IsClique (S : Set (Fin n)) := hS_ncl.isClique
  have hS_card : S.card = k := hS_ncl.card_eq
  let emb : Fin k ↪o Fin n := S.orderEmbOfFin hS_card
  have hemb_col : ∀ {p q : Fin k}, p < q → col (emb p) (emb q) = c := fun {p q} hpq ↦ by
    have hlt : emb p < emb q := emb.strictMono hpq
    have hadj_lg : (C.labelGraph c).Adj (emb p) (emb q) :=
      hS_cl (Finset.orderEmbOfFin_mem S hS_card p) (Finset.orderEmbOfFin_mem S hS_card q) hlt.ne
    obtain ⟨_, hget⟩ := (TopEdgeLabeling.labelGraph_adj (emb p) (emb q)).mp hadj_lg
    exact hget
  fin_cases c
  · have hk : k = 2 * t := rfl
    let emb₀ : Fin (2 * t) ↪o Fin n := (Fin.castOrderIso hk.symm).toOrderEmbedding.trans emb
    have hadj₀ : ∀ (p q : Fin t),
        G.Adj (a (emb₀ ⟨p.1, by omega⟩)) (b (emb₀ ⟨t + q.1, by omega⟩)) := fun p q ↦ by
      let p' : Fin k := Fin.cast hk.symm ⟨p.1, by omega⟩
      let q' : Fin k := Fin.cast hk.symm ⟨t + q.1, by omega⟩
      have hpq : p' < q' := by
        change p.1 < t + q.1
        omega
      have hc0 := hemb_col hpq
      have hle : (emb p' : Fin n) ≤ emb q' := (emb.strictMono hpq).le
      dsimp only [col] at hc0
      rw [min_eq_left hle, max_eq_right hle] at hc0
      by_cases h0 : G.Adj (a (emb p')) (b (emb q'))
      · exact h0
      · simp only [h0, ↓reduceIte] at hc0
        split_ifs at hc0 <;> exact nomatch hc0
    exact Or.inl (bicliqueEmbeddingOfIndexed hA hB
      (u := fun p ↦ a (emb₀ ⟨p.1, by omega⟩))
      (v := fun q ↦ b (emb₀ ⟨t + q.1, by omega⟩))
      (fun p₁ p₂ h ↦ Fin.ext (by simpa using emb₀.injective (ha_inj h)))
      (fun q₁ q₂ h ↦ Fin.ext (by
        have h' : t + q₁.1 = t + q₂.1 := congrArg Fin.val (emb₀.injective (hb_inj h))
        omega))
      (fun p ↦ ha _) (fun q ↦ hb _) hadj₀).isIndContained
  · have hk : k = 2 * t := rfl
    let emb₁ : Fin (2 * t) ↪o Fin n := (Fin.castOrderIso hk.symm).toOrderEmbedding.trans emb
    have hadj₁ : ∀ (p q : Fin t),
        G.Adj (a (emb₁ ⟨t + p.1, by omega⟩)) (b (emb₁ ⟨q.1, by omega⟩)) := fun p q ↦ by
      let q' : Fin k := Fin.cast hk.symm ⟨q.1, by omega⟩
      let p' : Fin k := Fin.cast hk.symm ⟨t + p.1, by omega⟩
      have hqp : q' < p' := by
        change q.1 < t + p.1
        omega
      have hc1 := hemb_col hqp
      have hle : (emb q' : Fin n) ≤ emb p' := (emb.strictMono hqp).le
      dsimp only [col] at hc1
      rw [min_eq_left hle, max_eq_right hle] at hc1
      by_cases h0 : G.Adj (a (emb q')) (b (emb p'))
      · simp [h0] at hc1
      · simp only [h0, ↓reduceIte] at hc1
        split_ifs at hc1 with h1
        · exact h1
        · exact nomatch hc1
    exact Or.inl (bicliqueEmbeddingOfIndexed hA hB
      (u := fun p ↦ a (emb₁ ⟨t + p.1, by omega⟩))
      (v := fun q ↦ b (emb₁ ⟨q.1, by omega⟩))
      (fun p₁ p₂ h ↦ Fin.ext (by
        have h' : t + p₁.1 = t + p₂.1 := congrArg Fin.val (emb₁.injective (ha_inj h))
        omega))
      (fun q₁ q₂ h ↦ Fin.ext (by simpa using emb₁.injective (hb_inj h)))
      (fun p ↦ ha _) (fun q ↦ hb _) hadj₁).isIndContained
  · have hk : S.card = s + 1 := hS_card
    have hnadj_cross : ∀ {i j : Fin n}, i ∈ S → j ∈ S → i ≠ j → ¬ G.Adj (a i) (b j) :=
      fun {i j} hi hj hij ↦ by
        have hcol_pair : ∀ {x y : Fin n}, x ∈ S → y ∈ S → x < y →
            ¬ G.Adj (a x) (b y) ∧ ¬ G.Adj (a y) (b x) := fun {x y} hx hy hxy ↦ by
          have hadj_lg : (C.labelGraph 2).Adj x y := hS_cl hx hy hxy.ne
          obtain ⟨_, hget⟩ := (TopEdgeLabeling.labelGraph_adj x y).mp hadj_lg
          change col x y = 2 at hget
          dsimp only [col] at hget
          rw [min_eq_left hxy.le, max_eq_right hxy.le] at hget
          refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
          · simp [h0] at hget
          · by_cases h0 : G.Adj (a x) (b y) <;> simp [h0, h1] at hget
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · exact (hcol_pair hi hj hlt).1
        · exact (hij rfl).elim
        · exact (hcol_pair hj hi hgt).2
    let edgeOf : Fin n → Sym2 V := fun i ↦ s(a i, b i)
    have hedge_inj : Function.Injective edgeOf := fun i j hij ↦ by
      rcases Sym2.eq_iff.mp hij with ⟨hai, _⟩ | ⟨hab', _⟩
      · exact ha_inj hai
      · exact (hab_ne i j hab').elim
    refine Or.inr ⟨S, hk, isInducedMatching_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨i, -, rfl⟩
      exact hadj i
    · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hne u hu v hv
      have hij : i ≠ j := fun h ↦ hne (congrArg edgeOf h)
      rcases Sym2.mem_iff.mp hu with rfl | rfl <;> rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact ⟨ha_inj.ne hij, hA (ha i) (ha j) (ha_inj.ne hij)⟩
      · exact ⟨hab_ne i j, hnadj_cross hi hj hij⟩
      · exact ⟨(hab_ne j i).symm, fun h ↦ hnadj_cross hj hi hij.symm h.symm⟩
      · exact ⟨hb_inj.ne hij, hB (hb i) (hb j) (hb_inj.ne hij)⟩
    · rw [Set.ncard_image_of_injective _ hedge_inj, Set.ncard_coe_finset, hk]

/-- **Indexed Ramsey extraction under `SimpleGraph.IsBipartiteWith`.** Specialization of
`exists_biclique_or_isInducedMatching_of_isIndepSet` to a graph with bipartition `(A, B)`. -/
theorem exists_biclique_or_isInducedMatching_of_isBipartiteWith {V : Type*} {G : SimpleGraph V}
    {A B : Set V} (hbip : G.IsBipartiteWith A B) {s t : ℕ}
    {a b : Fin (inducedMatchingRamseyBound s t) → V}
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (ha : ∀ i, a i ∈ A) (hb : ∀ i, b i ∈ B) (hadj : ∀ i, G.Adj (a i) (b i)) :
    completeBipartiteGraph (Fin t) (Fin t) ⊴ G ∨
      ∃ S : Finset (Fin (inducedMatchingRamseyBound s t)),
        S.card = s + 1 ∧
        G.IsInducedMatching ((fun i ↦ s(a i, b i)) '' (S : Set _)) ∧
        ((fun i ↦ s(a i, b i)) '' (S : Set _)).ncard = s + 1 :=
  exists_biclique_or_isInducedMatching_of_isIndepSet
    (isIndepSet_of_isBipartiteWith_left hbip) (isIndepSet_of_isBipartiteWith_right hbip)
    ha_inj hb_inj ha hb hadj

/-- $K_{t,t}$-free specialization of `exists_biclique_or_isInducedMatching_of_isIndepSet`. -/
theorem exists_isInducedMatching_of_isIndepSet_of_bicliqueFree {V : Type*} {G : SimpleGraph V}
    {A B : Set V} (hA : G.IsIndepSet A) (hB : G.IsIndepSet B) {s t : ℕ}
    (hfree : G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)))
    {a b : Fin (inducedMatchingRamseyBound s t) → V}
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (ha : ∀ i, a i ∈ A) (hb : ∀ i, b i ∈ B) (hadj : ∀ i, G.Adj (a i) (b i)) :
    ∃ S : Finset (Fin (inducedMatchingRamseyBound s t)),
      S.card = s + 1 ∧
      G.IsInducedMatching ((fun i ↦ s(a i, b i)) '' (S : Set _)) ∧
      ((fun i ↦ s(a i, b i)) '' (S : Set _)).ncard = s + 1 :=
  (exists_biclique_or_isInducedMatching_of_isIndepSet hA hB ha_inj hb_inj ha hb hadj).resolve_left
    ((isInducedSubgraphFree_def G _).mp hfree)

/-- **Induced-matching extraction from a matching (`cliqueUnion` form).** Every bipartite graph `G`
containing a matching of size `inducedMatchingRamseyBound s t` contains either an induced $K_{t,t}$
or a finite induced matching of cardinality `s + 1`. -/
theorem exists_biclique_or_isInducedMatching_of_cliqueUnion {V : Type*} {G : SimpleGraph V}
    (hbip : G.IsBipartite) {s t : ℕ}
    (hmatch : SimpleGraph.cliqueUnion (fun _ : Fin (inducedMatchingRamseyBound s t) ↦ 2) ⊑ G) :
    completeBipartiteGraph (Fin t) (Fin t) ⊴ G ∨
      ∃ M : Set (Sym2 V), G.IsInducedMatching M ∧ M.Finite ∧ M.ncard = s + 1 := by
  classical
  obtain ⟨A, B, hAB⟩ := hbip.exists_isBipartiteWith
  obtain ⟨f, g, hf_inj, hg_inj, hfg_ne, hfg_adj⟩ := cliqueUnion_two_isContained_iff.mp hmatch
  let a : Fin (inducedMatchingRamseyBound s t) → V := fun i ↦ if f i ∈ A then f i else g i
  let b : Fin (inducedMatchingRamseyBound s t) → V := fun i ↦ if f i ∈ A then g i else f i
  have ha : ∀ i, a i ∈ A := fun i ↦ by
    dsimp only [a]
    split_ifs with hfi
    · exact hfi
    · exact ((hAB.mem_of_adj (hfg_adj i)).resolve_left fun h ↦ hfi h.1).2
  have hb : ∀ i, b i ∈ B := fun i ↦ by
    dsimp only [b]
    split_ifs with hfi
    · exact hAB.mem_of_mem_adj hfi (hfg_adj i)
    · exact ((hAB.mem_of_adj (hfg_adj i)).resolve_left fun h ↦ hfi h.1).1
  have hadj : ∀ i, G.Adj (a i) (b i) := fun i ↦ by
    dsimp only [a, b]
    split_ifs
    · exact hfg_adj i
    · exact (hfg_adj i).symm
  have ha_inj : Function.Injective a := fun i j hij ↦ by
    dsimp only [a] at hij
    split_ifs at hij
    · exact hf_inj hij
    · exact (hfg_ne i j hij).elim
    · exact (hfg_ne j i hij.symm).elim
    · exact hg_inj hij
  have hb_inj : Function.Injective b := fun i j hij ↦ by
    dsimp only [b] at hij
    split_ifs at hij
    · exact hg_inj hij
    · exact (hfg_ne j i hij.symm).elim
    · exact (hfg_ne i j hij).elim
    · exact hf_inj hij
  rcases exists_biclique_or_isInducedMatching_of_isBipartiteWith hAB ha_inj hb_inj ha hb hadj with
    hbic | ⟨S, -, hM, hcard⟩
  · exact Or.inl hbic
  · exact Or.inr ⟨(fun i ↦ s(a i, b i)) '' (S : Set _), hM, S.finite_toSet.image _, hcard⟩

/-- $K_{t,t}$-free specialization of `exists_biclique_or_isInducedMatching_of_cliqueUnion`. -/
theorem exists_isInducedMatching_of_cliqueUnion_of_bicliqueFree {V : Type*} {G : SimpleGraph V}
    (hbip : G.IsBipartite) {s t : ℕ}
    (hfree : G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)))
    (hmatch : SimpleGraph.cliqueUnion (fun _ : Fin (inducedMatchingRamseyBound s t) ↦ 2) ⊑ G) :
    ∃ M : Set (Sym2 V), G.IsInducedMatching M ∧ M.Finite ∧ M.ncard = s + 1 :=
  (exists_biclique_or_isInducedMatching_of_cliqueUnion hbip hmatch).resolve_left
    ((isInducedSubgraphFree_def G _).mp hfree)

/-- **Induced-matching extraction from `SimpleGraph.matchingNumber`.** Every finite bipartite graph
`G` with `inducedMatchingRamseyBound s t ≤ G.matchingNumber` contains either an induced $K_{t,t}$
or an induced matching of cardinality `s + 1`. -/
theorem exists_biclique_or_isInducedMatching_of_matchingNumber_ge {V : Type*} [Finite V]
    {G : SimpleGraph V} (hbip : G.IsBipartite) {s t : ℕ}
    (hm : inducedMatchingRamseyBound s t ≤ G.matchingNumber) :
    completeBipartiteGraph (Fin t) (Fin t) ⊴ G ∨
      ∃ M : Set (Sym2 V), G.IsInducedMatching M ∧ M.ncard = s + 1 := by
  rcases exists_biclique_or_isInducedMatching_of_cliqueUnion hbip (le_matchingNumber_iff.mp hm)
    with hbic | ⟨M, hM, -, hcard⟩
  · exact Or.inl hbic
  · exact Or.inr ⟨M, hM, hcard⟩

/-- $K_{t,t}$-free specialization of `exists_biclique_or_isInducedMatching_of_matchingNumber_ge`:
every finite $K_{t,t}$-free bipartite graph `G` with
`inducedMatchingRamseyBound s t ≤ G.matchingNumber` contains an `(s + 1)`-edge induced matching. -/
theorem exists_isInducedMatching_of_matchingNumber_ge_of_bicliqueFree {V : Type*} [Finite V]
    {G : SimpleGraph V} (hbip : G.IsBipartite) {s t : ℕ}
    (hfree : G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)))
    (hm : inducedMatchingRamseyBound s t ≤ G.matchingNumber) :
    ∃ M : Set (Sym2 V), G.IsInducedMatching M ∧ M.ncard = s + 1 :=
  (exists_biclique_or_isInducedMatching_of_matchingNumber_ge hbip hm).resolve_left
    ((isInducedSubgraphFree_def G _).mp hfree)

/-- **Existential Ramsey bound for induced-matching extraction in bipartite graphs.** For all
positive integers `s` and `t`, there exists a positive integer `M_bound` (in fact `2 ≤ M_bound`)
such that every bipartite graph containing a matching of size `M_bound` contains either an induced
$K_{t,t}$ or a finite induced matching of size `s + 1`. -/
theorem exists_bound_extract_induced_matching {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ∃ M_bound : ℕ, 1 ≤ M_bound ∧
      ∀ {V : Type u} (G : SimpleGraph V), G.IsBipartite →
        SimpleGraph.cliqueUnion (fun _ : Fin M_bound ↦ 2) ⊑ G →
        completeBipartiteGraph (Fin t) (Fin t) ⊴ G ∨
          ∃ M : Set (Sym2 V), G.IsInducedMatching M ∧ M.Finite ∧ M.ncard = s + 1 :=
  ⟨inducedMatchingRamseyBound s t,
    Nat.le_trans (by decide : 1 ≤ 2) (two_le_inducedMatchingRamseyBound hs ht),
    fun _ hbip hmatch ↦ exists_biclique_or_isInducedMatching_of_cliqueUnion hbip hmatch⟩

/-! ### 3. Simultaneous Independent-Set Extraction in $K_{t,t}$-Free Graphs -/

/-- The $\binom{m}{2} + 1$ edge-color palette `{p : Fin m × Fin m // p.1 < p.2} ⊕ Unit` used in the
Ramsey proof of simultaneous independent-set extraction in $K_{t,t}$-free graphs. -/
abbrev IndepExtractColor (m : ℕ) : Type :=
  {p : Fin m × Fin m // p.1 < p.2} ⊕ Unit

/-- The multicolor Ramsey threshold
$\mathsf{N}(s, t, m) = \mathsf{R}(2t, \dots, 2t, m s)$ governing extraction of an independent set
intersecting each of `m` independent sets in at least `s` vertices inside any $K_{t,t}$-free
graph. -/
noncomputable def indepSetExtractionBound (s t m : ℕ) : ℕ :=
  SimpleGraph.multicolorCliqueRamsey
    (Sum.elim (fun _ : {p : Fin m × Fin m // p.1 < p.2} ↦ 2 * t) (fun _ : Unit ↦ m * s))

/-- Definitional unfolding of `indepSetExtractionBound`. -/
lemma indepSetExtractionBound_def (s t m : ℕ) :
    indepSetExtractionBound s t m =
      SimpleGraph.multicolorCliqueRamsey
        (Sum.elim (fun _ : {p : Fin m × Fin m // p.1 < p.2} ↦ 2 * t) (fun _ : Unit ↦ m * s)) :=
  rfl

/-- For `1 ≤ s`, `1 ≤ t`, and `1 ≤ m`, `1 ≤ indepSetExtractionBound s t m`. -/
theorem indepSetExtractionBound_pos {s t m : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hm : 1 ≤ m) :
    1 ≤ indepSetExtractionBound s t m := by
  rw [indepSetExtractionBound_def]
  refine one_le_multicolorCliqueRamsey_of_forall_pos fun c ↦ ?_
  cases c with
  | inl _ => dsimp only [Sum.elim_inl]; omega
  | inr _ => dsimp only [Sum.elim_inr]; exact Nat.mul_pos hm hs

/-- Whenever `1 ≤ t` and `2 ≤ m * s`, `2 ≤ indepSetExtractionBound s t m`. -/
theorem two_le_indepSetExtractionBound {s t m : ℕ} (ht : 1 ≤ t) (hms : 2 ≤ m * s) :
    2 ≤ indepSetExtractionBound s t m := by
  rw [indepSetExtractionBound_def]
  have : Nonempty (IndepExtractColor m) := ⟨Sum.inr ()⟩
  refine two_le_multicolorCliqueRamsey_of_forall_two_le fun c ↦ ?_
  cases c with
  | inl _ => dsimp only [Sum.elim_inl]; omega
  | inr _ => exact hms

/-- Whenever `2 ≤ s`, `1 ≤ t`, and `1 ≤ m`, `2 ≤ indepSetExtractionBound s t m`. -/
theorem two_le_indepSetExtractionBound_of_two_le_left {s t m : ℕ}
    (hs : 2 ≤ s) (ht : 1 ≤ t) (hm : 1 ≤ m) :
    2 ≤ indepSetExtractionBound s t m :=
  two_le_indepSetExtractionBound ht (by nlinarith)

/-- Whenever `1 ≤ s`, `1 ≤ t`, and `2 ≤ m`, `2 ≤ indepSetExtractionBound s t m`. -/
theorem two_le_indepSetExtractionBound_of_two_le_right {s t m : ℕ}
    (hs : 1 ≤ s) (ht : 1 ≤ t) (hm : 2 ≤ m) :
    2 ≤ indepSetExtractionBound s t m :=
  two_le_indepSetExtractionBound ht (by nlinarith)

/-- For a single independent set (`m = 1`), `indepSetExtractionBound s t 1 = s`. -/
theorem indepSetExtractionBound_one_right (s t : ℕ) :
    indepSetExtractionBound s t 1 = s := by
  let e : Unit ≃ IndepExtractColor 1 :=
    { toFun := fun _ ↦ Sum.inr ()
      invFun := fun _ ↦ ()
      left_inv := fun u ↦ by cases u; rfl
      right_inv := fun c ↦ by
        cases c with
        | inl p => exact absurd p.2 (by omega)
        | inr u => cases u; rfl }
  rw [indepSetExtractionBound_def, ← multicolorCliqueRamsey_comp_equiv e,
    multicolorCliqueRamsey_unique]
  simp [e]

/-- **Simultaneous independent-set extraction in $K_{t,t}$-free graphs.** Let `G` be a
$K_{t,t}$-free simple graph and let `I : Fin m → Set V` be a family of `m` finite independent sets
in `G`, each of cardinality at least `indepSetExtractionBound s t m`. Then there exists a finite
independent set `J ⊆ ⋃ i, I i` in `G` such that `s ≤ (J ∩ I i).ncard` for every `i : Fin m`. -/
theorem exists_isIndepSet_inter_ge_of_bicliqueFree {V : Type*} {G : SimpleGraph V} {s t m : ℕ}
    (hfree : G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)))
    {I : Fin m → Set V} (hind : ∀ i, G.IsIndepSet (I i))
    (hfin : ∀ i, (I i).Finite)
    (hcard : ∀ i, indepSetExtractionBound s t m ≤ (I i).ncard) :
    ∃ J : Set V, G.IsIndepSet J ∧ J ⊆ (⋃ i, I i) ∧ J.Finite ∧
      ∀ i : Fin m, s ≤ (J ∩ I i).ncard := by
  classical
  let n : ℕ := indepSetExtractionBound s t m
  have hex_emb : ∀ i : Fin m, ∃ e : Fin n ↪ V, ∀ x, e x ∈ I i := fun i ↦ by
    have : Finite (I i) := (hfin i).to_subtype
    have : Fintype (I i) := Fintype.ofFinite (I i)
    have hle : Fintype.card (Fin n) ≤ Fintype.card (I i) := by
      rw [Fintype.card_fin, Set.fintypeCard_eq_ncard]
      exact hcard i
    obtain ⟨e₀⟩ := Function.Embedding.nonempty_of_card_le hle
    exact ⟨e₀.trans (Function.Embedding.subtype _), fun x ↦ (e₀ x).2⟩
  let v : Fin m → (Fin n ↪ V) := fun i ↦ (hex_emb i).choose
  have hv_mem : ∀ (i : Fin m) (x : Fin n), v i x ∈ I i := fun i ↦ (hex_emb i).choose_spec
  let col (x y : Fin n) : IndepExtractColor m :=
    if h : ∃ p : {p : Fin m × Fin m // p.1 < p.2},
        G.Adj (v p.1.1 (min x y)) (v p.1.2 (max x y))
    then Sum.inl h.choose
    else Sum.inr ()
  have col_symm (x y : Fin n) : col y x = col x y := by
    dsimp only [col]
    rw [min_comm y x, max_comm y x]
  let C : TopEdgeLabeling (Fin n) (IndepExtractColor m) :=
    EdgeLabeling.mk (fun x y _ ↦ col x y) (fun x y _ ↦ col_symm x y)
  let target : IndepExtractColor m → ℕ :=
    Sum.elim (fun _ : {p : Fin m × Fin m // p.1 < p.2} ↦ 2 * t) (fun _ : Unit ↦ m * s)
  have hRamsey : (⊤ : SimpleGraph (Fin n)).IsEdgeRamsey
      (fun c ↦ (⊤ : SimpleGraph (Fin (target c)))) := by
    have hR := isEdgeRamsey_top_multicolorCliqueRamsey target
    rwa [← indepSetExtractionBound_def] at hR
  obtain ⟨c, hc⟩ := isEdgeRamsey_iff.mp hRamsey C
  let S : Finset (Fin n) := Finset.univ.map hc.some.toEmbedding
  have hS_ncl : (C.labelGraph c).IsNClique (target c) S := by
    simpa [S] using isNClique_map_copy_top hc.some
  have hS_cl : (C.labelGraph c).IsClique (S : Set (Fin n)) := hS_ncl.isClique
  have hS_card : S.card = target c := hS_ncl.card_eq
  let emb : Fin (target c) ↪o Fin n := S.orderEmbOfFin hS_card
  have hemb_col : ∀ {a b : Fin (target c)}, a < b → col (emb a) (emb b) = c := fun {a b} hab ↦ by
    have hlt : emb a < emb b := emb.strictMono hab
    have hadj_lg : (C.labelGraph c).Adj (emb a) (emb b) :=
      hS_cl (Finset.orderEmbOfFin_mem S hS_card a) (Finset.orderEmbOfFin_mem S hS_card b) hlt.ne
    obtain ⟨_, hget⟩ := (TopEdgeLabeling.labelGraph_adj (emb a) (emb b)).mp hadj_lg
    exact hget
  cases c with
  | inl p =>
    have hkt : target (Sum.inl p) = 2 * t := rfl
    let emb₀ : Fin (2 * t) ↪o Fin n := (Fin.castOrderIso hkt.symm).toOrderEmbedding.trans emb
    have hadj_pq : ∀ (a b : Fin t),
        G.Adj (v p.1.1 (emb₀ ⟨a.1, by omega⟩)) (v p.1.2 (emb₀ ⟨t + b.1, by omega⟩)) :=
      fun a b ↦ by
        let a' : Fin (target (Sum.inl p)) := Fin.cast hkt.symm ⟨a.1, by omega⟩
        let b' : Fin (target (Sum.inl p)) := Fin.cast hkt.symm ⟨t + b.1, by omega⟩
        have hab : a' < b' := by
          change a.1 < t + b.1
          omega
        have hcol := hemb_col hab
        have hle : (emb a' : Fin n) ≤ emb b' := (emb.strictMono hab).le
        dsimp only [col] at hcol
        rw [min_eq_left hle, max_eq_right hle] at hcol
        split_ifs at hcol with hex
        have hp_eq : hex.choose = p := Sum.inl.inj hcol
        have hspec := hex.choose_spec
        rwa [hp_eq] at hspec
    have hbic : completeBipartiteGraph (Fin t) (Fin t) ⊴ G :=
      (bicliqueEmbeddingOfIndexed (hind p.1.1) (hind p.1.2)
        (u := fun a ↦ v p.1.1 (emb₀ ⟨a.1, by omega⟩))
        (v := fun b ↦ v p.1.2 (emb₀ ⟨t + b.1, by omega⟩))
        (fun a₁ a₂ h ↦ Fin.ext (by simpa using emb₀.injective ((v p.1.1).injective h)))
        (fun b₁ b₂ h ↦ Fin.ext (by
          have h' : t + b₁.1 = t + b₂.1 :=
            congrArg Fin.val (emb₀.injective ((v p.1.2).injective h))
          omega))
        (fun a ↦ hv_mem p.1.1 _) (fun b ↦ hv_mem p.1.2 _) hadj_pq).isIndContained
    exact False.elim (((isInducedSubgraphFree_def G _).mp hfree) hbic)
  | inr u =>
    cases u
    have hkms : target (Sum.inr ()) = m * s := rfl
    let emb₁ : Fin (m * s) ↪o Fin n := (Fin.castOrderIso hkms.symm).toOrderEmbedding.trans emb
    have hnadj_lt : ∀ {i j : Fin m}, i < j → ∀ {a b : Fin (m * s)}, a < b →
        ¬ G.Adj (v i (emb₁ a)) (v j (emb₁ b)) := fun {i j} hij {a b} hab hadj_ij ↦ by
      let a' : Fin (target (Sum.inr ())) := Fin.cast hkms.symm a
      let b' : Fin (target (Sum.inr ())) := Fin.cast hkms.symm b
      have hab' : a' < b' := hab
      have hcol := hemb_col hab'
      have hle : (emb a' : Fin n) ≤ emb b' := (emb.strictMono hab').le
      dsimp only [col] at hcol
      rw [min_eq_left hle, max_eq_right hle] at hcol
      have hex : ∃ p : {p : Fin m × Fin m // p.1 < p.2},
          G.Adj (v p.1.1 (emb a')) (v p.1.2 (emb b')) :=
        ⟨⟨(i, j), hij⟩, hadj_ij⟩
      split_ifs at hcol
    let idx (i : Fin m) (r : Fin s) : Fin (m * s) :=
      ⟨i.1 * s + r.1, calc
        i.1 * s + r.1 < i.1 * s + s := Nat.add_lt_add_left r.2 _
        _ = (i.1 + 1) * s := (Nat.succ_mul i.1 s).symm
        _ ≤ m * s := Nat.mul_le_mul_right s i.2⟩
    let I' : Fin m → Set V := fun i ↦ Set.range (fun r : Fin s ↦ v i (emb₁ (idx i r)))
    let J : Set V := ⋃ i : Fin m, I' i
    have hI'_sub : ∀ i : Fin m, I' i ⊆ I i := by
      rintro i _ ⟨r, rfl⟩
      exact hv_mem i _
    refine ⟨J, ?_, Set.iUnion_mono hI'_sub, Set.finite_iUnion (fun i ↦ Set.finite_range _), ?_⟩
    · intro x hx y hy hxy
      obtain ⟨i, r₁, rfl⟩ := Set.mem_iUnion.mp hx
      obtain ⟨j, r₂, rfl⟩ := Set.mem_iUnion.mp hy
      have hidx_lt : ∀ {i' j' : Fin m}, i' < j' → ∀ (q₁ q₂ : Fin s), idx i' q₁ < idx j' q₂ :=
        fun {i' j'} hij' q₁ q₂ ↦ by
          change i'.1 * s + q₁.1 < j'.1 * s + q₂.1
          calc i'.1 * s + q₁.1 < i'.1 * s + s := Nat.add_lt_add_left q₁.2 _
            _ = (i'.1 + 1) * s := (Nat.succ_mul i'.1 s).symm
            _ ≤ j'.1 * s := Nat.mul_le_mul_right s hij'
            _ ≤ j'.1 * s + q₂.1 := Nat.le_add_right _ _
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact hnadj_lt hij (hidx_lt hij r₁ r₂)
      · exact hind i (hv_mem i _) (hv_mem i _) hxy
      · exact fun hadj ↦ hnadj_lt hji (hidx_lt hji r₂ r₁) hadj.symm
    · intro i
      have hsub_inter : I' i ⊆ J ∩ I i :=
        Set.subset_inter (Set.subset_iUnion I' i) (hI'_sub i)
      have hinj_i : Function.Injective (fun r : Fin s ↦ v i (emb₁ (idx i r))) := fun r₁ r₂ hr ↦ by
        have hidx : (idx i r₁).1 = (idx i r₂).1 :=
          congrArg Fin.val (emb₁.injective ((v i).injective hr))
        exact Fin.ext (Nat.add_left_cancel hidx)
      have hcard_I' : (I' i).ncard = s := by
        dsimp only [I']
        rw [Set.ncard_range_of_injective hinj_i, Nat.card_fin]
      rw [← hcard_I']
      exact Set.ncard_le_ncard hsub_inter ((hfin i).subset Set.inter_subset_right)

/-- **Simultaneous independent-set extraction on a finite vertex type.** Specialization of
`exists_isIndepSet_inter_ge_of_bicliqueFree` omitting the per-set finiteness assumption when
`[Finite V]`. -/
theorem exists_isIndepSet_inter_ge_of_bicliqueFree_of_finite {V : Type*} [Finite V]
    {G : SimpleGraph V} {s t m : ℕ}
    (hfree : G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)))
    {I : Fin m → Set V} (hind : ∀ i, G.IsIndepSet (I i))
    (hcard : ∀ i, indepSetExtractionBound s t m ≤ (I i).ncard) :
    ∃ J : Set V, G.IsIndepSet J ∧ J ⊆ (⋃ i, I i) ∧
      ∀ i : Fin m, s ≤ (J ∩ I i).ncard := by
  obtain ⟨J, hJ_ind, hJ_sub, -, hJ_card⟩ :=
    exists_isIndepSet_inter_ge_of_bicliqueFree hfree hind (fun i ↦ Set.toFinite (I i)) hcard
  exact ⟨J, hJ_ind, hJ_sub, hJ_card⟩

/-- **Existential Ramsey bound for simultaneous independent-set extraction in $K_{t,t}$-free
graphs.** For all positive integers `s`, `t`, and `m`, there exists a positive integer `N_bound`
such that in every $K_{t,t}$-free graph `G`, any `m` finite independent sets of size at least
`N_bound` admit a finite independent subset `J ⊆ ⋃ i, I i` intersecting each `I i` in at least `s`
vertices. -/
theorem exists_bound_extract_independent_set {s t m : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hm : 1 ≤ m) :
    ∃ N_bound : ℕ, 1 ≤ N_bound ∧
      ∀ {V : Type u} (G : SimpleGraph V),
        G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)) →
        ∀ (I : Fin m → Set V), (∀ i, G.IsIndepSet (I i)) → (∀ i, (I i).Finite) →
          (∀ i, N_bound ≤ (I i).ncard) →
          ∃ J : Set V, G.IsIndepSet J ∧ J ⊆ (⋃ i, I i) ∧ J.Finite ∧
            ∀ i : Fin m, s ≤ (J ∩ I i).ncard :=
  ⟨indepSetExtractionBound s t m, indepSetExtractionBound_pos hs ht hm,
    fun _ hfree _ hind hfin hcard ↦
      exists_isIndepSet_inter_ge_of_bicliqueFree hfree hind hfin hcard⟩

/-! ### 4. Concrete Non-Vacuity Witnesses -/

private lemma cliqueUnion_two_snd_ne_of_adj {k : ℕ} {x y : Σ _ : Fin k, Fin 2}
    (hadj : (SimpleGraph.cliqueUnion (fun _ : Fin k ↦ 2)).Adj x y) : x.2 ≠ y.2 := by
  obtain ⟨hne, hfst⟩ := cliqueUnion_adj.mp hadj
  exact fun hsnd ↦ hne (Sigma.ext hfst (heq_of_eq hsnd))

private lemma cliqueUnion_two_isBipartite (k : ℕ) :
    (SimpleGraph.cliqueUnion (fun _ : Fin k ↦ 2)).IsBipartite :=
  ⟨Coloring.mk (fun x ↦ x.2) fun {_ _} hadj ↦ cliqueUnion_two_snd_ne_of_adj hadj⟩

private lemma cliqueUnion_two_bicliqueFree_two (k : ℕ) :
    (SimpleGraph.cliqueUnion (fun _ : Fin k ↦ 2)).IsInducedSubgraphFree
      (completeBipartiteGraph (Fin 2) (Fin 2)) := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  have h0 : (SimpleGraph.cliqueUnion (fun _ : Fin k ↦ 2)).Adj (f (.inl 0)) (f (.inr 0)) :=
    f.map_rel_iff.mpr (Or.inl ⟨rfl, rfl⟩)
  have h1 : (SimpleGraph.cliqueUnion (fun _ : Fin k ↦ 2)).Adj (f (.inl 0)) (f (.inr 1)) :=
    f.map_rel_iff.mpr (Or.inl ⟨rfl, rfl⟩)
  have hsnd0 : (f (.inl 0)).2 ≠ (f (.inr 0)).2 := cliqueUnion_two_snd_ne_of_adj h0
  have hsnd1 : (f (.inl 0)).2 ≠ (f (.inr 1)).2 := cliqueUnion_two_snd_ne_of_adj h1
  have hsnd_eq : (f (.inr 0)).2 = (f (.inr 1)).2 := by omega
  have hfst_eq : (f (.inr 0)).1 = (f (.inr 1)).1 :=
    (cliqueUnion_adj.mp h0).2.symm.trans (cliqueUnion_adj.mp h1).2
  have hfeq : f (.inr 0) = f (.inr 1) := Sigma.ext hfst_eq (heq_of_eq hsnd_eq)
  exact absurd (f.injective hfeq) (by decide)

/-- Non-vacuity witness for induced-matching extraction: on the non-edgeless $K_{2,2}$-free
bipartite matching graph $G = \mathsf{M}(1, 2) K_2$,
`exists_isInducedMatching_of_matchingNumber_ge_of_bicliqueFree` extracts a `2`-edge induced
matching. -/
theorem exists_isInducedMatching_two_witness :
    let n := inducedMatchingRamseyBound 1 2
    let G := SimpleGraph.cliqueUnion (fun _ : Fin n ↦ 2)
    G ≠ ⊥ ∧ G.IsBipartite ∧
      G.IsInducedSubgraphFree (completeBipartiteGraph (Fin 2) (Fin 2)) ∧
      n ≤ G.matchingNumber ∧
      ∃ M : Set (Sym2 (Σ _ : Fin n, Fin 2)), G.IsInducedMatching M ∧ M.ncard = 2 := by
  dsimp only
  set n := inducedMatchingRamseyBound 1 2
  set G := SimpleGraph.cliqueUnion (fun _ : Fin n ↦ 2)
  have hn : 2 ≤ n := two_le_inducedMatchingRamseyBound le_rfl (by decide)
  have hmatch : G.matchingNumber = n := matchingNumber_cliqueUnion_two n
  have hne : G ≠ ⊥ := matchingNumber_pos_iff.mp (by omega)
  have hbip : G.IsBipartite := cliqueUnion_two_isBipartite n
  have hfree : G.IsInducedSubgraphFree (completeBipartiteGraph (Fin 2) (Fin 2)) :=
    cliqueUnion_two_bicliqueFree_two n
  exact ⟨hne, hbip, hfree, hmatch.ge,
    exists_isInducedMatching_of_matchingNumber_ge_of_bicliqueFree hbip hfree hmatch.ge⟩

/-- Non-vacuity witness for simultaneous independent-set extraction: on the non-edgeless
$K_{2,2}$-free graph $G = \mathsf{N}(2, 2, 2) K_2$, the two sides `I 0` and `I 1` are independent
sets of size $\mathsf{N}(2, 2, 2)$ whose union `I 0 ∪ I 1` is not independent, and
`exists_isIndepSet_inter_ge_of_bicliqueFree_of_finite` extracts an independent set `J` meeting both
`I 0` and `I 1` in at least `2` vertices. -/
theorem exists_indepSet_extraction_two_witness :
    let N := indepSetExtractionBound 2 2 2
    let G := SimpleGraph.cliqueUnion (fun _ : Fin N ↦ 2)
    let I : Fin 2 → Set (Σ _ : Fin N, Fin 2) := fun c ↦ {x | x.2 = c}
    G ≠ ⊥ ∧
      G.IsInducedSubgraphFree (completeBipartiteGraph (Fin 2) (Fin 2)) ∧
      (∀ i, G.IsIndepSet (I i)) ∧
      ¬ G.IsIndepSet (I 0 ∪ I 1) ∧
      ∃ J : Set (Σ _ : Fin N, Fin 2), G.IsIndepSet J ∧ J ⊆ (⋃ i, I i) ∧
        ∀ i : Fin 2, 2 ≤ (J ∩ I i).ncard := by
  dsimp only
  set N := indepSetExtractionBound 2 2 2
  set G := SimpleGraph.cliqueUnion (fun _ : Fin N ↦ 2)
  let I : Fin 2 → Set (Σ _ : Fin N, Fin 2) := fun c ↦ {x | x.2 = c}
  have hN : 2 ≤ N := two_le_indepSetExtractionBound (by decide) (by decide)
  have hne : G ≠ ⊥ := matchingNumber_pos_iff.mp (by rw [matchingNumber_cliqueUnion_two]; omega)
  have hfree : G.IsInducedSubgraphFree (completeBipartiteGraph (Fin 2) (Fin 2)) :=
    cliqueUnion_two_bicliqueFree_two N
  have hind : ∀ i : Fin 2, G.IsIndepSet (I i) := fun _ _ hx _ hy _ hadj ↦
    cliqueUnion_two_snd_ne_of_adj hadj (hx.trans hy.symm)
  have hnot_union : ¬ G.IsIndepSet (I 0 ∪ I 1) := fun hunion ↦ by
    let u : Σ _ : Fin N, Fin 2 := ⟨⟨0, by omega⟩, 0⟩
    let v : Σ _ : Fin N, Fin 2 := ⟨⟨0, by omega⟩, 1⟩
    have hadj : G.Adj u v := cliqueUnion_adj_mk_self.mpr (by decide)
    exact hunion (Or.inl rfl) (Or.inr rfl) (G.ne_of_adj hadj) hadj
  have hcard : ∀ i : Fin 2, N ≤ (I i).ncard := fun i ↦ by
    have heq : I i = Set.range (fun k : Fin N ↦ (⟨k, i⟩ : Σ _ : Fin N, Fin 2)) := by
      ext ⟨k, c⟩
      simp only [I, Set.mem_ofPred_eq, Set.mem_range]
      refine ⟨fun hc ↦ ⟨k, Sigma.ext rfl (heq_of_eq hc.symm)⟩, fun ⟨_, hk⟩ ↦ ?_⟩
      exact (eq_of_heq (Sigma.mk.inj_iff.mp hk).2).symm
    rw [heq, Set.ncard_range_of_injective (fun _ _ h ↦ (Sigma.mk.inj_iff.mp h).1), Nat.card_fin]
  exact ⟨hne, hfree, hind, hnot_union,
    exists_isIndepSet_inter_ge_of_bicliqueFree_of_finite hfree hind hcard⟩

end Papers.arxiv_2405_04617
