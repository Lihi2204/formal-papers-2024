module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepak Bal, Louis DeBiasio, Ella
   Oren-Dahan, "On the multicolor Ramsey numbers of balanced double stars", arXiv:2403.05677 (v1),
   https://arxiv.org/abs/2403.05677v1, DOI: https://doi.org/10.1016/j.disc.2025.114748. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.BipartiteRamsey
public import PaperLib.Combinatorics.Ramsey.DoubleStar
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared Definitions and Bridge API for `arxiv-2403.05677`

Shared definitions, characterizations, and `ℕ∞` / `ℝ` bridges used across the formalization of
Bal, DeBiasio, and Oren-Dahan, *On the multicolor Ramsey numbers of balanced double stars*
(`arXiv:2403.05677v1`).

## Main declarations

- **Graph-family Ramsey numbers & double-star family $\mathcal{S}_k$**:
  - `Papers.arxiv_2403_05677.IsGraphFamilyEdgeRamsey`,
    `Papers.arxiv_2403_05677.graphFamilyEdgeRamseyNumber`,
    `Papers.arxiv_2403_05677.doubleStarFamilyEdgeRamseyNumber`,
    `Papers.arxiv_2403_05677.exists_doubleStar_isContained_iff`.
- **Double-star monotonicity and balanced bipartite graphs**:
  - `Papers.arxiv_2403_05677.doubleStar_isContained_mono`,
    `Papers.arxiv_2403_05677.IsBalancedBipartite`,
    `Papers.arxiv_2403_05677.isBalancedBipartite_doubleStar`,
    `Papers.arxiv_2403_05677.isBalancedBipartite_bot`.
- **Degree-partition sets and bipartite cross-edge counts**:
  - `Papers.arxiv_2403_05677.largeDegSet`, `Papers.arxiv_2403_05677.medDegSet`,
    `Papers.arxiv_2403_05677.smallDegSet`, `Papers.arxiv_2403_05677.crossEdgeCount`.
- **Threshold and `ℕ∞` / `ℝ` bridges**:
  - `Papers.arxiv_2403_05677.topEdgeLabeling_sum_degree`,
    `Papers.arxiv_2403_05677.bipartiteRamseyNumber_le_natFloor_iff`,
    `Papers.arxiv_2403_05677.natCeil_le_bipartiteRamseyNumber_iff`.
- **Paper open problems (`Prop` predicates)**:
  - `Papers.arxiv_2403_05677.GyarfasDoubleStarProblem`,
    `Papers.arxiv_2403_05677.BalancedDoubleStarGapProblem`,
    `Papers.arxiv_2403_05677.BalancedDoubleStarMinDegProblem`.

## Source correspondence

`main.tex` (`arXiv:2403.05677v1`):
- Section 1 (`L204–215`, `L232–237`, `L278–280`, `L288`, `L324–333`):
  `IsGraphFamilyEdgeRamsey`, `graphFamilyEdgeRamseyNumber`, `doubleStarFamilyEdgeRamseyNumber`,
  `IsBalancedBipartite`, `GyarfasDoubleStarProblem`, `BalancedDoubleStarGapProblem`.
- Section 2 (`L404`, `L460–462`):
  `largeDegSet`, `medDegSet`, `smallDegSet`, `BalancedDoubleStarMinDegProblem`.

## Formalization notes

None in this module (see `Papers/arxiv_2403_05677/README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2403_05677

open SimpleGraph

/-! ### 1. Graph-Family Edge-Ramsey Numbers and $\mathcal{S}_k$ -/

section FamilyRamsey

/-- A graph `G` is edge-Ramsey for a family `H : ∀ i : I, SimpleGraph (W i)` under `κ`-edge
colorings (`K →_r \mathcal{G}`) if every `κ`-coloring of `G` contains a monochromatic copy of
`H i` for some `c : κ` and `i : I`. -/
def IsGraphFamilyEdgeRamsey {V κ I : Type*} {W : I → Type*} (G : SimpleGraph V)
    (H : ∀ i, SimpleGraph (W i)) : Prop :=
  ∀ C : G.EdgeLabeling κ, ∃ (c : κ) (i : I), H i ⊑ C.labelGraph c

lemma isGraphFamilyEdgeRamsey_def {V κ I : Type*} {W : I → Type*} (G : SimpleGraph V)
    (H : ∀ i, SimpleGraph (W i)) :
    IsGraphFamilyEdgeRamsey (κ := κ) G H =
      (∀ C : G.EdgeLabeling κ, ∃ (c : κ) (i : I), H i ⊑ C.labelGraph c) := by rfl

@[simp, grind =]
lemma isGraphFamilyEdgeRamsey_iff {V κ I : Type*} {W : I → Type*} {G : SimpleGraph V}
    {H : ∀ i, SimpleGraph (W i)} :
    IsGraphFamilyEdgeRamsey (κ := κ) G H ↔
      ∀ C : G.EdgeLabeling κ, ∃ (c : κ) (i : I), H i ⊑ C.labelGraph c := by exact Iff.rfl

/-- Upward host monotonicity of `IsGraphFamilyEdgeRamsey` under `G ⊑ G'`. -/
theorem IsContained.isGraphFamilyEdgeRamsey {V V' κ I : Type*} {W : I → Type*}
    {G : SimpleGraph V} {G' : SimpleGraph V'} {H : ∀ i, SimpleGraph (W i)}
    (h : G ⊑ G') (hR : IsGraphFamilyEdgeRamsey (κ := κ) G H) :
    IsGraphFamilyEdgeRamsey (κ := κ) G' H := by
  obtain ⟨g⟩ := h
  rw [isGraphFamilyEdgeRamsey_iff] at hR ⊢
  intro C
  obtain ⟨c, i, hi⟩ := hR (C.pullback g.toHom)
  exact ⟨c, i, hi.trans (Copy.isContained_labelGraph_pullback g C c)⟩

/-- If `i₀ : I` exists and `G` is edge-Ramsey for the constant family `H i₀`, then `G` is
edge-Ramsey for the family `H`. -/
theorem isGraphFamilyEdgeRamsey_of_isEdgeRamsey {V κ I : Type*} {W : I → Type*}
    {G : SimpleGraph V} {H : ∀ i, SimpleGraph (W i)} (i₀ : I)
    (hR : G.IsEdgeRamsey (fun _ : κ ↦ H i₀)) :
    IsGraphFamilyEdgeRamsey (κ := κ) G H := by
  rw [isGraphFamilyEdgeRamsey_iff]
  intro C
  obtain ⟨c, hc⟩ := isEdgeRamsey_iff.mp hR C
  exact ⟨c, i₀, hc⟩

/-- Multicolor Ramsey number `R_r(\mathcal{G})` of a graph family `H : ∀ i : I, SimpleGraph (W i)`,
defined as the least `N : ℕ` for which `K_N` is `Fin r`-edge-Ramsey for `H`. -/
noncomputable def graphFamilyEdgeRamseyNumber (r : ℕ) {I : Type*} {W : I → Type*}
    (H : ∀ i, SimpleGraph (W i)) : ℕ :=
  sInf {N : ℕ | IsGraphFamilyEdgeRamsey (κ := Fin r) (⊤ : SimpleGraph (Fin N)) H}

lemma graphFamilyEdgeRamseyNumber_def (r : ℕ) {I : Type*} {W : I → Type*}
    (H : ∀ i, SimpleGraph (W i)) :
    graphFamilyEdgeRamseyNumber r H =
      sInf {N : ℕ | IsGraphFamilyEdgeRamsey (κ := Fin r) (⊤ : SimpleGraph (Fin N)) H} := by rfl

/-- Finiteness of the multicolor family Ramsey number for any nonempty family of finite graphs. -/
theorem exists_top_isGraphFamilyEdgeRamsey {r : ℕ} {I : Type*} [Nonempty I]
    {W : I → Type*} [∀ i, Finite (W i)] (H : ∀ i, SimpleGraph (W i)) :
    ∃ N : ℕ, IsGraphFamilyEdgeRamsey (κ := Fin r) (⊤ : SimpleGraph (Fin N)) H := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  obtain ⟨N, hN⟩ := exists_top_isEdgeRamsey (fun _ : Fin r ↦ H i₀)
  exact ⟨N, isGraphFamilyEdgeRamsey_of_isEdgeRamsey i₀ hN⟩

/-- Threshold characterization of `graphFamilyEdgeRamseyNumber`. -/
@[simp, grind =]
theorem graphFamilyEdgeRamseyNumber_le_iff {r : ℕ} {I : Type*} [Nonempty I]
    {W : I → Type*} [∀ i, Finite (W i)] {H : ∀ i, SimpleGraph (W i)} {N : ℕ} :
    graphFamilyEdgeRamseyNumber r H ≤ N ↔
      IsGraphFamilyEdgeRamsey (κ := Fin r) (⊤ : SimpleGraph (Fin N)) H := by
  refine ⟨fun hle ↦ ?_, fun h ↦ ?_⟩
  · have hne :
        {M : ℕ | IsGraphFamilyEdgeRamsey (κ := Fin r) (⊤ : SimpleGraph (Fin M)) H}.Nonempty :=
      exists_top_isGraphFamilyEdgeRamsey H
    have hmem : IsGraphFamilyEdgeRamsey (κ := Fin r)
        (⊤ : SimpleGraph (Fin (graphFamilyEdgeRamseyNumber r H))) H := by
      rw [graphFamilyEdgeRamseyNumber_def]
      exact Nat.sInf_mem hne
    exact IsContained.isGraphFamilyEdgeRamsey (isContained_top_iff.mpr ⟨Fin.castLEEmb hle⟩) hmem
  · rw [graphFamilyEdgeRamseyNumber_def]
    exact Nat.sInf_le h

/-- Every single-graph multicolor Ramsey number bounds the family Ramsey number from above. -/
theorem graphFamilyEdgeRamseyNumber_le_edgeRamseyNumber {r : ℕ} {I : Type*}
    {W : I → Type*} [∀ i, Finite (W i)] (H : ∀ i, SimpleGraph (W i)) (i₀ : I) :
    graphFamilyEdgeRamseyNumber r H ≤ edgeRamseyNumber (fun _ : Fin r ↦ H i₀) := by
  have : Nonempty I := ⟨i₀⟩
  rw [graphFamilyEdgeRamseyNumber_le_iff]
  exact isGraphFamilyEdgeRamsey_of_isEdgeRamsey i₀ (isEdgeRamsey_top_edgeRamseyNumber _)

/-- The `r`-color Ramsey number `R_r(\mathcal{S}_k)` of the family of all double stars on `k`
vertices (`n₁ + n₂ + 2 = k`). -/
noncomputable def doubleStarFamilyEdgeRamseyNumber (r k : ℕ) : ℕ :=
  graphFamilyEdgeRamseyNumber r
    (fun p : {p : ℕ × ℕ // p.1 + p.2 + 2 = k} ↦ doubleStar p.1.1 p.1.2)

lemma doubleStarFamilyEdgeRamseyNumber_def (r k : ℕ) :
    doubleStarFamilyEdgeRamseyNumber r k =
      graphFamilyEdgeRamseyNumber r
        (fun p : {p : ℕ × ℕ // p.1 + p.2 + 2 = k} ↦ doubleStar p.1.1 p.1.2) := by rfl

lemma doubleStarOrderPair_nonempty {k : ℕ} (hk : 2 ≤ k) :
    Nonempty {p : ℕ × ℕ // p.1 + p.2 + 2 = k} :=
  ⟨⟨(k - 2, 0), by omega⟩⟩

/-- Threshold characterization of `R_r(\mathcal{S}_k)` for `k ≥ 2`. -/
@[simp, grind =]
theorem doubleStarFamilyEdgeRamseyNumber_le_iff {r k N : ℕ} (hk : 2 ≤ k) :
    doubleStarFamilyEdgeRamseyNumber r k ≤ N ↔
      IsGraphFamilyEdgeRamsey (κ := Fin r) (⊤ : SimpleGraph (Fin N))
        (fun p : {p : ℕ × ℕ // p.1 + p.2 + 2 = k} ↦ doubleStar p.1.1 p.1.2) := by
  have : Nonempty {p : ℕ × ℕ // p.1 + p.2 + 2 = k} := doubleStarOrderPair_nonempty hk
  rw [doubleStarFamilyEdgeRamseyNumber_def]
  exact graphFamilyEdgeRamseyNumber_le_iff

/-- `R_r(\mathcal{S}_k) ≤ R_r(S_{n₁, n₂})` whenever `n₁ + n₂ + 2 = k`. -/
theorem doubleStarFamilyEdgeRamseyNumber_le_edgeRamseyNumber {r n₁ n₂ k : ℕ}
    (hsum : n₁ + n₂ + 2 = k) :
    doubleStarFamilyEdgeRamseyNumber r k ≤
      edgeRamseyNumber (fun _ : Fin r ↦ doubleStar n₁ n₂) := by
  rw [doubleStarFamilyEdgeRamseyNumber_def]
  exact graphFamilyEdgeRamseyNumber_le_edgeRamseyNumber
    (fun p : {p : ℕ × ℕ // p.1 + p.2 + 2 = k} ↦ doubleStar p.1.1 p.1.2) ⟨(n₁, n₂), hsum⟩

/-- A finite graph `G` contains some double star on `k ≥ 2` vertices if and only if `G` has an
edge `u ~ v` whose closed neighborhood union has cardinality at least `k`. -/
theorem exists_doubleStar_isContained_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) :
    (∃ p : {p : ℕ × ℕ // p.1 + p.2 + 2 = k}, doubleStar p.1.1 p.1.2 ⊑ G) ↔
      ∃ u v : V, G.Adj u v ∧ k ≤ (G.neighborFinset u ∪ G.neighborFinset v).card := by
  constructor
  · rintro ⟨⟨⟨n₁, n₂⟩, hsum⟩, hsub⟩
    obtain ⟨u, v, huv, -, -, hcard⟩ :=
      doubleStar_isContained_iff_exists_adj_degree_card_union.mp hsub
    exact ⟨u, v, huv, hsum ▸ hcard⟩
  · rintro ⟨u, v, huv, hcard⟩
    have hdu : 1 ≤ G.degree u := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v, (mem_neighborFinset G u v).mpr huv⟩
    have hdv : 1 ≤ G.degree v := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset G v u).mpr huv.symm⟩
    let n₁ : ℕ := min (k - 2) (G.degree u - 1)
    let n₂ : ℕ := (k - 2) - n₁
    have hn₁_le_k : n₁ ≤ k - 2 := min_le_left _ _
    have hn₁_le_du : n₁ ≤ G.degree u - 1 := min_le_right _ _
    have hsum : n₁ + n₂ + 2 = k := by omega
    have hdeg_u : n₁ + 1 ≤ G.degree u := by omega
    have hunion_le : (G.neighborFinset u ∪ G.neighborFinset v).card ≤
        G.degree u + G.degree v := by
      calc (G.neighborFinset u ∪ G.neighborFinset v).card
          ≤ (G.neighborFinset u).card + (G.neighborFinset v).card := Finset.card_union_le _ _
        _ = G.degree u + G.degree v := by
          rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree]
    have hdeg_v : n₂ + 1 ≤ G.degree v := by
      by_cases hle : k - 2 ≤ G.degree u - 1
      · have hn1_eq : n₁ = k - 2 := min_eq_left hle
        have hn2_eq : n₂ = 0 := by omega
        omega
      · have hn1_eq : n₁ = G.degree u - 1 := min_eq_right (le_of_not_ge hle)
        omega
    have hcard_le : n₁ + n₂ + 2 ≤ (G.neighborFinset u ∪ G.neighborFinset v).card := by omega
    exact ⟨⟨(n₁, n₂), hsum⟩, doubleStar_isContained_iff_exists_adj_degree_card_union.mpr
      ⟨u, v, huv, hdeg_u, hdeg_v, hcard_le⟩⟩

end FamilyRamsey

/-! ### 2. Double-Star Monotonicity and Balanced Bipartite Graphs -/

section BipartiteAndDoubleStar

/-- Monotonicity of double stars under graph containment: `S_{n₁, m₁} ⊑ S_{n₂, m₂}` whenever
`n₁ ≤ n₂` and `m₁ ≤ m₂`. -/
theorem doubleStar_isContained_mono {n₁ m₁ n₂ m₂ : ℕ} (hn : n₁ ≤ n₂) (hm : m₁ ≤ m₂) :
    doubleStar n₁ m₁ ⊑ doubleStar n₂ m₂ := by
  classical
  refine doubleStar_isContained_iff_exists_adj_degree_card_union.mpr
    ⟨.inl none, .inr none, by simp, ?_, ?_, ?_⟩
  · rw [degree_doubleStar_inl_none]; omega
  · rw [degree_doubleStar_inr_none]; omega
  · have huniv : ((doubleStar n₂ m₂).neighborFinset (.inl none) ∪
        (doubleStar n₂ m₂).neighborFinset (.inr none)) = Finset.univ := by
      ext x
      simp only [Finset.mem_union, mem_neighborFinset, Finset.mem_univ, iff_true]
      rcases x with (_ | i) | (_ | j) <;> simp
    rw [huniv, Finset.card_univ, Fintype.card_sum, Fintype.card_option, Fintype.card_option,
      Fintype.card_fin, Fintype.card_fin]
    omega

/-- A finite graph `G` is balanced bipartite on `2 * m` vertices if its vertex set admits a
bipartition `(s, t)` into two disjoint sets of size `m` each and `Fintype.card V = 2 * m`. -/
def IsBalancedBipartite {V : Type*} [Fintype V] (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ s t : Finset V, G.IsBipartiteWith (s : Set V) (t : Set V) ∧
    s.card = m ∧ t.card = m ∧ Fintype.card V = 2 * m

lemma isBalancedBipartite_def {V : Type*} [Fintype V] (G : SimpleGraph V) (m : ℕ) :
    IsBalancedBipartite G m =
      (∃ s t : Finset V, G.IsBipartiteWith (s : Set V) (t : Set V) ∧
        s.card = m ∧ t.card = m ∧ Fintype.card V = 2 * m) := by rfl

@[simp, grind =]
lemma isBalancedBipartite_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {m : ℕ} :
    IsBalancedBipartite G m ↔
      ∃ s t : Finset V, G.IsBipartiteWith (s : Set V) (t : Set V) ∧
        s.card = m ∧ t.card = m ∧ Fintype.card V = 2 * m := by exact Iff.rfl

theorem IsBalancedBipartite.card_eq {V : Type*} [Fintype V] {G : SimpleGraph V} {m : ℕ}
    (h : IsBalancedBipartite G m) : Fintype.card V = 2 * m := by
  rcases h with ⟨_, _, _, _, _, hc⟩; exact hc

theorem IsBalancedBipartite.isBipartite {V : Type*} [Fintype V] {G : SimpleGraph V} {m : ℕ}
    (h : IsBalancedBipartite G m) : G.IsBipartite := by
  rcases h with ⟨_, _, hbi, -⟩; exact hbi.isBipartite

/-- In a balanced bipartite graph, `s ∪ t = Finset.univ`. -/
theorem IsBalancedBipartite.exists_partition_univ {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {m : ℕ} (h : IsBalancedBipartite G m) :
    ∃ s t : Finset V, G.IsBipartiteWith (s : Set V) (t : Set V) ∧
      s.card = m ∧ t.card = m ∧ Disjoint s t ∧ s ∪ t = Finset.univ := by
  rcases h with ⟨s, t, hbi, hs, ht, hc⟩
  have hdisj : Disjoint s t := Finset.disjoint_coe.mp hbi.disjoint
  have huniv : s ∪ t = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [Finset.card_union_of_disjoint hdisj]; omega)
  exact ⟨s, t, hbi, hs, ht, hdisj, huniv⟩

/-- Transport `IsBalancedBipartite` along a graph isomorphism. -/
theorem Iso.isBalancedBipartite_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (m : ℕ) :
    IsBalancedBipartite G m ↔ IsBalancedBipartite H m := by
  classical
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  constructor
  · rintro ⟨s, t, hbi, hs, ht, hc⟩
    refine ⟨s.image e, t.image e, ?_, ?_, ?_, by omega⟩
    · refine ⟨?_, fun {x y} hxy ↦ ?_⟩
      · rw [Finset.coe_image, Finset.coe_image]
        exact Set.disjoint_image_iff e.injective |>.mpr hbi.disjoint
      · have hxy' : G.Adj (e.symm x) (e.symm y) := by
          simpa using e.symm.map_adj_iff.mpr hxy
        rcases hbi.mem_of_adj hxy' with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact Or.inl ⟨Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨_, hx, by simp⟩),
            Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨_, hy, by simp⟩)⟩
        · exact Or.inr ⟨Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨_, hx, by simp⟩),
            Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨_, hy, by simp⟩)⟩
    · rw [Finset.card_image_of_injective _ e.injective, hs]
    · rw [Finset.card_image_of_injective _ e.injective, ht]
  · rintro ⟨s, t, hbi, hs, ht, hc⟩
    refine ⟨s.image e.symm, t.image e.symm, ?_, ?_, ?_, by omega⟩
    · refine ⟨?_, fun {x y} hxy ↦ ?_⟩
      · rw [Finset.coe_image, Finset.coe_image]
        exact Set.disjoint_image_iff e.symm.injective |>.mpr hbi.disjoint
      · have hxy' : H.Adj (e x) (e y) := e.map_adj_iff.mpr hxy
        rcases hbi.mem_of_adj hxy' with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact Or.inl ⟨Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨_, hx, by simp⟩),
            Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨_, hy, by simp⟩)⟩
        · exact Or.inr ⟨Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨_, hx, by simp⟩),
            Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨_, hy, by simp⟩)⟩
    · rw [Finset.card_image_of_injective _ e.symm.injective, hs]
    · rw [Finset.card_image_of_injective _ e.symm.injective, ht]

/-- `completeBipartiteGraph (Fin m) (Fin m)` is balanced bipartite on `2 * m` vertices. -/
theorem isBalancedBipartite_completeBipartiteGraph (m : ℕ) :
    IsBalancedBipartite (completeBipartiteGraph (Fin m) (Fin m)) m := by
  classical
  refine ⟨Finset.univ.image Sum.inl, Finset.univ.image Sum.inr, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [Finset.coe_image, Finset.coe_image, Set.disjoint_left]
    rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; cases h
  · intro u v huv
    rcases u with a | a <;> rcases v with b | b
    · simp at huv
    · exact Or.inl ⟨Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩),
        Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩)⟩
    · exact Or.inr ⟨Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩),
        Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩)⟩
    · simp at huv
  · rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin]
  · rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_fin]
  · simp [Fintype.card_sum]; ring

/-- The empty graph `⊥ : SimpleGraph (Fin (2 * m))` is balanced bipartite on `2 * m` vertices. -/
theorem isBalancedBipartite_bot (m : ℕ) :
    IsBalancedBipartite (⊥ : SimpleGraph (Fin (2 * m))) m := by
  let embL : Fin m ↪ Fin (2 * m) := ⟨fun i ↦ ⟨i.1, by omega⟩, fun i j h ↦ by
    ext; exact congrArg (Fin.val : Fin (2 * m) → ℕ) h⟩
  let embR : Fin m ↪ Fin (2 * m) := ⟨fun i ↦ ⟨m + i.1, by omega⟩, fun i j h ↦ by
    ext; have := congrArg (Fin.val : Fin (2 * m) → ℕ) h; dsimp at this; omega⟩
  let s : Finset (Fin (2 * m)) := Finset.univ.map embL
  let t : Finset (Fin (2 * m)) := Finset.univ.map embR
  have hdisj : Disjoint s t := by
    rw [Finset.disjoint_left]
    intro x hxs hxt
    rcases Finset.mem_map.mp hxs with ⟨i, -, rfl⟩
    rcases Finset.mem_map.mp hxt with ⟨j, -, hj⟩
    have hval := congrArg (Fin.val : Fin (2 * m) → ℕ) hj
    have hi : (embL i).1 = i.1 := rfl
    have hj' : (embR j).1 = m + j.1 := rfl
    omega
  refine ⟨s, t, ⟨Finset.disjoint_coe.mpr hdisj, fun {v w} hvw ↦ by simp at hvw⟩, ?_, ?_, ?_⟩
  · rw [Finset.card_map, Finset.card_fin]
  · rw [Finset.card_map, Finset.card_fin]
  · simp

/-- The balanced double star `doubleStar n n` is balanced bipartite on `2 * (n + 1)` vertices. -/
theorem isBalancedBipartite_doubleStar (n : ℕ) :
    IsBalancedBipartite (doubleStar n n) (n + 1) := by
  classical
  let s : Finset (Option (Fin n) ⊕ Option (Fin n)) :=
    insert (.inl none) (Finset.univ.image fun j : Fin n ↦ .inr (some j))
  let t : Finset (Option (Fin n) ⊕ Option (Fin n)) :=
    insert (.inr none) (Finset.univ.image fun i : Fin n ↦ .inl (some i))
  have hdisj : Disjoint s t := by
    rw [Finset.disjoint_left]
    intro x hxs hxt
    rcases Finset.mem_insert.mp hxs with rfl | hxs'
    · rcases Finset.mem_insert.mp hxt with h | h
      · cases h
      · rcases Finset.mem_image.mp h with ⟨_, _, h'⟩; cases h'
    · rcases Finset.mem_image.mp hxs' with ⟨j, -, rfl⟩
      rcases Finset.mem_insert.mp hxt with h | h
      · cases h
      · rcases Finset.mem_image.mp h with ⟨_, _, h'⟩; cases h'
  have hs_card : s.card = n + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (fun _ _ h ↦ by
      exact Option.some.inj (Sum.inr.inj h)), Finset.card_fin]
    · simp
  have ht_card : t.card = n + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (fun _ _ h ↦ by
      exact Option.some.inj (Sum.inl.inj h)), Finset.card_fin]
    · simp
  have hInlNone : (Sum.inl none : Option (Fin n) ⊕ Option (Fin n)) ∈ (s : Set _) :=
    Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
  have hInrNone : (Sum.inr none : Option (Fin n) ⊕ Option (Fin n)) ∈ (t : Set _) :=
    Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
  have hInrSome : ∀ j : Fin n, (Sum.inr (some j) : Option (Fin n) ⊕ Option (Fin n)) ∈ (s : Set _) :=
    fun j ↦ Finset.mem_coe.mpr (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))
  have hInlSome : ∀ i : Fin n, (Sum.inl (some i) : Option (Fin n) ⊕ Option (Fin n)) ∈ (t : Set _) :=
    fun i ↦ Finset.mem_coe.mpr (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  refine ⟨s, t, ⟨Finset.disjoint_coe.mpr hdisj, fun {u v} huv ↦ ?_⟩, hs_card, ht_card, ?_⟩
  · rcases u with (_ | i) | (_ | j) <;> rcases v with (_ | i') | (_ | j') <;> simp at huv
    · exact Or.inl ⟨hInlNone, hInlSome i'⟩
    · exact Or.inl ⟨hInlNone, hInrNone⟩
    · exact Or.inr ⟨hInlSome i, hInlNone⟩
    · exact Or.inr ⟨hInrNone, hInlNone⟩
    · exact Or.inr ⟨hInrNone, hInrSome j'⟩
    · exact Or.inl ⟨hInrSome j, hInrNone⟩
  · simp [Fintype.card_sum, Fintype.card_option]; omega

end BipartiteAndDoubleStar

/-! ### 3. Degree-Partition Sets and Cross-Edge Counting -/

section DegreePartition

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ)

/-- Vertices of large degree in `G`: `L(G) = {v | 2n + 1 ≤ d(v)}`. -/
def largeDegSet : Finset V := Finset.univ.filter fun v ↦ 2 * n + 1 ≤ G.degree v

/-- Vertices of medium degree in `G`: `M(G) = {v | n + 1 ≤ d(v) ≤ 2n}`. -/
def medDegSet : Finset V := Finset.univ.filter fun v ↦ n + 1 ≤ G.degree v ∧ G.degree v ≤ 2 * n

/-- Vertices of small degree in `G`: `S(G) = {v | d(v) ≤ n}`. -/
def smallDegSet : Finset V := Finset.univ.filter fun v ↦ G.degree v ≤ n

lemma largeDegSet_def :
    largeDegSet G n = Finset.univ.filter fun v ↦ 2 * n + 1 ≤ G.degree v := by rfl

lemma medDegSet_def :
    medDegSet G n = Finset.univ.filter fun v ↦ n + 1 ≤ G.degree v ∧ G.degree v ≤ 2 * n := by rfl

lemma smallDegSet_def :
    smallDegSet G n = Finset.univ.filter fun v ↦ G.degree v ≤ n := by rfl

@[simp, grind =]
lemma mem_largeDegSet {v : V} : v ∈ largeDegSet G n ↔ 2 * n + 1 ≤ G.degree v := by
  simp [largeDegSet_def]

@[simp, grind =]
lemma mem_medDegSet {v : V} : v ∈ medDegSet G n ↔ n + 1 ≤ G.degree v ∧ G.degree v ≤ 2 * n := by
  simp [medDegSet_def]

@[simp, grind =]
lemma mem_smallDegSet {v : V} : v ∈ smallDegSet G n ↔ G.degree v ≤ n := by
  simp [smallDegSet_def]

theorem disjoint_largeDegSet_smallDegSet : Disjoint (largeDegSet G n) (smallDegSet G n) := by
  rw [Finset.disjoint_left]
  intro v hvL hvS
  rw [mem_largeDegSet] at hvL
  rw [mem_smallDegSet] at hvS
  omega

theorem disjoint_largeDegSet_medDegSet : Disjoint (largeDegSet G n) (medDegSet G n) := by
  rw [Finset.disjoint_left]
  intro v hvL hvM
  rw [mem_largeDegSet] at hvL
  rw [mem_medDegSet] at hvM
  omega

theorem disjoint_medDegSet_smallDegSet : Disjoint (medDegSet G n) (smallDegSet G n) := by
  rw [Finset.disjoint_left]
  intro v hvM hvS
  rw [mem_medDegSet] at hvM
  rw [mem_smallDegSet] at hvS
  omega

/-- The directed cross-edge count `e(A, B) = ∑ u ∈ A, |N(u) ∩ B|`. -/
def crossEdgeCount [DecidableEq V] (A B : Finset V) : ℕ :=
  ∑ u ∈ A, (G.neighborFinset u ∩ B).card

lemma crossEdgeCount_def [DecidableEq V] (A B : Finset V) :
    crossEdgeCount G A B = ∑ u ∈ A, (G.neighborFinset u ∩ B).card := by rfl

/-- Symmetry of `crossEdgeCount G A B` (`e(A, B) = e(B, A)`). -/
theorem crossEdgeCount_comm [DecidableEq V] (A B : Finset V) :
    crossEdgeCount G A B = crossEdgeCount G B A := by
  simp_rw [crossEdgeCount_def, Finset.card_eq_sum_ones]
  have h1 : ∀ u ∈ A, ∑ _ ∈ G.neighborFinset u ∩ B, (1 : ℕ) =
      ∑ v ∈ B, if G.Adj u v then 1 else 0 := fun u _ ↦ by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    congr 1; ext v; simp [Finset.mem_inter, mem_neighborFinset, and_comm]
  have h2 : ∀ v ∈ B, ∑ _ ∈ G.neighborFinset v ∩ A, (1 : ℕ) =
      ∑ u ∈ A, if G.Adj u v then 1 else 0 := fun v _ ↦ by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    congr 1; ext u; simp [Finset.mem_inter, mem_neighborFinset, adj_comm, and_comm]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl h2]

/-- Upper bound `e(A, B) ≤ ∑ v ∈ B, G.degree v`. -/
theorem crossEdgeCount_le_sum_degree_right [DecidableEq V] (A B : Finset V) :
    crossEdgeCount G A B ≤ ∑ v ∈ B, G.degree v := by
  rw [crossEdgeCount_comm, crossEdgeCount_def]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  rw [← card_neighborFinset_eq_degree]
  exact Finset.card_le_card Finset.inter_subset_left

end DegreePartition

/-! ### 4. Total-Degree Identity and `ℕ∞` / `ℝ` Bridges -/

section Bridges

/-- Every vertex in a `κ`-edge coloring of `K_V` has monochromatic degrees summing to `|V| - 1`. -/
theorem topEdgeLabeling_sum_degree {V κ : Type*} [Fintype V] [Fintype κ] [DecidableEq V]
    [DecidableEq κ] (C : TopEdgeLabeling V κ) (v : V) :
    ∑ c : κ, (C.labelGraph c).degree v = Fintype.card V - 1 := by
  classical
  have hpart : (Finset.univ.biUnion fun c : κ ↦ (C.labelGraph c).neighborFinset v) =
      Finset.univ.erase v := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_neighborFinset,
      TopEdgeLabeling.labelGraph_adj, Finset.mem_erase, and_true]
    exact ⟨fun ⟨_, hne, _⟩ ↦ hne.symm, fun hne ↦ ⟨C.get v w hne.symm, hne.symm, rfl⟩⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset κ))
      (fun c ↦ (C.labelGraph c).neighborFinset v) := fun c₁ _ c₂ _ hne ↦
    Finset.disjoint_left.mpr fun w hw1 hw2 ↦ by
      obtain ⟨_, hc1⟩ := (TopEdgeLabeling.labelGraph_adj v w).mp
        ((mem_neighborFinset (C.labelGraph c₁) v w).mp hw1)
      obtain ⟨_, hc2⟩ := (TopEdgeLabeling.labelGraph_adj v w).mp
        ((mem_neighborFinset (C.labelGraph c₂) v w).mp hw2)
      exact hne (hc1.symm.trans hc2)
  have hcard := congrArg Finset.card hpart
  rw [Finset.card_biUnion hdisj, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ] at hcard
  calc
    ∑ c : κ, (C.labelGraph c).degree v = ∑ c : κ, ((C.labelGraph c).neighborFinset v).card :=
      Finset.sum_congr rfl fun c _ ↦ (card_neighborFinset_eq_degree _ _).symm
    _ = Fintype.card V - 1 := hcard

/-- Multicolor bipartite Ramsey number `R_r^{bip}(H)` in `ℕ∞`, defined as the least `N ≥ 1`
for which `K_{N, N}` is edge-Ramsey for `H`. -/
noncomputable def bipartiteRamseyNumber {κ : Type*} {W : κ → Type*}
    (H : ∀ i, SimpleGraph (W i)) : ℕ∞ :=
  sInf {x : ℕ∞ | ∃ N : ℕ,
    (1 ≤ N ∧ (completeBipartiteGraph (Fin N) (Fin N)).IsEdgeRamsey H) ∧ (N : ℕ∞) = x}

lemma bipartiteRamseyNumber_def {κ : Type*} {W : κ → Type*} (H : ∀ i, SimpleGraph (W i)) :
    bipartiteRamseyNumber H =
      sInf {x : ℕ∞ | ∃ N : ℕ,
        (1 ≤ N ∧ (completeBipartiteGraph (Fin N) (Fin N)).IsEdgeRamsey H) ∧ (N : ℕ∞) = x} := by
  rfl

theorem one_le_bipartiteRamseyNumber {κ : Type*} {W : κ → Type*}
    (H : ∀ i, SimpleGraph (W i)) : 1 ≤ bipartiteRamseyNumber H := by
  rw [bipartiteRamseyNumber_def]
  refine le_sInf ?_
  rintro _ ⟨N, ⟨hN, _⟩, rfl⟩
  exact_mod_cast hN

private lemma completeBipartiteGraph_isContained_of_le {M N : ℕ} (hMN : M ≤ N) :
    completeBipartiteGraph (Fin M) (Fin M) ⊑ completeBipartiteGraph (Fin N) (Fin N) :=
  ⟨{ toHom :=
       { toFun := Sum.map (Fin.castLE hMN) (Fin.castLE hMN)
         map_rel' := fun {u v} h ↦ by
           rcases u with a | a <;> rcases v with b | b <;> simp at h ⊢ }
     injective' := fun x y h ↦ by
       rcases x with a | a <;> rcases y with b | b <;> simp_all [Fin.ext_iff] }⟩

theorem bipartiteRamseyNumber_le_coe_iff {κ : Type*} {W : κ → Type*}
    {H : ∀ i, SimpleGraph (W i)} {N : ℕ} (hN : 1 ≤ N) :
    bipartiteRamseyNumber H ≤ (N : ℕ∞) ↔
      (completeBipartiteGraph (Fin N) (Fin N)).IsEdgeRamsey H := by
  constructor
  · intro hle
    let T : Set ℕ :=
      {M : ℕ | 1 ≤ M ∧ (completeBipartiteGraph (Fin M) (Fin M)).IsEdgeRamsey H}
    have hTne : T.Nonempty := by
      by_contra hTe
      have hSe : {x : ℕ∞ | ∃ M : ℕ,
          (1 ≤ M ∧ (completeBipartiteGraph (Fin M) (Fin M)).IsEdgeRamsey H) ∧
            (M : ℕ∞) = x} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨M, hM, _⟩; exact hTe ⟨M, hM⟩
      rw [bipartiteRamseyNumber_def, hSe, sInf_empty] at hle
      exact absurd hle (not_le_of_gt (WithTop.coe_lt_top N))
    set M : ℕ := sInf T
    have hMmem : M ∈ T := Nat.sInf_mem hTne
    have hMeq : bipartiteRamseyNumber H = (M : ℕ∞) := by
      apply le_antisymm
      · rw [bipartiteRamseyNumber_def]
        exact sInf_le ⟨M, hMmem, rfl⟩
      · rw [bipartiteRamseyNumber_def]
        refine le_sInf ?_
        rintro _ ⟨K, hK, rfl⟩
        exact_mod_cast Nat.sInf_le hK
    rw [hMeq] at hle
    have hMN : M ≤ N := by exact_mod_cast hle
    obtain ⟨g⟩ := completeBipartiteGraph_isContained_of_le hMN
    rw [isEdgeRamsey_iff]
    intro C
    obtain ⟨c, hc⟩ := isEdgeRamsey_iff.mp hMmem.2 (C.pullback g.toHom)
    exact ⟨c, hc.trans (Copy.isContained_labelGraph_pullback g C c)⟩
  · intro hR
    rw [bipartiteRamseyNumber_def]
    exact sInf_le ⟨N, ⟨hN, hR⟩, rfl⟩

theorem coe_lt_bipartiteRamseyNumber_iff {κ : Type*} {W : κ → Type*}
    {H : ∀ i, SimpleGraph (W i)} {N : ℕ} (hN : 1 ≤ N) :
    (N : ℕ∞) < bipartiteRamseyNumber H ↔
      ¬ (completeBipartiteGraph (Fin N) (Fin N)).IsEdgeRamsey H := by
  rw [← not_le, bipartiteRamseyNumber_le_coe_iff hN]

theorem bipartiteRamseyNumber_mono_target {κ : Type*} {W₁ W₂ : κ → Type*}
    {H₁ : ∀ i, SimpleGraph (W₁ i)} {H₂ : ∀ i, SimpleGraph (W₂ i)}
    (h : ∀ i, H₁ i ⊑ H₂ i) :
    bipartiteRamseyNumber H₁ ≤ bipartiteRamseyNumber H₂ := by
  rw [bipartiteRamseyNumber_def, bipartiteRamseyNumber_def]
  refine le_sInf ?_
  rintro _ ⟨N, ⟨hN, hR⟩, rfl⟩
  refine sInf_le ⟨N, ⟨hN, ?_⟩, rfl⟩
  rw [isEdgeRamsey_iff] at hR ⊢
  intro C
  obtain ⟨c, hc⟩ := hR C
  exact ⟨c, (h c).trans hc⟩

/-- Characterization of `bipartiteRamseyNumber H ≤ ⌊B⌋₊` in `ℕ∞` for `1 ≤ B`. -/
theorem bipartiteRamseyNumber_le_natFloor_iff {κ : Type*} {W : κ → Type*}
    {H : ∀ i, SimpleGraph (W i)} {B : ℝ} (hB : 1 ≤ B) :
    bipartiteRamseyNumber H ≤ (Nat.floor B : ℕ∞) ↔
      ∃ N : ℕ, 1 ≤ N ∧ bipartiteRamseyNumber H = (N : ℕ∞) ∧ (N : ℝ) ≤ B := by
  constructor
  · intro hle
    have hne : bipartiteRamseyNumber H ≠ ⊤ :=
      (lt_of_le_of_lt hle (WithTop.coe_lt_top (Nat.floor B))).ne_top
    set N : ℕ := (bipartiteRamseyNumber H).toNat
    have hN : (N : ℕ∞) = bipartiteRamseyNumber H := ENat.natCast_toNat hne
    have h1 : (1 : ℕ∞) ≤ (N : ℕ∞) := by rw [hN]; exact one_le_bipartiteRamseyNumber H
    have h1' : 1 ≤ N := by exact_mod_cast h1
    have hNle_coe : (N : ℕ∞) ≤ (Nat.floor B : ℕ∞) := by rw [hN]; exact hle
    have hNle : N ≤ Nat.floor B := by exact_mod_cast hNle_coe
    refine ⟨N, h1', hN.symm, (Nat.le_floor_iff (by linarith)).mp hNle⟩
  · rintro ⟨N, _, hN, hNB⟩
    rw [hN]
    exact_mod_cast Nat.le_floor hNB

/-- Exact characterization of `⌈L⌉₊ ≤ bipartiteRamseyNumber H` in `ℕ∞` for all `L : ℝ`. -/
theorem natCeil_le_bipartiteRamseyNumber_iff {κ : Type*} {W : κ → Type*}
    {H : ∀ i, SimpleGraph (W i)} {L : ℝ} :
    (Nat.ceil L : ℕ∞) ≤ bipartiteRamseyNumber H ↔
      ∀ N : ℕ, 1 ≤ N → (completeBipartiteGraph (Fin N) (Fin N)).IsEdgeRamsey H → L ≤ (N : ℝ) := by
  by_cases hL : L ≤ 0
  · have hceil : Nat.ceil L = 0 := Nat.ceil_eq_zero.mpr hL
    rw [hceil, Nat.cast_zero]
    exact ⟨fun _ N hN _ ↦ by linarith [show (1 : ℝ) ≤ N by exact_mod_cast hN],
      fun _ ↦ bot_le⟩
  · push Not at hL
    constructor
    · intro hle N hN hR
      have hRN : bipartiteRamseyNumber H ≤ (N : ℕ∞) := (bipartiteRamseyNumber_le_coe_iff hN).mpr hR
      have hceil_le : Nat.ceil L ≤ N := by exact_mod_cast hle.trans hRN
      exact Nat.ceil_le.mp hceil_le
    · intro hforall
      rw [bipartiteRamseyNumber_def]
      refine le_sInf ?_
      rintro _ ⟨N, ⟨hN, hR⟩, rfl⟩
      exact_mod_cast Nat.ceil_le.mpr (hforall N hN hR)

/-- Lower bound bridge for bipartite Ramsey numbers from an `H`-free coloring of `K_{N, N}`. -/
theorem succ_le_bipartiteRamseyNumber_of_not_isEdgeRamsey {κ : Type*} {W : κ → Type*}
    {H : ∀ i, SimpleGraph (W i)} {N : ℕ} (hN : 1 ≤ N)
    (hfree : ¬ (completeBipartiteGraph (Fin N) (Fin N)).IsEdgeRamsey H) :
    ((N + 1 : ℕ) : ℕ∞) ≤ bipartiteRamseyNumber H := by
  have hlt : (N : ℕ∞) < bipartiteRamseyNumber H :=
    (coe_lt_bipartiteRamseyNumber_iff hN).mpr hfree
  exact Order.add_one_le_of_lt hlt

/-- Lower bound bridge in `ℕ∞` when `N = 0` or `1 ≤ N` (`N` edges avoided). -/
theorem one_add_le_bipartiteRamseyNumber_of_not_isEdgeRamsey {κ : Type*} {W : κ → Type*}
    {H : ∀ i, SimpleGraph (W i)} {N : ℕ}
    (hfree : 1 ≤ N → ¬ (completeBipartiteGraph (Fin N) (Fin N)).IsEdgeRamsey H) :
    ((N + 1 : ℕ) : ℕ∞) ≤ bipartiteRamseyNumber H := by
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · exact one_le_bipartiteRamseyNumber H
  · exact succ_le_bipartiteRamseyNumber_of_not_isEdgeRamsey hpos (hfree hpos)

end Bridges

/-! ### 5. Paper Open Problems (`Prop` Predicates) -/

section OpenProblems

/-- Gyárfás's open problem (`Problem 1.1`, `main.tex:212`): for all `r ≥ 3` and `n : ℕ`,
`R_r(\mathcal{S}_{2n+2}) ≤ (r - 1)(2n + 2)`. -/
def GyarfasDoubleStarProblem : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∀ n : ℕ, doubleStarFamilyEdgeRamseyNumber r (2 * n + 2) ≤ (r - 1) * (2 * n + 2)

/-- Open problem (`main.tex:278`): whether for all `r ≥ 3` there exists `ε > 0` such that
`R_r(S_{n,n}) > (r - 1 + ε) · 2n` for all `n ≥ 1`. -/
def BalancedDoubleStarGapProblem : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∃ ε : ℝ, 0 < ε ∧
    ∀ n : ℕ, 1 ≤ n →
      (r - 1 + ε) * (2 * (n : ℝ)) < (edgeRamseyNumber (fun _ : Fin r ↦ doubleStar n n) : ℝ)

/-- Open problem (`main.tex:460`): whether for all `r ≥ 3` there exists `0 < ε < r - 1 / 2`
such that in every `r`-coloring of `K_{⌈(r - 1/2 - ε)(2n+2)⌉}`, either there is a monochromatic
`S_{n,n}` or every vertex has degree at least `n + 1` in every color. -/
def BalancedDoubleStarMinDegProblem : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∃ ε : ℝ, 0 < ε ∧ ε < (r : ℝ) - 1 / 2 ∧
    ∀ n : ℕ, 1 ≤ n →
      let N : ℕ := Nat.ceil ((r - 1 / 2 - ε) * (2 * (n : ℝ) + 2))
      ∀ C : TopEdgeLabeling (Fin N) (Fin r),
        (∃ c : Fin r, doubleStar n n ⊑ C.labelGraph c) ∨
          (∀ (c : Fin r) (v : Fin N), n + 1 ≤ (C.labelGraph c).degree v)

end OpenProblems

end Papers.arxiv_2403_05677
