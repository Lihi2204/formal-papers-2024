module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasong Liu, Huazhong Lü, "The
   vertex-pancyclicity of the simplified shuffle-cube and the vertex-bipancyclicity of the
   balanced shuffle-cube", arXiv:2409.14015 (v1), https://arxiv.org/abs/2409.14015. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.VertexBipancyclicity
public import Papers.arxiv_2409_14015.Defs
public import Papers.arxiv_2409_14015.BaseGraphs
import Papers.arxiv_2409_14015.SSQSix

/-!
# Hamiltonian Connectedness and Vertex-Pancyclicity of the Simplified Shuffle-Cube $SSQ_n$

This module establishes Hamiltonian connectedness, 16-cycle edge embedding across all 8 subcubes,
and vertex-pancyclicity of the $n$-dimensional simplified shuffle-cube $SSQ_n$ for all $n \ge 6$
with $n \equiv 2 \pmod{4}$, following Sections 2 and 3 of Yasong Liu and Huazhong Lü,
*The vertex-pancyclicity of the simplified shuffle-cube and the vertex-bipancyclicity of the
balanced shuffle-cube* (`arXiv:2409.14015v1`, 2024), proved under standard Lean axioms.

## Main declarations

* Vertex-pancyclicity predicate: `IsVertexPancyclic`, `isVertexPancyclic_def`,
  `isVertexPancyclic_iff`.
* Subcube edge finset: `ssqSubcubeEdgeFinset`, `ssqSubcubeEdgeFinset_def`,
  `mem_ssqSubcubeEdgeFinset`, `mem_ssqSubcubeEdgeFinset_iff_mem_subcubeSet`.
* Hamiltonian connectedness: `simplifiedShuffleCube_six_isHamiltonianConnected`,
  `simplifiedShuffleCube_isHamiltonianConnected`.
* Base and general 16-cycle and vertex-pancyclicity results:
  `simplifiedShuffleCube_six_isVertexPancyclic`,
  `simplifiedShuffleCube_exists_sixteen_cycle_of_adj`,
  `simplifiedShuffleCube_isVertexPancyclic`.

## Source correspondence

* Section 1 & Section 2, Lemma 2:
  `simplifiedShuffleCube_six_isHamiltonianConnected`,
  `simplifiedShuffleCube_isHamiltonianConnected`.
* Section 3, Lemma 4:
  `ssqSubcubeEdgeFinset`, `simplifiedShuffleCube_exists_sixteen_cycle_of_adj`.
* Section 3, Lemma 5:
  `IsVertexPancyclic`, `simplifiedShuffleCube_six_isVertexPancyclic`.
* Section 3, Theorem 6:
  `simplifiedShuffleCube_isVertexPancyclic`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_14015

open SimpleGraph Finset

/-! ### Vertex-pancyclicity predicate -/

section VertexPancyclicDef

/-- A simple graph `G` on a finite vertex type `V` is *vertex-pancyclic* if every vertex `u : V`
lies on a simple cycle of length `ℓ` for every integer `ℓ` with `3 ≤ ℓ ≤ Fintype.card V`. -/
@[expose] def IsVertexPancyclic {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ (u : V) (ℓ : ℕ), 3 ≤ ℓ → ℓ ≤ Fintype.card V → ∃ c : G.Walk u u, c.IsCycle ∧ c.length = ℓ

/-- Definitional expansion of `IsVertexPancyclic`. -/
theorem isVertexPancyclic_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsVertexPancyclic G =
      (∀ (u : V) (ℓ : ℕ), 3 ≤ ℓ → ℓ ≤ Fintype.card V →
        ∃ c : G.Walk u u, c.IsCycle ∧ c.length = ℓ) := rfl

/-- Logical characterization of `IsVertexPancyclic`. -/
@[simp, grind =]
theorem isVertexPancyclic_iff {V : Type*} [Fintype V] {G : SimpleGraph V} :
    IsVertexPancyclic G ↔
      ∀ (u : V) (ℓ : ℕ), 3 ≤ ℓ → ℓ ≤ Fintype.card V →
        ∃ c : G.Walk u u, c.IsCycle ∧ c.length = ℓ := Iff.rfl

private theorem isVertexPancyclic_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (hG : IsVertexPancyclic G) :
    IsVertexPancyclic H := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  intro w ℓ h3 hℓ
  obtain ⟨c, hc, hlen⟩ := hG (e.symm w) ℓ h3 (hcard ▸ hℓ)
  refine ⟨(c.map e.toHom).copy (e.apply_symm_apply w) (e.apply_symm_apply w), ?_, ?_⟩
  · simpa using hc.map e.injective
  · simpa using hlen

private theorem iso_isVertexPancyclic_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsVertexPancyclic G ↔ IsVertexPancyclic H :=
  ⟨isVertexPancyclic_of_iso e, isVertexPancyclic_of_iso e.symm⟩

private theorem isVertexTransitive_isVertexPancyclic_iff_at {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hvt : G.IsVertexTransitive) (u₀ : V) :
    IsVertexPancyclic G ↔
      ∀ ℓ : ℕ, 3 ≤ ℓ → ℓ ≤ Fintype.card V → ∃ c : G.Walk u₀ u₀, c.IsCycle ∧ c.length = ℓ := by
  refine ⟨fun h ↦ h u₀, fun h u ℓ h3 hℓ ↦ ?_⟩
  obtain ⟨φ, rfl⟩ := (isVertexTransitive_iff.mp hvt) u₀ u
  obtain ⟨c, hc, hlen⟩ := h ℓ h3 hℓ
  exact ⟨c.map φ.toHom, hc.map φ.injective, by simpa using hlen⟩

end VertexPancyclicDef

/-! ### Subcube edge finset -/

section SubcubeEdges

/-- The finset of edges of `simplifiedShuffleCube n hn` whose endpoints both lie in the
$(n - 4)$-dimensional subcube `ssqSubcubeSet n _ p`. -/
def ssqSubcubeEdgeFinset (n : ℕ) (hn : n % 4 = 2) (hn6 : 6 ≤ n) (p : SSQBlock) :
    Finset (Sym2 (SSQVertex n)) :=
  (simplifiedShuffleCube n hn).edgeFinset.filter fun e ↦
    ∀ x ∈ e, prefixBits 4 (by omega) x.1 = p.1

/-- Definitional expansion of `ssqSubcubeEdgeFinset`. -/
theorem ssqSubcubeEdgeFinset_def (n : ℕ) (hn : n % 4 = 2) (hn6 : 6 ≤ n) (p : SSQBlock) :
    ssqSubcubeEdgeFinset n hn hn6 p =
      (simplifiedShuffleCube n hn).edgeFinset.filter fun e ↦
        ∀ x ∈ e, prefixBits 4 (by omega) x.1 = p.1 := by rfl

/-- Membership characterization for `ssqSubcubeEdgeFinset` in `simp`-normal form. -/
@[simp]
theorem mem_ssqSubcubeEdgeFinset {n : ℕ} (hn : n % 4 = 2) (hn6 : 6 ≤ n) (p : SSQBlock)
    {e : Sym2 (SSQVertex n)} :
    e ∈ ssqSubcubeEdgeFinset n hn hn6 p ↔
      e ∈ (simplifiedShuffleCube n hn).edgeSet ∧
        ∀ x ∈ e, prefixBits 4 (by omega) x.1 = p.1 := by
  simp [ssqSubcubeEdgeFinset]

/-- Membership characterization for `ssqSubcubeEdgeFinset` in terms of `ssqSubcubeSet`. -/
theorem mem_ssqSubcubeEdgeFinset_iff_mem_subcubeSet {n : ℕ} (hn : n % 4 = 2) (hn6 : 6 ≤ n)
    (p : SSQBlock) {e : Sym2 (SSQVertex n)} :
    e ∈ ssqSubcubeEdgeFinset n hn hn6 p ↔
      e ∈ (simplifiedShuffleCube n hn).edgeSet ∧ ∀ x ∈ e, x ∈ ssqSubcubeSet n (by omega) p := by
  simp [ssqSubcubeEdgeFinset]

end SubcubeEdges

/-! ### Private inductive and cycle-stitching helpers -/

section Helpers

private lemma nat_mod_four_eq_two_six_rec {P : ∀ n : ℕ, n % 4 = 2 → 6 ≤ n → Prop}
    (h6 : P 6 (by decide) (by decide))
    (hstep : ∀ m (hm : m % 4 = 2) (hm6 : 6 ≤ m),
      P m hm hm6 → P (m + 4) (by omega) (by omega)) :
    ∀ n (hn : n % 4 = 2) (hn6 : 6 ≤ n), P n hn hn6 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn hn6
    by_cases h6n : n = 6
    · subst h6n; exact h6
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      exact hstep m (by omega) (by omega) (ih m (by omega) (by omega) (by omega))

private lemma thirty_two_le_card_ssqVertex {m : ℕ} (hm : m % 4 = 2) (hm6 : 6 ≤ m) :
    32 ≤ Fintype.card (SSQVertex m) := by
  rw [card_ssqVertex hm]
  have hpow : 5 ≤ (3 * m + 2) / 4 := by omega
  have hle : 2 ^ 5 ≤ 2 ^ ((3 * m + 2) / 4) := Nat.pow_le_pow_right (by decide) hpow
  omega

private lemma exists_fin_equiv_ssqBaseGraph_at (p₀ : SSQBlock) :
    ∃ g : Fin 8 ≃ SSQBlock,
      g 0 = p₀ ∧ ∀ i : Fin 8, ssqBaseGraph.Adj (g i) (g (finCyclicSucc i)) := by
  have hpos : 0 < (ssqBaseGraph.neighborFinset p₀).card := by
    rw [card_neighborFinset_eq_degree, degree_ssqBaseGraph]
    decide
  obtain ⟨q₀, hq₀⟩ := Finset.card_pos.mp hpos
  rw [mem_neighborFinset] at hq₀
  obtain ⟨g, hg0, _, hg⟩ := exists_fin_equiv_ssqBaseGraph_of_adj hq₀
  exact ⟨g, hg0, hg⟩

private lemma fin8_ite_even_finCyclicSucc {α : Type*} (u v : α) (i : Fin 8) :
    (if Even i.val then v else u) = (if Even (finCyclicSucc i).val then u else v) := by
  fin_cases i <;> simp [Nat.even_iff]

private lemma fin8_finCyclicSucc_two_ne (i : Fin 8) :
    finCyclicSucc (finCyclicSucc i) ≠ i := by
  fin_cases i <;> decide

private lemma boxProd_sixteen_cycle_of_alternating {m : ℕ} (hm : m % 4 = 2)
    (g : Fin 8 ≃ SSQBlock) (hg : ∀ i : Fin 8, ssqBaseGraph.Adj (g i) (g (finCyclicSucc i)))
    {x y : SSQVertex m} (hxy : (simplifiedShuffleCube m hm).Adj x y) :
    let a : Fin 8 → SSQVertex m := fun i ↦ if Even i.val then x else y
    let b : Fin 8 → SSQVertex m := fun i ↦ if Even i.val then y else x
    let fEdge : Fin 8 → Sym2 (SSQBlock × SSQVertex m) :=
      fun i ↦ s((g i, a i), (g i, b i))
    let bEdge : Fin 8 → Sym2 (SSQBlock × SSQVertex m) :=
      fun i ↦ s((g i, b i), (g (finCyclicSucc i), b i))
    ∃ c₀ : (ssqBaseGraph □ simplifiedShuffleCube m hm).Walk (g 0, x) (g 0, x),
      c₀.IsCycle ∧
      c₀.length = 16 ∧
      (g 0, y) ∈ c₀.support ∧
      c₀.edges.toFinset = (univ.image fEdge) ∪ (univ.image bEdge) := by
  intro a b fEdge bEdge
  have hab : ∀ i : Fin 8, b i = a (finCyclicSucc i) := fun i ↦
    fin8_ite_even_finCyclicSucc x y i
  let P : ∀ i : Fin 8, (simplifiedShuffleCube m hm).Walk (a i) (b i) := fun i ↦
    if h : Even i.val then
      (Walk.cons hxy .nil).copy (by simp [a, h]) (by simp [b, h])
    else
      (Walk.cons hxy.symm .nil).copy (by simp [a, h]) (by simp [b, h])
  have hP : ∀ i : Fin 8, (P i).IsPath := fun i ↦ by
    by_cases h : Even i.val
    · simp [P, h, hxy.ne]
    · simp [P, h, hxy.ne.symm]
  have hlen : ∀ i : Fin 8, (P i).length = 1 := fun i ↦ by
    by_cases h : Even i.val <;> simp [P, h]
  have hP_edge : ∀ i : Fin 8, s(a i, b i) ∈ (P i).edges := fun i ↦ by
    by_cases h : Even i.val <;> simp [P, a, b, h]
  have ha0 : a 0 = x := by simp [a]
  have hb0 : b 0 = y := by simp [b]
  obtain ⟨c₀', hc₀'_cyc, hc₀'_len, hc₀'_supp, hc₀'_edge, hc₀'_br⟩ :=
    boxProd_cycle_of_paths g (by decide) hg a b hab P hP (fun i ↦ by rw [hlen i])
  let c₀ : (ssqBaseGraph □ simplifiedShuffleCube m hm).Walk (g 0, x) (g 0, x) :=
    c₀'.copy (by rw [ha0]) (by rw [ha0])
  have hc₀_cyc : c₀.IsCycle := (Walk.isCycle_copy c₀' _).mpr hc₀'_cyc
  have hc₀_len : c₀.length = 16 := by
    rw [Walk.length_copy, hc₀'_len]
    simp [hlen]
  have hy_supp : (g 0, y) ∈ c₀.support := by
    rw [Walk.support_copy, ← hb0]
    exact hc₀'_supp 0 (P 0).end_mem_support
  have hf_inj : Function.Injective fEdge := by
    intro i j hij
    dsimp only [fEdge] at hij
    rw [Sym2.eq_iff] at hij
    rcases hij with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact g.injective (congrArg Prod.fst h1)
  have hb_inj : Function.Injective bEdge := by
    intro i j hij
    dsimp only [bEdge] at hij
    rw [Sym2.eq_iff] at hij
    rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact g.injective (congrArg Prod.fst h1)
    · have h1' : i = finCyclicSucc j := g.injective (congrArg Prod.fst h1)
      have h2' : finCyclicSucc i = j := g.injective (congrArg Prod.fst h2)
      exfalso
      apply fin8_finCyclicSucc_two_ne j
      rw [← h1', h2']
  have hdisj : Disjoint (univ.image fEdge) (univ.image bEdge) := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rw [mem_image] at he₁ he₂
    obtain ⟨i, _, rfl⟩ := he₁
    obtain ⟨j, _, hjeq⟩ := he₂
    dsimp only [fEdge, bEdge] at hjeq
    rw [Sym2.eq_iff] at hjeq
    rcases hjeq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hi1 : g j = g i := congrArg Prod.fst h1
      have hi2 : g (finCyclicSucc j) = g i := congrArg Prod.fst h2
      exact finCyclicSucc_ne_self (by decide) j (g.injective (hi2.trans hi1.symm))
    · have hi1 : g j = g i := congrArg Prod.fst h1
      have hi2 : g (finCyclicSucc j) = g i := congrArg Prod.fst h2
      exact finCyclicSucc_ne_self (by decide) j (g.injective (hi2.trans hi1.symm))
  have hsub : (univ.image fEdge) ∪ (univ.image bEdge) ⊆ c₀.edges.toFinset := by
    intro e he
    rw [List.mem_toFinset, Walk.edges_copy]
    rcases mem_union.mp he with he₁ | he₂
    · rw [mem_image] at he₁
      obtain ⟨i, _, rfl⟩ := he₁
      exact hc₀'_edge i (hP_edge i)
    · rw [mem_image] at he₂
      obtain ⟨i, _, rfl⟩ := he₂
      exact hc₀'_br i
  have hcard_union : ((univ.image fEdge) ∪ (univ.image bEdge)).card = 16 := by
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ hf_inj,
      card_image_of_injective _ hb_inj, card_fin]
  have hcard_edges : c₀.edges.toFinset.card ≤ ((univ.image fEdge) ∪ (univ.image bEdge)).card := by
    rw [hcard_union]
    exact (List.toFinset_card_le c₀.edges).trans (by rw [Walk.length_edges, hc₀_len])
  have hedges_eq : c₀.edges.toFinset = (univ.image fEdge) ∪ (univ.image bEdge) :=
    (Finset.eq_of_subset_of_card_le hsub hcard_edges).symm
  exact ⟨c₀, hc₀_cyc, hc₀_len, hy_supp, hedges_eq⟩

private lemma transport_sixteen_cycle_from_boxProd {m : ℕ} (hm : m % 4 = 2)
    {u v : SSQVertex (m + 4)}
    (g : Fin 8 ≃ SSQBlock) (a b : Fin 8 → SSQVertex m)
    (c' : (ssqBaseGraph □ simplifiedShuffleCube m hm).Walk
      (simplifiedShuffleCubeAddFourIso hm u) (simplifiedShuffleCubeAddFourIso hm u))
    (hc'_cyc : c'.IsCycle) (hc'_len : c'.length = 16)
    (huv_mem : s(simplifiedShuffleCubeAddFourIso hm u,
      simplifiedShuffleCubeAddFourIso hm v) ∈ c'.edges)
    (hedges_eq : c'.edges.toFinset =
      (univ.image fun i : Fin 8 ↦ s((g i, a i), (g i, b i))) ∪
        (univ.image fun i : Fin 8 ↦ s((g i, b i), (g (finCyclicSucc i), b i)))) :
    ∃ c : (simplifiedShuffleCube (m + 4) (by omega)).Walk u u,
      c.IsCycle ∧ c.length = 16 ∧ s(u, v) ∈ c.edges ∧
        ∀ p : SSQBlock,
          (c.edges.toFinset ∩ ssqSubcubeEdgeFinset (m + 4) (by omega) (by omega) p).card = 1 := by
  let iso := simplifiedShuffleCubeAddFourIso hm
  let c : (simplifiedShuffleCube (m + 4) (by omega)).Walk u u :=
    (c'.map iso.symm.toHom).copy (iso.symm_apply_apply u) (iso.symm_apply_apply u)
  have hc_cyc : c.IsCycle :=
    (Walk.isCycle_copy _ _).mpr (hc'_cyc.map (f := iso.symm.toHom) iso.symm.injective)
  have hc_len : c.length = 16 := by
    rw [Walk.length_copy, Walk.length_map, hc'_len]
  have hc_edges : ∀ ed : Sym2 (SSQVertex (m + 4)),
      ed ∈ c.edges ↔ ∃ ed' ∈ c'.edges, Sym2.map iso.symm ed' = ed := by
    intro ed
    rw [Walk.edges_copy, Walk.edges_map, List.mem_map]
    rfl
  have huv : s(u, v) ∈ c.edges := by
    refine (hc_edges s(u, v)).mpr ⟨s(iso u, iso v), huv_mem, ?_⟩
    simp [iso]
  refine ⟨c, hc_cyc, hc_len, huv, fun p ↦ ?_⟩
  let i₀ : Fin 8 := g.symm p
  let e₀ : Sym2 (SSQBlock × SSQVertex m) := s((g i₀, a i₀), (g i₀, b i₀))
  have he₀_c' : e₀ ∈ c'.edges := by
    rw [← List.mem_toFinset, hedges_eq]
    exact mem_union_left _ (mem_image_of_mem _ (mem_univ i₀))
  have he₀_set :
      c.edges.toFinset ∩ ssqSubcubeEdgeFinset (m + 4) (by omega) (by omega) p =
        {Sym2.map iso.symm e₀} := by
    ext ed
    simp only [mem_inter, List.mem_toFinset, mem_ssqSubcubeEdgeFinset, mem_singleton]
    constructor
    · rintro ⟨hed_c, hed_graph, hed_pref⟩
      obtain ⟨ed', hed'_c', rfl⟩ := (hc_edges ed).mp hed_c
      rw [← List.mem_toFinset, hedges_eq, mem_union, mem_image, mem_image] at hed'_c'
      rcases hed'_c' with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
      · have hx : prefixBits 4 (by omega) (iso.symm (g i, a i)).1 = p.1 :=
          hed_pref _ (by simp)
        have hgi : g i = p := Subtype.ext <| by
          simpa [iso] using hx
        have hi : i = i₀ := by simp [i₀, ← hgi]
        subst hi
        rfl
      · have hx₁ : prefixBits 4 (by omega) (iso.symm (g i, b i)).1 = p.1 :=
          hed_pref _ (by simp)
        have hx₂ :
            prefixBits 4 (by omega) (iso.symm (g (finCyclicSucc i), b i)).1 = p.1 :=
          hed_pref _ (by simp)
        have hgi₁ : g i = p := Subtype.ext <| by
          simpa [iso] using hx₁
        have hgi₂ : g (finCyclicSucc i) = p := Subtype.ext <| by
          simpa [iso] using hx₂
        exact absurd (g.injective (hgi₁.trans hgi₂.symm)).symm
          (finCyclicSucc_ne_self (by decide) i)
    · rintro rfl
      refine ⟨(hc_edges _).mpr ⟨e₀, he₀_c', rfl⟩, ?_, ?_⟩
      · have hadj : (ssqBaseGraph □ simplifiedShuffleCube m hm).Adj (g i₀, a i₀) (g i₀, b i₀) :=
          c'.adj_of_mem_edges he₀_c'
        simpa [e₀, mem_edgeSet] using iso.symm.map_adj_iff.mpr hadj
      · intro x hx
        dsimp only [e₀] at hx
        rw [Sym2.map_mk, Sym2.mem_iff] at hx
        have hgp : g i₀ = p := g.apply_symm_apply p
        rcases hx with rfl | rfl <;> simp [iso, hgp]
  rw [he₀_set, card_singleton]

end Helpers

/-! ### Main theorems for $SSQ_n$ -/

section MainTheorems

/-- Base Hamiltonian connectedness of the $6$-dimensional simplified shuffle-cube $SSQ_6$. -/
theorem simplifiedShuffleCube_six_isHamiltonianConnected (hn : 6 % 4 = 2) :
    IsHamiltonianConnected (simplifiedShuffleCube 6 hn) :=
  (isVertexTransitive_isHamiltonianConnected_iff_at (simplifiedShuffleCube_isVertexTransitive hn)
    (ssqZeroVertex 6)).mpr fun _ hv ↦ simplifiedShuffleCube_six_exists_hamPath_from_zero hn hv

/-- Every $n$-dimensional simplified shuffle-cube $SSQ_n$ (`n ≥ 6`, `n % 4 = 2`) is
Hamiltonian-connected. -/
theorem simplifiedShuffleCube_isHamiltonianConnected {n : ℕ} (hn : n % 4 = 2) (hn6 : 6 ≤ n) :
    IsHamiltonianConnected (simplifiedShuffleCube n hn) := by
  refine nat_mod_four_eq_two_six_rec
    (P := fun k hk _ ↦ IsHamiltonianConnected (simplifiedShuffleCube k hk))
    (simplifiedShuffleCube_six_isHamiltonianConnected (by decide)) ?_ n hn hn6
  intro m hm hm6 ihm
  rw [iso_isHamiltonianConnected_iff (simplifiedShuffleCubeAddFourIso hm),
    isHamiltonianConnected_iff]
  refine boxProd_exists_isHamiltonian_walk
    (isHamiltonianConnected_iff.mp ssqBaseGraph_isHamiltonianConnected)
    (isHamiltonianConnected_iff.mp ihm) ?_ ?_
  · rw [card_ssqBlock]; decide
  · have h32 := thirty_two_le_card_ssqVertex hm hm6; omega

/-- Base vertex-pancyclicity of the $6$-dimensional simplified shuffle-cube $SSQ_6$. -/
theorem simplifiedShuffleCube_six_isVertexPancyclic (hn : 6 % 4 = 2) :
    IsVertexPancyclic (simplifiedShuffleCube 6 hn) :=
  (isVertexTransitive_isVertexPancyclic_iff_at (simplifiedShuffleCube_isVertexTransitive hn)
    (ssqZeroVertex 6)).mpr fun _ h3 hℓ ↦ simplifiedShuffleCube_six_exists_cycle_at_zero hn h3 hℓ

/-- Every edge `{u, v}` of `simplifiedShuffleCube n hn` (`n ≥ 6`, `n % 4 = 2`) lies on a simple
cycle of length `16` that contains exactly one edge in each $(n - 4)$-dimensional subcube
`ssqSubcubeSet n _ p`. -/
theorem simplifiedShuffleCube_exists_sixteen_cycle_of_adj {n : ℕ} (hn : n % 4 = 2) (hn6 : 6 ≤ n)
    {u v : SSQVertex n} (hadj : (simplifiedShuffleCube n hn).Adj u v) :
    ∃ c : (simplifiedShuffleCube n hn).Walk u u,
      c.IsCycle ∧ c.length = 16 ∧ s(u, v) ∈ c.edges ∧
        ∀ p : SSQBlock, (c.edges.toFinset ∩ ssqSubcubeEdgeFinset n hn hn6 p).card = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have hm : m % 4 = 2 := by omega
  have hm2 : 2 ≤ m := by omega
  let iso := simplifiedShuffleCubeAddFourIso hm
  have hadj_box : (ssqBaseGraph □ simplifiedShuffleCube m hm).Adj (iso u) (iso v) :=
    iso.map_adj_iff.mpr hadj
  rcases boxProd_adj.mp hadj_box with ⟨hpq, hs⟩ | ⟨huv', hp⟩
  · let p₀ := (iso u).1
    let q₀ := (iso v).1
    let s' := (iso u).2
    have hdeg_s' : 0 < ((simplifiedShuffleCube m hm).neighborFinset s').card := by
      rw [card_neighborFinset_eq_degree, isRegularOfDegree_simplifiedShuffleCube hm s']
      omega
    obtain ⟨t', ht'⟩ := Finset.card_pos.mp hdeg_s'
    rw [mem_neighborFinset] at ht'
    obtain ⟨g, hg0, hg1, hg⟩ := exists_fin_equiv_ssqBaseGraph_of_adj hpq
    obtain ⟨c₀, hc₀_cyc, hc₀_len, hs'_supp, hedges_eq⟩ :=
      boxProd_sixteen_cycle_of_alternating hm g hg ht'.symm
    have hs'_supp' : iso u ∈ c₀.support := by
      have heq : (g 0, s') = iso u := Prod.ext hg0 rfl
      rwa [← heq]
    let c' := c₀.rotate (iso u) hs'_supp'
    have hc'_cyc : c'.IsCycle := (Walk.isCycle_rotate hs'_supp').mpr hc₀_cyc
    have hc'_len : c'.length = 16 := by rw [Walk.length_rotate, hc₀_len]
    have hc'_edges : c'.edges.toFinset = c₀.edges.toFinset := by
      ext e
      simp only [List.mem_toFinset]
      exact (Walk.rotate_edges c₀ (iso u) hs'_supp').perm.mem_iff
    have huv_mem : s(iso u, iso v) ∈ c'.edges := by
      rw [← List.mem_toFinset, hc'_edges, hedges_eq]
      refine mem_union_right _ (mem_image.mpr ⟨0, mem_univ 0, ?_⟩)
      dsimp only
      have hsucc0 : finCyclicSucc (0 : Fin 8) = 1 := by decide
      have hb0 : (if Even (0 : Fin 8).val then s' else t') = s' := by simp
      rw [hb0, hsucc0, hg0, hg1]
      have hprod_u : (p₀, s') = iso u := Prod.ext rfl rfl
      have hprod_v : (q₀, s') = iso v := Prod.ext rfl hs
      rw [hprod_u, hprod_v]
    exact transport_sixteen_cycle_from_boxProd hm g
      (fun i ↦ if Even i.val then t' else s') (fun i ↦ if Even i.val then s' else t')
      c' hc'_cyc hc'_len huv_mem (hc'_edges.trans hedges_eq)
  · let p₀ := (iso u).1
    let u' := (iso u).2
    let v' := (iso v).2
    obtain ⟨g, hg0, hg⟩ := exists_fin_equiv_ssqBaseGraph_at p₀
    obtain ⟨c₀, hc₀_cyc, hc₀_len, _, hedges_eq⟩ :=
      boxProd_sixteen_cycle_of_alternating hm g hg huv'
    have hstart : (g 0, u') = iso u := Prod.ext hg0 rfl
    let c' := c₀.copy hstart hstart
    have hc'_cyc : c'.IsCycle := (Walk.isCycle_copy _ _).mpr hc₀_cyc
    have hc'_len : c'.length = 16 := by rw [Walk.length_copy, hc₀_len]
    have hc'_edges : c'.edges.toFinset = c₀.edges.toFinset := by
      ext e
      simp [c', Walk.edges_copy]
    have huv_mem : s(iso u, iso v) ∈ c'.edges := by
      rw [← List.mem_toFinset, hc'_edges, hedges_eq]
      refine mem_union_left _ (mem_image.mpr ⟨0, mem_univ 0, ?_⟩)
      change s((g 0, if Even (0 : Fin 8).val then u' else v'),
        (g 0, if Even (0 : Fin 8).val then v' else u')) = s(iso u, iso v)
      have ha0 : (if Even (0 : Fin 8).val then u' else v') = u' := by simp
      have hb0 : (if Even (0 : Fin 8).val then v' else u') = v' := by simp
      rw [ha0, hb0, hg0]
      have hprod_u : (p₀, u') = iso u := Prod.ext rfl rfl
      have hprod_v : (p₀, v') = iso v := Prod.ext hp rfl
      rw [hprod_u, hprod_v]
    exact transport_sixteen_cycle_from_boxProd hm g
      (fun i ↦ if Even i.val then u' else v') (fun i ↦ if Even i.val then v' else u')
      c' hc'_cyc hc'_len huv_mem (hc'_edges.trans hedges_eq)

/-- Every $n$-dimensional simplified shuffle-cube $SSQ_n$ (`n ≥ 6`, `n % 4 = 2`) is
vertex-pancyclic. -/
theorem simplifiedShuffleCube_isVertexPancyclic {n : ℕ} (hn : n % 4 = 2) (hn6 : 6 ≤ n) :
    IsVertexPancyclic (simplifiedShuffleCube n hn) := by
  refine nat_mod_four_eq_two_six_rec
    (P := fun k hk _ ↦ IsVertexPancyclic (simplifiedShuffleCube k hk))
    (simplifiedShuffleCube_six_isVertexPancyclic (by decide)) ?_ n hn hn6
  intro m hm hm6 ihm
  rw [iso_isVertexPancyclic_iff (simplifiedShuffleCubeAddFourIso hm)]
  rintro ⟨p₀, u'⟩ ℓ h3 hℓ
  let M : ℕ := Fintype.card (SSQVertex m)
  have hM32 : 32 ≤ M := thirty_two_le_card_ssqVertex hm hm6
  have hcard_prod : Fintype.card (SSQBlock × SSQVertex m) = 8 * M := by
    rw [Fintype.card_prod, card_ssqBlock]
  rw [hcard_prod] at hℓ
  by_cases hle : ℓ ≤ M
  · obtain ⟨c, hc, hclen⟩ := ihm u' ℓ h3 hle
    exact ⟨c.boxProdRight ssqBaseGraph p₀,
      hc.map (f := (ssqBaseGraph.boxProdRight (simplifiedShuffleCube m hm) p₀).toHom)
        (ssqBaseGraph.boxProdRight (simplifiedShuffleCube m hm) p₀).injective,
      (Walk.length_map (ssqBaseGraph.boxProdRight (simplifiedShuffleCube m hm) p₀).toHom c).trans
        hclen⟩
  · have hMlt : M + 1 ≤ ℓ := by omega
    let t : ℕ := (ℓ - 17) / (M - 2)
    let rem : ℕ := (ℓ - 17) % (M - 2)
    let ℓ₀ : ℕ := 3 + rem
    have hM2_pos : 0 < M - 2 := by omega
    have hrem_lt : rem < M - 2 := Nat.mod_lt (ℓ - 17) hM2_pos
    have hℓ₀_ge : 3 ≤ ℓ₀ := by omega
    have hℓ₀_le : ℓ₀ ≤ M := by omega
    have ht_le : t ≤ 7 := by
      have hdiv_lt : (ℓ - 17) / (M - 2) < 8 :=
        (Nat.div_lt_iff_lt_mul hM2_pos).mpr (by omega)
      omega
    have hdiv_mod : (M - 2) * t + rem = ℓ - 17 := Nat.div_add_mod (ℓ - 17) (M - 2)
    have hℓ_eq : ℓ = ℓ₀ + 14 + t * (M - 2) := by
      have : t * (M - 2) = (M - 2) * t := Nat.mul_comm t (M - 2)
      omega
    obtain ⟨c₀, hc₀, hc₀_len⟩ := ihm u' ℓ₀ hℓ₀_ge hℓ₀_le
    let v' : SSQVertex m := c₀.snd
    have hadj : (simplifiedShuffleCube m hm).Adj u' v' := c₀.adj_snd hc₀.not_nil
    have huv' : u' ≠ v' := hadj.ne
    let P₀ : (simplifiedShuffleCube m hm).Walk u' v' := c₀.tail.reverse
    have hP₀_path : P₀.IsPath := hc₀.isPath_tail.reverse
    have hP₀_len : P₀.length = ℓ₀ - 1 := by
      rw [Walk.length_reverse, Walk.length_tail, hc₀_len]
    obtain ⟨H_uv, hH⟩ :=
      isHamiltonianConnected_iff.mp (simplifiedShuffleCube_isHamiltonianConnected hm hm6) huv'
    have hH_len : H_uv.length = M - 1 := hH.length_eq
    obtain ⟨g, hg0, hg⟩ := exists_fin_equiv_ssqBaseGraph_at p₀
    let a : Fin 8 → SSQVertex m := fun i ↦ if Even i.val then u' else v'
    let b : Fin 8 → SSQVertex m := fun i ↦ if Even i.val then v' else u'
    have hab : ∀ i : Fin 8, b i = a (finCyclicSucc i) := fun i ↦
      fin8_ite_even_finCyclicSucc u' v' i
    let P : ∀ i : Fin 8, (simplifiedShuffleCube m hm).Walk (a i) (b i) := fun i ↦
      if h0 : i.val = 0 then
        P₀.copy (by simp [a, h0]) (by simp [b, h0])
      else if hle_t : i.val ≤ t then
        if hev : Even i.val then
          H_uv.copy (by simp [a, hev]) (by simp [b, hev])
        else
          H_uv.reverse.copy (by simp [a, hev]) (by simp [b, hev])
      else
        if hev : Even i.val then
          (Walk.cons hadj .nil).copy (by simp [a, hev]) (by simp [b, hev])
        else
          (Walk.cons hadj.symm .nil).copy (by simp [a, hev]) (by simp [b, hev])
    have hP_path : ∀ i : Fin 8, (P i).IsPath := by
      intro i
      dsimp only [P]
      split_ifs
      · exact (Walk.isPath_copy _ _ _).mpr hP₀_path
      · exact (Walk.isPath_copy _ _ _).mpr hH.isPath
      · exact (Walk.isPath_copy _ _ _).mpr hH.isPath.reverse
      · simp [huv']
      · simp [huv'.symm]
    have hP0_len_eq : (P 0).length = ℓ₀ - 1 := by
      dsimp only [P]
      split_ifs with h0
      · rw [Walk.length_copy, hP₀_len]
      · simp at h0
      · simp at h0
      · simp at h0
      · simp at h0
    have hPsucc_len : ∀ j : Fin 7,
        (P j.succ).length = if j.val + 1 ≤ t then M - 1 else 1 := by
      intro j
      have hj : j.succ.val = j.val + 1 := Fin.val_succ j
      dsimp only [P]
      split_ifs <;>
        rw [Walk.length_copy] <;>
        (try rw [Walk.length_reverse]) <;>
        (try rw [Walk.length_cons, Walk.length_nil]) <;>
        omega
    have hP_len_pos : ∀ i : Fin 8, 1 ≤ (P i).length := by
      intro i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · rw [hP0_len_eq]; omega
      · rw [hPsucc_len j]; split_ifs <;> omega
    obtain ⟨c', hc'_cyc, hc'_len, _, _, _⟩ :=
      boxProd_cycle_of_paths g (by decide) hg a b hab P hP_path hP_len_pos
    have ha0 : a 0 = u' := by simp [a]
    have hstart : (g 0, a 0) = (p₀, u') := Prod.ext hg0 ha0
    refine ⟨c'.copy hstart hstart, (Walk.isCycle_copy c' hstart).mpr hc'_cyc, ?_⟩
    rw [Walk.length_copy, hc'_len, Fin.sum_univ_succ, hP0_len_eq]
    have hsum7 : (∑ j : Fin 7, (P j.succ).length) = t * (M - 1) + (7 - t) := by
      calc (∑ j : Fin 7, (P j.succ).length)
        _ = ∑ j : Fin 7, (if j.val + 1 ≤ t then M - 1 else 1) :=
            sum_congr rfl fun j _ ↦ hPsucc_len j
        _ = ∑ k ∈ range 7, (if k + 1 ≤ t then M - 1 else 1) :=
            Fin.sum_univ_eq_sum_range (fun k ↦ if k + 1 ≤ t then M - 1 else 1) 7
        _ = ∑ k ∈ range (t + (7 - t)), (if k + 1 ≤ t then M - 1 else 1) := by
            rw [Nat.add_sub_of_le ht_le]
        _ = (∑ k ∈ range t, (if k + 1 ≤ t then M - 1 else 1)) +
              (∑ k ∈ range (7 - t), (if (t + k) + 1 ≤ t then M - 1 else 1)) :=
            Finset.sum_range_add _ t (7 - t)
        _ = (∑ _k ∈ range t, (M - 1)) + (∑ _k ∈ range (7 - t), 1) := by
            congr 1
            · refine sum_congr rfl fun k hk ↦ ?_
              rw [mem_range] at hk
              simp [show k + 1 ≤ t by omega]
            · refine sum_congr rfl fun k _ ↦ ?_
              simp [show ¬ (t + k + 1 ≤ t) by omega]
        _ = t * (M - 1) + (7 - t) := by
            rw [sum_const, card_range, smul_eq_mul, sum_const, card_range, smul_eq_mul, mul_one]
    have hmul : t * (M - 1) = t * (M - 2) + t := by
      calc t * (M - 1) = t * ((M - 2) + 1) := by congr 1; omega
        _ = t * (M - 2) + t * 1 := Nat.mul_add t (M - 2) 1
        _ = t * (M - 2) + t := by rw [mul_one]
    rw [hsum7, hmul]
    omega

end MainTheorems

end Papers.arxiv_2409_14015
