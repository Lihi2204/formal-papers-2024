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
import Papers.arxiv_2409_14015.BaseGraphs
import Papers.arxiv_2409_14015.BSQSix

/-!
# Edge-Prescribed Hamiltonian Cycles and Vertex-Bipancyclicity of $BSQ_n$

This module establishes $32$-cycle edge embedding across all $16$ subcubes, edge-prescribed
Hamiltonian cycles, and vertex-bipancyclicity of the $n$-dimensional balanced shuffle-cube
$BSQ_n$ for all $n \equiv 2 \pmod{4}$, following Section 4 of Yasong Liu and Huazhong Lü,
*The vertex-pancyclicity of the simplified shuffle-cube and the vertex-bipancyclicity of the
balanced shuffle-cube* (`arXiv:2409.14015v1`, 2024), proved under standard Lean axioms.

## Main declarations

* Subcube edge finset: `bsqSubcubeEdgeFinset`, `bsqSubcubeEdgeFinset_def`,
  `mem_bsqSubcubeEdgeFinset`, `mem_bsqSubcubeEdgeFinset_iff_mem_subcubeSet`.
* $32$-cycle edge embedding across subcubes:
  `balancedShuffleCube_exists_thirtyTwo_cycle_of_adj`.
* Edge-prescribed Hamiltonian cycles:
  `balancedShuffleCube_exists_isHamiltonianCycle_snd_eq`,
  `balancedShuffleCube_exists_isHamiltonianCycle_of_adj`,
  `balancedShuffleCube_exists_isHamiltonianCycle_of_mem_edgeSet`.
* Base and general vertex-bipancyclicity:
  `balancedShuffleCube_six_isVertexBipancyclic`,
  `balancedShuffleCube_isVertexBipancyclic`.

## Source correspondence

* Section 4, Lemma 7:
  `bsqSubcubeEdgeFinset`, `balancedShuffleCube_exists_thirtyTwo_cycle_of_adj`.
* Section 4, Lemma 8:
  `balancedShuffleCube_exists_isHamiltonianCycle_snd_eq`,
  `balancedShuffleCube_exists_isHamiltonianCycle_of_adj`,
  `balancedShuffleCube_exists_isHamiltonianCycle_of_mem_edgeSet`.
* Section 4, Lemma 9:
  `balancedShuffleCube_six_isVertexBipancyclic`.
* Section 4, Theorem 10:
  `balancedShuffleCube_isVertexBipancyclic`.

## Formalization Notes

In Table 2 (used in the proof of Lemma 9), three cycle listings ($C_{48}$,
$C_{52}$, $C_{54}$) contain typographical slips that are repaired in `BSQSix.lean` and
documented with explicit counterexamples in `Errata.lean` and `README.md#formalization-notes`. In
the proof prose of
Lemma 8 and Cases 4–5 of Theorem 10, the subcube counts `32`, `31`, and `thirty`
conflate the length `32` of the cross-subcube cycle with the `16` subcubes $BSQ_{n-4}^{p}$
(`15` non-base subcubes, `14` remaining after two); the statements hold without change and are
proved directly by $16$-subcube cycle stitching (see `Errata.lean` and
`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2409_14015

open SimpleGraph Finset

/-! ### Subcube edge finset -/

section SubcubeEdges

/-- The finset of edges of `balancedShuffleCube n hn` whose endpoints both have `4`-bit prefix
`p`, that is, both lie in the $(n - 4)$-dimensional subcube `bsqSubcubeSet n _ p`. -/
def bsqSubcubeEdgeFinset (n : ℕ) (hn : n % 4 = 2) (hn6 : 6 ≤ n) (p : Fin 4 → Bool) :
    Finset (Sym2 (Fin n → Bool)) :=
  (balancedShuffleCube n hn).edgeFinset.filter fun e ↦
    ∀ x ∈ e, prefixBits 4 (by omega) x = p

/-- Definitional expansion of `bsqSubcubeEdgeFinset`. -/
theorem bsqSubcubeEdgeFinset_def (n : ℕ) (hn : n % 4 = 2) (hn6 : 6 ≤ n) (p : Fin 4 → Bool) :
    bsqSubcubeEdgeFinset n hn hn6 p =
      (balancedShuffleCube n hn).edgeFinset.filter fun e ↦
        ∀ x ∈ e, prefixBits 4 (by omega) x = p := by
  rfl

/-- Membership characterization for `bsqSubcubeEdgeFinset` in `simp`-normal form. -/
@[simp]
theorem mem_bsqSubcubeEdgeFinset {n : ℕ} (hn : n % 4 = 2) (hn6 : 6 ≤ n) (p : Fin 4 → Bool)
    {e : Sym2 (Fin n → Bool)} :
    e ∈ bsqSubcubeEdgeFinset n hn hn6 p ↔
      e ∈ (balancedShuffleCube n hn).edgeSet ∧
        ∀ x ∈ e, prefixBits 4 (by omega) x = p := by
  simp [bsqSubcubeEdgeFinset]

/-- Membership characterization for `bsqSubcubeEdgeFinset` in terms of `bsqSubcubeSet`. -/
theorem mem_bsqSubcubeEdgeFinset_iff_mem_subcubeSet {n : ℕ} (hn : n % 4 = 2) (hn6 : 6 ≤ n)
    (p : Fin 4 → Bool) {e : Sym2 (Fin n → Bool)} :
    e ∈ bsqSubcubeEdgeFinset n hn hn6 p ↔
      e ∈ (balancedShuffleCube n hn).edgeSet ∧ ∀ x ∈ e, x ∈ bsqSubcubeSet n (by omega) p := by
  simp [bsqSubcubeEdgeFinset]

end SubcubeEdges

/-! ### Private inductive and cycle-stitching helpers -/

section Helpers

private lemma isBipartite_boxProd {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsBipartite) (hH : H.IsBipartite) : (G □ H).IsBipartite := by
  obtain ⟨cG⟩ := hG
  obtain ⟨cH⟩ := hH
  refine ⟨Coloring.mk (fun p : V × W ↦ cG p.1 + cH p.2) fun {x y} hadj heq ↦ ?_⟩
  rcases boxProd_adj.mp hadj with ⟨hGx, hy⟩ | ⟨hHy, hx⟩
  · rw [hy] at heq
    exact cG.valid hGx (add_right_cancel heq)
  · rw [hx] at heq
    exact cH.valid hHy (add_left_cancel heq)

private lemma nat_mod_four_eq_two_rec {P : ∀ n : ℕ, n % 4 = 2 → Prop}
    (h2 : P 2 (by decide))
    (hstep : ∀ m (hm : m % 4 = 2), P m hm → P (m + 4) (by omega)) :
    ∀ n (hn : n % 4 = 2), P n hn := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases h2n : n = 2
    · subst h2n; exact h2
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      exact hstep m (by omega) (ih m (by omega) (by omega))

private lemma nat_mod_four_eq_two_two_six_rec {P : ∀ n : ℕ, n % 4 = 2 → Prop}
    (h2 : P 2 (by decide))
    (h6 : P 6 (by decide))
    (hstep : ∀ m (hm : m % 4 = 2), 6 ≤ m → P m hm → P (m + 4) (by omega)) :
    ∀ n (hn : n % 4 = 2), P n hn := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases h2n : n = 2
    · subst h2n; exact h2
    · by_cases h6n : n = 6
      · subst h6n; exact h6
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
        exact hstep m (by omega) (by omega) (ih m (by omega) (by omega))

private lemma four_le_card_bsqVertex {m : ℕ} (hm : m % 4 = 2) :
    4 ≤ Fintype.card (Fin m → Bool) := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hle : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private lemma sixty_four_le_card_bsqVertex {m : ℕ} (hm6 : 6 ≤ m) :
    64 ≤ Fintype.card (Fin m → Bool) := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hle : 2 ^ 6 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm6
  omega

private lemma even_card_bsqVertex {m : ℕ} (hm : m % 4 = 2) :
    Even (Fintype.card (Fin m → Bool)) := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [pow_succ]
  exact ⟨2 ^ k, by ring⟩

private lemma exists_adj_balancedShuffleCube {m : ℕ} (hm : m % 4 = 2) (s' : Fin m → Bool) :
    ∃ t' : Fin m → Bool, (balancedShuffleCube m hm).Adj t' s' := by
  have hdeg : 0 < ((balancedShuffleCube m hm).neighborFinset s').card := by
    rw [card_neighborFinset_eq_degree, isRegularOfDegree_balancedShuffleCube hm s']
    omega
  obtain ⟨t', ht'⟩ := Finset.card_pos.mp hdeg
  rw [mem_neighborFinset] at ht'
  exact ⟨t', ht'.symm⟩

private lemma exists_fin_equiv_bsqBaseGraph_at (p₀ : Fin 4 → Bool) :
    ∃ g : Fin 16 ≃ (Fin 4 → Bool),
      g 0 = p₀ ∧ ∀ i : Fin 16, bsqBaseGraph.Adj (g i) (g (finCyclicSucc i)) := by
  have hpos : 0 < (bsqBaseGraph.neighborFinset p₀).card := by
    rw [card_neighborFinset_eq_degree, degree_bsqBaseGraph]
    decide
  obtain ⟨q₀, hq₀⟩ := Finset.card_pos.mp hpos
  rw [mem_neighborFinset] at hq₀
  obtain ⟨g, hg0, _, hg⟩ := exists_fin_equiv_bsqBaseGraph_of_adj hq₀
  exact ⟨g, hg0, hg⟩

private lemma fin16_even_finCyclicSucc (i : Fin 16) :
    Even (finCyclicSucc i).val ↔ ¬ Even i.val := by
  rw [val_finCyclicSucc, Nat.even_iff, Nat.even_iff]
  omega

private lemma fin16_finCyclicSucc_two_ne (i : Fin 16) :
    finCyclicSucc (finCyclicSucc i) ≠ i := by
  fin_cases i <;> decide

private lemma alternating_fin16_succ {α : Type*} (x y : α) (i : Fin 16) :
    (if Even i.val then y else x) = if Even (finCyclicSucc i).val then x else y := by
  split_ifs with h1 h2 h2
  · exact absurd h1 ((fin16_even_finCyclicSucc i).mp h2)
  · rfl
  · rfl
  · exact absurd ((fin16_even_finCyclicSucc i).mpr h1) h2

private lemma boxProd_thirtyTwo_cycle_of_alternating {m : ℕ} (hm : m % 4 = 2)
    (g : Fin 16 ≃ (Fin 4 → Bool))
    (hg : ∀ i : Fin 16, bsqBaseGraph.Adj (g i) (g (finCyclicSucc i)))
    {x y : Fin m → Bool} (hxy : (balancedShuffleCube m hm).Adj x y) :
    let a : Fin 16 → (Fin m → Bool) := fun i ↦ if Even i.val then x else y
    let b : Fin 16 → (Fin m → Bool) := fun i ↦ if Even i.val then y else x
    let fEdge : Fin 16 → Sym2 ((Fin 4 → Bool) × (Fin m → Bool)) :=
      fun i ↦ s((g i, a i), (g i, b i))
    let bEdge : Fin 16 → Sym2 ((Fin 4 → Bool) × (Fin m → Bool)) :=
      fun i ↦ s((g i, b i), (g (finCyclicSucc i), b i))
    ∃ c₀ : (bsqBaseGraph □ balancedShuffleCube m hm).Walk (g 0, x) (g 0, x),
      c₀.IsCycle ∧
      c₀.length = 32 ∧
      (g 0, y) ∈ c₀.support ∧
      c₀.edges.toFinset = (univ.image fEdge) ∪ (univ.image bEdge) := by
  intro a b fEdge bEdge
  have hab : ∀ i : Fin 16, b i = a (finCyclicSucc i) := fun i ↦ alternating_fin16_succ x y i
  let P : ∀ i : Fin 16, (balancedShuffleCube m hm).Walk (a i) (b i) := fun i ↦
    if h : Even i.val then
      (Walk.cons hxy .nil).copy (by simp [a, h]) (by simp [b, h])
    else
      (Walk.cons hxy.symm .nil).copy (by simp [a, h]) (by simp [b, h])
  have hP : ∀ i : Fin 16, (P i).IsPath := fun i ↦ by
    by_cases h : Even i.val <;> simp [P, h, hxy.ne, hxy.ne.symm]
  have hlen : ∀ i : Fin 16, (P i).length = 1 := fun i ↦ by
    by_cases h : Even i.val <;> simp [P, h]
  have hP_edge : ∀ i : Fin 16, s(a i, b i) ∈ (P i).edges := fun i ↦ by
    by_cases h : Even i.val <;> simp [P, a, b, h]
  have ha0 : a 0 = x := by simp [a]
  have hb0 : b 0 = y := by simp [b]
  obtain ⟨c₀', hc₀'_cyc, hc₀'_len, hc₀'_supp, hc₀'_edge, hc₀'_br⟩ :=
    boxProd_cycle_of_paths g (by decide) hg a b hab P hP (fun i ↦ by rw [hlen i])
  let c₀ : (bsqBaseGraph □ balancedShuffleCube m hm).Walk (g 0, x) (g 0, x) :=
    c₀'.copy (by rw [ha0]) (by rw [ha0])
  have hc₀_cyc : c₀.IsCycle := (Walk.isCycle_copy c₀' _).mpr hc₀'_cyc
  have hc₀_len : c₀.length = 32 := by rw [Walk.length_copy, hc₀'_len]; simp [hlen]
  have hy_supp : (g 0, y) ∈ c₀.support := by
    rw [Walk.support_copy, ← hb0]
    exact hc₀'_supp 0 (P 0).end_mem_support
  have hf_inj : Function.Injective fEdge := by
    intro i j hij
    rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      exact g.injective (Prod.mk.inj h1).1
  have hb_inj : Function.Injective bEdge := by
    intro i j hij
    rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact g.injective (Prod.mk.inj h1).1
    · have h1' : i = finCyclicSucc j := g.injective (Prod.mk.inj h1).1
      have h2' : finCyclicSucc i = j := g.injective (Prod.mk.inj h2).1
      exact absurd (h1' ▸ h2') (fin16_finCyclicSucc_two_ne j)
  have hdisj : Disjoint (univ.image fEdge) (univ.image bEdge) := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    obtain ⟨i, _, rfl⟩ := mem_image.mp he₁
    obtain ⟨j, _, hjeq⟩ := mem_image.mp he₂
    rcases Sym2.eq_iff.mp hjeq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact finCyclicSucc_ne_self (by decide) j
        (g.injective ((Prod.mk.inj h2).1.trans (Prod.mk.inj h1).1.symm))
  have hsub : (univ.image fEdge) ∪ (univ.image bEdge) ⊆ c₀.edges.toFinset := by
    intro e he
    rw [List.mem_toFinset, Walk.edges_copy]
    rcases mem_union.mp he with he₁ | he₂
    · obtain ⟨i, _, rfl⟩ := mem_image.mp he₁; exact hc₀'_edge i (hP_edge i)
    · obtain ⟨i, _, rfl⟩ := mem_image.mp he₂; exact hc₀'_br i
  have hcard_union : ((univ.image fEdge) ∪ (univ.image bEdge)).card = 32 := by
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ hf_inj,
      card_image_of_injective _ hb_inj, card_fin]
  have hcard_edges : c₀.edges.toFinset.card ≤ ((univ.image fEdge) ∪ (univ.image bEdge)).card := by
    rw [hcard_union]
    exact (List.toFinset_card_le c₀.edges).trans (by rw [Walk.length_edges, hc₀_len])
  exact ⟨c₀, hc₀_cyc, hc₀_len, hy_supp, (Finset.eq_of_subset_of_card_le hsub hcard_edges).symm⟩

private lemma transport_thirtyTwo_cycle_from_boxProd {m : ℕ} (hm : m % 4 = 2)
    {u v : Fin (m + 4) → Bool}
    (g : Fin 16 ≃ (Fin 4 → Bool)) (a b : Fin 16 → (Fin m → Bool))
    (c' : (bsqBaseGraph □ balancedShuffleCube m hm).Walk
      (balancedShuffleCubeAddFourIso hm u) (balancedShuffleCubeAddFourIso hm u))
    (hc'_cyc : c'.IsCycle) (hc'_len : c'.length = 32)
    (huv_mem : s(balancedShuffleCubeAddFourIso hm u,
      balancedShuffleCubeAddFourIso hm v) ∈ c'.edges)
    (hedges_eq : c'.edges.toFinset =
      (univ.image fun i : Fin 16 ↦ s((g i, a i), (g i, b i))) ∪
        (univ.image fun i : Fin 16 ↦ s((g i, b i), (g (finCyclicSucc i), b i)))) :
    ∃ c : (balancedShuffleCube (m + 4) (by omega)).Walk u u,
      c.IsCycle ∧ c.length = 32 ∧ s(u, v) ∈ c.edges ∧
        ∀ p : Fin 4 → Bool,
          (c.edges.toFinset ∩ bsqSubcubeEdgeFinset (m + 4) (by omega) (by omega) p).card = 1 := by
  let iso := balancedShuffleCubeAddFourIso hm
  let c : (balancedShuffleCube (m + 4) (by omega)).Walk u u :=
    (c'.map iso.symm.toHom).copy (iso.symm_apply_apply u) (iso.symm_apply_apply u)
  have hc_cyc : c.IsCycle :=
    (Walk.isCycle_copy _ _).mpr (hc'_cyc.map (f := iso.symm.toHom) iso.symm.injective)
  have hc_len : c.length = 32 := by rw [Walk.length_copy, Walk.length_map, hc'_len]
  have hc_edges : ∀ ed : Sym2 (Fin (m + 4) → Bool),
      ed ∈ c.edges ↔ ∃ ed' ∈ c'.edges, Sym2.map iso.symm ed' = ed := by
    intro ed; rw [Walk.edges_copy, Walk.edges_map, List.mem_map]; rfl
  have huv : s(u, v) ∈ c.edges :=
    (hc_edges s(u, v)).mpr ⟨s(iso u, iso v), huv_mem, by simp [iso]⟩
  refine ⟨c, hc_cyc, hc_len, huv, fun p ↦ ?_⟩
  let i₀ : Fin 16 := g.symm p
  let e₀ : Sym2 ((Fin 4 → Bool) × (Fin m → Bool)) := s((g i₀, a i₀), (g i₀, b i₀))
  have he₀_c' : e₀ ∈ c'.edges := by
    rw [← List.mem_toFinset, hedges_eq]
    exact mem_union_left _ (mem_image_of_mem _ (mem_univ i₀))
  have he₀_set :
      c.edges.toFinset ∩ bsqSubcubeEdgeFinset (m + 4) (by omega) (by omega) p =
        {Sym2.map iso.symm e₀} := by
    ext ed
    simp only [mem_inter, List.mem_toFinset, mem_bsqSubcubeEdgeFinset, mem_singleton]
    constructor
    · rintro ⟨hed_c, _, hed_pref⟩
      obtain ⟨ed', hed'_c', rfl⟩ := (hc_edges ed).mp hed_c
      rw [← List.mem_toFinset, hedges_eq, mem_union, mem_image, mem_image] at hed'_c'
      rcases hed'_c' with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
      · have hx : prefixBits 4 (by omega) (iso.symm (g i, a i)) = p :=
          hed_pref _ (Sym2.mem_map.mpr ⟨_, Sym2.mem_mk_left _ _, rfl⟩)
        have hgi : g i = p := by simpa [iso, balancedShuffleCubeAddFourIso_symm_apply] using hx
        have hi : i = i₀ := by simp [i₀, ← hgi]
        subst hi; rfl
      · have hx₁ : prefixBits 4 (by omega) (iso.symm (g i, b i)) = p :=
          hed_pref _ (Sym2.mem_map.mpr ⟨_, Sym2.mem_mk_left _ _, rfl⟩)
        have hx₂ : prefixBits 4 (by omega) (iso.symm (g (finCyclicSucc i), b i)) = p :=
          hed_pref _ (Sym2.mem_map.mpr ⟨_, Sym2.mem_mk_right _ _, rfl⟩)
        have hgi₁ : g i = p := by simpa [iso, balancedShuffleCubeAddFourIso_symm_apply] using hx₁
        have hgi₂ : g (finCyclicSucc i) = p := by
          simpa [iso, balancedShuffleCubeAddFourIso_symm_apply] using hx₂
        exact absurd (g.injective (hgi₁.trans hgi₂.symm)).symm
          (finCyclicSucc_ne_self (by decide) i)
    · rintro rfl
      refine ⟨(hc_edges _).mpr ⟨e₀, he₀_c', rfl⟩, ?_, ?_⟩
      · have hadj : (bsqBaseGraph □ balancedShuffleCube m hm).Adj (g i₀, a i₀) (g i₀, b i₀) :=
          c'.adj_of_mem_edges he₀_c'
        exact (balancedShuffleCube (m + 4) (by omega)).mem_edgeSet.mpr
          (iso.symm.map_adj_iff.mpr hadj)
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.mp hx
        have hgp : g i₀ = p := g.apply_symm_apply p
        rcases Sym2.mem_iff.mp hy with hy_eq | hy_eq <;>
          simp [hy_eq, iso, hgp, balancedShuffleCubeAddFourIso_symm_apply]
  rw [he₀_set, card_singleton]

private lemma exists_isHamiltonianCycle_snd_eq_of_mem_edges {V : Type*}
    [DecidableEq V] {G : SimpleGraph V} {u v : V} {c : G.Walk u u}
    (hc : c.IsHamiltonianCycle) (hmem : s(u, v) ∈ c.edges) :
    ∃ c' : G.Walk u u, c'.IsHamiltonianCycle ∧ c'.snd = v := by
  cases c with
  | nil => exact absurd Walk.Nil.nil hc.not_nil
  | @cons _ w _ hw t =>
    simp only [Walk.edges_cons, List.mem_cons] at hmem
    rcases hmem with heq | ht_mem
    · rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact ⟨Walk.cons hw t, hc, Walk.snd_cons t hw⟩
      · exact absurd rfl hw.ne
    · have hp_path : t.reverse.IsPath := ((Walk.cons_isCycle_iff t hw).mp hc.isCycle).1.reverse
      have hp_mem : s(u, v) ∈ t.reverse.edges := by
        rw [Walk.edges_reverse, List.mem_reverse]; exact ht_mem
      cases hrev : t.reverse with
      | nil => simp [hrev] at hp_mem
      | @cons _ z _ hz q =>
        rw [hrev] at hp_path hp_mem
        have hu_not : u ∉ q.support := ((Walk.cons_isPath_iff hz q).mp hp_path).2
        simp only [Walk.edges_cons, List.mem_cons] at hp_mem
        rcases hp_mem with heq | hq_mem
        · rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
          · refine ⟨(Walk.cons hw t).reverse, hc.reverse, ?_⟩
            rw [Walk.reverse_cons, hrev, Walk.cons_append, Walk.snd_cons]
          · exact absurd rfl hz.ne
        · exact absurd (Walk.fst_mem_support_of_mem_edges q hq_mem) hu_not

private lemma boxProd_hamCycle_of_alternating_hamPath {m : ℕ} (hm : m % 4 = 2)
    (g : Fin 16 ≃ (Fin 4 → Bool))
    (hg : ∀ i : Fin 16, bsqBaseGraph.Adj (g i) (g (finCyclicSucc i)))
    {x y : Fin m → Bool} (Q : (balancedShuffleCube m hm).Walk x y)
    (hQ : Q.IsHamiltonian) :
    ∃ c₀ : (bsqBaseGraph □ balancedShuffleCube m hm).Walk (g 0, x) (g 0, x),
      c₀.IsHamiltonianCycle ∧
      (g 0, y) ∈ c₀.support ∧
      s((g 0, y), (g 1, y)) ∈ c₀.edges ∧
      ∀ {w₁ w₂ : Fin m → Bool}, s(w₁, w₂) ∈ Q.edges →
        s((g 0, w₁), (g 0, w₂)) ∈ c₀.edges := by
  let M : ℕ := Fintype.card (Fin m → Bool)
  have hM4 : 4 ≤ M := four_le_card_bsqVertex hm
  have hQ_len : Q.length = M - 1 := hQ.length_eq
  let a : Fin 16 → (Fin m → Bool) := fun i ↦ if Even i.val then x else y
  let b : Fin 16 → (Fin m → Bool) := fun i ↦ if Even i.val then y else x
  have hab : ∀ i : Fin 16, b i = a (finCyclicSucc i) := fun i ↦ alternating_fin16_succ x y i
  let P : ∀ i : Fin 16, (balancedShuffleCube m hm).Walk (a i) (b i) := fun i ↦
    if h : Even i.val then
      Q.copy (by simp [a, h]) (by simp [b, h])
    else
      Q.reverse.copy (by simp [a, h]) (by simp [b, h])
  have hP_path : ∀ i : Fin 16, (P i).IsPath := fun i ↦ by
    by_cases h : Even i.val <;> simp [P, h, hQ.isPath, hQ.isPath.reverse]
  have hP_len : ∀ i : Fin 16, (P i).length = M - 1 := fun i ↦ by
    by_cases h : Even i.val <;> simp [P, h, hQ_len]
  have ha0 : a 0 = x := by simp [a]
  have hb0 : b 0 = y := by simp [b]
  obtain ⟨c₀', hc₀'_cyc, hc₀'_len, hc₀'_supp, hc₀'_edge, hc₀'_br⟩ :=
    boxProd_cycle_of_paths g (by decide) hg a b hab P hP_path
      (fun i ↦ by rw [hP_len i]; omega)
  let c₀ : (bsqBaseGraph □ balancedShuffleCube m hm).Walk (g 0, x) (g 0, x) :=
    c₀'.copy (by rw [ha0]) (by rw [ha0])
  have hcard_prod : Fintype.card ((Fin 4 → Bool) × (Fin m → Bool)) = 16 * M := by simp [M]
  have hc₀_len : c₀.length = Fintype.card ((Fin 4 → Bool) × (Fin m → Bool)) := by
    rw [Walk.length_copy, hc₀'_len, hcard_prod]
    simp only [hP_len, sum_const, card_fin, smul_eq_mul]
    omega
  have hc₀_ham : c₀.IsHamiltonianCycle :=
    Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
      ⟨(Walk.isCycle_copy c₀' _).mpr hc₀'_cyc, hc₀_len⟩
  refine ⟨c₀, hc₀_ham, ?_, ?_, ?_⟩
  · rw [Walk.support_copy, ← hb0]
    exact hc₀'_supp 0 (P 0).end_mem_support
  · rw [Walk.edges_copy]
    have hbr0 := hc₀'_br 0
    have hsucc0 : finCyclicSucc (0 : Fin 16) = 1 := by decide
    rwa [hb0, hsucc0] at hbr0
  · intro w₁ w₂ hw
    rw [Walk.edges_copy]
    have hP0_edges : (P 0).edges = Q.edges := by simp [P]
    exact hc₀'_edge 0 (hP0_edges.symm ▸ hw)

private lemma exists_bipancyclic_fiber_paths {m : ℕ} (hm : m % 4 = 2)
    {u' v' : Fin m → Bool} (hadj : (balancedShuffleCube m hm).Adj u' v')
    {ℓ₀ M t : ℕ}
    (P₀ : (balancedShuffleCube m hm).Walk u' v') (hP₀_path : P₀.IsPath)
    (hP₀_len : P₀.length = ℓ₀ - 1)
    (H_uv : (balancedShuffleCube m hm).Walk u' v') (hH_path : H_uv.IsPath)
    (hH_len : H_uv.length = M - 1) :
    let a : Fin 16 → (Fin m → Bool) := fun i ↦ if Even i.val then u' else v'
    let b : Fin 16 → (Fin m → Bool) := fun i ↦ if Even i.val then v' else u'
    ∃ P : ∀ i : Fin 16, (balancedShuffleCube m hm).Walk (a i) (b i),
      (∀ i : Fin 16, (P i).IsPath) ∧
      (P 0).length = ℓ₀ - 1 ∧
      ∀ j : Fin 15, (P j.succ).length = if j.val + 1 ≤ t then M - 1 else 1 := by
  intro a b
  have huv' : u' ≠ v' := hadj.ne
  let P : ∀ i : Fin 16, (balancedShuffleCube m hm).Walk (a i) (b i) := fun i ↦
    if h0 : i = 0 then
      P₀.copy (by subst h0; simp [a]) (by subst h0; simp [b])
    else if i.val ≤ t then
      if hev : Even i.val then
        H_uv.copy (by simp [a, hev]) (by simp [b, hev])
      else
        H_uv.reverse.copy (by simp [a, hev]) (by simp [b, hev])
    else
      if hev : Even i.val then
        (Walk.cons hadj .nil).copy (by simp [a, hev]) (by simp [b, hev])
      else
        (Walk.cons hadj.symm .nil).copy (by simp [a, hev]) (by simp [b, hev])
  refine ⟨P, ?_, by simp [P, hP₀_len], ?_⟩
  · intro i
    by_cases h0 : i = 0
    · simp [P, h0, hP₀_path]
    · by_cases hle_t : i.val ≤ t
      · by_cases hev : Even i.val <;> simp [P, h0, hle_t, hev, hH_path, hH_path.reverse]
      · by_cases hev : Even i.val <;> simp [P, h0, hle_t, hev, huv', huv'.symm]
  · intro j
    have h0 : j.succ ≠ 0 := Fin.succ_ne_zero j
    by_cases hle_t : j.val + 1 ≤ t
    · by_cases hev : Even (j.val + 1) <;> simp [P, h0, hle_t, hev, hH_len]
    · by_cases hev : Even (j.val + 1) <;> simp [P, h0, hle_t, hev]

end Helpers

/-! ### Main theorems for $BSQ_n$ -/

section MainTheorems

/-- Every edge `{u, v}` of `balancedShuffleCube n hn` (`n ≥ 6`, `n % 4 = 2`) lies on a simple
cycle of length `32` that contains exactly one edge in each $(n - 4)$-dimensional subcube
`bsqSubcubeSet n _ p`. -/
theorem balancedShuffleCube_exists_thirtyTwo_cycle_of_adj {n : ℕ} (hn : n % 4 = 2) (hn6 : 6 ≤ n)
    {u v : Fin n → Bool} (hadj : (balancedShuffleCube n hn).Adj u v) :
    ∃ c : (balancedShuffleCube n hn).Walk u u,
      c.IsCycle ∧ c.length = 32 ∧ s(u, v) ∈ c.edges ∧
        ∀ p : Fin 4 → Bool, (c.edges.toFinset ∩ bsqSubcubeEdgeFinset n hn hn6 p).card = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have hm : m % 4 = 2 := by omega
  let iso := balancedShuffleCubeAddFourIso hm
  have hadj_box : (bsqBaseGraph □ balancedShuffleCube m hm).Adj (iso u) (iso v) :=
    iso.map_adj_iff.mpr hadj
  rcases boxProd_adj.mp hadj_box with ⟨hpq, hs⟩ | ⟨huv', hp⟩
  · let p₀ := (iso u).1
    let q₀ := (iso v).1
    let s' := (iso u).2
    obtain ⟨t', ht'⟩ := exists_adj_balancedShuffleCube hm s'
    obtain ⟨g, hg0, hg1, hg⟩ := exists_fin_equiv_bsqBaseGraph_of_adj hpq
    obtain ⟨c₀, hc₀_cyc, hc₀_len, hs'_supp, hedges_eq⟩ :=
      boxProd_thirtyTwo_cycle_of_alternating hm g hg ht'
    have hs'_supp' : iso u ∈ c₀.support := by
      have heq : (g 0, s') = iso u := Prod.ext hg0 rfl
      rwa [← heq]
    let c' := c₀.rotate (iso u) hs'_supp'
    have hc'_cyc : c'.IsCycle := (Walk.isCycle_rotate hs'_supp').mpr hc₀_cyc
    have hc'_len : c'.length = 32 := by rw [Walk.length_rotate, hc₀_len]
    have hc'_edges : c'.edges.toFinset = c₀.edges.toFinset := by
      ext e
      simp only [List.mem_toFinset]
      exact (Walk.rotate_edges c₀ (iso u) hs'_supp').perm.mem_iff
    have huv_mem : s(iso u, iso v) ∈ c'.edges := by
      rw [← List.mem_toFinset, hc'_edges, hedges_eq]
      refine mem_union_right _ (mem_image.mpr ⟨0, mem_univ 0, ?_⟩)
      dsimp only
      have hsucc0 : finCyclicSucc (0 : Fin 16) = 1 := by decide
      have hb0 : (if Even (0 : Fin 16).val then s' else t') = s' := by simp
      rw [hb0, hsucc0, hg0, hg1]
      exact congrArg₂ (fun x y ↦ s(x, y)) (Prod.ext rfl rfl) (Prod.ext rfl hs)
    exact transport_thirtyTwo_cycle_from_boxProd hm g
      (fun i ↦ if Even i.val then t' else s') (fun i ↦ if Even i.val then s' else t')
      c' hc'_cyc hc'_len huv_mem (hc'_edges.trans hedges_eq)
  · let p₀ := (iso u).1
    let u' := (iso u).2
    let v' := (iso v).2
    obtain ⟨g, hg0, hg⟩ := exists_fin_equiv_bsqBaseGraph_at p₀
    obtain ⟨c₀, hc₀_cyc, hc₀_len, _, hedges_eq⟩ :=
      boxProd_thirtyTwo_cycle_of_alternating hm g hg huv'
    have hstart : (g 0, u') = iso u := Prod.ext hg0 rfl
    let c' := c₀.copy hstart hstart
    have hc'_cyc : c'.IsCycle := (Walk.isCycle_copy _ _).mpr hc₀_cyc
    have hc'_len : c'.length = 32 := by rw [Walk.length_copy, hc₀_len]
    have hc'_edges : c'.edges.toFinset = c₀.edges.toFinset := by
      ext e; simp [c', Walk.edges_copy]
    have huv_mem : s(iso u, iso v) ∈ c'.edges := by
      rw [← List.mem_toFinset, hc'_edges, hedges_eq]
      refine mem_union_left _ (mem_image.mpr ⟨0, mem_univ 0, ?_⟩)
      dsimp only
      have ha0 : (if Even (0 : Fin 16).val then (iso u).2 else (iso v).2) = u' := by simp [u']
      have hb0 : (if Even (0 : Fin 16).val then (iso v).2 else (iso u).2) = v' := by simp [v']
      rw [ha0, hb0, hg0]
      exact congrArg₂ (fun x y ↦ s(x, y)) (Prod.ext rfl rfl) (Prod.ext hp rfl)
    exact transport_thirtyTwo_cycle_from_boxProd hm g
      (fun i ↦ if Even i.val then u' else v') (fun i ↦ if Even i.val then v' else u')
      c' hc'_cyc hc'_len huv_mem (hc'_edges.trans hedges_eq)

/-- Every adjacent pair `(u, v)` in the $n$-dimensional balanced shuffle-cube $BSQ_n$
(`n % 4 = 2`) extends to a Hamiltonian cycle based at `u` whose first step traverses `u` to `v`. -/
theorem balancedShuffleCube_exists_isHamiltonianCycle_snd_eq {n : ℕ} (hn : n % 4 = 2)
    {u v : Fin n → Bool} (hadj : (balancedShuffleCube n hn).Adj u v) :
    ∃ c : (balancedShuffleCube n hn).Walk u u, c.IsHamiltonianCycle ∧ c.snd = v := by
  revert u v hadj
  refine nat_mod_four_eq_two_rec
    (P := fun k hk ↦ ∀ {u v : Fin k → Bool}, (balancedShuffleCube k hk).Adj u v →
      ∃ c : (balancedShuffleCube k hk).Walk u u, c.IsHamiltonianCycle ∧ c.snd = v)
    (fun hadj ↦ balancedShuffleCube_two_every_edge_in_hamiltonianCycle (by decide) hadj)
    ?_ n hn
  intro m hm ihm u v hadj
  let M : ℕ := Fintype.card (Fin m → Bool)
  have hM4 : 4 ≤ M := four_le_card_bsqVertex hm
  let iso := balancedShuffleCubeAddFourIso hm
  have hadj_box : (bsqBaseGraph □ balancedShuffleCube m hm).Adj (iso u) (iso v) :=
    iso.map_adj_iff.mpr hadj
  have hcard_eq :
      Fintype.card (Fin (m + 4) → Bool) = Fintype.card ((Fin 4 → Bool) × (Fin m → Bool)) :=
    Fintype.card_congr iso.toEquiv
  suffices hbox :
      ∃ c' : (bsqBaseGraph □ balancedShuffleCube m hm).Walk (iso u) (iso u),
        c'.IsHamiltonianCycle ∧ s(iso u, iso v) ∈ c'.edges by
    obtain ⟨c', hc'_ham, huv_mem⟩ := hbox
    let c_u : (balancedShuffleCube (m + 4) (by omega)).Walk u u :=
      (c'.map iso.symm.toHom).copy (iso.symm_apply_apply u) (iso.symm_apply_apply u)
    have hc_u_cyc : c_u.IsCycle :=
      (Walk.isCycle_copy _ _).mpr (hc'_ham.isCycle.map iso.symm.injective)
    have hc_u_len : c_u.length = Fintype.card (Fin (m + 4) → Bool) := by
      rw [Walk.length_copy, Walk.length_map, hc'_ham.length_eq, hcard_eq]
    have hc_u_ham : c_u.IsHamiltonianCycle :=
      Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hc_u_cyc, hc_u_len⟩
    have huv_c_u : s(u, v) ∈ c_u.edges := by
      rw [Walk.edges_copy, Walk.edges_map, List.mem_map]
      exact ⟨s(iso u, iso v), huv_mem, by simp [iso]⟩
    exact exists_isHamiltonianCycle_snd_eq_of_mem_edges hc_u_ham huv_c_u
  rcases boxProd_adj.mp hadj_box with ⟨hpq, hs⟩ | ⟨huv', hp⟩
  · let s' := (iso u).2
    obtain ⟨t', ht'⟩ := exists_adj_balancedShuffleCube hm s'
    obtain ⟨C₀, hC₀_ham, hC₀_snd⟩ := ihm ht'
    let H_ts : (balancedShuffleCube m hm).Walk t' s' :=
      C₀.tail.reverse.copy rfl hC₀_snd
    have hH_ts_ham : H_ts.IsHamiltonian := by
      rw [Walk.isHamiltonian_copy, Walk.isHamiltonian_iff_isPath_and_length_eq]
      refine ⟨hC₀_ham.isCycle.isPath_tail.reverse, ?_⟩
      rw [Walk.length_reverse, Walk.length_tail, hC₀_ham.length_eq]
    obtain ⟨g, hg0, hg1, hg⟩ := exists_fin_equiv_bsqBaseGraph_of_adj hpq
    obtain ⟨c₀, hc₀_ham, hs'_supp, hbr0, _⟩ :=
      boxProd_hamCycle_of_alternating_hamPath hm g hg H_ts hH_ts_ham
    have hu_supp : iso u ∈ c₀.support := by
      have heq : (g 0, s') = iso u := Prod.ext hg0 rfl
      rwa [← heq]
    let c' := c₀.rotate (iso u) hu_supp
    have hc'_ham : c'.IsHamiltonianCycle :=
      Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
        ⟨(Walk.isCycle_rotate hu_supp).mpr hc₀_ham.isCycle,
          by rw [Walk.length_rotate, hc₀_ham.length_eq]⟩
    refine ⟨c', hc'_ham, (Walk.rotate_edges c₀ (iso u) hu_supp).perm.mem_iff.mpr ?_⟩
    have hu_eq : (g 0, s') = iso u := Prod.ext hg0 rfl
    have hv_eq : (g 1, s') = iso v := Prod.ext hg1 hs
    rw [← hu_eq, ← hv_eq]
    exact hbr0
  · let p₀ := (iso u).1
    let u' := (iso u).2
    let v' := (iso v).2
    obtain ⟨C₀, hC₀_ham, hC₀_snd⟩ := ihm huv'
    let P₀ : (balancedShuffleCube m hm).Walk u' C₀.penultimate := C₀.dropLast
    have hC₀_len : C₀.length = M := hC₀_ham.length_eq
    have hP₀_len : P₀.length = M - 1 := by
      have hconcat := Walk.concat_dropLast (C₀.adj_penultimate hC₀_ham.not_nil)
      have hlen_c := congrArg Walk.length hconcat
      rw [Walk.length_concat, hC₀_len] at hlen_c
      dsimp only [P₀]
      omega
    have hP₀_ham : P₀.IsHamiltonian :=
      Walk.isHamiltonian_iff_isPath_and_length_eq.mpr
        ⟨hC₀_ham.isCycle.isPath_dropLast, hP₀_len⟩
    have huv'_P₀ : s(u', v') ∈ P₀.edges := by
      dsimp only [P₀]
      cases hC : C₀ with
      | nil => rw [hC] at hC₀_len; simp at hC₀_len; omega
      | @cons _ w₁ _ h1 t1 =>
        have hw₁ : w₁ = v' := by simpa [hC] using hC₀_snd
        subst hw₁
        have ht1_nn : ¬ t1.Nil := by
          rw [← Walk.length_eq_zero_iff]
          intro h0
          rw [hC, Walk.length_cons, h0] at hC₀_len
          omega
        rw [Walk.dropLast_cons_of_not_nil h1 t1 ht1_nn, Walk.edges_cons]
        exact List.mem_cons_self
    obtain ⟨g, hg0, hg⟩ := exists_fin_equiv_bsqBaseGraph_at p₀
    obtain ⟨c₀, hc₀_ham, _, _, hedge0⟩ :=
      boxProd_hamCycle_of_alternating_hamPath hm g hg P₀ hP₀_ham
    have hstart : (g 0, u') = iso u := Prod.ext hg0 rfl
    let c' := c₀.copy hstart hstart
    have hc'_ham : c'.IsHamiltonianCycle :=
      Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
        ⟨(Walk.isCycle_copy c₀ hstart).mpr hc₀_ham.isCycle,
          by rw [Walk.length_copy, hc₀_ham.length_eq]⟩
    refine ⟨c', hc'_ham, ?_⟩
    rw [Walk.edges_copy]
    have hu_eq : (g 0, u') = iso u := Prod.ext hg0 rfl
    have hv_eq : (g 0, v') = iso v := Prod.ext (hg0.trans hp) rfl
    rw [← hu_eq, ← hv_eq]
    exact hedge0 huv'_P₀

/-- Every edge `{u, v}` of the $n$-dimensional balanced shuffle-cube $BSQ_n$ (`n % 4 = 2`) lies on
a Hamiltonian cycle based at `u`. -/
theorem balancedShuffleCube_exists_isHamiltonianCycle_of_adj {n : ℕ} (hn : n % 4 = 2)
    {u v : Fin n → Bool} (hadj : (balancedShuffleCube n hn).Adj u v) :
    ∃ c : (balancedShuffleCube n hn).Walk u u,
      c.IsHamiltonianCycle ∧ s(u, v) ∈ c.edges := by
  obtain ⟨c, hc, hsnd⟩ := balancedShuffleCube_exists_isHamiltonianCycle_snd_eq hn hadj
  refine ⟨c, hc, ?_⟩
  cases c with
  | nil => exact absurd Walk.Nil.nil hc.not_nil
  | @cons _ w _ hw t =>
    have hwv : w = v := (Walk.snd_cons t hw).symm.trans hsnd
    subst hwv
    exact List.mem_cons_self

/-- Every edge `e` in the edge set of `balancedShuffleCube n hn` (`n % 4 = 2`) is contained in a
Hamiltonian cycle of `balancedShuffleCube n hn`. -/
theorem balancedShuffleCube_exists_isHamiltonianCycle_of_mem_edgeSet {n : ℕ} (hn : n % 4 = 2)
    {e : Sym2 (Fin n → Bool)} (he : e ∈ (balancedShuffleCube n hn).edgeSet) :
    ∃ (u : Fin n → Bool) (c : (balancedShuffleCube n hn).Walk u u),
      c.IsHamiltonianCycle ∧ e ∈ c.edges := by
  induction e using Sym2.ind with
  | h u v =>
    obtain ⟨c, hc, hmem⟩ :=
      balancedShuffleCube_exists_isHamiltonianCycle_of_adj hn
        ((balancedShuffleCube n hn).mem_edgeSet.mp he)
    exact ⟨u, c, hc, hmem⟩

/-- Base vertex-bipancyclicity of the $6$-dimensional balanced shuffle-cube $BSQ_6$. -/
theorem balancedShuffleCube_six_isVertexBipancyclic (hn : 6 % 4 = 2) :
    (balancedShuffleCube 6 hn).IsVertexBipancyclic :=
  ((balancedShuffleCube_isVertexTransitive hn).isVertexBipancyclic_iff_at
    (bsqZeroVertex 6)).mpr
    ⟨isBipartite_balancedShuffleCube hn,
      fun _ h4 hℓ heven ↦ balancedShuffleCube_six_exists_cycle_at_zero hn h4 hℓ heven⟩

/-- Every $n$-dimensional balanced shuffle-cube $BSQ_n$ (`n % 4 = 2`, hence `2 ≤ n`) is
vertex-bipancyclic. -/
theorem balancedShuffleCube_isVertexBipancyclic {n : ℕ} (hn : n % 4 = 2) :
    (balancedShuffleCube n hn).IsVertexBipancyclic := by
  refine nat_mod_four_eq_two_two_six_rec
    (P := fun k hk ↦ (balancedShuffleCube k hk).IsVertexBipancyclic)
    (balancedShuffleCube_two_isVertexBipancyclic (by decide))
    (balancedShuffleCube_six_isVertexBipancyclic (by decide)) ?_ n hn
  intro m hm hm6 ihm
  rw [Iso.isVertexBipancyclic_iff (balancedShuffleCubeAddFourIso hm)]
  refine ⟨isBipartite_boxProd isBipartite_bsqBaseGraph ihm.isBipartite, ?_⟩
  rintro ⟨p₀, u'⟩ ℓ h4 hℓ heven
  obtain ⟨M, hM_eq⟩ : ∃ M : ℕ, Fintype.card (Fin m → Bool) = M := ⟨_, rfl⟩
  have hM64 : 64 ≤ M := hM_eq ▸ sixty_four_le_card_bsqVertex hm6
  have hM_even : Even M := hM_eq ▸ even_card_bsqVertex hm
  have hcard_prod : Fintype.card ((Fin 4 → Bool) × (Fin m → Bool)) = 16 * M := by
    rw [Fintype.card_prod, hM_eq]; simp
  rw [hcard_prod] at hℓ
  by_cases hle : ℓ ≤ M
  · obtain ⟨c, hc, hclen⟩ := ihm.2 u' ℓ h4 (hM_eq.symm ▸ hle) heven
    let emb := bsqBaseGraph.boxProdRight (balancedShuffleCube m hm) p₀
    have hlen' : (c.map emb.toHom).length = ℓ := by rw [Walk.length_map, hclen]
    exact ⟨c.map emb.toHom, hc.map emb.injective, hlen'⟩
  · obtain ⟨k₁, hk₁⟩ := heven
    obtain ⟨k₂, hk₂⟩ := hM_even
    have hMlt : M + 2 ≤ ℓ := by omega
    let t : ℕ := (ℓ - 34) / (M - 2)
    let rem : ℕ := (ℓ - 34) % (M - 2)
    let ℓ₀ : ℕ := 4 + rem
    let q : ℕ := (k₂ - 1) * t
    have hM2_pos : 0 < M - 2 := by omega
    have hrem_lt : rem < M - 2 := Nat.mod_lt (ℓ - 34) hM2_pos
    have hdiv_mod : (M - 2) * t + rem = ℓ - 34 := Nat.div_add_mod (ℓ - 34) (M - 2)
    have hmul_even : (M - 2) * t = 2 * q := by
      rw [show M - 2 = 2 * (k₂ - 1) by omega, Nat.mul_assoc]
    have hℓ₀_ge : 4 ≤ ℓ₀ := by omega
    have hℓ₀_le : ℓ₀ ≤ Fintype.card (Fin m → Bool) := by omega
    have hℓ₀_even : Even ℓ₀ := Nat.even_iff.mpr (by omega)
    have ht_le : t ≤ 15 := by
      have hdiv_lt : (ℓ - 34) / (M - 2) < 16 :=
        (Nat.div_lt_iff_lt_mul hM2_pos).mpr (by omega)
      omega
    have hℓ_eq : ℓ = ℓ₀ + 30 + t * (M - 2) := by
      have : t * (M - 2) = (M - 2) * t := Nat.mul_comm t (M - 2)
      omega
    obtain ⟨c₀, hc₀, hc₀_len⟩ := ihm.2 u' ℓ₀ hℓ₀_ge hℓ₀_le hℓ₀_even
    let v' : Fin m → Bool := c₀.snd
    have hadj : (balancedShuffleCube m hm).Adj u' v' := c₀.adj_snd hc₀.not_nil
    let P₀ : (balancedShuffleCube m hm).Walk u' v' := c₀.tail.reverse
    have hP₀_path : P₀.IsPath := hc₀.isPath_tail.reverse
    have hP₀_len : P₀.length = ℓ₀ - 1 := by
      rw [Walk.length_reverse, Walk.length_tail, hc₀_len]
    obtain ⟨C_ham, hC_ham, hC_snd⟩ := balancedShuffleCube_exists_isHamiltonianCycle_snd_eq hm hadj
    let H_uv : (balancedShuffleCube m hm).Walk u' v' := C_ham.tail.reverse.copy rfl hC_snd
    have hH_path : H_uv.IsPath := (Walk.isPath_copy _ _ _).mpr hC_ham.isCycle.isPath_tail.reverse
    have hH_len : H_uv.length = M - 1 := by
      rw [Walk.length_copy, Walk.length_reverse, Walk.length_tail, hC_ham.length_eq, hM_eq]
    obtain ⟨g, hg0, hg⟩ := exists_fin_equiv_bsqBaseGraph_at p₀
    let a : Fin 16 → (Fin m → Bool) := fun i ↦ if Even i.val then u' else v'
    let b : Fin 16 → (Fin m → Bool) := fun i ↦ if Even i.val then v' else u'
    have hab : ∀ i : Fin 16, b i = a (finCyclicSucc i) := fun i ↦ alternating_fin16_succ u' v' i
    obtain ⟨P, hP_path, hP0_len_eq, hPsucc_len⟩ :=
      exists_bipancyclic_fiber_paths hm hadj P₀ hP₀_path hP₀_len H_uv hH_path hH_len (t := t)
    have hP_len_pos : ∀ i : Fin 16, 1 ≤ (P i).length := by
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
    have hsum15 : (∑ j : Fin 15, (P j.succ).length) = t * (M - 1) + (15 - t) := by
      calc (∑ j : Fin 15, (P j.succ).length)
        _ = ∑ j : Fin 15, (if j.val + 1 ≤ t then M - 1 else 1) :=
            sum_congr rfl fun j _ ↦ hPsucc_len j
        _ = ∑ k ∈ range 15, (if k + 1 ≤ t then M - 1 else 1) :=
            Fin.sum_univ_eq_sum_range (fun k ↦ if k + 1 ≤ t then M - 1 else 1) 15
        _ = ∑ k ∈ range (t + (15 - t)), (if k + 1 ≤ t then M - 1 else 1) := by
            rw [Nat.add_sub_of_le ht_le]
        _ = (∑ k ∈ range t, (if k + 1 ≤ t then M - 1 else 1)) +
              (∑ k ∈ range (15 - t), (if (t + k) + 1 ≤ t then M - 1 else 1)) :=
            Finset.sum_range_add (fun k ↦ if k + 1 ≤ t then M - 1 else 1) t (15 - t)
        _ = (∑ _k ∈ range t, (M - 1)) + (∑ _k ∈ range (15 - t), 1) := by
            congr 1
            · refine sum_congr rfl fun k hk ↦ ?_
              rw [mem_range] at hk
              simp [show k + 1 ≤ t by omega]
            · refine sum_congr rfl fun k _ ↦ ?_
              simp [show ¬ (t + k + 1 ≤ t) by omega]
        _ = t * (M - 1) + (15 - t) := by
            rw [sum_const, card_range, smul_eq_mul, sum_const, card_range, smul_eq_mul, mul_one]
    have hmul : t * (M - 1) = t * (M - 2) + t := by
      calc t * (M - 1) = t * ((M - 2) + 1) := by congr 1; omega
        _ = t * (M - 2) + t * 1 := Nat.mul_add t (M - 2) 1
        _ = t * (M - 2) + t := by rw [mul_one]
    rw [hsum15, hmul]
    omega

end MainTheorems

end Papers.arxiv_2409_14015
