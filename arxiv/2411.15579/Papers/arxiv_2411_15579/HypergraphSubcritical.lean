module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Gao, Xizhi Liu, Jie Ma, Oleg Pikhurko,
   "Phase Transition of Degenerate Turán Problems in \(p\)-Norms", arXiv:2411.15579,
   https://arxiv.org/abs/2411.15579, DOI: https://doi.org/10.1137/25m1738401. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.SemibipartiteHypergraphTuran
public import Papers.arxiv_2411_15579.Regularization

import PaperLib.Combinatorics.ExtremalGraphTheory.ZarankiewiczBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Subcritical Regime and Semibipartite Turán Wrappers for Hypergraph $p$-Norms

This module formalizes the external Turán wrappers from Section 2, the `r = 2` asymmetric
Kővári–Sós–Turán helper enabling
uniform handling of `r ≥ 2`, and the subcritical `p`-norm Turán bounds from Section 4 of
`arXiv:2411.15579` (*Phase transition of
degenerate Turán problems in $p$-norms* by Jun Gao, Xizhi Liu, Jie Ma, and Oleg Pikhurko), proved
under standard Lean axioms inside `namespace Papers.arxiv_2411_15579`.

## Main declarations

- `thm_erdos_exponent`, `prop_hypergraph_kst_zaran`: paper-level wrappers for Erdős's 1964
  power-saving Turán theorem and the semibipartite Kővári–Sós–Turán
  bound.
- `card_edges_semibipartite_two_completeMultipartite_le`,
  `card_edges_semibipartite_completeMultipartite_le_all`: asymmetric Kővári–Sós–Turán upper
  bounds for `2`-uniform and general `r ≥ 2` semibipartite hypergraphs.
- `prop_r_graph_small_p`, `prop_r_graph_small_p_theta`: subcritical `p < 1 / (r - 1 - α)` upper
  and matching `Θ` bounds.

## Source correspondence

- `arXiv-version.tex`:
  - `\label{THM:Erdos-exponent}` (`lines 543–549`): `thm_erdos_exponent`.
  - `\label{PROP:hypergraph-KST-Zaran}` (`lines 591–598`): `prop_hypergraph_kst_zaran`.
  - `\label{PROP:r-graph-small-p}` (`lines 970–996`): `prop_r_graph_small_p`,
    `prop_r_graph_small_p_theta`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_15579

open Finset Filter TauCeti

/-! ### Section 2 wrappers and unified semibipartite Kővári–Sós–Turán helper -/

section ExternalWrappers

/-- Erdős's 1964 power-saving Turán bound: for `2 ≤ r` and every Turán-degenerate family `ℱ` of
`r`-uniform hypergraphs, there exists `δ > 0` such that `ex(n, ℱ) = O(n ^ (r - δ))`. -/
theorem thm_erdos_exponent {r : ℕ} (hr : 2 ≤ r)
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    (hdeg : UniformHypergraph.IsTuranDegenerate r ℱ) :
    ∃ δ : ℝ, 0 < δ ∧
      (fun n : ℕ ↦ (UniformHypergraph.turanNumber r ℱ n : ℝ)) =O[Filter.atTop]
        fun n : ℕ ↦ (n : ℝ) ^ ((r : ℝ) - δ) := by
  rcases UniformHypergraph.exists_turanNumber_le_rpow_of_isTuranDegenerate hr hdeg with
    ⟨δ, hδ, C, _, hb⟩
  refine ⟨δ, hδ, Asymptotics.isBigO_iff.mpr ⟨C, Eventually.of_forall fun n ↦ ?_⟩⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  exact hb n

/-- Semibipartite Turán upper bound for complete `r`-partite `r`-uniform hypergraphs with `r ≥ 3`
and nonempty parts `s i ≥ 1`. -/
theorem prop_hypergraph_kst_zaran {r : ℕ} (hr : 3 ≤ r) {s : Fin r → ℕ} (hs : ∀ i, 1 ≤ s i)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (UniformHypergraph.semibipartiteTuranNumber r m n
        (UniformHypergraph.singletonFamily (UniformHypergraph.completeMultipartite s)) : ℝ) ≤
      (((∑ i : Fin (r - 1), s ⟨i.1 + 1, by omega⟩) - (r - 1) : ℕ) : ℝ) ^
          ((1 : ℝ) / (s ⟨0, by omega⟩ : ℝ)) / ((r - 1 : ℕ) : ℝ) *
        (m : ℝ) *
        (n : ℝ) ^ ((r - 1 : ℝ) - 1 / (∏ i : Fin (r - 1), (s ⟨i.1, by omega⟩ : ℝ))) +
      ((s ⟨0, by omega⟩ - 1 : ℕ) : ℝ) * (n.choose (r - 1) : ℝ) :=
  UniformHypergraph.semibipartiteTuranNumber_completeMultipartite_le hr hs hm hn

private lemma sum_degree_eq_sum_card_inter {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) (U : Finset V) :
    ∑ u ∈ U, H.degree u = ∑ e ∈ H.edges, #(e ∩ U) := by
  have h1 : ∀ u ∈ U, H.degree u = ∑ e ∈ H.edges, if u ∈ e then 1 else 0 := fun u _ ↦ by
    rw [UniformHypergraph.degree_def, UniformHypergraph.incEdges_def, card_eq_sum_ones, sum_filter]
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [inter_comm, ← filter_mem_eq_inter, card_eq_sum_ones, sum_filter]

private lemma card_edges_eq_sum_degree_semibipartite {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {U W : Finset V} {S : UniformHypergraph r V} (hsb : S.IsSemibipartite U W) :
    #S.edges = ∑ u ∈ U, S.degree u := by
  rw [sum_degree_eq_sum_card_inter, card_eq_sum_ones]
  exact sum_congr rfl fun e he ↦ ((UniformHypergraph.isSemibipartite_iff.mp hsb).2.2 e he).symm

/-- Asymmetric Kővári–Sós–Turán upper bound for a `2`-uniform hypergraph `S` that is semibipartite
on `(U, W)` and contains no embedded copy of `K^{(2)}_{s_0, s_1}`. -/
theorem card_edges_semibipartite_two_completeMultipartite_le
    {s : Fin 2 → ℕ} (hs : ∀ i, 1 ≤ s i)
    {V : Type*} [Fintype V] [DecidableEq V] {U W : Finset V}
    {S : UniformHypergraph 2 V} (hsb : S.IsSemibipartite U W)
    (hfree : ¬ (UniformHypergraph.completeMultipartite s).Embeds S) :
    (#S.edges : ℝ) ≤
      ((s 1 : ℝ) - 1) ^ ((1 : ℝ) / (s 0 : ℝ)) * (#U : ℝ) *
          (#W : ℝ) ^ (1 - (1 : ℝ) / (s 0 : ℝ)) +
        ((s 0 : ℝ) - 1) * (#W : ℝ) := by
  classical
  rcases UniformHypergraph.isSemibipartite_iff.mp hsb with ⟨hdisj, hunion, hcap⟩
  let G : SimpleGraph (↥U ⊕ ↥W) :=
    { Adj := fun x y ↦ match x, y with
        | .inl u, .inr w => ({u.1, w.1} : Finset V) ∈ S.edges
        | .inr w, .inl u => ({u.1, w.1} : Finset V) ∈ S.edges
        | _, _ => False
      symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
      loopless := ⟨fun x h ↦ by cases x <;> exact h⟩ }
  have hG_le : G ≤ completeBipartiteGraph ↥U ↥W := by
    intro x y h; cases x <;> cases y <;> simp_all [G, completeBipartiteGraph]
  let π : ↥U ⊕ ↥W → V := Sum.elim Subtype.val Subtype.val
  have hπ_inj : Function.Injective π := by
    rintro (u₁ | w₁) (u₂ | w₂) hEq
    · exact congrArg Sum.inl (Subtype.ext hEq)
    · have hEq' : u₁.1 = w₂.1 := hEq
      exact False.elim (Finset.disjoint_left.mp hdisj u₁.2 (hEq' ▸ w₂.2))
    · have hEq' : u₂.1 = w₁.1 := hEq.symm
      exact False.elim (Finset.disjoint_left.mp hdisj u₂.2 (hEq' ▸ w₁.2))
    · exact congrArg Sum.inr (Subtype.ext hEq)
  have hG_edge : ∀ {x y : ↥U ⊕ ↥W}, G.Adj x y → ({π x, π y} : Finset V) ∈ S.edges := by
    rintro (u | w) (u' | w') hadj
    · exact False.elim hadj
    · exact hadj
    · rw [pair_comm]; exact hadj
    · exact False.elim hadj
  have hG_free : (completeBipartiteGraph (Fin (s 0)) (Fin (s 1))).Free G := by
    rintro ⟨f⟩; apply hfree
    rw [UniformHypergraph.embeds_completeMultipartite_iff]
    let φ : (Σ i : Fin 2, Fin (s i)) → V := fun p ↦
      if h : p.1 = 0 then π (f (.inl (h ▸ p.2)))
      else π (f (.inr ((show p.1 = 1 from Fin.ext (by have := p.1.isLt; omega)) ▸ p.2)))
    have hφ0 : ∀ j : Fin (s 0), φ ⟨0, j⟩ = π (f (.inl j)) := fun j ↦ by simp [φ]
    have hφ1 : ∀ j : Fin (s 1), φ ⟨1, j⟩ = π (f (.inr j)) := fun j ↦ by simp [φ]
    have hφ_inj : Function.Injective φ := by
      rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hEq
      fin_cases i₁ <;> fin_cases i₂ <;> simp only [Fin.zero_eta, Fin.mk_one, hφ0, hφ1] at hEq
      · cases Sum.inl.inj (f.injective (hπ_inj hEq)); rfl
      · cases f.injective (hπ_inj hEq)
      · cases f.injective (hπ_inj hEq)
      · cases Sum.inr.inj (f.injective (hπ_inj hEq)); rfl
    refine ⟨φ, hφ_inj, fun g ↦ ?_⟩
    have hpair := hG_edge (f.toHom.map_adj (by simp [completeBipartiteGraph] :
      (completeBipartiteGraph (Fin (s 0)) (Fin (s 1))).Adj (.inl (g 0)) (.inr (g 1))))
    have himg : (univ.image fun i : Fin 2 ↦ φ ⟨i, g i⟩) =
        ({π (f (.inl (g 0))), π (f (.inr (g 1)))} : Finset V) := by
      ext z
      simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton, Fin.exists_fin_two]
      rw [hφ0, hφ1]; tauto
    rwa [himg]
  have hdeg_eq : ∀ u : ↥U, G.degree (.inl u) = S.degree u.1 := fun u ↦ by
    rw [← G.card_neighborFinset_eq_degree, UniformHypergraph.degree_def]
    refine card_bij (fun x _ ↦ ({u.1, π x} : Finset V))
      (fun x hx ↦ UniformHypergraph.mem_incEdges_iff.mpr
        ⟨hG_edge ((G.mem_neighborFinset _ _).mp hx), mem_insert_self _ _⟩)
      ?_ ?_
    · intro x hx y hy hEq
      have hax := (G.mem_neighborFinset _ _).mp hx
      have hay := (G.mem_neighborFinset _ _).mp hy
      cases x with
      | inl _ => exact False.elim hax
      | inr wx =>
        cases y with
        | inl _ => exact False.elim hay
        | inr wy =>
          have hmem : wx.1 ∈ ({u.1, wy.1} : Finset V) :=
            hEq ▸ mem_insert_of_mem (mem_singleton_self _)
          rcases mem_insert.mp hmem with hux | hwx
          · exact False.elim (Finset.disjoint_left.mp hdisj u.2 (hux ▸ wx.2))
          · exact congrArg Sum.inr (Subtype.ext (mem_singleton.mp hwx))
    · intro e he
      rcases UniformHypergraph.mem_incEdges_iff.mp he with ⟨heS, hue⟩
      rcases card_eq_one.mp (hcap e heS) with ⟨z, hz⟩
      have huz : u.1 = z := mem_singleton.mp (hz ▸ mem_inter.mpr ⟨hue, u.2⟩)
      rcases card_pos.mp (by rw [card_erase_of_mem hue, S.edge_card e heS]; omega :
          0 < #(e.erase u.1)) with ⟨w₀, hw₀_er⟩
      rcases mem_erase.mp hw₀_er with ⟨hne_u, hw₀e⟩
      have hw₀W : w₀ ∈ W := (mem_union.mp (hunion ▸ mem_univ w₀)).resolve_left fun hw₀U ↦
        hne_u ((mem_singleton.mp (hz ▸ mem_inter.mpr ⟨hw₀e, hw₀U⟩)).trans huz.symm)
      have he_pair : e = ({u.1, w₀} : Finset V) := (eq_of_subset_of_card_le
        (insert_subset hue (singleton_subset_iff.mpr hw₀e))
        (by rw [S.edge_card e heS, card_pair hne_u.symm])).symm
      refine ⟨.inr ⟨w₀, hw₀W⟩, (G.mem_neighborFinset _ _).mpr ?_, he_pair.symm⟩
      exact (he_pair ▸ heS : ({u.1, w₀} : Finset V) ∈ S.edges)
  have hcard_eq : #G.edgeFinset = #S.edges := by
    rw [← SimpleGraph.sum_degree_inl_eq_card_edgeFinset hG_le,
      card_edges_eq_sum_degree_semibipartite hsb, ← sum_coe_sort U S.degree]
    exact sum_congr rfl fun u _ ↦ hdeg_eq u
  simpa only [hcard_eq, Fintype.card_coe] using
    SimpleGraph.card_edgeFinset_le_of_free_completeBipartiteGraph (hs 0) (hs 1) hG_le hG_free

/-- Unified asymmetric Kővári–Sós–Turán upper bound for `r`-uniform semibipartite hypergraphs
(`2 ≤ r`) avoiding `K^{(r)}_s`. -/
lemma card_edges_semibipartite_completeMultipartite_le_all
    {r : ℕ} (hr : 2 ≤ r) {s : Fin r → ℕ} (hs : ∀ i, 1 ≤ s i)
    {V : Type*} [Fintype V] [DecidableEq V] {U W : Finset V}
    {S : UniformHypergraph r V} (hsb : S.IsSemibipartite U W) (hW : 1 ≤ #W)
    (hfree : ¬ (UniformHypergraph.completeMultipartite s).Embeds S) :
    (#S.edges : ℝ) ≤
      (((∑ i : Fin (r - 1), s ⟨i.1 + 1, by omega⟩) - (r - 1) : ℕ) : ℝ) ^
          ((1 : ℝ) / (s ⟨0, by omega⟩ : ℝ)) / ((r - 1 : ℕ) : ℝ) *
        (#U : ℝ) *
        (#W : ℝ) ^ ((r - 1 : ℝ) - 1 / (∏ i : Fin (r - 1), (s ⟨i.1, by omega⟩ : ℝ))) +
      ((s ⟨0, by omega⟩ - 1 : ℕ) : ℝ) * ((#W).choose (r - 1) : ℝ) := by
  by_cases hU0 : #U = 0
  · have hSe : S.edges = ∅ := eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      have h1 := (UniformHypergraph.isSemibipartite_iff.mp hsb).2.2 e he
      rw [card_eq_zero.mp hU0, inter_empty, card_empty] at h1; omega
    rw [hSe, card_empty, Nat.cast_zero]; positivity
  · rcases (by omega : r = 2 ∨ 3 ≤ r) with rfl | hr3
    · have h2 := card_edges_semibipartite_two_completeMultipartite_le hs hsb hfree
      have hs1_sum : (∑ i : Fin (2 - 1), s ⟨i.1 + 1, by omega⟩) = s 1 := by
        rw [Fin.sum_univ_one]; rfl
      have hprod : (∏ i : Fin (2 - 1), (s ⟨i.1, by omega⟩ : ℝ)) = (s 0 : ℝ) := by
        rw [Fin.prod_univ_one]; rfl
      have h0 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
      rw [hs1_sum, hprod, h0, show (2 - 1 : ℕ) = 1 from rfl, Nat.choose_one_right,
        Nat.cast_sub (hs 1), Nat.cast_sub (hs 0), Nat.cast_one, div_one,
        show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num]
      exact h2
    · exact UniformHypergraph.card_edges_semibipartite_le_of_not_embeds_completeMultipartite
        hr3 hs (Nat.pos_of_ne_zero hU0) hW hsb rfl rfl hfree

end ExternalWrappers

/-! ### Section 4: Subcritical regime -/

section SmallP

/-- If every member of `ℱ` has at least one edge, the empty `r`-graph on `Fin n` is `ℱ`-free. -/
lemma isFree_empty_of_edges_nonempty {r n : ℕ}
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    (hne : ∀ G ∈ ℱ, G.2.edges.Nonempty) :
    (UniformHypergraph.empty r (Fin n)).IsFree ℱ := by
  rw [UniformHypergraph.isFree_iff]
  intro G hG hemb
  rcases (UniformHypergraph.embeds_iff.mp hemb) with ⟨f, hf⟩
  rcases hne G hG with ⟨e, he⟩
  have hmem := (UniformHypergraph.isEmbed_iff.mp hf).2.image_mem he
  simp at hmem

private lemma not_isFree_of_exists_edges_empty {r n : ℕ}
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    {G : Σ m : ℕ, UniformHypergraph r (Fin m)} (hG : G ∈ ℱ) (hemp : G.2.edges = ∅)
    (hn : G.1 ≤ n) (H : UniformHypergraph r (Fin n)) : ¬ H.IsFree ℱ := by
  intro hfree
  refine (UniformHypergraph.isFree_iff.mp hfree) G hG ?_
  refine UniformHypergraph.embeds_iff.mpr
    ⟨Fin.castLEEmb hn, UniformHypergraph.isEmbed_iff.mpr
      ⟨(Fin.castLEEmb hn).injective, UniformHypergraph.isHom_iff.mpr fun e he ↦ ?_⟩⟩
  rw [hemp] at he; exact absurd he (notMem_empty e)

/-- If `ℱ` contains an edgeless hypergraph on `Fin G.1` and `G.1 ≤ n`, then `ex(n, ℱ) = 0`. -/
lemma turanNumber_eq_zero_of_exists_edges_empty {r n : ℕ}
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    {G : Σ m : ℕ, UniformHypergraph r (Fin m)} (hG : G ∈ ℱ) (hemp : G.2.edges = ∅)
    (hn : G.1 ≤ n) : UniformHypergraph.turanNumber r ℱ n = 0 := by
  have hfree_emp : UniformHypergraph.freeHypergraphs r ℱ n = ∅ := by
    ext H; rw [UniformHypergraph.mem_freeHypergraphs_iff]
    exact iff_of_false (not_isFree_of_exists_edges_empty hG hemp hn H) (notMem_empty H)
  rw [UniformHypergraph.turanNumber_def, hfree_emp]; simp

/-- If `ℱ` contains an edgeless hypergraph on `Fin G.1` and `G.1 ≤ n`, then
`ex_p(n, ℱ) = 0`. -/
lemma pNormTuranNumber_eq_zero_of_exists_edges_empty {r n : ℕ}
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    {G : Σ m : ℕ, UniformHypergraph r (Fin m)} (hG : G ∈ ℱ) (hemp : G.2.edges = ∅)
    (hn : G.1 ≤ n) (p : ℝ) : UniformHypergraph.pNormTuranNumber r ℱ n p = 0 := by
  have hset : {H : UniformHypergraph r (Fin n) | H.IsFree ℱ} = ∅ := by
    ext H; exact iff_of_false (not_isFree_of_exists_edges_empty hG hemp hn H) (Set.notMem_empty H)
  rw [UniformHypergraph.pNormTuranNumber_def, hset, Set.image_empty, Real.sSup_empty]

private lemma alpha_bounds_of_p_lt {r : ℕ} {α p : ℝ} (hp1 : 1 < p)
    (hp_lt : p < 1 / ((r : ℝ) - 1 - α)) :
    (r : ℝ) - 2 < α ∧ α < (r : ℝ) - 1 := by
  have hgap_pos : 0 < (r : ℝ) - 1 - α := by
    by_contra hle
    have hdiv_nonpos : 1 / ((r : ℝ) - 1 - α) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos zero_le_one (not_lt.mp hle)
    linarith
  have h1_lt_gap : 1 < 1 / ((r : ℝ) - 1 - α) := hp1.trans hp_lt
  have hgap_lt : (r : ℝ) - 1 - α < 1 := (one_lt_div hgap_pos).mp h1_lt_gap
  exact ⟨by linarith, by linarith⟩

/-- Subcritical `p`-norm Turán upper bound: if `2 ≤ r`, `ex(n, ℱ) = O(n ^ (1 + α))`, and
`1 < p < 1 / (r - 1 - α)`, then there exists `C_ℱ > 0` such that
`ex_p(n, ℱ) ≤ C_ℱ * n ^ (1 + p * α)` for all sufficiently large `n`. -/
theorem prop_r_graph_small_p {r : ℕ} (hr : 2 ≤ r) {α : ℝ}
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    (hO : (fun n : ℕ ↦ (UniformHypergraph.turanNumber r ℱ n : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (1 + α))
    {p : ℝ} (hp1 : 1 < p) (hp_lt : p < 1 / ((r : ℝ) - 1 - α)) :
    ∃ C_ℱ : ℝ, 0 < C_ℱ ∧ ∀ᶠ n : ℕ in Filter.atTop,
      UniformHypergraph.pNormTuranNumber r ℱ n p ≤ C_ℱ * (n : ℝ) ^ (1 + p * α) := by
  rcases alpha_bounds_of_p_lt hp1 hp_lt with ⟨hα_lo, hα_hi⟩
  rcases hO.exists_pos with ⟨C, hC_pos, hC_bound⟩
  rw [Asymptotics.isBigOWith_iff, eventually_atTop] at hC_bound
  rcases hC_bound with ⟨N₀_raw, hN₀_raw⟩
  let N₀ : ℕ := max N₀_raw 1
  have hN₀ : ∀ n : ℕ, N₀ ≤ n →
      (UniformHypergraph.turanNumber r ℱ n : ℝ) ≤ C * (n : ℝ) ^ (1 + α) := fun n hn ↦ by
    have hb := hN₀_raw n ((le_max_left _ _).trans hn)
    rwa [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hb
  rcases lemma_regularization_p_norm hr hα_lo hα_hi hp1.le hp_lt
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) with ⟨K, hK2, hK_spec⟩
  have hK_pos : 0 < K := by linarith
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  let δ : ℝ := (1 - p * ((r : ℝ) - 1 - α)) / 4
  have hgap_pos : 0 < (r : ℝ) - 1 - α := by linarith
  have hp_gap_lt : p * ((r : ℝ) - 1 - α) < 1 := (lt_div_iff₀ hgap_pos).mp hp_lt
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have h1_3δ_pos : 0 < 1 - 3 * δ := by
    have : 0 < p * ((r : ℝ) - 1 - α) := mul_pos hp_pos hgap_pos
    dsimp [δ]; linarith
  let C_ℱ : ℝ := (2 : ℝ) ^ p * (r : ℝ) ^ p * K ^ (p - 1) * C ^ p
  have hCℱ_pos : 0 < C_ℱ := by positivity
  rcases hK_spec hCℱ_pos with ⟨N_reg, hN_reg⟩
  let M_real : ℝ := (2 * (N₀ : ℝ)) ^ ((1 - 3 * δ) / δ) / C_ℱ ^ (1 / δ)
  let N₁ : ℕ := max (max N_reg 1) (⌈M_real⌉₊ + 1)
  refine ⟨C_ℱ, hCℱ_pos, eventually_atTop.mpr ⟨N₁, fun n hn ↦ ?_⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hne_free : {G : UniformHypergraph r (Fin n) | G.IsFree ℱ}.Nonempty
  · by_contra! hgt
    rw [UniformHypergraph.pNormTuranNumber_def] at hgt
    rcases exists_lt_of_lt_csSup (hne_free.image _) hgt with ⟨_, ⟨G, hGfree, rfl⟩, hG_gt⟩
    have hcard_fin : N_reg ≤ Fintype.card (Fin n) := by
      rw [Fintype.card_fin]; exact (le_max_left _ _).trans ((le_max_left _ _).trans hn)
    have hG_ge : C_ℱ * (Fintype.card (Fin n) : ℝ) ^ (1 + p * α) ≤ G.degreePower p := by
      rw [Fintype.card_fin]; exact hG_gt.le
    rcases hN_reg hcard_fin G hG_ge with ⟨W, _, _, hm_lo, _, hH_edges⟩
    rw [Fintype.card_fin] at hm_lo
    let H := induceSubtype G W
    let m : ℕ := #W
    have hm_ge_N₀ : N₀ ≤ m := by
      have hn_ge_M : M_real ≤ (n : ℝ) := (Nat.le_ceil _).trans
        (by exact_mod_cast (Nat.le_succ _).trans ((le_max_right _ _).trans hn))
      have hmul_ge : (2 * (N₀ : ℝ)) ^ ((1 - 3 * δ) / δ) ≤ C_ℱ ^ (1 / δ) * (n : ℝ) := by
        have := (div_le_iff₀ (Real.rpow_pos_of_pos hCℱ_pos (1 / δ))).mp hn_ge_M; linarith
      have hpow := Real.rpow_le_rpow (by positivity) hmul_ge (div_nonneg hδ_pos.le h1_3δ_pos.le)
      rw [← Real.rpow_mul (by positivity),
        show ((1 - 3 * δ) / δ) * (δ / (1 - 3 * δ)) = 1 by field_simp [hδ_pos.ne', h1_3δ_pos.ne'],
        Real.rpow_one] at hpow
      dsimp only [δ] at hpow
      exact_mod_cast (by linarith : (N₀ : ℝ) ≤ (m : ℝ))
    have hcoeff_eq :
        ((1 - (1 / 2 : ℝ)) * C_ℱ ^ (1 / p) / ((r : ℝ) * K ^ ((p - 1) / p))) = C := by
      have hCℱ_rpow : C_ℱ ^ (1 / p) = (2 : ℝ) * (r : ℝ) * K ^ ((p - 1) / p) * C := by
        dsimp only [C_ℱ]
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_mul hr_pos.le, ← Real.rpow_mul hK_pos.le, ← Real.rpow_mul hC_pos.le]
        simp only [mul_one_div_cancel hp_pos.ne', Real.rpow_one, mul_one_div]
      rw [hCℱ_rpow]
      have hK_ne : K ^ ((p - 1) / p) ≠ 0 := (Real.rpow_pos_of_pos hK_pos _).ne'
      field_simp [hr_pos.ne', hK_ne]; ring
    change ((1 - (1 / 2 : ℝ)) * C_ℱ ^ (1 / p) / ((r : ℝ) * K ^ ((p - 1) / p))) *
        (m : ℝ) ^ (1 + α) < (#H.edges : ℝ) at hH_edges
    rw [hcoeff_eq] at hH_edges
    have hH_turan : #H.edges ≤ UniformHypergraph.turanNumber r ℱ m := by
      have hcard_W : Fintype.card ↥W = m := Fintype.card_coe W
      rw [← hcard_W]
      exact UniformHypergraph.card_edges_le_turanNumber_of_fintype (isFree_induceSubtype hGfree W)
    linarith [(Nat.cast_le.mpr hH_turan).trans (hN₀ m hm_ge_N₀)]
  · rw [Set.not_nonempty_iff_eq_empty] at hne_free
    rw [UniformHypergraph.pNormTuranNumber_def, hne_free, Set.image_empty, Real.sSup_empty]
    exact mul_nonneg hCℱ_pos.le (Real.rpow_nonneg hn_pos.le _)

/-- Tight subcritical `Θ`-growth: when `ex(n, ℱ) = Θ(n ^ (1 + α))`,
`ex_p(n, ℱ) = Θ(n ^ (1 + p * α))` for every `p ∈ (1, 1 / (r - 1 - α))`. -/
theorem prop_r_graph_small_p_theta {r : ℕ} (hr : 2 ≤ r) {α : ℝ}
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    (hO : (fun n : ℕ ↦ (UniformHypergraph.turanNumber r ℱ n : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (1 + α))
    (hOmega : (fun n : ℕ ↦ (n : ℝ) ^ (1 + α)) =O[Filter.atTop]
      fun n : ℕ ↦ (UniformHypergraph.turanNumber r ℱ n : ℝ))
    {p : ℝ} (hp1 : 1 < p) (hp_lt : p < 1 / ((r : ℝ) - 1 - α)) :
    (fun n : ℕ ↦ UniformHypergraph.pNormTuranNumber r ℱ n p) =O[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (1 + p * α)) ∧
      (fun n : ℕ ↦ (n : ℝ) ^ (1 + p * α)) =O[Filter.atTop]
        (fun n : ℕ ↦ UniformHypergraph.pNormTuranNumber r ℱ n p) := by
  refine ⟨?_, ?_⟩
  · rcases prop_r_graph_small_p hr hO hp1 hp_lt with ⟨C_ℱ, _, hbound⟩
    refine Asymptotics.isBigO_iff.mpr ⟨C_ℱ, ?_⟩
    filter_upwards [hbound, eventually_ge_atTop 1] with n hn _
    rwa [Real.norm_of_nonneg (UniformHypergraph.pNormTuranNumber_nonneg _ _ _ _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  · rcases hOmega.exists_pos with ⟨C₀, hC₀_pos, hC₀⟩
    rw [Asymptotics.isBigOWith_iff, eventually_atTop] at hC₀
    rcases hC₀ with ⟨N₀, hN₀⟩
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    let C₁ : ℝ := (C₀ / (r : ℝ)) ^ p
    have hC₁_pos : 0 < C₁ := Real.rpow_pos_of_pos (div_pos hC₀_pos hr_pos) p
    refine Asymptotics.isBigO_iff.mpr ⟨C₁, ?_⟩
    filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr ((le_max_right _ _).trans hn)
    have hb := hN₀ n ((le_max_left _ _).trans hn)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _),
      Real.norm_of_nonneg (Nat.cast_nonneg _)] at hb
    have hlow := turan_number_p_lower_bound (ℱ := ℱ) hp1.le n
    have hpow_le : ((r : ℝ) * ((n : ℝ) ^ (1 + α) / C₀) / (n : ℝ)) ^ p ≤
        ((r : ℝ) * (UniformHypergraph.turanNumber r ℱ n : ℝ) / (n : ℝ)) ^ p :=
      Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((div_le_iff₀' hC₀_pos).mpr hb) hr_pos.le) hn_pos.le)
        (zero_lt_one.trans hp1).le
    have hrew : (n : ℝ) * ((r : ℝ) * ((n : ℝ) ^ (1 + α) / C₀) / (n : ℝ)) ^ p =
        ((r : ℝ) / C₀) ^ p * (n : ℝ) ^ (1 + p * α) := by
      have hsplit : (n : ℝ) ^ (1 + α) / (n : ℝ) = (n : ℝ) ^ α := by
        rw [div_eq_mul_inv, Real.rpow_add hn_pos, Real.rpow_one]; field_simp [hn_pos.ne']
      calc (n : ℝ) * ((r : ℝ) * ((n : ℝ) ^ (1 + α) / C₀) / (n : ℝ)) ^ p
          = (n : ℝ) * (((r : ℝ) / C₀) * ((n : ℝ) ^ (1 + α) / (n : ℝ))) ^ p := by ring_nf
        _ = (n : ℝ) * (((r : ℝ) / C₀) ^ p * ((n : ℝ) ^ α) ^ p) := by
            rw [hsplit, Real.mul_rpow (by positivity) (by positivity)]
        _ = ((r : ℝ) / C₀) ^ p * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (p * α)) := by
            rw [← Real.rpow_mul hn_pos.le, mul_comm α p, Real.rpow_one]; ring
        _ = ((r : ℝ) / C₀) ^ p * (n : ℝ) ^ (1 + p * α) := by rw [← Real.rpow_add hn_pos]
    have hprod_eq : C₁ * ((r : ℝ) / C₀) ^ p = 1 := by
      dsimp only [C₁]; rw [← Real.mul_rpow (by positivity) (by positivity),
        show (C₀ / (r : ℝ)) * ((r : ℝ) / C₀) = 1 by field_simp [hC₀_pos.ne', hr_pos.ne'],
        Real.one_rpow]
    have h1 := (mul_le_mul_of_nonneg_left hpow_le hn_pos.le).trans hlow
    rw [hrew] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hC₁_pos.le
    rw [← mul_assoc, hprod_eq, one_mul] at h2
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _),
      Real.norm_of_nonneg (UniformHypergraph.pNormTuranNumber_nonneg _ _ _ _)]

end SmallP

end Papers.arxiv_2411_15579
