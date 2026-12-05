module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Michel, Alex Scott, "Lower bounds for
   graph reconstruction with maximal independent set queries", arXiv:2404.03472,
   https://arxiv.org/abs/2404.03472v1, DOI: https://doi.org/10.1016/j.tcs.2025.115121. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03472.YaoPrinciple

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Clique-Based Hard Graph Families and Counting Bounds for MIS Reconstruction

This module formalizes the hard bounded-degree graph families, disjoint vertex-pair families,
combinatorial counting bounds, and shared degree-reduction helpers from Section 4 of Lukas Michel
and Alex Scott, *Lower bounds for graph reconstruction with maximal independent set queries*
(`arXiv:2404.03472v1`, `main.tex`), used in both the randomized
adaptive and randomized non-adaptive lower bounds:

1. **Clique-plus-independent-set and clique-universal families (`cliqueIndepFamily`,
   `cliqueUniversalFamily`)**: finite families of graphs of maximum degree at most `Δ` where `U`
   is a clique and `V \ U` is independent (with `U` optionally complete to a disjoint set `W`),
   together with explicit combinatorial injections proving the `((n - Δ) / Δ) ^ (Δ^2 / 4)` and
   `((n - Δ) / Δ) ^ (Δ^2 / 9)` cardinality lower bounds.
2. **Disjoint vertex-pair families (`disjointPairFinset`)**: finite set of disjoint subset pairs
   `(U, W)` of prescribed cardinalities `(a, b)` with exact total count and query-filtered count.
3. **Shared Section-4 helpers**: logarithmic comparison `half_log_le_log_sub_one`, 3-graph
   bounded-degree witness `exists_three_bounded_graphs` for ruling out `0`-query algorithms,
   canonical greedy MIS oracle `canonicalMisOracle`, and degree-truncation lemma
   `num_log_ratio_le_of_min_div_three` reducing `1 ≤ Δ ≤ n` to `3 * Δ₀ ≤ n`.
4. **Concrete checks**: explicit cardinality lower-bound checks on `Fin 6` with `Δ = 2`.

## Main declarations

- `cliqueIndepFamily`, `cliqueIndepFamily_def`, `mem_cliqueIndepFamily_iff`,
  `cliqueIndepFamily_nonempty`, `card_cliqueIndepFamily_ge`.
- `cliqueUniversalFamily`, `cliqueUniversalFamily_def`, `mem_cliqueUniversalFamily_iff`,
  `card_cliqueUniversalFamily_ge`.
- `disjointPairFinset`, `disjointPairFinset_def`, `mem_disjointPairFinset_iff`,
  `card_disjointPairFinset`, `card_disjointPairFinset_filter`.
- `half_log_le_log_sub_one`, `exists_three_bounded_graphs`, `canonicalMisOracle`,
  `isMisOracle_canonicalMisOracle`, `num_log_ratio_le_of_min_div_three`.
- `cliqueIndepFamily_fin_six_card_ge`, `cliqueUniversalFamily_fin_six_card_ge`.

## Source correspondence

From `main.tex` (`arXiv:2404.03472v1`):

- Section 4 (`\label{thm:randadlowerbound}`, L427–447): `cliqueIndepFamily`,
  `card_cliqueIndepFamily_ge`, `half_log_le_log_sub_one`, `num_log_ratio_le_of_min_div_three`.
- Section 4 (`\label{thm:randnonadlowerbound}`, L451–496): `cliqueUniversalFamily`,
  `card_cliqueUniversalFamily_ge`, `disjointPairFinset`, `card_disjointPairFinset`,
  `card_disjointPairFinset_filter`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2404_03472

open SimpleGraph

/-! ### 1. Shared Logarithmic, Small-Graph, Oracle, and Degree-Truncation Helpers -/

section SharedHelpers

private lemma choose_ge_div_pow {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) :
    ((N : ℝ) / (k : ℝ)) ^ k ≤ (N.choose k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hfact_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hN_desc : ((N.choose k : ℕ) : ℝ) * (Nat.factorial k : ℝ) =
      ∏ i ∈ Finset.range k, ((N - i : ℕ) : ℝ) := by
    have h1 : (N.choose k) * Nat.factorial k = N.descFactorial k := by
      rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
    exact_mod_cast h1.trans (Nat.descFactorial_eq_prod_range N k)
  have hk_desc : (Nat.factorial k : ℝ) = ∏ i ∈ Finset.range k, ((k - i : ℕ) : ℝ) := by
    have h1 : Nat.factorial k = k.descFactorial k := (Nat.descFactorial_self k).symm
    exact_mod_cast h1.trans (Nat.descFactorial_eq_prod_range k k)
  have hpow_prod : ((N : ℝ) / (k : ℝ)) ^ k = ∏ _i ∈ Finset.range k, ((N : ℝ) / (k : ℝ)) := by
    rw [Finset.prod_const, Finset.card_range]
  have hprod : ((N : ℝ) / (k : ℝ)) ^ k * (Nat.factorial k : ℝ) ≤
      (N.choose k : ℝ) * (Nat.factorial k : ℝ) := by
    rw [hN_desc, hk_desc, hpow_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i hi ↦ ?_)
    · have : (0 : ℝ) ≤ ((k - i : ℕ) : ℝ) := Nat.cast_nonneg _
      positivity
    · have hi' : i < k := Finset.mem_range.mp hi
      have hki : i ≤ k := hi'.le
      have hNi : i ≤ N := hki.trans hkN
      rw [div_mul_eq_mul_div, div_le_iff₀ hk_pos]
      have hnat : N * (k - i) ≤ (N - i) * k := by zify [hki, hNi]; nlinarith
      exact_mod_cast hnat
  exact le_of_mul_le_mul_right hprod hfact_pos

/-- For every real `x ≥ 3`, `(1 / 2) * Real.log x ≤ Real.log (x - 1)`. -/
theorem half_log_le_log_sub_one {x : ℝ} (hx : 3 ≤ x) :
    (1 / 2 : ℝ) * Real.log x ≤ Real.log (x - 1) := by
  have hlog : Real.log x ≤ Real.log ((x - 1) ^ 2) :=
    Real.log_le_log (by linarith) (by nlinarith)
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma single_edge_ncard_le_one {V : Type*} (a b v : V) :
    ((SimpleGraph.fromRel fun x y ↦ x = a ∧ y = b).neighborSet v).ncard ≤ 1 := by
  let G := SimpleGraph.fromRel fun x y ↦ x = a ∧ y = b
  by_cases hva : v = a
  · have hsub : G.neighborSet v ⊆ ({b} : Set V) := by
      intro w hw
      have h := (SimpleGraph.fromRel_adj _ v w).mp ((SimpleGraph.mem_neighborSet _ _ _).mp hw)
      rcases h.2 with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact Set.mem_singleton _
      · exact absurd hva h.1
    exact (Set.ncard_le_ncard hsub).trans (by simp)
  · have hsub : G.neighborSet v ⊆ ({a} : Set V) := by
      intro w hw
      have h := (SimpleGraph.fromRel_adj _ v w).mp ((SimpleGraph.mem_neighborSet _ _ _).mp hw)
      rcases h.2 with ⟨hva', _⟩ | ⟨rfl, _⟩
      · exact absurd hva' hva
      · exact Set.mem_singleton _
    exact (Set.ncard_le_ncard hsub).trans (by simp)

/-- On any finite vertex type `V` with `3 ≤ Fintype.card V` and any degree bound `1 ≤ Δ`, there
exist three pairwise distinct simple graphs on `V` of maximum degree at most `Δ`. -/
theorem exists_three_bounded_graphs (V : Type*) [Fintype V] {Δ : ℕ}
    (hn : 3 ≤ Fintype.card V) (hΔ : 1 ≤ Δ) :
    ∃ 𝒢 : Finset (SimpleGraph V), 𝒢.card = 3 ∧
      ∀ G ∈ 𝒢, ∀ v : V, (G.neighborSet v).ncard ≤ Δ := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let a : V := e.symm ⟨0, by omega⟩
  let b : V := e.symm ⟨1, by omega⟩
  let c : V := e.symm ⟨2, by omega⟩
  have hab : a ≠ b := fun h ↦ by have := congr_arg e h; simp [a, b] at this
  have hac : a ≠ c := fun h ↦ by have := congr_arg e h; simp [a, c] at this
  have hbc : b ≠ c := fun h ↦ by have := congr_arg e h; simp [b, c] at this
  let G₀ : SimpleGraph V := ⊥
  let G₁ : SimpleGraph V := SimpleGraph.fromRel fun x y ↦ x = a ∧ y = b
  let G₂ : SimpleGraph V := SimpleGraph.fromRel fun x y ↦ x = a ∧ y = c
  have h01 : G₀ ≠ G₁ := fun h ↦ by
    have hadj : G₁.Adj a b := (SimpleGraph.fromRel_adj _ a b).mpr ⟨hab, Or.inl ⟨rfl, rfl⟩⟩
    rw [← h] at hadj; simp [G₀] at hadj
  have h02 : G₀ ≠ G₂ := fun h ↦ by
    have hadj : G₂.Adj a c := (SimpleGraph.fromRel_adj _ a c).mpr ⟨hac, Or.inl ⟨rfl, rfl⟩⟩
    rw [← h] at hadj; simp [G₀] at hadj
  have h12 : G₁ ≠ G₂ := fun h ↦ by
    have hadj : G₁.Adj a b := (SimpleGraph.fromRel_adj _ a b).mpr ⟨hab, Or.inl ⟨rfl, rfl⟩⟩
    rw [h] at hadj
    rcases ((SimpleGraph.fromRel_adj _ a b).mp hadj).2 with ⟨_, hbc'⟩ | ⟨hba', _⟩
    · exact hbc hbc'
    · exact hab hba'.symm
  refine ⟨{G₀, G₁, G₂}, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h12]
    · simp [h01, h02]
  · intro G hG v
    rcases Finset.mem_insert.mp hG with rfl | hG'
    · simp [G₀]
    · rcases Finset.mem_insert.mp hG' with rfl | hG''
      · exact (single_edge_ncard_le_one a b v).trans hΔ
      · rw [Finset.mem_singleton.mp hG'']
        exact (single_edge_ncard_le_one a c v).trans hΔ

/-- Canonical MIS oracle on a finite graph `G`, selecting for each query `Q` a maximal independent
set of `G[Q]` extending the empty independent set. -/
noncomputable def canonicalMisOracle {V : Type*} [Finite V] (G : SimpleGraph V) :
    Finset V → Finset V := by
  classical
  exact fun Q ↦
    have h0 : G.IsIndepSet ((∅ : Finset V) : Set V) := by simp [SimpleGraph.IsIndepSet]
    (exists_isMaximalIndepOn_superset (Finset.empty_subset Q) h0).choose

/-- `canonicalMisOracle G` is a valid MIS oracle for every finite graph `G`. -/
theorem isMisOracle_canonicalMisOracle {V : Type*} [Finite V] (G : SimpleGraph V) :
    IsMisOracle G (canonicalMisOracle G) := by
  classical
  rw [isMisOracle_def]
  intro Q
  dsimp only [canonicalMisOracle]
  have h0 : G.IsIndepSet ((∅ : Finset V) : Set V) := by simp [SimpleGraph.IsIndepSet]
  exact (exists_isMaximalIndepOn_superset (Finset.empty_subset Q) h0).choose_spec.2

/-- Degree-truncation bound reducing `1 ≤ Δ ≤ n` (`3 ≤ n`) to `Δ₀ = min Δ (n / 3)` satisfying
`1 ≤ Δ₀ ≤ Δ`, `3 * Δ₀ ≤ n`, and `Δ ^ 2 * log (n / Δ) ≤ 25 * (Δ₀ ^ 2 * log (n / Δ₀))`. -/
theorem num_log_ratio_le_of_min_div_three {Δ n : ℕ} (hΔ : 1 ≤ Δ) (hΔn : Δ ≤ n)
    (hn : 3 ≤ n) :
    let Δ₀ := min Δ (n / 3)
    1 ≤ Δ₀ ∧ Δ₀ ≤ Δ ∧ 3 * Δ₀ ≤ n ∧
      (Δ : ℝ) ^ 2 * Real.log ((n : ℝ) / (Δ : ℝ)) ≤
        25 * ((Δ₀ : ℝ) ^ 2 * Real.log ((n : ℝ) / (Δ₀ : ℝ))) := by
  let Δ₀ := min Δ (n / 3)
  have hq1 : 1 ≤ n / 3 := by omega
  have h3q : 3 * (n / 3) ≤ n := by omega
  have hn5q : n ≤ 5 * (n / 3) := by omega
  have hΔ₀_pos : 1 ≤ Δ₀ := le_min hΔ hq1
  have hΔ₀_le : Δ₀ ≤ Δ := min_le_left _ _
  have h3Δ₀ : 3 * Δ₀ ≤ n := (Nat.mul_le_mul_left 3 (min_le_right Δ (n / 3))).trans h3q
  have hΔ_le : Δ ≤ 5 * Δ₀ := by
    by_cases h : Δ ≤ n / 3
    · have : Δ₀ = Δ := min_eq_left h; omega
    · rw [show Δ₀ = n / 3 from min_eq_right (le_of_not_ge h)]
      exact hΔn.trans hn5q
  refine ⟨hΔ₀_pos, hΔ₀_le, h3Δ₀, ?_⟩
  have hΔ₀_rpos : (0 : ℝ) < Δ₀ := Nat.cast_pos.mpr hΔ₀_pos
  have hΔ_rpos : (0 : ℝ) < Δ := Nat.cast_pos.mpr hΔ
  have hsq : (Δ : ℝ) ^ 2 ≤ 25 * (Δ₀ : ℝ) ^ 2 := by
    have h : (Δ : ℝ) ≤ 5 * (Δ₀ : ℝ) := by exact_mod_cast hΔ_le
    nlinarith
  have hdiv_ge1 : (1 : ℝ) ≤ (n : ℝ) / (Δ : ℝ) :=
    (one_le_div hΔ_rpos).mpr (by exact_mod_cast hΔn)
  have hlog_nonneg : 0 ≤ Real.log ((n : ℝ) / (Δ : ℝ)) := Real.log_nonneg hdiv_ge1
  have hlog_num : Real.log ((n : ℝ) / (Δ : ℝ)) ≤ Real.log ((n : ℝ) / (Δ₀ : ℝ)) :=
    Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_left (Nat.cast_nonneg n) hΔ₀_rpos (by exact_mod_cast hΔ₀_le))
  calc
    (Δ : ℝ) ^ 2 * Real.log ((n : ℝ) / (Δ : ℝ)) ≤
        (25 * (Δ₀ : ℝ) ^ 2) * Real.log ((n : ℝ) / (Δ : ℝ)) :=
      mul_le_mul_of_nonneg_right hsq hlog_nonneg
    _ ≤ (25 * (Δ₀ : ℝ) ^ 2) * Real.log ((n : ℝ) / (Δ₀ : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_num (by positivity)
    _ = 25 * ((Δ₀ : ℝ) ^ 2 * Real.log ((n : ℝ) / (Δ₀ : ℝ))) := by ring

end SharedHelpers

/-! ### 2. Clique-Based Graph Families and Cardinality Lower Bounds -/

section Families

/-- The finset of all simple graphs on `V` of maximum degree at most `Δ` for which `U` is a
clique and `V \ U` is an independent set. -/
noncomputable def cliqueIndepFamily {V : Type*} [Finite V] (U : Finset V) (Δ : ℕ) :
    Finset (SimpleGraph V) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  exact Finset.univ.filter fun G : SimpleGraph V ↦
    G.IsClique (U : Set V) ∧ G.IsIndepSet (U : Set V)ᶜ ∧
      ∀ v : V, (G.neighborSet v).ncard ≤ Δ

/-- Explicit `Finset.filter` expression for `cliqueIndepFamily`. -/
theorem cliqueIndepFamily_def {V : Type*} [Finite V] [Fintype (SimpleGraph V)]
    (U : Finset V) (Δ : ℕ)
    [DecidablePred fun G : SimpleGraph V ↦
      G.IsClique (U : Set V) ∧ G.IsIndepSet (U : Set V)ᶜ ∧
        ∀ v : V, (G.neighborSet v).ncard ≤ Δ] :
    cliqueIndepFamily U Δ =
      Finset.univ.filter fun G : SimpleGraph V ↦
        G.IsClique (U : Set V) ∧ G.IsIndepSet (U : Set V)ᶜ ∧
          ∀ v : V, (G.neighborSet v).ncard ≤ Δ := by
  ext G
  have : Fintype V := Fintype.ofFinite V
  simp [cliqueIndepFamily]

/-- Membership characterization for `cliqueIndepFamily`. -/
@[simp, grind =]
theorem mem_cliqueIndepFamily_iff {V : Type*} [Finite V] {U : Finset V} {Δ : ℕ}
    {G : SimpleGraph V} :
    G ∈ cliqueIndepFamily U Δ ↔
      G.IsClique (U : Set V) ∧ G.IsIndepSet (U : Set V)ᶜ ∧
        ∀ v : V, (G.neighborSet v).ncard ≤ Δ := by
  classical
  have : Fintype V := Fintype.ofFinite V
  simp [cliqueIndepFamily]

/-- The finset of all graphs in `cliqueIndepFamily U Δ` in which every vertex of `U` is
adjacent to every vertex of `W`. -/
noncomputable def cliqueUniversalFamily {V : Type*} [Finite V] (U W : Finset V) (Δ : ℕ) :
    Finset (SimpleGraph V) := by
  classical
  exact (cliqueIndepFamily U Δ).filter fun G ↦ ∀ u ∈ U, ∀ w ∈ W, G.Adj u w

/-- Explicit `Finset.filter` expression for `cliqueUniversalFamily`. -/
theorem cliqueUniversalFamily_def {V : Type*} [Finite V] (U W : Finset V) (Δ : ℕ)
    [DecidablePred fun G : SimpleGraph V ↦ ∀ u ∈ U, ∀ w ∈ W, G.Adj u w] :
    cliqueUniversalFamily U W Δ =
      (cliqueIndepFamily U Δ).filter fun G ↦ ∀ u ∈ U, ∀ w ∈ W, G.Adj u w := by
  ext G
  simp [cliqueUniversalFamily]

/-- Membership characterization for `cliqueUniversalFamily`. -/
@[simp, grind =]
theorem mem_cliqueUniversalFamily_iff {V : Type*} [Finite V] {U W : Finset V} {Δ : ℕ}
    {G : SimpleGraph V} :
    G ∈ cliqueUniversalFamily U W Δ ↔
      G ∈ cliqueIndepFamily U Δ ∧ ∀ u ∈ U, ∀ w ∈ W, G.Adj u w := by
  classical
  simp [cliqueUniversalFamily]

/-- `cliqueIndepFamily U Δ` is nonempty whenever `U.card - 1 ≤ Δ`. -/
theorem cliqueIndepFamily_nonempty {V : Type*} [Finite V] {U : Finset V} {Δ : ℕ}
    (hU : U.card - 1 ≤ Δ) : (cliqueIndepFamily U Δ).Nonempty := by
  classical
  let G : SimpleGraph V := SimpleGraph.fromRel fun x y ↦ x ∈ U ∧ y ∈ U
  refine ⟨G, mem_cliqueIndepFamily_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · intro x hx y hy hxy
    exact (SimpleGraph.fromRel_adj _ x y).mpr ⟨hxy, Or.inl ⟨hx, hy⟩⟩
  · intro x hx y hy _ hadj
    rcases ((SimpleGraph.fromRel_adj _ x y).mp hadj).2 with ⟨hxU, _⟩ | ⟨hyU, _⟩
    · exact hx hxU
    · exact hy hyU
  · intro v
    by_cases hv : v ∈ U
    · have hsub : G.neighborSet v ⊆ ((U.erase v : Finset V) : Set V) := by
        intro w hw
        have h := (SimpleGraph.fromRel_adj _ v w).mp ((SimpleGraph.mem_neighborSet _ _ _).mp hw)
        rcases h.2 with ⟨_, hwU⟩ | ⟨hwU, _⟩
        · exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨h.1.symm, hwU⟩)
        · exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨h.1.symm, hwU⟩)
      exact (Set.ncard_le_ncard hsub).trans (by
        rw [Set.ncard_coe_finset, Finset.card_erase_of_mem hv]; exact hU)
    · have hsub : G.neighborSet v = ∅ := by
        ext w
        simp only [SimpleGraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
        intro hw
        rcases ((SimpleGraph.fromRel_adj _ v w).mp hw).2 with ⟨hvU, _⟩ | ⟨_, hvU⟩
        · exact hv hvU
        · exact hv hvU
      simp [hsub]

private lemma card_cliqueUniversal_injection_ge {V : Type*} [Fintype V]
    {U W : Finset V} {Δ k : ℕ} (hdisj : Disjoint U W)
    (hdegU : U.card - 1 + W.card + k = Δ) (hdegUc : U.card ≤ Δ) :
    ((Fintype.card V - (U.card + W.card)).choose k) ^ U.card ≤
      (cliqueUniversalFamily U W Δ).card := by
  classical
  let T := {S : Finset V // S ∈ (Finset.univ \ (U ∪ W)).powersetCard k}
  let mkGraph : (U → T) → SimpleGraph V := fun f ↦
    SimpleGraph.fromRel fun x y ↦
      (x ∈ U ∧ y ∈ U) ∨ (x ∈ U ∧ y ∈ W) ∨ (∃ hx : x ∈ U, y ∈ (f ⟨x, hx⟩).1)
  have hmem : ∀ f : U → T, mkGraph f ∈ cliqueUniversalFamily U W Δ := by
    intro f
    rw [mem_cliqueUniversalFamily_iff, mem_cliqueIndepFamily_iff]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro x hx y hy hxy
      exact (SimpleGraph.fromRel_adj _ x y).mpr ⟨hxy, Or.inl (Or.inl ⟨hx, hy⟩)⟩
    · intro x hx y hy _ hadj
      have h := (SimpleGraph.fromRel_adj _ x y).mp hadj
      rcases h.2 with (⟨hxU, _⟩ | ⟨hxU, _⟩ | ⟨hxU, _⟩) | (⟨hyU, _⟩ | ⟨hyU, _⟩ | ⟨hyU, _⟩)
      · exact hx hxU
      · exact hx hxU
      · exact hx hxU
      · exact hy hyU
      · exact hy hyU
      · exact hy hyU
    · intro v
      by_cases hv : v ∈ U
      · have hsub : (mkGraph f).neighborSet v ⊆
            (((U.erase v ∪ W) ∪ (f ⟨v, hv⟩).1 : Finset V) : Set V) := by
          intro w hw
          have h := (SimpleGraph.fromRel_adj _ v w).mp ((SimpleGraph.mem_neighborSet _ _ _).mp hw)
          simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_erase]
          rcases h.2 with (⟨_, hwU⟩ | ⟨_, hwW⟩ | ⟨_, hwF⟩) |
              (⟨hwU, _⟩ | ⟨hwU, hvW⟩ | ⟨hwU, hvF⟩)
          · exact Or.inl (Or.inl ⟨h.1.symm, hwU⟩)
          · exact Or.inl (Or.inr hwW)
          · exact Or.inr hwF
          · exact Or.inl (Or.inl ⟨h.1.symm, hwU⟩)
          · exact absurd hv (Finset.disjoint_right.mp hdisj hvW)
          · exfalso
            have hS := (Finset.mem_powersetCard.mp (f ⟨w, hwU⟩).2).1
            exact (Finset.mem_sdiff.mp (hS hvF)).2 (Finset.mem_union_left W hv)
        refine (Set.ncard_le_ncard hsub).trans ?_
        rw [Set.ncard_coe_finset]
        have hcard_f : (f ⟨v, hv⟩).1.card = k :=
          (Finset.mem_powersetCard.mp (f ⟨v, hv⟩).2).2
        calc
          ((U.erase v ∪ W) ∪ (f ⟨v, hv⟩).1).card ≤
              (U.erase v ∪ W).card + (f ⟨v, hv⟩).1.card := Finset.card_union_le _ _
          _ ≤ ((U.erase v).card + W.card) + (f ⟨v, hv⟩).1.card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ = U.card - 1 + W.card + k := by rw [Finset.card_erase_of_mem hv, hcard_f]
          _ = Δ := hdegU
      · have hsub : (mkGraph f).neighborSet v ⊆ (U : Set V) := by
          intro w hw
          have h := (SimpleGraph.fromRel_adj _ v w).mp ((SimpleGraph.mem_neighborSet _ _ _).mp hw)
          rcases h.2 with (⟨hvU, _⟩ | ⟨hvU, _⟩ | ⟨hvU, _⟩) |
              (⟨hwU, _⟩ | ⟨hwU, _⟩ | ⟨hwU, _⟩)
          · exact absurd hvU hv
          · exact absurd hvU hv
          · exact absurd hvU hv
          · exact hwU
          · exact hwU
          · exact hwU
        exact (Set.ncard_le_ncard hsub).trans (by rw [Set.ncard_coe_finset]; exact hdegUc)
    · intro u hu w hw
      have huw : u ≠ w := fun heq ↦ Finset.disjoint_left.mp hdisj hu (heq ▸ hw)
      exact (SimpleGraph.fromRel_adj _ u w).mpr ⟨huw, Or.inl (Or.inr (Or.inl ⟨hu, hw⟩))⟩
  have hinj : Function.Injective
      (fun f : U → T ↦ (⟨mkGraph f, hmem f⟩ : cliqueUniversalFamily U W Δ)) := by
    intro f₁ f₂ heq
    have hG : mkGraph f₁ = mkGraph f₂ := congr_arg Subtype.val heq
    funext u; apply Subtype.ext; ext w
    have hspec : ∀ f : U → T,
        w ∈ (f u).1 ↔ w ∉ U ∧ w ∉ W ∧ (mkGraph f).Adj u.1 w := by
      intro f
      have hS := (Finset.mem_powersetCard.mp (f u).2).1
      constructor
      · intro hw
        have hnot := (Finset.mem_sdiff.mp (hS hw)).2
        have hwU : w ∉ U := fun h ↦ hnot (Finset.mem_union_left W h)
        have hwW : w ∉ W := fun h ↦ hnot (Finset.mem_union_right U h)
        exact ⟨hwU, hwW, (SimpleGraph.fromRel_adj _ u.1 w).mpr
          ⟨fun heq' ↦ hwU (heq' ▸ u.2), Or.inl (Or.inr (Or.inr ⟨u.2, hw⟩))⟩⟩
      · rintro ⟨hwU, hwW, hadj⟩
        rcases ((SimpleGraph.fromRel_adj _ u.1 w).mp hadj).2 with
            (⟨_, hwU'⟩ | ⟨_, hwW'⟩ | ⟨_, hwF⟩) |
            (⟨hwU', _⟩ | ⟨hwU', _⟩ | ⟨hwU', _⟩)
        · exact absurd hwU' hwU
        · exact absurd hwW' hwW
        · exact hwF
        · exact absurd hwU' hwU
        · exact absurd hwU' hwU
        · exact absurd hwU' hwU
    rw [hspec f₁, hspec f₂, hG]
  have hcard_sdiff : (Finset.univ \ (U ∪ W)).card = Fintype.card V - (U.card + W.card) := by
    rw [Finset.card_sdiff]
    simp only [Finset.inter_univ, Finset.card_union_of_disjoint hdisj, Finset.card_univ]
  have hle := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fun, Fintype.card_coe, Finset.card_powersetCard, hcard_sdiff,
    Fintype.card_coe, Fintype.card_coe] at hle
  exact hle

private lemma rpow_le_choose_pow {n Δ m b k : ℕ} {d : ℝ} (hΔ : 1 ≤ Δ)
    (h3Δ : 3 * Δ ≤ n) (hm_le_k : m ≤ k) (hk1 : 1 ≤ k) (hk_le : k ≤ Δ)
    (hmb_le : m + b ≤ Δ) (hk_le_nmb : k ≤ n - (m + b)) (hmd : (Δ : ℝ) ^ 2 / d ≤ (m * m : ℕ)) :
    ((n - Δ : ℝ) / (Δ : ℝ)) ^ ((Δ : ℝ) ^ 2 / d) ≤
      (((n - (m + b)).choose k ^ m : ℕ) : ℝ) := by
  have hΔpos : (0 : ℝ) < Δ := Nat.cast_pos.mpr hΔ
  have hbase_ge : (2 : ℝ) ≤ (n - Δ : ℝ) / (Δ : ℝ) := by
    rw [le_div_iff₀ hΔpos]
    have hn' : (3 * Δ : ℝ) ≤ n := by exact_mod_cast h3Δ
    linarith
  have hbase_one : (1 : ℝ) ≤ (n - Δ : ℝ) / (Δ : ℝ) := by linarith
  have hbin : ((n - Δ : ℝ) / (Δ : ℝ)) ^ m ≤ ((n - (m + b)).choose k : ℝ) := by
    have h1 : ((n - Δ : ℝ) / (Δ : ℝ)) ^ m ≤ ((n - Δ : ℝ) / (Δ : ℝ)) ^ k :=
      pow_le_pow_right₀ hbase_one hm_le_k
    have h2 : ((n - Δ : ℝ) / (Δ : ℝ)) ≤ ((n - (m + b) : ℕ) : ℝ) / (k : ℝ) := by
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      rw [div_le_div_iff₀ hΔpos hkpos]
      have hnmb : (n - Δ : ℝ) ≤ ((n - (m + b) : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : m + b ≤ n)]
        have hmbΔ : ((m + b : ℕ) : ℝ) ≤ Δ := by exact_mod_cast hmb_le
        linarith
      have hkΔ : (k : ℝ) ≤ Δ := by exact_mod_cast hk_le
      nlinarith
    have h3 : ((n - Δ : ℝ) / (Δ : ℝ)) ^ k ≤ (((n - (m + b) : ℕ) : ℝ) / (k : ℝ)) ^ k :=
      pow_le_pow_left₀ (by positivity) h2 k
    exact h1.trans (h3.trans (choose_ge_div_pow hk1 hk_le_nmb))
  have hpow1 := pow_le_pow_left₀ (by positivity) hbin m
  rw [← pow_mul] at hpow1
  have hrpow : ((n - Δ : ℝ) / (Δ : ℝ)) ^ ((Δ : ℝ) ^ 2 / d) ≤
      ((n - Δ : ℝ) / (Δ : ℝ)) ^ ((m * m : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hbase_one hmd
  rw [Real.rpow_natCast] at hrpow
  exact hrpow.trans (by simpa [Nat.cast_pow] using hpow1)

/-- Explicit cardinality lower bound for `cliqueIndepFamily U Δ` when `U.card = (Δ + 1) / 2`,
`1 ≤ Δ`, and `3 * Δ ≤ Fintype.card V`: at least `((n - Δ) / Δ) ^ (Δ ^ 2 / 4)` graphs belong to
`cliqueIndepFamily U Δ`. -/
theorem card_cliqueIndepFamily_ge {V : Type*} [Fintype V] {U : Finset V} {Δ : ℕ}
    (hU : U.card = (Δ + 1) / 2) (hΔ : 1 ≤ Δ) (hn : 3 * Δ ≤ Fintype.card V) :
    ((Fintype.card V - Δ : ℝ) / (Δ : ℝ)) ^ ((Δ : ℝ) ^ 2 / 4) ≤
      ((cliqueIndepFamily U Δ).card : ℝ) := by
  let k : ℕ := Δ - (U.card - 1)
  have hdegU : U.card - 1 + (∅ : Finset V).card + k = Δ := by simp [k]; omega
  have hdegUc : U.card ≤ Δ := by omega
  have hmk : U.card ≤ k := by dsimp [k]; omega
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  have hk_le : k ≤ Δ := Nat.sub_le _ _
  have hm_le : U.card + 0 ≤ Δ := by omega
  have hkn : k ≤ Fintype.card V - (U.card + 0) := by dsimp [k]; omega
  have hcard_eq : cliqueUniversalFamily U ∅ Δ = cliqueIndepFamily U Δ := by ext G; simp
  have hinj := card_cliqueUniversal_injection_ge (U := U) (W := ∅) (k := k)
    (Finset.disjoint_empty_right U) hdegU hdegUc
  rw [hcard_eq, Finset.card_empty, add_zero] at hinj
  have hpow := rpow_le_choose_pow (n := Fintype.card V) (Δ := Δ) (m := U.card) (b := 0)
    (k := k) (d := 4) hΔ hn hmk hk1 hk_le hm_le hkn (by
      have hm2 : (Δ : ℝ) ≤ 2 * (U.card : ℝ) := by exact_mod_cast (by omega : Δ ≤ 2 * U.card)
      push_cast; nlinarith)
  simp only [add_zero] at hpow
  exact hpow.trans (by exact_mod_cast hinj)

/-- Explicit cardinality lower bound for `cliqueUniversalFamily U W Δ` when `Disjoint U W`,
`U.card = (Δ + 2) / 3`, `W.card = Δ / 3`, `1 ≤ Δ`, and `3 * Δ ≤ Fintype.card V`: at least
`((n - Δ) / Δ) ^ (Δ ^ 2 / 9)` graphs belong to `cliqueUniversalFamily U W Δ`. -/
theorem card_cliqueUniversalFamily_ge {V : Type*} [Fintype V] {U W : Finset V} {Δ : ℕ}
    (hdisj : Disjoint U W) (hU : U.card = (Δ + 2) / 3) (hW : W.card = Δ / 3)
    (hΔ : 1 ≤ Δ) (hn : 3 * Δ ≤ Fintype.card V) :
    ((Fintype.card V - Δ : ℝ) / (Δ : ℝ)) ^ ((Δ : ℝ) ^ 2 / 9) ≤
      ((cliqueUniversalFamily U W Δ).card : ℝ) := by
  let k : ℕ := Δ - (U.card - 1) - W.card
  have hdegU : U.card - 1 + W.card + k = Δ := by dsimp [k]; omega
  have hdegUc : U.card ≤ Δ := by omega
  have hmk : U.card ≤ k := by dsimp [k]; omega
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  have hk_le : k ≤ Δ := by dsimp [k]; omega
  have hmb : U.card + W.card ≤ Δ := by omega
  have hkn : k ≤ Fintype.card V - (U.card + W.card) := by dsimp [k]; omega
  have hinj := card_cliqueUniversal_injection_ge (U := U) (W := W) (k := k)
    hdisj hdegU hdegUc
  have hpow := rpow_le_choose_pow (n := Fintype.card V) (Δ := Δ) (m := U.card) (b := W.card)
    (k := k) (d := 9) hΔ hn hmk hk1 hk_le hmb hkn (by
      have hm3 : (Δ : ℝ) ≤ 3 * (U.card : ℝ) := by exact_mod_cast (by omega : Δ ≤ 3 * U.card)
      push_cast; nlinarith)
  exact hpow.trans (by exact_mod_cast hinj)

end Families

/-! ### 3. Disjoint Vertex-Pair Families and Exact Counting -/

section DisjointPairs

/-- The finset of all disjoint pairs `(U, W)` of vertex subsets of `V` with `U.card = a` and
`W.card = b`. -/
noncomputable def disjointPairFinset (V : Type*) [Finite V] (a b : ℕ) :
    Finset (Finset V × Finset V) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  exact (Finset.univ.powersetCard a ×ˢ Finset.univ.powersetCard b).filter
    fun p ↦ Disjoint p.1 p.2

/-- Explicit product-filter expression for `disjointPairFinset` over a `Fintype`. -/
theorem disjointPairFinset_def (V : Type*) [Fintype V] (a b : ℕ)
    [DecidablePred fun p : Finset V × Finset V ↦ Disjoint p.1 p.2] :
    disjointPairFinset V a b =
      (Finset.univ.powersetCard a ×ˢ Finset.univ.powersetCard b).filter
        fun p ↦ Disjoint p.1 p.2 := by
  ext p
  simp [disjointPairFinset]

/-- Membership characterization for `disjointPairFinset`. -/
@[simp, grind =]
theorem mem_disjointPairFinset_iff {V : Type*} [Finite V] {a b : ℕ}
    {p : Finset V × Finset V} :
    p ∈ disjointPairFinset V a b ↔ Disjoint p.1 p.2 ∧ p.1.card = a ∧ p.2.card = b := by
  classical
  have : Fintype V := Fintype.ofFinite V
  simp only [disjointPairFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
    Finset.subset_univ, true_and]
  tauto

/-- Exact cardinality of `disjointPairFinset V a b`: `(card V).choose b * (card V - b).choose a`. -/
theorem card_disjointPairFinset (V : Type*) [Fintype V] (a b : ℕ) :
    (disjointPairFinset V a b).card =
      (Fintype.card V).choose b * (Fintype.card V - b).choose a := by
  classical
  rw [disjointPairFinset_def, Finset.card_filter, Finset.sum_product_right]
  have hinner : ∀ W ∈ (Finset.univ : Finset V).powersetCard b,
      (∑ U ∈ (Finset.univ : Finset V).powersetCard a, if Disjoint U W then 1 else 0) =
        (Fintype.card V - b).choose a := by
    intro W hW
    have hWb : W.card = b := (Finset.mem_powersetCard.mp hW).2
    have hsub : ((Finset.univ : Finset V).powersetCard a).filter (fun U ↦ Disjoint U W) =
        (Finset.univ \ W).powersetCard a := by
      ext U
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.subset_sdiff]
      tauto
    rw [← Finset.card_filter, hsub, Finset.card_powersetCard, Finset.card_sdiff]
    simp [hWb]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    smul_eq_mul]

/-- Exact cardinality of the pairs `(U, W) ∈ disjointPairFinset V a b` satisfying `v ∈ U` and
`Disjoint Q W` for a fixed query `Q` and vertex `v ∈ Q` (`1 ≤ a`). -/
theorem card_disjointPairFinset_filter {V : Type*} [Fintype V]
    (a b : ℕ) (Q : Finset V) {v : V} (hvQ : v ∈ Q) (ha : 1 ≤ a)
    [DecidablePred fun p : Finset V × Finset V ↦ v ∈ p.1 ∧ Disjoint Q p.2] :
    ((disjointPairFinset V a b).filter (fun p ↦ v ∈ p.1 ∧ Disjoint Q p.2)).card =
      (Fintype.card V - Q.card).choose b * (Fintype.card V - b - 1).choose (a - 1) := by
  classical
  have hfilter : (disjointPairFinset V a b).filter (fun p ↦ v ∈ p.1 ∧ Disjoint Q p.2) =
      (Finset.univ.powersetCard a ×ˢ Finset.univ.powersetCard b).filter
        (fun p ↦ Disjoint p.1 p.2 ∧ v ∈ p.1 ∧ Disjoint Q p.2) := by
    ext p
    simp only [Finset.mem_filter, mem_disjointPairFinset_iff, Finset.mem_product,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    tauto
  rw [hfilter, Finset.card_filter, Finset.sum_product_right]
  have hrow : ∀ W ∈ (Finset.univ : Finset V).powersetCard b,
      (∑ U ∈ (Finset.univ : Finset V).powersetCard a,
        if Disjoint U W ∧ v ∈ U ∧ Disjoint Q W then 1 else 0) =
        if Disjoint Q W then (Fintype.card V - b - 1).choose (a - 1) else 0 := by
    intro W hW
    have hWb : W.card = b := (Finset.mem_powersetCard.mp hW).2
    by_cases hQW : Disjoint Q W
    · simp only [hQW, ↓reduceIte, and_true]
      have hvW : v ∉ W := Finset.disjoint_left.mp hQW hvQ
      have hsub : ((Finset.univ : Finset V).powersetCard a).filter
          (fun U ↦ Disjoint U W ∧ v ∈ U) = ((Finset.univ \ W).powersetCard a).filter (v ∈ ·) := by
        ext U
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          Finset.subset_sdiff]
        tauto
      rw [← Finset.card_filter, hsub]
      have hbij : (((Finset.univ \ W).powersetCard a).filter (v ∈ ·)).card =
          (((Finset.univ \ W).erase v).powersetCard (a - 1)).card := by
        refine Finset.card_bij (fun U _ ↦ U.erase v)
          (fun U hU ↦ Finset.mem_powersetCard.mpr
            ⟨Finset.erase_subset_erase v
              (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hU).1).1,
              by rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hU).2,
                (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hU).1).2]⟩)
          (fun U₁ hU₁ U₂ hU₂ heq ↦ by
            have := congr_arg (insert v) heq
            simpa [Finset.insert_erase (Finset.mem_filter.mp hU₁).2,
              Finset.insert_erase (Finset.mem_filter.mp hU₂).2] using this)
          (fun U' hU' ↦ by
            obtain ⟨hU'sub, hU'a⟩ := Finset.mem_powersetCard.mp hU'
            have hvU' : v ∉ U' := fun h ↦ (Finset.mem_erase.mp (hU'sub h)).1 rfl
            refine ⟨insert v U', Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
              ⟨Finset.insert_subset_iff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvW⟩,
                hU'sub.trans (Finset.erase_subset _ _)⟩,
                by rw [Finset.card_insert_of_notMem hvU', hU'a]; omega⟩,
                Finset.mem_insert_self _ _⟩, Finset.erase_insert hvU'⟩)
      rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvW⟩), Finset.card_sdiff]
      simp [hWb]
    · simp only [hQW, ↓reduceIte]
      exact Finset.sum_eq_zero fun U _ ↦ by simp
  have hsum_eq : (∑ W ∈ (Finset.univ : Finset V).powersetCard b,
      ∑ U ∈ (Finset.univ : Finset V).powersetCard a,
        if Disjoint (U, W).1 (U, W).2 ∧ v ∈ (U, W).1 ∧ Disjoint Q (U, W).2 then 1 else 0) =
      ∑ W ∈ (Finset.univ : Finset V).powersetCard b,
        if Disjoint Q W then (Fintype.card V - b - 1).choose (a - 1) else 0 :=
    Finset.sum_congr rfl fun W hW ↦
      (Finset.sum_congr rfl fun U _ ↦ by dsimp only; split_ifs <;> rfl).trans (hrow W hW)
  rw [hsum_eq, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have hWsub : ((Finset.univ : Finset V).powersetCard b).filter (Disjoint Q ·) =
      (Finset.univ \ Q).powersetCard b := by
    ext W
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.subset_sdiff, disjoint_comm]
    tauto
  rw [hWsub, Finset.card_powersetCard, Finset.card_sdiff]
  simp

end DisjointPairs

/-! ### 4. Concrete Finite Checks -/

section ConcreteChecks

/-- Concrete check of `card_cliqueIndepFamily_ge` on `Fin 6` with `Δ = 2` and `U = {0}`. -/
theorem cliqueIndepFamily_fin_six_card_ge :
    (2 : ℝ) ≤ ((cliqueIndepFamily ({0} : Finset (Fin 6)) 2).card : ℝ) := by
  have h := card_cliqueIndepFamily_ge (V := Fin 6) (U := {0}) (Δ := 2)
    (by decide) (by decide) (by decide)
  simpa [show ((6 : ℝ) - 2) / 2 = 2 by norm_num,
    show ((2 : ℝ) ^ 2 / 4) = 1 by norm_num] using h

/-- Concrete check of `card_cliqueUniversalFamily_ge` on `Fin 6` with `Δ = 2`, `U = {0}`,
and `W = ∅`. -/
theorem cliqueUniversalFamily_fin_six_card_ge :
    (2 : ℝ) ^ ((4 : ℝ) / 9) ≤
      ((cliqueUniversalFamily ({0} : Finset (Fin 6)) ∅ 2).card : ℝ) := by
  have h := card_cliqueUniversalFamily_ge (V := Fin 6) (U := {0}) (W := ∅) (Δ := 2)
    (Finset.disjoint_empty_right _) (by decide) (by decide) (by decide) (by decide)
  simpa [show ((6 : ℝ) - 2) / 2 = 2 by norm_num,
    show ((2 : ℝ) ^ 2 / 9) = 4 / 9 by norm_num] using h

end ConcreteChecks

end Papers.arxiv_2404_03472
