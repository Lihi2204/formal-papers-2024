/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Coleman, Gabrielle Fischberg, Charles
   Gong, Joshua Harrington, Tony W. H. Wong, "Paired $(n-1)$-to-$(n-1)$ disjoint path covers in
   bipartite transposition-like graphs", arXiv:2402.11381, https://arxiv.org/abs/2402.11381,
   DOI: https://doi.org/10.1016/j.dam.2025.07.038. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PairedPathCover.Defs
public import PaperLib.Combinatorics.SimpleGraph.PairedPathCover.Basic
public import Papers.arxiv_2402_11381.Cayley
public import Papers.arxiv_2402_11381.Weld
public import Papers.arxiv_2402_11381.TranspositionLike
public import Papers.arxiv_2402_11381.InductionStep
public import Papers.arxiv_2402_11381.BaseRanks23
public import Papers.arxiv_2402_11381.BaseRank4

/-!
# Main Theorems of `arXiv:2402.11381`

This module formalizes the main theorems of Coleman–Fischberg–Gong–Harrington–Wong,
*"Paired $(n-1)$-to-$(n-1)$ Disjoint Path Covers in Bipartite Transposition-Like Graphs"*
(`arXiv:2402.11381`), assembling Proposition 1.1, Theorem 1.5 (and its shifted restatement for
rank `n + 1`), its rank-4 base specialization, and the application to the Cayley transposition
graph `transpositionGraph n` (`Γ(S_n, T_n)`).

## Main declarations

* `Papers.arxiv_2402_11381.proposition_differentk_a`,
  `Papers.arxiv_2402_11381.proposition_differentk_b`,
  `Papers.arxiv_2402_11381.proposition_differentk_c`: Proposition 1.1.
* `Papers.arxiv_2402_11381.evenOrUnitTranspositionLike_rank_four_small`: Theorem 1.5 part `(c)`.
* `Papers.arxiv_2402_11381.theorem_transpositionDPC`: Theorem 1.5.
* `Papers.arxiv_2402_11381.theorem_transpositionDPC_succ`: shifted restatement of Theorem 1.5
  (`theoremmain`) at rank `n + 1` for `n ≥ 1`.
* `Papers.arxiv_2402_11381.transpositionGraph_bipartitePairedPathCoverable`: specialization of
  Theorem 1.5 to `transpositionGraph n` for all `n ≥ 2` (with concrete non-vacuity witnesses at
  ranks `2, 3, 4, 5`).

## Source correspondence

* `main.tex`:
  * Proposition 1.1 (`\label{prop:differentk}`, parts `(a)`, `(b)`, `(c)`):
    `proposition_differentk_a`, `proposition_differentk_b`, `proposition_differentk_c`.
  * Theorem 1.5: `theorem_transpositionDPC`.
  * Restatement of Theorem 1.5 (`theoremmain`): `theorem_transpositionDPC_succ`.
  * Theorem 1.5(c): `evenOrUnitTranspositionLike_rank_four_small`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_11381

open SimpleGraph

section Proposition11

variable {V : Type*} {G : SimpleGraph V}

/-- Descent for paired disjoint path coverability: if `G` is paired `k`-to-`k` disjoint path
coverable with `2 * k ≤ Nat.card V`, then `G` is paired `ℓ`-to-`ℓ` disjoint path coverable for
every `1 ≤ ℓ ≤ k`. -/
theorem proposition_differentk_a {k ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k)
    (hcard : 2 * k ≤ Nat.card V) (hG : G.IsPairedPathCoverable k) :
    G.IsPairedPathCoverable ℓ :=
  hG.mono_of_le hℓ hℓk hcard

/-- Descent for balanced paired disjoint path coverability: if `G` is balanced paired
`k`-to-`k` disjoint path coverable with respect to an equitable bipartition `(V₁, V₂)` and
`2 * k ≤ Nat.card V`, then `G` is balanced paired `ℓ`-to-`ℓ` disjoint path coverable with respect
to `(V₁, V₂)` for every `1 ≤ ℓ ≤ k`. -/
theorem proposition_differentk_b {V₁ V₂ : Set V} {k ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k)
    (hcard : 2 * k ≤ Nat.card V) (hEq : G.IsEquitableBipartition V₁ V₂)
    (hG : G.IsBalancedPairedPathCoverableWith V₁ V₂ k) :
    G.IsBalancedPairedPathCoverableWith V₁ V₂ ℓ :=
  hG.mono_of_le hℓ hℓk hcard hEq

/-- Descent for side-prescribed paired disjoint path coverability: if `G` is an equitable bipartite
graph with partite sets `V₁` and `V₂` (`k ≤ V₁.ncard`) that admits a `k`-PDPC for every choice of
`k`-subsets `S ⊆ V₁` and `T ⊆ V₂`, then for every `1 ≤ ℓ ≤ k`, `G` admits an `ℓ`-PDPC for every
choice of `ℓ`-subsets `S ⊆ V₁` and `T ⊆ V₂`. -/
theorem proposition_differentk_c {V₁ V₂ : Set V} {k ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k)
    (hcard : k ≤ V₁.ncard) (hEq : G.IsEquitableBipartition V₁ V₂)
    (hG : G.IsBipartitePairedPathCoverableWith V₁ V₂ k) :
    G.IsBipartitePairedPathCoverableWith V₁ V₂ ℓ :=
  hG.mono_of_le hℓ hℓk hcard hEq

end Proposition11

section MainTheorem

private lemma isBipartitePairedPathCoverableWith_of_isEmpty {V : Type*} {G : SimpleGraph V}
    {V₁ V₂ : Set V} (hbip : G.IsFullBipartition V₁ V₂) {k : ℕ} (hk : 1 ≤ k) (he : IsEmpty V) :
    G.IsBipartitePairedPathCoverableWith V₁ V₂ k := by
  rw [isBipartitePairedPathCoverableWith_def]
  exact ⟨hbip, fun s _ _ _ _ _ ↦ (he.false (s ⟨0, hk⟩)).elim⟩

private lemma six_mul_le_factorial : ∀ {m : ℕ}, 4 ≤ m → 6 * m ≤ m.factorial
  | 4, _ => by decide
  | m + 5, _ => by
    have ih : 6 * (m + 4) ≤ (m + 4).factorial := six_mul_le_factorial (by omega)
    rw [Nat.factorial_succ]
    calc 6 * (m + 5) ≤ 2 * (6 * (m + 4)) := by omega
      _ ≤ (m + 4 + 1) * (m + 4).factorial :=
        Nat.mul_le_mul (by omega) ih

/-- Side-prescribed `3`-to-`3` paired disjoint path coverability at rank `4`: every bipartite
even-or-unit transposition-like graph `G` of rank `4` admits a `3`-PDPC for every choice of
`3`-subsets `S ⊆ V₁` and `T ⊆ V₂`. -/
theorem evenOrUnitTranspositionLike_rank_four_small {V : Type*} {G : SimpleGraph V}
    {V₁ V₂ : Set V} (hG : IsEvenOrUnitTranspositionLike G 4) (hbip : G.IsFullBipartition V₁ V₂) :
    G.IsBipartitePairedPathCoverableWith V₁ V₂ 3 := by
  by_cases hne : Nonempty V
  · obtain ⟨ℓ, L, hℓ, hw, hlayers⟩ := isEvenOrUnitTranspositionLike_succ_succ.mp hG
    have hcard : ∀ j : Fin ℓ, 6 ≤ (L j).ncard := fun j ↦ by
      have hne_j : Nonempty ↥(L j) := by
        obtain ⟨v⟩ := hne
        have hv : v ∈ L (hw.layerIndex v) := hw.mem_layerIndex v
        have hpos : 0 < (L j).ncard := by
          rw [hw.ncard_layer_eq j (hw.layerIndex v)]
          have : Finite ↥(L (hw.layerIndex v)) := (hlayers (hw.layerIndex v)).finite
          exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, hv⟩
        have : Finite ↥(L j) := (hlayers j).finite
        exact ((Set.ncard_pos (Set.toFinite _)).mp hpos).to_subtype
      have hfac := (hlayers j).isTranspositionLike.factorial_le_natCard
      rw [Nat.card_coe_set_eq] at hfac
      exact (by decide : 6 ≤ (2 + 1).factorial).trans hfac
    have hbp : ∀ j : Fin ℓ, (G.induce (L j)).IsBipartitePairedPathCoverable 2 := fun j ↦ by
      have hbip_j := hbip.induce (L j)
      have hEq_j := (hlayers j).isTranspositionLike.isEquitableBipartition (by decide) hbip_j
      exact (isBipartitePairedPathCoverable_def 2).mpr
        ⟨Subtype.val ⁻¹' V₁, Subtype.val ⁻¹' V₂, hEq_j,
          evenOrUnitTranspositionLike_rank_three_bipartitePairedPathCoverable (hlayers j) hbip_j⟩
    exact rank_four_weld_bipartitePairedPathCoverable hw hbip hℓ hcard hbp
  · rw [not_nonempty_iff] at hne
    exact isBipartitePairedPathCoverableWith_of_isEmpty hbip (by decide) hne

/-- Side-prescribed `(n - 1)`-to-`(n - 1)` paired disjoint path coverability of bipartite
transposition-like graphs: let `n ≥ 2` and let `G` be a bipartite transposition-like graph of
rank `n` with partite sets `V₁` and `V₂`, such that every rank-`1` base graph in its weld
decomposition is either a single vertex or has an even number of vertices. Then for every choice
of `(n - 1)`-subsets `S ⊆ V₁` and `T ⊆ V₂`, `G` admits an `(n - 1)`-PDPC. -/
theorem theorem_transpositionDPC :
    ∀ {n : ℕ}, 2 ≤ n → ∀ {V : Type*} {G : SimpleGraph V} {V₁ V₂ : Set V},
      IsEvenOrUnitTranspositionLike G n → G.IsFullBipartition V₁ V₂ →
      G.IsBipartitePairedPathCoverableWith V₁ V₂ (n - 1)
  | 0, hn, _, _, _, _, _, _ => absurd hn (by omega)
  | 1, hn, _, _, _, _, _, _ => absurd hn (by omega)
  | 2, _, _, _, _, _, hG, hbip =>
    evenOrUnitTranspositionLike_rank_two_bipartitePairedPathCoverable hG hbip
  | 3, _, _, _, _, _, hG, hbip =>
    evenOrUnitTranspositionLike_rank_three_bipartitePairedPathCoverable hG hbip
  | 4, _, _, _, _, _, hG, hbip =>
    evenOrUnitTranspositionLike_rank_four_small hG hbip
  | m + 5, _, V, G, V₁, V₂, hG, hbip => by
    by_cases hne : Nonempty V
    · obtain ⟨ℓ, L, hℓ, hw, hlayers⟩ := isEvenOrUnitTranspositionLike_succ_succ.mp hG
      have hcard : ∀ j : Fin ℓ, 4 * (m + 4) - 2 ≤ (L j).ncard := fun j ↦ by
        have hne_j : Nonempty ↥(L j) := by
          obtain ⟨v⟩ := hne
          have hv : v ∈ L (hw.layerIndex v) := hw.mem_layerIndex v
          have hpos : 0 < (L j).ncard := by
            rw [hw.ncard_layer_eq j (hw.layerIndex v)]
            have : Finite ↥(L (hw.layerIndex v)) := (hlayers (hw.layerIndex v)).finite
            exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, hv⟩
          have : Finite ↥(L j) := (hlayers j).finite
          exact ((Set.ncard_pos (Set.toFinite _)).mp hpos).to_subtype
        have hfac := (hlayers j).isTranspositionLike.factorial_le_natCard
        rw [Nat.card_coe_set_eq] at hfac
        have h6 : 6 * (m + 4) ≤ (m + 4).factorial := six_mul_le_factorial (by omega)
        have hfac' : (m + 4).factorial ≤ (L j).ncard := by simpa only [Nat.add_assoc] using hfac
        omega
      have hbp : ∀ j : Fin ℓ, (G.induce (L j)).IsBipartitePairedPathCoverable ((m + 4) - 1) :=
        fun j ↦ by
          have hbip_j := hbip.induce (L j)
          have hEq_j :=
            (hlayers j).isTranspositionLike.isEquitableBipartition (by omega) hbip_j
          exact (isBipartitePairedPathCoverable_def ((m + 4) - 1)).mpr
            ⟨Subtype.val ⁻¹' V₁, Subtype.val ⁻¹' V₂, hEq_j,
              theorem_transpositionDPC (n := m + 4) (by omega) (hlayers j) hbip_j⟩
      have hres := proposition_inductionDPC hw hbip (n := m + 4) (by omega) hℓ hcard hbp
      simpa only [show m + 5 - 1 = m + 4 by omega] using hres
    · rw [not_nonempty_iff] at hne
      exact isBipartitePairedPathCoverableWith_of_isEmpty hbip (by omega) hne

/-- Shifted rank-`(n + 1)` formulation of side-prescribed paired disjoint path coverability: for
every positive integer `n ≥ 1`, every bipartite even-or-unit transposition-like graph `G` of rank
`n + 1` with partite sets `V₁` and `V₂` admits an `n`-PDPC for every choice of `n`-subsets
`S ⊆ V₁` and `T ⊆ V₂`. -/
theorem theorem_transpositionDPC_succ {n : ℕ} (hn : 1 ≤ n) {V : Type*} {G : SimpleGraph V}
    {V₁ V₂ : Set V} (hG : IsEvenOrUnitTranspositionLike G (n + 1))
    (hbip : G.IsFullBipartition V₁ V₂) :
    G.IsBipartitePairedPathCoverableWith V₁ V₂ n := by
  simpa only [Nat.add_sub_cancel] using theorem_transpositionDPC (n := n + 1) (by omega) hG hbip

/-- Side-prescribed `IsBipartitePairedPathCoverable` formulation for bipartite even-or-unit
transposition-like graphs of rank `n ≥ 2`: every such graph is equitable and side-prescribed
`(n - 1)`-to-`(n - 1)` disjoint path coverable. -/
theorem theorem_transpositionDPC_bipartitePairedPathCoverable {n : ℕ} (hn : 2 ≤ n)
    {V : Type*} {G : SimpleGraph V} (hG : IsEvenOrUnitTranspositionLike G n)
    (hbip : G.IsBipartite) :
    G.IsBipartitePairedPathCoverable (n - 1) := by
  obtain ⟨V₁, V₂, hBip⟩ := hbip.exists_isFullBipartition
  exact (isBipartitePairedPathCoverable_def (n - 1)).mpr
    ⟨V₁, V₂, hG.isTranspositionLike.isEquitableBipartition hn hBip,
      theorem_transpositionDPC hn hG hBip⟩

end MainTheorem

section CayleyApplication

/-- Side-prescribed `(n - 1)`-to-`(n - 1)` paired disjoint path coverability of the Cayley
transposition graph `transpositionGraph n` (`Γ(S_n, T_n)`): for every `n ≥ 2`,
`transpositionGraph n` admits an `(n - 1)`-PDPC for every choice of `(n - 1)`-subsets `S` of even
permutations and `T` of odd permutations. -/
theorem transpositionGraph_bipartitePairedPathCoverable {n : ℕ} (hn : 2 ≤ n) :
    (transpositionGraph n).IsBipartitePairedPathCoverableWith
      {σ : Equiv.Perm (Fin n) | Equiv.Perm.sign σ = 1}
      {σ : Equiv.Perm (Fin n) | Equiv.Perm.sign σ = -1} (n - 1) :=
  theorem_transpositionDPC hn (isEvenOrUnitTranspositionLike_transpositionGraph (by omega))
    (isFullBipartition_def.mpr
      ⟨isBipartiteWith_transpositionGraph n, union_sign_transpositionGraph n⟩)

/-- Concrete non-vacuity witnesses on the Cayley transposition graphs of ranks `2, 3, 4, 5`
(of orders `2, 6, 24, 120`). -/
theorem transpositionGraph_main_witnesses :
    (transpositionGraph 2).IsHamiltonianLaceable ∧
      (transpositionGraph 3).IsBipartitePairedPathCoverable 2 ∧
      (transpositionGraph 4).IsBipartitePairedPathCoverable 3 ∧
      (transpositionGraph 5).IsBipartitePairedPathCoverable 4 := by
  have hbip : ∀ n, (transpositionGraph n).IsBipartite := fun n ↦
    (isFullBipartition_def.mpr
      ⟨isBipartiteWith_transpositionGraph n, union_sign_transpositionGraph n⟩).isBipartite
  exact ⟨evenOrUnitTranspositionLike_rank_two_hamiltonianLaceable
      (isEvenOrUnitTranspositionLike_transpositionGraph (by decide)) (hbip 2),
    theorem_transpositionDPC_bipartitePairedPathCoverable (by decide)
      (isEvenOrUnitTranspositionLike_transpositionGraph (by decide)) (hbip 3),
    theorem_transpositionDPC_bipartitePairedPathCoverable (by decide)
      (isEvenOrUnitTranspositionLike_transpositionGraph (by decide)) (hbip 4),
    theorem_transpositionDPC_bipartitePairedPathCoverable (by decide)
      (isEvenOrUnitTranspositionLike_transpositionGraph (by decide)) (hbip 5)⟩

end CayleyApplication

end Papers.arxiv_2402_11381
