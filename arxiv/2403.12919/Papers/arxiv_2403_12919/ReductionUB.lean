/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Gao, Suyun Jiang, Hong Liu and Maya
   Sankar, "Generalized Ramsey--Tur\'an density for cliques", arXiv:2403.12919 (v1),
   https://arxiv.org/abs/2403.12919v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Uniform
public import Papers.arxiv_2403_12919.Defs

import PaperLib.Combinatorics.Regularity.PartiteCounting
import Mathlib.Combinatorics.SimpleGraph.Regularity.Lemma
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regularity Upper Bound for Generalized Ramsey–Turán Density

This module formalizes Section 2.1 (Upper bound) of Gao–Jiang–Liu–Sankar,
*Generalized Ramsey–Turán density for cliques*, reducing the $K_s$-density of any $K_t$-free
graph with sublinear independence number to the $K_s$-density of a $\mathcal{K}_t$-free
weighted graph via Szemerédi's regularity lemma and the unequal-part multipartite graph
counting lemma.

## Main declarations

- `RamseyTuran.prod_sub_prod_le_card_mul`: telescoping product comparison for sequences in
  $[0, 1]$ satisfying $x_i \le y_i + \delta$.
- `RamseyTuran.exists_clique_of_regular_dense_parts`,
  `RamseyTuran.card_add_card_lt_of_cliqueFree_of_regular_dense_parts`: Claim
  `\ref{reduction-UB-claim}`, embedding a clique of size $|S_1| + |S_2|$ into dense
  $\varepsilon$-regular vertex classes with small independence number, and deducing
  $|S_1| + |S_2| < t$ under $K_t$-freeness.
- `RamseyTuran.exists_weightedGraph_cliqueDensity_add_ge`: Theorem `\ref{reduction-UB}`,
  producing for any $K_t$-free graph $G$ with $\alpha(G) \le \delta' |V(G)|$ a
  $\mathcal{K}_t$-free weighted graph $R$ with $d_{K_s}(G) \le d_{K_s}(R) + 4 s^2 \delta$.
- `RamseyTuran.graphCliqueDensity_le_weightedTuranDensity_add`,
  `RamseyTuran.eventually_ramseyTuranNumberReal_div_choose_le`,
  `RamseyTuran.ramseyTuranDensity_le_weightedTuranDensity`: upper bound corollaries for
  Theorem `\ref{thm:reduction-to-R}`, showing $\varrho_s(K_t) \le \pi_s(\mathcal{K}_t)$.

## Source correspondence

Corresponds to `main.tex`, Section 2.1 (lines 704–839):
- Lines 826–830 (product telescoping inequality): `RamseyTuran.prod_sub_prod_le_card_mul`.
- Claim `\ref{reduction-UB-claim}` (lines 743–781):
  `RamseyTuran.exists_clique_of_regular_dense_parts`,
  `RamseyTuran.card_add_card_lt_of_cliqueFree_of_regular_dense_parts`.
- Theorem `\ref{reduction-UB}` (lines 733–838):
  `RamseyTuran.exists_weightedGraph_cliqueDensity_add_ge`.
- Upper bound half of Theorem `\ref{thm:reduction-to-R}`:
  `RamseyTuran.graphCliqueDensity_le_weightedTuranDensity_add`,
  `RamseyTuran.eventually_ramseyTuranNumberReal_div_choose_le`,
  `RamseyTuran.ramseyTuranDensity_le_weightedTuranDensity`.
-/

@[expose] public section

open Finset Filter
open scoped Topology

namespace Papers.arxiv_2403_12919

namespace RamseyTuran

/-! ### 1. Product Telescoping Inequality -/

section ProductTelescoping

/-- If $x_i, y_i \in [0, 1]$ satisfy $x_i \le y_i + \delta$ for all $i \in S$ with $\delta \ge 0$,
then $\prod_{i \in S} x_i - \prod_{i \in S} y_i \le |S| \delta$. -/
theorem prod_sub_prod_le_card_mul {ι : Type*} (S : Finset ι) (x y : ι → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hx0 : ∀ i ∈ S, 0 ≤ x i) (hx1 : ∀ i ∈ S, x i ≤ 1)
    (hy0 : ∀ i ∈ S, 0 ≤ y i) (hy1 : ∀ i ∈ S, y i ≤ 1) (hxy : ∀ i ∈ S, x i ≤ y i + δ) :
    ∏ i ∈ S, x i - ∏ i ∈ S, y i ≤ (S.card : ℝ) * δ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hx0' : ∀ i ∈ S, 0 ≤ x i := fun i hi ↦ hx0 i (mem_insert_of_mem hi)
    have hx1' : ∀ i ∈ S, x i ≤ 1 := fun i hi ↦ hx1 i (mem_insert_of_mem hi)
    have hy0' : ∀ i ∈ S, 0 ≤ y i := fun i hi ↦ hy0 i (mem_insert_of_mem hi)
    have hy1' : ∀ i ∈ S, y i ≤ 1 := fun i hi ↦ hy1 i (mem_insert_of_mem hi)
    have hxy' : ∀ i ∈ S, x i ≤ y i + δ := fun i hi ↦ hxy i (mem_insert_of_mem hi)
    have hPx0 : 0 ≤ ∏ i ∈ S, x i := prod_nonneg hx0'
    have hPx1 : ∏ i ∈ S, x i ≤ 1 := prod_le_one₀ hx0' hx1'
    have hya0 : 0 ≤ y a := hy0 a (mem_insert_self a S)
    have hya1 : y a ≤ 1 := hy1 a (mem_insert_self a S)
    have hxa : x a - y a ≤ δ := by linarith [hxy a (mem_insert_self a S)]
    have hih := ih hx0' hx1' hy0' hy1' hxy'
    rw [prod_insert ha, prod_insert ha, card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    have h1 : (x a - y a) * ∏ i ∈ S, x i ≤ δ :=
      (mul_le_mul_of_nonneg_right hxa hPx0).trans (mul_le_of_le_one_right hδ hPx1)
    have h2 : y a * (∏ i ∈ S, x i - ∏ i ∈ S, y i) ≤ (S.card : ℝ) * δ :=
      (mul_le_mul_of_nonneg_left hih hya0).trans
        (mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg _) hδ) hya1)
    linarith

end ProductTelescoping

/-! ### 2. Clique Embedding in Regular Dense Parts (Claim `\ref{reduction-UB-claim}`) -/

section RegularCliqueEmbedding

/-- In an $\varepsilon$-uniform pair $(A, B)$ with edge density strictly above $d_0$, fewer than
$\varepsilon |A|$ vertices in any $W_1 \subseteq A$ have fewer than $(d_0 - \varepsilon) |W_2|$
neighbors in a large subset $W_2 \subseteq B$ with $|W_2| \ge \varepsilon |B|$. -/
private lemma card_lowDegree_lt_of_isUniform {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B W₁ W₂ : Finset V} {ε d₀ : ℝ}
    (hA : A.Nonempty) (hB : B.Nonempty) (hε : 0 < ε) (hunif : G.IsUniform ε A B)
    (hdens : d₀ < (G.edgeDensity A B : ℝ)) (hW₁ : W₁ ⊆ A) (hW₂ : W₂ ⊆ B)
    (hW₂_card : (B.card : ℝ) * ε ≤ (W₂.card : ℝ)) :
    ((W₁.filter fun v ↦
        ((W₂.filter (G.Adj v)).card : ℝ) < (d₀ - ε) * (W₂.card : ℝ)).card : ℝ) <
      (A.card : ℝ) * ε := by
  classical
  set X : Finset V :=
    W₁.filter fun v ↦ ((W₂.filter (G.Adj v)).card : ℝ) < (d₀ - ε) * (W₂.card : ℝ)
  by_contra hge
  push Not at hge
  have hXsub : X ⊆ A := (filter_subset _ _).trans hW₁
  have hXpos : (0 : ℝ) < (X.card : ℝ) :=
    lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hA.card_pos) hε) hge
  have hW₂pos : (0 : ℝ) < (W₂.card : ℝ) :=
    lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hB.card_pos) hε) hW₂_card
  have hXne : X.Nonempty := card_pos.mp (Nat.cast_pos.mp hXpos)
  have hinter_card : (G.interedges X W₂).card = ∑ v ∈ X, (W₂.filter (G.Adj v)).card := by
    rw [SimpleGraph.interedges, Rel.interedges_eq_biUnion, card_biUnion]
    · refine sum_congr rfl fun v _ ↦ card_map _
    · intro u _ v _ huv
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hpu hpv
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hpu hpv
      rcases hpu with ⟨_, _, rfl⟩
      rcases hpv with ⟨_, _, hEq⟩
      exact huv (Prod.mk.inj hEq).1.symm
  have hinter_lt : ((G.interedges X W₂).card : ℝ) < (X.card : ℝ) * ((d₀ - ε) * (W₂.card : ℝ)) := by
    rw [hinter_card, Nat.cast_sum]
    calc ∑ v ∈ X, ((W₂.filter (G.Adj v)).card : ℝ)
        < ∑ _v ∈ X, (d₀ - ε) * (W₂.card : ℝ) :=
          sum_lt_sum_of_nonempty hXne fun v hv ↦ (mem_filter.mp hv).2
      _ = (X.card : ℝ) * ((d₀ - ε) * (W₂.card : ℝ)) := by
          rw [sum_const, nsmul_eq_mul]
  have hdens_lt : (G.edgeDensity X W₂ : ℝ) < d₀ - ε := by
    rw [SimpleGraph.edgeDensity_def, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast,
      Rat.cast_natCast, div_lt_iff₀ (mul_pos hXpos hW₂pos)]
    linarith
  have hclose := hunif hXsub hW₂ hge hW₂_card
  rw [abs_lt] at hclose
  linarith

/-- Any finset of vertices larger than the independence number of $G$ contains an adjacent pair. -/
private lemma exists_adj_of_indepNum_lt_card {V : Type*} [Finite V]
    (G : SimpleGraph V) {T : Finset V} (hT : G.indepNum < T.card) :
    ∃ u ∈ T, ∃ v ∈ T, G.Adj u v := by
  by_contra h
  push Not at h
  have hind : G.IsIndepSet (T : Set V) := fun u hu v hv _ ↦ h u hu v hv
  exact absurd hind.card_le_indepNum (not_le.mpr hT)

/-- **Regular dense parts clique construction**: given vertex classes `U : ι → Finset V` and sets
`S₂ ⊆ S₁` with `|S₁| ≤ t` such that distinct classes in `S₁` are `ε`-uniform with density `> δ`,
distinct classes in `S₂` have density `> 1 / 2 + δ`, and `α(G) ≤ 2 ε |U_i|` on `S₂`, the graph `G`
contains a clique of size `|S₁| + |S₂|`. -/
theorem exists_clique_of_regular_dense_parts {V ι : Type*} [Finite V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : ι → Finset V)
    {S₁ S₂ : Finset ι} {t : ℕ} {δ ε : ℝ}
    (hsub : S₂ ⊆ S₁) (hcard : S₁.card ≤ t) (ht : 2 ≤ t)
    (hδ1 : δ < 1) (hε0 : 0 < ε) (hεδ : ε < δ)
    (hparam : ((t : ℝ) + 1) * ε < (δ - ε) ^ (t - 1))
    (hne : ∀ i ∈ S₁, (U i).Nonempty)
    (hreg : ∀ i ∈ S₁, ∀ j ∈ S₁, i ≠ j →
      G.IsUniform ε (U i) (U j) ∧ δ < (G.edgeDensity (U i) (U j) : ℝ))
    (hheavy : ∀ i ∈ S₂, ∀ j ∈ S₂, i ≠ j → 1 / 2 + δ < (G.edgeDensity (U i) (U j) : ℝ))
    (hind : ∀ i ∈ S₂, (G.indepNum : ℝ) ≤ 2 * ε * ((U i).card : ℝ)) :
    ∃ C : Finset V, G.IsNClique (S₁.card + S₂.card) C := by
  classical
  set k : ℕ := (S₁ \ S₂).card
  set ℓ : ℕ := S₁.card
  have hℓ_eq : k + S₂.card = ℓ := card_sdiff_add_card_eq_card hsub
  let e₁ : Fin k ≃ ↥(S₁ \ S₂) := (S₁ \ S₂).equivFin.symm
  let e₂ : Fin S₂.card ≃ ↥S₂ := S₂.equivFin.symm
  let a : Fin ℓ → ι := fun p ↦
    if hp : p.val < k then (e₁ ⟨p.val, hp⟩).val
    else (e₂ ⟨p.val - k, by omega⟩).val
  have ha_mem₁ : ∀ p : Fin ℓ, a p ∈ S₁ := fun p ↦ by
    dsimp only [a]; split_ifs
    · exact sdiff_subset (e₁ _).property
    · exact hsub (e₂ _).property
  have ha_mem₂ : ∀ p : Fin ℓ, k ≤ p.val → a p ∈ S₂ := fun p hp ↦ by
    have hnot : ¬ p.val < k := by omega
    dsimp only [a]; rw [dite_eq_right hnot]; exact (e₂ _).property
  have ha_inj : Function.Injective a := by
    intro p q hpq
    by_cases hp : p.val < k <;> by_cases hq : q.val < k
    · dsimp only [a] at hpq
      rw [dite_eq_left hp, dite_eq_left hq] at hpq
      have hEq := e₁.injective (Subtype.ext hpq)
      exact Fin.ext (by simpa using congrArg Fin.val hEq)
    · exfalso
      dsimp only [a] at hpq
      rw [dite_eq_left hp, dite_eq_right hq] at hpq
      have h1 := (mem_sdiff.mp (e₁ ⟨p.val, hp⟩).property).2
      rw [hpq] at h1
      exact h1 (e₂ _).property
    · exfalso
      dsimp only [a] at hpq
      rw [dite_eq_right hp, dite_eq_left hq] at hpq
      have h1 := (mem_sdiff.mp (e₁ ⟨q.val, hq⟩).property).2
      rw [← hpq] at h1
      exact h1 (e₂ _).property
    · dsimp only [a] at hpq
      rw [dite_eq_right hp, dite_eq_right hq] at hpq
      have hEq := e₂.injective (Subtype.ext hpq)
      have hval : p.val - k = q.val - k := congrArg Fin.val hEq
      exact Fin.ext (by omega)
  have hde0 : 0 < δ - ε := sub_pos.mpr hεδ
  have hde1 : δ - ε ≤ 1 := by linarith
  have hstep : ∀ i : ℕ, i ≤ ℓ →
      ∃ C : Finset V, G.IsClique (C : Set V) ∧ C.card = i + (i - k) ∧
        ∀ j : Fin ℓ, i ≤ j.val →
          (δ - ε) ^ i * ((U (a j)).card : ℝ) ≤
            (((U (a j)).filter fun w ↦ ∀ u ∈ C, G.Adj u w).card : ℝ) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨∅, by simp, by simp, fun j _ ↦ ?_⟩
      simp
    | succ i ih =>
      intro hiℓ
      obtain ⟨C, hC_cl, hC_card, hC_nbhd⟩ := ih (Nat.le_of_succ_le hiℓ)
      let p : Fin ℓ := ⟨i, hiℓ⟩
      set W : Fin ℓ → Finset V := fun j ↦ (U (a j)).filter fun w ↦ ∀ u ∈ C, G.Adj u w
      have hW_sub : ∀ j : Fin ℓ, W j ⊆ U (a j) := fun j ↦ filter_subset _ _
      have hi_le : i ≤ t - 1 := by omega
      have hpow_ge : (δ - ε) ^ (t - 1) ≤ (δ - ε) ^ i :=
        pow_le_pow_of_le_one hde0.le hde1 hi_le
      have hW_eps : ∀ j : Fin ℓ, i ≤ j.val → ((U (a j)).card : ℝ) * ε ≤ ((W j).card : ℝ) := by
        intro j hj
        have h1 : ε ≤ (δ - ε) ^ (t - 1) := by
          have ht1 : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith
          nlinarith only [ht1, hε0, hparam]
        calc ((U (a j)).card : ℝ) * ε
            ≤ ((U (a j)).card : ℝ) * (δ - ε) ^ (t - 1) :=
              mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
          _ ≤ ((U (a j)).card : ℝ) * (δ - ε) ^ i :=
              mul_le_mul_of_nonneg_left hpow_ge (Nat.cast_nonneg _)
          _ = (δ - ε) ^ i * ((U (a j)).card : ℝ) := mul_comm _ _
          _ ≤ ((W j).card : ℝ) := hC_nbhd j hj
      let J : Finset (Fin ℓ) := Finset.univ.filter fun j ↦ i < j.val
      have hJ_card : J.card ≤ t - 1 := by
        have hJ_sub : J ⊆ Finset.univ.erase p := by
          intro j hj
          rw [mem_erase]
          exact ⟨fun h ↦ by subst h; exact (lt_irrefl i) (mem_filter.mp hj).2, mem_univ j⟩
        have h1 := card_le_card hJ_sub
        rw [card_erase_of_mem (mem_univ p), card_univ, Fintype.card_fin] at h1
        omega
      have hRem_card : ∀ (d₀ : ℝ),
          (∀ j ∈ J, d₀ < (G.edgeDensity (U (a p)) (U (a j)) : ℝ)) →
          2 * ε * ((U (a p)).card : ℝ) <
            ((W p \ J.biUnion fun j ↦ (W p).filter fun v ↦
              (((W j).filter (G.Adj v)).card : ℝ) < (d₀ - ε) * ((W j).card : ℝ)).card : ℝ) := by
        intro d₀ hd₀
        let X : Fin ℓ → Finset V := fun j ↦ (W p).filter fun v ↦
          (((W j).filter (G.Adj v)).card : ℝ) < (d₀ - ε) * ((W j).card : ℝ)
        have hX_lt : ∀ j ∈ J, ((X j).card : ℝ) < ((U (a p)).card : ℝ) * ε := by
          intro j hj
          have hlt : i < j.val := (mem_filter.mp hj).2
          have hne_pj : a p ≠ a j := fun h ↦ by
            have := congrArg Fin.val (ha_inj h)
            dsimp only [p] at this; omega
          exact card_lowDegree_lt_of_isUniform G (hne _ (ha_mem₁ p)) (hne _ (ha_mem₁ j)) hε0
            (hreg _ (ha_mem₁ p) _ (ha_mem₁ j) hne_pj).1 (hd₀ j hj)
            (hW_sub p) (hW_sub j) (hW_eps j (Nat.le_of_lt hlt))
        have hbi_le : ((J.biUnion X).card : ℝ) ≤ (J.card : ℝ) * (((U (a p)).card : ℝ) * ε) := by
          calc ((J.biUnion X).card : ℝ)
              ≤ ∑ j ∈ J, ((X j).card : ℝ) := by exact_mod_cast card_biUnion_le
            _ ≤ ∑ _j ∈ J, ((U (a p)).card : ℝ) * ε :=
                sum_le_sum fun j hj ↦ (hX_lt j hj).le
            _ = (J.card : ℝ) * (((U (a p)).card : ℝ) * ε) := by rw [sum_const, nsmul_eq_mul]
        have hsdiff_ge : ((W p).card : ℝ) - ((J.biUnion X).card : ℝ) ≤
            ((W p \ J.biUnion X).card : ℝ) := by
          have h1 : (W p).card ≤ (W p \ J.biUnion X).card + (J.biUnion X).card := by
            have := card_sdiff_add_card_inter (W p) (J.biUnion X)
            have h2 := card_le_card (inter_subset_right (s₁ := W p) (s₂ := J.biUnion X))
            omega
          have h1' : ((W p).card : ℝ) ≤
              ((W p \ J.biUnion X).card : ℝ) + ((J.biUnion X).card : ℝ) := by
            exact_mod_cast h1
          linarith
        have hAp_pos : (0 : ℝ) < ((U (a p)).card : ℝ) :=
          Nat.cast_pos.mpr (hne _ (ha_mem₁ p)).card_pos
        have hJ_cast : (J.card : ℝ) ≤ (t : ℝ) - 1 := by
          have : (J.card : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hJ_card
          rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one] at this
          exact this
        have hWp_ge : (δ - ε) ^ (t - 1) * ((U (a p)).card : ℝ) ≤ ((W p).card : ℝ) :=
          (mul_le_mul_of_nonneg_right hpow_ge (Nat.cast_nonneg _)).trans (hC_nbhd p le_rfl)
        have hbi_le' : ((J.biUnion X).card : ℝ) ≤ ((t : ℝ) - 1) * ε * ((U (a p)).card : ℝ) := by
          calc ((J.biUnion X).card : ℝ)
              ≤ (J.card : ℝ) * (((U (a p)).card : ℝ) * ε) := hbi_le
            _ ≤ ((t : ℝ) - 1) * (((U (a p)).card : ℝ) * ε) :=
                mul_le_mul_of_nonneg_right hJ_cast (mul_nonneg (Nat.cast_nonneg _) hε0.le)
            _ = ((t : ℝ) - 1) * ε * ((U (a p)).card : ℝ) := by ring
        have hgap : 2 * ε < (δ - ε) ^ (t - 1) - ((t : ℝ) - 1) * ε := by linarith
        nlinarith only [hAp_pos, hgap, hWp_ge, hbi_le', hsdiff_ge]
      by_cases hik : i < k
      · set T : Finset V := W p \ J.biUnion fun j ↦ (W p).filter fun v ↦
          (((W j).filter (G.Adj v)).card : ℝ) < (δ - ε) * ((W j).card : ℝ)
        have hT_pos : (0 : ℝ) < (T.card : ℝ) := by
          have h1 := hRem_card δ fun j hj ↦ by
            have hlt : i < j.val := (mem_filter.mp hj).2
            have hne_pj : a p ≠ a j := fun h ↦ by
              have := congrArg Fin.val (ha_inj h)
              dsimp only [p] at this; omega
            exact (hreg _ (ha_mem₁ p) _ (ha_mem₁ j) hne_pj).2
          have h2 : (0 : ℝ) < 2 * ε * ((U (a p)).card : ℝ) :=
            mul_pos (mul_pos two_pos hε0) (Nat.cast_pos.mpr (hne _ (ha_mem₁ p)).card_pos)
          linarith
        obtain ⟨v, hvT⟩ := card_pos.mp (Nat.cast_pos.mp hT_pos)
        have hvW : v ∈ W p := (mem_sdiff.mp hvT).1
        have hv_adj : ∀ u ∈ C, G.Adj u v := (mem_filter.mp hvW).2
        have hv_notMem : v ∉ C := fun h ↦ G.loopless.irrefl v (hv_adj v h)
        refine ⟨insert v C, ?_, ?_, ?_⟩
        · rw [coe_insert]
          exact hC_cl.insert fun u hu _ ↦ (hv_adj u hu).symm
        · rw [card_insert_of_notMem hv_notMem, hC_card]; omega
        · intro j hj
          have hjJ : j ∈ J := mem_filter.mpr ⟨mem_univ j, by omega⟩
          have hv_notX : v ∉ (W p).filter fun x ↦
              (((W j).filter (G.Adj x)).card : ℝ) < (δ - ε) * ((W j).card : ℝ) :=
            fun h ↦ (mem_sdiff.mp hvT).2 (mem_biUnion.mpr ⟨j, hjJ, h⟩)
          have hdeg : (δ - ε) * ((W j).card : ℝ) ≤ (((W j).filter (G.Adj v)).card : ℝ) := by
            by_contra hlt
            push Not at hlt
            exact hv_notX (mem_filter.mpr ⟨hvW, hlt⟩)
          have hfil : (U (a j)).filter (fun w ↦ ∀ u ∈ insert v C, G.Adj u w) =
              (W j).filter (G.Adj v) := by
            ext w; simp only [mem_filter, mem_insert, forall_eq_or_imp, W]; tauto
          rw [hfil, pow_succ', mul_assoc]
          exact (mul_le_mul_of_nonneg_left (hC_nbhd j (by omega)) hde0.le).trans hdeg
      · have hik' : k ≤ i := by omega
        set T : Finset V := W p \ J.biUnion fun j ↦ (W p).filter fun v ↦
          (((W j).filter (G.Adj v)).card : ℝ) < (1 / 2 + δ - ε) * ((W j).card : ℝ)
        have hT_gt : (G.indepNum : ℝ) < (T.card : ℝ) := by
          have h1 := hRem_card (1 / 2 + δ) fun j hj ↦ by
            have hlt : i < j.val := (mem_filter.mp hj).2
            have hne_pj : a p ≠ a j := fun h ↦ by
              have := congrArg Fin.val (ha_inj h)
              dsimp only [p] at this; omega
            exact hheavy _ (ha_mem₂ p hik') _ (ha_mem₂ j (by omega)) hne_pj
          exact lt_of_le_of_lt (hind _ (ha_mem₂ p hik')) h1
        obtain ⟨v₁, hv₁T, v₂, hv₂T, hadj₁₂⟩ :=
          exists_adj_of_indepNum_lt_card G (Nat.cast_lt.mp hT_gt)
        have hv₁W : v₁ ∈ W p := (mem_sdiff.mp hv₁T).1
        have hv₂W : v₂ ∈ W p := (mem_sdiff.mp hv₂T).1
        have hv₁_adj : ∀ u ∈ C, G.Adj u v₁ := (mem_filter.mp hv₁W).2
        have hv₂_adj : ∀ u ∈ C, G.Adj u v₂ := (mem_filter.mp hv₂W).2
        have hv₁_notMem : v₁ ∉ C := fun h ↦ G.loopless.irrefl v₁ (hv₁_adj v₁ h)
        have hv₂_notMem : v₂ ∉ C := fun h ↦ G.loopless.irrefl v₂ (hv₂_adj v₂ h)
        have hv₁₂_ne : v₁ ≠ v₂ := hadj₁₂.ne
        refine ⟨insert v₁ (insert v₂ C), ?_, ?_, ?_⟩
        · rw [coe_insert, coe_insert]
          refine (hC_cl.insert fun u hu _ ↦ (hv₂_adj u hu).symm).insert ?_
          intro u hu _
          rcases Set.mem_insert_iff.mp hu with rfl | huC
          · exact hadj₁₂
          · exact (hv₁_adj u huC).symm
        · rw [card_insert_of_notMem (by simp [hv₁₂_ne, hv₁_notMem]),
            card_insert_of_notMem hv₂_notMem, hC_card]
          omega
        · intro j hj
          have hjJ : j ∈ J := mem_filter.mpr ⟨mem_univ j, by omega⟩
          have hdeg : ∀ v ∈ T,
              (1 / 2 + δ - ε) * ((W j).card : ℝ) ≤ (((W j).filter (G.Adj v)).card : ℝ) := by
            intro v hvT'
            by_contra hlt
            push Not at hlt
            exact (mem_sdiff.mp hvT').2
              (mem_biUnion.mpr ⟨j, hjJ, mem_filter.mpr ⟨(mem_sdiff.mp hvT').1, hlt⟩⟩)
          have hd₁ := hdeg v₁ hv₁T
          have hd₂ := hdeg v₂ hv₂T
          have hfil : (U (a j)).filter (fun w ↦ ∀ u ∈ insert v₁ (insert v₂ C), G.Adj u w) =
              (W j).filter (G.Adj v₁) ∩ (W j).filter (G.Adj v₂) := by
            ext w
            simp only [mem_filter, mem_insert, mem_inter, forall_eq_or_imp, W]
            tauto
          have hinter_ge : (δ - ε) * ((W j).card : ℝ) ≤
              (((W j).filter (G.Adj v₁) ∩ (W j).filter (G.Adj v₂)).card : ℝ) := by
            have hu_le : (((W j).filter (G.Adj v₁) ∪ (W j).filter (G.Adj v₂)).card : ℝ) ≤
                ((W j).card : ℝ) := by
              exact_mod_cast card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
            have hadd : (((W j).filter (G.Adj v₁) ∪ (W j).filter (G.Adj v₂)).card : ℝ) +
                (((W j).filter (G.Adj v₁) ∩ (W j).filter (G.Adj v₂)).card : ℝ) =
                (((W j).filter (G.Adj v₁)).card : ℝ) + (((W j).filter (G.Adj v₂)).card : ℝ) := by
              exact_mod_cast card_union_add_card_inter _ _
            linarith
          rw [hfil, pow_succ', mul_assoc]
          exact (mul_le_mul_of_nonneg_left (hC_nbhd j (by omega)) hde0.le).trans hinter_ge
  obtain ⟨C, hC_cl, hC_card, _⟩ := hstep ℓ le_rfl
  exact ⟨C, hC_cl, by omega⟩

/-- **Regular dense parts clique bound ($K_t$-free conclusion)**: under the hypotheses of
`exists_clique_of_regular_dense_parts` with $G$ being $K_t$-free (without assuming $|S_1| \le t$),
the graph $G$ contains a clique of size $|S_1| + |S_2|$ and consequently $|S_1| + |S_2| < t$. -/
theorem card_add_card_lt_of_cliqueFree_of_regular_dense_parts {V ι : Type*} [Finite V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : ι → Finset V)
    {S₁ S₂ : Finset ι} {t : ℕ} {δ ε : ℝ}
    (hcf : G.CliqueFree t) (hsub : S₂ ⊆ S₁) (ht : 2 ≤ t)
    (hδ1 : δ < 1) (hε0 : 0 < ε) (hεδ : ε < δ)
    (hparam : ((t : ℝ) + 1) * ε < (δ - ε) ^ (t - 1))
    (hne : ∀ i ∈ S₁, (U i).Nonempty)
    (hreg : ∀ i ∈ S₁, ∀ j ∈ S₁, i ≠ j →
      G.IsUniform ε (U i) (U j) ∧ δ < (G.edgeDensity (U i) (U j) : ℝ))
    (hheavy : ∀ i ∈ S₂, ∀ j ∈ S₂, i ≠ j → 1 / 2 + δ < (G.edgeDensity (U i) (U j) : ℝ))
    (hind : ∀ i ∈ S₂, (G.indepNum : ℝ) ≤ 2 * ε * ((U i).card : ℝ)) :
    (∃ C : Finset V, G.IsNClique (S₁.card + S₂.card) C) ∧ S₁.card + S₂.card < t := by
  classical
  have hS₁_lt : S₁.card < t := by
    by_contra hge
    push Not at hge
    obtain ⟨S₁', hS₁'sub, hS₁'card⟩ := exists_subset_card_eq hge
    obtain ⟨C, hC⟩ := exists_clique_of_regular_dense_parts G U (S₁ := S₁') (S₂ := ∅)
      (empty_subset _) hS₁'card.le ht hδ1 hε0 hεδ hparam
      (fun i hi ↦ hne i (hS₁'sub hi))
      (fun i hi j hj hij ↦ hreg i (hS₁'sub hi) j (hS₁'sub hj) hij)
      (fun _ hi ↦ absurd hi (notMem_empty _))
      (fun _ hi ↦ absurd hi (notMem_empty _))
    rw [hS₁'card, card_empty, add_zero] at hC
    exact hcf C hC
  obtain ⟨C, hC⟩ := exists_clique_of_regular_dense_parts G U hsub hS₁_lt.le ht hδ1 hε0 hεδ
    hparam hne hreg hheavy hind
  refine ⟨⟨C, hC⟩, ?_⟩
  by_contra hge
  push Not at hge
  obtain ⟨C', hC'sub, hC'card⟩ := exists_subset_card_eq (hC.card_eq.symm ▸ hge)
  exact hcf C' ⟨hC.isClique.subset (coe_subset.mpr hC'sub), hC'card⟩

end RegularCliqueEmbedding

/-! ### 3. Weight-Tuple Sum Bounds and Theorem `\ref{reduction-UB}` -/

section ReductionUpperBound

/-- For any fixed distinct coordinates $i \ne j$ in $\mathrm{Fin}\,s$, summing
$\prod_k w(\sigma(k))$ over tuples $\sigma : \mathrm{Fin}\,s \to \mathrm{Fin}\,r$ satisfying a
predicate $P(\sigma(i), \sigma(j))$ collapses to $\sum_{(a, b) : P(a, b)} w(a) w(b)$ when
$\sum_a w(a) = 1$. -/
private lemma sum_prod_vWeight_filter_pair {s r : ℕ} (w : Fin r → ℝ) (hw : ∑ a : Fin r, w a = 1)
    {i j : Fin s} (hij : i ≠ j) (Q : Fin r → Fin r → Prop) [DecidableRel Q] :
    ∑ σ ∈ Finset.univ.filter (fun σ : Fin s → Fin r ↦ Q (σ i) (σ j)), ∏ k : Fin s, w (σ k) =
      ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin r × Fin r ↦ Q p.1 p.2),
        w p.1 * w p.2 := by
  let Rest := {k : Fin s // k ≠ i ∧ k ≠ j}
  let ext2 : (Fin r × Fin r) × (Rest → Fin r) → (Fin s → Fin r) := fun ⟨⟨a, b⟩, z⟩ k ↦
    if hk1 : k = i then a else if hk2 : k = j then b else z ⟨k, hk1, hk2⟩
  have hbij : ∑ σ ∈ Finset.univ.filter (fun σ : Fin s → Fin r ↦ Q (σ i) (σ j)),
        ∏ k : Fin s, w (σ k) =
      ∑ q ∈ ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin r × Fin r ↦ Q p.1 p.2)) ×ˢ
          (Finset.univ : Finset (Rest → Fin r)),
        (w q.1.1 * w q.1.2) * ∏ k : Rest, w (q.2 k) := by
    refine sum_nbij' (fun σ ↦ ((σ i, σ j), fun k : Rest ↦ σ k.val)) ext2 ?_ ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [mem_filter, mem_univ, true_and, mem_product, and_true] at hσ ⊢
      exact hσ
    · rintro ⟨⟨a, b⟩, z⟩ hq
      simp only [mem_product, mem_filter, mem_univ, true_and, and_true] at hq ⊢
      simpa [ext2, hij.symm] using hq
    · intro σ _
      funext k
      dsimp only [ext2]
      split_ifs with hk1 hk2
      · subst hk1; rfl
      · subst hk2; rfl
      · rfl
    · rintro ⟨⟨a, b⟩, z⟩ _
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · simp [ext2]
      · simp [ext2, hij.symm]
      · funext ⟨k, hk1, hk2⟩
        simp [ext2, hk1, hk2]
    · intro σ _
      have hsplit : (Finset.univ : Finset (Fin s)) =
          insert i (insert j (Finset.univ.filter fun k : Fin s ↦ k ≠ i ∧ k ≠ j)) := by
        ext k; simp only [mem_univ, mem_insert, mem_filter, true_and, true_iff]; tauto
      have hi_not : i ∉ insert j (Finset.univ.filter fun k : Fin s ↦ k ≠ i ∧ k ≠ j) := by
        simp [hij]
      have hj_not : j ∉ Finset.univ.filter (fun k : Fin s ↦ k ≠ i ∧ k ≠ j) := by simp
      rw [hsplit, prod_insert hi_not, prod_insert hj_not, ← mul_assoc]
      congr 1
      symm
      exact prod_bij (fun (k : Rest) _ ↦ k.val)
        (fun k _ ↦ mem_filter.mpr ⟨mem_univ _, k.property⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun k hk ↦ ⟨⟨k, (mem_filter.mp hk).2⟩, mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
  have hrest : ∑ z : Rest → Fin r, ∏ k : Rest, w (z k) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Rest) (a : Fin r) ↦ w a)]
    simp [hw]
  rw [hbij, sum_product]
  refine sum_congr rfl fun p _ ↦ ?_
  dsimp only
  rw [← mul_sum, hrest, mul_one]

/-- Subadditivity of sums of nonnegative real-valued functions over a union of two finsets. -/
private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {A B : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ A ∪ B, f x ≤ ∑ x ∈ A, f x + ∑ x ∈ B, f x := by
  have h1 := sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  have h2 : 0 ≤ ∑ x ∈ A ∩ B, f x := sum_nonneg fun x _ ↦ hf x
  linarith

/-- Subadditivity of sums of nonnegative real-valued functions over a `Finset.biUnion`. -/
private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] {S : Finset α}
    {t : α → Finset β} {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ S.biUnion t, f x ≤ ∑ i ∈ S, ∑ x ∈ t i, f x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [biUnion_insert, sum_insert ha]
    exact (sum_union_le_of_nonneg hf).trans (add_le_add le_rfl ih)

/-- Weight-sum bound for tuples in `Fin s → Fin r` that are either non-injective or hit a bad pair
from a relation `Bad` of size at most `r^2 * ε`. -/
private lemma bad_tuples_weight_sum_le {s r : ℕ} (w : Fin r → ℝ)
    (hw0 : ∀ a, 0 ≤ w a) (hwsum : ∑ a, w a = 1) {ε : ℝ} (hε0 : 0 < ε) (hr : 0 < r)
    (hw_div : ∀ a, w a ≤ 2 / (r : ℝ)) (hw_eps : ∀ a, w a ≤ 2 * ε)
    (Bad : Fin r → Fin r → Prop) [DecidableRel Bad]
    (hBad_card : (((Finset.univ ×ˢ Finset.univ).filter fun q : Fin r × Fin r ↦ Bad q.1 q.2).card
      : ℝ) ≤ (r : ℝ) ^ 2 * ε)
    (S : Finset (Fin s → Fin r))
    (hS : ∀ σ ∈ S, ¬ Function.Injective σ ∨ ∃ i j : Fin s, i ≠ j ∧ Bad (σ i) (σ j)) :
    ∑ σ ∈ S, ∏ k : Fin s, w (σ k) ≤ 6 * (s : ℝ) ^ 2 * ε := by
  have hrR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  let B₁ : Finset (Fin s → Fin r) :=
    (Finset.univ : Finset (Fin s)).offDiag.biUnion fun p ↦
      Finset.univ.filter fun σ : Fin s → Fin r ↦ σ p.1 = σ p.2
  let B₂ : Finset (Fin s → Fin r) :=
    (Finset.univ : Finset (Fin s)).offDiag.biUnion fun p ↦
      Finset.univ.filter fun σ : Fin s → Fin r ↦ Bad (σ p.1) (σ p.2)
  have hcover : S ⊆ B₁ ∪ B₂ := by
    intro σ hσ
    rw [mem_union]
    rcases hS σ hσ with hni | ⟨i, j, hij, hbad⟩
    · left
      simp only [Function.Injective, not_forall] at hni
      rcases hni with ⟨i, j, heq, hij⟩
      exact mem_biUnion.mpr ⟨(i, j), mem_offDiag.mpr ⟨mem_univ _, mem_univ _, hij⟩,
        mem_filter.mpr ⟨mem_univ _, heq⟩⟩
    · right
      exact mem_biUnion.mpr ⟨(i, j), mem_offDiag.mpr ⟨mem_univ _, mem_univ _, hij⟩,
        mem_filter.mpr ⟨mem_univ _, hbad⟩⟩
  have hoff_card : (((Finset.univ : Finset (Fin s)).offDiag).card : ℝ) ≤ (s : ℝ) ^ 2 := by
    rw [offDiag_card, card_univ, Fintype.card_fin]
    exact_mod_cast (Nat.sub_le (s * s) s).trans_eq (sq s).symm
  have hB₁ : ∑ σ ∈ B₁, ∏ k : Fin s, w (σ k) ≤ 2 * (s : ℝ) ^ 2 * ε := by
    calc ∑ σ ∈ B₁, ∏ k : Fin s, w (σ k)
        ≤ ∑ p ∈ (Finset.univ : Finset (Fin s)).offDiag,
            ∑ σ ∈ Finset.univ.filter (fun σ : Fin s → Fin r ↦ σ p.1 = σ p.2),
              ∏ k : Fin s, w (σ k) :=
          sum_biUnion_le_of_nonneg fun _ ↦ prod_nonneg fun _ _ ↦ hw0 _
      _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin s)).offDiag, (2 * ε) := by
          refine sum_le_sum fun p hp ↦ ?_
          rw [sum_prod_vWeight_filter_pair w hwsum (mem_offDiag.mp hp).2.2]
          calc ∑ q ∈ (Finset.univ ×ˢ Finset.univ).filter (fun q : Fin r × Fin r ↦ q.1 = q.2),
                  w q.1 * w q.2
              = ∑ a : Fin r, w a * w a := by
                symm
                exact sum_nbij (fun a ↦ (a, a))
                  (fun _ _ ↦ mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, rfl⟩)
                  (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)
                  (fun q hq ↦ ⟨q.1, mem_univ _, Prod.ext rfl (mem_filter.mp hq).2⟩)
                  (fun _ _ ↦ rfl)
            _ ≤ ∑ a : Fin r, (2 * ε) * w a :=
                sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right (hw_eps a) (hw0 a)
            _ = 2 * ε := by rw [← mul_sum, hwsum, mul_one]
      _ = (((Finset.univ : Finset (Fin s)).offDiag).card : ℝ) * (2 * ε) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (s : ℝ) ^ 2 * (2 * ε) := mul_le_mul_of_nonneg_right hoff_card (by positivity)
      _ = 2 * (s : ℝ) ^ 2 * ε := by ring
  have hB₂ : ∑ σ ∈ B₂, ∏ k : Fin s, w (σ k) ≤ 4 * (s : ℝ) ^ 2 * ε := by
    calc ∑ σ ∈ B₂, ∏ k : Fin s, w (σ k)
        ≤ ∑ p ∈ (Finset.univ : Finset (Fin s)).offDiag,
            ∑ σ ∈ Finset.univ.filter (fun σ : Fin s → Fin r ↦ Bad (σ p.1) (σ p.2)),
              ∏ k : Fin s, w (σ k) :=
          sum_biUnion_le_of_nonneg fun _ ↦ prod_nonneg fun _ _ ↦ hw0 _
      _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin s)).offDiag, (4 * ε) := by
          refine sum_le_sum fun p hp ↦ ?_
          rw [sum_prod_vWeight_filter_pair w hwsum (mem_offDiag.mp hp).2.2 Bad]
          calc ∑ q ∈ (Finset.univ ×ˢ Finset.univ).filter (fun q : Fin r × Fin r ↦ Bad q.1 q.2),
                  w q.1 * w q.2
              ≤ ∑ _q ∈ (Finset.univ ×ˢ Finset.univ).filter (fun q : Fin r × Fin r ↦ Bad q.1 q.2),
                  (2 / (r : ℝ)) * (2 / (r : ℝ)) :=
                sum_le_sum fun q _ ↦
                  mul_le_mul (hw_div q.1) (hw_div q.2) (hw0 q.2) (by positivity)
            _ = (((Finset.univ ×ˢ Finset.univ).filter
                  (fun q : Fin r × Fin r ↦ Bad q.1 q.2)).card : ℝ) *
                  ((2 / (r : ℝ)) * (2 / (r : ℝ))) := by
                rw [sum_const, nsmul_eq_mul]
            _ ≤ ((r : ℝ) ^ 2 * ε) * ((2 / (r : ℝ)) * (2 / (r : ℝ))) :=
                mul_le_mul_of_nonneg_right hBad_card (by positivity)
            _ = 4 * ε := by field_simp [hrR.ne']; ring
      _ = (((Finset.univ : Finset (Fin s)).offDiag).card : ℝ) * (4 * ε) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (s : ℝ) ^ 2 * (4 * ε) := mul_le_mul_of_nonneg_right hoff_card (by positivity)
      _ = 4 * (s : ℝ) ^ 2 * ε := by ring
  calc ∑ σ ∈ S, ∏ k : Fin s, w (σ k)
      ≤ ∑ σ ∈ B₁ ∪ B₂, ∏ k : Fin s, w (σ k) :=
        sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ ↦ prod_nonneg fun _ _ ↦ hw0 _
    _ ≤ (∑ σ ∈ B₁, ∏ k : Fin s, w (σ k)) + ∑ σ ∈ B₂, ∏ k : Fin s, w (σ k) :=
        sum_union_le_of_nonneg fun _ ↦ prod_nonneg fun _ _ ↦ hw0 _
    _ ≤ 2 * (s : ℝ) ^ 2 * ε + 4 * (s : ℝ) ^ 2 * ε := add_le_add hB₁ hB₂
    _ = 6 * (s : ℝ) ^ 2 * ε := by ring

/-- The edge set of the complete graph $K_s$ has cardinality at most $s^2$. -/
private lemma card_edgeFinset_top_le_sq (s : ℕ) :
    ((⊤ : SimpleGraph (Fin s)).edgeFinset.card : ℝ) ≤ (s : ℝ) ^ 2 := by
  have h1 : (⊤ : SimpleGraph (Fin s)).edgeFinset.card ≤ Fintype.card (Sym2 (Fin s)) :=
    card_le_univ _
  rw [Sym2.card, Fintype.card_fin, Nat.choose_two_right] at h1
  have h2 : (s + 1) * s / 2 ≤ s * s := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp
    · exact Nat.div_le_of_le_mul (by nlinarith)
  have h3 : (⊤ : SimpleGraph (Fin s)).edgeFinset.card ≤ s ^ 2 := by
    calc (⊤ : SimpleGraph (Fin s)).edgeFinset.card
        ≤ (s + 1) * s / 2 := by simpa [Nat.add_sub_cancel] using h1
      _ ≤ s * s := h2
      _ = s ^ 2 := (sq s).symm
  exact_mod_cast h3

/-- **Regularity upper bound reduction**: let $2 \le s < t$ and $\delta \in (0, 1)$. There exists
$\delta' \in (0, 1)$ such that for every finite $K_t$-free graph $G$ with
$\alpha(G) \le \delta' |V(G)|$, there exists a $\mathcal{K}_t$-free weighted graph $R$ on
$\mathrm{Fin}\,r$ satisfying $d_{K_s}(G) \le d_{K_s}(R) + 4 s^2 \delta$. -/
theorem exists_weightedGraph_cliqueDensity_add_ge {s t : ℕ} (hs : 2 ≤ s) (hst : s < t)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ δ' : ℝ, 0 < δ' ∧ δ' < 1 ∧
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.CliqueFree t → (G.indepNum : ℝ) ≤ δ' * (Fintype.card V : ℝ) →
        ∃ (r : ℕ) (R : WeightedGraph (Fin r)),
          R.IsWeightedCliqueFree t ∧
          graphCliqueDensity G s ≤ R.cliqueDensity s + 4 * (s : ℝ) ^ 2 * δ := by
  set ε : ℝ := min (δ / 8) ((δ / 2) ^ (t - 1) / ((t : ℝ) + 2))
  have hε0 : 0 < ε := lt_min (by positivity) (div_pos (pow_pos (by positivity) _) (by positivity))
  have hε_le_div8 : ε ≤ δ / 8 := min_le_left _ _
  have hε_le_pow : ε ≤ (δ / 2) ^ (t - 1) / ((t : ℝ) + 2) := min_le_right _ _
  have hεδ : ε < δ := by linarith
  have hε_half : ε < 1 / 2 := by linarith
  have hparam : ((t : ℝ) + 1) * ε < (δ - ε) ^ (t - 1) := by
    have hpow : (δ / 2) ^ (t - 1) ≤ (δ - ε) ^ (t - 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith) (t - 1)
    have hlt : ((t : ℝ) + 1) * ((δ / 2) ^ (t - 1) / ((t : ℝ) + 2)) < (δ / 2) ^ (t - 1) := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      have hpos : (0 : ℝ) < (δ / 2) ^ (t - 1) := pow_pos (by positivity) _
      nlinarith only [hpos]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hε_le_pow (by positivity))
      (lt_of_lt_of_le hlt hpow)
  set l : ℕ := ⌈1 / ε⌉₊ + 1
  have hl_pos : 0 < l := Nat.succ_pos _
  have hl_ge : 1 / ε ≤ (l : ℝ) := by
    have : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have : (⌈1 / ε⌉₊ : ℝ) ≤ (l : ℝ) := by exact_mod_cast Nat.le_succ _
    linarith
  set M' : ℕ := max (SzemerediRegularity.bound ε l) l + 1
  have hM'_pos : (0 : ℝ) < (M' : ℝ) := by positivity
  set δ' : ℝ := ε / (2 * (M' : ℝ))
  have hδ'0 : 0 < δ' := by positivity
  have hδ'1 : δ' < 1 := by
    have h1 : (1 : ℝ) ≤ (M' : ℝ) := by exact_mod_cast (Nat.succ_pos _ : 1 ≤ M')
    rw [div_lt_one (by positivity)]
    linarith
  refine ⟨δ', hδ'0, hδ'1, ?_⟩
  intro V _ G _ hcf hind
  classical
  set N : ℕ := Fintype.card V
  by_cases hN0 : N = 0
  · refine ⟨1, completeBalancedWeightedGraph 1 Nat.zero_lt_one, ?_, ?_⟩
    · intro S₁ S₂ hwc
      have h1 : S₁.card ≤ 1 := by simpa using card_le_univ S₁
      have h2 : S₂.card ≤ 1 := by simpa using card_le_univ S₂
      have hsum := hwc.2.2.2.1
      omega
    · have hdens0 : graphCliqueDensity G s = 0 := by
        rw [graphCliqueDensity_def, show (Fintype.card V : ℝ) = 0 by exact_mod_cast hN0,
          zero_pow (by omega : s ≠ 0), div_zero]
      rw [hdens0]
      have hnn := (completeBalancedWeightedGraph 1 Nat.zero_lt_one).cliqueDensity_nonneg s
      positivity
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
    have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
    have hneV : Nonempty V := Fintype.card_pos_iff.mp hNpos
    have hind_ge_one : 1 ≤ G.indepNum := by
      obtain ⟨v₀⟩ := hneV
      have h1 : G.IsIndepSet (({v₀} : Finset V) : Set V) := by simp [SimpleGraph.IsIndepSet]
      simpa using h1.card_le_indepNum
    have hN_large : 2 * (M' : ℝ) / ε ≤ (N : ℝ) := by
      have h1 : (1 : ℝ) ≤ δ' * (N : ℝ) := (by exact_mod_cast hind_ge_one : (1 : ℝ) ≤ _).trans hind
      rw [show δ' * (N : ℝ) = ε * (N : ℝ) / (2 * (M' : ℝ)) by simp only [δ']; ring,
        le_div_iff₀ (by positivity)] at h1
      rw [div_le_iff₀ hε0]
      linarith
    have hN_ge_4M' : 4 * (M' : ℝ) ≤ (N : ℝ) := by
      have h1 : 4 * (M' : ℝ) ≤ 2 * (M' : ℝ) / ε := by
        rw [le_div_iff₀ hε0]
        nlinarith only [hε_half, hM'_pos]
      exact h1.trans hN_large
    have hlN : l ≤ N := by
      have h1 : (l : ℝ) ≤ (M' : ℝ) := by exact_mod_cast (le_max_right _ _).trans (Nat.le_succ _)
      have h2 : (l : ℝ) ≤ (N : ℝ) := by linarith
      exact_mod_cast h2
    obtain ⟨P, hP_eq, hP_lo, hP_hi, hP_unif⟩ := szemeredi_regularity G hε0 hlN
    set r : ℕ := P.parts.card
    have hr_pos : 0 < r := lt_of_lt_of_le hl_pos hP_lo
    have hr_posR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
    have hr_le_M' : (r : ℝ) ≤ (M' : ℝ) := by
      exact_mod_cast hP_hi.trans ((le_max_left _ _).trans (Nat.le_succ _))
    have hN_ge_4r : 4 * (r : ℝ) ≤ (N : ℝ) := by linarith
    have hinv_r_le : 1 / (r : ℝ) ≤ ε := by
      have h1 : 1 / ε ≤ (r : ℝ) := hl_ge.trans (Nat.cast_le.mpr hP_lo)
      rw [div_le_iff₀ hε0] at h1
      rw [div_le_iff₀ hr_posR]
      linarith
    let eParts : Fin r ≃ ↥P.parts := P.parts.equivFin.symm
    let U : Fin r → Finset V := fun i ↦ (eParts i).val
    have hU_mem : ∀ i : Fin r, U i ∈ P.parts := fun i ↦ (eParts i).property
    have hU_ne : ∀ i : Fin r, (U i).Nonempty := fun i ↦ P.nonempty_of_mem_parts (hU_mem i)
    have hU_card_lo : ∀ i : Fin r, (N : ℝ) / (2 * (r : ℝ)) ≤ ((U i).card : ℝ) := by
      intro i
      have havg : N / r ≤ (U i).card := by
        simpa [N, r] using hP_eq.average_le_card_part (hU_mem i)
      have hmod : N < (N / r + 1) * r := by
        have h1 := Nat.div_add_mod N r
        have h2 := Nat.mod_lt N hr_pos
        nlinarith only [h1, h2]
      have hmodR : (N : ℝ) < (((N / r : ℕ) : ℝ) + 1) * (r : ℝ) := by exact_mod_cast hmod
      have hdivR : (N : ℝ) / (r : ℝ) - 1 ≤ ((N / r : ℕ) : ℝ) := by
        rw [sub_le_iff_le_add, div_le_iff₀ hr_posR]; linarith
      have h1 : (N : ℝ) / (2 * (r : ℝ)) ≤ (N : ℝ) / (r : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (N : ℝ) / (2 * (r : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        have heq : (N : ℝ) / (r : ℝ) = (N : ℝ) / (2 * (r : ℝ)) + (N : ℝ) / (2 * (r : ℝ)) := by
          ring
        linarith
      exact h1.trans (hdivR.trans (Nat.cast_le.mpr havg))
    have hU_card_hi : ∀ i : Fin r, ((U i).card : ℝ) ≤ 2 * (N : ℝ) / (r : ℝ) := by
      intro i
      have hhi : (U i).card ≤ N / r + 1 := by
        simpa [N, r] using hP_eq.card_part_le_average_add_one (hU_mem i)
      have hdiv : ((N / r : ℕ) : ℝ) ≤ (N : ℝ) / (r : ℝ) := by
        rw [le_div_iff₀ hr_posR]
        exact_mod_cast Nat.div_mul_le_self N r
      have h1 : (1 : ℝ) ≤ (N : ℝ) / (r : ℝ) := by rw [le_div_iff₀ hr_posR]; linarith
      have hhiR : ((U i).card : ℝ) ≤ ((N / r : ℕ) : ℝ) + 1 := by exact_mod_cast hhi
      have h2 : (N : ℝ) / (r : ℝ) + (N : ℝ) / (r : ℝ) = 2 * (N : ℝ) / (r : ℝ) := by ring
      linarith
    have hsum_U : ∑ i : Fin r, ((U i).card : ℝ) = (N : ℝ) := by
      have h1 : ∑ i : Fin r, (U i).card = N := by
        calc ∑ i : Fin r, (U i).card
            = ∑ p : ↥P.parts, p.val.card := Equiv.sum_comp eParts (fun p : ↥P.parts ↦ p.val.card)
          _ = ∑ p ∈ P.parts, p.card := Finset.sum_coe_sort P.parts (fun p ↦ p.card)
          _ = N := by simpa [N] using P.sum_card_parts
      exact_mod_cast h1
    let R : WeightedGraph (Fin r) :=
      { vWeight := fun i ↦ ((U i).card : ℝ) / (N : ℝ)
        eWeight := fun i j ↦
          if i ≠ j ∧ G.IsUniform ε (U i) (U j) then
            max ((G.edgeDensity (U i) (U j) : ℝ) - δ) 0
          else 0
        vWeight_nonneg := fun _ ↦ by positivity
        sum_vWeight := by rw [← sum_div, hsum_U, div_self hNposR.ne']
        eWeight_nonneg := fun _ _ ↦ by split_ifs <;> [exact le_max_right _ _; exact le_rfl]
        eWeight_le_one := fun i j ↦ by
          split_ifs
          · refine max_le ?_ zero_le_one
            have hle1 : (G.edgeDensity (U i) (U j) : ℝ) ≤ 1 := by
              exact_mod_cast G.edgeDensity_le_one (U i) (U j)
            linarith
          · exact zero_le_one
        eWeight_symm := fun i j ↦ by
          have hcond : (i ≠ j ∧ G.IsUniform ε (U i) (U j)) ↔
              (j ≠ i ∧ G.IsUniform ε (U j) (U i)) :=
            and_congr ne_comm (G.isUniform_comm)
          split_ifs with h1 h2 h3
          · rw [G.edgeDensity_comm]
          · exact absurd (hcond.mp h1) h2
          · exact absurd (hcond.mpr h3) h1
          · rfl
        eWeight_self := fun i ↦ by simp }
    have hR_free : R.IsWeightedCliqueFree t := by
      intro S₁ S₂ hwc
      have hreg₁ : ∀ i ∈ S₁, ∀ j ∈ S₁, i ≠ j →
          G.IsUniform ε (U i) (U j) ∧ δ < (G.edgeDensity (U i) (U j) : ℝ) := by
        intro i hi j hj hij
        have hpos : 0 < R.eWeight i j := (hwc.2.2.2.2.1 hi hj hij).2
        dsimp only [R] at hpos
        split_ifs at hpos with hc
        · exact ⟨hc.2, by linarith [lt_max_iff.mp hpos |>.resolve_right (lt_irrefl 0)]⟩
        · exact absurd hpos (lt_irrefl 0)
      have hheavy₂ : ∀ i ∈ S₂, ∀ j ∈ S₂, i ≠ j →
          1 / 2 + δ < (G.edgeDensity (U i) (U j) : ℝ) := by
        intro i hi j hj hij
        have hgt : 1 / 2 < R.eWeight i j := (hwc.2.2.2.2.2 hi hj hij).2
        dsimp only [R] at hgt
        split_ifs at hgt with hc
        · have hmax := (lt_max_iff.mp hgt).resolve_right (by norm_num)
          linarith
        · norm_num at hgt
      have hind₂ : ∀ i ∈ S₂, (G.indepNum : ℝ) ≤ 2 * ε * ((U i).card : ℝ) := by
        intro i _
        have h1 : δ' ≤ ε / (2 * (r : ℝ)) :=
          div_le_div_of_nonneg_left hε0.le (by positivity) (by linarith)
        calc (G.indepNum : ℝ)
            ≤ δ' * (N : ℝ) := hind
          _ ≤ (ε / (2 * (r : ℝ))) * (N : ℝ) := mul_le_mul_of_nonneg_right h1 hNposR.le
          _ = ε * ((N : ℝ) / (2 * (r : ℝ))) := by ring
          _ ≤ ε * ((U i).card : ℝ) := mul_le_mul_of_nonneg_left (hU_card_lo i) hε0.le
          _ ≤ 2 * ε * ((U i).card : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      have hlt := (card_add_card_lt_of_cliqueFree_of_regular_dense_parts G U hcf hwc.1
        (by omega) hδ1 hε0 hεδ hparam (fun i _ ↦ hU_ne i) hreg₁ hheavy₂ hind₂).2
      have hsum := hwc.2.2.2.1
      omega
    refine ⟨r, R, hR_free, ?_⟩
    -- Partition labelled s-cliques by their part-index tuple `σ : Fin s → Fin r`.
    let partIdx : V → Fin r := fun v ↦ eParts.symm ⟨P.part v, P.part_mem.2 (mem_univ v)⟩
    have hpartIdx_iff : ∀ (v : V) (i : Fin r), partIdx v = i ↔ v ∈ U i := by
      intro v i
      dsimp only [partIdx, U]
      rw [Equiv.symm_apply_eq, Subtype.ext_iff, P.part_eq_iff_mem (eParts i).property]
    have hcount_eq : labelledCliqueCount G s =
        ∑ σ : Fin s → Fin r,
          (⊤ : SimpleGraph (Fin s)).partiteCopyCount G (fun k ↦ U (σ k)) := by
      rw [labelledCliqueCount_def]
      set S_K : Finset (Fin s → V) :=
        Finset.univ.filter fun f : Fin s → V ↦ ∀ i j : Fin s, i ≠ j → G.Adj (f i) (f j)
      rw [card_eq_sum_card_fiberwise (f := fun f k ↦ partIdx (f k))
        (t := Finset.univ) (fun _ _ ↦ mem_univ _)]
      refine sum_congr rfl fun σ _ ↦ ?_
      rw [SimpleGraph.partiteCopyCount_def]
      congr 1
      ext f
      simp only [mem_filter, mem_univ, true_and, SimpleGraph.mem_partiteCopies,
        SimpleGraph.top_adj, S_K]
      constructor
      · rintro ⟨hadj, rfl⟩
        exact ⟨fun k ↦ (hpartIdx_iff (f k) (partIdx (f k))).mp rfl, hadj⟩
      · rintro ⟨hmem, hadj⟩
        exact ⟨hadj, funext fun k ↦ (hpartIdx_iff (f k) (σ k)).mpr (hmem k)⟩
    -- Bound the vertex weights `R.vWeight i ≤ 2 / r ≤ 2 * ε`.
    have hvW_le_div : ∀ i : Fin r, R.vWeight i ≤ 2 / (r : ℝ) := by
      intro i
      dsimp only [R]
      rw [div_le_div_iff₀ hNposR hr_posR]
      have h1 := hU_card_hi i
      rw [le_div_iff₀ hr_posR] at h1
      linarith
    have hvW_le_eps : ∀ i : Fin r, R.vWeight i ≤ 2 * ε := fun i ↦
      (hvW_le_div i).trans (by rw [show 2 / (r : ℝ) = 2 * (1 / (r : ℝ)) by ring]; linarith)
    have hprod_vW : ∀ σ : Fin s → Fin r,
        (∏ k : Fin s, ((U (σ k)).card : ℝ)) / (N : ℝ) ^ s = ∏ k : Fin s, R.vWeight (σ k) := by
      intro σ
      have hNpow : (N : ℝ) ^ s = ∏ _k : Fin s, (N : ℝ) := by simp
      rw [hNpow, ← prod_div_distrib]
    -- Split tuples into good (injective and pairwise ε-uniform) and bad.
    let Good : (Fin s → Fin r) → Prop := fun σ ↦
      Function.Injective σ ∧ ∀ i j : Fin s, i ≠ j → G.IsUniform ε (U (σ i)) (U (σ j))
    let _ : DecidablePred Good := Classical.decPred _
    have hdens_split : graphCliqueDensity G s =
        (∑ σ ∈ Finset.univ.filter Good,
          (((⊤ : SimpleGraph (Fin s)).partiteCopyCount G (fun k ↦ U (σ k)) : ℝ) / (N : ℝ) ^ s)) +
        (∑ σ ∈ Finset.univ.filter (fun σ ↦ ¬ Good σ),
          (((⊤ : SimpleGraph (Fin s)).partiteCopyCount G (fun k ↦ U (σ k)) : ℝ) /
            (N : ℝ) ^ s)) := by
      rw [graphCliqueDensity_def, hcount_eq, Nat.cast_sum, sum_div,
        ← sum_filter_add_sum_filter_not Finset.univ Good]
    -- Bound the good tuples via `abs_partiteCopyCount_sub_le_of_isUniform` and product telescoping.
    have hgood_bound :
        ∑ σ ∈ Finset.univ.filter Good,
          (((⊤ : SimpleGraph (Fin s)).partiteCopyCount G (fun k ↦ U (σ k)) : ℝ) / (N : ℝ) ^ s) ≤
        R.cliqueDensity s + (s : ℝ) ^ 2 * (δ + ε) := by
      have hterm : ∀ σ ∈ Finset.univ.filter Good,
          (((⊤ : SimpleGraph (Fin s)).partiteCopyCount G (fun k ↦ U (σ k)) : ℝ) / (N : ℝ) ^ s) ≤
          (∏ k : Fin s, R.vWeight (σ k)) *
            (∏ e ∈ (⊤ : SimpleGraph (Fin s)).edgeFinset,
              Sym2.lift ⟨fun u₁ u₂ ↦ R.eWeight (σ u₁) (σ u₂),
                fun u₁ u₂ ↦ R.eWeight_symm (σ u₁) (σ u₂)⟩ e) +
          (∏ k : Fin s, R.vWeight (σ k)) * ((s : ℝ) ^ 2 * (δ + ε)) := by
        intro σ hσ
        have ⟨hinj, hunif⟩ := (mem_filter.mp hσ).2
        have hcnt := (⊤ : SimpleGraph (Fin s)).abs_partiteCopyCount_sub_le_of_isUniform G
          (fun k ↦ U (σ k)) (fun u w hadj ↦ hunif u w hadj)
        have hcnt_ub :
            (((⊤ : SimpleGraph (Fin s)).partiteCopyCount G (fun k ↦ U (σ k)) : ℝ)) ≤
            (∏ k : Fin s, ((U (σ k)).card : ℝ)) *
              (∏ e ∈ (⊤ : SimpleGraph (Fin s)).edgeFinset,
                G.pairEdgeDensity (fun k ↦ U (σ k)) e) +
            (((⊤ : SimpleGraph (Fin s)).edgeFinset.card : ℝ) * ε) *
              ∏ k : Fin s, ((U (σ k)).card : ℝ) := by
          linarith [(abs_le.mp hcnt).2]
        have hcnt_div :
            (((⊤ : SimpleGraph (Fin s)).partiteCopyCount G (fun k ↦ U (σ k)) : ℝ) / (N : ℝ) ^ s) ≤
            (∏ k : Fin s, R.vWeight (σ k)) *
              ((∏ e ∈ (⊤ : SimpleGraph (Fin s)).edgeFinset,
                G.pairEdgeDensity (fun k ↦ U (σ k)) e) +
              ((⊤ : SimpleGraph (Fin s)).edgeFinset.card : ℝ) * ε) := by
          have h1 := div_le_div_of_nonneg_right hcnt_ub (pow_nonneg hNposR.le s)
          rw [add_div, mul_div_right_comm, mul_div_assoc, hprod_vW σ] at h1
          linarith
        let y : Sym2 (Fin s) → ℝ := Sym2.lift
          ⟨fun u₁ u₂ ↦ R.eWeight (σ u₁) (σ u₂), fun u₁ u₂ ↦ R.eWeight_symm (σ u₁) (σ u₂)⟩
        have htele : ∏ e ∈ (⊤ : SimpleGraph (Fin s)).edgeFinset,
              G.pairEdgeDensity (fun k ↦ U (σ k)) e ≤
            (∏ e ∈ (⊤ : SimpleGraph (Fin s)).edgeFinset, y e) +
              ((⊤ : SimpleGraph (Fin s)).edgeFinset.card : ℝ) * δ := by
          have hsub := prod_sub_prod_le_card_mul (⊤ : SimpleGraph (Fin s)).edgeFinset
            (G.pairEdgeDensity (fun k ↦ U (σ k))) y hδ0.le
            (fun e _ ↦ G.pairEdgeDensity_nonneg _ e)
            (fun e _ ↦ G.pairEdgeDensity_le_one _ e)
            (fun e _ ↦ by
              induction e using Sym2.ind with | _ i j => exact R.eWeight_nonneg _ _)
            (fun e _ ↦ by
              induction e using Sym2.ind with | _ i j => exact R.eWeight_le_one _ _)
            (fun e he ↦ by
              induction e using Sym2.ind with
              | _ i j =>
                have hij : i ≠ j := by simpa using he
                simp only [SimpleGraph.pairEdgeDensity_mk, y, Sym2.lift_mk]
                dsimp only [R]
                split_ifs with hcond
                · linarith [le_max_left ((G.edgeDensity (U (σ i)) (U (σ j)) : ℝ) - δ) 0]
                · exact absurd ⟨hinj.ne hij, hunif i j hij⟩ hcond)
          linarith
        have hvW_nn : 0 ≤ ∏ k : Fin s, R.vWeight (σ k) :=
          prod_nonneg fun _ _ ↦ R.vWeight_nonneg _
        have hedge_le : ((⊤ : SimpleGraph (Fin s)).edgeFinset.card : ℝ) * (δ + ε) ≤
            (s : ℝ) ^ 2 * (δ + ε) :=
          mul_le_mul_of_nonneg_right (card_edgeFinset_top_le_sq s) (by positivity)
        calc (((⊤ : SimpleGraph (Fin s)).partiteCopyCount G (fun k ↦ U (σ k)) : ℝ) / (N : ℝ) ^ s)
            ≤ (∏ k : Fin s, R.vWeight (σ k)) *
                ((∏ e ∈ (⊤ : SimpleGraph (Fin s)).edgeFinset, y e) +
                  ((⊤ : SimpleGraph (Fin s)).edgeFinset.card : ℝ) * (δ + ε)) :=
              hcnt_div.trans (mul_le_mul_of_nonneg_left (by linarith) hvW_nn)
          _ ≤ (∏ k : Fin s, R.vWeight (σ k)) *
                ((∏ e ∈ (⊤ : SimpleGraph (Fin s)).edgeFinset, y e) + (s : ℝ) ^ 2 * (δ + ε)) :=
              mul_le_mul_of_nonneg_left (by linarith) hvW_nn
          _ = _ := by ring
      calc ∑ σ ∈ Finset.univ.filter Good,
              (((⊤ : SimpleGraph (Fin s)).partiteCopyCount G (fun k ↦ U (σ k)) : ℝ) / (N : ℝ) ^ s)
          ≤ ∑ σ ∈ Finset.univ.filter Good,
              ((∏ k : Fin s, R.vWeight (σ k)) *
                (∏ e ∈ (⊤ : SimpleGraph (Fin s)).edgeFinset,
                  Sym2.lift ⟨fun u₁ u₂ ↦ R.eWeight (σ u₁) (σ u₂),
                    fun u₁ u₂ ↦ R.eWeight_symm (σ u₁) (σ u₂)⟩ e) +
              (∏ k : Fin s, R.vWeight (σ k)) * ((s : ℝ) ^ 2 * (δ + ε))) :=
            sum_le_sum hterm
        _ = (∑ σ ∈ Finset.univ.filter Good,
              (∏ k : Fin s, R.vWeight (σ k)) *
                (∏ e ∈ (⊤ : SimpleGraph (Fin s)).edgeFinset,
                  Sym2.lift ⟨fun u₁ u₂ ↦ R.eWeight (σ u₁) (σ u₂),
                    fun u₁ u₂ ↦ R.eWeight_symm (σ u₁) (σ u₂)⟩ e)) +
            (∑ σ ∈ Finset.univ.filter Good, ∏ k : Fin s, R.vWeight (σ k)) *
              ((s : ℝ) ^ 2 * (δ + ε)) := by
            rw [sum_add_distrib, ← sum_mul]
        _ ≤ R.homDensity (⊤ : SimpleGraph (Fin s)) + 1 * ((s : ℝ) ^ 2 * (δ + ε)) := by
            refine add_le_add ?_ (mul_le_mul_of_nonneg_right ?_ (by positivity))
            · rw [WeightedGraph.homDensity_def]
              refine sum_le_univ_sum_of_nonneg fun σ ↦
                mul_nonneg (prod_nonneg fun _ _ ↦ R.vWeight_nonneg _)
                  (prod_nonneg fun e _ ↦ by
                    induction e using Sym2.ind with | _ i j => exact R.eWeight_nonneg _ _)
            · calc ∑ σ ∈ Finset.univ.filter Good, ∏ k : Fin s, R.vWeight (σ k)
                  ≤ ∑ σ : Fin s → Fin r, ∏ k : Fin s, R.vWeight (σ k) :=
                    sum_le_univ_sum_of_nonneg fun _ ↦ prod_nonneg fun _ _ ↦ R.vWeight_nonneg _
                _ = ∏ _k : Fin s, ∑ a : Fin r, R.vWeight a :=
                    (Fintype.prod_sum (fun (_ : Fin s) (a : Fin r) ↦ R.vWeight a)).symm
                _ = 1 := by simp [R.sum_vWeight]
        _ = R.cliqueDensity s + (s : ℝ) ^ 2 * (δ + ε) := by
            rw [R.homDensity_top_eq_cliqueDensity, one_mul]
    -- Bound the bad tuples (non-injective or containing a non-uniform pair).
    have hbad_bound :
        ∑ σ ∈ Finset.univ.filter (fun σ ↦ ¬ Good σ),
          (((⊤ : SimpleGraph (Fin s)).partiteCopyCount G (fun k ↦ U (σ k)) : ℝ) / (N : ℝ) ^ s) ≤
        6 * (s : ℝ) ^ 2 * ε := by
      have hbad_le_vW :
          ∑ σ ∈ Finset.univ.filter (fun σ ↦ ¬ Good σ),
            (((⊤ : SimpleGraph (Fin s)).partiteCopyCount G (fun k ↦ U (σ k)) : ℝ) / (N : ℝ) ^ s) ≤
          ∑ σ ∈ Finset.univ.filter (fun σ ↦ ¬ Good σ), ∏ k : Fin s, R.vWeight (σ k) := by
        refine sum_le_sum fun σ _ ↦ ?_
        rw [← hprod_vW σ]
        refine div_le_div_of_nonneg_right ?_ (pow_nonneg hNposR.le s)
        exact_mod_cast (⊤ : SimpleGraph (Fin s)).partiteCopyCount_le_prod_card G (fun k ↦ U (σ k))
      let Bad : Fin r → Fin r → Prop := fun a b ↦ a ≠ b ∧ ¬ G.IsUniform ε (U a) (U b)
      let _ : DecidableRel Bad := fun a b ↦ Classical.propDecidable (Bad a b)
      have hnu_card :
          (((Finset.univ ×ˢ Finset.univ).filter fun q : Fin r × Fin r ↦ Bad q.1 q.2).card : ℝ) ≤
          (r : ℝ) ^ 2 * ε := by
        have hbij_nu :
            ((Finset.univ ×ˢ Finset.univ).filter fun q : Fin r × Fin r ↦ Bad q.1 q.2).card =
            (P.nonUniforms G ε).card := by
          refine card_bij (fun q _ ↦ (U q.1, U q.2)) ?_ ?_ ?_
          · intro q hq
            have ⟨hne, hnu⟩ := (mem_filter.mp hq).2
            rw [Finpartition.mk_mem_nonUniforms]
            exact ⟨hU_mem q.1, hU_mem q.2,
              fun h ↦ hne (eParts.injective (Subtype.ext h)), hnu⟩
          · intro q₁ _ q₂ _ hEq
            have ⟨h1, h2⟩ := Prod.mk.inj hEq
            exact Prod.ext (eParts.injective (Subtype.ext h1)) (eParts.injective (Subtype.ext h2))
          · rintro ⟨A, B⟩ hAB
            rw [Finpartition.mk_mem_nonUniforms] at hAB
            rcases hAB with ⟨hA, hB, hABne, hnu⟩
            refine ⟨(eParts.symm ⟨A, hA⟩, eParts.symm ⟨B, hB⟩), ?_, ?_⟩
            · refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, ?_, ?_⟩
              · intro hEq
                exact hABne (congrArg Subtype.val (eParts.symm.injective hEq))
              · simpa [U] using hnu
            · simp [U]
        rw [hbij_nu]
        have h1 : ((P.nonUniforms G ε).card : ℝ) ≤ ((r * (r - 1) : ℕ) : ℝ) * ε := hP_unif
        have h2 : ((r * (r - 1) : ℕ) : ℝ) ≤ (r : ℝ) ^ 2 := by
          exact_mod_cast (Nat.mul_le_mul_left r (Nat.sub_le r 1)).trans_eq (sq r).symm
        exact h1.trans (mul_le_mul_of_nonneg_right h2 hε0.le)
      refine hbad_le_vW.trans (bad_tuples_weight_sum_le R.vWeight R.vWeight_nonneg R.sum_vWeight
        hε0 hr_pos hvW_le_div hvW_le_eps Bad hnu_card _ ?_)
      intro σ hσ
      have hnot : ¬ Good σ := (mem_filter.mp hσ).2
      by_cases hinj : Function.Injective σ
      · right
        have hex : ∃ i j : Fin s, i ≠ j ∧ ¬ G.IsUniform ε (U (σ i)) (U (σ j)) := by
          by_contra hall
          push Not at hall
          exact hnot ⟨hinj, hall⟩
        rcases hex with ⟨i, j, hij, hnu⟩
        exact ⟨i, j, hij, hinj.ne hij, hnu⟩
      · exact Or.inl hinj
    -- Combine the good and bad bounds using `ε ≤ δ / 8`.
    calc graphCliqueDensity G s
        ≤ (R.cliqueDensity s + (s : ℝ) ^ 2 * (δ + ε)) + 6 * (s : ℝ) ^ 2 * ε := by
          rw [hdens_split]; exact add_le_add hgood_bound hbad_bound
      _ = R.cliqueDensity s + (s : ℝ) ^ 2 * (δ + 7 * ε) := by ring
      _ ≤ R.cliqueDensity s + (s : ℝ) ^ 2 * (4 * δ) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg (s : ℝ)))
      _ = R.cliqueDensity s + 4 * (s : ℝ) ^ 2 * δ := by ring

end ReductionUpperBound

/-! ### 4. Corollaries for Theorem `\ref{thm:reduction-to-R}` -/

section ReductionCorollaries

/-- Every $K_t$-free graph with sufficiently small linear independence number has $K_s$-density at
most $\pi_s(\mathcal{K}_t) + \varepsilon$. -/
theorem graphCliqueDensity_le_weightedTuranDensity_add {s t : ℕ} (hs : 2 ≤ s) (hst : s < t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.CliqueFree t → (G.indepNum : ℝ) ≤ δ * (Fintype.card V : ℝ) →
      graphCliqueDensity G s ≤ weightedTuranDensity s t + ε := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  set δ₀ : ℝ := min (1 / 2) (ε / (4 * (s : ℝ) ^ 2))
  have hδ₀0 : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  have hδ₀1 : δ₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  obtain ⟨δ', hδ'0, _, hmain⟩ := exists_weightedGraph_cliqueDensity_add_ge hs hst hδ₀0 hδ₀1
  refine ⟨δ', hδ'0, fun G _ hcf hind ↦ ?_⟩
  obtain ⟨r, R, hR_free, hR_le⟩ := hmain G hcf hind
  have hR_turan : R.cliqueDensity s ≤ weightedTuranDensity s t :=
    cliqueDensity_le_weightedTuranDensity R hR_free
  have herr : 4 * (s : ℝ) ^ 2 * δ₀ ≤ ε := by
    have h1 : δ₀ ≤ ε / (4 * (s : ℝ) ^ 2) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 4 * (s : ℝ) ^ 2 by positivity)
    rwa [mul_div_cancel₀ _ (by positivity)] at h2
  linarith

/-- Asymptotic Ramsey–Turán upper bound: for every $\varepsilon > 0$ there exists $\delta > 0$
such that eventually
$\mathrm{RT}(n, K_s, K_t, \delta n) / \binom{n}{s} \le \pi_s(\mathcal{K}_t) + \varepsilon$. -/
theorem eventually_ramseyTuranNumberReal_div_choose_le {s t : ℕ} (hs : 2 ≤ s) (hst : s < t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ n in atTop,
      (ramseyTuranNumberReal n s t δ : ℝ) / (Nat.choose n s : ℝ) ≤
        weightedTuranDensity s t + ε := by
  obtain ⟨δ, hδ, hG_bound⟩ := graphCliqueDensity_le_weightedTuranDensity_add hs hst (half_pos hε)
  refine ⟨δ, hδ, ?_⟩
  have htend := (tendsto_pow_div_descFactorial s).eventually
    (Iio_mem_nhds (show (1 : ℝ) < 1 + ε / 2 by linarith))
  filter_upwards [eventually_ge_atTop s, htend] with n hns hratio
  by_cases hne : ∃ G : SimpleGraph (Fin n), G.CliqueFree t ∧ (G.indepNum : ℝ) < δ * (n : ℝ)
  · obtain ⟨G, inst, hcf, hind, hcard⟩ := exists_graph_eq_ramseyTuranNumberReal (s := s) hne
    have hdens : graphCliqueDensity G s ≤ weightedTuranDensity s t + ε / 2 :=
      hG_bound G hcf (by simpa [Fintype.card_fin] using hind.le)
    have hchoose : chooseCliqueDensity G s =
        ((n : ℝ) ^ s / (Nat.descFactorial n s : ℝ)) * graphCliqueDensity G s := by
      simpa [Fintype.card_fin] using
        chooseCliqueDensity_eq_pow_div_descFactorial_mul_graphCliqueDensity G
          (by simpa [Fintype.card_fin] using hns)
    have hratio_le : (n : ℝ) ^ s / (Nat.descFactorial n s : ℝ) ≤ 1 + ε / 2 :=
      (Set.mem_Iio.mp hratio).le
    have hg0 : 0 ≤ graphCliqueDensity G s := graphCliqueDensity_nonneg G s
    have hg1 : graphCliqueDensity G s ≤ 1 := graphCliqueDensity_le_one G s
    have hEq : (ramseyTuranNumberReal n s t δ : ℝ) / (Nat.choose n s : ℝ) =
        chooseCliqueDensity G s := by
      rw [chooseCliqueDensity_def, Fintype.card_fin, hcard]
    rw [hEq, hchoose]
    nlinarith only [hdens, hratio_le, hg0, hg1, hε]
  · have hzero : ramseyTuranNumberReal n s t δ = 0 := by
      rw [ramseyTuranNumberReal_def]
      have hempty : {m : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
          G.CliqueFree t ∧ (G.indepNum : ℝ) < δ * (n : ℝ) ∧ (G.cliqueFinset s).card = m} = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro _ ⟨G, _, hcf, hind, _⟩
        exact hne ⟨G, hcf, hind⟩
      rw [hempty, csSup_empty, Nat.bot_eq_zero]
    rw [hzero, Nat.cast_zero, zero_div]
    linarith [weightedTuranDensity_nonneg s t]

/-- **Ramsey–Turán density upper bound**: for all integers $2 \le s < t$,
$\varrho_s(K_t) \le \pi_s(\mathcal{K}_t)$. -/
theorem ramseyTuranDensity_le_weightedTuranDensity {s t : ℕ} (hs : 2 ≤ s) (hst : s < t) :
    ramseyTuranDensity s t ≤ weightedTuranDensity s t := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hev⟩ := eventually_ramseyTuranNumberReal_div_choose_le hs hst hε
  refine (ramseyTuranDensity_le_limsup hδ).trans ?_
  rw [ramseyTuranLimsup_def]
  exact limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun n ↦ by positivity) hev

end ReductionCorollaries

end RamseyTuran

end Papers.arxiv_2403_12919
