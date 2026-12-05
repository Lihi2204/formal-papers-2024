module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Axenovich, Jakob Zimmermann, "Induced
   Tur\'an problem in bipartite graphs", arXiv:2401.11296, https://arxiv.org/abs/2401.11296v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_11296.BipartiteDefs

import PaperLib.Combinatorics.ExtremalGraphTheory.ZarankiewiczBound
import Mathlib.Tactic.Positivity
import Papers.arxiv_2401_11296.Preliminaries

/-!
# Auxiliary Lemmas for the Bipartite Induced Turán Dichotomy and Exponent Bounds

Supporting real-power thresholds, complete bipartite core extraction, high-degree right-vertex
pruning, augmented-hedgehog assembly, and deletion-exponent asymptotics for Theorem 1 of
*"Induced Turán problem in bipartite graphs"* by Maria Axenovich and
Jakob Zimmermann (`arXiv:2401.11296`, Section 3, lines 406--491).

## Main declarations

* `exists_rpow_ge_mul_const`: real power threshold `M ≤ c * n ^ α` for `0 < α` and `0 < c`.
* `exists_completeBipartite_subset_of_dense`: Kővári–Sós–Turán extraction of a complete bipartite
  pair `(X, A₀)` with `#X = r` and `#A₀ ≈ (ξ / 4) |B'|^{(d - r - 1)/d}` for `1 ≤ r` (Claim 1).
* `exists_good_bipartite_for_prop`: pruning high-degree right vertices `V_bad` to obtain a dense
  clean bipartite graph `G'[A₀, B_good]` satisfying the hypotheses of Proposition 1 (Claims 2--3).
* `hasSideRespectingInducedCopy_augmentedHedgehogGraph_of_split`: combining a side-respecting
  induced `H(k, d, d - r - 1)` in `G'[A₀, B_good]` with a full-neighborhood set `X` disjoint from
  `B_good` into a side-respecting induced `W(k, d, r)` in `G'`.
* `deletionGamma_augmentedHedgehogGraph_le`: upper bound `γ(W(k, d, r)) ≤ 1 / d + δ` for
  sufficiently large `k`.

## Source correspondence

Corresponds to `arXiv:2401.11296`, Section 3 (, ,
lines 426--491).

## Formalization Notes

None.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2401_11296

/-! ### 1. Real-power thresholds and crossing degree identities -/

section RealThresholds

/-- For `0 < α`, `0 < c`, and any `M : ℝ`, there exists `n₀ > 0` such that `M ≤ c * n ^ α` for all
natural numbers `n ≥ n₀`. -/
theorem exists_rpow_ge_mul_const {α c : ℝ} (hα : 0 < α) (hc : 0 < c) (M : ℝ) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n : ℕ, n₀ ≤ n → M ≤ c * (n : ℝ) ^ α := by
  let L : ℝ := max 1 (max 0 (M / c))
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let n₀ : ℕ := max 1 ⌈L ^ (1 / α)⌉₊
  refine ⟨n₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun n hn ↦ ?_⟩
  have hceil : L ^ (1 / α) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 ⌈L ^ (1 / α)⌉₊).trans hn)
  have hpow : (L ^ (1 / α)) ^ α ≤ (n : ℝ) ^ α := Real.rpow_le_rpow (by positivity) hceil hα.le
  rw [← Real.rpow_mul hL_pos.le, one_div_mul_cancel hα.ne', Real.rpow_one] at hpow
  have hMc : M / c ≤ (n : ℝ) ^ α := ((le_max_right 0 _).trans (le_max_right 1 _)).trans hpow
  have hmul := (div_le_iff₀ hc).mp hMc
  linarith

/-- Right-vertex degree in `bipartiteSubgraph G' A₀ B_sub` equals the count of neighbors in `A₀`. -/
private lemma degree_bipartiteSubgraph_inr_eq_filter {A' B' : Type*}
    (G' : SimpleGraph (A' ⊕ B')) [DecidableRel G'.Adj]
    (A₀ : Finset A') (B_sub : Finset B') (b : B_sub) :
    (bipartiteSubgraph G' A₀ B_sub).degree (Sum.inr b) =
      #(A₀.filter fun a ↦ G'.Adj (Sum.inl a) (Sum.inr b.1)) := by
  rw [← card_bipartiteLeftNeighbors_singleton_eq_degree
    (bipartiteSubgraph_le_completeBipartiteGraph G' A₀ B_sub) b]
  refine Finset.card_bij (fun a _ ↦ a.1)
    (fun a ha ↦ Finset.mem_filter.mpr
      ⟨a.2, (mem_bipartiteLeftNeighbors.mp ha) b (Finset.mem_singleton_self b)⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun a ha ↦ ⟨⟨a, (Finset.mem_filter.mp ha).1⟩,
      mem_bipartiteLeftNeighbors.mpr fun x hx ↦ by
        rw [Finset.mem_singleton.mp hx]; exact (Finset.mem_filter.mp ha).2, rfl⟩)

/-- Edge count of `bipartiteSubgraph G' A₀ B_sub` summed over right vertices `b ∈ B_sub`. -/
private lemma card_edgeFinset_bipartiteSubgraph_eq_sum_inr {A' B' : Type*}
    (G' : SimpleGraph (A' ⊕ B')) [DecidableRel G'.Adj]
    (A₀ : Finset A') (B_sub : Finset B') :
    #(bipartiteSubgraph G' A₀ B_sub).edgeFinset =
      ∑ b ∈ B_sub, #(A₀.filter fun a ↦ G'.Adj (Sum.inl a) (Sum.inr b)) := by
  rw [← _root_.SimpleGraph.sum_degree_inr_eq_card_edgeFinset
    (bipartiteSubgraph_le_completeBipartiteGraph G' A₀ B_sub),
    ← Finset.sum_coe_sort B_sub
      (fun b ↦ #(A₀.filter fun a ↦ G'.Adj (Sum.inl a) (Sum.inr b)))]
  exact Finset.sum_congr rfl fun b _ ↦ degree_bipartiteSubgraph_inr_eq_filter G' A₀ B_sub b

/-- Edge count of `bipartiteSubgraph G' A₀ Finset.univ` equals `∑ a ∈ A₀, G'.degree (Sum.inl a)`. -/
private lemma card_edgeFinset_bipartiteSubgraph_univ {A' B' : Type*} [Fintype A'] [Fintype B']
    (G' : SimpleGraph (A' ⊕ B')) [DecidableRel G'.Adj]
    (hG' : G' ≤ completeBipartiteGraph A' B') (A₀ : Finset A') :
    #(bipartiteSubgraph G' A₀ Finset.univ).edgeFinset = ∑ a ∈ A₀, G'.degree (Sum.inl a) := by
  rw [← _root_.SimpleGraph.sum_degree_inl_eq_card_edgeFinset
    (bipartiteSubgraph_le_completeBipartiteGraph G' A₀ Finset.univ),
    ← Finset.sum_coe_sort A₀ (fun a ↦ G'.degree (Sum.inl a))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← card_bipartiteRightNeighbors_singleton_eq_degree
      (bipartiteSubgraph_le_completeBipartiteGraph G' A₀ Finset.univ) a,
    ← card_bipartiteRightNeighbors_singleton_eq_degree hG' a.1]
  refine Finset.card_bij (fun b _ ↦ b.1)
    (fun b hb ↦ mem_bipartiteRightNeighbors.mpr fun x hx ↦ by
      rw [Finset.mem_singleton.mp hx]
      exact (mem_bipartiteRightNeighbors.mp hb) a (Finset.mem_singleton_self a))
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun b hb ↦ ⟨⟨b, Finset.mem_univ b⟩,
      mem_bipartiteRightNeighbors.mpr fun x hx ↦ by
        rw [Finset.mem_singleton.mp hx]
        exact (mem_bipartiteRightNeighbors.mp hb) a.1 (Finset.mem_singleton_self a.1), rfl⟩)

/-- In a `K`-almost-regular bipartite graph `G' ≤ completeBipartiteGraph A' B'`,
`Fintype.card B' ≤ K * Fintype.card A'`. -/
private lemma card_right_le_mul_card_left_of_ratioAlmostRegular {A' B' : Type*}
    [Fintype A'] [Fintype B'] {G' : SimpleGraph (A' ⊕ B')} [DecidableRel G'.Adj] {K : ℝ}
    (hG' : G' ≤ completeBipartiteGraph A' B') (hAR : IsRatioAlmostRegular G' K) :
    (Fintype.card B' : ℝ) ≤ K * (Fintype.card A' : ℝ) := by
  have hsum_inr : Fintype.card B' * G'.minDegree ≤ #G'.edgeFinset := by
    rw [← _root_.SimpleGraph.sum_degree_inr_eq_card_edgeFinset hG']
    exact (Finset.sum_le_sum fun b _ ↦ G'.minDegree_le_degree (Sum.inr b)).trans_eq'
      (by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul])
  have hsum_inl : #G'.edgeFinset ≤ Fintype.card A' * G'.maxDegree := by
    rw [← _root_.SimpleGraph.sum_degree_inl_eq_card_edgeFinset hG']
    exact (Finset.sum_le_sum fun a _ ↦ G'.degree_le_maxDegree (Sum.inl a)).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul])
  have hmin_pos : (0 : ℝ) < (G'.minDegree : ℝ) := Nat.cast_pos.mpr hAR.1
  have h1 : (Fintype.card B' : ℝ) * (G'.minDegree : ℝ) ≤ (#G'.edgeFinset : ℝ) := by
    exact_mod_cast hsum_inr
  have h2 : (#G'.edgeFinset : ℝ) ≤ (Fintype.card A' : ℝ) * (G'.maxDegree : ℝ) := by
    exact_mod_cast hsum_inl
  have h3 : (Fintype.card A' : ℝ) * (G'.maxDegree : ℝ) ≤
      (Fintype.card A' : ℝ) * (K * (G'.minDegree : ℝ)) :=
    mul_le_mul_of_nonneg_left hAR.2 (Nat.cast_nonneg _)
  exact le_of_mul_le_mul_right (by linarith) hmin_pos

end RealThresholds

/-! ### 2. Claim 1 (`r > 0`) and `r = 0` subset extraction -/

section CoreExtraction

/-- **Claim 1 (`r ≥ 1`)**: in a dense bipartite graph `G' ≤ K_{A', B'}` with
`#A' ≤ K * #B'` and `#G'.edgeFinset ≥ c₁ * #B' ^ (2 - 1 / d)`, when `1 ≤ r` and `r + 2 ≤ d`,
for `#B'` sufficiently large there exist `X ⊆ B'` of size `r` and `A₀ ⊆ A'` of size
`a_target ≈ (ξ / 4) * #B' ^ ((d - r - 1) / d)` such that every vertex of `X` is adjacent to every
vertex of `A₀`. -/
theorem exists_completeBipartite_subset_of_dense {r d : ℕ} (hr1 : 1 ≤ r) (hrd : r + 2 ≤ d)
    {K c₁ ξ : ℝ} (hK : 0 < K) (hc₁ : 0 < c₁) (hξ : 0 < ξ) :
    ∃ m₀ : ℕ, 0 < m₀ ∧
      ∀ {A' B' : Type*} [Fintype A'] [Fintype B']
        (G' : SimpleGraph (A' ⊕ B')) [DecidableRel G'.Adj],
        G' ≤ completeBipartiteGraph A' B' →
        m₀ ≤ Fintype.card B' →
        (Fintype.card A' : ℝ) ≤ K * (Fintype.card B' : ℝ) →
        c₁ * (Fintype.card B' : ℝ) ^ (2 - 1 / (d : ℝ)) ≤ (#G'.edgeFinset : ℝ) →
        ∃ (X : Finset B') (A₀ : Finset A'),
          #X = r ∧
          (ξ / 4) * (Fintype.card B' : ℝ) ^ (((d - r - 1 : ℕ) : ℝ) / (d : ℝ)) ≤ (#A₀ : ℝ) ∧
          (#A₀ : ℝ) ≤ (ξ / 2) * (Fintype.card B' : ℝ) ^ (((d - r - 1 : ℕ) : ℝ) / (d : ℝ)) ∧
          ∀ x ∈ X, ∀ a ∈ A₀, G'.Adj (Sum.inl a) (Sum.inr x) := by
  let s : ℕ := d - r - 1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr1R : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr1
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hr_le_one : (1 : ℝ) / (r : ℝ) ≤ 1 := div_le_one_of_le₀ hr1R hr_pos.le
  have h1r_nn : (0 : ℝ) ≤ 1 - 1 / (r : ℝ) := by linarith
  let C_kst : ℝ := (ξ / 2) ^ (1 / (r : ℝ)) * K ^ (1 - 1 / (r : ℝ)) + ((r : ℝ) - 1) * K
  have hCkst_pos : 0 < C_kst := by
    have h1 : 0 < (ξ / 2) ^ (1 / (r : ℝ)) * K ^ (1 - 1 / (r : ℝ)) := by positivity
    have h2 : 0 ≤ ((r : ℝ) - 1) * K := mul_nonneg (by linarith) hK.le
    dsimp [C_kst]; linarith
  let α_gap : ℝ := 1 / ((d : ℝ) * (r : ℝ))
  have hα_pos : 0 < α_gap := by positivity
  obtain ⟨m₁, hm₁_pos, hm₁_kst⟩ := exists_rpow_ge_mul_const hα_pos hc₁ (2 * C_kst)
  let M_sz : ℝ := max 1 (4 / ξ)
  have hM_pos : 0 < M_sz := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let m₂ : ℕ := max 1 ⌈M_sz ^ (d : ℝ)⌉₊
  refine ⟨max (r + 1) (max m₁ m₂), by omega, fun {A' B'} _ _ G' _ hG' hm hAK hE ↦ ?_⟩
  classical
  set n : ℕ := Fintype.card B'
  set m : ℕ := Fintype.card A'
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hn_m₂ : m₂ ≤ n := (le_max_right m₁ m₂).trans ((le_max_right (r + 1) _).trans hm)
  have hM_le_nd : M_sz ≤ (n : ℝ) ^ (1 / (d : ℝ)) := by
    have hceil : M_sz ^ (d : ℝ) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 ⌈M_sz ^ (d : ℝ)⌉₊).trans hn_m₂)
    have hpow := Real.rpow_le_rpow (by positivity) hceil (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
    rwa [← Real.rpow_mul hM_pos.le, mul_one_div_cancel hd_pos.ne', Real.rpow_one] at hpow
  let a_target : ℕ := max 1 ⌈(ξ / 4) * (n : ℝ) ^ ((s : ℝ) / (d : ℝ))⌉₊
  have ha1 : 1 ≤ a_target := le_max_left _ _
  have hs1 : 1 ≤ s := by dsimp [s]; omega
  have h1_le_xi4 : (1 : ℝ) ≤ (ξ / 4) * (n : ℝ) ^ ((s : ℝ) / (d : ℝ)) := by
    have h4xi : 4 / ξ ≤ (n : ℝ) ^ (1 / (d : ℝ)) := (le_max_right 1 _).trans hM_le_nd
    have h1d_le : 1 / (d : ℝ) ≤ (s : ℝ) / (d : ℝ) :=
      div_le_div_of_nonneg_right (Nat.one_le_cast.mpr hs1) hd_pos.le
    have h4xi2 : 4 / ξ ≤ (n : ℝ) ^ ((s : ℝ) / (d : ℝ)) :=
      h4xi.trans (Real.rpow_le_rpow_of_exponent_le hn1R h1d_le)
    linarith [(div_le_iff₀ hξ).mp h4xi2]
  have ha_lb : (ξ / 4) * (n : ℝ) ^ ((s : ℝ) / (d : ℝ)) ≤ (a_target : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have ha_ub : (a_target : ℝ) ≤ (ξ / 2) * (n : ℝ) ^ ((s : ℝ) / (d : ℝ)) := by
    have hceil_lt : (⌈(ξ / 4) * (n : ℝ) ^ ((s : ℝ) / (d : ℝ))⌉₊ : ℝ) <
        (ξ / 4) * (n : ℝ) ^ ((s : ℝ) / (d : ℝ)) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hmax_le : (a_target : ℝ) ≤ max 1 ((ξ / 4) * (n : ℝ) ^ ((s : ℝ) / (d : ℝ)) + 1) := by
      dsimp [a_target]; push_cast; exact max_le_max le_rfl hceil_lt.le
    have hmax_eq : max 1 ((ξ / 4) * (n : ℝ) ^ ((s : ℝ) / (d : ℝ)) + 1) =
        (ξ / 4) * (n : ℝ) ^ ((s : ℝ) / (d : ℝ)) + 1 := max_eq_right (by linarith)
    linarith
  let Gswap : SimpleGraph (B' ⊕ A') := G'.comap (Equiv.sumComm B' A')
  have hGswap : Gswap ≤ completeBipartiteGraph B' A' := by
    intro x y h
    rcases x with b | a <;> rcases y with b' | a'
    · exact False.elim (by simpa using hG' h)
    · simp
    · simp
    · exact False.elim (by simpa using hG' h)
  have hcard_swap : (#Gswap.edgeFinset : ℝ) = (#G'.edgeFinset : ℝ) := by
    exact_mod_cast (Iso.comap (Equiv.sumComm B' A') G').card_edgeFinset_eq
  have hcopy : HasBipartiteCopy Gswap (completeBipartiteGraph (Fin r) (Fin a_target)) := by
    by_contra hfree
    have hr_le_n_nat : r ≤ n := by dsimp [n] at hm; omega
    have hkst := card_edgeFinset_le_kst_bipartite hr1 ha1
      (by dsimp [n] at hr_le_n_nat; omega : r ≤ Fintype.card B' + 1) hGswap hfree
    rw [hcard_swap] at hkst
    have ha_sub : ((a_target : ℝ) - 1) ^ (1 / (r : ℝ)) ≤
        ((ξ / 2) * (n : ℝ) ^ ((s : ℝ) / (d : ℝ))) ^ (1 / (r : ℝ)) :=
      Real.rpow_le_rpow (by linarith [(Nat.one_le_cast (α := ℝ)).mpr ha1])
        (by linarith) (by positivity)
    have hr_le_n : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hr_le_n_nat
    have hn_sub_nn : 0 ≤ (n : ℝ) - (r : ℝ) + 1 := by linarith
    have hn_sub : (n : ℝ) - (r : ℝ) + 1 ≤ (n : ℝ) := by linarith
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hm_pow : (m : ℝ) ^ (1 - 1 / (r : ℝ)) ≤ (K * (n : ℝ)) ^ (1 - 1 / (r : ℝ)) :=
      Real.rpow_le_rpow hm_nn hAK h1r_nn
    have hexp_eq : ((s : ℝ) / (d : ℝ)) * (1 / (r : ℝ)) + 1 + (1 - 1 / (r : ℝ)) =
        2 - 1 / (d : ℝ) - α_gap := by
      have hs_eq : (s : ℝ) = (d : ℝ) - (r : ℝ) - 1 := by
        dsimp [s]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      dsimp [α_gap]; rw [hs_eq]; field_simp; ring
    have hexp_one : (1 : ℝ) ≤ 2 - 1 / (d : ℝ) - α_gap := by
      have hd2R : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 2 ≤ d)
      have h1d : 1 / (d : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd2R
      have hα_le : α_gap ≤ 1 / 2 := by
        dsimp [α_gap]
        exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      linarith
    have hterm1 : ((a_target : ℝ) - 1) ^ (1 / (r : ℝ)) * ((n : ℝ) - (r : ℝ) + 1) *
        (m : ℝ) ^ (1 - 1 / (r : ℝ)) ≤
        ((ξ / 2) ^ (1 / (r : ℝ)) * K ^ (1 - 1 / (r : ℝ))) *
          (n : ℝ) ^ (2 - 1 / (d : ℝ) - α_gap) := by
      calc ((a_target : ℝ) - 1) ^ (1 / (r : ℝ)) * ((n : ℝ) - (r : ℝ) + 1) *
              (m : ℝ) ^ (1 - 1 / (r : ℝ))
          ≤ ((ξ / 2) * (n : ℝ) ^ ((s : ℝ) / (d : ℝ))) ^ (1 / (r : ℝ)) * (n : ℝ) *
              (K * (n : ℝ)) ^ (1 - 1 / (r : ℝ)) := by gcongr
        _ = ((ξ / 2) ^ (1 / (r : ℝ)) * ((n : ℝ) ^ ((s : ℝ) / (d : ℝ))) ^ (1 / (r : ℝ))) *
              (n : ℝ) * (K ^ (1 - 1 / (r : ℝ)) * (n : ℝ) ^ (1 - 1 / (r : ℝ))) := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow hK.le hn_pos.le]
        _ = ((ξ / 2) ^ (1 / (r : ℝ)) * K ^ (1 - 1 / (r : ℝ))) *
              ((n : ℝ) ^ (((s : ℝ) / (d : ℝ)) * (1 / (r : ℝ))) * (n : ℝ) ^ (1 : ℝ) *
                (n : ℝ) ^ (1 - 1 / (r : ℝ))) := by
            rw [← Real.rpow_mul hn_pos.le, Real.rpow_one]; ring
        _ = ((ξ / 2) ^ (1 / (r : ℝ)) * K ^ (1 - 1 / (r : ℝ))) *
              (n : ℝ) ^ (2 - 1 / (d : ℝ) - α_gap) := by
            rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, hexp_eq]
    have hterm2 : ((r : ℝ) - 1) * (m : ℝ) ≤
        (((r : ℝ) - 1) * K) * (n : ℝ) ^ (2 - 1 / (d : ℝ) - α_gap) := by
      have hr_sub : (0 : ℝ) ≤ (r : ℝ) - 1 := by linarith
      calc ((r : ℝ) - 1) * (m : ℝ)
          ≤ ((r : ℝ) - 1) * (K * (n : ℝ)) := by gcongr
        _ = (((r : ℝ) - 1) * K) * (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; ring
        _ ≤ (((r : ℝ) - 1) * K) * (n : ℝ) ^ (2 - 1 / (d : ℝ) - α_gap) := by gcongr
    have hub : (#G'.edgeFinset : ℝ) ≤ C_kst * (n : ℝ) ^ (2 - 1 / (d : ℝ) - α_gap) := by
      dsimp [C_kst]; linarith
    have hn_m₁ : m₁ ≤ n := (le_max_left m₁ m₂).trans ((le_max_right (r + 1) _).trans hm)
    have hgap : 2 * C_kst ≤ c₁ * (n : ℝ) ^ α_gap := hm₁_kst n hn_m₁
    have hcontra : 2 * C_kst * (n : ℝ) ^ (2 - 1 / (d : ℝ) - α_gap) ≤
        c₁ * (n : ℝ) ^ (2 - 1 / (d : ℝ)) := by
      calc 2 * C_kst * (n : ℝ) ^ (2 - 1 / (d : ℝ) - α_gap)
          ≤ (c₁ * (n : ℝ) ^ α_gap) * (n : ℝ) ^ (2 - 1 / (d : ℝ) - α_gap) := by gcongr
        _ = c₁ * ((n : ℝ) ^ α_gap * (n : ℝ) ^ (2 - 1 / (d : ℝ) - α_gap)) := by ring
        _ = c₁ * (n : ℝ) ^ (2 - 1 / (d : ℝ)) := by
            rw [← Real.rpow_add hn_pos, add_sub_cancel]
    have hpos_pow : 0 < C_kst * (n : ℝ) ^ (2 - 1 / (d : ℝ) - α_gap) := by positivity
    linarith
  obtain ⟨f₁, f₂, hadj⟩ := hcopy
  refine ⟨Finset.univ.map f₁, Finset.univ.map f₂, by simp, by simpa [s] using ha_lb,
    by simpa [s] using ha_ub, fun x hx a ha ↦ ?_⟩
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp ha
  exact (hadj i j (by simp)).symm

/-- Unified `(X, A₀)` extraction for all `r` (`0 ≤ r`, `r + 2 ≤ d`) under `K`-almost-regularity. -/
private lemma exists_core_subset_of_almostRegular {r d : ℕ} (hrd : r + 2 ≤ d)
    {K c₁ ξ : ℝ} (hK : 0 < K) (hc₁ : 0 < c₁) (hξ : 0 < ξ) :
    ∃ m₀ : ℕ, 0 < m₀ ∧
      ∀ {A' B' : Type*} [Fintype A'] [Fintype B']
        (G' : SimpleGraph (A' ⊕ B')) [DecidableRel G'.Adj],
        G' ≤ completeBipartiteGraph A' B' →
        IsRatioAlmostRegular G' K →
        m₀ ≤ Fintype.card B' →
        (Fintype.card A' : ℝ) ≤ K * (Fintype.card B' : ℝ) →
        c₁ * (Fintype.card B' : ℝ) ^ (2 - 1 / (d : ℝ)) ≤ (#G'.edgeFinset : ℝ) →
        ∃ (X : Finset B') (A₀ : Finset A'),
          #X = r ∧
          (ξ / 4) * (Fintype.card B' : ℝ) ^ (((d - r - 1 : ℕ) : ℝ) / (d : ℝ)) ≤ (#A₀ : ℝ) ∧
          (#A₀ : ℝ) ≤ (ξ / 2) * (Fintype.card B' : ℝ) ^ (((d - r - 1 : ℕ) : ℝ) / (d : ℝ)) ∧
          ∀ x ∈ X, ∀ a ∈ A₀, G'.Adj (Sum.inl a) (Sum.inr x) := by
  by_cases hr0 : r = 0
  · subst hr0
    let s : ℕ := d - 1
    have hs1 : 1 ≤ s := by dsimp [s]; omega
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    obtain ⟨m₁, hm₁_pos, hm₁⟩ :=
      exists_rpow_ge_mul_const (by positivity : (0 : ℝ) < (s : ℝ) / (d : ℝ))
        (by positivity : 0 < ξ / 4) 1
    obtain ⟨m₂, hm₂_pos, hm₂⟩ :=
      exists_rpow_ge_mul_const (by positivity : (0 : ℝ) < 1 / (d : ℝ))
        (by positivity : 0 < 1 / K) (ξ / 2)
    refine ⟨max m₁ m₂, by omega, fun {A' B'} _ _ G' _ hG' hAR hm _ _ ↦ ?_⟩
    classical
    set n : ℕ := Fintype.card B'
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hBK := card_right_le_mul_card_left_of_ratioAlmostRegular hG' hAR
    have h1_le : (1 : ℝ) ≤ (ξ / 4) * (n : ℝ) ^ ((s : ℝ) / (d : ℝ)) :=
      hm₁ n ((le_max_left m₁ m₂).trans hm)
    have hxi2_le : ξ / 2 ≤ (1 / K) * (n : ℝ) ^ (1 / (d : ℝ)) :=
      hm₂ n ((le_max_right m₁ m₂).trans hm)
    let a_target : ℕ := ⌈(ξ / 4) * (n : ℝ) ^ ((s : ℝ) / (d : ℝ))⌉₊
    have ha_lb : (ξ / 4) * (n : ℝ) ^ ((s : ℝ) / (d : ℝ)) ≤ (a_target : ℝ) := Nat.le_ceil _
    have ha_ub : (a_target : ℝ) ≤ (ξ / 2) * (n : ℝ) ^ ((s : ℝ) / (d : ℝ)) := by
      have hlt :=
        Nat.ceil_lt_add_one (by positivity : 0 ≤ (ξ / 4) * (n : ℝ) ^ ((s : ℝ) / (d : ℝ)))
      linarith
    have ha_le_A : a_target ≤ Fintype.card A' := by
      have hexp_sum : 1 / (d : ℝ) + (s : ℝ) / (d : ℝ) = 1 := by
        dsimp [s]; rw [Nat.cast_sub (by omega), Nat.cast_one]; field_simp; ring
      have hub_n : (a_target : ℝ) ≤ (1 / K) * (n : ℝ) := calc
        (a_target : ℝ) ≤ (ξ / 2) * (n : ℝ) ^ ((s : ℝ) / (d : ℝ)) := ha_ub
        _ ≤ ((1 / K) * (n : ℝ) ^ (1 / (d : ℝ))) * (n : ℝ) ^ ((s : ℝ) / (d : ℝ)) := by gcongr
        _ = (1 / K) * ((n : ℝ) ^ (1 / (d : ℝ)) * (n : ℝ) ^ ((s : ℝ) / (d : ℝ))) := by ring
        _ = (1 / K) * (n : ℝ) := by rw [← Real.rpow_add hn_pos, hexp_sum, Real.rpow_one]
      have hn_le_KA : (1 / K) * (n : ℝ) ≤ (Fintype.card A' : ℝ) := by
        rw [one_div_mul_eq_div, div_le_iff₀ hK]
        linarith
      exact_mod_cast hub_n.trans hn_le_KA
    obtain ⟨A₀, -, hA₀c⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset A')) (by simpa using ha_le_A)
    refine ⟨∅, A₀, rfl, ?_, ?_, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
    · simpa [s, hA₀c] using ha_lb
    · simpa [s, hA₀c] using ha_ub
  · obtain ⟨m₀, hm₀_pos, h_pos⟩ :=
      exists_completeBipartite_subset_of_dense (Nat.pos_of_ne_zero hr0) hrd hK hc₁ hξ
    exact ⟨m₀, hm₀_pos, fun {A' B'} _ _ G' _ hG' _ hm hAK hE ↦ h_pos G' hG' hm hAK hE⟩

end CoreExtraction

/-! ### 3. Pruning high-degree right vertices and assembling `W(k, d, r)` -/

section CleanAndAssemble

/-- **Claims 2 & 3**: given `r + 2 ≤ d`, `2 ≤ t`, `0 < K`, `0 < c₁`, `0 < ξ`, `0 < κ`, and
`n₀_prop : ℕ`, for `#B'` sufficiently large, any `K_{t, t}`-free `K`-almost-regular bipartite
graph `G' ≤ completeBipartiteGraph A' B'` with `#A' ≤ K * #B'` and
`#G'.edgeFinset ≥ c₁ * #B' ^ (2 - 1 / d)` contains disjoint `X, B_good ⊆ B'` (`#X = r`,
`#B_good ≥ n₀_prop`) and `A₀ ⊆ A'` with `X ~ A₀` such that `bipartiteSubgraph G' A₀ B_good`
satisfies all density and maximum-right-degree hypotheses of Proposition 1 with
`η = c₁ / (8 * K)`. -/
theorem exists_good_bipartite_for_prop {r d t : ℕ} (hrd : r + 2 ≤ d) (ht : 2 ≤ t)
    {K c₁ ξ κ : ℝ} (hK : 0 < K) (hc₁ : 0 < c₁) (hξ : 0 < ξ) (hκ : 0 < κ) (n₀_prop : ℕ) :
    ∃ m₀ : ℕ, 0 < m₀ ∧
      ∀ {A' B' : Type*} [Fintype A'] [Fintype B']
        (G' : SimpleGraph (A' ⊕ B')) [DecidableRel G'.Adj],
        G' ≤ completeBipartiteGraph A' B' →
        (completeBipartiteGraph (Fin t) (Fin t)).Free G' →
        IsRatioAlmostRegular G' K →
        m₀ ≤ Fintype.card B' →
        (Fintype.card A' : ℝ) ≤ K * (Fintype.card B' : ℝ) →
        c₁ * (Fintype.card B' : ℝ) ^ (2 - 1 / (d : ℝ)) ≤ (#G'.edgeFinset : ℝ) →
        ∃ (X : Finset B') (A₀ : Finset A') (B_good : Finset B'),
          Disjoint X B_good ∧
          #X = r ∧
          (∀ x ∈ X, ∀ a ∈ A₀, G'.Adj (Sum.inl a) (Sum.inr x)) ∧
          n₀_prop ≤ #B_good ∧
          (#A₀ : ℝ) ≤ ξ * (#B_good : ℝ) ^ (((d - r - 1 : ℕ) : ℝ) / (d : ℝ)) ∧
          ξ * (c₁ / (8 * K)) * (#B_good : ℝ) ^
              (((d : ℝ) + ((d - r - 1 : ℕ) : ℝ) - 1) / (d : ℝ)) ≤
            (#(bipartiteSubgraph G' A₀ B_good).edgeFinset : ℝ) ∧
          ∀ b : B_good,
            ((bipartiteSubgraph G' A₀ B_good).degree (Sum.inr b) : ℝ) ≤ κ * (#A₀ : ℝ) := by
  let s : ℕ := d - r - 1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs1 : 1 ≤ s := by dsimp [s]; omega
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
  let c₂ : ℝ := (ξ / 4) * c₁ / K
  have hc₂_pos : 0 < c₂ := by positivity
  let γ : ℝ := 1 / (2 * (t : ℝ))
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hγ_pos : 0 < γ := by positivity
  have ht_sub_nn : (0 : ℝ) ≤ (t : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr (by omega); linarith
  let C_kst : ℝ := ((t : ℝ) - 1) ^ (1 / (t : ℝ)) + ((t : ℝ) - 1)
  let C_bad : ℝ := (2 * C_kst) ^ t
  let C_edge : ℝ := 2 * C_kst * C_bad + C_kst
  have hCkst_pos : 0 < C_kst := by
    have : (1 : ℝ) ≤ (t : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht; linarith
    have : 0 ≤ ((t : ℝ) - 1) ^ (1 / (t : ℝ)) := Real.rpow_nonneg ht_sub_nn _
    dsimp [C_kst]; linarith
  have hCbad_pos : 0 < C_bad := by positivity
  have hCedge_pos : 0 < C_edge := by positivity
  let α_half : ℝ := 1 - (s : ℝ) / (2 * (d : ℝ))
  have hα_half_pos : 0 < α_half := by
    dsimp [α_half]
    have hsd : (s : ℝ) / (2 * (d : ℝ)) < 1 := by
      rw [div_lt_one (by positivity)]
      have : (s : ℝ) < (d : ℝ) := Nat.cast_lt.mpr (by dsimp [s]; omega)
      linarith
    linarith
  obtain ⟨m₁, _, hm₁_bad⟩ := exists_rpow_ge_mul_const hα_half_pos
    (by norm_num : (0 : ℝ) < 1 / 2) (C_bad * (ξ / 2) ^ (1 / 2 : ℝ))
  let α_edge : ℝ := ((d : ℝ) + (s : ℝ) - 1) / (d : ℝ) - (3 / 2 : ℝ) * ((s : ℝ) / (d : ℝ))
  have hα_edge_pos : 0 < α_edge := by
    dsimp [α_edge, s]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have hdr : (r : ℝ) + 2 ≤ (d : ℝ) := by
      have : ((r + 2 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hrd; push_cast at this; exact this
    have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hnum : 0 < 2 * ((d : ℝ) + ((d : ℝ) - (r : ℝ) - 1) - 1) -
        3 * ((d : ℝ) - (r : ℝ) - 1) := by linarith
    calc 0 < (2 * ((d : ℝ) + ((d : ℝ) - (r : ℝ) - 1) - 1) - 3 * ((d : ℝ) - (r : ℝ) - 1)) /
            (2 * (d : ℝ)) := by positivity
      _ = ((d : ℝ) + ((d : ℝ) - (r : ℝ) - 1) - 1) / (d : ℝ) -
            (3 / 2 : ℝ) * (((d : ℝ) - (r : ℝ) - 1) / (d : ℝ)) := by field_simp
  have h1g_pos : 0 < 1 - γ := by
    have ht2R : (2 : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht
    have hg_le : γ ≤ 1 / 4 := by
      dsimp [γ]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  obtain ⟨m₂, _, hm₂_edge⟩ := exists_rpow_ge_mul_const hα_edge_pos
    (by positivity : 0 < c₂ / 2) (C_edge * (ξ / 2) ^ (3 / 2 : ℝ))
  obtain ⟨m₃, _, hm₃_deg⟩ := exists_rpow_ge_mul_const
    (by positivity : 0 < γ * ((s : ℝ) / (d : ℝ))) (by positivity : 0 < (ξ / 4) ^ γ) (1 / κ)
  obtain ⟨m₄, _, hm₄_at⟩ := exists_rpow_ge_mul_const
    (by positivity : 0 < (s : ℝ) / (d : ℝ)) (by positivity : 0 < ξ / 4)
    (max (t : ℝ) ((2 * C_kst) ^ (1 / (1 - γ))))
  obtain ⟨m₀_core, hm₀_core_pos, hcore⟩ :=
    exists_core_subset_of_almostRegular (r := r) hrd hK hc₁ hξ
  let m_min : ℕ := max m₀_core (max (2 * n₀_prop + 2) (max m₁ (max m₂ (max m₃ m₄))))
  refine ⟨m_min, by omega, fun {A' B'} _ _ G' _ hG' hfree hAR hm hAK hE ↦ ?_⟩
  classical
  obtain ⟨X, A₀, hXc, ha_lb, ha_ub, hadj⟩ :=
    hcore G' hG' hAR ((le_max_left _ _).trans hm) hAK hE
  set mA : ℕ := #A₀
  set nB : ℕ := Fintype.card B'
  have hm_rest : max (2 * n₀_prop + 2) (max m₁ (max m₂ (max m₃ m₄))) ≤ nB :=
    (le_max_right _ _).trans hm
  have hnB_pos : (0 : ℝ) < (nB : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm₄_le_mA : max (t : ℝ) ((2 * C_kst) ^ (1 / (1 - γ))) ≤ (mA : ℝ) :=
    (hm₄_at nB ((le_max_right m₃ m₄).trans ((le_max_right m₂ _).trans
      ((le_max_right m₁ _).trans ((le_max_right _ _).trans hm_rest))))).trans ha_lb
  have ht_le_mA : (t : ℝ) ≤ (mA : ℝ) := (le_max_left _ _).trans hm₄_le_mA
  have h2Ckst_le_mA : 2 * C_kst ≤ (mA : ℝ) ^ (1 - γ) := by
    have hbase : (2 * C_kst) ^ (1 / (1 - γ)) ≤ (mA : ℝ) := (le_max_right _ _).trans hm₄_le_mA
    have hpow := Real.rpow_le_rpow (by positivity) hbase h1g_pos.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel h1g_pos.ne', Real.rpow_one] at hpow
  have ht_le_mA_nat : t ≤ mA := by exact_mod_cast ht_le_mA
  have hmA1_R : (1 : ℝ) ≤ (mA : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hmA_pos : (0 : ℝ) < (mA : ℝ) := by linarith
  have hmin_deg : (c₁ / K) * (nB : ℝ) ^ (1 - 1 / (d : ℝ)) ≤ (G'.minDegree : ℝ) := by
    have hsum_inr : nB * G'.maxDegree ≥ #G'.edgeFinset := by
      rw [← _root_.SimpleGraph.sum_degree_inr_eq_card_edgeFinset hG']
      exact (Finset.sum_le_sum fun b _ ↦ G'.degree_le_maxDegree (Sum.inr b)).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul])
    have hsumR : (#G'.edgeFinset : ℝ) ≤ (nB : ℝ) * (G'.maxDegree : ℝ) := by
      exact_mod_cast hsum_inr
    have h2 : (nB : ℝ) ^ (2 - 1 / (d : ℝ)) = (nB : ℝ) * (nB : ℝ) ^ (1 - 1 / (d : ℝ)) := by
      conv_rhs => arg 1; rw [← Real.rpow_one (nB : ℝ)]
      rw [← Real.rpow_add hnB_pos]; ring_nf
    have h1 : (nB : ℝ) * (G'.maxDegree : ℝ) ≤ (nB : ℝ) * (K * (G'.minDegree : ℝ)) :=
      mul_le_mul_of_nonneg_left hAR.2 hnB_pos.le
    have hdiv : c₁ * (nB : ℝ) ^ (1 - 1 / (d : ℝ)) ≤ K * (G'.minDegree : ℝ) :=
      le_of_mul_le_mul_left (by linarith [h2 ▸ hE]) hnB_pos
    rw [div_mul_eq_mul_div, div_le_iff₀ hK]
    linarith
  have he_univ_lb : c₂ * (nB : ℝ) ^ (((d : ℝ) + (s : ℝ) - 1) / (d : ℝ)) ≤
      (#(bipartiteSubgraph G' A₀ Finset.univ).edgeFinset : ℝ) := by
    have he_nat : mA * G'.minDegree ≤ #(bipartiteSubgraph G' A₀ Finset.univ).edgeFinset := by
      rw [card_edgeFinset_bipartiteSubgraph_univ G' hG' A₀]
      exact (Finset.sum_le_sum fun a _ ↦ G'.minDegree_le_degree (Sum.inl a)).trans_eq'
        (by rw [Finset.sum_const, smul_eq_mul])
    have he_R : (mA : ℝ) * (G'.minDegree : ℝ) ≤
        (#(bipartiteSubgraph G' A₀ Finset.univ).edgeFinset : ℝ) := by exact_mod_cast he_nat
    have hexp_eq : ((d : ℝ) + (s : ℝ) - 1) / (d : ℝ) =
        ((s : ℝ) / (d : ℝ)) + (1 - 1 / (d : ℝ)) := by field_simp; ring
    calc c₂ * (nB : ℝ) ^ (((d : ℝ) + (s : ℝ) - 1) / (d : ℝ))
        = ((ξ / 4) * (nB : ℝ) ^ ((s : ℝ) / (d : ℝ))) *
            ((c₁ / K) * (nB : ℝ) ^ (1 - 1 / (d : ℝ))) := by
          dsimp [c₂]; rw [hexp_eq, Real.rpow_add hnB_pos]; ring
      _ ≤ (mA : ℝ) * (G'.minDegree : ℝ) := by gcongr
      _ ≤ (#(bipartiteSubgraph G' A₀ Finset.univ).edgeFinset : ℝ) := he_R
  let degA₀ : B' → ℕ := fun b ↦ #(A₀.filter fun a ↦ G'.Adj (Sum.inl a) (Sum.inr b))
  let V_bad : Finset B' := Finset.univ.filter fun b ↦ (mA : ℝ) ^ (1 - γ) ≤ (degA₀ b : ℝ)
  let G_bad : SimpleGraph (A₀ ⊕ V_bad) := bipartiteSubgraph G' A₀ V_bad
  have hG_bad : G_bad ≤ completeBipartiteGraph A₀ V_bad :=
    bipartiteSubgraph_le_completeBipartiteGraph G' A₀ V_bad
  have hG_bad_free : (completeBipartiteGraph (Fin t) (Fin t)).Free G_bad := fun hcopy ↦
    hfree (hcopy.trans (bipartiteSubgraphEmbedding hG').isContained)
  have hkst_bad := card_edgeFinset_le_kst_of_free (by omega : 1 ≤ t) (by omega : 1 ≤ t)
    (by rw [Fintype.card_coe]; dsimp [mA] at ht_le_mA_nat; omega : t ≤ Fintype.card A₀ + 1)
    hG_bad hG_bad_free
  have hbad_edges_lb : (#V_bad : ℝ) * (mA : ℝ) ^ (1 - γ) ≤ (#G_bad.edgeFinset : ℝ) := by
    have hsum : ∑ b ∈ V_bad, (mA : ℝ) ^ (1 - γ) ≤ ∑ b ∈ V_bad, (degA₀ b : ℝ) :=
      Finset.sum_le_sum fun b hb ↦ (Finset.mem_filter.mp hb).2
    have heq : (#G_bad.edgeFinset : ℝ) = ∑ b ∈ V_bad, (degA₀ b : ℝ) := by
      exact_mod_cast card_edgeFinset_bipartiteSubgraph_eq_sum_inr G' A₀ V_bad
    rw [heq]; simpa [Finset.sum_const, nsmul_eq_mul] using hsum
  have hbad_edges_ub : (#G_bad.edgeFinset : ℝ) ≤
      C_kst * ((mA : ℝ) * (#V_bad : ℝ) ^ (1 - 1 / (t : ℝ)) + (#V_bad : ℝ)) := by
    have hsub_nn : 0 ≤ (Fintype.card A₀ : ℝ) - (t : ℝ) + 1 := by
      dsimp [mA] at ht_le_mA; rw [Fintype.card_coe]; linarith
    have hsub : (Fintype.card A₀ : ℝ) - (t : ℝ) + 1 ≤ (mA : ℝ) := by
      have : (2 : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht; dsimp [mA]; rw [Fintype.card_coe]; linarith
    have hcard_V : (Fintype.card V_bad : ℝ) = (#V_bad : ℝ) := by
      exact_mod_cast Fintype.card_coe V_bad
    rw [hcard_V] at hkst_bad
    have hterm1 : ((t : ℝ) - 1) ^ (1 / (t : ℝ)) * ((Fintype.card A₀ : ℝ) - (t : ℝ) + 1) *
        (#V_bad : ℝ) ^ (1 - 1 / (t : ℝ)) ≤
        C_kst * ((mA : ℝ) * (#V_bad : ℝ) ^ (1 - 1 / (t : ℝ))) := by
      have hleC : ((t : ℝ) - 1) ^ (1 / (t : ℝ)) ≤ C_kst := by dsimp [C_kst]; linarith
      have h1t_nn : (0 : ℝ) ≤ 1 - 1 / (t : ℝ) := by
        have : 1 / (t : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.mpr (by omega)) ht_pos.le
        linarith
      calc ((t : ℝ) - 1) ^ (1 / (t : ℝ)) * ((Fintype.card A₀ : ℝ) - (t : ℝ) + 1) *
              (#V_bad : ℝ) ^ (1 - 1 / (t : ℝ))
          ≤ C_kst * (mA : ℝ) * (#V_bad : ℝ) ^ (1 - 1 / (t : ℝ)) := by gcongr
        _ = C_kst * ((mA : ℝ) * (#V_bad : ℝ) ^ (1 - 1 / (t : ℝ))) := by ring
    have hterm2 : ((t : ℝ) - 1) * (#V_bad : ℝ) ≤ C_kst * (#V_bad : ℝ) := by
      have hleC : (t : ℝ) - 1 ≤ C_kst := by
        dsimp [C_kst]
        have : 0 ≤ ((t : ℝ) - 1) ^ (1 / (t : ℝ)) := Real.rpow_nonneg ht_sub_nn _
        linarith
      gcongr
    linarith
  have hVbad_card_ub : (#V_bad : ℝ) ≤ C_bad * (mA : ℝ) ^ (1 / 2 : ℝ) := by
    by_cases hV0 : #V_bad = 0
    · rw [hV0, Nat.cast_zero]; positivity
    · have hV_pos : (0 : ℝ) < (#V_bad : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV0)
      have hV_le_mA : (#V_bad : ℝ) ^ (1 / (t : ℝ)) ≤ 2 * C_kst * (mA : ℝ) ^ γ := by
        have hstep1 : (#V_bad : ℝ) * (mA : ℝ) ^ (1 - γ) ≤
            2 * (C_kst * ((mA : ℝ) * (#V_bad : ℝ) ^ (1 - 1 / (t : ℝ)))) := by
          have h1 : 2 * (C_kst * (#V_bad : ℝ)) ≤ (#V_bad : ℝ) * (mA : ℝ) ^ (1 - γ) := by
            calc 2 * (C_kst * (#V_bad : ℝ))
                = (#V_bad : ℝ) * (2 * C_kst) := by ring
              _ ≤ (#V_bad : ℝ) * (mA : ℝ) ^ (1 - γ) :=
                  mul_le_mul_of_nonneg_left h2Ckst_le_mA hV_pos.le
          have h2 : (#G_bad.edgeFinset : ℝ) ≤
              C_kst * ((mA : ℝ) * (#V_bad : ℝ) ^ (1 - 1 / (t : ℝ))) + C_kst * (#V_bad : ℝ) := by
            linarith [hbad_edges_ub]
          linarith [hbad_edges_lb]
        have hsplit_v : (#V_bad : ℝ) =
            (#V_bad : ℝ) ^ (1 / (t : ℝ)) * (#V_bad : ℝ) ^ (1 - 1 / (t : ℝ)) := by
          rw [← Real.rpow_add hV_pos]; ring_nf; exact (Real.rpow_one _).symm
        have hsplit_m : (mA : ℝ) = (mA : ℝ) ^ γ * (mA : ℝ) ^ (1 - γ) := by
          rw [← Real.rpow_add hmA_pos]; ring_nf; exact (Real.rpow_one _).symm
        have hfac_pos : 0 < (#V_bad : ℝ) ^ (1 - 1 / (t : ℝ)) * (mA : ℝ) ^ (1 - γ) :=
          mul_pos (Real.rpow_pos_of_pos hV_pos _) (Real.rpow_pos_of_pos hmA_pos _)
        have hmul_eq : (#V_bad : ℝ) ^ (1 / (t : ℝ)) *
              ((#V_bad : ℝ) ^ (1 - 1 / (t : ℝ)) * (mA : ℝ) ^ (1 - γ)) ≤
            (2 * C_kst * (mA : ℝ) ^ γ) *
              ((#V_bad : ℝ) ^ (1 - 1 / (t : ℝ)) * (mA : ℝ) ^ (1 - γ)) := calc
          (#V_bad : ℝ) ^ (1 / (t : ℝ)) *
                ((#V_bad : ℝ) ^ (1 - 1 / (t : ℝ)) * (mA : ℝ) ^ (1 - γ))
              = ((#V_bad : ℝ) ^ (1 / (t : ℝ)) * (#V_bad : ℝ) ^ (1 - 1 / (t : ℝ))) *
                  (mA : ℝ) ^ (1 - γ) := by ring
            _ = (#V_bad : ℝ) * (mA : ℝ) ^ (1 - γ) := by rw [← hsplit_v]
            _ ≤ 2 * (C_kst * ((mA : ℝ) * (#V_bad : ℝ) ^ (1 - 1 / (t : ℝ)))) := hstep1
            _ = 2 * (C_kst * (((mA : ℝ) ^ γ * (mA : ℝ) ^ (1 - γ)) *
                  (#V_bad : ℝ) ^ (1 - 1 / (t : ℝ)))) := by
                conv_lhs => arg 2; arg 2; arg 1; rw [hsplit_m]
            _ = (2 * C_kst * (mA : ℝ) ^ γ) *
                  ((#V_bad : ℝ) ^ (1 - 1 / (t : ℝ)) * (mA : ℝ) ^ (1 - γ)) := by ring
        exact le_of_mul_le_mul_right hmul_eq hfac_pos
      have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hV_pos.le _) hV_le_mA t
      rw [← Real.rpow_natCast ((#V_bad : ℝ) ^ (1 / (t : ℝ))) t, ← Real.rpow_mul hV_pos.le,
        one_div_mul_cancel ht_pos.ne', Real.rpow_one, mul_pow,
        ← Real.rpow_natCast ((mA : ℝ) ^ γ) t, ← Real.rpow_mul hmA_pos.le] at hpow
      have hgt_eq : γ * (t : ℝ) = 1 / 2 := by dsimp [γ]; field_simp
      rw [hgt_eq] at hpow
      exact hpow
  have hGbad_ub2 : (#G_bad.edgeFinset : ℝ) ≤ C_edge * (mA : ℝ) ^ (3 / 2 : ℝ) := by
    have hV_pow_le : (#V_bad : ℝ) ^ (1 - 1 / (t : ℝ)) ≤ (#V_bad : ℝ) + 1 := by
      by_cases hV1 : (1 : ℝ) ≤ (#V_bad : ℝ)
      · have h1 : (#V_bad : ℝ) ^ (1 - 1 / (t : ℝ)) ≤ (#V_bad : ℝ) := by
          conv_rhs => rw [← Real.rpow_one (#V_bad : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le hV1 (by
            have : 0 ≤ 1 / (t : ℝ) := by positivity
            linarith)
        linarith
      · push Not at hV1
        have h1 : (#V_bad : ℝ) ^ (1 - 1 / (t : ℝ)) ≤ 1 :=
          Real.rpow_le_one (Nat.cast_nonneg _) hV1.le (by
            have : 1 / (t : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.mpr (by omega)) ht_pos.le
            linarith)
        linarith [Nat.cast_nonneg (α := ℝ) #V_bad]
    have hmA_le_32 : (mA : ℝ) ≤ (mA : ℝ) ^ (3 / 2 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one (mA : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hmA1_R (by norm_num)
    have hmA12_le : (mA : ℝ) ^ (1 / 2 : ℝ) ≤ (mA : ℝ) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hmA1_R (by norm_num)
    have hprod : (mA : ℝ) * (mA : ℝ) ^ (1 / 2 : ℝ) = (mA : ℝ) ^ (3 / 2 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (mA : ℝ)]
      rw [← Real.rpow_add hmA_pos]; norm_num
    calc (#G_bad.edgeFinset : ℝ)
        ≤ C_kst * ((mA : ℝ) * (#V_bad : ℝ) ^ (1 - 1 / (t : ℝ)) + (#V_bad : ℝ)) := hbad_edges_ub
      _ ≤ C_kst * ((mA : ℝ) * ((#V_bad : ℝ) + 1) + (#V_bad : ℝ)) := by gcongr
      _ ≤ C_kst * ((mA : ℝ) * (C_bad * (mA : ℝ) ^ (1 / 2 : ℝ) + 1) +
            C_bad * (mA : ℝ) ^ (1 / 2 : ℝ)) := by gcongr
      _ = C_kst * C_bad * ((mA : ℝ) * (mA : ℝ) ^ (1 / 2 : ℝ)) +
            C_kst * (mA : ℝ) + C_kst * C_bad * (mA : ℝ) ^ (1 / 2 : ℝ) := by ring
      _ ≤ C_kst * C_bad * (mA : ℝ) ^ (3 / 2 : ℝ) +
            C_kst * (mA : ℝ) ^ (3 / 2 : ℝ) + C_kst * C_bad * (mA : ℝ) ^ (3 / 2 : ℝ) := by
          rw [hprod]; gcongr
      _ = C_edge * (mA : ℝ) ^ (3 / 2 : ℝ) := by dsimp [C_edge]; ring
  let B_good : Finset B' := Finset.univ \ V_bad
  have hB_good_card : #B_good = nB - #V_bad := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  have hVbad_half : 2 * (#V_bad : ℝ) ≤ (nB : ℝ) := by
    have hmA_12 : (mA : ℝ) ^ (1 / 2 : ℝ) ≤
        ((ξ / 2) ^ (1 / 2 : ℝ)) * (nB : ℝ) ^ ((s : ℝ) / (2 * (d : ℝ))) := by
      have hpow := Real.rpow_le_rpow hmA_pos.le ha_ub (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hnB_pos.le _),
        ← Real.rpow_mul hnB_pos.le] at hpow
      have hexp : ((s : ℝ) / (d : ℝ)) * (1 / 2 : ℝ) = (s : ℝ) / (2 * (d : ℝ)) := by ring
      rwa [hexp] at hpow
    have hthresh := hm₁_bad nB ((le_max_left m₁ _).trans ((le_max_right _ _).trans hm_rest))
    have hsplit : (nB : ℝ) = (nB : ℝ) ^ α_half * (nB : ℝ) ^ ((s : ℝ) / (2 * (d : ℝ))) := by
      dsimp [α_half]; rw [← Real.rpow_add hnB_pos]; ring_nf; exact (Real.rpow_one _).symm
    calc 2 * (#V_bad : ℝ) ≤ 2 * (C_bad * (mA : ℝ) ^ (1 / 2 : ℝ)) := by gcongr
      _ ≤ 2 * (C_bad * (((ξ / 2) ^ (1 / 2 : ℝ)) * (nB : ℝ) ^ ((s : ℝ) / (2 * (d : ℝ))))) := by
          gcongr
      _ = 2 * (C_bad * (ξ / 2) ^ (1 / 2 : ℝ)) * (nB : ℝ) ^ ((s : ℝ) / (2 * (d : ℝ))) := by ring
      _ ≤ 2 * ((1 / 2 : ℝ) * (nB : ℝ) ^ α_half) * (nB : ℝ) ^ ((s : ℝ) / (2 * (d : ℝ))) := by
          gcongr
      _ = (nB : ℝ) ^ α_half * (nB : ℝ) ^ ((s : ℝ) / (2 * (d : ℝ))) := by ring
      _ = (nB : ℝ) := hsplit.symm
  have hnB_le_2good : (nB : ℝ) ≤ 2 * (#B_good : ℝ) := by
    have hV_nat : 2 * #V_bad ≤ nB := by exact_mod_cast hVbad_half
    have hBg_nat : nB ≤ 2 * #B_good := by omega
    exact_mod_cast hBg_nat
  have hBgood_pos : (0 : ℝ) < (#B_good : ℝ) := by linarith
  have hBgood_ge_prop : n₀_prop ≤ #B_good := by
    have hV_nat : 2 * #V_bad ≤ nB := by exact_mod_cast hVbad_half
    have hmin_nat : 2 * n₀_prop + 2 ≤ nB := (le_max_left _ _).trans hm_rest
    omega
  have hX_disj : Disjoint X B_good := by
    refine Finset.disjoint_left.mpr fun x hxX hxBg ↦ ?_
    have hx_not_bad : x ∉ V_bad := (Finset.mem_sdiff.mp hxBg).2
    have hdeg_eq : degA₀ x = mA := by
      dsimp [degA₀, mA]
      rw [Finset.filter_eq_self.mpr fun a ha ↦ hadj x hxX a ha]
    have hle_deg : (mA : ℝ) ^ (1 - γ) ≤ (degA₀ x : ℝ) := by
      rw [hdeg_eq]; conv_rhs => rw [← Real.rpow_one (mA : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hmA1_R (by linarith)
    exact hx_not_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hle_deg⟩)
  have ha_ub_good : (#A₀ : ℝ) ≤ ξ * (#B_good : ℝ) ^ ((s : ℝ) / (d : ℝ)) := by
    have h2sd : (2 : ℝ) ^ ((s : ℝ) / (d : ℝ)) ≤ 2 := by
      have hle1 : (s : ℝ) / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr (Nat.cast_le.mpr (by omega))
      calc (2 : ℝ) ^ ((s : ℝ) / (d : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hle1
        _ = 2 := Real.rpow_one 2
    have hpow := Real.rpow_le_rpow hnB_pos.le hnB_le_2good
      (by positivity : (0 : ℝ) ≤ (s : ℝ) / (d : ℝ))
    rw [Real.mul_rpow (by norm_num) hBgood_pos.le] at hpow
    calc (#A₀ : ℝ) ≤ (ξ / 2) * (nB : ℝ) ^ ((s : ℝ) / (d : ℝ)) := ha_ub
      _ ≤ (ξ / 2) * (2 * (#B_good : ℝ) ^ ((s : ℝ) / (d : ℝ))) := by
          gcongr
          exact hpow.trans (mul_le_mul_of_nonneg_right h2sd (Real.rpow_nonneg hBgood_pos.le _))
      _ = ξ * (#B_good : ℝ) ^ ((s : ℝ) / (d : ℝ)) := by ring
  have hdeg_good : ∀ b : B_good,
      ((bipartiteSubgraph G' A₀ B_good).degree (Sum.inr b) : ℝ) ≤ κ * (#A₀ : ℝ) := by
    intro b
    have hb_not : b.1 ∉ V_bad := (Finset.mem_sdiff.mp b.2).2
    have hlt_bad : (degA₀ b.1 : ℝ) < (mA : ℝ) ^ (1 - γ) := by
      by_contra hge; push Not at hge
      exact hb_not (Finset.mem_filter.mpr ⟨Finset.mem_univ b.1, hge⟩)
    have h1_le_k_mAg : 1 ≤ κ * (mA : ℝ) ^ γ := by
      have hmA_g : ((ξ / 4) ^ γ) * (nB : ℝ) ^ (γ * ((s : ℝ) / (d : ℝ))) ≤ (mA : ℝ) ^ γ := by
        have hpow := Real.rpow_le_rpow
          (mul_nonneg (by positivity) (Real.rpow_nonneg hnB_pos.le _)) ha_lb hγ_pos.le
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hnB_pos.le _),
          ← Real.rpow_mul hnB_pos.le, mul_comm (((s : ℝ) / (d : ℝ))) γ] at hpow
        exact hpow
      have hthresh := hm₃_deg nB ((le_max_left m₃ m₄).trans ((le_max_right m₂ _).trans
        ((le_max_right m₁ _).trans ((le_max_right _ _).trans hm_rest))))
      have h1k : 1 / κ ≤ (mA : ℝ) ^ γ := hthresh.trans hmA_g
      linarith [(div_le_iff₀ hκ).mp h1k]
    have hsplit_m : (mA : ℝ) = (mA : ℝ) ^ (1 - γ) * (mA : ℝ) ^ γ := by
      rw [← Real.rpow_add hmA_pos]; ring_nf; exact (Real.rpow_one _).symm
    rw [degree_bipartiteSubgraph_inr_eq_filter]
    calc (degA₀ b.1 : ℝ) ≤ (mA : ℝ) ^ (1 - γ) := hlt_bad.le
      _ = (mA : ℝ) ^ (1 - γ) * 1 := by ring
      _ ≤ (mA : ℝ) ^ (1 - γ) * (κ * (mA : ℝ) ^ γ) :=
          mul_le_mul_of_nonneg_left h1_le_k_mAg (Real.rpow_nonneg hmA_pos.le _)
      _ = κ * ((mA : ℝ) ^ (1 - γ) * (mA : ℝ) ^ γ) := by ring
      _ = κ * (#A₀ : ℝ) := by rw [← hsplit_m]
  have hedge_split : #(bipartiteSubgraph G' A₀ B_good).edgeFinset + #G_bad.edgeFinset =
      #(bipartiteSubgraph G' A₀ Finset.univ).edgeFinset := by
    rw [card_edgeFinset_bipartiteSubgraph_eq_sum_inr G' A₀ B_good,
      card_edgeFinset_bipartiteSubgraph_eq_sum_inr G' A₀ V_bad,
      card_edgeFinset_bipartiteSubgraph_eq_sum_inr G' A₀ Finset.univ]
    exact Finset.sum_sdiff (Finset.subset_univ V_bad)
  have he_good_lb : ξ * (c₁ / (8 * K)) * (#B_good : ℝ) ^
      (((d : ℝ) + (s : ℝ) - 1) / (d : ℝ)) ≤
      (#(bipartiteSubgraph G' A₀ B_good).edgeFinset : ℝ) := by
    have hbad_half : (#G_bad.edgeFinset : ℝ) ≤
        (c₂ / 2) * (nB : ℝ) ^ (((d : ℝ) + (s : ℝ) - 1) / (d : ℝ)) := by
      have hmA_32 : (mA : ℝ) ^ (3 / 2 : ℝ) ≤
          ((ξ / 2) ^ (3 / 2 : ℝ)) * (nB : ℝ) ^ ((3 / 2 : ℝ) * ((s : ℝ) / (d : ℝ))) := by
        have hpow := Real.rpow_le_rpow hmA_pos.le ha_ub (by norm_num : (0 : ℝ) ≤ 3 / 2)
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hnB_pos.le _),
          ← Real.rpow_mul hnB_pos.le] at hpow
        have hexp : ((s : ℝ) / (d : ℝ)) * (3 / 2 : ℝ) = (3 / 2 : ℝ) * ((s : ℝ) / (d : ℝ)) := by
          ring
        rwa [hexp] at hpow
      have hthresh := hm₂_edge nB ((le_max_left m₂ _).trans ((le_max_right m₁ _).trans
        ((le_max_right _ _).trans hm_rest)))
      have hsplit : (nB : ℝ) ^ (((d : ℝ) + (s : ℝ) - 1) / (d : ℝ)) =
          (nB : ℝ) ^ α_edge * (nB : ℝ) ^ ((3 / 2 : ℝ) * ((s : ℝ) / (d : ℝ))) := by
        dsimp [α_edge]; rw [← Real.rpow_add hnB_pos]; ring_nf
      calc (#G_bad.edgeFinset : ℝ) ≤ C_edge * (mA : ℝ) ^ (3 / 2 : ℝ) := hGbad_ub2
        _ ≤ C_edge *
            (((ξ / 2) ^ (3 / 2 : ℝ)) * (nB : ℝ) ^ ((3 / 2 : ℝ) * ((s : ℝ) / (d : ℝ)))) := by
            gcongr
        _ = (C_edge * (ξ / 2) ^ (3 / 2 : ℝ)) *
            (nB : ℝ) ^ ((3 / 2 : ℝ) * ((s : ℝ) / (d : ℝ))) := by ring
        _ ≤ ((c₂ / 2) * (nB : ℝ) ^ α_edge) *
            (nB : ℝ) ^ ((3 / 2 : ℝ) * ((s : ℝ) / (d : ℝ))) := by gcongr
        _ = (c₂ / 2) *
            ((nB : ℝ) ^ α_edge * (nB : ℝ) ^ ((3 / 2 : ℝ) * ((s : ℝ) / (d : ℝ)))) := by ring
        _ = (c₂ / 2) * (nB : ℝ) ^ (((d : ℝ) + (s : ℝ) - 1) / (d : ℝ)) := by rw [← hsplit]
    have hedge_splitR :
        (#(bipartiteSubgraph G' A₀ B_good).edgeFinset : ℝ) + (#G_bad.edgeFinset : ℝ) =
          (#(bipartiteSubgraph G' A₀ Finset.univ).edgeFinset : ℝ) := by
      exact_mod_cast hedge_split
    have hBgood_le_nB : (#B_good : ℝ) ≤ (nB : ℝ) := by
      exact_mod_cast (by omega : #B_good ≤ nB)
    have hexp_nn : (0 : ℝ) ≤ ((d : ℝ) + (s : ℝ) - 1) / (d : ℝ) := by
      have hd2R : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 2 ≤ d)
      have hs1R : (1 : ℝ) ≤ (s : ℝ) := (Nat.one_le_cast (α := ℝ)).mpr hs1
      exact div_nonneg (by linarith) hd_pos.le
    have hc₂_eq : c₂ / 2 = ξ * (c₁ / (8 * K)) := by dsimp [c₂]; ring
    calc ξ * (c₁ / (8 * K)) * (#B_good : ℝ) ^ (((d : ℝ) + (s : ℝ) - 1) / (d : ℝ))
        = (c₂ / 2) * (#B_good : ℝ) ^ (((d : ℝ) + (s : ℝ) - 1) / (d : ℝ)) := by rw [hc₂_eq]
      _ ≤ (c₂ / 2) * (nB : ℝ) ^ (((d : ℝ) + (s : ℝ) - 1) / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hBgood_pos.le hBgood_le_nB hexp_nn)
            (by positivity)
      _ ≤ (#(bipartiteSubgraph G' A₀ B_good).edgeFinset : ℝ) := by
          linarith [he_univ_lb, hedge_splitR, hbad_half]
  exact ⟨X, A₀, B_good, hX_disj, hXc, hadj, hBgood_ge_prop, ha_ub_good, he_good_lb, hdeg_good⟩

/-- Combining a side-respecting induced copy of `H(k, d, d - r - 1)` in
`bipartiteSubgraph G' A₀ B_good` with an `r`-element set `X` disjoint from `B_good` whose
vertices are adjacent to all of `A₀` yields a side-respecting induced copy of `W(k, d, r)` in
`G'`. -/
theorem hasSideRespectingInducedCopy_augmentedHedgehogGraph_of_split
    {A' B' : Type*} {G' : SimpleGraph (A' ⊕ B')} {k d r : ℕ}
    {X : Finset B'} {A₀ : Finset A'} {B_good : Finset B'}
    (hdisj : Disjoint X B_good) (hXc : #X = r)
    (hadjX : ∀ x ∈ X, ∀ a ∈ A₀, G'.Adj (Sum.inl a) (Sum.inr x))
    (hH : HasSideRespectingInducedCopy (bipartiteSubgraph G' A₀ B_good)
      (hedgehogGraph k d (d - r - 1))) :
    HasSideRespectingInducedCopy G' (augmentedHedgehogGraph k d r) := by
  classical
  obtain ⟨f₁, f₂, hf⟩ := hH
  let eX : Fin r ≃ X := (Fintype.equivFinOfCardEq (by simp [hXc])).symm
  let g₁ : Fin k ↪ A' := f₁.trans (Function.Embedding.subtype _)
  let g₂ : (({E : Finset (Fin k) // #E = d} × Fin (d - r - 1)) ⊕ Fin r) ↪ B' :=
    { toFun := Sum.elim (fun p ↦ (f₂ p).1) (fun y ↦ (eX y).1)
      inj' := fun u₁ u₂ heq ↦ by
        rcases u₁ with p₁ | y₁ <;> rcases u₂ with p₂ | y₂
        · exact congrArg Sum.inl (f₂.injective (Subtype.ext heq))
        · dsimp at heq
          exact False.elim (Finset.disjoint_left.mp hdisj (eX y₂).2 (heq ▸ (f₂ p₁).2))
        · dsimp at heq
          exact False.elim (Finset.disjoint_left.mp hdisj (eX y₁).2 (heq.symm ▸ (f₂ p₂).2))
        · exact congrArg Sum.inr (eX.injective (Subtype.ext heq)) }
  rw [hasSideRespectingInducedCopy_iff]
  refine ⟨g₁, g₂, fun v u ↦ ?_⟩
  rcases u with p | y
  · change (augmentedHedgehogGraph k d r).Adj (Sum.inl v) (Sum.inr (Sum.inl p)) ↔
      G'.Adj (Sum.inl (f₁ v).1) (Sum.inr (f₂ p).1)
    simp only [augmentedHedgehogGraph_adj_inl_inr_inl]
    exact hf v p
  · change (augmentedHedgehogGraph k d r).Adj (Sum.inl v) (Sum.inr (Sum.inr y)) ↔
      G'.Adj (Sum.inl (f₁ v).1) (Sum.inr (eX y).1)
    simp only [augmentedHedgehogGraph_adj_inl_inr_inr, true_iff]
    exact hadjX (eX y).1 (eX y).2 (f₁ v).1 (f₁ v).2

/-- Upper bound on the deletion-method exponent of `augmentedHedgehogGraph k d r`: for
`r + 2 ≤ d` and `0 < δ`, there exists `k₀ ≥ d` such that for all `k ≥ k₀`,
`deletionGamma (augmentedHedgehogGraph k d r) ≤ 1 / (d : ℝ) + δ`. -/
theorem deletionGamma_augmentedHedgehogGraph_le {r d : ℕ} (hrd : r + 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k₀ : ℕ, d ≤ k₀ ∧ ∀ k ≥ k₀,
      deletionGamma (augmentedHedgehogGraph k d r) ≤ 1 / (d : ℝ) + δ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs1 : 1 ≤ d - r - 1 := by omega
  let C_fac : ℝ := (2 * (d.factorial : ℝ)) / (δ * (d : ℝ))
  let k₀ : ℕ := max (d + 2) (max ⌈(r : ℝ) + (1 / (d : ℝ) + δ)⌉₊ (⌈C_fac⌉₊ + 2))
  refine ⟨k₀, by omega, fun k hk ↦ ?_⟩
  rw [deletionGamma_augmentedHedgehogGraph hrd (by omega)]
  set M : ℕ := (d - r - 1) * k.choose d
  have hk2 : d + 2 ≤ k := (le_max_left _ _).trans hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hchoose_ge : k * (k - 1) ≤ d.factorial * k.choose d := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    have hd_split : d = 2 + (d - 2) := by omega
    rw [hd_split, Finset.prod_range_add]
    have hfirst : ∏ j ∈ Finset.range 2, (k - j) = k * (k - 1) := by
      rw [Finset.prod_range_succ, Finset.prod_range_one, Nat.sub_zero]
    have hrest : 0 < ∏ j ∈ Finset.range (d - 2), (k - (2 + j)) :=
      Finset.prod_pos fun j hj ↦ by have := Finset.mem_range.mp hj; omega
    rw [hfirst]
    exact Nat.le_mul_of_pos_right _ hrest
  have hM_ge_choose : k.choose d ≤ M := Nat.le_mul_of_pos_left _ hs1
  have hM_real : ((k : ℝ) * ((k : ℝ) - 1)) / (d.factorial : ℝ) ≤ (M : ℝ) := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos d))]
    have hcast : ((k * (k - 1) : ℕ) : ℝ) ≤ ((d.factorial * M : ℕ) : ℝ) := by
      exact_mod_cast hchoose_ge.trans (Nat.mul_le_mul_left d.factorial hM_ge_choose)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one] at hcast
    linarith
  have hdenom_pos : (0 : ℝ) < ((r * k + (d - r - 1) * d * k.choose d : ℕ) : ℝ) - 1 := by
    have hge2 : 2 ≤ r * k + (d - r - 1) * d * k.choose d := by
      have : 2 ≤ (d - r - 1) * d * k.choose d :=
        calc 2 = 1 * 2 * 1 := by omega
          _ ≤ (d - r - 1) * d * k.choose d :=
            Nat.mul_le_mul (Nat.mul_le_mul hs1 (by omega)) (Nat.choose_pos (by omega))
      omega
    have : (2 : ℝ) ≤ ((r * k + (d - r - 1) * d * k.choose d : ℕ) : ℝ) := by exact_mod_cast hge2
    linarith
  rw [div_le_iff₀ hdenom_pos]
  have hnum_eq : (((k + (k.choose d * (d - r - 1) + r) : ℕ) : ℝ) - 2) =
      (M : ℝ) + (k : ℝ) + (r : ℝ) - 2 := by
    dsimp [M]; push_cast; ring
  have hden_eq : (((r * k + (d - r - 1) * d * k.choose d : ℕ) : ℝ) - 1) =
      (d : ℝ) * (M : ℝ) + (r : ℝ) * (k : ℝ) - 1 := by
    dsimp [M]; push_cast; ring
  rw [hnum_eq, hden_eq]
  have hk_r : (r : ℝ) + (1 / (d : ℝ) + δ) ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans
      (by exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hk)
  have hk_C : C_fac ≤ (k : ℝ) - 1 := by
    have hnat : ⌈C_fac⌉₊ + 2 ≤ k := ((le_max_right _ _).trans (le_max_right _ _)).trans hk
    have hceil := Nat.le_ceil C_fac
    have hcast : ((⌈C_fac⌉₊ : ℕ) : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hnat
    linarith
  have h2k_le : 2 * (k : ℝ) ≤ δ * (d : ℝ) * (M : ℝ) := by
    have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
    have h2_le : 2 ≤ δ * (d : ℝ) * (((k : ℝ) - 1) / (d.factorial : ℝ)) := by
      have hmul := (div_le_iff₀ (by positivity : 0 < δ * (d : ℝ))).mp hk_C
      rw [← mul_div_assoc, le_div_iff₀ hfac_pos]
      linarith
    calc 2 * (k : ℝ)
        ≤ (δ * (d : ℝ) * (((k : ℝ) - 1) / (d.factorial : ℝ))) * (k : ℝ) := by gcongr
      _ = δ * (d : ℝ) * (((k : ℝ) * ((k : ℝ) - 1)) / (d.factorial : ℝ)) := by ring
      _ ≤ δ * (d : ℝ) * (M : ℝ) := mul_le_mul_of_nonneg_left hM_real (by positivity)
  have h1d_id : (1 / (d : ℝ) + δ) * ((d : ℝ) * (M : ℝ)) = (M : ℝ) + δ * (d : ℝ) * (M : ℝ) := by
    field_simp
  have hexp : (1 / (d : ℝ) + δ) * ((d : ℝ) * (M : ℝ) + (r : ℝ) * (k : ℝ) - 1) =
      (M : ℝ) + δ * (d : ℝ) * (M : ℝ) + (1 / (d : ℝ) + δ) * (r : ℝ) * (k : ℝ) -
        (1 / (d : ℝ) + δ) := by
    calc (1 / (d : ℝ) + δ) * ((d : ℝ) * (M : ℝ) + (r : ℝ) * (k : ℝ) - 1)
        = (1 / (d : ℝ) + δ) * ((d : ℝ) * (M : ℝ)) +
            (1 / (d : ℝ) + δ) * (r : ℝ) * (k : ℝ) - (1 / (d : ℝ) + δ) := by ring
      _ = (M : ℝ) + δ * (d : ℝ) * (M : ℝ) + (1 / (d : ℝ) + δ) * (r : ℝ) * (k : ℝ) -
            (1 / (d : ℝ) + δ) := by rw [h1d_id]
  rw [hexp]
  have hrk_nn : 0 ≤ (1 / (d : ℝ) + δ) * (r : ℝ) * (k : ℝ) := by positivity
  linarith

end CleanAndAssemble

end Papers.arxiv_2401_11296
