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

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2401_11296.BipartiteDefs

import PaperLib.Combinatorics.ExtremalGraphTheory.ZarankiewiczBound
import Mathlib.Tactic.Positivity
import Papers.arxiv_2401_11296.Deletion
import Papers.arxiv_2401_11296.HedgehogProposition
import Papers.arxiv_2401_11296.HedgehogPropositionHelpers
import Papers.arxiv_2401_11296.MainTheoremHelpers
import Papers.arxiv_2401_11296.Reduction

/-!
# Main Theorem: Bipartite Induced Turán Dichotomy and Exponent Bounds

This module formalizes Theorem 1 of *"Induced Turán problem in bipartite
graphs"* by Maria Axenovich and Jakob Zimmermann (`arXiv:2401.11296`, Section 1, lines 115--121;
proof in Section 3, lines 406--491):

1. **Dichotomy (`exists_isContained_completeBipartite_or_induced_augmentedHedgehog`)**: for fixed
   integers `k, r, d, t ≥ 0` with `r + 2 ≤ d ≤ k` and every `ε > 0`, there exists `n₀ : ℕ` such
   that every bipartite graph `G ≤ completeBipartiteGraph A B` with `|A| = |B| = n > n₀` and
   `#G.edgeFinset ≥ ε * n ^ (2 - 1 / d)` contains either a copy of `K_{t, t}` or an induced copy
   of the augmented hedgehog `W(k, d, r)` with body in `A`.
2. **Little-o upper bound (`bipartiteInducedExtremalNumber_augmentedHedgehogGraph_isLittleO`)**:
   `ex(K_{n, n}, {K_{t, t}, W(k, d, r)-ind}) = o(n ^ (2 - 1 / d))` as `n → ∞`.
3. **Omega lower bound (`exists_bipartiteInducedExtremalNumber_augmentedHedgehogGraph_ge`,
   `isBigO_bipartiteInducedExtremalNumber_augmentedHedgehogGraph`)**: for every `δ > 0`,
   `t ≥ 2 * d - 1`, and sufficiently large `k`,
   `ex(K_{n, n}, {K_{t, t}, W(k, d, r)-ind}) = Ω(n ^ (2 - 1 / d - δ))`.

## Main declarations

* `exists_isContained_completeBipartite_or_induced_augmentedHedgehog`
* `bipartiteInducedExtremalNumber_augmentedHedgehogGraph_isLittleO`
* `exists_bipartiteInducedExtremalNumber_augmentedHedgehogGraph_ge`
* `isBigO_bipartiteInducedExtremalNumber_augmentedHedgehogGraph`

## Source correspondence

Corresponds to `arXiv:2401.11296`, Section 1 (, lines 115--121) and Section 3
(, lines 406--491).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset SimpleGraph
open scoped Asymptotics

namespace Papers.arxiv_2401_11296

/-! ### 1. Dichotomy and `o(n ^ (2 - 1 / d))` upper bound -/

section UpperBound

/-- **Theorem 1 (Part 1, Dichotomy)**: for integers `k, r, d, t : ℕ` with `r + 2 ≤ d ≤ k` and any
real `ε > 0`, there exists `n₀ : ℕ` such that for every `n > n₀` and every bipartite graph
`G ≤ completeBipartiteGraph A B` with `Fintype.card A = n`, `Fintype.card B = n`, and
`ε * n ^ (2 - 1 / d) ≤ #G.edgeFinset`, `G` contains either a subgraph copy of `K_{t, t}` or an
induced copy of `W(k, d, r)` with body in `A`. -/
theorem exists_isContained_completeBipartite_or_induced_augmentedHedgehog
    {k r d t : ℕ} (hrd : r + 2 ≤ d) (hdk : d ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ {A B : Type*} [Fintype A] [Fintype B] {n : ℕ},
      n₀ < n → Fintype.card A = n → Fintype.card B = n →
      ∀ (G : SimpleGraph (A ⊕ B)) [DecidableRel G.Adj],
        G ≤ completeBipartiteGraph A B →
        ε * (n : ℝ) ^ (2 - 1 / (d : ℝ)) ≤ (#G.edgeFinset : ℝ) →
        (completeBipartiteGraph (Fin t) (Fin t)) ⊑ G ∨
          HasInducedCopyWithBodyInLeft G (augmentedHedgehogGraph k d r) := by
  rcases eq_or_ne t 0 with rfl | ht0
  · exact ⟨0, fun _ _ _ _ _ _ _ ↦ Or.inl IsContained.of_isEmpty⟩
  rcases eq_or_ne t 1 with rfl | ht1
  · refine ⟨1, fun {A B} _ _ {n} hn _ _ G _ hG hE ↦ ?_⟩
    by_cases hfree : (completeBipartiteGraph (Fin 1) (Fin 1)).Free G
    · have he0 := card_edgeFinset_eq_zero_of_free_one_one hG hfree
      rw [he0, Nat.cast_zero] at hE
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hpos : 0 < ε * (n : ℝ) ^ (2 - 1 / (d : ℝ)) := by positivity
      linarith
    · push Not at hfree
      exact Or.inl hfree
  have ht2 : 2 ≤ t := by omega
  have hd2 : 2 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  let ε_red : ℝ := 1 - 1 / (d : ℝ)
  have hε_red0 : 0 < ε_red := by
    dsimp [ε_red]
    have h1d : 1 / (d : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num)
      (Nat.cast_le.mpr hd2)
    linarith
  have hε_red1 : ε_red < 1 := by
    dsimp [ε_red]; linarith [show (0 : ℝ) < 1 / (d : ℝ) by positivity]
  obtain ⟨K, hK, hred⟩ :=
    exists_bipartiteSubgraph_ratioAlmostRegular_of_card_edgeFinset_ge hε_red0 hε_red1
  obtain ⟨N_red, hN_red⟩ := hred (by positivity : 0 < ε / 4)
  let c₁ : ℝ := 2 * (ε / 4) / 5
  have hc₁ : 0 < c₁ := by positivity
  let η : ℝ := c₁ / (8 * K)
  have hη : 0 < η := by positivity
  let s : ℕ := d - r - 1
  have hs1 : 1 ≤ s := by dsimp [s]; omega
  obtain ⟨ξ, κ, n₀_prop, hξ, hκ, hn₀_prop, hprop⟩ :=
    exists_hedgehog_sideRespectingInducedCopy_of_bipartite_dense hd2 hdk (by omega : 1 ≤ t) hs1 hη
  obtain ⟨m₀, _, hclean⟩ := exists_good_bipartite_for_prop hrd ht2 hK hc₁ hξ hκ n₀_prop
  let β_red : ℝ := (ε_red / 2) * ((1 - ε_red) / (1 + ε_red))
  have hβ_pos : 0 < β_red := by
    have : 0 < 1 - ε_red := by linarith
    have : 0 < 1 + ε_red := by linarith
    dsimp [β_red]; positivity
  obtain ⟨n₁, _, hn₁⟩ := exists_rpow_ge_mul_const hβ_pos zero_lt_one ((K + 1) * (m₀ : ℝ))
  refine ⟨max N_red n₁, fun {A B} _ _ {n} hn hA hB G _ hG hE ↦ ?_⟩
  by_cases hcopyK : (completeBipartiteGraph (Fin t) (Fin t)) ⊑ G
  · exact Or.inl hcopyK
  · right
    have hfree : (completeBipartiteGraph (Fin t) (Fin t)).Free G := hcopyK
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1_eps : 1 + ε_red = 2 - 1 / (d : ℝ) := by dsimp [ε_red]; ring
    have hsum_card : N_red ≤ Fintype.card A + Fintype.card B := by
      have : N_red < n := (le_max_left N_red n₁).trans_lt hn
      omega
    have hsum_edges : (ε / 4) * ((Fintype.card A + Fintype.card B : ℕ) : ℝ) ^ (1 + ε_red) ≤
        (#G.edgeFinset : ℝ) := by
      rw [hA, hB, Nat.cast_add, h1_eps, ← two_mul,
        Real.mul_rpow (by norm_num) hn_pos.le]
      have h2pow : (2 : ℝ) ^ (2 - 1 / (d : ℝ)) ≤ 4 := by
        have hle2 : 2 - 1 / (d : ℝ) ≤ 2 := by
          linarith [show (0 : ℝ) < 1 / (d : ℝ) by positivity]
        calc (2 : ℝ) ^ (2 - 1 / (d : ℝ)) ≤ (2 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hle2
          _ = 4 := by norm_num
      have hnonneg : 0 ≤ (n : ℝ) ^ (2 - 1 / (d : ℝ)) := by positivity
      calc (ε / 4) * ((2 : ℝ) ^ (2 - 1 / (d : ℝ)) * (n : ℝ) ^ (2 - 1 / (d : ℝ)))
          ≤ (ε / 4) * (4 * (n : ℝ) ^ (2 - 1 / (d : ℝ))) := by gcongr
        _ = ε * (n : ℝ) ^ (2 - 1 / (d : ℝ)) := by ring
        _ ≤ (#G.edgeFinset : ℝ) := hE
    obtain ⟨A', B', hA'_ne, hB'_ne, hcard_lb, hedge_lb, hAR⟩ :=
      hN_red G hG hsum_card hsum_edges
    let G' : SimpleGraph (A' ⊕ B') := bipartiteSubgraph G A' B'
    have hG' : G' ≤ completeBipartiteGraph A' B' :=
      bipartiteSubgraph_le_completeBipartiteGraph G A' B'
    have hG'_free : (completeBipartiteGraph (Fin t) (Fin t)).Free G' := fun hcopy ↦
      hfree (hcopy.trans (bipartiteSubgraphEmbedding hG).isContained)
    have hB'_pos : (0 : ℝ) < (#B' : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hB'_ne)
    have hA'_pos : (0 : ℝ) < (#A' : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hA'_ne)
    have hAK : (Fintype.card A' : ℝ) ≤ K * (Fintype.card B' : ℝ) := by
      have hsum_inl : #A' * G'.minDegree ≤ #G'.edgeFinset := by
        rw [← _root_.SimpleGraph.sum_degree_inl_eq_card_edgeFinset hG']
        exact (Finset.sum_le_sum fun a _ ↦ G'.minDegree_le_degree (Sum.inl a)).trans_eq'
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul])
      have hsum_inr : #G'.edgeFinset ≤ #B' * G'.maxDegree := by
        rw [← _root_.SimpleGraph.sum_degree_inr_eq_card_edgeFinset hG']
        exact (Finset.sum_le_sum fun b _ ↦ G'.degree_le_maxDegree (Sum.inr b)).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul])
      have hmin_pos : (0 : ℝ) < (G'.minDegree : ℝ) := Nat.cast_pos.mpr hAR.1
      have hmul : (#A' : ℝ) * (G'.minDegree : ℝ) ≤ (K * (#B' : ℝ)) * (G'.minDegree : ℝ) := by
        have h1 : (#A' : ℝ) * (G'.minDegree : ℝ) ≤ (#G'.edgeFinset : ℝ) := by
          exact_mod_cast hsum_inl
        have h2 : (#G'.edgeFinset : ℝ) ≤ (#B' : ℝ) * (G'.maxDegree : ℝ) := by
          exact_mod_cast hsum_inr
        have h3 : (#B' : ℝ) * (G'.maxDegree : ℝ) ≤ (#B' : ℝ) * (K * (G'.minDegree : ℝ)) :=
          mul_le_mul_of_nonneg_left hAR.2 hB'_pos.le
        linarith
      simpa [Fintype.card_coe] using le_of_mul_le_mul_right hmul hmin_pos
    have hm₀_B' : m₀ ≤ Fintype.card B' := by
      have h2n_ge : n₁ ≤ 2 * n := by
        have : n₁ < n := (le_max_right N_red n₁).trans_lt hn; omega
      have hthresh : (K + 1) * (m₀ : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ β_red := by
        simpa using hn₁ (2 * n) h2n_ge
      have hsum_le : ((#A' + #B' : ℕ) : ℝ) ≤ (K + 1) * (Fintype.card B' : ℝ) := by
        have hA'_coe : (Fintype.card A' : ℝ) = (#A' : ℝ) := by exact_mod_cast Fintype.card_coe A'
        have hB'_coe : (Fintype.card B' : ℝ) = (#B' : ℝ) := by exact_mod_cast Fintype.card_coe B'
        push_cast; linarith
      have hA_B_eq : Fintype.card A + Fintype.card B = 2 * n := by omega
      rw [hA_B_eq] at hcard_lb
      have hK1_pos : 0 < K + 1 := by linarith
      have hm₀_R : (m₀ : ℝ) ≤ (Fintype.card B' : ℝ) :=
        le_of_mul_le_mul_left (hthresh.trans (hcard_lb.trans hsum_le)) hK1_pos
      exact_mod_cast hm₀_R
    have hE_B' : c₁ * (Fintype.card B' : ℝ) ^ (2 - 1 / (d : ℝ)) ≤ (#G'.edgeFinset : ℝ) := by
      have hB'_le : (Fintype.card B' : ℝ) ≤ ((#A' + #B' : ℕ) : ℝ) := by
        have hB'_coe : (Fintype.card B' : ℝ) = (#B' : ℝ) := by exact_mod_cast Fintype.card_coe B'
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) #A']
      have hpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hB'_le (by linarith [h1_eps] :
        (0 : ℝ) ≤ 2 - 1 / (d : ℝ))
      rw [h1_eps] at hedge_lb
      exact (mul_le_mul_of_nonneg_left hpow hc₁.le).trans hedge_lb
    obtain ⟨X, A₀, B_good, hdisj, hXc, hadjX, hBg_min, ha_ub, he_lb, hdeg_ub⟩ :=
      hclean G' hG' hG'_free hAR hm₀_B' hAK hE_B'
    let G_sub := bipartiteSubgraph G' A₀ B_good
    have hG_sub : G_sub ≤ completeBipartiteGraph A₀ B_good :=
      bipartiteSubgraph_le_completeBipartiteGraph G' A₀ B_good
    have hG_sub_free : (completeBipartiteGraph (Fin t) (Fin t)).Free G_sub := fun hcopy ↦
      hG'_free (hcopy.trans (bipartiteSubgraphEmbedding hG').isContained)
    have hH_copy : HasSideRespectingInducedCopy G_sub (hedgehogGraph k d s) :=
      hprop G_sub hG_sub hG_sub_free (by simpa using hBg_min) (by simpa using ha_ub)
        (by simpa [η] using he_lb) (fun b ↦ by simpa using hdeg_ub b)
    have hW_copy : HasSideRespectingInducedCopy G' (augmentedHedgehogGraph k d r) :=
      hasSideRespectingInducedCopy_augmentedHedgehogGraph_of_split hdisj hXc hadjX hH_copy
    exact (hW_copy.hasInducedCopyWithBodyInLeft hG'
      (augmentedHedgehogGraph_le_completeBipartiteGraph k d r)).of_bipartiteSubgraph hG

/-- **Theorem 1 (Part 2, Asymptotic upper bound)**: for integers `k, r, d, t : ℕ` with
`r + 2 ≤ d ≤ k`, `ex(K_{n, n}, {K_{t, t}, W(k, d, r)-ind}) = o(n ^ (2 - 1 / d))` as `n → ∞`. -/
theorem bipartiteInducedExtremalNumber_augmentedHedgehogGraph_isLittleO
    {k r d t : ℕ} (hrd : r + 2 ≤ d) (hdk : d ≤ k) :
    (fun n : ℕ ↦ (bipartiteInducedExtremalNumber n n
      (completeBipartiteGraph (Fin t) (Fin t)) (augmentedHedgehogGraph k d r) : ℝ))
    =o[atTop]
    (fun n : ℕ ↦ (n : ℝ) ^ (2 - 1 / (d : ℝ))) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  rcases eq_or_ne t 0 with rfl | ht0
  · refine Filter.Eventually.of_forall fun n ↦ ?_
    rw [bipartiteInducedExtremalNumber_eq_zero_of_isEmpty_left, Nat.cast_zero, Real.norm_eq_abs,
      abs_zero, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    positivity
  have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
  obtain ⟨n₀, hn₀⟩ :=
    exists_isContained_completeBipartite_or_induced_augmentedHedgehog (t := t) hrd hdk hc
  refine Filter.eventually_atTop.mpr ⟨n₀ + 1, fun n hn ↦ ?_⟩
  have hK_ne : completeBipartiteGraph (Fin t) (Fin t) ≠ ⊥ := by
    intro hbot
    have hadj : (completeBipartiteGraph (Fin t) (Fin t)).Adj
        (Sum.inl ⟨0, ht1⟩) (Sum.inr ⟨0, ht1⟩) := by simp
    rw [hbot] at hadj
    exact (bot_adj _ _).mp hadj
  have hW_ne : augmentedHedgehogGraph k d r ≠ ⊥ := augmentedHedgehogGraph_ne_bot hrd hdk
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  rw [bipartiteInducedExtremalNumber_def]
  obtain ⟨G, _, hG_le, hG_free, hG_not_ind, hG_card⟩ :=
    exists_isExtremal_hostInducedExtremalNumber
      (G₀ := completeBipartiteGraph (Fin n) (Fin n)) hK_ne hW_ne
  rw [← hG_card]
  by_contra hgt; push Not at hgt
  rcases hn₀ (by omega) (Fintype.card_fin n) (Fintype.card_fin n) G hG_le hgt.le with
    hK_sub | hW_ind
  · exact hG_free hK_sub
  · exact hG_not_ind hW_ind.isIndContained

end UpperBound

/-! ### 2. `Ω(n ^ (2 - 1 / d - δ))` lower bound -/

section LowerBound

/-- **Theorem 1 (Part 3, Explicit lower bound)**: for `r + 2 ≤ d`, `0 < δ`, and `2 * d - 1 ≤ t`,
there exists `k₀ ≥ d` such that every `k ≥ k₀` admits constants `c > 0` and `n₀ : ℕ` with
`c * n ^ (2 - 1 / d - δ) ≤ ex(K_{n, n}, {K_{t, t}, W(k, d, r)-ind})` for all `n > n₀`. -/
theorem exists_bipartiteInducedExtremalNumber_augmentedHedgehogGraph_ge
    {r d t : ℕ} (hrd : r + 2 ≤ d) (ht : 2 * d - 1 ≤ t) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k₀ : ℕ, d ≤ k₀ ∧ ∀ k ≥ k₀,
      ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧
        ∀ n : ℕ, n₀ < n →
          c * (n : ℝ) ^ (2 - 1 / (d : ℝ) - δ) ≤
            (bipartiteInducedExtremalNumber n n
              (completeBipartiteGraph (Fin t) (Fin t)) (augmentedHedgehogGraph k d r) : ℝ) := by
  have hd2 : 2 ≤ d := by omega
  have ht2 : 2 ≤ t := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_le : 2 / ((t : ℝ) + 1) ≤ 1 / (d : ℝ) + δ := by
    have ht_ge : 2 * (d : ℝ) ≤ (t : ℝ) + 1 := by
      have : (2 * d - 1 : ℕ) ≤ t := ht
      have hcast : ((2 * d - 1 : ℕ) : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr this
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hcast
      linarith
    have hdiv : 2 / ((t : ℝ) + 1) ≤ 2 / (2 * (d : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) ht_ge
    have h2d : 2 / (2 * (d : ℝ)) = 1 / (d : ℝ) := by field_simp
    linarith
  obtain ⟨k₀, hk₀, hW_le⟩ := deletionGamma_augmentedHedgehogGraph_le hrd hδ
  refine ⟨k₀, hk₀, fun k hk ↦ ?_⟩
  obtain ⟨c, n₀, hc, hdel⟩ :=
    exists_bipartiteInducedExtremalNumber_ge_augmentedHedgehogGraph (k := k) hrd (hk₀.trans hk) ht2
  refine ⟨c, n₀, hc, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hmax_le : max (2 / ((t : ℝ) + 1)) (deletionGamma (augmentedHedgehogGraph k d r)) ≤
      1 / (d : ℝ) + δ := max_le hK_le (hW_le k hk)
  have hexp_le : 2 - 1 / (d : ℝ) - δ ≤
      2 - max (2 / ((t : ℝ) + 1)) (deletionGamma (augmentedHedgehogGraph k d r)) := by linarith
  have hpow := Real.rpow_le_rpow_of_exponent_le hn1 hexp_le
  exact (mul_le_mul_of_nonneg_left hpow hc.le).trans (hdel n hn)

/-- **Theorem 1 (Part 3, Asymptotic `Ω` form)**: for `r + 2 ≤ d`, `0 < δ`, and `2 * d - 1 ≤ t`,
there exists `k₀ ≥ d` such that for all `k ≥ k₀`,
`n ^ (2 - 1 / d - δ) =O[atTop] ex(K_{n, n}, {K_{t, t}, W(k, d, r)-ind})`. -/
theorem isBigO_bipartiteInducedExtremalNumber_augmentedHedgehogGraph
    {r d t : ℕ} (hrd : r + 2 ≤ d) (ht : 2 * d - 1 ≤ t) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k₀ : ℕ, d ≤ k₀ ∧ ∀ k ≥ k₀,
      (fun n : ℕ ↦ (n : ℝ) ^ (2 - 1 / (d : ℝ) - δ))
      =O[atTop]
      (fun n : ℕ ↦ (bipartiteInducedExtremalNumber n n
        (completeBipartiteGraph (Fin t) (Fin t)) (augmentedHedgehogGraph k d r) : ℝ)) := by
  obtain ⟨k₀, hk₀, hmain⟩ :=
    exists_bipartiteInducedExtremalNumber_augmentedHedgehogGraph_ge hrd ht hδ
  refine ⟨k₀, hk₀, fun k hk ↦ ?_⟩
  obtain ⟨c, n₀, hc, hbound⟩ := hmain k hk
  refine Asymptotics.IsBigO.of_bound c⁻¹ ?_
  refine Filter.eventually_atTop.mpr ⟨n₀ + 1, fun n hn ↦ ?_⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg _), inv_mul_eq_div, le_div_iff₀' hc]
  exact hbound n hn

end LowerBound

end Papers.arxiv_2401_11296
