module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sahar Diskin and Michael Krivelevich, "Components, large and small, are as they should be II:
supercritical percolation on regular graphs of constant degree", arXiv:2408.04599,
https://arxiv.org/abs/2408.04599 (IMRN, 2025, https://doi.org/10.1093/imrn/rnaf167). Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2408_04599/README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2408_04599.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2408_04599.BFS
import Papers.arxiv_2408_04599.BallGrowth

/-!
# Intermediate Component-Size Gap and Well-Spreadness of Large Components

This module formalizes Lemmas `\label{l: gap statement}` and
`\label{l: large components are well spread}` of Diskin--Krivelevich
(`arXiv:2408.04599`):

1. **Cluster-size point bound and intermediate-component gap**:
   - `Papers.arxiv_2408_04599.bondMeasure_bondClusterCard_eq_le`: exponential upper bound
     `exp (-((lam₁ - 1)^2 * k / (4 * lam)))` on the probability that `bondClusterCard G ω v = k`
     for `1 ≤ k ≤ (log |V|)^C`, proved via modified FIFO BFS exploration (`BFS.lean`), local edge
     sparsity `(P2)`, and lower-tail Bernoulli Chernoff concentration (`Defs.lean`).
   - `Papers.arxiv_2408_04599.bondMeasure_exists_intermediate_cluster_le`: union bound over all
     vertices and intermediate sizes `k ∈ [5 * lam * log |V| / (lam₁ - 1)^2, (log |V|)^C]`.
   - `Papers.arxiv_2408_04599.tendsto_card_mul_log_rpow_mul_exp_neg`: asymptotic vanishing of
     `n * (log n)^C * exp (-(5 / 4 * log n))` as `n → ∞`.
   - `Papers.arxiv_2408_04599.no_intermediate_components_whp`: asymptotic high-probability form
     of Lemma `\label{l: gap statement}` part 2 (`1 - ε ≤ ℙ(∀ v, |C(v)| ∉ [thresh, (log n)^C])`).
   - `Papers.arxiv_2408_04599.sum_bondMeasure_clusterCard_Icc_le`: geometric series upper
     bound on the expected number of vertices in clusters of size `[k₀, (log |V|)^C]`.
2. **Well-spreadness of large components**:
   - `Papers.arxiv_2408_04599.large_components_well_spread`: with probability at least `1 - ε`
     for all sufficiently large `d`-regular graphs satisfying `(P2)` (`C > 3`), every vertex lies
     within graph distance `⌊2 * log (log |V|)⌋` of `largeComponentVertices G ω thresh` for
     `thresh = 5 * lam * log |V| / (lam₁ - 1)^2`.

## Main declarations

- `Papers.arxiv_2408_04599.bondMeasure_bondClusterCard_eq_le`
- `Papers.arxiv_2408_04599.bondMeasure_exists_intermediate_cluster_le`
- `Papers.arxiv_2408_04599.tendsto_card_mul_log_rpow_mul_exp_neg`
- `Papers.arxiv_2408_04599.no_intermediate_components_whp`
- `Papers.arxiv_2408_04599.sum_bondMeasure_clusterCard_Icc_le`
- `Papers.arxiv_2408_04599.large_components_well_spread`

## Source correspondence

- `main.tex`, Lemma `\label{l: gap statement}` (lines 197–212):
  `bondMeasure_bondClusterCard_eq_le`, `bondMeasure_exists_intermediate_cluster_le`,
  `tendsto_card_mul_log_rpow_mul_exp_neg`, `no_intermediate_components_whp`,
  `sum_bondMeasure_clusterCard_Icc_le`.
- `main.tex`, Lemma `\label{l: large components are well spread}`
  (lines 216–233): `large_components_well_spread`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_04599

open Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped Topology

/-! ### 1. Component-Size Point Bound and Intermediate Gap -/

section ComponentSizeGap

private lemma chernoff_bfs_tail_le {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    {d : ℕ} (hd : 3 ≤ d) {lam₁ lam : ℝ} (hlam₁ : 1 < lam₁) (hlam_le : lam₁ ≤ lam)
    (hlam_hi : lam < (d : ℝ) - 1) (p : unitInterval)
    (hp_lo : lam₁ / ((d : ℝ) - 1) ≤ (p : ℝ)) (hp_hi : (p : ℝ) ≤ lam / ((d : ℝ) - 1))
    {c C : ℝ} (hc0 : 0 < c) (hc_le : c ≤ min (1 / 9) ((lam₁ - 1) / 8))
    (hreg : G.IsRegularOfDegree d) (hsp : HasLocalEdgeSparsity G c C)
    (U : Finset V) {s : ℕ} (hU_pos : 1 ≤ U.card) (hUs : U.card ≤ s)
    (hs_log : (s : ℝ) ≤ (Real.log (Fintype.card V)) ^ C) :
    (G.bondMeasure p).real {ω | (⋃ u ∈ U, G.bondCluster ω u).ncard = s} ≤
      Real.exp (-((lam₁ - 1) ^ 2 * (s : ℝ) / (4 * lam))) := by
  classical
  have hc9 : c ≤ 1 / 9 := hc_le.trans (min_le_left _ _)
  have hclam : c ≤ (lam₁ - 1) / 8 := hc_le.trans (min_le_right _ _)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one
    (hU_pos.trans hUs))
  have hd_ge3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hlam_pos : 0 < lam := by linarith
  have hslope_pos : 0 < (d : ℝ) - 2 - 2 * c := by linarith
  let M : ℕ := ⌈((d : ℝ) - 2 - 2 * c) * (s : ℝ)⌉₊
  have hcut : ∀ S : Finset V, S.card = s →
      M ≤ (G.edgeFinset.filter fun e ↦ (∃ x ∈ e, x ∈ S) ∧ (∃ y ∈ e, y ∉ S)).card := by
    intro S hS
    rw [← cutEdgeCount_def]
    refine Nat.ceil_le.mpr ?_
    have hS_log : (S.card : ℝ) ≤ (Real.log (Fintype.card V)) ^ C := by
      simpa [hS] using hs_log
    simpa [hS] using cutEdgeCount_ge_of_hasLocalEdgeSparsity hreg hsp hS_log
  refine (measureReal_union_bondCluster_card_eq_le_prefix_ite G p U hcut).trans ?_
  split_ifs with hN
  · set N : ℕ := M + (s - U.card)
    have hM_ge : ((d : ℝ) - 2 - 2 * c) * (s : ℝ) ≤ (M : ℝ) := Nat.le_ceil _
    have hM_lt : (M : ℝ) < ((d : ℝ) - 2 - 2 * c) * (s : ℝ) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg hslope_pos.le hs_pos.le)
    have hN_cast : (N : ℝ) = (M : ℝ) + ((s : ℝ) - (U.card : ℝ)) := by
      dsimp only [N]
      rw [Nat.cast_add, Nat.cast_sub hUs]
    have hN_lo : ((d : ℝ) - 1 - 2 * c) * (s : ℝ) - (U.card : ℝ) ≤ (N : ℝ) := by
      rw [hN_cast]; linarith only [hM_ge]
    have hU_ge1 : (1 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hU_pos
    have hN_hi : (N : ℝ) ≤ ((d : ℝ) - 1) * (s : ℝ) := by
      rw [hN_cast]
      have hc_mul : 0 ≤ 2 * c * (s : ℝ) := by positivity
      linarith only [hM_lt, hU_ge1, hc_mul]
    have hp_pos : 0 < (p : ℝ) :=
      lt_of_lt_of_le (div_pos (by linarith only [hlam₁]) hd1_pos) hp_lo
    have hN_pos : 0 < (N : ℝ) := by
      have hUs_real : (U.card : ℝ) ≤ (s : ℝ) := by exact_mod_cast hUs
      have hsub_pos : 0 < ((d : ℝ) - 2 - 2 * c) * (s : ℝ) := mul_pos hslope_pos hs_pos
      linarith only [hN_lo, hUs_real, hsub_pos]
    have hμ_pos : 0 < (N : ℝ) * (p : ℝ) := mul_pos hN_pos hp_pos
    have hμ_hi : (N : ℝ) * (p : ℝ) ≤ lam * (s : ℝ) := by
      have hp_mul : ((d : ℝ) - 1) * (p : ℝ) ≤ lam := (le_div_iff₀' hd1_pos).mp hp_hi
      calc (N : ℝ) * (p : ℝ)
          ≤ (((d : ℝ) - 1) * (s : ℝ)) * (p : ℝ) := mul_le_mul_of_nonneg_right hN_hi hp_pos.le
        _ = (s : ℝ) * (((d : ℝ) - 1) * (p : ℝ)) := by ring
        _ ≤ (s : ℝ) * lam := mul_le_mul_of_nonneg_left hp_mul hs_pos.le
        _ = lam * (s : ℝ) := by ring
    have hgap : (3 / 4) * (lam₁ - 1) * (s : ℝ) ≤
        (N : ℝ) * (p : ℝ) - ((s - U.card : ℕ) : ℝ) := by
      rw [Nat.cast_sub hUs]
      have hp_mul1 : lam₁ ≤ ((d : ℝ) - 1) * (p : ℝ) := (div_le_iff₀' hd1_pos).mp hp_lo
      have hp_le1 : (p : ℝ) ≤ 1 := hp_hi.trans ((div_le_one hd1_pos).mpr hlam_hi.le)
      have h2cp : 2 * c * (p : ℝ) ≤ (lam₁ - 1) / 4 := by
        have h1 : 2 * c * (p : ℝ) ≤ 2 * c * 1 := mul_le_mul_of_nonneg_left hp_le1 (by positivity)
        linarith only [h1, hclam]
      have hUp : (U.card : ℝ) * (p : ℝ) ≤ (U.card : ℝ) :=
        mul_le_of_le_one_right (Nat.cast_nonneg _) hp_le1
      have hNp_lo : (((d : ℝ) - 1 - 2 * c) * (s : ℝ) - (U.card : ℝ)) * (p : ℝ) ≤
          (N : ℝ) * (p : ℝ) := mul_le_mul_of_nonneg_right hN_lo hp_pos.le
      have hmul_s : ((3 / 4) * (lam₁ - 1) + 1) * (s : ℝ) ≤
          (((d : ℝ) - 1) * (p : ℝ) - 2 * c * (p : ℝ)) * (s : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hp_mul1, h2cp]) hs_pos.le
      linarith only [hNp_lo, hmul_s, hUp]
    have hset : {X : Fin N → Bool | (Finset.univ.filter fun i ↦ X i = true).card ≤ s - U.card} =
        {X : Fin N → Bool | ((Finset.univ.filter fun i ↦ X i = true).card : ℝ) ≤
          ((s - U.card : ℕ) : ℝ)} := by
      ext X; simp only [Set.mem_ofPred_eq, Nat.cast_le]
    rw [hset]
    have hcher := chernoff_bernoulliHom_fin_le_exp N p ((s - U.card : ℕ) : ℝ) hμ_pos
      (by linarith only [hgap, show 0 ≤ (3 / 4) * (lam₁ - 1) * (s : ℝ) by positivity])
    refine hcher.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
    have hsq : ((3 / 4) * (lam₁ - 1) * (s : ℝ)) ^ 2 ≤
        ((N : ℝ) * (p : ℝ) - ((s - U.card : ℕ) : ℝ)) ^ 2 := by
      have h0 : 0 ≤ (3 / 4) * (lam₁ - 1) * (s : ℝ) := by positivity
      exact pow_le_pow_left₀ h0 hgap 2
    have hden : 0 < 2 * (N : ℝ) * (p : ℝ) := by linarith only [hμ_pos]
    have hden2 : 0 < 2 * (lam * (s : ℝ)) := by positivity
    calc (lam₁ - 1) ^ 2 * (s : ℝ) / (4 * lam)
        ≤ ((3 / 4) * (lam₁ - 1) * (s : ℝ)) ^ 2 / (2 * (lam * (s : ℝ))) := by
          have heq : ((3 / 4) * (lam₁ - 1) * (s : ℝ)) ^ 2 / (2 * (lam * (s : ℝ))) =
              (9 / 8) * ((lam₁ - 1) ^ 2 * (s : ℝ) / (4 * lam)) := by
            field_simp [hlam_pos.ne', hs_pos.ne']
            norm_num
          rw [heq]
          linarith only [show 0 ≤ (lam₁ - 1) ^ 2 * (s : ℝ) / (4 * lam) by positivity]
      _ ≤ ((3 / 4) * (lam₁ - 1) * (s : ℝ)) ^ 2 / (2 * (N : ℝ) * (p : ℝ)) :=
          div_le_div_of_nonneg_left (sq_nonneg _) hden (by linarith only [hμ_hi])
      _ ≤ ((N : ℝ) * (p : ℝ) - ((s - U.card : ℕ) : ℝ)) ^ 2 / (2 * (N : ℝ) * (p : ℝ)) :=
          div_le_div_of_nonneg_right hsq hden.le
  · exact Real.exp_nonneg _

/-- **Component-size point bound (`\label{l: gap statement}`, part 1)**:
for `3 ≤ d`, `1 < lam₁ ≤ lam < d - 1`, `lam₁ / (d - 1) ≤ p ≤ lam / (d - 1)`,
`0 < c ≤ min (1 / 9) ((lam₁ - 1) / 8)`, a `d`-regular graph `G` satisfying
`HasLocalEdgeSparsity G c C`, and `1 ≤ k ≤ (log |V|)^C`, the probability that the open bond cluster
of `v` has size `k` is at most `exp (-((lam₁ - 1)^2 * k / (4 * lam)))`. -/
theorem bondMeasure_bondClusterCard_eq_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] {d : ℕ} (hd : 3 ≤ d) {lam₁ lam : ℝ} (hlam₁ : 1 < lam₁)
    (hlam_le : lam₁ ≤ lam) (hlam_hi : lam < (d : ℝ) - 1) (p : unitInterval)
    (hp_lo : lam₁ / ((d : ℝ) - 1) ≤ (p : ℝ)) (hp_hi : (p : ℝ) ≤ lam / ((d : ℝ) - 1))
    {c C : ℝ} (hc0 : 0 < c) (hc_le : c ≤ min (1 / 9) ((lam₁ - 1) / 8))
    (hreg : G.IsRegularOfDegree d) (hsp : HasLocalEdgeSparsity G c C)
    (v : V) {k : ℕ} (hk1 : 1 ≤ k) (hk_log : (k : ℝ) ≤ (Real.log (Fintype.card V)) ^ C) :
    (G.bondMeasure p).real {ω | bondClusterCard G ω v = k} ≤
      Real.exp (-((lam₁ - 1) ^ 2 * (k : ℝ) / (4 * lam))) := by
  have hset : {ω : G.edgeSet → Bool | bondClusterCard G ω v = k} =
      {ω : G.edgeSet → Bool | (⋃ u ∈ ({v} : Finset V), G.bondCluster ω u).ncard = k} := by
    ext ω
    simp [bondClusterCard_eq_ncard]
  rw [hset]
  exact chernoff_bfs_tail_le G hd hlam₁ hlam_le hlam_hi p hp_lo hp_hi hc0 hc_le hreg hsp
    {v} (by simp) (by simpa using hk1) hk_log

/-- **Union bound over intermediate component sizes (`\label{l: gap statement}`, part 2)**:
the probability that there exists a vertex whose open bond cluster has size in
`[5 * lam * log |V| / (lam₁ - 1)^2, (log |V|)^C]` is at most
`|V| * (log |V|)^C * exp (-(5 / 4 * log |V|))`. -/
theorem bondMeasure_exists_intermediate_cluster_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] {d : ℕ} (hd : 3 ≤ d) {lam₁ lam : ℝ} (hlam₁ : 1 < lam₁)
    (hlam_le : lam₁ ≤ lam) (hlam_hi : lam < (d : ℝ) - 1) (p : unitInterval)
    (hp_lo : lam₁ / ((d : ℝ) - 1) ≤ (p : ℝ)) (hp_hi : (p : ℝ) ≤ lam / ((d : ℝ) - 1))
    {c C : ℝ} (hc0 : 0 < c) (hc_le : c ≤ min (1 / 9) ((lam₁ - 1) / 8))
    (hreg : G.IsRegularOfDegree d) (hsp : HasLocalEdgeSparsity G c C) :
    (G.bondMeasure p).real
        {ω | ∃ v : V,
          5 * lam * Real.log (Fintype.card V) / (lam₁ - 1) ^ 2 ≤ (bondClusterCard G ω v : ℝ) ∧
            (bondClusterCard G ω v : ℝ) ≤ (Real.log (Fintype.card V)) ^ C} ≤
      (Fintype.card V : ℝ) * (Real.log (Fintype.card V)) ^ C *
        Real.exp (-(5 / 4 * Real.log (Fintype.card V))) := by
  let nR : ℝ := (Fintype.card V : ℝ)
  let kLo : ℕ := max 1 ⌈5 * lam * Real.log nR / (lam₁ - 1) ^ 2⌉₊
  let kHi : ℕ := ⌊(Real.log nR) ^ C⌋₊
  let pairs : Finset (V × ℕ) := Finset.univ ×ˢ Finset.Icc kLo kHi
  have hsub :
      {ω : G.edgeSet → Bool | ∃ v : V,
        5 * lam * Real.log nR / (lam₁ - 1) ^ 2 ≤ (bondClusterCard G ω v : ℝ) ∧
          (bondClusterCard G ω v : ℝ) ≤ (Real.log nR) ^ C} ⊆
        ⋃ vk ∈ pairs, {ω : G.edgeSet → Bool | bondClusterCard G ω vk.1 = vk.2} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop] at hω ⊢
    obtain ⟨v, hlo, hhi⟩ := hω
    have hk_pos : 1 ≤ bondClusterCard G ω v := bondClusterCard_pos G ω v
    have hk_nonneg : 0 ≤ (Real.log nR) ^ C :=
      le_trans (Nat.cast_nonneg _) hhi
    refine ⟨(v, bondClusterCard G ω v), Finset.mem_product.mpr ⟨Finset.mem_univ v,
      Finset.mem_Icc.mpr ⟨max_le hk_pos (Nat.ceil_le.mpr hlo), Nat.le_floor hhi⟩⟩, rfl⟩
  have hterm : ∀ vk ∈ pairs,
      (G.bondMeasure p).real {ω | bondClusterCard G ω vk.1 = vk.2} ≤
        Real.exp (-(5 / 4 * Real.log nR)) := by
    intro vk hvk
    obtain ⟨_, hk_icc⟩ := Finset.mem_product.mp hvk
    obtain ⟨hk_ge_lo, hk_le_hi⟩ := Finset.mem_Icc.mp hk_icc
    have hk1 : 1 ≤ vk.2 := (le_max_left 1 _).trans hk_ge_lo
    have hk_pos : (0 : ℝ) < (vk.2 : ℝ) := by exact_mod_cast hk1
    have hhi_nonneg : 0 ≤ (Real.log nR) ^ C := by
      by_contra hneg
      push Not at hneg
      have hfl0 : kHi = 0 := Nat.floor_of_nonpos hneg.le
      omega
    have hk_log : (vk.2 : ℝ) ≤ (Real.log nR) ^ C :=
      (Nat.cast_le.mpr hk_le_hi).trans (Nat.floor_le hhi_nonneg)
    have hk_thresh : 5 * lam * Real.log nR / (lam₁ - 1) ^ 2 ≤ (vk.2 : ℝ) :=
      Nat.ceil_le.mp ((le_max_right 1 _).trans hk_ge_lo)
    refine (bondMeasure_bondClusterCard_eq_le G hd hlam₁ hlam_le hlam_hi p hp_lo hp_hi
      hc0 hc_le hreg hsp vk.1 hk1 hk_log).trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
    have hlam1_ne : lam₁ - 1 ≠ 0 := by linarith
    have hlam_pos : 0 < lam := by linarith
    have hmul : (lam₁ - 1) ^ 2 * (5 * lam * Real.log nR / (lam₁ - 1) ^ 2) / (4 * lam) ≤
        (lam₁ - 1) ^ 2 * (vk.2 : ℝ) / (4 * lam) := by gcongr
    have heq : (lam₁ - 1) ^ 2 * (5 * lam * Real.log nR / (lam₁ - 1) ^ 2) / (4 * lam) =
        5 / 4 * Real.log nR := by
      field_simp [hlam1_ne, hlam_pos.ne']
    linarith
  rcases (Finset.Icc kLo kHi).eq_empty_or_nonempty with hemp | hne
  · have hpairs_emp : pairs = ∅ := by simp [pairs, hemp]
    have hzero : (G.bondMeasure p).real
        {ω | ∃ v : V,
          5 * lam * Real.log nR / (lam₁ - 1) ^ 2 ≤ (bondClusterCard G ω v : ℝ) ∧
            (bondClusterCard G ω v : ℝ) ≤ (Real.log nR) ^ C} = 0 := by
      refine le_antisymm ?_ measureReal_nonneg
      calc (G.bondMeasure p).real _
          ≤ (G.bondMeasure p).real (⋃ vk ∈ pairs, {ω | bondClusterCard G ω vk.1 = vk.2}) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ vk ∈ pairs, (G.bondMeasure p).real {ω | bondClusterCard G ω vk.1 = vk.2} :=
          measureReal_biUnion_finset_le pairs _
      _ = 0 := by simp [hpairs_emp]
    rw [hzero]
    rcases Nat.eq_zero_or_pos (Fintype.card V) with hV0 | hVpos
    · simp [hV0]
    · have hlog_nn : 0 ≤ Real.log nR := Real.log_nonneg (Nat.one_le_cast.mpr hVpos)
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hlog_nn C))
        (Real.exp_nonneg _)
  · obtain ⟨k, hk⟩ := hne
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    have hkLo1 : 1 ≤ kLo := le_max_left 1 _
    have hhi_nonneg : 0 ≤ (Real.log nR) ^ C := by
      by_contra hneg
      push Not at hneg
      have hfl0 : kHi = 0 := Nat.floor_of_nonpos hneg.le
      omega
    have hcard_icc : ((Finset.Icc kLo kHi).card : ℝ) ≤ (Real.log nR) ^ C := by
      rw [Nat.card_Icc]
      have hle : kHi + 1 - kLo ≤ kHi := by omega
      exact (Nat.cast_le.mpr hle).trans (Nat.floor_le hhi_nonneg)
    calc (G.bondMeasure p).real
          {ω | ∃ v : V,
            5 * lam * Real.log nR / (lam₁ - 1) ^ 2 ≤ (bondClusterCard G ω v : ℝ) ∧
              (bondClusterCard G ω v : ℝ) ≤ (Real.log nR) ^ C}
        ≤ (G.bondMeasure p).real (⋃ vk ∈ pairs, {ω | bondClusterCard G ω vk.1 = vk.2}) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ vk ∈ pairs, (G.bondMeasure p).real {ω | bondClusterCard G ω vk.1 = vk.2} :=
          measureReal_biUnion_finset_le pairs _
      _ ≤ ∑ _vk ∈ pairs, Real.exp (-(5 / 4 * Real.log nR)) := Finset.sum_le_sum hterm
      _ = (Fintype.card V : ℝ) * ((Finset.Icc kLo kHi).card : ℝ) *
            Real.exp (-(5 / 4 * Real.log nR)) := by
          simp [pairs, Finset.card_product, nsmul_eq_mul, mul_assoc]
      _ ≤ (Fintype.card V : ℝ) * (Real.log nR) ^ C * Real.exp (-(5 / 4 * Real.log nR)) := by
          gcongr

/-- Asymptotic vanishing of `n * (log n)^C * exp (-(5 / 4 * log n))` as `n → ∞`. -/
theorem tendsto_card_mul_log_rpow_mul_exp_neg (C : ℝ) :
    Filter.Tendsto
      (fun n : ℕ ↦ (n : ℝ) * (Real.log n) ^ C * Real.exp (-(5 / 4 * Real.log n)))
      Filter.atTop (nhds 0) := by
  have hlim_real : Filter.Tendsto
      (fun x : ℝ ↦ (Real.log x) ^ C / x ^ ((1 : ℝ) / 4)) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_rpow_atTop C (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
  have hlim_nat : Filter.Tendsto
      (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ C / (n : ℝ) ^ ((1 : ℝ) / 4)) Filter.atTop (nhds 0) :=
    hlim_real.comp tendsto_natCast_atTop_atTop
  refine hlim_nat.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hexp : Real.exp (-(5 / 4 * Real.log (n : ℝ))) = (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
    rw [Real.rpow_def_of_pos hn_pos]
    congr 1
    ring
  rw [hexp, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
  calc (Real.log (n : ℝ)) ^ C * (n : ℝ) ^ (-((1 : ℝ) / 4))
      = ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(5 / 4 : ℝ))) * (Real.log (n : ℝ)) ^ C := by
        rw [← Real.rpow_add hn_pos]
        norm_num
        ring
    _ = (n : ℝ) * (Real.log (n : ℝ)) ^ C * (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
        rw [Real.rpow_one]
        ring

/-- **High-probability absence of intermediate-sized components (`\label{l: gap statement}`,
part 2)**: for any `ε > 0`, on all sufficiently large `d`-regular graphs satisfying
`HasLocalEdgeSparsity G c C`, with `G.bondMeasure p`-probability at least `1 - ε` no vertex lies
in an open bond cluster of size in `[5 * lam * log |V| / (lam₁ - 1)^2, (log |V|)^C]`. -/
theorem no_intermediate_components_whp {d : ℕ} (hd : 3 ≤ d) {lam₁ lam : ℝ}
    (hlam₁ : 1 < lam₁) (hlam_le : lam₁ ≤ lam) (hlam_hi : lam < (d : ℝ) - 1)
    (p : unitInterval) (hp_lo : lam₁ / ((d : ℝ) - 1) ≤ (p : ℝ))
    (hp_hi : (p : ℝ) ≤ lam / ((d : ℝ) - 1)) {c C : ℝ} (hc0 : 0 < c)
    (hc_le : c ≤ min (1 / 9) ((lam₁ - 1) / 8)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite],
      N₀ ≤ Fintype.card V → G.IsRegularOfDegree d → HasLocalEdgeSparsity G c C →
      1 - ε ≤ (G.bondMeasure p).real
        {ω | ∀ v : V,
          ¬ (5 * lam * Real.log (Fintype.card V) / (lam₁ - 1) ^ 2 ≤
              (bondClusterCard G ω v : ℝ) ∧
            (bondClusterCard G ω v : ℝ) ≤ (Real.log (Fintype.card V)) ^ C)} := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_card_mul_log_rpow_mul_exp_neg C).eventually (Iic_mem_nhds hε))
  refine ⟨N₀, fun {V} _ G _ hn hreg hsp ↦ ?_⟩
  let Good : Set (G.edgeSet → Bool) :=
    {ω | ∀ v : V,
      ¬ (5 * lam * Real.log (Fintype.card V) / (lam₁ - 1) ^ 2 ≤ (bondClusterCard G ω v : ℝ) ∧
        (bondClusterCard G ω v : ℝ) ≤ (Real.log (Fintype.card V)) ^ C)}
  have hcompl : Goodᶜ =
      {ω | ∃ v : V,
        5 * lam * Real.log (Fintype.card V) / (lam₁ - 1) ^ 2 ≤ (bondClusterCard G ω v : ℝ) ∧
          (bondClusterCard G ω v : ℝ) ≤ (Real.log (Fintype.card V)) ^ C} := by
    ext ω
    simp [Good]
  have hbad_le : (G.bondMeasure p).real Goodᶜ ≤ ε := by
    rw [hcompl]
    exact (bondMeasure_exists_intermediate_cluster_le G hd hlam₁ hlam_le hlam_hi p hp_lo hp_hi
      hc0 hc_le hreg hsp).trans (hN₀ (Fintype.card V) hn)
  have huniv : (1 : ℝ) ≤ (G.bondMeasure p).real Good + (G.bondMeasure p).real Goodᶜ := by
    have h1 : (G.bondMeasure p).real Set.univ = 1 := by simp
    rw [← h1, ← Set.union_compl_self Good]
    exact measureReal_union_le Good Goodᶜ
  linarith

/-- **Geometric series upper bound on intermediate cluster expectations**: for `1 ≤ k₀`, the sum
over all `v : V` of the probabilities that
`bondClusterCard G ω v` lies in `[k₀, (log |V|)^C]` is at most
`|V| * exp (-((lam₁ - 1)^2 * k₀ / (4 * lam))) / (1 - exp (-((lam₁ - 1)^2 / (4 * lam))))`. -/
theorem sum_bondMeasure_clusterCard_Icc_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] {d : ℕ} (hd : 3 ≤ d) {lam₁ lam : ℝ} (hlam₁ : 1 < lam₁)
    (hlam_le : lam₁ ≤ lam) (hlam_hi : lam < (d : ℝ) - 1) (p : unitInterval)
    (hp_lo : lam₁ / ((d : ℝ) - 1) ≤ (p : ℝ)) (hp_hi : (p : ℝ) ≤ lam / ((d : ℝ) - 1))
    {c C : ℝ} (hc0 : 0 < c) (hc_le : c ≤ min (1 / 9) ((lam₁ - 1) / 8))
    (hreg : G.IsRegularOfDegree d) (hsp : HasLocalEdgeSparsity G c C)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    ∑ v : V, (G.bondMeasure p).real
        {ω | k₀ ≤ bondClusterCard G ω v ∧
          (bondClusterCard G ω v : ℝ) ≤ (Real.log (Fintype.card V)) ^ C} ≤
      (Fintype.card V : ℝ) *
        (Real.exp (-((lam₁ - 1) ^ 2 * (k₀ : ℝ) / (4 * lam))) /
          (1 - Real.exp (-((lam₁ - 1) ^ 2 / (4 * lam))))) := by
  let nR : ℝ := (Fintype.card V : ℝ)
  let kHi : ℕ := ⌊(Real.log nR) ^ C⌋₊
  let α : ℝ := (lam₁ - 1) ^ 2 / (4 * lam)
  let r : ℝ := Real.exp (-α)
  have hlam_pos : 0 < lam := by linarith
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hr_nn : 0 ≤ r := Real.exp_nonneg _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα_pos)
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt1
  have hv_bound : ∀ v : V,
      (G.bondMeasure p).real
          {ω | k₀ ≤ bondClusterCard G ω v ∧ (bondClusterCard G ω v : ℝ) ≤ (Real.log nR) ^ C} ≤
        Real.exp (-((lam₁ - 1) ^ 2 * (k₀ : ℝ) / (4 * lam))) / (1 - r) := by
    intro v
    have hsub :
        {ω : G.edgeSet → Bool |
          k₀ ≤ bondClusterCard G ω v ∧ (bondClusterCard G ω v : ℝ) ≤ (Real.log nR) ^ C} ⊆
          ⋃ k ∈ Finset.Icc k₀ kHi, {ω : G.edgeSet → Bool | bondClusterCard G ω v = k} := by
      intro ω ⟨hlo, hhi⟩
      simp only [Set.mem_iUnion, exists_prop]
      refine ⟨bondClusterCard G ω v, Finset.mem_Icc.mpr ⟨hlo, Nat.le_floor hhi⟩, rfl⟩
    have hterm : ∀ k ∈ Finset.Icc k₀ kHi,
        (G.bondMeasure p).real {ω | bondClusterCard G ω v = k} ≤ r ^ k := by
      intro k hk
      obtain ⟨hk_ge, hk_le⟩ := Finset.mem_Icc.mp hk
      have hk1 : 1 ≤ k := hk₀.trans hk_ge
      have hhi_nonneg : 0 ≤ (Real.log nR) ^ C := by
        by_contra hneg
        push Not at hneg
        have hfl0 : kHi = 0 := Nat.floor_of_nonpos hneg.le
        omega
      have hk_log : (k : ℝ) ≤ (Real.log nR) ^ C :=
        (Nat.cast_le.mpr hk_le).trans (Nat.floor_le hhi_nonneg)
      refine (bondMeasure_bondClusterCard_eq_le G hd hlam₁ hlam_le hlam_hi p hp_lo hp_hi
        hc0 hc_le hreg hsp v hk1 hk_log).trans (le_of_eq ?_)
      dsimp only [r, α]
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have hexp_k₀ : Real.exp (-((lam₁ - 1) ^ 2 * (k₀ : ℝ) / (4 * lam))) = r ^ k₀ := by
      dsimp only [r, α]
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hexp_k₀]
    by_cases hle : k₀ ≤ kHi
    · have hicc_eq :
          Finset.Icc k₀ kHi = (Finset.range (kHi + 1 - k₀)).image (fun i ↦ k₀ + i) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨x - k₀, by omega, by omega⟩, fun ⟨i, hi, hix⟩ ↦ by omega⟩
      have hgeom : ∑ i ∈ Finset.range (kHi + 1 - k₀), r ^ i ≤ 1 / (1 - r) := by
        rw [geom_sum_eq hr_lt1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
        exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hr_nn _)) h1r_pos.le
      calc (G.bondMeasure p).real
            {ω | k₀ ≤ bondClusterCard G ω v ∧ (bondClusterCard G ω v : ℝ) ≤ (Real.log nR) ^ C}
          ≤ (G.bondMeasure p).real
              (⋃ k ∈ Finset.Icc k₀ kHi, {ω | bondClusterCard G ω v = k}) :=
            measureReal_mono hsub (measure_ne_top _ _)
        _ ≤ ∑ k ∈ Finset.Icc k₀ kHi, (G.bondMeasure p).real {ω | bondClusterCard G ω v = k} :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ k ∈ Finset.Icc k₀ kHi, r ^ k := Finset.sum_le_sum hterm
        _ = ∑ i ∈ Finset.range (kHi + 1 - k₀), r ^ (k₀ + i) := by
            rw [hicc_eq, Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_left_cancel h)]
        _ = r ^ k₀ * ∑ i ∈ Finset.range (kHi + 1 - k₀), r ^ i := by
            simp_rw [pow_add, ← Finset.mul_sum]
        _ ≤ r ^ k₀ * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hgeom (pow_nonneg hr_nn _)
        _ = r ^ k₀ / (1 - r) := by ring
    · have hemp : Finset.Icc k₀ kHi = ∅ := Finset.Icc_eq_empty hle
      have hzero : (G.bondMeasure p).real
          {ω | k₀ ≤ bondClusterCard G ω v ∧
            (bondClusterCard G ω v : ℝ) ≤ (Real.log nR) ^ C} = 0 := by
        refine le_antisymm ?_ measureReal_nonneg
        calc (G.bondMeasure p).real _
            ≤ (G.bondMeasure p).real
                (⋃ k ∈ Finset.Icc k₀ kHi, {ω | bondClusterCard G ω v = k}) :=
              measureReal_mono hsub (measure_ne_top _ _)
          _ ≤ ∑ k ∈ Finset.Icc k₀ kHi, (G.bondMeasure p).real {ω | bondClusterCard G ω v = k} :=
              measureReal_biUnion_finset_le _ _
          _ = 0 := by simp [hemp]
      rw [hzero]
      exact div_nonneg (pow_nonneg hr_nn _) h1r_pos.le
  calc ∑ v : V, (G.bondMeasure p).real
        {ω | k₀ ≤ bondClusterCard G ω v ∧ (bondClusterCard G ω v : ℝ) ≤ (Real.log nR) ^ C}
      ≤ ∑ _v : V, Real.exp (-((lam₁ - 1) ^ 2 * (k₀ : ℝ) / (4 * lam))) / (1 - r) :=
        Finset.sum_le_sum fun v _ ↦ hv_bound v
    _ = (Fintype.card V : ℝ) *
          (Real.exp (-((lam₁ - 1) ^ 2 * (k₀ : ℝ) / (4 * lam))) / (1 - r)) := by
        simp [nsmul_eq_mul]

end ComponentSizeGap

/-! ### 2. Well-Spreadness of Large Components -/

section LargeComponentsWellSpread

private lemma exists_wellSpread_witness_of_union_gt {V : Type*} [Fintype V] (G : SimpleGraph V)
    {lam₁ lam C : ℝ} (hlam₁ : 1 < lam₁) (hlam_le : lam₁ ≤ lam)
    (hcard16 : 16 ≤ Fintype.card V) {v : V} {R : ℕ} {Y : Finset V}
    (hY_ball : ∀ u ∈ Y, G.edist v u ≤ R)
    (hY_card : Y.card = ⌈10 * lam * Real.log (Fintype.card V) / (lam₁ - 1) ^ 2⌉₊)
    (hpig : (5 * lam * Real.log (Fintype.card V) / (lam₁ - 1) ^ 2) * (Y.card : ℝ) ≤
      (Real.log (Fintype.card V)) ^ C)
    {ω : G.edgeSet → Bool}
    (hunion : (Real.log (Fintype.card V)) ^ C < ((⋃ u ∈ Y, G.bondCluster ω u).ncard : ℝ)) :
    ∃ w ∈ largeComponentVertices G ω (5 * lam * Real.log (Fintype.card V) / (lam₁ - 1) ^ 2),
      G.edist v w ≤ R := by
  classical
  let nR : ℝ := (Fintype.card V : ℝ)
  have hlog_pos : 0 < Real.log nR :=
    Real.log_pos (by dsimp only [nR]; exact_mod_cast (by omega : 1 < Fintype.card V))
  have hlam_pos : 0 < lam := by linarith
  have hlam1_pos : 0 < lam₁ - 1 := by linarith
  have hY_pos : 0 < Y.card := by
    rw [hY_card]
    exact Nat.ceil_pos.mpr (by positivity)
  have hunion_eq : (⋃ u ∈ Y, G.bondCluster ω u) = ↑(Y.biUnion (bondClusterFinset G ω)) := by
    ext x
    simp [bondClusterFinset_def]
  have hunion_le : ((⋃ u ∈ Y, G.bondCluster ω u).ncard : ℝ) ≤
      ∑ u ∈ Y, (bondClusterCard G ω u : ℝ) := by
    rw [hunion_eq, Set.ncard_coe_finset]
    exact_mod_cast (Finset.card_biUnion_le (s := Y) (t := bondClusterFinset G ω))
  have hsum_gt : (Real.log nR) ^ C < ∑ u ∈ Y, (bondClusterCard G ω u : ℝ) :=
    hunion.trans_le hunion_le
  by_contra hno
  push Not at hno
  have hle_all : ∀ u ∈ Y, (bondClusterCard G ω u : ℝ) <
      5 * lam * Real.log nR / (lam₁ - 1) ^ 2 := by
    intro u hu
    by_contra hge
    push Not at hge
    exact not_lt_of_ge (hY_ball u hu) (hno u ((mem_largeComponentVertices G ω _ u).mpr hge))
  have hsum_lt : ∑ u ∈ Y, (bondClusterCard G ω u : ℝ) <
      ∑ _u ∈ Y, (5 * lam * Real.log nR / (lam₁ - 1) ^ 2) :=
    Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hY_pos) hle_all
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum_lt
  linarith [show (Y.card : ℝ) * (5 * lam * Real.log nR / (lam₁ - 1) ^ 2) =
    (5 * lam * Real.log nR / (lam₁ - 1) ^ 2) * (Y.card : ℝ) by ring]

private lemma bondMeasure_union_ballSubset_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] {d : ℕ} (hd : 3 ≤ d) {lam₁ lam : ℝ} (hlam₁ : 1 < lam₁)
    (hlam_le : lam₁ ≤ lam) (hlam_hi : lam < (d : ℝ) - 1) (p₁ : unitInterval)
    (hp_lo : lam₁ / ((d : ℝ) - 1) ≤ (p₁ : ℝ)) (hp_hi : (p₁ : ℝ) ≤ lam / ((d : ℝ) - 1))
    {c C : ℝ} (hc0 : 0 < c) (hc_le : c ≤ min (1 / 9) ((lam₁ - 1) / 8))
    (hreg : G.IsRegularOfDegree d) (hsp : HasLocalEdgeSparsity G c C)
    (hcard16 : 16 ≤ Fintype.card V) (Y : Finset V)
    (hY_card : Y.card = ⌈10 * lam * Real.log (Fintype.card V) / (lam₁ - 1) ^ 2⌉₊) :
    (G.bondMeasure p₁).real
        {ω | ((⋃ u ∈ Y, G.bondCluster ω u).ncard : ℝ) ≤ (Real.log (Fintype.card V)) ^ C} ≤
      (Real.log (Fintype.card V)) ^ C * Real.exp (-(5 / 4 * Real.log (Fintype.card V))) := by
  let nR : ℝ := (Fintype.card V : ℝ)
  have hlog_pos : 0 < Real.log nR :=
    Real.log_pos (by dsimp only [nR]; exact_mod_cast (by omega : 1 < Fintype.card V))
  have hlam_pos : 0 < lam := by linarith
  have hlam1_pos : 0 < lam₁ - 1 := by linarith
  have hY_pos : 1 ≤ Y.card := by
    rw [hY_card]
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  let sHi : ℕ := ⌊(Real.log nR) ^ C⌋₊
  have hpow_pos : 0 < (Real.log nR) ^ C := Real.rpow_pos_of_pos hlog_pos C
  have hsub :
      {ω : G.edgeSet → Bool | ((⋃ u ∈ Y, G.bondCluster ω u).ncard : ℝ) ≤ (Real.log nR) ^ C} ⊆
        ⋃ s ∈ Finset.Icc Y.card sHi,
          {ω : G.edgeSet → Bool | (⋃ u ∈ Y, G.bondCluster ω u).ncard = s} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop] at hω ⊢
    have hY_sub : (Y : Set V) ⊆ ⋃ u ∈ Y, G.bondCluster ω u := by
      intro u hu
      exact Set.mem_iUnion₂.mpr ⟨u, hu, G.self_mem_bondCluster ω u⟩
    have hge_Y : Y.card ≤ (⋃ u ∈ Y, G.bondCluster ω u).ncard := by
      have hfin : (⋃ u ∈ Y, G.bondCluster ω u).Finite := Set.toFinite _
      simpa [Set.ncard_coe_finset] using Set.ncard_le_ncard hY_sub hfin
    refine ⟨(⋃ u ∈ Y, G.bondCluster ω u).ncard,
      Finset.mem_Icc.mpr ⟨hge_Y, Nat.le_floor hω⟩, rfl⟩
  have hterm : ∀ s ∈ Finset.Icc Y.card sHi,
      (G.bondMeasure p₁).real {ω | (⋃ u ∈ Y, G.bondCluster ω u).ncard = s} ≤
        Real.exp (-(5 / 4 * Real.log nR)) := by
    intro s hs
    obtain ⟨hYs, hs_hi⟩ := Finset.mem_Icc.mp hs
    have hs_log : (s : ℝ) ≤ (Real.log nR) ^ C :=
      (Nat.cast_le.mpr hs_hi).trans (Nat.floor_le hpow_pos.le)
    refine (chernoff_bfs_tail_le G hd hlam₁ hlam_le hlam_hi p₁ hp_lo hp_hi
      hc0 hc_le hreg hsp Y hY_pos hYs hs_log).trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
    have hs_ge_thresh : 10 * lam * Real.log nR / (lam₁ - 1) ^ 2 ≤ (s : ℝ) := by
      have h1 : 10 * lam * Real.log nR / (lam₁ - 1) ^ 2 ≤ (Y.card : ℝ) := by
        rw [hY_card]; exact Nat.le_ceil _
      exact h1.trans (Nat.cast_le.mpr hYs)
    have hmul : (lam₁ - 1) ^ 2 * (10 * lam * Real.log nR / (lam₁ - 1) ^ 2) / (4 * lam) ≤
        (lam₁ - 1) ^ 2 * (s : ℝ) / (4 * lam) := by gcongr
    have heq : (lam₁ - 1) ^ 2 * (10 * lam * Real.log nR / (lam₁ - 1) ^ 2) / (4 * lam) =
        5 / 2 * Real.log nR := by
      have hlam1_ne : lam₁ - 1 ≠ 0 := hlam1_pos.ne'
      field_simp [hlam1_ne, hlam_pos.ne']
      norm_num
    linarith
  have hcard_icc : ((Finset.Icc Y.card sHi).card : ℝ) ≤ (Real.log nR) ^ C := by
    rw [Nat.card_Icc]
    have hle : sHi + 1 - Y.card ≤ sHi := by omega
    exact (Nat.cast_le.mpr hle).trans (Nat.floor_le hpow_pos.le)
  calc (G.bondMeasure p₁).real
        {ω | ((⋃ u ∈ Y, G.bondCluster ω u).ncard : ℝ) ≤ (Real.log nR) ^ C}
      ≤ (G.bondMeasure p₁).real
          (⋃ s ∈ Finset.Icc Y.card sHi, {ω | (⋃ u ∈ Y, G.bondCluster ω u).ncard = s}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ s ∈ Finset.Icc Y.card sHi,
          (G.bondMeasure p₁).real {ω | (⋃ u ∈ Y, G.bondCluster ω u).ncard = s} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _s ∈ Finset.Icc Y.card sHi, Real.exp (-(5 / 4 * Real.log nR)) :=
        Finset.sum_le_sum hterm
    _ = ((Finset.Icc Y.card sHi).card : ℝ) * Real.exp (-(5 / 4 * Real.log nR)) := by
        simp [nsmul_eq_mul]
    _ ≤ (Real.log nR) ^ C * Real.exp (-(5 / 4 * Real.log nR)) := by gcongr

/-- **Well-spreadness of large components**:
for `3 ≤ d`, `1 < lam₁ ≤ lam < d - 1`, `lam₁ / (d - 1) ≤ p₁ ≤ lam / (d - 1)`, `3 < C`,
`0 < c ≤ min (1 / 9) ((lam₁ - 1) / 8)`, and `0 < ε`, there exists `N₀ : ℕ` such that for every
`d`-regular graph `G` on `n ≥ N₀` vertices satisfying `HasLocalEdgeSparsity G c C`, with
`G.bondMeasure p₁`-probability at least `1 - ε`, every vertex lies within graph distance
`⌊2 * log (log n)⌋` of `largeComponentVertices G ω (5 * lam * log n / (lam₁ - 1)^2)`. -/
theorem large_components_well_spread {d : ℕ} (hd : 3 ≤ d) {lam₁ lam : ℝ} (hlam₁ : 1 < lam₁)
    (hlam_le : lam₁ ≤ lam) (hlam_hi : lam < (d : ℝ) - 1) (p₁ : unitInterval)
    (hp_lo : lam₁ / ((d : ℝ) - 1) ≤ (p₁ : ℝ)) (hp_hi : (p₁ : ℝ) ≤ lam / ((d : ℝ) - 1))
    {C c ε : ℝ} (hC : 3 < C) (hc0 : 0 < c) (hc_le : c ≤ min (1 / 9) ((lam₁ - 1) / 8))
    (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite],
      N₀ ≤ Fintype.card V → G.IsRegularOfDegree d → HasLocalEdgeSparsity G c C →
      1 - ε ≤ (G.bondMeasure p₁).real
        {ω | ∀ v : V, ∃ w ∈ largeComponentVertices G ω
            (5 * lam * Real.log (Fintype.card V) / (lam₁ - 1) ^ 2),
          G.edist v w ≤ ⌊2 * Real.log (Real.log (Fintype.card V))⌋₊} := by
  have hc9 : c ≤ 1 / 9 := hc_le.trans (min_le_left _ _)
  have hlam_pos : 0 < lam := by linarith
  have hlam1_pos : 0 < lam₁ - 1 := by linarith
  let lam' : ℝ := 1 + (lam₁ - 1) / Real.sqrt lam
  have hlam'_gt : 1 < lam' := by
    dsimp only [lam']
    linarith [div_pos hlam1_pos (Real.sqrt_pos.mpr hlam_pos)]
  obtain ⟨N_ball, hN_ball⟩ :=
    local_vertex_expansion_of_local_sparsity (lam := lam') hd hlam'_gt (by linarith : 1 < C) hc0 hc9
  have hev_prob : ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) * (Real.log n) ^ C * Real.exp (-(5 / 4 * Real.log n)) ≤ ε :=
    (tendsto_card_mul_log_rpow_mul_exp_neg C).eventually (Iic_mem_nhds hε)
  have hlim_log : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev_m1 : ∀ᶠ n : ℕ in Filter.atTop,
      1 ≤ 10 * lam * Real.log (n : ℝ) / (lam₁ - 1) ^ 2 := by
    have hlim : Filter.Tendsto (fun n : ℕ ↦ 10 * lam * Real.log (n : ℝ) / (lam₁ - 1) ^ 2)
        Filter.atTop Filter.atTop :=
      (Filter.Tendsto.atTop_div_const (sq_pos_of_pos hlam1_pos)
        (hlim_log.const_mul_atTop (by positivity)))
    exact Filter.tendsto_atTop.mp hlim 1
  have hev_pig : ∀ᶠ n : ℕ in Filter.atTop,
      100 * lam ^ 2 / (lam₁ - 1) ^ 4 ≤ (Real.log (n : ℝ)) ^ (C - 2) := by
    have hlim : Filter.Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (C - 2))
        Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by linarith : 0 < C - 2)).comp hlim_log
    exact Filter.tendsto_atTop.mp hlim (100 * lam ^ 2 / (lam₁ - 1) ^ 4)
  have hev_all := hev_prob.and (hev_m1.and (hev_pig.and
    ((Filter.eventually_ge_atTop N_ball).and (Filter.eventually_ge_atTop 16))))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev_all
  refine ⟨N₀, fun {V} _ G _ hn hreg hsp ↦ ?_⟩
  obtain ⟨hprob, hm1, hpig_base, hn_ball, hn16⟩ := hN₀ (Fintype.card V) hn
  let nR : ℝ := (Fintype.card V : ℝ)
  let R₀ : ℕ := ⌊2 * Real.log (Real.log nR)⌋₊
  let m₀ : ℕ := ⌈10 * lam * Real.log nR / (lam₁ - 1) ^ 2⌉₊
  change 1 ≤ 10 * lam * Real.log nR / (lam₁ - 1) ^ 2 at hm1
  change 100 * lam ^ 2 / (lam₁ - 1) ^ 4 ≤ (Real.log nR) ^ (C - 2) at hpig_base
  have hlog_pos : 0 < Real.log nR :=
    Real.log_pos (by dsimp only [nR]; exact_mod_cast (by omega : 1 < Fintype.card V))
  have hm₀_lt : (m₀ : ℝ) ≤ 20 * lam * Real.log nR / (lam₁ - 1) ^ 2 := by
    have hceil : (m₀ : ℝ) < 10 * lam * Real.log nR / (lam₁ - 1) ^ 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2 : 10 * lam * Real.log nR / (lam₁ - 1) ^ 2 +
        10 * lam * Real.log nR / (lam₁ - 1) ^ 2 = 20 * lam * Real.log nR / (lam₁ - 1) ^ 2 := by
      ring
    linarith only [hceil, hm1, h2]
  have hpig : (5 * lam * Real.log nR / (lam₁ - 1) ^ 2) * (m₀ : ℝ) ≤ (Real.log nR) ^ C := by
    have hmul : (100 * lam ^ 2 / (lam₁ - 1) ^ 4) * (Real.log nR) ^ 2 ≤
        (Real.log nR) ^ (C - 2) * (Real.log nR) ^ 2 :=
      mul_le_mul_of_nonneg_right hpig_base (sq_nonneg _)
    have hrpow : (Real.log nR) ^ (C - 2) * (Real.log nR) ^ 2 = (Real.log nR) ^ C := by
      rw [← Real.rpow_natCast (Real.log nR) 2, ← Real.rpow_add hlog_pos]
      norm_num
    have hleft : (5 * lam * Real.log nR / (lam₁ - 1) ^ 2) * (m₀ : ℝ) ≤
        (100 * lam ^ 2 / (lam₁ - 1) ^ 4) * (Real.log nR) ^ 2 := by
      have hstep : (5 * lam * Real.log nR / (lam₁ - 1) ^ 2) * (m₀ : ℝ) ≤
          (5 * lam * Real.log nR / (lam₁ - 1) ^ 2) * (20 * lam * Real.log nR / (lam₁ - 1) ^ 2) :=
        mul_le_mul_of_nonneg_left hm₀_lt (by positivity)
      have heq : (5 * lam * Real.log nR / (lam₁ - 1) ^ 2) *
          (20 * lam * Real.log nR / (lam₁ - 1) ^ 2) =
          (100 * lam ^ 2 / (lam₁ - 1) ^ 4) * (Real.log nR) ^ 2 := by
        have hlam1_ne : lam₁ - 1 ≠ 0 := hlam1_pos.ne'
        field_simp [hlam1_ne]
        ring
      linarith only [hstep, heq]
    linarith only [hmul, hrpow, hleft]
  have hY_exists : ∀ v : V, ∃ Y : Finset V,
      (∀ u ∈ Y, G.edist v u ≤ R₀) ∧ Y.card = m₀ := by
    intro v
    have hball := hN_ball G hn_ball hreg hsp v
    have hlam'_eq : 10 * lam' * Real.log nR / (lam' - 1) ^ 2 =
        lam' * (10 * lam * Real.log nR / (lam₁ - 1) ^ 2) := by
      have hsq : (lam' - 1) ^ 2 = (lam₁ - 1) ^ 2 / lam := by
        dsimp only [lam']
        rw [add_sub_cancel_left, div_pow, Real.sq_sqrt hlam_pos.le]
      rw [hsq]
      have hlam1_ne : lam₁ - 1 ≠ 0 := hlam1_pos.ne'
      field_simp [hlam1_ne, hlam_pos.ne']
    have hthresh_le : 10 * lam * Real.log nR / (lam₁ - 1) ^ 2 ≤
        ((G.metricBall v R₀).ncard : ℝ) := by
      have h1 : 10 * lam * Real.log nR / (lam₁ - 1) ^ 2 ≤
          lam' * (10 * lam * Real.log nR / (lam₁ - 1) ^ 2) := by
        nlinarith [show 0 ≤ 10 * lam * Real.log nR / (lam₁ - 1) ^ 2 by positivity]
      linarith [hball, hlam'_eq]
    have hm₀_le : m₀ ≤ (G.finite_metricBall v R₀).toFinset.card := by
      have hfin_card : ((G.finite_metricBall v R₀).toFinset.card : ℝ) =
          ((G.metricBall v R₀).ncard : ℝ) := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      exact Nat.ceil_le.mpr (hfin_card ▸ hthresh_le)
    obtain ⟨Y, hY_sub, hY_card⟩ := Finset.exists_subset_card_eq hm₀_le
    refine ⟨Y, fun u hu ↦ ?_, hY_card⟩
    exact mem_metricBall_iff.mp ((G.finite_metricBall v R₀).mem_toFinset.mp (hY_sub hu))
  choose Y hY_ball hY_card using hY_exists
  let Good : Set (G.edgeSet → Bool) :=
    {ω | ∀ v : V, ∃ w ∈ largeComponentVertices G ω (5 * lam * Real.log nR / (lam₁ - 1) ^ 2),
      G.edist v w ≤ R₀}
  have hbad_sub : Goodᶜ ⊆
      ⋃ v : V, {ω : G.edgeSet → Bool | ((⋃ u ∈ Y v, G.bondCluster ω u).ncard : ℝ) ≤
        (Real.log nR) ^ C} := by
    intro ω hω
    simp only [Good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, Set.mem_iUnion] at hω ⊢
    obtain ⟨v, hv⟩ := hω
    refine ⟨v, ?_⟩
    by_contra hgt
    push Not at hgt
    exact hv (exists_wellSpread_witness_of_union_gt G hlam₁ hlam_le hn16
      (hY_ball v) (hY_card v) (hY_card v ▸ hpig) hgt)
  have hbad_le : (G.bondMeasure p₁).real Goodᶜ ≤ ε := by
    calc (G.bondMeasure p₁).real Goodᶜ
        ≤ (G.bondMeasure p₁).real
            (⋃ v : V, {ω | ((⋃ u ∈ Y v, G.bondCluster ω u).ncard : ℝ) ≤ (Real.log nR) ^ C}) :=
          measureReal_mono hbad_sub (measure_ne_top _ _)
      _ ≤ ∑ v : V, (G.bondMeasure p₁).real
            {ω | ((⋃ u ∈ Y v, G.bondCluster ω u).ncard : ℝ) ≤ (Real.log nR) ^ C} :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ _v : V, (Real.log nR) ^ C * Real.exp (-(5 / 4 * Real.log nR)) :=
          Finset.sum_le_sum fun v _ ↦ bondMeasure_union_ballSubset_le G hd hlam₁ hlam_le
            hlam_hi p₁ hp_lo hp_hi hc0 hc_le hreg hsp hn16 (Y v) (hY_card v)
      _ = (Fintype.card V : ℝ) * (Real.log nR) ^ C * Real.exp (-(5 / 4 * Real.log nR)) := by
          simp [nsmul_eq_mul, mul_assoc]
      _ ≤ ε := hprob
  have huniv : (1 : ℝ) ≤ (G.bondMeasure p₁).real Good + (G.bondMeasure p₁).real Goodᶜ := by
    have h1 : (G.bondMeasure p₁).real Set.univ = 1 := by simp
    rw [← h1, ← Set.union_compl_self Good]
    exact measureReal_union_le Good Goodᶜ
  linarith

end LargeComponentsWellSpread

end Papers.arxiv_2408_04599
