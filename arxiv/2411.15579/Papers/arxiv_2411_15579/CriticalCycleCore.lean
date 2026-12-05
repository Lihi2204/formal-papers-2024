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

public import Papers.arxiv_2411_15579.CriticalCyclePrelims

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.BigOperators

/-!
# Degree-Trimmed Core and Walk-Counting Lower Bound for Even-Cycle-Free Graphs

Formalizes the Section 6 degree-trimming construction and claims (`\label{CLAIM:girth-U1}`, and
`\label{CLAIM:even-cycle-hom-H}`, lines 1385–1559) of `arXiv:2411.15579` in
`namespace Papers.arxiv_2411_15579`.

## Axiom disclosure

All declarations in this module (`claim_girth_U1`, `claim_girth_U2`,
`claim_graph_critical_cycle_max_deg`, `claim_even_cycle_hom_H`, `girthCoreGraph_degree_le`, and all
core-graph definitions) use strictly standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization notes

- In `CLAIM:even-cycle-hom-H` (`arXiv-version.tex`, line 1554), `H = G[V₁', V₂']` has `v(H) ≤ 2n`
  vertices rather than `n`. Using the threshold `52 * 2^p * n^p` yields `8n^p` on `V₁'` in the core,
  so `(8n^p)^(ℓ - 1) / (2n)^(ℓ - 2) = 2 * 4^(ℓ - 1) * n^2 ≥ 4^(ℓ - 1) * n^2`, recovering the
  exact stated inequality `W_{ℓ+1}(H) ≥ 4^(ℓ - 1) * n^2` on `2n` vertices.
-/

public section

namespace Papers.arxiv_2411_15579

open Finset Filter Asymptotics
open scoped SimpleGraph

/-! ### 1. Degree-trimmed bipartite core definitions -/

/-- Left-part vertices of `G` with degree at least `n ^ (1 - ε)` (`U₁` in `arXiv-version.tex`,
line 1388). -/
noncomputable def girthHighLeft {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G.Adj]
    (ε : ℝ) : Finset (Fin n ⊕ Fin n) := by
  classical
  exact (leftPart n).filter fun v ↦ (n : ℝ) ^ (1 - ε) ≤ (G.degree v : ℝ)

lemma girthHighLeft_def {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G.Adj]
    (ε : ℝ) :
    girthHighLeft G ε =
      (leftPart n).filter fun v ↦ (n : ℝ) ^ (1 - ε) ≤ (G.degree v : ℝ) := by
  classical
  unfold girthHighLeft
  congr!

/-- Left-part vertices of `G` with degree in `[n ^ (1 / ℓ + ε), n ^ (1 - ε))` (`U₂` in
`arXiv-version.tex`, line 1391). -/
noncomputable def girthMidLeft {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G.Adj]
    (ℓ : ℕ) (ε : ℝ) : Finset (Fin n ⊕ Fin n) := by
  classical
  exact (leftPart n).filter fun v ↦
    (n : ℝ) ^ (1 / (ℓ : ℝ) + ε) ≤ (G.degree v : ℝ) ∧ (G.degree v : ℝ) < (n : ℝ) ^ (1 - ε)

lemma girthMidLeft_def {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G.Adj]
    (ℓ : ℕ) (ε : ℝ) :
    girthMidLeft G ℓ ε = (leftPart n).filter fun v ↦
      (n : ℝ) ^ (1 / (ℓ : ℝ) + ε) ≤ (G.degree v : ℝ) ∧
        (G.degree v : ℝ) < (n : ℝ) ^ (1 - ε) := by
  classical
  unfold girthMidLeft
  congr!

/-- Remaining low-degree left-part vertices `V₁' = V₁ \ (U₁ ∪ U₂)` (`arXiv-version.tex`,
line 1477). -/
noncomputable def girthLowLeft {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G.Adj]
    (ℓ : ℕ) (ε : ℝ) : Finset (Fin n ⊕ Fin n) :=
  leftPart n \ (girthHighLeft G ε ∪ girthMidLeft G ℓ ε)

lemma girthLowLeft_def {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G.Adj]
    (ℓ : ℕ) (ε : ℝ) :
    girthLowLeft G ℓ ε = leftPart n \ (girthHighLeft G ε ∪ girthMidLeft G ℓ ε) := by rfl

/-- Left-trimmed bipartite subgraph `G₁ = G[V₁', V₂]` (`arXiv-version.tex`, line 1488). -/
@[expose] noncomputable def girthLeftTrimmedGraph {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n))
    [DecidableRel G.Adj] (ℓ : ℕ) (ε : ℝ) : SimpleGraph (Fin n ⊕ Fin n) :=
  graphBipartiteSubgraph G (girthLowLeft G ℓ ε) (rightPart n)

lemma girthLeftTrimmedGraph_def {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G.Adj]
    (ℓ : ℕ) (ε : ℝ) :
    girthLeftTrimmedGraph G ℓ ε = graphBipartiteSubgraph G (girthLowLeft G ℓ ε) (rightPart n) := rfl

/-- Decidability of adjacency in `girthLeftTrimmedGraph G ℓ ε`. -/
noncomputable instance instDecidableRelGirthLeftTrimmedGraphAdj {n : ℕ}
    (G : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G.Adj] (ℓ : ℕ) (ε : ℝ) :
    DecidableRel (girthLeftTrimmedGraph G ℓ ε).Adj :=
  instDecidableRelGraphBipartiteSubgraphAdj G (girthLowLeft G ℓ ε) (rightPart n)

/-- Right-part vertices of `G₁` with degree at least `n ^ (1 / ℓ + ε)` (`Ũ` in
`arXiv-version.tex`, line 1491). -/
noncomputable def girthHighRight {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G.Adj]
    (ℓ : ℕ) (ε : ℝ) : Finset (Fin n ⊕ Fin n) := by
  classical
  exact (rightPart n).filter fun v ↦
    (n : ℝ) ^ (1 / (ℓ : ℝ) + ε) ≤ ((girthLeftTrimmedGraph G ℓ ε).degree v : ℝ)

lemma girthHighRight_def {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G.Adj]
    (ℓ : ℕ) (ε : ℝ) :
    girthHighRight G ℓ ε = (rightPart n).filter fun v ↦
      (n : ℝ) ^ (1 / (ℓ : ℝ) + ε) ≤ ((girthLeftTrimmedGraph G ℓ ε).degree v : ℝ) := by
  classical
  unfold girthHighRight
  congr!

/-- Remaining low-degree right-part vertices `V₂' = V₂ \ Ũ` (`arXiv-version.tex`, line 1513). -/
noncomputable def girthLowRight {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G.Adj]
    (ℓ : ℕ) (ε : ℝ) : Finset (Fin n ⊕ Fin n) :=
  rightPart n \ girthHighRight G ℓ ε

lemma girthLowRight_def {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G.Adj]
    (ℓ : ℕ) (ε : ℝ) :
    girthLowRight G ℓ ε = rightPart n \ girthHighRight G ℓ ε := by rfl

/-- Core bounded-degree bipartite subgraph `H = G[V₁', V₂']` (`arXiv-version.tex`, line 1515). -/
@[expose] noncomputable def girthCoreGraph {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n))
    [DecidableRel G.Adj] (ℓ : ℕ) (ε : ℝ) : SimpleGraph (Fin n ⊕ Fin n) :=
  graphBipartiteSubgraph G (girthLowLeft G ℓ ε) (girthLowRight G ℓ ε)

lemma girthCoreGraph_def {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G.Adj]
    (ℓ : ℕ) (ε : ℝ) :
    girthCoreGraph G ℓ ε = graphBipartiteSubgraph G (girthLowLeft G ℓ ε) (girthLowRight G ℓ ε) :=
  rfl

/-- Decidability of adjacency in `girthCoreGraph G ℓ ε`. -/
noncomputable instance instDecidableRelGirthCoreGraphAdj {n : ℕ}
    (G : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G.Adj] (ℓ : ℕ) (ε : ℝ) :
    DecidableRel (girthCoreGraph G ℓ ε).Adj :=
  instDecidableRelGraphBipartiteSubgraphAdj G (girthLowLeft G ℓ ε) (girthLowRight G ℓ ε)

lemma girthCoreGraph_le {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G.Adj]
    (ℓ : ℕ) (ε : ℝ) : girthCoreGraph G ℓ ε ≤ G :=
  graphBipartiteSubgraph_le G (girthLowLeft G ℓ ε) (girthLowRight G ℓ ε)

/-! ### 2. Degree-bucket bounds `CLAIM:girth-U1` and `CLAIM:girth-U2` -/

private lemma mem_girthHighLeft_iff {n : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)} [DecidableRel G.Adj]
    {ε : ℝ} {v : Fin n ⊕ Fin n} :
    v ∈ girthHighLeft G ε ↔ v ∈ leftPart n ∧ (n : ℝ) ^ (1 - ε) ≤ (G.degree v : ℝ) := by
  classical
  rw [girthHighLeft_def, mem_filter]

private lemma mem_girthMidLeft_iff {n : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)} [DecidableRel G.Adj]
    {ℓ : ℕ} {ε : ℝ} {v : Fin n ⊕ Fin n} :
    v ∈ girthMidLeft G ℓ ε ↔ v ∈ leftPart n ∧
      (n : ℝ) ^ (1 / (ℓ : ℝ) + ε) ≤ (G.degree v : ℝ) ∧ (G.degree v : ℝ) < (n : ℝ) ^ (1 - ε) := by
  classical
  rw [girthMidLeft_def, mem_filter]

private lemma mem_girthHighRight_iff {n : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)}
    [DecidableRel G.Adj] {ℓ : ℕ} {ε : ℝ} {v : Fin n ⊕ Fin n} :
    v ∈ girthHighRight G ℓ ε ↔ v ∈ rightPart n ∧
      (n : ℝ) ^ (1 / (ℓ : ℝ) + ε) ≤ ((girthLeftTrimmedGraph G ℓ ε).degree v : ℝ) := by
  classical
  rw [girthHighRight_def, mem_filter]

private lemma girthLowLeft_degree_lt {n : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)}
    [DecidableRel G.Adj] {ℓ : ℕ} {ε : ℝ} {v : Fin n ⊕ Fin n} (hv : v ∈ girthLowLeft G ℓ ε) :
    (G.degree v : ℝ) < (n : ℝ) ^ (1 / (ℓ : ℝ) + ε) := by
  have ⟨hvL, hnot⟩ := mem_sdiff.mp (girthLowLeft_def G ℓ ε ▸ hv); by_contra! hge
  by_cases hhi : (n : ℝ) ^ (1 - ε) ≤ (G.degree v : ℝ)
  · exact hnot (mem_union_left _ (mem_girthHighLeft_iff.mpr ⟨hvL, hhi⟩))
  · exact hnot (mem_union_right _ (mem_girthMidLeft_iff.mpr ⟨hvL, hge, not_le.mp hhi⟩))

private lemma eventually_const_mul_rpow_lt_rpow {c α β : ℝ} (hαβ : α < β) :
    ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ α < (n : ℝ) ^ β := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hαβ)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_gt_atTop (max c 1), eventually_ge_atTop 1] with n hn hn1
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  calc c * (n : ℝ) ^ α < (n : ℝ) ^ (β - α) * (n : ℝ) ^ α :=
        mul_lt_mul_of_pos_right ((le_max_left c 1).trans_lt hn) (Real.rpow_pos_of_pos hnR α)
    _ = (n : ℝ) ^ β := by rw [← Real.rpow_add hnR]; ring_nf

private lemma eventually_const_mul_ceil_log2_lt_rpow {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, c * ((Nat.ceil (log2 (n : ℝ)) : ℕ) : ℝ) < (n : ℝ) ^ δ := by
  have hden_pos : 0 < (c + 1) * (1 / Real.log 2 + 1) := by positivity
  have hbound : ∀ᶠ x : ℝ in atTop,
      ‖Real.log x‖ ≤ (1 / (4 * ((c + 1) * (1 / Real.log 2 + 1)))) * ‖x ^ δ‖ :=
    (isLittleO_log_rpow_atTop hδ).bound (by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hbound,
    ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop (2 * (c + 1)),
    eventually_ge_atTop 2] with n hn hbig _
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog_nn := Real.log_nonneg hn1
  rw [Real.norm_of_nonneg hlog_nn,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos (by positivity) δ).le] at hn
  have hinv : c / Real.log 2 ≤ (c + 1) * (1 / Real.log 2 + 1) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul (by linarith) (by rw [one_div]; linarith) (by positivity) (by positivity)
  have hterm1 : c * (Real.log (n : ℝ) / Real.log 2) ≤ (n : ℝ) ^ δ / 4 :=
    ((by ring : c * (Real.log (n : ℝ) / Real.log 2) = (c / Real.log 2) * Real.log (n : ℝ)).symm ▸
      mul_le_mul_of_nonneg_right hinv hlog_nn).trans
      ((mul_le_mul_of_nonneg_left hn hden_pos.le).trans_eq (by field_simp [hden_pos.ne']))
  have hlt : ((Nat.ceil (log2 (n : ℝ)) : ℕ) : ℝ) < Real.log (n : ℝ) / Real.log 2 + 1 := by
    simpa only [log2_def, Real.logb] using Nat.ceil_lt_add_one (log2_nonneg hn1)
  have hceil : c * ((Nat.ceil (log2 (n : ℝ)) : ℕ) : ℝ) ≤ (n : ℝ) ^ δ / 4 + c := by
    nlinarith [mul_le_mul_of_nonneg_left hlt.le hc]
  have hbig' : 2 * (c + 1) < (n : ℝ) ^ δ := hbig; linarith

private lemma rpow_le_mul_pow_sub_one {x M p : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ M) (hp : 1 < p) :
    x ^ p ≤ x * M ^ (p - 1) := by
  rcases eq_or_lt_of_le hx0 with rfl | hxp
  · rw [zero_mul, Real.zero_rpow (by linarith)]
  · conv_lhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add hxp, Real.rpow_one]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hxp.le hx (sub_nonneg.mpr hp.le)) hxp.le

/-- Claim 6.1 (`arXiv-version.tex`, lines 1394–1421): for every `ℓ ≥ 3`,
`ε : ℝ` with `1 / ℓ + ε < (ℓ - 1) / (ℓ + 1)`, and sufficiently large `n`, every `n × n`
`C_{≤ 2ℓ}`-free bipartite graph `G` satisfies
`∑ v ∈ girthHighLeft G ε, d_G(v)^p ≤ 12 * n^p` where `p = ℓ / (ℓ - 1)`. -/
theorem claim_girth_U1 {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {ε : ℝ}
    (hε1 : 1 / (ℓ : ℝ) + ε < ((ℓ : ℝ) - 1) / ((ℓ : ℝ) + 1)) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G.Adj],
      G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) → IsEvenCycleFreeUpTo ℓ G →
      ∑ v ∈ girthHighLeft G ε, (G.degree v : ℝ) ^ ((ℓ : ℝ) / ((ℓ - 1 : ℕ) : ℝ)) ≤
        12 * (n : ℝ) ^ ((ℓ : ℝ) / ((ℓ - 1 : ℕ) : ℝ)) := by
  filter_upwards [eventually_const_mul_rpow_lt_rpow (c := (2 : ℝ) ^ (ℓ ^ 2 + 2))
      (by linarith [show (0 : ℝ) < 1 / (ℓ : ℝ) by positivity] : (1 : ℝ) < 1 + 1 / (ℓ : ℝ)),
    eventually_const_mul_rpow_lt_rpow (c := 2) hε1, eventually_ge_atTop 1] with
      n hn1 hn2 hn_ge1 G _ hbip hfree
  set p : ℝ := (ℓ : ℝ) / ((ℓ - 1 : ℕ) : ℝ)
  have hp_gt1 : 1 < p := by
    dsimp only [p]; rw [one_lt_div (by exact_mod_cast (by omega : 0 < ℓ - 1))]
    exact_mod_cast (by omega : ℓ - 1 < ℓ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_ge1
  have hbip' := isBipartiteWith_parts_iff.mp hbip; set U₁ := girthHighLeft G ε
  by_cases hU₁_empty : U₁ = ∅
  · rw [hU₁_empty, sum_empty]; positivity
  · have hU₁_ne : U₁.Nonempty := nonempty_iff_ne_empty.mpr hU₁_empty
    have hU₁_sub : U₁ ⊆ leftPart n := fun _ hv ↦ (mem_girthHighLeft_iff.mp hv).1
    have hdisj : Disjoint U₁ (rightPart n) := (disjoint_leftPart_rightPart n).mono_left hU₁_sub
    let H₁ := graphBipartiteSubgraph G U₁ (rightPart n)
    have hG_edges : (#G.edgeFinset : ℝ) ≤ 2 * (n : ℝ) ^ (1 + 1 / (ℓ : ℝ)) := by
      have hlv :=
        SimpleGraph.card_edgeFinset_le_of_free_evenCycles hℓ (isEvenCycleFreeUpTo_iff.mp hfree)
      rw [show (Fintype.card (Fin n ⊕ Fin n) : ℝ) = 2 * (n : ℝ) by simp [two_mul],
        show (1 / 2 : ℝ) * (2 * (n : ℝ)) ^ (1 + 1 / (ℓ : ℝ)) =
          (2 : ℝ) ^ (1 / (ℓ : ℝ)) * (n : ℝ) ^ (1 + 1 / (ℓ : ℝ)) by
          rw [Real.mul_rpow (by norm_num) hn_pos.le, Real.rpow_add (by norm_num), Real.rpow_one]
          ring] at hlv
      have h2pow : (2 : ℝ) ^ (1 / (ℓ : ℝ)) ≤ 3 / 2 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) (by exact_mod_cast hℓ))).trans
          ((pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0)).mp (by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num))
      rw [Real.rpow_one,
        show (2 : ℝ) ^ (ℓ ^ 2 + 2) = 4 * (2 : ℝ) ^ (ℓ ^ 2) by rw [pow_add]; ring] at hn1
      linarith [mul_le_mul_of_nonneg_right h2pow (by positivity : 0 ≤ (n : ℝ) ^ (1 + 1 / (ℓ : ℝ)))]
    have hH₁_le_G : #H₁.edgeFinset ≤ #G.edgeFinset := card_le_card fun _ he ↦ G.mem_edgeFinset.mpr
      (SimpleGraph.edgeSet_mono (graphBipartiteSubgraph_le G U₁ _) (H₁.mem_edgeFinset.mp he))
    have hsum_deg_eq : ∑ v ∈ U₁, (G.degree v : ℝ) = (#H₁.edgeFinset : ℝ) := by
      exact_mod_cast (show ∑ v ∈ U₁, G.degree v = #H₁.edgeFinset by
        rw [← SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges
          (isBipartiteWith_graphBipartiteSubgraph G hdisj)]
        exact sum_congr rfl fun v hv ↦
          (degree_graphBipartiteSubgraph_eq_of_isBipartiteWith hbip' hU₁_sub hv).symm)
    have hU₁_card_le : (#U₁ : ℝ) ≤ (n : ℝ) ^ (((ℓ : ℝ) - 1) / ((ℓ : ℝ) + 1)) := by
      have hlb : (#U₁ : ℝ) * (n : ℝ) ^ (1 - ε) ≤ ∑ v ∈ U₁, (G.degree v : ℝ) := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum fun _ hv ↦ (mem_girthHighLeft_iff.mp hv).2
      have hub := hlb.trans (hsum_deg_eq.le.trans ((Nat.cast_le.mpr hH₁_le_G).trans hG_edges))
      refine (?_ : (#U₁ : ℝ) ≤ 2 * (n : ℝ) ^ (1 / (ℓ : ℝ) + ε)).trans hn2.le
      rw [← mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hn_pos (1 - ε))]
      exact hub.trans_eq (by rw [mul_assoc, ← Real.rpow_add hn_pos]; congr 2; ring)
    have hH₁_edges : (#H₁.edgeFinset : ℝ) ≤ 12 * (n : ℝ) := by
      have hnv := (thm_nv05_c2k_zaran (isBipartiteWith_graphBipartiteSubgraph G hdisj)
        (by omega : 2 ≤ ℓ) (isEvenCycleFreeUpTo_of_le (graphBipartiteSubgraph_le G _ _) hfree))
        |>.2.2.2 hU₁_ne.card_pos (by rw [card_rightPart]; exact hn_ge1)
        (by rw [card_rightPart]; exact hU₁_card_le)
      rwa [card_rightPart] at hnv
    calc ∑ v ∈ U₁, (G.degree v : ℝ) ^ p
        ≤ ∑ v ∈ U₁, (G.degree v : ℝ) * (n : ℝ) ^ (p - 1) := sum_le_sum fun v hv ↦
          rpow_le_mul_pow_sub_one (Nat.cast_nonneg _) (by exact_mod_cast
            (SimpleGraph.isBipartiteWith_degree_le hbip' (hU₁_sub hv)).trans_eq (card_rightPart n))
            hp_gt1
      _ = (#H₁.edgeFinset : ℝ) * (n : ℝ) ^ (p - 1) := by rw [← sum_mul, hsum_deg_eq]
      _ ≤ (12 * (n : ℝ)) * (n : ℝ) ^ (p - 1) := mul_le_mul_of_nonneg_right hH₁_edges (by positivity)
      _ = 12 * (n : ℝ) ^ p := by
          rw [mul_assoc, ← Real.rpow_one_add' hn_pos.le (by linarith)]; ring_nf

/-- Claim 6.2 (`arXiv-version.tex`, lines 1423–1475): for every `ℓ ≥ 3`,
`0 < ε`, and sufficiently large `n`, every `n × n` `C_{≤ 2ℓ}`-free bipartite graph `G` satisfies
`∑ v ∈ girthMidLeft G ℓ ε, d_G(v)^p ≤ n^p` where `p = ℓ / (ℓ - 1)`. -/
theorem claim_girth_U2 {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {ε : ℝ} (hε0 : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G.Adj],
      G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) → IsEvenCycleFreeUpTo ℓ G →
      ∑ v ∈ girthMidLeft G ℓ ε, (G.degree v : ℝ) ^ ((ℓ : ℝ) / ((ℓ - 1 : ℕ) : ℝ)) ≤
        (n : ℝ) ^ ((ℓ : ℝ) / ((ℓ - 1 : ℕ) : ℝ)) := by
  set p : ℝ := (ℓ : ℝ) / ((ℓ - 1 : ℕ) : ℝ); have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hcast : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]
  have hp_gt1 : 1 < p := by
    dsimp only [p]; rw [one_lt_div (by exact_mod_cast (by omega : 0 < ℓ - 1))]
    exact_mod_cast (by omega : ℓ - 1 < ℓ)
  have hp_sub1 : p - 1 = 1 / ((ℓ - 1 : ℕ) : ℝ) := by
    dsimp only [p]
    rw [hcast, div_sub_one (by linarith [show (3 : ℝ) ≤ (ℓ : ℝ) by exact_mod_cast hℓ])]; ring
  filter_upwards [eventually_const_mul_ceil_log2_lt_rpow (c := 16 * (2 : ℝ) ^ (p - 1))
      (by positivity) (lt_min (mul_pos (sub_pos.mpr hp_gt1) hε0) (by linarith : 0 < ε / 2)),
    eventually_ge_atTop 2] with n hn_main hn2 G _ hbip hfree
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hbip' := isBipartiteWith_parts_iff.mp hbip; set U₂ := girthMidLeft G ℓ ε; by_contra! hgt
  set t : ℕ := Nat.ceil (log2 (n : ℝ))
  have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr fun ht0 ↦ by
    have h1 : (1 : ℝ) ≤ log2 (n : ℝ) := by
      rw [← log2_two, log2_def, log2_def]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn2)
    have hce := Nat.le_ceil (log2 (n : ℝ))
    rw [show Nat.ceil (log2 (n : ℝ)) = 0 from ht0, Nat.cast_zero] at hce; linarith
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
  have hn_e1 : 16 * (2 : ℝ) ^ (p - 1) * (t : ℝ) < (n : ℝ) ^ ((p - 1) * ε) :=
    hn_main.trans_le (Real.rpow_le_rpow_of_exponent_le hn_ge1 (min_le_left _ _))
  have hn_e2 : 8 * (2 : ℝ) ^ (p - 1) * (t : ℝ) < (n : ℝ) ^ (ε / 2) :=
    (by nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (p - 1), ht_pos] :
      8 * (2 : ℝ) ^ (p - 1) * (t : ℝ) < 16 * (2 : ℝ) ^ (p - 1) * (t : ℝ)).trans
      (hn_main.trans_le (Real.rpow_le_rpow_of_exponent_le hn_ge1 (min_le_right _ _)))
  let W : ℕ → Finset (Fin n ⊕ Fin n) := fun i ↦
    U₂.filter fun v ↦ (2 : ℝ) ^ i * (n : ℝ) ^ (1 / (ℓ : ℝ) + ε) ≤ (G.degree v : ℝ) ∧
      (G.degree v : ℝ) < (2 : ℝ) ^ (i + 1) * (n : ℝ) ^ (1 / (ℓ : ℝ) + ε)
  have hbase_pos : 0 < (n : ℝ) ^ (1 / (ℓ : ℝ) + ε) := Real.rpow_pos_of_pos hn_pos _
  have hW_disj : ((range t : Finset ℕ) : Set ℕ).PairwiseDisjoint W := fun i _ j _ hij ↦
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      obtain ⟨_, _⟩ := (mem_filter.mp h1).2; obtain ⟨_, _⟩ := (mem_filter.mp h2).2
      have hpow : ∀ {a b : ℕ}, a < b → (2 : ℝ) ^ (a + 1) ≤ (2 : ℝ) ^ b :=
        fun h ↦ pow_le_pow_right₀ (by norm_num) h
      rcases lt_or_gt_of_ne hij with h | h <;>
        linarith [mul_le_mul_of_nonneg_right (hpow h) hbase_pos.le]
  have hcov : U₂ ⊆ (range t).biUnion W := fun v hv ↦ by
    rcases mem_girthMidLeft_iff.mp hv with ⟨_, hlo, hhi⟩
    set x : ℝ := (G.degree v : ℝ) / (n : ℝ) ^ (1 / (ℓ : ℝ) + ε)
    have hx_ge1 : 1 ≤ x := (one_le_div hbase_pos).mpr hlo
    have hx_pos : 0 < x := zero_lt_one.trans_le hx_ge1
    have hx_lt_2t : x < (2 : ℝ) ^ t := by
      have h2t : (n : ℝ) ≤ (2 : ℝ) ^ t := by
        rw [← Real.rpow_natCast 2 t]
        exact (by rw [log2_def, Real.rpow_logb (by norm_num) (by norm_num) hn_pos] :
          (n : ℝ) = (2 : ℝ) ^ log2 (n : ℝ)).trans_le
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _))
      have h1 : (n : ℝ) ^ (1 - ε) ≤ (n : ℝ) := by
        conv_rhs => rw [← Real.rpow_one (n : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
      rw [div_lt_iff₀ hbase_pos]
      exact (hhi.trans_le (h1.trans h2t)).trans_le
        (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hn_ge1 (by positivity)))
    set i : ℕ := Nat.floor (log2 x)
    have hi_lt : i < t := (Nat.floor_lt (log2_nonneg hx_ge1)).mpr (by
      rw [← log2_pow t, log2_def, log2_def]; exact Real.logb_lt_logb (by norm_num) hx_pos hx_lt_2t)
    refine mem_biUnion.mpr ⟨i, mem_range.mpr hi_lt, mem_filter.mpr ⟨hv, ?_, ?_⟩⟩
    · rw [← le_div_iff₀ hbase_pos, ← Real.rpow_natCast 2 i]
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (Nat.floor_le (log2_nonneg hx_ge1))).trans_eq
        (by rw [log2_def, Real.rpow_logb (by norm_num) (by norm_num) hx_pos])
    · rw [← div_lt_iff₀ hbase_pos, ← Real.rpow_natCast 2 (i + 1), Nat.cast_succ]
      exact (by rw [log2_def, Real.rpow_logb (by norm_num) (by norm_num) hx_pos] :
        x = (2 : ℝ) ^ log2 x).trans_lt
        (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (Nat.lt_floor_add_one _))
  have hsum_le : ∑ v ∈ U₂, (G.degree v : ℝ) ^ p ≤ ∑ i ∈ range t, ∑ v ∈ W i, (G.degree v : ℝ) ^ p :=
    (sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ by positivity).trans_eq (sum_biUnion hW_disj)
  obtain ⟨i, _, hi_ge⟩ :
      ∃ i ∈ range t, (n : ℝ) ^ p / (t : ℝ) ≤ ∑ v ∈ W i, (G.degree v : ℝ) ^ p := by
    by_contra! hall; have hlt := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega)) hall
    rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ ht_pos.ne'] at hlt; linarith
  have hWi_ne : (W i).Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty.mp hemp, sum_empty] at hi_ge
    linarith [div_pos (Real.rpow_pos_of_pos hn_pos p) ht_pos]
  set M : ℝ := (2 : ℝ) ^ i * (n : ℝ) ^ (1 / (ℓ : ℝ) + ε)
  have hM_ge : (n : ℝ) ^ (1 / (ℓ : ℝ) + ε) ≤ M := by
    simpa only [M, one_mul] using
      mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 2 ^ i) hbase_pos.le
  have hM_pos : 0 < M := lt_of_lt_of_le hbase_pos hM_ge
  have hWi_sub : W i ⊆ leftPart n := fun _ hv ↦ (mem_girthMidLeft_iff.mp (mem_filter.mp hv).1).1
  have hdisj : Disjoint (W i) (rightPart n) := (disjoint_leftPart_rightPart n).mono_left hWi_sub
  let Hi := graphBipartiteSubgraph G (W i) (rightPart n); set E : ℝ := (#Hi.edgeFinset : ℝ)
  have hE_eq : E = ∑ v ∈ W i, (G.degree v : ℝ) := by
    dsimp only [E]
    exact_mod_cast (by
      rw [← SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges
        (isBipartiteWith_graphBipartiteSubgraph G hdisj)]
      exact sum_congr rfl fun v hv ↦
        degree_graphBipartiteSubgraph_eq_of_isBipartiteWith hbip' hWi_sub hv :
      #Hi.edgeFinset = ∑ v ∈ W i, G.degree v)
  have hE_lb1 : (#(W i) : ℝ) * M ≤ E := by
    rw [hE_eq, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum fun _ hv ↦ (mem_filter.mp hv).2.1
  have hE_lb2 : (n : ℝ) ^ p / ((2 : ℝ) ^ (p - 1) * (t : ℝ) * M ^ (p - 1)) ≤ E := by
    have hdeg_le : ∑ v ∈ W i, (G.degree v : ℝ) ^ p ≤ E * (2 * M) ^ (p - 1) := by
      rw [hE_eq, sum_mul]
      refine sum_le_sum fun v hv ↦ rpow_le_mul_pow_sub_one (Nat.cast_nonneg _) ?_ hp_gt1
      have h := (mem_filter.mp hv).2.2; rw [pow_succ'] at h; simpa only [M, mul_assoc] using h.le
    have hdiv := (div_le_iff₀
      (Real.rpow_pos_of_pos (by positivity : 0 < 2 * M) (p - 1))).mpr (hi_ge.trans hdeg_le)
    rw [Real.mul_rpow (by norm_num) hM_pos.le, div_div] at hdiv
    simpa [mul_comm, mul_left_comm, mul_assoc] using hdiv
  have hE_pos : 0 < E := lt_of_lt_of_le (by positivity) hE_lb2
  have hE_gt_16n : 16 * (n : ℝ) < E := by
    obtain ⟨v₀, hv₀⟩ := hWi_ne
    have hM_lt : M < (n : ℝ) ^ (1 - ε) :=
      (mem_filter.mp hv₀).2.1.trans_lt (mem_girthMidLeft_iff.mp (mem_filter.mp hv₀).1).2.2
    have hM_le : M ^ (p - 1) ≤ (n : ℝ) ^ ((1 - ε) * (p - 1)) :=
      (Real.rpow_le_rpow hM_pos.le hM_lt.le (sub_nonneg.mpr hp_gt1.le)).trans_eq
        (Real.rpow_mul hn_pos.le _ _).symm
    have h1 := (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hM_le (by positivity : 0 ≤ (2 : ℝ) ^ (p - 1) * t))).trans hE_lb2
    rw [show (n : ℝ) ^ p = (n : ℝ) * (n : ℝ) ^ ((p - 1) * ε) * (n : ℝ) ^ ((1 - ε) * (p - 1)) by
        rw [mul_assoc, ← Real.rpow_add hn_pos, ← Real.rpow_one_add' hn_pos.le (by linarith)]
        congr 1; ring,
      mul_div_mul_right _ _ (by positivity : (n : ℝ) ^ ((1 - ε) * (p - 1)) ≠ 0), mul_div_assoc]
      at h1
    have hgt16 : 16 < (n : ℝ) ^ ((p - 1) * ε) / ((2 : ℝ) ^ (p - 1) * (t : ℝ)) := by
      rw [lt_div_iff₀ (by positivity)]; linarith [hn_e1]
    linarith [mul_lt_mul_of_pos_left hgt16 hn_pos]
  set α₁ : ℝ := (1 : ℝ) / 2 + 1 / (2 * (ℓ : ℝ)); set α₂ : ℝ := (1 : ℝ) / 2 - 1 / (2 * (ℓ : ℝ))
  have hα₁_pos : 0 < α₁ := by positivity
  have hα₂_pos : 0 < α₂ := by
    dsimp only [α₂]; linarith [one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2)
      (by linarith [show (3 : ℝ) ≤ (ℓ : ℝ) by exact_mod_cast hℓ] : (2 : ℝ) < 2 * ℓ)]
  have hWi_pos : (0 : ℝ) < (#(W i) : ℝ) := Nat.cast_pos.mpr hWi_ne.card_pos
  have hE_gt_8prod : 8 * ((#(W i) : ℝ) * (n : ℝ)) ^ α₁ < E := by
    set B : ℝ := (2 : ℝ) ^ (p - 1) * (t : ℝ); have hB_pos : 0 < B := by positivity
    have hℓ_sub_ne : (ℓ : ℝ) - 1 ≠ 0 := by linarith [show (3 : ℝ) ≤ (ℓ : ℝ) by exact_mod_cast hℓ]
    have hcomb : ((#(W i) : ℝ) * M) ^ α₁ * ((n : ℝ) ^ p / (B * M ^ (p - 1))) ^ α₂ ≤ E := by
      conv_rhs => rw [← Real.rpow_one E, show (1 : ℝ) = α₁ + α₂ by dsimp only [α₁, α₂]; ring,
        Real.rpow_add hE_pos]
      exact mul_le_mul (Real.rpow_le_rpow (mul_nonneg hWi_pos.le hM_pos.le) hE_lb1 hα₁_pos.le)
        (Real.rpow_le_rpow (by positivity) hE_lb2 hα₂_pos.le)
        (Real.rpow_nonneg (by positivity) _) (by positivity)
    have hsimp : ((#(W i) : ℝ) * M) ^ α₁ * ((n : ℝ) ^ p / (B * M ^ (p - 1))) ^ α₂ =
        (#(W i) : ℝ) ^ α₁ * M ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) / B ^ α₂ := by
      have hexp_M : α₁ - (p - 1) * α₂ = (1 : ℝ) / 2 := by
        dsimp only [α₁, α₂]; rw [hp_sub1, hcast]; field_simp [hℓ_pos.ne', hℓ_sub_ne]; ring
      have hexp_n : p * α₂ = (1 : ℝ) / 2 := by
        rw [show p = (ℓ : ℝ) / ((ℓ : ℝ) - 1) by dsimp only [p]; rw [hcast]]; dsimp only [α₂]
        field_simp [hℓ_pos.ne', hℓ_sub_ne]
      rw [Real.mul_rpow hWi_pos.le hM_pos.le, Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow hB_pos.le (by positivity), ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_mul hM_pos.le, hexp_n,
        show M ^ ((1 : ℝ) / 2) = M ^ α₁ / M ^ ((p - 1) * α₂) by rw [← Real.rpow_sub hM_pos, hexp_M]]
      simp only [div_eq_mul_inv, mul_inv]; ring
    have hMn_ge : (n : ℝ) ^ α₁ * (n : ℝ) ^ (ε / 2) ≤ M ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) :=
      (by rw [← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
          congr 1; dsimp only [α₁]; ring :
        (n : ℝ) ^ α₁ * (n : ℝ) ^ (ε / 2) =
          ((n : ℝ) ^ (1 / (ℓ : ℝ) + ε)) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2)).symm ▸
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hM_ge (by positivity))
          (by positivity)
    have hlow : ((#(W i) : ℝ) * (n : ℝ)) ^ α₁ * ((n : ℝ) ^ (ε / 2) / B ^ α₂) ≤ E := by
      rw [hsimp] at hcomb; refine (?_ : _ ≤ _).trans hcomb
      rw [Real.mul_rpow hWi_pos.le hn_pos.le, mul_div_assoc', mul_assoc, mul_assoc]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hMn_ge (by positivity)) (by positivity)
    have hgt8 : 8 < (n : ℝ) ^ (ε / 2) / B ^ α₂ := by
      rw [lt_div_iff₀ (by positivity)]
      have hB_le : B ^ α₂ ≤ B := by
        conv_rhs => rw [← Real.rpow_one B]
        exact Real.rpow_le_rpow_of_exponent_le (one_le_mul_of_one_le_of_one_le
          (Real.one_le_rpow (by norm_num) (sub_nonneg.mpr hp_gt1.le)) (by exact_mod_cast ht1))
          (by dsimp only [α₂]; linarith [show (0 : ℝ) < 1 / (2 * (ℓ : ℝ)) by positivity])
      linarith [hn_e2]
    rw [mul_comm] at hlow
    linarith [mul_lt_mul_of_pos_left hgt8 (Real.rpow_pos_of_pos (mul_pos hWi_pos hn_pos) α₁)]
  have hWi_le_n : #(W i) ≤ n := (card_le_card hWi_sub).trans (by rw [card_leftPart])
  have hnv := (thm_nv05_c2k_zaran (isBipartiteWith_graphBipartiteSubgraph G hdisj)
    (by omega : 2 ≤ ℓ) (isEvenCycleFreeUpTo_of_le (graphBipartiteSubgraph_le G _ _) hfree)).2.2.1
    hWi_ne.card_pos (by rw [card_rightPart]; exact hWi_le_n)
  rw [card_rightPart] at hnv
  have hWi_le_nR : (#(W i) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hWi_le_n
  change E ≤ 4 * (((#(W i) : ℝ) * (n : ℝ)) ^ α₁ + (n : ℝ) + (#(W i) : ℝ)) at hnv; linarith

/-! ### 3. Core degree bounds, `CLAIM:graph-critical-cycle-max-deg`, and `CLAIM:even-cycle-hom-H` -/

private lemma map_degree_apply {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V ↪ W) [DecidableRel (G.map f).Adj] (v : V) :
    (G.map f).degree (f v) = G.degree v := by
  classical
  rw [← (G.map f).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  refine (card_bij (fun u _ ↦ f u) (fun u hu ↦ ((G.map f).mem_neighborFinset (f v) (f u)).mpr
      (SimpleGraph.map_adj_apply.mpr ((G.mem_neighborFinset v u).mp hu)))
    (fun _ _ _ _ h ↦ f.injective h) fun w hw ↦ ?_).symm
  rcases (SimpleGraph.map_adj f G (f v) w).mp (((G.map f).mem_neighborFinset (f v) w).mp hw) with
    ⟨_, v', hadj, hu', rfl⟩
  obtain rfl := f.injective hu'; exact ⟨v', (G.mem_neighborFinset _ v').mpr hadj, rfl⟩

private lemma isBipartiteWith_map_sumComm {n : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)}
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) :
    (G.map (Equiv.sumComm (Fin n) (Fin n)).toEmbedding).IsBipartiteWith
      (Set.range Sum.inl) (Set.range Sum.inr) := by
  refine ⟨Set.disjoint_left.mpr (by rintro _ ⟨a, rfl⟩ ⟨b, h⟩; exact nomatch h), fun x y hadj ↦ ?_⟩
  rcases (SimpleGraph.map_adj (Equiv.sumComm (Fin n) (Fin n)).toEmbedding G x y).mp hadj with
    ⟨_, _, huv, rfl, rfl⟩
  rcases hbip.mem_of_adj huv with ⟨⟨i, hiu⟩, ⟨j, hjv⟩⟩ | ⟨⟨i, hiu⟩, ⟨j, hjv⟩⟩ <;>
    [exact Or.inr ⟨⟨i, by simp [← hiu]⟩, ⟨j, by simp [← hjv]⟩⟩;
      exact Or.inl ⟨⟨i, by simp [← hiu]⟩, ⟨j, by simp [← hjv]⟩⟩]

private lemma sum_girthHighRight_le {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : 1 / (ℓ : ℝ) + ε < ((ℓ : ℝ) - 1) / ((ℓ : ℝ) + 1)) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G.Adj],
      G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) → IsEvenCycleFreeUpTo ℓ G →
      ∑ v ∈ girthHighRight G ℓ ε,
        ((girthLeftTrimmedGraph G ℓ ε).degree v : ℝ) ^ ((ℓ : ℝ) / ((ℓ - 1 : ℕ) : ℝ)) ≤
        13 * (n : ℝ) ^ ((ℓ : ℝ) / ((ℓ - 1 : ℕ) : ℝ)) := by
  filter_upwards [claim_girth_U1 hℓ hε1, claim_girth_U2 hℓ hε0] with n hU1 hU2 G _ hbip hfree
  classical
  let e := Equiv.sumComm (Fin n) (Fin n); let G₁ := girthLeftTrimmedGraph G ℓ ε
  let G₁' := G₁.map e.toEmbedding; have hG₁_le : G₁ ≤ G := graphBipartiteSubgraph_le G _ _
  have h1 := hU1 G₁' (isBipartiteWith_map_sumComm (n := n)
    ⟨hbip.disjoint, fun _ _ h ↦ hbip.mem_of_adj (hG₁_le h)⟩)
    (isEvenCycleFreeUpTo_map e.toEmbedding (isEvenCycleFreeUpTo_of_le hG₁_le hfree))
  have h2 := hU2 G₁' (isBipartiteWith_map_sumComm (n := n)
    ⟨hbip.disjoint, fun _ _ h ↦ hbip.mem_of_adj (hG₁_le h)⟩)
    (isEvenCycleFreeUpTo_map e.toEmbedding (isEvenCycleFreeUpTo_of_le hG₁_le hfree))
  have hdisj : Disjoint (girthHighLeft G₁' ε) (girthMidLeft G₁' ℓ ε) := Finset.disjoint_left.mpr
    fun _ v1 v2 ↦ not_lt_of_ge (mem_girthHighLeft_iff.mp v1).2 (mem_girthMidLeft_iff.mp v2).2.2
  have hmap_sub : (girthHighRight G ℓ ε).map e.toEmbedding ⊆
      girthHighLeft G₁' ε ∪ girthMidLeft G₁' ℓ ε := fun _ hw ↦ by
    rcases mem_map.mp hw with ⟨v, hv, rfl⟩
    rcases mem_girthHighRight_iff.mp hv with ⟨hvR, hdeg⟩
    have hevL : e v ∈ leftPart n := by
      rcases mem_rightPart_iff.mp hvR with ⟨j, rfl⟩; simp [e]
    have hdeg' : G₁'.degree (e v) = G₁.degree v := map_degree_apply G₁ e.toEmbedding v
    rw [mem_union]; by_cases hhi : (n : ℝ) ^ (1 - ε) ≤ (G₁'.degree (e v) : ℝ)
    · exact Or.inl (mem_girthHighLeft_iff.mpr ⟨hevL, hhi⟩)
    · exact Or.inr (mem_girthMidLeft_iff.mpr ⟨hevL, hdeg' ▸ hdeg, not_le.mp hhi⟩)
  calc ∑ v ∈ girthHighRight G ℓ ε, (G₁.degree v : ℝ) ^ ((ℓ : ℝ) / ((ℓ - 1 : ℕ) : ℝ))
      = ∑ w ∈ (girthHighRight G ℓ ε).map e.toEmbedding,
          (G₁'.degree w : ℝ) ^ ((ℓ : ℝ) / ((ℓ - 1 : ℕ) : ℝ)) := by
        rw [sum_map]; exact sum_congr rfl fun v _ ↦ by rw [map_degree_apply G₁ e.toEmbedding v]
    _ ≤ ∑ v ∈ girthHighLeft G₁' ε ∪ girthMidLeft G₁' ℓ ε,
          (G₁'.degree v : ℝ) ^ ((ℓ : ℝ) / ((ℓ - 1 : ℕ) : ℝ)) :=
        sum_le_sum_of_subset_of_nonneg hmap_sub fun _ _ _ ↦ by positivity
    _ ≤ 13 * (n : ℝ) ^ ((ℓ : ℝ) / ((ℓ - 1 : ℕ) : ℝ)) := by rw [sum_union hdisj]; linarith

private lemma degree_le_of_graphBipartiteSubgraph {n : ℕ} {G : SimpleGraph (Fin n ⊕ Fin n)}
    [DecidableRel G.Adj] {A B : Finset (Fin n ⊕ Fin n)} {v : Fin n ⊕ Fin n} :
    (graphBipartiteSubgraph G A B).degree v ≤ G.degree v := by
  classical
  rw [← (graphBipartiteSubgraph G A B).card_neighborFinset_eq_degree,
    ← G.card_neighborFinset_eq_degree]
  exact card_le_card fun w hw ↦ (G.mem_neighborFinset v w).mpr <| (graphBipartiteSubgraph_le G A B)
    (((graphBipartiteSubgraph G A B).mem_neighborFinset v w).mp hw)

/-- Maximum degree upper bound for the trimmed core `girthCoreGraph G ℓ ε` (`arXiv-version.tex`,
line 1517): every vertex has degree at most `n ^ (1 / ℓ + ε)`. -/
lemma girthCoreGraph_degree_le {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n))
    [DecidableRel G.Adj] {ℓ : ℕ} {ε : ℝ} (hn : 1 ≤ n) (v : Fin n ⊕ Fin n) :
    ((girthCoreGraph G ℓ ε).degree v : ℝ) ≤ (n : ℝ) ^ (1 / (ℓ : ℝ) + ε) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set V₁' := girthLowLeft G ℓ ε; set V₂' := girthLowRight G ℓ ε; set H := girthCoreGraph G ℓ ε
  by_cases hv1 : v ∈ V₁'
  · exact (Nat.cast_le.mpr (degree_le_of_graphBipartiteSubgraph (G := G) (A := V₁')
      (B := V₂'))).trans (girthLowLeft_degree_lt hv1).le
  · by_cases hv2 : v ∈ V₂'
    · have hvR := (mem_sdiff.mp hv2).1
      have hlt : ((girthLeftTrimmedGraph G ℓ ε).degree v : ℝ) < (n : ℝ) ^ (1 / (ℓ : ℝ) + ε) := by
        by_contra! hge
        exact (mem_sdiff.mp hv2).2 (mem_girthHighRight_iff.mpr ⟨hvR, hge⟩)
      have hH : H.degree v ≤ (girthLeftTrimmedGraph G ℓ ε).degree v := by
        rw [← H.card_neighborFinset_eq_degree,
          ← (girthLeftTrimmedGraph G ℓ ε).card_neighborFinset_eq_degree]
        refine card_le_card fun w hw ↦ ?_
        rcases graphBipartiteSubgraph_adj.mp ((H.mem_neighborFinset v w).mp hw) with
          ⟨hadj, ⟨hv_in, _⟩ | ⟨_, hw_in⟩⟩
        · exact False.elim (hv1 hv_in)
        · exact ((girthLeftTrimmedGraph G ℓ ε).mem_neighborFinset v w).mpr
            (graphBipartiteSubgraph_adj.mpr ⟨hadj, Or.inr ⟨hvR, hw_in⟩⟩)
      exact (Nat.cast_le.mpr hH).trans hlt.le
    · have h0 : H.degree v = 0 := by
        rw [← H.card_neighborFinset_eq_degree, card_eq_zero, eq_empty_iff_forall_notMem]
        intro w hw; rcases graphBipartiteSubgraph_adj.mp ((H.mem_neighborFinset v w).mp hw) with
          ⟨_, ⟨hv_in, _⟩ | ⟨hv_in, _⟩⟩ <;> [exact hv1 hv_in; exact hv2 hv_in]
      rw [h0, Nat.cast_zero]; positivity

private lemma claim_graph_critical_cycle_max_deg_strong {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : 1 / (ℓ : ℝ) + ε < ((ℓ : ℝ) - 1) / ((ℓ : ℝ) + 1)) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G.Adj],
      G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) → IsEvenCycleFreeUpTo ℓ G →
      let p : ℝ := (ℓ : ℝ) / ((ℓ - 1 : ℕ) : ℝ)
      52 * (2 : ℝ) ^ p * (n : ℝ) ^ p ≤ G.degreePower p →
      ∑ v ∈ rightPart n, (G.degree v : ℝ) ^ p ≤ ∑ v ∈ leftPart n, (G.degree v : ℝ) ^ p →
      8 * (n : ℝ) ^ p ≤ ∑ v ∈ girthLowLeft G ℓ ε, ((girthCoreGraph G ℓ ε).degree v : ℝ) ^ p ∧
        ∑ v ∈ girthLowLeft G ℓ ε, ((girthCoreGraph G ℓ ε).degree v : ℝ) ^ p ≤
          (girthCoreGraph G ℓ ε).degreePower p := by
  filter_upwards [claim_girth_U1 hℓ hε1, claim_girth_U2 hℓ hε0,
    sum_girthHighRight_le hℓ hε0 hε1, eventually_ge_atTop 1] with
      n hU1 hU2 hUtilde hn1 G _ hbip hfree p hGnorm hside
  classical
  have hp_gt1 : 1 < p := by
    dsimp only [p]; rw [one_lt_div (by exact_mod_cast (by omega : 0 < ℓ - 1))]
    exact_mod_cast (by omega : ℓ - 1 < ℓ)
  have hp_pos : 0 < p := zero_lt_one.trans hp_gt1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  set U₁ := girthHighLeft G ε; set U₂ := girthMidLeft G ℓ ε; set V₁' := girthLowLeft G ℓ ε
  set G₁ := girthLeftTrimmedGraph G ℓ ε; set Ũ := girthHighRight G ℓ ε
  set V₂' := girthLowRight G ℓ ε; let G₂ := graphBipartiteSubgraph G V₁' Ũ
  set H := girthCoreGraph G ℓ ε; have hbip' := isBipartiteWith_parts_iff.mp hbip
  have hG_part : G.degreePower p =
      ∑ v ∈ leftPart n, (G.degree v : ℝ) ^ p + ∑ v ∈ rightPart n, (G.degree v : ℝ) ^ p := by
    rw [SimpleGraph.degreePower_def, ← sum_union (disjoint_leftPart_rightPart n),
      leftPart_union_rightPart n]
  have hV₁'_eq : ∑ v ∈ V₁', (G.degree v : ℝ) ^ p =
      ∑ v ∈ leftPart n, (G.degree v : ℝ) ^ p -
        (∑ v ∈ U₁, (G.degree v : ℝ) ^ p + ∑ v ∈ U₂, (G.degree v : ℝ) ^ p) := by
    rw [← sum_union (Finset.disjoint_left.mpr fun _ v1 v2 ↦
      not_lt_of_ge (mem_girthHighLeft_iff.mp v1).2 (mem_girthMidLeft_iff.mp v2).2.2),
      eq_sub_iff_add_eq]
    exact sum_sdiff (f := fun v ↦ (G.degree v : ℝ) ^ p) (union_subset
      (fun _ hv ↦ (mem_girthHighLeft_iff.mp hv).1) (fun _ hv ↦ (mem_girthMidLeft_iff.mp hv).1))
  have h1 := hU1 G hbip hfree; have h2 := hU2 G hbip hfree
  have h2p_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ p :=
    (Real.rpow_one (2 : ℝ)).symm.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp_gt1.le)
  have hV₁'_ge : 13 * (2 : ℝ) ^ p * (n : ℝ) ^ p ≤ ∑ v ∈ V₁', (G.degree v : ℝ) ^ p := by
    have := mul_le_mul_of_nonneg_right (by linarith : 13 ≤ 13 * (2 : ℝ) ^ p)
      (by positivity : 0 ≤ (n : ℝ) ^ p)
    linarith
  have hV₁'_sub : V₁' ⊆ leftPart n := sdiff_subset
  have hŨ_sub : Ũ ⊆ rightPart n := filter_subset _ _
  have hdisj_G₂ : Disjoint V₁' Ũ := (disjoint_leftPart_rightPart n).mono hV₁'_sub hŨ_sub
  have hdisj_G₁ : Disjoint V₁' (rightPart n) := (disjoint_leftPart_rightPart n).mono_left hV₁'_sub
  have hdisj_H : Disjoint V₁' V₂' := (disjoint_leftPart_rightPart n).mono hV₁'_sub sdiff_subset
  have hdeg_split : ∀ v ∈ V₁', G.degree v = G₂.degree v + H.degree v := fun v hv ↦ by
    rw [← degree_graphBipartiteSubgraph_eq_of_isBipartiteWith hbip' hV₁'_sub hv,
      ← (graphBipartiteSubgraph G V₁' (rightPart n)).card_neighborFinset_eq_degree,
      ← G₂.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
    change #((graphBipartiteSubgraph G V₁' (rightPart n)).neighborFinset v) =
      #(G₂.neighborFinset v) + #((graphBipartiteSubgraph G V₁' V₂').neighborFinset v)
    rw [neighborFinset_graphBipartiteSubgraph_left G hdisj_G₁ hv,
      neighborFinset_graphBipartiteSubgraph_left G hdisj_G₂ hv,
      neighborFinset_graphBipartiteSubgraph_left G hdisj_H hv, ← card_union_of_disjoint
        (Finset.disjoint_left.mpr fun _ h1 h2 ↦
          (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1)]
    congr 1; ext w; simp only [mem_union, mem_filter]
    exact ⟨fun ⟨hR, ha⟩ ↦
        if hw : w ∈ Ũ then Or.inl ⟨hw, ha⟩ else Or.inr ⟨mem_sdiff.mpr ⟨hR, hw⟩, ha⟩,
      by rintro (⟨h, ha⟩ | ⟨h, ha⟩) <;> [exact ⟨hŨ_sub h, ha⟩; exact ⟨(mem_sdiff.mp h).1, ha⟩]⟩
  have hG₂_sum : ∑ v ∈ V₁', (G₂.degree v : ℝ) ^ p ≤ 13 * (n : ℝ) ^ p := by
    have hdeg_sum_eq : ∑ v ∈ V₁', (G₂.degree v : ℝ) = ∑ u ∈ Ũ, (G₁.degree u : ℝ) := by
      exact_mod_cast (by
        rw [SimpleGraph.isBipartiteWith_sum_degrees_eq
          (isBipartiteWith_graphBipartiteSubgraph G hdisj_G₂)]
        exact sum_congr rfl fun u hu ↦ by
          change G₂.degree u = (graphBipartiteSubgraph G V₁' (rightPart n)).degree u
          rw [← G₂.card_neighborFinset_eq_degree,
            ← (graphBipartiteSubgraph G V₁' (rightPart n)).card_neighborFinset_eq_degree,
            neighborFinset_graphBipartiteSubgraph_right G hdisj_G₂ hu,
            neighborFinset_graphBipartiteSubgraph_right G hdisj_G₁ (hŨ_sub hu)] :
        ∑ v ∈ V₁', G₂.degree v = ∑ u ∈ Ũ, G₁.degree u)
    calc ∑ v ∈ V₁', (G₂.degree v : ℝ) ^ p
        ≤ ∑ v ∈ V₁', (G₂.degree v : ℝ) * ((n : ℝ) ^ (1 / (ℓ : ℝ) + ε)) ^ (p - 1) :=
          sum_le_sum fun v hv ↦ rpow_le_mul_pow_sub_one (Nat.cast_nonneg _)
            ((Nat.cast_le.mpr (degree_le_of_graphBipartiteSubgraph (G := G) (A := V₁')
              (B := Ũ))).trans (girthLowLeft_degree_lt hv).le) hp_gt1
      _ = ∑ u ∈ Ũ, (G₁.degree u : ℝ) * ((n : ℝ) ^ (1 / (ℓ : ℝ) + ε)) ^ (p - 1) := by
          rw [← sum_mul, hdeg_sum_eq, sum_mul]
      _ ≤ ∑ u ∈ Ũ, (G₁.degree u : ℝ) ^ p := sum_le_sum fun u hu ↦ by
          have hupos : 0 < (G₁.degree u : ℝ) :=
            lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) (mem_girthHighRight_iff.mp hu).2
          conv_rhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add hupos, Real.rpow_one]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.rpow_pos_of_pos hn_pos _).le
            (mem_girthHighRight_iff.mp hu).2 (sub_nonneg.mpr hp_gt1.le)) hupos.le
      _ ≤ 13 * (n : ℝ) ^ p := hUtilde G hbip hfree
  refine ⟨?_, ?_⟩
  · have hmink := Finset.rpow_sum_add_le_of_nonneg V₁'
      (fun v _ ↦ Nat.cast_nonneg (G₂.degree v)) (fun v _ ↦ Nat.cast_nonneg (H.degree v)) hp_gt1.le
    rw [show ∑ v ∈ V₁', ((G₂.degree v : ℝ) + (H.degree v : ℝ)) ^ p = ∑ v ∈ V₁', (G.degree v : ℝ) ^ p
      from sum_congr rfl fun v hv ↦ by rw [← Nat.cast_add, ← hdeg_split v hv]] at hmink
    have hL_lb :
        2 * (13 * (n : ℝ) ^ p) ^ (1 / p) ≤ (∑ v ∈ V₁', (G.degree v : ℝ) ^ p) ^ (1 / p) :=
      (by rw [show 13 * (2 : ℝ) ^ p * (n : ℝ) ^ p = (2 : ℝ) ^ p * (13 * (n : ℝ) ^ p) by ring,
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
          mul_one_div_cancel hp_pos.ne', Real.rpow_one] :
        (13 * (2 : ℝ) ^ p * (n : ℝ) ^ p) ^ (1 / p) = 2 * (13 * (n : ℝ) ^ p) ^ (1 / p)).symm ▸
        Real.rpow_le_rpow (by positivity) hV₁'_ge (by positivity)
    have hG₂_ub : (∑ v ∈ V₁', (G₂.degree v : ℝ) ^ p) ^ (1 / p) ≤ (13 * (n : ℝ) ^ p) ^ (1 / p) :=
      Real.rpow_le_rpow (sum_nonneg fun _ _ ↦ by positivity) hG₂_sum (by positivity)
    have hH_ge13 := Real.rpow_le_rpow (by positivity)
      (by linarith : (13 * (n : ℝ) ^ p) ^ (1 / p) ≤ (∑ v ∈ V₁', (H.degree v : ℝ) ^ p) ^ (1 / p))
      hp_pos.le
    rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (sum_nonneg fun _ _ ↦ by positivity),
      one_div_mul_cancel hp_pos.ne', Real.rpow_one, Real.rpow_one] at hH_ge13
    exact (mul_le_mul_of_nonneg_right (by norm_num : (8 : ℝ) ≤ 13) (by positivity)).trans hH_ge13
  · rw [SimpleGraph.degreePower_def]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ V₁') fun _ _ _ ↦ by positivity

/-- Claim 6.3 (`arXiv-version.tex`, lines
1519–1533): under `(52 * 2^p) * n^p ≤ G.degreePower p` on an `n × n` `C_{≤ 2ℓ}`-free bipartite
graph with left part dominating right part, `4 * n^p ≤ ∑ v ∈ girthLowLeft G ℓ ε, d_H(v)^p`. -/
theorem claim_graph_critical_cycle_max_deg {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : 1 / (ℓ : ℝ) + ε < ((ℓ : ℝ) - 1) / ((ℓ : ℝ) + 1)) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G.Adj],
      G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) → IsEvenCycleFreeUpTo ℓ G →
      let p : ℝ := (ℓ : ℝ) / ((ℓ - 1 : ℕ) : ℝ)
      52 * (2 : ℝ) ^ p * (n : ℝ) ^ p ≤ G.degreePower p →
      ∑ v ∈ rightPart n, (G.degree v : ℝ) ^ p ≤ ∑ v ∈ leftPart n, (G.degree v : ℝ) ^ p →
      4 * (n : ℝ) ^ p ≤ ∑ v ∈ girthLowLeft G ℓ ε, ((girthCoreGraph G ℓ ε).degree v : ℝ) ^ p ∧
        ∑ v ∈ girthLowLeft G ℓ ε, ((girthCoreGraph G ℓ ε).degree v : ℝ) ^ p ≤
          (girthCoreGraph G ℓ ε).degreePower p := by
  filter_upwards [claim_graph_critical_cycle_max_deg_strong hℓ hε0 hε1] with
    n hn G _ hbip hfree p hGnorm hside
  have h := hn G hbip hfree hGnorm hside
  exact ⟨by linarith [show (0 : ℝ) ≤ (n : ℝ) ^ p by positivity], h.2⟩

/-- Claim 6.4 (`arXiv-version.tex`, lines 1535–1559): under the
hypotheses of `claim_graph_critical_cycle_max_deg`, `4 ^ (ℓ - 1) * n ^ 2 ≤ H.adjWalkCount ℓ`. -/
theorem claim_even_cycle_hom_H {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : 1 / (ℓ : ℝ) + ε < ((ℓ : ℝ) - 1) / ((ℓ : ℝ) + 1)) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n ⊕ Fin n)) [DecidableRel G.Adj],
      G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) → IsEvenCycleFreeUpTo ℓ G →
      let p : ℝ := (ℓ : ℝ) / ((ℓ - 1 : ℕ) : ℝ)
      52 * (2 : ℝ) ^ p * (n : ℝ) ^ p ≤ G.degreePower p →
      ∑ v ∈ rightPart n, (G.degree v : ℝ) ^ p ≤ ∑ v ∈ leftPart n, (G.degree v : ℝ) ^ p →
      (4 : ℝ) ^ (ℓ - 1) * (n : ℝ) ^ 2 ≤ ((girthCoreGraph G ℓ ε).adjWalkCount ℓ : ℝ) := by
  filter_upwards [claim_graph_critical_cycle_max_deg_strong hℓ hε0 hε1,
    eventually_ge_atTop 1] with n hn hn1 G _ hbip hfree p hGnorm hside
  classical
  have hneV : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, hn1⟩⟩; set H := girthCoreGraph G ℓ ε
  have hH_norm : 8 * (n : ℝ) ^ p ≤ H.degreePower p :=
    (hn G hbip hfree hGnorm hside).1.trans (hn G hbip hfree hGnorm hside).2
  have hV_eq : (Fintype.card (Fin n ⊕ Fin n) : ℝ) = 2 * (n : ℝ) := by simp [two_mul]
  have hV_pos : (0 : ℝ) < (Fintype.card (Fin n ⊕ Fin n) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hℓm1_pos : (0 : ℝ) < ((ℓ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < ℓ - 1)
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hp_le : p ≤ 3 / 2 := by
    dsimp only [p]; rw [div_le_div_iff₀ hℓm1_pos (by norm_num),
      Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]
    linarith [show (3 : ℝ) ≤ (ℓ : ℝ) by exact_mod_cast hℓ]
  have hpm := Finset.rpow_sum_div_card_le
    (univ_nonempty : (univ : Finset (Fin n ⊕ Fin n)).Nonempty)
    (fun v _ ↦ Nat.cast_nonneg (H.degree v)) hp_pos hp_le
  simp only [card_univ, ← SimpleGraph.degreePower_def] at hpm
  have hw4 : (H.degreePower (3 / 2) / (Fintype.card (Fin n ⊕ Fin n) : ℝ)) ^ (1 / (3 / 2 : ℝ)) ≤
      ((H.adjWalkCount 3 : ℝ) / (Fintype.card (Fin n ⊕ Fin n) : ℝ)) ^ ((1 : ℝ) / (3 : ℕ)) := by
    have h1 : (H.degreePower (3 / 2) / (Fintype.card (Fin n ⊕ Fin n) : ℝ)) ^ (2 : ℝ) ≤
        (H.adjWalkCount 3 : ℝ) / (Fintype.card (Fin n ⊕ Fin n) : ℝ) := by
      rw [Real.div_rpow (SimpleGraph.degreePower_nonneg _ _) hV_pos.le, Real.rpow_two,
        Real.rpow_two, div_le_div_iff₀ (by positivity) hV_pos]
      have hp4 := prop_w4_three_halves_norm H; rw [div_le_iff₀ hV_pos] at hp4
      nlinarith [mul_le_mul_of_nonneg_right hp4 hV_pos.le]
    have h1' := Real.rpow_le_rpow (Real.rpow_nonneg
      (div_nonneg (SimpleGraph.degreePower_nonneg _ _) hV_pos.le) _) h1
      (by positivity : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_mul (div_nonneg (SimpleGraph.degreePower_nonneg _ _) hV_pos.le),
      show (2 : ℝ) * (1 / 3) = 1 / (3 / 2 : ℝ) by norm_num] at h1'
    simpa only [Nat.cast_ofNat] using h1'
  have hpowℓ := Real.rpow_le_rpow
    (Real.rpow_nonneg (div_nonneg (SimpleGraph.degreePower_nonneg _ _) hV_pos.le) _)
    ((hpm.trans hw4).trans (thm_path_hom H (by omega : 1 ≤ 3) hℓ (Or.inr (by decide : Odd 3))))
    hℓ_pos.le
  rw [← Real.rpow_mul (div_nonneg (SimpleGraph.degreePower_nonneg _ _) hV_pos.le),
    ← Real.rpow_mul (div_nonneg (Nat.cast_nonneg _) hV_pos.le), one_div_mul_cancel hℓ_pos.ne',
    Real.rpow_one, show (1 / p) * (ℓ : ℝ) = ((ℓ - 1 : ℕ) : ℝ) by
      dsimp only [p]; field_simp [hℓ_pos.ne', hℓm1_pos.ne'],
    Real.rpow_natCast, div_pow, hV_eq] at hpowℓ
  have hwalk_ge :
      (H.degreePower p) ^ (ℓ - 1) / (2 * (n : ℝ)) ^ (ℓ - 2) ≤ (H.adjWalkCount ℓ : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hpowℓ (by positivity : 0 ≤ 2 * (n : ℝ))
    rw [div_mul_cancel₀ _ (by positivity : (2 * (n : ℝ)) ≠ 0),
      show (2 * (n : ℝ)) ^ (ℓ - 1) = (2 * (n : ℝ)) ^ (ℓ - 2) * (2 * (n : ℝ)) by
        rw [← pow_succ, show ℓ - 2 + 1 = ℓ - 1 by omega],
      div_mul_eq_div_div, div_mul_cancel₀ _ (by positivity : (2 * (n : ℝ)) ≠ 0)] at hmul
    exact hmul
  have hlow : (4 : ℝ) ^ (ℓ - 1) * (n : ℝ) ^ 2 ≤
      (8 * (n : ℝ) ^ p) ^ (ℓ - 1) / (2 * (n : ℝ)) ^ (ℓ - 2) := by
    rw [mul_pow, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ p) (ℓ - 1),
      ← Real.rpow_mul (Nat.cast_nonneg n),
      show p * ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) by dsimp only [p]; field_simp [hℓm1_pos.ne'],
      Real.rpow_natCast, le_div_iff₀ (by positivity)]
    have h42 : (4 : ℝ) ^ (ℓ - 1) * (2 : ℝ) ^ (ℓ - 2) ≤ (8 : ℝ) ^ (ℓ - 1) :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega : ℓ - 2 ≤ ℓ - 1))
        (by positivity)).trans_eq (by rw [← mul_pow]; norm_num)
    calc (4 : ℝ) ^ (ℓ - 1) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (ℓ - 2) * (n : ℝ) ^ (ℓ - 2))
        = ((4 : ℝ) ^ (ℓ - 1) * (2 : ℝ) ^ (ℓ - 2)) * ((n : ℝ) ^ 2 * (n : ℝ) ^ (ℓ - 2)) := by ring
      _ ≤ (8 : ℝ) ^ (ℓ - 1) * (n : ℝ) ^ ℓ := by
          rw [← pow_add, show 2 + (ℓ - 2) = ℓ by omega]
          exact mul_le_mul_of_nonneg_right h42 (by positivity)
  exact hlow.trans ((div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hH_norm (ℓ - 1)) (by positivity)).trans hwalk_ge)

end Papers.arxiv_2411_15579
