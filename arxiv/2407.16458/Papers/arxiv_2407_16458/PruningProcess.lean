module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahar Diskin, Joshua Erde, Mihyun Kang,
   Michael Krivelevich, "Large Matchings and nearly Spanning, nearly Regular Subgraphs of Random
   Subgraphs", arXiv:2407.16458, https://arxiv.org/abs/2407.16458, DOI:
   https://doi.org/10.37236/14036. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Probability.Percolation.GraphPercolation
public import Papers.arxiv_2407_16458.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Iterative Vertex-Pruning Process and Hypercube Sphere Expansion (`arXiv:2407.16458`)

This module formalizes the iterative vertex-pruning process from Section 2.2 of
Diskin–Erde–Kang–Krivelevich (`arXiv:2407.16458`), defined generally for bond percolation
`G.bondOpenGraph ω` on any finite graph `G : SimpleGraph V`, together with its structural
properties and the hypercube distance-sphere lower bound:

1. **Pruning parameters**: `tau d = ⌊log d⌋` and `deltaStep d δ t = t * δ / tau d`.
2. **Pruning sets and subgraphs**: `pruneSet G d δ p ω t` ($A_t$), `pruneCumul G d δ p ω t`
   ($\bigcup_{i=1}^t A_i$), `pruneActive G d δ p ω t` ($V(H_t)$),
   `pruneSubgraph G d δ p ω t` ($H_t$), and `totalPruned G d δ p ω` ($A$), with full
   membership and induced-degree API.
3. **Observations (i) and (ii)**: pairwise disjointness (`pruneSet_disjoint`), stabilization
   after an empty step (`pruneSet_eq_empty_of_prev_empty`), and two-sided degree concentration
   on `H_τ` when `A_τ = ∅` (`degree_pruneSubgraph_tau_of_empty`).
4. **Hypercube sphere expansion and key lemma**: the general first-step neighbor lower bound
   (`exists_first_sphere_subset_of_mem_pruneSet`), the inductive sphere double-counting claim
   (`helping_claim_hypercube`, ), and the iterated distance-`(t - 1)`
   set in `A_1` (`key_lemma_hypercube`, ).

## Main declarations

* `Papers.arxiv_2407_16458.tau`
* `Papers.arxiv_2407_16458.deltaStep`
* `Papers.arxiv_2407_16458.pruneSet`
* `Papers.arxiv_2407_16458.pruneCumul`
* `Papers.arxiv_2407_16458.pruneActive`
* `Papers.arxiv_2407_16458.pruneSubgraph`
* `Papers.arxiv_2407_16458.totalPruned`
* `Papers.arxiv_2407_16458.pruneSet_disjoint`
* `Papers.arxiv_2407_16458.pruneSet_eq_empty_of_prev_empty`
* `Papers.arxiv_2407_16458.degree_pruneSubgraph_tau_of_empty`
* `Papers.arxiv_2407_16458.exists_first_sphere_subset_of_mem_pruneSet`
* `Papers.arxiv_2407_16458.helping_claim_hypercube`
* `Papers.arxiv_2407_16458.key_lemma_hypercube`

## Source correspondence

* `main.tex` (`arXiv:2407.16458`, Section 2.2):
  - Lines 134–147: `tau`, `deltaStep`, `pruneSet`, `pruneCumul`, `pruneActive`,
    `pruneSubgraph`, `totalPruned`, and `pruneSet_eq_empty_of_prev_empty`.
  - Observations (i)–(ii) (lines 149–154): `pruneSet_disjoint`,
    `degree_pruneSubgraph_tau_of_empty`.
  - Claim  (lines 177–189): `helping_claim_hypercube`.
  - Lemma  (lines 161–197): `exists_first_sphere_subset_of_mem_pruneSet`,
    `key_lemma_hypercube`.
-/

public section

namespace Papers.arxiv_2407_16458

open SimpleGraph unitInterval

/-! ### 1. Pruning Parameters -/

section Parameters

/-- Number of pruning iterations `τ(d) = ⌊log d⌋`. -/
noncomputable def tau (d : ℕ) : ℕ :=
  Nat.floor (Real.log (d : ℝ))

/-- Definitional expansion of `tau`. -/
theorem tau_def (d : ℕ) : tau d = Nat.floor (Real.log (d : ℝ)) := by rfl

/-- `tau d` is at most `Real.log d` for every `d : ℕ`. -/
theorem tau_le_log (d : ℕ) : (tau d : ℝ) ≤ Real.log (d : ℝ) := by
  rw [tau_def]
  rcases d with _ | d
  · simp
  · exact Nat.floor_le (Real.log_nonneg (by exact_mod_cast Nat.succ_pos d))

/-- `Real.log d` is strictly less than `tau d + 1`. -/
theorem log_lt_tau_add_one (d : ℕ) : Real.log (d : ℝ) < (tau d : ℝ) + 1 := by
  rw [tau_def]
  exact Nat.lt_floor_add_one (Real.log (d : ℝ))

/-- For positive `d`, `tau d + 1 ≤ d`. -/
theorem tau_add_one_le_of_pos {d : ℕ} (hd : 0 < d) : tau d + 1 ≤ d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h1 : (tau d : ℝ) ≤ Real.log (d : ℝ) := tau_le_log d
  have h2 : Real.log (d : ℝ) ≤ (d : ℝ) - 1 := Real.log_le_sub_one_of_pos hd_pos
  have h3 : ((tau d + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by
    push_cast
    linarith
  exact_mod_cast h3

/-- For `8 ≤ d`, `2 ≤ tau d`. -/
theorem two_le_tau_of_eight_le {d : ℕ} (hd : 8 ≤ d) : 2 ≤ tau d := by
  have hexp : Real.exp 2 < 8 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    nlinarith
  have hd_real : (8 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlt : (2 : ℝ) < Real.log (d : ℝ) :=
    (Real.lt_log_iff_exp_lt (by linarith)).mpr (hexp.trans_le hd_real)
  rw [tau_def]
  exact Nat.le_floor (by exact_mod_cast hlt.le)

/-- For `8 ≤ d`, `0 < tau d`. -/
theorem tau_pos_of_eight_le {d : ℕ} (hd : 8 ≤ d) : 0 < tau d :=
  lt_of_lt_of_le (by decide : 0 < 2) (two_le_tau_of_eight_le hd)

/-- Step tolerance `δ_t = t * δ / τ(d)`. -/
noncomputable def deltaStep (d : ℕ) (δ : ℝ) (t : ℕ) : ℝ :=
  (t : ℝ) * δ / (tau d : ℝ)

/-- Definitional expansion of `deltaStep`. -/
theorem deltaStep_def (d : ℕ) (δ : ℝ) (t : ℕ) :
    deltaStep d δ t = (t : ℝ) * δ / (tau d : ℝ) := by rfl

/-- At step `0`, `deltaStep d δ 0 = 0`. -/
@[simp]
theorem deltaStep_zero (d : ℕ) (δ : ℝ) : deltaStep d δ 0 = 0 := by
  simp [deltaStep_def]

/-- At step `tau d`, `deltaStep d δ (tau d) = δ` provided `tau d ≠ 0`. -/
theorem deltaStep_tau {d : ℕ} (hτ : tau d ≠ 0) (δ : ℝ) :
    deltaStep d δ (tau d) = δ := by
  rw [deltaStep_def, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hτ)]

/-- Successive difference `deltaStep d δ t - deltaStep d δ (t - 1) = δ / tau d` for `1 ≤ t`. -/
theorem deltaStep_sub_pred {d t : ℕ} (δ : ℝ) (ht : 1 ≤ t) :
    deltaStep d δ t - deltaStep d δ (t - 1) = δ / (tau d : ℝ) := by
  have hcast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
    rw [Nat.cast_sub ht, Nat.cast_one]
  rw [deltaStep_def, deltaStep_def, hcast]
  ring

/-- `deltaStep d δ t` is nonnegative when `0 ≤ δ`. -/
theorem deltaStep_nonneg {d t : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) : 0 ≤ deltaStep d δ t := by
  rw [deltaStep_def]
  positivity

/-- For `t ≤ tau d` and `0 ≤ δ`, `deltaStep d δ t ≤ δ`. -/
theorem deltaStep_le_delta {d t : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (ht : t ≤ tau d) :
    deltaStep d δ t ≤ δ := by
  rcases Nat.eq_zero_or_pos (tau d) with h0 | hpos
  · simp [deltaStep_def, h0, hδ]
  · have hle : (t : ℝ) ≤ (tau d : ℝ) := by exact_mod_cast ht
    calc
      deltaStep d δ t = (t : ℝ) * δ / (tau d : ℝ) := deltaStep_def _ _ _
      _ ≤ (tau d : ℝ) * δ / (tau d : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle hδ) (by positivity)
      _ = δ := mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hpos.ne')

/-- For `0 ≤ δ`, `t ↦ deltaStep d δ t` is monotone. -/
theorem deltaStep_mono {d : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) : Monotone (deltaStep d δ) := by
  intro i j hij
  rw [deltaStep_def, deltaStep_def]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hδ) (by positivity)

end Parameters

/-! ### 2. Iterative Pruning Sets, Cumulative Sets, and Active Induced Subgraphs -/

section PruningDefs

private noncomputable def pruneData {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (d : ℕ) (δ : ℝ) (p : unitInterval) (ω : G.edgeSet → Bool) :
    ℕ → Finset V × Finset V
  | 0 => (∅, ∅)
  | 1 =>
    let deg : V → ℕ := fun v ↦ (G.bondOpenGraph ω).degree v
    let _ := Classical.propDecidable
    let a1 := Finset.univ.filter fun v ↦
      deltaStep d δ 1 * ((d : ℝ) * (p : ℝ)) < |(deg v : ℝ) - (d : ℝ) * (p : ℝ)|
    (a1, a1)
  | t + 2 =>
    let prev := (pruneData G d δ p ω (t + 1)).2
    let nbrs : V → Finset V := fun v ↦ (G.bondOpenGraph ω).neighborFinset v
    let _ := Classical.decEq V
    let _ := Classical.propDecidable
    let active := Finset.univ \ prev
    let next := active.filter fun v ↦
      ((nbrs v ∩ active).card : ℝ) <
        (1 - deltaStep d δ (t + 2)) * ((d : ℝ) * (p : ℝ))
    (next, prev ∪ next)

/-- The set `A_t` of vertices pruned at iteration `t` (`A_0 = ∅`). -/
noncomputable def pruneSet {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (d : ℕ) (δ : ℝ) (p : unitInterval) (ω : G.edgeSet → Bool) (t : ℕ) : Finset V :=
  (pruneData G d δ p ω t).1

/-- The cumulative set `⋃_{i=1}^t A_i` of vertices pruned during steps `1` through `t`. -/
noncomputable def pruneCumul {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (d : ℕ) (δ : ℝ) (p : unitInterval) (ω : G.edgeSet → Bool) (t : ℕ) : Finset V :=
  (pruneData G d δ p ω t).2

/-- The active vertex set `V(H_t) = V \ ⋃_{i=1}^{t-1} A_i` at iteration `t`. -/
noncomputable def pruneActive {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (d : ℕ) (δ : ℝ) (p : unitInterval) (ω : G.edgeSet → Bool) (t : ℕ) : Finset V :=
  let _ := Classical.decEq V
  Finset.univ \ pruneCumul G d δ p ω (t - 1)

/-- The active induced subgraph `H_t = G_p[V(H_t)]` at iteration `t`. -/
noncomputable def pruneSubgraph {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (d : ℕ) (δ : ℝ) (p : unitInterval) (ω : G.edgeSet → Bool) (t : ℕ) :
    SimpleGraph (pruneActive G d δ p ω t) :=
  (G.bondOpenGraph ω).induce (pruneActive G d δ p ω t : Set V)

/-- Total set `A = ⋃_{t=1}^τ A_t` of pruned vertices. -/
noncomputable def totalPruned {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (d : ℕ) (δ : ℝ) (p : unitInterval) (ω : G.edgeSet → Bool) : Finset V :=
  pruneCumul G d δ p ω (tau d)

/-- At `t = 0`, `pruneSet` is empty. -/
@[simp]
theorem pruneSet_zero {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (d : ℕ) (δ : ℝ) (p : unitInterval) (ω : G.edgeSet → Bool) :
    pruneSet G d δ p ω 0 = ∅ := by rfl

/-- At `t = 0`, `pruneCumul` is empty. -/
@[simp]
theorem pruneCumul_zero {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (d : ℕ) (δ : ℝ) (p : unitInterval) (ω : G.edgeSet → Bool) :
    pruneCumul G d δ p ω 0 = ∅ := by rfl

/-- At `t = 1`, `pruneCumul` equals `pruneSet`. -/
theorem pruneCumul_one {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (d : ℕ) (δ : ℝ) (p : unitInterval) (ω : G.edgeSet → Bool) :
    pruneCumul G d δ p ω 1 = pruneSet G d δ p ω 1 := by rfl

/-- Membership characterization for `pruneSet` at `t = 1`. -/
@[simp]
theorem mem_pruneSet_one {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (d : ℕ) (δ : ℝ) (p : unitInterval) (ω : G.edgeSet → Bool) {v : V} :
    v ∈ pruneSet G d δ p ω 1 ↔
      deltaStep d δ 1 * ((d : ℝ) * (p : ℝ)) <
        |((G.bondOpenGraph ω).degree v : ℝ) - (d : ℝ) * (p : ℝ)| := by
  simp [pruneSet, pruneData]

/-- Expansion of `pruneActive` as a set difference from `Finset.univ`. -/
theorem pruneActive_eq_sdiff {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] (d : ℕ) (δ : ℝ) (p : unitInterval) (ω : G.edgeSet → Bool) (t : ℕ) :
    pruneActive G d δ p ω t = Finset.univ \ pruneCumul G d δ p ω (t - 1) := by
  ext v
  simp [pruneActive]

/-- Successor form of `pruneActive`. -/
theorem pruneActive_succ {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] (d : ℕ) (δ : ℝ) (p : unitInterval) (ω : G.edgeSet → Bool) (t : ℕ) :
    pruneActive G d δ p ω (t + 1) = Finset.univ \ pruneCumul G d δ p ω t := by
  simpa using pruneActive_eq_sdiff G d δ p ω (t + 1)

/-- At `t = 1`, `pruneActive` is `Finset.univ`. -/
@[simp]
theorem pruneActive_one {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (d : ℕ) (δ : ℝ) (p : unitInterval) (ω : G.edgeSet → Bool) :
    pruneActive G d δ p ω 1 = Finset.univ := by
  ext v
  simp [pruneActive]

/-- Membership characterization for `pruneActive`. -/
@[simp]
theorem mem_pruneActive {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (d : ℕ) (δ : ℝ) (p : unitInterval) (ω : G.edgeSet → Bool) {t : ℕ} {v : V} :
    v ∈ pruneActive G d δ p ω t ↔ v ∉ pruneCumul G d δ p ω (t - 1) := by
  simp [pruneActive]

/-- Successor identity for `pruneCumul`. -/
theorem pruneCumul_succ {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] (d : ℕ) (δ : ℝ) (p : unitInterval) (ω : G.edgeSet → Bool) (t : ℕ) :
    pruneCumul G d δ p ω (t + 1) =
      pruneCumul G d δ p ω t ∪ pruneSet G d δ p ω (t + 1) := by
  rcases t with _ | t
  · simp [pruneCumul_one]
  · ext v
    simp [pruneCumul, pruneSet, pruneData]

/-- Membership characterization for `pruneSet` at `t + 1` with `1 ≤ t`. -/
theorem mem_pruneSet_succ {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] (d : ℕ) (δ : ℝ) (p : unitInterval) (ω : G.edgeSet → Bool)
    {t : ℕ} (ht : 1 ≤ t) {v : V} :
    v ∈ pruneSet G d δ p ω (t + 1) ↔
      v ∈ pruneActive G d δ p ω (t + 1) ∧
        (((G.bondOpenGraph ω).neighborFinset v ∩
          pruneActive G d δ p ω (t + 1)).card : ℝ) <
          (1 - deltaStep d δ (t + 1)) * ((d : ℝ) * (p : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  simp only [pruneSet, pruneData, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
    true_and, mem_pruneActive, Nat.add_sub_cancel]
  change (v ∉ pruneCumul G d δ p ω (m + 1) ∧ _) ↔
    (v ∉ pruneCumul G d δ p ω (m + 1) ∧ _)
  refine and_congr Iff.rfl (iff_of_eq (congrArg (fun n : ℕ ↦ (n : ℝ) <
    (1 - deltaStep d δ (m + 1 + 1)) * ((d : ℝ) * (p : ℝ)))
    (congrArg Finset.card (Finset.ext fun w ↦ ?_))))
  simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and, mem_pruneActive,
    Nat.add_sub_cancel]
  rfl

/-- `pruneCumul` is the finite union of `pruneSet` over `Finset.Icc 1 t`. -/
theorem pruneCumul_eq_biUnion {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] (d : ℕ) (δ : ℝ) (p : unitInterval) (ω : G.edgeSet → Bool) (t : ℕ) :
    pruneCumul G d δ p ω t = (Finset.Icc 1 t).biUnion (pruneSet G d δ p ω) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pruneCumul_succ, ih]
    have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.biUnion_insert, Finset.union_comm]

/-- Membership characterization for `pruneCumul`. -/
@[simp]
theorem mem_pruneCumul {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (d : ℕ) (δ : ℝ) (p : unitInterval) (ω : G.edgeSet → Bool) {t : ℕ} {v : V} :
    v ∈ pruneCumul G d δ p ω t ↔ ∃ i ∈ Finset.Icc 1 t, v ∈ pruneSet G d δ p ω i := by
  classical
  rw [pruneCumul_eq_biUnion, Finset.mem_biUnion]

/-- If `1 ≤ i ≤ t` and `v ∈ pruneSet ... i`, then `v ∈ pruneCumul ... t`. -/
theorem mem_pruneCumul_of_mem {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (d : ℕ) (δ : ℝ) (p : unitInterval) (ω : G.edgeSet → Bool) {i t : ℕ} (hi : 1 ≤ i)
    (hit : i ≤ t) {v : V} (hv : v ∈ pruneSet G d δ p ω i) :
    v ∈ pruneCumul G d δ p ω t :=
  (mem_pruneCumul G d δ p ω).mpr ⟨i, Finset.mem_Icc.mpr ⟨hi, hit⟩, hv⟩

/-- `pruneCumul` is monotone in the iteration index. -/
theorem pruneCumul_mono {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (d : ℕ) (δ : ℝ) (p : unitInterval) (ω : G.edgeSet → Bool) :
    Monotone (pruneCumul G d δ p ω) := by
  intro i j hij v hv
  obtain ⟨k, hk, hvk⟩ := (mem_pruneCumul G d δ p ω).mp hv
  exact (mem_pruneCumul G d δ p ω).mpr
    ⟨k, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans hij⟩, hvk⟩

/-- `pruneActive` is antitone in the iteration index. -/
theorem pruneActive_antitone {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (d : ℕ) (δ : ℝ) (p : unitInterval) (ω : G.edgeSet → Bool) :
    Antitone (pruneActive G d δ p ω) := by
  intro i j hij v hv
  simp only [mem_pruneActive] at hv ⊢
  exact fun hmem ↦ hv (pruneCumul_mono G d δ p ω (Nat.sub_le_sub_right hij 1) hmem)

/-- For `i ≤ t`, `pruneSet ... i ⊆ pruneCumul ... t`. -/
theorem pruneSet_subset_pruneCumul {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (d : ℕ) (δ : ℝ) (p : unitInterval) (ω : G.edgeSet → Bool)
    {i t : ℕ} (hit : i ≤ t) :
    pruneSet G d δ p ω i ⊆ pruneCumul G d δ p ω t := by
  intro v hv
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp at hv
  · exact mem_pruneCumul_of_mem G d δ p ω hi hit hv

/-- Every pruned vertex at step `t` belongs to `pruneActive ... t`. -/
theorem pruneSet_subset_pruneActive {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (d : ℕ) (δ : ℝ) (p : unitInterval) (ω : G.edgeSet → Bool) (t : ℕ) :
    pruneSet G d δ p ω t ⊆ pruneActive G d δ p ω t := by
  classical
  rcases t with _ | _ | t
  · simp
  · simp
  · intro v hv
    exact ((mem_pruneSet_succ G d δ p ω (Nat.succ_pos t)).mp hv).1

/-- `pruneSet ... t` is disjoint from `pruneCumul ... (t - 1)`. -/
theorem pruneSet_disjoint_pruneCumul_pred {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (d : ℕ) (δ : ℝ) (p : unitInterval) (ω : G.edgeSet → Bool) (t : ℕ) :
    Disjoint (pruneSet G d δ p ω t) (pruneCumul G d δ p ω (t - 1)) := by
  rw [Finset.disjoint_left]
  intro v hv
  exact (mem_pruneActive G d δ p ω).mp (pruneSet_subset_pruneActive G d δ p ω t hv)

/-- Definitional expansion of `totalPruned`. -/
theorem totalPruned_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (d : ℕ) (δ : ℝ) (p : unitInterval) (ω : G.edgeSet → Bool) :
    totalPruned G d δ p ω = pruneCumul G d δ p ω (tau d) := by rfl

/-- Membership characterization for `totalPruned`. -/
@[simp]
theorem mem_totalPruned {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (d : ℕ) (δ : ℝ) (p : unitInterval) (ω : G.edgeSet → Bool) {v : V} :
    v ∈ totalPruned G d δ p ω ↔
      ∃ i ∈ Finset.Icc 1 (tau d), v ∈ pruneSet G d δ p ω i := by
  rw [totalPruned_def, mem_pruneCumul]

/-- Definitional expansion of `pruneSubgraph`. -/
theorem pruneSubgraph_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (d : ℕ) (δ : ℝ) (p : unitInterval) (ω : G.edgeSet → Bool) (t : ℕ) :
    pruneSubgraph G d δ p ω t =
      (G.bondOpenGraph ω).induce (pruneActive G d δ p ω t : Set V) := by rfl

/-- Adjacency characterization for `pruneSubgraph`. -/
@[simp]
theorem pruneSubgraph_adj {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (d : ℕ) (δ : ℝ) (p : unitInterval) (ω : G.edgeSet → Bool) {t : ℕ}
    (u v : pruneActive G d δ p ω t) :
    (pruneSubgraph G d δ p ω t).Adj u v ↔ (G.bondOpenGraph ω).Adj u.1 v.1 := by rfl

/-- Scoped decidability for adjacency in `pruneSubgraph G d δ p ω t`. -/
scoped instance instDecidableRelPruneSubgraphAdj {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (d : ℕ) (δ : ℝ) (p : unitInterval) (ω : G.edgeSet → Bool) (t : ℕ) :
    DecidableRel (pruneSubgraph G d δ p ω t).Adj := fun u v ↦
  decidable_of_iff ((G.bondOpenGraph ω).Adj u.1 v.1) (pruneSubgraph_adj G d δ p ω u v).symm

/-- Degree of `v : pruneActive ... t` in `pruneSubgraph ... t` equals the number of open
neighbors of `v.1` in `pruneActive ... t`. -/
theorem pruneSubgraph_degree_eq {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V] (d : ℕ) (δ : ℝ) (p : unitInterval)
    (ω : G.edgeSet → Bool) (t : ℕ) (v : pruneActive G d δ p ω t) :
    (pruneSubgraph G d δ p ω t).degree v =
      ((G.bondOpenGraph ω).neighborFinset v.1 ∩ pruneActive G d δ p ω t).card := by
  rw [← card_neighborFinset_eq_degree]
  have himg : ((pruneSubgraph G d δ p ω t).neighborFinset v).image Subtype.val =
      (G.bondOpenGraph ω).neighborFinset v.1 ∩ pruneActive G d δ p ω t := by
    ext w
    simp only [Finset.mem_image, mem_neighborFinset, pruneSubgraph_adj, Finset.mem_inter]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨hu, u.2⟩
    · rintro ⟨hu, hw⟩
      exact ⟨⟨w, hw⟩, hu, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]

/-- Degree in `pruneSubgraph ... t` is at most the degree in `G.bondOpenGraph ω`. -/
theorem pruneSubgraph_degree_le_bondDegree {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (d : ℕ) (δ : ℝ) (p : unitInterval) (ω : G.edgeSet → Bool)
    (t : ℕ) (v : pruneActive G d δ p ω t) :
    (pruneSubgraph G d δ p ω t).degree v ≤ (G.bondOpenGraph ω).degree v.1 := by
  classical
  rw [pruneSubgraph_degree_eq, ← card_neighborFinset_eq_degree]
  exact Finset.card_le_card Finset.inter_subset_left

/-- Membership in `pruneSet` at `t + 1` (`1 ≤ t`) expressed directly via `pruneSubgraph`. -/
theorem mem_pruneSet_succ_iff_degree {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (d : ℕ) (δ : ℝ) (p : unitInterval) (ω : G.edgeSet → Bool)
    {t : ℕ} (ht : 1 ≤ t) {v : V} :
    v ∈ pruneSet G d δ p ω (t + 1) ↔
      ∃ hv : v ∈ pruneActive G d δ p ω (t + 1),
        ((pruneSubgraph G d δ p ω (t + 1)).degree ⟨v, hv⟩ : ℝ) <
          (1 - deltaStep d δ (t + 1)) * ((d : ℝ) * (p : ℝ)) := by
  classical
  rw [mem_pruneSet_succ G d δ p ω ht]
  constructor
  · rintro ⟨hv, hcard⟩
    refine ⟨hv, ?_⟩
    rw [pruneSubgraph_degree_eq]
    exact hcard
  · rintro ⟨hv, hdeg⟩
    refine ⟨hv, ?_⟩
    rw [pruneSubgraph_degree_eq] at hdeg
    exact hdeg

/-- Lower bound on the induced degree of an active vertex not pruned at step `t ≥ 1`. -/
theorem one_sub_deltaStep_mul_le_pruneSubgraph_degree {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj] (d : ℕ) (δ : ℝ) (p : unitInterval)
    (ω : G.edgeSet → Bool) {t : ℕ} (ht : 1 ≤ t) {v : V}
    (hv : v ∈ pruneActive G d δ p ω t) (hnot : v ∉ pruneSet G d δ p ω t) :
    (1 - deltaStep d δ t) * ((d : ℝ) * (p : ℝ)) ≤
      ((pruneSubgraph G d δ p ω t).degree ⟨v, hv⟩ : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp ht)
  rcases m with _ | m
  · have hnot1 : |((G.bondOpenGraph ω).degree v : ℝ) - (d : ℝ) * (p : ℝ)| ≤
        deltaStep d δ 1 * ((d : ℝ) * (p : ℝ)) := by
      simpa [mem_pruneSet_one] using hnot
    have hlow : (1 - deltaStep d δ 1) * ((d : ℝ) * (p : ℝ)) ≤
        ((G.bondOpenGraph ω).degree v : ℝ) := by
      linarith [(abs_le.mp hnot1).1]
    have hdeg : (pruneSubgraph G d δ p ω 1).degree ⟨v, hv⟩ = (G.bondOpenGraph ω).degree v := by
      classical
      rw [pruneSubgraph_degree_eq, ← card_neighborFinset_eq_degree]
      exact congrArg Finset.card (Finset.ext fun w ↦ by simp [pruneActive_one])
    simpa [hdeg] using hlow
  · have hm : 1 ≤ m + 1 := Nat.succ_pos m
    rw [mem_pruneSet_succ_iff_degree G d δ p ω hm] at hnot
    push Not at hnot
    exact hnot hv

/-- Difference between induced degrees at `t - 1` and `t` (`2 ≤ t`) counts open neighbors in
`pruneSet ... (t - 1)`. -/
theorem pruneSubgraph_degree_pred_eq_add {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V] (d : ℕ) (δ : ℝ) (p : unitInterval)
    (ω : G.edgeSet → Bool) {t : ℕ} (ht : 2 ≤ t) {v : V}
    (hv : v ∈ pruneActive G d δ p ω t) :
    (pruneSubgraph G d δ p ω (t - 1)).degree
        ⟨v, pruneActive_antitone G d δ p ω (Nat.sub_le t 1) hv⟩ =
      (pruneSubgraph G d δ p ω t).degree ⟨v, hv⟩ +
        ((G.bondOpenGraph ω).neighborFinset v ∩ pruneSet G d δ p ω (t - 1)).card := by
  rw [pruneSubgraph_degree_eq, pruneSubgraph_degree_eq]
  have hpart : pruneActive G d δ p ω (t - 1) =
      pruneActive G d δ p ω t ∪ pruneSet G d δ p ω (t - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
    ext u
    simp only [mem_pruneActive, Finset.mem_union]
    rw [show m + 2 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega, pruneCumul_succ]
    simp only [Finset.mem_union]
    constructor
    · intro hu
      by_cases hset : u ∈ pruneSet G d δ p ω (m + 1)
      · exact Or.inr hset
      · exact Or.inl (by tauto)
    · rintro (hu | hu)
      · exact fun hm ↦ hu (Or.inl hm)
      · simpa using Finset.disjoint_left.mp
          (pruneSet_disjoint_pruneCumul_pred G d δ p ω (m + 1)) hu
  have hdisj : Disjoint ((G.bondOpenGraph ω).neighborFinset v ∩ pruneActive G d δ p ω t)
      ((G.bondOpenGraph ω).neighborFinset v ∩ pruneSet G d δ p ω (t - 1)) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [Finset.mem_inter, mem_pruneActive] at hu1 hu2
    exact hu1.2 (pruneSet_subset_pruneCumul G d δ p ω le_rfl hu2.2)
  have hinter : (G.bondOpenGraph ω).neighborFinset v ∩ pruneActive G d δ p ω (t - 1) =
      ((G.bondOpenGraph ω).neighborFinset v ∩ pruneActive G d δ p ω t) ∪
        ((G.bondOpenGraph ω).neighborFinset v ∩ pruneSet G d δ p ω (t - 1)) := by
    rw [hpart, Finset.inter_union_distrib_left]
  rw [hinter, Finset.card_union_of_disjoint hdisj]

end PruningDefs

/-! ### 3. Observations (i) and (ii) -/

section Observations

/-- **Observation (i)**: the pruning sets `pruneSet G d δ p ω i` are pairwise disjoint. -/
theorem pruneSet_disjoint {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (d : ℕ) (δ : ℝ) (p : unitInterval) (ω : G.edgeSet → Bool) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (pruneSet G d δ p ω i) (pruneSet G d δ p ω j) := by
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  have hle : i ≤ j - 1 := Nat.le_sub_one_of_lt hlt
  exact Finset.disjoint_of_subset_left (pruneSet_subset_pruneCumul G d δ p ω hle)
    (pruneSet_disjoint_pruneCumul_pred G d δ p ω j).symm

/-- **Stabilization**: if `1 ≤ t`, `0 ≤ δ`, and `pruneSet G d δ p ω t = ∅`, then
`pruneSet G d δ p ω t' = ∅` for all `t' ≥ t`. -/
theorem pruneSet_eq_empty_of_prev_empty {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {d : ℕ} {δ : ℝ} {p : unitInterval} {ω : G.edgeSet → Bool}
    {t t' : ℕ} (hδ : 0 ≤ δ) (ht : 1 ≤ t) (hempty : pruneSet G d δ p ω t = ∅)
    (htt' : t ≤ t') :
    pruneSet G d δ p ω t' = ∅ := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le htt'
  induction k with
  | zero => simpa using hempty
  | succ k ih =>
    have hprev : pruneSet G d δ p ω (t + k) = ∅ := ih (Nat.le_add_right t k)
    have htm : 1 ≤ t + k := le_trans ht (Nat.le_add_right t k)
    have hcumul_eq : pruneCumul G d δ p ω (t + k) = pruneCumul G d δ p ω (t + k - 1) := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' htm
      rw [hm, pruneCumul_succ, Nat.add_sub_cancel, ← hm, hprev, Finset.union_empty]
    have hact_eq : pruneActive G d δ p ω (t + k + 1) = pruneActive G d δ p ω (t + k) := by
      ext v
      simp [mem_pruneActive, hcumul_eq]
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    rw [← add_assoc, mem_pruneSet_succ_iff_degree G d δ p ω htm] at hv
    obtain ⟨hv_act, hv_deg⟩ := hv
    have hv_act' : v ∈ pruneActive G d δ p ω (t + k) := hact_eq ▸ hv_act
    have hnot' : v ∉ pruneSet G d δ p ω (t + k) := by simp [hprev]
    have hlow := one_sub_deltaStep_mul_le_pruneSubgraph_degree G d δ p ω htm hv_act' hnot'
    have hdeg_eq : (pruneSubgraph G d δ p ω (t + k + 1)).degree ⟨v, hv_act⟩ =
        (pruneSubgraph G d δ p ω (t + k)).degree ⟨v, hv_act'⟩ := by
      rw [pruneSubgraph_degree_eq, pruneSubgraph_degree_eq]
      exact congrArg Finset.card (Finset.ext fun w ↦ by simp [hact_eq])
    have hdp_nonneg : 0 ≤ (d : ℝ) * (p : ℝ) := mul_nonneg (Nat.cast_nonneg d) p.2.1
    have hdelta_le : deltaStep d δ (t + k) ≤ deltaStep d δ (t + k + 1) :=
      deltaStep_mono hδ (Nat.le_succ (t + k))
    have hbound : (1 - deltaStep d δ (t + k + 1)) * ((d : ℝ) * (p : ℝ)) ≤
        (1 - deltaStep d δ (t + k)) * ((d : ℝ) * (p : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) hdp_nonneg
    rw [hdeg_eq] at hv_deg
    linarith

/-- **Observation (ii)** (`\ref{i:third}`): if `2 ≤ tau d`, `0 ≤ δ ≤ 1`, and
`pruneSet G d δ p ω (tau d) = ∅`, then `pruneActive G d δ p ω (tau d)` equals
`Finset.univ \ totalPruned G d δ p ω`, and every `v` in `pruneActive G d δ p ω (tau d)` has
degree in `[(1 - δ) * dp, (1 + δ) * dp]`. -/
theorem degree_pruneSubgraph_tau_of_empty {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V] {d : ℕ} {δ : ℝ} {p : unitInterval}
    {ω : G.edgeSet → Bool} (hτ : 2 ≤ tau d) (hδ0 : 0 ≤ δ) (_hδ1 : δ ≤ 1)
    (hempty : pruneSet G d δ p ω (tau d) = ∅) :
    pruneActive G d δ p ω (tau d) = Finset.univ \ totalPruned G d δ p ω ∧
      ∀ v : pruneActive G d δ p ω (tau d),
        (0 < (d : ℝ) * (p : ℝ) →
          |1 - ((pruneSubgraph G d δ p ω (tau d)).degree v : ℝ) / ((d : ℝ) * (p : ℝ))| ≤ δ) ∧
        (1 - δ) * ((d : ℝ) * (p : ℝ)) ≤ ((pruneSubgraph G d δ p ω (tau d)).degree v : ℝ) ∧
        ((pruneSubgraph G d δ p ω (tau d)).degree v : ℝ) ≤ (1 + δ) * ((d : ℝ) * (p : ℝ)) := by
  have hτ1 : 1 ≤ tau d := le_trans (by decide : 1 ≤ 2) hτ
  have hτ_ne : tau d ≠ 0 := Nat.pos_iff_ne_zero.mp hτ1
  have htot : totalPruned G d δ p ω = pruneCumul G d δ p ω (tau d - 1) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hτ1
    rw [totalPruned_def, hm, pruneCumul_succ, Nat.add_sub_cancel, ← hm, hempty,
      Finset.union_empty]
  have hact_eq : pruneActive G d δ p ω (tau d) = Finset.univ \ totalPruned G d δ p ω := by
    rw [pruneActive_eq_sdiff, htot]
  refine ⟨hact_eq, fun v ↦ ?_⟩
  have hv_not_tot : v.1 ∉ totalPruned G d δ p ω := by
    have hv' : v.1 ∈ Finset.univ \ totalPruned G d δ p ω := hact_eq ▸ v.2
    exact (Finset.mem_sdiff.mp hv').2
  have hv_not_one : v.1 ∉ pruneSet G d δ p ω 1 :=
    fun hv1 ↦ hv_not_tot ((mem_totalPruned G d δ p ω).mpr
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hτ1⟩, hv1⟩)
  have habs1 : |((G.bondOpenGraph ω).degree v.1 : ℝ) - (d : ℝ) * (p : ℝ)| ≤
      deltaStep d δ 1 * ((d : ℝ) * (p : ℝ)) := by
    simpa [mem_pruneSet_one] using hv_not_one
  have hdp_nonneg : 0 ≤ (d : ℝ) * (p : ℝ) := mul_nonneg (Nat.cast_nonneg d) p.2.1
  have hup : ((pruneSubgraph G d δ p ω (tau d)).degree v : ℝ) ≤
      (1 + δ) * ((d : ℝ) * (p : ℝ)) := by
    have hdeg_le : ((pruneSubgraph G d δ p ω (tau d)).degree v : ℝ) ≤
        ((G.bondOpenGraph ω).degree v.1 : ℝ) :=
      Nat.cast_le.mpr (pruneSubgraph_degree_le_bondDegree G d δ p ω (tau d) v)
    have hbond_up : ((G.bondOpenGraph ω).degree v.1 : ℝ) ≤
        (1 + deltaStep d δ 1) * ((d : ℝ) * (p : ℝ)) := by
      linarith [(abs_le.mp habs1).2]
    have hstep1 : deltaStep d δ 1 ≤ δ := deltaStep_le_delta hδ0 hτ1
    have hmul_le : (1 + deltaStep d δ 1) * ((d : ℝ) * (p : ℝ)) ≤
        (1 + δ) * ((d : ℝ) * (p : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) hdp_nonneg
    linarith
  have hlow : (1 - δ) * ((d : ℝ) * (p : ℝ)) ≤
      ((pruneSubgraph G d δ p ω (tau d)).degree v : ℝ) := by
    have hnot_tau : v.1 ∉ pruneSet G d δ p ω (tau d) := by simp [hempty]
    have hlow_tau := one_sub_deltaStep_mul_le_pruneSubgraph_degree G d δ p ω hτ1 v.2 hnot_tau
    rwa [deltaStep_tau hτ_ne] at hlow_tau
  refine ⟨fun hdp_pos ↦ ?_, hlow, hup⟩
  have hdiv_low : 1 - δ ≤
      ((pruneSubgraph G d δ p ω (tau d)).degree v : ℝ) / ((d : ℝ) * (p : ℝ)) :=
    (le_div_iff₀ hdp_pos).mpr hlow
  have hdiv_up : ((pruneSubgraph G d δ p ω (tau d)).degree v : ℝ) / ((d : ℝ) * (p : ℝ)) ≤ 1 + δ :=
    (div_le_iff₀ hdp_pos).mpr hup
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Observations

/-! ### 4. First-Step Neighbor Lower Bound and Hypercube Expansion Claim -/

section HypercubeExpansion

private lemma card_neighbor_inter_pruneSet_pred_gt {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] [DecidableEq V] {d t : ℕ} {δ : ℝ} {p : unitInterval}
    {ω : G.edgeSet → Bool} {s : V} (hd : 8 ≤ d) (ht2 : 2 ≤ t) (hδ : 0 < δ)
    (hs : s ∈ pruneSet G d δ p ω t) :
    δ * (d : ℝ) * (p : ℝ) / Real.log (d : ℝ) <
      (((G.bondOpenGraph ω).neighborFinset s ∩ pruneSet G d δ p ω (t - 1)).card : ℝ) := by
  have hs_act : s ∈ pruneActive G d δ p ω t := pruneSet_subset_pruneActive G d δ p ω t hs
  have hs_pred_act : s ∈ pruneActive G d δ p ω (t - 1) :=
    pruneActive_antitone G d δ p ω (Nat.sub_le t 1) hs_act
  have hs_not_pred : s ∉ pruneSet G d δ p ω (t - 1) :=
    fun hmem ↦ (Finset.disjoint_left.mp (pruneSet_disjoint G d δ p ω (by omega)) hs hmem)
  have ht1 : 1 ≤ t - 1 := by omega
  have hlow_pred := one_sub_deltaStep_mul_le_pruneSubgraph_degree G d δ p ω ht1
    hs_pred_act hs_not_pred
  have hhigh_t : ((pruneSubgraph G d δ p ω t).degree ⟨s, hs_act⟩ : ℝ) <
      (1 - deltaStep d δ t) * ((d : ℝ) * (p : ℝ)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht2
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    obtain ⟨hs_act', hlt⟩ := (mem_pruneSet_succ_iff_degree G d δ p ω hm1).mp hs
    exact hlt
  have hdeg_diff := pruneSubgraph_degree_pred_eq_add G d δ p ω ht2 hs_act
  have hcast_diff :
      (((G.bondOpenGraph ω).neighborFinset s ∩ pruneSet G d δ p ω (t - 1)).card : ℝ) =
      ((pruneSubgraph G d δ p ω (t - 1)).degree ⟨s, hs_pred_act⟩ : ℝ) -
        ((pruneSubgraph G d δ p ω t).degree ⟨s, hs_act⟩ : ℝ) := by
    have hnat : ((pruneSubgraph G d δ p ω (t - 1)).degree ⟨s, hs_pred_act⟩ : ℝ) =
        ((pruneSubgraph G d δ p ω t).degree ⟨s, hs_act⟩ : ℝ) +
          (((G.bondOpenGraph ω).neighborFinset s ∩ pruneSet G d δ p ω (t - 1)).card : ℝ) := by
      exact_mod_cast hdeg_diff
    linarith
  have hstep : (deltaStep d δ t - deltaStep d δ (t - 1)) * ((d : ℝ) * (p : ℝ)) <
      (((G.bondOpenGraph ω).neighborFinset s ∩ pruneSet G d δ p ω (t - 1)).card : ℝ) := by
    linarith
  rw [deltaStep_sub_pred δ (by omega)] at hstep
  have hτ_pos : (0 : ℝ) < (tau d : ℝ) := by
    exact_mod_cast tau_pos_of_eight_le hd
  have hτ_le : (tau d : ℝ) ≤ Real.log (d : ℝ) := tau_le_log d
  have hdp_nonneg : 0 ≤ δ * ((d : ℝ) * (p : ℝ)) :=
    mul_nonneg hδ.le (mul_nonneg (Nat.cast_nonneg d) p.2.1)
  have hdiv_le : δ * ((d : ℝ) * (p : ℝ)) / Real.log (d : ℝ) ≤
      (δ / (tau d : ℝ)) * ((d : ℝ) * (p : ℝ)) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left hdp_nonneg hτ_pos hτ_le
  rw [mul_assoc]
  exact hdiv_le.trans_lt hstep

/-- **First-step sphere lower bound** (`main.tex:190`): for any finite graph `G`, if
`8 ≤ d`, `2 ≤ t ≤ tau d`, `0 < δ`, and `v ∈ pruneSet G d δ p ω t`, there exists a subset
`S₁ ⊆ pruneSet G d δ p ω (t - 1)` of `G`-neighbors of `v` with
`δ * d * p / log d < S₁.card`. -/
theorem exists_first_sphere_subset_of_mem_pruneSet {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] {d t : ℕ} {δ : ℝ} {p : unitInterval}
    {ω : G.edgeSet → Bool} {v : V} (hd : 8 ≤ d) (ht2 : 2 ≤ t) (_ht_tau : t ≤ tau d)
    (hδ : 0 < δ) (hv : v ∈ pruneSet G d δ p ω t) :
    ∃ S₁ : Finset V, S₁ ⊆ pruneSet G d δ p ω (t - 1) ∧
      (∀ s ∈ S₁, G.Adj v s) ∧
      δ * (d : ℝ) * (p : ℝ) / Real.log (d : ℝ) < (S₁.card : ℝ) := by
  classical
  refine ⟨(G.bondOpenGraph ω).neighborFinset v ∩ pruneSet G d δ p ω (t - 1),
    Finset.inter_subset_right, fun s hs ↦ ?_,
    card_neighbor_inter_pruneSet_pred_gt G hd ht2 hδ hv⟩
  have hs_nbr : s ∈ (G.bondOpenGraph ω).neighborFinset v := (Finset.mem_inter.mp hs).1
  exact G.bondOpenGraph_le ω ((mem_neighborFinset _ _ _).mp hs_nbr)

/-- **Claim (`c: helping lemma`)** (generalized to `1 ≤ k ≤ tau d`): given
`S ⊆ pruneSet (hypercubeGraph d) d δ p ω t` at distance `k` from `v`, there exists
`X ⊆ pruneSet (hypercubeGraph d) d δ p ω (t - 1)` at distance `k + 1` from `v` with
`|X| ≥ |S| * (δ * d * p / (2 * (k + 1) * log d))`. -/
theorem helping_claim_hypercube {d t k : ℕ} {δ : ℝ} {p : unitInterval}
    {ω : (hypercubeGraph d).edgeSet → Bool} (hd : 8 ≤ d) (hδ : 0 < δ)
    (ht2 : 2 ≤ t) (_ht_tau : t ≤ tau d) (hk1 : 1 ≤ k) (hk_tau : k ≤ tau d)
    (hdp : 2 * (k : ℝ) * Real.log (d : ℝ) ≤ δ * (d : ℝ) * (p : ℝ))
    (v : Fin d → Bool) (S : Finset (Fin d → Bool))
    (hS_sub : S ⊆ pruneSet (hypercubeGraph d) d δ p ω t)
    (hS_dist : ∀ s ∈ S, (hypercubeGraph d).dist v s = k) :
    ∃ X : Finset (Fin d → Bool),
      X ⊆ pruneSet (hypercubeGraph d) d δ p ω (t - 1) ∧
      (∀ x ∈ X, (hypercubeGraph d).dist v x = k + 1) ∧
      (S.card : ℝ) * (δ * (d : ℝ) * (p : ℝ) / (2 * ((k + 1 : ℕ) : ℝ) * Real.log (d : ℝ))) ≤
        (X.card : ℝ) := by
  let G := hypercubeGraph d
  let Y : (Fin d → Bool) → Finset (Fin d → Bool) := fun s ↦
    (G.bondOpenGraph ω).neighborFinset s ∩ pruneSet G d δ p ω (t - 1)
  let Xof : (Fin d → Bool) → Finset (Fin d → Bool) := fun s ↦
    (Y s).filter fun u ↦ G.dist v u = k + 1
  let X : Finset (Fin d → Bool) := S.biUnion Xof
  have hlog_pos : 0 < Real.log (d : ℝ) := by
    have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 8) hd
    exact Real.log_pos hd1
  have hk_add_le_d : k + 1 ≤ d :=
    le_trans (Nat.add_le_add_right hk_tau 1) (tau_add_one_le_of_pos (by omega))
  have hk_le_d : k ≤ d := Nat.le_of_succ_le hk_add_le_d
  have hX_sub : X ⊆ pruneSet G d δ p ω (t - 1) := by
    intro x hx
    obtain ⟨s, _, hxs⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_inter.mp (Finset.mem_filter.mp hxs).1).2
  have hX_dist : ∀ x ∈ X, G.dist v x = k + 1 := by
    intro x hx
    obtain ⟨s, _, hxs⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hxs).2
  have hXof_card : ∀ s ∈ S,
      δ * (d : ℝ) * (p : ℝ) / (2 * Real.log (d : ℝ)) ≤ ((Xof s).card : ℝ) := by
    intro s hs
    have hY_gt : δ * (d : ℝ) * (p : ℝ) / Real.log (d : ℝ) < ((Y s).card : ℝ) :=
      card_neighbor_inter_pruneSet_pred_gt G hd ht2 hδ (hS_sub hs)
    have hsphere := hypercube_sphere_neighbor_card hk_le_d (hS_dist s hs)
    let U := (G.neighborFinset s).filter fun u ↦ G.dist v u = k + 1
    let D := (G.neighborFinset s).filter fun u ↦ G.dist v u + 1 = k
    have hdisj : Disjoint U D := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [U, D, Finset.mem_filter] at hu1 hu2
      omega
    have hunion_sub : U ∪ D ⊆ G.neighborFinset s :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hunion_card : (G.neighborFinset s).card ≤ (U ∪ D).card := by
      rw [Finset.card_union_of_disjoint hdisj, hsphere.1, hsphere.2,
        card_neighborFinset_eq_degree, degree_hypercubeGraph]
      omega
    have hunion_eq : U ∪ D = G.neighborFinset s :=
      Finset.eq_of_subset_of_card_le hunion_sub hunion_card
    have hY_sub_union : Y s ⊆ Xof s ∪ D := by
      intro u hu
      have hu_bond : u ∈ (G.bondOpenGraph ω).neighborFinset s := (Finset.mem_inter.mp hu).1
      have hu_G : u ∈ G.neighborFinset s :=
        (mem_neighborFinset G s u).mpr
          (G.bondOpenGraph_le ω ((mem_neighborFinset _ s u).mp hu_bond))
      rw [← hunion_eq, Finset.mem_union] at hu_G
      rcases hu_G with huU | huD
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, (Finset.mem_filter.mp huU).2⟩)
      · exact Finset.mem_union_right _ huD
    have hcard_nat : (Y s).card ≤ (Xof s).card + k := by
      calc
        (Y s).card ≤ (Xof s ∪ D).card := Finset.card_le_card hY_sub_union
        _ ≤ (Xof s).card + D.card := Finset.card_union_le _ _
        _ = (Xof s).card + k := by rw [hsphere.2]
    have hcard_real : ((Y s).card : ℝ) ≤ ((Xof s).card : ℝ) + (k : ℝ) := by
      exact_mod_cast hcard_nat
    have hk_bound : (k : ℝ) ≤ δ * (d : ℝ) * (p : ℝ) / (2 * Real.log (d : ℝ)) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hhalf : δ * (d : ℝ) * (p : ℝ) / Real.log (d : ℝ) =
        2 * (δ * (d : ℝ) * (p : ℝ) / (2 * Real.log (d : ℝ))) := by ring
    linarith
  have hsum_low : (S.card : ℝ) * (δ * (d : ℝ) * (p : ℝ) / (2 * Real.log (d : ℝ))) ≤
      ∑ s ∈ S, ((Xof s).card : ℝ) := by
    have hsum := Finset.sum_le_sum fun s hs ↦ hXof_card s hs
    simpa [Finset.sum_const, nsmul_eq_mul] using hsum
  have hdouble : ∑ s ∈ S, (Xof s).card ≤ X.card * (k + 1) := by
    have h1 : ∑ s ∈ S, (Xof s).card =
        ∑ s ∈ S, ∑ x ∈ X, if x ∈ Xof s then 1 else 0 := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsub : Xof s ⊆ X := Finset.subset_biUnion_of_mem Xof hs
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
    have h2 : ∑ s ∈ S, ∑ x ∈ X, (if x ∈ Xof s then 1 else 0) =
        ∑ x ∈ X, (S.filter fun s ↦ x ∈ Xof s).card := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.card_filter]
    have h3 : ∀ x ∈ X, (S.filter fun s ↦ x ∈ Xof s).card ≤ k + 1 := by
      intro x hx
      have hsphere_x := hypercube_sphere_neighbor_card hk_add_le_d (hX_dist x hx)
      have hsub_x : (S.filter fun s ↦ x ∈ Xof s) ⊆
          (G.neighborFinset x).filter fun s ↦ G.dist v s + 1 = k + 1 := by
        intro s hs
        rw [Finset.mem_filter] at hs ⊢
        have hs_S : s ∈ S := hs.1
        have hx_Y : x ∈ Y s := (Finset.mem_filter.mp hs.2).1
        have hx_bond : x ∈ (G.bondOpenGraph ω).neighborFinset s := (Finset.mem_inter.mp hx_Y).1
        have hadj : G.Adj x s :=
          (G.bondOpenGraph_le ω ((mem_neighborFinset _ s x).mp hx_bond)).symm
        exact ⟨(mem_neighborFinset G x s).mpr hadj, by rw [hS_dist s hs_S]⟩
      calc
        (S.filter fun s ↦ x ∈ Xof s).card
            ≤ ((G.neighborFinset x).filter fun s ↦ G.dist v s + 1 = k + 1).card :=
          Finset.card_le_card hsub_x
        _ = k + 1 := hsphere_x.2
    calc
      ∑ s ∈ S, (Xof s).card = ∑ x ∈ X, (S.filter fun s ↦ x ∈ Xof s).card := h1.trans h2
      _ ≤ ∑ _x ∈ X, (k + 1) := Finset.sum_le_sum h3
      _ = X.card * (k + 1) := by rw [Finset.sum_const, smul_eq_mul]
  have hdouble_real : ∑ s ∈ S, ((Xof s).card : ℝ) ≤ (X.card : ℝ) * ((k + 1 : ℕ) : ℝ) := by
    exact_mod_cast hdouble
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  refine ⟨X, hX_sub, hX_dist, ?_⟩
  have hdiv := (div_le_iff₀ hk1_pos).mpr (hsum_low.trans hdouble_real)
  refine le_trans (le_of_eq ?_) hdiv
  have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := hk1_pos.ne'
  have hlog_ne : Real.log (d : ℝ) ≠ 0 := hlog_pos.ne'
  field_simp [hk1_ne, hlog_ne]

end HypercubeExpansion

/-! ### 5. Hypercube Key Lemma -/

section KeyLemma

private lemma key_lemma_hypercube_aux {d t : ℕ} {δ : ℝ} {p : unitInterval}
    {ω : (hypercubeGraph d).edgeSet → Bool} (hd : 8 ≤ d) (hδ : 0 < δ)
    (ht2 : 2 ≤ t) (ht_tau : t ≤ tau d)
    (hdp : 2 * (Real.log (d : ℝ)) ^ 2 ≤ δ * (d : ℝ) * (p : ℝ))
    (v : Fin d → Bool) (hv : v ∈ pruneSet (hypercubeGraph d) d δ p ω t) :
    ∀ j : ℕ, 1 ≤ j → j ≤ t - 1 →
      ∃ S : Finset (Fin d → Bool),
        S ⊆ pruneSet (hypercubeGraph d) d δ p ω (t - j) ∧
        (∀ s ∈ S, (hypercubeGraph d).dist v s = j) ∧
        (δ * (d : ℝ) * (p : ℝ) / (2 * (t : ℝ) * Real.log (d : ℝ))) ^ j ≤ (S.card : ℝ) := by
  have hlog_pos : 0 < Real.log (d : ℝ) := by
    have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 8) hd
    exact Real.log_pos hd1
  have hdp_nonneg : 0 ≤ δ * (d : ℝ) * (p : ℝ) :=
    mul_nonneg (mul_nonneg hδ.le (Nat.cast_nonneg d)) p.2.1
  intro j hj1 hj_le
  induction j with
  | zero => omega
  | succ j ih =>
    rcases eq_or_lt_of_le hj1 with h1 | hgt1
    · have hj0 : j = 0 := by omega
      subst hj0
      obtain ⟨S₁, hS₁_sub, hS₁_adj, hS₁_card⟩ :=
        exists_first_sphere_subset_of_mem_pruneSet hd ht2 ht_tau hδ hv
      refine ⟨S₁, hS₁_sub, fun s hs ↦ dist_eq_one_iff_adj.mpr (hS₁_adj s hs), ?_⟩
      have hden_le : Real.log (d : ℝ) ≤ 2 * (t : ℝ) * Real.log (d : ℝ) := by
        have ht_real : (1 : ℝ) ≤ 2 * (t : ℝ) := by
          have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
          linarith
        simpa [one_mul] using mul_le_mul_of_nonneg_right ht_real hlog_pos.le
      have hdiv_le : δ * (d : ℝ) * (p : ℝ) / (2 * (t : ℝ) * Real.log (d : ℝ)) ≤
          δ * (d : ℝ) * (p : ℝ) / Real.log (d : ℝ) :=
        div_le_div_of_nonneg_left hdp_nonneg hlog_pos hden_le
      simpa using (hdiv_le.trans_lt hS₁_card).le
    · have hj_ge1 : 1 ≤ j := by omega
      have hj_lt : j ≤ t - 1 := Nat.le_of_succ_le hj_le
      obtain ⟨S, hS_sub, hS_dist, hS_card⟩ := ih hj_ge1 hj_lt
      have htj2 : 2 ≤ t - j := by omega
      have htj_tau : t - j ≤ tau d := le_trans (Nat.sub_le t j) ht_tau
      have hj_tau : j ≤ tau d := le_trans hj_lt (le_trans (Nat.sub_le t 1) ht_tau)
      have hdp_j : 2 * (j : ℝ) * Real.log (d : ℝ) ≤ δ * (d : ℝ) * (p : ℝ) := by
        have hj_log : (j : ℝ) ≤ Real.log (d : ℝ) :=
          le_trans (by exact_mod_cast hj_tau) (tau_le_log d)
        have hmul : 2 * (j : ℝ) * Real.log (d : ℝ) ≤ 2 * (Real.log (d : ℝ)) ^ 2 := by
          rw [sq, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hj_log hlog_pos.le) (by norm_num)
        exact hmul.trans hdp
      obtain ⟨X, hX_sub, hX_dist, hX_card⟩ := helping_claim_hypercube hd hδ htj2 htj_tau
        hj_ge1 hj_tau hdp_j v S hS_sub hS_dist
      refine ⟨X, ?_, hX_dist, ?_⟩
      · simpa [Nat.sub_sub] using hX_sub
      · have hj1_le_t : ((j + 1 : ℕ) : ℝ) ≤ (t : ℝ) := by
          exact_mod_cast le_trans hj_le (Nat.sub_le t 1)
        have hstep_le : δ * (d : ℝ) * (p : ℝ) / (2 * (t : ℝ) * Real.log (d : ℝ)) ≤
            δ * (d : ℝ) * (p : ℝ) / (2 * ((j + 1 : ℕ) : ℝ) * Real.log (d : ℝ)) := by
          refine div_le_div_of_nonneg_left hdp_nonneg (by positivity) ?_
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hj1_le_t (by norm_num)) hlog_pos.le
        have hbase_nonneg : 0 ≤ δ * (d : ℝ) * (p : ℝ) / (2 * (t : ℝ) * Real.log (d : ℝ)) := by
          positivity
        calc
          (δ * (d : ℝ) * (p : ℝ) / (2 * (t : ℝ) * Real.log (d : ℝ))) ^ (j + 1)
              = (δ * (d : ℝ) * (p : ℝ) / (2 * (t : ℝ) * Real.log (d : ℝ))) ^ j *
                  (δ * (d : ℝ) * (p : ℝ) / (2 * (t : ℝ) * Real.log (d : ℝ))) := pow_succ _ j
          _ ≤ (S.card : ℝ) *
                (δ * (d : ℝ) * (p : ℝ) / (2 * ((j + 1 : ℕ) : ℝ) * Real.log (d : ℝ))) :=
            mul_le_mul hS_card hstep_le hbase_nonneg (Nat.cast_nonneg _)
          _ ≤ (X.card : ℝ) := hX_card

/-- **Lemma (`l: key lemma`)**: if `8 ≤ d`, `0 < δ`, `2 ≤ t ≤ tau d`, `2 * (log d)^2 ≤ δ * d * p`,
and `v ∈ pruneSet (hypercubeGraph d) d δ p ω t`, then there exists `X` at distance `t - 1` from
`v` such that `X ⊆ pruneSet (hypercubeGraph d) d δ p ω 1` and
`(δ * d * p / (2 * t * log d)) ^ (t - 1) ≤ X.card`. -/
theorem key_lemma_hypercube {d t : ℕ} {δ : ℝ} {p : unitInterval}
    {ω : (hypercubeGraph d).edgeSet → Bool} (hd : 8 ≤ d) (hδ : 0 < δ)
    (ht2 : 2 ≤ t) (ht_tau : t ≤ tau d)
    (hdp : 2 * (Real.log (d : ℝ)) ^ 2 ≤ δ * (d : ℝ) * (p : ℝ))
    (v : Fin d → Bool) (hv : v ∈ pruneSet (hypercubeGraph d) d δ p ω t) :
    ∃ X : Finset (Fin d → Bool),
      (∀ x ∈ X, (hypercubeGraph d).dist v x = t - 1) ∧
      (∀ x ∈ X, x ∈ pruneSet (hypercubeGraph d) d δ p ω 1) ∧
      (δ * (d : ℝ) * (p : ℝ) / (2 * (t : ℝ) * Real.log (d : ℝ))) ^ (t - 1) ≤ (X.card : ℝ) := by
  obtain ⟨X, hX_sub, hX_dist, hX_card⟩ :=
    key_lemma_hypercube_aux hd hδ ht2 ht_tau hdp v hv (t - 1) (by omega) le_rfl
  have ht_sub : t - (t - 1) = 1 := by omega
  rw [ht_sub] at hX_sub
  exact ⟨X, hX_dist, fun x hx ↦ hX_sub hx, hX_card⟩

end KeyLemma

end Papers.arxiv_2407_16458
