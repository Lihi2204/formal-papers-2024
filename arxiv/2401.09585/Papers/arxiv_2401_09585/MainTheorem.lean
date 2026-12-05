module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Chen, Zihan Tan, "Lower Bounds on
   $0$-Extension with Steiner Nodes", arXiv:2401.09585, https://arxiv.org/abs/2401.09585.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2401_09585.Defs
public import Papers.arxiv_2401_09585.LargeClusters
public import Papers.arxiv_2401_09585.MetricEmbedding
public import Papers.arxiv_2401_09585.PermCycles
public import Papers.arxiv_2401_09585.RandomExpansion
public import Papers.arxiv_2401_09585.RandomGraph
public import Papers.arxiv_2401_09585.SmallClusters
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 1.1: `Ω(ε · log log k)` Lower Bound for `0EwSN`

This module assembles the proof of Theorem 1.1 (`thm: 0-ext with Steiner lower`) of Yu Chen and
Zihan Tan, *Lower Bounds on $0$-Extension with Steiner Nodes* (`arXiv:2401.09585`) unconditionally
under standard Lean axioms:

1. **Terminal-count discrete IVT (`targetK`, `targetK_succ_le`, `exists_n_with_targetK_eq`)**:
   `k(n) = ⌈n · log₂ (log₂ n) / log₂ n⌉` increases by at most `1` per step for `n ≥ 16` and tends
   to `∞`, hitting every sufficiently large terminal count `k` exactly.
2. **Good-instance existence (`exists_good_permTriple`, `exists_hard_instance_of_large_n`)**:
   combining Lemma 3.4, Observation 3.3, and Lemma 3.7 yields an explicit high-girth expander
   instance `(G, T)` on `Fin n` with `G.diam / G.girth ≤ 5300`, `1 ≤ lpOpt ≤ 3n`, and every
   `SteinerSolution` of size `≤ C · k · (log₂ k)^(1 - ε)` having cost
   `≥ (1 / 5000000000) · ε · log₂ (log₂ k) · lpOpt`.
3. **Theorem 1.1 (`theorem_1_1_lower_bound`, `theorem_1_1_integralityGap`)**: matching exact
   terminal counts `k = targetK n` yields `integralityGap f k ≥ c · ε · log₂ (log₂ k)` for a
   universal constant `c > 0`, together with an unconditional non-degenerate non-vacuity witness.

## Main definitions

* `Papers.arxiv_2401_09585.targetK`: the terminal count `⌈n · log₂ (log₂ n) / log₂ n⌉`.

## Main results

* `Papers.arxiv_2401_09585.targetK_succ_le` and
  `Papers.arxiv_2401_09585.exists_n_with_targetK_eq`: discrete intermediate value theorem for
  `targetK`.
* `Papers.arxiv_2401_09585.lpOpt_ofUnweightedGraph_le_three_mul`: `LP-Metric` upper bound `3 n`.
* `Papers.arxiv_2401_09585.theorem_1_1_lower_bound` and
  `Papers.arxiv_2401_09585.theorem_1_1_integralityGap` (Theorem 1.1,
  `thm: 0-ext with Steiner lower`): `Ω(ε · log₂ log₂ k)` integrality gap lower bound for
  `0EwSN(f)` under `f(k) = O(k · log^(1 - ε) k)`.
* `Papers.arxiv_2401_09585.theorem_1_1_nonvacuity_witness`: explicit non-degenerate witness
  instantiating all hypotheses of Theorem 1.1.
-/

public section

namespace Papers.arxiv_2401_09585

open Finset SimpleGraph Equiv Filter
open scoped Nat

section MainTheoremAssembly

/-- Target terminal count `k(n) = ⌈n · log₂ (log₂ n) / log₂ n⌉` (`main.tex` line 354). -/
noncomputable def targetK (n : ℕ) : ℕ :=
  Nat.ceil ((n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) / Real.logb 2 (n : ℝ))

private theorem log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have h1 : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
  have h2 : Real.exp (1 / 2 : ℝ) < 2 := by
    by_contra hge
    push Not at hge
    have hsq : (2 : ℝ) ^ 2 ≤ (Real.exp (1 / 2 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hge 2
    have hexp : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]; norm_num
    linarith
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr h2

/-- Step bound for the terminal count: `targetK (n + 1) ≤ targetK n + 1` for all `n ≥ 16`. -/
theorem targetK_succ_le {n : ℕ} (hn : 16 ≤ n) : targetK (n + 1) ≤ targetK n + 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := log_two_gt_half
  have hL_ge4 : (4 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have h16 : (2 : ℝ) ^ (4 : ℝ) ≤ (n : ℝ) := by norm_num; exact hn
    calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℝ)) := by
          rw [Real.logb_rpow (by norm_num) (by norm_num)]
      _ ≤ Real.logb 2 (n : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by positivity) h16
  have hL_pos : 0 < Real.logb 2 (n : ℝ) := by linarith
  have hL_mono : Real.logb 2 (n : ℝ) ≤ Real.logb 2 ((n + 1 : ℕ) : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) hn_pos (by push_cast; linarith)
  have hL1_pos : 0 < Real.logb 2 ((n + 1 : ℕ) : ℝ) := lt_of_lt_of_le hL_pos hL_mono
  have hL_diff : Real.logb 2 ((n + 1 : ℕ) : ℝ) ≤ Real.logb 2 (n : ℝ) + 2 / (n : ℝ) := by
    have hln : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
      have hdiv_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) / (n : ℝ) := by positivity
      have := Real.log_le_sub_one_of_pos hdiv_pos
      rw [Real.log_div (by positivity) hn_pos.ne'] at this
      have hsub : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
        push_cast; field_simp [hn_pos.ne']; ring
      linarith
    have hstep : Real.logb 2 ((n + 1 : ℕ) : ℝ) - Real.logb 2 (n : ℝ) ≤ 2 / (n : ℝ) := by
      rw [Real.logb, Real.logb, ← sub_div, div_le_iff₀ hlog2_pos]
      have h1 : 1 / (n : ℝ) ≤ 2 / (n : ℝ) * Real.log 2 := by
        have hpos : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
        have heq : 2 / (n : ℝ) * Real.log 2 = (1 / (n : ℝ)) * (2 * Real.log 2) := by ring
        nlinarith
      linarith
    linarith
  have hLL_diff : Real.logb 2 (Real.logb 2 ((n + 1 : ℕ) : ℝ)) ≤
      Real.logb 2 (Real.logb 2 (n : ℝ)) + 4 / ((n : ℝ) * Real.logb 2 (n : ℝ)) := by
    have hln : Real.log (Real.logb 2 ((n + 1 : ℕ) : ℝ)) - Real.log (Real.logb 2 (n : ℝ)) ≤
        2 / ((n : ℝ) * Real.logb 2 (n : ℝ)) := by
      have hdiv_pos : 0 < Real.logb 2 ((n + 1 : ℕ) : ℝ) / Real.logb 2 (n : ℝ) :=
        div_pos hL1_pos hL_pos
      have := Real.log_le_sub_one_of_pos hdiv_pos
      rw [Real.log_div hL1_pos.ne' hL_pos.ne'] at this
      have hratio : Real.logb 2 ((n + 1 : ℕ) : ℝ) / Real.logb 2 (n : ℝ) - 1 ≤
          2 / ((n : ℝ) * Real.logb 2 (n : ℝ)) := by
        rw [sub_le_iff_le_add, div_le_iff₀ hL_pos]
        have hmul : (2 / ((n : ℝ) * Real.logb 2 (n : ℝ)) + 1) * Real.logb 2 (n : ℝ) =
            Real.logb 2 (n : ℝ) + 2 / (n : ℝ) := by
          field_simp [hn_pos.ne', hL_pos.ne']; ring
        linarith
      linarith
    have hstep : Real.logb 2 (Real.logb 2 ((n + 1 : ℕ) : ℝ)) -
        Real.logb 2 (Real.logb 2 (n : ℝ)) ≤ 4 / ((n : ℝ) * Real.logb 2 (n : ℝ)) := by
      change Real.log (Real.logb 2 ((n + 1 : ℕ) : ℝ)) / Real.log 2 -
        Real.log (Real.logb 2 (n : ℝ)) / Real.log 2 ≤ _
      rw [← sub_div, div_le_iff₀ hlog2_pos]
      have hnn : (0 : ℝ) ≤ 2 / ((n : ℝ) * Real.logb 2 (n : ℝ)) := by positivity
      have heq : 4 / ((n : ℝ) * Real.logb 2 (n : ℝ)) * Real.log 2 =
          (2 / ((n : ℝ) * Real.logb 2 (n : ℝ))) * (2 * Real.log 2) := by ring
      have h1 : 2 / ((n : ℝ) * Real.logb 2 (n : ℝ)) ≤
          4 / ((n : ℝ) * Real.logb 2 (n : ℝ)) * Real.log 2 := by
        nlinarith
      linarith
    linarith
  have hLL_le_half : Real.logb 2 (Real.logb 2 (n : ℝ)) ≤ Real.logb 2 (n : ℝ) / 2 := by
    set y := Real.logb 2 (n : ℝ)
    rw [Real.logb, div_le_iff₀ hlog2_pos]
    have hln_y4 : Real.log (y / 4) ≤ y / 4 - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have hln_y : Real.log y = Real.log (y / 4) + 2 * Real.log 2 := by
      have hy4 : y = (y / 4) * (2 ^ 2) := by ring
      conv_lhs => rw [hy4]
      rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow]; norm_num
    nlinarith
  have hLL1_nn : 0 ≤ Real.logb 2 (Real.logb 2 ((n + 1 : ℕ) : ℝ)) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hg_step : ((n + 1 : ℕ) : ℝ) * Real.logb 2 (Real.logb 2 ((n + 1 : ℕ) : ℝ)) /
        Real.logb 2 ((n + 1 : ℕ) : ℝ) ≤
      (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) / Real.logb 2 (n : ℝ) + 1 := by
    have h1 : ((n + 1 : ℕ) : ℝ) * Real.logb 2 (Real.logb 2 ((n + 1 : ℕ) : ℝ)) /
          Real.logb 2 ((n + 1 : ℕ) : ℝ) ≤
        ((n + 1 : ℕ) : ℝ) * Real.logb 2 (Real.logb 2 ((n + 1 : ℕ) : ℝ)) /
          Real.logb 2 (n : ℝ) :=
      div_le_div_of_nonneg_left (mul_nonneg (by positivity) hLL1_nn) hL_pos hL_mono
    have h2 : ((n + 1 : ℕ) : ℝ) * Real.logb 2 (Real.logb 2 ((n + 1 : ℕ) : ℝ)) /
          Real.logb 2 (n : ℝ) ≤
        ((n : ℝ) + 1) * (Real.logb 2 (Real.logb 2 (n : ℝ)) +
          4 / ((n : ℝ) * Real.logb 2 (n : ℝ))) / Real.logb 2 (n : ℝ) := by
      calc ((n + 1 : ℕ) : ℝ) * Real.logb 2 (Real.logb 2 ((n + 1 : ℕ) : ℝ)) /
              Real.logb 2 (n : ℝ)
          ≤ ((n + 1 : ℕ) : ℝ) * (Real.logb 2 (Real.logb 2 (n : ℝ)) +
              4 / ((n : ℝ) * Real.logb 2 (n : ℝ))) / Real.logb 2 (n : ℝ) := by gcongr
        _ = ((n : ℝ) + 1) * (Real.logb 2 (Real.logb 2 (n : ℝ)) +
              4 / ((n : ℝ) * Real.logb 2 (n : ℝ))) / Real.logb 2 (n : ℝ) := by
            rw [Nat.cast_add_one]
    have h3 : ((n : ℝ) + 1) * (Real.logb 2 (Real.logb 2 (n : ℝ)) +
          4 / ((n : ℝ) * Real.logb 2 (n : ℝ))) / Real.logb 2 (n : ℝ) =
        (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) / Real.logb 2 (n : ℝ) +
        Real.logb 2 (Real.logb 2 (n : ℝ)) / Real.logb 2 (n : ℝ) +
        4 * ((n : ℝ) + 1) / ((n : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2) := by
      field_simp [hn_pos.ne', hL_pos.ne']
    have hterm1 : Real.logb 2 (Real.logb 2 (n : ℝ)) / Real.logb 2 (n : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hL_pos]; linarith
    have hterm2 : 4 * ((n : ℝ) + 1) / ((n : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hLsq : (16 : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ 2 := by nlinarith
      nlinarith
    linarith
  have hg_nn : 0 ≤ (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) / Real.logb 2 (n : ℝ) := by
    have : 0 ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) := Real.logb_nonneg (by norm_num) (by linarith)
    positivity
  calc targetK (n + 1)
      ≤ Nat.ceil ((n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) / Real.logb 2 (n : ℝ) + 1) :=
        Nat.ceil_mono hg_step
    _ = targetK n + 1 := Nat.ceil_add_one hg_nn

/-- `targetK n → ∞` as `n → ∞`. -/
theorem tendsto_targetK_atTop : Tendsto targetK atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro K
  have hev := eventually_mul_logb_rpow_le_rpow 1 (by norm_num : (0 : ℝ) < 1 / 2) 1
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev
  refine ⟨max (max N₁ 16) (K ^ 2), fun n hn ↦ ?_⟩
  have h1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have h16 : 16 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hK2 : K ^ 2 ≤ n := le_trans (le_max_right _ _) hn
  have hlog_le : Real.logb 2 (n : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    simpa [Real.rpow_one] using hN₁ n h1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hL_ge4 : (4 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have h16R : (2 : ℝ) ^ (4 : ℝ) ≤ (n : ℝ) := by norm_num; exact_mod_cast h16
    calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℝ)) := by
          rw [Real.logb_rpow (by norm_num) (by norm_num)]
      _ ≤ Real.logb 2 (n : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by positivity) h16R
  have hLL_ge1 : (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) := by
    rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
  have hK_le : (K : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    have hsq : (K : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hK2
    calc (K : ℝ) = ((K : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg K)]; norm_num
      _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
          apply Real.rpow_le_rpow (by positivity)
          · simpa [Real.rpow_two] using hsq
          · norm_num
  have hge_K : (K : ℝ) ≤ (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) / Real.logb 2 (n : ℝ) := by
    have hL_pos : 0 < Real.logb 2 (n : ℝ) := by linarith
    rw [le_div_iff₀ hL_pos]
    calc (K : ℝ) * Real.logb 2 (n : ℝ)
        ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul hK_le hlog_le hL_pos.le (by positivity)
      _ = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
      _ ≤ (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) := by nlinarith
  exact Nat.le_ceil _ |> fun h ↦ by exact_mod_cast hge_K.trans h

/-- Discrete intermediate value theorem for `targetK`: for every threshold `N₀`, every
sufficiently large `k` is attained exactly as `k = targetK n` for some `n ≥ N₀`. -/
theorem exists_n_with_targetK_eq (N₀ : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∃ n : ℕ, N₀ ≤ n ∧ targetK n = k := by
  let M₀ := max N₀ 16
  refine eventually_atTop.mpr ⟨targetK M₀, fun k hk ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := tendsto_atTop_atTop.mp tendsto_targetK_atTop k
  let N := max M₀ N₁
  have hN_ge : k ≤ targetK N := hN₁ N (le_max_right _ _)
  have hM₀_le : M₀ ≤ N := le_max_left _ _
  have hind : ∀ d : ℕ, ∀ m : ℕ, M₀ ≤ m → targetK m ≤ k → k ≤ targetK (m + d) →
      ∃ n : ℕ, M₀ ≤ n ∧ targetK n = k := by
    intro d
    induction d with
    | zero =>
      intro m hm hle hge
      exact ⟨m, hm, le_antisymm hle hge⟩
    | succ d ih =>
      intro m hm hle hge
      by_cases hstep : targetK (m + 1) ≤ k
      · exact ih (m + 1) (by omega) hstep (by simpa [Nat.add_assoc, Nat.add_comm 1 d] using hge)
      · have hsucc := targetK_succ_le (by omega : 16 ≤ m)
        exact ⟨m, hm, by omega⟩
  obtain ⟨n, hnM, hnk⟩ := hind (N - M₀) M₀ le_rfl hk (by rwa [Nat.add_sub_of_le hM₀_le])
  exact ⟨n, le_trans (le_max_left _ _) hnM, hnk⟩

/-- The LP optimum of an unweighted subgraph `G ≤ permSimpleGraph σ` is at most `3 n`. -/
theorem lpOpt_ofUnweightedGraph_le_three_mul {n : ℕ} {σ : Fin 3 → Equiv.Perm (Fin n)}
    {G : SimpleGraph (Fin n)} (hconn : G.Connected) (hGle : G ≤ permSimpleGraph σ)
    (T : Finset (Fin n)) :
    lpOpt (ZeroExtInstance.ofUnweightedGraph G hconn T) ≤ 3 * (n : ℝ) := by
  classical
  have h1 := lpOpt_ofUnweightedGraph_le G hconn T
  have h3 : (G.edgeFinset.card : ℝ) ≤ 3 * (n : ℝ) := by
    exact_mod_cast subgraph_permSimpleGraph_edgeFinset_card_le σ hGle
  exact h1.trans h3

/-- If `badMultiEdgeCount σ + shortCycleCount (permSimpleGraph σ) L < 2 * n`, then
`highGirthGraph (permSimpleGraph σ) hconn r L` has strictly more than `n` edges and is therefore
not acyclic (not a tree). -/
theorem not_isAcyclic_highGirthGraph {n L : ℕ} {σ : Fin 3 → Equiv.Perm (Fin n)}
    (hconn : (permSimpleGraph σ).Connected) (r : Fin n)
    (hdel : badMultiEdgeCount σ + shortCycleCount (permSimpleGraph σ) L < 2 * n) :
    ¬ (highGirthGraph (permSimpleGraph σ) hconn r L).IsAcyclic := by
  classical
  intro hacyc
  let G := highGirthGraph (permSimpleGraph σ) hconn r L
  have htree : G.IsTree := ⟨highGirthGraph_connected (permSimpleGraph σ) hconn r L, hacyc⟩
  have hG_edges : G.edgeFinset.card + 1 = n := by
    simpa [Fintype.card_fin] using htree.card_edgeFinset
  let GoodDir : Finset (Fin n × Fin 3) := Finset.univ \ badMultiEdgeSet σ
  have hGood_card : 3 * n - badMultiEdgeCount σ ≤ GoodDir.card := by
    rw [badMultiEdgeCount_eq_card, card_sdiff, Finset.inter_univ, card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
    omega
  have hG'_ge : GoodDir.card ≤ (permSimpleGraph σ).edgeFinset.card := by
    refine Finset.card_le_card_of_injOn (fun p : Fin n × Fin 3 ↦ s(p.1, σ p.2 p.1)) ?_ ?_
    · intro p hp
      have hnotb : p ∉ badMultiEdgeSet σ := (mem_sdiff.mp (mem_coe.mp hp)).2
      exact mem_coe.mpr (SimpleGraph.mem_edgeFinset.mpr (adj_of_not_mem_badMultiEdgeSet hnotb))
    · intro p₁ hp₁ p₂ hp₂ hEq
      have hnotb : p₁ ∉ badMultiEdgeSet σ := (mem_sdiff.mp (mem_coe.mp hp₁)).2
      exact (eq_of_sym2_eq_of_not_mem_badMultiEdgeSet hnotb hEq.symm).symm
  have hsdiff : ((permSimpleGraph σ).edgeFinset \ G.edgeFinset).card ≤
      shortCycleCount (permSimpleGraph σ) L :=
    card_sdiff_highGirthGraph_le (permSimpleGraph σ) hconn r L
  have hsub : G.edgeFinset ⊆ (permSimpleGraph σ).edgeFinset :=
    SimpleGraph.edgeFinset_mono (highGirthGraph_le (permSimpleGraph σ) hconn r L)
  have hsum := Finset.card_sdiff_add_card_eq_card hsub
  omega

/-- Union bound over Lemma 3.4, Observation 3.3, and Lemma 3.7 yielding a deterministic good
permutation triple `σ : Fin 3 → Equiv.Perm (Fin n)`. -/
private theorem exists_good_permTriple {n Lcl Dcl : ℕ} (hn100 : 2 ^ 100 ≤ n)
    (hL_ge100 : (100 : ℝ) ≤ Real.logb 2 (n : ℝ))
    (h37 : ((badSmallClusterTriples n Lcl Dcl).card : ℝ) / ((n ! : ℝ) ^ 3) ≤
      1 / Real.logb 2 (n : ℝ) + (n : ℝ) ^ (-(n : ℝ) / 12)) :
    let Lg : ℕ := Nat.floor (Real.logb 2 (n : ℝ) / 100)
    ∃ σ : Fin 3 → Equiv.Perm (Fin n),
      1 / 12 ≤ permConductance σ ∧
      (shortCycleCount (permSimpleGraph σ) Lg + badMultiEdgeCount σ : ℝ) <
        (n : ℝ) ^ (3 / 10 : ℝ) ∧
      ∀ (c : Fin n → Fin Lcl) (R : Fin Lcl → Fin Lcl → Bool),
        ValidColoringPair n Lcl Dcl c R →
          n ≤ 10 * unfriendlyDirectedCount (σ 0) c R ∨
          n ≤ 10 * unfriendlyDirectedCount (σ 2) c R := by
  classical
  intro Lg
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hL_pos : 0 < Real.logb 2 (n : ℝ) := by linarith
  have hfac_pos : (0 : ℝ) < (n ! : ℝ) ^ 3 := by positivity
  let Bad1 := Finset.univ.filter fun σ : Fin 3 → Equiv.Perm (Fin n) ↦ permConductance σ < 1 / 12
  let Bad2 := Finset.univ.filter fun σ : Fin 3 → Equiv.Perm (Fin n) ↦
    (n : ℝ) ^ (3 / 10 : ℝ) ≤ (shortCycleCount (permSimpleGraph σ) Lg + badMultiEdgeCount σ : ℝ)
  let Bad3 := badSmallClusterTriples n Lcl Dcl
  have hB1 : (Bad1.card : ℝ) / ((n ! : ℝ) ^ 3) ≤ 6 / (n : ℝ) :=
    prob_permConductance_lt_le (by omega)
  have hB2 : (Bad2.card : ℝ) / ((n ! : ℝ) ^ 3) ≤ (n : ℝ) ^ (-(1 / 5 : ℝ)) :=
    prob_shortCycle_or_badMulti_ge_le hn100
  have hsum_lt1 : ((Bad1 ∪ Bad2 ∪ Bad3).card : ℝ) < ((n ! : ℝ) ^ 3) := by
    have hcard_le : ((Bad1 ∪ Bad2 ∪ Bad3).card : ℝ) ≤
        (Bad1.card : ℝ) + (Bad2.card : ℝ) + (Bad3.card : ℝ) := by
      have h1 := card_union_le (Bad1 ∪ Bad2) Bad3
      have h2 := card_union_le Bad1 Bad2
      exact_mod_cast (by omega : (Bad1 ∪ Bad2 ∪ Bad3).card ≤ Bad1.card + Bad2.card + Bad3.card)
    have h6n : 6 / (n : ℝ) ≤ 1 / 10 := by
      rw [div_le_div_iff₀ hn_pos (by norm_num)]
      have : (60 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 60 ≤ n)
      linarith
    have hn15 : (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ 1 / 10 := by
      have h10_5 : (10 : ℝ) ^ (5 : ℕ) ≤ (n : ℝ) := by
        have : 10 ^ 5 ≤ n := by omega
        exact_mod_cast this
      rw [Real.rpow_neg hn_pos.le, show (1 / 10 : ℝ) = (10 : ℝ)⁻¹ by norm_num]
      refine inv_anti₀ (by norm_num : (0 : ℝ) < 10) ?_
      calc (10 : ℝ) = ((10 : ℝ) ^ (5 : ℝ)) ^ (1 / 5 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (n : ℝ) ^ (1 / 5 : ℝ) := by
            apply Real.rpow_le_rpow (by positivity)
            · simpa [Real.rpow_natCast] using h10_5
            · norm_num
    have h1L : 1 / Real.logb 2 (n : ℝ) ≤ 1 / 100 := by
      rw [div_le_div_iff₀ hL_pos (by norm_num)]; linarith
    have hn12 : (n : ℝ) ^ (-(n : ℝ) / 12) ≤ 1 / 10 := by
      have hle : (n : ℝ) ^ (-(n : ℝ) / 12) ≤ (n : ℝ) ^ (-(1 / 5 : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le hn1
        have : (12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 12 ≤ n)
        linarith
      exact hle.trans hn15
    have hprob_lt : ((Bad1 ∪ Bad2 ∪ Bad3).card : ℝ) / ((n ! : ℝ) ^ 3) < 1 := by
      calc ((Bad1 ∪ Bad2 ∪ Bad3).card : ℝ) / ((n ! : ℝ) ^ 3)
          ≤ ((Bad1.card : ℝ) + (Bad2.card : ℝ) + (Bad3.card : ℝ)) / ((n ! : ℝ) ^ 3) :=
            div_le_div_of_nonneg_right hcard_le hfac_pos.le
        _ = (Bad1.card : ℝ) / ((n ! : ℝ) ^ 3) + (Bad2.card : ℝ) / ((n ! : ℝ) ^ 3) +
              (Bad3.card : ℝ) / ((n ! : ℝ) ^ 3) := by ring
        _ ≤ 6 / (n : ℝ) + (n : ℝ) ^ (-(1 / 5 : ℝ)) +
              (1 / Real.logb 2 (n : ℝ) + (n : ℝ) ^ (-(n : ℝ) / 12)) := by linarith
        _ < 1 := by linarith
    rwa [div_lt_one hfac_pos] at hprob_lt
  have hex_good : ∃ σ : Fin 3 → Equiv.Perm (Fin n), σ ∉ Bad1 ∪ Bad2 ∪ Bad3 := by
    by_contra hall
    push Not at hall
    have huniv : Finset.univ ⊆ Bad1 ∪ Bad2 ∪ Bad3 := fun σ _ ↦ hall σ
    have hc : (n !) ^ 3 ≤ (Bad1 ∪ Bad2 ∪ Bad3).card := by
      have := card_le_card huniv
      simpa [card_univ, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin] using this
    have hcR : ((n ! : ℝ) ^ 3) ≤ ((Bad1 ∪ Bad2 ∪ Bad3).card : ℝ) := by exact_mod_cast hc
    linarith
  obtain ⟨σ, hσ_good⟩ := hex_good
  refine ⟨σ, ?_, ?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    exact hσ_good (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hlt⟩)))
  · by_contra hge
    push Not at hge
    exact hσ_good (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hge⟩)))
  · intro c R hval
    by_contra hnot
    push Not at hnot
    exact hσ_good (mem_union_right _
      (mem_badSmallClusterTriples.mpr ⟨c, R, hval, hnot.1, hnot.2⟩))

/-- Deterministic lower bound on `s.cost` for any `SteinerSolution` of a good high-girth
expander instance `(σ, G, T)` on `Fin n`. -/
private theorem steiner_cost_lower_of_good_instance {n : ℕ} {ε C : ℝ}
    (hn100 : 2 ^ 100 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1) (hC : 0 < C)
    (hL_ge100 : (100 : ℝ) ≤ Real.logb 2 (n : ℝ))
    (hll_ge2 : (2 : ℝ) ≤ Real.logb 2 (Real.logb 2 (n : ℝ)))
    (hll_ge_eps : 14400 / ε ≤ Real.logb 2 (Real.logb 2 (n : ℝ)))
    (hn93 : (40 : ℝ) * Real.logb 2 (n : ℝ) ≤ (n : ℝ) ^ (7 / 100 : ℝ))
    (hn30 : (24 : ℝ) * Real.logb 2 (n : ℝ) ≤ (n : ℝ) ^ (7 / 10 : ℝ))
    (hk_big : (1 : ℝ) ≤ (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) / Real.logb 2 (n : ℝ))
    (hC_ll : (2 * C) * Real.logb 2 (Real.logb 2 (n : ℝ)) + 1 ≤
      (Real.logb 2 (n : ℝ)) ^ (ε / 2))
    (hk_le_n : targetK n ≤ n) (h10k_le_n : 10 * targetK n ≤ n)
    {σ : Fin 3 → Equiv.Perm (Fin n)} (hΦ : 1 / 12 ≤ permConductance σ)
    (hdel_lt : (shortCycleCount (permSimpleGraph σ) (Nat.floor (Real.logb 2 (n : ℝ) / 100)) +
      badMultiEdgeCount σ : ℝ) < (n : ℝ) ^ (3 / 10 : ℝ))
    (hgood37 : ∀ (c : Fin n → Fin (Nat.floor ((1 : ℝ) * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ (ε / 2))))
      (R : Fin (Nat.floor ((1 : ℝ) * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ (ε / 2))) →
        Fin (Nat.floor ((1 : ℝ) * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ (ε / 2))) → Bool),
      ValidColoringPair n (Nat.floor ((1 : ℝ) * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ (ε / 2)))
        (Nat.floor ((Real.logb 2 (n : ℝ)) ^ ((1 / 10 : ℝ) * (ε / 2)))) c R →
        n ≤ 10 * unfriendlyDirectedCount (σ 0) c R ∨
        n ≤ 10 * unfriendlyDirectedCount (σ 2) c R)
    {T : Finset (Fin n)} (hTcard : T.card = targetK n) (hT2 : 2 ≤ T.card)
    (s : SteinerSolution (ZeroExtInstance.ofUnweightedGraph
      (highGirthGraph (permSimpleGraph σ) (connected_of_permConductance_ge (by omega) hΦ)
        ⟨0, by omega⟩ (Nat.floor (Real.logb 2 (n : ℝ) / 100)))
      (highGirthGraph_connected (permSimpleGraph σ) (connected_of_permConductance_ge (by omega) hΦ)
        ⟨0, by omega⟩ (Nat.floor (Real.logb 2 (n : ℝ) / 100))) T))
    (hs_size : (s.size : ℝ) ≤ C * (targetK n : ℝ) * (Real.logb 2 (targetK n : ℝ)) ^ (1 - ε)) :
    (1 / 5000000000 : ℝ) * ε * Real.logb 2 (Real.logb 2 (targetK n : ℝ)) *
        lpOpt (ZeroExtInstance.ofUnweightedGraph
          (highGirthGraph (permSimpleGraph σ) (connected_of_permConductance_ge (by omega) hΦ)
            ⟨0, by omega⟩ (Nat.floor (Real.logb 2 (n : ℝ) / 100)))
          (highGirthGraph_connected (permSimpleGraph σ)
            (connected_of_permConductance_ge (by omega) hΦ)
            ⟨0, by omega⟩ (Nat.floor (Real.logb 2 (n : ℝ) / 100))) T) ≤ s.cost := by
  classical
  let ε' : ℝ := ε / 2
  have hε'0 : 0 < ε' := by positivity
  have hε'1 : ε' ≤ 1 := by dsimp only [ε']; linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hL_pos : 0 < Real.logb 2 (n : ℝ) := by linarith
  let Lg : ℕ := Nat.floor (Real.logb 2 (n : ℝ) / 100)
  let Lcl : ℕ := Nat.floor ((1 : ℝ) * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ ε')
  let Dcl : ℕ := Nat.floor ((Real.logb 2 (n : ℝ)) ^ ((1 / 10 : ℝ) * ε'))
  have hconn' : (permSimpleGraph σ).Connected := connected_of_permConductance_ge (by omega) hΦ
  let r₀ : Fin n := ⟨0, by omega⟩
  let G : SimpleGraph (Fin n) := highGirthGraph (permSimpleGraph σ) hconn' r₀ Lg
  have hGconn : G.Connected := highGirthGraph_connected (permSimpleGraph σ) hconn' r₀ Lg
  have hGle : G ≤ permSimpleGraph σ := highGirthGraph_le (permSimpleGraph σ) hconn' r₀ Lg
  have hT_ge : (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) / Real.logb 2 (n : ℝ) ≤
      (T.card : ℝ) := by
    rw [hTcard]; exact Nat.le_ceil _
  have hdel_G : badMultiEdgeCount σ + ((permSimpleGraph σ).edgeFinset \ G.edgeFinset).card ≤
      badMultiEdgeCount σ + shortCycleCount (permSimpleGraph σ) Lg :=
    Nat.add_le_add_left (card_sdiff_highGirthGraph_le (permSimpleGraph σ) hconn' r₀ Lg) _
  have hdel_R : (badMultiEdgeCount σ + ((permSimpleGraph σ).edgeFinset \ G.edgeFinset).card : ℝ) <
      (n : ℝ) ^ (3 / 10 : ℝ) := by
    have h1 : (badMultiEdgeCount σ + ((permSimpleGraph σ).edgeFinset \ G.edgeFinset).card : ℝ) ≤
        (shortCycleCount (permSimpleGraph σ) Lg + badMultiEdgeCount σ : ℝ) := by
      exact_mod_cast (by omega : badMultiEdgeCount σ +
        ((permSimpleGraph σ).edgeFinset \ G.edgeFinset).card ≤
        shortCycleCount (permSimpleGraph σ) Lg + badMultiEdgeCount σ)
    linarith
  have hnot_acyc : ¬ G.IsAcyclic := by
    apply not_isAcyclic_highGirthGraph
    have hle_n : (n : ℝ) ^ (3 / 10 : ℝ) ≤ (n : ℝ) := by
      simpa [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (3 / 10 : ℝ) ≤ 1)
    have hlt2n : (badMultiEdgeCount σ + shortCycleCount (permSimpleGraph σ) Lg : ℝ) <
        2 * (n : ℝ) := by
      linarith
    exact_mod_cast hlt2n
  have hdiam : (G.diam : ℝ) ≤ 53 * Real.logb 2 (n : ℝ) := by
    have h1 := diam_highGirthGraph_le_of_conductance (by omega) hΦ r₀ Lg
    linarith
  have hgirth_ge : Real.logb 2 (n : ℝ) / 100 ≤ (G.girth : ℝ) := by
    have h1 : Lg + 1 ≤ G.girth := highGirthGraph_girth_ge (permSimpleGraph σ) hconn' r₀ Lg hnot_acyc
    have h2 : Real.logb 2 (n : ℝ) / 100 < (Lg : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1R : ((Lg : ℝ) + 1) ≤ (G.girth : ℝ) := by exact_mod_cast h1
    linarith
  have hgirth_pos : (0 : ℝ) < (G.girth : ℝ) := by linarith
  have hdg_le : (G.diam : ℝ) / (G.girth : ℝ) ≤ 5300 := by
    rw [div_le_iff₀ hgirth_pos]
    nlinarith
  obtain ⟨cs, hcs_size, hcs_cost⟩ := exists_canonical_of_steinerSolution hGconn hnot_acyc
    (Finset.card_pos.mp (by omega)) s
  have hs_le_Lcl : s.size ≤ Lcl := by
    have hk_le_twice : (targetK n : ℝ) ≤
        2 * (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) / Real.logb 2 (n : ℝ) := by
      have h1 : (targetK n : ℝ) <
          (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) / Real.logb 2 (n : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have heq : 2 * (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) / Real.logb 2 (n : ℝ) =
          2 * ((n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) / Real.logb 2 (n : ℝ)) := by ring
      linarith
    have hlogk_le : Real.logb 2 (targetK n : ℝ) ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (by omega : 0 < targetK n))
        (by exact_mod_cast hk_le_n)
    have hlogk_nn : 0 ≤ Real.logb 2 (targetK n : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ targetK n))
    have hpow_le : (Real.logb 2 (targetK n : ℝ)) ^ (1 - ε) ≤ (Real.logb 2 (n : ℝ)) ^ (1 - ε) :=
      Real.rpow_le_rpow hlogk_nn hlogk_le (by linarith)
    have hreal : (s.size : ℝ) ≤ (1 : ℝ) * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ ε' := by
      have hsplit : (Real.logb 2 (n : ℝ)) ^ (1 - ε) / Real.logb 2 (n : ℝ) =
          1 / (Real.logb 2 (n : ℝ)) ^ ε := by
        have h1 : (Real.logb 2 (n : ℝ)) ^ (1 - ε) / Real.logb 2 (n : ℝ) =
            (Real.logb 2 (n : ℝ)) ^ (-ε) := by
          rw [div_eq_iff hL_pos.ne', ← Real.rpow_add_one hL_pos.ne']; congr 1; ring
        rw [h1, Real.rpow_neg hL_pos.le, one_div]
      have hsplit2 : (Real.logb 2 (n : ℝ)) ^ ε =
          (Real.logb 2 (n : ℝ)) ^ ε' * (Real.logb 2 (n : ℝ)) ^ ε' := by
        rw [← Real.rpow_add hL_pos]; congr 1; dsimp only [ε']; ring
      have hLε'_pos : 0 < (Real.logb 2 (n : ℝ)) ^ ε' := Real.rpow_pos_of_pos hL_pos ε'
      calc (s.size : ℝ)
          ≤ C * (targetK n : ℝ) * (Real.logb 2 (targetK n : ℝ)) ^ (1 - ε) := hs_size
        _ ≤ C * (2 * (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) / Real.logb 2 (n : ℝ)) *
              (Real.logb 2 (n : ℝ)) ^ (1 - ε) := by
            have h1 := mul_le_mul_of_nonneg_left hk_le_twice hC.le
            exact mul_le_mul h1 hpow_le (Real.rpow_nonneg hlogk_nn _) (by positivity)
        _ = (2 * C * Real.logb 2 (Real.logb 2 (n : ℝ))) * (n : ℝ) *
              ((Real.logb 2 (n : ℝ)) ^ (1 - ε) / Real.logb 2 (n : ℝ)) := by ring
        _ = (2 * C * Real.logb 2 (Real.logb 2 (n : ℝ))) * (n : ℝ) /
              ((Real.logb 2 (n : ℝ)) ^ ε' * (Real.logb 2 (n : ℝ)) ^ ε') := by
            rw [hsplit, hsplit2]; ring
        _ ≤ ((Real.logb 2 (n : ℝ)) ^ ε') * (n : ℝ) /
              ((Real.logb 2 (n : ℝ)) ^ ε' * (Real.logb 2 (n : ℝ)) ^ ε') := by
            gcongr; linarith
        _ = (1 : ℝ) * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ ε' := by
            field_simp [hLε'_pos.ne']
    exact Nat.le_floor hreal
  have h7D : 7 ^ Nat.floor (ε' * Real.logb 2 (Real.logb 2 (n : ℝ)) / 30) ≤ Dcl := by
    apply Nat.le_floor
    set r := Nat.floor (ε' * Real.logb 2 (Real.logb 2 (n : ℝ)) / 30)
    have hr_le : (r : ℝ) ≤ ε' * Real.logb 2 (Real.logb 2 (n : ℝ)) / 30 :=
      Nat.floor_le (by positivity)
    calc ((7 ^ r : ℕ) : ℝ) = (7 : ℝ) ^ r := by push_cast; rfl
      _ ≤ ((2 : ℝ) ^ (3 : ℕ)) ^ r := pow_le_pow_left₀ (by norm_num) (by norm_num) r
      _ = (2 : ℝ) ^ ((3 * r : ℕ) : ℝ) := by rw [← pow_mul, Real.rpow_natCast]
      _ ≤ (2 : ℝ) ^ (((1 / 10 : ℝ) * ε') * Real.logb 2 (Real.logb 2 (n : ℝ))) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          push_cast; linarith
      _ = ((2 : ℝ) ^ (Real.logb 2 (Real.logb 2 (n : ℝ)))) ^ ((1 / 10 : ℝ) * ε') := by
          rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
      _ = (Real.logb 2 (n : ℝ)) ^ ((1 / 10 : ℝ) * ε') := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) hL_pos]
  have hdel_n : (badMultiEdgeCount σ + ((permSimpleGraph σ).edgeFinset \ G.edgeFinset).card : ℝ) ≤
      (n : ℝ) / 20 := by
    have h20 : (n : ℝ) ^ (3 / 10 : ℝ) ≤ (n : ℝ) / 20 := by
      have h1 : (20 : ℝ) ≤ (n : ℝ) ^ (7 / 10 : ℝ) := by nlinarith
      calc (n : ℝ) ^ (3 / 10 : ℝ)
          = (n : ℝ) ^ (3 / 10 : ℝ) * ((n : ℝ) ^ (7 / 10 : ℝ) / (n : ℝ) ^ (7 / 10 : ℝ)) := by
            field_simp [(Real.rpow_pos_of_pos hn_pos _).ne']
        _ = (n : ℝ) / (n : ℝ) ^ (7 / 10 : ℝ) := by
            rw [mul_div_assoc', ← Real.rpow_add hn_pos]; norm_num
        _ ≤ (n : ℝ) / 20 := div_le_div_of_nonneg_left hn_pos.le (by norm_num) h1
    linarith
  have hdel_T : badMultiEdgeCount σ + ((permSimpleGraph σ).edgeFinset \ G.edgeFinset).card ≤
      T.card / 12 := by
    have h12 : (n : ℝ) ^ (3 / 10 : ℝ) + 1 ≤ (T.card : ℝ) / 12 := by
      have hdiv : (n : ℝ) ^ (3 / 10 : ℝ) ≤ (n : ℝ) / (24 * Real.logb 2 (n : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        calc (n : ℝ) ^ (3 / 10 : ℝ) * (24 * Real.logb 2 (n : ℝ))
            ≤ (n : ℝ) ^ (3 / 10 : ℝ) * (n : ℝ) ^ (7 / 10 : ℝ) := by gcongr
          _ = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
      have hT12 : (n : ℝ) / (6 * Real.logb 2 (n : ℝ)) ≤ (T.card : ℝ) / 12 := by
        have : (n : ℝ) * 2 / Real.logb 2 (n : ℝ) ≤ (T.card : ℝ) := by
          calc (n : ℝ) * 2 / Real.logb 2 (n : ℝ)
              ≤ (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) / Real.logb 2 (n : ℝ) := by gcongr
            _ ≤ (T.card : ℝ) := hT_ge
        linarith [show (n : ℝ) * 2 / Real.logb 2 (n : ℝ) / 12 =
          (n : ℝ) / (6 * Real.logb 2 (n : ℝ)) by ring]
      have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (3 / 10 : ℝ) :=
        Real.one_le_rpow hn1 (by norm_num)
      have h24eq : (n : ℝ) / (24 * Real.logb 2 (n : ℝ)) * 2 =
          (n : ℝ) / (12 * Real.logb 2 (n : ℝ)) := by ring
      have h126 : (n : ℝ) / (12 * Real.logb 2 (n : ℝ)) ≤
          (n : ℝ) / (6 * Real.logb 2 (n : ℝ)) := by
        have hpos : (0 : ℝ) ≤ (n : ℝ) / Real.logb 2 (n : ℝ) := by positivity
        linarith [show (n : ℝ) / (12 * Real.logb 2 (n : ℝ)) =
            (1 / 12 : ℝ) * ((n : ℝ) / Real.logb 2 (n : ℝ)) by ring,
          show (n : ℝ) / (6 * Real.logb 2 (n : ℝ)) =
            (1 / 6 : ℝ) * ((n : ℝ) / Real.logb 2 (n : ℝ)) by ring]
      linarith
    have hdiv12 : (T.card : ℝ) / 12 - 1 ≤ ((T.card / 12 : ℕ) : ℝ) := by
      have : T.card < 12 * (T.card / 12 + 1) := by omega
      have hR : (T.card : ℝ) < 12 * (((T.card / 12 : ℕ) : ℝ) + 1) := by exact_mod_cast this
      linarith
    have hnatR : (badMultiEdgeCount σ +
        ((permSimpleGraph σ).edgeFinset \ G.edgeFinset).card : ℝ) ≤ ((T.card / 12 : ℕ) : ℝ) := by
      linarith
    exact_mod_cast hnatR
  have hn93_T : (n : ℝ) ^ (93 / 100 : ℝ) ≤ (T.card : ℝ) / 40 := by
    have h1 : (n : ℝ) ^ (93 / 100 : ℝ) ≤ (n : ℝ) / (40 * Real.logb 2 (n : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      calc (n : ℝ) ^ (93 / 100 : ℝ) * (40 * Real.logb 2 (n : ℝ))
          ≤ (n : ℝ) ^ (93 / 100 : ℝ) * (n : ℝ) ^ (7 / 100 : ℝ) := by gcongr
        _ = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
    have h2 : (n : ℝ) / (40 * Real.logb 2 (n : ℝ)) ≤ (T.card : ℝ) / 40 := by
      have : (n : ℝ) / Real.logb 2 (n : ℝ) ≤ (T.card : ℝ) := by
        calc (n : ℝ) / Real.logb 2 (n : ℝ)
            = (n : ℝ) * 1 / Real.logb 2 (n : ℝ) := by ring
          _ ≤ (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) / Real.logb 2 (n : ℝ) := by
              gcongr; linarith
          _ ≤ (T.card : ℝ) := hT_ge
      linarith [show (n : ℝ) / (40 * Real.logb 2 (n : ℝ)) =
        (n : ℝ) / Real.logb 2 (n : ℝ) / 40 by ring]
    exact h1.trans h2
  have hcs_lb := canonical_cost_ge (by omega) hε'0 hε'1 hΦ hGconn hGle h7D hdel_n hdel_T
    (by rwa [hTcard]) hT_ge hn93_T hgood37 cs (hcs_size.trans hs_le_Lcl)
  have hG_edges_le : (G.edgeFinset.card : ℝ) ≤ 3 * (n : ℝ) := by
    exact_mod_cast subgraph_permSimpleGraph_edgeFinset_card_le σ hGle
  have hcs_ub : cs.toSteiner.cost ≤ 667800 * s.cost + 6 * (n : ℝ) := by
    have h126 : 126 * (G.diam : ℝ) / (G.girth : ℝ) ≤ 667800 := by
      have heq : 126 * (G.diam : ℝ) / (G.girth : ℝ) = 126 * ((G.diam : ℝ) / (G.girth : ℝ)) := by
        ring
      linarith only [hdg_le, heq]
    have hs_nn : 0 ≤ s.cost := s.cost_nonneg
    nlinarith only [hcs_cost, h126, hs_nn, hG_edges_le]
  have h6n_small : 6 * (n : ℝ) ≤ (ε / 2400) * (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) := by
    have hmul : (14400 : ℝ) ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) * ε :=
      (div_le_iff₀ hε0).mp hll_ge_eps
    have hmul' : (14400 : ℝ) * (n : ℝ) ≤
        ε * (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) := by
      nlinarith only [hmul, hn_pos]
    linarith only [hmul']
  have hs_cost_lb : (ε / 2400) * (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) ≤
      667800 * s.cost := by
    dsimp only [ε'] at hcs_lb
    linarith only [hcs_lb, hcs_ub, h6n_small]
  have hll_k_le : Real.logb 2 (Real.logb 2 (targetK n : ℝ)) ≤
      Real.logb 2 (Real.logb 2 (n : ℝ)) := by
    have hk2 : 2 ≤ targetK n := by omega
    have hlogk_pos : 0 < Real.logb 2 (targetK n : ℝ) := by
      have : (1 : ℝ) ≤ Real.logb 2 (targetK n : ℝ) := by
        rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
        exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hk2)
      linarith
    exact Real.logb_le_logb_of_le (by norm_num) hlogk_pos
      (Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (by omega : 0 < targetK n))
        (by exact_mod_cast hk_le_n))
  have hlp_le : lpOpt (ZeroExtInstance.ofUnweightedGraph G hGconn T) ≤ 3 * (n : ℝ) :=
    lpOpt_ofUnweightedGraph_le_three_mul hGconn hGle T
  have hlp_nn : 0 ≤ lpOpt (ZeroExtInstance.ofUnweightedGraph G hGconn T) := lpOpt_nonneg _
  have hll_n_nn : 0 ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) := by linarith only [hll_ge2]
  have hstep1 : (1 / 5000000000 : ℝ) * ε * Real.logb 2 (Real.logb 2 (targetK n : ℝ)) *
      lpOpt (ZeroExtInstance.ofUnweightedGraph G hGconn T) ≤
      (1 / 5000000000 : ℝ) * ε * Real.logb 2 (Real.logb 2 (n : ℝ)) * (3 * (n : ℝ)) := by
    have h1 : (1 / 5000000000 : ℝ) * ε * Real.logb 2 (Real.logb 2 (targetK n : ℝ)) ≤
        (1 / 5000000000 : ℝ) * ε * Real.logb 2 (Real.logb 2 (n : ℝ)) := by gcongr
    exact mul_le_mul h1 hlp_le hlp_nn (by positivity)
  have hstep2 : (1 / 5000000000 : ℝ) * ε * Real.logb 2 (Real.logb 2 (n : ℝ)) * (3 * (n : ℝ)) ≤
      s.cost := by
    have hnn : 0 ≤ ε * (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) := by positivity
    linarith only [hs_cost_lb, hnn]
  exact hstep1.trans hstep2

/-- Existence of a hard `0EwSN` instance on `Fin n` with exactly `targetK n` terminals for all
sufficiently large `n`. -/
theorem exists_hard_instance_of_large_n {ε C : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop,
      ∃ (G : SimpleGraph (Fin n)) (hconn : G.Connected) (T : Finset (Fin n)),
        T.card = targetK n ∧
        1 ≤ lpOpt (ZeroExtInstance.ofUnweightedGraph G hconn T) ∧
        lpOpt (ZeroExtInstance.ofUnweightedGraph G hconn T) ≤ 3 * (n : ℝ) ∧
        ∀ s : SteinerSolution (ZeroExtInstance.ofUnweightedGraph G hconn T),
          (s.size : ℝ) ≤ C * (targetK n : ℝ) * (Real.logb 2 (targetK n : ℝ)) ^ (1 - ε) →
          (1 / 5000000000 : ℝ) * ε * Real.logb 2 (Real.logb 2 (targetK n : ℝ)) *
              lpOpt (ZeroExtInstance.ofUnweightedGraph G hconn T) ≤ s.cost := by
  classical
  let ε' : ℝ := ε / 2
  have hε'0 : 0 < ε' := by positivity
  have hev37 := lemma_3_7_small_clusters hε'0 zero_lt_one
  have hev_log_big : ∀ᶠ n : ℕ in atTop, (100 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    simpa [Real.rpow_one] using eventually_le_logb_rpow zero_lt_one 100
  have hev_ll_big : ∀ᶠ n : ℕ in atTop,
      max (14400 / ε) 2 ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) := by
    have ht : Tendsto (fun n : ℕ ↦ Real.logb 2 (Real.logb 2 (n : ℝ))) atTop atTop :=
      ((Real.tendsto_log_atTop.atTop_mul_const
        (inv_pos.mpr (Real.log_pos (by norm_num)))).comp tendsto_logb_two_nat_atTop)
    exact ht.eventually_ge_atTop (max (14400 / ε) 2)
  have hev_n93 : ∀ᶠ n : ℕ in atTop,
      (40 : ℝ) * Real.logb 2 (n : ℝ) ≤ (n : ℝ) ^ (7 / 100 : ℝ) := by
    simpa [Real.rpow_one] using
      eventually_mul_logb_rpow_le_rpow 1 (by norm_num : (0 : ℝ) < 7 / 100) 40
  have hev_n30 : ∀ᶠ n : ℕ in atTop,
      (24 : ℝ) * Real.logb 2 (n : ℝ) ≤ (n : ℝ) ^ (7 / 10 : ℝ) := by
    simpa [Real.rpow_one] using
      eventually_mul_logb_rpow_le_rpow 1 (by norm_num : (0 : ℝ) < 7 / 10) 24
  have hev_k_big : ∀ᶠ n : ℕ in atTop,
      (1 : ℝ) ≤ (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) / Real.logb 2 (n : ℝ) := by
    filter_upwards [hev_n93, hev_ll_big, eventually_ge_atTop 4] with n hn93 hll h4
    have hL_pos : 0 < Real.logb 2 (n : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
    have hll2 : (2 : ℝ) ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) := (le_max_right _ _).trans hll
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hn_ge : (n : ℝ) ^ (7 / 100 : ℝ) ≤ (n : ℝ) := by
      simpa [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (7 / 100 : ℝ) ≤ 1)
    rw [le_div_iff₀ hL_pos]
    nlinarith
  have hev_C_ll : ∀ᶠ n : ℕ in atTop,
      (2 * C) * Real.logb 2 (Real.logb 2 (n : ℝ)) + 1 ≤ (Real.logb 2 (n : ℝ)) ^ ε' := by
    have ht_lo := (isLittleO_log_rpow_atTop hε'0).bound
      (show 0 < Real.log 2 / max (4 * C) 1 by
        have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
        have : 0 < max (4 * C) 1 := lt_max_of_lt_right zero_lt_one
        positivity)
    have hcomp := tendsto_logb_two_nat_atTop.eventually ht_lo
    have hge2 := eventually_le_logb_rpow hε'0 2
    filter_upwards [hcomp, hge2, eventually_ge_atTop 16] with n hlo h2 h16
    have hL4 : (4 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      have : (2 : ℝ) ^ (4 : ℝ) ≤ (n : ℝ) := by norm_num; exact h16
      calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℝ)) := by
            rw [Real.logb_rpow (by norm_num) (by norm_num)]
        _ ≤ Real.logb 2 (n : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by positivity) this
    have hL_pos : 0 < Real.logb 2 (n : ℝ) := by linarith
    have hlnL_pos : 0 < Real.log (Real.logb 2 (n : ℝ)) := Real.log_pos (by linarith)
    rw [Real.norm_of_nonneg hlnL_pos.le,
      Real.norm_of_nonneg (Real.rpow_nonneg hL_pos.le ε')] at hlo
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hMpos : 0 < max (4 * C) 1 := lt_max_of_lt_right zero_lt_one
    have h4C_le : 4 * C ≤ max (4 * C) 1 := le_max_left _ _
    have hll_bound :
        (4 * C) * Real.logb 2 (Real.logb 2 (n : ℝ)) ≤ (Real.logb 2 (n : ℝ)) ^ ε' := by
      rw [Real.logb]
      calc (4 * C) * (Real.log (Real.logb 2 (n : ℝ)) / Real.log 2)
          ≤ max (4 * C) 1 * (Real.log (Real.logb 2 (n : ℝ)) / Real.log 2) := by gcongr
        _ ≤ max (4 * C) 1 *
              ((Real.log 2 / max (4 * C) 1 * (Real.logb 2 (n : ℝ)) ^ ε') / Real.log 2) := by
            gcongr
        _ = (Real.logb 2 (n : ℝ)) ^ ε' := by field_simp [hlog2_pos.ne', hMpos.ne']
    have hll_nn : 0 ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) :=
      Real.logb_nonneg (by norm_num) (by linarith)
    linarith
  have hev_10k : ∀ᶠ n : ℕ in atTop,
      20 * Real.logb 2 (Real.logb 2 (n : ℝ)) ≤ Real.logb 2 (n : ℝ) := by
    have ht_lo := (isLittleO_log_rpow_atTop zero_lt_one).bound
      (show 0 < Real.log 2 / 20 by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity)
    filter_upwards [tendsto_logb_two_nat_atTop.eventually ht_lo,
      eventually_ge_atTop 16] with n hlo h16
    have hL4 : (4 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      have : (2 : ℝ) ^ (4 : ℝ) ≤ (n : ℝ) := by norm_num; exact h16
      calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℝ)) := by
            rw [Real.logb_rpow (by norm_num) (by norm_num)]
        _ ≤ Real.logb 2 (n : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by positivity) this
    have hlnL_pos : 0 < Real.log (Real.logb 2 (n : ℝ)) := Real.log_pos (by linarith)
    rw [Real.norm_of_nonneg hlnL_pos.le, Real.rpow_one, Real.norm_of_nonneg (by linarith)] at hlo
    rw [Real.logb, mul_div_assoc', div_le_iff₀ (Real.log_pos (by norm_num))]
    linarith
  filter_upwards [hev37, hev_log_big, hev_ll_big, hev_n93, hev_n30, hev_k_big,
    hev_C_ll, hev_10k, eventually_ge_atTop (2 ^ 100)] with
      n h37 hL_ge100 hll_big hn93 hn30 hk_big hC_ll h10k hn100
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hL_pos : 0 < Real.logb 2 (n : ℝ) := by linarith
  have hll_ge2 : (2 : ℝ) ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) := (le_max_right _ _).trans hll_big
  have hll_ge_eps : 14400 / ε ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) := (le_max_left _ _).trans hll_big
  obtain ⟨σ, hΦ, hdel_lt, hgood37⟩ := exists_good_permTriple hn100 hL_ge100 h37
  have hconn' : (permSimpleGraph σ).Connected := connected_of_permConductance_ge (by omega) hΦ
  let r₀ : Fin n := ⟨0, by omega⟩
  let Lg : ℕ := Nat.floor (Real.logb 2 (n : ℝ) / 100)
  let G : SimpleGraph (Fin n) := highGirthGraph (permSimpleGraph σ) hconn' r₀ Lg
  have hGconn : G.Connected := highGirthGraph_connected (permSimpleGraph σ) hconn' r₀ Lg
  have hGle : G ≤ permSimpleGraph σ := highGirthGraph_le (permSimpleGraph σ) hconn' r₀ Lg
  have hk_bound : (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) / Real.logb 2 (n : ℝ) ≤
      (n : ℝ) / 20 := by
    rw [div_le_div_iff₀ hL_pos (by norm_num)]
    nlinarith
  have hk_lt : (targetK n : ℝ) < (n : ℝ) / 20 + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).trans_le (by linarith)
  have hn20 : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 20 ≤ n)
  have hk_le_n : targetK n ≤ n := by exact_mod_cast (by linarith : (targetK n : ℝ) ≤ (n : ℝ))
  have h10k_le_n : 10 * targetK n ≤ n := by
    exact_mod_cast (by linarith : 10 * (targetK n : ℝ) ≤ (n : ℝ))
  obtain ⟨T, -, hTcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (by simpa using hk_le_n)
  have hT_ge : (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) / Real.logb 2 (n : ℝ) ≤
      (T.card : ℝ) := by
    rw [hTcard]; exact Nat.le_ceil _
  have hT2 : 2 ≤ T.card := by
    have h1 : (n : ℝ) * 2 / Real.logb 2 (n : ℝ) ≤ (T.card : ℝ) := by
      calc (n : ℝ) * 2 / Real.logb 2 (n : ℝ)
          ≤ (n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) / Real.logb 2 (n : ℝ) := by gcongr
        _ ≤ (T.card : ℝ) := hT_ge
    have hn_big : (n : ℝ) ^ (7 / 100 : ℝ) ≤ (n : ℝ) := by
      simpa [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (7 / 100 : ℝ) ≤ 1)
    have h2R : (2 : ℝ) ≤ (T.card : ℝ) := by
      have : 2 * Real.logb 2 (n : ℝ) ≤ (n : ℝ) * 2 := by nlinarith
      exact ((le_div_iff₀ hL_pos).mpr this).trans h1
    exact_mod_cast h2R
  refine ⟨G, hGconn, T, hTcard, one_le_lpOpt_ofUnweightedGraph G hGconn hT2,
    lpOpt_ofUnweightedGraph_le_three_mul hGconn hGle T, fun s hs_size ↦ ?_⟩
  exact steiner_cost_lower_of_good_instance hn100 hε0 hε1 hC hL_ge100 hll_ge2 hll_ge_eps
    hn93 hn30 hk_big hC_ll hk_le_n h10k_le_n hΦ hdel_lt hgood37 hTcard hT2 s hs_size

/-- **Theorem 1.1 (`thm: 0-ext with Steiner lower`, `main.tex` line 238, instance form)**:
there exists a universal constant `c > 0` such that for any `0 < ε < 1`, `C > 0`, and any function
`f : ℕ → ℕ` with `∀ j, j ≤ f j` and `f(k) ≤ C · k · (log₂ k)^(1 - ε)` eventually, for all
sufficiently large `k` there is a connected unweighted graph instance `(G, T)` on `Fin n` with
exactly `k` terminals whose `0EwSN(f)` optimum exceeds `c · ε · log₂ (log₂ k)` times its
`LP-Metric` optimum. -/
theorem theorem_1_1_lower_bound :
    ∃ c : ℝ, 0 < c ∧
      ∀ {ε C : ℝ}, 0 < ε → ε < 1 → 0 < C →
      ∀ f : ℕ → ℕ, (∀ j, j ≤ f j) →
        (∀ᶠ j : ℕ in atTop, (f j : ℝ) ≤ C * (j : ℝ) * (Real.logb 2 (j : ℝ)) ^ (1 - ε)) →
      ∀ᶠ k : ℕ in atTop,
        ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (hconn : G.Connected) (T : Finset (Fin n)),
          T.card = k ∧
          0 < lpOpt (ZeroExtInstance.ofUnweightedGraph G hconn T) ∧
          c * ε * Real.logb 2 (Real.logb 2 (k : ℝ)) *
              lpOpt (ZeroExtInstance.ofUnweightedGraph G hconn T) ≤
            steinerOpt (ZeroExtInstance.ofUnweightedGraph G hconn T) (f k) := by
  refine ⟨1 / 5000000000, by norm_num, ?_⟩
  intro ε C hε0 hε1 hC f hf_ge hf_ub
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (exists_hard_instance_of_large_n hε0 hε1 hC)
  filter_upwards [exists_n_with_targetK_eq N₀, hf_ub, eventually_ge_atTop 1] with k hk hf_k hk1
  obtain ⟨n, hnN₀, hnk⟩ := hk
  obtain ⟨G, hconn, T, hTcard, hlp1, _, hlower⟩ := hN₀ n hnN₀
  rw [hnk] at hTcard hlower
  refine ⟨n, G, hconn, T, hTcard, by linarith, ?_⟩
  have hTne : (ZeroExtInstance.ofUnweightedGraph G hconn T).terminals.Nonempty :=
    Finset.card_pos.mp (by rw [ZeroExtInstance.ofUnweightedGraph_terminals]; omega)
  have hne_sol : ∃ s : SteinerSolution (ZeroExtInstance.ofUnweightedGraph G hconn T),
      s.size ≤ f k := by
    obtain ⟨s, hs⟩ := exists_steinerSolution_size_le_card_terminals
      (ZeroExtInstance.ofUnweightedGraph G hconn T) hTne
    exact ⟨s, hs.trans (by
      rw [ZeroExtInstance.ofUnweightedGraph_terminals, hTcard]; exact hf_ge k)⟩
  refine le_steinerOpt hne_sol fun s hs ↦ ?_
  exact hlower s ((by exact_mod_cast hs : (s.size : ℝ) ≤ (f k : ℝ)).trans hf_k)

/-- **Theorem 1.1 (`thm: 0-ext with Steiner lower`, `main.tex` line 238, integrality-gap form)**:
there exists a universal constant `c > 0` such that for any `0 < ε < 1`, `C > 0`, and any function
`f : ℕ → ℕ` with `∀ j, j ≤ f j` and `f(k) ≤ C · k · (log₂ k)^(1 - ε)` eventually, the integrality
gap of `LP-Metric` for `0EwSN(f)` satisfies `integralityGap f k ≥ c · ε · log₂ (log₂ k)` for all
sufficiently large `k`. -/
theorem theorem_1_1_integralityGap :
    ∃ c : ℝ, 0 < c ∧
      ∀ {ε C : ℝ}, 0 < ε → ε < 1 → 0 < C →
      ∀ f : ℕ → ℕ, (∀ j, j ≤ f j) →
        (∀ᶠ j : ℕ in atTop, (f j : ℝ) ≤ C * (j : ℝ) * (Real.logb 2 (j : ℝ)) ^ (1 - ε)) →
      ∀ᶠ k : ℕ in atTop,
        c * ε * Real.logb 2 (Real.logb 2 (k : ℝ)) ≤ integralityGap f k := by
  refine ⟨1 / 5000000000, by norm_num, ?_⟩
  intro ε C hε0 hε1 hC f hf_ge hf_ub
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (exists_hard_instance_of_large_n hε0 hε1 hC)
  filter_upwards [exists_n_with_targetK_eq N₀, hf_ub, eventually_ge_atTop 1] with k hk hf_k hk1
  obtain ⟨n, hnN₀, hnk⟩ := hk
  obtain ⟨G, hconn, T, hTcard, hlp1, _, hlower⟩ := hN₀ n hnN₀
  rw [hnk] at hTcard hlower
  refine le_integralityGap_of_instance (fun j _ ↦ hf_ge j)
    (ZeroExtInstance.ofUnweightedGraph G hconn T)
    (by rw [ZeroExtInstance.ofUnweightedGraph_terminals]; omega)
    (Finset.card_pos.mp (by rw [ZeroExtInstance.ofUnweightedGraph_terminals]; omega))
    (by linarith) ?_
  intro s hs
  have hs' : s.size ≤ f k := by
    rw [ZeroExtInstance.ofUnweightedGraph_terminals, hTcard] at hs
    exact hs
  exact hlower s ((by exact_mod_cast hs' : (s.size : ℝ) ≤ (f k : ℝ)).trans hf_k)

/-- Unconditional non-degenerate joint-hypothesis non-vacuity witness for Theorem 1.1:
`ε = 1 / 2`, `C = 2`, and `f(j) = j · ⌊(log₂ j)^(1 / 2)⌋ + j` satisfy all hypotheses of
`theorem_1_1_integralityGap` simultaneously, yielding `Ω(log₂ log₂ k)` integrality gap. -/
theorem theorem_1_1_nonvacuity_witness :
    ∃ (c : ℝ) (f : ℕ → ℕ), 0 < c ∧ (∀ j, j ≤ f j) ∧
      (∀ᶠ j : ℕ in atTop,
        (f j : ℝ) ≤ 2 * (j : ℝ) * (Real.logb 2 (j : ℝ)) ^ (1 - (1 / 2 : ℝ))) ∧
      ∀ᶠ k : ℕ in atTop,
        c * (1 / 2 : ℝ) * Real.logb 2 (Real.logb 2 (k : ℝ)) ≤ integralityGap f k := by
  obtain ⟨c, hc, hthm⟩ := theorem_1_1_integralityGap
  let f : ℕ → ℕ := fun j ↦ j * Nat.floor ((Real.logb 2 (j : ℝ)) ^ (1 / 2 : ℝ)) + j
  have hf_ge : ∀ j, j ≤ f j := fun j ↦ Nat.le_add_left j _
  have hf_ub : ∀ᶠ j : ℕ in atTop,
      (f j : ℝ) ≤ 2 * (j : ℝ) * (Real.logb 2 (j : ℝ)) ^ (1 - (1 / 2 : ℝ)) := by
    filter_upwards [eventually_ge_atTop 2] with j hj
    have hlog1 : (1 : ℝ) ≤ Real.logb 2 (j : ℝ) := by
      rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hj)
    have hpow1 : (1 : ℝ) ≤ (Real.logb 2 (j : ℝ)) ^ (1 / 2 : ℝ) :=
      Real.one_le_rpow hlog1 (by norm_num)
    have hfl : (Nat.floor ((Real.logb 2 (j : ℝ)) ^ (1 / 2 : ℝ)) : ℝ) ≤
        (Real.logb 2 (j : ℝ)) ^ (1 / 2 : ℝ) := Nat.floor_le (by positivity)
    have hexp : (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) := by norm_num
    rw [hexp]
    dsimp only [f]
    push_cast
    nlinarith [show (0 : ℝ) ≤ (j : ℝ) by positivity]
  exact ⟨c, f, hc, hf_ge, hf_ub, hthm (by norm_num) (by norm_num) (by norm_num) f hf_ge hf_ub⟩

end MainTheoremAssembly

end Papers.arxiv_2401_09585
