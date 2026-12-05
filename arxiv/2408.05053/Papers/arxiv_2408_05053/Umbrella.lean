module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imre Leader, Ta Sheng Tan, "Odd covers of
   complete graphs and hypergraphs", arXiv:2408.05053, https://arxiv.org/abs/2408.05053, DOI:
   https://doi.org/10.1016/j.ejc.2025.104299. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_05053.ThreeGraphCyclic
public import Papers.arxiv_2408_05053.ThreeGraphAffine
public import Papers.arxiv_2408_05053.ThreeGraphSkewSign
public import Papers.arxiv_2408_05053.FourGraphAsymptotic

import Mathlib.Tactic.Ring

/-!
# Odd Covers of Complete Graphs and Hypergraphs (`arXiv:2408.05053`)

Umbrella export and summary theorems for the Lean 4 formalization of Imre Leader and Ta Sheng Tan,
*"Odd covers of complete graphs and hypergraphs"* (`arXiv:2408.05053`, European Journal of
Combinatorics 2026, DOI `10.1016/j.ejc.2025.104299`).

## Module Map

- `Papers.arxiv_2408_05053.ThreeGraphCyclic`: Section 2 Theorem 1 (`\label{theorem_b3_even}`,
  `b_3(2 * k) = k` for `k ≥ 2`) and Corollary 2 (`b(n) = (n + 1) / 2` for odd `n ≥ 3`).
- `Papers.arxiv_2408_05053.ThreeGraphAffine`: Section 2 Theorem 3
  (`\label{theorem_b3_power-three}`, `b_3(3 ^ k) = (3 ^ k - 1) / 2` for `k ≥ 1`) and Corollary 4
  (`b(3 ^ k - 1) = (3 ^ k - 1) / 2` for `k ≥ 1`).
- `Papers.arxiv_2408_05053.ThreeGraphSkewSign`: Section 2 Theorem 5 (`\label{theorem-b3-1mod8}`,
  general skew-sign `3`-graph odd covers, `b(8 * k) = 4 * k`, and `b_3(8 * k + 1) = 4 * k` for
  `k ≥ 1`).
- `Papers.arxiv_2408_05053.FourGraphAsymptotic`: Section 3 product biclique odd covers `h(m, n)`,
  the vertex-split recurrence for `b_4(m₁ + m₂)`, strong induction
  `b_4(n) ≤ n^2 / 8 + C * n * log n`, Theorem 7 (`\label{theorem_b4}`,
  `b_4(n) ≤ (1 / 4 + ε) * n.choose 2`), and strict separation `b_4(n) < f_4(n)` for
  sufficiently large `n`.
- This module exports all submodules above together with Corollary 6
  (`oddCoverNumber_three_summary`) and the `3`-uniform separation `b_3(n) < f_3(n)` for all
  `n ≥ 6` (`oddCoverNumber_three_lt_partitionNumber`).
-/

@[expose] public section

namespace Papers.arxiv_2408_05053

section SummaryCorollaries

open TauCeti.UniformHypergraph

/-- **Corollary 6**: summary of exact and two-value bounds for `b_3(n)` across all `n ≥ 3`:
1. If `n ≥ 4` is even, `b_3(n) = n / 2`.
2. If `n ≥ 3` is odd, `b_3(n) = (n - 1) / 2` or `b_3(n) = (n + 1) / 2`.
3. If `n ≥ 9` satisfies `n ≡ 1 (mod 8)`, then `b_3(n) = (n - 1) / 2`.
4. If `n = 3 ^ k` for some `k ≥ 1`, then `b_3(n) = (n - 1) / 2`. -/
theorem oddCoverNumber_three_summary :
    (∀ n : ℕ, 4 ≤ n → Even n → oddCoverNumber 3 n = n / 2) ∧
      (∀ n : ℕ, 3 ≤ n → Odd n →
        oddCoverNumber 3 n = (n - 1) / 2 ∨ oddCoverNumber 3 n = (n + 1) / 2) ∧
      (∀ n : ℕ, 9 ≤ n → n % 8 = 1 → oddCoverNumber 3 n = (n - 1) / 2) ∧
      (∀ k : ℕ, 1 ≤ k → oddCoverNumber 3 (3 ^ k) = (3 ^ k - 1) / 2) := by
  refine ⟨@oddCoverNumber_even, ?_, ?_, @oddCoverNumber_three_pow⟩
  · intro n hn hodd
    have hlo := threeUniform_oddCoverNumber_ge_half hn
    have hhi := oddCoverNumber_le_oddCoverNumber_vertex_succ 3 n
    have heven_succ : Even (n + 1) := hodd.add_one
    have hval := oddCoverNumber_even (by omega : 4 ≤ n + 1) heven_succ
    omega
  · intro n hn hmod
    obtain ⟨k, rfl⟩ : ∃ k, n = 8 * k + 1 := ⟨n / 8, by omega⟩
    have hk : 1 ≤ k := by omega
    rw [oddCoverNumber_eight_mul_add_one hk]
    omega

/-- Strict separation `b_3(n) ≤ (n + 1) / 2 < f_3(n) = n - 2` for every `n ≥ 6`, answering the
question of Buchanan et al. for `r = 3`. -/
theorem oddCoverNumber_three_lt_partitionNumber {n : ℕ} (hn : 6 ≤ n) :
    oddCoverNumber 3 n < completePartitePartitionNumber 3 n := by
  rw [alon_threeUniform_partitionNumber (by omega : 2 ≤ n)]
  rcases Nat.even_or_odd n with heven | hodd
  · rw [oddCoverNumber_even (by omega : 4 ≤ n) heven]
    omega
  · have hhi := oddCoverNumber_le_oddCoverNumber_vertex_succ 3 n
    have hval := oddCoverNumber_even (by omega : 4 ≤ n + 1) (hodd.add_one)
    omega

end SummaryCorollaries

end Papers.arxiv_2408_05053
