module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Kirana, M. C. Shanmukha, A. Usha, "On
   the Elliptic Sombor and Euler Sombor indices of Corona product of certain graphs",
   arXiv:2406.15861, https://arxiv.org/abs/2406.15861. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TopologicalIndex.Operations

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elliptic Sombor and Euler Sombor Indices of Join Graphs

Formalization (under standard Lean axioms) of the join-graph theorems from Section 2 of
`Corona_Product.tex` on canonical `SimpleGraph` carriers
(`SimpleGraph.pathGraph`, `SimpleGraph.cycleGraph`, `(⊤ : SimpleGraph (Fin _))`,
`SimpleGraph.join`, `SimpleGraph.ellipticSomborIndex`, `SimpleGraph.eulerSomborIndex`):

1. **Path joins $P_r + P_s$**: corrected piecewise closed forms for `ellipticSomborIndex` and
   `eulerSomborIndex` when $r, s \ge 2$, together with individual branch lemmas and compiling
   counterexamples to the printed statements in Case 3 and Case 4.
2. **Cycle joins $C_r + C_s$**: exact closed forms for `ellipticSomborIndex` and
   `eulerSomborIndex` when $r, s \ge 3$, together with a compiling counterexample to the
   printed elliptic Sombor statement.
3. **Complete joins $K_r + K_s$**: exact closed forms for `ellipticSomborIndex` and
   `eulerSomborIndex` for all $r, s : \mathbb{N}$ via `SimpleGraph.topJoinTopIso`.
4. **Cycle–complete joins $C_r + K_s$**: exact closed forms for `ellipticSomborIndex` and
   `eulerSomborIndex` for $r \ge 3$ and $s : \mathbb{N}$, together with a compiling counterexample
   to the printed elliptic Sombor statement.

## Main declarations

- **Path joins ($P_r + P_s$)**:
  - `ellipticSomborIndex_pathGraph_join_pathGraph`,
    `ellipticSomborIndex_pathGraph_join_pathGraph_two_two`,
    `ellipticSomborIndex_pathGraph_join_pathGraph_two_ge_three`,
    `ellipticSomborIndex_pathGraph_join_pathGraph_ge_three_two`,
    `ellipticSomborIndex_pathGraph_join_pathGraph_ge_three_ge_three`.
  - `eulerSomborIndex_pathGraph_join_pathGraph`,
    `eulerSomborIndex_pathGraph_join_pathGraph_two_two`,
    `eulerSomborIndex_pathGraph_join_pathGraph_two_ge_three`,
    `eulerSomborIndex_pathGraph_join_pathGraph_ge_three_two`,
    `eulerSomborIndex_pathGraph_join_pathGraph_ge_three_ge_three`.
- **Cycle joins ($C_r + C_s$)**:
  - `ellipticSomborIndex_cycleGraph_join_cycleGraph`,
    `eulerSomborIndex_cycleGraph_join_cycleGraph`.
- **Complete joins ($K_r + K_s$)**:
  - `ellipticSomborIndex_top_join_top`, `eulerSomborIndex_top_join_top`.
- **Cycle–complete joins ($C_r + K_s$)**:
  - `ellipticSomborIndex_cycleGraph_join_top`, `eulerSomborIndex_cycleGraph_join_top`.
- **Source-errata counterexamples**:
  - `erratum_2_1_case3_counterexample`, `erratum_2_1_case4_counterexample`,
    `erratum_2_2_case3_counterexample`, `erratum_2_3_counterexample`,
    `erratum_2_5_counterexample`.

## Source correspondence

Corresponds to Section 2 of `Corona_Product.tex`:
- Theorem 2.1 (`Corona_Product.tex:141-248`):
  `ellipticSomborIndex_pathGraph_join_pathGraph` (corrected in Case 3 and Case 4) and branch
  lemmas.
- Theorem 2.2 (`Corona_Product.tex:249-313`):
  `eulerSomborIndex_pathGraph_join_pathGraph` (corrected in Case 3) and branch lemmas.
- Theorem 2.3 (`Corona_Product.tex:314-351`):
  `ellipticSomborIndex_cycleGraph_join_cycleGraph` (corrected),
  `eulerSomborIndex_cycleGraph_join_cycleGraph`.
- Theorem 2.4 (`Corona_Product.tex:352-372`):
  `ellipticSomborIndex_top_join_top`, `eulerSomborIndex_top_join_top`.
- Theorem 2.5 (`Corona_Product.tex:373-410`):
  `ellipticSomborIndex_cycleGraph_join_top` (corrected),
  `eulerSomborIndex_cycleGraph_join_top`.

## Formalization Notes

All items refer to compiled Section 2 of `Corona_Product.tex`
(`arXiv:2406.15861`):
1. **Theorem 2.1, Case 3** (`Corona_Product.tex:151, 235, 237`): the last term prints `(s + 5)`
   in place of `(r + 5)` (witnessed on `P_3 + P_2` by `erratum_2_1_case3_counterexample`).
2. **Theorem 2.1, Case 4** (`Corona_Product.tex:152-154`): the theorem display omits the last
   three cross-edge terms from `Corona_Product.tex:243-245` and drops a parenthesis in
   `(r - 3)(2s + 4(s + 2)\sqrt{2}` (witnessed on `P_3 + P_3` under both parenthesizations by
   `erratum_2_1_case4_counterexample`).
3. **Theorem 2.2, Case 3** (`Corona_Product.tex:256, 300`): prints `(5s - 11)\sqrt{3}` in place
   of `(5r - 11)\sqrt{3}` (witnessed on `P_3 + P_2` by `erratum_2_2_case3_counterexample`).
4. **Theorem 2.3** (`Corona_Product.tex:317`): drops the factor `r` (and opening bracket) in
   `2\sqrt{2}(s + 2)^2 + s(r + 2)^2]` whereas the proof (`Corona_Product.tex:343`) retains
   `r(s + 2)^2 + s(r + 2)^2` (witnessed on `C_3 + C_3` under both readings by
   `erratum_2_3_counterexample`).
5. **Theorem 2.5** (`Corona_Product.tex:377`): prints `C(s, 2)(r + s - 1)\sqrt{2}` in place of
   `2\sqrt{2}C(s, 2)(r + s - 1)^2` from `Corona_Product.tex:403` (witnessed on `C_3 + K_2` by
   `erratum_2_5_counterexample`).
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2406_15861

/-! ### Private Helpers -/

private lemma cross_sum_pathGraph (r s : ℕ) (hr : 2 ≤ r) (hs : 2 ≤ s)
    (w : ℕ → ℕ → ℝ) :
    ∑ u : Fin r, ∑ v : Fin s,
        w ((SimpleGraph.pathGraph r).degree u + s) ((SimpleGraph.pathGraph s).degree v + r) =
      4 * w (s + 1) (r + 1) +
        2 * ((s : ℝ) - 2) * w (s + 1) (r + 2) +
        2 * ((r : ℝ) - 2) * w (s + 2) (r + 1) +
        ((r : ℝ) - 2) * ((s : ℝ) - 2) * w (s + 2) (r + 2) := by
  have hinner : ∀ u : Fin r,
      ∑ v : Fin s,
          w ((SimpleGraph.pathGraph r).degree u + s)
            ((SimpleGraph.pathGraph s).degree v + r) =
        2 * w ((SimpleGraph.pathGraph r).degree u + s) (r + 1) +
          ((s : ℝ) - 2) * w ((SimpleGraph.pathGraph r).degree u + s) (r + 2) := by
    intro u
    simpa [Nat.add_comm] using SimpleGraph.sum_pathGraph_degree hs
      (fun d ↦ w ((SimpleGraph.pathGraph r).degree u + s) (d + r))
  simp_rw [hinner]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 := SimpleGraph.sum_pathGraph_degree hr (fun d ↦ w (d + s) (r + 1))
  have h2 := SimpleGraph.sum_pathGraph_degree hr (fun d ↦ w (d + s) (r + 2))
  simp only [Nat.add_comm 1 s, Nat.add_comm 2 s] at h1 h2
  rw [h1, h2]
  ring

private lemma cycleGraph_isRegularOfDegree {m : ℕ} (hm : 3 ≤ m) :
    (SimpleGraph.cycleGraph m).IsRegularOfDegree 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  exact fun _ ↦ SimpleGraph.cycleGraph_degree_three_le

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by ring, mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  · cases k with
    | zero => simp
    | succ k =>
      rw [show 2 * (k + 1) + 1 - 1 = 2 * (k + 1) by omega,
        show (2 * (k + 1) + 1) * (2 * (k + 1)) = 2 * ((2 * (k + 1) + 1) * (k + 1)) by ring,
        Nat.mul_div_cancel_left _ (by decide)]

private lemma sqrt_thirty_two : Real.sqrt 32 = 4 * Real.sqrt 2 := by
  rw [show (32 : ℝ) = 4 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)]

private lemma sqrt_forty_eight : Real.sqrt 48 = 4 * Real.sqrt 3 := by
  rw [show (48 : ℝ) = 4 ^ 2 * 3 by norm_num, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)]

private lemma sqrt_fifty : Real.sqrt 50 = 5 * Real.sqrt 2 := by
  rw [show (50 : ℝ) = 5 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)]

/-! ### 1. Elliptic Sombor Index of $P_r + P_s$ -/

section PathJoinElliptic

/-- Elliptic Sombor index of $P_2 + P_2$. -/
theorem ellipticSomborIndex_pathGraph_join_pathGraph_two_two :
    ((SimpleGraph.pathGraph 2).join (SimpleGraph.pathGraph 2)).ellipticSomborIndex =
      108 * Real.sqrt 2 := by
  rw [SimpleGraph.ellipticSomborIndex_join, SimpleGraph.edgeDegreeSum_pathGraph_two]
  simp only [Fintype.card_fin]
  rw [cross_sum_pathGraph 2 2 (by decide) (by decide)
    (fun a b : ℕ ↦ SimpleGraph.ellipticSomborWeight (a : ℝ) (b : ℝ))]
  norm_num [SimpleGraph.ellipticSomborWeight_self]
  ring

/-- Elliptic Sombor index of $P_2 + P_s$ for $s \ge 3$. -/
theorem ellipticSomborIndex_pathGraph_join_pathGraph_two_ge_three {s : ℕ} (hs : 3 ≤ s) :
    ((SimpleGraph.pathGraph 2).join (SimpleGraph.pathGraph s)).ellipticSomborIndex =
      70 + 2 * Real.sqrt 2 * ((s : ℝ) + 1) ^ 2 + 32 * Real.sqrt 2 * ((s : ℝ) - 3) +
        4 * ((s : ℝ) + 4) * Real.sqrt (9 + ((s : ℝ) + 1) ^ 2) +
        2 * ((s : ℝ) - 2) * ((s : ℝ) + 5) * Real.sqrt (16 + ((s : ℝ) + 1) ^ 2) := by
  have hs2 : 2 ≤ s := by omega
  rw [SimpleGraph.ellipticSomborIndex_join, SimpleGraph.edgeDegreeSum_pathGraph_two,
    SimpleGraph.edgeDegreeSum_pathGraph_of_three_le hs]
  simp only [Fintype.card_fin]
  rw [cross_sum_pathGraph 2 s (by decide) hs2
    (fun a b : ℕ ↦ SimpleGraph.ellipticSomborWeight (a : ℝ) (b : ℝ))]
  simp only [SimpleGraph.ellipticSomborWeight_def]
  push_cast
  have hsq : (1 + (s : ℝ)) ^ 2 + (1 + (s : ℝ)) ^ 2 = 2 * ((s : ℝ) + 1) ^ 2 := by ring
  have h1 : Real.sqrt (2 * ((s : ℝ) + 1) ^ 2) = Real.sqrt 2 * ((s : ℝ) + 1) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have h34 : Real.sqrt ((3 : ℝ) ^ 2 + 4 ^ 2) = 5 := by
    rw [show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h44 : Real.sqrt ((4 : ℝ) ^ 2 + 4 ^ 2) = 4 * Real.sqrt 2 := by
    rw [show (4 : ℝ) ^ 2 + 4 ^ 2 = 32 by norm_num, sqrt_thirty_two]
  have h9 : ((s : ℝ) + 1) ^ 2 + (3 : ℝ) ^ 2 = 9 + ((s : ℝ) + 1) ^ 2 := by ring
  have h16 : ((s : ℝ) + 1) ^ 2 + (4 : ℝ) ^ 2 = 16 + ((s : ℝ) + 1) ^ 2 := by ring
  rw [hsq, h1, h34, h44, h9, h16]
  ring

/-- Elliptic Sombor index of $P_r + P_2$ for $r \ge 3$. -/
theorem ellipticSomborIndex_pathGraph_join_pathGraph_ge_three_two {r : ℕ} (hr : 3 ≤ r) :
    ((SimpleGraph.pathGraph r).join (SimpleGraph.pathGraph 2)).ellipticSomborIndex =
      70 + 2 * Real.sqrt 2 * ((r : ℝ) + 1) ^ 2 + 32 * Real.sqrt 2 * ((r : ℝ) - 3) +
        4 * ((r : ℝ) + 4) * Real.sqrt (9 + ((r : ℝ) + 1) ^ 2) +
        2 * ((r : ℝ) - 2) * ((r : ℝ) + 5) * Real.sqrt (16 + ((r : ℝ) + 1) ^ 2) := by
  have hr2 : 2 ≤ r := by omega
  rw [SimpleGraph.ellipticSomborIndex_join, SimpleGraph.edgeDegreeSum_pathGraph_of_three_le hr,
    SimpleGraph.edgeDegreeSum_pathGraph_two]
  simp only [Fintype.card_fin]
  rw [cross_sum_pathGraph r 2 hr2 (by decide)
    (fun a b : ℕ ↦ SimpleGraph.ellipticSomborWeight (a : ℝ) (b : ℝ))]
  simp only [SimpleGraph.ellipticSomborWeight_def]
  push_cast
  have hsq : (1 + (r : ℝ)) ^ 2 + (1 + (r : ℝ)) ^ 2 = 2 * ((r : ℝ) + 1) ^ 2 := by ring
  have h1 : Real.sqrt (2 * ((r : ℝ) + 1) ^ 2) = Real.sqrt 2 * ((r : ℝ) + 1) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have h34 : Real.sqrt ((3 : ℝ) ^ 2 + 4 ^ 2) = 5 := by
    rw [show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h44 : Real.sqrt ((4 : ℝ) ^ 2 + 4 ^ 2) = 4 * Real.sqrt 2 := by
    rw [show (4 : ℝ) ^ 2 + 4 ^ 2 = 32 by norm_num, sqrt_thirty_two]
  have h9 : (3 : ℝ) ^ 2 + ((r : ℝ) + 1) ^ 2 = 9 + ((r : ℝ) + 1) ^ 2 := by ring
  have h16 : (4 : ℝ) ^ 2 + ((r : ℝ) + 1) ^ 2 = 16 + ((r : ℝ) + 1) ^ 2 := by ring
  rw [hsq, h1, h34, h44, h9, h16]
  ring

/-- Elliptic Sombor index of $P_r + P_s$ for $r, s \ge 3$. -/
theorem ellipticSomborIndex_pathGraph_join_pathGraph_ge_three_ge_three {r s : ℕ}
    (hr : 3 ≤ r) (hs : 3 ≤ s) :
    ((SimpleGraph.pathGraph r).join (SimpleGraph.pathGraph s)).ellipticSomborIndex =
      2 * (2 * (s : ℝ) + 3) * Real.sqrt (((s : ℝ) + 1) ^ 2 + ((s : ℝ) + 2) ^ 2) +
        2 * ((r : ℝ) - 3) * ((s : ℝ) + 2) * Real.sqrt (2 * ((s : ℝ) + 2) ^ 2) +
        2 * (2 * (r : ℝ) + 3) * Real.sqrt (((r : ℝ) + 1) ^ 2 + ((r : ℝ) + 2) ^ 2) +
        2 * ((s : ℝ) - 3) * ((r : ℝ) + 2) * Real.sqrt (2 * ((r : ℝ) + 2) ^ 2) +
        4 * ((r : ℝ) + (s : ℝ) + 2) * Real.sqrt (((r : ℝ) + 1) ^ 2 + ((s : ℝ) + 1) ^ 2) +
        2 * ((s : ℝ) - 2) * ((r : ℝ) + (s : ℝ) + 3) *
          Real.sqrt (((r : ℝ) + 2) ^ 2 + ((s : ℝ) + 1) ^ 2) +
        ((r : ℝ) - 2) * ((s : ℝ) - 2) * ((r : ℝ) + (s : ℝ) + 4) *
          Real.sqrt (((r : ℝ) + 2) ^ 2 + ((s : ℝ) + 2) ^ 2) +
        2 * ((r : ℝ) - 2) * ((r : ℝ) + (s : ℝ) + 3) *
          Real.sqrt (((r : ℝ) + 1) ^ 2 + ((s : ℝ) + 2) ^ 2) := by
  have hr2 : 2 ≤ r := by omega
  have hs2 : 2 ≤ s := by omega
  rw [SimpleGraph.ellipticSomborIndex_join, SimpleGraph.edgeDegreeSum_pathGraph_of_three_le hr,
    SimpleGraph.edgeDegreeSum_pathGraph_of_three_le hs]
  simp only [Fintype.card_fin]
  rw [cross_sum_pathGraph r s hr2 hs2
    (fun a b : ℕ ↦ SimpleGraph.ellipticSomborWeight (a : ℝ) (b : ℝ))]
  simp only [SimpleGraph.ellipticSomborWeight_def]
  push_cast
  have h1s : (1 + (s : ℝ)) ^ 2 + (2 + (s : ℝ)) ^ 2 = ((s : ℝ) + 1) ^ 2 + ((s : ℝ) + 2) ^ 2 := by
    ring
  have h2s : (2 + (s : ℝ)) ^ 2 + (2 + (s : ℝ)) ^ 2 = 2 * ((s : ℝ) + 2) ^ 2 := by ring
  have h1r : (1 + (r : ℝ)) ^ 2 + (2 + (r : ℝ)) ^ 2 = ((r : ℝ) + 1) ^ 2 + ((r : ℝ) + 2) ^ 2 := by
    ring
  have h2r : (2 + (r : ℝ)) ^ 2 + (2 + (r : ℝ)) ^ 2 = 2 * ((r : ℝ) + 2) ^ 2 := by ring
  have hsr11 : ((s : ℝ) + 1) ^ 2 + ((r : ℝ) + 1) ^ 2 = ((r : ℝ) + 1) ^ 2 + ((s : ℝ) + 1) ^ 2 := by
    ring
  have hsr12 : ((s : ℝ) + 1) ^ 2 + ((r : ℝ) + 2) ^ 2 = ((r : ℝ) + 2) ^ 2 + ((s : ℝ) + 1) ^ 2 := by
    ring
  have hsr22 : ((s : ℝ) + 2) ^ 2 + ((r : ℝ) + 2) ^ 2 = ((r : ℝ) + 2) ^ 2 + ((s : ℝ) + 2) ^ 2 := by
    ring
  have hsr21 : ((s : ℝ) + 2) ^ 2 + ((r : ℝ) + 1) ^ 2 = ((r : ℝ) + 1) ^ 2 + ((s : ℝ) + 2) ^ 2 := by
    ring
  rw [h1s, h2s, h1r, h2r, hsr11, hsr12, hsr22, hsr21]
  ring

/-- Piecewise closed form for the elliptic Sombor index of $P_r + P_s$ for all $r, s \ge 2$. -/
theorem ellipticSomborIndex_pathGraph_join_pathGraph {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    ((SimpleGraph.pathGraph r).join (SimpleGraph.pathGraph s)).ellipticSomborIndex =
      if r = 2 ∧ s = 2 then
        108 * Real.sqrt 2
      else if r = 2 then
        70 + 2 * Real.sqrt 2 * ((s : ℝ) + 1) ^ 2 + 32 * Real.sqrt 2 * ((s : ℝ) - 3) +
          4 * ((s : ℝ) + 4) * Real.sqrt (9 + ((s : ℝ) + 1) ^ 2) +
          2 * ((s : ℝ) - 2) * ((s : ℝ) + 5) * Real.sqrt (16 + ((s : ℝ) + 1) ^ 2)
      else if s = 2 then
        70 + 2 * Real.sqrt 2 * ((r : ℝ) + 1) ^ 2 + 32 * Real.sqrt 2 * ((r : ℝ) - 3) +
          4 * ((r : ℝ) + 4) * Real.sqrt (9 + ((r : ℝ) + 1) ^ 2) +
          2 * ((r : ℝ) - 2) * ((r : ℝ) + 5) * Real.sqrt (16 + ((r : ℝ) + 1) ^ 2)
      else
        2 * (2 * (s : ℝ) + 3) * Real.sqrt (((s : ℝ) + 1) ^ 2 + ((s : ℝ) + 2) ^ 2) +
          2 * ((r : ℝ) - 3) * ((s : ℝ) + 2) * Real.sqrt (2 * ((s : ℝ) + 2) ^ 2) +
          2 * (2 * (r : ℝ) + 3) * Real.sqrt (((r : ℝ) + 1) ^ 2 + ((r : ℝ) + 2) ^ 2) +
          2 * ((s : ℝ) - 3) * ((r : ℝ) + 2) * Real.sqrt (2 * ((r : ℝ) + 2) ^ 2) +
          4 * ((r : ℝ) + (s : ℝ) + 2) * Real.sqrt (((r : ℝ) + 1) ^ 2 + ((s : ℝ) + 1) ^ 2) +
          2 * ((s : ℝ) - 2) * ((r : ℝ) + (s : ℝ) + 3) *
            Real.sqrt (((r : ℝ) + 2) ^ 2 + ((s : ℝ) + 1) ^ 2) +
          ((r : ℝ) - 2) * ((s : ℝ) - 2) * ((r : ℝ) + (s : ℝ) + 4) *
            Real.sqrt (((r : ℝ) + 2) ^ 2 + ((s : ℝ) + 2) ^ 2) +
          2 * ((r : ℝ) - 2) * ((r : ℝ) + (s : ℝ) + 3) *
            Real.sqrt (((r : ℝ) + 1) ^ 2 + ((s : ℝ) + 2) ^ 2) := by
  split_ifs with h11 h1 h2
  · obtain ⟨rfl, rfl⟩ := h11
    exact ellipticSomborIndex_pathGraph_join_pathGraph_two_two
  · subst h1
    exact ellipticSomborIndex_pathGraph_join_pathGraph_two_ge_three
      (by omega : 3 ≤ s)
  · subst h2
    exact ellipticSomborIndex_pathGraph_join_pathGraph_ge_three_two
      (by omega : 3 ≤ r)
  · exact ellipticSomborIndex_pathGraph_join_pathGraph_ge_three_ge_three
      (by omega : 3 ≤ r) (by omega : 3 ≤ s)

/-- Counterexample on $P_3 + P_2$ refuting the variant formula for the $r \ge 3, s = 2$ branch
obtained by writing $(s + 5)$ in place of $(r + 5)$ in the last term. -/
theorem erratum_2_1_case3_counterexample :
    ((SimpleGraph.pathGraph 3).join (SimpleGraph.pathGraph 2)).ellipticSomborIndex ≠
      70 + 2 * Real.sqrt 2 * ((3 : ℝ) + 1) ^ 2 + 32 * Real.sqrt 2 * ((3 : ℝ) - 3) +
        4 * ((3 : ℝ) + 4) * Real.sqrt (9 + ((3 : ℝ) + 1) ^ 2) +
        2 * ((3 : ℝ) - 2) * ((2 : ℝ) + 5) * Real.sqrt (16 + ((3 : ℝ) + 1) ^ 2) := by
  rw [ellipticSomborIndex_pathGraph_join_pathGraph_ge_three_two (by decide)]
  norm_num [show (25 : ℝ) = 5 ^ 2 by norm_num, sqrt_thirty_two]

/-- Counterexample on $P_3 + P_3$ refuting the truncated five-term expression for the
$r, s \ge 3$ branch under both natural parenthesizations of `(2s + 4(s + 2)\sqrt{2}`. -/
theorem erratum_2_1_case4_counterexample :
    let lhs := ((SimpleGraph.pathGraph 3).join (SimpleGraph.pathGraph 3)).ellipticSomborIndex
    let common1 :=
      2 * (2 * (3 : ℝ) + 3) * Real.sqrt (((3 : ℝ) + 1) ^ 2 + ((3 : ℝ) + 2) ^ 2)
    let common3 :=
      2 * (2 * (3 : ℝ) + 3) * Real.sqrt (((3 : ℝ) + 1) ^ 2 + ((3 : ℝ) + 2) ^ 2) +
        ((3 : ℝ) - 3) * (2 * (3 : ℝ) + 4) * ((3 : ℝ) + 2) * Real.sqrt 2 +
        4 * ((3 : ℝ) + (3 : ℝ) + 2) * Real.sqrt (((3 : ℝ) + 1) ^ 2 + ((3 : ℝ) + 1) ^ 2)
    lhs ≠ common1 + ((3 : ℝ) - 3) * (2 * (3 : ℝ) + 4 * ((3 : ℝ) + 2) * Real.sqrt 2) + common3 ∧
      lhs ≠ common1 + ((3 : ℝ) - 3) * (2 * (3 : ℝ) + 4) * ((3 : ℝ) + 2) * Real.sqrt 2 +
        common3 := by
  dsimp only
  rw [ellipticSomborIndex_pathGraph_join_pathGraph_ge_three_ge_three (by decide) (by decide)]
  constructor <;>
  · norm_num [sqrt_thirty_two, sqrt_fifty]
    have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h41 : 0 < Real.sqrt 41 := Real.sqrt_pos.mpr (by norm_num)
    intro h
    linarith

end PathJoinElliptic

/-! ### 2. Euler Sombor Index of $P_r + P_s$ -/

section PathJoinEuler

/-- Euler Sombor index of $P_2 + P_2$. -/
theorem eulerSomborIndex_pathGraph_join_pathGraph_two_two :
    ((SimpleGraph.pathGraph 2).join (SimpleGraph.pathGraph 2)).eulerSomborIndex =
      18 * Real.sqrt 3 := by
  rw [SimpleGraph.eulerSomborIndex_join, SimpleGraph.edgeDegreeSum_pathGraph_two]
  simp only [Fintype.card_fin]
  rw [cross_sum_pathGraph 2 2 (by decide) (by decide)
    (fun a b : ℕ ↦ SimpleGraph.eulerSomborWeight (a : ℝ) (b : ℝ))]
  norm_num [SimpleGraph.eulerSomborWeight_self]
  ring

/-- Euler Sombor index of $P_2 + P_s$ for $s \ge 3$. -/
theorem eulerSomborIndex_pathGraph_join_pathGraph_two_ge_three {s : ℕ} (hs : 3 ≤ s) :
    ((SimpleGraph.pathGraph 2).join (SimpleGraph.pathGraph s)).eulerSomborIndex =
      2 * Real.sqrt 37 + (5 * (s : ℝ) - 11) * Real.sqrt 3 +
        4 * Real.sqrt (((s : ℝ) + 1) ^ 2 + 3 * (s : ℝ) + 12) +
        2 * ((s : ℝ) - 2) * Real.sqrt (((s : ℝ) + 1) ^ 2 + 4 * (s : ℝ) + 20) := by
  have hs2 : 2 ≤ s := by omega
  rw [SimpleGraph.eulerSomborIndex_join, SimpleGraph.edgeDegreeSum_pathGraph_two,
    SimpleGraph.edgeDegreeSum_pathGraph_of_three_le hs]
  simp only [Fintype.card_fin]
  rw [cross_sum_pathGraph 2 s (by decide) hs2
    (fun a b : ℕ ↦ SimpleGraph.eulerSomborWeight (a : ℝ) (b : ℝ))]
  simp only [SimpleGraph.eulerSomborWeight_def]
  push_cast
  have h1 : Real.sqrt ((1 + (s : ℝ)) ^ 2 + (1 + (s : ℝ)) ^ 2 +
      (1 + (s : ℝ)) * (1 + (s : ℝ))) = Real.sqrt 3 * ((s : ℝ) + 1) := by
    rw [show (1 + (s : ℝ)) ^ 2 + (1 + (s : ℝ)) ^ 2 + (1 + (s : ℝ)) * (1 + (s : ℝ)) =
        3 * ((s : ℝ) + 1) ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have h34 : Real.sqrt ((3 : ℝ) ^ 2 + 4 ^ 2 + 3 * 4) = Real.sqrt 37 := by
    norm_num
  have h44 : Real.sqrt ((4 : ℝ) ^ 2 + 4 ^ 2 + 4 * 4) = 4 * Real.sqrt 3 := by
    rw [show (4 : ℝ) ^ 2 + 4 ^ 2 + 4 * 4 = 48 by norm_num, sqrt_forty_eight]
  have hc3 : ((s : ℝ) + 1) ^ 2 + (3 : ℝ) ^ 2 + ((s : ℝ) + 1) * 3 =
      ((s : ℝ) + 1) ^ 2 + 3 * (s : ℝ) + 12 := by ring
  have hc4 : ((s : ℝ) + 1) ^ 2 + (4 : ℝ) ^ 2 + ((s : ℝ) + 1) * 4 =
      ((s : ℝ) + 1) ^ 2 + 4 * (s : ℝ) + 20 := by ring
  rw [h1, h34, h44, hc3, hc4]
  ring

/-- Euler Sombor index of $P_r + P_2$ for $r \ge 3$. -/
theorem eulerSomborIndex_pathGraph_join_pathGraph_ge_three_two {r : ℕ} (hr : 3 ≤ r) :
    ((SimpleGraph.pathGraph r).join (SimpleGraph.pathGraph 2)).eulerSomborIndex =
      2 * Real.sqrt 37 + (5 * (r : ℝ) - 11) * Real.sqrt 3 +
        4 * Real.sqrt (((r : ℝ) + 1) ^ 2 + 3 * (r : ℝ) + 12) +
        2 * ((r : ℝ) - 2) * Real.sqrt (((r : ℝ) + 1) ^ 2 + 4 * (r : ℝ) + 20) := by
  have hr2 : 2 ≤ r := by omega
  rw [SimpleGraph.eulerSomborIndex_join, SimpleGraph.edgeDegreeSum_pathGraph_of_three_le hr,
    SimpleGraph.edgeDegreeSum_pathGraph_two]
  simp only [Fintype.card_fin]
  rw [cross_sum_pathGraph r 2 hr2 (by decide)
    (fun a b : ℕ ↦ SimpleGraph.eulerSomborWeight (a : ℝ) (b : ℝ))]
  simp only [SimpleGraph.eulerSomborWeight_def]
  push_cast
  have h1 : Real.sqrt ((1 + (r : ℝ)) ^ 2 + (1 + (r : ℝ)) ^ 2 +
      (1 + (r : ℝ)) * (1 + (r : ℝ))) = Real.sqrt 3 * ((r : ℝ) + 1) := by
    rw [show (1 + (r : ℝ)) ^ 2 + (1 + (r : ℝ)) ^ 2 + (1 + (r : ℝ)) * (1 + (r : ℝ)) =
        3 * ((r : ℝ) + 1) ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have h34 : Real.sqrt ((3 : ℝ) ^ 2 + 4 ^ 2 + 3 * 4) = Real.sqrt 37 := by
    norm_num
  have h44 : Real.sqrt ((4 : ℝ) ^ 2 + 4 ^ 2 + 4 * 4) = 4 * Real.sqrt 3 := by
    rw [show (4 : ℝ) ^ 2 + 4 ^ 2 + 4 * 4 = 48 by norm_num, sqrt_forty_eight]
  have hc3 : (3 : ℝ) ^ 2 + ((r : ℝ) + 1) ^ 2 + 3 * ((r : ℝ) + 1) =
      ((r : ℝ) + 1) ^ 2 + 3 * (r : ℝ) + 12 := by ring
  have hc4 : (4 : ℝ) ^ 2 + ((r : ℝ) + 1) ^ 2 + 4 * ((r : ℝ) + 1) =
      ((r : ℝ) + 1) ^ 2 + 4 * (r : ℝ) + 20 := by ring
  rw [h1, h34, h44, hc3, hc4]
  ring

/-- Euler Sombor index of $P_r + P_s$ for $r, s \ge 3$. -/
theorem eulerSomborIndex_pathGraph_join_pathGraph_ge_three_ge_three {r s : ℕ}
    (hr : 3 ≤ r) (hs : 3 ≤ s) :
    ((SimpleGraph.pathGraph r).join (SimpleGraph.pathGraph s)).eulerSomborIndex =
      2 * Real.sqrt (((s : ℝ) + 1) ^ 2 + ((s : ℝ) + 2) ^ 2 + ((s : ℝ) + 1) * ((s : ℝ) + 2)) +
        ((r : ℝ) - 3) * Real.sqrt (3 * ((s : ℝ) + 2) ^ 2) +
        2 * Real.sqrt (((r : ℝ) + 1) ^ 2 + ((r : ℝ) + 2) ^ 2 + ((r : ℝ) + 1) * ((r : ℝ) + 2)) +
        ((s : ℝ) - 3) * Real.sqrt (3 * ((r : ℝ) + 2) ^ 2) +
        4 * Real.sqrt (((r : ℝ) + 1) ^ 2 + ((s : ℝ) + 1) ^ 2 + ((r : ℝ) + 1) * ((s : ℝ) + 1)) +
        2 * ((s : ℝ) - 2) *
          Real.sqrt (((r : ℝ) + 2) ^ 2 + ((s : ℝ) + 1) ^ 2 + ((r : ℝ) + 2) * ((s : ℝ) + 1)) +
        ((r : ℝ) - 2) * ((s : ℝ) - 2) *
          Real.sqrt (((r : ℝ) + 2) ^ 2 + ((s : ℝ) + 2) ^ 2 + ((r : ℝ) + 2) * ((s : ℝ) + 2)) +
        2 * ((r : ℝ) - 2) *
          Real.sqrt (((r : ℝ) + 1) ^ 2 + ((s : ℝ) + 2) ^ 2 + ((r : ℝ) + 1) * ((s : ℝ) + 2)) := by
  have hr2 : 2 ≤ r := by omega
  have hs2 : 2 ≤ s := by omega
  rw [SimpleGraph.eulerSomborIndex_join, SimpleGraph.edgeDegreeSum_pathGraph_of_three_le hr,
    SimpleGraph.edgeDegreeSum_pathGraph_of_three_le hs]
  simp only [Fintype.card_fin]
  rw [cross_sum_pathGraph r s hr2 hs2
    (fun a b : ℕ ↦ SimpleGraph.eulerSomborWeight (a : ℝ) (b : ℝ))]
  simp only [SimpleGraph.eulerSomborWeight_def]
  push_cast
  have h1s : (1 + (s : ℝ)) ^ 2 + (2 + (s : ℝ)) ^ 2 + (1 + (s : ℝ)) * (2 + (s : ℝ)) =
      ((s : ℝ) + 1) ^ 2 + ((s : ℝ) + 2) ^ 2 + ((s : ℝ) + 1) * ((s : ℝ) + 2) := by ring
  have h2s : (2 + (s : ℝ)) ^ 2 + (2 + (s : ℝ)) ^ 2 + (2 + (s : ℝ)) * (2 + (s : ℝ)) =
      3 * ((s : ℝ) + 2) ^ 2 := by ring
  have h1r : (1 + (r : ℝ)) ^ 2 + (2 + (r : ℝ)) ^ 2 + (1 + (r : ℝ)) * (2 + (r : ℝ)) =
      ((r : ℝ) + 1) ^ 2 + ((r : ℝ) + 2) ^ 2 + ((r : ℝ) + 1) * ((r : ℝ) + 2) := by ring
  have h2r : (2 + (r : ℝ)) ^ 2 + (2 + (r : ℝ)) ^ 2 + (2 + (r : ℝ)) * (2 + (r : ℝ)) =
      3 * ((r : ℝ) + 2) ^ 2 := by ring
  have hsr11 : ((s : ℝ) + 1) ^ 2 + ((r : ℝ) + 1) ^ 2 + ((s : ℝ) + 1) * ((r : ℝ) + 1) =
      ((r : ℝ) + 1) ^ 2 + ((s : ℝ) + 1) ^ 2 + ((r : ℝ) + 1) * ((s : ℝ) + 1) := by ring
  have hsr12 : ((s : ℝ) + 1) ^ 2 + ((r : ℝ) + 2) ^ 2 + ((s : ℝ) + 1) * ((r : ℝ) + 2) =
      ((r : ℝ) + 2) ^ 2 + ((s : ℝ) + 1) ^ 2 + ((r : ℝ) + 2) * ((s : ℝ) + 1) := by ring
  have hsr22 : ((s : ℝ) + 2) ^ 2 + ((r : ℝ) + 2) ^ 2 + ((s : ℝ) + 2) * ((r : ℝ) + 2) =
      ((r : ℝ) + 2) ^ 2 + ((s : ℝ) + 2) ^ 2 + ((r : ℝ) + 2) * ((s : ℝ) + 2) := by ring
  have hsr21 : ((s : ℝ) + 2) ^ 2 + ((r : ℝ) + 1) ^ 2 + ((s : ℝ) + 2) * ((r : ℝ) + 1) =
      ((r : ℝ) + 1) ^ 2 + ((s : ℝ) + 2) ^ 2 + ((r : ℝ) + 1) * ((s : ℝ) + 2) := by ring
  rw [h1s, h2s, h1r, h2r, hsr11, hsr12, hsr22, hsr21]
  ring

/-- Piecewise closed form for the Euler Sombor index of $P_r + P_s$ for all $r, s \ge 2$. -/
theorem eulerSomborIndex_pathGraph_join_pathGraph {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    ((SimpleGraph.pathGraph r).join (SimpleGraph.pathGraph s)).eulerSomborIndex =
      if r = 2 ∧ s = 2 then
        18 * Real.sqrt 3
      else if r = 2 then
        2 * Real.sqrt 37 + (5 * (s : ℝ) - 11) * Real.sqrt 3 +
          4 * Real.sqrt (((s : ℝ) + 1) ^ 2 + 3 * (s : ℝ) + 12) +
          2 * ((s : ℝ) - 2) * Real.sqrt (((s : ℝ) + 1) ^ 2 + 4 * (s : ℝ) + 20)
      else if s = 2 then
        2 * Real.sqrt 37 + (5 * (r : ℝ) - 11) * Real.sqrt 3 +
          4 * Real.sqrt (((r : ℝ) + 1) ^ 2 + 3 * (r : ℝ) + 12) +
          2 * ((r : ℝ) - 2) * Real.sqrt (((r : ℝ) + 1) ^ 2 + 4 * (r : ℝ) + 20)
      else
        2 * Real.sqrt (((s : ℝ) + 1) ^ 2 + ((s : ℝ) + 2) ^ 2 + ((s : ℝ) + 1) * ((s : ℝ) + 2)) +
          ((r : ℝ) - 3) * Real.sqrt (3 * ((s : ℝ) + 2) ^ 2) +
          2 * Real.sqrt (((r : ℝ) + 1) ^ 2 + ((r : ℝ) + 2) ^ 2 + ((r : ℝ) + 1) * ((r : ℝ) + 2)) +
          ((s : ℝ) - 3) * Real.sqrt (3 * ((r : ℝ) + 2) ^ 2) +
          4 * Real.sqrt (((r : ℝ) + 1) ^ 2 + ((s : ℝ) + 1) ^ 2 + ((r : ℝ) + 1) * ((s : ℝ) + 1)) +
          2 * ((s : ℝ) - 2) *
            Real.sqrt (((r : ℝ) + 2) ^ 2 + ((s : ℝ) + 1) ^ 2 + ((r : ℝ) + 2) * ((s : ℝ) + 1)) +
          ((r : ℝ) - 2) * ((s : ℝ) - 2) *
            Real.sqrt (((r : ℝ) + 2) ^ 2 + ((s : ℝ) + 2) ^ 2 + ((r : ℝ) + 2) * ((s : ℝ) + 2)) +
          2 * ((r : ℝ) - 2) *
            Real.sqrt (((r : ℝ) + 1) ^ 2 + ((s : ℝ) + 2) ^ 2 + ((r : ℝ) + 1) * ((s : ℝ) + 2)) := by
  split_ifs with h11 h1 h2
  · obtain ⟨rfl, rfl⟩ := h11
    exact eulerSomborIndex_pathGraph_join_pathGraph_two_two
  · subst h1
    exact eulerSomborIndex_pathGraph_join_pathGraph_two_ge_three
      (by omega : 3 ≤ s)
  · subst h2
    exact eulerSomborIndex_pathGraph_join_pathGraph_ge_three_two
      (by omega : 3 ≤ r)
  · exact eulerSomborIndex_pathGraph_join_pathGraph_ge_three_ge_three
      (by omega : 3 ≤ r) (by omega : 3 ≤ s)

/-- Counterexample on $P_3 + P_2$ refuting the variant formula for the $r \ge 3, s = 2$ branch
with $(5s - 11)\sqrt{3}$ in place of $(5r - 11)\sqrt{3}$. -/
theorem erratum_2_2_case3_counterexample :
    ((SimpleGraph.pathGraph 3).join (SimpleGraph.pathGraph 2)).eulerSomborIndex ≠
      2 * Real.sqrt 37 + (5 * (2 : ℝ) - 11) * Real.sqrt 3 +
        4 * Real.sqrt (((3 : ℝ) + 1) ^ 2 + 3 * (3 : ℝ) + 12) +
        2 * ((3 : ℝ) - 2) * Real.sqrt (((3 : ℝ) + 1) ^ 2 + 4 * (3 : ℝ) + 20) := by
  rw [eulerSomborIndex_pathGraph_join_pathGraph_ge_three_two (by decide)]
  norm_num [sqrt_forty_eight]
  intro h
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

end PathJoinEuler

/-! ### 3. Cycle Joins $C_r + C_s$, Complete Joins $K_r + K_s$, and $C_r + K_s$ -/

section CycleAndCompleteJoins

/-- Elliptic Sombor index of the join of two cycle graphs $C_r + C_s$ for $r, s \ge 3$. -/
theorem ellipticSomborIndex_cycleGraph_join_cycleGraph {r s : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s) :
    ((SimpleGraph.cycleGraph r).join (SimpleGraph.cycleGraph s)).ellipticSomborIndex =
      2 * Real.sqrt 2 * ((r : ℝ) * ((s : ℝ) + 2) ^ 2 + (s : ℝ) * ((r : ℝ) + 2) ^ 2) +
        (r : ℝ) * (s : ℝ) * ((r : ℝ) + (s : ℝ) + 4) *
          Real.sqrt (((r : ℝ) + 2) ^ 2 + ((s : ℝ) + 2) ^ 2) := by
  rw [(cycleGraph_isRegularOfDegree hr).ellipticSomborIndex_join
      (cycleGraph_isRegularOfDegree hs),
    SimpleGraph.card_edgeFinset_cycleGraph hr, SimpleGraph.card_edgeFinset_cycleGraph hs,
    Fintype.card_fin, Fintype.card_fin, SimpleGraph.ellipticSomborWeight_def]
  push_cast
  have hadd : (2 + (s : ℝ)) ^ 2 + (2 + (r : ℝ)) ^ 2 = ((r : ℝ) + 2) ^ 2 + ((s : ℝ) + 2) ^ 2 := by
    ring
  rw [hadd]
  ring

/-- Euler Sombor index of the join of two cycle graphs $C_r + C_s$ for $r, s \ge 3$. -/
theorem eulerSomborIndex_cycleGraph_join_cycleGraph {r s : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s) :
    ((SimpleGraph.cycleGraph r).join (SimpleGraph.cycleGraph s)).eulerSomborIndex =
      2 * Real.sqrt 3 * ((r : ℝ) + (s : ℝ) + (r : ℝ) * (s : ℝ)) +
        (r : ℝ) * (s : ℝ) *
          Real.sqrt (((r : ℝ) + 2) ^ 2 + ((s : ℝ) + 2) ^ 2 + ((r : ℝ) + 2) * ((s : ℝ) + 2)) := by
  rw [(cycleGraph_isRegularOfDegree hr).eulerSomborIndex_join
      (cycleGraph_isRegularOfDegree hs),
    SimpleGraph.card_edgeFinset_cycleGraph hr, SimpleGraph.card_edgeFinset_cycleGraph hs,
    Fintype.card_fin, Fintype.card_fin, SimpleGraph.eulerSomborWeight_def]
  push_cast
  have hadd : (2 + (s : ℝ)) ^ 2 + (2 + (r : ℝ)) ^ 2 + (2 + (s : ℝ)) * (2 + (r : ℝ)) =
      ((r : ℝ) + 2) ^ 2 + ((s : ℝ) + 2) ^ 2 + ((r : ℝ) + 2) * ((s : ℝ) + 2) := by ring
  rw [hadd]
  ring

/-- Counterexample on $C_3 + C_3$ refuting both readings of the expression obtained by omitting
the factor $r$ before $(s + 2)^2$ in the elliptic Sombor formula for $C_r + C_s$. -/
theorem erratum_2_3_counterexample :
    let lhs := ((SimpleGraph.cycleGraph 3).join (SimpleGraph.cycleGraph 3)).ellipticSomborIndex
    let tail :=
      (3 : ℝ) * (3 : ℝ) * ((3 : ℝ) + (3 : ℝ) + 4) *
        Real.sqrt (((3 : ℝ) + 2) ^ 2 + ((3 : ℝ) + 2) ^ 2)
    lhs ≠ 2 * Real.sqrt 2 * ((3 : ℝ) + 2) ^ 2 + (3 : ℝ) * ((3 : ℝ) + 2) ^ 2 + tail ∧
      lhs ≠ 2 * Real.sqrt 2 * (((3 : ℝ) + 2) ^ 2 + (3 : ℝ) * ((3 : ℝ) + 2) ^ 2) + tail := by
  dsimp only
  rw [ellipticSomborIndex_cycleGraph_join_cycleGraph (by decide) (by decide)]
  constructor
  · norm_num [sqrt_fifty]
    intro h
    have hsq : (250 * Real.sqrt 2) ^ 2 = (75 : ℝ) ^ 2 := by
      rw [show (250 * Real.sqrt 2 : ℝ) = 75 by linarith]
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  · norm_num [sqrt_fifty]

/-- Elliptic Sombor index of the join of two complete graphs $K_r + K_s$ for all $r, s :
\mathbb{N}$. -/
theorem ellipticSomborIndex_top_join_top (r s : ℕ) :
    ((⊤ : SimpleGraph (Fin r)).join (⊤ : SimpleGraph (Fin s))).ellipticSomborIndex =
      Real.sqrt 2 * ((r : ℝ) + (s : ℝ)) * ((r : ℝ) + (s : ℝ) - 1) ^ 3 := by
  rw [(SimpleGraph.topJoinTopIso r s).ellipticSomborIndex_eq, SimpleGraph.ellipticSomborIndex_top,
    Fintype.card_fin]
  rcases lt_or_ge (r + s) 2 with hn | hn
  · have hcases : r + s = 0 ∨ r + s = 1 := by omega
    rcases hcases with h0 | h1
    · obtain ⟨rfl, rfl⟩ : r = 0 ∧ s = 0 := by omega
      simp
    · have hc : ((r + s).choose 2 : ℝ) = 0 := by rw [h1]; norm_num
      have hs1 : ((r + s - 1 : ℕ) : ℝ) = 0 := by rw [h1]; norm_num
      have hrs : (r : ℝ) + (s : ℝ) = 1 := by exact_mod_cast h1
      rw [hc, hs1, hrs]
      norm_num
  · have hch : (((r + s).choose 2 : ℕ) : ℝ) * 2 =
        ((r : ℝ) + (s : ℝ)) * ((r : ℝ) + (s : ℝ) - 1) := by
      have h1 : 1 ≤ r + s := by omega
      have hcast : ((2 * (r + s).choose 2 : ℕ) : ℝ) = (((r + s) * (r + s - 1) : ℕ) : ℝ) :=
        congrArg Nat.cast (two_mul_choose_two (r + s))
      push_cast [Nat.cast_sub h1] at hcast
      linarith
    have hsub : ((r + s - 1 : ℕ) : ℝ) = (r : ℝ) + (s : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hsub]
    calc (((r + s).choose 2 : ℕ) : ℝ) * (2 * Real.sqrt 2 * ((r : ℝ) + (s : ℝ) - 1) ^ 2)
        = ((((r + s).choose 2 : ℕ) : ℝ) * 2) * (Real.sqrt 2 * ((r : ℝ) + (s : ℝ) - 1) ^ 2) := by
          ring
      _ = ((r : ℝ) + (s : ℝ)) * ((r : ℝ) + (s : ℝ) - 1) *
            (Real.sqrt 2 * ((r : ℝ) + (s : ℝ) - 1) ^ 2) := by rw [hch]
      _ = Real.sqrt 2 * ((r : ℝ) + (s : ℝ)) * ((r : ℝ) + (s : ℝ) - 1) ^ 3 := by ring

/-- Euler Sombor index of the join of two complete graphs $K_r + K_s$ for all $r, s : \mathbb{N}$.
-/
theorem eulerSomborIndex_top_join_top (r s : ℕ) :
    ((⊤ : SimpleGraph (Fin r)).join (⊤ : SimpleGraph (Fin s))).eulerSomborIndex =
      Real.sqrt 3 / 2 * ((r : ℝ) + (s : ℝ)) * ((r : ℝ) + (s : ℝ) - 1) ^ 2 := by
  rw [(SimpleGraph.topJoinTopIso r s).eulerSomborIndex_eq, SimpleGraph.eulerSomborIndex_top,
    Fintype.card_fin]
  rcases lt_or_ge (r + s) 2 with hn | hn
  · have hcases : r + s = 0 ∨ r + s = 1 := by omega
    rcases hcases with h0 | h1
    · obtain ⟨rfl, rfl⟩ : r = 0 ∧ s = 0 := by omega
      simp
    · have hc : ((r + s).choose 2 : ℝ) = 0 := by rw [h1]; norm_num
      have hs1 : ((r + s - 1 : ℕ) : ℝ) = 0 := by rw [h1]; norm_num
      have hrs : (r : ℝ) + (s : ℝ) = 1 := by exact_mod_cast h1
      rw [hc, hs1, hrs]
      norm_num
  · have hch : (((r + s).choose 2 : ℕ) : ℝ) =
        ((r : ℝ) + (s : ℝ)) * ((r : ℝ) + (s : ℝ) - 1) / 2 := by
      have h1 : 1 ≤ r + s := by omega
      have hcast : ((2 * (r + s).choose 2 : ℕ) : ℝ) = (((r + s) * (r + s - 1) : ℕ) : ℝ) :=
        congrArg Nat.cast (two_mul_choose_two (r + s))
      push_cast [Nat.cast_sub h1] at hcast
      linarith
    have hsub : ((r + s - 1 : ℕ) : ℝ) = (r : ℝ) + (s : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hch, hsub]
    ring

/-- Elliptic Sombor index of the join $C_r + K_s$ for $r \ge 3$ and $s : \mathbb{N}$. -/
theorem ellipticSomborIndex_cycleGraph_join_top {r : ℕ} (hr : 3 ≤ r) (s : ℕ) :
    ((SimpleGraph.cycleGraph r).join (⊤ : SimpleGraph (Fin s))).ellipticSomborIndex =
      2 * Real.sqrt 2 * (r : ℝ) * ((s : ℝ) + 2) ^ 2 +
        (r : ℝ) * (s : ℝ) * ((r : ℝ) + 2 * (s : ℝ) + 1) *
          Real.sqrt (((s : ℝ) + 2) ^ 2 + ((r : ℝ) + (s : ℝ) - 1) ^ 2) +
        2 * Real.sqrt 2 * (s.choose 2 : ℝ) * ((r : ℝ) + (s : ℝ) - 1) ^ 2 := by
  have hK : (⊤ : SimpleGraph (Fin s)).IsRegularOfDegree (s - 1) := by
    simpa [Fintype.card_fin] using
      (SimpleGraph.IsRegularOfDegree.top (V := Fin s))
  rw [(cycleGraph_isRegularOfDegree hr).ellipticSomborIndex_join hK,
    SimpleGraph.card_edgeFinset_cycleGraph hr, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin, Fintype.card_fin, SimpleGraph.ellipticSomborWeight_def]
  cases s with
  | zero =>
    simp
    ring
  | succ s =>
    push_cast [Nat.cast_sub (by omega : 1 ≤ s + 1)]
    have h1 : (2 : ℝ) + ((s : ℝ) + 1) = ((s : ℝ) + 1) + 2 := by ring
    have h2 : (r : ℝ) + ((s : ℝ) + 1) - 1 = (s : ℝ) + (r : ℝ) := by ring
    rw [h1, h2]
    ring

/-- Euler Sombor index of the join $C_r + K_s$ for $r \ge 3$ and $s : \mathbb{N}$. -/
theorem eulerSomborIndex_cycleGraph_join_top {r : ℕ} (hr : 3 ≤ r) (s : ℕ) :
    ((SimpleGraph.cycleGraph r).join (⊤ : SimpleGraph (Fin s))).eulerSomborIndex =
      (r : ℝ) * ((s : ℝ) + 2) * Real.sqrt 3 +
        (r : ℝ) * (s : ℝ) *
          Real.sqrt (((s : ℝ) + 2) ^ 2 + ((r : ℝ) + (s : ℝ) - 1) ^ 2 +
            ((s : ℝ) + 2) * ((r : ℝ) + (s : ℝ) - 1)) +
        (s.choose 2 : ℝ) * ((r : ℝ) + (s : ℝ) - 1) * Real.sqrt 3 := by
  have hK : (⊤ : SimpleGraph (Fin s)).IsRegularOfDegree (s - 1) := by
    simpa [Fintype.card_fin] using
      (SimpleGraph.IsRegularOfDegree.top (V := Fin s))
  rw [(cycleGraph_isRegularOfDegree hr).eulerSomborIndex_join hK,
    SimpleGraph.card_edgeFinset_cycleGraph hr, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin, Fintype.card_fin, SimpleGraph.eulerSomborWeight_def]
  cases s with
  | zero =>
    simp
    ring
  | succ s =>
    push_cast [Nat.cast_sub (by omega : 1 ≤ s + 1)]
    have h1 : (2 : ℝ) + ((s : ℝ) + 1) = ((s : ℝ) + 1) + 2 := by ring
    have h2 : (r : ℝ) + ((s : ℝ) + 1) - 1 = (s : ℝ) + (r : ℝ) := by ring
    rw [h1, h2]
    ring

/-- Counterexample on $C_3 + K_2$ refuting the elliptic Sombor expression whose last term replaces
$2\sqrt{2}\binom{s}{2}(r + s - 1)^2$ by $\binom{s}{2}(r + s - 1)\sqrt{2}$. -/
theorem erratum_2_5_counterexample :
    ((SimpleGraph.cycleGraph 3).join (⊤ : SimpleGraph (Fin 2))).ellipticSomborIndex ≠
      2 * Real.sqrt 2 * (3 : ℝ) * ((2 : ℝ) + 2) ^ 2 +
        (3 : ℝ) * (2 : ℝ) * ((3 : ℝ) + 2 * (2 : ℝ) + 1) *
          Real.sqrt (((2 : ℝ) + 2) ^ 2 + ((3 : ℝ) + (2 : ℝ) - 1) ^ 2) +
        ((Nat.choose 2 2 : ℕ) : ℝ) * ((3 : ℝ) + (2 : ℝ) - 1) * Real.sqrt 2 := by
  rw [ellipticSomborIndex_cycleGraph_join_top (by decide) 2]
  norm_num [sqrt_thirty_two]
  intro h
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  linarith

end CycleAndCompleteJoins

end Papers.arxiv_2406_15861
