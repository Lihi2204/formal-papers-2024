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

/-!
# Elliptic Sombor and Euler Sombor Indices of Corona Products

Formalization (under standard Lean axioms) of the corona-product formulas in Section 2
(Theorems 2.6–2.8) of B. Kirana, M. C. Shanmukha, and A. Usha, *On the Elliptic Sombor and
Euler Sombor indices of Corona product of certain graphs* (`arXiv:2406.15861`), on the canonical
graph carriers `SimpleGraph.pathGraph`, `SimpleGraph.cycleGraph`, and `SimpleGraph.corona`.

## Main declarations

- **Path corona elliptic Sombor index**:
  `Papers.arxiv_2406_15861.ellipticSomborIndex_pathGraph_two_corona_pathGraph_two`,
  `Papers.arxiv_2406_15861.ellipticSomborIndex_pathGraph_two_corona_pathGraph`,
  `Papers.arxiv_2406_15861.ellipticSomborIndex_pathGraph_corona_pathGraph_two`,
  `Papers.arxiv_2406_15861.ellipticSomborIndex_pathGraph_corona_pathGraph_of_three_le`,
  `Papers.arxiv_2406_15861.ellipticSomborIndex_pathGraph_corona_pathGraph`,
  `Papers.arxiv_2406_15861.erratum_2_6_case2_counterexample`,
  `Papers.arxiv_2406_15861.erratum_2_6_case4_counterexample`.
- **Path corona Euler Sombor index**:
  `Papers.arxiv_2406_15861.eulerSomborIndex_pathGraph_two_corona_pathGraph_two`,
  `Papers.arxiv_2406_15861.eulerSomborIndex_pathGraph_two_corona_pathGraph`,
  `Papers.arxiv_2406_15861.eulerSomborIndex_pathGraph_corona_pathGraph_two`,
  `Papers.arxiv_2406_15861.eulerSomborIndex_pathGraph_corona_pathGraph_of_three_le`,
  `Papers.arxiv_2406_15861.eulerSomborIndex_pathGraph_corona_pathGraph`,
  `Papers.arxiv_2406_15861.erratum_2_7_case2_counterexample`,
  `Papers.arxiv_2406_15861.erratum_2_7_case3_counterexample`,
  `Papers.arxiv_2406_15861.erratum_2_7_case4_counterexample`.
- **Cycle corona elliptic and Euler Sombor indices**:
  `Papers.arxiv_2406_15861.ellipticSomborIndex_cycleGraph_corona_cycleGraph`,
  `Papers.arxiv_2406_15861.eulerSomborIndex_cycleGraph_corona_cycleGraph`,
  `Papers.arxiv_2406_15861.erratum_2_8_counterexample`.

## Source correspondence

Corresponds to `Corona_Product.tex`:
- Theorem 2.6 (`Corona_Product.tex:411-500`): `ellipticSomborIndex_pathGraph_corona_pathGraph`
  and its four branch theorems.
- Theorem 2.7 (`Corona_Product.tex:502-547`): `eulerSomborIndex_pathGraph_corona_pathGraph`
  and its four branch theorems.
- Theorem 2.8 (`Corona_Product.tex:549-565`): `ellipticSomborIndex_cycleGraph_corona_cycleGraph`
  and `eulerSomborIndex_cycleGraph_corona_cycleGraph`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2406_15861

/-! ### Helper Lemmas for Path-Corona Degree Sums and Cycle Regularity -/

private lemma sum_cross_pathGraph {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (w : ℝ → ℝ → ℝ) :
    ∑ u : Fin r,
        ∑ v : Fin s, w (((SimpleGraph.pathGraph r).degree u + s : ℕ) : ℝ)
          ((1 + (SimpleGraph.pathGraph s).degree v : ℕ) : ℝ) =
      4 * w ((s : ℝ) + 1) 2 + 2 * ((r : ℝ) - 2) * w ((s : ℝ) + 2) 2 +
        2 * ((s : ℝ) - 2) * w ((s : ℝ) + 1) 3 +
        ((r : ℝ) - 2) * ((s : ℝ) - 2) * w ((s : ℝ) + 2) 3 := by
  have hinner : ∀ u : Fin r,
      ∑ v : Fin s, w (((SimpleGraph.pathGraph r).degree u + s : ℕ) : ℝ)
          ((1 + (SimpleGraph.pathGraph s).degree v : ℕ) : ℝ) =
        2 * w (((SimpleGraph.pathGraph r).degree u + s : ℕ) : ℝ) 2 +
          ((s : ℝ) - 2) * w (((SimpleGraph.pathGraph r).degree u + s : ℕ) : ℝ) 3 := fun u ↦ by
    simpa using SimpleGraph.sum_pathGraph_degree hs
      fun d ↦ w (((SimpleGraph.pathGraph r).degree u + s : ℕ) : ℝ) ((1 + d : ℕ) : ℝ)
  simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [SimpleGraph.sum_pathGraph_degree hr fun d ↦ w ((d + s : ℕ) : ℝ) 2,
    SimpleGraph.sum_pathGraph_degree hr fun d ↦ w ((d + s : ℕ) : ℝ) 3]
  push_cast
  simp_rw [add_comm (1 : ℝ) (s : ℝ), add_comm (2 : ℝ) (s : ℝ)]
  ring

private lemma isRegularOfDegree_cycleGraph {m : ℕ} (hm : 3 ≤ m) :
    (SimpleGraph.cycleGraph m).IsRegularOfDegree 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  exact fun _ ↦ SimpleGraph.cycleGraph_degree_three_le

private lemma ellipticSomborWeight_two_three :
    SimpleGraph.ellipticSomborWeight 2 3 = 5 * Real.sqrt 13 := by
  rw [SimpleGraph.ellipticSomborWeight_def]
  norm_num

private lemma ellipticSomborWeight_three_four :
    SimpleGraph.ellipticSomborWeight 3 4 = 35 := by
  rw [SimpleGraph.ellipticSomborWeight_def, show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

private lemma ellipticSomborWeight_four_two :
    SimpleGraph.ellipticSomborWeight 4 2 = 12 * Real.sqrt 5 := by
  rw [SimpleGraph.ellipticSomborWeight_def, show (4 : ℝ) ^ 2 + 2 ^ 2 = 2 ^ 2 * 5 by norm_num,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  norm_num
  ring

private lemma eulerSomborWeight_two_three :
    SimpleGraph.eulerSomborWeight 2 3 = Real.sqrt 19 := by
  rw [SimpleGraph.eulerSomborWeight_def]
  norm_num

private lemma eulerSomborWeight_three_four :
    SimpleGraph.eulerSomborWeight 3 4 = Real.sqrt 37 := by
  rw [SimpleGraph.eulerSomborWeight_def]
  norm_num

private lemma eulerSomborWeight_four_two :
    SimpleGraph.eulerSomborWeight 4 2 = 2 * Real.sqrt 7 := by
  rw [SimpleGraph.eulerSomborWeight_def,
    show (4 : ℝ) ^ 2 + 2 ^ 2 + 4 * 2 = 2 ^ 2 * 7 by norm_num,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-! ### 1. Elliptic Sombor Index of `P_r \odot P_s` -/

section PathCoronaElliptic

/-- Elliptic Sombor index of the corona product $P_2 \odot P_2$. -/
theorem ellipticSomborIndex_pathGraph_two_corona_pathGraph_two :
    ((SimpleGraph.pathGraph 2).corona (SimpleGraph.pathGraph 2)).ellipticSomborIndex =
      34 * Real.sqrt 2 + 20 * Real.sqrt 13 := by
  rw [SimpleGraph.ellipticSomborIndex_corona, SimpleGraph.edgeDegreeSum_pathGraph_two,
    SimpleGraph.edgeDegreeSum_pathGraph_two]
  simp only [Fintype.card_fin]
  rw [sum_cross_pathGraph (le_refl 2) (le_refl 2) SimpleGraph.ellipticSomborWeight]
  push_cast
  norm_num
  rw [SimpleGraph.ellipticSomborWeight_comm 3 2, ellipticSomborWeight_two_three]
  ring

/-- Elliptic Sombor index of the corona product $P_2 \odot P_s$ for $3 \le s$. -/
theorem ellipticSomborIndex_pathGraph_two_corona_pathGraph {s : ℕ} (hs : 3 ≤ s) :
    ((SimpleGraph.pathGraph 2).corona (SimpleGraph.pathGraph s)).ellipticSomborIndex =
      36 * Real.sqrt 2 * ((s : ℝ) - 3) + 20 * Real.sqrt 13 +
        2 * Real.sqrt 2 * ((s : ℝ) + 1) ^ 2 +
        4 * ((s : ℝ) + 3) * Real.sqrt (4 + ((s : ℝ) + 1) ^ 2) +
        2 * ((s : ℝ) - 2) * ((s : ℝ) + 4) * Real.sqrt (9 + ((s : ℝ) + 1) ^ 2) := by
  have hs2 : 2 ≤ s := by omega
  rw [SimpleGraph.ellipticSomborIndex_corona, SimpleGraph.edgeDegreeSum_pathGraph_two,
    SimpleGraph.edgeDegreeSum_pathGraph_of_three_le hs]
  simp only [Fintype.card_fin]
  rw [sum_cross_pathGraph (le_refl 2) hs2 SimpleGraph.ellipticSomborWeight]
  push_cast
  norm_num
  rw [ellipticSomborWeight_two_three,
    SimpleGraph.ellipticSomborWeight_self (show (0 : ℝ) ≤ 1 + (s : ℝ) by positivity),
    SimpleGraph.ellipticSomborWeight_def ((s : ℝ) + 1) 2,
    SimpleGraph.ellipticSomborWeight_def ((s : ℝ) + 1) 3,
    show ((s : ℝ) + 1) ^ 2 + (2 : ℝ) ^ 2 = 4 + ((s : ℝ) + 1) ^ 2 by ring,
    show ((s : ℝ) + 1) ^ 2 + (3 : ℝ) ^ 2 = 9 + ((s : ℝ) + 1) ^ 2 by ring]
  ring

/-- Elliptic Sombor index of the corona product $P_r \odot P_2$ for $3 \le r$. -/
theorem ellipticSomborIndex_pathGraph_corona_pathGraph_two {r : ℕ} (hr : 3 ≤ r) :
    ((SimpleGraph.pathGraph r).corona (SimpleGraph.pathGraph 2)).ellipticSomborIndex =
      70 + 20 * Real.sqrt 13 + 8 * Real.sqrt 2 * (r : ℝ) +
        32 * Real.sqrt 2 * ((r : ℝ) - 3) + 24 * ((r : ℝ) - 2) * Real.sqrt 5 := by
  have hr2 : 2 ≤ r := by omega
  rw [SimpleGraph.ellipticSomborIndex_corona, SimpleGraph.edgeDegreeSum_pathGraph_of_three_le hr,
    SimpleGraph.edgeDegreeSum_pathGraph_two]
  simp only [Fintype.card_fin]
  rw [sum_cross_pathGraph hr2 (le_refl 2) SimpleGraph.ellipticSomborWeight]
  push_cast
  norm_num
  rw [ellipticSomborWeight_three_four, ellipticSomborWeight_four_two,
    SimpleGraph.ellipticSomborWeight_comm 3 2, ellipticSomborWeight_two_three]
  ring

/-- Elliptic Sombor index of the corona product $P_r \odot P_s$ for $3 \le r$ and $3 \le s$. -/
theorem ellipticSomborIndex_pathGraph_corona_pathGraph_of_three_le {r s : ℕ}
    (hr : 3 ≤ r) (hs : 3 ≤ s) :
    ((SimpleGraph.pathGraph r).corona (SimpleGraph.pathGraph s)).ellipticSomborIndex =
      18 * Real.sqrt 2 * (r : ℝ) * ((s : ℝ) - 3) +
        2 * Real.sqrt 2 * ((r : ℝ) - 3) * ((s : ℝ) + 2) ^ 2 +
        10 * Real.sqrt 13 * (r : ℝ) +
        4 * ((s : ℝ) + 3) * Real.sqrt (4 + ((s : ℝ) + 1) ^ 2) +
        2 * ((r : ℝ) - 2) * ((s : ℝ) + 4) * Real.sqrt (4 + ((s : ℝ) + 2) ^ 2) +
        2 * ((s : ℝ) - 2) * ((s : ℝ) + 4) * Real.sqrt (9 + ((s : ℝ) + 1) ^ 2) +
        ((r : ℝ) - 2) * ((s : ℝ) - 2) * ((s : ℝ) + 5) * Real.sqrt (9 + ((s : ℝ) + 2) ^ 2) +
        2 * (2 * (s : ℝ) + 3) * Real.sqrt (((s : ℝ) + 1) ^ 2 + ((s : ℝ) + 2) ^ 2) := by
  have hr2 : 2 ≤ r := by omega
  have hs2 : 2 ≤ s := by omega
  rw [SimpleGraph.ellipticSomborIndex_corona, SimpleGraph.edgeDegreeSum_pathGraph_of_three_le hr,
    SimpleGraph.edgeDegreeSum_pathGraph_of_three_le hs]
  simp only [Fintype.card_fin]
  rw [sum_cross_pathGraph hr2 hs2 SimpleGraph.ellipticSomborWeight]
  push_cast
  norm_num
  rw [show (1 : ℝ) + (s : ℝ) = (s : ℝ) + 1 by ring,
    show (2 : ℝ) + (s : ℝ) = (s : ℝ) + 2 by ring,
    SimpleGraph.ellipticSomborWeight_self (show (0 : ℝ) ≤ (s : ℝ) + 2 by positivity),
    ellipticSomborWeight_two_three,
    SimpleGraph.ellipticSomborWeight_def ((s : ℝ) + 1) ((s : ℝ) + 2),
    SimpleGraph.ellipticSomborWeight_def ((s : ℝ) + 1) 2,
    SimpleGraph.ellipticSomborWeight_def ((s : ℝ) + 2) 2,
    SimpleGraph.ellipticSomborWeight_def ((s : ℝ) + 1) 3,
    SimpleGraph.ellipticSomborWeight_def ((s : ℝ) + 2) 3,
    show ((s : ℝ) + 1) ^ 2 + (2 : ℝ) ^ 2 = 4 + ((s : ℝ) + 1) ^ 2 by ring,
    show ((s : ℝ) + 2) ^ 2 + (2 : ℝ) ^ 2 = 4 + ((s : ℝ) + 2) ^ 2 by ring,
    show ((s : ℝ) + 1) ^ 2 + (3 : ℝ) ^ 2 = 9 + ((s : ℝ) + 1) ^ 2 by ring,
    show ((s : ℝ) + 2) ^ 2 + (3 : ℝ) ^ 2 = 9 + ((s : ℝ) + 2) ^ 2 by ring]
  ring

/-- Piecewise closed-form evaluation of the elliptic Sombor index of $P_r \odot P_s$ for
$2 \le r$ and $2 \le s$. -/
theorem ellipticSomborIndex_pathGraph_corona_pathGraph {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    ((SimpleGraph.pathGraph r).corona (SimpleGraph.pathGraph s)).ellipticSomborIndex =
      if r = 2 ∧ s = 2 then
        34 * Real.sqrt 2 + 20 * Real.sqrt 13
      else if r = 2 ∧ 3 ≤ s then
        36 * Real.sqrt 2 * ((s : ℝ) - 3) + 20 * Real.sqrt 13 +
          2 * Real.sqrt 2 * ((s : ℝ) + 1) ^ 2 +
          4 * ((s : ℝ) + 3) * Real.sqrt (4 + ((s : ℝ) + 1) ^ 2) +
          2 * ((s : ℝ) - 2) * ((s : ℝ) + 4) * Real.sqrt (9 + ((s : ℝ) + 1) ^ 2)
      else if 3 ≤ r ∧ s = 2 then
        70 + 20 * Real.sqrt 13 + 8 * Real.sqrt 2 * (r : ℝ) +
          32 * Real.sqrt 2 * ((r : ℝ) - 3) + 24 * ((r : ℝ) - 2) * Real.sqrt 5
      else
        18 * Real.sqrt 2 * (r : ℝ) * ((s : ℝ) - 3) +
          2 * Real.sqrt 2 * ((r : ℝ) - 3) * ((s : ℝ) + 2) ^ 2 +
          10 * Real.sqrt 13 * (r : ℝ) +
          4 * ((s : ℝ) + 3) * Real.sqrt (4 + ((s : ℝ) + 1) ^ 2) +
          2 * ((r : ℝ) - 2) * ((s : ℝ) + 4) * Real.sqrt (4 + ((s : ℝ) + 2) ^ 2) +
          2 * ((s : ℝ) - 2) * ((s : ℝ) + 4) * Real.sqrt (9 + ((s : ℝ) + 1) ^ 2) +
          ((r : ℝ) - 2) * ((s : ℝ) - 2) * ((s : ℝ) + 5) * Real.sqrt (9 + ((s : ℝ) + 2) ^ 2) +
          2 * (2 * (s : ℝ) + 3) * Real.sqrt (((s : ℝ) + 1) ^ 2 + ((s : ℝ) + 2) ^ 2) := by
  rcases eq_or_lt_of_le hr with rfl | hr3 <;> rcases eq_or_lt_of_le hs with rfl | hs3
  · simp [ellipticSomborIndex_pathGraph_two_corona_pathGraph_two]
  · split_ifs <;> try omega
    exact ellipticSomborIndex_pathGraph_two_corona_pathGraph hs3
  · split_ifs <;> try omega
    exact ellipticSomborIndex_pathGraph_corona_pathGraph_two hr3
  · split_ifs <;> try omega
    exact ellipticSomborIndex_pathGraph_corona_pathGraph_of_three_le hr3 hs3

/-- Counterexample at $(r, s) = (2, 4)$ showing that omitting $36\sqrt{2}(s - 3)$ makes the
printed formula for $ESO(P_r \odot P_s)$ in case $r = 2, s > 2$ strictly too small. -/
theorem erratum_2_6_case2_counterexample :
    ((SimpleGraph.pathGraph 2).corona (SimpleGraph.pathGraph 4)).ellipticSomborIndex ≠
      20 * Real.sqrt 13 + 2 * Real.sqrt 2 * ((4 : ℝ) + 1) ^ 2 +
        4 * ((4 : ℝ) + 3) * Real.sqrt (4 + ((4 : ℝ) + 1) ^ 2) +
        2 * ((4 : ℝ) - 2) * ((4 : ℝ) + 4) * Real.sqrt (9 + ((4 : ℝ) + 1) ^ 2) := by
  rw [ellipticSomborIndex_pathGraph_two_corona_pathGraph (by decide)]
  intro h
  push_cast at h
  have hdiff : 36 * Real.sqrt 2 * ((4 : ℝ) - 3) = 0 := by linarith
  have hpos : (0 : ℝ) < 36 * Real.sqrt 2 * ((4 : ℝ) - 3) := by positivity
  linarith

/-- Counterexample at $(r, s) = (3, 3)$ showing that the printed coefficient $2(r - 1)$ in the
fifth term of $ESO(P_r \odot P_s)$ for $r, s > 2$ should be $2(r - 2)$. -/
theorem erratum_2_6_case4_counterexample :
    ((SimpleGraph.pathGraph 3).corona (SimpleGraph.pathGraph 3)).ellipticSomborIndex ≠
      18 * Real.sqrt 2 * (3 : ℝ) * ((3 : ℝ) - 3) +
        2 * Real.sqrt 2 * ((3 : ℝ) - 3) * ((3 : ℝ) + 2) ^ 2 +
        10 * Real.sqrt 13 * (3 : ℝ) +
        4 * ((3 : ℝ) + 3) * Real.sqrt (4 + ((3 : ℝ) + 1) ^ 2) +
        2 * ((3 : ℝ) - 1) * ((3 : ℝ) + 4) * Real.sqrt (4 + ((3 : ℝ) + 2) ^ 2) +
        2 * ((3 : ℝ) - 2) * ((3 : ℝ) + 4) * Real.sqrt (9 + ((3 : ℝ) + 1) ^ 2) +
        ((3 : ℝ) - 2) * ((3 : ℝ) - 2) * ((3 : ℝ) + 5) * Real.sqrt (9 + ((3 : ℝ) + 2) ^ 2) +
        2 * (2 * (3 : ℝ) + 3) * Real.sqrt (((3 : ℝ) + 1) ^ 2 + ((3 : ℝ) + 2) ^ 2) := by
  rw [ellipticSomborIndex_pathGraph_corona_pathGraph_of_three_le (by decide) (by decide)]
  intro h
  push_cast at h
  have hdiff : 2 * ((3 : ℝ) + 4) * Real.sqrt (4 + ((3 : ℝ) + 2) ^ 2) = 0 := by linarith
  have hpos : (0 : ℝ) < 2 * ((3 : ℝ) + 4) * Real.sqrt (4 + ((3 : ℝ) + 2) ^ 2) := by positivity
  linarith

end PathCoronaElliptic

/-! ### 2. Euler Sombor Index of `P_r \odot P_s` -/

section PathCoronaEuler

/-- Euler Sombor index of the corona product $P_2 \odot P_2$. -/
theorem eulerSomborIndex_pathGraph_two_corona_pathGraph_two :
    ((SimpleGraph.pathGraph 2).corona (SimpleGraph.pathGraph 2)).eulerSomborIndex =
      7 * Real.sqrt 3 + 4 * Real.sqrt 19 := by
  rw [SimpleGraph.eulerSomborIndex_corona, SimpleGraph.edgeDegreeSum_pathGraph_two,
    SimpleGraph.edgeDegreeSum_pathGraph_two]
  simp only [Fintype.card_fin]
  rw [sum_cross_pathGraph (le_refl 2) (le_refl 2) SimpleGraph.eulerSomborWeight]
  push_cast
  norm_num
  rw [SimpleGraph.eulerSomborWeight_comm 3 2, eulerSomborWeight_two_three]
  ring

/-- Euler Sombor index of the corona product $P_2 \odot P_s$ for $3 \le s$. -/
theorem eulerSomborIndex_pathGraph_two_corona_pathGraph {s : ℕ} (hs : 3 ≤ s) :
    ((SimpleGraph.pathGraph 2).corona (SimpleGraph.pathGraph s)).eulerSomborIndex =
      6 * ((s : ℝ) - 3) * Real.sqrt 3 + 4 * Real.sqrt 19 + ((s : ℝ) + 1) * Real.sqrt 3 +
        4 * Real.sqrt (4 + ((s : ℝ) + 1) ^ 2 + 2 * ((s : ℝ) + 1)) +
        2 * ((s : ℝ) - 2) * Real.sqrt (9 + ((s : ℝ) + 1) ^ 2 + 3 * ((s : ℝ) + 1)) := by
  have hs2 : 2 ≤ s := by omega
  rw [SimpleGraph.eulerSomborIndex_corona, SimpleGraph.edgeDegreeSum_pathGraph_two,
    SimpleGraph.edgeDegreeSum_pathGraph_of_three_le hs]
  simp only [Fintype.card_fin]
  rw [sum_cross_pathGraph (le_refl 2) hs2 SimpleGraph.eulerSomborWeight]
  push_cast
  norm_num
  rw [eulerSomborWeight_two_three,
    SimpleGraph.eulerSomborWeight_self (show (0 : ℝ) ≤ 1 + (s : ℝ) by positivity),
    SimpleGraph.eulerSomborWeight_def ((s : ℝ) + 1) 2,
    SimpleGraph.eulerSomborWeight_def ((s : ℝ) + 1) 3,
    show ((s : ℝ) + 1) ^ 2 + (2 : ℝ) ^ 2 + ((s : ℝ) + 1) * 2 =
      4 + ((s : ℝ) + 1) ^ 2 + 2 * ((s : ℝ) + 1) by ring,
    show ((s : ℝ) + 1) ^ 2 + (3 : ℝ) ^ 2 + ((s : ℝ) + 1) * 3 =
      9 + ((s : ℝ) + 1) ^ 2 + 3 * ((s : ℝ) + 1) by ring]
  ring

/-- Euler Sombor index of the corona product $P_r \odot P_2$ for $3 \le r$. -/
theorem eulerSomborIndex_pathGraph_corona_pathGraph_two {r : ℕ} (hr : 3 ≤ r) :
    ((SimpleGraph.pathGraph r).corona (SimpleGraph.pathGraph 2)).eulerSomborIndex =
      4 * Real.sqrt 19 + 2 * Real.sqrt 37 + 2 * Real.sqrt 3 * (r : ℝ) +
        4 * ((r : ℝ) - 3) * Real.sqrt 3 + 4 * ((r : ℝ) - 2) * Real.sqrt 7 := by
  have hr2 : 2 ≤ r := by omega
  rw [SimpleGraph.eulerSomborIndex_corona, SimpleGraph.edgeDegreeSum_pathGraph_of_three_le hr,
    SimpleGraph.edgeDegreeSum_pathGraph_two]
  simp only [Fintype.card_fin]
  rw [sum_cross_pathGraph hr2 (le_refl 2) SimpleGraph.eulerSomborWeight]
  push_cast
  norm_num
  rw [eulerSomborWeight_three_four, eulerSomborWeight_four_two,
    SimpleGraph.eulerSomborWeight_comm 3 2, eulerSomborWeight_two_three]
  ring

/-- Euler Sombor index of the corona product $P_r \odot P_s$ for $3 \le r$ and $3 \le s$. -/
theorem eulerSomborIndex_pathGraph_corona_pathGraph_of_three_le {r s : ℕ}
    (hr : 3 ≤ r) (hs : 3 ≤ s) :
    ((SimpleGraph.pathGraph r).corona (SimpleGraph.pathGraph s)).eulerSomborIndex =
      3 * Real.sqrt 3 * (r : ℝ) * ((s : ℝ) - 3) +
        Real.sqrt 3 * ((r : ℝ) - 3) * ((s : ℝ) + 2) +
        2 * Real.sqrt 19 * (r : ℝ) +
        4 * Real.sqrt (4 + ((s : ℝ) + 1) ^ 2 + 2 * ((s : ℝ) + 1)) +
        2 * ((r : ℝ) - 2) * Real.sqrt (4 + ((s : ℝ) + 2) ^ 2 + 2 * ((s : ℝ) + 2)) +
        2 * ((s : ℝ) - 2) * Real.sqrt (9 + ((s : ℝ) + 1) ^ 2 + 3 * ((s : ℝ) + 1)) +
        ((r : ℝ) - 2) * ((s : ℝ) - 2) * Real.sqrt (9 + ((s : ℝ) + 2) ^ 2 + 3 * ((s : ℝ) + 2)) +
        2 * Real.sqrt (((s : ℝ) + 1) ^ 2 + ((s : ℝ) + 2) ^ 2 + ((s : ℝ) + 1) * ((s : ℝ) + 2)) := by
  have hr2 : 2 ≤ r := by omega
  have hs2 : 2 ≤ s := by omega
  rw [SimpleGraph.eulerSomborIndex_corona, SimpleGraph.edgeDegreeSum_pathGraph_of_three_le hr,
    SimpleGraph.edgeDegreeSum_pathGraph_of_three_le hs]
  simp only [Fintype.card_fin]
  rw [sum_cross_pathGraph hr2 hs2 SimpleGraph.eulerSomborWeight]
  push_cast
  norm_num
  rw [show (1 : ℝ) + (s : ℝ) = (s : ℝ) + 1 by ring,
    show (2 : ℝ) + (s : ℝ) = (s : ℝ) + 2 by ring,
    SimpleGraph.eulerSomborWeight_self (show (0 : ℝ) ≤ (s : ℝ) + 2 by positivity),
    eulerSomborWeight_two_three,
    SimpleGraph.eulerSomborWeight_def ((s : ℝ) + 1) ((s : ℝ) + 2),
    SimpleGraph.eulerSomborWeight_def ((s : ℝ) + 1) 2,
    SimpleGraph.eulerSomborWeight_def ((s : ℝ) + 2) 2,
    SimpleGraph.eulerSomborWeight_def ((s : ℝ) + 1) 3,
    SimpleGraph.eulerSomborWeight_def ((s : ℝ) + 2) 3,
    show ((s : ℝ) + 1) ^ 2 + (2 : ℝ) ^ 2 + ((s : ℝ) + 1) * 2 =
      4 + ((s : ℝ) + 1) ^ 2 + 2 * ((s : ℝ) + 1) by ring,
    show ((s : ℝ) + 2) ^ 2 + (2 : ℝ) ^ 2 + ((s : ℝ) + 2) * 2 =
      4 + ((s : ℝ) + 2) ^ 2 + 2 * ((s : ℝ) + 2) by ring,
    show ((s : ℝ) + 1) ^ 2 + (3 : ℝ) ^ 2 + ((s : ℝ) + 1) * 3 =
      9 + ((s : ℝ) + 1) ^ 2 + 3 * ((s : ℝ) + 1) by ring,
    show ((s : ℝ) + 2) ^ 2 + (3 : ℝ) ^ 2 + ((s : ℝ) + 2) * 3 =
      9 + ((s : ℝ) + 2) ^ 2 + 3 * ((s : ℝ) + 2) by ring]
  ring

/-- Piecewise closed-form evaluation of the Euler Sombor index of $P_r \odot P_s$ for
$2 \le r$ and $2 \le s$. -/
theorem eulerSomborIndex_pathGraph_corona_pathGraph {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    ((SimpleGraph.pathGraph r).corona (SimpleGraph.pathGraph s)).eulerSomborIndex =
      if r = 2 ∧ s = 2 then
        7 * Real.sqrt 3 + 4 * Real.sqrt 19
      else if r = 2 ∧ 3 ≤ s then
        6 * ((s : ℝ) - 3) * Real.sqrt 3 + 4 * Real.sqrt 19 + ((s : ℝ) + 1) * Real.sqrt 3 +
          4 * Real.sqrt (4 + ((s : ℝ) + 1) ^ 2 + 2 * ((s : ℝ) + 1)) +
          2 * ((s : ℝ) - 2) * Real.sqrt (9 + ((s : ℝ) + 1) ^ 2 + 3 * ((s : ℝ) + 1))
      else if 3 ≤ r ∧ s = 2 then
        4 * Real.sqrt 19 + 2 * Real.sqrt 37 + 2 * Real.sqrt 3 * (r : ℝ) +
          4 * ((r : ℝ) - 3) * Real.sqrt 3 + 4 * ((r : ℝ) - 2) * Real.sqrt 7
      else
        3 * Real.sqrt 3 * (r : ℝ) * ((s : ℝ) - 3) +
          Real.sqrt 3 * ((r : ℝ) - 3) * ((s : ℝ) + 2) +
          2 * Real.sqrt 19 * (r : ℝ) +
          4 * Real.sqrt (4 + ((s : ℝ) + 1) ^ 2 + 2 * ((s : ℝ) + 1)) +
          2 * ((r : ℝ) - 2) * Real.sqrt (4 + ((s : ℝ) + 2) ^ 2 + 2 * ((s : ℝ) + 2)) +
          2 * ((s : ℝ) - 2) * Real.sqrt (9 + ((s : ℝ) + 1) ^ 2 + 3 * ((s : ℝ) + 1)) +
          ((r : ℝ) - 2) * ((s : ℝ) - 2) * Real.sqrt (9 + ((s : ℝ) + 2) ^ 2 + 3 * ((s : ℝ) + 2)) +
          2 * Real.sqrt
            (((s : ℝ) + 1) ^ 2 + ((s : ℝ) + 2) ^ 2 + ((s : ℝ) + 1) * ((s : ℝ) + 2)) := by
  rcases eq_or_lt_of_le hr with rfl | hr3 <;> rcases eq_or_lt_of_le hs with rfl | hs3
  · simp [eulerSomborIndex_pathGraph_two_corona_pathGraph_two]
  · split_ifs <;> try omega
    exact eulerSomborIndex_pathGraph_two_corona_pathGraph hs3
  · split_ifs <;> try omega
    exact eulerSomborIndex_pathGraph_corona_pathGraph_two hr3
  · split_ifs <;> try omega
    exact eulerSomborIndex_pathGraph_corona_pathGraph_of_three_le hr3 hs3

/-- Counterexample at $(r, s) = (2, 4)$ showing that omitting $6(s - 3)\sqrt{3}$ makes the printed
formula for $EU(P_r \odot P_s)$ in case $r = 2, s > 2$ strictly too small. -/
theorem erratum_2_7_case2_counterexample :
    ((SimpleGraph.pathGraph 2).corona (SimpleGraph.pathGraph 4)).eulerSomborIndex ≠
      4 * Real.sqrt 19 + ((4 : ℝ) + 1) * Real.sqrt 3 +
        4 * Real.sqrt (4 + ((4 : ℝ) + 1) ^ 2 + 2 * ((4 : ℝ) + 1)) +
        2 * ((4 : ℝ) - 2) * Real.sqrt (9 + ((4 : ℝ) + 1) ^ 2 + 3 * ((4 : ℝ) + 1)) := by
  rw [eulerSomborIndex_pathGraph_two_corona_pathGraph (by decide)]
  intro h
  push_cast at h
  have hdiff : 6 * ((4 : ℝ) - 3) * Real.sqrt 3 = 0 := by linarith
  have hpos : (0 : ℝ) < 6 * ((4 : ℝ) - 3) * Real.sqrt 3 := by positivity
  linarith

/-- Counterexample at $(r, s) = (3, 2)$ showing that the printed case $r > 2, s = 2$ expression
for $EU(P_r \odot P_s)$ differs strictly from the true value. -/
theorem erratum_2_7_case3_counterexample :
    ((SimpleGraph.pathGraph 3).corona (SimpleGraph.pathGraph 2)).eulerSomborIndex ≠
      4 * Real.sqrt 19 + 2 * Real.sqrt 3 * (3 : ℝ) + 8 * Real.sqrt 2 * (3 : ℝ) +
        32 * Real.sqrt 2 * ((3 : ℝ) - 3) + 24 * ((3 : ℝ) - 2) * Real.sqrt 5 := by
  rw [eulerSomborIndex_pathGraph_corona_pathGraph_two (by decide)]
  intro h
  push_cast at h
  have hlt37 : Real.sqrt 37 < 7 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hlt7 : Real.sqrt 7 < 3 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hgt2 : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hgt5 : (2 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith

/-- Counterexample at $(r, s) = (3, 3)$ showing that the printed coefficient $2(r - 1)$ in the
fifth term of $EU(P_r \odot P_s)$ for $r, s > 2$ should be $2(r - 2)$. -/
theorem erratum_2_7_case4_counterexample :
    ((SimpleGraph.pathGraph 3).corona (SimpleGraph.pathGraph 3)).eulerSomborIndex ≠
      3 * Real.sqrt 3 * (3 : ℝ) * ((3 : ℝ) - 3) +
        Real.sqrt 3 * ((3 : ℝ) - 3) * ((3 : ℝ) + 2) +
        2 * Real.sqrt 19 * (3 : ℝ) +
        4 * Real.sqrt (4 + ((3 : ℝ) + 1) ^ 2 + 2 * ((3 : ℝ) + 1)) +
        2 * ((3 : ℝ) - 1) * Real.sqrt (4 + ((3 : ℝ) + 2) ^ 2 + 2 * ((3 : ℝ) + 2)) +
        2 * ((3 : ℝ) - 2) * Real.sqrt (9 + ((3 : ℝ) + 1) ^ 2 + 3 * ((3 : ℝ) + 1)) +
        ((3 : ℝ) - 2) * ((3 : ℝ) - 2) *
          Real.sqrt (9 + ((3 : ℝ) + 2) ^ 2 + 3 * ((3 : ℝ) + 2)) +
        2 * Real.sqrt
          (((3 : ℝ) + 1) ^ 2 + ((3 : ℝ) + 2) ^ 2 + ((3 : ℝ) + 1) * ((3 : ℝ) + 2)) := by
  rw [eulerSomborIndex_pathGraph_corona_pathGraph_of_three_le (by decide) (by decide)]
  intro h
  push_cast at h
  have hdiff : 2 * Real.sqrt (4 + ((3 : ℝ) + 2) ^ 2 + 2 * ((3 : ℝ) + 2)) = 0 := by linarith
  have hpos : (0 : ℝ) < 2 * Real.sqrt (4 + ((3 : ℝ) + 2) ^ 2 + 2 * ((3 : ℝ) + 2)) := by
    positivity
  linarith

end PathCoronaEuler

/-! ### 3. Elliptic Sombor and Euler Sombor Indices of `C_r \odot C_s` -/

section CycleCorona

/-- Elliptic Sombor index of the corona product $C_r \odot C_s$ for $3 \le r$ and $3 \le s$. -/
theorem ellipticSomborIndex_cycleGraph_corona_cycleGraph {r s : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s) :
    ((SimpleGraph.cycleGraph r).corona (SimpleGraph.cycleGraph s)).ellipticSomborIndex =
      18 * (r : ℝ) * (s : ℝ) * Real.sqrt 2 +
        (r : ℝ) * (s : ℝ) * ((s : ℝ) + 5) * Real.sqrt (3 ^ 2 + ((s : ℝ) + 2) ^ 2) +
        2 * Real.sqrt 2 * (r : ℝ) * ((s : ℝ) + 2) ^ 2 := by
  rw [(isRegularOfDegree_cycleGraph hr).ellipticSomborIndex_corona
      (isRegularOfDegree_cycleGraph hs),
    SimpleGraph.card_edgeFinset_cycleGraph hr, SimpleGraph.card_edgeFinset_cycleGraph hs]
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
    SimpleGraph.ellipticSomborWeight_def,
    show ((2 : ℝ) + (s : ℝ)) ^ 2 + ((1 : ℝ) + 2) ^ 2 = 3 ^ 2 + ((s : ℝ) + 2) ^ 2 by ring]
  ring

/-- Euler Sombor index of the corona product $C_r \odot C_s$ for $3 \le r$ and $3 \le s$. -/
theorem eulerSomborIndex_cycleGraph_corona_cycleGraph {r s : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s) :
    ((SimpleGraph.cycleGraph r).corona (SimpleGraph.cycleGraph s)).eulerSomborIndex =
      3 * Real.sqrt 3 * (r : ℝ) * (s : ℝ) +
        (r : ℝ) * (s : ℝ) * Real.sqrt (3 ^ 2 + ((s : ℝ) + 2) ^ 2 + 3 * ((s : ℝ) + 2)) +
        Real.sqrt 3 * (r : ℝ) * ((s : ℝ) + 2) := by
  rw [(isRegularOfDegree_cycleGraph hr).eulerSomborIndex_corona (isRegularOfDegree_cycleGraph hs),
    SimpleGraph.card_edgeFinset_cycleGraph hr, SimpleGraph.card_edgeFinset_cycleGraph hs]
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
    SimpleGraph.eulerSomborWeight_def,
    show ((2 : ℝ) + (s : ℝ)) ^ 2 + ((1 : ℝ) + 2) ^ 2 + ((2 : ℝ) + (s : ℝ)) * ((1 : ℝ) + 2) =
      3 ^ 2 + ((s : ℝ) + 2) ^ 2 + 3 * ((s : ℝ) + 2) by ring]
  ring

/-- Counterexample at $(r, s) = (3, 3)$ showing that omitting $r s$ on the first term makes the
printed formula for $EU(C_r \odot C_s)$ strictly too small. -/
theorem erratum_2_8_counterexample :
    ((SimpleGraph.cycleGraph 3).corona (SimpleGraph.cycleGraph 3)).eulerSomborIndex ≠
      3 * Real.sqrt 3 +
        (3 : ℝ) * (3 : ℝ) * Real.sqrt (3 ^ 2 + ((3 : ℝ) + 2) ^ 2 + 3 * ((3 : ℝ) + 2)) +
        Real.sqrt 3 * (3 : ℝ) * ((3 : ℝ) + 2) := by
  rw [eulerSomborIndex_cycleGraph_corona_cycleGraph (by decide) (by decide)]
  intro h
  push_cast at h
  have hdiff : 24 * Real.sqrt 3 = 0 := by linarith
  have hpos : (0 : ℝ) < 24 * Real.sqrt 3 := by positivity
  linarith

end CycleCorona

end Papers.arxiv_2406_15861
