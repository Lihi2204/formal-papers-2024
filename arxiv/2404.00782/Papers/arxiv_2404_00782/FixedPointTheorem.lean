module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ovidiu Popescu, Cristina Maria Păcurar,
   "Fixed point theorem for generalized Chatterjea type mappings", arXiv:2404.00782v1,
   https://arxiv.org/abs/2404.00782v1, DOI: https://doi.org/10.1007/s10474-024-01455-6. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00782.Defs

import PaperLib.Topology.FixedPoint.Maia
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Fixed-Point Theorem and Orbit Uniqueness for Generalized Chatterjea Mappings

Main fixed-point theorem, geometric Picard-orbit perimeter contraction, hypothesis-sharpness
witnesses, and uniqueness criterion from non-stationary convergent Picard orbits for generalized
Chatterjea mappings from Section 2 (Theorem 2.1 and Remark 2.2) of Ovidiu Popescu and Cristina
Maria Păcurar, *Fixed point theorem for generalized Chatterjea type mappings*
(`arXiv:2404.00782v1`).

## Main declarations

- `Papers.arxiv_2404_00782.iterate_triple_ne_of_not_isFixedPt`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjeaWith.trianglePerimeter_iterate_succ_le_four_sum`,
  `IsGeneralizedChatterjeaWith.one_sub_mul_trianglePerimeter_iterate_succ_le_add_dist`,
  `IsGeneralizedChatterjeaWith.one_sub_mul_trianglePerimeter_iterate_succ_le`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjeaWith.trianglePerimeter_iterate_succ_le`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjeaWith.trianglePerimeter_iterate_le_pow`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjeaWith.strictAnti_trianglePerimeter_iterate`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjeaWith.cauchySeq_iterate_of_not_isFixedPt`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjeaWith.cauchySeq_iterate`: pairwise distinctness of
  consecutive orbit triples, step contraction with ratio $\frac{\lambda}{1 - \lambda} \in [0, 1)$,
  strict antitonicity of orbit perimeters, and Cauchy convergence of Picard orbits.
- `Papers.arxiv_2404_00782.IsGeneralizedChatterjeaWith.isFixedPt_of_tendsto_iterate`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjeaWith.exists_isFixedPt_tendsto_iterate`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjeaWith.exists_isFixedPt`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjeaWith.eq_or_eq_or_eq_of_isFixedPt`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjeaWith.encard_fixedPoints_le_two`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjeaWith.ncard_fixedPoints_le_two`,
  `Papers.arxiv_2404_00782.exists_isFixedPt_and_encard_le_two_of_isGeneralizedChatterjea`,
  `Papers.arxiv_2404_00782.exists_isFixedPt_and_ncard_le_two_of_isGeneralizedChatterjea`,
  `exists_isFixedPt_and_encard_le_two_of_isGeneralizedChatterjea_minimalPeriod`:
  punctured-subsequence limit fixed-point extraction, fixed-point existence on complete metric
  spaces without period-two points, and the unconditional bound $|\mathrm{Fix}(T)| \le 2$.
- `Papers.arxiv_2404_00782.isGeneralizedChatterjeaWith_threePointPeriodTwoMap`,
  `Papers.arxiv_2404_00782.exists_complete_isGeneralizedChatterjea_fixedPoints_empty`,
  `Papers.arxiv_2404_00782.trianglePerimeter_eq_half_mul_chatterjeaTripleSum_id`,
  `Papers.arxiv_2404_00782.not_isGeneralizedChatterjea_id`,
  `Papers.arxiv_2404_00782.infinite_fixedPoints_id_real`: necessity of excluding periodic points of
  prime period $2$ and sharpness of the critical parameter threshold $\lambda < 1 / 2$.
- `Papers.arxiv_2404_00782.IsGeneralizedChatterjeaWith.eq_of_isFixedPt_of_tendsto_iterate`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjeaWith.existsUnique_fixedPt_of_tendsto_iterate`,
  `Papers.arxiv_2404_00782.existsUnique_fixedPt_of_isGeneralizedChatterjea_tendsto_iterate`,
  `Papers.arxiv_2404_00782.existsUnique_fixedPt_of_isGeneralizedChatterjea_of_tendsto_iterate`,
  `Papers.arxiv_2404_00782.quarterMap`,
  `Papers.arxiv_2404_00782.exists_complete_three_le_card_isGeneralizedChatterjea_unique_tendsto`:
  uniqueness of the fixed point when a Picard orbit converges non-stationarily to a fixed point,
  together with a concrete Euclidean joint-satisfiability witness.

## Source correspondence

- Paper source: `Chatterjea.tex` (`arXiv:2404.00782v1`)
- Section 2, Theorem 2.1 (lines 182–254):
  `Papers.arxiv_2404_00782.iterate_triple_ne_of_not_isFixedPt`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjeaWith.div_one_sub_nonneg`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjeaWith.div_one_sub_lt_one`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjeaWith.trianglePerimeter_iterate_succ_le_four_sum`,
  `IsGeneralizedChatterjeaWith.one_sub_mul_trianglePerimeter_iterate_succ_le_add_dist`,
  `IsGeneralizedChatterjeaWith.one_sub_mul_trianglePerimeter_iterate_succ_le`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjeaWith.trianglePerimeter_iterate_succ_le`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjeaWith.trianglePerimeter_iterate_le_pow`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjeaWith.cauchySeq_iterate_of_not_isFixedPt`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjeaWith.cauchySeq_iterate`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjeaWith.strictAnti_trianglePerimeter_iterate`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjeaWith.injective_iterate_of_not_isFixedPt`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjeaWith.isFixedPt_of_tendsto_iterate`,
  `IsGeneralizedChatterjeaWith.isFixedPt_of_tendsto_iterate_of_minimalPeriod_ne_two`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjeaWith.exists_isFixedPt_tendsto_iterate`,
  `IsGeneralizedChatterjeaWith.exists_isFixedPt_tendsto_iterate_of_minimalPeriod_ne_two`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjeaWith.exists_isFixedPt`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjeaWith.exists_isFixedPt_of_minimalPeriod_ne_two`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjeaWith.eq_or_eq_or_eq_of_isFixedPt`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjeaWith.encard_fixedPoints_le_two`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjeaWith.finite_fixedPoints`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjeaWith.ncard_fixedPoints_le_two`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjea.cauchySeq_iterate_of_not_isFixedPt`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjea.cauchySeq_iterate`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjea.isFixedPt_of_tendsto_iterate`,
  `IsGeneralizedChatterjea.isFixedPt_of_tendsto_iterate_of_minimalPeriod_ne_two`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjea.exists_isFixedPt_tendsto_iterate`,
  `IsGeneralizedChatterjea.exists_isFixedPt_tendsto_iterate_of_minimalPeriod_ne_two`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjea.exists_isFixedPt`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjea.exists_isFixedPt_of_minimalPeriod_ne_two`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjea.eq_or_eq_or_eq_of_isFixedPt`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjea.encard_fixedPoints_le_two`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjea.finite_fixedPoints`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjea.ncard_fixedPoints_le_two`,
  `Papers.arxiv_2404_00782.exists_isFixedPt_and_encard_le_two_of_isGeneralizedChatterjea`,
  `Papers.arxiv_2404_00782.exists_isFixedPt_and_ncard_le_two_of_isGeneralizedChatterjea`,
  `exists_isFixedPt_and_encard_le_two_of_isGeneralizedChatterjea_minimalPeriod`,
  `Papers.arxiv_2404_00782.trianglePerimeter_threePointPeriodTwoMap`,
  `Papers.arxiv_2404_00782.chatterjeaTripleSum_threePointPeriodTwoMap`,
  `Papers.arxiv_2404_00782.isGeneralizedChatterjeaWith_threePointPeriodTwoMap`,
  `Papers.arxiv_2404_00782.isGeneralizedChatterjea_threePointPeriodTwoMap`,
  `Papers.arxiv_2404_00782.exists_complete_isGeneralizedChatterjea_fixedPoints_empty`,
  `Papers.arxiv_2404_00782.chatterjeaTripleSum_id`,
  `Papers.arxiv_2404_00782.trianglePerimeter_eq_half_mul_chatterjeaTripleSum_id`,
  `Papers.arxiv_2404_00782.not_isGeneralizedChatterjeaWith_id`,
  `Papers.arxiv_2404_00782.not_isGeneralizedChatterjea_id`,
  `Papers.arxiv_2404_00782.infinite_fixedPoints_id_real`
- Section 2, Remark 2.2 (lines 256–275):
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjeaWith.eq_of_isFixedPt_of_tendsto_iterate`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjeaWith.existsUnique_fixedPt_of_tendsto_iterate`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjeaWith.fixedPoints_eq_singleton_of_tendsto_iterate`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjea.eq_of_isFixedPt_of_tendsto_iterate`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjea.existsUnique_fixedPt_of_tendsto_iterate`,
  `Papers.arxiv_2404_00782.IsGeneralizedChatterjea.fixedPoints_eq_singleton_of_tendsto_iterate`,
  `Papers.arxiv_2404_00782.existsUnique_fixedPt_of_isGeneralizedChatterjea_tendsto_iterate`,
  `Papers.arxiv_2404_00782.existsUnique_fixedPt_of_isGeneralizedChatterjea_of_tendsto_iterate`,
  `Papers.arxiv_2404_00782.quarterMap`, `Papers.arxiv_2404_00782.quarterMap_def`,
  `Papers.arxiv_2404_00782.quarterMap_apply`, `Papers.arxiv_2404_00782.quarterMap_iterate`,
  `Papers.arxiv_2404_00782.apply_apply_ne_quarterMap`,
  `Papers.arxiv_2404_00782.isChatterjeaContraction_quarterMap`,
  `Papers.arxiv_2404_00782.isGeneralizedChatterjeaWith_quarterMap`,
  `Papers.arxiv_2404_00782.isGeneralizedChatterjea_quarterMap`,
  `Papers.arxiv_2404_00782.isFixedPt_quarterMap_zero`,
  `Papers.arxiv_2404_00782.tendsto_iterate_quarterMap_one`,
  `Papers.arxiv_2404_00782.iterate_quarterMap_one_ne_zero`,
  `Papers.arxiv_2404_00782.existsUnique_fixedPt_quarterMap`,
  `Papers.arxiv_2404_00782.exists_complete_three_le_card_isGeneralizedChatterjea_unique_tendsto`
-/

@[expose] public section

namespace Papers.arxiv_2404_00782

/-! ### Orbit Geometry, Step Contraction, and Fixed-Point Theorem -/

section FixedPointTheorem

open Set Filter Function
open scoped Topology

/-- Along a fixed-point-free Picard orbit $x_n = T^{[n]}(x_0)$ of a self-map satisfying
$Tx \ne x \implies T(Tx) \ne x$, every three consecutive iterates $(x_n, x_{n+1}, x_{n+2})$ are
pairwise distinct. -/
theorem iterate_triple_ne_of_not_isFixedPt {X : Type*} {T : X → X} {x₀ : X}
    (hper : ∀ x : X, T x ≠ x → T (T x) ≠ x) (hfix : ∀ n : ℕ, ¬ IsFixedPt T (T^[n] x₀))
    (n : ℕ) :
    T^[n] x₀ ≠ T^[n + 1] x₀ ∧ T^[n + 1] x₀ ≠ T^[n + 2] x₀ ∧ T^[n] x₀ ≠ T^[n + 2] x₀ :=
  ⟨iterate_ne_iterate_succ_of_not_isFixedPt (hfix n),
    iterate_ne_iterate_succ_of_not_isFixedPt (hfix (n + 1)),
    Ne.symm (by simpa only [iterate_succ_apply'] using hper (T^[n] x₀) (hfix n))⟩

namespace IsGeneralizedChatterjeaWith

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X] {lam : ℝ} {T : X → X}

/-- Nonnegativity of the step contraction ratio $\frac{\lambda}{1 - \lambda}$ for a generalized
Chatterjea contraction. -/
theorem div_one_sub_nonneg (hT : IsGeneralizedChatterjeaWith lam T) :
    0 ≤ lam / (1 - lam) :=
  div_nonneg hT.lambda_nonneg (by linarith [hT.lambda_lt_half])

/-- Strict contractive bound $\frac{\lambda}{1 - \lambda} < 1$ when $\lambda < 1 / 2$. -/
theorem div_one_sub_lt_one (hT : IsGeneralizedChatterjeaWith lam T) :
    lam / (1 - lam) < 1 := by
  have hpos : 0 < 1 - lam := by linarith [hT.lambda_lt_half]
  exact (div_lt_one hpos).mpr (by linarith [hT.lambda_lt_half])

/-- Applying the generalized Chatterjea inequality to three pairwise distinct consecutive iterates
$(x_n, x_{n+1}, x_{n+2})$ bounds $p(x_{n+1}, x_{n+2}, x_{n+3})$ by $\lambda$ times the four
remaining nonzero cross-distances. -/
theorem trianglePerimeter_iterate_succ_le_four_sum (hT : IsGeneralizedChatterjeaWith lam T)
    {x₀ : X} {n : ℕ} (h01 : T^[n] x₀ ≠ T^[n + 1] x₀) (h12 : T^[n + 1] x₀ ≠ T^[n + 2] x₀)
    (h02 : T^[n] x₀ ≠ T^[n + 2] x₀) :
    trianglePerimeter (T^[n + 1] x₀) (T^[n + 2] x₀) (T^[n + 3] x₀) ≤
      lam * (dist (T^[n] x₀) (T^[n + 2] x₀) + dist (T^[n + 1] x₀) (T^[n + 3] x₀) +
        dist (T^[n + 1] x₀) (T^[n + 2] x₀) + dist (T^[n] x₀) (T^[n + 3] x₀)) := by
  have hbd := hT.bound h01 h12 h02
  rw [chatterjeaTripleSum_def, ← iterate_succ_apply' T n x₀, ← iterate_succ_apply' T (n + 1) x₀,
    ← iterate_succ_apply' T (n + 2) x₀, dist_self, dist_self,
    dist_comm (T^[n + 2] x₀) (T^[n + 1] x₀)] at hbd
  linarith

/-- Intermediate orbit inequality $(1 - \lambda)\, p(x_{n+1}, x_{n+2}, x_{n+3}) \le
\lambda \bigl(d(x_n, x_{n+2}) + d(x_n, x_{n+3})\bigr)$ for pairwise distinct consecutive iterates.
-/
theorem one_sub_mul_trianglePerimeter_iterate_succ_le_add_dist
    (hT : IsGeneralizedChatterjeaWith lam T) {x₀ : X} {n : ℕ} (h01 : T^[n] x₀ ≠ T^[n + 1] x₀)
    (h12 : T^[n + 1] x₀ ≠ T^[n + 2] x₀) (h02 : T^[n] x₀ ≠ T^[n + 2] x₀) :
    (1 - lam) * trianglePerimeter (T^[n + 1] x₀) (T^[n + 2] x₀) (T^[n + 3] x₀) ≤
      lam * (dist (T^[n] x₀) (T^[n + 2] x₀) + dist (T^[n] x₀) (T^[n + 3] x₀)) := by
  have h4 := hT.trianglePerimeter_iterate_succ_le_four_sum h01 h12 h02
  have hnn : 0 ≤ lam * dist (T^[n + 2] x₀) (T^[n + 3] x₀) :=
    mul_nonneg hT.lambda_nonneg dist_nonneg
  rw [trianglePerimeter_def] at h4 ⊢
  linarith

/-- Undivided perimeter recurrence $(1 - \lambda)\, p(x_{n+1}, x_{n+2}, x_{n+3}) \le
\lambda \, p(x_n, x_{n+1}, x_{n+2})$ obtained by combining the four-term cross-distance bound with
the four-point triangle inequality $d(x_n, x_{n+3}) \le d(x_n, x_{n+1}) + d(x_{n+1}, x_{n+2}) +
d(x_{n+2}, x_{n+3})$. -/
theorem one_sub_mul_trianglePerimeter_iterate_succ_le (hT : IsGeneralizedChatterjeaWith lam T)
    {x₀ : X} {n : ℕ} (h01 : T^[n] x₀ ≠ T^[n + 1] x₀) (h12 : T^[n + 1] x₀ ≠ T^[n + 2] x₀)
    (h02 : T^[n] x₀ ≠ T^[n + 2] x₀) :
    (1 - lam) * trianglePerimeter (T^[n + 1] x₀) (T^[n + 2] x₀) (T^[n + 3] x₀) ≤
      lam * trianglePerimeter (T^[n] x₀) (T^[n + 1] x₀) (T^[n + 2] x₀) := by
  have h4 := hT.trianglePerimeter_iterate_succ_le_four_sum h01 h12 h02
  have htri : dist (T^[n] x₀) (T^[n + 3] x₀) ≤
      dist (T^[n] x₀) (T^[n + 1] x₀) + dist (T^[n + 1] x₀) (T^[n + 2] x₀) +
        dist (T^[n + 2] x₀) (T^[n + 3] x₀) :=
    dist_triangle4 (T^[n] x₀) (T^[n + 1] x₀) (T^[n + 2] x₀) (T^[n + 3] x₀)
  have hmul : lam * dist (T^[n] x₀) (T^[n + 3] x₀) ≤
      lam * (dist (T^[n] x₀) (T^[n + 1] x₀) + dist (T^[n + 1] x₀) (T^[n + 2] x₀) +
        dist (T^[n + 2] x₀) (T^[n + 3] x₀)) :=
    mul_le_mul_of_nonneg_left htri hT.lambda_nonneg
  rw [trianglePerimeter_def] at h4
  rw [trianglePerimeter_def, trianglePerimeter_def]
  linarith

/-- One-step perimeter contraction $p(x_{n+1}, x_{n+2}, x_{n+3}) \le \frac{\lambda}{1 - \lambda}
p(x_n, x_{n+1}, x_{n+2})$ along pairwise distinct consecutive iterates. -/
theorem trianglePerimeter_iterate_succ_le (hT : IsGeneralizedChatterjeaWith lam T) {x₀ : X} {n : ℕ}
    (h01 : T^[n] x₀ ≠ T^[n + 1] x₀) (h12 : T^[n + 1] x₀ ≠ T^[n + 2] x₀)
    (h02 : T^[n] x₀ ≠ T^[n + 2] x₀) :
    trianglePerimeter (T^[n + 1] x₀) (T^[n + 2] x₀) (T^[n + 3] x₀) ≤
      lam / (1 - lam) * trianglePerimeter (T^[n] x₀) (T^[n + 1] x₀) (T^[n + 2] x₀) := by
  have hpos : 0 < 1 - lam := by linarith [hT.lambda_lt_half]
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos, mul_comm]
  exact hT.one_sub_mul_trianglePerimeter_iterate_succ_le h01 h12 h02

/-- Geometric decay $d_n \le \bigl(\frac{\lambda}{1 - \lambda}\bigr)^n d_0$ of consecutive triangle
perimeters along a fixed-point-free Picard orbit without periodic points of prime period $2$. -/
theorem trianglePerimeter_iterate_le_pow (hT : IsGeneralizedChatterjeaWith lam T) {x₀ : X}
    (hper : ∀ x : X, T x ≠ x → T (T x) ≠ x) (hfix : ∀ k : ℕ, ¬ IsFixedPt T (T^[k] x₀)) (n : ℕ) :
    trianglePerimeter (T^[n] x₀) (T^[n + 1] x₀) (T^[n + 2] x₀) ≤
      (lam / (1 - lam)) ^ n * trianglePerimeter x₀ (T x₀) (T^[2] x₀) := by
  have hstep : ∀ k : ℕ,
      trianglePerimeter (T^[k + 1] x₀) (T^[k + 2] x₀) (T^[k + 3] x₀) ≤
        lam / (1 - lam) * trianglePerimeter (T^[k] x₀) (T^[k + 1] x₀) (T^[k + 2] x₀) := fun k ↦ by
    obtain ⟨h01, h12, h02⟩ := iterate_triple_ne_of_not_isFixedPt hper hfix k
    exact hT.trianglePerimeter_iterate_succ_le h01 h12 h02
  simpa using step_seq_add_le
    (s := fun k ↦ trianglePerimeter (T^[k] x₀) (T^[k + 1] x₀) (T^[k + 2] x₀))
    hT.div_one_sub_nonneg hstep 0 n

/-- Every fixed-point-free Picard orbit of a generalized Chatterjea contraction without periodic
points of prime period $2$ is a Cauchy sequence. -/
theorem cauchySeq_iterate_of_not_isFixedPt (hT : IsGeneralizedChatterjeaWith lam T) {x₀ : X}
    (hper : ∀ x : X, T x ≠ x → T (T x) ≠ x) (hfix : ∀ k : ℕ, ¬ IsFixedPt T (T^[k] x₀)) :
    CauchySeq (fun n ↦ T^[n] x₀) := by
  have hstep : ∀ k : ℕ,
      trianglePerimeter (T^[k + 1] x₀) (T^[k + 2] x₀) (T^[k + 3] x₀) ≤
        lam / (1 - lam) * trianglePerimeter (T^[k] x₀) (T^[k + 1] x₀) (T^[k + 2] x₀) := fun k ↦ by
    obtain ⟨h01, h12, h02⟩ := iterate_triple_ne_of_not_isFixedPt hper hfix k
    exact hT.trianglePerimeter_iterate_succ_le h01 h12 h02
  exact cauchySeq_of_step_decay
    (s := fun k ↦ trianglePerimeter (T^[k] x₀) (T^[k + 1] x₀) (T^[k + 2] x₀))
    hT.div_one_sub_nonneg hT.div_one_sub_lt_one
    (fun k ↦ dist_le_trianglePerimeter_left (T^[k] x₀) (T^[k + 1] x₀) (T^[k + 2] x₀)) hstep

/-- Every Picard orbit of a generalized Chatterjea contraction satisfying
$Tx \ne x \implies T(Tx) \ne x$ is a Cauchy sequence. -/
theorem cauchySeq_iterate (hT : IsGeneralizedChatterjeaWith lam T)
    (hper : ∀ x : X, T x ≠ x → T (T x) ≠ x) (x₀ : X) :
    CauchySeq (fun n ↦ T^[n] x₀) := by
  by_cases hfix : ∃ n : ℕ, IsFixedPt T (T^[n] x₀)
  · obtain ⟨n, hn⟩ := hfix
    have hconst : Tendsto (fun m ↦ T^[m] x₀) atTop (𝓝 (T^[n] x₀)) :=
      tendsto_atTop_of_eventually_const (i₀ := n) fun m hm ↦ by
        rw [show m = (m - n) + n from (Nat.sub_add_cancel hm).symm, iterate_add_apply, hn.iterate]
    exact hconst.cauchySeq
  · push Not at hfix
    exact hT.cauchySeq_iterate_of_not_isFixedPt hper hfix

end PseudoMetric

section Metric

variable {X : Type*} [MetricSpace X] {lam : ℝ} {T : X → X}

/-- Along a fixed-point-free Picard orbit on a metric space without periodic points of prime period
$2$, the sequence of consecutive triangle perimeters $n \mapsto p(x_n, x_{n+1}, x_{n+2})$ is
strictly decreasing. -/
theorem strictAnti_trianglePerimeter_iterate (hT : IsGeneralizedChatterjeaWith lam T) {x₀ : X}
    (hper : ∀ x : X, T x ≠ x → T (T x) ≠ x) (hfix : ∀ k : ℕ, ¬ IsFixedPt T (T^[k] x₀)) :
    StrictAnti (fun n ↦ trianglePerimeter (T^[n] x₀) (T^[n + 1] x₀) (T^[n + 2] x₀)) := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  obtain ⟨h01, h12, h02⟩ := iterate_triple_ne_of_not_isFixedPt hper hfix n
  have hle := hT.trianglePerimeter_iterate_succ_le h01 h12 h02
  have hpos : 0 < trianglePerimeter (T^[n] x₀) (T^[n + 1] x₀) (T^[n + 2] x₀) :=
    trianglePerimeter_pos_of_ne_left h01
  nlinarith [hT.div_one_sub_lt_one]

/-- Along a fixed-point-free Picard orbit on a metric space without periodic points of prime period
$2$, the orbit map $n \mapsto T^{[n]}(x_0)$ is injective. -/
theorem injective_iterate_of_not_isFixedPt (hT : IsGeneralizedChatterjeaWith lam T) {x₀ : X}
    (hper : ∀ x : X, T x ≠ x → T (T x) ≠ x) (hfix : ∀ k : ℕ, ¬ IsFixedPt T (T^[k] x₀)) :
    Injective (fun n ↦ T^[n] x₀) :=
  injective_iterate_of_strictAnti_triple (hT.strictAnti_trianglePerimeter_iterate hper hfix)

/-- Limit fixed-point lemma: if a Picard orbit $T^{[n]}(x_0)$ of a generalized Chatterjea
contraction converges to $p$ and $T$ satisfies $Tx \ne x \implies T(Tx) \ne x$, then $p$ is a fixed
point of $T$. -/
theorem isFixedPt_of_tendsto_iterate (hT : IsGeneralizedChatterjeaWith lam T) {x₀ p : X}
    (hp : Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 p)) (hper : ∀ x : X, T x ≠ x → T (T x) ≠ x) :
    IsFixedPt T p := by
  by_cases hfix : ∃ n : ℕ, IsFixedPt T (T^[n] x₀)
  · obtain ⟨n, hn⟩ := hfix
    have hconst : Tendsto (fun m ↦ T^[m] x₀) atTop (𝓝 (T^[n] x₀)) :=
      tendsto_atTop_of_eventually_const (i₀ := n) fun m hm ↦ by
        rw [show m = (m - n) + n from (Nat.sub_add_cancel hm).symm, iterate_add_apply, hn.iterate]
    exact tendsto_nhds_unique hp hconst ▸ hn
  · push Not at hfix
    have htri := iterate_triple_ne_of_not_isFixedPt hper hfix
    obtain ⟨φ, hφ, hne⟩ := exists_strictMono_ne_ne_of_triple_ne htri p
    have hle : ∀ k : ℕ,
        dist (T^[φ k + 1] x₀) (T^[φ k + 2] x₀) + dist (T^[φ k + 2] x₀) (T p) +
            dist (T p) (T^[φ k + 1] x₀) ≤
          lam * (dist (T^[φ k] x₀) (T^[φ k + 2] x₀) + dist (T^[φ k + 1] x₀) (T p) +
            dist p (T^[φ k + 1] x₀) + dist p (T^[φ k + 2] x₀) +
            dist (T^[φ k] x₀) (T p)) := fun k ↦ by
      have hbd := hT.bound_dist (hne k).1 (hne k).2.1 (hne k).2.2
      simpa only [iterate_succ_apply', dist_self, add_zero] using hbd
    have hlim0 : Tendsto (fun k ↦ T^[φ k] x₀) atTop (𝓝 p) := hp.comp hφ.tendsto_atTop
    have hlim1 : Tendsto (fun k ↦ T^[φ k + 1] x₀) atTop (𝓝 p) :=
      hp.comp ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop)
    have hlim2 : Tendsto (fun k ↦ T^[φ k + 2] x₀) atTop (𝓝 p) :=
      hp.comp ((tendsto_add_atTop_nat 2).comp hφ.tendsto_atTop)
    have hlhs : Tendsto (fun k ↦ dist (T^[φ k + 1] x₀) (T^[φ k + 2] x₀) +
        dist (T^[φ k + 2] x₀) (T p) + dist (T p) (T^[φ k + 1] x₀)) atTop
        (𝓝 (dist p p + dist p (T p) + dist (T p) p)) :=
      ((Filter.Tendsto.dist hlim1 hlim2).add (Filter.Tendsto.dist hlim2 tendsto_const_nhds)).add
        (Filter.Tendsto.dist tendsto_const_nhds hlim1)
    have hrhs : Tendsto (fun k ↦ lam * (dist (T^[φ k] x₀) (T^[φ k + 2] x₀) +
        dist (T^[φ k + 1] x₀) (T p) + dist p (T^[φ k + 1] x₀) + dist p (T^[φ k + 2] x₀) +
        dist (T^[φ k] x₀) (T p))) atTop
        (𝓝 (lam * (dist p p + dist p (T p) + dist p p + dist p p + dist p (T p)))) :=
      (((((Filter.Tendsto.dist hlim0 hlim2).add
        (Filter.Tendsto.dist hlim1 tendsto_const_nhds)).add
        (Filter.Tendsto.dist tendsto_const_nhds hlim1)).add
        (Filter.Tendsto.dist tendsto_const_nhds hlim2)).add
        (Filter.Tendsto.dist hlim0 tendsto_const_nhds)).const_mul lam
    have hlim_le := le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hle)
    rw [dist_self, dist_comm (T p) p] at hlim_le
    have hzero : dist p (T p) ≤ 0 := by
      nlinarith [hT.lambda_lt_half, dist_nonneg (x := p) (y := T p)]
    exact (dist_le_zero.mp hzero).symm

/-- Variant of `isFixedPt_of_tendsto_iterate` phrased via `Function.minimalPeriod T x ≠ 2`. -/
theorem isFixedPt_of_tendsto_iterate_of_minimalPeriod_ne_two
    (hT : IsGeneralizedChatterjeaWith lam T) {x₀ p : X}
    (hp : Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 p))
    (hper : ∀ x : X, minimalPeriod T x ≠ 2) : IsFixedPt T p :=
  hT.isFixedPt_of_tendsto_iterate hp (forall_apply_apply_ne_iff_minimalPeriod_ne_two.mpr hper)

/-- On a complete metric space, every Picard orbit of a generalized Chatterjea contraction
satisfying $Tx \ne x \implies T(Tx) \ne x$ converges to a fixed point of $T$. -/
theorem exists_isFixedPt_tendsto_iterate [CompleteSpace X] (hT : IsGeneralizedChatterjeaWith lam T)
    (hper : ∀ x : X, T x ≠ x → T (T x) ≠ x) (x₀ : X) :
    ∃ p : X, IsFixedPt T p ∧ Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 p) := by
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete (hT.cauchySeq_iterate hper x₀)
  exact ⟨p, hT.isFixedPt_of_tendsto_iterate hp hper, hp⟩

/-- Variant of `exists_isFixedPt_tendsto_iterate` phrased via `Function.minimalPeriod T x ≠ 2`. -/
theorem exists_isFixedPt_tendsto_iterate_of_minimalPeriod_ne_two [CompleteSpace X]
    (hT : IsGeneralizedChatterjeaWith lam T) (hper : ∀ x : X, minimalPeriod T x ≠ 2) (x₀ : X) :
    ∃ p : X, IsFixedPt T p ∧ Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 p) :=
  hT.exists_isFixedPt_tendsto_iterate (forall_apply_apply_ne_iff_minimalPeriod_ne_two.mpr hper) x₀

/-- On a nonempty complete metric space, every generalized Chatterjea contraction satisfying
$Tx \ne x \implies T(Tx) \ne x$ admits a fixed point. -/
theorem exists_isFixedPt [CompleteSpace X] [Nonempty X] (hT : IsGeneralizedChatterjeaWith lam T)
    (hper : ∀ x : X, T x ≠ x → T (T x) ≠ x) : ∃ p : X, IsFixedPt T p :=
  let ⟨x₀⟩ := ‹Nonempty X›
  let ⟨p, hp, _⟩ := hT.exists_isFixedPt_tendsto_iterate hper x₀
  ⟨p, hp⟩

/-- Variant of `exists_isFixedPt` phrased via `Function.minimalPeriod T x ≠ 2`. -/
theorem exists_isFixedPt_of_minimalPeriod_ne_two [CompleteSpace X] [Nonempty X]
    (hT : IsGeneralizedChatterjeaWith lam T) (hper : ∀ x : X, minimalPeriod T x ≠ 2) :
    ∃ p : X, IsFixedPt T p :=
  hT.exists_isFixedPt (forall_apply_apply_ne_iff_minimalPeriod_ne_two.mpr hper)

/-- Among any three fixed points of a generalized Chatterjea contraction on a metric space, at
least two coincide. -/
theorem eq_or_eq_or_eq_of_isFixedPt (hT : IsGeneralizedChatterjeaWith lam T) {x y z : X}
    (hx : IsFixedPt T x) (hy : IsFixedPt T y) (hz : IsFixedPt T z) :
    x = y ∨ y = z ∨ x = z := by
  by_contra h
  push Not at h
  obtain ⟨hxy, hyz, hxz⟩ := h
  have hle := hT.bound hxy hyz hxz
  rw [hx.eq, hy.eq, hz.eq, chatterjeaTripleSum_of_isFixedPt_triple hx hy hz] at hle
  nlinarith [hT.lambda_lt_half, trianglePerimeter_pos_of_ne_left (z := z) hxy]

/-- Unconditional fixed-point cardinality bound `(fixedPoints T).encard ≤ 2` for a generalized
Chatterjea contraction on any metric space. -/
theorem encard_fixedPoints_le_two (hT : IsGeneralizedChatterjeaWith lam T) :
    (fixedPoints T).encard ≤ 2 :=
  encard_le_two_of_forall_eq_or_eq_or_eq fun _ _ _ hx hy hz ↦
    hT.eq_or_eq_or_eq_of_isFixedPt hx hy hz

/-- The fixed-point set of a generalized Chatterjea contraction on any metric space is finite. -/
theorem finite_fixedPoints (hT : IsGeneralizedChatterjeaWith lam T) :
    (fixedPoints T).Finite :=
  Set.finite_of_encard_le_coe hT.encard_fixedPoints_le_two

/-- Unconditional natural-number fixed-point cardinality bound `(fixedPoints T).ncard ≤ 2` for a
generalized Chatterjea contraction on any metric space. -/
theorem ncard_fixedPoints_le_two (hT : IsGeneralizedChatterjeaWith lam T) :
    (fixedPoints T).ncard ≤ 2 := by
  rw [Set.ncard_def]
  exact ENat.toNat_le_of_le_natCast hT.encard_fixedPoints_le_two

end Metric

end IsGeneralizedChatterjeaWith

namespace IsGeneralizedChatterjea

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X] {T : X → X}

/-- Every fixed-point-free Picard orbit of a generalized Chatterjea contraction without periodic
points of prime period $2$ is a Cauchy sequence. -/
theorem cauchySeq_iterate_of_not_isFixedPt (hT : IsGeneralizedChatterjea T) {x₀ : X}
    (hper : ∀ x : X, T x ≠ x → T (T x) ≠ x) (hfix : ∀ k : ℕ, ¬ IsFixedPt T (T^[k] x₀)) :
    CauchySeq (fun n ↦ T^[n] x₀) :=
  let ⟨_, hlam⟩ := hT
  hlam.cauchySeq_iterate_of_not_isFixedPt hper hfix

/-- Every Picard orbit of a generalized Chatterjea contraction satisfying
$Tx \ne x \implies T(Tx) \ne x$ is a Cauchy sequence. -/
theorem cauchySeq_iterate (hT : IsGeneralizedChatterjea T)
    (hper : ∀ x : X, T x ≠ x → T (T x) ≠ x) (x₀ : X) :
    CauchySeq (fun n ↦ T^[n] x₀) :=
  let ⟨_, hlam⟩ := hT
  hlam.cauchySeq_iterate hper x₀

end PseudoMetric

section Metric

variable {X : Type*} [MetricSpace X] {T : X → X}

/-- If a Picard orbit of a generalized Chatterjea contraction converges to $p$ and
$Tx \ne x \implies T(Tx) \ne x$, then $p$ is a fixed point of $T$. -/
theorem isFixedPt_of_tendsto_iterate (hT : IsGeneralizedChatterjea T) {x₀ p : X}
    (hp : Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 p)) (hper : ∀ x : X, T x ≠ x → T (T x) ≠ x) :
    IsFixedPt T p :=
  let ⟨_, hlam⟩ := hT
  hlam.isFixedPt_of_tendsto_iterate hp hper

/-- Variant of `isFixedPt_of_tendsto_iterate` via `Function.minimalPeriod T x ≠ 2`. -/
theorem isFixedPt_of_tendsto_iterate_of_minimalPeriod_ne_two (hT : IsGeneralizedChatterjea T)
    {x₀ p : X} (hp : Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 p))
    (hper : ∀ x : X, minimalPeriod T x ≠ 2) : IsFixedPt T p :=
  let ⟨_, hlam⟩ := hT
  hlam.isFixedPt_of_tendsto_iterate_of_minimalPeriod_ne_two hp hper

/-- On a complete metric space, every Picard orbit of a generalized Chatterjea contraction
satisfying $Tx \ne x \implies T(Tx) \ne x$ converges to a fixed point of $T$. -/
theorem exists_isFixedPt_tendsto_iterate [CompleteSpace X] (hT : IsGeneralizedChatterjea T)
    (hper : ∀ x : X, T x ≠ x → T (T x) ≠ x) (x₀ : X) :
    ∃ p : X, IsFixedPt T p ∧ Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 p) :=
  let ⟨_, hlam⟩ := hT
  hlam.exists_isFixedPt_tendsto_iterate hper x₀

/-- Variant of `exists_isFixedPt_tendsto_iterate` via `Function.minimalPeriod T x ≠ 2`. -/
theorem exists_isFixedPt_tendsto_iterate_of_minimalPeriod_ne_two [CompleteSpace X]
    (hT : IsGeneralizedChatterjea T) (hper : ∀ x : X, minimalPeriod T x ≠ 2) (x₀ : X) :
    ∃ p : X, IsFixedPt T p ∧ Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 p) :=
  let ⟨_, hlam⟩ := hT
  hlam.exists_isFixedPt_tendsto_iterate_of_minimalPeriod_ne_two hper x₀

/-- Every generalized Chatterjea contraction on a nonempty complete metric space satisfying
$Tx \ne x \implies T(Tx) \ne x$ admits a fixed point. -/
theorem exists_isFixedPt [CompleteSpace X] [Nonempty X] (hT : IsGeneralizedChatterjea T)
    (hper : ∀ x : X, T x ≠ x → T (T x) ≠ x) : ∃ p : X, IsFixedPt T p :=
  let ⟨_, hlam⟩ := hT
  hlam.exists_isFixedPt hper

/-- Variant of `exists_isFixedPt` via `Function.minimalPeriod T x ≠ 2`. -/
theorem exists_isFixedPt_of_minimalPeriod_ne_two [CompleteSpace X] [Nonempty X]
    (hT : IsGeneralizedChatterjea T) (hper : ∀ x : X, minimalPeriod T x ≠ 2) :
    ∃ p : X, IsFixedPt T p :=
  let ⟨_, hlam⟩ := hT
  hlam.exists_isFixedPt_of_minimalPeriod_ne_two hper

/-- Among any three fixed points of a generalized Chatterjea contraction on a metric space, at
least two coincide. -/
theorem eq_or_eq_or_eq_of_isFixedPt (hT : IsGeneralizedChatterjea T) {x y z : X}
    (hx : IsFixedPt T x) (hy : IsFixedPt T y) (hz : IsFixedPt T z) :
    x = y ∨ y = z ∨ x = z :=
  let ⟨_, hlam⟩ := hT
  hlam.eq_or_eq_or_eq_of_isFixedPt hx hy hz

/-- Unconditional fixed-point cardinality bound `(fixedPoints T).encard ≤ 2`. -/
theorem encard_fixedPoints_le_two (hT : IsGeneralizedChatterjea T) :
    (fixedPoints T).encard ≤ 2 :=
  let ⟨_, hlam⟩ := hT
  hlam.encard_fixedPoints_le_two

/-- The fixed-point set of a generalized Chatterjea contraction on any metric space is finite. -/
theorem finite_fixedPoints (hT : IsGeneralizedChatterjea T) :
    (fixedPoints T).Finite :=
  let ⟨_, hlam⟩ := hT
  hlam.finite_fixedPoints

/-- Unconditional natural-number fixed-point cardinality bound `(fixedPoints T).ncard ≤ 2`. -/
theorem ncard_fixedPoints_le_two (hT : IsGeneralizedChatterjea T) :
    (fixedPoints T).ncard ≤ 2 :=
  let ⟨_, hlam⟩ := hT
  hlam.ncard_fixedPoints_le_two

end Metric

end IsGeneralizedChatterjea

/-- Fixed-point theorem for generalized Chatterjea mappings: on a complete metric space with
$|X| \ge 3$, if $T : X \to X$ satisfies $T(Tx) \ne x$ for all $x \in X$ with $Tx \ne x$ and $T$ is
a generalized Chatterjea mapping, then $T$ admits a fixed point and the number of fixed points is
at most two (`encard ≤ 2`). -/
theorem exists_isFixedPt_and_encard_le_two_of_isGeneralizedChatterjea {X : Type*}
    [MetricSpace X] [CompleteSpace X] (hcard : 3 ≤ ENat.card X) {T : X → X}
    (hper : ∀ x : X, T x ≠ x → T (T x) ≠ x) (hT : IsGeneralizedChatterjea T) :
    (∃ p : X, IsFixedPt T p) ∧ (fixedPoints T).encard ≤ 2 := by
  have hne : Nonempty X := nonempty_of_three_le_enatCard hcard
  exact ⟨hT.exists_isFixedPt hper, hT.encard_fixedPoints_le_two⟩

/-- Natural-number cardinality variant (`Finite` and `ncard ≤ 2`) of
`Metric.exists_isFixedPt_and_encard_le_two_of_isGeneralizedChatterjea`. -/
theorem exists_isFixedPt_and_ncard_le_two_of_isGeneralizedChatterjea {X : Type*}
    [MetricSpace X] [CompleteSpace X] (hcard : 3 ≤ ENat.card X) {T : X → X}
    (hper : ∀ x : X, T x ≠ x → T (T x) ≠ x) (hT : IsGeneralizedChatterjea T) :
    (∃ p : X, IsFixedPt T p) ∧ (fixedPoints T).Finite ∧ (fixedPoints T).ncard ≤ 2 := by
  have hne : Nonempty X := nonempty_of_three_le_enatCard hcard
  exact ⟨hT.exists_isFixedPt hper, hT.finite_fixedPoints, hT.ncard_fixedPoints_le_two⟩

/-- Minimal-period variant of
`Metric.exists_isFixedPt_and_encard_le_two_of_isGeneralizedChatterjea`. -/
theorem exists_isFixedPt_and_encard_le_two_of_isGeneralizedChatterjea_minimalPeriod {X : Type*}
    [MetricSpace X] [CompleteSpace X] (hcard : 3 ≤ ENat.card X) {T : X → X}
    (hper : ∀ x : X, minimalPeriod T x ≠ 2) (hT : IsGeneralizedChatterjea T) :
    (∃ p : X, IsFixedPt T p) ∧ (fixedPoints T).encard ≤ 2 :=
  exists_isFixedPt_and_encard_le_two_of_isGeneralizedChatterjea hcard
    (forall_apply_apply_ne_iff_minimalPeriod_ne_two.mpr hper) hT

end FixedPointTheorem

/-! ### Hypothesis-Sharpness Witnesses -/

section SharpnessWitnesses

open Set Function

/-- On any three pairwise distinct points of `ThreePointReal = {0, 1, 10}`, the image triangle
perimeter under `threePointPeriodTwoMap` ($0 \mapsto 1$, $1 \mapsto 0$, $10 \mapsto 0$) equals $2$.
-/
theorem trianglePerimeter_threePointPeriodTwoMap {x y z : ThreePointReal}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    trianglePerimeter (threePointPeriodTwoMap x) (threePointPeriodTwoMap y)
      (threePointPeriodTwoMap z) = 2 := by
  have hbase :
      trianglePerimeter (threePointPeriodTwoMap zeroThreePoint)
        (threePointPeriodTwoMap oneThreePoint) (threePointPeriodTwoMap tenThreePoint) = 2 := by
    rw [trianglePerimeter_def, threePointPeriodTwoMap_zero, threePointPeriodTwoMap_one,
      threePointPeriodTwoMap_ten]
    simp only [Subtype.dist_eq, coe_zeroThreePoint, coe_oneThreePoint, Real.dist_eq]
    norm_num
  rcases threePointReal_eq_or_eq_or_eq x with rfl | rfl | rfl <;>
    rcases threePointReal_eq_or_eq_or_eq y with rfl | rfl | rfl <;>
    rcases threePointReal_eq_or_eq_or_eq z with rfl | rfl | rfl
  all_goals
    first
    | exact absurd rfl hxy | exact absurd rfl hyz | exact absurd rfl hxz | exact hbase
    | (rw [trianglePerimeter_comm_right]; exact hbase)
    | (rw [trianglePerimeter_comm_left]; exact hbase)
    | (rw [trianglePerimeter_rotate]; exact hbase)
    | (rw [← trianglePerimeter_rotate]; exact hbase)
    | (rw [trianglePerimeter_comm_outer]; exact hbase)

/-- On any three pairwise distinct points of `ThreePointReal = {0, 1, 10}`, the six-term
cross-distance sum `Metric.chatterjeaTripleSum` for `threePointPeriodTwoMap` equals $20$. -/
theorem chatterjeaTripleSum_threePointPeriodTwoMap {x y z : ThreePointReal}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    chatterjeaTripleSum threePointPeriodTwoMap x y z = 20 := by
  have hbase :
      chatterjeaTripleSum threePointPeriodTwoMap zeroThreePoint oneThreePoint tenThreePoint =
        20 := by
    rw [chatterjeaTripleSum_def, threePointPeriodTwoMap_zero, threePointPeriodTwoMap_one,
      threePointPeriodTwoMap_ten]
    simp only [Subtype.dist_eq, coe_zeroThreePoint, coe_oneThreePoint, coe_tenThreePoint,
      Real.dist_eq]
    norm_num
  rcases threePointReal_eq_or_eq_or_eq x with rfl | rfl | rfl <;>
    rcases threePointReal_eq_or_eq_or_eq y with rfl | rfl | rfl <;>
    rcases threePointReal_eq_or_eq_or_eq z with rfl | rfl | rfl
  all_goals
    first
    | exact absurd rfl hxy | exact absurd rfl hyz | exact absurd rfl hxz | exact hbase
    | (rw [chatterjeaTripleSum_comm_right]; exact hbase)
    | (rw [chatterjeaTripleSum_comm_left]; exact hbase)
    | (rw [chatterjeaTripleSum_rotate]; exact hbase)
    | (rw [← chatterjeaTripleSum_rotate]; exact hbase)
    | (rw [chatterjeaTripleSum_comm_outer]; exact hbase)

/-- `threePointPeriodTwoMap` is a generalized Chatterjea contraction with parameter
$\lambda = 1 / 10 \in [0, 1/2)$ ($M = 2$, $N = 20$). -/
theorem isGeneralizedChatterjeaWith_threePointPeriodTwoMap :
    IsGeneralizedChatterjeaWith (1 / 10) threePointPeriodTwoMap := by
  rw [isGeneralizedChatterjeaWith_iff]
  refine ⟨by norm_num, by norm_num, fun x y z hxy hyz hxz ↦ ?_⟩
  rw [trianglePerimeter_threePointPeriodTwoMap hxy hyz hxz,
    chatterjeaTripleSum_threePointPeriodTwoMap hxy hyz hxz]
  norm_num

/-- `threePointPeriodTwoMap` satisfies `Metric.IsGeneralizedChatterjea`. -/
theorem isGeneralizedChatterjea_threePointPeriodTwoMap :
    IsGeneralizedChatterjea threePointPeriodTwoMap :=
  isGeneralizedChatterjeaWith_threePointPeriodTwoMap.isGeneralizedChatterjea

/-- Sharpness of prime-period-$2$ exclusion: there exists a complete metric space $X$ with
$|X| = 3$ and a generalized Chatterjea contraction $T : X \to X$ possessing a point of minimal
period $2$ whose fixed-point set is empty. -/
theorem exists_complete_isGeneralizedChatterjea_fixedPoints_empty :
    ∃ (X : Type) (m : MetricSpace X) (T : X → X),
      ENat.card X = 3 ∧ @CompleteSpace X m.toUniformSpace ∧
        @IsGeneralizedChatterjea X m.toPseudoMetricSpace T ∧
        (∃ x : X, minimalPeriod T x = 2) ∧
        fixedPoints T = ∅ :=
  ⟨ThreePointReal, inferInstance, threePointPeriodTwoMap, enatCard_threePointReal, inferInstance,
    isGeneralizedChatterjea_threePointPeriodTwoMap,
    ⟨zeroThreePoint, minimalPeriod_threePointPeriodTwoMap_zero⟩,
    fixedPoints_threePointPeriodTwoMap_eq_empty⟩

/-- For the identity map on any pseudometric space, `Metric.chatterjeaTripleSum` equals twice the
triangle perimeter. -/
theorem chatterjeaTripleSum_id {X : Type*} [PseudoMetricSpace X] (x y z : X) :
    chatterjeaTripleSum (id : X → X) x y z = 2 * trianglePerimeter x y z :=
  chatterjeaTripleSum_of_isFixedPt_triple rfl rfl rfl

/-- The identity map attains equality $p(x, y, z) = \frac{1}{2} N_{\mathrm{id}}(x, y, z)$ at the
critical parameter $\lambda = 1 / 2$. -/
theorem trianglePerimeter_eq_half_mul_chatterjeaTripleSum_id {X : Type*} [PseudoMetricSpace X]
    (x y z : X) :
    trianglePerimeter x y z = (1 / 2 : ℝ) * chatterjeaTripleSum (id : X → X) x y z := by
  rw [chatterjeaTripleSum_id]
  ring

/-- On $\mathbb{R}$, the identity map fails `Metric.IsGeneralizedChatterjeaWith lam` for every
$\lambda \in \mathbb{R}$. -/
theorem not_isGeneralizedChatterjeaWith_id (lam : ℝ) :
    ¬ IsGeneralizedChatterjeaWith lam (id : ℝ → ℝ) := by
  intro h
  have hbd := h.bound (x := (0 : ℝ)) (y := 1) (z := 2) (by norm_num) (by norm_num) (by norm_num)
  rw [chatterjeaTripleSum_id] at hbd
  dsimp only [id_eq] at hbd
  have hpos : 0 < trianglePerimeter (0 : ℝ) 1 2 :=
    trianglePerimeter_pos_of_ne_left (by norm_num : (0 : ℝ) ≠ 1)
  nlinarith [h.lambda_lt_half]

/-- On $\mathbb{R}$, the identity map is not a generalized Chatterjea contraction. -/
theorem not_isGeneralizedChatterjea_id : ¬ IsGeneralizedChatterjea (id : ℝ → ℝ) :=
  fun ⟨lam, hlam⟩ ↦ not_isGeneralizedChatterjeaWith_id lam hlam

/-- The identity map on $\mathbb{R}$ has infinitely many fixed points, witnessing sharpness of the
strict inequality $\lambda < 1 / 2$ for the bound $|\mathrm{Fix}(T)| \le 2$. -/
theorem infinite_fixedPoints_id_real : (fixedPoints (id : ℝ → ℝ)).Infinite := by
  have heq : fixedPoints (id : ℝ → ℝ) = Set.univ := Set.eq_univ_of_forall fun _ ↦ rfl
  rw [heq]
  have hinf : Infinite ℝ := Infinite.of_injective (Nat.cast : ℕ → ℝ) Nat.cast_injective
  exact Set.infinite_univ

end SharpnessWitnesses

/-! ### Uniqueness from a Non-Stationary Convergent Picard Orbit -/

section NonStationaryOrbitUniqueness

open Set Filter Function
open scoped Topology

namespace IsGeneralizedChatterjeaWith

variable {X : Type*} [MetricSpace X] {lam : ℝ} {T : X → X}

/-- If a generalized Chatterjea contraction has a fixed point $x^*$ that is the limit of a Picard
orbit $T^{[n]}(x_0)$ satisfying $T^{[n]}(x_0) \ne x^*$ for all $n \ge 1$, then every fixed point of
$T$ equals $x^*$. -/
theorem eq_of_isFixedPt_of_tendsto_iterate (hT : IsGeneralizedChatterjeaWith lam T)
    {x₀ xStar y : X} (hxStar : IsFixedPt T xStar)
    (htend : Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 xStar))
    (hne : ∀ n : ℕ, 1 ≤ n → T^[n] x₀ ≠ xStar) (hy : IsFixedPt T y) :
    y = xStar := by
  by_contra hyx
  have hpos : 0 < dist xStar y := dist_pos.mpr (Ne.symm hyx)
  have hdist_tend : Tendsto (fun n ↦ dist (T^[n] x₀) xStar) atTop (𝓝 (dist xStar xStar)) :=
    Filter.Tendsto.dist htend tendsto_const_nhds
  rw [dist_self] at hdist_tend
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hdist_tend).2 (dist xStar y) hpos)
  let M : ℕ := max N 1
  have hle : ∀ k : ℕ,
      dist (T^[k + M + 1] x₀) xStar + dist xStar y + dist y (T^[k + M + 1] x₀) ≤
        lam * (dist (T^[k + M] x₀) xStar + dist xStar (T^[k + M + 1] x₀) + dist xStar y +
          dist y (T^[k + M + 1] x₀) + dist y xStar + dist (T^[k + M] x₀) y) := fun k ↦ by
    have hk1 : 1 ≤ k + M := le_trans (le_max_right N 1) (Nat.le_add_left M k)
    have hkN : N ≤ k + M := le_trans (le_max_left N 1) (Nat.le_add_left M k)
    have hnx : T^[k + M] x₀ ≠ xStar := hne (k + M) hk1
    have hny : T^[k + M] x₀ ≠ y := by
      intro heq
      have hlt := hN (k + M) hkN
      rw [heq, dist_comm y xStar] at hlt
      exact lt_irrefl _ hlt
    have hbd := hT.bound_dist hnx (Ne.symm hyx) hny
    simpa only [iterate_succ_apply', hxStar.eq, hy.eq] using hbd
  have hlim0 : Tendsto (fun k ↦ T^[k + M] x₀) atTop (𝓝 xStar) :=
    (tendsto_add_atTop_iff_nat M).mpr htend
  have hlim1 : Tendsto (fun k ↦ T^[k + M + 1] x₀) atTop (𝓝 xStar) :=
    (tendsto_add_atTop_iff_nat (M + 1)).mpr htend
  have hlhs : Tendsto (fun k ↦ dist (T^[k + M + 1] x₀) xStar + dist xStar y +
      dist y (T^[k + M + 1] x₀)) atTop
      (𝓝 (dist xStar xStar + dist xStar y + dist y xStar)) :=
    ((Filter.Tendsto.dist hlim1 tendsto_const_nhds).add tendsto_const_nhds).add
      (Filter.Tendsto.dist tendsto_const_nhds hlim1)
  have hrhs : Tendsto (fun k ↦ lam * (dist (T^[k + M] x₀) xStar +
      dist xStar (T^[k + M + 1] x₀) + dist xStar y + dist y (T^[k + M + 1] x₀) + dist y xStar +
      dist (T^[k + M] x₀) y)) atTop
      (𝓝 (lam * (dist xStar xStar + dist xStar xStar + dist xStar y + dist y xStar + dist y xStar +
        dist xStar y))) :=
    ((((((Filter.Tendsto.dist hlim0 tendsto_const_nhds).add
      (Filter.Tendsto.dist tendsto_const_nhds hlim1)).add tendsto_const_nhds).add
      (Filter.Tendsto.dist tendsto_const_nhds hlim1)).add tendsto_const_nhds).add
      (Filter.Tendsto.dist hlim0 tendsto_const_nhds)).const_mul lam
  have hlim_le := le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hle)
  rw [dist_self, dist_comm y xStar] at hlim_le
  nlinarith [hT.lambda_lt_half]

/-- Unique fixed-point conclusion when a Picard orbit of a generalized Chatterjea contraction
converges non-stationarily ($T^{[n]}(x_0) \ne x^*$ for all $n \ge 1$) to a fixed point $x^*$. -/
theorem existsUnique_fixedPt_of_tendsto_iterate (hT : IsGeneralizedChatterjeaWith lam T)
    {x₀ xStar : X} (hxStar : IsFixedPt T xStar)
    (htend : Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 xStar))
    (hne : ∀ n : ℕ, 1 ≤ n → T^[n] x₀ ≠ xStar) :
    ∃! p : X, IsFixedPt T p :=
  ⟨xStar, hxStar, fun _ hy ↦ hT.eq_of_isFixedPt_of_tendsto_iterate hxStar htend hne hy⟩

/-- Singleton fixed-point set characterization `fixedPoints T = {xStar}` from a non-stationary
convergent Picard orbit. -/
theorem fixedPoints_eq_singleton_of_tendsto_iterate (hT : IsGeneralizedChatterjeaWith lam T)
    {x₀ xStar : X} (hxStar : IsFixedPt T xStar)
    (htend : Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 xStar))
    (hne : ∀ n : ℕ, 1 ≤ n → T^[n] x₀ ≠ xStar) :
    fixedPoints T = {xStar} := by
  ext y
  exact ⟨fun hy ↦ hT.eq_of_isFixedPt_of_tendsto_iterate hxStar htend hne hy,
    fun hy ↦ hy.symm ▸ hxStar⟩

end IsGeneralizedChatterjeaWith

namespace IsGeneralizedChatterjea

variable {X : Type*} [MetricSpace X] {T : X → X}

/-- Parameter-free uniqueness of the fixed point $x^*$ when $T^{[n]}(x_0) \to x^*$ with
$T^{[n]}(x_0) \ne x^*$ for all $n \ge 1$. -/
theorem eq_of_isFixedPt_of_tendsto_iterate (hT : IsGeneralizedChatterjea T) {x₀ xStar y : X}
    (hxStar : IsFixedPt T xStar) (htend : Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 xStar))
    (hne : ∀ n : ℕ, 1 ≤ n → T^[n] x₀ ≠ xStar) (hy : IsFixedPt T y) :
    y = xStar :=
  let ⟨_, hlam⟩ := hT
  hlam.eq_of_isFixedPt_of_tendsto_iterate hxStar htend hne hy

/-- Parameter-free `∃! p, IsFixedPt T p` from a non-stationary convergent Picard orbit to a fixed
point. -/
theorem existsUnique_fixedPt_of_tendsto_iterate (hT : IsGeneralizedChatterjea T) {x₀ xStar : X}
    (hxStar : IsFixedPt T xStar) (htend : Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 xStar))
    (hne : ∀ n : ℕ, 1 ≤ n → T^[n] x₀ ≠ xStar) :
    ∃! p : X, IsFixedPt T p :=
  let ⟨_, hlam⟩ := hT
  hlam.existsUnique_fixedPt_of_tendsto_iterate hxStar htend hne

/-- Parameter-free singleton fixed-point set characterization `fixedPoints T = {xStar}` from a
non-stationary convergent Picard orbit. -/
theorem fixedPoints_eq_singleton_of_tendsto_iterate (hT : IsGeneralizedChatterjea T)
    {x₀ xStar : X} (hxStar : IsFixedPt T xStar)
    (htend : Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 xStar))
    (hne : ∀ n : ℕ, 1 ≤ n → T^[n] x₀ ≠ xStar) :
    fixedPoints T = {xStar} :=
  let ⟨_, hlam⟩ := hT
  hlam.fixedPoints_eq_singleton_of_tendsto_iterate hxStar htend hne

end IsGeneralizedChatterjea

/-- Uniqueness criterion for generalized Chatterjea mappings on any metric space: if $x^*$ is a
fixed point of $T$ and $T^{[n]}(x_0) \to x^*$ with $T^{[n]}(x_0) \ne x^*$ for all $n \ge 1$, then
$x^*$ is the unique fixed point of $T$. -/
theorem existsUnique_fixedPt_of_isGeneralizedChatterjea_tendsto_iterate {X : Type*}
    [MetricSpace X] {T : X → X} (hT : IsGeneralizedChatterjea T) {x₀ xStar : X}
    (hxStar : IsFixedPt T xStar) (htend : Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 xStar))
    (hne : ∀ n : ℕ, 1 ≤ n → T^[n] x₀ ≠ xStar) :
    ∃! p : X, IsFixedPt T p :=
  hT.existsUnique_fixedPt_of_tendsto_iterate hxStar htend hne

/-- Uniqueness criterion deducing that the limit $x^*$ of $T^{[n]}(x_0)$ is a fixed point from
prime-period-$2$ exclusion: if $T$ satisfies $Tx \ne x \implies T(Tx) \ne x$, is a generalized
Chatterjea mapping, and $T^{[n]}(x_0) \to x^*$ with $T^{[n]}(x_0) \ne x^*$ for all $n \ge 1$, then
$x^*$ is the unique fixed point of $T$. -/
theorem existsUnique_fixedPt_of_isGeneralizedChatterjea_of_tendsto_iterate {X : Type*}
    [MetricSpace X] {T : X → X} (hper : ∀ x : X, T x ≠ x → T (T x) ≠ x)
    (hT : IsGeneralizedChatterjea T) {x₀ xStar : X}
    (htend : Tendsto (fun n ↦ T^[n] x₀) atTop (𝓝 xStar))
    (hne : ∀ n : ℕ, 1 ≤ n → T^[n] x₀ ≠ xStar) :
    ∃! p : X, IsFixedPt T p :=
  hT.existsUnique_fixedPt_of_tendsto_iterate (hT.isFixedPt_of_tendsto_iterate htend hper) htend hne

/-- Linear contraction $T(x) = x / 4$ on $\mathbb{R}$, used as an intended-domain witness for
non-stationary Picard orbit convergence to a unique fixed point. -/
noncomputable def quarterMap (x : ℝ) : ℝ :=
  x / 4

/-- Explicit unfolding formula for `Metric.quarterMap`. -/
lemma quarterMap_def : quarterMap = fun x : ℝ ↦ x / 4 :=
  rfl

/-- Evaluation formula for `Metric.quarterMap x`. -/
@[simp, grind =]
lemma quarterMap_apply (x : ℝ) : quarterMap x = x / 4 :=
  rfl

/-- Closed-form $n$-th iterate formula `quarterMap^[n] x = (1 / 4) ^ n * x`. -/
theorem quarterMap_iterate (n : ℕ) (x : ℝ) : quarterMap^[n] x = (1 / 4 : ℝ) ^ n * x := by
  induction n generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply, quarterMap_apply, ih]
    ring

/-- `Metric.quarterMap` has no periodic points of prime period $2$. -/
theorem apply_apply_ne_quarterMap (x : ℝ) (hx : quarterMap x ≠ x) :
    quarterMap (quarterMap x) ≠ x := by
  simp only [quarterMap_apply] at hx ⊢
  intro heq
  apply hx
  linarith

/-- `Metric.quarterMap` is a classical Chatterjea contraction with parameter $\lambda = 1 / 5$. -/
theorem isChatterjeaContraction_quarterMap : IsChatterjeaContraction (1 / 5) quarterMap := by
  rw [isChatterjeaContraction_iff]
  refine ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩
  simp only [Real.dist_eq, quarterMap_apply]
  have hid : (x - y / 4) - (y - x / 4) = 5 * (x / 4 - y / 4) := by ring
  have htri : |(x - y / 4) - (y - x / 4)| ≤ |x - y / 4| + |y - x / 4| :=
    abs_sub (x - y / 4) (y - x / 4)
  rw [hid, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)] at htri
  linarith

/-- `Metric.quarterMap` is a generalized Chatterjea contraction with parameter $\lambda = 1 / 5$. -/
theorem isGeneralizedChatterjeaWith_quarterMap :
    IsGeneralizedChatterjeaWith (1 / 5) quarterMap :=
  IsChatterjeaContraction.isGeneralizedChatterjeaWith isChatterjeaContraction_quarterMap

/-- `Metric.quarterMap` satisfies `Metric.IsGeneralizedChatterjea`. -/
theorem isGeneralizedChatterjea_quarterMap : IsGeneralizedChatterjea quarterMap :=
  isGeneralizedChatterjeaWith_quarterMap.isGeneralizedChatterjea

/-- $0 \in \mathbb{R}$ is a fixed point of `Metric.quarterMap`. -/
theorem isFixedPt_quarterMap_zero : IsFixedPt quarterMap 0 := by
  simp [IsFixedPt]

/-- Starting at $x_0 = 1$, the Picard orbit `quarterMap^[n] 1 = (1 / 4) ^ n` converges to $0$. -/
theorem tendsto_iterate_quarterMap_one :
    Tendsto (fun n ↦ quarterMap^[n] 1) atTop (𝓝 0) := by
  have heq : (fun n ↦ quarterMap^[n] 1) = fun n ↦ (1 / 4 : ℝ) ^ n := by
    ext n
    rw [quarterMap_iterate, mul_one]
  rw [heq]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- Every iterate `quarterMap^[n] 1` for $n \in \mathbb{N}$ is nonzero. -/
theorem iterate_quarterMap_one_ne_zero (n : ℕ) : quarterMap^[n] 1 ≠ 0 := by
  rw [quarterMap_iterate, mul_one]
  exact pow_ne_zero n (by norm_num)

/-- Unique fixed point of `Metric.quarterMap` deduced via the non-stationary Picard orbit
uniqueness criterion. -/
theorem existsUnique_fixedPt_quarterMap : ∃! p : ℝ, IsFixedPt quarterMap p :=
  existsUnique_fixedPt_of_isGeneralizedChatterjea_tendsto_iterate isGeneralizedChatterjea_quarterMap
    isFixedPt_quarterMap_zero tendsto_iterate_quarterMap_one
    (fun n _ ↦ iterate_quarterMap_one_ne_zero n)

/-- Joint-satisfiability witness on $\mathbb{R}$ confirming that all hypotheses of the fixed-point
theorem and the non-stationary Picard orbit uniqueness criterion hold simultaneously on a complete
metric space of cardinality at least $3$. -/
theorem exists_complete_three_le_card_isGeneralizedChatterjea_unique_tendsto :
    ∃ (X : Type) (m : MetricSpace X) (T : X → X) (x₀ xStar : X),
      3 ≤ ENat.card X ∧
        @CompleteSpace X m.toUniformSpace ∧
        (∀ x : X, T x ≠ x → T (T x) ≠ x) ∧
        @IsGeneralizedChatterjea X m.toPseudoMetricSpace T ∧
        IsFixedPt T xStar ∧
        Tendsto (fun n ↦ T^[n] x₀) atTop (@nhds X m.toUniformSpace.toTopologicalSpace xStar) ∧
        (∀ n : ℕ, 1 ≤ n → T^[n] x₀ ≠ xStar) ∧
        ∃! p : X, IsFixedPt T p :=
  ⟨ℝ, inferInstance, quarterMap, 1, 0, three_le_enatCard_real, inferInstance,
    apply_apply_ne_quarterMap, isGeneralizedChatterjea_quarterMap, isFixedPt_quarterMap_zero,
    tendsto_iterate_quarterMap_one, fun n _ ↦ iterate_quarterMap_one_ne_zero n,
    existsUnique_fixedPt_quarterMap⟩

end NonStationaryOrbitUniqueness

end Papers.arxiv_2404_00782
