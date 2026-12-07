/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hoon Hong and Ezra Nance, "Almost Bijective Parametrization of 3 x 3 Copositive Matrices",
arXiv:2401.06023v2 (2024-01-11), https://arxiv.org/abs/2401.06023. Original paper copyright (c)
2024 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2401_06023.Basic

import PaperLib.Optimization.Convex.ConvexCorner.ConicLifting
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Slice Geometry of $\widehat{\mathcal{CF}}_3$, Lemma 4, and Minor/Flat-Face Criteria

Geometric structure of the $3$-dimensional slice $\widehat{\mathcal{CF}}_3$, positive-null-vector
PSD equivalence (Lemma 4), $3 \times 3$ principal-minor and flat-face copositivity criteria, and
benchmark witnesses from Hoon Hong and Ezra Nance,
*Almost Bijective Parametrization of $3 \times 3$ Copositive Matrices* (`arXiv:2401.06023v2`,
2024-01-11):

* Affine span (`affineSpan_unitDiagCopositiveMatrices3`), nonempty intrinsic interior
  (`one_mem_intrinsicInterior_unitDiagCopositiveMatrices3`), and quadratic-form characterization of
  the relative boundary `intrinsicFrontier ℝ unitDiagCopositiveMatrices3`.
* Lemma 4 (`isCopositive_iff_posSemidef_of_pos_mulVec_zero`): for symmetric $A$ with positive null
  vector, $A \in \mathcal{CF}_n \iff A \succeq 0$, derived from
  `ConvexCorner.posSemidef_of_copositive_of_pos_zero`.
* $3 \times 3$ determinant formulas (`det_symmMatrix3`, `det_unitDiagSymm3`), principal-minor PSD
  criterion (`posSemidef_unitDiagSymm3_iff`), and flat-face copositivity characterizations.
* Concrete boundary and interior witnesses (`example_curvedBoundary_corner`,
  `example_singular_not_on_frontier`).

## Main declarations

* `Papers.arxiv_2401_06023.affineSpan_unitDiagCopositiveMatrices3`,
  `Papers.arxiv_2401_06023.one_mem_intrinsicInterior_unitDiagCopositiveMatrices3`,
  `Papers.arxiv_2401_06023.unitDiagCopositiveMatrices3_not_cone`,
  `Papers.arxiv_2401_06023.mem_intrinsicFrontier_unitDiagCopositiveMatrices3_iff`.
* `Papers.arxiv_2401_06023.isCopositive_iff_posSemidef_of_pos_mulVec_zero`.
* `Papers.arxiv_2401_06023.det_symmMatrix3`,
  `Papers.arxiv_2401_06023.det_unitDiagSymm3`,
  `Papers.arxiv_2401_06023.posSemidef_unitDiagSymm3_iff`,
  `Papers.arxiv_2401_06023.isCopositive_unitDiagSymm3_neg_one_iff`,
  `Papers.arxiv_2401_06023.isCopositive_unitDiagSymm3_cycle`,
  `Papers.arxiv_2401_06023.isCopositive_unitDiagSymm3_neg_one_mid_iff`,
  `Papers.arxiv_2401_06023.isCopositive_unitDiagSymm3_neg_one_last_iff`.
* `Papers.arxiv_2401_06023.example_curvedBoundary_corner`,
  `Papers.arxiv_2401_06023.example_half_det_ne_zero`,
  `Papers.arxiv_2401_06023.example_singular_not_on_frontier`.

## Source correspondence

Read against `paper.tex` (`arXiv:2401.06023v2`, 2024-01-11):

* Section 2–3, affine slice & relative boundary (`paper.tex:131`, `182`):
  `affineSpan_unitDiagCopositiveMatrices3`,
  `one_mem_intrinsicInterior_unitDiagCopositiveMatrices3`,
  `unitDiagCopositiveMatrices3_not_cone`,
  `mem_intrinsicFrontier_unitDiagCopositiveMatrices3_iff`.
* Section 3, witnesses `A` and interior matrices (`paper.tex:183-190`, `206-213`):
  `example_curvedBoundary_corner`, `example_half_det_ne_zero`,
  `example_singular_not_on_frontier`.
* Section 3, Lemma 4 (`paper.tex:349-361`):
  `isCopositive_iff_posSemidef_of_pos_mulVec_zero`.
* Section 3, minor & flat-face criteria (`paper.tex:363-381`, `528-536`):
  `det_unitDiagSymm3`, `posSemidef_unitDiagSymm3_iff`, `isCopositive_unitDiagSymm3_neg_one_iff`.

## Formalization Notes

* `paper.tex:131` (`arXiv:2401.06023v2`): $\widehat{\mathcal{CF}}_3$ is a $3$-dimensional closed
  convex affine slice of the cone $\mathcal{CF}_3$ (`affineSpan_unitDiagCopositiveMatrices3`,
  `one_mem_intrinsicInterior_unitDiagCopositiveMatrices3`, `isClosed_unitDiagCopositiveMatrices3`,
  `convex_unitDiagCopositiveMatrices3`), rather than a cone itself
  (`unitDiagCopositiveMatrices3_not_cone`). See `README.md#formalization-notes`.
* `paper.tex:206-213` (`arXiv:2401.06023v2`): the displayed matrix `unitDiagSymm3 (1/2) (1/2) (1/2)`
  lies in `intrinsicInterior ℝ unitDiagCopositiveMatrices3`, but its determinant is `1 / 2 ≠ 0`
  rather than `0` (`example_half_det_ne_zero`). Flipping the sign of one off-diagonal entry to
  `unitDiagSymm3 (1/2) (1/2) (-1/2)` yields a genuinely singular (`det = 0`) copositive matrix in
  `intrinsicInterior ℝ unitDiagCopositiveMatrices3` (`example_singular_not_on_frontier`). See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2401_06023

open scoped Matrix

/-! ### Affine span, relative interior, and relative boundary of $\widehat{\mathcal{CF}}_3$ -/

/-- The affine span of $\widehat{\mathcal{CF}}_3$ is the $3$-dimensional affine space of real
symmetric $3 \times 3$ matrices with diagonal entries equal to `1`. -/
theorem affineSpan_unitDiagCopositiveMatrices3 :
    (affineSpan ℝ unitDiagCopositiveMatrices3 : Set (Matrix (Fin 3) (Fin 3) ℝ)) =
      {A | A.IsSymm ∧ ∀ i, A i i = 1} := by
  let S : AffineSubspace ℝ (Matrix (Fin 3) (Fin 3) ℝ) := {
    carrier := {A | A.IsSymm ∧ ∀ i, A i i = 1}
    smul_vsub_vadd_mem' := fun c A B C hA hB hC ↦ by
      refine ⟨?_, fun i ↦ ?_⟩
      · rw [Matrix.IsSymm, vsub_eq_sub, vadd_eq_add, Matrix.transpose_add, Matrix.transpose_smul,
          Matrix.transpose_sub, hA.1.eq, hB.1.eq, hC.1.eq]
      · simp only [vsub_eq_sub, vadd_eq_add, Matrix.add_apply,
          Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, hA.2 i, hB.2 i, hC.2 i]
        ring }
  refine Set.Subset.antisymm ?_ ?_
  · have hle : affineSpan ℝ unitDiagCopositiveMatrices3 ≤ S :=
      affineSpan_le.2 fun A hA ↦
        ⟨(mem_unitDiagCopositiveMatrices3_iff.1 hA).1.isSymm,
         (mem_unitDiagCopositiveMatrices3_iff.1 hA).2⟩
    exact fun _ hx ↦ hle hx
  · intro A hA
    let E₀₁ : Matrix (Fin 3) (Fin 3) ℝ := unitDiagSymm3 1 0 0
    let E₀₂ : Matrix (Fin 3) (Fin 3) ℝ := unitDiagSymm3 0 1 0
    let E₁₂ : Matrix (Fin 3) (Fin 3) ℝ := unitDiagSymm3 0 0 1
    let pts : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun k ↦ match k with
      | 0 => 1
      | 1 => E₀₁
      | 2 => E₀₂
      | 3 => E₁₂
    let w : Fin 4 → ℝ := fun k ↦ match k with
      | 0 => 1 - (A 0 1 + A 0 2 + A 1 2)
      | 1 => A 0 1
      | 2 => A 0 2
      | 3 => A 1 2
    have h1_mem : (1 : Matrix (Fin 3) (Fin 3) ℝ) ∈ unitDiagCopositiveMatrices3 :=
      mem_unitDiagCopositiveMatrices3_iff.2
        ⟨isCopositive_of_nonneg Matrix.isSymm_one fun i j ↦ by
          simp only [Matrix.one_apply]; split_ifs <;> norm_num,
          fun i ↦ by simp⟩
    have hE₀₁ : E₀₁ ∈ unitDiagCopositiveMatrices3 :=
      mem_unitDiagCopositiveMatrices3_iff.2
        ⟨isCopositive_of_nonneg (isSymm_unitDiagSymm3 _ _ _) fun i j ↦ by
          match i, j with
          | 0, 0 | 1, 1 | 2, 2 => simp [E₀₁]
          | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 1, 2 | 2, 1 => simp [E₀₁],
          fun i ↦ unitDiagSymm3_diag _ _ _ i⟩
    have hE₀₂ : E₀₂ ∈ unitDiagCopositiveMatrices3 :=
      mem_unitDiagCopositiveMatrices3_iff.2
        ⟨isCopositive_of_nonneg (isSymm_unitDiagSymm3 _ _ _) fun i j ↦ by
          match i, j with
          | 0, 0 | 1, 1 | 2, 2 => simp [E₀₂]
          | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 1, 2 | 2, 1 => simp [E₀₂],
          fun i ↦ unitDiagSymm3_diag _ _ _ i⟩
    have hE₁₂ : E₁₂ ∈ unitDiagCopositiveMatrices3 :=
      mem_unitDiagCopositiveMatrices3_iff.2
        ⟨isCopositive_of_nonneg (isSymm_unitDiagSymm3 _ _ _) fun i j ↦ by
          match i, j with
          | 0, 0 | 1, 1 | 2, 2 => simp [E₁₂]
          | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 1, 2 | 2, 1 => simp [E₁₂],
          fun i ↦ unitDiagSymm3_diag _ _ _ i⟩
    have hpts : ∀ k : Fin 4, pts k ∈ unitDiagCopositiveMatrices3 := fun k ↦ by
      match k with
      | 0 => exact h1_mem
      | 1 => exact hE₀₁
      | 2 => exact hE₀₂
      | 3 => exact hE₁₂
    have hw : ∑ k : Fin 4, w k = 1 := by
      rw [Fin.sum_univ_four]
      change 1 - (A 0 1 + A 0 2 + A 1 2) + A 0 1 + A 0 2 + A 1 2 = 1
      ring
    have hcomb : Finset.univ.affineCombination ℝ pts w = A := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw]
      conv_rhs => rw [eq_unitDiagSymm3 hA.1 hA.2]
      ext i j
      simp only [Fin.sum_univ_four]
      match i, j with
      | 0, 0 | 1, 1 | 2, 2 =>
        simp [pts, w, E₀₁, E₀₂, E₁₂]; ring
      | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 1, 2 | 2, 1 =>
        simp [pts, w, E₀₁, E₀₂, E₁₂]
    rw [← hcomb]
    exact affineSpan_mono ℝ (Set.range_subset_iff.2 hpts) (affineCombination_mem_affineSpan hw pts)

/-- The $3 \times 3$ identity matrix lies in the intrinsic interior of $\widehat{\mathcal{CF}}_3$,
showing $\widehat{\mathcal{CF}}_3$ is full-dimensional inside its $3$-dimensional affine span. -/
theorem one_mem_intrinsicInterior_unitDiagCopositiveMatrices3 :
    (1 : Matrix (Fin 3) (Fin 3) ℝ) ∈ intrinsicInterior ℝ unitDiagCopositiveMatrices3 := by
  have h1_mem : (1 : Matrix (Fin 3) (Fin 3) ℝ) ∈ affineSpan ℝ unitDiagCopositiveMatrices3 :=
    subset_affineSpan ℝ _ (mem_unitDiagCopositiveMatrices3_iff.2
      ⟨isCopositive_of_nonneg Matrix.isSymm_one fun i j ↦ by
        simp only [Matrix.one_apply]; split_ifs <;> norm_num,
        fun i ↦ by simp⟩)
  refine mem_intrinsicInterior.2 ⟨⟨1, h1_mem⟩, ?_, rfl⟩
  rw [mem_interior_iff_mem_nhds, nhds_subtype, Filter.mem_comap]
  let U : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
    ⋂ i : Fin 3, ⋂ j : Fin 3, {B | |B i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| < 1 / 4}
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun _ ↦ isOpen_iInter_of_finite fun _ ↦
    isOpen_lt (by fun_prop) continuous_const
  have hU_mem : (1 : Matrix (Fin 3) (Fin 3) ℝ) ∈ U := by
    simp only [U, Set.mem_iInter, Set.mem_ofPred_eq, sub_self, abs_zero]
    intro _ _; norm_num
  refine ⟨U, hU_open.mem_nhds hU_mem, fun B hB ↦ ?_⟩
  have hBA : B.1.IsSymm ∧ ∀ i, B.1 i i = 1 :=
    (Set.ext_iff.1 affineSpan_unitDiagCopositiveMatrices3 B.1).1 B.2
  have hentry : ∀ i j : Fin 3, i ≠ j → -(1 / 4 : ℝ) ≤ B.1 i j := fun i j hij ↦ by
    have hpi : |B.1 i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| < 1 / 4 :=
      Set.mem_iInter.1 (Set.mem_iInter.1 hB i) j
    rw [Matrix.one_apply_ne hij, sub_zero, abs_lt] at hpi
    linarith [hpi.1]
  refine mem_unitDiagCopositiveMatrices3_iff.2
    ⟨isCopositive_iff.2 ⟨hBA.1, fun x hx ↦ ?_⟩, hBA.2⟩
  rw [eq_unitDiagSymm3 hBA.1 hBA.2, unitDiagSymm3_def, dotProduct_symmMatrix3_mulVec]
  have hb01 := hentry 0 1 (by decide)
  have hb02 := hentry 0 2 (by decide)
  have hb12 := hentry 1 2 (by decide)
  have hx01 : 2 * (-(1 / 4 : ℝ)) * (x 0 * x 1) ≤ 2 * B.1 0 1 * x 0 * x 1 := by
    nlinarith [mul_nonneg (hx 0) (hx 1)]
  have hx02 : 2 * (-(1 / 4 : ℝ)) * (x 0 * x 2) ≤ 2 * B.1 0 2 * x 0 * x 2 := by
    nlinarith [mul_nonneg (hx 0) (hx 2)]
  have hx12 : 2 * (-(1 / 4 : ℝ)) * (x 1 * x 2) ≤ 2 * B.1 1 2 * x 1 * x 2 := by
    nlinarith [mul_nonneg (hx 1) (hx 2)]
  nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0 - x 2), sq_nonneg (x 1 - x 2)]

/-- Characterization of the relative boundary $\partial \widehat{\mathcal{CF}}_3$:
$A \in \partial \widehat{\mathcal{CF}}_3$ if and only if $A \in \widehat{\mathcal{CF}}_3$ and
$y^\top A y = 0$ for some nonzero nonnegative vector $y$. -/
theorem mem_intrinsicFrontier_unitDiagCopositiveMatrices3_iff {A : Matrix (Fin 3) (Fin 3) ℝ} :
    A ∈ intrinsicFrontier ℝ unitDiagCopositiveMatrices3 ↔
      A ∈ unitDiagCopositiveMatrices3 ∧
        ∃ y : Fin 3 → ℝ, y ≠ 0 ∧ (∀ i, 0 ≤ y i) ∧ dotProduct y (A *ᵥ y) = 0 := by
  constructor
  · intro hA
    have hA_mem : A ∈ unitDiagCopositiveMatrices3 :=
      intrinsicFrontier_subset isClosed_unitDiagCopositiveMatrices3 hA
    obtain ⟨w, hw_front, hw_eq⟩ := mem_intrinsicFrontier.1 hA
    refine ⟨hA_mem, ?_⟩
    by_contra hno
    push Not at hno
    let f : (Fin 3 → ℝ) → ℝ := fun y ↦ dotProduct y (A *ᵥ y)
    have hf_cont : ContinuousOn f stdSimplex3 := by
      have hc : Continuous f := by
        simp only [f, dotProduct, Matrix.mulVec]
        fun_prop
      exact hc.continuousOn
    have hS_comp : IsCompact stdSimplex3 := by
      rw [stdSimplex3_def]
      exact isCompact_range
        (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 3)).continuous
    have hS_ne : stdSimplex3.Nonempty :=
      ⟨Pi.single 0 1, mem_stdSimplex3_iff.2 ⟨fun i ↦ by
        simp only [Pi.single_apply]; split_ifs <;> norm_num, by simp⟩⟩
    obtain ⟨y₀, hy₀, hy₀_min⟩ := hS_comp.exists_isMinOn hS_ne hf_cont
    have hy₀_nn : ∀ i, 0 ≤ y₀ i := (mem_stdSimplex3_iff.1 hy₀).1
    have hy₀_sum : ∑ i, y₀ i = 1 := (mem_stdSimplex3_iff.1 hy₀).2
    have hy₀_ne : y₀ ≠ 0 := fun h0 ↦ by simp [h0] at hy₀_sum
    obtain ⟨hA_cop, hA_diag⟩ := mem_unitDiagCopositiveMatrices3_iff.1 hA_mem
    have hm_pos : 0 < f y₀ :=
      lt_of_le_of_ne (hA_cop.dotProduct_mulVec_nonneg hy₀_nn) (Ne.symm (hno y₀ hy₀_ne hy₀_nn))
    have hA_int : w ∈ interior ((↑) ⁻¹' unitDiagCopositiveMatrices3 :
        Set (affineSpan ℝ unitDiagCopositiveMatrices3)) := by
      rw [mem_interior_iff_mem_nhds, nhds_subtype, Filter.mem_comap]
      let U : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
        ⋂ i : Fin 3, ⋂ j : Fin 3, {B | |B i j - A i j| < f y₀ / 2}
      have hU_open : IsOpen U := isOpen_iInter_of_finite fun _ ↦ isOpen_iInter_of_finite fun _ ↦
        isOpen_lt (by fun_prop) continuous_const
      have hU_mem : w.1 ∈ U := by
        simp only [U, Set.mem_iInter, Set.mem_ofPred_eq, hw_eq, sub_self, abs_zero]
        intro _ _; positivity
      refine ⟨U, hU_open.mem_nhds hU_mem, fun B hB ↦ ?_⟩
      have hBA : B.1.IsSymm ∧ ∀ i, B.1 i i = 1 :=
        (Set.ext_iff.1 affineSpan_unitDiagCopositiveMatrices3 B.1).1 B.2
      have hentry : ∀ i j : Fin 3, -(f y₀ / 2) ≤ B.1 i j - A i j := fun i j ↦ by
        have hpi : |B.1 i j - A i j| < f y₀ / 2 :=
          Set.mem_iInter.1 (Set.mem_iInter.1 hB i) j
        linarith [(abs_lt.1 hpi).1]
      refine mem_unitDiagCopositiveMatrices3_iff.2
        ⟨isCopositive_iff.2 ⟨hBA.1, fun x hx ↦ ?_⟩, hBA.2⟩
      by_cases hx0 : x = 0
      · simp [hx0]
      · set s : ℝ := ∑ i, x i
        have hs_pos : 0 < s := by
          obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := by
            by_contra hall; push Not at hall; exact hx0 (funext hall)
          have hi₀_pos : 0 < x i₀ := lt_of_le_of_ne (hx i₀) hi₀.symm
          exact lt_of_lt_of_le hi₀_pos (Finset.single_le_sum (fun j _ ↦ hx j) (Finset.mem_univ i₀))
        set u : Fin 3 → ℝ := s⁻¹ • x
        have hu_mem : u ∈ stdSimplex3 := mem_stdSimplex3_iff.2
          ⟨fun i ↦ mul_nonneg (inv_nonneg.2 hs_pos.le) (hx i), by
            simp [u, ← Finset.mul_sum, s, inv_mul_cancel₀ hs_pos.ne']⟩
        have hu_nn : ∀ i, 0 ≤ u i := (mem_stdSimplex3_iff.1 hu_mem).1
        have hu_sum : u 0 + u 1 + u 2 = 1 := by
          simpa [Fin.sum_univ_three] using (mem_stdSimplex3_iff.1 hu_mem).2
        have hquad_u : 0 ≤ dotProduct u (B.1 *ᵥ u) := by
          rw [eq_unitDiagSymm3 hBA.1 hBA.2, unitDiagSymm3_def, dotProduct_symmMatrix3_mulVec]
          have hfu : f y₀ ≤ dotProduct u (A *ᵥ u) := hy₀_min hu_mem
          have hfA : dotProduct u (A *ᵥ u) =
              u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + 2 * A 0 1 * u 0 * u 1 +
                2 * A 0 2 * u 0 * u 2 + 2 * A 1 2 * u 1 * u 2 := by
            conv_lhs => rw [eq_unitDiagSymm3 hA_cop.isSymm hA_diag, unitDiagSymm3_def]
            simpa only [one_mul] using
              dotProduct_symmMatrix3_mulVec 1 1 1 (A 0 1) (A 0 2) (A 1 2) u
          have hmix : u 0 * u 1 + u 0 * u 2 + u 1 * u 2 ≤ 1 / 2 := by
            nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2), hu_sum]
          have h01 := hentry 0 1
          have h02 := hentry 0 2
          have h12 := hentry 1 2
          nlinarith [mul_nonneg (hu_nn 0) (hu_nn 1), mul_nonneg (hu_nn 0) (hu_nn 2),
            mul_nonneg (hu_nn 1) (hu_nn 2)]
        have hquad_x : dotProduct x (B.1 *ᵥ x) = s ^ 2 * dotProduct u (B.1 *ᵥ u) := by
          have hx_eq : x = s • u := (smul_inv_smul₀ hs_pos.ne' x).symm
          conv_lhs => rw [hx_eq]
          simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
          ring
        rw [hquad_x]
        exact mul_nonneg (sq_nonneg s) hquad_u
    exact hw_front.2 hA_int
  · rintro ⟨hA_mem, y, hy_ne, hy_nn, hy_zero⟩
    obtain ⟨hA_cop, hA_diag⟩ := mem_unitDiagCopositiveMatrices3_iff.1 hA_mem
    have hA_span : A ∈ affineSpan ℝ unitDiagCopositiveMatrices3 := subset_affineSpan ℝ _ hA_mem
    refine mem_intrinsicFrontier.2 ⟨⟨A, hA_span⟩, ⟨subset_closure hA_mem, fun hInt ↦ ?_⟩, rfl⟩
    have hpos_pair : 0 < y 0 * y 1 + y 0 * y 2 + y 1 * y 2 := by
      have hquad_y := hy_zero
      rw [eq_unitDiagSymm3 hA_cop.isSymm hA_diag, unitDiagSymm3_def,
        dotProduct_symmMatrix3_mulVec] at hquad_y
      have hmin := offDiag_ge_neg_one_of_mem_unitDiagCopositiveMatrices3 hA_mem
      have hne012 : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 > 0 := by
        by_contra hle
        push Not at hle
        have h0 : y 0 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]
        have h1 : y 1 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]
        have h2 : y 2 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]
        exact hy_ne (funext fun i ↦ by
          match i with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2)
      by_contra hnp
      push Not at hnp
      have hp01 : y 0 * y 1 = 0 := by
        nlinarith [mul_nonneg (hy_nn 0) (hy_nn 1), mul_nonneg (hy_nn 0) (hy_nn 2),
          mul_nonneg (hy_nn 1) (hy_nn 2)]
      have hp02 : y 0 * y 2 = 0 := by
        nlinarith [mul_nonneg (hy_nn 0) (hy_nn 1), mul_nonneg (hy_nn 0) (hy_nn 2),
          mul_nonneg (hy_nn 1) (hy_nn 2)]
      have hp12 : y 1 * y 2 = 0 := by
        nlinarith [mul_nonneg (hy_nn 0) (hy_nn 1), mul_nonneg (hy_nn 0) (hy_nn 2),
          mul_nonneg (hy_nn 1) (hy_nn 2)]
      simp only [mul_assoc, hp01, hp02, hp12, mul_zero, add_zero] at hquad_y
      linarith
    have hB_span : ∀ ε : ℝ,
        unitDiagSymm3 (A 0 1 - ε) (A 0 2 - ε) (A 1 2 - ε) ∈
          affineSpan ℝ unitDiagCopositiveMatrices3 := fun ε ↦
      (Set.ext_iff.1 affineSpan_unitDiagCopositiveMatrices3 _).2
        ⟨isSymm_unitDiagSymm3 _ _ _, fun i ↦ unitDiagSymm3_diag _ _ _ i⟩
    let γ : ℝ → affineSpan ℝ unitDiagCopositiveMatrices3 := fun ε ↦
      ⟨unitDiagSymm3 (A 0 1 - ε) (A 0 2 - ε) (A 1 2 - ε), hB_span ε⟩
    have hγ_cont : Continuous γ := by
      refine Continuous.subtype_mk (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_) _
      match i, j with
      | 0, 0 | 1, 1 | 2, 2 =>
        change Continuous (fun _ : ℝ ↦ unitDiagSymm3 _ _ _ _ _)
        simp only [unitDiagSymm3_diag]; exact continuous_const
      | 0, 1 => simp only [unitDiagSymm3_apply_zero_one]; fun_prop
      | 1, 0 => simp only [unitDiagSymm3_apply_one_zero]; fun_prop
      | 0, 2 => simp only [unitDiagSymm3_apply_zero_two]; fun_prop
      | 2, 0 => simp only [unitDiagSymm3_apply_two_zero]; fun_prop
      | 1, 2 => simp only [unitDiagSymm3_apply_one_two]; fun_prop
      | 2, 1 => simp only [unitDiagSymm3_apply_two_one]; fun_prop
    have hγ0 : γ 0 = ⟨A, hA_span⟩ := Subtype.ext <| by
      simpa [γ, sub_zero] using (eq_unitDiagSymm3 hA_cop.isSymm hA_diag).symm
    have hnhds : γ ⁻¹' interior ((↑) ⁻¹' unitDiagCopositiveMatrices3 :
        Set (affineSpan ℝ unitDiagCopositiveMatrices3)) ∈ nhds (0 : ℝ) :=
      hγ_cont.continuousAt.preimage_mem_nhds (by simpa [hγ0] using mem_interior_iff_mem_nhds.1 hInt)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hnhds
    let ε : ℝ := r / 2
    have hε_pos : 0 < ε := by positivity
    have hε_ball : ε ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      dsimp only [ε]
      linarith
    have hB_int : γ ε ∈ interior ((↑) ⁻¹' unitDiagCopositiveMatrices3 :
        Set (affineSpan ℝ unitDiagCopositiveMatrices3)) := @hball ε hε_ball
    have hB_mem : (γ ε).1 ∈ unitDiagCopositiveMatrices3 :=
      Set.mem_preimage.mp (interior_subset hB_int)
    have hB_neg : dotProduct y ((γ ε).1 *ᵥ y) < 0 := by
      have hA_exp : dotProduct y (A *ᵥ y) = 0 := hy_zero
      conv_lhs at hA_exp =>
        rw [eq_unitDiagSymm3 hA_cop.isSymm hA_diag, unitDiagSymm3_def]
      rw [dotProduct_symmMatrix3_mulVec] at hA_exp
      dsimp only [γ]
      rw [unitDiagSymm3_def, dotProduct_symmMatrix3_mulVec]
      nlinarith
    linarith [(mem_unitDiagCopositiveMatrices3_iff.1 hB_mem).1.dotProduct_mulVec_nonneg hy_nn]

/-! ### Section 3: Lemma 4 and $3 \times 3$ PSD / flat-face criteria -/

/-- If $A$ is a real symmetric matrix with $A p = 0$ for some coordinatewise strictly positive
vector $p$, then $A$ is copositive if and only if $A$ is positive semidefinite. -/
theorem isCopositive_iff_posSemidef_of_pos_mulVec_zero {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hSymm : A.IsSymm) {p : ι → ℝ} (hp_pos : ∀ i, 0 < p i)
    (hp_zero : A *ᵥ p = 0) :
    IsCopositive A ↔ A.PosSemidef :=
  ⟨fun hA ↦ PaperLib.Optimization.ConvexCorner.posSemidef_of_copositive_of_pos_zero
      hSymm (isCopositive_iff.1 hA).2 ⟨p, hp_pos, by simp [hp_zero]⟩,
    fun hpsd ↦ isCopositive_of_posSemidef hpsd⟩

/-- Determinant of a $3 \times 3$ symmetric matrix `symmMatrix3 d₀ d₁ d₂ a₀₁ a₀₂ a₁₂`. -/
theorem det_symmMatrix3 (d₀ d₁ d₂ a₀₁ a₀₂ a₁₂ : ℝ) :
    (symmMatrix3 d₀ d₁ d₂ a₀₁ a₀₂ a₁₂).det =
      d₀ * d₁ * d₂ + 2 * a₀₁ * a₀₂ * a₁₂ -
        d₀ * a₁₂ ^ 2 - d₁ * a₀₂ ^ 2 - d₂ * a₀₁ ^ 2 := by
  rw [Matrix.det_fin_three]
  simp only [symmMatrix3_apply_zero_zero, symmMatrix3_apply_one_one, symmMatrix3_apply_two_two,
    symmMatrix3_apply_zero_one, symmMatrix3_apply_one_zero,
    symmMatrix3_apply_zero_two, symmMatrix3_apply_two_zero,
    symmMatrix3_apply_one_two, symmMatrix3_apply_two_one]
  ring

/-- Determinant of a unit-diagonal $3 \times 3$ symmetric matrix `unitDiagSymm3 a₀₁ a₀₂ a₁₂`. -/
theorem det_unitDiagSymm3 (a₀₁ a₀₂ a₁₂ : ℝ) :
    (unitDiagSymm3 a₀₁ a₀₂ a₁₂).det =
      1 + 2 * a₀₁ * a₀₂ * a₁₂ - a₀₁ ^ 2 - a₀₂ ^ 2 - a₁₂ ^ 2 := by
  rw [unitDiagSymm3_def, det_symmMatrix3]
  ring

/-- Principal-minor criterion for positive semidefiniteness of a unit-diagonal $3 \times 3$
symmetric matrix `unitDiagSymm3 a b c`. -/
theorem posSemidef_unitDiagSymm3_iff (a b c : ℝ) :
    (unitDiagSymm3 a b c).PosSemidef ↔
      a ^ 2 ≤ 1 ∧ b ^ 2 ≤ 1 ∧ c ^ 2 ≤ 1 ∧ 0 ≤ 1 + 2 * a * b * c - a ^ 2 - b ^ 2 - c ^ 2 := by
  have hHerm : (unitDiagSymm3 a b c).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_unitDiagSymm3 _ _ _
  constructor
  · intro hpsd
    have ha : a ^ 2 ≤ 1 := by
      let v : Fin 3 → ℝ := fun | 0 => 1 | 1 => -a | 2 => 0
      have hq := hpsd.dotProduct_mulVec_nonneg v
      rw [star_trivial, unitDiagSymm3_def, dotProduct_symmMatrix3_mulVec] at hq
      change 0 ≤ 1 * 1 ^ 2 + 1 * (-a) ^ 2 + 1 * 0 ^ 2 + 2 * a * 1 * (-a) + 2 * b * 1 * 0 +
        2 * c * (-a) * 0 at hq
      linarith
    have hb : b ^ 2 ≤ 1 := by
      let v : Fin 3 → ℝ := fun | 0 => 1 | 1 => 0 | 2 => -b
      have hq := hpsd.dotProduct_mulVec_nonneg v
      rw [star_trivial, unitDiagSymm3_def, dotProduct_symmMatrix3_mulVec] at hq
      change 0 ≤ 1 * 1 ^ 2 + 1 * 0 ^ 2 + 1 * (-b) ^ 2 + 2 * a * 1 * 0 + 2 * b * 1 * (-b) +
        2 * c * 0 * (-b) at hq
      linarith
    have hc : c ^ 2 ≤ 1 := by
      let v : Fin 3 → ℝ := fun | 0 => 0 | 1 => 1 | 2 => -c
      have hq := hpsd.dotProduct_mulVec_nonneg v
      rw [star_trivial, unitDiagSymm3_def, dotProduct_symmMatrix3_mulVec] at hq
      change 0 ≤ 1 * 0 ^ 2 + 1 * 1 ^ 2 + 1 * (-c) ^ 2 + 2 * a * 0 * 1 + 2 * b * 0 * (-c) +
        2 * c * 1 * (-c) at hq
      linarith
    have hdet : 0 ≤ 1 + 2 * a * b * c - a ^ 2 - b ^ 2 - c ^ 2 := by
      rcases ha.eq_or_lt with ha1 | ha_lt
      · let v : Fin 3 → ℝ := fun | 0 => 1 | 1 => -a | 2 => 0
        have hzero : dotProduct (star v) (unitDiagSymm3 a b c *ᵥ v) = 0 := by
          rw [star_trivial, unitDiagSymm3_def, dotProduct_symmMatrix3_mulVec]
          change 1 * 1 ^ 2 + 1 * (-a) ^ 2 + 1 * 0 ^ 2 + 2 * a * 1 * (-a) + 2 * b * 1 * 0 +
            2 * c * (-a) * 0 = 0
          nlinarith [ha1]
        have hvec := hpsd.dotProduct_mulVec_zero_iff.1 hzero
        have hrow2 := congrFun hvec 2
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.zero_apply,
          unitDiagSymm3_apply_two_zero, unitDiagSymm3_apply_two_one, unitDiagSymm3_diag] at hrow2
        change b * 1 + c * (-a) + 1 * 0 = 0 at hrow2
        have hb_eq : b = a * c := by linarith
        rw [hb_eq, show a ^ 2 = 1 from ha1]
        nlinarith [ha1]
      · let v : Fin 3 → ℝ := fun | 0 => a * c - b | 1 => b * a - c | 2 => 1 - a ^ 2
        have hq := hpsd.dotProduct_mulVec_nonneg v
        rw [star_trivial, unitDiagSymm3_def, dotProduct_symmMatrix3_mulVec] at hq
        change 0 ≤ 1 * (a * c - b) ^ 2 + 1 * (b * a - c) ^ 2 + 1 * (1 - a ^ 2) ^ 2 +
            2 * a * (a * c - b) * (b * a - c) + 2 * b * (a * c - b) * (1 - a ^ 2) +
            2 * c * (b * a - c) * (1 - a ^ 2) at hq
        have hid : 1 * (a * c - b) ^ 2 + 1 * (b * a - c) ^ 2 + 1 * (1 - a ^ 2) ^ 2 +
            2 * a * (a * c - b) * (b * a - c) +
            2 * b * (a * c - b) * (1 - a ^ 2) +
            2 * c * (b * a - c) * (1 - a ^ 2) =
            (1 - a ^ 2) * (1 + 2 * a * b * c - a ^ 2 - b ^ 2 - c ^ 2) := by
          ring
        rw [hid] at hq
        exact nonneg_of_mul_nonneg_right hq (sub_pos.mpr ha_lt)
    exact ⟨ha, hb, hc, hdet⟩
  · rintro ⟨ha, hb, hc, hdet⟩
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
    rw [star_trivial, unitDiagSymm3_def, dotProduct_symmMatrix3_mulVec]
    simp only [one_mul]
    rcases ha.eq_or_lt with ha1 | ha_lt
    · have hsq_eq : (b - a * c) ^ 2 = -(1 + 2 * a * b * c - a ^ 2 - b ^ 2 - c ^ 2) := by
        nlinarith [ha1]
      have hbc : b = a * c := by
        have : (b - a * c) ^ 2 ≤ 0 := by linarith [hsq_eq, hdet]
        exact sub_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm this (sq_nonneg _)))
      have hid : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + 2 * a * x 0 * x 1 + 2 * b * x 0 * x 2 +
          2 * c * x 1 * x 2 = (x 0 + a * x 1 + b * x 2) ^ 2 + (1 - c ^ 2) * x 2 ^ 2 := by
        rw [hbc]
        linear_combination -(x 1 ^ 2 + 2 * c * x 1 * x 2 + c ^ 2 * x 2 ^ 2) * ha1
      rw [hid]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.2 hc) (sq_nonneg _))
    · have hid : (1 - a ^ 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + 2 * a * x 0 * x 1 +
          2 * b * x 0 * x 2 + 2 * c * x 1 * x 2) =
          (1 - a ^ 2) * (x 0 + a * x 1 + b * x 2) ^ 2 +
            ((1 - a ^ 2) * x 1 + (c - a * b) * x 2) ^ 2 +
            (1 + 2 * a * b * c - a ^ 2 - b ^ 2 - c ^ 2) * x 2 ^ 2 := by
        ring
      have hpos : 0 < 1 - a ^ 2 := sub_pos.mpr ha_lt
      have hrhs : 0 ≤ (1 - a ^ 2) * (x 0 + a * x 1 + b * x 2) ^ 2 +
          ((1 - a ^ 2) * x 1 + (c - a * b) * x 2) ^ 2 +
          (1 + 2 * a * b * c - a ^ 2 - b ^ 2 - c ^ 2) * x 2 ^ 2 :=
        add_nonneg (add_nonneg (mul_nonneg hpos.le (sq_nonneg _)) (sq_nonneg _))
          (mul_nonneg hdet (sq_nonneg _))
      rw [← hid] at hrhs
      exact nonneg_of_mul_nonneg_right hrhs hpos

/-- Flat-face copositivity criterion: `unitDiagSymm3 (-1) b c` is copositive if and only if
`-1 ≤ b`, `-1 ≤ c`, and `0 ≤ b + c`. -/
theorem isCopositive_unitDiagSymm3_neg_one_iff (b c : ℝ) :
    IsCopositive (unitDiagSymm3 (-1) b c) ↔ -1 ≤ b ∧ -1 ≤ c ∧ 0 ≤ b + c := by
  constructor
  · intro hM
    have hb : -1 ≤ b := by
      have h := IsCopositive.neg_sqrt_mul_le hM 0 2
      simpa using h
    have hc : -1 ≤ c := by
      have h := IsCopositive.neg_sqrt_mul_le hM 1 2
      simpa using h
    have hsum : 0 ≤ b + c := by
      by_contra hlt
      push Not at hlt
      let x : Fin 3 → ℝ := fun | 0 => 1 | 1 => 1 | 2 => -(b + c)
      have hx : ∀ i, 0 ≤ x i := fun i ↦ by
        match i with | 0 | 1 => norm_num [x] | 2 => change 0 ≤ -(b + c); linarith
      have hq := hM.dotProduct_mulVec_nonneg hx
      rw [unitDiagSymm3_def, dotProduct_symmMatrix3_mulVec] at hq
      change 0 ≤ 1 * 1 ^ 2 + 1 * 1 ^ 2 + 1 * (-(b + c)) ^ 2 + 2 * (-1) * 1 * 1 +
        2 * b * 1 * (-(b + c)) + 2 * c * 1 * (-(b + c)) at hq
      nlinarith
    exact ⟨hb, hc, hsum⟩
  · rintro ⟨hb, hc, hsum⟩
    refine isCopositive_iff.2 ⟨isSymm_unitDiagSymm3 _ _ _, fun x hx ↦ ?_⟩
    rw [unitDiagSymm3_def, dotProduct_symmMatrix3_mulVec]
    by_cases hbc : 0 ≤ b ∧ 0 ≤ c
    · nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 2),
        mul_nonneg (hx 0) (hx 2), mul_nonneg (hx 1) (hx 2)]
    · rcases lt_or_ge b 0 with hb_neg | hb_nn
      · let c' : ℝ := min c 1
        have hc'_nonneg : 0 ≤ b + c' := by
          rcases le_total c 1 with hc1 | hc1
          · simp [c', min_eq_left hc1, hsum]
          · simp [c', min_eq_right hc1]; linarith
        have hc'_le : c' ≤ 1 := min_le_right _ _
        have hc'_ge : -1 ≤ c' := by linarith
        have hc_sub : 0 ≤ c - c' := sub_nonneg.2 (min_le_left _ _)
        have hid : 1 * x 0 ^ 2 + 1 * x 1 ^ 2 + 1 * x 2 ^ 2 + 2 * (-1) * x 0 * x 1 +
            2 * b * x 0 * x 2 + 2 * c * x 1 * x 2 =
            (x 0 - x 1 - c' * x 2) ^ 2 + (1 - c' ^ 2) * x 2 ^ 2 +
              2 * (b + c') * x 0 * x 2 + 2 * (c - c') * x 1 * x 2 := by
          ring
        rw [hid]
        have h1c : 0 ≤ 1 - c' ^ 2 := by nlinarith
        nlinarith [sq_nonneg (x 0 - x 1 - c' * x 2), mul_nonneg h1c (sq_nonneg (x 2)),
          mul_nonneg (mul_nonneg hc'_nonneg (hx 0)) (hx 2),
          mul_nonneg (mul_nonneg hc_sub (hx 1)) (hx 2)]
      · have hc_neg : c < 0 := by
          by_contra hc_nn
          exact hbc ⟨hb_nn, not_lt.1 hc_nn⟩
        let b' : ℝ := min b 1
        have hb'_nonneg : 0 ≤ c + b' := by
          rcases le_total b 1 with hb1 | hb1
          · simp [b', min_eq_left hb1]; linarith
          · simp [b', min_eq_right hb1]; linarith
        have hb'_le : b' ≤ 1 := min_le_right _ _
        have hb'_ge : -1 ≤ b' := by linarith
        have hb_sub : 0 ≤ b - b' := sub_nonneg.2 (min_le_left _ _)
        have hid : 1 * x 0 ^ 2 + 1 * x 1 ^ 2 + 1 * x 2 ^ 2 + 2 * (-1) * x 0 * x 1 +
            2 * b * x 0 * x 2 + 2 * c * x 1 * x 2 =
            (x 1 - x 0 - b' * x 2) ^ 2 + (1 - b' ^ 2) * x 2 ^ 2 +
              2 * (c + b') * x 1 * x 2 + 2 * (b - b') * x 0 * x 2 := by
          ring
        rw [hid]
        have h1b : 0 ≤ 1 - b' ^ 2 := by nlinarith
        nlinarith [sq_nonneg (x 1 - x 0 - b' * x 2), mul_nonneg h1b (sq_nonneg (x 2)),
          mul_nonneg (mul_nonneg hb'_nonneg (hx 1)) (hx 2),
          mul_nonneg (mul_nonneg hb_sub (hx 0)) (hx 2)]

/-- Cyclic permutation invariance of copositivity for `unitDiagSymm3`. -/
theorem isCopositive_unitDiagSymm3_cycle (a b c : ℝ) :
    IsCopositive (unitDiagSymm3 a b c) ↔ IsCopositive (unitDiagSymm3 c a b) := by
  constructor
  · intro h
    refine isCopositive_iff.2 ⟨isSymm_unitDiagSymm3 _ _ _, fun x hx ↦ ?_⟩
    let y : Fin 3 → ℝ := fun | 0 => x 2 | 1 => x 0 | 2 => x 1
    have hperm := h.dotProduct_mulVec_nonneg (x := y) fun i ↦ by
      match i with | 0 => exact hx 2 | 1 => exact hx 0 | 2 => exact hx 1
    rw [unitDiagSymm3_def, dotProduct_symmMatrix3_mulVec] at hperm ⊢
    change 0 ≤ 1 * x 2 ^ 2 + 1 * x 0 ^ 2 + 1 * x 1 ^ 2 + 2 * a * x 2 * x 0 +
      2 * b * x 2 * x 1 + 2 * c * x 0 * x 1 at hperm
    linarith
  · intro h
    refine isCopositive_iff.2 ⟨isSymm_unitDiagSymm3 _ _ _, fun x hx ↦ ?_⟩
    let y : Fin 3 → ℝ := fun | 0 => x 1 | 1 => x 2 | 2 => x 0
    have hperm := h.dotProduct_mulVec_nonneg (x := y) fun i ↦ by
      match i with | 0 => exact hx 1 | 1 => exact hx 2 | 2 => exact hx 0
    rw [unitDiagSymm3_def, dotProduct_symmMatrix3_mulVec] at hperm ⊢
    change 0 ≤ 1 * x 1 ^ 2 + 1 * x 2 ^ 2 + 1 * x 0 ^ 2 + 2 * c * x 1 * x 2 +
      2 * a * x 1 * x 0 + 2 * b * x 2 * x 0 at hperm
    linarith

/-- Second flat-face copositivity criterion: `unitDiagSymm3 a (-1) c` is copositive if and only
if `-1 ≤ a`, `-1 ≤ c`, and `0 ≤ a + c`. -/
theorem isCopositive_unitDiagSymm3_neg_one_mid_iff (a c : ℝ) :
    IsCopositive (unitDiagSymm3 a (-1) c) ↔ -1 ≤ a ∧ -1 ≤ c ∧ 0 ≤ a + c := by
  rw [isCopositive_unitDiagSymm3_cycle, isCopositive_unitDiagSymm3_cycle,
    isCopositive_unitDiagSymm3_neg_one_iff]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h2, h1, by linarith⟩

/-- Third flat-face copositivity criterion: `unitDiagSymm3 a b (-1)` is copositive if and only if
`-1 ≤ a`, `-1 ≤ b`, and `0 ≤ a + b`. -/
theorem isCopositive_unitDiagSymm3_neg_one_last_iff (a b : ℝ) :
    IsCopositive (unitDiagSymm3 a b (-1)) ↔ -1 ≤ a ∧ -1 ≤ b ∧ 0 ≤ a + b := by
  rw [isCopositive_unitDiagSymm3_cycle, isCopositive_unitDiagSymm3_neg_one_iff]

/-! ### Benchmark witnesses and slice-cone disproof (`paper.tex:131, 183-213`) -/

/-- The unit-diagonal slice `unitDiagCopositiveMatrices3` is an affine slice of the cone
`copositiveMatrices 3` rather than a cone itself: `(1 : Matrix (Fin 3) (Fin 3) ℝ)` belongs to
`unitDiagCopositiveMatrices3`, whereas `0` and `(2 : ℝ) • 1` do not (indeed
`c • A ∈ unitDiagCopositiveMatrices3` forces `c = 1`); in off-diagonal $\mathbb{R}^3$ coordinates,
`unitDiagSymm3 (-1 / 2) (-1 / 2) (-1 / 2)` belongs to `unitDiagCopositiveMatrices3`, whereas
doubling its off-diagonal entries to `unitDiagSymm3 (-1) (-1) (-1)` leaves
`unitDiagCopositiveMatrices3`. -/
theorem unitDiagCopositiveMatrices3_not_cone :
    (1 : Matrix (Fin 3) (Fin 3) ℝ) ∈ unitDiagCopositiveMatrices3 ∧
      (0 : Matrix (Fin 3) (Fin 3) ℝ) ∉ unitDiagCopositiveMatrices3 ∧
      (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∉ unitDiagCopositiveMatrices3 ∧
      (∀ (c : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ),
        A ∈ unitDiagCopositiveMatrices3 → c • A ∈ unitDiagCopositiveMatrices3 → c = 1) ∧
      unitDiagSymm3 (-1 / 2) (-1 / 2) (-1 / 2) ∈ unitDiagCopositiveMatrices3 ∧
      unitDiagSymm3 (-1) (-1) (-1) ∉ unitDiagCopositiveMatrices3 := by
  refine ⟨intrinsicInterior_subset one_mem_intrinsicInterior_unitDiagCopositiveMatrices3,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hdiag := (mem_unitDiagCopositiveMatrices3_iff.1 h0).2 0
    norm_num at hdiag
  · intro h2
    have hdiag := (mem_unitDiagCopositiveMatrices3_iff.1 h2).2 0
    norm_num at hdiag
  · intro c A hA hcA
    have h1 := (mem_unitDiagCopositiveMatrices3_iff.1 hA).2 0
    have h2 := (mem_unitDiagCopositiveMatrices3_iff.1 hcA).2 0
    simp only [Matrix.smul_apply, smul_eq_mul, h1, mul_one] at h2
    exact h2
  · refine mem_unitDiagCopositiveMatrices3_iff.2
      ⟨isCopositive_iff.2 ⟨isSymm_unitDiagSymm3 _ _ _, fun y _ ↦ ?_⟩,
        fun i ↦ unitDiagSymm3_diag _ _ _ i⟩
    rw [unitDiagSymm3_def, dotProduct_symmMatrix3_mulVec]
    have hid :
        1 * y 0 ^ 2 + 1 * y 1 ^ 2 + 1 * y 2 ^ 2 + 2 * (-1 / 2) * y 0 * y 1 +
          2 * (-1 / 2) * y 0 * y 2 + 2 * (-1 / 2) * y 1 * y 2 =
        ((y 0 - y 1) ^ 2 + (y 0 - y 2) ^ 2 + (y 1 - y 2) ^ 2) / 2 := by
      ring
    rw [hid]
    positivity
  · intro hm
    have hcop := (mem_unitDiagCopositiveMatrices3_iff.1 hm).1
    have hsum := ((isCopositive_unitDiagSymm3_neg_one_iff (-1) (-1)).1 hcop).2.2
    norm_num at hsum

/-- The curved-boundary corner matrix `unitDiagSymm3 (-1) (-1) 1` lies in `curvedBoundary3` and has
determinant `0`. -/
theorem example_curvedBoundary_corner :
    unitDiagSymm3 (-1) (-1) 1 ∈ curvedBoundary3 ∧ (unitDiagSymm3 (-1) (-1) 1).det = 0 := by
  have hcop : IsCopositive (unitDiagSymm3 (-1) (-1) 1) :=
    (isCopositive_unitDiagSymm3_neg_one_iff (-1) 1).2 ⟨le_rfl, by norm_num, by norm_num⟩
  have hmem : unitDiagSymm3 (-1) (-1) 1 ∈ unitDiagCopositiveMatrices3 :=
    mem_unitDiagCopositiveMatrices3_iff.2 ⟨hcop, fun i ↦ unitDiagSymm3_diag _ _ _ i⟩
  let y : Fin 3 → ℝ := fun | 0 => 1 | 1 => 1 | 2 => 0
  refine ⟨mem_curvedBoundary3_iff.2
    ⟨mem_intrinsicFrontier_unitDiagCopositiveMatrices3_iff.2 ⟨hmem, y, ?_, ?_, ?_⟩, by simp⟩, ?_⟩
  · intro h0; have := congrFun h0 0; norm_num [y] at this
  · intro i; match i with | 0 | 1 | 2 => norm_num [y]
  · rw [unitDiagSymm3_def, dotProduct_symmMatrix3_mulVec]
    change 1 * 1 ^ 2 + 1 * 1 ^ 2 + 1 * 0 ^ 2 + 2 * (-1) * 1 * 1 + 2 * (-1) * 1 * 0 +
      2 * 1 * 1 * 0 = 0
    norm_num
  · rw [det_unitDiagSymm3]; norm_num

/-- The matrix `unitDiagSymm3 (1/2) (1/2) (1/2)` lies in the intrinsic interior of
`unitDiagCopositiveMatrices3`, but has determinant `1 / 2` (and hence is nonsingular). -/
theorem example_half_det_ne_zero :
    (unitDiagSymm3 (1 / 2) (1 / 2) (1 / 2)).det = 1 / 2 ∧
      (unitDiagSymm3 (1 / 2) (1 / 2) (1 / 2)).det ≠ 0 ∧
      unitDiagSymm3 (1 / 2) (1 / 2) (1 / 2) ∈ intrinsicInterior ℝ unitDiagCopositiveMatrices3 ∧
      unitDiagSymm3 (1 / 2) (1 / 2) (1 / 2) ∉ intrinsicFrontier ℝ unitDiagCopositiveMatrices3 := by
  have hcop : IsCopositive (unitDiagSymm3 (1 / 2) (1 / 2) (1 / 2)) :=
    isCopositive_of_nonneg (isSymm_unitDiagSymm3 _ _ _) fun i j ↦ by
      match i, j with
      | 0, 0 | 1, 1 | 2, 2 => simp
      | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 1, 2 | 2, 1 => simp
  have hmem : unitDiagSymm3 (1 / 2) (1 / 2) (1 / 2) ∈ unitDiagCopositiveMatrices3 :=
    mem_unitDiagCopositiveMatrices3_iff.2 ⟨hcop, fun i ↦ unitDiagSymm3_diag _ _ _ i⟩
  have hnfront :
      unitDiagSymm3 (1 / 2) (1 / 2) (1 / 2) ∉ intrinsicFrontier ℝ unitDiagCopositiveMatrices3 := by
    rw [mem_intrinsicFrontier_unitDiagCopositiveMatrices3_iff]
    rintro ⟨_, y, hy_ne, hy_nn, hy_zero⟩
    rw [unitDiagSymm3_def, dotProduct_symmMatrix3_mulVec] at hy_zero
    have hy0 : y 0 = 0 := by
      nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2),
        mul_nonneg (hy_nn 0) (hy_nn 1), mul_nonneg (hy_nn 0) (hy_nn 2),
        mul_nonneg (hy_nn 1) (hy_nn 2)]
    have hy1 : y 1 = 0 := by
      nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2),
        mul_nonneg (hy_nn 0) (hy_nn 1), mul_nonneg (hy_nn 0) (hy_nn 2),
        mul_nonneg (hy_nn 1) (hy_nn 2)]
    have hy2 : y 2 = 0 := by
      nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2),
        mul_nonneg (hy_nn 0) (hy_nn 1), mul_nonneg (hy_nn 0) (hy_nn 2),
        mul_nonneg (hy_nn 1) (hy_nn 2)]
    exact hy_ne (funext fun i ↦ by
      match i with | 0 => exact hy0 | 1 => exact hy1 | 2 => exact hy2)
  have hint :
      unitDiagSymm3 (1 / 2) (1 / 2) (1 / 2) ∈ intrinsicInterior ℝ unitDiagCopositiveMatrices3 := by
    have hspan : unitDiagSymm3 (1 / 2) (1 / 2) (1 / 2) ∈
        affineSpan ℝ unitDiagCopositiveMatrices3 := subset_affineSpan ℝ _ hmem
    refine mem_intrinsicInterior.2 ⟨⟨_, hspan⟩, ?_, rfl⟩
    by_contra hnint
    exact hnfront (mem_intrinsicFrontier.2 ⟨⟨_, hspan⟩, ⟨subset_closure hmem, hnint⟩, rfl⟩)
  have hdet : (unitDiagSymm3 (1 / 2) (1 / 2) (1 / 2)).det = 1 / 2 := by
    rw [det_unitDiagSymm3]; norm_num
  exact ⟨hdet, by rw [hdet]; norm_num, hint, hnfront⟩

/-- The singular matrix `unitDiagSymm3 (1/2) (1/2) (-1/2)` has determinant `0` and lies in the
intrinsic interior of `unitDiagCopositiveMatrices3` (and hence not on its intrinsic frontier). -/
theorem example_singular_not_on_frontier :
    (unitDiagSymm3 (1 / 2) (1 / 2) (-1 / 2)).det = 0 ∧
      unitDiagSymm3 (1 / 2) (1 / 2) (-1 / 2) ∈ intrinsicInterior ℝ unitDiagCopositiveMatrices3 ∧
      unitDiagSymm3 (1 / 2) (1 / 2) (-1 / 2) ∉
        intrinsicFrontier ℝ unitDiagCopositiveMatrices3 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := unitDiagSymm3 (1 / 2) (1 / 2) (-1 / 2)
  have hquad (y : Fin 3 → ℝ) :
      y ⬝ᵥ (M *ᵥ y) = y 0 ^ 2 + y 0 * (y 1 + y 2) + (y 1 - y 2) ^ 2 + y 1 * y 2 := by
    dsimp only [M]
    rw [unitDiagSymm3_def, dotProduct_symmMatrix3_mulVec]
    ring
  have hcop : IsCopositive M :=
    isCopositive_iff.2 ⟨isSymm_unitDiagSymm3 _ _ _, fun y hy ↦ by
      rw [hquad]
      nlinarith [sq_nonneg (y 0), sq_nonneg (y 1 - y 2),
        mul_nonneg (hy 0) (add_nonneg (hy 1) (hy 2)), mul_nonneg (hy 1) (hy 2)]⟩
  have hmem : M ∈ unitDiagCopositiveMatrices3 :=
    mem_unitDiagCopositiveMatrices3_iff.2 ⟨hcop, fun i ↦ unitDiagSymm3_diag _ _ _ i⟩
  have hnfront : M ∉ intrinsicFrontier ℝ unitDiagCopositiveMatrices3 := by
    rw [mem_intrinsicFrontier_unitDiagCopositiveMatrices3_iff]
    rintro ⟨_, y, hy_ne, hy_nn, hy_zero⟩
    rw [hquad] at hy_zero
    have hy0_nn : 0 ≤ y 0 * (y 1 + y 2) := mul_nonneg (hy_nn 0) (add_nonneg (hy_nn 1) (hy_nn 2))
    have hy12_nn : 0 ≤ y 1 * y 2 := mul_nonneg (hy_nn 1) (hy_nn 2)
    have hy0_sq : y 0 ^ 2 = 0 := by
      nlinarith [sq_nonneg (y 0), sq_nonneg (y 1 - y 2)]
    have hdiff_sq : (y 1 - y 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (y 0), sq_nonneg (y 1 - y 2)]
    have hy12_zero : y 1 * y 2 = 0 := by
      nlinarith [sq_nonneg (y 0), sq_nonneg (y 1 - y 2)]
    have hy0 : y 0 = 0 := sq_eq_zero_iff.1 hy0_sq
    have hy12_eq : y 1 = y 2 := sub_eq_zero.1 (sq_eq_zero_iff.1 hdiff_sq)
    have hy1 : y 1 = 0 := by
      rw [hy12_eq, ← sq] at hy12_zero; rw [hy12_eq]; exact sq_eq_zero_iff.1 hy12_zero
    have hy2 : y 2 = 0 := by linarith
    exact hy_ne (funext fun i ↦ by
      match i with | 0 => exact hy0 | 1 => exact hy1 | 2 => exact hy2)
  have hint : M ∈ intrinsicInterior ℝ unitDiagCopositiveMatrices3 := by
    have hspan : M ∈ affineSpan ℝ unitDiagCopositiveMatrices3 := subset_affineSpan ℝ _ hmem
    refine mem_intrinsicInterior.2 ⟨⟨_, hspan⟩, ?_, rfl⟩
    by_contra hnint
    exact hnfront (mem_intrinsicFrontier.2 ⟨⟨_, hspan⟩, ⟨subset_closure hmem, hnint⟩, rfl⟩)
  exact ⟨by rw [det_unitDiagSymm3]; norm_num, hint, hnfront⟩

end Papers.arxiv_2401_06023
