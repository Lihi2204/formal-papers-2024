module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Leblanc, Aiky Rasolomanana, Marco
   Armenta, "Hidden Activations Are Not Enough: A General Approach to Neural Network
   Predictions", arXiv:2409.13163 (v1), https://arxiv.org/abs/2409.13163v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_13163.QuiverInvariance
public import Papers.arxiv_2409_13163.DecisionRegions
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.LinearAlgebra.Matrix.Vec

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Matrix Norm Bounds and Decision-Region Classification

This module formalizes the classification equivalence and matrix-norm bounds of Leblanc,
Rasolomanana, and Armenta (`arXiv:2409.13163v1`, Section 4) on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers under standard Lean axioms:

- decision-region and tie-locus characterizations of `N.inducedMatrix x` in terms of the logit
  network function `N.networkFunction x`, together with their invariance under neural network
  isomorphisms (`IsIsomorphic`);
- the $\ell^\infty$-operator norm inequality `‖evalMatOnes M‖ ≤ ‖M‖` via the operator-norm
  quotient at `1_d`;
- the finite-dimensional $\ell^p \le \ell^1$ inequality `‖WithLp.toLp p w‖ ≤ ‖WithLp.toLp 1 w‖`
  for `1 ≤ p ≤ ∞` and the row-sum flattening inequality
  `‖WithLp.toLp p (evalMatOnes M)‖ ≤ ‖WithLp.toLp 1 (Matrix.vec M)‖`;
- Theorem 4.5 (`thm_matrixNorm_infty`, `thm_matrixNorm_infty_toLp`, `thm_matrixNorm_vec_one`, and
  `thm_matrixNorm`), bounding output logit differences in max-norm and $\ell^p$-norm ($1 \le p \le
  \infty$) by the $\ell^\infty$-operator norm and flattened $\ell^1$-norm of induced matrix
  differences.

## Main declarations

- `Papers.arxiv_2409_13163.mem_decisionRegion_inducedMatrix_iff`
- `Papers.arxiv_2409_13163.mem_undecidedRegion_inducedMatrix_iff`
- `Papers.arxiv_2409_13163.mem_decisionRegion_inducedMatrix_iff_of_isIsomorphic`
- `Papers.arxiv_2409_13163.mem_undecidedRegion_inducedMatrix_iff_of_isIsomorphic`
- `Papers.arxiv_2409_13163.norm_ones_eq_one_of_pos`
- `Papers.arxiv_2409_13163.div_norm_ones_mulVec_eq_norm_evalMatOnes`
- `Papers.arxiv_2409_13163.div_norm_ones_mulVec_le_linfty_opNorm`
- `Papers.arxiv_2409_13163.norm_evalMatOnes_le_linfty_opNorm`
- `Papers.arxiv_2409_13163.norm_toLp_one_eq_sum`
- `Papers.arxiv_2409_13163.piLp_norm_le_one_of_one_le`
- `Papers.arxiv_2409_13163.norm_toLp_one_evalMatOnes_le_vec`
- `Papers.arxiv_2409_13163.lpNorm_evalMatOnes_le_l1Norm_vec`
- `Papers.arxiv_2409_13163.thm_matrixNorm_infty`
- `Papers.arxiv_2409_13163.thm_matrixNorm_infty_toLp`
- `Papers.arxiv_2409_13163.thm_matrixNorm_vec_one`
- `Papers.arxiv_2409_13163.thm_matrixNorm`

## Source correspondence

- `main.tex` (`arXiv:2409.13163v1`), Section 4 (lines 244--307).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_13163

open scoped BigOperators ENNReal Matrix Matrix.Norms.Operator

/-! ### Classification equivalence via logits and induced matrices -/

section ClassificationDecisionRegions

variable {Q : Type*} [Quiver Q] [Finite Q] [∀ u v : Q, Finite (u ⟶ v)]
variable {d k : ℕ} {arch : NetworkQuiver Q d k}

/-- On a valid input `x`, the induced matrix `N.inducedMatrix x` lies in `decisionRegion k d j`
if and only if the `j`-th output logit strictly exceeds every other output logit. -/
theorem mem_decisionRegion_inducedMatrix_iff (N : NeuralNetwork arch)
    {x : Fin d → ℝ} (hx : N.ValidInput x) (j : Fin k) :
    N.inducedMatrix x ∈ decisionRegion k d j ↔
      ∀ i : Fin k, j ≠ i → N.networkFunction x i < N.networkFunction x j := by
  rw [mem_decisionRegion_iff, ← networkFunction_eq_evalMatOnes_inducedMatrix N hx]

/-- On a valid input `x`, the induced matrix `N.inducedMatrix x` lies in `undecidedRegion k d`
if and only if no output logit strictly dominates all other output logits. -/
theorem mem_undecidedRegion_inducedMatrix_iff (N : NeuralNetwork arch)
    {x : Fin d → ℝ} (hx : N.ValidInput x) :
    N.inducedMatrix x ∈ undecidedRegion k d ↔
      ∀ j : Fin k, ∃ i : Fin k, j ≠ i ∧ N.networkFunction x j ≤ N.networkFunction x i := by
  rw [mem_undecidedRegion_iff]
  refine forall_congr' fun j ↦ ?_
  rw [mem_decisionRegion_inducedMatrix_iff N hx j]
  push Not
  rfl

/-- Isomorphic neural networks assign valid inputs to the exact same class decision regions. -/
theorem mem_decisionRegion_inducedMatrix_iff_of_isIsomorphic {N₁ N₂ : NeuralNetwork arch}
    (hIso : IsIsomorphic N₁ N₂) {x : Fin d → ℝ} (hx : N₁.ValidInput x) (j : Fin k) :
    N₁.inducedMatrix x ∈ decisionRegion k d j ↔
      N₂.inducedMatrix x ∈ decisionRegion k d j := by
  rw [thm_sameMatrices hIso hx]

/-- Isomorphic neural networks have the exact same undecided tie locus on valid inputs. -/
theorem mem_undecidedRegion_inducedMatrix_iff_of_isIsomorphic {N₁ N₂ : NeuralNetwork arch}
    (hIso : IsIsomorphic N₁ N₂) {x : Fin d → ℝ} (hx : N₁.ValidInput x) :
    N₁.inducedMatrix x ∈ undecidedRegion k d ↔
      N₂.inducedMatrix x ∈ undecidedRegion k d := by
  rw [thm_sameMatrices hIso hx]

end ClassificationDecisionRegions

/-! ### Matrix $\ell^\infty$-operator norm vs. max-norm of row-sum evaluation -/

section LinftyOperatorNorm

/-- The max-norm of the all-ones vector `(1 : Fin d → ℝ)` equals `1` whenever `0 < d`. -/
theorem norm_ones_eq_one_of_pos {d : ℕ} (hd : 0 < d) :
    ‖(1 : Fin d → ℝ)‖ = 1 := by
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    simp
  · have h := norm_le_pi_norm (1 : Fin d → ℝ) ⟨0, hd⟩
    simpa using h

/-- For `0 < d`, dividing the max-norm of `M *ᵥ 1` by the max-norm of `1` recovers
`‖evalMatOnes M‖`. -/
theorem div_norm_ones_mulVec_eq_norm_evalMatOnes {k d : ℕ} (hd : 0 < d)
    (M : Matrix (Fin k) (Fin d) ℝ) :
    ‖M *ᵥ 1‖ / ‖(1 : Fin d → ℝ)‖ = ‖evalMatOnes M‖ := by
  rw [norm_ones_eq_one_of_pos hd, div_one, ← evalMatOnes_def]

/-- For `0 < d`, the Rayleigh quotient of `M` at the all-ones vector is bounded above by the
$\ell^\infty$-operator norm of `M`. -/
theorem div_norm_ones_mulVec_le_linfty_opNorm {k d : ℕ} (hd : 0 < d)
    (M : Matrix (Fin k) (Fin d) ℝ) :
    ‖M *ᵥ 1‖ / ‖(1 : Fin d → ℝ)‖ ≤ ‖M‖ := by
  have h1_pos : 0 < ‖(1 : Fin d → ℝ)‖ := by
    rw [norm_ones_eq_one_of_pos hd]
    exact one_pos
  rw [div_le_iff₀ h1_pos]
  exact Matrix.linfty_opNorm_mulVec M 1

/-- The max-norm of the row-sum evaluation `evalMatOnes M` is at most the
$\ell^\infty$-operator norm `‖M‖`. -/
theorem norm_evalMatOnes_le_linfty_opNorm {k d : ℕ} (M : Matrix (Fin k) (Fin d) ℝ) :
    ‖evalMatOnes M‖ ≤ ‖M‖ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hzero : evalMatOnes M = 0 := by
      ext j
      simp [evalMatOnes_apply]
    rw [hzero, norm_zero]
    exact norm_nonneg M
  · rw [← div_norm_ones_mulVec_eq_norm_evalMatOnes hd M]
    exact div_norm_ones_mulVec_le_linfty_opNorm hd M

end LinftyOperatorNorm

/-! ### Flattened $\ell^1$-norm vs. vector $\ell^p$-norm ($1 \le p \le \infty$) -/

section FlattenedL1AndPiLp

/-- The $\ell^1$-norm of `WithLp.toLp 1 v` equals the finite sum `∑ i, ‖v i‖`. -/
theorem norm_toLp_one_eq_sum {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖WithLp.toLp 1 v‖ = ∑ i : ι, ‖v i‖ := by
  simpa using PiLp.norm_eq_of_L1 (WithLp.toLp 1 v)

/-- For `1 ≤ p ≤ ∞`, the $\ell^p$-norm of a finite-dimensional real vector is bounded above by its
$\ell^1$-norm. -/
theorem piLp_norm_le_one_of_one_le {k : ℕ} (w : Fin k → ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ‖WithLp.toLp p w‖ ≤ ‖WithLp.toLp 1 w‖ := by
  rw [norm_toLp_one_eq_sum]
  by_cases hp_top : p = ⊤
  · subst hp_top
    rw [PiLp.norm_toLp, pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ ↦ norm_nonneg (w i))]
    intro j
    exact Finset.single_le_sum (fun i _ ↦ norm_nonneg (w i)) (Finset.mem_univ j)
  · have hp1 : 1 ≤ p.toReal := by
      simpa using ENNReal.toReal_mono hp_top hp
    have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp1
    rw [PiLp.norm_eq_sum hp_pos (WithLp.toLp p w)]
    set S : ℝ := ∑ i : Fin k, ‖w i‖
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ norm_nonneg (w i)
    by_cases hS_zero : S = 0
    · have hwi : ∀ i : Fin k, ‖w i‖ = 0 := fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ norm_nonneg (w j))).mp
          hS_zero i (Finset.mem_univ i)
      have hzero_sum : (∑ i : Fin k, ‖(WithLp.toLp p w) i‖ ^ p.toReal) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [PiLp.toLp_apply, hwi i, Real.zero_rpow hp_pos.ne']
      rw [hzero_sum, Real.zero_rpow (one_div_pos.mpr hp_pos).ne', ← hS_zero]
    · have hS_pos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS_zero)
      have hterm : ∀ i : Fin k, ‖w i‖ ^ p.toReal ≤ (‖w i‖ / S) * S ^ p.toReal := by
        intro i
        have hi_le_S : ‖w i‖ ≤ S :=
          Finset.single_le_sum (fun j _ ↦ norm_nonneg (w j)) (Finset.mem_univ i)
        have hu_le1 : ‖w i‖ / S ≤ 1 := div_le_one_of_le₀ hi_le_S hS_pos.le
        have hpow_le : (‖w i‖ / S) ^ p.toReal ≤ ‖w i‖ / S := by
          by_cases hu0 : ‖w i‖ = 0
          · simp [hu0, Real.zero_rpow hp_pos.ne']
          · have hu_pos : 0 < ‖w i‖ / S :=
              div_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0)) hS_pos
            simpa using Real.rpow_le_rpow_of_exponent_ge hu_pos hu_le1 hp1
        calc
          ‖w i‖ ^ p.toReal = ((‖w i‖ / S) * S) ^ p.toReal := by
            rw [div_mul_cancel₀ _ hS_pos.ne']
          _ = (‖w i‖ / S) ^ p.toReal * S ^ p.toReal :=
            Real.mul_rpow (div_nonneg (norm_nonneg _) hS_pos.le) hS_pos.le
          _ ≤ (‖w i‖ / S) * S ^ p.toReal :=
            mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hS_pos.le _)
      have hsum_le : ∑ i : Fin k, ‖w i‖ ^ p.toReal ≤ S ^ p.toReal := by
        calc
          ∑ i : Fin k, ‖w i‖ ^ p.toReal
              ≤ ∑ i : Fin k, (‖w i‖ / S) * S ^ p.toReal :=
                Finset.sum_le_sum fun i _ ↦ hterm i
          _ = (∑ i : Fin k, ‖w i‖ / S) * S ^ p.toReal := (Finset.sum_mul _ _ _).symm
          _ = ((∑ i : Fin k, ‖w i‖) / S) * S ^ p.toReal := by rw [Finset.sum_div]
          _ = S ^ p.toReal := by rw [div_self hS_pos.ne', one_mul]
      have hsum_nonneg : 0 ≤ ∑ i : Fin k, ‖w i‖ ^ p.toReal :=
        Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _
      calc
        (∑ i : Fin k, ‖w i‖ ^ p.toReal) ^ (1 / p.toReal)
            ≤ (S ^ p.toReal) ^ (1 / p.toReal) :=
              Real.rpow_le_rpow hsum_nonneg hsum_le (one_div_nonneg.mpr hp_pos.le)
        _ = S ^ (p.toReal * (1 / p.toReal)) := (Real.rpow_mul hS_pos.le _ _).symm
        _ = S := by rw [mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- The $\ell^1$-norm of `evalMatOnes M` is bounded above by the $\ell^1$-norm of the flattened
column-major vectorization `Matrix.vec M`. -/
theorem norm_toLp_one_evalMatOnes_le_vec {k d : ℕ} (M : Matrix (Fin k) (Fin d) ℝ) :
    ‖WithLp.toLp 1 (evalMatOnes M)‖ ≤ ‖WithLp.toLp 1 (Matrix.vec M)‖ := by
  rw [norm_toLp_one_eq_sum, norm_toLp_one_eq_sum]
  calc
    ∑ i₁ : Fin k, ‖evalMatOnes M i₁‖
        = ∑ i₁ : Fin k, ‖∑ i₂ : Fin d, M i₁ i₂‖ := by
          refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
          rw [evalMatOnes_apply]
    _ ≤ ∑ i₁ : Fin k, ∑ i₂ : Fin d, ‖M i₁ i₂‖ :=
          Finset.sum_le_sum fun i₁ _ ↦ norm_sum_le _ _
    _ = ∑ i₂ : Fin d, ∑ i₁ : Fin k, ‖M i₁ i₂‖ := Finset.sum_comm
    _ = ∑ ij : Fin d × Fin k, ‖Matrix.vec M ij‖ := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun i₁ _ ↦ ?_
          rw [Matrix.vec_eq_uncurry]
          rfl

/-- For `1 ≤ p ≤ ∞`, the $\ell^p$-norm of `evalMatOnes M` is bounded above by the $\ell^1$-norm
of `Matrix.vec M`. -/
theorem lpNorm_evalMatOnes_le_l1Norm_vec {k d : ℕ} (M : Matrix (Fin k) (Fin d) ℝ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ‖WithLp.toLp p (evalMatOnes M)‖ ≤ ‖WithLp.toLp 1 (Matrix.vec M)‖ :=
  (piLp_norm_le_one_of_one_le (evalMatOnes M) hp).trans (norm_toLp_one_evalMatOnes_le_vec M)

end FlattenedL1AndPiLp

/-! ### Matrix norm bounds for neural network outputs (Theorem 4.5) -/

section TheoremMatrixNorm

/-- Output logit differences of a neural network on valid inputs are bounded in max-norm by the
$\ell^\infty$-operator norm of the difference of induced matrices. -/
theorem thm_matrixNorm_infty {Q : Type*} [Quiver Q] [Finite Q] [∀ u v : Q, Finite (u ⟶ v)]
    {d k : ℕ} {arch : NetworkQuiver Q d k} (N : NeuralNetwork arch)
    {x y : Fin d → ℝ} (hx : N.ValidInput x) (hy : N.ValidInput y) :
    ‖N.networkFunction y - N.networkFunction x‖ ≤
      ‖N.inducedMatrix y - N.inducedMatrix x‖ := by
  rw [networkFunction_eq_evalMatOnes_inducedMatrix N hy,
    networkFunction_eq_evalMatOnes_inducedMatrix N hx, ← evalMatOnes_sub]
  exact norm_evalMatOnes_le_linfty_opNorm (N.inducedMatrix y - N.inducedMatrix x)

/-- `PiLp ∞` formulation of the max-norm output bound in terms of the $\ell^\infty$-operator norm
of the induced matrix difference. -/
theorem thm_matrixNorm_infty_toLp {Q : Type*} [Quiver Q] [Finite Q] [∀ u v : Q, Finite (u ⟶ v)]
    {d k : ℕ} {arch : NetworkQuiver Q d k} (N : NeuralNetwork arch)
    {x y : Fin d → ℝ} (hx : N.ValidInput x) (hy : N.ValidInput y) :
    ‖WithLp.toLp ∞ (N.networkFunction y - N.networkFunction x)‖ ≤
      ‖N.inducedMatrix y - N.inducedMatrix x‖ := by
  rw [PiLp.norm_toLp]
  exact thm_matrixNorm_infty N hx hy

/-- For every `1 ≤ p ≤ ∞`, output logit differences of a neural network on valid inputs are
bounded in $\ell^p$-norm by the $\ell^1$-norm of the vectorized induced matrix difference. -/
theorem thm_matrixNorm_vec_one {Q : Type*} [Quiver Q] [Finite Q] [∀ u v : Q, Finite (u ⟶ v)]
    {d k : ℕ} {arch : NetworkQuiver Q d k} (N : NeuralNetwork arch)
    {x y : Fin d → ℝ} (hx : N.ValidInput x) (hy : N.ValidInput y)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ‖WithLp.toLp p (N.networkFunction y - N.networkFunction x)‖ ≤
      ‖WithLp.toLp 1 (Matrix.vec (N.inducedMatrix y - N.inducedMatrix x))‖ := by
  rw [networkFunction_eq_evalMatOnes_inducedMatrix N hy,
    networkFunction_eq_evalMatOnes_inducedMatrix N hx, ← evalMatOnes_sub]
  exact lpNorm_evalMatOnes_le_l1Norm_vec (N.inducedMatrix y - N.inducedMatrix x) hp

/-- Combined matrix-norm comparison for neural network output differences on valid inputs:
the max-norm output difference is bounded by the $\ell^\infty$-operator norm of the induced matrix
difference, and every $\ell^p$-norm ($1 \le p \le \infty$) output difference is bounded by the
$\ell^1$-norm of the vectorized induced matrix difference. -/
theorem thm_matrixNorm {Q : Type*} [Quiver Q] [Finite Q] [∀ u v : Q, Finite (u ⟶ v)]
    {d k : ℕ} {arch : NetworkQuiver Q d k} (N : NeuralNetwork arch)
    {x y : Fin d → ℝ} (hx : N.ValidInput x) (hy : N.ValidInput y) :
    ‖N.networkFunction y - N.networkFunction x‖ ≤
        ‖N.inducedMatrix y - N.inducedMatrix x‖ ∧
      ∀ p : ℝ≥0∞, 1 ≤ p →
        ‖WithLp.toLp p (N.networkFunction y - N.networkFunction x)‖ ≤
          ‖WithLp.toLp 1 (Matrix.vec (N.inducedMatrix y - N.inducedMatrix x))‖ :=
  ⟨thm_matrixNorm_infty N hx hy, fun _ hp ↦ thm_matrixNorm_vec_one N hx hy hp⟩

end TheoremMatrixNorm

end Papers.arxiv_2409_13163
