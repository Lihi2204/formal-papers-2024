module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Benvenuti, Brendan Bialy, Miriam
   Dennis, Matthew Hale, "Guaranteed Feasibility in Differentially Private Linearly Constrained
   Convex Optimization", arXiv:2409.08364 (v1), https://arxiv.org/abs/2409.08364. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08364.PrivateMechanism
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Accuracy Factor and Expected Objective-Gap Bounds (Theorem 3)

Formalization of the Frobenius accuracy factor `\xi` (`\eqref{eq:xi}`), second-moment and
expected Frobenius deviation bounds under `noiseMatrixMeasure`, the augmented constraint-system
encoding `[A; -I_n] x \le (b, 0)` for Problem `(P)`, and repaired pointwise and expected
objective-gap bounds (Theorem 3, `\label{thm:lp_accuracy_e}`) of Benvenuti, Bialy, Dennis, and
Hale, *Guaranteed Feasibility in Differentially Private Linearly Constrained Convex Optimization*
(`arXiv:2409.08364v1`).

## Main declarations

- `Papers.«arxiv-2409.08364».frobeniusNorm` (`_def`, `_eq_sqrt_sum_sq`, `_nonneg`, `_sub_comm`),
  `Papers.«arxiv-2409.08364».mulVec_norm_le_frobeniusNorm_mul_euclNorm`: Frobenius norm API
  bridged to `Matrix.frobeniusSeminormedAddCommGroup` and Euclidean Cauchy–Schwarz bound.
- `Papers.«arxiv-2409.08364».xiBound` (`_def`, `_of_lt`, `_of_not_lt`, `_nonneg`): piecewise
  accuracy factor `\xi` (`\eqref{eq:xi}`).
- `Papers.«arxiv-2409.08364».integrable_frobeniusNorm_perturb_sub`,
  `Papers.«arxiv-2409.08364».integral_sq_perturbMatrix_sub_le`,
  `Papers.«arxiv-2409.08364».integral_frobeniusNorm_perturb_sub_le_xi_of_le`,
  `Papers.«arxiv-2409.08364».integral_frobeniusNorm_perturb_sub_le_xi`: second-moment and
  expected Frobenius deviation bounds under `noiseMatrixMeasure`.
- `Papers.«arxiv-2409.08364».augConstraintMatrix`,
  `Papers.«arxiv-2409.08364».augConstraintRhs`,
  `Papers.«arxiv-2409.08364».mem_augConstraint_halfspace_iff`: augmented polyhedral encoding of
  `A *ᵥ x ≤ b` together with `x ≥ 0`.
- `Papers.«arxiv-2409.08364».objective_gap_le_of_hoffmanBound`,
  `Papers.«arxiv-2409.08364».abs_objective_gap_le_of_hoffmanBound`,
  `Papers.«arxiv-2409.08364».expected_objective_gap_le_of_hoffmanBound`,
  `Papers.«arxiv-2409.08364».expected_objective_gap_le_of_hoffmanBound_halfspace`,
  `Papers.«arxiv-2409.08364».expected_objective_gap_privatizeMatrixMeasure_le_of_hoffmanBound`:
  pointwise and repaired Theorem 3 expected objective-gap bounds using the augmented perturbed
  Hoffman constant.
- `Papers.«arxiv-2409.08364».objective_gap_le_of_slaterMargin`,
  `Papers.«arxiv-2409.08364».expected_objective_gap_le_of_slaterMargin`: Hoffman-free pointwise
  and expected accuracy bounds under a uniform Slater margin `\eta > 0` for `supremumMatrix 𝒜`.

## Source correspondence

- `ACC/LCSS/3-Private_Constraints.tex`: `\eqref{eq:xi}` (`xiBound`, `xiBound_of_lt`,
  `xiBound_of_not_lt`).
- `ACC/LCSS/4-Accuracy.tex` and `ACC/LCSS/5-Appendix.tex` (§ C): `\eqref{eq:xbar}` and
  `\label{thm:lp_accuracy_e}` (`\label{pf:lp_accuracy_e}`): `integral_sq_perturbMatrix_sub_le`,
  `integral_frobeniusNorm_perturb_sub_le_xi`, `objective_gap_le_of_hoffmanBound`,
  `expected_objective_gap_le_of_hoffmanBound`,
  `expected_objective_gap_le_of_hoffmanBound_halfspace`,
  `expected_objective_gap_privatizeMatrixMeasure_le_of_hoffmanBound`,
  `expected_objective_gap_le_of_slaterMargin`.

## Formalization notes

- Theorem 3 (`\label{thm:lp_accuracy_e}`) uses `H_{2,2}(A)` on `{x : A x ≤ b}` alone; applying
  Lemma 4 (`\label{lem:perturbation}`) from `x^*` to `primalFeasibleSet \tilde{A} b` requires
  `[\tilde{A}; -I_n]` (`hoffmanConstant (augConstraintMatrix \tilde{A})` / `H_sup`, or a Slater
  margin `\eta > 0` for `\bar{A}`). In Appendix § C (`5-Appendix.tex:201-214`), the moment
  expansion drops row-length factors on `s_j^2` and introduces a stray `m`;
  `integral_sq_perturbMatrix_sub_le` proves the sharp bound and weakens it to `\xi` (`xiBound`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory LinearProgramming Set
open scoped BigOperators Matrix NNReal

namespace Papers.arxiv_2409_08364

/-! ### Frobenius norm and Euclidean Cauchy–Schwarz helper -/

section FrobeniusNorm

/-- The Frobenius norm `‖A‖_F = √(∑ i, ∑ j, (A i j) ^ 2)` of a real `m × n` matrix, defined via
`Matrix.frobeniusSeminormedAddCommGroup`. -/
def frobeniusNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  @norm (Matrix (Fin m) (Fin n) ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm A

/-- Unfolding formula for `frobeniusNorm`. -/
lemma frobeniusNorm_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNorm A =
      @norm (Matrix (Fin m) (Fin n) ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm A :=
  rfl

/-- Explicit sum-of-squares formula `frobeniusNorm A = √(∑ i, ∑ j, (A i j) ^ 2)`. -/
theorem frobeniusNorm_eq_sqrt_sum_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNorm A = Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2) := by
  let _ : SeminormedAddCommGroup (Matrix (Fin m) (Fin n) ℝ) :=
    Matrix.frobeniusSeminormedAddCommGroup
  rw [frobeniusNorm_def, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  refine congrArg (· ^ (1 / 2 : ℝ)) (Finset.sum_congr rfl fun i _ ↦ ?_)
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]

/-- `frobeniusNorm A` is always nonnegative. -/
lemma frobeniusNorm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ frobeniusNorm A := by
  let _ : SeminormedAddCommGroup (Matrix (Fin m) (Fin n) ℝ) :=
    Matrix.frobeniusSeminormedAddCommGroup
  exact norm_nonneg A

/-- Symmetry of the Frobenius distance: `frobeniusNorm (A - B) = frobeniusNorm (B - A)`. -/
lemma frobeniusNorm_sub_comm {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNorm (A - B) = frobeniusNorm (B - A) := by
  let _ : SeminormedAddCommGroup (Matrix (Fin m) (Fin n) ℝ) :=
    Matrix.frobeniusSeminormedAddCommGroup
  exact norm_sub_rev A B

private lemma frobeniusNorm_le_of_entry_sq_le {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℝ}
    (hsq : ∀ i j, (A i j) ^ 2 ≤ (B i j) ^ 2) : frobeniusNorm A ≤ frobeniusNorm B := by
  rw [frobeniusNorm_eq_sqrt_sum_sq, frobeniusNorm_eq_sqrt_sum_sq]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hsq i j)

/-- Cauchy–Schwarz bound for the nonnegative-part residual of a matrix-vector product:
`√(∑ i, (max 0 ((B *ᵥ x) i)) ^ 2) ≤ frobeniusNorm B * √(∑ j, (x j) ^ 2)`. -/
theorem mulVec_norm_le_frobeniusNorm_mul_euclNorm {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    Real.sqrt (∑ i : Fin m, (max 0 ((B *ᵥ x) i)) ^ 2) ≤
      frobeniusNorm B * Real.sqrt (∑ j : Fin n, (x j) ^ 2) := by
  have hsum : ∑ i : Fin m, (max 0 ((B *ᵥ x) i)) ^ 2 ≤
      (∑ i : Fin m, ∑ j : Fin n, (B i j) ^ 2) * ∑ j : Fin n, (x j) ^ 2 := by
    calc ∑ i : Fin m, (max 0 ((B *ᵥ x) i)) ^ 2
        ≤ ∑ i : Fin m, ((B *ᵥ x) i) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rcases le_total 0 ((B *ᵥ x) i) with h0 | h0
          · rw [max_eq_right h0]
          · rw [max_eq_left h0, zero_pow two_ne_zero]; exact sq_nonneg _
      _ ≤ ∑ i : Fin m, (∑ j : Fin n, (B i j) ^ 2) * ∑ j : Fin n, (x j) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ by
            simpa [Matrix.mulVec, dotProduct] using
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ B i j) x
      _ = (∑ i : Fin m, ∑ j : Fin n, (B i j) ^ 2) * ∑ j : Fin n, (x j) ^ 2 :=
          (Finset.sum_mul _ _ _).symm
  calc Real.sqrt (∑ i : Fin m, (max 0 ((B *ᵥ x) i)) ^ 2)
      ≤ Real.sqrt ((∑ i : Fin m, ∑ j : Fin n, (B i j) ^ 2) * ∑ j : Fin n, (x j) ^ 2) :=
        Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (B i j) ^ 2) * Real.sqrt (∑ j : Fin n, (x j) ^ 2) :=
        Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _
    _ = frobeniusNorm B * Real.sqrt (∑ j : Fin n, (x j) ^ 2) := by
        rw [frobeniusNorm_eq_sqrt_sum_sq]

end FrobeniusNorm

/-! ### The piecewise accuracy factor `\xi` (`\eqref{eq:xi}`) -/

section XiBound

/-- The accuracy factor `\xi` (`\eqref{eq:xi}`): when `A i j + 2 * s_i < Abar i j` for all
`(i, j)`, it equals `√(∑ i, (2 * m * (k / ε) ^ 2 * n_i^0 + (n_i^0 * s_i) ^ 2))`; otherwise it
equals `frobeniusNorm (A - Abar)`. -/
def xiBound {m n : ℕ} (A Abar : Matrix (Fin m) (Fin n) ℝ) (k ε δ : ℝ) : ℝ :=
  @ite ℝ (∀ i j, A i j + 2 * rowTruncationRadius k ε δ (rowNonzeroCount A i) < Abar i j)
    (Classical.propDecidable _)
    (Real.sqrt (∑ i : Fin m,
      (2 * (m : ℝ) * (k / ε) ^ 2 * (rowNonzeroCount A i : ℝ) +
        ((rowNonzeroCount A i : ℝ) * rowTruncationRadius k ε δ (rowNonzeroCount A i)) ^ 2)))
    (frobeniusNorm (A - Abar))

/-- Unfolding formula for `xiBound`. -/
lemma xiBound_def {m n : ℕ} (A Abar : Matrix (Fin m) (Fin n) ℝ) (k ε δ : ℝ) :
    xiBound A Abar k ε δ =
      @ite ℝ (∀ i j, A i j + 2 * rowTruncationRadius k ε δ (rowNonzeroCount A i) < Abar i j)
        (Classical.propDecidable _)
        (Real.sqrt (∑ i : Fin m,
          (2 * (m : ℝ) * (k / ε) ^ 2 * (rowNonzeroCount A i : ℝ) +
            ((rowNonzeroCount A i : ℝ) *
              rowTruncationRadius k ε δ (rowNonzeroCount A i)) ^ 2)))
        (frobeniusNorm (A - Abar)) :=
  rfl

/-- Evaluation of `xiBound` in the unclamped regime `∀ i j, A i j + 2 * s_i < Abar i j`. -/
lemma xiBound_of_lt {m n : ℕ} {A Abar : Matrix (Fin m) (Fin n) ℝ} {k ε δ : ℝ}
    (hlt : ∀ i j, A i j + 2 * rowTruncationRadius k ε δ (rowNonzeroCount A i) < Abar i j) :
    xiBound A Abar k ε δ =
      Real.sqrt (∑ i : Fin m,
        (2 * (m : ℝ) * (k / ε) ^ 2 * (rowNonzeroCount A i : ℝ) +
          ((rowNonzeroCount A i : ℝ) * rowTruncationRadius k ε δ (rowNonzeroCount A i)) ^ 2)) :=
  (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd hlt h

/-- Evaluation of `xiBound` when clamping may occur (`∃ i j, Abar i j ≤ A i j + 2 * s_i`). -/
lemma xiBound_of_not_lt {m n : ℕ} {A Abar : Matrix (Fin m) (Fin n) ℝ} {k ε δ : ℝ}
    (hnlt : ¬ ∀ i j, A i j + 2 * rowTruncationRadius k ε δ (rowNonzeroCount A i) < Abar i j) :
    xiBound A Abar k ε δ = frobeniusNorm (A - Abar) :=
  (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h hnlt

/-- `xiBound A Abar k ε δ` is always nonnegative. -/
lemma xiBound_nonneg {m n : ℕ} (A Abar : Matrix (Fin m) (Fin n) ℝ) (k ε δ : ℝ) :
    0 ≤ xiBound A Abar k ε δ := by
  by_cases hlt : ∀ i j, A i j + 2 * rowTruncationRadius k ε δ (rowNonzeroCount A i) < Abar i j
  · rw [xiBound_of_lt hlt]; exact Real.sqrt_nonneg _
  · rw [xiBound_of_not_lt hlt]; exact frobeniusNorm_nonneg _

end XiBound

/-! ### Second-moment and expected Frobenius deviation bounds -/

section MomentBounds

private lemma measurable_perturbMatrix_entry {m n : ℕ}
    (A Abar : Matrix (Fin m) (Fin n) ℝ) (k ε δ : ℝ) (i : Fin m) (j : Fin n) :
    Measurable fun Z : Matrix (Fin m) (Fin n) ℝ ↦ perturbMatrix A Abar k ε δ Z i j := by
  simp_rw [perturbMatrix_apply]
  by_cases h0 : A i j = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    exact (measurable_const.add Matrix.measurable_apply).min measurable_const

private lemma abs_perturbMatrix_sub_le_on_box {m n : ℕ}
    (A Abar : Matrix (Fin m) (Fin n) ℝ) {k ε δ : ℝ} {Z : Matrix (Fin m) (Fin n) ℝ}
    (hZ : Z ∈ noiseSupportBox A k ε δ) (i : Fin m) (j : Fin n) :
    |perturbMatrix A Abar k ε δ Z i j - A i j| ≤
      2 * |rowTruncationRadius k ε δ (rowNonzeroCount A i)| + |Abar i j - A i j| := by
  rw [perturbMatrix_apply]
  split_ifs with h0
  · rw [h0, sub_zero, abs_zero]; positivity
  · set s : ℝ := rowTruncationRadius k ε δ (rowNonzeroCount A i)
    have hZij : |Z i j| ≤ |s| := by
      have hmem := (mem_noiseSupportBox_iff.mp hZ) i j
      rw [abs_le]
      exact ⟨(neg_le_neg (le_abs_self s)).trans hmem.1, hmem.2.trans (le_abs_self s)⟩
    rcases min_choice (A i j + s + Z i j) (Abar i j) with hL | hR
    · rw [hL]
      calc |A i j + s + Z i j - A i j| = |s + Z i j| := by ring_nf
        _ ≤ |s| + |Z i j| := abs_add_le s (Z i j)
        _ ≤ 2 * |s| + |Abar i j - A i j| := by linarith [hZij, abs_nonneg (Abar i j - A i j)]
    · rw [hR]; exact le_add_of_nonneg_left (by positivity)

private lemma integrable_entry_sq_perturb_sub {m n : ℕ}
    (A Abar : Matrix (Fin m) (Fin n) ℝ) {k ε δ : ℝ}
    (hk : 0 < k) (hε : 0 < ε) (hδ0 : 0 < δ) (i : Fin m) (j : Fin n) :
    Integrable (fun Z ↦ (perturbMatrix A Abar k ε δ Z i j - A i j) ^ 2)
      (noiseMatrixMeasure A k ε δ) := by
  have hprob := isProbabilityMeasure_noiseMatrixMeasure A hk hε hδ0
  set C : ℝ := (2 * |rowTruncationRadius k ε δ (rowNonzeroCount A i)| + |Abar i j - A i j|) ^ 2
  have hmeas : Measurable fun Z : Matrix (Fin m) (Fin n) ℝ ↦
      (perturbMatrix A Abar k ε δ Z i j - A i j) ^ 2 :=
    ((measurable_perturbMatrix_entry A Abar k ε δ i j).sub measurable_const).pow_const 2
  refine Integrable.of_bound hmeas.aestronglyMeasurable C ?_
  filter_upwards [ae_mem_noiseSupportBox A hk hε hδ0] with Z hZ
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
    (abs_perturbMatrix_sub_le_on_box A Abar hZ i j) 2

/-- `Z ↦ frobeniusNorm (perturbMatrix A Abar k ε δ Z - A)` is integrable under
`noiseMatrixMeasure A k ε δ` whenever `0 < k`, `0 < ε`, `0 < δ`. -/
theorem integrable_frobeniusNorm_perturb_sub {m n : ℕ}
    (A Abar : Matrix (Fin m) (Fin n) ℝ) {k ε δ : ℝ}
    (hk : 0 < k) (hε : 0 < ε) (hδ0 : 0 < δ) :
    Integrable (fun Z ↦ frobeniusNorm (perturbMatrix A Abar k ε δ Z - A))
      (noiseMatrixMeasure A k ε δ) := by
  have hprob := isProbabilityMeasure_noiseMatrixMeasure A hk hε hδ0
  have hmeas : Measurable fun Z : Matrix (Fin m) (Fin n) ℝ ↦
      frobeniusNorm (perturbMatrix A Abar k ε δ Z - A) := by
    simp_rw [frobeniusNorm_eq_sqrt_sum_sq, Matrix.sub_apply]
    exact Measurable.sqrt (Finset.measurable_sum Finset.univ fun i _ ↦
      Finset.measurable_sum Finset.univ fun j _ ↦
        ((measurable_perturbMatrix_entry A Abar k ε δ i j).sub measurable_const).pow_const 2)
  set c : Fin m → Fin n → ℝ := fun i j ↦
    2 * |rowTruncationRadius k ε δ (rowNonzeroCount A i)| + |Abar i j - A i j|
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    (Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (c i j) ^ 2)) ?_
  filter_upwards [ae_mem_noiseSupportBox A hk hε hδ0] with Z hZ
  rw [Real.norm_of_nonneg (frobeniusNorm_nonneg _), frobeniusNorm_eq_sqrt_sum_sq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
  simpa only [Matrix.sub_apply, sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
    (abs_perturbMatrix_sub_le_on_box A Abar hZ i j) 2

private lemma noiseMatrixMeasure_map_entry {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {k ε δ : ℝ} (hk : 0 < k) (hε : 0 < ε) (hδ0 : 0 < δ)
    {i : Fin m} {j : Fin n} (hij : A i j ≠ 0) :
    (noiseMatrixMeasure A k ε δ).map (fun Z ↦ Z i j) =
      truncatedLaplaceMeasure 0 (k / ε)
        (rowTruncationRadius k ε δ (rowNonzeroCount A i)) := by
  have hrowProb : ∀ r : Fin m, IsProbabilityMeasure (noiseRowMeasure A k ε δ r) :=
    fun r ↦ isProbabilityMeasure_noiseRowMeasure A hk hε hδ0 r
  have hcnt_ne : rowNonzeroCount A i ≠ 0 := Nat.ne_of_gt (one_le_rowNonzeroCount_of_ne_zero hij)
  have hs_pos : 0 < rowTruncationRadius k ε δ (rowNonzeroCount A i) :=
    rowTruncationRadius_pos (one_le_rowNonzeroCount_of_ne_zero hij) hk hε hδ0
  have hcomp : ((fun Z : Matrix (Fin m) (Fin n) ℝ ↦ Z i j) ∘ Matrix.of) =
      (Function.eval j : (Fin n → ℝ) → ℝ) ∘ (Function.eval i : (Fin m → Fin n → ℝ) → _) := rfl
  rw [noiseMatrixMeasure_def,
    Measure.map_map Matrix.measurable_apply (Matrix.measurable_of _ _ _), hcomp,
    ← Measure.map_map (measurable_pi_apply j) (measurable_pi_apply i),
    (measurePreserving_eval (fun r ↦ noiseRowMeasure A k ε δ r) i).map_eq,
    noiseRowMeasure_def, ite_eq_right hcnt_ne,
    truncatedLaplacePiMeasure_map_eval (fun _ ↦ div_pos hk hε) (fun _ ↦ hs_pos) j,
    Pi.zero_apply]

private lemma integrable_sq_add_truncatedLaplaceMeasure (b s : ℝ) :
    Integrable (fun y : ℝ ↦ (s + y) ^ 2) (truncatedLaplaceMeasure 0 b s) := by
  have h1 : Integrable (fun y : ℝ ↦ y ^ 2) (truncatedLaplaceMeasure 0 b s) := by
    simpa only [sub_zero, sq_abs] using integrable_pow_abs_sub_truncatedLaplaceMeasure 0 b s 2
  have h2 : Integrable (fun y : ℝ ↦ 2 * s * y) (truncatedLaplaceMeasure 0 b s) :=
    (integrable_id_truncatedLaplaceMeasure 0 b s).const_mul (2 * s)
  have heq : (fun y : ℝ ↦ (s + y) ^ 2) = fun y ↦ (y ^ 2 + 2 * s * y) + s ^ 2 := by ext y; ring
  rw [heq]; exact (h1.add h2).add (integrable_const _)

private lemma integral_sq_add_truncatedLaplaceMeasure_le {b s : ℝ} (hb : 0 < b) (hs : 0 < s) :
    ∫ y, (s + y) ^ 2 ∂truncatedLaplaceMeasure 0 b s ≤ 2 * b ^ 2 + s ^ 2 := by
  have hprob := isProbabilityMeasure_truncatedLaplaceMeasure hb hs 0
  have h1 : Integrable (fun y : ℝ ↦ y ^ 2) (truncatedLaplaceMeasure 0 b s) := by
    simpa only [sub_zero, sq_abs] using integrable_pow_abs_sub_truncatedLaplaceMeasure 0 b s 2
  have h2 : Integrable (fun y : ℝ ↦ 2 * s * y) (truncatedLaplaceMeasure 0 b s) :=
    (integrable_id_truncatedLaplaceMeasure 0 b s).const_mul (2 * s)
  have h12 : Integrable (fun y : ℝ ↦ y ^ 2 + 2 * s * y) (truncatedLaplaceMeasure 0 b s) :=
    h1.add h2
  have heq : (fun y : ℝ ↦ (s + y) ^ 2) = fun y ↦ (y ^ 2 + 2 * s * y) + s ^ 2 := by ext y; ring
  rw [heq, integral_add h12 (integrable_const _), integral_add h1 h2, integral_const_mul,
    integral_id_truncatedLaplaceMeasure hb hs 0, mul_zero, add_zero, integral_const,
    smul_eq_mul, probReal_univ, one_mul]
  have hvar := integral_sq_sub_truncatedLaplaceMeasure_le 0 b s
  simp only [sub_zero] at hvar
  linarith

private lemma integral_entry_sq_perturb_sub_le {m n : ℕ}
    {A Abar : Matrix (Fin m) (Fin n) ℝ} (hle : ∀ i j, A i j ≤ Abar i j)
    {k ε δ : ℝ} (hk : 0 < k) (hε : 0 < ε) (hδ0 : 0 < δ) (i : Fin m) (j : Fin n) :
    ∫ Z, (perturbMatrix A Abar k ε δ Z i j - A i j) ^ 2 ∂noiseMatrixMeasure A k ε δ ≤
      if A i j = 0 then 0
      else 2 * (k / ε) ^ 2 + (rowTruncationRadius k ε δ (rowNonzeroCount A i)) ^ 2 := by
  set s : ℝ := rowTruncationRadius k ε δ (rowNonzeroCount A i)
  by_cases hij : A i j = 0
  · simp [perturbMatrix_apply, hij]
  · simp only [hij, ↓reduceIte]
    have hs_pos : 0 < s :=
      rowTruncationRadius_pos (one_le_rowNonzeroCount_of_ne_zero hij) hk hε hδ0
    have hmap := noiseMatrixMeasure_map_entry A hk hε hδ0 hij
    have hm : Measurable (fun y : ℝ ↦ (s + y) ^ 2) :=
      (measurable_const.add measurable_id).pow_const 2
    have hint_Z : Integrable (fun Z : Matrix (Fin m) (Fin n) ℝ ↦ (s + Z i j) ^ 2)
        (noiseMatrixMeasure A k ε δ) :=
      (integrable_map_measure hm.aestronglyMeasurable Matrix.measurable_apply.aemeasurable).mp
        (hmap ▸ integrable_sq_add_truncatedLaplaceMeasure (k / ε) s)
    have hmono :
        ∫ Z, (perturbMatrix A Abar k ε δ Z i j - A i j) ^ 2 ∂noiseMatrixMeasure A k ε δ ≤
          ∫ Z, (s + Z i j) ^ 2 ∂noiseMatrixMeasure A k ε δ := by
      refine integral_mono_ae (integrable_entry_sq_perturb_sub A Abar hk hε hδ0 i j) hint_Z ?_
      filter_upwards [ae_mem_noiseSupportBox A hk hε hδ0] with Z hZ
      have hlow := sub_nonneg.mpr (entry_le_perturbMatrix hle hZ i j)
      have hup : perturbMatrix A Abar k ε δ Z i j - A i j ≤ s + Z i j := by
        rw [perturbMatrix_apply, ite_eq_right hij]
        linarith [min_le_left (A i j + s + Z i j) (Abar i j)]
      exact pow_le_pow_left₀ hlow hup 2
    have hpull :
        ∫ Z, (s + Z i j) ^ 2 ∂noiseMatrixMeasure A k ε δ =
          ∫ y, (s + y) ^ 2 ∂truncatedLaplaceMeasure 0 (k / ε) s := by
      have him := integral_map (μ := noiseMatrixMeasure A k ε δ)
        Matrix.measurable_apply.aemeasurable hm.aestronglyMeasurable
        (φ := fun Z : Matrix (Fin m) (Fin n) ℝ ↦ Z i j)
      simpa only [hmap] using him.symm
    exact (hmono.trans_eq hpull).trans
      (integral_sq_add_truncatedLaplaceMeasure_le (div_pos hk hε) hs_pos)

/-- Second-moment upper bound for the privatized matrix perturbation under `noiseMatrixMeasure`:
`E[‖\tilde{A} - A‖_F^2] ≤ ∑ i, (2 * (k / ε)^2 * n_i^0 + n_i^0 * s_i^2)` whenever `A ≤ Abar`
entrywise and `0 < k`, `0 < ε`, `0 < δ`. -/
theorem integral_sq_perturbMatrix_sub_le {m n : ℕ}
    {A Abar : Matrix (Fin m) (Fin n) ℝ} (hle : ∀ i j, A i j ≤ Abar i j)
    {k ε δ : ℝ} (hk : 0 < k) (hε : 0 < ε) (hδ0 : 0 < δ) :
    ∫ Z, (∑ i : Fin m, ∑ j : Fin n, (perturbMatrix A Abar k ε δ Z i j - A i j) ^ 2)
        ∂noiseMatrixMeasure A k ε δ ≤
      ∑ i : Fin m,
        (2 * (k / ε) ^ 2 * (rowNonzeroCount A i : ℝ) +
          (rowNonzeroCount A i : ℝ) *
            (rowTruncationRadius k ε δ (rowNonzeroCount A i)) ^ 2) := by
  have hint_row : ∀ i : Fin m,
      Integrable (fun Z ↦ ∑ j : Fin n, (perturbMatrix A Abar k ε δ Z i j - A i j) ^ 2)
        (noiseMatrixMeasure A k ε δ) := fun i ↦
    integrable_finsetSum Finset.univ fun j _ ↦ integrable_entry_sq_perturb_sub A Abar hk hε hδ0 i j
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint_row i]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦
    integrable_entry_sq_perturb_sub A Abar hk hε hδ0 i j]
  set s : ℝ := rowTruncationRadius k ε δ (rowNonzeroCount A i)
  calc ∑ j : Fin n, ∫ Z, (perturbMatrix A Abar k ε δ Z i j - A i j) ^ 2 ∂noiseMatrixMeasure A k ε δ
      ≤ ∑ j : Fin n, (if A i j = 0 then 0 else 2 * (k / ε) ^ 2 + s ^ 2) :=
        Finset.sum_le_sum fun j _ ↦ integral_entry_sq_perturb_sub_le hle hk hε hδ0 i j
    _ = ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ A i j ≠ 0), (2 * (k / ε) ^ 2 + s ^ 2) := by
        simp_rw [← ite_not (A i _ = 0)]; rw [Finset.sum_filter]
    _ = (rowNonzeroCount A i : ℝ) * (2 * (k / ε) ^ 2 + s ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul, rowNonzeroCount_def]
    _ = 2 * (k / ε) ^ 2 * (rowNonzeroCount A i : ℝ) + (rowNonzeroCount A i : ℝ) * s ^ 2 := by ring

private lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ)
    (hf2 : Integrable (fun x ↦ (f x) ^ 2) μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, (f x) ^ 2 ∂μ := by
  set c : ℝ := ∫ x, f x ∂μ
  have hvar_nonneg : 0 ≤ ∫ x, (f x - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hsub : Integrable (fun x ↦ (f x) ^ 2 - 2 * c * f x) μ := hf2.sub (hf.const_mul (2 * c))
  have heq : (fun x ↦ (f x - c) ^ 2) = fun x ↦ ((f x) ^ 2 - 2 * c * f x) + c ^ 2 := by
    ext x; ring
  have heval : ∫ x, (f x - c) ^ 2 ∂μ = (∫ x, (f x) ^ 2 ∂μ) - c ^ 2 := by
    rw [heq, integral_add hsub (integrable_const _), integral_sub hf2 (hf.const_mul (2 * c)),
      integral_const_mul, integral_const, smul_eq_mul, probReal_univ, one_mul]
    change (∫ x, (f x) ^ 2 ∂μ) - 2 * c * c + c ^ 2 = _; ring
  linarith

/-- Expected Frobenius norm perturbation bound under `noiseMatrixMeasure A k ε δ` against any
entrywise upper bound `Abar` (`∀ i j, A i j ≤ Abar i j`):
`E[‖\tilde{A} - A‖_F] ≤ xiBound A Abar k ε δ`. -/
theorem integral_frobeniusNorm_perturb_sub_le_xi_of_le {m n : ℕ}
    {A Abar : Matrix (Fin m) (Fin n) ℝ} (hle : ∀ i j, A i j ≤ Abar i j)
    {k ε δ : ℝ} (hk : 0 < k) (hε : 0 < ε) (hδ0 : 0 < δ) :
    ∫ Z, frobeniusNorm (perturbMatrix A Abar k ε δ Z - A) ∂noiseMatrixMeasure A k ε δ ≤
      xiBound A Abar k ε δ := by
  have hprob := isProbabilityMeasure_noiseMatrixMeasure A hk hε hδ0
  let μ := noiseMatrixMeasure A k ε δ
  let f : Matrix (Fin m) (Fin n) ℝ → ℝ :=
    fun Z ↦ frobeniusNorm (perturbMatrix A Abar k ε δ Z - A)
  by_cases hlt : ∀ i j, A i j + 2 * rowTruncationRadius k ε δ (rowNonzeroCount A i) < Abar i j
  · rw [xiBound_of_lt hlt]
    have hf_nonneg : 0 ≤ ∫ Z, f Z ∂μ := integral_nonneg fun _ ↦ frobeniusNorm_nonneg _
    have hsq_eq : (fun Z ↦ (f Z) ^ 2) =
        fun Z ↦ ∑ i : Fin m, ∑ j : Fin n, (perturbMatrix A Abar k ε δ Z i j - A i j) ^ 2 := by
      ext Z
      have hfn : f Z = Real.sqrt
          (∑ i : Fin m, ∑ j : Fin n, (perturbMatrix A Abar k ε δ Z i j - A i j) ^ 2) := by
        simpa only [Matrix.sub_apply] using
          frobeniusNorm_eq_sqrt_sum_sq (perturbMatrix A Abar k ε δ Z - A)
      rw [hfn, Real.sq_sqrt
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hsq_int : Integrable (fun Z ↦ (f Z) ^ 2) μ := by
      rw [hsq_eq]
      exact integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
        integrable_entry_sq_perturb_sub A Abar hk hε hδ0 i j
    have hvar := sq_integral_le_integral_sq μ
      (integrable_frobeniusNorm_perturb_sub A Abar hk hε hδ0) hsq_int
    have hmom_le := hsq_eq ▸ integral_sq_perturbMatrix_sub_le hle hk hε hδ0
    have hrhs_le :
        (∑ i : Fin m, (2 * (k / ε) ^ 2 * (rowNonzeroCount A i : ℝ) +
          (rowNonzeroCount A i : ℝ) *
            (rowTruncationRadius k ε δ (rowNonzeroCount A i)) ^ 2)) ≤
        ∑ i : Fin m, (2 * (m : ℝ) * (k / ε) ^ 2 * (rowNonzeroCount A i : ℝ) +
          ((rowNonzeroCount A i : ℝ) *
            rowTruncationRadius k ε δ (rowNonzeroCount A i)) ^ 2) := by
      refine Finset.sum_le_sum fun i _ ↦ add_le_add ?_ ?_
      · have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (Fin.pos i)
        calc 2 * (k / ε) ^ 2 * (rowNonzeroCount A i : ℝ)
            = (2 * (k / ε) ^ 2 * (rowNonzeroCount A i : ℝ)) * 1 := (mul_one _).symm
          _ ≤ (2 * (k / ε) ^ 2 * (rowNonzeroCount A i : ℝ)) * (m : ℝ) :=
              mul_le_mul_of_nonneg_left hm1 (by positivity)
          _ = 2 * (m : ℝ) * (k / ε) ^ 2 * (rowNonzeroCount A i : ℝ) := by ring
      · have hn_le : (rowNonzeroCount A i : ℝ) ≤ (rowNonzeroCount A i : ℝ) ^ 2 := by
          exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (rowNonzeroCount A i)
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right hn_le (sq_nonneg _)
    calc ∫ Z, f Z ∂μ = Real.sqrt ((∫ Z, f Z ∂μ) ^ 2) := (Real.sqrt_sq hf_nonneg).symm
      _ ≤ Real.sqrt (∑ i : Fin m, (2 * (m : ℝ) * (k / ε) ^ 2 * (rowNonzeroCount A i : ℝ) +
            ((rowNonzeroCount A i : ℝ) *
              rowTruncationRadius k ε δ (rowNonzeroCount A i)) ^ 2)) :=
          Real.sqrt_le_sqrt ((hvar.trans hmom_le).trans hrhs_le)
  · rw [xiBound_of_not_lt hlt]
    have hmono : ∫ Z, f Z ∂μ ≤ ∫ _, frobeniusNorm (A - Abar) ∂μ := by
      refine integral_mono_ae (integrable_frobeniusNorm_perturb_sub A Abar hk hε hδ0)
        (integrable_const _) ?_
      filter_upwards [ae_mem_noiseSupportBox A hk hε hδ0] with Z hZ
      refine frobeniusNorm_le_of_entry_sq_le fun i j ↦ ?_
      have h1 := sub_nonneg.mpr (entry_le_perturbMatrix hle hZ i j)
      have h2 := sub_le_sub_right (perturbMatrix_le_upper hle k ε δ Z i j) (A i j)
      have hcomm : (Abar i j - A i j) ^ 2 = (A i j - Abar i j) ^ 2 := by ring
      simpa only [Matrix.sub_apply, hcomm] using pow_le_pow_left₀ h1 h2 2
    simpa [integral_const, smul_eq_mul, probReal_univ] using hmono

/-- Expected Frobenius norm perturbation bound under `noiseMatrixMeasure A k ε δ` for a bounded
matrix family `𝒜` with `A ∈ 𝒜` and upper bound `supremumMatrix 𝒜`. -/
theorem integral_frobeniusNorm_perturb_sub_le_xi {m n : ℕ}
    {𝒜 : Set (Matrix (Fin m) (Fin n) ℝ)} (hbdd : IsBoundedMatrixFamily 𝒜)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ∈ 𝒜) {k ε δ : ℝ}
    (hk : 0 < k) (hε : 0 < ε) (hδ0 : 0 < δ) :
    ∫ Z, frobeniusNorm (perturbMatrix A (supremumMatrix 𝒜) k ε δ Z - A)
        ∂noiseMatrixMeasure A k ε δ ≤
      xiBound A (supremumMatrix 𝒜) k ε δ :=
  integral_frobeniusNorm_perturb_sub_le_xi_of_le (entry_le_supremumMatrix hbdd hA) hk hε hδ0

end MomentBounds

/-! ### Augmented constraints and Theorem 3 accuracy bounds -/

section AccuracyTheorems

/-- Augmented constraint matrix `[A; -I_n]` encoding `A *ᵥ x ≤ b` on `Sum.inl` rows and `-x ≤ 0`
(`x ≥ 0`) on `Sum.inr` rows. -/
def augConstraintMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin n) ℝ :=
  Matrix.of (Sum.elim A (-1 : Matrix (Fin n) (Fin n) ℝ))

/-- Unfolding formula for `augConstraintMatrix`. -/
lemma augConstraintMatrix_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    augConstraintMatrix A = Matrix.of (Sum.elim A (-1 : Matrix (Fin n) (Fin n) ℝ)) :=
  rfl

/-- Evaluation of `augConstraintMatrix` on original constraint rows `Sum.inl i`. -/
@[simp, grind =]
lemma augConstraintMatrix_inl {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    augConstraintMatrix A (Sum.inl i) j = A i j :=
  rfl

/-- Evaluation of `augConstraintMatrix` on nonnegativity rows `Sum.inr k`. -/
@[simp, grind =]
lemma augConstraintMatrix_inr {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k j : Fin n) :
    augConstraintMatrix A (Sum.inr k) j = (-1 : Matrix (Fin n) (Fin n) ℝ) k j :=
  rfl

/-- Augmented right-hand side `(b, 0)` corresponding to `augConstraintMatrix`. -/
def augConstraintRhs {m n : ℕ} (b : Fin m → ℝ) : (Fin m ⊕ Fin n) → ℝ :=
  Sum.elim b 0

/-- Unfolding formula for `augConstraintRhs`. -/
lemma augConstraintRhs_def {m n : ℕ} (b : Fin m → ℝ) :
    augConstraintRhs b = (Sum.elim b 0 : (Fin m ⊕ Fin n) → ℝ) :=
  rfl

/-- Evaluation of `augConstraintRhs` on `Sum.inl i`. -/
@[simp, grind =]
lemma augConstraintRhs_inl {m n : ℕ} (b : Fin m → ℝ) (i : Fin m) :
    (augConstraintRhs b : (Fin m ⊕ Fin n) → ℝ) (Sum.inl i) = b i :=
  rfl

/-- Evaluation of `augConstraintRhs` on `Sum.inr k`. -/
@[simp, grind =]
lemma augConstraintRhs_inr {m n : ℕ} (b : Fin m → ℝ) (k : Fin n) :
    (augConstraintRhs b : (Fin m ⊕ Fin n) → ℝ) (Sum.inr k) = 0 :=
  rfl

private lemma augConstraintMatrix_mulVec_inl {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) (i : Fin m) :
    (augConstraintMatrix A *ᵥ x) (Sum.inl i) = (A *ᵥ x) i :=
  rfl

private lemma augConstraintMatrix_mulVec_inr {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) (k : Fin n) :
    (augConstraintMatrix A *ᵥ x) (Sum.inr k) = -x k := by
  have hneg := congrFun (Matrix.neg_mulVec x (1 : Matrix (Fin n) (Fin n) ℝ)) k
  rw [Matrix.one_mulVec] at hneg
  exact hneg

/-- Membership in the half-space polyhedron of `(augConstraintMatrix A, augConstraintRhs b)` is
equivalent to membership in `primalFeasibleSet A b`. -/
theorem mem_augConstraint_halfspace_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {x : Fin n → ℝ} :
    x ∈ (augConstraintMatrix A).halfspacePolyhedron (augConstraintRhs b) ↔
      x ∈ primalFeasibleSet A b := by
  rw [Matrix.mem_halfspacePolyhedron_iff, mem_primalFeasibleSet_iff]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun k ↦ ?_⟩
    · simpa [augConstraintMatrix_mulVec_inl] using h (Sum.inl i)
    · have hk := h (Sum.inr k)
      rw [augConstraintMatrix_mulVec_inr, augConstraintRhs_inr] at hk; linarith
  · rintro ⟨hle, h0⟩ (i | k)
    · simpa [augConstraintMatrix_mulVec_inl] using hle i
    · rw [augConstraintMatrix_mulVec_inr, augConstraintRhs_inr]; linarith [h0 k]

private lemma augConstraintMatrix_sub_mulVec_norm {m n : ℕ}
    (A₁ A₂ : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    Real.sqrt (∑ r : Fin m ⊕ Fin n,
      (max 0 (((augConstraintMatrix A₁ - augConstraintMatrix A₂) *ᵥ x) r)) ^ 2) =
      Real.sqrt (∑ i : Fin m, (max 0 (((A₁ - A₂) *ᵥ x) i)) ^ 2) := by
  rw [Fintype.sum_sum_type]
  have h1 : ∀ i : Fin m, ((augConstraintMatrix A₁ - augConstraintMatrix A₂) *ᵥ x) (Sum.inl i) =
      ((A₁ - A₂) *ᵥ x) i := fun i ↦ by
    rw [Matrix.sub_mulVec, Pi.sub_apply, augConstraintMatrix_mulVec_inl,
      augConstraintMatrix_mulVec_inl, Matrix.sub_mulVec, Pi.sub_apply]
  have h2 : ∀ k : Fin n, ((augConstraintMatrix A₁ - augConstraintMatrix A₂) *ᵥ x) (Sum.inr k) =
      0 := fun k ↦ by
    rw [Matrix.sub_mulVec, Pi.sub_apply, augConstraintMatrix_mulVec_inr,
      augConstraintMatrix_mulVec_inr, sub_self]
  simp_rw [h1, h2, max_self, zero_pow two_ne_zero, Finset.sum_const_zero, add_zero]

private lemma objective_gap_reduction {m n : ℕ}
    {𝒜 : Set (Matrix (Fin m) (Fin n) ℝ)} (hbdd : IsBoundedMatrixFamily 𝒜)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ∈ 𝒜) {b : Fin m → ℝ}
    {L : ℝ≥0} {g : (Fin n → ℝ) → ℝ} (hg : IsLipschitzConcaveOn L g)
    {k ε δ : ℝ} {Z : Matrix (Fin m) (Fin n) ℝ} (hZ : Z ∈ noiseSupportBox A k ε δ)
    {xStar xTilde y : Fin n → ℝ} (hxStar : xStar ∈ primalOptimalSet A b g)
    (hxTilde : xTilde ∈ primalOptimalSet (perturbMatrix A (supremumMatrix 𝒜) k ε δ Z) b g)
    (hy : y ∈ primalFeasibleSet (perturbMatrix A (supremumMatrix 𝒜) k ε δ Z) b) :
    0 ≤ g xStar - g xTilde ∧
      g xStar - g xTilde ≤ (L : ℝ) * Real.sqrt (∑ j : Fin n, (y j - xStar j) ^ 2) := by
  have hxTilde_orig := mem_primalFeasibleSet_of_mem_privatized_optimal hbdd hA b g hZ hxTilde
  have hgap0 : 0 ≤ g xStar - g xTilde :=
    sub_nonneg.mpr ((mem_primalOptimalSet_iff.mp hxStar).2 xTilde hxTilde_orig)
  have hy_le : g y ≤ g xTilde := (mem_primalOptimalSet_iff.mp hxTilde).2 y hy
  have hsq_eq : ∑ j : Fin n, (xStar j - y j) ^ 2 = ∑ j : Fin n, (y j - xStar j) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  refine ⟨hgap0, ?_⟩
  calc g xStar - g xTilde ≤ g xStar - g y := sub_le_sub_left hy_le (g xStar)
    _ ≤ |g xStar - g y| := le_abs_self _
    _ ≤ (L : ℝ) * Real.sqrt (∑ j : Fin n, (xStar j - y j) ^ 2) :=
        abs_sub_le_of_isLipschitzConcaveOn hg xStar y
    _ = (L : ℝ) * Real.sqrt (∑ j : Fin n, (y j - xStar j) ^ 2) := by rw [hsq_eq]

/-- **Pointwise accuracy bound via the augmented perturbed Hoffman constant.**
For any `Z ∈ noiseSupportBox A k ε δ` and optimal solutions `xStar` of `(P)` and `xTilde` of
`(DP-P)`, `0 ≤ g xStar - g xTilde` and
`g xStar - g xTilde ≤ L * ‖xStar‖₂ * H(aug(\tilde{A})) * ‖\tilde{A} - A‖_F`. -/
theorem objective_gap_le_of_hoffmanBound {m n : ℕ}
    {𝒜 : Set (Matrix (Fin m) (Fin n) ℝ)} (hbdd : IsBoundedMatrixFamily 𝒜)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ∈ 𝒜) {b : Fin m → ℝ}
    {L : ℝ≥0} {g : (Fin n → ℝ) → ℝ} (hg : IsLipschitzConcaveOn L g)
    {k ε δ : ℝ} {Z : Matrix (Fin m) (Fin n) ℝ} (hZ : Z ∈ noiseSupportBox A k ε δ)
    {xStar xTilde : Fin n → ℝ} (hxStar : xStar ∈ primalOptimalSet A b g)
    (hxTilde : xTilde ∈ primalOptimalSet (perturbMatrix A (supremumMatrix 𝒜) k ε δ Z) b g) :
    0 ≤ g xStar - g xTilde ∧
      g xStar - g xTilde ≤
        (L : ℝ) * Real.sqrt (∑ j : Fin n, (xStar j) ^ 2) *
          hoffmanConstant (augConstraintMatrix (perturbMatrix A (supremumMatrix 𝒜) k ε δ Z)) *
          frobeniusNorm (perturbMatrix A (supremumMatrix 𝒜) k ε δ Z - A) := by
  let Atilde := perturbMatrix A (supremumMatrix 𝒜) k ε δ Z
  have hne_tilde :
      ((augConstraintMatrix Atilde).halfspacePolyhedron (augConstraintRhs b)).Nonempty :=
    ⟨xTilde, mem_augConstraint_halfspace_iff.mpr (mem_primalOptimalSet_iff.mp hxTilde).1⟩
  have hxStar_half : augConstraintMatrix A *ᵥ xStar ≤ augConstraintRhs b :=
    Matrix.mem_halfspacePolyhedron_iff.mp
      (mem_augConstraint_halfspace_iff.mpr (mem_primalOptimalSet_iff.mp hxStar).1)
  obtain ⟨y, hy_half, hy_dist⟩ := hoffman_perturbation_bound
    (augConstraintMatrix Atilde) (augConstraintMatrix A)
    (augConstraintRhs b) (augConstraintRhs b) hne_tilde hxStar_half
  obtain ⟨hgap0, hgap_lip⟩ := objective_gap_reduction hbdd hA hg hZ hxStar hxTilde
    (mem_augConstraint_halfspace_iff.mp hy_half)
  simp only [sub_self, sub_zero] at hy_dist
  rw [augConstraintMatrix_sub_mulVec_norm] at hy_dist
  have hdist_le := hy_dist.trans (mul_le_mul_of_nonneg_left
    (mulVec_norm_le_frobeniusNorm_mul_euclNorm (Atilde - A) xStar) (hoffmanConstant_nonneg _))
  refine ⟨hgap0, hgap_lip.trans ?_⟩
  calc (L : ℝ) * Real.sqrt (∑ j : Fin n, (y j - xStar j) ^ 2)
      ≤ (L : ℝ) * (hoffmanConstant (augConstraintMatrix Atilde) *
          (frobeniusNorm (Atilde - A) * Real.sqrt (∑ j : Fin n, (xStar j) ^ 2))) :=
        mul_le_mul_of_nonneg_left hdist_le L.coe_nonneg
    _ = (L : ℝ) * Real.sqrt (∑ j : Fin n, (xStar j) ^ 2) *
          hoffmanConstant (augConstraintMatrix Atilde) * frobeniusNorm (Atilde - A) := by ring

/-- Absolute-value corollary of `objective_gap_le_of_hoffmanBound`. -/
theorem abs_objective_gap_le_of_hoffmanBound {m n : ℕ}
    {𝒜 : Set (Matrix (Fin m) (Fin n) ℝ)} (hbdd : IsBoundedMatrixFamily 𝒜)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ∈ 𝒜) {b : Fin m → ℝ}
    {L : ℝ≥0} {g : (Fin n → ℝ) → ℝ} (hg : IsLipschitzConcaveOn L g)
    {k ε δ : ℝ} {Z : Matrix (Fin m) (Fin n) ℝ} (hZ : Z ∈ noiseSupportBox A k ε δ)
    {xStar xTilde : Fin n → ℝ} (hxStar : xStar ∈ primalOptimalSet A b g)
    (hxTilde : xTilde ∈ primalOptimalSet (perturbMatrix A (supremumMatrix 𝒜) k ε δ Z) b g) :
    |g xStar - g xTilde| ≤
      (L : ℝ) * Real.sqrt (∑ j : Fin n, (xStar j) ^ 2) *
        hoffmanConstant (augConstraintMatrix (perturbMatrix A (supremumMatrix 𝒜) k ε δ Z)) *
        frobeniusNorm (perturbMatrix A (supremumMatrix 𝒜) k ε δ Z - A) := by
  obtain ⟨h0, hle⟩ := objective_gap_le_of_hoffmanBound hbdd hA hg hZ hxStar hxTilde
  rwa [abs_of_nonneg h0]

private lemma expected_abs_sub_le_of_pointwise_bound {m n : ℕ}
    {𝒜 : Set (Matrix (Fin m) (Fin n) ℝ)} (hbdd : IsBoundedMatrixFamily 𝒜)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ∈ 𝒜)
    {L : ℝ≥0} {g : (Fin n → ℝ) → ℝ} (hg : IsLipschitzConcaveOn L g)
    {k ε δ : ℝ} (hk : 0 < k) (hε : 0 < ε) (hδ0 : 0 < δ)
    (xStar : Fin n → ℝ) {xTilde : Matrix (Fin m) (Fin n) ℝ → (Fin n → ℝ)}
    (hxTilde_meas : Measurable xTilde) {C : ℝ} (hC : 0 ≤ C)
    (hpt : ∀ Z ∈ noiseSupportBox A k ε δ,
      |g xStar - g (xTilde Z)| ≤
        C * frobeniusNorm (perturbMatrix A (supremumMatrix 𝒜) k ε δ Z - A)) :
    ∫ Z, |g xStar - g (xTilde Z)| ∂noiseMatrixMeasure A k ε δ ≤
      C * xiBound A (supremumMatrix 𝒜) k ε δ := by
  let μ := noiseMatrixMeasure A k ε δ
  have hcont_g : Continuous g := by
    have heq : g = (fun x : EuclideanSpace ℝ (Fin n) ↦ g x.ofLp) ∘
        (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) := rfl
    rw [heq]; exact hg.1.continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ))
  have hmeas_gap : Measurable fun Z ↦ |g xStar - g (xTilde Z)| :=
    continuous_abs.measurable.comp (measurable_const.sub (hcont_g.measurable.comp hxTilde_meas))
  have hint_frob :
      Integrable (fun Z ↦ C * frobeniusNorm (perturbMatrix A (supremumMatrix 𝒜) k ε δ Z - A)) μ :=
    (integrable_frobeniusNorm_perturb_sub A (supremumMatrix 𝒜) hk hε hδ0).const_mul C
  have hint_gap : Integrable (fun Z ↦ |g xStar - g (xTilde Z)|) μ := by
    refine hint_frob.mono' hmeas_gap.aestronglyMeasurable ?_
    filter_upwards [ae_mem_noiseSupportBox A hk hε hδ0] with Z hZ
    rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hpt Z hZ
  have hmono :
      ∫ Z, |g xStar - g (xTilde Z)| ∂μ ≤
        ∫ Z, C * frobeniusNorm (perturbMatrix A (supremumMatrix 𝒜) k ε δ Z - A) ∂μ := by
    refine integral_mono_ae hint_gap hint_frob ?_
    filter_upwards [ae_mem_noiseSupportBox A hk hε hδ0] with Z hZ; exact hpt Z hZ
  calc ∫ Z, |g xStar - g (xTilde Z)| ∂μ
      ≤ ∫ Z, C * frobeniusNorm (perturbMatrix A (supremumMatrix 𝒜) k ε δ Z - A) ∂μ := hmono
    _ = C * ∫ Z, frobeniusNorm (perturbMatrix A (supremumMatrix 𝒜) k ε δ Z - A) ∂μ :=
        integral_const_mul _ _
    _ ≤ C * xiBound A (supremumMatrix 𝒜) k ε δ :=
        mul_le_mul_of_nonneg_left
          (integral_frobeniusNorm_perturb_sub_le_xi hbdd hA hk hε hδ0) hC

/-- **Theorem 3 (`\label{thm:lp_accuracy_e}`, repaired via uniform augmented Hoffman bound).**
Under a uniform upper bound `H_sup` on `hoffmanConstant (augConstraintMatrix \tilde{A})` over
`noiseSupportBox A k ε δ`, any measurable optimal selection `xTilde Z` of `(DP-P)` satisfies
`E[|g(x^*) - g(\tilde{x}^*)|] ≤ L * ‖\bar{x}‖₂ * H_sup * \xi(A, \bar{A}, k, ε, δ)`. -/
theorem expected_objective_gap_le_of_hoffmanBound {m n : ℕ}
    {𝒜 : Set (Matrix (Fin m) (Fin n) ℝ)} (hbdd : IsBoundedMatrixFamily 𝒜)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ∈ 𝒜) {b : Fin m → ℝ}
    {L : ℝ≥0} {g : (Fin n → ℝ) → ℝ} (hg : IsLipschitzConcaveOn L g)
    {xStar xbar : Fin n → ℝ} (hxStar : xStar ∈ primalOptimalSet A b g)
    (hxbar : IsMaximizerOn (primalFeasibleSet A b)
      (fun x ↦ Real.sqrt (∑ j : Fin n, (x j) ^ 2)) xbar)
    {k ε δ : ℝ} (hk : 0 < k) (hε : 0 < ε) (hδ0 : 0 < δ) {H_sup : ℝ}
    (hH : ∀ Z ∈ noiseSupportBox A k ε δ,
      hoffmanConstant (augConstraintMatrix (perturbMatrix A (supremumMatrix 𝒜) k ε δ Z)) ≤ H_sup)
    {xTilde : Matrix (Fin m) (Fin n) ℝ → (Fin n → ℝ)} (hxTilde_meas : Measurable xTilde)
    (hxTilde_opt : ∀ Z ∈ noiseSupportBox A k ε δ,
      xTilde Z ∈ primalOptimalSet (perturbMatrix A (supremumMatrix 𝒜) k ε δ Z) b g) :
    ∫ Z, |g xStar - g (xTilde Z)| ∂noiseMatrixMeasure A k ε δ ≤
      (L : ℝ) * Real.sqrt (∑ j : Fin n, (xbar j) ^ 2) * H_sup *
        xiBound A (supremumMatrix 𝒜) k ε δ := by
  have h0_mem : (0 : Matrix (Fin m) (Fin n) ℝ) ∈ noiseSupportBox A k ε δ := by
    rw [mem_noiseSupportBox_iff]
    intro i j
    have hs0 := rowTruncationRadius_nonneg hk.le hε hδ0 (rowNonzeroCount A i)
    simp only [Matrix.zero_apply]; exact ⟨by linarith, hs0⟩
  have hH0 : 0 ≤ H_sup := (hoffmanConstant_nonneg _).trans (hH 0 h0_mem)
  have hnorm_le : Real.sqrt (∑ j : Fin n, (xStar j) ^ 2) ≤
      Real.sqrt (∑ j : Fin n, (xbar j) ^ 2) :=
    (isMaximizerOn_iff.mp hxbar).2 xStar (mem_primalOptimalSet_iff.mp hxStar).1
  have hC : 0 ≤ (L : ℝ) * Real.sqrt (∑ j : Fin n, (xbar j) ^ 2) * H_sup := by positivity
  refine expected_abs_sub_le_of_pointwise_bound hbdd hA hg hk hε hδ0 xStar hxTilde_meas hC ?_
  intro Z hZ
  refine (abs_objective_gap_le_of_hoffmanBound hbdd hA hg hZ hxStar (hxTilde_opt Z hZ)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hnorm_le L.coe_nonneg)
    (hH Z hZ) (hoffmanConstant_nonneg _) (mul_nonneg L.coe_nonneg (Real.sqrt_nonneg _)))
    (frobeniusNorm_nonneg _)

/-- **Theorem 3 (`\label{thm:lp_accuracy_e}`, halfspace-maximizer `\bar{x}` variant).**
Matches `\eqref{eq:xbar}` literally by taking `xbar` to maximize Euclidean norm over the
halfspace region `halfspaceRegion A b = F(A)` (which contains `primalFeasibleSet A b`). -/
theorem expected_objective_gap_le_of_hoffmanBound_halfspace {m n : ℕ}
    {𝒜 : Set (Matrix (Fin m) (Fin n) ℝ)} (hbdd : IsBoundedMatrixFamily 𝒜)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ∈ 𝒜) {b : Fin m → ℝ}
    {L : ℝ≥0} {g : (Fin n → ℝ) → ℝ} (hg : IsLipschitzConcaveOn L g)
    {xStar xbar : Fin n → ℝ} (hxStar : xStar ∈ primalOptimalSet A b g)
    (hxbar : IsMaximizerOn (halfspaceRegion A b)
      (fun x ↦ Real.sqrt (∑ j : Fin n, (x j) ^ 2)) xbar)
    {k ε δ : ℝ} (hk : 0 < k) (hε : 0 < ε) (hδ0 : 0 < δ) {H_sup : ℝ}
    (hH : ∀ Z ∈ noiseSupportBox A k ε δ,
      hoffmanConstant (augConstraintMatrix (perturbMatrix A (supremumMatrix 𝒜) k ε δ Z)) ≤ H_sup)
    {xTilde : Matrix (Fin m) (Fin n) ℝ → (Fin n → ℝ)} (hxTilde_meas : Measurable xTilde)
    (hxTilde_opt : ∀ Z ∈ noiseSupportBox A k ε δ,
      xTilde Z ∈ primalOptimalSet (perturbMatrix A (supremumMatrix 𝒜) k ε δ Z) b g) :
    ∫ Z, |g xStar - g (xTilde Z)| ∂noiseMatrixMeasure A k ε δ ≤
      (L : ℝ) * Real.sqrt (∑ j : Fin n, (xbar j) ^ 2) * H_sup *
        xiBound A (supremumMatrix 𝒜) k ε δ := by
  have h0_mem : (0 : Matrix (Fin m) (Fin n) ℝ) ∈ noiseSupportBox A k ε δ := by
    rw [mem_noiseSupportBox_iff]
    intro i j
    have hs0 := rowTruncationRadius_nonneg hk.le hε hδ0 (rowNonzeroCount A i)
    simp only [Matrix.zero_apply]; exact ⟨by linarith, hs0⟩
  have hH0 : 0 ≤ H_sup := (hoffmanConstant_nonneg _).trans (hH 0 h0_mem)
  have hnorm_le : Real.sqrt (∑ j : Fin n, (xStar j) ^ 2) ≤
      Real.sqrt (∑ j : Fin n, (xbar j) ^ 2) :=
    (isMaximizerOn_iff.mp hxbar).2 xStar
      (primalFeasibleSet_subset_halfspaceRegion A b (mem_primalOptimalSet_iff.mp hxStar).1)
  have hC : 0 ≤ (L : ℝ) * Real.sqrt (∑ j : Fin n, (xbar j) ^ 2) * H_sup := by positivity
  refine expected_abs_sub_le_of_pointwise_bound hbdd hA hg hk hε hδ0 xStar hxTilde_meas hC ?_
  intro Z hZ
  refine (abs_objective_gap_le_of_hoffmanBound hbdd hA hg hZ hxStar (hxTilde_opt Z hZ)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hnorm_le L.coe_nonneg)
    (hH Z hZ) (hoffmanConstant_nonneg _) (mul_nonneg L.coe_nonneg (Real.sqrt_nonneg _)))
    (frobeniusNorm_nonneg _)

/-- **Theorem 3 (`\label{thm:lp_accuracy_e}`, `privatizeMatrixMeasure` pushforward form).**
States the expected objective gap directly as an integral against Algorithm 1's output law
`privatizeMatrixMeasure A (supremumMatrix 𝒜) k ε δ` for a measurable solver `solve`. -/
theorem expected_objective_gap_privatizeMatrixMeasure_le_of_hoffmanBound {m n : ℕ}
    {𝒜 : Set (Matrix (Fin m) (Fin n) ℝ)} (hbdd : IsBoundedMatrixFamily 𝒜)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ∈ 𝒜) {b : Fin m → ℝ}
    {L : ℝ≥0} {g : (Fin n → ℝ) → ℝ} (hg : IsLipschitzConcaveOn L g)
    {xStar xbar : Fin n → ℝ} (hxStar : xStar ∈ primalOptimalSet A b g)
    (hxbar : IsMaximizerOn (primalFeasibleSet A b)
      (fun x ↦ Real.sqrt (∑ j : Fin n, (x j) ^ 2)) xbar)
    {k ε δ : ℝ} (hk : 0 < k) (hε : 0 < ε) (hδ0 : 0 < δ) {H_sup : ℝ}
    (hH : ∀ Z ∈ noiseSupportBox A k ε δ,
      hoffmanConstant (augConstraintMatrix (perturbMatrix A (supremumMatrix 𝒜) k ε δ Z)) ≤ H_sup)
    {solve : Matrix (Fin m) (Fin n) ℝ → (Fin n → ℝ)} (hsolve_meas : Measurable solve)
    (hsolve_opt : ∀ Z ∈ noiseSupportBox A k ε δ,
      solve (perturbMatrix A (supremumMatrix 𝒜) k ε δ Z) ∈
        primalOptimalSet (perturbMatrix A (supremumMatrix 𝒜) k ε δ Z) b g) :
    ∫ Atilde, |g xStar - g (solve Atilde)| ∂privatizeMatrixMeasure A (supremumMatrix 𝒜) k ε δ ≤
      (L : ℝ) * Real.sqrt (∑ j : Fin n, (xbar j) ^ 2) * H_sup *
        xiBound A (supremumMatrix 𝒜) k ε δ := by
  have hmeas_p : Measurable (perturbMatrix A (supremumMatrix 𝒜) k ε δ) := by
    rw [show perturbMatrix A (supremumMatrix 𝒜) k ε δ =
        clampMatrix (fun i j ↦ A i j = 0) (supremumMatrix 𝒜) ∘
          perturbMatrixRaw A k ε δ from
      funext fun Z ↦ perturbMatrix_eq_clampMatrix A (supremumMatrix 𝒜) k ε δ Z]
    refine (measurable_clampMatrix _ _).comp (Measurable.of_eval_matrix _ fun i j ↦ ?_)
    change Measurable fun Z : Matrix (Fin m) (Fin n) ℝ ↦
      if A i j = 0 then 0 else A i j + rowTruncationRadius k ε δ (rowNonzeroCount A i) + Z i j
    by_cases h0 : A i j = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      exact measurable_const.add Matrix.measurable_apply
  have hcont_g : Continuous g := by
    have heq : g = (fun x : EuclideanSpace ℝ (Fin n) ↦ g x.ofLp) ∘
        (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) := rfl
    rw [heq]
    exact hg.1.continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ))
  have hmeas_fn : Measurable fun Atilde : Matrix (Fin m) (Fin n) ℝ ↦ |g xStar - g (solve Atilde)| :=
    continuous_abs.measurable.comp (measurable_const.sub (hcont_g.measurable.comp hsolve_meas))
  rw [← noiseMatrixMeasure_map_perturbMatrix A (supremumMatrix 𝒜) hk hε hδ0,
    integral_map hmeas_p.aemeasurable hmeas_fn.aestronglyMeasurable]
  exact expected_objective_gap_le_of_hoffmanBound hbdd hA hg hxStar hxbar hk hε hδ0 hH
    (hsolve_meas.comp hmeas_p) hsolve_opt

/-- **Pointwise accuracy bound under a uniform Slater margin `\eta > 0` for `supremumMatrix 𝒜`.**
Without invoking any Hoffman constant, if `xSlater ≥ 0` satisfies
`(supremumMatrix 𝒜 *ᵥ xSlater) i + η ≤ b i` for all `i`, then convex interpolation between `xStar`
and `xSlater` yields
`g xStar - g xTilde ≤ (L * ‖xStar - xSlater‖₂ / η) * ‖xStar‖₂ * ‖\tilde{A} - A‖_F`. -/
theorem objective_gap_le_of_slaterMargin {m n : ℕ}
    {𝒜 : Set (Matrix (Fin m) (Fin n) ℝ)} (hbdd : IsBoundedMatrixFamily 𝒜)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ∈ 𝒜) {b : Fin m → ℝ}
    {L : ℝ≥0} {g : (Fin n → ℝ) → ℝ} (hg : IsLipschitzConcaveOn L g)
    {xStar xSlater : Fin n → ℝ} (hxStar : xStar ∈ primalOptimalSet A b g)
    (hxSlater_nonneg : ∀ j, 0 ≤ xSlater j) {η : ℝ} (hη : 0 < η)
    (hxSlater_slack : ∀ i, (supremumMatrix 𝒜 *ᵥ xSlater) i + η ≤ b i)
    {k ε δ : ℝ} {Z : Matrix (Fin m) (Fin n) ℝ} (hZ : Z ∈ noiseSupportBox A k ε δ)
    {xTilde : Fin n → ℝ}
    (hxTilde : xTilde ∈ primalOptimalSet (perturbMatrix A (supremumMatrix 𝒜) k ε δ Z) b g) :
    0 ≤ g xStar - g xTilde ∧
      g xStar - g xTilde ≤
        ((L : ℝ) * Real.sqrt (∑ j : Fin n, (xStar j - xSlater j) ^ 2) / η) *
          Real.sqrt (∑ j : Fin n, (xStar j) ^ 2) *
          frobeniusNorm (perturbMatrix A (supremumMatrix 𝒜) k ε δ Z - A) := by
  let Atilde := perturbMatrix A (supremumMatrix 𝒜) k ε δ Z
  let v : ℝ := frobeniusNorm (Atilde - A) * Real.sqrt (∑ j : Fin n, (xStar j) ^ 2)
  have hv0 : 0 ≤ v := mul_nonneg (frobeniusNorm_nonneg _) (Real.sqrt_nonneg _)
  have hvη_pos : 0 < v + η := by linarith
  let t : ℝ := v / (v + η)
  have ht0 : 0 ≤ t := div_nonneg hv0 hvη_pos.le
  have ht1 : t ≤ 1 := (div_le_one hvη_pos).mpr (by linarith)
  let y : Fin n → ℝ := fun j ↦ (1 - t) * xStar j + t * xSlater j
  have hxStar_feas := (mem_primalOptimalSet_iff.mp hxStar).1
  have hy_nonneg : ∀ j, 0 ≤ y j := fun j ↦
    add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) ((mem_primalFeasibleSet_iff.mp hxStar_feas).2 j))
      (mul_nonneg ht0 (hxSlater_nonneg j))
  have hy_ineq : Atilde *ᵥ y ≤ b := by
    intro i
    have hAxStar : (Atilde *ᵥ xStar) i ≤ b i + v := by
      have hsingle : (max 0 (((Atilde - A) *ᵥ xStar) i)) ^ 2 ≤
          ∑ i' : Fin m, (max 0 (((Atilde - A) *ᵥ xStar) i')) ^ 2 :=
        Finset.single_le_sum (f := fun i' : Fin m ↦ (max 0 (((Atilde - A) *ᵥ xStar) i')) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      have hdiff : ((Atilde - A) *ᵥ xStar) i ≤ v := (le_max_right 0 _).trans
        (((Real.sqrt_sq (le_max_left 0 _)).symm.trans_le (Real.sqrt_le_sqrt hsingle)).trans
          (mulVec_norm_le_frobeniusNorm_mul_euclNorm (Atilde - A) xStar))
      have hsub : (Atilde *ᵥ xStar) i = (A *ᵥ xStar) i + ((Atilde - A) *ᵥ xStar) i := by
        rw [Matrix.sub_mulVec, Pi.sub_apply]; ring
      linarith [(mem_primalFeasibleSet_iff.mp hxStar_feas).1 i]
    have hAxSlater : (Atilde *ᵥ xSlater) i ≤ b i - η := by
      have hsup : (Atilde *ᵥ xSlater) i ≤ (supremumMatrix 𝒜 *ᵥ xSlater) i := by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
          (perturbMatrix_le_upper (entry_le_supremumMatrix hbdd hA) k ε δ Z i j)
          (hxSlater_nonneg j)
      linarith [hxSlater_slack i]
    have hlin : (Atilde *ᵥ y) i = (1 - t) * (Atilde *ᵥ xStar) i + t * (Atilde *ᵥ xSlater) i := by
      simp only [Matrix.mulVec, dotProduct, y, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
        (Finset.sum_congr rfl fun _ _ ↦ by ring)
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hAxStar (sub_nonneg.mpr ht1))
      (mul_le_mul_of_nonneg_left hAxSlater ht0)
    have hid : (1 - t) * (b i + v) + t * (b i - η) = b i := by
      dsimp [t]; field_simp [hvη_pos.ne']; ring
    linarith
  obtain ⟨hgap0, hgap_lip⟩ := objective_gap_reduction hbdd hA hg hZ hxStar hxTilde
    (mem_primalFeasibleSet_iff.mpr ⟨hy_ineq, hy_nonneg⟩)
  have hdist_eq : Real.sqrt (∑ j : Fin n, (y j - xStar j) ^ 2) =
      t * Real.sqrt (∑ j : Fin n, (xStar j - xSlater j) ^ 2) := by
    have hsq : ∑ j : Fin n, (y j - xStar j) ^ 2 =
        t ^ 2 * ∑ j : Fin n, (xStar j - xSlater j) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp [y]; ring
    rw [hsq, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht0]
  have ht_le : t ≤ v / η := div_le_div_of_nonneg_left hv0 hη (by linarith)
  refine ⟨hgap0, hgap_lip.trans ?_⟩
  rw [hdist_eq]
  calc (L : ℝ) * (t * Real.sqrt (∑ j : Fin n, (xStar j - xSlater j) ^ 2))
      ≤ (L : ℝ) * ((v / η) * Real.sqrt (∑ j : Fin n, (xStar j - xSlater j) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht_le (Real.sqrt_nonneg _))
          L.coe_nonneg
    _ = ((L : ℝ) * Real.sqrt (∑ j : Fin n, (xStar j - xSlater j) ^ 2) / η) *
          Real.sqrt (∑ j : Fin n, (xStar j) ^ 2) * frobeniusNorm (Atilde - A) := by
        dsimp [v]; ring

/-- **Expected objective-gap bound (Theorem 3) without Hoffman constants under a uniform Slater
margin `\eta > 0` for `supremumMatrix 𝒜`.** -/
theorem expected_objective_gap_le_of_slaterMargin {m n : ℕ}
    {𝒜 : Set (Matrix (Fin m) (Fin n) ℝ)} (hbdd : IsBoundedMatrixFamily 𝒜)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ∈ 𝒜) {b : Fin m → ℝ}
    {L : ℝ≥0} {g : (Fin n → ℝ) → ℝ} (hg : IsLipschitzConcaveOn L g)
    {xStar xSlater : Fin n → ℝ} (hxStar : xStar ∈ primalOptimalSet A b g)
    (hxSlater_nonneg : ∀ j, 0 ≤ xSlater j) {η : ℝ} (hη : 0 < η)
    (hxSlater_slack : ∀ i, (supremumMatrix 𝒜 *ᵥ xSlater) i + η ≤ b i)
    {k ε δ : ℝ} (hk : 0 < k) (hε : 0 < ε) (hδ0 : 0 < δ)
    {xTilde : Matrix (Fin m) (Fin n) ℝ → (Fin n → ℝ)} (hxTilde_meas : Measurable xTilde)
    (hxTilde_opt : ∀ Z ∈ noiseSupportBox A k ε δ,
      xTilde Z ∈ primalOptimalSet (perturbMatrix A (supremumMatrix 𝒜) k ε δ Z) b g) :
    ∫ Z, |g xStar - g (xTilde Z)| ∂noiseMatrixMeasure A k ε δ ≤
      ((L : ℝ) * Real.sqrt (∑ j : Fin n, (xStar j - xSlater j) ^ 2) / η) *
        Real.sqrt (∑ j : Fin n, (xStar j) ^ 2) * xiBound A (supremumMatrix 𝒜) k ε δ := by
  set C : ℝ := ((L : ℝ) * Real.sqrt (∑ j : Fin n, (xStar j - xSlater j) ^ 2) / η) *
    Real.sqrt (∑ j : Fin n, (xStar j) ^ 2)
  have hC : 0 ≤ C := by positivity
  refine expected_abs_sub_le_of_pointwise_bound hbdd hA hg hk hε hδ0 xStar hxTilde_meas hC ?_
  intro Z hZ
  obtain ⟨h0, hle⟩ := objective_gap_le_of_slaterMargin hbdd hA hg hxStar hxSlater_nonneg
    hη hxSlater_slack hZ (hxTilde_opt Z hZ)
  rwa [abs_of_nonneg h0]

end AccuracyTheorems

end Papers.arxiv_2409_08364
