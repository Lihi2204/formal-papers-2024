module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennadiy Averkov, Ivan Soprunov, "An
   Algebraic-Combinatorial Proof of a Bézout-Type Inequality for Mixed Volumes of
   Three-Dimensional Zonoids", arXiv:2409.18928, https://arxiv.org/abs/2409.18928v1, DOI:
   https://doi.org/10.1007/s00454-025-00745-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.MixedVolume.AleksandrovFenchelBase
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import PaperLib.Geometry.Convex.MixedVolume.Properties
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Multivariate Volume Polynomials, General Convex Bézout Inequality, and Square-Pyramid Sharpness

This module formalizes the general convex-body comparison theory from Section 1 and the concluding
sharpness remark of Averkov–Soprunov (`arxiv-2409.18928`):

- **Three-dimensional mixed volume shorthand and multivariate volume polynomials**:
  `Papers.arxiv_2409_18928.mixedVolume3` with symmetry, nonnegativity, diagonal volume
  specialization, and Minkowski multilinearity; the degree-`d` multivariate volume polynomial
  `Papers.arxiv_2409_18928.volumePolynomial` in `MvPolynomial (Fin k) ℝ`, its homogeneity
  (`Papers.arxiv_2409_18928.isHomogeneous_volumePolynomial`), Minkowski evaluation on the
  nonnegative orthant (`Papers.arxiv_2409_18928.eval_volumePolynomial_eq_volume`), explicit
  `10`-term cubic expansion (`Papers.arxiv_2409_18928.volumePolynomial_fin_three_eq`,
  `Papers.arxiv_2409_18928.eval_volumePolynomial_fin_three_eq`), and coefficient extraction
  (`Papers.arxiv_2409_18928.coeff_volumePolynomial_cube`,
  `Papers.arxiv_2409_18928.coeff_volumePolynomial_sq_mul`,
  `Papers.arxiv_2409_18928.coeff_volumePolynomial_xyz`,
  `Papers.arxiv_2409_18928.mixedVolume3_eq_of_volumePolynomial_eq`).
- **General Bézout-type inequality from Aleksandrov–Fenchel**: unconditional proof of
  $$V(A, A, K_1, \dots, K_{d-2})\, V(B, C, K_1, \dots, K_{d-2})
    \le 2\, V(A, B, K_1, \dots, K_{d-2})\, V(A, C, K_1, \dots, K_{d-2})$$
  for arbitrary convex bodies in `EuclideanSpace ℝ (Fin d)` (`2 ≤ d`) in `Fin.cons`,
  `ConvexBody.afTuple`, and `d = 3` forms
  (`Papers.arxiv_2409_18928.mixedVolume_cons_aa_mul_bc_le_two`,
  `Papers.arxiv_2409_18928.mixedVolume_afTuple_aa_mul_bc_le_two`,
  `Papers.arxiv_2409_18928.mixedVolume3_aaa_mul_abc_le_two`).
- **Square-pyramid sharpness witness**: `Papers.arxiv_2409_18928.squarePyramid`,
  `Papers.arxiv_2409_18928.unitSegmentE1`, and `Papers.arxiv_2409_18928.unitSegmentE2` in
  `EuclideanSpace ℝ (Fin 3)`, exact linear-inequality description and three-dimensional Lebesgue
  volume `(1 / 3) * a ^ 3 + (1 / 2) * a ^ 2 * b + (1 / 2) * a ^ 2 * c + a * b * c` of their
  nonnegative Minkowski combination (`Papers.arxiv_2409_18928.mem_smul_squarePyramid_add_set_iff`,
  `Papers.arxiv_2409_18928.volume_real_squarePyramid_comb`), exact mixed volumes `1 / 3` and
  `1 / 6`, sharpness characterization `2 ≤ κ`
  (`Papers.arxiv_2409_18928.general_convex_bezout_const_iff`), and refutation of the `3 / 2`
  zonoid constant (`Papers.arxiv_2409_18928.not_zonoid_bezout_squarePyramid`).

## Main declarations

- `Papers.arxiv_2409_18928.mixedVolume3`, `Papers.arxiv_2409_18928.volumePolynomial`,
  `Papers.arxiv_2409_18928.isHomogeneous_volumePolynomial`,
  `Papers.arxiv_2409_18928.eval_volumePolynomial_eq_volume`,
  `Papers.arxiv_2409_18928.volumePolynomial_fin_three_eq`,
  `Papers.arxiv_2409_18928.mixedVolume3_eq_of_volumePolynomial_eq`.
- `Papers.arxiv_2409_18928.mixedVolume_cons_aa_mul_bc_le_two`,
  `Papers.arxiv_2409_18928.mixedVolume_afTuple_aa_mul_bc_le_two`,
  `Papers.arxiv_2409_18928.mixedVolume3_aaa_mul_abc_le_two`.
- `Papers.arxiv_2409_18928.stdBasis3`, `Papers.arxiv_2409_18928.squarePyramid`,
  `Papers.arxiv_2409_18928.unitSegmentE1`, `Papers.arxiv_2409_18928.unitSegmentE2`,
  `Papers.arxiv_2409_18928.volume_real_squarePyramid_comb`,
  `Papers.arxiv_2409_18928.mixedVolume3_squarePyramid_eq_two`,
  `Papers.arxiv_2409_18928.general_convex_bezout_const_iff`,
  `Papers.arxiv_2409_18928.not_zonoid_bezout_squarePyramid`.

## Source correspondence

Source file: `3_zonoids_dim_3.tex`.

- Lines 269–294 and 346–351: `Papers.arxiv_2409_18928.mixedVolume3`,
  `Papers.arxiv_2409_18928.volumePolynomial`,
  `Papers.arxiv_2409_18928.isHomogeneous_volumePolynomial`,
  `Papers.arxiv_2409_18928.eval_volumePolynomial_eq_volume`,
  `Papers.arxiv_2409_18928.volumePolynomial_fin_three_eq`,
  `Papers.arxiv_2409_18928.eval_volumePolynomial_fin_three_eq`,
  `Papers.arxiv_2409_18928.coeff_volumePolynomial_cube`,
  `Papers.arxiv_2409_18928.coeff_volumePolynomial_sq_mul`,
  `Papers.arxiv_2409_18928.coeff_volumePolynomial_xyz`,
  `Papers.arxiv_2409_18928.mixedVolume3_eq_of_volumePolynomial_eq`.
- Lines 323–328:
  `Papers.arxiv_2409_18928.mixedVolume_cons_aa_mul_bc_le_two`,
  `Papers.arxiv_2409_18928.mixedVolume_afTuple_aa_mul_bc_le_two`,
  `Papers.arxiv_2409_18928.mixedVolume3_aaa_mul_abc_le_two`.
- Lines 328–331: `Papers.arxiv_2409_18928.squarePyramid`,
  `Papers.arxiv_2409_18928.unitSegmentE1`, `Papers.arxiv_2409_18928.unitSegmentE2`,
  `Papers.arxiv_2409_18928.mem_smul_squarePyramid_add_set_iff`,
  `Papers.arxiv_2409_18928.volume_real_squarePyramid_comb`,
  `Papers.arxiv_2409_18928.mixedVolume3_squarePyramid_aaa`,
  `Papers.arxiv_2409_18928.mixedVolume3_squarePyramid_abc`,
  `Papers.arxiv_2409_18928.mixedVolume3_squarePyramid_aab`,
  `Papers.arxiv_2409_18928.mixedVolume3_squarePyramid_aac`,
  `Papers.arxiv_2409_18928.mixedVolume3_squarePyramid_eq_two`,
  `Papers.arxiv_2409_18928.general_convex_bezout_const_iff`,
  `Papers.arxiv_2409_18928.not_zonoid_bezout_squarePyramid`,
  `Papers.arxiv_2409_18928.volumePolynomial_ne_squarePyramid_of_le_three_halves`.

## Formalization Notes

- Line 285 writes `\lambda_{i_1} \cdots \lambda_{i_k}` for the monomial factor in the general
  degree-`d` sum instead of `\lambda_{i_1} \cdots \lambda_{i_d}` (already stated as homogeneous of
  degree `d` on lines 271–272 and specialized accurately on lines 290–291);
  `Papers.arxiv_2409_18928.volumePolynomial` uses the degree-`d` product `∏ r : Fin d, X (j r)`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators Pointwise

namespace Papers.arxiv_2409_18928

/-! ### Section 1: Three-dimensional mixed volume shorthand and multivariate volume polynomials -/

section MixedVolume3

/-- Three-dimensional mixed volume $V(A, B, C)$ of convex bodies `A, B, C` in
`EuclideanSpace ℝ (Fin 3)`. -/
def mixedVolume3 (A B C : ConvexBody (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  ConvexBody.mixedVolume ![A, B, C]

/-- Definitional unfolding of `Papers.arxiv_2409_18928.mixedVolume3`. -/
theorem mixedVolume3_def (A B C : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    mixedVolume3 A B C = ConvexBody.mixedVolume ![A, B, C] := (rfl)

private lemma vec3_comp_swap_01 {α : Type*} (a b c : α) :
    ![a, b, c] ∘ Equiv.swap (0 : Fin 3) 1 = ![b, a, c] := by funext i; fin_cases i <;> rfl

private lemma vec3_comp_swap_12 {α : Type*} (a b c : α) :
    ![a, b, c] ∘ Equiv.swap (1 : Fin 3) 2 = ![a, c, b] := by funext i; fin_cases i <;> rfl

private lemma vec3_comp_swap_02 {α : Type*} (a b c : α) :
    ![a, b, c] ∘ Equiv.swap (0 : Fin 3) 2 = ![c, b, a] := by funext i; fin_cases i <;> rfl

private lemma update_vec3_zero {α : Type*} (a x b c : α) :
    Function.update ![a, b, c] 0 x = ![x, b, c] := by funext i; fin_cases i <;> rfl

/-- Symmetry of `mixedVolume3` under swapping the first and second arguments. -/
theorem mixedVolume3_comm_12 (A B C : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    mixedVolume3 B A C = mixedVolume3 A B C := by
  rw [mixedVolume3_def, mixedVolume3_def, ← vec3_comp_swap_01, ConvexBody.mixedVolume_comp_perm]

/-- Symmetry of `mixedVolume3` under swapping the second and third arguments. -/
theorem mixedVolume3_comm_23 (A B C : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    mixedVolume3 A C B = mixedVolume3 A B C := by
  rw [mixedVolume3_def, mixedVolume3_def, ← vec3_comp_swap_12, ConvexBody.mixedVolume_comp_perm]

/-- Symmetry of `mixedVolume3` under swapping the first and third arguments. -/
theorem mixedVolume3_comm_13 (A B C : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    mixedVolume3 C B A = mixedVolume3 A B C := by
  rw [mixedVolume3_def, mixedVolume3_def, ← vec3_comp_swap_02, ConvexBody.mixedVolume_comp_perm]

/-- Nonnegativity of `mixedVolume3` for all convex bodies in `EuclideanSpace ℝ (Fin 3)`. -/
theorem mixedVolume3_nonneg (A B C : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    0 ≤ mixedVolume3 A B C := by
  rw [mixedVolume3_def]; exact ConvexBody.mixedVolume_nonneg ![A, B, C]

/-- Diagonal specialization: `mixedVolume3 A A A` equals the three-dimensional Lebesgue volume of
`A`. -/
@[simp, grind =]
theorem mixedVolume3_self (A : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    mixedVolume3 A A A =
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).real
        (A : Set (EuclideanSpace ℝ (Fin 3))) := by
  have hconst : (![A, A, A] : Fin 3 → ConvexBody (EuclideanSpace ℝ (Fin 3))) = fun _ ↦ A := by
    funext i; fin_cases i <;> rfl
  rw [mixedVolume3_def, hconst, ConvexBody.mixedVolume_const (by decide)]

/-- Minkowski additivity of `mixedVolume3` in the first argument. -/
theorem mixedVolume3_add_left (A₁ A₂ B C : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    mixedVolume3 (A₁ + A₂) B C = mixedVolume3 A₁ B C + mixedVolume3 A₂ B C := by
  simpa only [update_vec3_zero, ← mixedVolume3_def] using
    ConvexBody.mixedVolume_update_add ![A₁, B, C] 0 A₁ A₂

/-- Minkowski additivity of `mixedVolume3` in the second argument. -/
theorem mixedVolume3_add_mid (A B₁ B₂ C : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    mixedVolume3 A (B₁ + B₂) C = mixedVolume3 A B₁ C + mixedVolume3 A B₂ C := by
  rw [mixedVolume3_comm_12 (B₁ + B₂) A C, mixedVolume3_add_left, mixedVolume3_comm_12 A B₁ C,
    mixedVolume3_comm_12 A B₂ C]

/-- Minkowski additivity of `mixedVolume3` in the third argument. -/
theorem mixedVolume3_add_right (A B C₁ C₂ : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    mixedVolume3 A B (C₁ + C₂) = mixedVolume3 A B C₁ + mixedVolume3 A B C₂ := by
  rw [mixedVolume3_comm_13 (C₁ + C₂) B A, mixedVolume3_add_left, mixedVolume3_comm_13 A B C₁,
    mixedVolume3_comm_13 A B C₂]

/-- Positive homogeneity of `mixedVolume3` in the first argument (`0 ≤ c`). -/
theorem mixedVolume3_smul_left {c : ℝ} (hc : 0 ≤ c)
    (A B C : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    mixedVolume3 (c • A) B C = c * mixedVolume3 A B C := by
  simpa only [update_vec3_zero, ← mixedVolume3_def] using
    ConvexBody.mixedVolume_update_smul ![A, B, C] 0 hc A

/-- Positive homogeneity of `mixedVolume3` in the second argument (`0 ≤ c`). -/
theorem mixedVolume3_smul_mid {c : ℝ} (hc : 0 ≤ c)
    (A B C : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    mixedVolume3 A (c • B) C = c * mixedVolume3 A B C := by
  rw [mixedVolume3_comm_12 (c • B) A C, mixedVolume3_smul_left hc, mixedVolume3_comm_12 A B C]

/-- Positive homogeneity of `mixedVolume3` in the third argument (`0 ≤ c`). -/
theorem mixedVolume3_smul_right {c : ℝ} (hc : 0 ≤ c)
    (A B C : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    mixedVolume3 A B (c • C) = c * mixedVolume3 A B C := by
  rw [mixedVolume3_comm_13 (c • C) B A, mixedVolume3_smul_left hc, mixedVolume3_comm_13 A B C]

end MixedVolume3

section VolumePolynomial

/-- The multivariate **volume polynomial**
$$f_{A_1, \dots, A_k}(\lambda_1, \dots, \lambda_k) =
  \sum_{j \in \{1, \dots, k\}^d} V(A_{j_1}, \dots, A_{j_d})\, \lambda_{j_1} \cdots \lambda_{j_d}$$
of a `k`-tuple `A` of convex bodies in `EuclideanSpace ℝ (Fin d)`. -/
def volumePolynomial {d k : ℕ}
    (A : Fin k → ConvexBody (EuclideanSpace ℝ (Fin d))) : MvPolynomial (Fin k) ℝ :=
  ∑ j : Fin d → Fin k, ConvexBody.mixedVolume (A ∘ j) • ∏ r : Fin d, MvPolynomial.X (j r)

/-- Definitional unfolding of `Papers.arxiv_2409_18928.volumePolynomial`. -/
theorem volumePolynomial_def {d k : ℕ}
    (A : Fin k → ConvexBody (EuclideanSpace ℝ (Fin d))) :
    volumePolynomial A =
      ∑ j : Fin d → Fin k,
        ConvexBody.mixedVolume (A ∘ j) • ∏ r : Fin d, MvPolynomial.X (j r) := (rfl)

/-- For every `d` and `k`, `volumePolynomial A` is a homogeneous polynomial of degree `d`. -/
theorem isHomogeneous_volumePolynomial {d k : ℕ}
    (A : Fin k → ConvexBody (EuclideanSpace ℝ (Fin d))) :
    (volumePolynomial A).IsHomogeneous d := by
  rw [volumePolynomial_def]
  refine MvPolynomial.IsHomogeneous.sum _ _ d fun j _ ↦ ?_
  rw [MvPolynomial.smul_eq_C_mul]
  refine MvPolynomial.IsHomogeneous.C_mul ?_ _
  simpa using MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun r : Fin d ↦ (MvPolynomial.X (j r) : MvPolynomial (Fin k) ℝ)) (fun _ ↦ 1)
    (fun r _ ↦ MvPolynomial.isHomogeneous_X ℝ (j r))

/-- **Minkowski's Volume Polynomial Identity**: for `1 ≤ d` and nonnegative weights
`lam : Fin k → ℝ`, evaluating `volumePolynomial A` at `lam` yields the `d`-dimensional Lebesgue
volume of the Minkowski combination `∑ i, lam i • A i`. -/
theorem eval_volumePolynomial_eq_volume {d k : ℕ} (hd : 1 ≤ d)
    (A : Fin k → ConvexBody (EuclideanSpace ℝ (Fin d)))
    (lam : Fin k → ℝ) (hlam : ∀ i, 0 ≤ lam i) :
    MvPolynomial.eval lam (volumePolynomial A) =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).real
        ((∑ i : Fin k, lam i • A i : ConvexBody (EuclideanSpace ℝ (Fin d))) :
          Set (EuclideanSpace ℝ (Fin d))) := by
  rw [ConvexBody.volume_sum_smul_eq_sum_mixedVolume hd A lam hlam, volumePolynomial_def, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [MvPolynomial.smul_eq_C_mul]

private lemma mvPolynomial_eq_of_forall_nonneg_eval_eq {k : ℕ} {P Q : MvPolynomial (Fin k) ℝ}
    (h : ∀ lam : Fin k → ℝ, (∀ i, 0 ≤ lam i) → MvPolynomial.eval lam P = MvPolynomial.eval lam Q) :
    P = Q :=
  MvPolynomial.funext_set (fun _ : Fin k ↦ Set.Ici (0 : ℝ)) (fun _ ↦ Set.Ici_infinite 0)
    fun lam hlam ↦ h lam fun i ↦ hlam i trivial

/-- Two volume polynomials agree in `MvPolynomial (Fin k) ℝ` whenever their evaluations agree on
all nonnegative weight vectors `lam : Fin k → ℝ`. -/
theorem volumePolynomial_eq_of_forall_nonneg_eval_eq {d₁ d₂ k : ℕ}
    {A : Fin k → ConvexBody (EuclideanSpace ℝ (Fin d₁))}
    {B : Fin k → ConvexBody (EuclideanSpace ℝ (Fin d₂))}
    (h : ∀ lam : Fin k → ℝ, (∀ i, 0 ≤ lam i) →
      MvPolynomial.eval lam (volumePolynomial A) = MvPolynomial.eval lam (volumePolynomial B)) :
    volumePolynomial A = volumePolynomial B :=
  mvPolynomial_eq_of_forall_nonneg_eval_eq h

private def finThreeTripleEquiv : (Fin 3 × Fin 3 × Fin 3) ≃ (Fin 3 → Fin 3) where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun j := (j 0, j 1, j 2)
  left_inv p := by rfl
  right_inv j := by funext r; fin_cases r <;> rfl

@[simp]
private lemma finThreeTripleEquiv_apply (p : Fin 3 × Fin 3 × Fin 3) :
    finThreeTripleEquiv p = ![p.1, p.2.1, p.2.2] := rfl

private lemma erase_zero_fin3 : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
private lemma erase_one_fin3 : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
private lemma erase_two_fin3 : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide

/-- Evaluation of the three-body volume polynomial in dimension three as an explicit `10`-term
homogeneous cubic in `lam 0, lam 1, lam 2`. -/
theorem eval_volumePolynomial_fin_three_eq
    (A : Fin 3 → ConvexBody (EuclideanSpace ℝ (Fin 3))) (lam : Fin 3 → ℝ) :
    MvPolynomial.eval lam (volumePolynomial A) =
      (∑ i : Fin 3, mixedVolume3 (A i) (A i) (A i) * lam i ^ 3) +
        (∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
          3 * mixedVolume3 (A i) (A i) (A j) * (lam i ^ 2 * lam j)) +
        6 * mixedVolume3 (A 0) (A 1) (A 2) * (lam 0 * lam 1 * lam 2) := by
  rw [volumePolynomial_def, map_sum, ← finThreeTripleEquiv.sum_comp]
  simp only [finThreeTripleEquiv_apply, MvPolynomial.smul_eq_C_mul, map_mul,
    MvPolynomial.eval_C, Fin.prod_univ_three, MvPolynomial.eval_X]
  simp_rw [Fintype.sum_prod_type]
  have hcomp (a b c : Fin 3) : A ∘ ![a, b, c] = ![A a, A b, A c] := by
    funext r; fin_cases r <;> rfl
  simp_rw [hcomp, ← mixedVolume3_def, Fin.sum_univ_three]
  rw [erase_zero_fin3, erase_one_fin3, erase_two_fin3]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
  rw [mixedVolume3_comm_23 (A 0) (A 0) (A 1), mixedVolume3_comm_13 (A 0) (A 0) (A 1),
    mixedVolume3_comm_23 (A 0) (A 0) (A 2), mixedVolume3_comm_13 (A 0) (A 0) (A 2),
    mixedVolume3_comm_23 (A 1) (A 1) (A 0), mixedVolume3_comm_13 (A 1) (A 1) (A 0),
    mixedVolume3_comm_23 (A 1) (A 1) (A 2), mixedVolume3_comm_13 (A 1) (A 1) (A 2),
    mixedVolume3_comm_23 (A 2) (A 2) (A 0), mixedVolume3_comm_13 (A 2) (A 2) (A 0),
    mixedVolume3_comm_23 (A 2) (A 2) (A 1), mixedVolume3_comm_13 (A 2) (A 2) (A 1),
    mixedVolume3_comm_23 (A 0) (A 1) (A 2), mixedVolume3_comm_12 (A 0) (A 1) (A 2),
    mixedVolume3_comm_13 (A 0) (A 2) (A 1), mixedVolume3_comm_12 (A 0) (A 2) (A 1),
    mixedVolume3_comm_23 (A 0) (A 1) (A 2), mixedVolume3_comm_13 (A 0) (A 1) (A 2)]
  ring

/-- Explicit `10`-term expansion of `volumePolynomial A` for three convex bodies in
`EuclideanSpace ℝ (Fin 3)` into `3` pure-cube terms, `6` square-linear terms, and `1` multilinear
term. -/
theorem volumePolynomial_fin_three_eq
    (A : Fin 3 → ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    volumePolynomial A =
      (∑ i : Fin 3, mixedVolume3 (A i) (A i) (A i) • MvPolynomial.X i ^ 3) +
        (∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
          (3 * mixedVolume3 (A i) (A i) (A j)) • (MvPolynomial.X i ^ 2 * MvPolynomial.X j)) +
        (6 * mixedVolume3 (A 0) (A 1) (A 2)) •
          (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) := by
  refine MvPolynomial.funext fun lam ↦ ?_
  rw [eval_volumePolynomial_fin_three_eq]
  simp [MvPolynomial.smul_eq_C_mul]

/-- Explicit `10`-term cubic expansion of the three-dimensional Lebesgue volume of
`∑ i : Fin 3, lam i • A i` for nonnegative weights `lam : Fin 3 → ℝ`. -/
theorem volume_sum_smul_fin_three_eq
    (A : Fin 3 → ConvexBody (EuclideanSpace ℝ (Fin 3)))
    (lam : Fin 3 → ℝ) (hlam : ∀ i, 0 ≤ lam i) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).real
        ((∑ i : Fin 3, lam i • A i : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
          Set (EuclideanSpace ℝ (Fin 3))) =
      (∑ i : Fin 3, mixedVolume3 (A i) (A i) (A i) * lam i ^ 3) +
        (∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
          3 * mixedVolume3 (A i) (A i) (A j) * (lam i ^ 2 * lam j)) +
        6 * mixedVolume3 (A 0) (A 1) (A 2) * (lam 0 * lam 1 * lam 2) := by
  rw [← eval_volumePolynomial_eq_volume (by decide) A lam hlam, eval_volumePolynomial_fin_three_eq]

private lemma X_sq_mul_X_eq_monomial {σ : Type*} (i j : σ) :
    (MvPolynomial.X i ^ 2 * MvPolynomial.X j : MvPolynomial σ ℝ) =
      MvPolynomial.monomial (Finsupp.single i 2 + Finsupp.single j 1) 1 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]

private lemma X_mul_X_mul_X_eq_monomial :
    (MvPolynomial.X (0 : Fin 3) * MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial (Fin 3) ℝ) =
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1) 1 := by
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one, mul_one]

private lemma finsupp3_eq_iff (f g : Fin 3 →₀ ℕ) :
    f = g ↔ f 0 = g 0 ∧ f 1 = g 1 ∧ f 2 = g 2 :=
  ⟨fun h ↦ by subst h; exact ⟨rfl, rfl, rfl⟩,
    fun ⟨h0, h1, h2⟩ ↦ Finsupp.ext fun k ↦ by fin_cases k <;> assumption⟩

private lemma coeff_volumePolynomial_fin_three
    (A : Fin 3 → ConvexBody (EuclideanSpace ℝ (Fin 3))) (d : Fin 3 →₀ ℕ) :
    (volumePolynomial A).coeff d =
      (∑ a : Fin 3,
        if Finsupp.single a 3 = d then mixedVolume3 (A a) (A a) (A a) else 0) +
      (∑ a : Fin 3, ∑ b ∈ Finset.univ.erase a,
        if Finsupp.single a 2 + Finsupp.single b 1 = d then
          3 * mixedVolume3 (A a) (A a) (A b) else 0) +
      (if Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1 + Finsupp.single 2 1 = d then
        6 * mixedVolume3 (A 0) (A 1) (A 2) else 0) := by
  rw [volumePolynomial_fin_three_eq]
  simp_rw [X_sq_mul_X_eq_monomial, MvPolynomial.X_pow_eq_monomial, X_mul_X_mul_X_eq_monomial]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- Coefficient of `X_i ^ 3` in `volumePolynomial A` for `A : Fin 3 → ConvexBody _`. -/
@[simp, grind =]
theorem coeff_volumePolynomial_cube
    (A : Fin 3 → ConvexBody (EuclideanSpace ℝ (Fin 3))) (i : Fin 3) :
    (volumePolynomial A).coeff (Finsupp.single i 3) =
      mixedVolume3 (A i) (A i) (A i) := by
  rw [coeff_volumePolynomial_fin_three]
  fin_cases i <;> simp [Fin.sum_univ_three, finsupp3_eq_iff]

/-- Coefficient of `X_i ^ 2 * X_j` (`i ≠ j`) in `volumePolynomial A` for
`A : Fin 3 → ConvexBody _`. -/
@[simp, grind =]
theorem coeff_volumePolynomial_sq_mul
    (A : Fin 3 → ConvexBody (EuclideanSpace ℝ (Fin 3))) {i j : Fin 3} (hij : i ≠ j) :
    (volumePolynomial A).coeff (Finsupp.single i 2 + Finsupp.single j 1) =
      3 * mixedVolume3 (A i) (A i) (A j) := by
  rw [coeff_volumePolynomial_fin_three]
  fin_cases i <;> fin_cases j <;> simp_all [Fin.sum_univ_three, finsupp3_eq_iff]

/-- Coefficient of `X_0 * X_1 * X_2` in `volumePolynomial A` for `A : Fin 3 → ConvexBody _`. -/
@[simp, grind =]
theorem coeff_volumePolynomial_xyz
    (A : Fin 3 → ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    (volumePolynomial A).coeff
        (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1 + Finsupp.single 2 1) =
      6 * mixedVolume3 (A 0) (A 1) (A 2) := by
  rw [coeff_volumePolynomial_fin_three]
  simp [Fin.sum_univ_three, finsupp3_eq_iff]

/-- Equality of three-body volume polynomials in dimension three implies equality of all mixed
volumes `mixedVolume3 (Z i) (Z j) (Z k) = mixedVolume3 (A i) (A j) (A k)`. -/
theorem mixedVolume3_eq_of_volumePolynomial_eq
    {Z A : Fin 3 → ConvexBody (EuclideanSpace ℝ (Fin 3))}
    (h : volumePolynomial Z = volumePolynomial A) (i j k : Fin 3) :
    mixedVolume3 (Z i) (Z j) (Z k) = mixedVolume3 (A i) (A j) (A k) := by
  let P (u v w : Fin 3) : Prop :=
    mixedVolume3 (Z u) (Z v) (Z w) = mixedVolume3 (A u) (A v) (A w)
  have hP12 {u v w : Fin 3} (hP : P u v w) : P v u w := by
    dsimp only [P] at hP ⊢
    rwa [mixedVolume3_comm_12 (Z u) (Z v) (Z w), mixedVolume3_comm_12 (A u) (A v) (A w)]
  have hP23 {u v w : Fin 3} (hP : P u v w) : P u w v := by
    dsimp only [P] at hP ⊢
    rwa [mixedVolume3_comm_23 (Z u) (Z v) (Z w), mixedVolume3_comm_23 (A u) (A v) (A w)]
  have hP13 {u v w : Fin 3} (hP : P u v w) : P w v u := by
    dsimp only [P] at hP ⊢
    rwa [mixedVolume3_comm_13 (Z u) (Z v) (Z w), mixedVolume3_comm_13 (A u) (A v) (A w)]
  have hcube (u : Fin 3) : P u u u := by
    simpa [P] using congrArg (fun q : MvPolynomial (Fin 3) ℝ ↦ q.coeff (Finsupp.single u 3)) h
  have hsq (u v : Fin 3) (huv : u ≠ v) : P u u v := by
    have hc := congrArg
      (fun q : MvPolynomial (Fin 3) ℝ ↦ q.coeff (Finsupp.single u 2 + Finsupp.single v 1)) h
    simp only [coeff_volumePolynomial_sq_mul _ huv] at hc; dsimp only [P]; linarith
  have hxyz : P 0 1 2 := by
    have hc := congrArg (fun q : MvPolynomial (Fin 3) ℝ ↦
      q.coeff (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1 + Finsupp.single 2 1)) h
    simp only [coeff_volumePolynomial_xyz] at hc; dsimp only [P]; linarith
  change P i j k
  fin_cases i <;> fin_cases j <;> fin_cases k
  exacts [hcube 0, hsq 0 1 (by decide), hsq 0 2 (by decide),
    hP23 (hsq 0 1 (by decide)), hP13 (hsq 1 0 (by decide)), hxyz,
    hP23 (hsq 0 2 (by decide)), hP23 hxyz, hP13 (hsq 2 0 (by decide)),
    hP13 (hsq 0 1 (by decide)), hP23 (hsq 1 0 (by decide)), hP12 hxyz,
    hsq 1 0 (by decide), hcube 1, hsq 1 2 (by decide),
    hP23 (hP12 hxyz), hP23 (hsq 1 2 (by decide)), hP13 (hsq 2 1 (by decide)),
    hP13 (hsq 0 2 (by decide)), hP12 (hP23 hxyz), hP23 (hsq 2 0 (by decide)),
    hP13 hxyz, hP13 (hsq 1 2 (by decide)), hP23 (hsq 2 1 (by decide)),
    hsq 2 0 (by decide), hsq 2 1 (by decide), hcube 2]

end VolumePolynomial

/-! ### Section 2: General convex Bézout-type inequality from Aleksandrov–Fenchel -/

section GeneralBezoutInequality

private lemma cons_cons_comp_swap_01 {m : ℕ} {α : Type*} (X Y : α) (K : Fin m → α) :
    Fin.cons X (Fin.cons Y K) ∘ Equiv.swap (0 : Fin (m + 2)) 1 =
      Fin.cons Y (Fin.cons X K) := by
  funext r
  refine Fin.cases ?_ (Fin.cases ?_ fun i ↦ ?_) r
  · simp
  · simp
  · simp [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (Fin.succ_succ_ne_one i)]

private lemma update_cons_cons_zero {m : ℕ} {α : Type*} (X Z Y : α) (K : Fin m → α) :
    Function.update (Fin.cons X (Fin.cons Y K) : Fin (m + 2) → α) 0 Z =
      (Fin.cons Z (Fin.cons Y K) : Fin (m + 2) → α) := by
  funext r; refine Fin.cases ?_ (fun j ↦ ?_) r <;> simp

private lemma real_bezout_of_quadratic {w u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hquad : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → 2 * s * t * w ≤ (s * u + t * v) ^ 2) :
    w ≤ 2 * u * v := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · by_contra! hw_pos
    have hw0 : 0 < w := by linarith
    nlinarith [hquad (v ^ 2 + 1) w (by positivity) hw0.le, sq_pos_of_pos hw0, sq_nonneg (v * w)]
  · rcases hv.eq_or_lt with rfl | hv_pos
    · by_contra! hw_pos
       -- handled via symmetric weight choice
      have hw0 : 0 < w := by linarith
      nlinarith [hquad w (u ^ 2 + 1) hw0.le (by positivity), sq_pos_of_pos hw0, sq_nonneg (u * w)]
    · nlinarith [hquad v u hv_pos.le hu_pos.le, mul_pos hu_pos hv_pos]

/-- **General Convex Bézout-Type Inequality** (`Fin.cons` form): for arbitrary convex bodies
`A, B, C` and `K : Fin m → ConvexBody (EuclideanSpace ℝ (Fin (m + 2)))`,
$$V(A, A, K_1, \dots, K_m)\, V(B, C, K_1, \dots, K_m)
  \le 2\, V(A, B, K_1, \dots, K_m)\, V(A, C, K_1, \dots, K_m).$$ -/
theorem mixedVolume_cons_aa_mul_bc_le_two {m : ℕ}
    (A B C : ConvexBody (EuclideanSpace ℝ (Fin (m + 2))))
    (K : Fin m → ConvexBody (EuclideanSpace ℝ (Fin (m + 2)))) :
    ConvexBody.mixedVolume (Fin.cons A (Fin.cons A K)) *
        ConvexBody.mixedVolume (Fin.cons B (Fin.cons C K)) ≤
      2 * ConvexBody.mixedVolume (Fin.cons A (Fin.cons B K)) *
        ConvexBody.mixedVolume (Fin.cons A (Fin.cons C K)) := by
  let f (X Y : ConvexBody (EuclideanSpace ℝ (Fin (m + 2)))) : ℝ :=
    ConvexBody.mixedVolume (Fin.cons X (Fin.cons Y K))
  have hf_comm (X Y) : f X Y = f Y X := by
    dsimp only [f]; rw [← cons_cons_comp_swap_01 Y X K, ConvexBody.mixedVolume_comp_perm]
  have hf_add_left (X₁ X₂ Y) : f (X₁ + X₂) Y = f X₁ Y + f X₂ Y := by
    simpa only [f, update_cons_cons_zero] using
      ConvexBody.mixedVolume_update_add (Fin.cons X₁ (Fin.cons Y K)) 0 X₁ X₂
  have hf_smul_left {c : ℝ} (hc : 0 ≤ c) (X Y) : f (c • X) Y = c * f X Y := by
    simpa only [f, update_cons_cons_zero] using
      ConvexBody.mixedVolume_update_smul (Fin.cons X (Fin.cons Y K)) 0 hc X
  have hf_add_right (X Y₁ Y₂) : f X (Y₁ + Y₂) = f X Y₁ + f X Y₂ := by
    rw [hf_comm X (Y₁ + Y₂), hf_add_left, hf_comm Y₁ X, hf_comm Y₂ X]
  have hf_smul_right {c : ℝ} (hc : 0 ≤ c) (X Y) : f X (c • Y) = c * f X Y := by
    rw [hf_comm X (c • Y), hf_smul_left hc, hf_comm Y X]
  have hf_nn (X Y) : 0 ≤ f X Y := ConvexBody.mixedVolume_nonneg _
  refine real_bezout_of_quadratic (hf_nn A B) (hf_nn A C) fun s t hs ht ↦ ?_
  have haf : f A A * f (s • B + t • C) (s • B + t • C) ≤ f A (s • B + t • C) ^ 2 :=
    ConvexBody.mixedVolume_cons_sq_ge_mul A (s • B + t • C) K
  have hlin : f A (s • B + t • C) = s * f A B + t * f A C := by
    rw [hf_add_right, hf_smul_right hs, hf_smul_right ht]
  have hdiag : f (s • B + t • C) (s • B + t • C) =
      s ^ 2 * f B B + 2 * s * t * f B C + t ^ 2 * f C C := by
    rw [hf_add_left, hf_smul_left hs, hf_smul_left ht, hf_add_right, hf_add_right,
      hf_smul_right hs, hf_smul_right ht, hf_smul_right hs, hf_smul_right ht, hf_comm C B]
    ring
  rw [hlin, hdiag] at haf
  have hdrop : 0 ≤ f A A * (s ^ 2 * f B B + t ^ 2 * f C C) :=
    mul_nonneg (hf_nn A A)
      (add_nonneg (mul_nonneg (sq_nonneg s) (hf_nn B B)) (mul_nonneg (sq_nonneg t) (hf_nn C C)))
  change 2 * s * t * (f A A * f B C) ≤ (s * f A B + t * f A C) ^ 2
  linarith

/-- **General Convex Bézout-Type Inequality** (`ConvexBody.afTuple` form): for `2 ≤ d` and
arbitrary convex bodies `A, B, C` and `K : Fin (d - 2) → ConvexBody (EuclideanSpace ℝ (Fin d))`,
$$V(A, A, K_1, \dots, K_{d-2})\, V(B, C, K_1, \dots, K_{d-2})
  \le 2\, V(A, B, K_1, \dots, K_{d-2})\, V(A, C, K_1, \dots, K_{d-2}).$$ -/
theorem mixedVolume_afTuple_aa_mul_bc_le_two {d : ℕ} (hd : 2 ≤ d)
    (A B C : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (K : Fin (d - 2) → ConvexBody (EuclideanSpace ℝ (Fin d))) :
    ConvexBody.mixedVolume (ConvexBody.afTuple A A K) *
        ConvexBody.mixedVolume (ConvexBody.afTuple B C K) ≤
      2 * ConvexBody.mixedVolume (ConvexBody.afTuple A B K) *
        ConvexBody.mixedVolume (ConvexBody.afTuple A C K) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [ConvexBody.afTuple_eq_cons_cons, ConvexBody.afTuple_eq_cons_cons,
    ConvexBody.afTuple_eq_cons_cons, ConvexBody.afTuple_eq_cons_cons]
  exact mixedVolume_cons_aa_mul_bc_le_two A B C K

/-- Three-dimensional Bézout-type inequality for arbitrary convex bodies `A, B, C` in
`EuclideanSpace ℝ (Fin 3)`:
$$V(A, A, A)\, V(A, B, C) \le 2\, V(A, A, B)\, V(A, A, C).$$ -/
theorem mixedVolume3_aaa_mul_abc_le_two
    (A B C : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    mixedVolume3 A A A * mixedVolume3 A B C ≤
      2 * mixedVolume3 A A B * mixedVolume3 A A C := by
  have h := mixedVolume_cons_aa_mul_bc_le_two A B C ![A]
  have hcons (X Y : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
      Fin.cons X (Fin.cons Y ![A]) = ![X, Y, A] := by funext i; fin_cases i <;> rfl
  rw [hcons, hcons, hcons, hcons, ← mixedVolume3_def, ← mixedVolume3_def, ← mixedVolume3_def,
    ← mixedVolume3_def, mixedVolume3_comm_13 A C B, mixedVolume3_comm_23 A B C,
    mixedVolume3_comm_23 A A B, mixedVolume3_comm_23 A A C] at h
  exact h

end GeneralBezoutInequality

/-! ### Section 3: Square-pyramid sharpness witness in dimension three -/

section SquarePyramidWitness

/-- Standard orthonormal basis vector $e_i$ (`i : Fin 3`) in `EuclideanSpace ℝ (Fin 3)`. -/
def stdBasis3 (i : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single i 1

/-- Definitional unfolding of `Papers.arxiv_2409_18928.stdBasis3`. -/
theorem stdBasis3_def (i : Fin 3) :
    stdBasis3 i = EuclideanSpace.single i 1 := (rfl)

/-- Coordinate evaluation of `stdBasis3 i` at `j`. -/
@[simp, grind =]
theorem stdBasis3_apply (i j : Fin 3) :
    stdBasis3 i j = if j = i then 1 else 0 := by
  rw [stdBasis3_def, PiLp.single_apply]

/-- The five-vertex **square pyramid**
$$\mathrm{conv}\{0,\, e_1,\, e_2,\, e_1 + e_2,\, e_3\}$$
in `EuclideanSpace ℝ (Fin 3)`, bundled as a `ConvexBody`. -/
def squarePyramid : ConvexBody (EuclideanSpace ℝ (Fin 3)) where
  carrier := convexHull ℝ
    ({0, stdBasis3 0, stdBasis3 1, stdBasis3 0 + stdBasis3 1, stdBasis3 2} :
      Set (EuclideanSpace ℝ (Fin 3)))
  convex' := convex_convexHull ℝ _
  isCompact' := (by simp :
    ({0, stdBasis3 0, stdBasis3 1, stdBasis3 0 + stdBasis3 1, stdBasis3 2} :
      Set (EuclideanSpace ℝ (Fin 3))).Finite).isCompact_convexHull ℝ
  nonempty' := convexHull_nonempty_iff.mpr ⟨0, by simp⟩

/-- Definitional unfolding of `Papers.arxiv_2409_18928.squarePyramid`. -/
theorem squarePyramid_def :
    squarePyramid =
      ⟨convexHull ℝ
        ({0, stdBasis3 0, stdBasis3 1, stdBasis3 0 + stdBasis3 1, stdBasis3 2} :
          Set (EuclideanSpace ℝ (Fin 3))),
        convex_convexHull ℝ _,
        (by simp :
          ({0, stdBasis3 0, stdBasis3 1, stdBasis3 0 + stdBasis3 1, stdBasis3 2} :
            Set (EuclideanSpace ℝ (Fin 3))).Finite).isCompact_convexHull ℝ,
        convexHull_nonempty_iff.mpr ⟨0, by simp⟩⟩ := (rfl)

/-- Carrier set of `squarePyramid`. -/
@[simp, grind =]
theorem coe_squarePyramid :
    (squarePyramid : Set (EuclideanSpace ℝ (Fin 3))) =
      convexHull ℝ
        ({0, stdBasis3 0, stdBasis3 1, stdBasis3 0 + stdBasis3 1, stdBasis3 2} :
          Set (EuclideanSpace ℝ (Fin 3))) := (rfl)

/-- Unit coordinate segment $[0, e_1]$ in `EuclideanSpace ℝ (Fin 3)`, bundled as a `ConvexBody`. -/
def unitSegmentE1 : ConvexBody (EuclideanSpace ℝ (Fin 3)) where
  carrier := segment ℝ 0 (stdBasis3 0)
  convex' := convex_segment 0 (stdBasis3 0)
  isCompact' := by
    rw [← convexHull_pair]; exact ((Set.finite_singleton _).insert _).isCompact_convexHull ℝ
  nonempty' := ⟨0, left_mem_segment ℝ 0 (stdBasis3 0)⟩

/-- Definitional unfolding of `Papers.arxiv_2409_18928.unitSegmentE1`. -/
theorem unitSegmentE1_def :
    unitSegmentE1 =
      ⟨segment ℝ 0 (stdBasis3 0), convex_segment 0 (stdBasis3 0),
        by rw [← convexHull_pair]; exact ((Set.finite_singleton _).insert _).isCompact_convexHull ℝ,
        ⟨0, left_mem_segment ℝ 0 (stdBasis3 0)⟩⟩ := (rfl)

/-- Carrier set of `unitSegmentE1`. -/
@[simp, grind =]
theorem coe_unitSegmentE1 :
    (unitSegmentE1 : Set (EuclideanSpace ℝ (Fin 3))) = segment ℝ 0 (stdBasis3 0) := (rfl)

/-- Unit coordinate segment $[0, e_2]$ in `EuclideanSpace ℝ (Fin 3)`, bundled as a `ConvexBody`. -/
def unitSegmentE2 : ConvexBody (EuclideanSpace ℝ (Fin 3)) where
  carrier := segment ℝ 0 (stdBasis3 1)
  convex' := convex_segment 0 (stdBasis3 1)
  isCompact' := by
    rw [← convexHull_pair]; exact ((Set.finite_singleton _).insert _).isCompact_convexHull ℝ
  nonempty' := ⟨0, left_mem_segment ℝ 0 (stdBasis3 1)⟩

/-- Definitional unfolding of `Papers.arxiv_2409_18928.unitSegmentE2`. -/
theorem unitSegmentE2_def :
    unitSegmentE2 =
      ⟨segment ℝ 0 (stdBasis3 1), convex_segment 0 (stdBasis3 1),
        by rw [← convexHull_pair]; exact ((Set.finite_singleton _).insert _).isCompact_convexHull ℝ,
        ⟨0, left_mem_segment ℝ 0 (stdBasis3 1)⟩⟩ := (rfl)

/-- Carrier set of `unitSegmentE2`. -/
@[simp, grind =]
theorem coe_unitSegmentE2 :
    (unitSegmentE2 : Set (EuclideanSpace ℝ (Fin 3))) = segment ℝ 0 (stdBasis3 1) := (rfl)

private lemma sum_weights4_mem_convexHull {V : Set (EuclideanSpace ℝ (Fin 3))}
    (w : Fin 4 → ℝ) (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) {x : EuclideanSpace ℝ (Fin 3)}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i : Fin 4, w i = 1) (hp : ∀ i, p i ∈ V)
    (hx : ∑ i : Fin 4, w i • p i = x) : x ∈ convexHull ℝ V :=
  hx ▸ (convex_convexHull ℝ V).sum_mem (fun i _ ↦ hw i) hsum
    fun i _ ↦ subset_convexHull ℝ V (hp i)

/-- Coordinate-inequality characterization of `squarePyramid`. -/
theorem mem_squarePyramid_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ squarePyramid ↔
      0 ≤ x 2 ∧ x 2 ≤ 1 ∧ 0 ≤ x 0 ∧ x 0 ≤ 1 - x 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 - x 2 := by
  change x ∈ (squarePyramid : Set (EuclideanSpace ℝ (Fin 3))) ↔ _
  rw [coe_squarePyramid]
  let H : Set (EuclideanSpace ℝ (Fin 3)) :=
    {y | 0 ≤ y 2 ∧ y 2 ≤ 1 ∧ 0 ≤ y 0 ∧ y 0 ≤ 1 - y 2 ∧ 0 ≤ y 1 ∧ y 1 ≤ 1 - y 2}
  have hH_conv : Convex ℝ H := fun u hu v hv s t hs ht hst ↦ by
    rcases hu with ⟨hu20, hu21, hu00, hu01, hu10, hu11⟩
    rcases hv with ⟨hv20, hv21, hv00, hv01, hv10, hv11⟩
    simp only [H, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hverts : ({0, stdBasis3 0, stdBasis3 1, stdBasis3 0 + stdBasis3 1, stdBasis3 2} :
      Set (EuclideanSpace ℝ (Fin 3))) ⊆ H := fun y hy ↦ by
    rcases hy with rfl | rfl | rfl | rfl | rfl <;> simp [H, stdBasis3_apply]
  refine ⟨fun hx ↦ convexHull_min hverts hH_conv hx, ?_⟩
  rintro ⟨hx20, hx21, hx00, hx01, hx10, hx11⟩
  rcases le_total (x 0) (x 1) with hle | hle
  · refine sum_weights4_mem_convexHull ![1 - x 2 - x 1, x 1 - x 0, x 0, x 2]
      ![0, stdBasis3 1, stdBasis3 0 + stdBasis3 1, stdBasis3 2]
      (fun i ↦ by fin_cases i <;> dsimp <;> linarith) (by simp [Fin.sum_univ_four])
      (fun i ↦ by fin_cases i <;> simp) ?_
    ext j; fin_cases j <;> simp [Fin.sum_univ_four, stdBasis3_apply]
  · refine sum_weights4_mem_convexHull ![1 - x 2 - x 0, x 0 - x 1, x 1, x 2]
      ![0, stdBasis3 0, stdBasis3 0 + stdBasis3 1, stdBasis3 2]
      (fun i ↦ by fin_cases i <;> dsimp <;> linarith) (by simp [Fin.sum_univ_four])
      (fun i ↦ by fin_cases i <;> simp) ?_
    ext j; fin_cases j <;> simp [Fin.sum_univ_four, stdBasis3_apply]

private lemma mem_smul_squarePyramid_iff {a : ℝ} (ha : 0 ≤ a)
    (y : EuclideanSpace ℝ (Fin 3)) :
    y ∈ a • (squarePyramid : Set (EuclideanSpace ℝ (Fin 3))) ↔
      0 ≤ y 2 ∧ y 2 ≤ a ∧ 0 ≤ y 0 ∧ y 0 ≤ a - y 2 ∧ 0 ≤ y 1 ∧ y 1 ≤ a - y 2 := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [SetLike.mem_coe, mem_squarePyramid_iff] at hp
    rcases hp with ⟨hp20, hp21, hp00, hp01, hp10, hp11⟩
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact ⟨mul_nonneg ha hp20, by nlinarith, mul_nonneg ha hp00, by nlinarith,
      mul_nonneg ha hp10, by nlinarith⟩
  · rintro ⟨hy20, hy2a, hy00, hy0a, hy10, hy1a⟩
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hy : y = 0 := by ext j; fin_cases j <;> simp <;> linarith
      subst hy
      exact ⟨0, by rw [SetLike.mem_coe, mem_squarePyramid_iff]; simp, smul_zero 0⟩
    · refine ⟨a⁻¹ • y, ?_, smul_inv_smul₀ ha_pos.ne' y⟩
      rw [SetLike.mem_coe, mem_squarePyramid_iff]
      simp only [PiLp.smul_apply, smul_eq_mul]
      have ha_inv : 0 < a⁻¹ := inv_pos.mpr ha_pos
      have hsub : a * (1 - a⁻¹ * y 2) = a - y 2 := by
        rw [mul_sub, mul_one, mul_inv_cancel_left₀ ha_pos.ne']
      exact ⟨mul_nonneg ha_inv.le hy20, (inv_mul_le_iff₀ ha_pos).mpr (by linarith),
        mul_nonneg ha_inv.le hy00, (inv_mul_le_iff₀ ha_pos).mpr (by linarith),
        mul_nonneg ha_inv.le hy10, (inv_mul_le_iff₀ ha_pos).mpr (by linarith)⟩

private lemma mem_smul_segment_stdBasis3_iff {b : ℝ} (hb : 0 ≤ b) (i : Fin 3)
    (u : EuclideanSpace ℝ (Fin 3)) :
    u ∈ b • segment ℝ (0 : EuclideanSpace ℝ (Fin 3)) (stdBasis3 i) ↔
      ∃ s : ℝ, 0 ≤ s ∧ s ≤ b ∧ u = s • stdBasis3 i := by
  constructor
  · rintro ⟨q, ⟨α, β, hα, hβ, hαβ, rfl⟩, rfl⟩
    exact ⟨b * β, mul_nonneg hb hβ, by nlinarith, by simp [smul_smul]⟩
  · rintro ⟨s, hs0, hsb, rfl⟩
    rcases hb.eq_or_lt with rfl | hb_pos
    · have hs_eq : s = 0 := le_antisymm hsb hs0
      subst hs_eq
      exact ⟨0, left_mem_segment ℝ 0 (stdBasis3 i), by simp⟩
    · refine ⟨(s / b) • stdBasis3 i, ⟨1 - s / b, s / b, ?_, div_nonneg hs0 hb_pos.le,
        by ring, by simp⟩, by dsimp only; rw [smul_smul, mul_div_cancel₀ _ hb_pos.ne']⟩
      linarith [(div_le_one hb_pos).mpr hsb]

/-- Exact linear-inequality characterization of the Minkowski combination
`a • squarePyramid + b • unitSegmentE1 + c • unitSegmentE2` for `0 ≤ a`, `0 ≤ b`, `0 ≤ c`. -/
theorem mem_smul_squarePyramid_add_set_iff {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ a • (squarePyramid : Set (EuclideanSpace ℝ (Fin 3))) +
          b • (unitSegmentE1 : Set (EuclideanSpace ℝ (Fin 3))) +
          c • (unitSegmentE2 : Set (EuclideanSpace ℝ (Fin 3))) ↔
      0 ≤ x 2 ∧ x 2 ≤ a ∧ 0 ≤ x 0 ∧ x 0 ≤ a - x 2 + b ∧ 0 ≤ x 1 ∧ x 1 ≤ a - x 2 + c := by
  rw [coe_unitSegmentE1, coe_unitSegmentE2]
  constructor
  · rintro ⟨_, ⟨y, hy, u, hu, rfl⟩, v, hv, rfl⟩
    rw [mem_smul_squarePyramid_iff ha] at hy
    rcases (mem_smul_segment_stdBasis3_iff hb 0 _).mp hu with ⟨s, hs0, hsb, rfl⟩
    rcases (mem_smul_segment_stdBasis3_iff hc 1 _).mp hv with ⟨t, ht0, htc, rfl⟩
    rcases hy with ⟨hy20, hy2a, hy00, hy0a, hy10, hy1a⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, stdBasis3_apply]
    norm_num
    exact ⟨hy20, hy2a, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hx20, hx2a, hx00, hx0b, hx10, hx1c⟩
    let y₀ : ℝ := min (x 0) (a - x 2)
    let y₁ : ℝ := min (x 1) (a - x 2)
    let s : ℝ := x 0 - y₀
    let t : ℝ := x 1 - y₁
    let y : EuclideanSpace ℝ (Fin 3) :=
      y₀ • stdBasis3 0 + y₁ • stdBasis3 1 + x 2 • stdBasis3 2
    have hs_le : s ≤ b := by
      dsimp only [s, y₀]; rcases le_total (x 0) (a - x 2) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
    have ht_le : t ≤ c := by
      dsimp only [t, y₁]; rcases le_total (x 1) (a - x 2) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
    have hy_mem : y ∈ a • (squarePyramid : Set (EuclideanSpace ℝ (Fin 3))) := by
      rw [mem_smul_squarePyramid_iff ha]
      have hc0 : y 0 = y₀ := by simp [y, stdBasis3_apply]
      have hc1 : y 1 = y₁ := by simp [y, stdBasis3_apply]
      have hc2 : y 2 = x 2 := by simp [y, stdBasis3_apply]
      rw [hc0, hc1, hc2]
      exact ⟨hx20, hx2a, le_min hx00 (by linarith), min_le_right _ _,
        le_min hx10 (by linarith), min_le_right _ _⟩
    refine ⟨y + s • stdBasis3 0, ⟨y, hy_mem, s • stdBasis3 0,
      (mem_smul_segment_stdBasis3_iff hb 0 _).mpr ⟨s, sub_nonneg.mpr (min_le_left _ _), hs_le, rfl⟩,
      rfl⟩, t • stdBasis3 1,
      (mem_smul_segment_stdBasis3_iff hc 1 _).mpr ⟨t, sub_nonneg.mpr (min_le_left _ _), ht_le, rfl⟩,
      ?_⟩
    ext j; fin_cases j <;> simp [y, s, t, stdBasis3_apply]

/-- Membership characterization for the `ConvexBody` Minkowski combination
`a • squarePyramid + b • unitSegmentE1 + c • unitSegmentE2` (`0 ≤ a`, `0 ≤ b`, `0 ≤ c`). -/
theorem mem_smul_squarePyramid_add_iff {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ (a • squarePyramid + b • unitSegmentE1 + c • unitSegmentE2 :
        ConvexBody (EuclideanSpace ℝ (Fin 3))) ↔
      0 ≤ x 2 ∧ x 2 ≤ a ∧ 0 ≤ x 0 ∧ x 0 ≤ a - x 2 + b ∧ 0 ≤ x 1 ∧ x 1 ≤ a - x 2 + c := by
  rw [← SetLike.mem_coe, ConvexBody.coe_add, ConvexBody.coe_add, ConvexBody.coe_smul,
    ConvexBody.coe_smul, ConvexBody.coe_smul]
  exact mem_smul_squarePyramid_add_set_iff ha hb hc x

/-- Three-dimensional Lebesgue volume of `a • squarePyramid + b • unitSegmentE1 + c • unitSegmentE2`
for `0 ≤ a`, `0 ≤ b`, `0 ≤ c`. -/
theorem volume_real_squarePyramid_comb {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).real
        ((a • squarePyramid + b • unitSegmentE1 + c • unitSegmentE2 :
          ConvexBody (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))) =
      (1 / 3 : ℝ) * a ^ 3 + (1 / 2 : ℝ) * a ^ 2 * b + (1 / 2 : ℝ) * a ^ 2 * c + a * b * c := by
  let K : ConvexBody (EuclideanSpace ℝ (Fin 3)) :=
    a • squarePyramid + b • unitSegmentE1 + c • unitSegmentE2
  let e : EuclideanSpace ℝ (Fin 3) ≃ᵐ ℝ × (ℝ × ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).trans
        (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow))
  have he : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
      ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).trans
        (MeasurePreserving.prod (MeasurePreserving.id volume) (volume_preserving_finTwoArrow ℝ)))
  have he_apply (x : EuclideanSpace ℝ (Fin 3)) : e x = (x 2, (x 0, x 1)) := rfl
  let S : Set (ℝ × (ℝ × ℝ)) :=
    {p | 0 ≤ p.1 ∧ p.1 ≤ a ∧ 0 ≤ p.2.1 ∧ p.2.1 ≤ a - p.1 + b ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ a - p.1 + c}
  have hpre : e ⁻¹' S = (K : Set (EuclideanSpace ℝ (Fin 3))) := by
    ext x; rw [Set.mem_preimage, he_apply, SetLike.mem_coe, mem_smul_squarePyramid_add_iff ha hb hc]
    rfl
  have hS_meas : MeasurableSet S := by
    have heq : S = e.symm ⁻¹' (K : Set (EuclideanSpace ℝ (Fin 3))) := by rw [← hpre]; ext p; simp
    exact heq ▸ K.isCompact.measurableSet.preimage e.symm.measurable
  have hvol_eq : volume (K : Set (EuclideanSpace ℝ (Fin 3))) = volume S := by
    rw [← hpre, he.measure_preimage hS_meas.nullMeasurableSet]
  have hslice (z : ℝ) :
      (volume : Measure (ℝ × ℝ)) (Prod.mk z ⁻¹' S) =
        (Set.Icc 0 a).indicator (fun z ↦ ENNReal.ofReal ((a - z + b) * (a - z + c))) z := by
    by_cases hz : z ∈ Set.Icc 0 a
    · rw [Set.indicator_of_mem hz]
      rcases hz with ⟨hz0, hza⟩
      have hprod_set : Prod.mk z ⁻¹' S = Set.Icc 0 (a - z + b) ×ˢ Set.Icc 0 (a - z + c) := by
        ext p
        simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc, hz0, hza,
          true_and]
        tauto
      rw [hprod_set, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
        Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, sub_zero, sub_zero,
        ← ENNReal.ofReal_mul (by linarith)]
    · rw [Set.indicator_of_notMem hz]
      have hempty : Prod.mk z ⁻¹' S = ∅ := by
        ext p
        simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun ⟨hz0, hza, _⟩ ↦ hz ⟨hz0, hza⟩
      rw [hempty, measure_empty]
  let g : ℝ → ℝ := fun z ↦ (a - z + b) * (a - z + c)
  have hg_cont : Continuous g := by fun_prop
  have hg_nn : ∀ z ∈ Set.Icc 0 a, 0 ≤ g z := fun z hz ↦
    mul_nonneg (by linarith [hz.2]) (by linarith [hz.2])
  have hS_vol : volume S = ENNReal.ofReal (∫ z in Set.Icc 0 a, g z) := by
    rw [show (volume : Measure (ℝ × (ℝ × ℝ))) = volume.prod volume from rfl,
      Measure.prod_apply hS_meas]
    simp_rw [hslice]
    rw [lintegral_indicator measurableSet_Icc,
      ofReal_integral_eq_lintegral_ofReal hg_cont.integrableOn_Icc
        ((ae_restrict_mem measurableSet_Icc).mono hg_nn)]
  rw [Measure.real, hvol_eq, hS_vol,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc hg_nn),
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha]
  let F : ℝ → ℝ :=
    fun z ↦ (a + b) * (a + c) * z - (1 / 2 : ℝ) * (2 * a + b + c) * z ^ 2 + (1 / 3 : ℝ) * z ^ 3
  have hderiv : ∀ z ∈ Set.uIcc 0 a, HasDerivAt F (g z) z := fun z _ ↦ by
    have hd1 : HasDerivAt (fun z : ℝ ↦ (a + b) * (a + c) * z) ((a + b) * (a + c) * 1) z :=
      (hasDerivAt_id z).const_mul ((a + b) * (a + c))
    have hd2 : HasDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * (2 * a + b + c) * z ^ 2)
        ((1 / 2 : ℝ) * (2 * a + b + c) * ((2 : ℕ) * z ^ (2 - 1))) z :=
      (hasDerivAt_pow 2 z).const_mul ((1 / 2 : ℝ) * (2 * a + b + c))
    have hd3 : HasDerivAt (fun z : ℝ ↦ (1 / 3 : ℝ) * z ^ 3)
        ((1 / 3 : ℝ) * ((3 : ℕ) * z ^ (3 - 1))) z :=
      (hasDerivAt_pow 3 z).const_mul (1 / 3 : ℝ)
    convert (hd1.sub hd2).add hd3 using 1
    dsimp [g]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg_cont.intervalIntegrable 0 a)]
  dsimp [F]; ring

/-- Explicit multivariate volume polynomial of `(squarePyramid, unitSegmentE1, unitSegmentE2)`. -/
theorem volumePolynomial_squarePyramid_eq :
    volumePolynomial ![squarePyramid, unitSegmentE1, unitSegmentE2] =
      (1 / 3 : ℝ) • MvPolynomial.X (0 : Fin 3) ^ 3 +
        (1 / 2 : ℝ) • (MvPolynomial.X (0 : Fin 3) ^ 2 * MvPolynomial.X 1) +
        (1 / 2 : ℝ) • (MvPolynomial.X (0 : Fin 3) ^ 2 * MvPolynomial.X 2) +
        MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 := by
  refine mvPolynomial_eq_of_forall_nonneg_eval_eq fun lam hlam ↦ ?_
  rw [eval_volumePolynomial_eq_volume (by decide) _ lam hlam]
  have hsum :
      (∑ i : Fin 3, lam i • (![squarePyramid, unitSegmentE1, unitSegmentE2] i) :
        ConvexBody (EuclideanSpace ℝ (Fin 3))) =
        lam 0 • squarePyramid + lam 1 • unitSegmentE1 + lam 2 • unitSegmentE2 := by
    rw [Fin.sum_univ_three]; rfl
  rw [hsum, volume_real_squarePyramid_comb (hlam 0) (hlam 1) (hlam 2)]
  simp only [map_add, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, map_pow,
    MvPolynomial.eval_X]
  ring

private lemma coeff_volumePolynomial_squarePyramid (d : Fin 3 →₀ ℕ) :
    (volumePolynomial ![squarePyramid, unitSegmentE1, unitSegmentE2]).coeff d =
      (if Finsupp.single (0 : Fin 3) 3 = d then (1 / 3 : ℝ) else 0) +
        (if Finsupp.single (0 : Fin 3) 2 + Finsupp.single 1 1 = d then (1 / 2 : ℝ) else 0) +
        (if Finsupp.single (0 : Fin 3) 2 + Finsupp.single 2 1 = d then (1 / 2 : ℝ) else 0) +
        (if Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1 + Finsupp.single 2 1 = d then 1
          else 0) := by
  rw [volumePolynomial_squarePyramid_eq, MvPolynomial.X_pow_eq_monomial, X_sq_mul_X_eq_monomial,
    X_sq_mul_X_eq_monomial, X_mul_X_mul_X_eq_monomial]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_smul,
    MvPolynomial.coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- `V(squarePyramid, squarePyramid, squarePyramid) = 1 / 3`. -/
@[grind =]
theorem mixedVolume3_squarePyramid_aaa :
    mixedVolume3 squarePyramid squarePyramid squarePyramid = 1 / 3 := by
  have h := (coeff_volumePolynomial_cube ![squarePyramid, unitSegmentE1, unitSegmentE2] 0).symm
  rw [Matrix.cons_val_zero] at h
  rw [h, coeff_volumePolynomial_squarePyramid]
  simp only [finsupp3_eq_iff, Finsupp.single_apply, Finsupp.add_apply]
  norm_num

/-- `V(squarePyramid, unitSegmentE1, unitSegmentE2) = 1 / 6`. -/
@[simp, grind =]
theorem mixedVolume3_squarePyramid_abc :
    mixedVolume3 squarePyramid unitSegmentE1 unitSegmentE2 = 1 / 6 := by
  have h := (coeff_volumePolynomial_xyz ![squarePyramid, unitSegmentE1, unitSegmentE2]).symm
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    coeff_volumePolynomial_squarePyramid, finsupp3_eq_iff] at h
  norm_num at h; linarith

/-- `V(squarePyramid, squarePyramid, unitSegmentE1) = 1 / 6`. -/
@[simp, grind =]
theorem mixedVolume3_squarePyramid_aab :
    mixedVolume3 squarePyramid squarePyramid unitSegmentE1 = 1 / 6 := by
  have h := (coeff_volumePolynomial_sq_mul ![squarePyramid, unitSegmentE1, unitSegmentE2]
    (i := 0) (j := 1) (by decide)).symm
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    coeff_volumePolynomial_squarePyramid, finsupp3_eq_iff] at h
  norm_num at h; linarith

/-- `V(squarePyramid, squarePyramid, unitSegmentE2) = 1 / 6`. -/
@[simp, grind =]
theorem mixedVolume3_squarePyramid_aac :
    mixedVolume3 squarePyramid squarePyramid unitSegmentE2 = 1 / 6 := by
  have h := (coeff_volumePolynomial_sq_mul ![squarePyramid, unitSegmentE1, unitSegmentE2]
    (i := 0) (j := 2) (by decide)).symm
  simp only [Matrix.cons_val_zero, Matrix.cons_val,
    coeff_volumePolynomial_squarePyramid, finsupp3_eq_iff] at h
  norm_num at h; linarith

/-- Equality attainment in the general convex Bézout-type inequality:
`squarePyramid`, `unitSegmentE1`, and `unitSegmentE2` achieve exact equality with constant `2`. -/
theorem mixedVolume3_squarePyramid_eq_two :
    mixedVolume3 squarePyramid squarePyramid squarePyramid *
        mixedVolume3 squarePyramid unitSegmentE1 unitSegmentE2 =
      2 * mixedVolume3 squarePyramid squarePyramid unitSegmentE1 *
        mixedVolume3 squarePyramid squarePyramid unitSegmentE2 := by
  rw [mixedVolume3_squarePyramid_aaa, mixedVolume3_squarePyramid_abc,
    mixedVolume3_squarePyramid_aab, mixedVolume3_squarePyramid_aac]
  norm_num

/-- Sharpness characterization of the constant `2` for general convex bodies in dimension three:
`V(A, A, A) * V(A, B, C) ≤ κ * V(A, A, B) * V(A, A, C)` holds for all convex bodies `A, B, C` in
`EuclideanSpace ℝ (Fin 3)` if and only if `2 ≤ κ`. -/
theorem general_convex_bezout_const_iff (κ : ℝ) :
    (∀ A B C : ConvexBody (EuclideanSpace ℝ (Fin 3)),
        mixedVolume3 A A A * mixedVolume3 A B C ≤
          κ * mixedVolume3 A A B * mixedVolume3 A A C) ↔
      2 ≤ κ := by
  constructor
  · intro h
    have hsp := h squarePyramid unitSegmentE1 unitSegmentE2
    rw [mixedVolume3_squarePyramid_aaa, mixedVolume3_squarePyramid_abc,
      mixedVolume3_squarePyramid_aab, mixedVolume3_squarePyramid_aac] at hsp
    linarith
  · intro hκ A B C
    nlinarith [mixedVolume3_aaa_mul_abc_le_two A B C,
      mul_nonneg (mixedVolume3_nonneg A A B) (mixedVolume3_nonneg A A C)]

/-- The `3 / 2` zonoid Bézout inequality fails on `(squarePyramid, unitSegmentE1, unitSegmentE2)`
(`1 / 18 > 1 / 24`). -/
theorem not_zonoid_bezout_squarePyramid :
    ¬ (mixedVolume3 squarePyramid squarePyramid squarePyramid *
          mixedVolume3 squarePyramid unitSegmentE1 unitSegmentE2 ≤
        (3 / 2 : ℝ) * mixedVolume3 squarePyramid squarePyramid unitSegmentE1 *
          mixedVolume3 squarePyramid squarePyramid unitSegmentE2) := by
  rw [mixedVolume3_squarePyramid_aaa, mixedVolume3_squarePyramid_abc,
    mixedVolume3_squarePyramid_aab, mixedVolume3_squarePyramid_aac]
  norm_num

/-- No triple `Z` of convex bodies in `EuclideanSpace ℝ (Fin 3)` satisfying the `3 / 2` Bézout
inequality can have the same multivariate volume polynomial as
`(squarePyramid, unitSegmentE1, unitSegmentE2)`. -/
theorem volumePolynomial_ne_squarePyramid_of_le_three_halves
    {Z : Fin 3 → ConvexBody (EuclideanSpace ℝ (Fin 3))}
    (hZ : mixedVolume3 (Z 0) (Z 0) (Z 0) * mixedVolume3 (Z 0) (Z 1) (Z 2) ≤
      (3 / 2 : ℝ) * mixedVolume3 (Z 0) (Z 0) (Z 1) * mixedVolume3 (Z 0) (Z 0) (Z 2)) :
    volumePolynomial Z ≠
      volumePolynomial ![squarePyramid, unitSegmentE1, unitSegmentE2] := by
  intro heq
  have h000 := mixedVolume3_eq_of_volumePolynomial_eq heq 0 0 0
  have h012 := mixedVolume3_eq_of_volumePolynomial_eq heq 0 1 2
  have h001 := mixedVolume3_eq_of_volumePolynomial_eq heq 0 0 1
  have h002 := mixedVolume3_eq_of_volumePolynomial_eq heq 0 0 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h000 h012 h001 h002
  rw [h000, h012, h001, h002] at hZ
  exact not_zonoid_bezout_squarePyramid hZ

end SquarePyramidWitness

end Papers.arxiv_2409_18928
