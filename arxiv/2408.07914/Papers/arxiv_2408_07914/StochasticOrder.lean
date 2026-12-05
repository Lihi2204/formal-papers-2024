module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Insha Ullah, A. H. Welsh, "On the effect of
   noise on fitting linear regression models", arXiv:2408.07914 (v1),
   https://arxiv.org/abs/2408.07914. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2408_07914.GaussianModel

import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Stochastic Order Combinators, Operator-Norm Bounds, and Gaussian Gram Concentration

This module provides the shared operator-norm resolvent bounds, Gaussian matrix Gram concentration
inequalities, and stochastic big-$O$ ($O_p$) combinators used to formalize the ridge-regression and
negative-ridging theorems in Sections 3.5 and 3.6 of Insha Ullah and A. H. Welsh, *On the effect of
noise on fitting linear regression models* (`arXiv:2408.07914v1`, `JASA-v3.tex`, lines 652–697):

1. **Operator-norm and resolvent invertibility bounds**: L2 operator-norm product and
   vector-application inequalities, plus symmetric positive-semidefinite and scalar-shift
   invertibility bounds (`isUnit_det_and_opNorm_inv_le_of_posSemidef_add_smul_add`,
   `isUnit_det_and_opNorm_inv_le_of_posSemidef_add_smul`,
   `isUnit_det_and_opNorm_inv_le_of_smul_one_add`).
2. **Gaussian Gram and response tails**: second-moment polarization bounds for centered Gaussian
   row/column Gram matrices and response inner products
   (`measureReal_opNorm_centered_rowGram_ge_le`,
   `measureReal_opNorm_centered_colGram_ge_le`, `tail_centered_rowGram_zero`,
   `tail_centered_colGram_zero`, `isBigOInProb_neg_centered_rowGram`,
   `isBigOInProb_neg_centered_colGram`, `isBigOInProb_opNorm_transpose_row`,
   `isBigOInProb_responseVec_seq1`, `isBigOInProb_xty_seq2`).
3. **`ProbabilityTheory.IsBigOInProbabilityAt` calculus**: algebraic combinators for tail
   probabilities, pushforwards along measure-preserving maps, rate congruences, sums, products, and
   high-probability domination.

## Main declarations

* `Papers.«arxiv-2408.07914».isUnit_det_and_opNorm_inv_le_of_posSemidef_add_smul_add`,
  `Papers.«arxiv-2408.07914».isUnit_det_and_opNorm_inv_le_of_posSemidef_add_smul`,
  `Papers.«arxiv-2408.07914».isUnit_det_and_opNorm_inv_le_of_smul_one_add`.
* `Papers.«arxiv-2408.07914».measureReal_opNorm_centered_rowGram_ge_le`,
  `Papers.«arxiv-2408.07914».measureReal_opNorm_centered_colGram_ge_le`,
  `Papers.«arxiv-2408.07914».measureReal_opNorm_transpose_ge_le`,
  `Papers.«arxiv-2408.07914».isBigOInProb_neg_centered_rowGram`,
  `Papers.«arxiv-2408.07914».isBigOInProb_neg_centered_colGram`,
  `Papers.«arxiv-2408.07914».isBigOInProb_opNorm_transpose_row`,
  `Papers.«arxiv-2408.07914».isBigOInProb_responseVec_seq1`,
  `Papers.«arxiv-2408.07914».isBigOInProb_xty_seq2`.
* `Papers.«arxiv-2408.07914».isBigOInProb_of_tail_sq`,
  `Papers.«arxiv-2408.07914».isBigOInProb_comp_mp`,
  `Papers.«arxiv-2408.07914».isBigOInProb_congr_rate`,
  `Papers.«arxiv-2408.07914».isBigOInProb_add`,
  `Papers.«arxiv-2408.07914».isBigOInProb_of_mul_le`,
  `Papers.«arxiv-2408.07914».isBigOInProb_of_mul₃_le`,
  `Papers.«arxiv-2408.07914».isBigOInProb_of_event_le`,
  `Papers.«arxiv-2408.07914».isBigOInProb_of_event_dom`.

## Source correspondence

* `JASA-v3.tex` (`arXiv:2408.07914v1`), Section 3.5 (lines 652–670)
  and Section 3.6 (lines 678–697).
-/

public section

noncomputable section

open Asymptotics Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2408_07914

/-! ### 1. Matrix operator-norm, continuity, and resolvent invertibility bounds -/

private abbrev clm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  M.toEuclideanLin.toContinuousLinearMap

private lemma continuous_clm {m n : ℕ} : Continuous (clm (m := m) (n := n)) :=
  LinearMap.continuous_of_finiteDimensional
    { toFun := clm
      map_add' := fun _ _ ↦ by ext u i; simp [clm, Matrix.toLpLin_apply]
      map_smul' := fun (c : ℝ) _ ↦ by ext u i; simp [clm, Matrix.toLpLin_apply] }

/-- Continuity of `M ↦ ‖M.toEuclideanLin.toContinuousLinearMap‖`. -/
theorem continuous_opNorm_toEuclideanLin {m n : ℕ} :
    Continuous (fun M : Matrix (Fin m) (Fin n) ℝ ↦ ‖M.toEuclideanLin.toContinuousLinearMap‖) :=
  continuous_norm.comp continuous_clm

/-- Measurability of matrix transposition on `Matrix (Fin m) (Fin n) ℝ`. -/
theorem measurable_matrix_transpose {m n : ℕ} :
    Measurable (Matrix.transpose : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin n) (Fin m) ℝ) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply

/-- Scalar multiplication commutes with `Matrix.toEuclideanLin.toContinuousLinearMap`. -/
theorem toContinuousLinearMap_smul {m n : ℕ} (c : ℝ) (M : Matrix (Fin m) (Fin n) ℝ) :
    (c • M).toEuclideanLin.toContinuousLinearMap = c • M.toEuclideanLin.toContinuousLinearMap := by
  ext u i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- Additivity of `M ↦ M.toEuclideanLin.toContinuousLinearMap`. -/
theorem toContinuousLinearMap_add {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    (A + B).toEuclideanLin.toContinuousLinearMap =
      A.toEuclideanLin.toContinuousLinearMap + B.toEuclideanLin.toContinuousLinearMap := by
  ext u i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- Submultiplicativity of the L2 operator norm for a triple matrix product. -/
theorem opNorm_toContinuousLinearMap_mul₃_le {m k p n : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin p) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    ‖(A * B * C).toEuclideanLin.toContinuousLinearMap‖ ≤
      ‖A.toEuclideanLin.toContinuousLinearMap‖ *
        ‖B.toEuclideanLin.toContinuousLinearMap‖ *
        ‖C.toEuclideanLin.toContinuousLinearMap‖ := by
  open scoped Matrix.Norms.L2Operator in
  exact (Matrix.l2_opNorm_mul (A * B) C).trans
    (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul A B) (norm_nonneg _))

private lemma norm_toEuclideanLin_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖A.toEuclideanLin v‖ ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖v‖ :=
  ContinuousLinearMap.le_opNorm A.toEuclideanLin.toContinuousLinearMap v

/-- Vector-application bound for a product `(A * B).toEuclideanLin v`. -/
theorem norm_mul_toEuclideanLin_le {m k n : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖(A * B).toEuclideanLin v‖ ≤
      ‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖B.toEuclideanLin v‖ := by
  have h : (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [h]; exact norm_toEuclideanLin_le A _

/-- Vector-application bound for `(A * B).toEuclideanLin v` via both operator norms. -/
theorem norm_mul_toEuclideanLin_le₃ {m k n : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖(A * B).toEuclideanLin v‖ ≤
      ‖A.toEuclideanLin.toContinuousLinearMap‖ *
        ‖B.toEuclideanLin.toContinuousLinearMap‖ * ‖v‖ :=
  ((norm_mul_toEuclideanLin_le A B v).trans
    (mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le B v)
      (norm_nonneg A.toEuclideanLin.toContinuousLinearMap))).trans_eq
    (mul_assoc _ _ _).symm

/-- L2 operator-norm bound for a scalar multiple of the identity matrix. -/
theorem opNorm_smul_one_toContinuousLinearMap_le {k : ℕ} (c : ℝ) :
    ‖(c • (1 : Matrix (Fin k) (Fin k) ℝ)).toEuclideanLin.toContinuousLinearMap‖ ≤ |c| :=
  ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg c) fun u ↦ by
    rw [toContinuousLinearMap_smul, FunLike.coe_smul, Pi.smul_apply,
      show (1 : Matrix (Fin k) (Fin k) ℝ).toEuclideanLin.toContinuousLinearMap u = u by
        ext i; simp [Matrix.toEuclideanLin],
      norm_smul, Real.norm_eq_abs]

private lemma isUnit_det_and_opNorm_inv_le_of_lower_bound {k : ℕ}
    {M : Matrix (Fin k) (Fin k) ℝ} {α : ℝ} (hα : 0 < α)
    (hM : ∀ u : EuclideanSpace ℝ (Fin k), α * ‖u‖ ≤ ‖M.toEuclideanLin u‖) :
    IsUnit M.det ∧ ‖M⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤ α⁻¹ := by
  have hinj : Function.Injective M.mulVec := fun x y hxy ↦ by
    have h0 : M.toEuclideanLin (WithLp.toLp 2 x - WithLp.toLp 2 y) = 0 := by
      ext i; simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.zero_apply]
      change (M *ᵥ (x - y)) i = 0; rw [Matrix.mulVec_sub, hxy, sub_self, Pi.zero_apply]
    have hle := hM (WithLp.toLp 2 x - WithLp.toLp 2 y); rw [h0, norm_zero] at hle
    exact congrArg WithLp.ofLp (sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm (nonpos_of_mul_nonpos_right hle hα) (norm_nonneg _))))
  have hdet := (Matrix.isUnit_iff_isUnit_det M).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)
  refine ⟨hdet, ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hα.le) fun v ↦ ?_⟩
  let u := M⁻¹.toEuclideanLin v
  have hMu : M.toEuclideanLin u = v := by
    have hmul : (M * M⁻¹).toEuclideanLin v = v := by
      rw [Matrix.mul_nonsing_inv _ hdet]; simp [Matrix.toEuclideanLin]
    simpa [u, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same] using hmul
  have hle := hM u; rw [hMu] at hle
  calc ‖u‖ = α⁻¹ * (α * ‖u‖) := by rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
    _ ≤ α⁻¹ * ‖v‖ := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hα.le)

/-- `A * Aᵀ` is positive semidefinite for any real matrix `A`. -/
theorem posSemidef_mul_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (A * Aᵀ).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose A

/-- `Aᵀ * A` is positive semidefinite for any real matrix `A`. -/
theorem posSemidef_transpose_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (Aᵀ * A).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self A

private lemma inner_posSemidef_add_smul_ge {k : ℕ} {P : Matrix (Fin k) (Fin k) ℝ}
    (hP : P.PosSemidef) (c : ℝ) (u : EuclideanSpace ℝ (Fin k)) :
    c * ‖u‖ ^ 2 ≤ ⟪u, (P + c • 1).toEuclideanLin u⟫_ℝ := by
  have hPu : 0 ≤ ⟪u, P.toEuclideanLin u⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change 0 ≤ (P *ᵥ u.ofLp) ⬝ᵥ u.ofLp
    simpa only [dotProduct_comm, star_trivial] using hP.dotProduct_mulVec_nonneg u.ofLp
  have h1u : ⟪u, (c • (1 : Matrix (Fin k) (Fin k) ℝ)).toEuclideanLin u⟫_ℝ = c * ‖u‖ ^ 2 := by
    rw [show (c • (1 : Matrix (Fin k) (Fin k) ℝ)).toEuclideanLin u = c • u by
      simp [Matrix.toEuclideanLin], real_inner_smul_right, real_inner_self_eq_norm_sq]
  simp only [map_add, LinearMap.add_apply, inner_add_right, h1u]; linarith

/-- Invertibility and resolvent operator-norm bound for a perturbed positive-semidefinite matrix
`P + c • 1 + E` whenever `P.PosSemidef`, `0 < c`, and `‖E‖ ≤ c / 2`. -/
theorem isUnit_det_and_opNorm_inv_le_of_posSemidef_add_smul_add {k : ℕ}
    {P E : Matrix (Fin k) (Fin k) ℝ} {c : ℝ} (hP : P.PosSemidef) (hc : 0 < c)
    (hE : ‖E.toEuclideanLin.toContinuousLinearMap‖ ≤ c / 2) :
    IsUnit (P + c • 1 + E).det ∧
      ‖(P + c • 1 + E)⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤ 2 / c := by
  have hres := isUnit_det_and_opNorm_inv_le_of_lower_bound (M := P + c • 1 + E) (half_pos hc)
    fun u ↦ by
      by_cases hu : ‖u‖ = 0
      · simp [hu]
      · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
        have h1 := inner_posSemidef_add_smul_ge hP c u
        have hEu : |⟪u, E.toEuclideanLin u⟫_ℝ| ≤ (c / 2) * ‖u‖ ^ 2 :=
          (abs_real_inner_le_norm _ _).trans <|
            (mul_le_mul_of_nonneg_left ((norm_toEuclideanLin_le E u).trans
              (mul_le_mul_of_nonneg_right hE (norm_nonneg u))) (norm_nonneg u)).trans_eq (by ring)
        have hcs := real_inner_le_norm u ((P + c • 1 + E).toEuclideanLin u)
        have hexp : ⟪u, (P + c • 1 + E).toEuclideanLin u⟫_ℝ =
            ⟪u, (P + c • 1).toEuclideanLin u⟫_ℝ + ⟪u, E.toEuclideanLin u⟫_ℝ := by
          simp only [map_add, LinearMap.add_apply, inner_add_right]
        nlinarith [(abs_le.mp hEu).1]
  exact ⟨hres.1, hres.2.trans_eq (by ring)⟩

/-- Invertibility and resolvent operator-norm bound for `P + c • 1` when `P.PosSemidef` and
`0 < c`. -/
theorem isUnit_det_and_opNorm_inv_le_of_posSemidef_add_smul {k : ℕ}
    {P : Matrix (Fin k) (Fin k) ℝ} {c : ℝ} (hP : P.PosSemidef) (hc : 0 < c) :
    IsUnit (P + c • 1).det ∧ ‖(P + c • 1)⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤ c⁻¹ :=
  isUnit_det_and_opNorm_inv_le_of_lower_bound (M := P + c • 1) hc fun u ↦ by
    by_cases hu : ‖u‖ = 0
    · simp [hu]
    · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
      have h1 := inner_posSemidef_add_smul_ge hP c u
      have hcs := real_inner_le_norm u ((P + c • 1).toEuclideanLin u)
      nlinarith

/-- Invertibility and resolvent operator-norm bound for a perturbed scalar matrix `c • 1 + E`
whenever `c ≠ 0` and `‖E‖ ≤ |c| / 2`. -/
theorem isUnit_det_and_opNorm_inv_le_of_smul_one_add {k : ℕ}
    {E : Matrix (Fin k) (Fin k) ℝ} {c : ℝ} (hc : c ≠ 0)
    (hE : ‖E.toEuclideanLin.toContinuousLinearMap‖ ≤ |c| / 2) :
    IsUnit (c • 1 + E).det ∧ ‖(c • 1 + E)⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤ 2 / |c| := by
  have hres := isUnit_det_and_opNorm_inv_le_of_lower_bound (M := c • 1 + E)
    (half_pos (abs_pos.mpr hc)) fun u ↦ by
      have hcu : ‖(c • (1 : Matrix (Fin k) (Fin k) ℝ)).toEuclideanLin u‖ = |c| * ‖u‖ := by
        simp [Matrix.toEuclideanLin, norm_smul]
      have hEu : ‖E.toEuclideanLin u‖ ≤ (|c| / 2) * ‖u‖ :=
        (norm_toEuclideanLin_le E u).trans (mul_le_mul_of_nonneg_right hE (norm_nonneg u))
      have htri := norm_sub_le ((c • 1 + E).toEuclideanLin u) (E.toEuclideanLin u)
      rw [show (c • 1 + E).toEuclideanLin u - E.toEuclideanLin u =
          (c • (1 : Matrix (Fin k) (Fin k) ℝ)).toEuclideanLin u by simp [map_add], hcu] at htri
      linarith
  exact ⟨hres.1, hres.2.trans_eq (by ring)⟩

/-! ### 2. Gaussian Gram and operator-norm tail bounds via polarization -/

private def centeredRowGram {p m : ℕ} (G : Matrix (Fin p) (Fin m) ℝ) :
    Matrix (Fin p) (Fin p) ℝ := G * Gᵀ - (m : ℝ) • 1

private lemma memLp_entry_mul_transpose_two (p m : ℕ) (i j : Fin p) :
    MemLp (fun G : Matrix (Fin p) (Fin m) ℝ ↦ (G * Gᵀ) i j) 2
      (TauCeti.Probability.stdGaussianMatrix p m) := by
  have hent (a : Fin p) (r : Fin m) :
      MemLp (fun G : Matrix (Fin p) (Fin m) ℝ ↦ G a r) 4
        (TauCeti.Probability.stdGaussianMatrix p m) := by
    simpa [TauCeti.Probability.stdGaussianMatrix_def] using
      TauCeti.Probability.memLp_apply_matrixNormalMeasure (0 : Matrix (Fin p) (Fin m) ℝ) 1 1 a r 4
  let : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  rw [show (fun G : Matrix (Fin p) (Fin m) ℝ ↦ (G * Gᵀ) i j) =
      fun G ↦ ∑ r : Fin m, G i r * G j r by funext G; simp [Matrix.mul_apply]]
  exact memLp_finsetSum Finset.univ fun r _ ↦ (hent i r).fun_mul (hent j r)

private lemma memLp_centered_gram_entry (p m : ℕ) (i j : Fin p) :
    MemLp (fun G : Matrix (Fin p) (Fin m) ℝ ↦ centeredRowGram G i j) 2
      (TauCeti.Probability.stdGaussianMatrix p m) :=
  (memLp_entry_mul_transpose_two p m i j).sub
    (memLp_const (((m : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ)) i j))

private lemma integral_quad_centered_gram_sq (p m : ℕ) (x : Fin p → ℝ) :
    ∫ G, (x ⬝ᵥ (centeredRowGram G *ᵥ x)) ^ 2
      ∂(TauCeti.Probability.stdGaussianMatrix p m) = 2 * (m : ℝ) * (x ⬝ᵥ x) ^ 2 := by
  let Y : Matrix (Fin p) (Fin m) ℝ → ℝ := fun G ↦ x ⬝ᵥ ((G * Gᵀ) *ᵥ x)
  have hmemY : MemLp Y 2 (TauCeti.Probability.stdGaussianMatrix p m) := by
    rw [show Y = fun G ↦ ∑ i : Fin p, ∑ j : Fin p, (x i * x j) * (G * Gᵀ) i j by
      funext G; simp only [Y, dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring]
    exact memLp_finsetSum Finset.univ fun i _ ↦ memLp_finsetSum Finset.univ fun j _ ↦
      (memLp_entry_mul_transpose_two p m i j).const_mul (x i * x j)
  have hvar := TauCeti.Probability.variance_dotProduct_mul_transpose_mulVec_stdGaussianMatrix p m x
  rw [variance_eq_integral hmemY.aemeasurable,
    TauCeti.Probability.integral_dotProduct_mul_transpose_mulVec_stdGaussianMatrix] at hvar
  refine (integral_congr_ae (ae_of_all _ fun G ↦ ?_)).trans hvar
  congr 1; simp [Y, centeredRowGram, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul]

private lemma integral_entry_centered_gram_sq_le (p m : ℕ) (i j : Fin p) :
    ∫ G : Matrix (Fin p) (Fin m) ℝ, (centeredRowGram G i j) ^ 2
      ∂(TauCeti.Probability.stdGaussianMatrix p m) ≤ 8 * (m : ℝ) := by
  let μ := TauCeti.Probability.stdGaussianMatrix p m
  have hdiag (k : Fin p) : ∫ G, (centeredRowGram G k k) ^ 2 ∂μ = 2 * (m : ℝ) := by
    simpa [Matrix.mulVec_single_one] using integral_quad_centered_gram_sq p m (Pi.single k 1)
  by_cases hij : i = j
  · subst hij; rw [hdiag i]; linarith [Nat.cast_nonneg (α := ℝ) m]
  · let x : Fin p → ℝ := Pi.single i 1 + Pi.single j 1
    have hxx : x ⬝ᵥ x = 2 := by simp [x, dotProduct_add, hij, Ne.symm hij]; norm_num
    have hxD (G : Matrix (Fin p) (Fin m) ℝ) : x ⬝ᵥ (centeredRowGram G *ᵥ x) =
        centeredRowGram G i i + centeredRowGram G j j + 2 * centeredRowGram G i j := by
      have hsymm : centeredRowGram G j i = centeredRowGram G i j := by
        simp [centeredRowGram, Matrix.mul_apply, Matrix.one_apply, eq_comm, mul_comm]
      simp [x, Matrix.mulVec_add, dotProduct_add, add_dotProduct, hsymm]; ring
    have hq := integral_quad_centered_gram_sq p m x
    rw [hxx, show 2 * (m : ℝ) * (2 : ℝ) ^ 2 = 8 * (m : ℝ) by ring] at hq; simp_rw [hxD] at hq
    have hint_k (k l : Fin p) := (memLp_centered_gram_entry p m k l).integrable_sq
    have hint_sum : Integrable (fun G ↦
        (centeredRowGram G i i + centeredRowGram G j j + 2 * centeredRowGram G i j) ^ 2) μ :=
      (((memLp_centered_gram_entry p m i i).add (memLp_centered_gram_entry p m j j)).add
        ((memLp_centered_gram_entry p m i j).const_mul 2)).integrable_sq
    have hlin := integral_mono ((hint_k i j).const_mul 4)
      (((hint_sum.const_mul 2).add ((hint_k i i).const_mul 4)).add ((hint_k j j).const_mul 4))
      fun G ↦ by
        have h1 := sq_nonneg (2 * centeredRowGram G i i + 2 * centeredRowGram G j j +
          2 * centeredRowGram G i j)
        have h2 := sq_nonneg (centeredRowGram G i i - centeredRowGram G j j)
        dsimp only [Pi.add_apply]; linarith
    have h1 := integral_add (hint_sum.const_mul 2) ((hint_k i i).const_mul 4)
    have h2 := integral_add ((hint_sum.const_mul 2).add ((hint_k i i).const_mul 4))
      ((hint_k j j).const_mul 4)
    simp only [Pi.add_apply, integral_const_mul, hdiag i, hdiag j] at h1 h2 hlin
    linarith

/-- Second-moment tail bound on the centered row-Gram operator norm
`‖G * Gᵀ - m • 1‖` under `stdGaussianMatrix p m`. -/
theorem measureReal_opNorm_centered_rowGram_ge_le (p m : ℕ) {t : ℝ} (ht : 0 < t) :
    (TauCeti.Probability.stdGaussianMatrix p m).real
        {G | t ≤ ‖(G * Gᵀ - (m : ℝ) • 1).toEuclideanLin.toContinuousLinearMap‖} ≤
      8 * (p : ℝ) ^ 2 * (m : ℝ) / t ^ 2 := by
  let μ := TauCeti.Probability.stdGaussianMatrix p m
  have hint_ij (i j : Fin p) := (memLp_centered_gram_entry p m i j).integrable_sq
  have hint_dom := integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j
  have hcont : Continuous (fun G : Matrix (Fin p) (Fin m) ℝ ↦ ‖clm (centeredRowGram G)‖ ^ 2) :=
    (continuous_opNorm_toEuclideanLin.comp ((continuous_id.matrix_mul
      continuous_id.matrix_transpose).sub continuous_const)).pow 2
  have hpt (G : Matrix (Fin p) (Fin m) ℝ) :
      ‖clm (centeredRowGram G)‖ ^ 2 ≤ ∑ i : Fin p, ∑ j : Fin p, (centeredRowGram G i j) ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _)
      (TauCeti.Probability.l2_opNorm_le_sqrt_trace_transpose_mul (centeredRowGram G)) 2
    rw [Real.sq_sqrt (TauCeti.Probability.trace_transpose_mul_nonneg (centeredRowGram G))] at h
    exact h.trans_eq (by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
      exact Finset.sum_comm)
  have hint : Integrable (fun G ↦ ‖clm (centeredRowGram G)‖ ^ 2) μ :=
    hint_dom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun G ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt G)
  have hval : ∫ G, ‖clm (centeredRowGram G)‖ ^ 2 ∂μ ≤ 8 * (p : ℝ) ^ 2 * (m : ℝ) := by
    refine (integral_mono hint hint_dom hpt).trans ?_
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
    have hrow (i : Fin p) :
        ∫ G, ∑ j : Fin p, (centeredRowGram G i j) ^ 2 ∂μ ≤ (p : ℝ) * (8 * (m : ℝ)) := by
      rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
      exact (Finset.sum_le_sum fun j _ ↦ integral_entry_centered_gram_sq_le p m i j).trans_eq
        (by simp [nsmul_eq_mul])
    exact (Finset.sum_le_sum fun i _ ↦ hrow i).trans_eq (by simp [nsmul_eq_mul]; ring)
  exact (measureReal_mono (fun _ hG ↦ pow_le_pow_left₀ ht.le hG 2)
      (measure_ne_top μ _)).trans ((le_div_iff₀' (pow_pos ht 2)).mpr
    ((mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) hint (t ^ 2)).trans
      hval))

/-- Second-moment tail bound on the centered column-Gram operator norm
`‖Wᵀ * W - m • 1‖` under `stdGaussianMatrix m p`. -/
theorem measureReal_opNorm_centered_colGram_ge_le (m p : ℕ) {t : ℝ} (ht : 0 < t) :
    (TauCeti.Probability.stdGaussianMatrix m p).real
        {W | t ≤ ‖(Wᵀ * W - (m : ℝ) • 1).toEuclideanLin.toContinuousLinearMap‖} ≤
      8 * (p : ℝ) ^ 2 * (m : ℝ) / t ^ 2 := by
  have hms : MeasurableSet
      {G : Matrix (Fin p) (Fin m) ℝ |
        t ≤ ‖(G * Gᵀ - (m : ℝ) • 1).toEuclideanLin.toContinuousLinearMap‖} :=
    measurableSet_le measurable_const (continuous_opNorm_toEuclideanLin.comp
      ((continuous_id.matrix_mul continuous_id.matrix_transpose).sub continuous_const)).measurable
  have hrew : (TauCeti.Probability.stdGaussianMatrix m p).real
      {W | t ≤ ‖(Wᵀ * W - (m : ℝ) • 1).toEuclideanLin.toContinuousLinearMap‖} =
      (TauCeti.Probability.stdGaussianMatrix p m).real
        {G | t ≤ ‖(G * Gᵀ - (m : ℝ) • 1).toEuclideanLin.toContinuousLinearMap‖} := by
    rw [← TauCeti.Probability.map_transpose_stdGaussianMatrix m p, Measure.real, Measure.real,
      Measure.map_apply measurable_matrix_transpose hms]; rfl
  rw [hrew]
  exact measureReal_opNorm_centered_rowGram_ge_le p m ht

/-- Second-moment tail bound on `‖Gᵀ‖` under `stdGaussianMatrix p m`. -/
theorem measureReal_opNorm_transpose_ge_le (p m : ℕ) {t : ℝ} (ht : 0 < t) :
    (TauCeti.Probability.stdGaussianMatrix p m).real
        {G | t ≤ ‖Gᵀ.toEuclideanLin.toContinuousLinearMap‖} ≤
      (p : ℝ) * (m : ℝ) / t ^ 2 := by
  let μ := TauCeti.Probability.stdGaussianMatrix p m
  have hint : Integrable (fun G : Matrix (Fin p) (Fin m) ℝ ↦ (G * Gᵀ).trace) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦
      (memLp_entry_mul_transpose_two p m i i).integrable one_le_two
  have hval : ∫ G, (G * Gᵀ).trace ∂μ = (p : ℝ) * (m : ℝ) := by
    rw [show (fun G : Matrix (Fin p) (Fin m) ℝ ↦ (G * Gᵀ).trace) =
      fun G ↦ ∑ i : Fin p, (G * Gᵀ) i i by funext G; rfl,
      integral_finsetSum Finset.univ fun i _ ↦
        (memLp_entry_mul_transpose_two p m i i).integrable one_le_two]
    simp [TauCeti.Probability.integral_mul_transpose_stdGaussianMatrix]
  have hsub : {G : Matrix (Fin p) (Fin m) ℝ |
      t ≤ ‖Gᵀ.toEuclideanLin.toContinuousLinearMap‖} ⊆ {G | t ^ 2 ≤ (G * Gᵀ).trace} :=
    fun G hG ↦ by
      have h2 := pow_le_pow_left₀ (norm_nonneg _)
        (TauCeti.Probability.l2_opNorm_le_sqrt_trace_transpose_mul Gᵀ) 2
      rw [Real.sq_sqrt (TauCeti.Probability.trace_transpose_mul_nonneg Gᵀ),
        Matrix.transpose_transpose] at h2
      exact (pow_le_pow_left₀ ht.le hG 2).trans h2
  have hnn : 0 ≤ᵐ[μ] fun G : Matrix (Fin p) (Fin m) ℝ ↦ (G * Gᵀ).trace :=
    ae_of_all _ fun G ↦ by simpa using TauCeti.Probability.trace_transpose_mul_nonneg Gᵀ
  exact (measureReal_mono hsub (measure_ne_top μ _)).trans ((le_div_iff₀' (pow_pos ht 2)).mpr
    ((mul_meas_ge_le_integral_of_nonneg hnn hint (t ^ 2)).trans_eq hval))

/-! ### 3. `ProbabilityTheory.IsBigOInProbabilityAt` combinators and Gaussian rate primitives -/

/-- Prove `IsBigOInProbabilityAt l P (fun k ω ↦ ‖X k ω‖) r` from a uniform inverse-square
Markov/Chebyshev tail bound. -/
theorem isBigOInProb_of_tail_sq {ι E : Type*} [SeminormedAddCommGroup E]
    {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)] (P : ∀ k, Measure (Ω k))
    [∀ k, IsFiniteMeasure (P k)] {l : Filter ι}
    {X : ∀ k, Ω k → E} {r : ι → ℝ} {M : ℝ} (hM : 0 ≤ M) (hr : ∀ᶠ k in l, 0 < r k)
    (htail : ∀ᶠ k in l, ∀ t : ℝ, 0 < t → (P k).real {ω | t ≤ ‖X k ω‖} ≤ M * (r k) ^ 2 / t ^ 2) :
    IsBigOInProbabilityAt l P (fun k ω ↦ ‖X k ω‖) r := by
  rw [isBigOInProbabilityAt_norm_iff]; intro ε hε
  let C := Real.sqrt (M / ε) + 1; have hC : 0 < C := by positivity
  refine ⟨C, hC, ?_⟩; filter_upwards [hr, htail] with k hk_r hk_tail
  have hsub : {ω | C * |r k| < ‖X k ω‖} ⊆ {ω | C * r k ≤ ‖X k ω‖} := fun _ hω ↦ by
    simp only [Set.mem_ofPred_eq, abs_of_pos hk_r] at hω ⊢; exact hω.le
  have hle : (P k).real {ω | C * |r k| < ‖X k ω‖} ≤ M / C ^ 2 :=
    (measureReal_mono hsub (measure_ne_top _ _)).trans <|
      (hk_tail (C * r k) (mul_pos hC hk_r)).trans_eq (by field_simp [hk_r.ne'])
  have hsq : M / ε < C ^ 2 := (Real.sq_sqrt (by positivity)).ge.trans_lt
    (pow_lt_pow_left₀ (by simp [C]) (Real.sqrt_nonneg _) two_ne_zero)
  exact hle.trans_lt ((div_lt_iff₀ (pow_pos hC 2)).mpr
    (((div_lt_iff₀ hε).mp hsq).trans_eq (mul_comm _ _)))

/-- Pull back `ProbabilityTheory.IsBigOInProbabilityAt` along a sequence of measure-preserving
maps. -/
theorem isBigOInProb_comp_mp {ι E : Type*} [SeminormedAddCommGroup E]
    {Ω Ω' : ι → Type*} [∀ k, MeasurableSpace (Ω k)] [∀ k, MeasurableSpace (Ω' k)]
    {P : ∀ k, Measure (Ω k)} {Q : ∀ k, Measure (Ω' k)} {l : Filter ι}
    (φ : ∀ k, Ω k → Ω' k) (Y : ∀ k, Ω' k → E) {r : ι → ℝ}
    (hmp : ∀ k, MeasurePreserving (φ k) (P k) (Q k))
    (hmeas : ∀ k, Measurable (fun x ↦ ‖Y k x‖))
    (hY : IsBigOInProbabilityAt l Q (fun k x ↦ ‖Y k x‖) r) :
    IsBigOInProbabilityAt l P (fun k ω ↦ ‖Y k (φ k ω)‖) r := by
  rw [isBigOInProbabilityAt_norm_iff] at hY ⊢; intro ε hε; rcases hY ε hε with ⟨C, hC, hCev⟩
  refine ⟨C, hC, ?_⟩; filter_upwards [hCev] with k hk
  have hms : MeasurableSet {x : Ω' k | C * |r k| < ‖Y k x‖} :=
    measurableSet_lt measurable_const (hmeas k)
  rwa [Measure.real, ← (hmp k).map_eq, Measure.map_apply (hmp k).measurable hms] at hk

/-- Transfer `ProbabilityTheory.IsBigOInProbabilityAt` to an asymptotically dominating rate
function. -/
theorem isBigOInProb_congr_rate {ι E : Type*} [SeminormedAddCommGroup E]
    {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsFiniteMeasure (P k)] {l : Filter ι} {X : ∀ k, Ω k → E} {r₁ r₂ : ι → ℝ}
    (hX : IsBigOInProbabilityAt l P (fun k ω ↦ ‖X k ω‖) r₁)
    (hr : ∃ K : ℝ, 0 < K ∧ ∀ᶠ k in l, |r₁ k| ≤ K * |r₂ k|) :
    IsBigOInProbabilityAt l P (fun k ω ↦ ‖X k ω‖) r₂ := by
  rcases hr with ⟨_, _, hKle⟩
  exact hX.mono hKle

/-- Pointwise sum preserves `ProbabilityTheory.IsBigOInProbabilityAt`. -/
theorem isBigOInProb_add {ι E : Type*} [SeminormedAddCommGroup E]
    {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsFiniteMeasure (P k)] {l : Filter ι} {X Y : ∀ k, Ω k → E} {r : ι → ℝ}
    (hX : IsBigOInProbabilityAt l P (fun k ω ↦ ‖X k ω‖) r)
    (hY : IsBigOInProbabilityAt l P (fun k ω ↦ ‖Y k ω‖) r) :
    IsBigOInProbabilityAt l P (fun k ω ↦ ‖X k ω + Y k ω‖) r :=
  (hX.add hY).of_abs_le <| Eventually.of_forall fun k ω ↦ by
    rw [abs_norm, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact norm_add_le (X k ω) (Y k ω)

/-- Multiply two `ProbabilityTheory.IsBigOInProbabilityAt` bounds via a norm-product domination
inequality. -/
theorem isBigOInProb_of_mul_le {ι E₁ E₂ E₃ : Type*}
    [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂] [SeminormedAddCommGroup E₃]
    {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsFiniteMeasure (P k)] {l : Filter ι}
    (X : ∀ k, Ω k → E₁) (Y : ∀ k, Ω k → E₂) (Z : ∀ k, Ω k → E₃) {r₁ r₂ : ι → ℝ}
    (hX : IsBigOInProbabilityAt l P (fun k ω ↦ ‖X k ω‖) r₁)
    (hY : IsBigOInProbabilityAt l P (fun k ω ↦ ‖Y k ω‖) r₂)
    (hle : ∀ᶠ k in l, ∀ ω, ‖Z k ω‖ ≤ ‖X k ω‖ * ‖Y k ω‖) :
    IsBigOInProbabilityAt l P (fun k ω ↦ ‖Z k ω‖) (fun k ↦ r₁ k * r₂ k) :=
  (hX.mul hY).of_abs_le <| hle.mono fun k hk ω ↦ by
    rw [abs_norm, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact hk ω

/-- Multiply three `ProbabilityTheory.IsBigOInProbabilityAt` bounds via a triple norm-product
domination inequality. -/
theorem isBigOInProb_of_mul₃_le {ι E₁ E₂ E₃ E₄ : Type*}
    [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
    [SeminormedAddCommGroup E₃] [SeminormedAddCommGroup E₄]
    {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsFiniteMeasure (P k)] {l : Filter ι}
    {X₁ : ∀ k, Ω k → E₁} {X₂ : ∀ k, Ω k → E₂} {X₃ : ∀ k, Ω k → E₃}
    (Z : ∀ k, Ω k → E₄) {r₁ r₂ r₃ : ι → ℝ}
    (h₁ : IsBigOInProbabilityAt l P (fun k ω ↦ ‖X₁ k ω‖) r₁)
    (h₂ : IsBigOInProbabilityAt l P (fun k ω ↦ ‖X₂ k ω‖) r₂)
    (h₃ : IsBigOInProbabilityAt l P (fun k ω ↦ ‖X₃ k ω‖) r₃)
    (hle : ∀ᶠ k in l, ∀ ω, ‖Z k ω‖ ≤ ‖X₁ k ω‖ * ‖X₂ k ω‖ * ‖X₃ k ω‖) :
    IsBigOInProbabilityAt l P (fun k ω ↦ ‖Z k ω‖) (fun k ↦ r₁ k * r₂ k * r₃ k) :=
  ((h₁.mul h₂).mul h₃).of_abs_le <| hle.mono fun k hk ω ↦ by
    rw [abs_norm, abs_of_nonneg (by positivity)]
    exact hk ω

/-- Deterministic bound on events `G k` whose complements have vanishing probability yields
`ProbabilityTheory.IsBigOInProbabilityAt`. -/
theorem isBigOInProb_of_event_le {ι E : Type*} [SeminormedAddCommGroup E]
    {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsFiniteMeasure (P k)] {l : Filter ι}
    {X : ∀ k, Ω k → E} {r : ι → ℝ} {G : ∀ k, Set (Ω k)} {B : ℝ} (hB : 0 < B)
    (htail : Tendsto (fun k ↦ (P k).real (G k)ᶜ) l (nhds 0))
    (hbdd : ∀ᶠ k in l, ∀ ω ∈ G k, ‖X k ω‖ ≤ B * |r k|) :
    IsBigOInProbabilityAt l P (fun k ω ↦ ‖X k ω‖) r := by
  rw [isBigOInProbabilityAt_norm_iff]; intro ε hε; refine ⟨B, hB, ?_⟩
  filter_upwards [(tendsto_order.mp htail).2 ε hε, hbdd] with k hk_lt hk_bdd
  have hsub : {ω | B * |r k| < ‖X k ω‖} ⊆ (G k)ᶜ := fun ω hω hmem ↦
    not_le_of_gt (Set.mem_ofPred_eq.mp hω) (hk_bdd ω hmem)
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans_lt hk_lt

/-- Domination by a `ProbabilityTheory.IsBigOInProbabilityAt` quantity on high-probability events
`G k` yields `ProbabilityTheory.IsBigOInProbabilityAt`. -/
theorem isBigOInProb_of_event_dom {ι E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
    {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsFiniteMeasure (P k)] {l : Filter ι}
    {X : ∀ k, Ω k → E₁} {Y : ∀ k, Ω k → E₂} {r : ι → ℝ} {G : ∀ k, Set (Ω k)}
    (htail : Tendsto (fun k ↦ (P k).real (G k)ᶜ) l (nhds 0))
    (hY : IsBigOInProbabilityAt l P (fun k ω ↦ ‖Y k ω‖) r)
    (hbdd : ∀ᶠ k in l, ∀ ω ∈ G k, ‖X k ω‖ ≤ ‖Y k ω‖) :
    IsBigOInProbabilityAt l P (fun k ω ↦ ‖X k ω‖) r := by
  classical
  rw [isBigOInProbabilityAt_norm_iff] at hY ⊢; intro ε hε
  rcases hY (ε / 2) (half_pos hε) with ⟨C, hC, hCev⟩
  refine ⟨C, hC, ?_⟩
  filter_upwards [(tendsto_order.mp htail).2 (ε / 2) (half_pos hε), hCev, hbdd] with k hk_lt hk_C
    hk_bdd
  have hsub : {ω | C * |r k| < ‖X k ω‖} ⊆ (G k)ᶜ ∪ {ω | C * |r k| < ‖Y k ω‖} := fun ω hω ↦
    if hmem : ω ∈ G k then Or.inr (lt_of_lt_of_le hω (hk_bdd ω hmem)) else Or.inl hmem
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans_lt <|
    (measureReal_union_le _ _).trans_lt ((add_lt_add hk_lt hk_C).trans_eq (add_halves ε))

/-- Constant-multiple domination preserves `ProbabilityTheory.IsBigOInProbabilityAt`. -/
theorem isBigOInProb_of_le_const_mul {ι E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
    {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsFiniteMeasure (P k)] {l : Filter ι}
    {X : ∀ k, Ω k → E₁} {Y : ∀ k, Ω k → E₂} {r : ι → ℝ} (c : ℝ)
    (hY : IsBigOInProbabilityAt l P (fun k ω ↦ ‖Y k ω‖) r)
    (hle : ∀ᶠ k in l, ∀ ω, ‖X k ω‖ ≤ c * ‖Y k ω‖) :
    IsBigOInProbabilityAt l P (fun k ω ↦ ‖X k ω‖) r :=
  (hY.const_mul (max 0 c)).of_abs_le <| hle.mono fun k hk ω ↦ by
    rw [abs_norm, abs_of_nonneg (mul_nonneg (le_max_left 0 c) (norm_nonneg _))]
    exact (hk ω).trans (mul_le_mul_of_nonneg_right (le_max_right 0 c) (norm_nonneg _))

/-- Transfer vanishing complement-event probabilities along measure-preserving maps. -/
theorem tail_comp_mp_to_zero {ι : Type*} {Ω Ω' : ι → Type*}
    [∀ k, MeasurableSpace (Ω k)] [∀ k, MeasurableSpace (Ω' k)]
    {P : ∀ k, Measure (Ω k)} {Q : ∀ k, Measure (Ω' k)} {l : Filter ι}
    (φ : ∀ k, Ω k → Ω' k) (S : ∀ k, Set (Ω' k))
    (hmp : ∀ k, MeasurePreserving (φ k) (P k) (Q k)) (hms : ∀ k, MeasurableSet (S k)ᶜ)
    (ht : Tendsto (fun k ↦ (Q k).real (S k)ᶜ) l (nhds 0)) :
    Tendsto (fun k ↦ (P k).real (φ k ⁻¹' S k)ᶜ) l (nhds 0) :=
  ht.congr fun k ↦ by
    rw [Measure.real, Measure.real, ← (hmp k).map_eq,
      Measure.map_apply (hmp k).measurable (hms k)]; rfl

/-- Measurability of `Z ↦ ‖(Z * Zᵀ - c • 1).toEuclideanLin.toContinuousLinearMap‖`. -/
theorem measurable_rowGram_norm {p m : ℕ} (c : ℝ) :
    Measurable (fun Z : Matrix (Fin p) (Fin m) ℝ ↦
      ‖(Z * Zᵀ - c • 1).toEuclideanLin.toContinuousLinearMap‖) :=
  (continuous_opNorm_toEuclideanLin.comp ((continuous_id.matrix_mul
    continuous_id.matrix_transpose).sub continuous_const)).measurable

/-- Measurability of `W ↦ ‖(Wᵀ * W - c • 1).toEuclideanLin.toContinuousLinearMap‖`. -/
theorem measurable_colGram_norm {m p : ℕ} (c : ℝ) :
    Measurable (fun W : Matrix (Fin m) (Fin p) ℝ ↦
      ‖(Wᵀ * W - c • 1).toEuclideanLin.toContinuousLinearMap‖) :=
  (continuous_opNorm_toEuclideanLin.comp ((continuous_id.matrix_transpose.matrix_mul
    continuous_id).sub continuous_const)).measurable

/-- Vanishing failure probability of `‖Z * Zᵀ - (m k) • 1‖ ≤ thr k` when
`(m k) / (thr k)^2 → 0`. -/
theorem tail_centered_rowGram_zero (p : ℕ) (m : ℕ → ℕ) {thr : ℕ → ℝ}
    (hthr : ∀ᶠ k in atTop, 0 < thr k)
    (hlim : Tendsto (fun k ↦ (m k : ℝ) / (thr k) ^ 2) atTop (nhds 0)) :
    Tendsto (fun k ↦ (TauCeti.Probability.stdGaussianMatrix p (m k)).real
      {Z | ‖(Z * Zᵀ - (m k : ℝ) • 1).toEuclideanLin.toContinuousLinearMap‖ ≤ thr k}ᶜ)
      atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hlim.const_mul (8 * (p : ℝ) ^ 2))
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hthr] with k hk
  refine (measureReal_mono (fun Z hZ ↦ by
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hZ
    simpa [Set.mem_ofPred_eq] using hZ.le) (measure_ne_top _ _)).trans
    ((measureReal_opNorm_centered_rowGram_ge_le p (m k) hk).trans_eq (by ring))

/-- Vanishing failure probability of `‖Wᵀ * W - (m k) • 1‖ ≤ thr k` when
`(m k) / (thr k)^2 → 0`. -/
theorem tail_centered_colGram_zero (p : ℕ) (m : ℕ → ℕ) {thr : ℕ → ℝ}
    (hthr : ∀ᶠ k in atTop, 0 < thr k)
    (hlim : Tendsto (fun k ↦ (m k : ℝ) / (thr k) ^ 2) atTop (nhds 0)) :
    Tendsto (fun k ↦ (TauCeti.Probability.stdGaussianMatrix (m k) p).real
      {W | ‖(Wᵀ * W - (m k : ℝ) • 1).toEuclideanLin.toContinuousLinearMap‖ ≤ thr k}ᶜ)
      atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hlim.const_mul (8 * (p : ℝ) ^ 2))
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hthr] with k hk
  refine (measureReal_mono (fun W hW ↦ by
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hW
    simpa [Set.mem_ofPred_eq] using hW.le) (measure_ne_top _ _)).trans
    ((measureReal_opNorm_centered_colGram_ge_le (m k) p hk).trans_eq (by ring))

/-- Centered Gaussian row-Gram operator norm satisfies
`‖(m k : ℝ) • 1 - φ k ω * (φ k ω)ᵀ‖ = O_p(r k)` whenever `m k ≤ (r k)^2`. -/
theorem isBigOInProb_neg_centered_rowGram {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} (p : ℕ) (m : ℕ → ℕ)
    (φ : ∀ k, Ω k → Matrix (Fin p) (Fin (m k)) ℝ)
    (hmp : ∀ k, MeasurePreserving (φ k) (P k) (TauCeti.Probability.stdGaussianMatrix p (m k)))
    {r : ℕ → ℝ} (hr : ∀ᶠ k in atTop, 0 < r k) (hm : ∀ᶠ k in atTop, (m k : ℝ) ≤ (r k) ^ 2) :
    IsBigOInProbabilityAt atTop P
      (fun k ω ↦ ‖((m k : ℝ) • 1 - φ k ω * (φ k ω)ᵀ).toEuclideanLin.toContinuousLinearMap‖) r := by
  refine isBigOInProb_comp_mp φ (fun k (Z : Matrix (Fin p) (Fin (m k)) ℝ) ↦
      ((m k : ℝ) • 1 - Z * Zᵀ).toEuclideanLin.toContinuousLinearMap) hmp
    (fun _ ↦ (continuous_opNorm_toEuclideanLin.comp (continuous_const.sub
      (continuous_id.matrix_mul continuous_id.matrix_transpose))).measurable) ?_
  refine isBigOInProb_of_tail_sq _ (M := 8 * (p : ℝ) ^ 2) (by positivity) hr ?_
  filter_upwards [hm] with k hkm t ht
  have hsub : {Z : Matrix (Fin p) (Fin (m k)) ℝ |
      t ≤ ‖((m k : ℝ) • 1 - Z * Zᵀ).toEuclideanLin.toContinuousLinearMap‖} ⊆
      {Z | t ≤ ‖(Z * Zᵀ - (m k : ℝ) • 1).toEuclideanLin.toContinuousLinearMap‖} :=
    fun Z hZ ↦ by
      have hneg : (-(Z * Zᵀ - (m k : ℝ) • 1)).toEuclideanLin.toContinuousLinearMap =
          -(Z * Zᵀ - (m k : ℝ) • 1).toEuclideanLin.toContinuousLinearMap := by
        ext u i; simp [Matrix.toLpLin_apply]
      rw [Set.mem_ofPred_eq,
        show (m k : ℝ) • 1 - Z * Zᵀ = -(Z * Zᵀ - (m k : ℝ) • 1) by abel,
        hneg, norm_neg] at hZ
      exact hZ
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_opNorm_centered_rowGram_ge_le p (m k) ht).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hkm (by positivity)) (by positivity)))

/-- Centered Gaussian column-Gram operator norm satisfies
`‖(m k : ℝ) • 1 - (φ k ω)ᵀ * φ k ω‖ = O_p(r k)` whenever `m k ≤ (r k)^2`. -/
theorem isBigOInProb_neg_centered_colGram {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} (p : ℕ) (m : ℕ → ℕ)
    (φ : ∀ k, Ω k → Matrix (Fin (m k)) (Fin p) ℝ)
    (hmp : ∀ k, MeasurePreserving (φ k) (P k) (TauCeti.Probability.stdGaussianMatrix (m k) p))
    {r : ℕ → ℝ} (hr : ∀ᶠ k in atTop, 0 < r k) (hm : ∀ᶠ k in atTop, (m k : ℝ) ≤ (r k) ^ 2) :
    IsBigOInProbabilityAt atTop P
      (fun k ω ↦ ‖((m k : ℝ) • 1 - (φ k ω)ᵀ * φ k ω).toEuclideanLin.toContinuousLinearMap‖) r := by
  have hmpT (k : ℕ) : MeasurePreserving (fun ω ↦ (φ k ω)ᵀ) (P k)
      (TauCeti.Probability.stdGaussianMatrix p (m k)) :=
    (⟨measurable_matrix_transpose,
      TauCeti.Probability.map_transpose_stdGaussianMatrix (m k) p⟩ :
        MeasurePreserving Matrix.transpose (TauCeti.Probability.stdGaussianMatrix (m k) p)
          (TauCeti.Probability.stdGaussianMatrix p (m k))).comp (hmp k)
  simpa only [Matrix.transpose_transpose] using
    isBigOInProb_neg_centered_rowGram p m (fun k ω ↦ (φ k ω)ᵀ) hmpT hr hm

/-- Transpose operator norm `‖(φ k ω)ᵀ‖` satisfies `O_p(r k)` whenever `m k ≤ (r k)^2`. -/
theorem isBigOInProb_opNorm_transpose_row {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} (p : ℕ) (m : ℕ → ℕ)
    (φ : ∀ k, Ω k → Matrix (Fin p) (Fin (m k)) ℝ)
    (hmp : ∀ k, MeasurePreserving (φ k) (P k) (TauCeti.Probability.stdGaussianMatrix p (m k)))
    {r : ℕ → ℝ} (hr : ∀ᶠ k in atTop, 0 < r k) (hm : ∀ᶠ k in atTop, (m k : ℝ) ≤ (r k) ^ 2) :
    IsBigOInProbabilityAt atTop P
      (fun k ω ↦ ‖(φ k ω)ᵀ.toEuclideanLin.toContinuousLinearMap‖) r := by
  have h : IsBigOInProbabilityAt atTop P
      (fun k ω ↦ ‖‖(φ k ω)ᵀ.toEuclideanLin.toContinuousLinearMap‖‖) r := by
    refine isBigOInProb_comp_mp φ
      (fun k (G : Matrix (Fin p) (Fin (m k)) ℝ) ↦
        ‖Gᵀ.toEuclideanLin.toContinuousLinearMap‖) hmp
      (fun _ ↦ ((continuous_opNorm_toEuclideanLin.comp
        continuous_id.matrix_transpose).norm).measurable) ?_
    refine isBigOInProb_of_tail_sq (fun k ↦ TauCeti.Probability.stdGaussianMatrix p (m k))
      (M := (p : ℝ)) (Nat.cast_nonneg p) hr ?_
    filter_upwards [hm] with k hkm t ht
    exact (measureReal_mono (fun _ hG ↦ by simpa [norm_norm] using hG)
      (measure_ne_top _ _)).trans ((measureReal_opNorm_transpose_ge_le p (m k) ht).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hkm (Nat.cast_nonneg p))
          (by positivity)))
  simpa only [norm_norm] using h

/-- Under Sequence I, `responseVec ω.1 (β₀ d) ω.2.2 = O_p(1)` whenever `‖β₀ d‖` is eventually
bounded. -/
theorem isBigOInProb_responseVec_seq1 {n₀ : ℕ} (σ : ℝ) (d₀ : ℕ → ℕ)
    (β₀ : ∀ d, EuclideanSpace ℝ (Fin (d₀ d))) (hβ : ∃ B : ℝ, ∀ᶠ d in atTop, ‖β₀ d‖ ≤ B) :
    IsBigOInProbabilityAt atTop (fun d ↦ trainMeasureSeq1 n₀ (d₀ d) d σ)
      (fun d ω ↦ ‖responseVec ω.1 (β₀ d) ω.2.2‖) (fun _ ↦ (1 : ℝ)) := by
  rcases hβ with ⟨B, hBev⟩
  have hX : IsBigOInProbabilityAt atTop (fun d ↦ trainMeasureSeq1 n₀ (d₀ d) d σ)
      (fun d ω ↦ ‖ω.1.toEuclideanLin (β₀ d)‖) (fun _ ↦ (1 : ℝ)) := by
    refine isBigOInProb_comp_mp
      (fun d (ω : Matrix (Fin n₀) (Fin (d₀ d)) ℝ × Matrix (Fin n₀) (Fin (d - d₀ d)) ℝ ×
        EuclideanSpace ℝ (Fin n₀)) ↦ ω.1)
      (fun d (X : Matrix (Fin n₀) (Fin (d₀ d)) ℝ) ↦ X.toEuclideanLin (β₀ d))
      (fun d ↦ by rw [trainMeasureSeq1_def]; exact measurePreserving_fst)
      (fun _ ↦ (continuous_norm.comp (continuous_clm.clm_apply continuous_const)).measurable) ?_
    refine isBigOInProb_of_tail_sq _ (M := (max 0 B) ^ 2 * (n₀ : ℝ)) (by positivity)
      (Eventually.of_forall fun _ ↦ one_pos) ?_
    filter_upwards [hBev] with d hdB t ht
    have hm_lin : Measurable (fun X : Matrix (Fin n₀) (Fin (d₀ d)) ℝ ↦ X.toEuclideanLin (β₀ d)) :=
      (continuous_clm.clm_apply continuous_const).measurable
    let S : Set (EuclideanSpace ℝ (Fin n₀)) :=
      {v | t ^ 2 ≤ ‖(1 : Matrix (Fin n₀) (Fin n₀) ℝ).toEuclideanLin v‖ ^ 2}
    have hms : MeasurableSet S := measurableSet_le measurable_const <| by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_coe, id_eq]; fun_prop
    have hsub : {X : Matrix (Fin n₀) (Fin (d₀ d)) ℝ | t ≤ ‖X.toEuclideanLin (β₀ d)‖} ⊆
        (fun X ↦ X.toEuclideanLin (β₀ d)) ⁻¹' S := fun X hX ↦ by
      simpa [S, Matrix.toEuclideanLin] using pow_le_pow_left₀ ht.le hX 2
    have hprob : (TauCeti.Probability.stdGaussianMatrix n₀ (d₀ d)).real
        ((fun X ↦ X.toEuclideanLin (β₀ d)) ⁻¹' S) = (noiseVecMeasure n₀ ‖β₀ d‖).real S := by
      rw [← map_toEuclideanLin_stdGaussianMatrix n₀ (d₀ d) (β₀ d), Measure.real, Measure.real,
        Measure.map_apply hm_lin hms]
    have hmk := (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
      (integrable_norm_toEuclideanLin_sq_noiseVecMeasure ‖β₀ d‖ (1 : Matrix (Fin n₀) (Fin n₀) ℝ))
      (t ^ 2)).trans_eq (by
        simpa using integral_norm_toEuclideanLin_sq_noiseVecMeasure ‖β₀ d‖
          (1 : Matrix (Fin n₀) (Fin n₀) ℝ))
    have hBsq : ‖β₀ d‖ ^ 2 ≤ (max 0 B) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hdB.trans (le_max_right 0 B)) 2
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_; rw [hprob, one_pow, mul_one]
    exact ((le_div_iff₀' (pow_pos ht 2)).mpr hmk).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hBsq (Nat.cast_nonneg n₀))
        (by positivity))
  have hE : IsBigOInProbabilityAt atTop (fun d ↦ trainMeasureSeq1 n₀ (d₀ d) d σ)
      (fun _ ω ↦ ‖ω.2.2‖) (fun _ ↦ (1 : ℝ)) := by
    refine isBigOInProb_comp_mp
      (fun d (ω : Matrix (Fin n₀) (Fin (d₀ d)) ℝ × Matrix (Fin n₀) (Fin (d - d₀ d)) ℝ ×
        EuclideanSpace ℝ (Fin n₀)) ↦ ω.2.2)
      (fun _ (e : EuclideanSpace ℝ (Fin n₀)) ↦ e)
      (fun d ↦ by rw [trainMeasureSeq1_def]; exact measurePreserving_snd.comp measurePreserving_snd)
      (fun _ ↦ continuous_norm.measurable) ?_
    refine isBigOInProb_of_tail_sq _ (M := σ ^ 2 * (n₀ : ℝ)) (by positivity)
      (Eventually.of_forall fun _ ↦ one_pos) (Eventually.of_forall fun _ t ht ↦ ?_)
    have hsub : {e : EuclideanSpace ℝ (Fin n₀) | t ≤ ‖e‖} ⊆
        {e | t ^ 2 ≤ ‖(1 : Matrix (Fin n₀) (Fin n₀) ℝ).toEuclideanLin e‖ ^ 2} := fun e he ↦ by
      simpa [Matrix.toEuclideanLin] using pow_le_pow_left₀ ht.le he 2
    have hmk := (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
      (integrable_norm_toEuclideanLin_sq_noiseVecMeasure σ (1 : Matrix (Fin n₀) (Fin n₀) ℝ))
      (t ^ 2)).trans_eq (by
        simpa using integral_norm_toEuclideanLin_sq_noiseVecMeasure σ
          (1 : Matrix (Fin n₀) (Fin n₀) ℝ))
    rw [one_pow, mul_one]
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans ((le_div_iff₀' (pow_pos ht 2)).mpr hmk)
  simpa only [responseVec_def] using isBigOInProb_add hX hE

private lemma measureReal_xt_e_ge_le (n₀ d₀ : ℕ) (σ : ℝ) {t : ℝ} (ht : 0 < t) :
    ((TauCeti.Probability.stdGaussianMatrix n₀ d₀).prod (noiseVecMeasure n₀ σ)).real
      {p | t ≤ ‖p.1ᵀ.toEuclideanLin p.2‖} ≤ σ ^ 2 * (n₀ : ℝ) * (d₀ : ℝ) / t ^ 2 := by
  let μX := TauCeti.Probability.stdGaussianMatrix n₀ d₀; let μE := noiseVecMeasure n₀ σ
  have hfn : Measurable (fun p : Matrix (Fin n₀) (Fin d₀) ℝ × EuclideanSpace ℝ (Fin n₀) ↦
      ENNReal.ofReal (‖p.1ᵀ.toEuclideanLin p.2‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp (((continuous_clm.comp
      continuous_fst.matrix_transpose).clm_apply continuous_snd).norm.pow 2).measurable
  have hlint : ∫⁻ p, ENNReal.ofReal (‖p.1ᵀ.toEuclideanLin p.2‖ ^ 2) ∂(μX.prod μE) =
      ENNReal.ofReal (σ ^ 2 * (n₀ : ℝ) * (d₀ : ℝ)) := by
    rw [lintegral_prod _ hfn.aemeasurable]
    have hin (X : Matrix (Fin n₀) (Fin d₀) ℝ) :
        ∫⁻ e, ENNReal.ofReal (‖Xᵀ.toEuclideanLin e‖ ^ 2) ∂μE =
          ENNReal.ofReal (σ ^ 2 * (X * Xᵀ).trace) := by
      rw [← ofReal_integral_eq_lintegral_ofReal
        (integrable_norm_toEuclideanLin_sq_noiseVecMeasure σ Xᵀ) (ae_of_all _ fun _ ↦ sq_nonneg _),
        integral_norm_toEuclideanLin_sq_noiseVecMeasure, Matrix.transpose_transpose]
    simp_rw [hin]
    have hint_tr : Integrable (fun X : Matrix (Fin n₀) (Fin d₀) ℝ ↦ σ ^ 2 * (X * Xᵀ).trace) μX :=
      (integrable_finsetSum Finset.univ fun i _ ↦
        (memLp_entry_mul_transpose_two n₀ d₀ i i).integrable one_le_two).const_mul (σ ^ 2)
    have hnn (X : Matrix (Fin n₀) (Fin d₀) ℝ) : 0 ≤ σ ^ 2 * (X * Xᵀ).trace :=
      mul_nonneg (sq_nonneg σ) (by simpa using TauCeti.Probability.trace_transpose_mul_nonneg Xᵀ)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_tr (ae_of_all _ hnn), integral_const_mul,
      show (fun X : Matrix (Fin n₀) (Fin d₀) ℝ ↦ (X * Xᵀ).trace) =
        fun X ↦ ∑ i : Fin n₀, (X * Xᵀ) i i by funext X; rfl,
      integral_finsetSum Finset.univ fun i _ ↦
        (memLp_entry_mul_transpose_two n₀ d₀ i i).integrable one_le_two]
    simp [TauCeti.Probability.integral_mul_transpose_stdGaussianMatrix, mul_assoc]
  have hsub : {p : Matrix (Fin n₀) (Fin d₀) ℝ × EuclideanSpace ℝ (Fin n₀) |
      t ≤ ‖p.1ᵀ.toEuclideanLin p.2‖} ⊆
      {p | ENNReal.ofReal (t ^ 2) ≤ ENNReal.ofReal (‖p.1ᵀ.toEuclideanLin p.2‖ ^ 2)} :=
    fun _ hp ↦ ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ht.le hp 2)
  have hmk := (mul_meas_ge_le_lintegral hfn (ENNReal.ofReal (t ^ 2))).trans_eq hlint
  have hdiv : (μX.prod μE)
      {p | ENNReal.ofReal (t ^ 2) ≤ ENNReal.ofReal (‖p.1ᵀ.toEuclideanLin p.2‖ ^ 2)} ≤
      ENNReal.ofReal (σ ^ 2 * (n₀ : ℝ) * (d₀ : ℝ) / t ^ 2) := by
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos (pow_pos ht 2), ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos ht 2)))
        (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hmk
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hdiv).trans_eq
      (ENNReal.toReal_ofReal (by positivity)))

/-- Under Sequence II, `Xᵀ y = O_p(r n)` whenever `n₀ n ≤ (r n)^2` and `n₀ n ≤ r n`. -/
theorem isBigOInProb_xty_seq2 {d₀ : ℕ} (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ)
    {n₀ : ℕ → ℕ} {r : ℕ → ℝ} (hr : ∀ᶠ n in atTop, 0 < r n)
    (hn₀_le : ∀ᶠ n in atTop, (n₀ n : ℝ) ≤ (r n) ^ 2 ∧ (n₀ n : ℝ) ≤ r n) :
    IsBigOInProbabilityAt atTop (fun n ↦ trainMeasureSeq2 (n₀ n) d₀ n σ)
      (fun _ ω ↦ ‖ω.1ᵀ.toEuclideanLin (responseVec ω.1 β₀ ω.2.2)‖) r := by
  have h1 : IsBigOInProbabilityAt atTop (fun n ↦ trainMeasureSeq2 (n₀ n) d₀ n σ)
      (fun n ω ↦ ‖(ω.1ᵀ * ω.1 - (n₀ n : ℝ) • 1).toEuclideanLin β₀‖) r := by
    refine isBigOInProb_comp_mp (P := fun n ↦ trainMeasureSeq2 (n₀ n) d₀ n σ)
      (Q := fun n ↦ TauCeti.Probability.stdGaussianMatrix (n₀ n) d₀) (fun _ ω ↦ ω.1)
      (fun n (X : Matrix (Fin (n₀ n)) (Fin d₀) ℝ) ↦ (Xᵀ * X - (n₀ n : ℝ) • 1).toEuclideanLin β₀)
      (fun n ↦ by rw [trainMeasureSeq2_def]; exact measurePreserving_fst)
      (fun _ ↦ (continuous_norm.comp ((continuous_clm.comp
        ((continuous_id.matrix_transpose.matrix_mul continuous_id).sub continuous_const)).clm_apply
        continuous_const)).measurable) ?_
    refine isBigOInProb_of_tail_sq _ (M := 8 * (d₀ : ℝ) ^ 2 * (‖β₀‖ + 1) ^ 2) (by positivity) hr ?_
    filter_upwards [hn₀_le] with n hn t ht
    have hsub : {X : Matrix (Fin (n₀ n)) (Fin d₀) ℝ |
        t ≤ ‖(Xᵀ * X - (n₀ n : ℝ) • 1).toEuclideanLin β₀‖} ⊆
        {X | t / (‖β₀‖ + 1) ≤ ‖clm (Xᵀ * X - (n₀ n : ℝ) • 1)‖} := fun X hX ↦ by
      rw [Set.mem_ofPred_eq] at hX ⊢; rw [div_le_iff₀ (by positivity)]
      exact hX.trans ((norm_toEuclideanLin_le _ _).trans
        (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)))
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans <|
      (measureReal_opNorm_centered_colGram_ge_le (n₀ n) d₀ (div_pos ht (by positivity))).trans ?_
    have hb : ‖β₀‖ + 1 ≠ 0 := by positivity
    rw [show 8 * (d₀ : ℝ) ^ 2 * (n₀ n : ℝ) / (t / (‖β₀‖ + 1)) ^ 2 =
      8 * (d₀ : ℝ) ^ 2 * (n₀ n : ℝ) * (‖β₀‖ + 1) ^ 2 / t ^ 2 by field_simp [hb]]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hh : 0 ≤ 8 * (d₀ : ℝ) ^ 2 * (‖β₀‖ + 1) ^ 2 := by positivity
    nlinarith [hn.1]
  have h2 : IsBigOInProbabilityAt atTop (fun n ↦ trainMeasureSeq2 (n₀ n) d₀ n σ)
      (fun n _ ↦ ‖(n₀ n : ℝ) • β₀‖) r := by
    refine isBigOInProb_of_event_le (G := fun _ ↦ Set.univ) (B := ‖β₀‖ + 1) (by positivity)
      (by simp) ?_
    filter_upwards [hr, hn₀_le] with n hn_r hn _ _
    rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _), abs_of_pos hn_r]
    nlinarith [hn.2, norm_nonneg β₀]
  have h3 : IsBigOInProbabilityAt atTop (fun n ↦ trainMeasureSeq2 (n₀ n) d₀ n σ)
      (fun _ ω ↦ ‖ω.1ᵀ.toEuclideanLin ω.2.2‖) r := by
    have hxe : IsBigOInProbabilityAt atTop
        (fun n ↦ (TauCeti.Probability.stdGaussianMatrix (n₀ n) d₀).prod
          (noiseVecMeasure (n₀ n) σ))
        (fun _ (p : Matrix _ _ ℝ × EuclideanSpace ℝ _) ↦ ‖p.1ᵀ.toEuclideanLin p.2‖) r := by
      refine isBigOInProb_of_tail_sq _ (M := σ ^ 2 * (d₀ : ℝ)) (by positivity) hr ?_
      filter_upwards [hn₀_le] with n hn t ht
      exact (measureReal_xt_e_ge_le (n₀ n) d₀ σ ht).trans (div_le_div_of_nonneg_right
        (calc σ ^ 2 * (n₀ n : ℝ) * (d₀ : ℝ) ≤ σ ^ 2 * (r n) ^ 2 * (d₀ : ℝ) := by gcongr; exact hn.1
          _ = σ ^ 2 * (d₀ : ℝ) * (r n) ^ 2 := by ring) (by positivity))
    exact isBigOInProb_comp_mp (P := fun n ↦ trainMeasureSeq2 (n₀ n) d₀ n σ)
      (fun n (ω : Matrix (Fin (n₀ n)) (Fin d₀) ℝ × Matrix (Fin (n - n₀ n)) (Fin d₀) ℝ ×
        EuclideanSpace ℝ (Fin (n₀ n))) ↦ (ω.1, ω.2.2))
      (fun _ (p : Matrix (Fin _) (Fin d₀) ℝ × EuclideanSpace ℝ (Fin _)) ↦ p.1ᵀ.toEuclideanLin p.2)
      (fun n ↦ by
        rw [trainMeasureSeq2_def]
        exact (MeasurePreserving.id _).prod measurePreserving_snd)
      (fun _ ↦ (((continuous_clm.comp continuous_fst.matrix_transpose).clm_apply
        continuous_snd).norm).measurable) hxe
  refine isBigOInProb_of_event_dom (G := fun _ ↦ Set.univ) (by simp)
    (isBigOInProb_add (isBigOInProb_add h1 h2) h3) (Eventually.of_forall fun n ω _ ↦ ?_)
  have heq : ω.1ᵀ.toEuclideanLin (responseVec ω.1 β₀ ω.2.2) =
      ((ω.1ᵀ * ω.1 - (n₀ n : ℝ) • 1).toEuclideanLin β₀ + (n₀ n : ℝ) • β₀) +
        ω.1ᵀ.toEuclideanLin ω.2.2 := by
    rw [responseVec_def, map_add]; congr 1
    have hmul : ω.1ᵀ.toEuclideanLin (ω.1.toEuclideanLin β₀) = (ω.1ᵀ * ω.1).toEuclideanLin β₀ := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [hmul, show ω.1ᵀ * ω.1 = (ω.1ᵀ * ω.1 - (n₀ n : ℝ) • 1) + (n₀ n : ℝ) • 1 by abel]
    simp [Matrix.toEuclideanLin]
  rw [heq]

/-- Combine a two-factor real-power rate into a single exponent in
`ProbabilityTheory.IsBigOInProbabilityAt`. -/
theorem congr_rate_rpow₂ {ι E : Type*} [SeminormedAddCommGroup E]
    {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsFiniteMeasure (P k)] {l : Filter ι} {X : ∀ k, Ω k → E} {f : ι → ℝ}
    (hf : ∀ᶠ k in l, 0 < f k) {a b c : ℝ} (hab : a + b = c)
    (hX : IsBigOInProbabilityAt l P (fun k ω ↦ ‖X k ω‖) (fun k ↦ (f k) ^ a * (f k) ^ b)) :
    IsBigOInProbabilityAt l P (fun k ω ↦ ‖X k ω‖) (fun k ↦ (f k) ^ c) :=
  isBigOInProb_congr_rate hX ⟨1, one_pos, by
    filter_upwards [hf] with k hk
    rw [one_mul, abs_of_pos (by positivity), abs_of_pos (Real.rpow_pos_of_pos hk _),
      ← Real.rpow_add hk, hab]⟩

/-- Combine a three-factor real-power rate into a single exponent in
`ProbabilityTheory.IsBigOInProbabilityAt`. -/
theorem congr_rate_rpow₃ {ι E : Type*} [SeminormedAddCommGroup E]
    {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsFiniteMeasure (P k)] {l : Filter ι} {X : ∀ k, Ω k → E} {f : ι → ℝ}
    (hf : ∀ᶠ k in l, 0 < f k) {a b c d : ℝ} (habc : a + b + c = d)
    (hX : IsBigOInProbabilityAt l P (fun k ω ↦ ‖X k ω‖)
      (fun k ↦ (f k) ^ a * (f k) ^ b * (f k) ^ c)) :
    IsBigOInProbabilityAt l P (fun k ω ↦ ‖X k ω‖) (fun k ↦ (f k) ^ d) :=
  isBigOInProb_congr_rate hX ⟨1, one_pos, by
    filter_upwards [hf] with k hk
    rw [one_mul, abs_of_pos (by positivity), abs_of_pos (Real.rpow_pos_of_pos hk _),
      ← Real.rpow_add hk, ← Real.rpow_add hk, habc]⟩

/-- Convert a linear lower bound `c * d ≤ m` into an inverse bound `k / m ≤ (k / c) * d⁻¹`. -/
theorem inv_rate_bound_of_ge {c d m : ℝ} (hc : 0 < c) (hd : 0 < d) (hm : 0 < m)
    (hle : c * d ≤ m) (k : ℝ) (hk : 0 ≤ k) : k / m ≤ (k / c) * d⁻¹ := by
  rw [div_le_iff₀ hm]
  calc k = ((k / c) * d⁻¹) * (c * d) := by field_simp [hc.ne', hd.ne']
    _ ≤ ((k / c) * d⁻¹) * m := mul_le_mul_of_nonneg_left hle
        (mul_nonneg (div_nonneg hk hc.le) (inv_nonneg.mpr hd.le))

/-- Eventual linear growth and margin bounds when `d₀ d / d → δ < 1`. -/
theorem eventually_ratio_bounds {d₀ : ℕ → ℕ} {δ : ℝ} (hδ1 : δ < 1)
    (hd₀ : Tendsto (fun d : ℕ ↦ (d₀ d : ℝ) / (d : ℝ)) atTop (nhds δ)) (n₀ : ℕ) :
    let c := (1 - δ) / 2
    0 < c ∧
      (∀ᶠ d in atTop, max (d₀ d) n₀ < d ∧ c * (d : ℝ) ≤ ((d - d₀ d : ℕ) : ℝ) ∧ 1 ≤ d) ∧
      Tendsto (fun d : ℕ ↦ ((d - d₀ d : ℕ) : ℝ)) atTop atTop := by
  intro c
  have hc : 0 < c := by dsimp [c]; linarith
  have hlt := (tendsto_order.mp hd₀).2 ((1 + δ) / 2) (by linarith)
  have hev : ∀ᶠ d in atTop, max (d₀ d) n₀ < d ∧ c * (d : ℝ) ≤ ((d - d₀ d : ℕ) : ℝ) ∧ 1 ≤ d := by
    filter_upwards [hlt, eventually_gt_atTop n₀, eventually_ge_atTop 1] with d hd_rat hd_n0 hd1
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
    have hd0_lt_r : (d₀ d : ℝ) < ((1 + δ) / 2) * (d : ℝ) := (div_lt_iff₀ hd_pos).mp hd_rat
    have hd0_lt_d : d₀ d < d := Nat.cast_lt.mp (hd0_lt_r.trans (by nlinarith))
    exact ⟨max_lt hd0_lt_d hd_n0, by rw [Nat.cast_sub hd0_lt_d.le]; dsimp [c]; linarith, hd1⟩
  refine ⟨hc, hev, Filter.tendsto_atTop.mpr fun b ↦ ?_⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine Filter.eventually_atTop.mpr ⟨max N (Nat.ceil (b / c)), fun d hd ↦ ?_⟩
  have hbr : b / c ≤ (d : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hd))
  exact (by have := mul_le_mul_of_nonneg_left hbr hc.le; rwa [mul_div_cancel₀ _ hc.ne'] at this :
    b ≤ c * (d : ℝ)).trans (hN d ((le_max_left _ _).trans hd)).2.1

end Papers.arxiv_2408_07914

end
