module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Johnson-Vázquez, Alexander W.
   Hsu, Peng Zheng, Aleksandr Aravkin, "Corrected Correlation Estimates for Meta-Analysis",
   arXiv:2404.11678 (v1), https://arxiv.org/abs/2404.11678v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Compactness.Compact
public import Papers.arxiv_2404_11678.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Order.Compact

/-!
# Convex Optimization Reformulation of Greenland–Longnecker Correlation Estimators

Within-study log odds-ratio and log relative-risk correlation/covariance matrices, the scalar
entropic distance function, the Greenland–Longnecker (GL) Newton iteration, and the strictly
convex entropic optimization programs for odds ratios and relative risks (`arXiv:2404.11678v1`),
formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_11678.posDef_orCorrMatrix`,
  `Papers.arxiv_2404_11678.posDef_rrCorrMatrix`,
  `Papers.arxiv_2404_11678.posDef_correctedCovMatrix`: positive definiteness of within-study
  correlation and covariance matrices.
* `Papers.arxiv_2404_11678.strictConvexOn_entropicDist`,
  `Papers.arxiv_2404_11678.tendsto_entropicDist_add_mul_atTop`: convexity and superlinear
  growth of `entropicDist`.
* `Papers.arxiv_2404_11678.posDef_glORHessian`,
  `Papers.arxiv_2404_11678.isMinOn_glORObjective_iff_glORGrad_eq_zero`,
  `Papers.arxiv_2404_11678.glORObjective_existsUnique_minimizer`: GL odds-ratio Hessian
  positive definiteness, root-minimization equivalence, and unique global solvability.
* `Papers.arxiv_2404_11678.isCompact_glRRObjective_sublevel`,
  `Papers.arxiv_2404_11678.isMinOn_glRRObjective_iff_glRRGrad_eq_zero`,
  `Papers.arxiv_2404_11678.glRRObjective_existsUnique_minimizer`: GL relative-risk sublevel
  compactness, root-minimization equivalence, and unique global solvability.

## Source correspondence

From `main.tex` (`arXiv:2404.11678v1`):

* `\label{sec:cor_cov}`, `\label{eq:corrRR}`: `orPairwiseCorr_mul_left`,
  `rrPairwiseCorr_mul_left`, `orCorrMatrix_smul`, `rrCorrMatrix_smul`, `isSymm_orCorrMatrix`,
  `isSymm_rrCorrMatrix`, `isSymm_correctedCovMatrix`, `orPairwiseCorr_mem_Ioo`,
  `rrPairwiseCorr_mem_Ioo`, `posDef_orCorrMatrix`, `posDef_rrCorrMatrix`,
  `posDef_correctedCovMatrix`, `correctedCovMatrix_orCorrMatrix_diag`,
  `correctedCovMatrix_rrCorrMatrix_diag`, `posDef_correctedCovMatrix_orCorrMatrix`,
  `posDef_correctedCovMatrix_rrCorrMatrix`.
* `\label{entropic_fn}`: `continuous_entropicDist`, `tendsto_entropicDist_nhdsWithin_zero`,
  `tendsto_entropicDist_add_mul_atTop`, `tendsto_entropicDist_atTop`, `hasDerivAt_entropicDist`,
  `hasDerivAt_deriv_entropicDist`, `strictConvexOn_entropicDist`.
* `\label{sec:GL}`,
  `\label{Appendix}`: `isSymm_glORHessian`, `posDef_glORHessian`, `isUnit_det_glORHessian`,
  `glORNewtonStep_eq_self_iff`, `glORNewtonDiff_eq_zero_iff`, `hasFDerivAt_glORObjective`,
  `fderiv_glORObjective_apply`, `hasFDerivAt_glORGrad`, `isCompact_glORDomain`,
  `convex_glORDomain`, `continuous_glORObjective`, `strictConvexOn_glORObjective`,
  `glORObjective_add_dotProduct_glORGrad_le`, `isMinOn_glORObjective_iff_glORGrad_eq_zero`,
  `glORGrad_eq_zero_iff_hamlingExposureRatio`,
  `glORObjective_existsUnique_minimizer_of_interior`, `glORGrad_existsUnique_zero_of_interior`,
  `glORInterior_nonempty_of_feasible`, `glORObjective_existsUnique_minimizer`,
  `mem_glORInterior_perturbed`, `glORObjective_existsUnique_minimizer_perturbed`.
* `\label{sec:RR}`, `\label{Appendix}`: `isCompact_glRRDomain`,
  `isCompact_glRRObjective_sublevel`, `convex_glRRDomain`, `continuous_glRRObjective`,
  `strictConvexOn_glRRObjective`, `hasFDerivAt_glRRObjective`, `fderiv_glRRObjective_apply`,
  `glRRInterior_nonempty`, `isMinOn_glRRObjective_iff_glRRGrad_eq_zero`,
  `glRRGrad_eq_zero_iff_ratio`, `glRRObjective_existsUnique_minimizer_of_pos`,
  `glRRGrad_existsUnique_zero_of_pos`, `glRRObjective_existsUnique_minimizer`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_11678

open scoped Matrix Topology

/-! ### Part 1: Within-Study Correlation and Covariance Matrices -/

section CorrelationMatrices

variable {n : ℕ}

private lemma scale_corr_aux {c x d₁ d₂ : ℝ} (hc : 0 < c) :
    c⁻¹ * x / (Real.sqrt (c⁻¹ * d₁) * Real.sqrt (c⁻¹ * d₂)) =
      x / (Real.sqrt d₁ * Real.sqrt d₂) := by
  have hnn : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  rw [Real.sqrt_mul hnn, Real.sqrt_mul hnn,
    show Real.sqrt c⁻¹ * Real.sqrt d₁ * (Real.sqrt c⁻¹ * Real.sqrt d₂) =
      (Real.sqrt c⁻¹ * Real.sqrt c⁻¹) * (Real.sqrt d₁ * Real.sqrt d₂) by ring,
    Real.mul_self_sqrt hnn, mul_div_mul_left _ _ (inv_ne_zero hc.ne')]

private lemma corrRatio_mem_Ioo {c₀ dᵢ dⱼ : ℝ} (hc₀ : 0 < c₀) (hdᵢ : 0 < dᵢ) (hdⱼ : 0 < dⱼ) :
    0 < c₀ / (Real.sqrt (c₀ + dᵢ) * Real.sqrt (c₀ + dⱼ)) ∧
      c₀ / (Real.sqrt (c₀ + dᵢ) * Real.sqrt (c₀ + dⱼ)) < 1 := by
  have hden : 0 < Real.sqrt (c₀ + dᵢ) * Real.sqrt (c₀ + dⱼ) :=
    mul_pos (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr (by linarith))
  refine ⟨div_pos hc₀ hden, (div_lt_one hden).mpr ?_⟩
  calc c₀ = Real.sqrt c₀ * Real.sqrt c₀ := (Real.mul_self_sqrt hc₀.le).symm
    _ < Real.sqrt (c₀ + dᵢ) * Real.sqrt (c₀ + dⱼ) :=
      mul_lt_mul'' (Real.sqrt_lt_sqrt hc₀.le (by linarith))
        (Real.sqrt_lt_sqrt hc₀.le (by linarith)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

private lemma sum_sum_mul_eq_sq {m : ℕ} (c₀ : ℝ) (y : Fin m → ℝ) :
    (∑ i, ∑ j, c₀ * y i * y j) = c₀ * (∑ i, y i) ^ 2 := by
  rw [sq, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma posDef_diag_add_const {c₀ : ℝ} {c : Fin n → ℝ} (hc₀ : 0 ≤ c₀) (hc : ∀ i, 0 < c i) :
    (Matrix.of fun i j : Fin n ↦ (if i = j then c i else 0) + c₀).PosDef := by
  set M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ (if i = j then c i else 0) + c₀
  have hsymm : M.IsSymm := by ext i j; by_cases hij : i = j <;> simp [M, hij, Ne.symm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hsymm)
    fun x hx ↦ ?_
  have hentry : ∀ i j : Fin n, x i * (M i j * x j) =
      (if i = j then c i * (x i) ^ 2 else 0) + c₀ * x i * x j := fun i j ↦ by
    by_cases hij : i = j <;> simp [M, hij]; all_goals ring
  have hquad : star x ⬝ᵥ (M *ᵥ x) = (∑ i, c i * (x i) ^ 2) + c₀ * (∑ i, x i) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, conj_trivial,
      Finset.mul_sum, hentry, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, sum_sum_mul_eq_sq]
  rw [hquad]; obtain ⟨k, hxk⟩ := Function.ne_iff.mp hx
  exact add_pos_of_pos_of_nonneg (Finset.sum_pos' (fun i _ ↦ mul_nonneg (hc i).le (sq_nonneg _))
    ⟨k, Finset.mem_univ k, mul_pos (hc k) (sq_pos_of_ne_zero hxk)⟩) (mul_nonneg hc₀ (sq_nonneg _))

/-- Scaling all pseudo-counts by a positive constant leaves `orPairwiseCorr` unchanged. -/
theorem orPairwiseCorr_mul_left {c : ℝ} (hc : 0 < c) (a₀ b₀ Aᵢ Bᵢ Aⱼ Bⱼ : ℝ) :
    orPairwiseCorr (c * a₀) (c * b₀) (c * Aᵢ) (c * Bᵢ) (c * Aⱼ) (c * Bⱼ) =
      orPairwiseCorr a₀ b₀ Aᵢ Bᵢ Aⱼ Bⱼ := by
  rw [orPairwiseCorr_def, orPairwiseCorr_def]
  have h0 : 1 / (c * a₀) + 1 / (c * b₀) = c⁻¹ * (1 / a₀ + 1 / b₀) := by
    simp only [one_div, mul_inv_rev]; ring
  have h1 (X Y : ℝ) : 1 / (c * a₀) + 1 / (c * b₀) + 1 / (c * X) + 1 / (c * Y) =
      c⁻¹ * (1 / a₀ + 1 / b₀ + 1 / X + 1 / Y) := by
    simp only [one_div, mul_inv_rev]; ring
  rw [h1 Aᵢ Bᵢ, h1 Aⱼ Bⱼ, h0]
  exact scale_corr_aux hc

/-- Scaling all pseudo-counts by a positive constant leaves `rrPairwiseCorr` unchanged. -/
theorem rrPairwiseCorr_mul_left {c : ℝ} (hc : 0 < c) (a₀ b₀ Aᵢ Bᵢ Aⱼ Bⱼ : ℝ) :
    rrPairwiseCorr (c * a₀) (c * b₀) (c * Aᵢ) (c * Bᵢ) (c * Aⱼ) (c * Bⱼ) =
      rrPairwiseCorr a₀ b₀ Aᵢ Bᵢ Aⱼ Bⱼ := by
  rw [rrPairwiseCorr_def, rrPairwiseCorr_def]
  have h0 : 1 / (c * a₀) - 1 / (c * b₀) = c⁻¹ * (1 / a₀ - 1 / b₀) := by
    simp only [one_div, mul_inv_rev]; ring
  have h1 (X Y : ℝ) : 1 / (c * a₀) - 1 / (c * b₀) + 1 / (c * X) - 1 / (c * Y) =
      c⁻¹ * (1 / a₀ - 1 / b₀ + 1 / X - 1 / Y) := by
    simp only [one_div, mul_inv_rev]; ring
  rw [h1 Aᵢ Bᵢ, h1 Aⱼ Bⱼ, h0]
  exact scale_corr_aux hc

/-- Positive rescaling of all pseudo-counts leaves `orCorrMatrix` invariant. -/
theorem orCorrMatrix_smul {c : ℝ} (hc : 0 < c) (a₀ b₀ : ℝ) (A B : Fin n → ℝ) :
    orCorrMatrix (c * a₀) (c * b₀) (c • A) (c • B) = orCorrMatrix a₀ b₀ A B := by
  ext i j; simp [orCorrMatrix_apply, orPairwiseCorr_mul_left hc]

/-- Positive rescaling of all pseudo-counts leaves `rrCorrMatrix` invariant. -/
theorem rrCorrMatrix_smul {c : ℝ} (hc : 0 < c) (a₀ b₀ : ℝ) (A B : Fin n → ℝ) :
    rrCorrMatrix (c * a₀) (c * b₀) (c • A) (c • B) = rrCorrMatrix a₀ b₀ A B := by
  ext i j; simp [rrCorrMatrix_apply, rrPairwiseCorr_mul_left hc]

/-- The log odds-ratio correlation matrix is symmetric. -/
theorem isSymm_orCorrMatrix (a₀ b₀ : ℝ) (A B : Fin n → ℝ) : (orCorrMatrix a₀ b₀ A B).IsSymm := by
  ext i j; by_cases hij : i = j <;>
    simp [Matrix.transpose_apply, orCorrMatrix_apply, hij, Ne.symm, orPairwiseCorr_def, mul_comm]

/-- The log relative-risk correlation matrix is symmetric. -/
theorem isSymm_rrCorrMatrix (a₀ b₀ : ℝ) (A B : Fin n → ℝ) : (rrCorrMatrix a₀ b₀ A B).IsSymm := by
  ext i j; by_cases hij : i = j <;>
    simp [Matrix.transpose_apply, rrCorrMatrix_apply, hij, Ne.symm, rrPairwiseCorr_def, mul_comm]

/-- Scaling any symmetric correlation matrix by reported variances preserves symmetry. -/
theorem isSymm_correctedCovMatrix {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsSymm)
    (V : Fin n → ℝ) : (correctedCovMatrix R V).IsSymm := by
  ext i j; simp [Matrix.transpose_apply, hR.apply j i, mul_comm (V j) (V i)]

/-- Scaling any positive definite correlation matrix by positive variances preserves `PosDef`. -/
theorem posDef_correctedCovMatrix {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef)
    {V : Fin n → ℝ} (hV : ∀ i, 0 < V i) : (correctedCovMatrix R V).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr
    (isSymm_correctedCovMatrix (Matrix.isHermitian_iff_isSymm.mp hR.isHermitian) V)) fun x hx ↦ ?_
  let z : Fin n → ℝ := fun i ↦ x i * Real.sqrt (V i)
  obtain ⟨k, hxk⟩ := Function.ne_iff.mp hx
  have hz : z ≠ 0 := Function.ne_iff.mpr ⟨k, mul_ne_zero hxk (Real.sqrt_pos.mpr (hV k)).ne'⟩
  have hquad : star x ⬝ᵥ (correctedCovMatrix R V *ᵥ x) = star z ⬝ᵥ (R *ᵥ z) := by
    simp only [dotProduct, Matrix.mulVec, correctedCovMatrix_apply, Pi.star_apply,
      RCLike.star_def, conj_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.sqrt_mul (hV i).le]; dsimp [z]; ring
  exact hquad ▸ hR.dotProduct_mulVec_pos hz

private lemma posDef_corr_of_pos {c₀ : ℝ} {d : Fin n → ℝ} (hc₀ : 0 < c₀) (hd : ∀ i, 0 < d i) :
    (Matrix.of fun i j : Fin n ↦
      if i = j then (1 : ℝ)
      else c₀ / (Real.sqrt (c₀ + d i) * Real.sqrt (c₀ + d j))).PosDef := by
  convert posDef_correctedCovMatrix (posDef_diag_add_const hc₀.le hd)
    (V := fun i ↦ (c₀ + d i)⁻¹) (fun i ↦ inv_pos.mpr (add_pos hc₀ (hd i))) using 1
  ext i j; have hi := add_pos hc₀ (hd i)
  rw [correctedCovMatrix_apply, Real.sqrt_mul (inv_nonneg.mpr hi.le), Real.sqrt_inv,
    Real.sqrt_inv, ← mul_inv]
  by_cases hij : i = j
  · subst hij; simp [Real.mul_self_sqrt hi.le, add_comm (d i) c₀, mul_inv_cancel₀ hi.ne']
  · simp [hij, div_eq_mul_inv]

/-- For strictly positive pseudo-counts, `orPairwiseCorr` lies strictly in $(0, 1)$. -/
theorem orPairwiseCorr_mem_Ioo {a₀ b₀ Aᵢ Bᵢ Aⱼ Bⱼ : ℝ}
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hAᵢ : 0 < Aᵢ) (hBᵢ : 0 < Bᵢ) (hAⱼ : 0 < Aⱼ) (hBⱼ : 0 < Bⱼ) :
    0 < orPairwiseCorr a₀ b₀ Aᵢ Bᵢ Aⱼ Bⱼ ∧ orPairwiseCorr a₀ b₀ Aᵢ Bᵢ Aⱼ Bⱼ < 1 := by
  rw [orPairwiseCorr_def]
  simpa only [add_assoc] using corrRatio_mem_Ioo (c₀ := 1 / a₀ + 1 / b₀)
    (dᵢ := 1 / Aᵢ + 1 / Bᵢ) (dⱼ := 1 / Aⱼ + 1 / Bⱼ)
    (by positivity) (by positivity) (by positivity)

/-- When cases are positive and strictly below group totals, `rrPairwiseCorr` lies in $(0, 1)$. -/
theorem rrPairwiseCorr_mem_Ioo {a₀ b₀ Aᵢ Bᵢ Aⱼ Bⱼ : ℝ}
    (ha₀ : 0 < a₀) (hab₀ : a₀ < b₀) (hAᵢ : 0 < Aᵢ) (hABᵢ : Aᵢ < Bᵢ)
    (hAⱼ : 0 < Aⱼ) (hABⱼ : Aⱼ < Bⱼ) :
    0 < rrPairwiseCorr a₀ b₀ Aᵢ Bᵢ Aⱼ Bⱼ ∧ rrPairwiseCorr a₀ b₀ Aᵢ Bᵢ Aⱼ Bⱼ < 1 := by
  rw [rrPairwiseCorr_def]; simpa only [sub_eq_add_neg, add_assoc] using corrRatio_mem_Ioo
    (sub_pos.mpr (one_div_lt_one_div_of_lt ha₀ hab₀))
    (sub_pos.mpr (one_div_lt_one_div_of_lt hAᵢ hABᵢ))
    (sub_pos.mpr (one_div_lt_one_div_of_lt hAⱼ hABⱼ))

/-- For strictly positive pseudo-counts, `orCorrMatrix` is positive definite. -/
theorem posDef_orCorrMatrix {a₀ b₀ : ℝ} {A B : Fin n → ℝ}
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hA : ∀ i, 0 < A i) (hB : ∀ i, 0 < B i) :
    (orCorrMatrix a₀ b₀ A B).PosDef := by
  convert posDef_corr_of_pos (n := n) (c₀ := 1 / a₀ + 1 / b₀) (d := fun i ↦ 1 / A i + 1 / B i)
    (by positivity) (fun i ↦ add_pos (one_div_pos.mpr (hA i)) (one_div_pos.mpr (hB i))) using 1
  ext i j; by_cases hij : i = j <;> simp [orCorrMatrix_apply, hij, orPairwiseCorr_def, add_assoc]

/-- When cases are positive and strictly below group totals, `rrCorrMatrix` is `PosDef`. -/
theorem posDef_rrCorrMatrix {a₀ b₀ : ℝ} {A B : Fin n → ℝ}
    (ha₀ : 0 < a₀) (hab₀ : a₀ < b₀) (hAB : ∀ i, 0 < A i ∧ A i < B i) :
    (rrCorrMatrix a₀ b₀ A B).PosDef := by
  convert posDef_corr_of_pos (n := n) (c₀ := 1 / a₀ - 1 / b₀) (d := fun i ↦ 1 / A i - 1 / B i)
    (sub_pos.mpr (one_div_lt_one_div_of_lt ha₀ hab₀))
    (fun i ↦ sub_pos.mpr (one_div_lt_one_div_of_lt (hAB i).1 (hAB i).2)) using 1
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · simp only [rrCorrMatrix_offDiag _ _ _ _ hij, Matrix.of_apply, hij, ↓reduceIte,
      rrPairwiseCorr_def]; ring_nf

/-- Diagonal entries of the odds-ratio covariance matrix recover nonnegative variances. -/
theorem correctedCovMatrix_orCorrMatrix_diag (a₀ b₀ : ℝ) (A B : Fin n → ℝ)
    {V : Fin n → ℝ} {i : Fin n} (hVi : 0 ≤ V i) :
    correctedCovMatrix (orCorrMatrix a₀ b₀ A B) V i i = V i := by simp [Real.sqrt_mul_self hVi]

/-- Diagonal entries of the relative-risk covariance matrix recover nonnegative variances. -/
theorem correctedCovMatrix_rrCorrMatrix_diag (a₀ b₀ : ℝ) (A B : Fin n → ℝ)
    {V : Fin n → ℝ} {i : Fin n} (hVi : 0 ≤ V i) :
    correctedCovMatrix (rrCorrMatrix a₀ b₀ A B) V i i = V i := by simp [Real.sqrt_mul_self hVi]

/-- Positive odds-ratio pseudo-counts and positive variances yield a `PosDef` covariance matrix. -/
theorem posDef_correctedCovMatrix_orCorrMatrix {a₀ b₀ : ℝ} {A B V : Fin n → ℝ}
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hA : ∀ i, 0 < A i) (hB : ∀ i, 0 < B i) (hV : ∀ i, 0 < V i) :
    (correctedCovMatrix (orCorrMatrix a₀ b₀ A B) V).PosDef :=
  posDef_correctedCovMatrix (posDef_orCorrMatrix ha₀ hb₀ hA hB) hV

/-- Valid relative-risk pseudo-counts and positive variances yield a `PosDef` covariance matrix. -/
theorem posDef_correctedCovMatrix_rrCorrMatrix {a₀ b₀ : ℝ} {A B V : Fin n → ℝ}
    (ha₀ : 0 < a₀) (hab₀ : a₀ < b₀) (hAB : ∀ i, 0 < A i ∧ A i < B i) (hV : ∀ i, 0 < V i) :
    (correctedCovMatrix (rrCorrMatrix a₀ b₀ A B) V).PosDef :=
  posDef_correctedCovMatrix (posDef_rrCorrMatrix ha₀ hab₀ hAB) hV

end CorrelationMatrices

/-! ### Part 2: Scalar Entropic Distance Function -/

section EntropicDistance

/-- The scalar entropic distance function $f(x) = x \log x - x$ is continuous on $\mathbb{R}$. -/
theorem continuous_entropicDist : Continuous entropicDist := by
  rw [funext entropicDist_def]; exact Real.continuous_mul_log.sub continuous_id

/-- As $x \to 0^+$, the entropic distance $f(x) = x \log x - x$ tends to $0$. -/
theorem tendsto_entropicDist_nhdsWithin_zero : Filter.Tendsto entropicDist (𝓝[>] 0) (𝓝 0) := by
  simpa only [entropicDist_zero] using
    (continuous_entropicDist.continuousWithinAt (x := (0 : ℝ)) (s := Set.Ioi 0)).tendsto

/-- Superlinear growth: for every $c \in \mathbb{R}$, $f(x) + c x \to +\infty$ as
$x \to +\infty$. -/
theorem tendsto_entropicDist_add_mul_atTop (c : ℝ) :
    Filter.Tendsto (fun x ↦ entropicDist x + c * x) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ Filter.tendsto_id
  refine Filter.eventually_atTop.mpr ⟨max 1 (Real.exp (2 - c)), fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hx)
  have hlog : 2 - c ≤ Real.log x := by
    rw [← Real.log_exp (2 - c)]
    exact Real.log_le_log (Real.exp_pos _) (le_trans (le_max_right _ _) hx)
  have hmul : x * (2 - c) ≤ x * Real.log x := mul_le_mul_of_nonneg_left hlog hx_pos.le
  change x ≤ entropicDist x + c * x; rw [entropicDist_def]; linarith

/-- As $x \to +\infty$, the entropic distance $f(x) = x \log x - x$ tends to $+\infty$. -/
theorem tendsto_entropicDist_atTop : Filter.Tendsto entropicDist Filter.atTop Filter.atTop := by
  simpa using tendsto_entropicDist_add_mul_atTop 0

/-- For every $x \neq 0$, `entropicDist` has derivative $\log x$. -/
theorem hasDerivAt_entropicDist {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt entropicDist (Real.log x) x :=
  (((Real.hasDerivAt_mul_log hx).fun_sub (hasDerivAt_id x)).congr_of_eventuallyEq
    (.of_eq (funext entropicDist_def))).congr_deriv (add_sub_cancel_right _ _)

/-- For every $x > 0$, `deriv entropicDist` has positive derivative $1 / x > 0$. -/
theorem hasDerivAt_deriv_entropicDist {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv entropicDist) (1 / x) x ∧ 0 < 1 / x := by
  refine ⟨?_, one_div_pos.mpr hx⟩
  rw [one_div]; refine (Real.hasDerivAt_log hx.ne').congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hx.ne'] with y hy using (hasDerivAt_entropicDist hy).deriv

/-- The entropic distance $f(x) = x \log x - x$ is strictly convex on $[0, \infty)$. -/
theorem strictConvexOn_entropicDist : StrictConvexOn ℝ (Set.Ici (0 : ℝ)) entropicDist :=
  (Real.strictConvexOn_mul_log.add_convexOn
    ((-LinearMap.id : ℝ →ₗ[ℝ] ℝ).convexOn (convex_Ici 0))).congr fun x _ ↦ by
    simp [entropicDist_def, sub_eq_add_neg]

end EntropicDistance

/-! ### Shared Affine-Entropic Convex Analysis Helpers -/

section SharedEntropicHelpers

private lemma continuous_sum_apply {α ι : Type*} [TopologicalSpace α] {s : Finset ι}
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact Continuous.add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_glRefCases {n : ℕ} (M₁ : ℝ) : Continuous (glRefCases (n := n) M₁) := by
  rw [glRefCases_def]
  exact continuous_const.sub (continuous_sum_apply fun i _ ↦ continuous_apply i)

private lemma continuous_glRefNonCases {n : ℕ} (M₁ n₀ : ℝ) :
    Continuous (glRefNonCases (n := n) M₁ n₀) := by
  rw [funext (glRefNonCases_def M₁ n₀)]; exact continuous_const.sub (continuous_glRefCases M₁)

private lemma continuous_glAltNonCases_apply {n : ℕ} (Npos : Fin n → ℝ) (i : Fin n) :
    Continuous (fun A ↦ glAltNonCases Npos A i) := by
  rw [funext fun A ↦ glAltNonCases_apply Npos A i]; exact continuous_const.sub (continuous_apply i)

private lemma hasFDerivAt_comp_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ} {c : ℝ} {u : E → ℝ} {u' : E →L[ℝ] ℝ} {x : E}
    (hf : HasDerivAt f c (u x)) (hu : HasFDerivAt u u' x) :
    HasFDerivAt (fun y ↦ f (u y)) (c • u') x :=
  (hf.hasFDerivAt.comp x hu).congr_fderiv (by ext v; simp [mul_comm])

private lemma hasFDerivAt_glRefCases {n : ℕ} (M₁ : ℝ) (A : Fin n → ℝ) :
    HasFDerivAt (glRefCases M₁)
      (-∑ j : Fin n, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) A := by
  have hsum : HasFDerivAt (fun X : Fin n → ℝ ↦ ∑ j, X j)
      (∑ j : Fin n, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) A :=
    HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      ContinuousLinearMap.hasFDerivAt (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j)
  exact (((hasFDerivAt_const M₁ A).fun_sub hsum).congr_of_eventuallyEq
    (.of_eq (funext (glRefCases_apply M₁)))).congr_fderiv (zero_sub _)

private lemma hasFDerivAt_glRefNonCases {n : ℕ} (M₁ n₀ : ℝ) (A : Fin n → ℝ) :
    HasFDerivAt (glRefNonCases M₁ n₀)
      (∑ j : Fin n, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) A :=
  (((hasFDerivAt_const n₀ A).fun_sub (hasFDerivAt_glRefCases M₁ A)).congr_of_eventuallyEq
    (.of_eq (funext (glRefNonCases_def M₁ n₀)))).congr_fderiv (by simp)

private lemma hasFDerivAt_glAltNonCases {n : ℕ} (Npos A : Fin n → ℝ) (i : Fin n) :
    HasFDerivAt (fun X ↦ glAltNonCases Npos X i)
      (-ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) A :=
  (((hasFDerivAt_const (Npos i) A).fun_sub
    (ContinuousLinearMap.hasFDerivAt
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i))).congr_of_eventuallyEq
    (.of_eq (funext fun X ↦ glAltNonCases_apply Npos X i))).congr_fderiv (zero_sub _)

private lemma hasFDerivAt_entropicProgram {n : ℕ} {ι : Type*} [Fintype ι]
    (w : Fin n → ℝ) (u : (Fin n → ℝ) → ι → ℝ) (u' : ι → (Fin n → ℝ) →L[ℝ] ℝ)
    {F : (Fin n → ℝ) → ℝ} {g A : Fin n → ℝ}
    (hF : ∀ X, F X = w ⬝ᵥ X + ∑ k, entropicDist (u X k))
    (hu_ne : ∀ k, u A k ≠ 0) (hu' : ∀ k, HasFDerivAt (fun X ↦ u X k) (u' k) A)
    (hg : ∀ v : Fin n → ℝ, w ⬝ᵥ v + (∑ k, Real.log (u A k) * u' k v) = g ⬝ᵥ v) :
    HasFDerivAt F (∑ i : Fin n, g i •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) A := by
  let P : Fin n → (Fin n → ℝ) →L[ℝ] ℝ := fun i ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i
  have hw : HasFDerivAt (fun X : Fin n → ℝ ↦ w ⬝ᵥ X) (∑ i : Fin n, w i • P i) A :=
    HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      (ContinuousLinearMap.hasFDerivAt (P i)).const_mul (w i)
  have hu : HasFDerivAt (fun X : Fin n → ℝ ↦ ∑ k, entropicDist (u X k))
      (∑ k : ι, Real.log (u A k) • u' k) A :=
    HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
      hasFDerivAt_comp_real (u := fun X ↦ u X k) (hasDerivAt_entropicDist (hu_ne k)) (hu' k)
  refine ((hw.fun_add hu).congr_of_eventuallyEq (.of_eq (funext hF))).congr_fderiv ?_
  ext v; simp only [FunLike.coe_add, FunLike.coe_sum, FunLike.coe_smul, Pi.add_apply,
    Finset.sum_apply, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, P]
  simpa only [dotProduct] using hg v

private lemma strictConvexOn_entropicProgram {n : ℕ} {κ : Type*} [Fintype κ]
    {s : Set (Fin n → ℝ)} (hs : Convex ℝ s) (w : Fin n → ℝ) (v : (Fin n → ℝ) → κ → ℝ)
    (hA_nn : ∀ X ∈ s, ∀ i, 0 ≤ X i) (hv_nn : ∀ X ∈ s, ∀ k, 0 ≤ v X k)
    (hv_aff : ∀ k (X₁ X₂ : Fin n → ℝ) (a b : ℝ), a + b = 1 →
      v (a • X₁ + b • X₂) k = a * v X₁ k + b * v X₂ k) :
    StrictConvexOn ℝ s
      (fun X ↦ w ⬝ᵥ X + (∑ i, entropicDist (X i)) + ∑ k, entropicDist (v X k)) := by
  have hlin : ConvexOn ℝ s (fun X : Fin n → ℝ ↦ w ⬝ᵥ X) := ⟨hs, fun X₁ _ X₂ _ a b _ _ _ ↦
    le_of_eq <| by simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]⟩
  have hA : StrictConvexOn ℝ s (fun X ↦ ∑ i, entropicDist (X i)) :=
    ⟨hs, fun X₁ h₁ X₂ h₂ hne a b ha hb hab ↦ by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
      have hle : ∀ i ∈ Finset.univ, entropicDist (a * X₁ i + b * X₂ i) ≤
          a * entropicDist (X₁ i) + b * entropicDist (X₂ i) := fun i _ ↦
        strictConvexOn_entropicDist.convexOn.2 (hA_nn X₁ h₁ i) (hA_nn X₂ h₂ i) ha.le hb.le hab
      have hlt := strictConvexOn_entropicDist.2 (hA_nn X₁ h₁ i₀) (hA_nn X₂ h₂ i₀) hi₀ ha hb hab
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib] using Finset.sum_lt_sum hle ⟨i₀, Finset.mem_univ i₀, hlt⟩⟩
  have hv : ConvexOn ℝ s (fun X ↦ ∑ k, entropicDist (v X k)) :=
    ⟨hs, fun X₁ h₁ X₂ h₂ a b ha hb hab ↦ by
      simpa only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib] using
        Finset.sum_le_sum fun k _ ↦ by
          rw [hv_aff k X₁ X₂ a b hab]
          exact strictConvexOn_entropicDist.convexOn.2 (hv_nn X₁ h₁ k) (hv_nn X₂ h₂ k) ha hb hab⟩
  exact (hlin.add_strictConvexOn hA).add_convexOn hv

private lemma convexOn_add_fderiv_le {n : ℕ} {s : Set (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    {F' : (Fin n → ℝ) →L[ℝ] ℝ} {A₁ A₂ : Fin n → ℝ}
    (hconv : ConvexOn ℝ s F) (hA₁ : A₁ ∈ s) (hA₂ : A₂ ∈ s) (hd : HasFDerivAt F F' A₁) :
    F A₁ + F' (A₂ - A₁) ≤ F A₂ := by
  let γ : ℝ → Fin n → ℝ := fun t ↦ A₁ + t • (A₂ - A₁)
  have hγ : HasDerivAt γ (A₂ - A₁) 0 := by
    simpa [γ] using (hasDerivAt_const (0 : ℝ) A₁).fun_add
      ((hasDerivAt_id (0 : ℝ)).smul_const (A₂ - A₁))
  have hslope := (hd.comp_hasDerivAt_of_eq 0 hγ (by ext i; simp [γ])).tendsto_slope_zero_right
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ • ((F ∘ γ) (0 + t) - (F ∘ γ) 0) ≤ F A₂ - F A₁ := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hγt : γ (0 + t) = (1 - t) • A₁ + t • A₂ := by ext i; simp [γ]; ring
    have hγ0 : γ 0 = A₁ := by ext i; simp [γ]
    have hle := hconv.2 hA₁ hA₂ (sub_pos.mpr ht.2).le ht.1.le (by ring)
    simp only [smul_eq_mul] at hle
    simp only [Function.comp_apply, hγt, hγ0, smul_eq_mul]; rw [inv_mul_le_iff₀ ht.1]; linarith
  linarith [le_of_tendsto hslope hev]

private lemma eq_of_strictConvexOn_isMinOn {n : ℕ} {s : Set (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    (hsc : StrictConvexOn ℝ s F) {A₁ A₂ : Fin n → ℝ}
    (hA₁ : A₁ ∈ s) (hmin₁ : IsMinOn F s A₁) (hA₂ : A₂ ∈ s) (hmin₂ : IsMinOn F s A₂) :
    A₁ = A₂ := by
  by_contra hne
  have h0 : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hlt := hsc.2 hA₁ hA₂ hne h0 h0 h1; simp only [smul_eq_mul] at hlt
  have hle₁ : F A₁ ≤ F ((1 / 2 : ℝ) • A₁ + (1 / 2 : ℝ) • A₂) :=
    hmin₁ (hsc.1 hA₁ hA₂ h0.le h0.le h1)
  have hle₂ : F A₂ ≤ F A₁ := hmin₂ hA₁
  linarith

private lemma exists_lt_of_boundary_entropic {ι : Type*} [Fintype ι] (c₀ c₁ : ℝ)
    {a b : ι → ℝ} (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 < b k) {k₀ : ι} (hk₀ : a k₀ = 0) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      c₀ + c₁ * t + (∑ k, entropicDist ((1 - t) * a k + t * b k)) <
        c₀ + (∑ k, entropicDist (a k)) := by
  classical
  let M : ℝ := c₁ + ∑ k ∈ Finset.univ.erase k₀, (entropicDist (b k) - entropicDist (a k))
  let t : ℝ := min (1 / 2) (Real.exp (-|M| / b k₀) / b k₀)
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (Real.exp_pos _) (hb k₀))
  have ht_lt : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hlog : b k₀ * Real.log (t * b k₀) ≤ -M := by
    have htb : t * b k₀ ≤ Real.exp (-|M| / b k₀) := (le_div_iff₀ (hb k₀)).mp (min_le_right _ _)
    have hl : Real.log (t * b k₀) ≤ -|M| / b k₀ := by
      simpa only [Real.log_exp] using Real.log_le_log (mul_pos ht_pos (hb k₀)) htb
    have hm : b k₀ * Real.log (t * b k₀) ≤ -|M| := by
      simpa [mul_div_cancel₀ _ (hb k₀).ne'] using mul_le_mul_of_nonneg_left hl (hb k₀).le
    linarith [le_abs_self M]
  have hk₀_val : entropicDist ((1 - t) * a k₀ + t * b k₀) ≤
      entropicDist (a k₀) + t * (-M - b k₀) := by
    rw [hk₀, entropicDist_zero, mul_zero, zero_add, zero_add, entropicDist_def]
    linarith [mul_le_mul_of_nonneg_left hlog ht_pos.le]
  have hrest : ∀ k ∈ Finset.univ.erase k₀, entropicDist ((1 - t) * a k + t * b k) ≤
      entropicDist (a k) + t * (entropicDist (b k) - entropicDist (a k)) := fun k _ ↦ by
    have hc := strictConvexOn_entropicDist.convexOn.2 (ha k) (hb k).le
      (sub_pos.mpr ht_lt).le ht_pos.le (by ring)
    simp only [smul_eq_mul] at hc; linarith
  have hsum := add_le_add hk₀_val (Finset.sum_le_sum hrest)
  rw [Finset.add_sum_erase Finset.univ (fun k ↦ entropicDist ((1 - t) * a k + t * b k))
        (Finset.mem_univ k₀), Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hsum_a := Finset.add_sum_erase Finset.univ (fun k ↦ entropicDist (a k))
    (Finset.mem_univ k₀)
  refine ⟨t, ⟨ht_pos, ht_lt⟩, ?_⟩
  have hprod : 0 < t * b k₀ := mul_pos ht_pos (hb k₀)
  dsimp [M] at hsum; linarith

private lemma isMinOn_entropicProgram_iff {n : ℕ} {ι : Type*} [Fintype ι]
    {s intS : Set (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → Fin n → ℝ}
    (w : Fin n → ℝ) (u : (Fin n → ℝ) → ι → ℝ)
    (hs_conv : Convex ℝ s) (hint_open : IsOpen intS) (hint_sub : intS ⊆ s) (hne : intS.Nonempty)
    (hs_u : ∀ X ∈ s, ∀ k, 0 ≤ u X k) (hint_iff : ∀ X ∈ s, X ∈ intS ↔ ∀ k, 0 < u X k)
    (hu_aff : ∀ k (X₁ X₂ : Fin n → ℝ) (t : ℝ),
      u ((1 - t) • X₁ + t • X₂) k = (1 - t) * u X₁ k + t * u X₂ k)
    (hF_eq : ∀ X, F X = w ⬝ᵥ X + ∑ k, entropicDist (u X k)) (hF_conv : ConvexOn ℝ s F)
    (hF_deriv : ∀ X ∈ intS, HasFDerivAt F
      (∑ i : Fin n, g X i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) X)
    (A : Fin n → ℝ) :
    A ∈ s ∧ IsMinOn F s A ↔ A ∈ intS ∧ g A = 0 := by
  constructor
  · rintro ⟨hA_s, hmin⟩
    have hA_int : A ∈ intS := by
      by_contra hnot; obtain ⟨A₀, hA₀⟩ := hne
      have hex_zero : ∃ k₀ : ι, u A k₀ = 0 := by
        by_contra hall; push Not at hall
        exact hnot ((hint_iff A hA_s).mpr fun k ↦ lt_of_le_of_ne (hs_u A hA_s k) (hall k).symm)
      obtain ⟨k₀, hk₀⟩ := hex_zero
      obtain ⟨t, ht, hlt⟩ := exists_lt_of_boundary_entropic (w ⬝ᵥ A) (w ⬝ᵥ A₀ - w ⬝ᵥ A)
        (hs_u A hA_s) ((hint_iff A₀ (hint_sub hA₀)).mp hA₀) hk₀
      let At : Fin n → ℝ := (1 - t) • A + t • A₀
      have hAt_s : At ∈ s := hs_conv hA_s (hint_sub hA₀) (sub_pos.mpr ht.2).le ht.1.le (by ring)
      have hdot : w ⬝ᵥ At = w ⬝ᵥ A + (w ⬝ᵥ A₀ - w ⬝ᵥ A) * t := by
        simp only [At, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
      have hAt_eq : F At =
          w ⬝ᵥ A + (w ⬝ᵥ A₀ - w ⬝ᵥ A) * t + ∑ k, entropicDist ((1 - t) * u A k + t * u A₀ k) := by
        rw [hF_eq, hdot]; simp_rw [At, hu_aff]
      exact not_lt_of_ge (hmin hAt_s) (by rw [hAt_eq, hF_eq A]; exact hlt)
    refine ⟨hA_int, ?_⟩
    have hloc := hmin.isLocalMin (Filter.mem_of_superset (hint_open.mem_nhds hA_int) hint_sub)
    have hf0 : (∑ i : Fin n,
        g A i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) = 0 := by
      rw [← (hF_deriv A hA_int).fderiv]; exact hloc.fderiv_eq_zero
    ext j; simpa [Pi.single_apply] using ContinuousLinearMap.ext_iff.mp hf0 (Pi.single j 1)
  · rintro ⟨hA_int, hgrad⟩
    refine ⟨hint_sub hA_int, fun A₂ hA₂ ↦ ?_⟩
    have hle := convexOn_add_fderiv_le hF_conv (hint_sub hA_int) hA₂ (hF_deriv A hA_int)
    rw [hgrad] at hle; simpa using hle

end SharedEntropicHelpers

/-! ### Part 3: GL Odds-Ratio Newton Method and Convex Entropic Program -/

section GLOddsRatio

variable {n : ℕ}

private noncomputable def glORFactors (M₁ n₀ : ℝ) (Npos X : Fin n → ℝ) :
    Bool ⊕ (Fin n ⊕ Fin n) → ℝ
  | Sum.inl true => glRefCases M₁ X
  | Sum.inl false => glRefNonCases M₁ n₀ X
  | Sum.inr (Sum.inl i) => glAltNonCases Npos X i
  | Sum.inr (Sum.inr i) => X i

private lemma glORObjective_eq_factors (M₁ n₀ : ℝ) (Npos L X : Fin n → ℝ) :
    glORObjective M₁ n₀ Npos L X =
      (-L) ⬝ᵥ X + ∑ k, entropicDist (glORFactors M₁ n₀ Npos X k) := by
  rw [glORObjective_def]
  simp only [glORFactors, Fintype.sum_sum_type, Fintype.sum_bool, neg_dotProduct]; ring

private lemma isOpen_glORInterior (M₁ n₀ : ℝ) (Npos : Fin n → ℝ) :
    IsOpen (glORInterior M₁ n₀ Npos) := by
  rw [show glORInterior M₁ n₀ Npos = (⋂ i : Fin n, {A | 0 < A i} ∩ {A | A i < Npos i}) ∩
      ({A | 0 < glRefCases M₁ A} ∩ {A | 0 < glRefNonCases M₁ n₀ A}) by
    ext A; simp [glORInterior_def, Set.mem_iInter]]
  exact (isOpen_iInter_of_finite fun i ↦ (isOpen_lt continuous_const (continuous_apply i)).inter
    (isOpen_lt (continuous_apply i) continuous_const)).inter
    ((isOpen_lt continuous_const (continuous_glRefCases M₁)).inter
      (isOpen_lt continuous_const (continuous_glRefNonCases M₁ n₀)))

private lemma glORInterior_subset_glORDomain {M₁ n₀ : ℝ} {Npos : Fin n → ℝ} :
    glORInterior M₁ n₀ Npos ⊆ glORDomain M₁ n₀ Npos := fun _ hA ↦ by
  rw [mem_glORInterior_iff] at hA
  exact mem_glORDomain_iff.mpr ⟨fun i ↦ ⟨(hA.1 i).1.le, (hA.1 i).2.le⟩, hA.2.1.le, hA.2.2.le⟩

/-- The GL odds-ratio Jacobian / Hessian matrix $H(A)$ is symmetric. -/
theorem isSymm_glORHessian (M₁ n₀ : ℝ) (Npos A : Fin n → ℝ) :
    (glORHessian M₁ n₀ Npos A).IsSymm := by
  ext i j; by_cases hij : i = j <;> simp [glORHessian_apply, hij, Ne.symm]

/-- On `glORInterior`, the GL odds-ratio Hessian $H(A)$ is positive definite. -/
theorem posDef_glORHessian {M₁ n₀ : ℝ} {Npos A : Fin n → ℝ} (hA : A ∈ glORInterior M₁ n₀ Npos) :
    (glORHessian M₁ n₀ Npos A).PosDef := by
  rcases mem_glORInterior_iff.mp hA with ⟨hAB, ha₀, hb₀⟩; rw [glORHessian_def]
  exact posDef_diag_add_const (by rw [glRefCases_apply, glRefNonCases_apply]; positivity)
    fun i ↦ by
      rw [glAltNonCases_apply]
      exact add_pos (one_div_pos.mpr (hAB i).1) (one_div_pos.mpr (sub_pos.mpr (hAB i).2))

/-- On `glORInterior`, the determinant of the GL odds-ratio Hessian is a unit (nonzero). -/
theorem isUnit_det_glORHessian {M₁ n₀ : ℝ} {Npos A : Fin n → ℝ}
    (hA : A ∈ glORInterior M₁ n₀ Npos) : IsUnit (glORHessian M₁ n₀ Npos A).det :=
  isUnit_iff_ne_zero.mpr (posDef_glORHessian hA).det_pos.ne'

/-- On `glORInterior`, $A$ is a fixed point of `glORNewtonStep` iff `glORGrad` vanishes. -/
theorem glORNewtonStep_eq_self_iff {M₁ n₀ : ℝ} {Npos L A : Fin n → ℝ}
    (hA : A ∈ glORInterior M₁ n₀ Npos) :
    glORNewtonStep M₁ n₀ Npos L A = A ↔ glORGrad M₁ n₀ Npos L A = 0 := by
  rw [glORNewtonStep_def, sub_eq_self]
  have hinj := (posDef_glORHessian hA).inv.mulVec_injective
  exact ⟨fun h ↦ hinj (by simpa using h), fun h ↦ by simp [h]⟩

/-- On `glORInterior`, `glORNewtonDiff` vanishes iff `glORGrad` vanishes. -/
theorem glORNewtonDiff_eq_zero_iff {M₁ n₀ : ℝ} {Npos L A : Fin n → ℝ}
    (hA : A ∈ glORInterior M₁ n₀ Npos) :
    glORNewtonDiff M₁ n₀ Npos L A = 0 ↔ glORGrad M₁ n₀ Npos L A = 0 := by
  rw [glORNewtonDiff_def, glORResidual_def, norm_eq_zero]
  have hinj := (posDef_glORHessian hA).inv.mulVec_injective
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have h0 := (WithLp.equiv 2 (Fin n → ℝ)).symm.injective (by simpa using h)
  exact neg_eq_zero.mp (hinj (by simpa using h0))

/-- On `glORInterior`, the Fréchet derivative of `glORObjective` represents `glORGrad`. -/
theorem hasFDerivAt_glORObjective {M₁ n₀ : ℝ} {Npos : Fin n → ℝ} (L : Fin n → ℝ)
    {A : Fin n → ℝ} (hA : A ∈ glORInterior M₁ n₀ Npos) :
    HasFDerivAt (glORObjective M₁ n₀ Npos L)
      (∑ i : Fin n, glORGrad M₁ n₀ Npos L A i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) A := by
  rcases mem_glORInterior_iff.mp hA with ⟨hAB, ha₀, hb₀⟩
  let P : Fin n → (Fin n → ℝ) →L[ℝ] ℝ := fun i ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i
  let u' : Bool ⊕ (Fin n ⊕ Fin n) → (Fin n → ℝ) →L[ℝ] ℝ
    | Sum.inl true => -∑ j, P j | Sum.inl false => ∑ j, P j
    | Sum.inr (Sum.inl i) => -P i | Sum.inr (Sum.inr i) => P i
  refine hasFDerivAt_entropicProgram (-L) (glORFactors M₁ n₀ Npos) u'
    (glORObjective_eq_factors M₁ n₀ Npos L) ?_ ?_ fun v ↦ ?_
  · rintro ((_ | _) | (i | i)) <;> simp only [glORFactors, glRefCases_apply, glRefNonCases_apply,
      glAltNonCases_apply]
    exacts [hb₀.ne', ha₀.ne', (sub_pos.mpr (hAB i).2).ne', (hAB i).1.ne']
  · rintro ((_ | _) | (i | i))
    exacts [hasFDerivAt_glRefNonCases M₁ n₀ A, hasFDerivAt_glRefCases M₁ A,
      hasFDerivAt_glAltNonCases Npos A i, ContinuousLinearMap.hasFDerivAt (P i)]
  · simp only [glORFactors, u', P, Fintype.sum_sum_type, Fintype.sum_bool,
      FunLike.coe_neg, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.proj_apply, dotProduct, Pi.neg_apply, mul_neg, Finset.mul_sum]
    simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [glORGrad_def]; ring

/-- Directional derivative of `glORObjective` at any interior point $A$ equals dot product with
`glORGrad`. -/
theorem fderiv_glORObjective_apply {M₁ n₀ : ℝ} {Npos : Fin n → ℝ} (L : Fin n → ℝ)
    {A : Fin n → ℝ} (hA : A ∈ glORInterior M₁ n₀ Npos) (v : Fin n → ℝ) :
    fderiv ℝ (glORObjective M₁ n₀ Npos L) A v = glORGrad M₁ n₀ Npos L A ⬝ᵥ v := by
  rw [(hasFDerivAt_glORObjective L hA).fderiv]; simp [dotProduct]

/-- On `glORInterior`, the Jacobian of `glORGrad` at $A$ is induced by `glORHessian`. -/
theorem hasFDerivAt_glORGrad {M₁ n₀ : ℝ} {Npos : Fin n → ℝ} (L : Fin n → ℝ)
    {A : Fin n → ℝ} (hA : A ∈ glORInterior M₁ n₀ Npos) :
    HasFDerivAt (glORGrad M₁ n₀ Npos L)
      (glORHessian M₁ n₀ Npos A).mulVecLin.toContinuousLinearMap A := by
  rcases mem_glORInterior_iff.mp hA with ⟨hAB, ha₀, hb₀⟩
  let P : Fin n → (Fin n → ℝ) →L[ℝ] ℝ := fun j ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j
  have ha₀' : glRefCases M₁ A ≠ 0 := by rw [glRefCases_apply]; exact ha₀.ne'
  have hb₀' : glRefNonCases M₁ n₀ A ≠ 0 := by rw [glRefNonCases_apply]; exact hb₀.ne'
  have hd_la₀ := hasFDerivAt_comp_real (Real.hasDerivAt_log ha₀') (hasFDerivAt_glRefCases M₁ A)
  have hd_lb₀ := hasFDerivAt_comp_real (Real.hasDerivAt_log hb₀')
    (hasFDerivAt_glRefNonCases M₁ n₀ A)
  have hpi : HasFDerivAt (glORGrad M₁ n₀ Npos L) (ContinuousLinearMap.pi _) A :=
    hasFDerivAt_pi.mpr fun i : Fin n ↦ by
      have hBi : glAltNonCases Npos A i ≠ 0 := by
        rw [glAltNonCases_apply]; exact (sub_pos.mpr (hAB i).2).ne'
      have hd_lB := hasFDerivAt_comp_real (u := fun X ↦ glAltNonCases Npos X i)
        (Real.hasDerivAt_log hBi) (hasFDerivAt_glAltNonCases Npos A i)
      have hd_lA := hasFDerivAt_comp_real (u := fun X : Fin n → ℝ ↦ X i)
        (Real.hasDerivAt_log (hAB i).1.ne') (ContinuousLinearMap.hasFDerivAt (P i))
      exact (((((hasFDerivAt_const (-L i) A).fun_sub hd_la₀).fun_sub hd_lB).fun_add hd_lA).fun_add
        hd_lb₀).congr_of_eventuallyEq (.of_eq (funext fun X ↦ by rw [glORGrad_def]))
  refine hpi.congr_fderiv ?_; ext v i
  simp only [ContinuousLinearMap.pi_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, glORHessian_apply,
    FunLike.coe_add, FunLike.coe_sub, FunLike.coe_neg, FunLike.coe_smul, FunLike.coe_sum,
    FunLike.coe_zero, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.zero_apply,
    Finset.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, one_div, P]
  simp only [add_mul, ite_mul, zero_mul, mul_neg, sub_neg_eq_add, zero_add,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]; ring

/-- The closed feasible polytope `glORDomain` is compact. -/
theorem isCompact_glORDomain (M₁ n₀ : ℝ) (Npos : Fin n → ℝ) :
    IsCompact (glORDomain M₁ n₀ Npos) := by
  refine IsCompact.of_isClosed_subset isCompact_Icc ?_ fun A hA ↦
    ⟨fun i ↦ ((mem_glORDomain_iff.mp hA).1 i).1, fun i ↦ ((mem_glORDomain_iff.mp hA).1 i).2⟩
  rw [show glORDomain M₁ n₀ Npos = Set.Icc 0 Npos ∩
      ({A | 0 ≤ glRefCases M₁ A} ∩ {A | 0 ≤ glRefNonCases M₁ n₀ A}) by
    ext A; simp [glORDomain_def, Set.mem_Icc, Pi.le_def, forall_and]]
  exact isClosed_Icc.inter ((isClosed_le continuous_const (continuous_glRefCases M₁)).inter
    (isClosed_le continuous_const (continuous_glRefNonCases M₁ n₀)))

/-- The closed feasible polytope `glORDomain` is convex. -/
theorem convex_glORDomain (M₁ n₀ : ℝ) (Npos : Fin n → ℝ) : Convex ℝ (glORDomain M₁ n₀ Npos) := by
  intro A₁ hA₁ A₂ hA₂ a b ha hb hab; rw [mem_glORDomain_iff] at hA₁ hA₂ ⊢
  have hsum : (∑ i, (a • A₁ + b • A₂) i) = a * (∑ i, A₁ i) + b * (∑ i, A₂ i) := by
    simp [Finset.sum_add_distrib, Finset.mul_sum]
  refine ⟨fun i ↦ ⟨add_nonneg (mul_nonneg ha (hA₁.1 i).1) (mul_nonneg hb (hA₂.1 i).1), ?_⟩, ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * A₁ i + b * A₂ i ≤ a * Npos i + b * Npos i :=
          add_le_add (mul_le_mul_of_nonneg_left (hA₁.1 i).2 ha)
            (mul_le_mul_of_nonneg_left (hA₂.1 i).2 hb)
      _ = Npos i := by linear_combination Npos i * hab
  · rw [hsum, show M₁ - (a * ∑ i, A₁ i + b * ∑ i, A₂ i) =
      a * (M₁ - ∑ i, A₁ i) + b * (M₁ - ∑ i, A₂ i) by linear_combination M₁ * hab.symm]
    exact add_nonneg (mul_nonneg ha hA₁.2.1) (mul_nonneg hb hA₂.2.1)
  · rw [hsum, show n₀ - (M₁ - (a * ∑ i, A₁ i + b * ∑ i, A₂ i)) =
      a * (n₀ - (M₁ - ∑ i, A₁ i)) + b * (n₀ - (M₁ - ∑ i, A₂ i)) by
      linear_combination (n₀ - M₁) * hab.symm]
    exact add_nonneg (mul_nonneg ha hA₁.2.2) (mul_nonneg hb hA₂.2.2)

/-- The integrated GL odds-ratio objective `glORObjective` is continuous on $\mathbb{R}^n$. -/
theorem continuous_glORObjective (M₁ n₀ : ℝ) (Npos L : Fin n → ℝ) :
    Continuous (glORObjective M₁ n₀ Npos L) := by
  rw [funext (glORObjective_def M₁ n₀ Npos L)]
  exact ((((continuous_sum_apply fun i _ ↦ continuous_const.mul (continuous_apply i)).neg.add
    (continuous_entropicDist.comp (continuous_glRefCases M₁))).add
    (continuous_sum_apply fun i _ ↦ continuous_entropicDist.comp
      (continuous_glAltNonCases_apply Npos i))).add
    (continuous_sum_apply fun i _ ↦ continuous_entropicDist.comp (continuous_apply i))).add
    (continuous_entropicDist.comp (continuous_glRefNonCases M₁ n₀))

/-- The GL odds-ratio objective `glORObjective` is strictly convex on `glORDomain`. -/
theorem strictConvexOn_glORObjective (M₁ n₀ : ℝ) (Npos L : Fin n → ℝ) :
    StrictConvexOn ℝ (glORDomain M₁ n₀ Npos) (glORObjective M₁ n₀ Npos L) := by
  let v : (Fin n → ℝ) → Bool ⊕ Fin n → ℝ := fun X k ↦ match k with
    | Sum.inl true => glRefCases M₁ X | Sum.inl false => glRefNonCases M₁ n₀ X
    | Sum.inr i => glAltNonCases Npos X i
  refine (strictConvexOn_entropicProgram (convex_glORDomain M₁ n₀ Npos) (-L) v
    (fun X hX i ↦ ((mem_glORDomain_iff.mp hX).1 i).1)
    (fun X hX k ↦ by
      rcases k with ((_ | _) | i)
      · rw [glORDomain_def] at hX; exact hX.2.2
      · rw [glORDomain_def] at hX; exact hX.2.1
      · dsimp only [v]; rw [glAltNonCases_apply]
        exact sub_nonneg.mpr ((mem_glORDomain_iff.mp hX).1 i).2)
    (fun k X₁ X₂ a b hab ↦ by
      rcases k with ((_ | _) | i) <;> simp only [v, glRefNonCases_apply, glRefCases_apply,
        glAltNonCases_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      · linear_combination (n₀ - M₁) * hab.symm
      · linear_combination M₁ * hab.symm
      · linear_combination Npos i * hab.symm)).congr fun X _ ↦ ?_
  rw [glORObjective_def]
  simp only [v, Fintype.sum_sum_type, Fintype.sum_bool, neg_dotProduct]; ring

/-- First-order convexity inequality for `glORObjective` at any interior point $A_1$. -/
theorem glORObjective_add_dotProduct_glORGrad_le {M₁ n₀ : ℝ} {Npos : Fin n → ℝ}
    (L : Fin n → ℝ) {A₁ A₂ : Fin n → ℝ}
    (hA₁ : A₁ ∈ glORInterior M₁ n₀ Npos) (hA₂ : A₂ ∈ glORDomain M₁ n₀ Npos) :
    glORObjective M₁ n₀ Npos L A₁ + (A₂ - A₁) ⬝ᵥ glORGrad M₁ n₀ Npos L A₁ ≤
      glORObjective M₁ n₀ Npos L A₂ := by
  have hle := convexOn_add_fderiv_le (strictConvexOn_glORObjective M₁ n₀ Npos L).convexOn
    (glORInterior_subset_glORDomain hA₁) hA₂ (hasFDerivAt_glORObjective L hA₁)
  have hdot : (∑ i : Fin n, glORGrad M₁ n₀ Npos L A₁ i •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) (A₂ - A₁) =
      (A₂ - A₁) ⬝ᵥ glORGrad M₁ n₀ Npos L A₁ := by simp [dotProduct, mul_comm]
  rwa [hdot] at hle

/-- When `glORInterior` is nonempty, minimizing `glORObjective` over `glORDomain` is equivalent to
finding an interior zero of `glORGrad`. -/
theorem isMinOn_glORObjective_iff_glORGrad_eq_zero {M₁ n₀ : ℝ} {Npos : Fin n → ℝ}
    (hne : (glORInterior M₁ n₀ Npos).Nonempty) (L A : Fin n → ℝ) :
    A ∈ glORDomain M₁ n₀ Npos ∧
        IsMinOn (glORObjective M₁ n₀ Npos L) (glORDomain M₁ n₀ Npos) A ↔
      A ∈ glORInterior M₁ n₀ Npos ∧ glORGrad M₁ n₀ Npos L A = 0 := by
  refine isMinOn_entropicProgram_iff (-L) (glORFactors M₁ n₀ Npos) (convex_glORDomain M₁ n₀ Npos)
    (isOpen_glORInterior M₁ n₀ Npos) glORInterior_subset_glORDomain hne ?_ ?_ ?_
    (glORObjective_eq_factors M₁ n₀ Npos L)
    (strictConvexOn_glORObjective M₁ n₀ Npos L).convexOn
    (fun X hX ↦ hasFDerivAt_glORObjective L hX) A
  · rintro X hX ((_ | _) | (i | i))
    · rw [glORDomain_def] at hX; exact hX.2.2
    · rw [glORDomain_def] at hX; exact hX.2.1
    · simp only [glORFactors, glAltNonCases_apply]
      exact sub_nonneg.mpr ((mem_glORDomain_iff.mp hX).1 i).2
    · exact ((mem_glORDomain_iff.mp hX).1 i).1
  · intro X _; rw [glORInterior_def, Set.mem_ofPred_eq]
    refine ⟨fun h k ↦ ?_, fun h ↦ ⟨fun i ↦ ⟨h (Sum.inr (Sum.inr i)), ?_⟩,
      h (Sum.inl true), h (Sum.inl false)⟩⟩
    · rcases k with ((_ | _) | (i | i))
      exacts [h.2.2, h.2.1, by simp [glORFactors, sub_pos, (h.1 i).2], (h.1 i).1]
    · have hB := h (Sum.inr (Sum.inl i)); simp only [glORFactors, glAltNonCases_apply] at hB
      linarith
  · rintro ((_ | _) | (i | i)) X₁ X₂ t <;> simp only [glORFactors, glRefNonCases_apply,
      glRefCases_apply, glAltNonCases_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]; all_goals ring

/-- At any interior feasible point $A$, `glORGrad` vanishes iff plug-in odds ratios match
$\exp(L_i)$. -/
theorem glORGrad_eq_zero_iff_hamlingExposureRatio {M₁ n₀ : ℝ} {Npos L A : Fin n → ℝ}
    (hA : A ∈ glORInterior M₁ n₀ Npos) :
    glORGrad M₁ n₀ Npos L A = 0 ↔
      ∀ i, hamlingExposureRatio (glRefCases M₁ A) (glRefNonCases M₁ n₀ A)
        A (glAltNonCases Npos A) i = Real.exp (L i) := by
  rw [glORInterior_def] at hA; rcases hA with ⟨hAB, ha₀, hb₀⟩
  rw [funext_iff]; refine forall_congr' fun i ↦ ?_
  have hAi : 0 < A i := (hAB i).1
  have hBi : 0 < glAltNonCases Npos A i := by rw [glAltNonCases_apply]; exact sub_pos.mpr (hAB i).2
  have hrat := div_pos (mul_pos hAi hb₀) (mul_pos ha₀ hBi)
  have hlog : Real.log (A i * glRefNonCases M₁ n₀ A / (glRefCases M₁ A * glAltNonCases Npos A i)) =
      Real.log (A i) + Real.log (glRefNonCases M₁ n₀ A) -
        Real.log (glRefCases M₁ A) - Real.log (glAltNonCases Npos A i) := by
    rw [Real.log_div (mul_pos hAi hb₀).ne' (mul_pos ha₀ hBi).ne',
      Real.log_mul hAi.ne' hb₀.ne', Real.log_mul ha₀.ne' hBi.ne']; ring
  rw [Pi.zero_apply, glORGrad_def, hamlingExposureRatio_apply]
  refine ⟨fun h0 ↦ by rw [← Real.exp_log hrat]; congr 1; linarith, fun hexp ↦ ?_⟩
  have hl : Real.log (Real.exp (L i)) = L i := Real.log_exp _; rw [← hexp] at hl; linarith

/-- Whenever `glORInterior` is nonempty, `glORObjective` has a unique global minimizer on
`glORDomain`. -/
theorem glORObjective_existsUnique_minimizer_of_interior {M₁ n₀ : ℝ} {Npos : Fin n → ℝ}
    (hne : (glORInterior M₁ n₀ Npos).Nonempty) (L : Fin n → ℝ) :
    ∃! Astar, Astar ∈ glORDomain M₁ n₀ Npos ∧
      IsMinOn (glORObjective M₁ n₀ Npos L) (glORDomain M₁ n₀ Npos) Astar := by
  obtain ⟨Astar, hA_dom, hmin⟩ := (isCompact_glORDomain M₁ n₀ Npos).exists_isMinOn
    (hne.mono glORInterior_subset_glORDomain) (continuous_glORObjective M₁ n₀ Npos L).continuousOn
  exact ⟨Astar, ⟨hA_dom, hmin⟩, fun _ ⟨hdom', hmin'⟩ ↦
    eq_of_strictConvexOn_isMinOn (strictConvexOn_glORObjective M₁ n₀ Npos L)
      hdom' hmin' hA_dom hmin⟩

/-- Whenever `glORInterior` is nonempty, `glORGrad` has a unique root in `glORInterior`. -/
theorem glORGrad_existsUnique_zero_of_interior {M₁ n₀ : ℝ} {Npos : Fin n → ℝ}
    (hne : (glORInterior M₁ n₀ Npos).Nonempty) (L : Fin n → ℝ) :
    ∃! Astar, Astar ∈ glORInterior M₁ n₀ Npos ∧ glORGrad M₁ n₀ Npos L Astar = 0 := by
  simpa only [← isMinOn_glORObjective_iff_glORGrad_eq_zero hne L] using
    glORObjective_existsUnique_minimizer_of_interior hne L

/-- Any count vector $A_0 \ge 0$ with $A_0 < N_+$, $\sum_i (A_0)_i < M_1$, and $a_0(A_0) < n_0$
implies that `glORInterior` is nonempty. -/
theorem glORInterior_nonempty_of_feasible {M₁ n₀ : ℝ} {Npos A₀ : Fin n → ℝ}
    (hA₀ : ∀ i, 0 ≤ A₀ i) (hNpos : ∀ i, A₀ i < Npos i)
    (hM₁ : ∑ i, A₀ i < M₁) (hn₀ : glRefCases M₁ A₀ < n₀) :
    (glORInterior M₁ n₀ Npos).Nonempty := by
  rw [glRefCases_apply] at hn₀
  by_cases hn : n = 0
  · subst hn
    exact ⟨A₀, mem_glORInterior_iff.mpr ⟨fun i ↦ Fin.elim0 i, sub_pos.mpr hM₁, sub_pos.mpr hn₀⟩⟩
  · have hne_u : (Finset.univ : Finset (Fin n)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn))
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    let δ₁ : ℝ := Finset.univ.inf' hne_u fun i ↦ Npos i - A₀ i
    let δ₂ : ℝ := (M₁ - ∑ i, A₀ i) / (n : ℝ)
    have hδ : 0 < min δ₁ δ₂ := lt_min
      ((Finset.lt_inf'_iff hne_u).mpr fun i _ ↦ sub_pos.mpr (hNpos i))
      (div_pos (sub_pos.mpr hM₁) hn_pos)
    let ε : ℝ := min δ₁ δ₂ / 2
    have hε_pos : 0 < ε := half_pos hδ
    have hlt₁ : ε < δ₁ := lt_of_lt_of_le (half_lt_self hδ) (min_le_left _ _)
    have hlt₂ : ε < δ₂ := lt_of_lt_of_le (half_lt_self hδ) (min_le_right _ _)
    refine ⟨fun i ↦ A₀ i + ε, mem_glORInterior_iff.mpr ⟨fun i ↦ ⟨by linarith [hA₀ i],
      by linarith [Finset.inf'_le (fun j ↦ Npos j - A₀ j) (Finset.mem_univ i)]⟩, ?_, ?_⟩⟩
    · rw [show (∑ i : Fin n, (A₀ i + ε)) = (∑ i, A₀ i) + (n : ℝ) * ε by
        simp [Finset.sum_add_distrib]]
      linarith [show (n : ℝ) * ε < M₁ - ∑ i, A₀ i by
        simpa [δ₂, mul_div_cancel₀ _ hn_pos.ne'] using mul_lt_mul_of_pos_left hlt₂ hn_pos]
    · rw [show (∑ i : Fin n, (A₀ i + ε)) = (∑ i, A₀ i) + (n : ℝ) * ε by
        simp [Finset.sum_add_distrib]]
      linarith [mul_pos hn_pos hε_pos]

/-- Unique global solvability of the GL odds-ratio convex program and interior gradient system
under $A_0 \ge 0$, $A_0 < N_+$, $\sum_i (A_0)_i < M_1$, and $a_0(A_0) < n_0$. -/
theorem glORObjective_existsUnique_minimizer {M₁ n₀ : ℝ} {Npos A₀ : Fin n → ℝ}
    (hA₀ : ∀ i, 0 ≤ A₀ i) (hNpos : ∀ i, A₀ i < Npos i)
    (hM₁ : ∑ i, A₀ i < M₁) (hn₀ : glRefCases M₁ A₀ < n₀) (L : Fin n → ℝ) :
    ∃! Astar, (Astar ∈ glORDomain M₁ n₀ Npos ∧
        IsMinOn (glORObjective M₁ n₀ Npos L) (glORDomain M₁ n₀ Npos) Astar) ∧
      Astar ∈ glORInterior M₁ n₀ Npos ∧ glORGrad M₁ n₀ Npos L Astar = 0 := by
  have hne := glORInterior_nonempty_of_feasible hA₀ hNpos hM₁ hn₀
  obtain ⟨Astar, hAstar, huniq⟩ := glORObjective_existsUnique_minimizer_of_interior hne L
  exact ⟨Astar, ⟨hAstar, (isMinOn_glORObjective_iff_glORGrad_eq_zero hne L Astar).mp hAstar⟩,
    fun A' ⟨hA', _⟩ ↦ huniq A' hA'⟩

/-- In the few-controls perturbation $N = A_0 + t$ ($a_0, (A_0)_i, t > 0$), $A_0$ lies in
`glORInterior`. -/
theorem mem_glORInterior_perturbed {a₀ t : ℝ} {A₀ : Fin n → ℝ}
    (ha₀ : 0 < a₀) (hA₀ : ∀ i, 0 < A₀ i) (ht : 0 < t) :
    A₀ ∈ glORInterior (a₀ + ∑ i, A₀ i) (a₀ + t) (fun i ↦ A₀ i + t) :=
  mem_glORInterior_iff.mpr ⟨fun i ↦ ⟨hA₀ i, by linarith⟩, by linarith, by linarith⟩

/-- In the few-controls perturbation $N = A_0 + t$ ($a_0 > 0$, $A_0 \ge 0$, $t > 0$), the GL
odds-ratio convex program admits a unique interior minimizer solving `glORGrad = 0`. -/
theorem glORObjective_existsUnique_minimizer_perturbed {a₀ t : ℝ} {A₀ : Fin n → ℝ}
    (ha₀ : 0 < a₀) (hA₀ : ∀ i, 0 ≤ A₀ i) (ht : 0 < t) (L : Fin n → ℝ) :
    ∃! Astar,
      (Astar ∈ glORDomain (a₀ + ∑ i, A₀ i) (a₀ + t) (fun i ↦ A₀ i + t) ∧
        IsMinOn (glORObjective (a₀ + ∑ i, A₀ i) (a₀ + t) (fun i ↦ A₀ i + t) L)
          (glORDomain (a₀ + ∑ i, A₀ i) (a₀ + t) (fun i ↦ A₀ i + t)) Astar) ∧
      Astar ∈ glORInterior (a₀ + ∑ i, A₀ i) (a₀ + t) (fun i ↦ A₀ i + t) ∧
      glORGrad (a₀ + ∑ i, A₀ i) (a₀ + t) (fun i ↦ A₀ i + t) L Astar = 0 :=
  glORObjective_existsUnique_minimizer hA₀ (fun _ ↦ by linarith) (by linarith)
    (by rw [glRefCases_apply]; linarith) L

end GLOddsRatio

/-! ### Part 4: GL Relative-Risk Convex Entropic Program -/

section GLRelativeRisk

variable {n : ℕ}

private lemma isOpen_glRRInterior (M₁ : ℝ) : IsOpen (glRRInterior (n := n) M₁) := by
  rw [show glRRInterior (n := n) M₁ = (⋂ i : Fin n, {A | 0 < A i}) ∩ {A | 0 < glRefCases M₁ A} by
    ext A; simp [glRRInterior_def, Set.mem_iInter]]
  exact (isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)).inter
    (isOpen_lt continuous_const (continuous_glRefCases M₁))

private lemma glRRInterior_subset_glRRDomain {M₁ : ℝ} :
    glRRInterior (n := n) M₁ ⊆ glRRDomain M₁ := fun _ hA ↦ by
  rw [mem_glRRInterior_iff] at hA; exact mem_glRRDomain_iff.mpr ⟨fun i ↦ (hA.1 i).le, hA.2.le⟩

/-- The closed feasible simplex `glRRDomain` is compact. -/
theorem isCompact_glRRDomain (M₁ : ℝ) : IsCompact (glRRDomain (n := n) M₁) := by
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := fun _ ↦ M₁)) ?_
    fun A hA ↦ ⟨(mem_glRRDomain_iff.mp hA).1, fun i ↦ by
      have hle :=
        Finset.single_le_sum (fun j _ ↦ (mem_glRRDomain_iff.mp hA).1 j) (Finset.mem_univ i)
      linarith [(mem_glRRDomain_iff.mp hA).2]⟩
  rw [show glRRDomain (n := n) M₁ = (⋂ i : Fin n, {A | 0 ≤ A i}) ∩ {A | 0 ≤ glRefCases M₁ A} by
    ext A; simp [glRRDomain_def, Set.mem_iInter]]
  exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le continuous_const (continuous_glRefCases M₁))

/-- The closed feasible simplex `glRRDomain` is convex. -/
theorem convex_glRRDomain (M₁ : ℝ) : Convex ℝ (glRRDomain (n := n) M₁) := by
  intro A₁ hA₁ A₂ hA₂ a b ha hb hab; rw [mem_glRRDomain_iff] at hA₁ hA₂ ⊢
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hA₁.1 i)) (mul_nonneg hb (hA₂.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [show M₁ - (a * ∑ i, A₁ i + b * ∑ i, A₂ i) =
    a * (M₁ - ∑ i, A₁ i) + b * (M₁ - ∑ i, A₂ i) by linear_combination M₁ * hab.symm]
  exact add_nonneg (mul_nonneg ha hA₁.2) (mul_nonneg hb hA₂.2)

/-- The integrated GL relative-risk objective `glRRObjective` is continuous on $\mathbb{R}^n$. -/
theorem continuous_glRRObjective {M₁ n₀ : ℝ} (hn₀ : 0 < n₀) {Npos : Fin n → ℝ}
    (hNpos : ∀ i, 0 < Npos i) (LR : Fin n → ℝ) :
    Continuous (glRRObjective M₁ n₀ Npos LR) := by
  have hlog : ∀ A : Fin n → ℝ, glRRObjective M₁ n₀ Npos LR A =
      (∑ i, A i * (-LR i + Real.log (n₀ / Npos i))) +
        (∑ i, entropicDist (A i)) + entropicDist (glRefCases M₁ A) := fun A ↦ by
    rw [glRRObjective_def]
    simp only [dotProduct]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.log_div hn₀.ne' (hNpos i).ne']; ring
  rw [funext hlog]
  exact ((continuous_sum_apply fun i _ ↦ (continuous_apply i).mul continuous_const).add
    (continuous_sum_apply fun i _ ↦ continuous_entropicDist.comp (continuous_apply i))).add
    (continuous_entropicDist.comp (continuous_glRefCases M₁))

/-- Every sublevel set `{A ∈ glRRDomain M₁ | glRRObjective M₁ n₀ Npos LR A ≤ α}` is compact. -/
theorem isCompact_glRRObjective_sublevel {M₁ n₀ : ℝ} (hn₀ : 0 < n₀) {Npos : Fin n → ℝ}
    (hNpos : ∀ i, 0 < Npos i) (LR : Fin n → ℝ) (α : ℝ) :
    IsCompact {A ∈ glRRDomain M₁ | glRRObjective M₁ n₀ Npos LR A ≤ α} :=
  (isCompact_glRRDomain M₁).inter_right
    (isClosed_Iic.preimage (continuous_glRRObjective (M₁ := M₁) hn₀ hNpos LR))

/-- The GL relative-risk objective `glRRObjective` is strictly convex on `glRRDomain`. -/
theorem strictConvexOn_glRRObjective {M₁ n₀ : ℝ} (hn₀ : 0 < n₀) {Npos : Fin n → ℝ}
    (hNpos : ∀ i, 0 < Npos i) (LR : Fin n → ℝ) :
    StrictConvexOn ℝ (glRRDomain M₁) (glRRObjective M₁ n₀ Npos LR) := by
  let w : Fin n → ℝ := fun i ↦ -LR i + Real.log (n₀ / Npos i)
  refine (strictConvexOn_entropicProgram (convex_glRRDomain (n := n) M₁) w
    (fun X (_ : Unit) ↦ glRefCases M₁ X) (fun X hX i ↦ (mem_glRRDomain_iff.mp hX).1 i)
    (fun X hX _ ↦ by rw [glRRDomain_def] at hX; exact hX.2)
    (fun _ X₁ X₂ a b hab ↦ by
      simp only [glRefCases_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum]; linear_combination M₁ * hab.symm)).congr
    fun X _ ↦ ?_
  rw [glRRObjective_def]; simp only [dotProduct, w, Fintype.sum_unique]
  congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.log_div hn₀.ne' (hNpos i).ne']; ring

/-- On `glRRInterior`, the Fréchet derivative of `glRRObjective` represents `glRRGrad`. -/
theorem hasFDerivAt_glRRObjective {M₁ n₀ : ℝ} (hn₀ : 0 < n₀) {Npos : Fin n → ℝ}
    (hNpos : ∀ i, 0 < Npos i) (LR : Fin n → ℝ) {A : Fin n → ℝ} (hA : A ∈ glRRInterior M₁) :
    HasFDerivAt (glRRObjective M₁ n₀ Npos LR)
      (∑ i : Fin n, glRRGrad M₁ n₀ Npos LR A i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) A := by
  rcases mem_glRRInterior_iff.mp hA with ⟨hA_pos, ha₀⟩
  let P : Fin n → (Fin n → ℝ) →L[ℝ] ℝ := fun i ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i
  let w : Fin n → ℝ := fun i ↦ -LR i + Real.log (n₀ / Npos i)
  let u : (Fin n → ℝ) → Option (Fin n) → ℝ := fun X k ↦
    match k with | none => glRefCases M₁ X | some i => X i
  let u' : Option (Fin n) → (Fin n → ℝ) →L[ℝ] ℝ
    | none => -∑ j, P j | some i => P i
  refine hasFDerivAt_entropicProgram w u u'
    (fun X ↦ by
      rw [glRRObjective_def]; simp only [u, w, Fintype.sum_option, dotProduct]
      have hdot : (∑ i : Fin n, X i * (-LR i - Real.log (Npos i) + Real.log n₀)) =
          ∑ i : Fin n, (-LR i + Real.log (n₀ / Npos i)) * X i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [Real.log_div hn₀.ne' (hNpos i).ne']; ring
      rw [hdot]; ring)
    (fun k ↦ by
      rcases k with _ | i
      exacts [by dsimp only [u]; rw [glRefCases_apply]; exact ha₀.ne', (hA_pos i).ne'])
    (fun k ↦ by
      cases k
      exacts [hasFDerivAt_glRefCases M₁ A, ContinuousLinearMap.hasFDerivAt (P _)])
    fun v ↦ ?_
  simp only [u, u', w, P, Fintype.sum_option, FunLike.coe_neg,
    FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply,
    dotProduct, Pi.neg_apply, mul_neg, Finset.mul_sum]
  simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [glRRGrad_def, Real.log_div hn₀.ne' (hNpos i).ne']; ring

/-- Directional derivative of `glRRObjective` at any interior point $A$ equals dot product with
`glRRGrad`. -/
theorem fderiv_glRRObjective_apply {M₁ n₀ : ℝ} (hn₀ : 0 < n₀) {Npos : Fin n → ℝ}
    (hNpos : ∀ i, 0 < Npos i) (LR : Fin n → ℝ) {A : Fin n → ℝ} (hA : A ∈ glRRInterior M₁)
    (v : Fin n → ℝ) :
    fderiv ℝ (glRRObjective M₁ n₀ Npos LR) A v = glRRGrad M₁ n₀ Npos LR A ⬝ᵥ v := by
  rw [(hasFDerivAt_glRRObjective hn₀ hNpos LR hA).fderiv]; simp [dotProduct]

/-- Whenever $M_1 > 0$, the strictly positive interior simplex `glRRInterior` is nonempty. -/
theorem glRRInterior_nonempty {M₁ : ℝ} (hM₁ : 0 < M₁) : (glRRInterior (n := n) M₁).Nonempty := by
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  refine ⟨fun _ ↦ M₁ / ((n : ℝ) + 1), mem_glRRInterior_iff.mpr ⟨fun _ ↦ div_pos hM₁ hn1, ?_⟩⟩
  rw [show (∑ _i : Fin n, M₁ / ((n : ℝ) + 1)) = (n : ℝ) * (M₁ / ((n : ℝ) + 1)) by simp,
    show M₁ - (n : ℝ) * (M₁ / ((n : ℝ) + 1)) = M₁ / ((n : ℝ) + 1) by field_simp; ring]
  exact div_pos hM₁ hn1

/-- When $M_1 > 0$, $n_0 > 0$, and $(N_+)_i > 0$, minimizing `glRRObjective` over `glRRDomain` is
equivalent to finding an interior zero of `glRRGrad`. -/
theorem isMinOn_glRRObjective_iff_glRRGrad_eq_zero {M₁ : ℝ} (hM₁ : 0 < M₁)
    {n₀ : ℝ} (hn₀ : 0 < n₀) {Npos : Fin n → ℝ} (hNpos : ∀ i, 0 < Npos i) (LR A : Fin n → ℝ) :
    A ∈ glRRDomain M₁ ∧ IsMinOn (glRRObjective M₁ n₀ Npos LR) (glRRDomain M₁) A ↔
      A ∈ glRRInterior M₁ ∧ glRRGrad M₁ n₀ Npos LR A = 0 := by
  let w : Fin n → ℝ := fun i ↦ -LR i - Real.log (Npos i) + Real.log n₀
  let u : (Fin n → ℝ) → Option (Fin n) → ℝ := fun X k ↦
    match k with | none => glRefCases M₁ X | some i => X i
  refine isMinOn_entropicProgram_iff w u (convex_glRRDomain M₁) (isOpen_glRRInterior M₁)
    glRRInterior_subset_glRRDomain (glRRInterior_nonempty hM₁) ?_ ?_ ?_ ?_
    (strictConvexOn_glRRObjective (M₁ := M₁) hn₀ hNpos LR).convexOn
    (fun X hX ↦ hasFDerivAt_glRRObjective hn₀ hNpos LR hX) A
  · rintro X hX (_ | i); exacts [by rw [glRRDomain_def] at hX; exact hX.2,
      (mem_glRRDomain_iff.mp hX).1 i]
  · intro X _; rw [glRRInterior_def, Set.mem_ofPred_eq]
    exact ⟨fun h k ↦ by cases k; exacts [h.2, h.1 _], fun h ↦ ⟨fun i ↦ h (some i), h none⟩⟩
  · rintro (_ | i) X₁ X₂ t <;> simp only [u, glRefCases_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  · intro X; rw [glRRObjective_def]; simp only [u, w, Fintype.sum_option, dotProduct_comm]; ring

/-- For positive group totals $n_0 > 0$ and $(N_+)_i > 0$, at any `A ∈ glRRInterior M₁`,
`glRRGrad` vanishes iff plug-in relative risks match $\exp((L_R)_i)$. -/
theorem glRRGrad_eq_zero_iff_ratio {M₁ n₀ : ℝ} {Npos LR A : Fin n → ℝ}
    (hn₀ : 0 < n₀) (hNpos : ∀ i, 0 < Npos i) (hA : A ∈ glRRInterior M₁) :
    glRRGrad M₁ n₀ Npos LR A = 0 ↔
      ∀ i, A i * n₀ / (Npos i * glRefCases M₁ A) = Real.exp (LR i) := by
  rw [glRRInterior_def] at hA; rcases hA with ⟨hA_pos, ha₀⟩
  rw [funext_iff]; refine forall_congr' fun i ↦ ?_
  have hrat := div_pos (mul_pos (hA_pos i) hn₀) (mul_pos (hNpos i) ha₀)
  have hlog : Real.log (A i * n₀ / (Npos i * glRefCases M₁ A)) =
      Real.log (A i) + Real.log n₀ - Real.log (Npos i) - Real.log (glRefCases M₁ A) := by
    rw [Real.log_div (mul_pos (hA_pos i) hn₀).ne' (mul_pos (hNpos i) ha₀).ne',
      Real.log_mul (hA_pos i).ne' hn₀.ne', Real.log_mul (hNpos i).ne' ha₀.ne']; ring
  rw [Pi.zero_apply, glRRGrad_def]
  refine ⟨fun h0 ↦ by rw [← Real.exp_log hrat]; congr 1; linarith, fun hexp ↦ ?_⟩
  have hl : Real.log (Real.exp (LR i)) = LR i := Real.log_exp _; rw [← hexp] at hl; linarith

/-- Whenever $M_1 > 0$, $n_0 > 0$, and $(N_+)_i > 0$, `glRRObjective` has a unique global
minimizer on `glRRDomain`. -/
theorem glRRObjective_existsUnique_minimizer_of_pos {M₁ : ℝ} (hM₁ : 0 < M₁)
    {n₀ : ℝ} (hn₀ : 0 < n₀) {Npos : Fin n → ℝ} (hNpos : ∀ i, 0 < Npos i) (LR : Fin n → ℝ) :
    ∃! Astar, Astar ∈ glRRDomain M₁ ∧
      IsMinOn (glRRObjective M₁ n₀ Npos LR) (glRRDomain M₁) Astar := by
  obtain ⟨Astar, hA_dom, hmin⟩ := (isCompact_glRRDomain (n := n) M₁).exists_isMinOn
    ((glRRInterior_nonempty hM₁).mono glRRInterior_subset_glRRDomain)
    (continuous_glRRObjective (M₁ := M₁) hn₀ hNpos LR).continuousOn
  exact ⟨Astar, ⟨hA_dom, hmin⟩, fun _ ⟨hdom', hmin'⟩ ↦
    eq_of_strictConvexOn_isMinOn (strictConvexOn_glRRObjective (M₁ := M₁) hn₀ hNpos LR)
      hdom' hmin' hA_dom hmin⟩

/-- Whenever $M_1 > 0$, $n_0 > 0$, and $(N_+)_i > 0$, `glRRGrad` has a unique root in
`glRRInterior`. -/
theorem glRRGrad_existsUnique_zero_of_pos {M₁ : ℝ} (hM₁ : 0 < M₁)
    {n₀ : ℝ} (hn₀ : 0 < n₀) {Npos : Fin n → ℝ} (hNpos : ∀ i, 0 < Npos i) (LR : Fin n → ℝ) :
    ∃! Astar, Astar ∈ glRRInterior M₁ ∧ glRRGrad M₁ n₀ Npos LR Astar = 0 := by
  simpa only [← isMinOn_glRRObjective_iff_glRRGrad_eq_zero hM₁ hn₀ hNpos LR] using
    glRRObjective_existsUnique_minimizer_of_pos hM₁ hn₀ hNpos LR

/-- Unique global solvability of the GL relative-risk convex program and interior gradient system
whenever $A_0 \ge 0$ satisfies $\sum_i (A_0)_i < M_1$, $n_0 > 0$, and $(N_+)_i > 0$. -/
theorem glRRObjective_existsUnique_minimizer {M₁ : ℝ} {A₀ : Fin n → ℝ}
    (hA₀ : ∀ i, 0 ≤ A₀ i) (hM₁ : ∑ i, A₀ i < M₁) {n₀ : ℝ} (hn₀ : 0 < n₀)
    {Npos : Fin n → ℝ} (hNpos : ∀ i, 0 < Npos i) (LR : Fin n → ℝ) :
    ∃! Astar, (Astar ∈ glRRDomain M₁ ∧
        IsMinOn (glRRObjective M₁ n₀ Npos LR) (glRRDomain M₁) Astar) ∧
      Astar ∈ glRRInterior M₁ ∧ glRRGrad M₁ n₀ Npos LR Astar = 0 := by
  have hM₁_pos : 0 < M₁ := lt_of_le_of_lt (Finset.sum_nonneg fun i _ ↦ hA₀ i) hM₁
  obtain ⟨Astar, hAstar, huniq⟩ :=
    glRRObjective_existsUnique_minimizer_of_pos hM₁_pos hn₀ hNpos LR
  exact ⟨Astar, ⟨hAstar, (isMinOn_glRRObjective_iff_glRRGrad_eq_zero hM₁_pos hn₀ hNpos LR Astar).mp
    hAstar⟩, fun A' ⟨hA', _⟩ ↦ huniq A' hA'⟩

end GLRelativeRisk

end Papers.arxiv_2404_11678
