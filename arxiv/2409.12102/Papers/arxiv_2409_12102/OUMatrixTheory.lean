module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek Kaushik, "Cyclicity Analysis of the
   Ornstein-Uhlenbeck Process", arXiv:2409.12102v1, https://arxiv.org/abs/2409.12102. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import Papers.arxiv_2409_12102.MatrixSpectralPrelim

import PaperLib.Optimization.Control.Controllability.Gramian
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Ornstein–Uhlenbeck Stationary Covariance, Lead Matrix, and Cyclic Stability

This module formalizes the matrix-analytic results of Chapters 3 and 4 of Vivek Kaushik,
*Cyclicity Analysis of the Ornstein-Uhlenbeck Process* (`arXiv:2409.12102v1`), reusing
`Matrix.IsHurwitzStable`, `Matrix.infiniteControllabilityGramian`,
`Matrix.continuousControllabilityGramian`, and `Matrix.rowCirculant` directly.

## Main declarations

- **OU propagator, stationary covariance, and lead matrix (Theorem 3.1)**: `ouGreen`,
  `ouDiffusion`, `ouStationaryCov`, `ouLeadMatrix`,
  `ouStationaryCov_eq_infiniteControllabilityGramian`, `integrableOn_ouStationaryCov`,
  `lyapunov_ouStationaryCov`, `lyapunov_ouStationaryCov_iff`, `isSymm_ouStationaryCov`,
  `posSemidef_ouStationaryCov`, `transpose_ouLeadMatrix`, `posDef_ouDiffusion_of_isUnit`,
  `posDef_ouStationaryCov_of_isUnit`, `posDef_continuousControllabilityGramian_of_isUnit`.
- **Foster–Lyapunov matrix core (Theorem 3.6)**: `existsUnique_fosterLyapunov_matrix`,
  `fosterLyapunov_drift_le`.
- **Cyclic OU stability, spectral formulas, and matrix asymptotics (Theorems 4.1–4.2)**:
  `isHurwitzStable_neg_rowCirculant_iff`, `map_ofReal_ouStationaryCov_rowCirculant`,
  `map_ofReal_ouLeadMatrix_rowCirculant`, `perturbedCirculantFriction`,
  `isHurwitzStable_neg_perturbedCirculantFriction`, `IsMatrixBigOAtTop`,
  `IsMatrixBigOZeroRight`.

## Source correspondence

Corresponds to `arXiv:2409.12102v1`:
- `Chapter3/ch3-ouprocess.tex` (`\label{thm: OU Process Stationary Covariance Matrix Explicit
  Formula}`, Foster–Lyapunov identity in `\label{thm: OU Process Ergodicity}`, and
  `\label{eq: OU Process Lead Matrix}`).
- `Chapter4/ch4-cyclicouprocess.tex` (`\label{thm: Cyclic OU Process Friction Matrix Stability
  Condition}`, `\label{thm: Cyclic OU Process Lead Matrix Explicit Formula}`, eq. (4.4), and
  asymptotic matrix big-O notation).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2409_12102

open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace Matrix
open Filter Matrix MeasureTheory Topology

/-! ### 1. OU Propagator, Stationary Covariance, Lead Matrix, and Foster–Lyapunov Identity -/

section OUStationaryAndLead

open scoped Matrix.Norms.L2Operator MatrixOrder

/-- The Ornstein–Uhlenbeck Green's function (propagator) `G(t) = exp (-t • B)`. -/
def ouGreen {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  NormedSpace.exp ((-t) • B)

/-- Definitional unfolding of `ouGreen`. -/
theorem ouGreen_def {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) :
    ouGreen B t = NormedSpace.exp ((-t) • B) := rfl

@[simp, grind =]
theorem ouGreen_zero {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) : ouGreen B 0 = 1 := by
  simp [ouGreen_def]

/-- The Ornstein–Uhlenbeck diffusion matrix `D = (1 / 2) • (Σ * Σᵀ)`. -/
def ouDiffusion {N M : ℕ} (S : Matrix (Fin N) (Fin M) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (1 / 2 : ℝ) • (S * Sᵀ)

/-- Definitional unfolding of `ouDiffusion`. -/
theorem ouDiffusion_def {N M : ℕ} (S : Matrix (Fin N) (Fin M) ℝ) :
    ouDiffusion S = (1 / 2 : ℝ) • (S * Sᵀ) := rfl

@[simp, grind =]
theorem transpose_ouDiffusion {N M : ℕ} (S : Matrix (Fin N) (Fin M) ℝ) :
    (ouDiffusion S)ᵀ = ouDiffusion S := by
  simp [ouDiffusion_def, Matrix.transpose_mul]

/-- The Ornstein–Uhlenbeck diffusion matrix `ouDiffusion S` is symmetric. -/
theorem isSymm_ouDiffusion {N M : ℕ} (S : Matrix (Fin N) (Fin M) ℝ) :
    (ouDiffusion S).IsSymm :=
  transpose_ouDiffusion S

/-- The Ornstein–Uhlenbeck diffusion matrix `ouDiffusion S` is positive semidefinite. -/
theorem posSemidef_ouDiffusion {N M : ℕ} (S : Matrix (Fin N) (Fin M) ℝ) :
    (ouDiffusion S).PosSemidef := by
  rw [ouDiffusion_def]
  exact (Matrix.posSemidef_self_mul_conjTranspose S).smul (by norm_num)

/-- The Ornstein–Uhlenbeck stationary covariance matrix
`S = 2 • ∫ t in Ioi 0, G(t) * D * G(t)ᵀ`. -/
def ouStationaryCov {N M : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) (S : Matrix (Fin N) (Fin M) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  (2 : ℝ) • ∫ t in Set.Ioi (0 : ℝ), ouGreen B t * ouDiffusion S * (ouGreen B t)ᵀ

/-- Definitional unfolding of `ouStationaryCov`. -/
theorem ouStationaryCov_def {N M : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    (S : Matrix (Fin N) (Fin M) ℝ) :
    ouStationaryCov B S =
      (2 : ℝ) • ∫ t in Set.Ioi (0 : ℝ), ouGreen B t * ouDiffusion S * (ouGreen B t)ᵀ := rfl

/-- The Ornstein–Uhlenbeck lead matrix `Q = (1 / 2) • (B * S - S * Bᵀ)`. -/
def ouLeadMatrix {N M : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) (S : Matrix (Fin N) (Fin M) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  (1 / 2 : ℝ) • (B * ouStationaryCov B S - ouStationaryCov B S * Bᵀ)

/-- Definitional unfolding of `ouLeadMatrix`. -/
theorem ouLeadMatrix_def {N M : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    (S : Matrix (Fin N) (Fin M) ℝ) :
    ouLeadMatrix B S = (1 / 2 : ℝ) • (B * ouStationaryCov B S - ouStationaryCov B S * Bᵀ) := rfl

/-- Exact bridge between `ouStationaryCov` and `Matrix.infiniteControllabilityGramian`:
`ouStationaryCov B Σ = infiniteControllabilityGramian (-B) Σ`. -/
theorem ouStationaryCov_eq_infiniteControllabilityGramian {N M : ℕ}
    (B : Matrix (Fin N) (Fin N) ℝ) (S : Matrix (Fin N) (Fin M) ℝ) :
    ouStationaryCov B S = Matrix.infiniteControllabilityGramian (-B) S := by
  rw [ouStationaryCov_def, Matrix.infiniteControllabilityGramian_def, integral_Ici_eq_integral_Ioi,
    ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [ouGreen_def, ouDiffusion_def, ← Matrix.exp_transpose, Matrix.transpose_smul,
    neg_smul, ← smul_neg, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  norm_num

/-- Under `(-B).IsHurwitzStable`, the integrand
`t ↦ (2 : ℝ) • (ouGreen B t * ouDiffusion Σ * (ouGreen B t)ᵀ)` is Bochner integrable on
`Set.Ioi 0`. -/
theorem integrableOn_ouStationaryCov {N M : ℕ} {B : Matrix (Fin N) (Fin N) ℝ}
    (hB : (-B).IsHurwitzStable) (S : Matrix (Fin N) (Fin M) ℝ) :
    IntegrableOn (fun t : ℝ ↦ (2 : ℝ) • (ouGreen B t * ouDiffusion S * (ouGreen B t)ᵀ))
      (Set.Ioi (0 : ℝ)) := by
  have h1 := (hB.integrableOn_exp_smul_mul_exp_smul_transpose (S * Sᵀ)).mono_set
    Set.Ioi_subset_Ici_self
  refine h1.congr_fun ?_ measurableSet_Ioi
  intro t _
  dsimp only
  rw [ouGreen_def, ouDiffusion_def, ← Matrix.exp_transpose, Matrix.transpose_smul,
    neg_smul, ← smul_neg, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  norm_num

/-- Continuous-time Lyapunov equation for the Ornstein–Uhlenbeck stationary covariance: if
`(-B).IsHurwitzStable`, then
`B * ouStationaryCov B S + ouStationaryCov B S * Bᵀ = (2 : ℝ) • ouDiffusion S`. -/
theorem lyapunov_ouStationaryCov {N M : ℕ} {B : Matrix (Fin N) (Fin N) ℝ}
    (hB : (-B).IsHurwitzStable) (S : Matrix (Fin N) (Fin M) ℝ) :
    B * ouStationaryCov B S + ouStationaryCov B S * Bᵀ = (2 : ℝ) • ouDiffusion S := by
  rw [ouStationaryCov_eq_infiniteControllabilityGramian]
  have hlyap := hB.mul_infiniteControllabilityGramian_add_mul_transpose S
  have hneg := congrArg (- ·) hlyap
  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.transpose_neg, neg_add_rev, neg_neg] at hneg
  rw [add_comm] at hneg
  rw [hneg, ouDiffusion_def, smul_smul]
  norm_num

/-- Uniqueness of the Ornstein–Uhlenbeck Lyapunov solution: under `(-B).IsHurwitzStable`, a matrix
`X` satisfies `B * X + X * Bᵀ = (2 : ℝ) • ouDiffusion S` if and only if
`X = ouStationaryCov B S`. -/
theorem lyapunov_ouStationaryCov_iff {N M : ℕ} {B : Matrix (Fin N) (Fin N) ℝ}
    (hB : (-B).IsHurwitzStable) (S : Matrix (Fin N) (Fin M) ℝ) (X : Matrix (Fin N) (Fin N) ℝ) :
    B * X + X * Bᵀ = (2 : ℝ) • ouDiffusion S ↔ X = ouStationaryCov B S := by
  constructor
  · intro hX
    rw [ouStationaryCov_eq_infiniteControllabilityGramian]
    refine hB.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq ?_
    have hD : (2 : ℝ) • ouDiffusion S = S * Sᵀ := by
      rw [ouDiffusion_def, smul_smul]; norm_num
    rw [Matrix.neg_mul, Matrix.transpose_neg, Matrix.mul_neg, ← neg_add, hX, hD]
  · rintro rfl
    exact lyapunov_ouStationaryCov hB S

/-- Symmetry of the OU stationary covariance matrix `ouStationaryCov B S`. -/
theorem isSymm_ouStationaryCov {N M : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    (S : Matrix (Fin N) (Fin M) ℝ) :
    (ouStationaryCov B S).IsSymm := by
  rw [ouStationaryCov_eq_infiniteControllabilityGramian]
  exact Matrix.isSymm_infiniteControllabilityGramian (-B) S

/-- The Ornstein–Uhlenbeck stationary covariance matrix `ouStationaryCov B S` is positive
semidefinite. -/
theorem posSemidef_ouStationaryCov {N M : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    (S : Matrix (Fin N) (Fin M) ℝ) :
    (ouStationaryCov B S).PosSemidef := by
  rw [ouStationaryCov_eq_infiniteControllabilityGramian]
  exact Matrix.posSemidef_infiniteControllabilityGramian (-B) S

/-- The OU lead matrix `ouLeadMatrix B Σ` is skew-symmetric: `Qᵀ = -Q`. -/
@[simp, grind =]
theorem transpose_ouLeadMatrix {N M : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    (S : Matrix (Fin N) (Fin M) ℝ) :
    (ouLeadMatrix B S)ᵀ = -ouLeadMatrix B S := by
  have hS : (ouStationaryCov B S)ᵀ = ouStationaryCov B S := isSymm_ouStationaryCov B S
  rw [ouLeadMatrix_def, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hS, ← smul_neg, neg_sub]

/-- When `ouDiffusion Σ` is invertible, it is positive definite. -/
theorem posDef_ouDiffusion_of_isUnit {N M : ℕ} {S : Matrix (Fin N) (Fin M) ℝ}
    (hD : IsUnit (ouDiffusion S)) :
    (ouDiffusion S).PosDef :=
  (posSemidef_ouDiffusion S).posDef_iff_isUnit.mpr hD

private lemma isControllable_of_isUnit_mul_transpose {N M : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) {S : Matrix (Fin N) (Fin M) ℝ}
    (hD : IsUnit (ouDiffusion S)) :
    A.IsControllable S := by
  rw [Matrix.isControllable_iff_isObservable_transpose, Matrix.isObservable_iff_forall_eq_zero]
  intro v hv
  have h0 : Sᵀ *ᵥ v = 0 := by simpa [pow_zero, Matrix.mul_one] using hv 0
  have hDv : ouDiffusion S *ᵥ v = 0 := by
    rw [ouDiffusion_def, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero,
      smul_zero]
  exact Matrix.eq_zero_of_mulVec_eq_zero
    ((Matrix.isUnit_iff_isUnit_det _).mp hD |>.ne_zero) hDv

/-- When `(-B).IsHurwitzStable` and `ouDiffusion Σ` is invertible, `ouStationaryCov B Σ` is
positive definite. -/
theorem posDef_ouStationaryCov_of_isUnit {N M : ℕ}
    {B : Matrix (Fin N) (Fin N) ℝ} (hB : (-B).IsHurwitzStable)
    {S : Matrix (Fin N) (Fin M) ℝ} (hD : IsUnit (ouDiffusion S)) :
    (ouStationaryCov B S).PosDef := by
  rw [ouStationaryCov_eq_infiniteControllabilityGramian]
  exact hB.posDef_infiniteControllabilityGramian (isControllable_of_isUnit_mul_transpose (-B) hD)

/-- When `ouDiffusion Σ` is invertible, the finite-horizon controllability Gramian
`continuousControllabilityGramian (-B) Σ t` is positive definite for every `t > 0`. -/
theorem posDef_continuousControllabilityGramian_of_isUnit {N M : ℕ}
    (B : Matrix (Fin N) (Fin N) ℝ) {S : Matrix (Fin N) (Fin M) ℝ}
    (hD : IsUnit (ouDiffusion S)) {t : ℝ} (ht : 0 < t) :
    (Matrix.continuousControllabilityGramian (-B) S t).PosDef :=
  (isControllable_of_isUnit_mul_transpose (-B) hD).posDef_continuousControllabilityGramian ht

/-- Existence and uniqueness of the positive-definite Foster–Lyapunov matrix: for `[NeZero N]` and
`hB : (-B).IsHurwitzStable`, there exists a unique matrix `P` solving `Bᵀ * P + P * B = 1` with
`P.PosDef` and `0 < P.trace`. -/
theorem existsUnique_fosterLyapunov_matrix {N : ℕ} [NeZero N]
    {B : Matrix (Fin N) (Fin N) ℝ} (hB : (-B).IsHurwitzStable) :
    ∃! P : Matrix (Fin N) (Fin N) ℝ,
      Bᵀ * P + P * B = 1 ∧ P.PosDef ∧ 0 < P.trace := by
  have hBt : (-Bᵀ).IsHurwitzStable := by
    rw [← Matrix.transpose_neg]
    exact hB.transpose
  obtain ⟨P, hP_eq, hP_uniq⟩ :=
    hBt.existsUnique_mul_add_mul_transpose_eq_neg_mul_transpose (1 : Matrix (Fin N) (Fin N) ℝ)
  have hP_gram : P = Matrix.infiniteControllabilityGramian (-Bᵀ) (1 : Matrix (Fin N) (Fin N) ℝ) :=
    hBt.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq hP_eq
  have hP_posDef : P.PosDef := by
    rw [hP_gram]
    refine hBt.posDef_infiniteControllabilityGramian ?_
    rw [Matrix.isControllable_iff_isObservable_transpose, Matrix.isObservable_iff_forall_eq_zero]
    intro v hv
    have h0 : (1 : Matrix (Fin N) (Fin N) ℝ)ᵀ *ᵥ v = 0 := by
      simpa [pow_zero, Matrix.mul_one] using hv 0
    simpa using h0
  have hP_eq' : Bᵀ * P + P * B = 1 := by
    have hneg := congrArg (- ·) hP_eq
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.transpose_neg, Matrix.transpose_one,
      Matrix.mul_one, neg_add_rev, neg_neg] at hneg
    rwa [add_comm] at hneg
  refine ⟨P, ⟨hP_eq', hP_posDef, hP_posDef.trace_pos⟩, ?_⟩
  intro P' ⟨hP'_eq, _, _⟩
  refine hP_uniq P' ?_
  change -Bᵀ * P' + P' * (-Bᵀ)ᵀ = -(1 * 1ᵀ)
  rw [Matrix.neg_mul, Matrix.transpose_neg, Matrix.transpose_transpose, Matrix.mul_neg, ← neg_add,
    hP'_eq, Matrix.transpose_one, Matrix.mul_one]

/-- Trace bound for real positive-semidefinite matrices:
`(P * D).trace ≤ P.trace * D.trace`. -/
private lemma posSemidef_trace_mul_le_trace_mul_trace {N : ℕ} {P D : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.PosSemidef) (hD : D.PosSemidef) :
    (P * D).trace ≤ P.trace * D.trace := by
  have hdiff : (P.trace • (1 : Matrix (Fin N) (Fin N) ℝ) - P).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, star_trivial,
        Matrix.conjTranspose_one, hP.isHermitian.eq]
    · rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, sub_nonneg]
      let hH := hP.isHermitian
      have heig_le : ∀ i : Fin N, hH.eigenvalues i ≤ P.trace := fun i ↦ by
        rw [hH.trace_eq_sum_eigenvalues]
        exact Finset.single_le_sum (fun j _ ↦ hP.eigenvalues_nonneg j) (Finset.mem_univ i)
      let U : Matrix (Fin N) (Fin N) ℝ := hH.eigenvectorUnitary
      have hspec := hH.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hspec
      change P = U * diagonal hH.eigenvalues * Uᵀ at hspec
      let w : Fin N → ℝ := Uᵀ *ᵥ v
      have hw_norm : w ⬝ᵥ w = v ⬝ᵥ v := by
        have hUU : U * Uᵀ = 1 := by
          simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
            using Unitary.coe_mul_star_self hH.eigenvectorUnitary
        calc w ⬝ᵥ w = (v ᵥ* U) ⬝ᵥ (Uᵀ *ᵥ v) := by
                change (Uᵀ *ᵥ v) ⬝ᵥ (Uᵀ *ᵥ v) = _
                conv_lhs => arg 1; rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
          _ = v ⬝ᵥ ((U * Uᵀ) *ᵥ v) := by rw [← dotProduct_mulVec, Matrix.mulVec_mulVec]
          _ = v ⬝ᵥ v := by rw [hUU, Matrix.one_mulVec]
      have hquad : v ⬝ᵥ (P *ᵥ v) = ∑ i : Fin N, hH.eigenvalues i * (w i) ^ 2 := by
        conv_lhs => rw [hspec]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          dotProduct_mulVec, ← Matrix.mulVec_transpose]
        change w ⬝ᵥ (diagonal hH.eigenvalues *ᵥ w) = _
        simp only [dotProduct, Matrix.mulVec_diagonal]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hquad, ← hw_norm, dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [mul_comm (w i) (w i), ← sq]
      exact mul_le_mul_of_nonneg_right (heig_le i) (sq_nonneg _)
  have htr_nn : 0 ≤ ((P.trace • (1 : Matrix (Fin N) (Fin N) ℝ) - P) * D).trace := by
    have hDsq : CFC.sqrt D * (CFC.sqrt D)ᵀ = D := hD.sqrt_mul_transpose_sqrt
    have htr : ((P.trace • (1 : Matrix (Fin N) (Fin N) ℝ) - P) * D).trace =
        ((CFC.sqrt D)ᵀ * (P.trace • (1 : Matrix (Fin N) (Fin N) ℝ) - P) * CFC.sqrt D).trace := by
      conv_lhs => rw [← hDsq]
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm _ (CFC.sqrt D)ᵀ, Matrix.mul_assoc]
    have hpsd_conj :
        ((CFC.sqrt D)ᵀ *
          (P.trace • (1 : Matrix (Fin N) (Fin N) ℝ) - P) * CFC.sqrt D).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hdiff.conjTranspose_mul_mul_same (CFC.sqrt D)
    rw [htr]
    exact Finset.sum_nonneg fun i _ ↦ hpsd_conj.diag_nonneg
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, sub_nonneg] at htr_nn
  exact htr_nn

/-- Foster–Lyapunov quadratic drift inequality: for `[NeZero N]`, `hB : (-B).IsHurwitzStable`,
`hP_eq : Bᵀ * P + P * B = 1`, and `hD : IsUnit (ouDiffusion S)`, we have `P.PosDef`,
`0 < P.trace`, `0 < (ouDiffusion S).trace`, `-P.trace * (ouDiffusion S).trace < 0`, and for every
`z : EuclideanSpace ℝ (Fin N)` with `√(3 * P.trace * (ouDiffusion S).trace) ≤ ‖z‖`,
`-(2 • (P *ᵥ z.ofLp)) ⬝ᵥ (B *ᵥ z.ofLp) + (2 • P * ouDiffusion S).trace ≤
  -P.trace * (ouDiffusion S).trace`. -/
theorem fosterLyapunov_drift_le {N M : ℕ} [NeZero N]
    {B P : Matrix (Fin N) (Fin N) ℝ} (hB : (-B).IsHurwitzStable)
    (hP_eq : Bᵀ * P + P * B = 1) (S : Matrix (Fin N) (Fin M) ℝ)
    (hD : IsUnit (ouDiffusion S)) :
    P.PosDef ∧ 0 < P.trace ∧ 0 < (ouDiffusion S).trace ∧
      -P.trace * (ouDiffusion S).trace < 0 ∧
      ∀ z : EuclideanSpace ℝ (Fin N),
        Real.sqrt (3 * P.trace * (ouDiffusion S).trace) ≤ ‖z‖ →
        -((2 : ℝ) • (P *ᵥ z.ofLp)) ⬝ᵥ (B *ᵥ z.ofLp) + ((2 : ℝ) • P * ouDiffusion S).trace ≤
          -P.trace * (ouDiffusion S).trace := by
  obtain ⟨P₀, ⟨hP₀_eq, hP₀_pd, hP₀_tr⟩, _⟩ := existsUnique_fosterLyapunov_matrix hB
  have hBt : (-Bᵀ).IsHurwitzStable := by rw [← Matrix.transpose_neg]; exact hB.transpose
  have hPP₀ : P = P₀ := hBt.eq_of_mul_add_mul_transpose_eq <| by
    rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.transpose_neg, Matrix.transpose_transpose,
      Matrix.mul_neg, Matrix.mul_neg, ← neg_add, ← neg_add, hP_eq, hP₀_eq]
  rw [hPP₀]
  have hD_pd : (ouDiffusion S).PosDef := posDef_ouDiffusion_of_isUnit hD
  have hD_tr : 0 < (ouDiffusion S).trace := hD_pd.trace_pos
  have hneg : -P₀.trace * (ouDiffusion S).trace < 0 := by nlinarith
  refine ⟨hP₀_pd, hP₀_tr, hD_tr, hneg, fun z hz ↦ ?_⟩
  have hquad : -((2 : ℝ) • (P₀ *ᵥ z.ofLp)) ⬝ᵥ (B *ᵥ z.ofLp) = -(z.ofLp ⬝ᵥ z.ofLp) := by
    have hsym : P₀ᵀ = P₀ := hP₀_pd.isHermitian.eq
    rw [neg_dotProduct]
    congr 1
    calc ((2 : ℝ) • (P₀ *ᵥ z.ofLp)) ⬝ᵥ (B *ᵥ z.ofLp)
        = 2 * ((P₀ *ᵥ z.ofLp) ⬝ᵥ (B *ᵥ z.ofLp)) := by rw [smul_dotProduct, smul_eq_mul]
      _ = 2 * ((z.ofLp ᵥ* P₀ᵀ) ⬝ᵥ (B *ᵥ z.ofLp)) := by rw [← Matrix.vecMul_transpose]
      _ = 2 * (z.ofLp ⬝ᵥ (P₀ᵀ *ᵥ (B *ᵥ z.ofLp))) := by rw [← Matrix.dotProduct_mulVec]
      _ = 2 * (z.ofLp ⬝ᵥ ((P₀ * B) *ᵥ z.ofLp)) := by rw [Matrix.mulVec_mulVec, hsym]
      _ = z.ofLp ⬝ᵥ ((P₀ * B + (P₀ * B)ᵀ) *ᵥ z.ofLp) := by
            rw [Matrix.add_mulVec, dotProduct_add, dotProduct_mulVec, ← Matrix.mulVec_transpose,
              dotProduct_comm _ z.ofLp, two_mul]
      _ = z.ofLp ⬝ᵥ ((Bᵀ * P₀ + P₀ * B) *ᵥ z.ofLp) := by
            rw [Matrix.transpose_mul, hsym, add_comm]
      _ = z.ofLp ⬝ᵥ z.ofLp := by rw [hP₀_eq, Matrix.one_mulVec]
  have hnorm_sq : 3 * P₀.trace * (ouDiffusion S).trace ≤ z.ofLp ⬝ᵥ z.ofLp := by
    have h1 : 3 * P₀.trace * (ouDiffusion S).trace ≤ ‖z‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hz 2
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have h2 : ‖z‖ ^ 2 = z.ofLp ⬝ᵥ z.ofLp := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
    linarith
  have htr_le : ((2 : ℝ) • P₀ * ouDiffusion S).trace ≤ 2 * (P₀.trace * (ouDiffusion S).trace) := by
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have hle := posSemidef_trace_mul_le_trace_mul_trace hP₀_pd.posSemidef hD_pd.posSemidef
    linarith
  linarith

end OUStationaryAndLead

/-! ### 2. Cyclic OU Stability, Explicit Spectral Formula, and Matrix Big-O -/

section CyclicOU

private lemma neg_rowCirculant_mulVec_circulantMode {N : ℕ} [NeZero N] (b : Fin N → ℝ) (n : Fin N) :
    (-(rowCirculant b)).map (algebraMap ℝ ℂ) *ᵥ circulantMode N n =
      (-circulantEigenvalue (Complex.ofReal ∘ b) n) • circulantMode N n := by
  have hmap : (-(rowCirculant b)).map (algebraMap ℝ ℂ) = -rowCirculant (Complex.ofReal ∘ b) := by
    ext i j; simp [rowCirculant_apply]
  rw [hmap, Matrix.neg_mulVec, rowCirculant_mulVec_circulantMode, neg_smul]

private lemma circulantMode_ne_zero {N : ℕ} [NeZero N] (n : Fin N) : circulantMode N n ≠ 0 := by
  intro h0
  have h1 := congrFun h0 0
  have hN : (Real.sqrt N : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos N)))
  simp [circulantMode_apply, hN] at h1

/-- Hurwitz stability characterization for negated circulant friction matrices (Theorem 4.1): for
`[NeZero N]` and `b : Fin N → ℝ` with `b p ≤ 0` for `p ≠ 0`, `(-(rowCirculant b)).IsHurwitzStable`
holds if and only if `-∑ p ∈ Finset.univ.erase 0, b p < b 0`. -/
theorem isHurwitzStable_neg_rowCirculant_iff {N : ℕ} [NeZero N] {b : Fin N → ℝ}
    (hb : ∀ p : Fin N, p ≠ 0 → b p ≤ 0) :
    (-(rowCirculant b)).IsHurwitzStable ↔ -∑ p ∈ Finset.univ.erase 0, b p < b 0 := by
  have hre : ∀ n : Fin N, (-circulantEigenvalue (Complex.ofReal ∘ b) n).re =
      -(b 0 + ∑ p ∈ Finset.univ.erase 0,
          b p * Real.cos (2 * Real.pi * (n : ℕ) * (p : ℕ) / N)) := fun n ↦ by
    rw [Complex.neg_re, circulantEigenvalue_def, Complex.re_sum,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin N))]
    simp only [Function.comp_apply, Fin.val_zero, pow_zero, mul_one, Complex.ofReal_re]
    congr 2
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [fourierRoot_def, ← Complex.exp_nat_mul,
      show ((p : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (n : ℕ) / N) =
        ((2 * Real.pi * (n : ℕ) * (p : ℕ) / N : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  constructor
  · intro hhurwitz
    have hlt := (Matrix.isHurwitzStable_iff_forall_eigenvector (-(rowCirculant b))).mp hhurwitz
      (-circulantEigenvalue (Complex.ofReal ∘ b) 0) (circulantMode N 0)
      (circulantMode_ne_zero 0) (neg_rowCirculant_mulVec_circulantMode b 0)
    have hre0 := hre 0
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero,
      mul_one] at hre0
    rw [hre0, neg_lt_zero] at hlt; linarith
  · intro hsum_lt
    rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
    intro z v hv heig_v
    let vE : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 v
    have hv_ne0 : vE ≠ 0 := fun h0 ↦ hv (congrArg WithLp.ofLp h0)
    have hv_decomp : v = ∑ n : Fin N, (circulantModeBasis N).repr vE n • circulantMode N n := by
      simpa only [vE, WithLp.ofLp_sum, WithLp.ofLp_smul, coe_circulantModeBasis,
        circulantModeEuclidean_ofLp, WithLp.ofLp_toLp, OrthonormalBasis.repr_apply_apply] using
        (congrArg WithLp.ofLp ((circulantModeBasis N).sum_repr' vE)).symm
    obtain ⟨n₀, hn₀⟩ : ∃ n : Fin N, (circulantModeBasis N).repr vE n ≠ 0 := by
      by_contra hall; push Not at hall
      exact hv_ne0 ((circulantModeBasis N).repr.injective (by ext n; simpa using hall n))
    have hmv_decomp : (-(rowCirculant b)).map (algebraMap ℝ ℂ) *ᵥ v =
        ∑ n : Fin N, (-circulantEigenvalue (Complex.ofReal ∘ b) n *
          (circulantModeBasis N).repr vE n) • circulantMode N n := by
      conv_lhs => rw [hv_decomp]
      rw [Matrix.mulVec_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by
        rw [Matrix.mulVec_smul, neg_rowCirculant_mulVec_circulantMode, smul_smul, mul_comm]
    have heig_rhs :
        z • v = ∑ n : Fin N, (z * (circulantModeBasis N).repr vE n) • circulantMode N n := by
      conv_lhs => rw [hv_decomp]
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by rw [smul_smul]
    have hdot_lhs := congrArg (star (circulantMode N n₀) ⬝ᵥ ·)
      (hmv_decomp.symm.trans (heig_v.trans heig_rhs))
    have hdot_sum : ∀ f : Fin N → ℂ,
        star (circulantMode N n₀) ⬝ᵥ ∑ n : Fin N, f n • circulantMode N n = f n₀ := fun f ↦ by
      rw [dotProduct_sum]
      have hterm : ∀ n : Fin N, star (circulantMode N n₀) ⬝ᵥ (f n • circulantMode N n) =
          if n = n₀ then f n₀ else 0 := fun n ↦ by
        rw [dotProduct_smul, star_circulantMode_dotProduct, smul_eq_mul]
        by_cases hnn₀ : n = n₀
        · subst hnn₀; simp
        · simp [hnn₀, Ne.symm hnn₀]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hdot_sum, hdot_sum] at hdot_lhs
    rw [(mul_right_cancel₀ hn₀ hdot_lhs).symm, hre n₀, neg_lt_zero]
    have hsum_le : ∑ p ∈ Finset.univ.erase 0, b p ≤
        ∑ p ∈ Finset.univ.erase 0, b p * Real.cos (2 * Real.pi * (n₀ : ℕ) * (p : ℕ) / N) := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hcos := mul_le_mul_of_nonneg_left
        (Real.cos_le_one (2 * Real.pi * (n₀ : ℕ) * (p : ℕ) / N))
        (neg_nonneg.mpr (hb p (Finset.mem_erase.mp hp).1))
      linarith
    linarith

private lemma neg_circulantEigenvalue_re_lt_zero_of_isHurwitzStable {N : ℕ} [NeZero N]
    {b : Fin N → ℝ} (hB : (-(rowCirculant b)).IsHurwitzStable) (n : Fin N) :
    0 < (circulantEigenvalue (Complex.ofReal ∘ b) n).re := by
  have hlt := (Matrix.isHurwitzStable_iff_forall_eigenvector (-(rowCirculant b))).mp hB
    (-circulantEigenvalue (Complex.ofReal ∘ b) n) (circulantMode N n)
    (circulantMode_ne_zero n) (neg_rowCirculant_mulVec_circulantMode b n)
  simpa [Complex.neg_re, neg_lt_zero] using hlt

private lemma circulantEigenvalue_add_ne_zero {N : ℕ} [NeZero N] {b : Fin N → ℝ}
    (hB : (-(rowCirculant b)).IsHurwitzStable) (m n : Fin N) :
    circulantEigenvalue (Complex.ofReal ∘ b) m +
      circulantEigenvalue (Complex.ofReal ∘ b) n ≠ 0 := fun h0 ↦ by
  have hre := congrArg Complex.re h0
  rw [Complex.add_re, Complex.zero_re] at hre
  linarith [neg_circulantEigenvalue_re_lt_zero_of_isHurwitzStable hB m,
    neg_circulantEigenvalue_re_lt_zero_of_isHurwitzStable hB n]

private lemma circulantProj_mul {N : ℕ} [NeZero N] (m n : Fin N) :
    Matrix.vecMulVec (circulantMode N m) (circulantMode N (-m)) *
      Matrix.vecMulVec (circulantMode N n) (circulantMode N (-n)) =
      if m = n then Matrix.vecMulVec (circulantMode N m) (circulantMode N (-m)) else 0 := by
  rw [Matrix.vecMulVec_mul_vecMulVec, ← star_circulantMode, star_circulantMode_dotProduct]
  split_ifs with hmn
  · subst hmn; simp [star_circulantMode]
  · simp

private lemma rowCirculant_mul_circulantProj {N : ℕ} [NeZero N] (b : Fin N → ℝ) (m : Fin N) :
    rowCirculant (Complex.ofReal ∘ b) *
        Matrix.vecMulVec (circulantMode N m) (circulantMode N (-m)) =
      circulantEigenvalue (Complex.ofReal ∘ b) m •
        Matrix.vecMulVec (circulantMode N m) (circulantMode N (-m)) := by
  have hspec := rowCirculant_pow_eq_sum (Complex.ofReal ∘ b) 1
  rw [pow_one] at hspec
  rw [hspec, Finset.sum_mul]
  have hterm : ∀ k : Fin N,
      ((circulantEigenvalue (Complex.ofReal ∘ b) k) ^ 1 •
          Matrix.vecMulVec (circulantMode N k) (circulantMode N (-k))) *
        Matrix.vecMulVec (circulantMode N m) (circulantMode N (-m)) =
      if k = m then
        circulantEigenvalue (Complex.ofReal ∘ b) m •
          Matrix.vecMulVec (circulantMode N m) (circulantMode N (-m))
      else 0 := fun k ↦ by
    rw [pow_one, Matrix.smul_mul, circulantProj_mul]
    split_ifs with hkm
    · subst hkm; rfl
    · simp
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma circulantProj_neg_mul_transpose {N : ℕ} [NeZero N] (b : Fin N → ℝ) (n : Fin N) :
    Matrix.vecMulVec (circulantMode N (-n)) (circulantMode N n) *
        (rowCirculant (Complex.ofReal ∘ b))ᵀ =
      circulantEigenvalue (Complex.ofReal ∘ b) n •
        Matrix.vecMulVec (circulantMode N (-n)) (circulantMode N n) := by
  have h := congrArg Matrix.transpose (rowCirculant_mul_circulantProj b n)
  simpa only [Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_vecMulVec] using h

/-- Spectral formula for the complexified Ornstein–Uhlenbeck stationary covariance matrix of a
row-circulant drift matrix: for `[NeZero N]`, `hB : (-(rowCirculant b)).IsHurwitzStable`, and
`S : Matrix (Fin N) (Fin M) ℝ`, `(ouStationaryCov (rowCirculant b) S).map Complex.ofReal` equals
`(2 : ℂ) • ∑ m, ∑ n, (μ_m + μ_n)⁻¹ • (w_m w_{-m}ᵀ * D_ℂ * w_{-n} w_nᵀ)`. -/
theorem map_ofReal_ouStationaryCov_rowCirculant {N M : ℕ} [NeZero N] {b : Fin N → ℝ}
    (hB : (-(rowCirculant b)).IsHurwitzStable) (S : Matrix (Fin N) (Fin M) ℝ) :
    (ouStationaryCov (rowCirculant b) S).map Complex.ofReal =
      (2 : ℂ) • ∑ m : Fin N, ∑ n : Fin N,
        (circulantEigenvalue (Complex.ofReal ∘ b) m +
          circulantEigenvalue (Complex.ofReal ∘ b) n)⁻¹ •
          (Matrix.vecMulVec (circulantMode N m) (circulantMode N (-m)) *
            (ouDiffusion S).map Complex.ofReal *
            Matrix.vecMulVec (circulantMode N (-n)) (circulantMode N n)) := by
  let B := rowCirculant b
  let Bℂ := rowCirculant (Complex.ofReal ∘ b)
  let D := ouDiffusion S
  let Dℂ := D.map Complex.ofReal
  let μ := circulantEigenvalue (Complex.ofReal ∘ b)
  let P : Fin N → Matrix (Fin N) (Fin N) ℂ := fun m ↦
    Matrix.vecMulVec (circulantMode N m) (circulantMode N (-m))
  let Q : Fin N → Matrix (Fin N) (Fin N) ℂ := fun n ↦
    Matrix.vecMulVec (circulantMode N (-n)) (circulantMode N n)
  let S_spec : Matrix (Fin N) (Fin N) ℂ :=
    (2 : ℂ) • ∑ m : Fin N, ∑ n : Fin N, (μ m + μ n)⁻¹ • (P m * Dℂ * Q n)
  have hQP : ∀ n : Fin N, Q n = P (-n) := fun n ↦ by simp [P, Q]
  have hsum_P : ∑ m : Fin N, P m = 1 := sum_vecMulVec_circulantMode_eq_one N
  have hB_map : B.map Complex.ofReal = Bℂ := Matrix.map_rowCirculant b Complex.ofReal
  have hBt_map : Bᵀ.map Complex.ofReal = Bℂᵀ := by ext i j; simp [B, Bℂ, rowCirculant_apply]
  have hS_map_lyap : Bℂ * (ouStationaryCov B S).map Complex.ofReal +
      (ouStationaryCov B S).map Complex.ofReal * Bℂᵀ = (2 : ℂ) • Dℂ := by
    have hS_lyap_C := congrArg (Matrix.map · Complex.ofReal) (lyapunov_ouStationaryCov hB S)
    have hlhs_eq :
        (B * ouStationaryCov B S + ouStationaryCov B S * Bᵀ).map Complex.ofReal =
          Bℂ * (ouStationaryCov B S).map Complex.ofReal +
            (ouStationaryCov B S).map Complex.ofReal * Bℂᵀ := by
      rw [← hBt_map, ← hB_map]
      ext i j
      simp [Matrix.add_apply, Matrix.mul_apply]
    have hrhs : ((2 : ℝ) • D).map Complex.ofReal = (2 : ℂ) • Dℂ := by
      ext i j; simp [Dℂ, Complex.ofReal_mul]
    rw [hlhs_eq, hrhs] at hS_lyap_C
    exact hS_lyap_C
  have hS_spec_lyap : Bℂ * S_spec + S_spec * Bℂᵀ = (2 : ℂ) • Dℂ := by
    have hlhs1 : Bℂ * S_spec =
        (2 : ℂ) • ∑ m : Fin N, ∑ n : Fin N, (μ m * (μ m + μ n)⁻¹) • (P m * Dℂ * Q n) := by
      dsimp [S_spec]
      rw [Matrix.mul_smul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        rowCirculant_mul_circulantProj b m, Matrix.smul_mul, Matrix.smul_mul, smul_smul, mul_comm]
    have hlhs2 : S_spec * Bℂᵀ =
        (2 : ℂ) • ∑ m : Fin N, ∑ n : Fin N, (μ n * (μ m + μ n)⁻¹) • (P m * Dℂ * Q n) := by
      dsimp [S_spec]
      rw [Matrix.smul_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Matrix.smul_mul, Matrix.mul_assoc (P m * Dℂ), circulantProj_neg_mul_transpose b n,
        Matrix.mul_smul, smul_smul, mul_comm]
    rw [hlhs1, hlhs2, ← smul_add, ← Finset.sum_add_distrib]
    congr 1
    have hinner : ∀ m : Fin N,
        (∑ n : Fin N, (μ m * (μ m + μ n)⁻¹) • (P m * Dℂ * Q n) +
          ∑ n : Fin N, (μ n * (μ m + μ n)⁻¹) • (P m * Dℂ * Q n)) = P m * Dℂ := fun m ↦ by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ n : Fin N,
          (μ m * (μ m + μ n)⁻¹) • (P m * Dℂ * Q n) +
            (μ n * (μ m + μ n)⁻¹) • (P m * Dℂ * Q n) = P m * Dℂ * Q n := fun n ↦ by
        rw [← add_smul, ← add_mul,
          mul_inv_cancel₀ (circulantEigenvalue_add_ne_zero hB m n), one_smul]
      simp_rw [hterm, ← Finset.mul_sum, hQP]
      have hneg_sum : ∑ n : Fin N, P (-n) = 1 := by
        rw [← hsum_P]
        exact Fintype.sum_equiv (Equiv.neg (Fin N)) _ _ fun _ ↦ rfl
      rw [hneg_sum, Matrix.mul_one]
    simp_rw [hinner, ← Finset.sum_mul, hsum_P, Matrix.one_mul]
  let Δ := (ouStationaryCov B S).map Complex.ofReal - S_spec
  have hΔ_lyap : Bℂ * Δ + Δ * Bℂᵀ = 0 := by
    dsimp [Δ]
    rw [Matrix.mul_sub, Matrix.sub_mul, sub_add_sub_comm, hS_map_lyap, hS_spec_lyap, sub_self]
  let Δre : Matrix (Fin N) (Fin N) ℝ := Δ.map Complex.re
  let Δim : Matrix (Fin N) (Fin N) ℝ := Δ.map Complex.im
  have hΔre_lyap : B * Δre + Δre * Bᵀ = 0 := by
    ext i j
    simpa [Δre, Bℂ, Matrix.add_apply, Matrix.mul_apply, Complex.re_sum, B, rowCirculant_apply]
      using congrArg Complex.re (congrFun (congrFun hΔ_lyap i) j)
  have hΔim_lyap : B * Δim + Δim * Bᵀ = 0 := by
    ext i j
    simpa [Δim, Bℂ, Matrix.add_apply, Matrix.mul_apply, Complex.im_sum, B, rowCirculant_apply]
      using congrArg Complex.im (congrFun (congrFun hΔ_lyap i) j)
  have hre0 : Δre = 0 := hB.eq_zero_of_mul_add_mul_transpose_eq_zero <| by
    rw [Matrix.neg_mul, Matrix.transpose_neg, Matrix.mul_neg, ← neg_add, hΔre_lyap, neg_zero]
  have him0 : Δim = 0 := hB.eq_zero_of_mul_add_mul_transpose_eq_zero <| by
    rw [Matrix.neg_mul, Matrix.transpose_neg, Matrix.mul_neg, ← neg_add, hΔim_lyap, neg_zero]
  have hΔ0 : Δ = 0 := by
    ext i j
    exact Complex.ext (congrFun (congrFun hre0 i) j) (congrFun (congrFun him0 i) j)
  exact sub_eq_zero.mp hΔ0

/-- Explicit Fourier-mode double-sum formula for the complexified Ornstein–Uhlenbeck lead matrix
`(ouLeadMatrix (rowCirculant b) S).map Complex.ofReal` (Theorem 4.2) when `[NeZero N]` and
`(-(rowCirculant b)).IsHurwitzStable`. -/
theorem map_ofReal_ouLeadMatrix_rowCirculant {N M : ℕ} [NeZero N] {b : Fin N → ℝ}
    (hB : (-(rowCirculant b)).IsHurwitzStable) (S : Matrix (Fin N) (Fin M) ℝ) :
    (ouLeadMatrix (rowCirculant b) S).map Complex.ofReal =
      ∑ m : Fin N, ∑ n : Fin N,
        ((∑ p ∈ Finset.univ.erase 0,
            (b p : ℂ) * (fourierRoot N m ^ (p : ℕ) - fourierRoot N n ^ (p : ℕ))) /
          (2 * (b 0 : ℂ) + ∑ q ∈ Finset.univ.erase 0,
            (b q : ℂ) * (fourierRoot N m ^ (q : ℕ) + fourierRoot N n ^ (q : ℕ)))) •
          (Matrix.vecMulVec (circulantMode N m) (circulantMode N (-m)) *
            (ouDiffusion S).map Complex.ofReal *
            Matrix.vecMulVec (circulantMode N (-n)) (circulantMode N n)) := by
  let B := rowCirculant b
  let Bℂ := rowCirculant (Complex.ofReal ∘ b)
  let Dℂ := (ouDiffusion S).map Complex.ofReal
  let μ := circulantEigenvalue (Complex.ofReal ∘ b)
  let P : Fin N → Matrix (Fin N) (Fin N) ℂ := fun m ↦
    Matrix.vecMulVec (circulantMode N m) (circulantMode N (-m))
  let Q : Fin N → Matrix (Fin N) (Fin N) ℂ := fun n ↦
    Matrix.vecMulVec (circulantMode N (-n)) (circulantMode N n)
  have hQ_map : (ouLeadMatrix B S).map Complex.ofReal =
      (1 / 2 : ℂ) • (Bℂ * (ouStationaryCov B S).map Complex.ofReal -
        (ouStationaryCov B S).map Complex.ofReal * Bℂᵀ) := by
    have hB_map : B.map Complex.ofReal = Bℂ := Matrix.map_rowCirculant b Complex.ofReal
    have hBt_map : Bᵀ.map Complex.ofReal = Bℂᵀ := by ext i j; simp [B, Bℂ, rowCirculant_apply]
    rw [← hBt_map, ← hB_map]
    ext i j
    simp [ouLeadMatrix_def, Matrix.mul_apply]
  rw [hQ_map, map_ofReal_ouStationaryCov_rowCirculant hB S]
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_smul,
    show (1 / 2 : ℂ) * (2 : ℂ) = 1 by norm_num, one_smul]
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hterm_lhs :
      Bℂ * ((μ m + μ n)⁻¹ • (P m * Dℂ * Q n)) -
        ((μ m + μ n)⁻¹ • (P m * Dℂ * Q n)) * Bℂᵀ =
      (μ m * (μ m + μ n)⁻¹ - μ n * (μ m + μ n)⁻¹) • (P m * Dℂ * Q n) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      rowCirculant_mul_circulantProj b m, Matrix.mul_assoc (P m * Dℂ),
      circulantProj_neg_mul_transpose b n, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, smul_smul, ← sub_smul, mul_comm (μ m + μ n)⁻¹,
      mul_comm (μ m + μ n)⁻¹]
  have hcoeff :
      μ m * (μ m + μ n)⁻¹ - μ n * (μ m + μ n)⁻¹ =
        (∑ p ∈ Finset.univ.erase 0,
            (b p : ℂ) * (fourierRoot N m ^ (p : ℕ) - fourierRoot N n ^ (p : ℕ))) /
          (2 * (b 0 : ℂ) + ∑ q ∈ Finset.univ.erase 0,
            (b q : ℂ) * (fourierRoot N m ^ (q : ℕ) + fourierRoot N n ^ (q : ℕ))) := by
    have h0 : (0 : Fin N) ∈ Finset.univ := Finset.mem_univ 0
    have hμ_sub : μ m - μ n = ∑ p ∈ Finset.univ.erase 0,
        (b p : ℂ) * (fourierRoot N m ^ (p : ℕ) - fourierRoot N n ^ (p : ℕ)) := by
      dsimp [μ]
      rw [circulantEigenvalue_def, circulantEigenvalue_def, ← Finset.sum_sub_distrib,
        ← Finset.add_sum_erase Finset.univ _ h0]
      simp only [Function.comp_apply, Fin.val_zero, pow_zero, mul_one, sub_self, zero_add]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    have hμ_add : μ m + μ n = 2 * (b 0 : ℂ) + ∑ q ∈ Finset.univ.erase 0,
        (b q : ℂ) * (fourierRoot N m ^ (q : ℕ) + fourierRoot N n ^ (q : ℕ)) := by
      dsimp [μ]
      rw [circulantEigenvalue_def, circulantEigenvalue_def, ← Finset.sum_add_distrib,
        ← Finset.add_sum_erase Finset.univ _ h0]
      simp only [Function.comp_apply, Fin.val_zero, pow_zero, mul_one, two_mul]
      congr 1
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    rw [← sub_mul, ← div_eq_mul_inv, hμ_sub, hμ_add]
  rw [← hcoeff]
  exact hterm_lhs

/-- Perturbed circulant friction matrix `B(ε) = Circ(ε - ∑_{p ≠ 0} b p, b₁, ..., b_{N-1})`
obtained by setting the diagonal entry of `b` to `ε - ∑ p ∈ Finset.univ.erase 0, b p`. -/
def perturbedCirculantFriction {N : ℕ} [NeZero N] (b : Fin N → ℝ) (ε : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  rowCirculant (Function.update b 0 (ε - ∑ p ∈ Finset.univ.erase 0, b p))

/-- Definitional unfolding of `perturbedCirculantFriction`. -/
theorem perturbedCirculantFriction_def {N : ℕ} [NeZero N] (b : Fin N → ℝ) (ε : ℝ) :
    perturbedCirculantFriction b ε =
      rowCirculant (Function.update b 0 (ε - ∑ p ∈ Finset.univ.erase 0, b p)) := rfl

@[simp, grind =]
theorem perturbedCirculantFriction_apply_zero {N : ℕ} [NeZero N] (b : Fin N → ℝ) (ε : ℝ)
    (i : Fin N) :
    perturbedCirculantFriction b ε i i = ε - ∑ p ∈ Finset.univ.erase 0, b p := by
  simp [perturbedCirculantFriction_def, rowCirculant_apply]

@[simp, grind =]
theorem perturbedCirculantFriction_apply_ne {N : ℕ} [NeZero N] (b : Fin N → ℝ) (ε : ℝ)
    {i j : Fin N} (hij : j - i ≠ 0) :
    perturbedCirculantFriction b ε i j = b (j - i) := by
  simp [perturbedCirculantFriction_def, rowCirculant_apply, hij]

/-- Under `b p ≤ 0` (`p ≠ 0`) and `0 < ε`, `-perturbedCirculantFriction b ε` is Hurwitz stable. -/
theorem isHurwitzStable_neg_perturbedCirculantFriction {N : ℕ} [NeZero N] {b : Fin N → ℝ}
    (hb : ∀ p : Fin N, p ≠ 0 → b p ≤ 0) {ε : ℝ} (hε : 0 < ε) :
    (-(perturbedCirculantFriction b ε)).IsHurwitzStable := by
  rw [perturbedCirculantFriction_def, isHurwitzStable_neg_rowCirculant_iff]
  · simp only [Function.update_self]
    have hsum :
        ∑ p ∈ Finset.univ.erase 0,
            Function.update b 0 (ε - ∑ p ∈ Finset.univ.erase 0, b p) p =
          ∑ p ∈ Finset.univ.erase 0, b p := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hp).1]
    rw [hsum]
    linarith
  · intro p hp
    rw [Function.update_of_ne hp]
    exact hb p hp

/-- Entrywise big-O asymptotic bound at `+∞`: a matrix family `M : ℝ → Matrix (Fin m) (Fin n) ℂ`
is `O(g)` along `atTop` when every entry `fun ε ↦ M ε i j` satisfies
`Asymptotics.IsBigO atTop (fun ε ↦ M ε i j) g`. -/
def IsMatrixBigOAtTop {m n : ℕ} (M : ℝ → Matrix (Fin m) (Fin n) ℂ) (g : ℝ → ℝ) : Prop :=
  ∀ i : Fin m, ∀ j : Fin n, Asymptotics.IsBigO atTop (fun ε ↦ M ε i j) g

/-- Definitional unfolding of `IsMatrixBigOAtTop`. -/
theorem isMatrixBigOAtTop_def {m n : ℕ} (M : ℝ → Matrix (Fin m) (Fin n) ℂ) (g : ℝ → ℝ) :
    IsMatrixBigOAtTop M g =
      ∀ i : Fin m, ∀ j : Fin n, Asymptotics.IsBigO atTop (fun ε ↦ M ε i j) g := rfl

@[simp, grind =]
theorem isMatrixBigOAtTop_iff {m n : ℕ} (M : ℝ → Matrix (Fin m) (Fin n) ℂ) (g : ℝ → ℝ) :
    IsMatrixBigOAtTop M g ↔
      ∀ i : Fin m, ∀ j : Fin n, Asymptotics.IsBigO atTop (fun ε ↦ M ε i j) g := Iff.rfl

/-- Entrywise right-hand big-O asymptotic bound at `0`: a matrix family
`M : ℝ → Matrix (Fin m) (Fin n) ℂ` is `O(g)` along `𝓝[>] 0` when every entry `fun ε ↦ M ε i j`
satisfies `Asymptotics.IsBigO (𝓝[>] 0) (fun ε ↦ M ε i j) g`. -/
def IsMatrixBigOZeroRight {m n : ℕ} (M : ℝ → Matrix (Fin m) (Fin n) ℂ) (g : ℝ → ℝ) : Prop :=
  ∀ i : Fin m, ∀ j : Fin n, Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) (fun ε ↦ M ε i j) g

/-- Definitional unfolding of `IsMatrixBigOZeroRight`. -/
theorem isMatrixBigOZeroRight_def {m n : ℕ} (M : ℝ → Matrix (Fin m) (Fin n) ℂ) (g : ℝ → ℝ) :
    IsMatrixBigOZeroRight M g =
      ∀ i : Fin m, ∀ j : Fin n, Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) (fun ε ↦ M ε i j) g := rfl

@[simp, grind =]
theorem isMatrixBigOZeroRight_iff {m n : ℕ} (M : ℝ → Matrix (Fin m) (Fin n) ℂ) (g : ℝ → ℝ) :
    IsMatrixBigOZeroRight M g ↔
      ∀ i : Fin m, ∀ j : Fin n, Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) (fun ε ↦ M ε i j) g :=
  Iff.rfl

end CyclicOU

end Papers.arxiv_2409_12102
