module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Rodenkirchen, A. Hoyer, "An Extension of
   Greenwood's Formula to Variances", arXiv:2406.07994, https://arxiv.org/abs/2406.07994.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07994.AsymptoticFoundations

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Binomial Hazard Asymptotics, Log-Survival Variance, and Greenwood's Theorem

Formalizes Appendix 2 (`\label{corollary}` and `\label{lemma}`(i)) and Section 2, together with
a general asymptotic coverage theorem for two-sided Wald
confidence intervals:

1. **Binomial likelihood, score, and observed Fisher information**: exact log-likelihood
   expansion, first-order score optimality at `d_i / n_i`, the repaired positive-sign observed
   Fisher information matrix `observedFisherMatrix` (correcting the negative sign in
   `\label{eq:EFisher2}`), and its exact matrix inverse `fisherVarCovMatrix`.
2. **Joint and marginal hazard-rate asymptotics**: multivariate Fréchet
   delta-method CLT for `hazardEstVec`, exact algebraic cancellation reducing the congruated
   survival covariance `J * survCovMatrix y π * Jᵀ` to the diagonal matrix `hazardCovDiag y π`,
   positive semidefiniteness of `hazardCovDiag y π`, asymptotic independence of distinct hazard
   coordinates, and both `√N`- and `√n_j`-scaled marginal normal limits.
3. **Asymptotic variance of `log(kaplanMeier)` and Greenwood's theorem**: log-hazard delta
method yielding asymptotic
   variance `trueGreenwoodSum y π` for `√N * (log(kaplanMeier) - log S)`, exponential delta
   method yielding asymptotic variance `trueGreenwoodScale y π` for `√N * (kaplanMeier - S)`,
   Studentized convergence `(kaplanMeier - S) / √greenwoodVar → gaussianReal 0 1`, and a
   reusable Wald confidence interval asymptotic coverage theorem applied to Kaplan–Meier.

## Main declarations

- `Papers.arxiv_2406_07994.binomialLik`, `Papers.arxiv_2406_07994.binomialLogLik`,
  `Papers.arxiv_2406_07994.binomialScore`, `Papers.arxiv_2406_07994.observedFisherMatrix`,
  `Papers.arxiv_2406_07994.paperObservedFisherMatrix`,
  `Papers.arxiv_2406_07994.fisherVarCovMatrix`.
- `Papers.arxiv_2406_07994.hazardEstVec`, `Papers.arxiv_2406_07994.trueHazardVec`,
  `Papers.arxiv_2406_07994.hazardMap`, `Papers.arxiv_2406_07994.hazardJacobian`,
  `Papers.arxiv_2406_07994.hazardCovDiag`,
  `Papers.arxiv_2406_07994.tendstoInDistribution_hazardEst`,
  `Papers.arxiv_2406_07994.tendstoInDistribution_hazardEst_coord`,
  `Papers.arxiv_2406_07994.tendstoInDistribution_sqrt_atRisk_hazardEst_coord`,
  `Papers.arxiv_2406_07994.iIndepFun_hazardLim_coord`,
  `Papers.arxiv_2406_07994.indepFun_hazardLim_coord`.
- `Papers.arxiv_2406_07994.logSurvOfHazards`,
  `Papers.arxiv_2406_07994.tendstoInDistribution_log_kaplanMeier`,
  `Papers.arxiv_2406_07994.tendstoInDistribution_kaplanMeier`,
  `Papers.arxiv_2406_07994.tendsto_prob_mem_waldConfidenceInterval`,
  `Papers.arxiv_2406_07994.tendstoInDistribution_studentized_kaplanMeier`,
  `Papers.arxiv_2406_07994.tendsto_prob_mem_kaplanMeierWaldCI`.

## Source correspondence

- `KM_Var.tex` (`arXiv:2406.07994`):
  - Appendix 2, `\label{corollary}` and `\label{eq:logL}`–`\label{eq:VarCov}`.
  - Appendix 2, `\label{lemma}`(i), `\label{eq:sum1}`.
  - Section 2, `\label{eq:Greenwood}`.

## Formalization Notes

- Appendix 2 writes `-n_i / (λHat_i (1 - λHat_i))` for the diagonal
  observed information matrix `-∂²l / (∂λ_i ∂λ_j)|_{λ = λHat}`; `observedFisherMatrix` repairs the
  sign to `+n_i / (λHat_i (1 - λHat_i))` (`ErrataCounterexamples.lean` refutes
  `paperObservedFisherMatrix`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2406_07994

section BinomialLikelihoodAndFisher

/-- Binomial likelihood `L(λ) = ∏ j, λ_j ^ d_j * (1 - λ_j) ^ (n_j - d_j)` for fixed
at-risk counts `n` and event counts `d`. -/
def binomialLik {k : ℕ} (n d : Fin k → ℕ) (lam : Fin k → ℝ) : ℝ :=
  ∏ j : Fin k, lam j ^ d j * (1 - lam j) ^ (n j - d j)

/-- Definitional expansion of `binomialLik`. -/
theorem binomialLik_def {k : ℕ} (n d : Fin k → ℕ) (lam : Fin k → ℝ) :
    binomialLik n d lam = ∏ j : Fin k, lam j ^ d j * (1 - lam j) ^ (n j - d j) := by rfl

/-- Binomial log-likelihood `l(λ) = ∑ j, (d_j * log(λ_j) + (n_j - d_j) * log(1 - λ_j))`. -/
noncomputable def binomialLogLik {k : ℕ} (n d : Fin k → ℕ) (lam : Fin k → ℝ) : ℝ :=
  ∑ j : Fin k, ((d j : ℝ) * Real.log (lam j) + ((n j : ℝ) - (d j : ℝ)) * Real.log (1 - lam j))

/-- Definitional expansion of `binomialLogLik`. -/
theorem binomialLogLik_def {k : ℕ} (n d : Fin k → ℕ) (lam : Fin k → ℝ) :
    binomialLogLik n d lam =
      ∑ j : Fin k,
        ((d j : ℝ) * Real.log (lam j) + ((n j : ℝ) - (d j : ℝ)) * Real.log (1 - lam j)) := by
  rfl

/-- Binomial score coordinate `∂l/∂λ_i = d_i / λ_i - (n_i - d_i) / (1 - λ_i)`. -/
noncomputable def binomialScore {k : ℕ} (n d : Fin k → ℕ) (lam : Fin k → ℝ) (i : Fin k) : ℝ :=
  (d i : ℝ) / lam i - ((n i : ℝ) - (d i : ℝ)) / (1 - lam i)

/-- Definitional expansion of `binomialScore`. -/
theorem binomialScore_def {k : ℕ} (n d : Fin k → ℕ) (lam : Fin k → ℝ) (i : Fin k) :
    binomialScore n d lam i = (d i : ℝ) / lam i - ((n i : ℝ) - (d i : ℝ)) / (1 - lam i) := by rfl

/-- Repaired observed Fisher information matrix `-∂²l / (∂λ_i ∂λ_j)` evaluated at `λHat`,
with positive diagonal entries `n_i / (λHat_i * (1 - λHat_i))`. -/
noncomputable def observedFisherMatrix {k : ℕ} (n : Fin k → ℕ) (lamHat : Fin k → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.diagonal fun i ↦ (n i : ℝ) / (lamHat i * (1 - lamHat i))

/-- Definitional expansion of `observedFisherMatrix`. -/
theorem observedFisherMatrix_def {k : ℕ} (n : Fin k → ℕ) (lamHat : Fin k → ℝ) :
    observedFisherMatrix n lamHat =
      Matrix.diagonal fun i ↦ (n i : ℝ) / (lamHat i * (1 - lamHat i)) := by rfl

/-- Candidate observed Fisher information matrix of Appendix 2, carrying an
erroneous negative sign on the diagonal. -/
noncomputable def paperObservedFisherMatrix {k : ℕ} (n : Fin k → ℕ) (lamHat : Fin k → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.diagonal fun i ↦ -((n i : ℝ) / (lamHat i * (1 - lamHat i)))

/-- Definitional expansion of `paperObservedFisherMatrix`. -/
theorem paperObservedFisherMatrix_def {k : ℕ} (n : Fin k → ℕ) (lamHat : Fin k → ℝ) :
    paperObservedFisherMatrix n lamHat =
      Matrix.diagonal fun i ↦ -((n i : ℝ) / (lamHat i * (1 - lamHat i))) := by rfl

/-- Estimated variance-covariance matrix `I⁻¹(λHat) = diag(λHat_i * (1 - λHat_i) / n_i)`. -/
noncomputable def fisherVarCovMatrix {k : ℕ} (n : Fin k → ℕ) (lamHat : Fin k → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.diagonal fun i ↦ lamHat i * (1 - lamHat i) / (n i : ℝ)

/-- Definitional expansion of `fisherVarCovMatrix`. -/
theorem fisherVarCovMatrix_def {k : ℕ} (n : Fin k → ℕ) (lamHat : Fin k → ℝ) :
    fisherVarCovMatrix n lamHat =
      Matrix.diagonal fun i ↦ lamHat i * (1 - lamHat i) / (n i : ℝ) := by rfl

/-- Exact log-likelihood identity `Real.log (binomialLik n d lam) = binomialLogLik n d lam` for
interior parameters `lam ∈ (0, 1)^k` and valid event counts `d_j ≤ n_j`. -/
theorem log_binomialLik_eq {k : ℕ} (n d : Fin k → ℕ) (lam : Fin k → ℝ)
    (hpos : ∀ j, 0 < lam j) (hlt : ∀ j, lam j < 1) (hdn : ∀ j, d j ≤ n j) :
    Real.log (binomialLik n d lam) = binomialLogLik n d lam := by
  rw [binomialLik_def, binomialLogLik_def]
  have hprod : ∀ j ∈ (Finset.univ : Finset (Fin k)),
      lam j ^ d j * (1 - lam j) ^ (n j - d j) ≠ 0 := fun j _ ↦
    mul_ne_zero (pow_ne_zero _ (hpos j).ne') (pow_ne_zero _ (sub_pos.mpr (hlt j)).ne')
  rw [Real.log_prod hprod]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.log_mul (pow_ne_zero _ (hpos j).ne') (pow_ne_zero _ (sub_pos.mpr (hlt j)).ne'),
    Real.log_pow, Real.log_pow, Nat.cast_sub (hdn j)]

/-- First partial derivative of `binomialLogLik` in coordinate `i` equals `binomialScore`. -/
theorem hasDerivAt_binomialLogLik_update {k : ℕ} (n d : Fin k → ℕ) (lam : Fin k → ℝ) (i : Fin k)
    (h0 : lam i ≠ 0) (h1 : lam i ≠ 1) :
    HasDerivAt (fun x ↦ binomialLogLik n d (Function.update lam i x))
      (binomialScore n d lam i) (lam i) := by
  have hfn : (fun x ↦ binomialLogLik n d (Function.update lam i x)) = fun x ↦
      ((d i : ℝ) * Real.log x + ((n i : ℝ) - (d i : ℝ)) * Real.log (1 - x)) +
        ∑ j ∈ Finset.univ.erase i,
          ((d j : ℝ) * Real.log (lam j) + ((n j : ℝ) - (d j : ℝ)) * Real.log (1 - lam j)) := by
    ext x
    rw [binomialLogLik_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hfn]
  have hd1 : HasDerivAt (fun x : ℝ ↦ (d i : ℝ) * Real.log x) ((d i : ℝ) * (lam i)⁻¹) (lam i) :=
    (Real.hasDerivAt_log h0).const_mul _
  have hd2 : HasDerivAt (fun x : ℝ ↦ ((n i : ℝ) - (d i : ℝ)) * Real.log (1 - x))
      (((n i : ℝ) - (d i : ℝ)) * (-1 / (1 - lam i))) (lam i) :=
    (((hasDerivAt_id (lam i)).const_sub 1).log (sub_ne_zero.mpr h1.symm)).const_mul _
  have hsum := (hd1.add hd2).add_const (∑ j ∈ Finset.univ.erase i,
    ((d j : ℝ) * Real.log (lam j) + ((n j : ℝ) - (d j : ℝ)) * Real.log (1 - lam j)))
  refine hsum.congr_deriv ?_
  rw [binomialScore_def]
  ring

/-- The score vanishes at the MLE `lamHat j = d j / n j` when `0 < n j`. -/
theorem binomialScore_eq_zero {k : ℕ} (n d : Fin k → ℕ) {i : Fin k}
    (hd : (d i : ℝ) ≠ 0) (hnd : (n i : ℝ) - (d i : ℝ) ≠ 0) (hn : (n i : ℝ) ≠ 0) :
    binomialScore n d (fun j ↦ (d j : ℝ) / (n j : ℝ)) i = 0 := by
  rw [binomialScore_def]
  have h1 : 1 - (d i : ℝ) / (n i : ℝ) = ((n i : ℝ) - (d i : ℝ)) / (n i : ℝ) := by
    field_simp [hn]
  rw [h1]
  field_simp [hd, hnd, hn]
  ring

/-- Off-diagonal second partial derivatives of `binomialLogLik` vanish identically. -/
theorem hasDerivAt_binomialScore_update_ne {k : ℕ} (n d : Fin k → ℕ) (lam : Fin k → ℝ)
    {i j : Fin k} (hij : i ≠ j) :
    HasDerivAt (fun x ↦ binomialScore n d (Function.update lam j x) i) 0 (lam j) := by
  have hconst : (fun x ↦ binomialScore n d (Function.update lam j x) i) =
      fun _ ↦ binomialScore n d lam i := by
    ext x
    rw [binomialScore_def, binomialScore_def, Function.update_of_ne hij]
  rw [hconst]
  exact hasDerivAt_const (lam j) _

/-- Diagonal second partial derivative of `binomialLogLik` at `lamHat i = d i / n i` equals
`-n_i / (λHat_i * (1 - λHat_i))`. -/
theorem hasDerivAt_binomialScore_update_self {k : ℕ} (n d : Fin k → ℕ) (lamHat : Fin k → ℝ)
    (i : Fin k) (hlam : lamHat i = (d i : ℝ) / (n i : ℝ))
    (hn : (n i : ℝ) ≠ 0) (h0 : lamHat i ≠ 0) (h1 : 1 - lamHat i ≠ 0) :
    HasDerivAt (fun x ↦ binomialScore n d (Function.update lamHat i x) i)
      (-((n i : ℝ) / (lamHat i * (1 - lamHat i)))) (lamHat i) := by
  have hfn : (fun x ↦ binomialScore n d (Function.update lamHat i x) i) =
      fun x ↦ (d i : ℝ) * x⁻¹ - ((n i : ℝ) - (d i : ℝ)) * (1 - x)⁻¹ := by
    ext x
    rw [binomialScore_def, Function.update_self, div_eq_mul_inv, div_eq_mul_inv]
  rw [hfn]
  have hd1 : HasDerivAt (fun x : ℝ ↦ (d i : ℝ) * x⁻¹) ((d i : ℝ) * (-(lamHat i ^ 2)⁻¹))
      (lamHat i) :=
    (hasDerivAt_inv h0).const_mul _
  have hd2 : HasDerivAt (fun x : ℝ ↦ ((n i : ℝ) - (d i : ℝ)) * (1 - x)⁻¹)
      (((n i : ℝ) - (d i : ℝ)) * (-((1 - lamHat i) ^ 2)⁻¹ * (-1))) (lamHat i) := by
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) (lamHat i) :=
      (hasDerivAt_id (lamHat i)).const_sub 1
    exact ((hasDerivAt_inv h1).comp (lamHat i) hsub).const_mul _
  refine (hd1.sub hd2).congr_deriv ?_
  have hd_eq : (d i : ℝ) = (n i : ℝ) * lamHat i := by
    rw [hlam]
    field_simp [hn]
  rw [hd_eq]
  field_simp [h0, h1]
  ring

/-- Repaired observed Fisher information identity: `-∂²l / (∂λ_i ∂λ_j)`
evaluated at `lamHat = d / n` equals `observedFisherMatrix n lamHat i j` (with `+` sign on the
diagonal). -/
theorem neg_deriv_binomialScore_eq_observedFisherMatrix {k : ℕ} (n d : Fin k → ℕ)
    (lamHat : Fin k → ℝ) (hlam : ∀ r, lamHat r = (d r : ℝ) / (n r : ℝ))
    (hpos : ∀ r, (n r : ℝ) ≠ 0 ∧ lamHat r ≠ 0 ∧ 1 - lamHat r ≠ 0) (i j : Fin k) :
    -deriv (fun x ↦ binomialScore n d (Function.update lamHat j x) i) (lamHat j) =
      observedFisherMatrix n lamHat i j := by
  rw [observedFisherMatrix_def]
  by_cases hij : i = j
  · subst hij
    have hd := hasDerivAt_binomialScore_update_self n d lamHat i (hlam i)
      (hpos i).1 (hpos i).2.1 (hpos i).2.2
    rw [hd.deriv, neg_neg, Matrix.diagonal_apply_eq]
  · have hd := hasDerivAt_binomialScore_update_ne n d lamHat hij
    rw [hd.deriv, neg_zero, Matrix.diagonal_apply_ne _ hij]

/-- `observedFisherMatrix` and `fisherVarCovMatrix` are exact matrix inverses.
-/
theorem observedFisherMatrix_mul_fisherVarCovMatrix {k : ℕ} (n : Fin k → ℕ) (lamHat : Fin k → ℝ)
    (hpos : ∀ i, (n i : ℝ) ≠ 0 ∧ lamHat i ≠ 0 ∧ 1 - lamHat i ≠ 0) :
    observedFisherMatrix n lamHat * fisherVarCovMatrix n lamHat = 1 := by
  rw [observedFisherMatrix_def, fisherVarCovMatrix_def, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    obtain ⟨hn, h0, h1⟩ := hpos i
    rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    field_simp [hn, h0, h1]
  · simp only [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

/-- Commuted inverse identity `fisherVarCovMatrix * observedFisherMatrix = 1`. -/
theorem fisherVarCovMatrix_mul_observedFisherMatrix {k : ℕ} (n : Fin k → ℕ) (lamHat : Fin k → ℝ)
    (hpos : ∀ i, (n i : ℝ) ≠ 0 ∧ lamHat i ≠ 0 ∧ 1 - lamHat i ≠ 0) :
    fisherVarCovMatrix n lamHat * observedFisherMatrix n lamHat = 1 := by
  rw [observedFisherMatrix_def, fisherVarCovMatrix_def, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    obtain ⟨hn, h0, h1⟩ := hpos i
    rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    field_simp [hn, h0, h1]
  · simp only [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

end BinomialLikelihoodAndFisher

section HazardAsymptotics

/-- Empirical discrete hazard vector `(hazardEst (t j))_{j : Fin k}` in `EuclideanSpace ℝ (Fin k)`.
-/
noncomputable def hazardEstVec {Ω : Type*} {k : ℕ} (t : Fin k → ℝ)
    (Z : ℕ → Ω → ℝ) (Δ : ℕ → Ω → Bool) (N : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun j ↦ hazardEst (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) (t j)

/-- Definitional expansion of `hazardEstVec`. -/
theorem hazardEstVec_def {Ω : Type*} {k : ℕ} (t : Fin k → ℝ)
    (Z : ℕ → Ω → ℝ) (Δ : ℕ → Ω → Bool) (N : ℕ) (ω : Ω) :
    hazardEstVec t Z Δ N ω =
      WithLp.toLp 2 fun j ↦ hazardEst (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) (t j) := by
  rfl

theorem hazardEstVec_apply {Ω : Type*} {k : ℕ} (t : Fin k → ℝ)
    (Z : ℕ → Ω → ℝ) (Δ : ℕ → Ω → Bool) (N : ℕ) (ω : Ω) (j : Fin k) :
    hazardEstVec t Z Δ N ω j =
      hazardEst (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) (t j) := by
  rfl

/-- Population discrete hazard vector `(trueHazard y π j)_{j : Fin k}` in
`EuclideanSpace ℝ (Fin k)`. -/
noncomputable def trueHazardVec {k : ℕ} (y π : Fin k → ℝ) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun j ↦ trueHazard y π j

/-- Definitional expansion of `trueHazardVec`. -/
theorem trueHazardVec_def {k : ℕ} (y π : Fin k → ℝ) :
    trueHazardVec y π = WithLp.toLp 2 fun j ↦ trueHazard y π j := by rfl

theorem trueHazardVec_apply {k : ℕ} (y π : Fin k → ℝ) (j : Fin k) :
    trueHazardVec y π j = trueHazard y π j := by rfl

/-- Coordinate ratio map `(y, π) ↦ (π_j / y_j)_{j : Fin k}` on `EuclideanSpace ℝ (Fin k ⊕ Fin k)`.
-/
noncomputable def hazardMap {k : ℕ} (v : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun j ↦ v (Sum.inr j) / v (Sum.inl j)

/-- Definitional expansion of `hazardMap`. -/
theorem hazardMap_def {k : ℕ} (v : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    hazardMap v = WithLp.toLp 2 fun j ↦ v (Sum.inr j) / v (Sum.inl j) := by rfl

theorem hazardMap_apply {k : ℕ} (v : EuclideanSpace ℝ (Fin k ⊕ Fin k)) (j : Fin k) :
    hazardMap v j = v (Sum.inr j) / v (Sum.inl j) := by rfl

/-- Jacobian matrix of `hazardMap` at `(y, π)`: row `i` has `-π_i / y_i^2` at `Sum.inl i` and
`y_i⁻¹` at `Sum.inr i`. -/
noncomputable def hazardJacobian {k : ℕ} (y π : Fin k → ℝ) : Matrix (Fin k) (Fin k ⊕ Fin k) ℝ :=
  fun i s ↦ match s with
  | Sum.inl j => if i = j then -(π i / y i ^ 2) else 0
  | Sum.inr j => if i = j then (y i)⁻¹ else 0

/-- Definitional expansion of `hazardJacobian`. -/
theorem hazardJacobian_def {k : ℕ} (y π : Fin k → ℝ) :
    hazardJacobian y π = fun i s ↦ match s with
      | Sum.inl j => if i = j then -(π i / y i ^ 2) else 0
      | Sum.inr j => if i = j then (y i)⁻¹ else 0 := by rfl

theorem hazardJacobian_inl {k : ℕ} (y π : Fin k → ℝ) (i j : Fin k) :
    hazardJacobian y π i (Sum.inl j) = if i = j then -(π i / y i ^ 2) else 0 := by rfl

theorem hazardJacobian_inr {k : ℕ} (y π : Fin k → ℝ) (i j : Fin k) :
    hazardJacobian y π i (Sum.inr j) = if i = j then (y i)⁻¹ else 0 := by rfl

/-- Diagonal asymptotic covariance matrix `diag(λ_j * (1 - λ_j) / y_j)` of `hazardEstVec`. -/
noncomputable def hazardCovDiag {k : ℕ} (y π : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.diagonal fun j ↦ trueHazard y π j * (1 - trueHazard y π j) / y j

/-- Definitional expansion of `hazardCovDiag`. -/
theorem hazardCovDiag_def {k : ℕ} (y π : Fin k → ℝ) :
    hazardCovDiag y π =
      Matrix.diagonal fun j ↦ trueHazard y π j * (1 - trueHazard y π j) / y j := by rfl

/-- Borel measurability of `hazardMap`. -/
@[fun_prop]
theorem measurable_hazardMap {k : ℕ} : Measurable (hazardMap (k := k)) := by
  have hcomp : (hazardMap (k := k)) = WithLp.toLp 2 ∘
      fun v : EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦ fun j ↦ v (Sum.inr j) / v (Sum.inl j) := rfl
  rw [hcomp]
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun j ↦ ?_)
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr j)).continuous.measurable).div
    ((EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl j)).continuous.measurable)

/-- For `N ≥ 1`, `hazardEstVec t Z Δ N ω` equals `hazardMap (empiricalCountsVec t Z Δ N ω)`. -/
theorem hazardEstVec_eq_hazardMap {Ω : Type*} {k : ℕ} (t : Fin k → ℝ)
    (Z : ℕ → Ω → ℝ) (Δ : ℕ → Ω → Bool) {N : ℕ} (hN : 1 ≤ N) (ω : Ω) :
    hazardEstVec t Z Δ N ω = hazardMap (empiricalCountsVec t Z Δ N ω) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  ext j
  rw [hazardEstVec_apply, hazardMap_apply, empiricalCountsVec_inl, empiricalCountsVec_inr,
    yHatAt_def, piHatAt_def, hazardEst_def, Fintype.card_fin, div_div_div_cancel_right₀ hNne]

/-- Fréchet differentiability of `hazardMap` at `populationCountsVec y π` whenever `∀ j, y j ≠ 0`.
-/
theorem hasFDerivAt_hazardMap {k : ℕ} (y π : Fin k → ℝ) (hy : ∀ j, y j ≠ 0) :
    HasFDerivAt hazardMap (LinearMap.toContinuousLinearMap (hazardJacobian y π).toEuclideanLin)
      (populationCountsVec y π) := by
  let p := populationCountsVec y π
  have hcoord : ∀ j : Fin k, HasFDerivAt
      (fun v : EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦ v (Sum.inr j) / v (Sum.inl j))
      (-(π j / y j ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl j) +
        (y j)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr j)) p := by
    intro j
    have hnum : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦ v (Sum.inr j))
        (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr j)) p :=
      (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr j)).hasFDerivAt
    have hden0 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦ v (Sum.inl j))
        (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl j)) p :=
      (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl j)).hasFDerivAt
    have hp_eq : p (Sum.inl j) = y j := populationCountsVec_inl y π j
    have hp_ne : p (Sum.inl j) ≠ 0 := hp_eq.symm ▸ hy j
    have hinv := (hasFDerivAt_inv hp_ne).comp p hden0
    have hmul := hnum.mul hinv
    have hdiv_eq : (fun v : EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦ v (Sum.inr j) / v (Sum.inl j)) =
        fun v ↦ v (Sum.inr j) * (v (Sum.inl j))⁻¹ := by
      ext v; exact div_eq_mul_inv _ _
    rw [hdiv_eq]
    refine hmul.congr_fderiv ?_
    ext h
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, Function.comp_apply, smul_eq_mul,
      EuclideanSpace.coe_proj, p, populationCountsVec_inl, populationCountsVec_inr]
    ring
  have hpi : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦
      fun j ↦ v (Sum.inr j) / v (Sum.inl j))
      (ContinuousLinearMap.pi fun j ↦
        -(π j / y j ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl j) +
          (y j)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr j)) p :=
    hasFDerivAt_pi.mpr hcoord
  have htoLp := (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2
    (fun j ↦ p (Sum.inr j) / p (Sum.inl j))).comp p hpi
  refine htoLp.congr_fderiv ?_
  ext h i
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  change -(π i / y i ^ 2) * h (Sum.inl i) + (y i)⁻¹ * h (Sum.inr i) =
    (∑ j : Fin k, hazardJacobian y π i (Sum.inl j) * h (Sum.inl j)) +
      ∑ j : Fin k, hazardJacobian y π i (Sum.inr j) * h (Sum.inr j)
  simp only [hazardJacobian_inl, hazardJacobian_inr, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

/-- Exact covariance congruence `J * survCovMatrix y π * Jᵀ = hazardCovDiag y π` whenever
`∀ j, y j ≠ 0`. -/
theorem hazardJacobian_mul_survCovMatrix_mul_transpose {k : ℕ} (y π : Fin k → ℝ)
    (hy : ∀ j, y j ≠ 0) :
    hazardJacobian y π * survCovMatrix y π * (hazardJacobian y π).transpose =
      hazardCovDiag y π := by
  ext i j
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, hazardJacobian_inl, hazardJacobian_inr,
    Matrix.transpose_apply, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, survCovMatrix_inl_inl, survCovMatrix_inl_inr,
    survCovMatrix_inr_inl, survCovMatrix_inr_inr, hazardCovDiag_def, trueHazard_def]
  have hyi : y i ≠ 0 := hy i
  have hyj : y j ≠ 0 := hy j
  rcases lt_trichotomy i j with hij | rfl | hij
  · have hmax : max i j = j := max_eq_right hij.le
    have hij_le : i ≤ j := hij.le
    have hji_le : ¬ (j ≤ i) := hij.not_ge
    have hne : i ≠ j := hij.ne
    simp only [hmax, hij_le, ↓reduceIte, hji_le, hne, Matrix.diagonal_apply_ne _ hne]
    field_simp [hyi, hyj]
    ring
  · have hmax : max i i = i := max_self i
    simp only [hmax, le_rfl, ↓reduceIte, Matrix.diagonal_apply_eq]
    field_simp [hyi]
    ring
  · have hmax : max i j = i := max_eq_left hij.le
    have hij_le : ¬ (i ≤ j) := hij.not_ge
    have hji_le : j ≤ i := hij.le
    have hne : i ≠ j := hij.ne'
    simp only [hmax, hij_le, ↓reduceIte, hji_le, hne, Matrix.diagonal_apply_ne _ hne]
    field_simp [hyi, hyj]
    ring

/-- `hazardCovDiag y π` is symmetric positive semidefinite whenever `0 < y_j` and `0 ≤ π_j ≤ y_j`.
-/
theorem posSemidef_hazardCovDiag {k : ℕ} {y π : Fin k → ℝ} (hy : ∀ j, 0 < y j)
    (hπ0 : ∀ j, 0 ≤ π j) (hπy : ∀ j, π j ≤ y j) :
    (hazardCovDiag y π).PosSemidef := by
  rw [hazardCovDiag_def]
  refine Matrix.PosSemidef.diagonal fun j ↦ ?_
  have h1 : 0 ≤ trueHazard y π j := by
    rw [trueHazard_def]
    exact div_nonneg (hπ0 j) (hy j).le
  have h2 : 0 ≤ 1 - trueHazard y π j := by
    rw [trueHazard_def, sub_nonneg, div_le_one (hy j)]
    exact hπy j
  exact div_nonneg (mul_nonneg h1 h2) (hy j).le

/-- Joint multivariate CLT for the discrete hazard vector:
`√N • (hazardEstVec - trueHazardVec)` converges in distribution to
`multivariateGaussian 0 (hazardCovDiag y π)`. -/
theorem tendstoInDistribution_hazardEst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {t : Fin k → ℝ} (hmono : StrictMono t)
    {Z : ℕ → Ω → ℝ} {Δ : ℕ → Ω → Bool}
    (hZ : Measurable (Z 0)) (hΔ : Measurable (Δ 0))
    (hindep : iIndepFun (fun i ω ↦ (Z i ω, Δ i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, Δ i ω)) (fun ω ↦ (Z 0 ω, Δ 0 ω)) P P)
    (hy : ∀ j, 0 < atRiskProb t (Z 0) P j) :
    let y := atRiskProb t (Z 0) P
    let π := eventProb t (Z 0) (Δ 0) P
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ √(N : ℝ) • (hazardEstVec t Z Δ N ω - trueHazardVec y π))
      atTop (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
      (fun _ ↦ P) (multivariateGaussian 0 (hazardCovDiag y π)) := by
  intro y π
  have hy_ne : ∀ j, y j ≠ 0 := fun j ↦ (hy j).ne'
  have hS : (survCovMatrix y π).PosSemidef := posSemidef_survCovMatrix hmono hZ hΔ
  have hcov : hazardCovDiag y π = hazardJacobian y π * survCovMatrix y π *
      (hazardJacobian y π).transpose :=
    (hazardJacobian_mul_survCovMatrix_mul_transpose y π hy_ne).symm
  have hpop : hazardMap (populationCountsVec y π) = trueHazardVec y π := by
    ext j
    rw [hazardMap_apply, populationCountsVec_inr, populationCountsVec_inl, trueHazardVec_apply,
      trueHazard_def]
  have hemp_clt := tendstoInDistribution_empiricalCounts hmono hZ hΔ hindep hident
  have hmap_meas : ∀ N : ℕ, AEMeasurable (fun ω ↦ hazardMap (empiricalCountsVec t Z Δ N ω)) P :=
    fun N ↦ measurable_hazardMap.comp_aemeasurable (aemeasurable_empiricalCountsVec t hident N)
  have hW_law : HasLaw (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
      (multivariateGaussian 0
        (hazardJacobian y π * survCovMatrix y π * (hazardJacobian y π).transpose))
      (multivariateGaussian 0 (hazardCovDiag y π)) := hcov ▸ HasLaw.id
  have hdelta := tendstoInDistribution_smul_sub_multivariateGaussian_toEuclideanLin
    (W := id) hS (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    hemp_clt HasLaw.id hmap_meas (hasFDerivAt_hazardMap y π hy_ne) hW_law
  have hcongr_ev : ∀ᶠ N : ℕ in atTop,
      (fun ω ↦ √(N : ℝ) • (hazardMap (empiricalCountsVec t Z Δ N ω) -
        hazardMap (populationCountsVec y π))) =ᵐ[P]
      fun ω ↦ √(N : ℝ) • (hazardEstVec t Z Δ N ω - trueHazardVec y π) := by
    refine eventually_atTop.mpr ⟨1, fun N hN ↦ .of_forall fun ω ↦ ?_⟩
    dsimp only
    rw [← hazardEstVec_eq_hazardMap t Z Δ hN ω, hpop]
  have hrhs_meas : ∀ N : ℕ,
      AEMeasurable (fun ω ↦ √(N : ℝ) • (hazardEstVec t Z Δ N ω - trueHazardVec y π)) P := by
    intro N
    rcases eq_or_ne N 0 with rfl | hN0
    · simp only [Nat.cast_zero, Real.sqrt_zero, zero_smul]; exact aemeasurable_const
    · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
      have heq : (fun ω ↦ √(N : ℝ) • (hazardEstVec t Z Δ N ω - trueHazardVec y π)) =
          fun ω ↦ √(N : ℝ) • (hazardMap (empiricalCountsVec t Z Δ N ω) - trueHazardVec y π) := by
        ext ω; rw [hazardEstVec_eq_hazardMap t Z Δ hN1 ω]
      rw [heq]
      exact (measurable_const_smul (√(N : ℝ))).comp_aemeasurable ((hmap_meas N).sub_const _)
  exact hdelta.congr' hrhs_meas hcongr_ev .rfl

/-- Asymptotic joint independence of the limiting Gaussian hazard vector (`\label{corollary}`(ii)):
under `multivariateGaussian 0 (hazardCovDiag y π)`, the coordinate functions are mutually
independent. -/
theorem iIndepFun_hazardLim_coord {k : ℕ} {y π : Fin k → ℝ} (hy : ∀ j, 0 < y j)
    (hπ0 : ∀ j, 0 ≤ π j) (hπy : ∀ j, π j ≤ y j) :
    iIndepFun (fun j (x : EuclideanSpace ℝ (Fin k)) ↦ x j)
      (multivariateGaussian 0 (hazardCovDiag y π)) := by
  have hcov : (hazardCovDiag y π).PosSemidef := posSemidef_hazardCovDiag hy hπ0 hπy
  have hgauss : HasGaussianLaw
      (fun x : EuclideanSpace ℝ (Fin k) ↦ fun j ↦ x j)
      (multivariateGaussian 0 (hazardCovDiag y π)) :=
    (IsGaussian.hasGaussianLaw_id (μ := multivariateGaussian 0 (hazardCovDiag y π))).map_equiv
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ))
  refine hgauss.iIndepFun_of_covariance_eq_zero fun i j hij ↦ ?_
  rw [covariance_eval_multivariateGaussian hcov i j, hazardCovDiag_def,
    Matrix.diagonal_apply_ne _ hij]

/-- Pairwise independence of distinct coordinates of `multivariateGaussian 0 (hazardCovDiag y π)`
(`cov(λHat_i, λHat_j) = 0` asymptotically for `i ≠ j`). -/
theorem indepFun_hazardLim_coord {k : ℕ} {y π : Fin k → ℝ} (hy : ∀ j, 0 < y j)
    (hπ0 : ∀ j, 0 ≤ π j) (hπy : ∀ j, π j ≤ y j) {i j : Fin k} (hij : i ≠ j) :
    IndepFun (fun x : EuclideanSpace ℝ (Fin k) ↦ x i) (fun x : EuclideanSpace ℝ (Fin k) ↦ x j)
      (multivariateGaussian 0 (hazardCovDiag y π)) :=
  (iIndepFun_hazardLim_coord hy hπ0 hπy).indepFun hij

/-- Marginal asymptotic normality and asymptotic variance of each discrete hazard coordinate
`hazardEst` (`\label{corollary}`(i) & (iii)). -/
theorem tendstoInDistribution_hazardEst_coord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {t : Fin k → ℝ} (hmono : StrictMono t)
    {Z : ℕ → Ω → ℝ} {Δ : ℕ → Ω → Bool}
    (hZ : Measurable (Z 0)) (hΔ : Measurable (Δ 0))
    (hindep : iIndepFun (fun i ω ↦ (Z i ω, Δ i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, Δ i ω)) (fun ω ↦ (Z 0 ω, Δ 0 ω)) P P)
    (hy : ∀ j, 0 < atRiskProb t (Z 0) P j) (j : Fin k) :
    let y := atRiskProb t (Z 0) P
    let π := eventProb t (Z 0) (Δ 0) P
    let v : ℝ := trueHazard y π j * (1 - trueHazard y π j) / y j
    have hv : 0 ≤ v := by
      have h1 : 0 ≤ trueHazard y π j := by
        rw [trueHazard_def]
        exact div_nonneg (eventProb_nonneg t (Z 0) (Δ 0) P j) (hy j).le
      have h2 : 0 ≤ 1 - trueHazard y π j := by
        rw [trueHazard_def, sub_nonneg, div_le_one (hy j)]
        exact eventProb_le_atRiskProb t (Z 0) (Δ 0) P j
      exact div_nonneg (mul_nonneg h1 h2) (hy j).le
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ √(N : ℝ) * (hazardEst (fun i : Fin N ↦ Z i ω)
        (fun i : Fin N ↦ Δ i ω) (t j) - trueHazard y π j))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 (NNReal.mk v hv)) := by
  intro y π v hv
  have hjoint := tendstoInDistribution_hazardEst hmono hZ hΔ hindep hident hy
  have hproj := hjoint.continuous_comp (g := fun x : EuclideanSpace ℝ (Fin k) ↦ x j)
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  have hS : (hazardCovDiag y π).PosSemidef := posSemidef_hazardCovDiag hy
    (fun r ↦ eventProb_nonneg t (Z 0) (Δ 0) P r)
    (fun r ↦ eventProb_le_atRiskProb t (Z 0) (Δ 0) P r)
  have hmp := measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := j)
  have hlaw : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) (hazardCovDiag y π)).map
      (fun x : EuclideanSpace ℝ (Fin k) ↦ x j) = gaussianReal 0 (NNReal.mk v hv) := by
    rw [hmp.map_eq, PiLp.zero_apply, hazardCovDiag_def, Matrix.diagonal_apply_eq]
    congr 1
    exact NNReal.coe_injective (Real.coe_toNNReal _ hv)
  have hpm : (⟨(multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) (hazardCovDiag y π)).map
      (fun x : EuclideanSpace ℝ (Fin k) ↦ x j), inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨(gaussianReal 0 (NNReal.mk v hv)).map id, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (hlaw.trans Measure.map_id.symm)
  refine ⟨hproj.forall_aemeasurable, aemeasurable_id, ?_⟩
  simpa only [Function.comp_def, PiLp.smul_apply, PiLp.sub_apply, hazardEstVec_apply,
    trueHazardVec_apply, smul_eq_mul] using (hpm ▸ hproj.tendsto)

/-- At-risk-count normalized hazard CLT (`√(n_j) * (λHat_j - λ_j) → N(0, λ_j (1 - λ_j))`),
corresponding directly to `A.Var(λHat_j) = λ_j (1 - λ_j) / n_j` in Corollary 2(iii). -/
theorem tendstoInDistribution_sqrt_atRisk_hazardEst_coord {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} {t : Fin k → ℝ} (hmono : StrictMono t)
    {Z : ℕ → Ω → ℝ} {Δ : ℕ → Ω → Bool}
    (hZ : Measurable (Z 0)) (hΔ : Measurable (Δ 0))
    (hindep : iIndepFun (fun i ω ↦ (Z i ω, Δ i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, Δ i ω)) (fun ω ↦ (Z 0 ω, Δ 0 ω)) P P)
    (hy : ∀ j, 0 < atRiskProb t (Z 0) P j) (j : Fin k) :
    let y := atRiskProb t (Z 0) P
    let π := eventProb t (Z 0) (Δ 0) P
    let v : ℝ := trueHazard y π j * (1 - trueHazard y π j)
    have hv : 0 ≤ v := by
      have h1 : 0 ≤ trueHazard y π j := by
        rw [trueHazard_def]
        exact div_nonneg (eventProb_nonneg t (Z 0) (Δ 0) P j) (hy j).le
      have h2 : 0 ≤ 1 - trueHazard y π j := by
        rw [trueHazard_def, sub_nonneg, div_le_one (hy j)]
        exact eventProb_le_atRiskProb t (Z 0) (Δ 0) P j
      exact mul_nonneg h1 h2
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ √(atRiskCount (fun i : Fin N ↦ Z i ω) (t j) : ℝ) *
        (hazardEst (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) (t j) - trueHazard y π j))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 (NNReal.mk v hv)) := by
  intro y π v hv
  have hcoord := tendstoInDistribution_hazardEst_coord hmono hZ hΔ hindep hident hy j
  have hyHat_meas : ∀ N : ℕ,
      AEMeasurable (fun ω ↦ yHatAt (fun i : Fin N ↦ Z i ω) (t j)) P :=
    fun N ↦ aemeasurable_yHatAt_grid t hident N j
  have hyHat_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N : ℕ ↦ (P.real {ω | ε ≤ dist (yHatAt (fun i : Fin N ↦ Z i ω) (t j)) (y j)}))
        atTop (𝓝 0) := by
    intro ε hε
    simpa only [Real.dist_eq] using tendsto_measure_zero_iff_tendsto_measureReal_zero.mp
      (tendsto_prob_lt_iff_le.mp (tendsto_prob_yHatAt hmono hZ hΔ hindep hident j) ε hε)
  have hjoint := hcoord.continuous_comp_prodMk_of_tendsto_measure_dist_ge
    (g := fun p : ℝ × ℝ ↦ √p.2 * p.1)
    ((Real.continuous_sqrt.comp continuous_snd).mul continuous_fst) hyHat_meas hyHat_prob
  have hv_div : 0 ≤ trueHazard y π j * (1 - trueHazard y π j) / y j := div_nonneg hv (hy j).le
  have hlim_law : (gaussianReal 0
      (NNReal.mk (trueHazard y π j * (1 - trueHazard y π j) / y j) hv_div)).map
      (fun x : ℝ ↦ √(y j) * x) = gaussianReal 0 (NNReal.mk v hv) := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    apply NNReal.coe_injective
    dsimp only [v]
    rw [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_mk, NNReal.coe_mk,
      Real.sq_sqrt (show 0 ≤ y j from (hy j).le), mul_div_cancel₀ _ (hy j).ne']
  have hpm : (⟨(gaussianReal 0 _).map (fun x : ℝ ↦ √(y j) * x), inferInstance⟩ :
      ProbabilityMeasure ℝ) = ⟨(gaussianReal 0 (NNReal.mk v hv)).map id, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (hlim_law.trans Measure.map_id.symm)
  have heq_fn : (fun (N : ℕ) ω ↦ √(yHatAt (fun i : Fin N ↦ Z i ω) (t j)) *
      (√(N : ℝ) * (hazardEst (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) (t j) -
        trueHazard y π j))) =
      fun (N : ℕ) ω ↦ √(atRiskCount (fun i : Fin N ↦ Z i ω) (t j) : ℝ) *
        (hazardEst (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) (t j) -
          trueHazard y π j) := by
    ext N ω
    rcases eq_or_ne N 0 with rfl | hN0
    · simp
    · rw [yHatAt_def, Fintype.card_fin, Real.sqrt_div (Nat.cast_nonneg _), ← mul_assoc,
        div_mul_cancel₀ _ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0))).ne']
  rw [heq_fn] at hjoint
  exact ⟨hjoint.forall_aemeasurable, aemeasurable_id, hpm ▸ hjoint.tendsto⟩

end HazardAsymptotics

section LogSurvivalAndGreenwood

/-- Log-survival functional `v ↦ ∑ j, Real.log (1 - v j)` on hazard vectors. -/
noncomputable def logSurvOfHazards {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∑ j : Fin k, Real.log (1 - v j)

/-- Definitional expansion of `logSurvOfHazards`. -/
theorem logSurvOfHazards_def {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) :
    logSurvOfHazards v = ∑ j : Fin k, Real.log (1 - v j) := by rfl

/-- Fréchet derivative of `logSurvOfHazards` at any hazard vector `v` with `∀ j, v j ≠ 1`. -/
theorem hasFDerivAt_logSurvOfHazards {k : ℕ} {v : EuclideanSpace ℝ (Fin k)} (hv : ∀ j, v j ≠ 1) :
    HasFDerivAt logSurvOfHazards (innerSL ℝ (WithLp.toLp 2 fun j ↦ -(1 - v j)⁻¹)) v := by
  have hterm : ∀ j : Fin k, HasFDerivAt (fun x : EuclideanSpace ℝ (Fin k) ↦ Real.log (1 - x j))
      (-(1 - v j)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) j) v := fun j ↦ by
    have hproj : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin k) ↦ x j)
        (EuclideanSpace.proj (𝕜 := ℝ) j) v :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) (-(1 - v j)⁻¹) (v j) := by
      have h1 := ((hasDerivAt_id' (v j)).const_sub 1).log (sub_ne_zero.mpr (hv j).symm)
      refine h1.congr_deriv ?_
      ring
    refine (hlog.hasFDerivAt.comp v hproj).congr_fderiv ?_
    ext h
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_apply, smul_eq_mul, mul_comm, EuclideanSpace.coe_proj]
  have hsum := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin k)))
    fun j _ ↦ hterm j
  refine hsum.congr_fderiv ?_
  ext h
  simp only [sum_apply, smul_apply, smul_eq_mul, EuclideanSpace.coe_proj, innerSL_apply_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Quadratic form of the log-survival gradient against `hazardCovDiag y π` equals
`trueGreenwoodSum y π`. -/
theorem logSurvGrad_dot_hazardCovDiag {k : ℕ} {y π : Fin k → ℝ}
    (hy : ∀ j, y j ≠ 0) (hysub : ∀ j, y j - π j ≠ 0) :
    (WithLp.toLp 2 fun j ↦ -(1 - trueHazard y π j)⁻¹).ofLp ⬝ᵥ
      (hazardCovDiag y π).mulVec (WithLp.toLp 2 fun j ↦ -(1 - trueHazard y π j)⁻¹).ofLp =
      trueGreenwoodSum y π := by
  simp only [dotProduct, Matrix.mulVec_diagonal, hazardCovDiag_def, trueHazard_def,
    trueGreenwoodSum_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hyj := hy j
  have hys := hysub j
  have h1sub : 1 - π j / y j = (y j - π j) / y j := by field_simp [hyj]
  rw [h1sub]
  field_simp [hyj, hys]

/-- Nonnegativity of `trueGreenwoodSum` whenever `0 ≤ π j` and `0 < y j - π j`. -/
theorem trueGreenwoodSum_nonneg {k : ℕ} {y π : Fin k → ℝ}
    (hπ : ∀ j, 0 ≤ π j) (hy_sub : ∀ j, 0 < y j - π j) : 0 ≤ trueGreenwoodSum y π := by
  rw [trueGreenwoodSum_def]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  have hyj : 0 < y j := (hy_sub j).trans_le (sub_le_self _ (hπ j))
  exact div_nonneg (hπ j) (mul_pos hyj (hy_sub j)).le

/-- Nonnegativity of `trueGreenwoodScale` whenever `0 ≤ π j` and `0 < y j - π j`. -/
theorem trueGreenwoodScale_nonneg {k : ℕ} {y π : Fin k → ℝ}
    (hπ : ∀ j, 0 ≤ π j) (hy_sub : ∀ j, 0 < y j - π j) : 0 ≤ trueGreenwoodScale y π := by
  rw [trueGreenwoodScale_def]
  exact mul_nonneg (sq_nonneg _) (trueGreenwoodSum_nonneg hπ hy_sub)

/-- Asymptotic normality and variance of `log(kaplanMeier)` (`\label{lemma}`(i)):
`√N * (log(kaplanMeier) - log S)` converges in distribution to
`gaussianReal 0 (NNReal.mk (trueGreenwoodSum y π) ...)`. -/
theorem tendstoInDistribution_log_kaplanMeier {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {t : Fin k → ℝ} (hmono : StrictMono t)
    {Z : ℕ → Ω → ℝ} {Δ : ℕ → Ω → Bool}
    (hZ : Measurable (Z 0)) (hΔ : Measurable (Δ 0))
    (hindep : iIndepFun (fun i ω ↦ (Z i ω, Δ i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, Δ i ω)) (fun ω ↦ (Z 0 ω, Δ 0 ω)) P P)
    {x : ℝ} (hx : ∀ j, t j ≤ x)
    (hcov : ∀ᵐ ω ∂P, Δ 0 ω = true → Z 0 ω ≤ x → Z 0 ω ∈ Set.range t)
    (hy_sub : ∀ j, 0 < atRiskProb t (Z 0) P j - eventProb t (Z 0) (Δ 0) P j) :
    let y := atRiskProb t (Z 0) P
    let π := eventProb t (Z 0) (Δ 0) P
    let S := trueSurvival y π
    let v : ℝ := trueGreenwoodSum y π
    have hv : 0 ≤ v := trueGreenwoodSum_nonneg (fun j ↦ eventProb_nonneg t (Z 0) (Δ 0) P j) hy_sub
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ √(N : ℝ) * (Real.log (kaplanMeier (fun i : Fin N ↦ Z i ω)
        (fun i : Fin N ↦ Δ i ω) x) - Real.log S))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 (NNReal.mk v hv)) := by
  intro y π S v hv
  have hy_pos : ∀ j, 0 < y j := fun j ↦
    (hy_sub j).trans_le (sub_le_self _ (eventProb_nonneg t (Z 0) (Δ 0) P j))
  have h1sub_pos : ∀ j, 0 < 1 - trueHazard y π j := fun j ↦ by
    rw [trueHazard_def, sub_pos, div_lt_one (hy_pos j)]
    linarith [hy_sub j]
  have h1sub_ne : ∀ j, trueHazardVec y π j ≠ 1 := fun j ↦ by
    rw [trueHazardVec_apply]; exact ne_of_lt (by linarith [h1sub_pos j])
  have hS_log : logSurvOfHazards (trueHazardVec y π) = Real.log S := by
    rw [logSurvOfHazards_def]
    simp_rw [trueHazardVec_apply, trueHazard_def]
    rw [← Real.log_prod fun j _ ↦ by
      have := h1sub_pos j; rw [trueHazard_def] at this; exact this.ne']
    dsimp only [S]
    rw [trueSurvival_def]
  let grad : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun j ↦ -(1 - trueHazard y π j)⁻¹
  have hgrad_eq : (WithLp.toLp 2 fun j ↦ -(1 - trueHazardVec y π j)⁻¹) = grad := by
    ext j
    simp only [trueHazardVec_apply, grad]
  have hgrad_var : grad.ofLp ⬝ᵥ (hazardCovDiag y π).mulVec grad.ofLp = v :=
    logSurvGrad_dot_hazardCovDiag (fun j ↦ (hy_pos j).ne') (fun j ↦ (hy_sub j).ne')
  have hcov_psd : (hazardCovDiag y π).PosSemidef := posSemidef_hazardCovDiag hy_pos
    (fun r ↦ eventProb_nonneg t (Z 0) (Δ 0) P r)
    (fun r ↦ eventProb_le_atRiskProb t (Z 0) (Δ 0) P r)
  have hhaz_clt := tendstoInDistribution_hazardEst hmono hZ hΔ hindep hident hy_pos
  have hhaz_vec_meas : ∀ N : ℕ, AEMeasurable (hazardEstVec t Z Δ N) P := by
    intro N
    rcases eq_or_ne N 0 with rfl | hN0
    · have h0 : hazardEstVec t Z Δ 0 = fun _ ↦ 0 := by
        ext ω j
        simp [hazardEstVec_apply]
      rw [h0]
      exact aemeasurable_const
    · have heq : hazardEstVec t Z Δ N = fun ω ↦ hazardMap (empiricalCountsVec t Z Δ N ω) := by
        ext ω j; exact congrArg (· j) (hazardEstVec_eq_hazardMap t Z Δ (Nat.pos_of_ne_zero hN0) ω)
      rw [heq]
      exact measurable_hazardMap.comp_aemeasurable (aemeasurable_empiricalCountsVec t hident N)
  have hlog_meas : Measurable (logSurvOfHazards (k := k)) := by
    change Measurable fun u : EuclideanSpace ℝ (Fin k) ↦ ∑ j : Fin k, Real.log (1 - u j)
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    exact Real.measurable_log.comp (measurable_const.sub
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable)
  have hlog_haz_meas :
      ∀ N : ℕ, AEMeasurable (fun ω ↦ logSurvOfHazards (hazardEstVec t Z Δ N ω)) P :=
    fun N ↦ hlog_meas.comp_aemeasurable (hhaz_vec_meas N)
  have hW_law : HasLaw (id : ℝ → ℝ)
      (gaussianReal 0 (NNReal.mk (grad.ofLp ⬝ᵥ (hazardCovDiag y π).mulVec grad.ofLp)
        (hcov_psd.dotProduct_mulVec_nonneg grad.ofLp)))
      (gaussianReal 0 (NNReal.mk v hv)) := by
    have hv_eq : NNReal.mk (grad.ofLp ⬝ᵥ (hazardCovDiag y π).mulVec grad.ofLp)
        (hcov_psd.dotProduct_mulVec_nonneg grad.ofLp) = NNReal.mk v hv :=
      NNReal.coe_injective hgrad_var
    exact hv_eq ▸ HasLaw.id
  have hdelta_haz := tendstoInDistribution_smul_sub_gaussianReal_of_hasFDerivAt
    (W := id) hcov_psd (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    hhaz_clt HasLaw.id hlog_haz_meas (hgrad_eq ▸ hasFDerivAt_logSurvOfHazards h1sub_ne) hW_law
  have hkm_log_meas : ∀ N : ℕ, AEMeasurable
      (fun ω ↦ √(N : ℝ) * (Real.log (kaplanMeier (fun i : Fin N ↦ Z i ω)
        (fun i : Fin N ↦ Δ i ω) x) - Real.log S)) P := by
    intro N
    rcases eq_or_ne N 0 with rfl | hN0
    · simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul]; exact aemeasurable_const
    · have hkm_m := aemeasurable_kaplanMeier_grid hmono hZ hΔ hident hx hcov
        (Nat.pos_of_ne_zero hN0)
      exact aemeasurable_const.mul ((Real.measurable_log.comp_aemeasurable hkm_m).sub_const _)
  refine tendstoInDistribution_of_tendsto_measure_dist_ge' hdelta_haz hkm_log_meas fun ε hε ↦ ?_
  have hbad_sum : Tendsto (fun N : ℕ ↦ ∑ j : Fin k,
      P {ω | (1 - trueHazard y π j) / 2 < |hazardEst (fun i : Fin N ↦ Z i ω)
        (fun i : Fin N ↦ Δ i ω) (t j) - trueHazard y π j|}) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ fun j _ ↦
        tendsto_prob_hazardEst hmono hZ hΔ hindep hident (hy_pos j)
          ((1 - trueHazard y π j) / 2) (half_pos (h1sub_pos j))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbad_sum (fun _ ↦ bot_le) ?_
  intro N
  have hle_sum : P {ω | ε ≤ dist
      (√(N : ℝ) * (Real.log (kaplanMeier (fun i : Fin N ↦ Z i ω)
        (fun i : Fin N ↦ Δ i ω) x) - Real.log S))
      (√(N : ℝ) * (logSurvOfHazards (hazardEstVec t Z Δ N ω) -
        logSurvOfHazards (trueHazardVec y π)))} ≤
      ∑ j : Fin k, P {ω | (1 - trueHazard y π j) / 2 < |hazardEst (fun i : Fin N ↦ Z i ω)
        (fun i : Fin N ↦ Δ i ω) (t j) - trueHazard y π j|} := by
    calc P {ω | ε ≤ dist _ _}
        ≤ P ({ω | ¬ ∀ i : Fin N, Δ i ω = true → Z i ω ≤ x → Z i ω ∈ Set.range t} ∪
            ⋃ j : Fin k, {ω | (1 - trueHazard y π j) / 2 < |hazardEst (fun i : Fin N ↦ Z i ω)
              (fun i : Fin N ↦ Δ i ω) (t j) - trueHazard y π j|}) := by
          refine measure_mono fun ω hω ↦ ?_
          change ε ≤ dist _ _ at hω
          by_contra hnot
          simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_not,
            not_exists] at hnot
          obtain ⟨hcovN, hlt⟩ := hnot
          have hne1 : ∀ j : Fin k, 1 - hazardEst (fun i : Fin N ↦ Z i ω)
              (fun i : Fin N ↦ Δ i ω) (t j) ≠ 0 := fun j ↦ by
            have hle := (abs_sub_lt_iff.mp (by linarith [hlt j, h1sub_pos j] :
              |hazardEst (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) (t j) -
                trueHazard y π j| < 1 - trueHazard y π j)).1
            have hlt1 : hazardEst (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) (t j) < 1 := by
              linarith
            exact sub_ne_zero.mpr hlt1.ne'
          have hlog_eq : Real.log (kaplanMeier (fun i : Fin N ↦ Z i ω)
              (fun i : Fin N ↦ Δ i ω) x) = logSurvOfHazards (hazardEstVec t Z Δ N ω) := by
            rw [kaplanMeier_eq_grid_prod t hmono hx _ _ hcovN, logSurvOfHazards_def]
            simp_rw [hazardEstVec_apply, hazardEst_def]
            exact Real.log_prod fun j _ ↦ by simpa only [hazardEst_def] using hne1 j
          rw [hlog_eq, hS_log, dist_self] at hω
          exact not_le_of_gt hε hω
      _ ≤ P {ω | ¬ ∀ i : Fin N, Δ i ω = true → Z i ω ≤ x → Z i ω ∈ Set.range t} +
            P (⋃ j : Fin k, {ω | (1 - trueHazard y π j) / 2 < |hazardEst (fun i : Fin N ↦ Z i ω)
              (fun i : Fin N ↦ Δ i ω) (t j) - trueHazard y π j|}) :=
          measure_union_le _ _
      _ = P (⋃ j : Fin k, {ω | (1 - trueHazard y π j) / 2 < |hazardEst (fun i : Fin N ↦ Z i ω)
            (fun i : Fin N ↦ Δ i ω) (t j) - trueHazard y π j|}) := by
          have h0 : P {ω | ¬ ∀ i : Fin N, Δ i ω = true → Z i ω ≤ x → Z i ω ∈ Set.range t} = 0 :=
            ae_iff.mp (ae_forall_grid_cov hZ hΔ hident hcov N)
          rw [h0, zero_add]
      _ ≤ ∑ j : Fin k, P {ω | (1 - trueHazard y π j) / 2 < |hazardEst (fun i : Fin N ↦ Z i ω)
            (fun i : Fin N ↦ Δ i ω) (t j) - trueHazard y π j|} :=
          measure_iUnion_fintype_le _ _
  exact hle_sum

/-- Greenwood's theorem:
`√N * (kaplanMeier - trueSurvival y π)` converges in distribution to
`gaussianReal 0 (NNReal.mk (trueGreenwoodScale y π) ...)`. -/
theorem tendstoInDistribution_kaplanMeier {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {t : Fin k → ℝ} (hmono : StrictMono t)
    {Z : ℕ → Ω → ℝ} {Δ : ℕ → Ω → Bool}
    (hZ : Measurable (Z 0)) (hΔ : Measurable (Δ 0))
    (hindep : iIndepFun (fun i ω ↦ (Z i ω, Δ i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, Δ i ω)) (fun ω ↦ (Z 0 ω, Δ 0 ω)) P P)
    {x : ℝ} (hx : ∀ j, t j ≤ x)
    (hcov : ∀ᵐ ω ∂P, Δ 0 ω = true → Z 0 ω ≤ x → Z 0 ω ∈ Set.range t)
    (hy_sub : ∀ j, 0 < atRiskProb t (Z 0) P j - eventProb t (Z 0) (Δ 0) P j) :
    let y := atRiskProb t (Z 0) P
    let π := eventProb t (Z 0) (Δ 0) P
    let S := trueSurvival y π
    let σSq : ℝ := trueGreenwoodScale y π
    have hσSq : 0 ≤ σSq :=
      trueGreenwoodScale_nonneg (fun j ↦ eventProb_nonneg t (Z 0) (Δ 0) P j) hy_sub
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ √(N : ℝ) * (kaplanMeier (fun i : Fin N ↦ Z i ω)
        (fun i : Fin N ↦ Δ i ω) x - S))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 (NNReal.mk σSq hσSq)) := by
  intro y π S σSq hσSq
  have hy_pos : ∀ j, 0 < y j := fun j ↦
    (hy_sub j).trans_le (sub_le_self _ (eventProb_nonneg t (Z 0) (Δ 0) P j))
  have hS_pos : 0 < S := by
    dsimp only [S]
    rw [trueSurvival_def]
    refine Finset.prod_pos fun j _ ↦ ?_
    rw [sub_pos, div_lt_one (hy_pos j)]
    linarith [hy_sub j]
  have hlog_clt := tendstoInDistribution_log_kaplanMeier hmono hZ hΔ hindep hident hx hcov hy_sub
  have hexp_meas : ∀ N : ℕ, AEMeasurable (fun ω ↦ Real.exp (Real.log
      (kaplanMeier (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x))) P := by
    intro N
    rcases eq_or_ne N 0 with rfl | hN0
    · simp_rw [kaplanMeier_of_isEmpty]; exact aemeasurable_const
    · exact (Real.continuous_exp.measurable.comp Real.measurable_log).comp_aemeasurable
        (aemeasurable_kaplanMeier_grid hmono hZ hΔ hident hx hcov (Nat.pos_of_ne_zero hN0))
  have hdelta_exp := delta_method_sqrt hlog_clt hexp_meas (Real.hasDerivAt_exp (Real.log S))
  rw [Real.exp_log hS_pos] at hdelta_exp
  have hv_eq : NNReal.mk (S ^ 2) (sq_nonneg S) *
      NNReal.mk (trueGreenwoodSum y π)
        (trueGreenwoodSum_nonneg (fun j ↦ eventProb_nonneg t (Z 0) (Δ 0) P j) hy_sub) =
      NNReal.mk σSq hσSq := by
    ext; simp [σSq, trueGreenwoodScale_def, S]
  rw [hv_eq] at hdelta_exp
  have hkm_meas : ∀ N : ℕ, AEMeasurable
      (fun ω ↦ √(N : ℝ) * (kaplanMeier (fun i : Fin N ↦ Z i ω)
        (fun i : Fin N ↦ Δ i ω) x - S)) P := by
    intro N
    rcases eq_or_ne N 0 with rfl | hN0
    · simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul]; exact aemeasurable_const
    · exact aemeasurable_const.mul
        ((aemeasurable_kaplanMeier_grid hmono hZ hΔ hident hx hcov
          (Nat.pos_of_ne_zero hN0)).sub_const S)
  refine tendstoInDistribution_of_tendsto_measure_dist_ge' hdelta_exp hkm_meas fun ε hε ↦ ?_
  have hkm_cons := tendsto_prob_kaplanMeier hmono hZ hΔ hindep hident hx hcov hy_pos
    (S / 2) (half_pos hS_pos)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hkm_cons (fun _ ↦ bot_le) ?_
  intro N
  refine measure_mono fun ω hω ↦ ?_
  change ε ≤ dist _ _ at hω
  change S / 2 < |kaplanMeier (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x - S|
  by_contra hnot
  have hkm_pos : 0 < kaplanMeier (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x := by
    have hle := (abs_sub_lt_iff.mp (by linarith [not_lt.mp hnot, hS_pos] :
      |kaplanMeier (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x - S| < S)).2
    linarith
  rw [Real.exp_log hkm_pos, dist_self] at hω
  exact not_le_of_gt hε hω

/-- General asymptotic coverage theorem for two-sided Wald confidence intervals across varying
probability spaces `(Ω i, P i)` along a countably generated filter `l`. -/
theorem tendsto_prob_mem_waldConfidenceInterval {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter ι} [l.IsCountablyGenerated]
    {est seSq : (i : ι) → Ω i → ℝ} {r : ι → ℝ} {Z : Ω' → ℝ} {θ v α : ℝ}
    (hv : 0 < v) (hr : ∀ᶠ i in l, 0 < r i)
    (hW : TendstoInDistribution (fun i ω ↦ r i * (est i ω - θ)) l Z P P')
    (hZ : HasLaw Z (gaussianReal 0 (NNReal.mk v hv.le)) P')
    (hse_meas : ∀ i, AEMeasurable (seSq i) (P i))
    (hse_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ P i {ω | ε < |(r i) ^ 2 * seSq i ω - v|}) l (𝓝 0))
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun i ↦ (P i).real {ω | θ ∈ waldConfidenceInterval (est i ω) √(seSq i ω) α})
      l (𝓝 (1 - α)) := by
  have hV_meas : ∀ i, AEMeasurable (fun ω ↦ (r i) ^ 2 * seSq i ω) (P i) :=
    fun i ↦ aemeasurable_const.mul (hse_meas i)
  have hZ' : HasLaw Z (gaussianReal 0 ⟨v, hv.le⟩) P' := hZ
  have hstud := tendstoInDistribution_ite_pos_div_sqrt_gaussianReal hv hW hZ' hV_meas hse_prob
    (HasLaw.id (μ := gaussianReal 0 1))
  have hq_lim := tendsto_prob_abs_gt_gaussianQuantile_of_tendstoInDistribution
    hstud HasLaw.id hα
  have hnonpos : Tendsto (fun i ↦ (P i).real {ω | (r i) ^ 2 * seSq i ω ≤ 0}) l (𝓝 0) :=
    tendsto_measure_zero_iff_tendsto_measureReal_zero.mp
      (tendsto_prob_nonpos_of_tendsto_prob_pos hv hse_prob)
  set q : ℝ := (gaussianReal 0 1).quantile (1 - α / 2)
  have hle_lim : Tendsto (fun i ↦ (P i).real {ω | |if 0 < (r i) ^ 2 * seSq i ω then
      (r i * (est i ω - θ)) / √((r i) ^ 2 * seSq i ω) else 0| ≤ q}) l (𝓝 (1 - α)) := by
    have hcomp : Tendsto (fun i ↦ 1 - (P i).real {ω | q < |if 0 < (r i) ^ 2 * seSq i ω then
        (r i * (est i ω - θ)) / √((r i) ^ 2 * seSq i ω) else 0|}) l (𝓝 (1 - α)) :=
      tendsto_const_nhds.sub hq_lim
    refine hcomp.congr fun i ↦ ?_
    have hmeas_ite : AEMeasurable (fun ω ↦ |if 0 < (r i) ^ 2 * seSq i ω then
        (r i * (est i ω - θ)) / √((r i) ^ 2 * seSq i ω) else 0|) (P i) :=
      continuous_abs.measurable.comp_aemeasurable (hstud.forall_aemeasurable i)
    have hset : {ω | |if 0 < (r i) ^ 2 * seSq i ω then
        (r i * (est i ω - θ)) / √((r i) ^ 2 * seSq i ω) else 0| ≤ q} =
        {ω | q < |if 0 < (r i) ^ 2 * seSq i ω then
          (r i * (est i ω - θ)) / √((r i) ^ 2 * seSq i ω) else 0|}ᶜ := by
      ext ω; simp [not_lt]
    rw [hset, probReal_compl_eq_one_sub₀ (nullMeasurableSet_lt aemeasurable_const hmeas_ite)]
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hr, (Metric.tendsto_nhds.mp hle_lim) (ε / 2) (half_pos hε),
    (Metric.tendsto_nhds.mp hnonpos) (ε / 2) (half_pos hε)] with i hri hli hni
  rw [Real.dist_eq] at hli hni ⊢
  rw [sub_zero, abs_of_nonneg measureReal_nonneg] at hni
  set A : Set (Ω i) := {ω | θ ∈ waldConfidenceInterval (est i ω) √(seSq i ω) α}
  set B : Set (Ω i) := {ω | |if 0 < (r i) ^ 2 * seSq i ω then
    (r i * (est i ω - θ)) / √((r i) ^ 2 * seSq i ω) else 0| ≤ q}
  set E : Set (Ω i) := {ω | (r i) ^ 2 * seSq i ω ≤ 0}
  have hAB_pos : ∀ ω, 0 < (r i) ^ 2 * seSq i ω → (ω ∈ A ↔ ω ∈ B) := fun ω hpos ↦ by
    have hse_pos : 0 < seSq i ω := pos_of_mul_pos_right hpos (sq_nonneg (r i))
    have hsqrt_pos : 0 < √(seSq i ω) := Real.sqrt_pos.mpr hse_pos
    have hsqrt_eq : √((r i) ^ 2 * seSq i ω) = r i * √(seSq i ω) := by
      rw [Real.sqrt_mul (sq_nonneg (r i)), Real.sqrt_sq hri.le]
    have hdiv_eq : (r i * (est i ω - θ)) / √((r i) ^ 2 * seSq i ω) =
        (est i ω - θ) / √(seSq i ω) := by
      rw [hsqrt_eq, mul_div_mul_left _ _ hri.ne']
    change θ ∈ waldConfidenceInterval (est i ω) √(seSq i ω) α ↔
      |if 0 < (r i) ^ 2 * seSq i ω then
        (r i * (est i ω - θ)) / √((r i) ^ 2 * seSq i ω) else 0| ≤ q
    rw [mem_waldConfidenceInterval_iff, ite_eq_left hpos, hdiv_eq, abs_div,
      abs_of_pos hsqrt_pos, div_le_iff₀ hsqrt_pos]
  have hA_le : (P i).real A ≤ (P i).real B + (P i).real E := by
    have hsub : A ⊆ B ∪ E := fun ω hωA ↦ by
      rcases le_or_gt ((r i) ^ 2 * seSq i ω) 0 with hle | hlt
      · exact Or.inr hle
      · exact Or.inl ((hAB_pos ω hlt).mp hωA)
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have hB_le : (P i).real B ≤ (P i).real A + (P i).real E := by
    have hsub : B ⊆ A ∪ E := fun ω hωB ↦ by
      rcases le_or_gt ((r i) ^ 2 * seSq i ω) 0 with hle | hlt
      · exact Or.inr hle
      · exact Or.inl ((hAB_pos ω hlt).mpr hωB)
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have hdiff : |(P i).real A - (P i).real B| ≤ (P i).real E := abs_sub_le_iff.mpr
    ⟨by linarith, by linarith⟩
  calc |(P i).real A - (1 - α)| ≤ |(P i).real A - (P i).real B| + |(P i).real B - (1 - α)| :=
        abs_sub_le _ _ _
    _ ≤ (P i).real E + |(P i).real B - (1 - α)| := add_le_add hdiff le_rfl
    _ < ε := by linarith [(abs_lt.mp hli).1, (abs_lt.mp hli).2]

/-- `ℝ≥0∞`-measure form of `tendsto_prob_mem_waldConfidenceInterval`. -/
theorem tendsto_measure_mem_waldConfidenceInterval {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter ι} [l.IsCountablyGenerated]
    {est seSq : (i : ι) → Ω i → ℝ} {r : ι → ℝ} {Z : Ω' → ℝ} {θ v α : ℝ}
    (hv : 0 < v) (hr : ∀ᶠ i in l, 0 < r i)
    (hW : TendstoInDistribution (fun i ω ↦ r i * (est i ω - θ)) l Z P P')
    (hZ : HasLaw Z (gaussianReal 0 (NNReal.mk v hv.le)) P')
    (hse_meas : ∀ i, AEMeasurable (seSq i) (P i))
    (hse_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ P i {ω | ε < |(r i) ^ 2 * seSq i ω - v|}) l (𝓝 0))
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun i ↦ P i {ω | θ ∈ waldConfidenceInterval (est i ω) √(seSq i ω) α})
      l (𝓝 (ENNReal.ofReal (1 - α))) :=
  (ENNReal.tendsto_ofReal
    (tendsto_prob_mem_waldConfidenceInterval hv hr hW hZ hse_meas hse_prob hα)).congr
    fun _ ↦ MeasureTheory.ofReal_measureReal

/-- Studentized asymptotic normality of the Kaplan–Meier estimator normalized by Greenwood's
standard error: `(kaplanMeier - S) / √greenwoodVar → gaussianReal 0 1` when
`0 < trueGreenwoodScale y π`. -/
theorem tendstoInDistribution_studentized_kaplanMeier {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} {t : Fin k → ℝ} (hmono : StrictMono t)
    {Z : ℕ → Ω → ℝ} {Δ : ℕ → Ω → Bool}
    (hZ : Measurable (Z 0)) (hΔ : Measurable (Δ 0))
    (hindep : iIndepFun (fun i ω ↦ (Z i ω, Δ i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, Δ i ω)) (fun ω ↦ (Z 0 ω, Δ 0 ω)) P P)
    {x : ℝ} (hx : ∀ j, t j ≤ x)
    (hcov : ∀ᵐ ω ∂P, Δ 0 ω = true → Z 0 ω ≤ x → Z 0 ω ∈ Set.range t)
    (hy_sub : ∀ j, 0 < atRiskProb t (Z 0) P j - eventProb t (Z 0) (Δ 0) P j)
    (hσSq_pos : 0 < trueGreenwoodScale (atRiskProb t (Z 0) P) (eventProb t (Z 0) (Δ 0) P)) :
    let y := atRiskProb t (Z 0) P
    let π := eventProb t (Z 0) (Δ 0) P
    let S := trueSurvival y π
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ (kaplanMeier (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x - S) /
        √(greenwoodVar (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) := by
  intro y π S
  have hkm := tendstoInDistribution_kaplanMeier hmono hZ hΔ hindep hident hx hcov hy_sub
  have hgw_meas : ∀ N : ℕ,
      AEMeasurable (fun ω ↦ (N : ℝ) * greenwoodVar (fun i : Fin N ↦ Z i ω)
        (fun i : Fin N ↦ Δ i ω) x) P := by
    intro N
    rcases eq_or_ne N 0 with rfl | hN0
    · simp only [Nat.cast_zero, zero_mul]; exact aemeasurable_const
    · exact aemeasurable_const.mul (aemeasurable_greenwoodVar_grid hmono hZ hΔ hident hx hcov
        (Nat.pos_of_ne_zero hN0))
  have hgw_prob := tendsto_prob_mul_greenwoodVar hmono hZ hΔ hindep hident hx hcov hy_sub
  have hZ_law : HasLaw (id : ℝ → ℝ)
      (gaussianReal 0 ⟨trueGreenwoodScale y π, hσSq_pos.le⟩)
      (gaussianReal 0 (NNReal.mk (trueGreenwoodScale y π)
        (trueGreenwoodScale_nonneg (fun j ↦ eventProb_nonneg t (Z 0) (Δ 0) P j) hy_sub))) :=
    HasLaw.id
  have hite := tendstoInDistribution_ite_pos_div_sqrt_gaussianReal hσSq_pos hkm hZ_law
    hgw_meas hgw_prob (HasLaw.id (μ := gaussianReal 0 1))
  have hcongr_ev : ∀ᶠ N : ℕ in atTop,
      (fun ω ↦ if 0 < (N : ℝ) * greenwoodVar (fun i : Fin N ↦ Z i ω)
          (fun i : Fin N ↦ Δ i ω) x then
        (√(N : ℝ) * (kaplanMeier (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x - S)) /
          √((N : ℝ) * greenwoodVar (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x)
        else 0) =ᵐ[P]
      fun ω ↦ (kaplanMeier (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x - S) /
        √(greenwoodVar (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x) := by
    refine eventually_atTop.mpr ⟨1, fun N hN ↦ .of_forall fun ω ↦ ?_⟩
    have hNpos : (0 : ℝ) < (N : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.pos_iff_ne_zero.mp hN))
    have hsqrt_pos : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hNpos
    have hgv_nn : 0 ≤ greenwoodVar (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x :=
      greenwoodVar_nonneg _ _ _
    rcases eq_or_lt_of_le hgv_nn with hgv0 | hgv_pos
    · simp [← hgv0]
    · have hpos : 0 < (N : ℝ) * greenwoodVar (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x :=
        mul_pos hNpos hgv_pos
      dsimp only
      rw [ite_eq_left hpos, Real.sqrt_mul hNpos.le, mul_div_mul_left _ _ hsqrt_pos.ne']
  have hstud_meas : ∀ N : ℕ, AEMeasurable
      (fun ω ↦ (kaplanMeier (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x - S) /
        √(greenwoodVar (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x)) P := by
    intro N
    rcases eq_or_ne N 0 with rfl | hN0
    · simp_rw [greenwoodVar_of_isEmpty, Real.sqrt_zero, div_zero]; exact aemeasurable_const
    · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
      exact ((aemeasurable_kaplanMeier_grid hmono hZ hΔ hident hx hcov hN1).sub_const S).div
        (Real.continuous_sqrt.measurable.comp_aemeasurable
          (aemeasurable_greenwoodVar_grid hmono hZ hΔ hident hx hcov hN1))
  exact hite.congr' hstud_meas hcongr_ev .rfl

/-- Asymptotic `(1 - α)` coverage (`Measure.real` form) of the pointwise two-sided Wald confidence
interval for the Kaplan–Meier survival curve using Greenwood's standard error. -/
theorem tendsto_prob_mem_kaplanMeierWaldCI {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {t : Fin k → ℝ} (hmono : StrictMono t)
    {Z : ℕ → Ω → ℝ} {Δ : ℕ → Ω → Bool}
    (hZ : Measurable (Z 0)) (hΔ : Measurable (Δ 0))
    (hindep : iIndepFun (fun i ω ↦ (Z i ω, Δ i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, Δ i ω)) (fun ω ↦ (Z 0 ω, Δ 0 ω)) P P)
    {x α : ℝ} (hx : ∀ j, t j ≤ x)
    (hcov : ∀ᵐ ω ∂P, Δ 0 ω = true → Z 0 ω ≤ x → Z 0 ω ∈ Set.range t)
    (hy_sub : ∀ j, 0 < atRiskProb t (Z 0) P j - eventProb t (Z 0) (Δ 0) P j)
    (hσSq_pos : 0 < trueGreenwoodScale (atRiskProb t (Z 0) P) (eventProb t (Z 0) (Δ 0) P))
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    let y := atRiskProb t (Z 0) P
    let π := eventProb t (Z 0) (Δ 0) P
    let S := trueSurvival y π
    Tendsto (fun N : ℕ ↦ P.real {ω | S ∈ waldConfidenceInterval
        (kaplanMeier (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x)
        √(greenwoodVar (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x) α})
      atTop (𝓝 (1 - α)) := by
  intro y π S
  have hkm := tendstoInDistribution_kaplanMeier hmono hZ hΔ hindep hident hx hcov hy_sub
  have hgv_meas : ∀ N : ℕ, AEMeasurable
      (fun ω ↦ greenwoodVar (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x) P := by
    intro N
    rcases eq_or_ne N 0 with rfl | hN0
    · simp_rw [greenwoodVar_of_isEmpty]; exact aemeasurable_const
    · exact aemeasurable_greenwoodVar_grid hmono hZ hΔ hident hx hcov (Nat.pos_of_ne_zero hN0)
  have hgv_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun N : ℕ ↦
      P {ω | ε < |(√(N : ℝ)) ^ 2 * greenwoodVar (fun i : Fin N ↦ Z i ω)
        (fun i : Fin N ↦ Δ i ω) x - trueGreenwoodScale y π|}) atTop (𝓝 0) := by
    intro ε hε
    simpa only [Real.sq_sqrt (Nat.cast_nonneg _)] using
      tendsto_prob_mul_greenwoodVar hmono hZ hΔ hindep hident hx hcov hy_sub ε hε
  have hr : ∀ᶠ N : ℕ in atTop, 0 < √(N : ℝ) :=
    eventually_atTop.mpr ⟨1, fun N hN ↦ Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)⟩
  have hZ_law : HasLaw (id : ℝ → ℝ)
      (gaussianReal 0 (NNReal.mk (trueGreenwoodScale y π) hσSq_pos.le))
      (gaussianReal 0 (NNReal.mk (trueGreenwoodScale y π)
        (trueGreenwoodScale_nonneg (fun j ↦ eventProb_nonneg t (Z 0) (Δ 0) P j) hy_sub))) :=
    HasLaw.id
  exact tendsto_prob_mem_waldConfidenceInterval hσSq_pos hr hkm hZ_law hgv_meas hgv_prob hα

/-- Asymptotic `(1 - α)` coverage (`ℝ≥0∞` measure form) of the pointwise two-sided Wald confidence
interval for the Kaplan–Meier survival curve using Greenwood's standard error. -/
theorem tendsto_measure_mem_kaplanMeierWaldCI {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {t : Fin k → ℝ} (hmono : StrictMono t)
    {Z : ℕ → Ω → ℝ} {Δ : ℕ → Ω → Bool}
    (hZ : Measurable (Z 0)) (hΔ : Measurable (Δ 0))
    (hindep : iIndepFun (fun i ω ↦ (Z i ω, Δ i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, Δ i ω)) (fun ω ↦ (Z 0 ω, Δ 0 ω)) P P)
    {x α : ℝ} (hx : ∀ j, t j ≤ x)
    (hcov : ∀ᵐ ω ∂P, Δ 0 ω = true → Z 0 ω ≤ x → Z 0 ω ∈ Set.range t)
    (hy_sub : ∀ j, 0 < atRiskProb t (Z 0) P j - eventProb t (Z 0) (Δ 0) P j)
    (hσSq_pos : 0 < trueGreenwoodScale (atRiskProb t (Z 0) P) (eventProb t (Z 0) (Δ 0) P))
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    let y := atRiskProb t (Z 0) P
    let π := eventProb t (Z 0) (Δ 0) P
    let S := trueSurvival y π
    Tendsto (fun N : ℕ ↦ P {ω | S ∈ waldConfidenceInterval
        (kaplanMeier (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x)
        √(greenwoodVar (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x) α})
      atTop (𝓝 (ENNReal.ofReal (1 - α))) :=
  (ENNReal.tendsto_ofReal
    (tendsto_prob_mem_kaplanMeierWaldCI hmono hZ hΔ hindep hident hx hcov hy_sub
      hσSq_pos hα)).congr fun _ ↦ MeasureTheory.ofReal_measureReal

end LogSurvivalAndGreenwood

end Papers.arxiv_2406_07994
