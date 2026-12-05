module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matilde Gargiani, Robin Sieber, Efe Balta,
   Dominic Liao-McPherson, John Lygeros, "Inexact Policy Iteration Methods for Large-Scale
   Markov Decision Processes", arXiv:2404.06136, https://arxiv.org/abs/2404.06136. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import Papers.arxiv_2404_06136.Defs
public import Papers.arxiv_2404_06136.MatrixSpectrum
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
public import TauCeti.Analysis.Matrix.Spectrum

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Richardson and Steepest Descent Solvers for Policy Evaluation

This module formalizes the shifted policy-evaluation linear system, Richardson's method (value
iteration at `ν = 1`, `ℓ_∞` monotone contraction, spectral-radius acceleration on regular MDPs,
and preconditioned Jacobi/Gauss-Seidel/SOR bridges), and exact line-search steepest descent
(quadratic-functional optimality, Kantorovich's inequality, and global Q-linear convergence in the
`(I - γ P^π)ᵀ (I - γ P^π)` energy norm) of Matilde Gargiani, Robin Sieber, Efe Balta, Dominic
Liao-McPherson, and John Lygeros, *Inexact Policy Iteration Methods for Large-Scale Markov
Decision Processes* (`arXiv:2404.06136v1`), under standard Lean axioms.

## Main declarations

- `DiscountedMDP.richardsonIterMatrix`, `DiscountedMDP.richardsonDeltaStep`,
  `DiscountedMDP.richardsonStep`, `DiscountedMDP.richardsonIterates`,
  `DiscountedMDP.richardsonStep_one_eq_policyBellmanOp`,
  `DiscountedMDP.richardsonContractionBound`,
  `DiscountedMDP.norm_richardsonIterates_succ_sub_policyCost_le`,
  `DiscountedMDP.richardsonLowerBound`, `DiscountedMDP.richardsonUpperBound`,
  `DiscountedMDP.richardson_accelerated_rate_of_isRegular`.
- `DiscountedMDP.peQuadraticFunctional`, `DiscountedMDP.normalMatrix`,
  `DiscountedMDP.posDef_normalMatrix`, `DiscountedMDP.steepestDescentDeltaStep`,
  `DiscountedMDP.steepestDescentStep`, `DiscountedMDP.steepestDescentIterates`,
  `DiscountedMDP.steepestDescentRate`, `DiscountedMDP.kantorovich_inequality`,
  `DiscountedMDP.energyNorm_steepestDescentIterates_succ_sub_le`.

## Source correspondence

- `sn-article.tex:1051-1102` (`\label{eq: policy_eval}`, `\label{eq: RICH_iteration}`,
  `\label{prop: VI_Rich}`): `richardsonIterMatrix`, `richardsonDeltaStep`, `richardsonStep`,
  `richardsonIterates`, `add_richardsonDeltaStep_sub`, `richardsonStep_one_eq_policyBellmanOp`.
- `sn-article.tex:1106-1138` (`\label{prop: Rich_monotone_conv}`, `\label{eq: upper-bound_CN}`):
  `richardsonContractionBound`, `linfty_opNorm_richardsonIterMatrix_le`,
  `norm_richardsonIterates_succ_sub_policyCost_le`, `richardsonContractionBound_one_isMinOn`.
- `sn-article.tex:1140-1221` (`\label{th: Rich_acceleration}`, `\label{eq: preconditioned_Rich}`,
  `\label{eq: lower_bound_Rich_interval}`): `richardsonLowerBound`, `richardsonUpperBound`,
  `richardson_accelerated_rate_of_isRegular`, `policyJacobian_splittings`.
- `sn-article.tex:1231-1266` (`\label{eq: quadratic_functional}`,
  `\label{eq: steepest_descent_iteration}`): `peQuadraticFunctional`, `normalMatrix`,
  `posDef_normalMatrix`, `steepestDescentIterates`, `kantorovich_inequality`,
  `energyNorm_steepestDescentIterates_succ_sub_le`.
-/

@[expose] public section

namespace Papers.arxiv_2404_06136
open Filter Finset Matrix Polynomial ProbabilityTheory
namespace DiscountedMDP

/-! ### Section 4.2.1: Shifted Policy Evaluation System and Richardson's Method -/

section Richardson
open scoped BigOperators NNReal Matrix.Norms.Operator

/-- Upper bound `h(ν, γ) = |ν - 1| / ν + γ / ν` on the `ℓ_∞` operator norm of `M_{Rich,ν}`. -/
noncomputable def richardsonContractionBound (ν γ : ℝ) : ℝ := |ν - 1| / ν + γ / ν
lemma richardsonContractionBound_def (ν γ : ℝ) :
    richardsonContractionBound ν γ = |ν - 1| / ν + γ / ν := rfl
/-- Evaluating `richardsonContractionBound` at `ν = 1` gives `γ`. -/
@[simp] theorem richardsonContractionBound_one (γ : ℝ) : richardsonContractionBound 1 γ = γ := by
  simp [richardsonContractionBound_def]
/-- Reduced quadratic discriminant `(γ^2 - 1) Im(λ)^2 + (1 - γ Re(λ))^2` for eigenvalue `λ`. -/
abbrev richardsonDiscriminant (γ : ℝ) (lam : ℂ) : ℝ :=
  (γ ^ 2 - 1) * lam.im ^ 2 + (1 - γ * lam.re) ^ 2
/-- Lower quadratic-interval root `ν_1(λ)` for discount factor `γ` and eigenvalue `λ`. -/
noncomputable def richardsonNu1 (γ : ℝ) (lam : ℂ) : ℝ :=
  ((1 - γ * lam.re) - γ * Real.sqrt (richardsonDiscriminant γ lam)) / (1 - γ ^ 2)
lemma richardsonNu1_def (γ : ℝ) (lam : ℂ) :
    richardsonNu1 γ lam =
      ((1 - γ * lam.re) - γ * Real.sqrt (richardsonDiscriminant γ lam)) / (1 - γ ^ 2) := rfl
/-- Upper quadratic-interval root `ν_2(λ)` for discount factor `γ` and eigenvalue `λ`. -/
noncomputable def richardsonNu2 (γ : ℝ) (lam : ℂ) : ℝ :=
  ((1 - γ * lam.re) + γ * Real.sqrt (richardsonDiscriminant γ lam)) / (1 - γ ^ 2)
lemma richardsonNu2_def (γ : ℝ) (lam : ℂ) :
    richardsonNu2 γ lam =
      ((1 - γ * lam.re) + γ * Real.sqrt (richardsonDiscriminant γ lam)) / (1 - γ ^ 2) := rfl

section ScalarRichardsonBounds
variable {S A : Type*} [Fintype S] [Fintype A] (M : DiscountedMDP S A)
/-- For `ν > 0`, `h(ν, γ) < 1` if and only if `(1 + γ) / 2 < ν`. -/
theorem richardsonContractionBound_lt_one_iff {ν : ℝ} (hν : 0 < ν) :
    richardsonContractionBound ν M.γ < 1 ↔ (1 + M.γ) / 2 < ν := by
  rw [richardsonContractionBound_def, ← add_div, div_lt_one hν]; have hγ1 := M.γ_lt_one
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have habs := (abs_lt.mp (show |ν - 1| < ν - M.γ by linarith)).1; linarith
  · have habs : |ν - 1| < ν - M.γ := abs_lt.mpr ⟨by linarith, by linarith⟩; linarith
/-- Over all `ν > (1 + γ) / 2`, `h(ν, γ)` achieves its unique minimum value `γ` at `ν = 1`. -/
theorem richardsonContractionBound_one_isMinOn :
    richardsonContractionBound 1 M.γ = M.γ ∧
      IsMinOn (fun ν ↦ richardsonContractionBound ν M.γ) (Set.Ioi ((1 + M.γ) / 2)) 1 ∧
      ∀ ν > (1 + M.γ) / 2, M.γ ≤ richardsonContractionBound ν M.γ ∧
        (richardsonContractionBound ν M.γ = M.γ ↔ ν = 1) := by
  have haux : ∀ ν > (1 + M.γ) / 2, M.γ ≤ richardsonContractionBound ν M.γ ∧
      (richardsonContractionBound ν M.γ = M.γ ↔ ν = 1) := fun ν hν ↦ by
    have hν_pos : 0 < ν := by linarith [M.γ_pos]
    have hsub := M.one_sub_γ_pos; have hadd := M.one_add_γ_pos
    rw [richardsonContractionBound_def, ← add_div]; rcases le_or_gt 1 ν with hge | hlt
    · rw [abs_of_nonneg (sub_nonneg.mpr hge), le_div_iff₀ hν_pos, div_eq_iff hν_pos.ne']
      exact ⟨by nlinarith, ⟨fun _ ↦ by nlinarith, fun h1 ↦ by subst h1; ring⟩⟩
    · rw [abs_of_neg (sub_neg.mpr hlt), le_div_iff₀ hν_pos, div_eq_iff hν_pos.ne']
      exact ⟨by nlinarith, ⟨fun _ ↦ by nlinarith, fun h1 ↦ absurd h1 hlt.ne⟩⟩
  exact ⟨richardsonContractionBound_one M.γ,
    fun ν hν ↦ by simpa [richardsonContractionBound_one] using (haux ν hν).1, haux⟩
private lemma one_sub_γ_sq_pos : 0 < 1 - M.γ ^ 2 := by nlinarith [M.γ_pos, M.γ_lt_one]
private lemma richardsonDiscriminant_eq (lam : ℂ) :
    richardsonDiscriminant M.γ lam = (M.γ - lam.re) ^ 2 + (1 - M.γ ^ 2) * (1 - ‖lam‖ ^ 2) := by
  have hnsq : lam.re * lam.re + lam.im * lam.im = ‖lam‖ ^ 2 := by
    simpa [Complex.normSq_apply] using Complex.normSq_eq_norm_sq lam
  dsimp only [richardsonDiscriminant]; linear_combination (M.γ ^ 2 - 1) * hnsq
/-- For `‖lam‖ ≤ 1`, the reduced discriminant `(γ^2 - 1) Im(lam)^2 + (1 - γ Re(lam))^2 ≥ 0`. -/
theorem richardsonDiscriminant_nonneg {lam : ℂ} (hlam : ‖lam‖ ≤ 1) :
    0 ≤ (M.γ ^ 2 - 1) * lam.im ^ 2 + (1 - M.γ * lam.re) ^ 2 := by
  change 0 ≤ richardsonDiscriminant M.γ lam; rw [M.richardsonDiscriminant_eq lam]
  exact add_nonneg (sq_nonneg _)
    (mul_nonneg M.one_sub_γ_sq_pos.le (by nlinarith [norm_nonneg lam]))
private lemma abs_sub_le_sqrt_richardsonDiscriminant {lam : ℂ} (hlam : ‖lam‖ ≤ 1) :
    |M.γ - lam.re| ≤ Real.sqrt (richardsonDiscriminant M.γ lam) := by
  rw [← Real.sqrt_sq_eq_abs]; refine Real.sqrt_le_sqrt ?_; rw [M.richardsonDiscriminant_eq lam]
  have h1 : 0 ≤ 1 - ‖lam‖ ^ 2 := by nlinarith [norm_nonneg lam]
  linarith [mul_nonneg M.one_sub_γ_sq_pos.le h1]
private lemma richardsonNu1_and_nu2_one :
    richardsonNu1 M.γ 1 = (1 - M.γ) / (1 + M.γ) ∧ richardsonNu2 M.γ 1 = 1 := by
  have hsub := M.one_sub_γ_pos; have hadd := M.one_add_γ_pos
  have h12 : 1 - M.γ ^ 2 = (1 - M.γ) * (1 + M.γ) := by ring
  have hsqrt : Real.sqrt (richardsonDiscriminant M.γ 1) = 1 - M.γ := by
    simp [richardsonDiscriminant, Real.sqrt_sq hsub.le]
  refine ⟨?_, ?_⟩
  · rw [richardsonNu1_def, hsqrt, Complex.one_re, mul_one, h12]; field_simp [hsub.ne', hadd.ne']
  · rw [richardsonNu2_def, hsqrt, Complex.one_re, mul_one, h12]; field_simp [hsub.ne', hadd.ne']
private lemma one_le_richardsonNu2_of_norm_le_one {lam : ℂ} (hlam : ‖lam‖ ≤ 1) :
    1 ≤ richardsonNu2 M.γ lam := by
  rw [richardsonNu2_def, le_div_iff₀ M.one_sub_γ_sq_pos]
  nlinarith [M.γ_pos, (neg_le_abs _).trans (M.abs_sub_le_sqrt_richardsonDiscriminant hlam)]
private lemma richardsonNu1_le_one_and_eq_one_iff {lam : ℂ} (hlam : ‖lam‖ ≤ 1) :
    richardsonNu1 M.γ lam ≤ 1 ∧ (richardsonNu1 M.γ lam = 1 ↔ ‖lam‖ = 1 ∧ lam.re ≤ M.γ) := by
  have hD_nn : 0 ≤ richardsonDiscriminant M.γ lam := M.richardsonDiscriminant_nonneg hlam
  have hge := (le_abs_self _).trans (M.abs_sub_le_sqrt_richardsonDiscriminant hlam)
  refine ⟨by rw [richardsonNu1_def, div_le_one M.one_sub_γ_sq_pos]; nlinarith [M.γ_pos], ?_⟩
  rw [richardsonNu1_def, div_eq_one_iff_eq M.one_sub_γ_sq_pos.ne']
  refine ⟨fun heq ↦ ?_, fun ⟨hnorm_eq, hre_le⟩ ↦ ?_⟩
  · have hsqrt_eq : Real.sqrt (richardsonDiscriminant M.γ lam) = M.γ - lam.re := by
      nlinarith [M.γ_pos]
    have hsq : richardsonDiscriminant M.γ lam = (M.γ - lam.re) ^ 2 := by
      rw [← Real.sq_sqrt hD_nn, hsqrt_eq]
    rw [M.richardsonDiscriminant_eq lam] at hsq
    have h1 : 1 - ‖lam‖ ^ 2 = 0 := by nlinarith [M.one_sub_γ_sq_pos]
    exact ⟨by nlinarith [norm_nonneg lam],
      by linarith [Real.sqrt_nonneg (richardsonDiscriminant M.γ lam)]⟩
  · have hD_val : richardsonDiscriminant M.γ lam = (M.γ - lam.re) ^ 2 := by
      rw [M.richardsonDiscriminant_eq lam, hnorm_eq]; ring
    rw [hD_val, Real.sqrt_sq (sub_nonneg.mpr hre_le)]; ring
private lemma norm_one_sub_inv_mul_lt_iff_mem_Ioo {lam : ℂ} (hlam : ‖lam‖ ≤ 1) {ν : ℝ}
    (hν : 0 < ν) : ‖1 - (ν : ℂ)⁻¹ * (1 - (M.γ : ℂ) * lam)‖ < M.γ ↔
      ν ∈ Set.Ioo (richardsonNu1 M.γ lam) (richardsonNu2 M.γ lam) := by
  have hν_c : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.ne'
  set w : ℂ := ((ν : ℂ) - 1) + (M.γ : ℂ) * lam
  have hw_eq : (ν : ℂ) * (1 - (ν : ℂ)⁻¹ * (1 - (M.γ : ℂ) * lam)) = w := by
    dsimp only [w]; field_simp [hν_c]; ring
  have hnorm_w : ‖w‖ = ν * ‖1 - (ν : ℂ)⁻¹ * (1 - (M.γ : ℂ) * lam)‖ := by
    rw [← hw_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hν.le]
  have hpos := mul_pos hν M.γ_pos
  have hsq_iff : ‖w‖ < ν * M.γ ↔ ‖w‖ ^ 2 < (ν * M.γ) ^ 2 :=
    ⟨fun h ↦ sq_lt_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg w), abs_of_pos hpos]),
      fun h ↦ by nlinarith [norm_nonneg w]⟩
  have hw_sq : ‖w‖ ^ 2 = ((ν - 1) + M.γ * lam.re) ^ 2 + (M.γ * lam.im) ^ 2 := by
    have h1 : w.re * w.re + w.im * w.im = ‖w‖ ^ 2 := by
      simpa [Complex.normSq_apply] using Complex.normSq_eq_norm_sq w
    rw [← h1]; simp [w]; ring
  set a : ℝ := 1 - M.γ ^ 2; set b : ℝ := 1 - M.γ * lam.re
  set s : ℝ := M.γ * Real.sqrt (richardsonDiscriminant M.γ lam)
  have ha_pos : 0 < a := M.one_sub_γ_sq_pos
  have hs_nn : 0 ≤ s := mul_nonneg M.γ_nonneg (Real.sqrt_nonneg _)
  have hid : (a * ν - b) ^ 2 - s ^ 2 =
      a * (((ν - 1) + M.γ * lam.re) ^ 2 + (M.γ * lam.im) ^ 2 - (ν * M.γ) ^ 2) := by
    have hs_sq : s ^ 2 = M.γ ^ 2 * richardsonDiscriminant M.γ lam := by
      dsimp only [s]; rw [mul_pow, Real.sq_sqrt (M.richardsonDiscriminant_nonneg hlam)]
    rw [hs_sq]; dsimp only [a, b, richardsonDiscriminant]; ring
  have hIoo : ν ∈ Set.Ioo (richardsonNu1 M.γ lam) (richardsonNu2 M.γ lam) ↔
      (a * ν - b) ^ 2 < s ^ 2 := by
    rw [Set.mem_Ioo, richardsonNu1_def, richardsonNu2_def]
    change (b - s) / a < ν ∧ ν < (b + s) / a ↔ (a * ν - b) ^ 2 < s ^ 2
    rw [div_lt_iff₀ ha_pos, lt_div_iff₀ ha_pos]
    refine ⟨fun ⟨h1, h2⟩ ↦ sq_lt_sq.mpr ?_, fun h ↦ ?_⟩
    · rw [abs_of_nonneg hs_nn]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · have habs := abs_lt.mp (by simpa [abs_of_nonneg hs_nn] using sq_lt_sq.mp h)
      exact ⟨by linarith, by linarith⟩
  rw [← mul_lt_mul_iff_right₀ hν, ← hnorm_w, hsq_iff, hw_sq, hIoo]
  refine ⟨fun h ↦ by linarith [mul_neg_of_pos_of_neg ha_pos (sub_neg.mpr h), hid], fun h ↦ ?_⟩
  by_contra hge; push Not at hge; linarith [mul_nonneg ha_pos.le (sub_nonneg.mpr hge), hid]
end ScalarRichardsonBounds

section DecidableRichardson
variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] (M : DiscountedMDP S A)
/-- Equivalence between `(I - γ P^π) (θ - V̄) = -r^π(V̄)` and `(I - γ P^π) θ = g^π`. -/
theorem policyJacobian_mulVec_sub_eq_neg_policyResidual_iff (π : S → A) (Vbar θ : S → ℝ) :
    M.policyJacobian π *ᵥ (θ - Vbar) = -M.policyResidual π Vbar ↔
      M.policyJacobian π *ᵥ θ = M.policyCostVec π := by
  rw [mulVec_sub, M.policyResidual_eq_jacobian_mulVec_sub π Vbar, neg_sub]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ funext fun i ↦ by simp [congr_fun h i]⟩
  have hi := congr_fun h i; simp only [Pi.sub_apply] at hi; linarith
/-- Unique solvability of `(I - γ P^π) θ = g^π` by the policy value vector `V^π`. -/
theorem policyJacobian_mulVec_eq_policyCostVec_iff (π : S → A) (θ : S → ℝ) :
    M.policyJacobian π *ᵥ θ = M.policyCostVec π ↔ θ = M.policyCost π := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ M.policyJacobian_mulVec_policyCost π⟩
  have hinv := congr_arg ((M.policyJacobian π)⁻¹ *ᵥ ·) h
  rwa [mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (M.isUnit_policyJacobian π)),
    one_mulVec, M.policyJacobian_inv_mulVec_policyCostVec π] at hinv
/-- A vector `θ` solves `(I - γ P^π) (θ - V̄) = -r^π(V̄)` if and only if `θ = V^π`. -/
theorem policyJacobian_mulVec_sub_eq_neg_policyResidual_iff_eq_policyCost (π : S → A)
    (Vbar θ : S → ℝ) :
    M.policyJacobian π *ᵥ (θ - Vbar) = -M.policyResidual π Vbar ↔ θ = M.policyCost π :=
  (M.policyJacobian_mulVec_sub_eq_neg_policyResidual_iff π Vbar θ).trans
    (M.policyJacobian_mulVec_eq_policyCostVec_iff π θ)
/-- Iteration matrix `M_{Rich,ν} = I - ν⁻¹ (I - γ P^π)` of Richardson's method. -/
noncomputable def richardsonIterMatrix (π : S → A) (ν : ℝ) : Matrix S S ℝ :=
  1 - ν⁻¹ • M.policyJacobian π
lemma richardsonIterMatrix_def (π : S → A) (ν : ℝ) :
    M.richardsonIterMatrix π ν = 1 - ν⁻¹ • M.policyJacobian π := rfl
/-- Increment Richardson step via `Matrix.richardsonStep` with relaxation `ν⁻¹` and `-r^π(V̄)`. -/
noncomputable def richardsonDeltaStep (π : S → A) (ν : ℝ) (Vbar Δθ : S → ℝ) : S → ℝ :=
  (M.policyJacobian π).richardsonStep ν⁻¹ (-M.policyResidual π Vbar) Δθ
lemma richardsonDeltaStep_def (π : S → A) (ν : ℝ) (Vbar Δθ : S → ℝ) : M.richardsonDeltaStep π ν
    Vbar Δθ = (M.policyJacobian π).richardsonStep ν⁻¹ (-M.policyResidual π Vbar) Δθ := rfl
/-- Matrix-vector form `M_{Rich,ν} Δθ - ν⁻¹ r^π(V̄)` of one increment Richardson step. -/
theorem richardsonDeltaStep_eq_mulVec_sub (π : S → A) (ν : ℝ) (Vbar Δθ : S → ℝ) :
    M.richardsonDeltaStep π ν Vbar Δθ =
      M.richardsonIterMatrix π ν *ᵥ Δθ - ν⁻¹ • M.policyResidual π Vbar := by
  rw [richardsonDeltaStep_def, Matrix.richardsonStep_eq_one_sub_smul_mulVec_add,
    richardsonIterMatrix_def, smul_neg, ← sub_eq_add_neg]
/-- Value-vector Richardson step on `(I - γ P^π) θ = g^π` with relaxation `ν⁻¹`. -/
noncomputable def richardsonStep (π : S → A) (ν : ℝ) (θ : S → ℝ) : S → ℝ :=
  (M.policyJacobian π).richardsonStep ν⁻¹ (M.policyCostVec π) θ
lemma richardsonStep_def (π : S → A) (ν : ℝ) (θ : S → ℝ) :
    M.richardsonStep π ν θ = (M.policyJacobian π).richardsonStep ν⁻¹ (M.policyCostVec π) θ := rfl
/-- Sequence of Richardson policy-evaluation iterates `θ_i = (richardsonStep π ν)^[i] V₀`. -/
noncomputable def richardsonIterates (π : S → A) (ν : ℝ) (V₀ : S → ℝ) (i : ℕ) : S → ℝ :=
  (M.richardsonStep π ν)^[i] V₀
lemma richardsonIterates_def (π : S → A) (ν : ℝ) (V₀ : S → ℝ) (i : ℕ) :
    M.richardsonIterates π ν V₀ i = (M.richardsonStep π ν)^[i] V₀ := rfl
/-- Initial Richardson iterate at `i = 0`. -/
@[simp, grind =] theorem richardsonIterates_zero (π : S → A) (ν : ℝ) (V₀ : S → ℝ) :
    M.richardsonIterates π ν V₀ 0 = V₀ := rfl
/-- One-step recurrence `θ_{i+1} = richardsonStep π ν θ_i` for Richardson iterates. -/
@[simp, grind =] theorem richardsonIterates_succ (π : S → A) (ν : ℝ) (V₀ : S → ℝ) (i : ℕ) :
    M.richardsonIterates π ν V₀ (i + 1) =
      M.richardsonStep π ν (M.richardsonIterates π ν V₀ i) :=
  Function.iterate_succ_apply' (M.richardsonStep π ν) i V₀
/-- Shift-invariance `V̄ + richardsonDeltaStep π ν V̄ (θ - V̄) = richardsonStep π ν θ`. -/
theorem add_richardsonDeltaStep_sub (π : S → A) (ν : ℝ) (Vbar θ : S → ℝ) :
    Vbar + M.richardsonDeltaStep π ν Vbar (θ - Vbar) = M.richardsonStep π ν θ := by
  rw [richardsonDeltaStep_def, richardsonStep_def, Matrix.richardsonStep_def,
    Matrix.richardsonStep_def, M.policyResidual_eq_jacobian_mulVec_sub π Vbar, mulVec_sub]
  ext s; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
/-- Iterated shift-invariance `V̄ + (richardsonDeltaStep π ν V̄)^[i] (V₀ - V̄) = θ_i`. -/
theorem add_iterate_richardsonDeltaStep_sub (π : S → A) (ν : ℝ) (Vbar V₀ : S → ℝ) (i : ℕ) :
    Vbar + (M.richardsonDeltaStep π ν Vbar)^[i] (V₀ - Vbar) = M.richardsonIterates π ν V₀ i := by
  induction i with
  | zero => ext s; simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', richardsonIterates_succ, ← ih]
    conv_lhs => rw [show (M.richardsonDeltaStep π ν Vbar)^[i] (V₀ - Vbar) =
      (Vbar + (M.richardsonDeltaStep π ν Vbar)^[i] (V₀ - Vbar)) - Vbar by ext s; simp]
    exact M.add_richardsonDeltaStep_sub π ν Vbar _
/-- The policy value vector `V^π` is a fixed point of `richardsonStep π ν` for every `ν`. -/
@[simp] theorem richardsonStep_policyCost (π : S → A) (ν : ℝ) :
    M.richardsonStep π ν (M.policyCost π) = M.policyCost π := by
  rw [richardsonStep_def, Matrix.richardsonStep_def, M.policyJacobian_mulVec_policyCost π,
    sub_self, smul_zero, add_zero]
/-- Error propagation identity `richardsonStep π ν θ - V^π = M_{Rich,ν} (θ - V^π)`. -/
theorem richardsonStep_sub_policyCost (π : S → A) (ν : ℝ) (θ : S → ℝ) :
    M.richardsonStep π ν θ - M.policyCost π =
      M.richardsonIterMatrix π ν *ᵥ (θ - M.policyCost π) := by
  conv_lhs => rw [← M.richardsonStep_policyCost π ν]
  rw [richardsonStep_def, richardsonStep_def, Matrix.richardsonStep_eq_one_sub_smul_mulVec_add,
    Matrix.richardsonStep_eq_one_sub_smul_mulVec_add, richardsonIterMatrix_def,
    add_sub_add_right_eq_sub, ← mulVec_sub]
/-- At `ν = 1`, the Richardson iteration matrix `M_{Rich,1}` equals `γ P^π`. -/
@[simp] theorem richardsonIterMatrix_one (π : S → A) :
    M.richardsonIterMatrix π 1 = M.γ • M.policyMatrix π := by
  rw [richardsonIterMatrix_def, policyJacobian_def, inv_one, one_smul, sub_sub_cancel]
/-- Policy value iteration `T_π` is the instance of Richardson's method obtained at `ν = 1`. -/
@[simp] theorem richardsonStep_one_eq_policyBellmanOp (π : S → A) (θ : S → ℝ) :
    M.richardsonStep π 1 θ = M.policyBellmanOp π θ := by
  rw [richardsonStep_def, Matrix.richardsonStep_eq_one_sub_smul_mulVec_add,
    ← richardsonIterMatrix_def, M.richardsonIterMatrix_one π, inv_one, one_smul, smul_mulVec,
    M.policyBellmanOp_eq_add_smul_mulVec π θ, add_comm]
/-- Adding `V̄` to the `ν = 1` increment Richardson step from `θ - V̄` recovers `T_π θ`. -/
theorem add_richardsonDeltaStep_one_sub_eq_policyBellmanOp (π : S → A) (Vbar θ : S → ℝ) :
    Vbar + M.richardsonDeltaStep π 1 Vbar (θ - Vbar) = M.policyBellmanOp π θ := by
  rw [M.add_richardsonDeltaStep_sub, M.richardsonStep_one_eq_policyBellmanOp]
/-- Decomposition `M_{Rich,ν} = ((ν - 1) / ν) I + (γ / ν) P^π` for `ν ≠ 0`. -/
theorem richardsonIterMatrix_eq_smul_one_add_smul_policyMatrix (π : S → A) {ν : ℝ} (hν : ν ≠ 0) :
    M.richardsonIterMatrix π ν =
      ((ν - 1) / ν) • (1 : Matrix S S ℝ) + (M.γ / ν) • M.policyMatrix π := by
  rw [richardsonIterMatrix_def, policyJacobian_def]; ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; field_simp [hν]
  ring
/-- For `ν > 0`, the `ℓ_∞` operator norm of `M_{Rich,ν}` is bounded above by `h(ν, γ)`. -/
theorem linfty_opNorm_richardsonIterMatrix_le (π : S → A) {ν : ℝ} (hν : 0 < ν) :
    ‖M.richardsonIterMatrix π ν‖ ≤ richardsonContractionBound ν M.γ := by
  rw [M.richardsonIterMatrix_eq_smul_one_add_smul_policyMatrix π hν.ne',
    richardsonContractionBound_def]
  have h1le : ‖(1 : Matrix S S ℝ)‖ ≤ 1 := by
    rw [Matrix.linfty_opNorm_def]; change ↑(Finset.univ.sup fun i : S ↦
      ∑ j : S, ‖(1 : Matrix S S ℝ) i j‖₊) ≤ (1 : ℝ)
    exact_mod_cast Finset.sup_le fun i _ ↦ by simp [Matrix.one_apply, apply_ite nnNorm]
  have hPle := linfty_opNorm_le_one_of_isStochasticMatrix (M.isStochasticMatrix_policyMatrix π)
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hν]
    exact mul_le_of_le_one_right (div_nonneg (abs_nonneg _) hν.le) h1le
  · rw [norm_smul, Real.norm_of_nonneg (div_nonneg M.γ_nonneg hν.le)]
    exact mul_le_of_le_one_right (div_nonneg M.γ_nonneg hν.le) hPle
/-- Monotone `ℓ_∞` contraction of Richardson iterates whenever `(1 + γ) / 2 < ν`. -/
theorem norm_richardsonIterates_succ_sub_policyCost_le (π : S → A) {ν : ℝ}
    (hν : (1 + M.γ) / 2 < ν) : richardsonContractionBound ν M.γ < 1 ∧
      ∀ (V₀ : S → ℝ) (i : ℕ), ‖M.richardsonIterates π ν V₀ (i + 1) - M.policyCost π‖ ≤
        richardsonContractionBound ν M.γ * ‖M.richardsonIterates π ν V₀ i - M.policyCost π‖ := by
  have hν_pos : 0 < ν := by linarith [M.γ_pos]
  refine ⟨(M.richardsonContractionBound_lt_one_iff hν_pos).mpr hν, fun V₀ i ↦ ?_⟩
  rw [richardsonIterates_succ, M.richardsonStep_sub_policyCost π ν]
  exact (Matrix.linfty_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_right
    (M.linfty_opNorm_richardsonIterMatrix_le π hν_pos) (norm_nonneg _))
/-- Global convergence `θ_i → V^π` of Richardson iterates whenever `(1 + γ) / 2 < ν`. -/
theorem tendsto_richardsonIterates (π : S → A) {ν : ℝ} (hν : (1 + M.γ) / 2 < ν) (V₀ : S → ℝ) :
    Tendsto (M.richardsonIterates π ν V₀) atTop (nhds (M.policyCost π)) := by
  obtain ⟨hlt, hstep⟩ := M.norm_richardsonIterates_succ_sub_policyCost_le π hν
  have hν_pos : 0 < ν := by linarith [M.γ_pos]
  have hnn : 0 ≤ richardsonContractionBound ν M.γ :=
    add_nonneg (div_nonneg (abs_nonneg _) hν_pos.le) (div_nonneg M.γ_nonneg hν_pos.le)
  have hpow : ∀ i : ℕ, ‖M.richardsonIterates π ν V₀ i - M.policyCost π‖ ≤
      richardsonContractionBound ν M.γ ^ i * ‖V₀ - M.policyCost π‖ := fun i ↦ by
    induction i with
    | zero => simp
    | succ i ih =>
      exact (hstep V₀ i).trans ((mul_le_mul_of_nonneg_left ih hnn).trans_eq (by ring))
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hpow
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hnn hlt).mul_const _))
/-- Finite set `Λ(P^π)` of complex eigenvalues of `P^π`. -/
noncomputable def policySpectrumFinset (π : S → A) : Finset ℂ := by
  classical exact ((M.policyMatrix π).map Complex.ofReal).charpoly.roots.toFinset
/-- Membership in `policySpectrumFinset π` coincides with membership in the complex spectrum. -/
@[simp] theorem mem_policySpectrumFinset_iff (π : S → A) {lam : ℂ} :
    lam ∈ M.policySpectrumFinset π ↔
      lam ∈ spectrum ℂ ((M.policyMatrix π).map Complex.ofReal) := by
  classical rw [policySpectrumFinset, Multiset.mem_toFinset,
    Polynomial.mem_roots ((Matrix.charpoly_monic _).ne_zero),
    Matrix.mem_spectrum_iff_isRoot_charpoly]
/-- On a nonempty state space, `policySpectrumFinset π` is nonempty (`1 ∈ Λ(P^π)`). -/
theorem policySpectrumFinset_nonempty [Nonempty S] (π : S → A) :
    (M.policySpectrumFinset π).Nonempty :=
  ⟨1, (M.mem_policySpectrumFinset_iff π).mpr (M.one_mem_spectrum_policyMatrix π)⟩
/-- Lower bound `ν̲ = max_{λ ∈ Λ(P^π)} ν_1(λ)` of the accelerated Richardson interval. -/
noncomputable def richardsonLowerBound [Nonempty S] (π : S → A) : ℝ :=
  (M.policySpectrumFinset π).sup' (M.policySpectrumFinset_nonempty π) (richardsonNu1 M.γ)
lemma richardsonLowerBound_def [Nonempty S] (π : S → A) : M.richardsonLowerBound π =
    (M.policySpectrumFinset π).sup' (M.policySpectrumFinset_nonempty π) (richardsonNu1 M.γ) := rfl
/-- Upper bound `ν̄ = min_{λ ∈ Λ(P^π)} ν_2(λ)` of the accelerated Richardson interval. -/
noncomputable def richardsonUpperBound [Nonempty S] (π : S → A) : ℝ :=
  (M.policySpectrumFinset π).inf' (M.policySpectrumFinset_nonempty π) (richardsonNu2 M.γ)
lemma richardsonUpperBound_def [Nonempty S] (π : S → A) : M.richardsonUpperBound π =
    (M.policySpectrumFinset π).inf' (M.policySpectrumFinset_nonempty π) (richardsonNu2 M.γ) := rfl
/-- On a nonempty state space, `(1 - γ) / (1 + γ) ≤ ν̲`, so `0 < ν̲`. -/
theorem pos_richardsonLowerBound [Nonempty S] (π : S → A) :
    (1 - M.γ) / (1 + M.γ) ≤ M.richardsonLowerBound π ∧ 0 < M.richardsonLowerBound π := by
  have hle : (1 - M.γ) / (1 + M.γ) ≤ M.richardsonLowerBound π :=
    M.richardsonNu1_and_nu2_one.1 ▸ Finset.le_sup' (richardsonNu1 M.γ)
      ((M.mem_policySpectrumFinset_iff π).mpr (M.one_mem_spectrum_policyMatrix π))
  exact ⟨hle, lt_of_lt_of_le (div_pos M.one_sub_γ_pos M.one_add_γ_pos) hle⟩
/-- On a nonempty state space, `ν̲ ≤ 1`. -/
theorem richardsonLowerBound_le_one [Nonempty S] (π : S → A) : M.richardsonLowerBound π ≤ 1 :=
  Finset.sup'_le _ _ fun _ h ↦ (M.richardsonNu1_le_one_and_eq_one_iff
    (M.norm_le_one_of_mem_spectrum_policyMatrix π ((M.mem_policySpectrumFinset_iff π).mp h))).1
/-- On a nonempty state space, the upper interval endpoint satisfies `ν̄ = 1`. -/
@[simp] theorem richardsonUpperBound_eq_one [Nonempty S] (π : S → A) :
    M.richardsonUpperBound π = 1 := by
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun _ hlam ↦ M.one_le_richardsonNu2_of_norm_le_one
    (M.norm_le_one_of_mem_spectrum_policyMatrix π ((M.mem_policySpectrumFinset_iff π).mp hlam)))
  exact M.richardsonNu1_and_nu2_one.2 ▸ Finset.inf'_le (richardsonNu2 M.γ)
    ((M.mem_policySpectrumFinset_iff π).mpr (M.one_mem_spectrum_policyMatrix π))
/-- Affine spectral mapping for `M_{Rich,ν}` when `ν ≠ 0`. -/
theorem mem_spectrum_richardsonIterMatrix_iff (π : S → A) {ν : ℝ} (hν : ν ≠ 0) {μ : ℂ} :
    μ ∈ spectrum ℂ ((M.richardsonIterMatrix π ν).map Complex.ofReal) ↔
      ∃ lam ∈ spectrum ℂ ((M.policyMatrix π).map Complex.ofReal),
        μ = 1 - (ν : ℂ)⁻¹ * (1 - (M.γ : ℂ) * lam) := by
  have hmap : (M.richardsonIterMatrix π ν).map Complex.ofReal =
      1 - (ν : ℂ)⁻¹ • (M.policyJacobian π).map Complex.ofReal := by
    ext i j; by_cases hij : i = j <;> simp [richardsonIterMatrix_def, hij]
  have hν_c : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν
  rw [hmap, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
  refine ⟨fun ⟨z, hz, hMz⟩ ↦ ?_, fun ⟨lam, hlam, hμ⟩ ↦ ?_⟩
  · rw [sub_mulVec, one_mulVec, smul_mulVec] at hMz; set ξ : ℂ := (ν : ℂ) * (1 - μ)
    have hξ : ξ ∈ spectrum ℂ ((M.policyJacobian π).map Complex.ofReal) := by
      refine Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨z, hz, funext fun i ↦ ?_⟩
      have hi := congr_fun hMz i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      have hmul : (ν : ℂ)⁻¹ * (((M.policyJacobian π).map Complex.ofReal *ᵥ z) i) =
          (1 - μ) * z i := by linear_combination -hi
      rw [← mul_inv_cancel_left₀ hν_c (((M.policyJacobian π).map Complex.ofReal *ᵥ z) i), hmul]
      simp only [ξ]; ring
    obtain ⟨lam, hlam, hξ_eq⟩ := (M.mem_spectrum_policyJacobian_iff π).mp hξ
    exact ⟨lam, hlam, by rw [← hξ_eq]; dsimp only [ξ]; field_simp [hν_c]; ring⟩
  · subst hμ; obtain ⟨z, hz, hJz⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp
      ((M.mem_spectrum_policyJacobian_iff π).mpr ⟨lam, hlam, rfl⟩)
    refine ⟨z, hz, ?_⟩; rw [sub_mulVec, one_mulVec, smul_mulVec, hJz]
    ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
/-- At `ν = 1` on a nonempty state space, the spectral radius of `M_{Rich,1}` equals `γ`. -/
theorem spectralRadius_richardsonIterMatrix_one [Nonempty S] (π : S → A) :
    spectralRadius ℂ ((M.richardsonIterMatrix π 1).map Complex.ofReal) = ENNReal.ofReal M.γ := by
  rw [spectralRadius_eq_of_unital]; refine le_antisymm (iSup₂_le fun μ hμ ↦ ?_) ?_
  · obtain ⟨lam, hlam, rfl⟩ := (M.mem_spectrum_richardsonIterMatrix_iff π one_ne_zero).mp hμ
    rw [show (1 : ℂ) - ((1 : ℝ) : ℂ)⁻¹ * (1 - (M.γ : ℂ) * lam) = (M.γ : ℂ) * lam by norm_num,
      ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg M.γ_nonneg]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_right M.γ_nonneg (M.norm_le_one_of_mem_spectrum_policyMatrix π hlam))
  · have hle := le_iSup₂
      (f := fun k (_ : k ∈ spectrum ℂ ((M.richardsonIterMatrix π 1).map Complex.ofReal)) ↦
        (‖k‖₊ : ENNReal)) (M.γ : ℂ) ((M.mem_spectrum_richardsonIterMatrix_iff π one_ne_zero).mpr
          ⟨1, M.one_mem_spectrum_policyMatrix π, by norm_num⟩)
    rwa [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Complex.norm_real,
      Real.norm_of_nonneg M.γ_nonneg] at hle
/-- Accelerated Richardson rate on regular MDPs: `ν̲ < 1` and `ρ(M_{Rich,ν}) < γ` on `(ν̲, 1)`. -/
theorem richardson_accelerated_rate_of_isRegular [Nonempty S] (hM : M.IsRegular) (π : S → A) :
    M.richardsonLowerBound π < 1 ∧
      ∀ ν ∈ Set.Ioo (M.richardsonLowerBound π) 1,
        spectralRadius ℂ ((M.richardsonIterMatrix π ν).map Complex.ofReal) < ENNReal.ofReal M.γ ∧
        (spectralRadius ℂ ((M.richardsonIterMatrix π ν).map Complex.ofReal)).toReal < M.γ := by
  have hlt_one : M.richardsonLowerBound π < 1 := by
    rw [richardsonLowerBound_def, Finset.sup'_lt_iff]; intro lam hlam
    have hspec := (M.mem_policySpectrumFinset_iff π).mp hlam
    obtain ⟨hle, heq_iff⟩ := M.richardsonNu1_le_one_and_eq_one_iff
      (M.norm_le_one_of_mem_spectrum_policyMatrix π hspec)
    refine hle.lt_of_ne fun heq ↦ ?_; obtain ⟨hnorm_eq, hre_le⟩ := heq_iff.mp heq
    by_cases h1 : lam = 1
    · subst h1; linarith [M.γ_lt_one, Complex.one_re]
    · exact absurd hnorm_eq (hM.norm_lt_one_of_mem_spectrum_policyMatrix π hspec h1).ne
  refine ⟨hlt_one, fun ν hν ↦ ?_⟩; have hν_pos := (M.pos_richardsonLowerBound π).2.trans hν.1
  set T := (M.richardsonIterMatrix π ν).map Complex.ofReal
  obtain ⟨μ₀, hμ₀_mem, hμ₀_eq⟩ := spectrum.exists_nnNorm_eq_spectralRadius_of_nonempty
    (a := T) ⟨_, (M.mem_spectrum_richardsonIterMatrix_iff π hν_pos.ne').mpr
      ⟨1, M.one_mem_spectrum_policyMatrix π, rfl⟩⟩
  obtain ⟨lam, hlam_spec, rfl⟩ :=
    (M.mem_spectrum_richardsonIterMatrix_iff π hν_pos.ne').mp hμ₀_mem
  have hlam_norm := M.norm_le_one_of_mem_spectrum_policyMatrix π hlam_spec
  have hnorm_lt := (M.norm_one_sub_inv_mul_lt_iff_mem_Ioo hlam_norm hν_pos).mpr
    ⟨(Finset.le_sup' (richardsonNu1 M.γ)
      ((M.mem_policySpectrumFinset_iff π).mpr hlam_spec)).trans_lt hν.1,
      hν.2.trans_le (M.one_le_richardsonNu2_of_norm_le_one hlam_norm)⟩
  have hsr_eq : spectralRadius ℂ T =
      ENNReal.ofReal ‖1 - (ν : ℂ)⁻¹ * (1 - (M.γ : ℂ) * lam)‖ := by
    rw [← hμ₀_eq, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
  exact ⟨hsr_eq ▸ (ENNReal.ofReal_lt_ofReal_iff M.γ_pos).mpr hnorm_lt,
    by rw [hsr_eq, ENNReal.toReal_ofReal (norm_nonneg _)]; exact hnorm_lt⟩
/-- Preconditioned Richardson update `x - ν⁻¹ D⁻¹ ((I - γ P^π) x - b)` for `I - γ P^π`. -/
noncomputable def precondRichardsonStep (π : S → A) (D : Matrix S S ℝ) (ν : ℝ)
    (b x : S → ℝ) : S → ℝ := x - ν⁻¹ • (D⁻¹ *ᵥ (M.policyJacobian π *ᵥ x - b))
lemma precondRichardsonStep_def (π : S → A) (D : Matrix S S ℝ) (ν : ℝ) (b x : S → ℝ) :
    M.precondRichardsonStep π D ν b x = x - ν⁻¹ • (D⁻¹ *ᵥ (M.policyJacobian π *ᵥ x - b)) := rfl
/-- Every diagonal entry of `I - γ P^π` is strictly positive (`≥ 1 - γ > 0`). -/
theorem policyJacobian_diag_pos (π : S → A) (i : S) : 0 < M.policyJacobian π i i := by
  have hle_one : M.P i (π i) i ≤ 1 := M.P_sum_eq_one i (π i) ▸
    Finset.single_le_sum (fun j _ ↦ M.P_nonneg i (π i) j) (Finset.mem_univ i)
  rw [policyJacobian_def, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply,
    policyMatrix_apply, smul_eq_mul]; nlinarith [M.γ_pos, M.γ_lt_one, M.P_nonneg i (π i) i]
/-- Setting `ν = 1` and `D = diagPart (I - γ P^π)` recovers the Jacobi splitting update. -/
theorem precondRichardsonStep_diagPart_one_eq_jacobi (π : S → A) (b x : S → ℝ) :
    M.precondRichardsonStep π (M.policyJacobian π).diagPart 1 b x =
      (M.policyJacobian π).jacobiMatrix *ᵥ x + (M.policyJacobian π).diagPart⁻¹ *ᵥ b := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.isUnit_diagPart_iff.mpr fun i ↦ (M.policyJacobian_diag_pos π i).ne')
  rw [precondRichardsonStep_def, inv_one, one_smul, Matrix.jacobiMatrix_def, Matrix.mul_sub,
    Matrix.nonsing_inv_mul _ hdet, sub_mulVec, one_mulVec, mulVec_sub, mulVec_mulVec]
  ext i; simp only [Pi.sub_apply, Pi.add_apply]; ring
end DecidableRichardson

/-- Canonical Jacobi, Gauss-Seidel, and SOR splittings of `I - γ P^π` on linearly ordered `S`. -/
theorem policyJacobian_splittings {S A : Type*} [Fintype S] [LinearOrder S] [Fintype A]
    (M : DiscountedMDP S A) (π : S → A) {ω : ℝ} (hω : ω ≠ 0) :
    (M.policyJacobian π).IsMatrixSplitting (M.policyJacobian π).diagPart
        ((M.policyJacobian π).diagPart - M.policyJacobian π) ∧
      (M.policyJacobian π).IsMatrixSplitting
        ((M.policyJacobian π).diagPart - (M.policyJacobian π).strictLowerNegPart)
        (M.policyJacobian π).strictUpperNegPart ∧
      (M.policyJacobian π).IsMatrixSplitting
        ((M.policyJacobian π).sorM ω) ((M.policyJacobian π).sorN ω) ∧
      Matrix.splittingIterMatrix ((M.policyJacobian π).sorM ω) ((M.policyJacobian π).sorN ω) =
        (M.policyJacobian π).sorMatrix ω ∧
      (M.policyJacobian π).sorMatrix 1 = (M.policyJacobian π).gaussSeidelMatrix := by
  have hdiag : ∀ i : S, M.policyJacobian π i i ≠ 0 := fun i ↦ (M.policyJacobian_diag_pos π i).ne'
  exact ⟨Matrix.isMatrixSplitting_jacobi hdiag, Matrix.isMatrixSplitting_gaussSeidel hdiag,
    Matrix.isMatrixSplitting_sor hdiag hω, Matrix.splittingIterMatrix_sor (M.policyJacobian π) hω,
    Matrix.sorMatrix_one (M.policyJacobian π)⟩
end Richardson

/-! ### Section 4.2.2: Exact Line-Search Steepest Descent -/

section SteepestDescent
open scoped BigOperators Matrix.Norms.L2Operator
variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] (M : DiscountedMDP S A)

/-- Quadratic policy-evaluation functional `(1/2) ⟪Ξ ((I - γ P^π) Δθ + r^π(V̄)), ·⟫ + c`. -/
noncomputable def peQuadraticFunctional (π : S → A) (Vbar : S → ℝ) (Ξ : Matrix S S ℝ) (c : ℝ)
    (Δθ : EuclideanSpace ℝ S) : ℝ :=
  (1 / 2 : ℝ) * inner ℝ
    (Ξ.toEuclideanLin
      ((M.policyJacobian π).toEuclideanLin Δθ + WithLp.toLp 2 (M.policyResidual π Vbar)))
    ((M.policyJacobian π).toEuclideanLin Δθ + WithLp.toLp 2 (M.policyResidual π Vbar)) + c
lemma peQuadraticFunctional_def (π : S → A) (Vbar : S → ℝ) (Ξ : Matrix S S ℝ) (c : ℝ)
    (Δθ : EuclideanSpace ℝ S) : M.peQuadraticFunctional π Vbar Ξ c Δθ = (1 / 2 : ℝ) * inner ℝ
      (Ξ.toEuclideanLin
        ((M.policyJacobian π).toEuclideanLin Δθ + WithLp.toLp 2 (M.policyResidual π Vbar)))
      ((M.policyJacobian π).toEuclideanLin Δθ + WithLp.toLp 2 (M.policyResidual π Vbar)) + c :=
  rfl
private lemma inv_toEuclideanLin_left {B : Matrix S S ℝ} (hB : IsUnit B)
    (x : EuclideanSpace ℝ S) : B⁻¹.toEuclideanLin (B.toEuclideanLin x) = x := by
  simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
    Matrix.nonsing_inv_mul B (B.isUnit_iff_isUnit_det.mp hB), toLpLin_one, LinearMap.id_apply]
/-- Residual shift identity `(I - γ P^π) Δθ + r^π(V̄) = (I - γ P^π) (Δθ - (V^π - V̄))`. -/
theorem policyJacobian_toEuclideanLin_add_policyResidual (π : S → A) (Vbar : S → ℝ)
    (Δθ : EuclideanSpace ℝ S) :
    (M.policyJacobian π).toEuclideanLin Δθ + WithLp.toLp 2 (M.policyResidual π Vbar) =
      (M.policyJacobian π).toEuclideanLin (Δθ - WithLp.toLp 2 (M.policyCost π - Vbar)) := by
  ext i; have hres := congr_fun (M.policyResidual_eq_jacobian_mulVec_sub π Vbar) i
  have hcost := congr_fun (M.policyJacobian_mulVec_policyCost π) i
  change (M.policyJacobian π *ᵥ Δθ.ofLp) i + M.policyResidual π Vbar i =
    (M.policyJacobian π *ᵥ (Δθ.ofLp - (M.policyCost π - Vbar))) i
  rw [mulVec_sub, mulVec_sub]; simp only [Pi.sub_apply] at hres ⊢; rw [hcost, hres]; ring
private lemma inner_posSemidef_eq_energyNorm_sq {B : Matrix S S ℝ} (hB : B.PosSemidef)
    (u : EuclideanSpace ℝ S) : inner ℝ (B.toEuclideanLin u) u = (B.energyNorm u) ^ 2 ∧
      inner ℝ u (B.toEuclideanLin u) = (B.energyNorm u) ^ 2 := by
  let b := hB.isHermitian.eigenvectorBasis; let c : S → ℝ := fun j ↦ b.repr u j
  have hspec := hB.isHermitian.inner_toEuclideanLin_sum_smul_eigenvectorBasis c
  rw [b.sum_repr u] at hspec
  have hnn : 0 ≤ inner ℝ u (B.toEuclideanLin u) :=
    hspec ▸ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hB.eigenvalues_nonneg j) (sq_nonneg _)
  have hsymm : inner ℝ (B.toEuclideanLin u) u = inner ℝ u (B.toEuclideanLin u) := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      hB.isHermitian.eq]
  have hsq : (B.energyNorm u) ^ 2 = inner ℝ u (B.toEuclideanLin u) := by
    rw [Matrix.energyNorm_def, RCLike.re_to_real, Real.sq_sqrt hnn]
  exact ⟨hsymm.trans hsq.symm, hsq.symm⟩
/-- For positive definite `Ξ`, `Δθ^* = V^π - V̄` achieves the global minimum `c`. -/
theorem isLeast_peQuadraticFunctional (π : S → A) (Vbar : S → ℝ) {Ξ : Matrix S S ℝ}
    (hΞ : Ξ.PosDef) (c : ℝ) :
    M.peQuadraticFunctional π Vbar Ξ c (WithLp.toLp 2 (M.policyCost π - Vbar)) = c ∧
      IsLeast (Set.range (M.peQuadraticFunctional π Vbar Ξ c)) c := by
  have hval : ∀ Δθ : EuclideanSpace ℝ S, M.peQuadraticFunctional π Vbar Ξ c Δθ =
      (1 / 2 : ℝ) * (Ξ.energyNorm ((M.policyJacobian π).toEuclideanLin
        (Δθ - WithLp.toLp 2 (M.policyCost π - Vbar)))) ^ 2 + c := fun Δθ ↦ by
    rw [peQuadraticFunctional_def, M.policyJacobian_toEuclideanLin_add_policyResidual,
      (inner_posSemidef_eq_energyNorm_sq hΞ.posSemidef _).1]
  have hat : M.peQuadraticFunctional π Vbar Ξ c (WithLp.toLp 2 (M.policyCost π - Vbar)) = c := by
    rw [hval]; simp
  refine ⟨hat, ⟨⟨WithLp.toLp 2 (M.policyCost π - Vbar), hat⟩, fun _ ⟨Δθ, hΔ⟩ ↦ ?_⟩⟩
  rw [← hΔ, hval]; linarith [sq_nonneg (Ξ.energyNorm ((M.policyJacobian π).toEuclideanLin
    (Δθ - WithLp.toLp 2 (M.policyCost π - Vbar))))]
/-- Uniqueness of the global minimizer `Δθ^* = V^π - V̄` when `Ξ` is positive definite. -/
theorem peQuadraticFunctional_eq_iff (π : S → A) (Vbar : S → ℝ) {Ξ : Matrix S S ℝ}
    (hΞ : Ξ.PosDef) (c : ℝ) (Δθ : EuclideanSpace ℝ S) :
    M.peQuadraticFunctional π Vbar Ξ c Δθ = c ↔ Δθ = WithLp.toLp 2 (M.policyCost π - Vbar) := by
  rw [peQuadraticFunctional_def, M.policyJacobian_toEuclideanLin_add_policyResidual,
    (inner_posSemidef_eq_energyNorm_sq hΞ.posSemidef _).1]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; simp⟩
  have hsq : (Ξ.energyNorm ((M.policyJacobian π).toEuclideanLin
      (Δθ - WithLp.toLp 2 (M.policyCost π - Vbar)))) ^ 2 = 0 := by linarith
  have hdiff := congr_arg (M.policyJacobian π)⁻¹.toEuclideanLin
    ((Matrix.energyNorm_eq_zero_iff hΞ).mp (sq_eq_zero_iff.mp hsq))
  rw [inv_toEuclideanLin_left (M.isUnit_policyJacobian π), map_zero] at hdiff
  exact sub_eq_zero.mp hdiff
/-- Normal matrix `(I - γ P^π)ᵀ (I - γ P^π)` of the policy-evaluation linear system. -/
noncomputable def normalMatrix (π : S → A) : Matrix S S ℝ :=
  (M.policyJacobian π)ᵀ * M.policyJacobian π
lemma normalMatrix_def (π : S → A) :
    M.normalMatrix π = (M.policyJacobian π)ᵀ * M.policyJacobian π := rfl
private lemma normalMatrix_toEuclideanLin_apply (π : S → A) (x : EuclideanSpace ℝ S) :
    (M.normalMatrix π).toEuclideanLin x =
      ((M.policyJacobian π)ᵀ).toEuclideanLin ((M.policyJacobian π).toEuclideanLin x) := by
  simp only [normalMatrix_def, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same]
private lemma inner_policyJacobian_eq_normalMatrix (π : S → A) (u v : EuclideanSpace ℝ S) :
    inner ℝ ((M.policyJacobian π).toEuclideanLin u) ((M.policyJacobian π).toEuclideanLin v) =
      inner ℝ u ((M.normalMatrix π).toEuclideanLin v) := by
  rw [M.normalMatrix_toEuclideanLin_apply,
    show (M.policyJacobian π)ᵀ = (M.policyJacobian π)ᴴ from rfl,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
/-- Because `I - γ P^π` is nonsingular, `(I - γ P^π)ᵀ (I - γ P^π)` is positive definite. -/
theorem posDef_normalMatrix (π : S → A) : (M.normalMatrix π).PosDef := by
  rw [normalMatrix_def]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_conjTranspose_mul_self (M.policyJacobian π)) fun x hx ↦ ?_
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  set y : S → ℝ := M.policyJacobian π *ᵥ x
  have hy : y ≠ 0 := fun hy0 ↦ hx <| by
    have hinv := congr_arg ((M.policyJacobian π)⁻¹ *ᵥ ·) hy0
    rwa [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (M.isUnit_policyJacobian π)),
      one_mulVec, mulVec_zero] at hinv
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy; change 0 < ∑ i : S, y i * y i
  exact lt_of_lt_of_le (mul_self_pos.mpr hi₀)
    (Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (y i)) (Finset.mem_univ i₀))
/-- Representation of `q^{π,γ}(Δθ; I, 0)` as half the squared normal-matrix energy norm. -/
theorem peQuadraticFunctional_one_zero_eq_half_energyNorm_sq (π : S → A) (Vbar : S → ℝ)
    (Δθ : EuclideanSpace ℝ S) : M.peQuadraticFunctional π Vbar 1 0 Δθ = (1 / 2 : ℝ) *
      ((M.normalMatrix π).energyNorm (Δθ - WithLp.toLp 2 (M.policyCost π - Vbar))) ^ 2 := by
  rw [peQuadraticFunctional_def, M.policyJacobian_toEuclideanLin_add_policyResidual,
    show (1 : Matrix S S ℝ).toEuclideanLin = LinearMap.id by simp [toEuclideanLin, toLpLin_one],
    LinearMap.id_apply, add_zero, M.inner_policyJacobian_eq_normalMatrix,
    (inner_posSemidef_eq_energyNorm_sq (M.posDef_normalMatrix π).posSemidef _).2]
/-- Euclidean gradient `∇ q^{π,γ}(Δθ; I, 0) = (I - γ P^π)ᵀ ((I - γ P^π) Δθ + r^π(V̄))`. -/
noncomputable def peQuadraticGrad (π : S → A) (Vbar : S → ℝ) (Δθ : EuclideanSpace ℝ S) :
    EuclideanSpace ℝ S := ((M.policyJacobian π)ᵀ).toEuclideanLin
      ((M.policyJacobian π).toEuclideanLin Δθ + WithLp.toLp 2 (M.policyResidual π Vbar))
lemma peQuadraticGrad_def (π : S → A) (Vbar : S → ℝ) (Δθ : EuclideanSpace ℝ S) :
    M.peQuadraticGrad π Vbar Δθ = ((M.policyJacobian π)ᵀ).toEuclideanLin
      ((M.policyJacobian π).toEuclideanLin Δθ + WithLp.toLp 2 (M.policyResidual π Vbar)) := rfl
/-- Normal-equation expression `∇ q^{π,γ}(Δθ; I, 0) = (I - γ P^π)ᵀ (I - γ P^π) (Δθ - Δθ^*)`. -/
theorem peQuadraticGrad_eq_normalMatrix_sub (π : S → A) (Vbar : S → ℝ)
    (Δθ : EuclideanSpace ℝ S) : M.peQuadraticGrad π Vbar Δθ =
      (M.normalMatrix π).toEuclideanLin (Δθ - WithLp.toLp 2 (M.policyCost π - Vbar)) := by
  rw [peQuadraticGrad_def, M.policyJacobian_toEuclideanLin_add_policyResidual,
    M.normalMatrix_toEuclideanLin_apply]
/-- Exact line-search step size along `-∇ q^{π,γ}(Δθ; I, 0)`. -/
noncomputable def steepestDescentStepSize (π : S → A) (Vbar : S → ℝ)
    (Δθ : EuclideanSpace ℝ S) : ℝ :=
  let Jg := (M.policyJacobian π).toEuclideanLin (M.peQuadraticGrad π Vbar Δθ)
  inner ℝ (-WithLp.toLp 2 (M.policyResidual π Vbar) - (M.policyJacobian π).toEuclideanLin Δθ)
      (-Jg) / inner ℝ Jg Jg
lemma steepestDescentStepSize_def (π : S → A) (Vbar : S → ℝ) (Δθ : EuclideanSpace ℝ S) :
    M.steepestDescentStepSize π Vbar Δθ =
      let Jg := (M.policyJacobian π).toEuclideanLin (M.peQuadraticGrad π Vbar Δθ)
      inner ℝ (-WithLp.toLp 2 (M.policyResidual π Vbar) - (M.policyJacobian π).toEuclideanLin Δθ)
          (-Jg) / inner ℝ Jg Jg := rfl
/-- Rayleigh-quotient form `η = ⟪g, g⟫ / ⟪g, (I - γ P^π)ᵀ (I - γ P^π) g⟫` of the step size. -/
theorem steepestDescentStepSize_eq_div_normalMatrix (π : S → A) (Vbar : S → ℝ)
    (Δθ : EuclideanSpace ℝ S) : let g := M.peQuadraticGrad π Vbar Δθ
    M.steepestDescentStepSize π Vbar Δθ =
      inner ℝ g g / inner ℝ g ((M.normalMatrix π).toEuclideanLin g) := by
  dsimp only; set g := M.peQuadraticGrad π Vbar Δθ
  set r₀ := (M.policyJacobian π).toEuclideanLin Δθ + WithLp.toLp 2 (M.policyResidual π Vbar)
  have hneg : -WithLp.toLp 2 (M.policyResidual π Vbar) - (M.policyJacobian π).toEuclideanLin Δθ =
      -r₀ := by dsimp only [r₀]; abel
  have hnum : inner ℝ (-r₀) (-(M.policyJacobian π).toEuclideanLin g) = inner ℝ g g := by
    rw [inner_neg_left, inner_neg_right, neg_neg, ← LinearMap.adjoint_inner_left,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]; rfl
  rw [steepestDescentStepSize_def]; dsimp only
  rw [hneg, hnum, M.inner_policyJacobian_eq_normalMatrix]
/-- One step of exact line-search steepest descent in increment coordinates `Δθ`. -/
noncomputable def steepestDescentDeltaStep (π : S → A) (Vbar : S → ℝ)
    (Δθ : EuclideanSpace ℝ S) : EuclideanSpace ℝ S :=
  Δθ - M.steepestDescentStepSize π Vbar Δθ • M.peQuadraticGrad π Vbar Δθ
lemma steepestDescentDeltaStep_def (π : S → A) (Vbar : S → ℝ) (Δθ : EuclideanSpace ℝ S) :
    M.steepestDescentDeltaStep π Vbar Δθ =
      Δθ - M.steepestDescentStepSize π Vbar Δθ • M.peQuadraticGrad π Vbar Δθ := rfl
private lemma energyNorm_sq_sub_smul_grad (π : S → A) (Vbar : S → ℝ)
    (Δθ : EuclideanSpace ℝ S) (t : ℝ) :
    ((M.normalMatrix π).energyNorm
      ((Δθ - t • M.peQuadraticGrad π Vbar Δθ) - WithLp.toLp 2 (M.policyCost π - Vbar))) ^ 2 =
      ((M.normalMatrix π).energyNorm (Δθ - WithLp.toLp 2 (M.policyCost π - Vbar))) ^ 2 -
        2 * t * inner ℝ (M.peQuadraticGrad π Vbar Δθ) (M.peQuadraticGrad π Vbar Δθ) +
        t ^ 2 * inner ℝ (M.peQuadraticGrad π Vbar Δθ)
          ((M.normalMatrix π).toEuclideanLin (M.peQuadraticGrad π Vbar Δθ)) := by
  set B := M.normalMatrix π; set e := Δθ - WithLp.toLp 2 (M.policyCost π - Vbar)
  set g := M.peQuadraticGrad π Vbar Δθ; have hB := M.posDef_normalMatrix π
  have hg : g = B.toEuclideanLin e := M.peQuadraticGrad_eq_normalMatrix_sub π Vbar Δθ
  have hsh : (Δθ - t • g) - WithLp.toLp 2 (M.policyCost π - Vbar) = e - t • g := sub_right_comm ..
  have heg : inner ℝ e (B.toEuclideanLin g) = inner ℝ g g := by
    rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      hB.isHermitian.eq, ← hg]
  rw [hsh, ← (inner_posSemidef_eq_energyNorm_sq hB.posSemidef (e - t • g)).2,
    ← (inner_posSemidef_eq_energyNorm_sq hB.posSemidef e).2, map_sub, map_smul,
    inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real, heg, ← hg]; ring
/-- Exact line-search optimality along `-peQuadraticGrad π V̄ Δθ` over all `η : ℝ`. -/
theorem isLeast_peQuadraticFunctional_lineSearch (π : S → A) (Vbar : S → ℝ)
    (Δθ : EuclideanSpace ℝ S) : IsLeast
      (Set.range fun η : ℝ ↦
        M.peQuadraticFunctional π Vbar 1 0 (Δθ - η • M.peQuadraticGrad π Vbar Δθ))
      (M.peQuadraticFunctional π Vbar 1 0 (M.steepestDescentDeltaStep π Vbar Δθ)) := by
  refine ⟨⟨M.steepestDescentStepSize π Vbar Δθ, rfl⟩, fun _ ⟨η, hη⟩ ↦ ?_⟩
  rw [← hη]; dsimp only
  rw [steepestDescentDeltaStep_def, M.peQuadraticFunctional_one_zero_eq_half_energyNorm_sq,
    M.peQuadraticFunctional_one_zero_eq_half_energyNorm_sq,
    M.energyNorm_sq_sub_smul_grad π Vbar Δθ η,
    M.energyNorm_sq_sub_smul_grad π Vbar Δθ (M.steepestDescentStepSize π Vbar Δθ)]
  set B := M.normalMatrix π; set g := M.peQuadraticGrad π Vbar Δθ
  set η₀ := M.steepestDescentStepSize π Vbar Δθ; have hB := M.posDef_normalMatrix π
  by_cases hg : g = 0
  · simp [hg]
  · have hd_pos : 0 < inner ℝ g (B.toEuclideanLin g) := by
      rw [(inner_posSemidef_eq_energyNorm_sq hB.posSemidef g).2]
      exact sq_pos_of_ne_zero (mt (Matrix.energyNorm_eq_zero_iff hB).mp hg)
    have hη₀ : η₀ = inner ℝ g g / inner ℝ g (B.toEuclideanLin g) :=
      M.steepestDescentStepSize_eq_div_normalMatrix π Vbar Δθ
    have hdiff : (-2 * η * inner ℝ g g + η ^ 2 * inner ℝ g (B.toEuclideanLin g)) -
        (-2 * η₀ * inner ℝ g g + η₀ ^ 2 * inner ℝ g (B.toEuclideanLin g)) =
        inner ℝ g (B.toEuclideanLin g) * (η - η₀) ^ 2 := by
      rw [hη₀]; field_simp [hd_pos.ne']; ring
    linarith [mul_nonneg hd_pos.le (sq_nonneg (η - η₀))]
/-- One step of exact line-search steepest descent in value-vector coordinates `θ : S → ℝ`. -/
noncomputable def steepestDescentStep (π : S → A) (θ : S → ℝ) : S → ℝ :=
  (M.steepestDescentDeltaStep π 0 (WithLp.toLp 2 θ)).ofLp
lemma steepestDescentStep_def (π : S → A) (θ : S → ℝ) :
    M.steepestDescentStep π θ = (M.steepestDescentDeltaStep π 0 (WithLp.toLp 2 θ)).ofLp := rfl
/-- Sequence of steepest-descent value-vector iterates `θ_i = (steepestDescentStep π)^[i] V₀`. -/
noncomputable def steepestDescentIterates (π : S → A) (V₀ : S → ℝ) (i : ℕ) : S → ℝ :=
  (M.steepestDescentStep π)^[i] V₀
lemma steepestDescentIterates_def (π : S → A) (V₀ : S → ℝ) (i : ℕ) :
    M.steepestDescentIterates π V₀ i = (M.steepestDescentStep π)^[i] V₀ := rfl
/-- Initial steepest-descent iterate at `i = 0`. -/
@[simp, grind =] theorem steepestDescentIterates_zero (π : S → A) (V₀ : S → ℝ) :
    M.steepestDescentIterates π V₀ 0 = V₀ := rfl
/-- One-step recurrence `θ_{i+1} = steepestDescentStep π θ_i` for steepest-descent iterates. -/
@[simp, grind =] theorem steepestDescentIterates_succ (π : S → A) (V₀ : S → ℝ) (i : ℕ) :
    M.steepestDescentIterates π V₀ (i + 1) =
      M.steepestDescentStep π (M.steepestDescentIterates π V₀ i) :=
  Function.iterate_succ_apply' (M.steepestDescentStep π) i V₀
/-- Shift-invariance `V̄ + (steepestDescentDeltaStep π V̄ (θ - V̄)) = steepestDescentStep π θ`. -/
theorem add_steepestDescentDeltaStep_sub (π : S → A) (Vbar θ : S → ℝ) :
    Vbar + (M.steepestDescentDeltaStep π Vbar (WithLp.toLp 2 (θ - Vbar))).ofLp =
      M.steepestDescentStep π θ := by
  have hdiff : WithLp.toLp 2 (θ - Vbar) - WithLp.toLp 2 (M.policyCost π - Vbar) =
      WithLp.toLp 2 θ - WithLp.toLp 2 (M.policyCost π - 0) := by
    ext i; change (θ i - Vbar i) - (M.policyCost π i - Vbar i) =
      θ i - (M.policyCost π i - 0); ring
  have hg : M.peQuadraticGrad π Vbar (WithLp.toLp 2 (θ - Vbar)) =
      M.peQuadraticGrad π 0 (WithLp.toLp 2 θ) := by
    rw [M.peQuadraticGrad_eq_normalMatrix_sub, M.peQuadraticGrad_eq_normalMatrix_sub, hdiff]
  have hs : M.steepestDescentStepSize π Vbar (WithLp.toLp 2 (θ - Vbar)) =
      M.steepestDescentStepSize π 0 (WithLp.toLp 2 θ) := by
    rw [M.steepestDescentStepSize_eq_div_normalMatrix,
      M.steepestDescentStepSize_eq_div_normalMatrix, hg]
  rw [steepestDescentStep_def, steepestDescentDeltaStep_def, steepestDescentDeltaStep_def, hg, hs]
  ext i; change Vbar i + ((θ i - Vbar i) - _) = θ i - _; ring
/-- Iterated shift-invariance `V̄ + ((steepestDescentDeltaStep π V̄)^[i] (V₀ - V̄)) = θ_i`. -/
theorem add_iterate_steepestDescentDeltaStep_sub (π : S → A) (Vbar V₀ : S → ℝ) (i : ℕ) :
    Vbar + ((M.steepestDescentDeltaStep π Vbar)^[i] (WithLp.toLp 2 (V₀ - Vbar))).ofLp =
      M.steepestDescentIterates π V₀ i := by
  induction i with
  | zero => ext s; change Vbar s + (V₀ s - Vbar s) = V₀ s; ring
  | succ i ih =>
    rw [Function.iterate_succ_apply', steepestDescentIterates_succ, ← ih]
    set u := (M.steepestDescentDeltaStep π Vbar)^[i] (WithLp.toLp 2 (V₀ - Vbar))
    have hu : u = WithLp.toLp 2 ((Vbar + u.ofLp) - Vbar) := by
      ext s; change u.ofLp s = (Vbar s + u.ofLp s) - Vbar s; ring
    conv_lhs => rw [hu]; exact M.add_steepestDescentDeltaStep_sub π Vbar (Vbar + u.ofLp)
/-- Contraction factor `φ(γ, P^π) = (κ - 1) / (κ + 1)` in the normal-matrix energy norm. -/
noncomputable def steepestDescentRate (π : S → A) : ℝ :=
  ((M.normalMatrix π).l2CondNumber - 1) / ((M.normalMatrix π).l2CondNumber + 1)
lemma steepestDescentRate_def (π : S → A) : M.steepestDescentRate π =
    ((M.normalMatrix π).l2CondNumber - 1) / ((M.normalMatrix π).l2CondNumber + 1) := rfl
/-- Kantorovich's inequality `4 κ_2(B) ⟪v, B v⟫ ⟪v, B⁻¹ v⟫ ≤ (κ_2(B) + 1)^2 ⟪v, v⟫^2`. -/
theorem kantorovich_inequality [Nonempty S] {B : Matrix S S ℝ} (hB : B.PosDef)
    (v : EuclideanSpace ℝ S) :
    4 * B.l2CondNumber * (inner ℝ v (B.toEuclideanLin v) * inner ℝ v (B⁻¹.toEuclideanLin v)) ≤
      (B.l2CondNumber + 1) ^ 2 * (inner ℝ v v) ^ 2 := by
  let lam : S → ℝ := hB.isHermitian.eigenvalues; let b := hB.isHermitian.eigenvectorBasis
  let c : S → ℝ := fun j ↦ b.repr v j; have hv_sum : ∑ j : S, c j • b j = v := b.sum_repr v
  have horth := orthonormal_iff_ite.mp b.orthonormal
  have hinner_sum : ∀ d : S → ℝ, inner ℝ v (∑ j : S, d j • b j) = ∑ j : S, d j * c j := fun d ↦ by
    conv_lhs => rw [← hv_sum]; rw [sum_inner]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [inner_sum, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, horth, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  obtain ⟨i_min, -, hi_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty lam
  obtain ⟨i_max, -, hi_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty lam
  set μ_min := Finset.univ.inf' Finset.univ_nonempty lam
  set μ_max := Finset.univ.sup' Finset.univ_nonempty lam
  have hμ_min_pos : 0 < μ_min := hi_min ▸ hB.eigenvalues_pos i_min
  have hIcc : ∀ j : S, μ_min ≤ lam j ∧ lam j ≤ μ_max := fun j ↦
    ⟨Finset.inf'_le lam (Finset.mem_univ j), Finset.le_sup' lam (Finset.mem_univ j)⟩
  have hμ_le : μ_min ≤ μ_max := (hIcc i_min).1.trans (hIcc i_min).2
  have hnormB : ‖B‖ = μ_max := by
    rw [hB.isHermitian.l2_opNorm_eq_norm_eigenvalues]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (hμ_min_pos.le.trans hμ_le)).mpr fun j ↦ ?_) ?_
    · rw [Real.norm_of_nonneg (hB.posSemidef.eigenvalues_nonneg j)]; exact (hIcc j).2
    · rw [hi_max]; dsimp only [lam]
      exact (Real.norm_of_nonneg (hB.posSemidef.eigenvalues_nonneg i_max)) ▸ norm_le_pi_norm _ _
  let U := hB.isHermitian.eigenvectorUnitary; let Φ := Unitary.conjStarAlgAut ℝ (Matrix S S ℝ) U
  have hB_inv : B⁻¹ = Φ (diagonal fun j ↦ (lam j)⁻¹) := Matrix.inv_eq_right_inv <| by
    have hd : (diagonal fun j ↦ lam j * (lam j)⁻¹) = 1 := by
      rw [← diagonal_one]; congr 1; ext j; exact mul_inv_cancel₀ (hB.eigenvalues_pos j).ne'
    rw [hB.isHermitian.spectral_theorem, RCLike.ofReal_real_eq_id, CompTriple.comp_eq,
      ← map_mul, diagonal_mul_diagonal, hd, map_one]
  have hnormBinv : ‖B⁻¹‖ = μ_min⁻¹ := by
    rw [hB_inv, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary _ (star U), CStarRing.norm_coe_unitary_mul U,
      l2_opNorm_diagonal]
    refine le_antisymm
      ((pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hμ_min_pos.le)).mpr fun j ↦ ?_) ?_
    · rw [Real.norm_of_nonneg (inv_nonneg.mpr (hB.posSemidef.eigenvalues_nonneg j))]
      exact inv_anti₀ hμ_min_pos (hIcc j).1
    · rw [hi_min, ← Real.norm_of_nonneg (inv_nonneg.mpr (hB.posSemidef.eigenvalues_nonneg i_min))]
      exact norm_le_pi_norm (fun j : S ↦ (lam j)⁻¹) i_min
  have hcond : B.l2CondNumber = μ_max / μ_min := by
    rw [Matrix.l2CondNumber_def, hnormB, hnormBinv, div_eq_mul_inv]
  have hvv : inner ℝ v v = ∑ j : S, (c j) ^ 2 := by
    nth_rw 2 [← hv_sum]; rw [hinner_sum c]; exact Finset.sum_congr rfl fun j _ ↦ (sq (c j)).symm
  have hvBv : inner ℝ v (B.toEuclideanLin v) = ∑ j : S, lam j * (c j) ^ 2 := by
    have h := hB.isHermitian.inner_toEuclideanLin_sum_smul_eigenvectorBasis c
    rw [hv_sum] at h; simpa [Real.norm_eq_abs, sq_abs] using h
  have hvBinv : inner ℝ v (B⁻¹.toEuclideanLin v) = ∑ j : S, (lam j)⁻¹ * (c j) ^ 2 := by
    have heig_inv : ∀ j : S, B⁻¹.toEuclideanLin (b j) = (lam j)⁻¹ • b j := fun j ↦ by
      have h1 := congr_arg B⁻¹.toEuclideanLin (hB.isHermitian.toEuclideanLin_eigenvectorBasis j)
      rw [inv_toEuclideanLin_left hB.isUnit] at h1; simp only [RCLike.ofReal_real_eq_id, id_eq,
        map_smul] at h1; exact ((inv_smul_eq_iff₀ (hB.eigenvalues_pos j).ne').mpr h1).symm
    have hlin : B⁻¹.toEuclideanLin v = ∑ j : S, ((lam j)⁻¹ * c j) • b j := by
      conv_lhs => rw [← hv_sum, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, heig_inv j, smul_smul, mul_comm]
    rw [hlin, hinner_sum (fun j ↦ (lam j)⁻¹ * c j)]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  set q1 := ∑ j : S, lam j * (c j) ^ 2; set q2 := ∑ j : S, (lam j)⁻¹ * (c j) ^ 2
  set S_w := ∑ j : S, (c j) ^ 2
  have hsum_le : q1 + (μ_min * μ_max) * q2 ≤ (μ_min + μ_max) * S_w := by
    dsimp only [q1, q2, S_w]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_; have hj_pos : 0 < lam j := hB.eigenvalues_pos j
    have hquad := mul_nonneg (sub_nonneg.mpr (hIcc j).2) (sub_nonneg.mpr (hIcc j).1)
    have hpt : lam j + (μ_min * μ_max) * (lam j)⁻¹ ≤ μ_min + μ_max := by
      rw [← mul_le_mul_iff_right₀ hj_pos, show lam j * (lam j + (μ_min * μ_max) * (lam j)⁻¹) =
        (lam j) ^ 2 + μ_min * μ_max by field_simp [hj_pos.ne']]; nlinarith
    linarith [mul_le_mul_of_nonneg_right hpt (sq_nonneg (c j))]
  have hXY_nn : 0 ≤ q1 + (μ_min * μ_max) * q2 := add_nonneg
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hB.posSemidef.eigenvalues_nonneg j) (sq_nonneg _))
    (mul_nonneg (mul_nonneg hμ_min_pos.le (hμ_min_pos.le.trans hμ_le)) (Finset.sum_nonneg
      fun j _ ↦ mul_nonneg (inv_nonneg.mpr (hB.posSemidef.eigenvalues_nonneg j)) (sq_nonneg _)))
  have hcomb : 4 * (μ_min * μ_max) * (q1 * q2) ≤ (μ_min + μ_max) ^ 2 * S_w ^ 2 :=
    (show 4 * (μ_min * μ_max) * (q1 * q2) ≤ (q1 + (μ_min * μ_max) * q2) ^ 2 by
      nlinarith [sq_nonneg (q1 - (μ_min * μ_max) * q2)]).trans
      ((pow_le_pow_left₀ hXY_nn hsum_le 2).trans_eq (by ring))
  rw [hcond, hvv, hvBv, hvBinv, ← mul_le_mul_iff_right₀ (sq_pos_of_pos hμ_min_pos)]
  rwa [show μ_min ^ 2 * (4 * (μ_max / μ_min) * (q1 * q2)) = 4 * (μ_min * μ_max) * (q1 * q2) by
      field_simp [hμ_min_pos.ne'],
    show μ_min ^ 2 * ((μ_max / μ_min + 1) ^ 2 * S_w ^ 2) = (μ_min + μ_max) ^ 2 * S_w ^ 2 by
      field_simp [hμ_min_pos.ne']; ring]
/-- Global Q-linear convergence of exact line-search steepest descent with rate `φ < 1`. -/
theorem energyNorm_steepestDescentIterates_succ_sub_le [Nonempty S] (π : S → A) :
    (0 ≤ M.steepestDescentRate π ∧ M.steepestDescentRate π < 1) ∧
      ∀ (V₀ : S → ℝ) (i : ℕ), (M.normalMatrix π).energyNorm
          (WithLp.toLp 2 (M.steepestDescentIterates π V₀ (i + 1) - M.policyCost π)) ≤
        M.steepestDescentRate π * (M.normalMatrix π).energyNorm
          (WithLp.toLp 2 (M.steepestDescentIterates π V₀ i - M.policyCost π)) := by
  set B := M.normalMatrix π; have hB : B.PosDef := M.posDef_normalMatrix π
  set κ := B.l2CondNumber; have hκ_ge : 1 ≤ κ := Matrix.one_le_l2CondNumber hB.isUnit
  have hκ1_pos : 0 < κ + 1 := by linarith
  have hrate_nn : 0 ≤ M.steepestDescentRate π := div_nonneg (sub_nonneg.mpr hκ_ge) hκ1_pos.le
  refine ⟨⟨hrate_nn, by rw [steepestDescentRate_def, div_lt_one hκ1_pos]; linarith⟩,
    fun V₀ i ↦ ?_⟩
  set Δθ := WithLp.toLp 2 (M.steepestDescentIterates π V₀ i)
  set Δθ_star := WithLp.toLp 2 (M.policyCost π - 0)
  have hsucc : WithLp.toLp 2 (M.steepestDescentIterates π V₀ (i + 1) - M.policyCost π) =
      M.steepestDescentDeltaStep π 0 Δθ - Δθ_star := by
    rw [steepestDescentIterates_succ, steepestDescentStep_def]; dsimp only [Δθ_star]
    rw [sub_zero]; rfl
  have hcur : WithLp.toLp 2 (M.steepestDescentIterates π V₀ i - M.policyCost π) =
      Δθ - Δθ_star := by dsimp only [Δθ, Δθ_star]; rw [sub_zero]; rfl
  rw [hsucc, hcur]; by_cases hne : Δθ = Δθ_star
  · rw [hne, steepestDescentDeltaStep_def, show M.peQuadraticGrad π 0 Δθ_star = 0 by
      rw [M.peQuadraticGrad_eq_normalMatrix_sub, sub_self, map_zero],
      smul_zero, sub_zero, sub_self, Matrix.energyNorm_zero_right, mul_zero]
  · set e := Δθ - Δθ_star; set g := M.peQuadraticGrad π 0 Δθ
    have hg_eq : g = B.toEuclideanLin e := M.peQuadraticGrad_eq_normalMatrix_sub π 0 Δθ
    have he_eq : B⁻¹.toEuclideanLin g = e := by rw [hg_eq, inv_toEuclideanLin_left hB.isUnit]
    have hY_eq : inner ℝ g (B⁻¹.toEuclideanLin g) = (B.energyNorm e) ^ 2 := by
      rw [he_eq, hg_eq, (inner_posSemidef_eq_energyNorm_sq hB.posSemidef e).1]
    have hg_ne : g ≠ 0 := fun hg0 ↦ sub_ne_zero.mpr hne <| by
      have := congr_arg B⁻¹.toEuclideanLin hg0; rwa [he_eq, map_zero] at this
    set E1 := B.energyNorm (M.steepestDescentDeltaStep π 0 Δθ - Δθ_star)
    set E0 := B.energyNorm e; set G := inner ℝ g g; set qB := inner ℝ g (B.toEuclideanLin g)
    have hX_pos : 0 < qB := by
      dsimp only [qB]; rw [(inner_posSemidef_eq_energyNorm_sq hB.posSemidef g).2]
      exact sq_pos_of_ne_zero (mt (Matrix.energyNorm_eq_zero_iff hB).mp hg_ne)
    have hsq_eq : E1 ^ 2 = E0 ^ 2 - G ^ 2 / qB := by
      have h1 := M.energyNorm_sq_sub_smul_grad π 0 Δθ (M.steepestDescentStepSize π 0 Δθ)
      rw [← steepestDescentDeltaStep_def, M.steepestDescentStepSize_eq_div_normalMatrix π 0 Δθ]
        at h1; change E1 ^ 2 = E0 ^ 2 - 2 * (G / qB) * G + (G / qB) ^ 2 * qB at h1
      rw [h1]; field_simp [hX_pos.ne']; ring
    have hdiv_ge : 4 * κ / (κ + 1) ^ 2 * E0 ^ 2 ≤ G ^ 2 / qB := by
      have hkant := kantorovich_inequality hB g; dsimp only [E0, G, qB]
      rw [← hY_eq, div_mul_eq_mul_div, div_le_div_iff₀ (sq_pos_of_pos hκ1_pos) hX_pos]
      dsimp only [κ]; linarith
    have hrate_sq : 1 - 4 * κ / (κ + 1) ^ 2 = (M.steepestDescentRate π) ^ 2 := by
      rw [steepestDescentRate_def]; change 1 - 4 * κ / (κ + 1) ^ 2 = ((κ - 1) / (κ + 1)) ^ 2
      field_simp [hκ1_pos.ne']; ring
    have hsq_le : E1 ^ 2 ≤ (M.steepestDescentRate π * E0) ^ 2 := by
      have hrhs : E0 ^ 2 - 4 * κ / (κ + 1) ^ 2 * E0 ^ 2 =
          (M.steepestDescentRate π * E0) ^ 2 := by rw [mul_pow, ← hrate_sq]; ring
      linarith [hsq_eq, sub_le_sub_left hdiv_ge (E0 ^ 2), hrhs]
    have hsqrt := Real.sqrt_le_sqrt hsq_le; rwa [Real.sqrt_sq (Matrix.energyNorm_nonneg B _),
      Real.sqrt_sq (mul_nonneg hrate_nn (Matrix.energyNorm_nonneg B e))] at hsqrt
/-- Global convergence `θ_i → V^π` of steepest-descent iterates on any nonempty state space. -/
theorem tendsto_steepestDescentIterates [Nonempty S] (π : S → A) (V₀ : S → ℝ) :
    Tendsto (M.steepestDescentIterates π V₀) atTop (nhds (M.policyCost π)) := by
  obtain ⟨⟨hrate_nn, hrate_lt⟩, hstep⟩ := M.energyNorm_steepestDescentIterates_succ_sub_le π
  set B := M.normalMatrix π; have hpow : ∀ i : ℕ,
      B.energyNorm (WithLp.toLp 2 (M.steepestDescentIterates π V₀ i - M.policyCost π)) ≤
        M.steepestDescentRate π ^ i * B.energyNorm (WithLp.toLp 2 (V₀ - M.policyCost π)) :=
    fun i ↦ by
      induction i with
      | zero => simp
      | succ i ih =>
        exact (hstep V₀ i).trans ((mul_le_mul_of_nonneg_left ih hrate_nn).trans_eq (by ring))
  have hen_zero := squeeze_zero (fun _ ↦ Matrix.energyNorm_nonneg B _) hpow
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hrate_nn hrate_lt).mul_const _)
  have hnorm_J : ∀ u : EuclideanSpace ℝ S,
      ‖(M.policyJacobian π).toEuclideanLin u‖ = B.energyNorm u := fun u ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      M.inner_policyJacobian_eq_normalMatrix,
      (inner_posSemidef_eq_energyNorm_sq (M.posDef_normalMatrix π).posSemidef u).2,
      Real.sqrt_sq (Matrix.energyNorm_nonneg B u)]
  have hJ_tendsto : Tendsto (fun i : ℕ ↦ (M.policyJacobian π).toEuclideanLin
      (WithLp.toLp 2 (M.steepestDescentIterates π V₀ i - M.policyCost π))) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (hen_zero.congr fun _ ↦ (hnorm_J _).symm)
  have hcont_inv : Continuous (fun y : EuclideanSpace ℝ S ↦
      ((M.policyJacobian π)⁻¹.toEuclideanLin y).ofLp) := continuous_pi fun s ↦ by
    change Continuous (fun y : EuclideanSpace ℝ S ↦ ((M.policyJacobian π)⁻¹ *ᵥ y.ofLp) s)
    simp only [mulVec, dotProduct]; have hcoord : ∀ j : S,
      Continuous (fun y : EuclideanSpace ℝ S ↦ y.ofLp j) := fun j ↦
        (continuous_apply j).comp (PiLp.continuous_ofLp 2 fun _ : S ↦ ℝ); fun_prop
  have hcomp := (hcont_inv.tendsto 0).comp hJ_tendsto
  rw [show ((M.policyJacobian π)⁻¹.toEuclideanLin 0).ofLp = (0 : S → ℝ) by simp] at hcomp
  exact tendsto_sub_nhds_zero_iff.mp (hcomp.congr fun _ ↦
    congr_arg WithLp.ofLp (inv_toEuclideanLin_left (M.isUnit_policyJacobian π) _))
end SteepestDescent
end DiscountedMDP
end Papers.arxiv_2404_06136
