module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Aamir Sohail, Mohsen Heidari, S.
   Sandeep Pradhan, "Quantum Natural Stochastic Pairwise Coordinate Descent", arXiv:2407.13858
   (v2), https://arxiv.org/abs/2407.13858v2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TraceNorm.DaySo
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2407_13858.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# One-Shot Gradient Estimator and Holevo–Helstrom Optimal Expected Loss

This module formalizes the gradient estimation theory and the optimal binary classification loss
benchmark of Sohail, Heidari, and Pradhan, *Quantum Natural Stochastic Pairwise Coordinate
Descent* (`arXiv:2407.13858v2`):

1. **Per-sample and expected loss partial derivatives** (Supplementary Note 10):
   `hasDerivAt_bornProb`, `hasDerivAt_perSampleLoss`, `perSampleLoss_partialDeriv`,
   `hasDerivAt_expectedLoss`, and `expectedLoss_partialDeriv`.
2. **Parameter-shift commutator identity** (Supplementary Note 11, Lemma A.1, `lem:param_rule`):
   `commutator_eq_exp_sub_exp`.
3. **Ancilla observable representation for commutators** (Lemma 4, `lem:obs_commutator`;
   Supplementary Note 11): `ket0`, `ket1`, `ketPlus`, `ancillaObs`, `ancillaUnitary`,
   `ancillaState`, `ancillaUnitary_mem_unitaryGroup`, `trace_commutator_eq_ancilla_obs`, and the
   dual sign forms matching Algorithm 3.
4. **Algorithm 3 (`alg:gradientEst`) and per-coordinate unbiasedness** (`eqn:1cGrad_est`):
   `gradOutcomeProb`, `gradOutcomeProb_nonneg`, `sum_gradOutcomeProb_eq_one`, `coordGradEst`,
   `unbiased_coordGradEst`, and `coordGradEst_sq_le`.
5. **Pairwise one-shot gradient estimator unbiasedness** (Lemma 5, `thm:unbiasedgrad`;
   Supplementary Note 12): `gradEstimator`, `norm_sq_gradEstimator`, `norm_sq_gradEstimator_le`,
   `unbiased_pairwise_gradEstimator`, and `unbiased_gradEstimator`.
6. **Holevo–Helstrom optimal expected loss** (`eqn:optimalLoss`): `zeroOneLoss`,
   `helstromOperator`, `holevo_helstrom_lower_bound`, and `holevo_helstrom_attained`.

## Main declarations

- `hasDerivAt_bornProb`, `hasDerivAt_perSampleLoss`, `perSampleLoss_partialDeriv`,
  `hasDerivAt_expectedLoss`, `expectedLoss_partialDeriv`
- `commutator_eq_exp_sub_exp`
- `ket0`, `ket1`, `ketPlus`, `ancillaObs`, `ancillaUnitary`, `ancillaState`,
  `ancillaUnitary_mem_unitaryGroup`, `trace_commutator_eq_ancilla_obs`,
  `neg_I_div_two_trace_mul_commutator`, `neg_I_div_two_trace_mul_commutator_adj`
- `gradOutcomeProb`, `gradOutcomeProb_nonneg`, `sum_gradOutcomeProb_eq_one`,
  `coordGradEst`, `unbiased_coordGradEst`, `coordGradEst_sq_le`
- `gradEstimator`, `norm_sq_gradEstimator`, `norm_sq_gradEstimator_le`,
  `unbiased_pairwise_gradEstimator`, `unbiased_gradEstimator`
- `zeroOneLoss`, `helstromOperator`, `holevo_helstrom_lower_bound`, `holevo_helstrom_attained`

## Source correspondence

- `ArticleFile_npj.tex` lines 4191–4211 (Lemma 4 `lem:obs_commutator`, Lemma 5 `thm:unbiasedgrad`)
- `ArticleFile_npj.tex` lines 4348–4353 (Holevo–Helstrom optimal expected loss `eqn:optimalLoss`)
- `ArticleFile_npj.tex` lines 4522–4587 (`eqn:1cGrad_est`, `eqn:gradEst`, Algorithm 3
  `alg:gradientEst`)
- `SupplementMaterial_npj.tex` lines 696–770 (Supplementary Notes 10–12; Lemma A.1
  `lem:param_rule`)

## Formalization Notes

None in the results formalized here; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped Matrix BigOperators ComplexOrder Kronecker

namespace Papers.arxiv_2407_13858

/-! ### 1. Partial derivatives of Born probabilities and loss functions (Supplementary Note 10) -/

section LossGradient

private lemma hasDerivAt_trace_mul_conj_mat {ι : Type*} [Fintype ι]
    (A P : Matrix ι ι ℂ) (U : ℝ → Matrix ι ι ℂ) (dU : Matrix ι ι ℂ) (t₀ : ℝ)
    (hU : ∀ r s, HasDerivAt (fun t : ℝ ↦ U t r s) (dU r s) t₀) :
    HasDerivAt (fun t : ℝ ↦ (A * (U t * P * (U t)ᴴ)).trace)
      ((A * (dU * P * (U t₀)ᴴ + U t₀ * P * dUᴴ)).trace) t₀ := by
  have hfun : (fun t : ℝ ↦ (A * (U t * P * (U t)ᴴ)).trace) = fun t : ℝ ↦
      ∑ r : ι, ∑ s : ι, A r s * ∑ v : ι, (∑ u : ι, U t s u * P u v) * star (U t r v) := by
    funext t
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [hfun]
  have hd : HasDerivAt
      (fun t : ℝ ↦ ∑ r : ι, ∑ s : ι,
        A r s * ∑ v : ι, (∑ u : ι, U t s u * P u v) * star (U t r v))
      (∑ r : ι, ∑ s : ι, A r s * ∑ v : ι,
        ((∑ u : ι, dU s u * P u v) * star (U t₀ r v) +
          (∑ u : ι, U t₀ s u * P u v) * star (dU r v))) t₀ := by
    refine HasDerivAt.fun_sum fun r _ ↦ HasDerivAt.fun_sum fun s _ ↦
      HasDerivAt.const_mul (A r s) (HasDerivAt.fun_sum fun v _ ↦ ?_)
    exact (HasDerivAt.fun_sum fun u _ ↦ (hU s u).mul_const (P u v)).mul (hU r v).star
  refine hd.congr_deriv ?_
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.add_apply,
    Matrix.conjTranspose_apply, Finset.sum_add_distrib]

/-- Coordinate derivative of the Born probability `P(ŷ | |φ⟩, θ)` with respect to parameter
`θ_{(a, p)}` (Supplementary Note 10). -/
theorem hasDerivAt_bornProb {d L : ℕ} {γ : Type*} [Fintype γ]
    (C : LayeredPQC d L) (θ : Fin L × Fin d → ℝ) (a : Fin L) (p : Fin d)
    (Λ : QuantumInformation.QuantumObservable (QubitIdx d) γ)
    (φ : QubitIdx d → ℂ) (yhat : γ) :
    HasDerivAt
      (fun t : ℝ ↦ bornProb Λ (C.unitary (Function.update θ (a, p) t)) φ yhat)
      ((-(Complex.I / 2 : ℂ) *
        (CStarMatrix.ofMatrix.symm (Λ yhat) * C.layerProd θ a.1 L *
          commutator (C.sigmaOp a p)
            (C.layerProd θ 0 a.1 * pureDensity φ * (C.layerProd θ 0 a.1)ᴴ) *
          (C.layerProd θ a.1 L)ᴴ).trace).re)
      (θ (a, p)) := by
  let A := CStarMatrix.ofMatrix.symm (Λ yhat)
  let U : ℝ → Matrix (QubitIdx d) (QubitIdx d) ℂ :=
    fun t ↦ C.unitary (Function.update θ (a, p) t)
  let W_hi := C.layerProd θ a.1 L
  let W_lo := C.layerProd θ 0 a.1
  let dU := (-(Complex.I / 2 : ℂ)) • (W_hi * C.sigmaOp a p * W_lo)
  have htrC := hasDerivAt_trace_mul_conj_mat A (pureDensity φ) U dU (θ (a, p))
    (fun r s ↦ C.hasDerivAt_unitary_apply θ a p r s)
  have hre : HasDerivAt (fun t : ℝ ↦ ((A * (U t * pureDensity φ * (U t)ᴴ)).trace).re)
      (((A * (dU * pureDensity φ * (U (θ (a, p)))ᴴ +
        U (θ (a, p)) * pureDensity φ * dUᴴ)).trace).re) (θ (a, p)) :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt (θ (a, p)) htrC
  have hfun : (fun t : ℝ ↦ bornProb Λ (C.unitary (Function.update θ (a, p) t)) φ yhat) =
      fun t : ℝ ↦ ((A * (U t * pureDensity φ * (U t)ᴴ)).trace).re := rfl
  rw [hfun]
  refine hre.congr_deriv ?_
  have hU0 : U (θ (a, p)) = W_hi * W_lo := by
    change C.unitary (Function.update θ (a, p) (θ (a, p))) = W_hi * W_lo
    rw [Function.update_eq_self]
    exact (C.layerProd_mul_layerProd θ (Nat.zero_le a.1) (le_of_lt a.2)).symm
  have hdU_adj : dUᴴ = (Complex.I / 2 : ℂ) • (W_loᴴ * C.sigmaOp a p * W_hiᴴ) := by
    have hstar : star (-(Complex.I / 2 : ℂ)) = Complex.I / 2 := by simp; ring
    simp only [dU, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hstar,
      (C.sigmaOp_isHermitian a p).eq, Matrix.mul_assoc]
  have hcomm : dU * pureDensity φ * (U (θ (a, p)))ᴴ + U (θ (a, p)) * pureDensity φ * dUᴴ =
      (-(Complex.I / 2 : ℂ)) •
        (W_hi * commutator (C.sigmaOp a p) (W_lo * pureDensity φ * W_loᴴ) * W_hiᴴ) := by
    rw [hU0, hdU_adj]
    simp only [dU, commutator_def, Matrix.conjTranspose_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hcomm, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  congr 2
  simp only [A, W_hi, W_lo, Matrix.mul_assoc]

/-- Coordinate derivative of the per-sample expected loss `L(θ, |φ⟩, y)` with respect to
`θ_{(a, p)}` (Supplementary Note 10, Equation `eqn:gradcomm`). -/
theorem hasDerivAt_perSampleLoss {d L : ℕ} {γ : Type*} [Fintype γ]
    (C : LayeredPQC d L) (θ : Fin L × Fin d → ℝ) (a : Fin L) (p : Fin d)
    (Λ : QuantumInformation.QuantumObservable (QubitIdx d) γ) (ℓ : γ → γ → ℝ)
    (φ : QubitIdx d → ℂ) (y : γ) :
    HasDerivAt
      (fun t : ℝ ↦ perSampleLoss Λ ℓ (C.unitary (Function.update θ (a, p) t)) φ y)
      (∑ yhat : γ,
        (-(Complex.I / 2 : ℂ) * (ℓ y yhat : ℂ) *
          (CStarMatrix.ofMatrix.symm (Λ yhat) * C.layerProd θ a.1 L *
            commutator (C.sigmaOp a p)
              (C.layerProd θ 0 a.1 * pureDensity φ * (C.layerProd θ 0 a.1)ᴴ) *
            (C.layerProd θ a.1 L)ᴴ).trace).re)
      (θ (a, p)) := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun yhat _ ↦
    (hasDerivAt_bornProb C θ a p Λ φ yhat).const_mul (ℓ y yhat)
  refine hd.congr_deriv (Finset.sum_congr rfl fun yhat _ ↦ ?_)
  have hreal : ∀ z : ℂ, ℓ y yhat * (-(Complex.I / 2 : ℂ) * z).re =
      (-(Complex.I / 2 : ℂ) * (ℓ y yhat : ℂ) * z).re := fun z ↦ by
    simp [Complex.mul_re, Complex.mul_im]; ring
  exact hreal _

/-- Explicit `deriv` formula for the partial derivative of `perSampleLoss` with respect to
`θ_{(a, p)}` (Supplementary Note 10). -/
theorem perSampleLoss_partialDeriv {d L : ℕ} {γ : Type*} [Fintype γ]
    (C : LayeredPQC d L) (θ : Fin L × Fin d → ℝ) (a : Fin L) (p : Fin d)
    (Λ : QuantumInformation.QuantumObservable (QubitIdx d) γ) (ℓ : γ → γ → ℝ)
    (φ : QubitIdx d → ℂ) (y : γ) :
    deriv (fun t : ℝ ↦ perSampleLoss Λ ℓ (C.unitary (Function.update θ (a, p) t)) φ y)
        (θ (a, p)) =
      ∑ yhat : γ,
        (-(Complex.I / 2 : ℂ) * (ℓ y yhat : ℂ) *
          (CStarMatrix.ofMatrix.symm (Λ yhat) * C.layerProd θ a.1 L *
            commutator (C.sigmaOp a p)
              (C.layerProd θ 0 a.1 * pureDensity φ * (C.layerProd θ 0 a.1)ᴴ) *
            (C.layerProd θ a.1 L)ᴴ).trace).re :=
  (hasDerivAt_perSampleLoss C θ a p Λ ℓ φ y).deriv

/-- Coordinate derivative of the expected loss `L(θ)` with respect to parameter `θ_k`. -/
theorem hasDerivAt_expectedLoss {d L : ℕ} {χ γ : Type*} [Fintype χ] [Fintype γ]
    (Q : χ × γ → ℝ) (φ : χ → (QubitIdx d → ℂ))
    (C : LayeredPQC d L) (θ : Fin L × Fin d → ℝ) (k : Fin L × Fin d)
    (Λ : QuantumInformation.QuantumObservable (QubitIdx d) γ) (ℓ : γ → γ → ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ expectedLoss Q φ Λ ℓ (C.unitary (Function.update θ k t)))
      (∑ xy : χ × γ, Q xy *
        deriv (fun t : ℝ ↦ perSampleLoss Λ ℓ (C.unitary (Function.update θ k t)) (φ xy.1) xy.2)
          (θ k))
      (θ k) := by
  rcases k with ⟨a, p⟩
  refine HasDerivAt.fun_sum fun xy _ ↦ ?_
  have hps := hasDerivAt_perSampleLoss C θ a p Λ ℓ (φ xy.1) xy.2
  exact (hps.congr_deriv hps.deriv.symm).const_mul (Q xy)

/-- Linearity of the coordinate partial derivative of `expectedLoss` over `Q`
(Supplementary Notes 10 and 12). -/
theorem expectedLoss_partialDeriv {d L : ℕ} {χ γ : Type*} [Fintype χ] [Fintype γ]
    (Q : χ × γ → ℝ) (φ : χ → (QubitIdx d → ℂ))
    (C : LayeredPQC d L) (θ : Fin L × Fin d → ℝ) (k : Fin L × Fin d)
    (Λ : QuantumInformation.QuantumObservable (QubitIdx d) γ) (ℓ : γ → γ → ℝ) :
    deriv (fun t : ℝ ↦ expectedLoss Q φ Λ ℓ (C.unitary (Function.update θ k t))) (θ k) =
      ∑ xy : χ × γ, Q xy *
        deriv (fun t : ℝ ↦ perSampleLoss Λ ℓ (C.unitary (Function.update θ k t)) (φ xy.1) xy.2)
          (θ k) :=
  (hasDerivAt_expectedLoss Q φ C θ k Λ ℓ).deriv

end LossGradient

/-! ### 2. Parameter-shift commutator identity (Lemma A.1, `lem:param_rule`) -/

section ParameterShift

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma exp_neg_I_smul_of_sq_eq_one {A : Matrix ι ι ℂ} (hA : A * A = 1) (β : ℝ) :
    NormedSpace.exp (-(Complex.I * (β : ℂ)) • A) =
      (Real.cos β : ℂ) • (1 : Matrix ι ι ℂ) - (Complex.I * (Real.sin β : ℂ)) • A := by
  have h := exp_I_smul_of_sq_eq_one hA (-β)
  have hc : Complex.I * ((-β : ℝ) : ℂ) = -(Complex.I * (β : ℂ)) := by push_cast; ring
  rw [hc, Real.cos_neg, Real.sin_neg] at h
  rw [h]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_neg]
  ring

/-- Closed form `exp((i π / 4) A) = (√2 / 2) • (1 + i A)` when `A² = 1`. -/
lemma exp_I_pi_div_four_smul {A : Matrix ι ι ℂ} (hA : A * A = 1) :
    NormedSpace.exp ((Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) • A) =
      (((Real.sqrt 2 / 2 : ℝ) : ℂ)) • ((1 : Matrix ι ι ℂ) + Complex.I • A) := by
  rw [exp_I_smul_of_sq_eq_one hA (Real.pi / 4), Real.cos_pi_div_four, Real.sin_pi_div_four]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Closed form `exp(-(i π / 4) A) = (√2 / 2) • (1 - i A)` when `A² = 1`. -/
lemma exp_neg_I_pi_div_four_smul {A : Matrix ι ι ℂ} (hA : A * A = 1) :
    NormedSpace.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) • A) =
      (((Real.sqrt 2 / 2 : ℝ) : ℂ)) • ((1 : Matrix ι ι ℂ) - Complex.I • A) := by
  rw [exp_neg_I_smul_of_sq_eq_one hA (Real.pi / 4), Real.cos_pi_div_four, Real.sin_pi_div_four]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Conjugate transpose of `exp((i β) • A)` equals `exp(-(i β) • A)` for Hermitian involutory
`A`. -/
lemma exp_I_smul_conjTranspose {A : Matrix ι ι ℂ} (hH : A.IsHermitian) (hA : A * A = 1)
    (β : ℝ) :
    (NormedSpace.exp ((Complex.I * (β : ℂ)) • A))ᴴ =
      NormedSpace.exp (-(Complex.I * (β : ℂ)) • A) := by
  rw [exp_I_smul_of_sq_eq_one hA β, exp_neg_I_smul_of_sq_eq_one hA β, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hH.eq]
  have h1 : star (Real.cos β : ℂ) = (Real.cos β : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have h2 : star (Complex.I * (Real.sin β : ℂ)) = -(Complex.I * (Real.sin β : ℂ)) := by
    rw [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  rw [h1, h2, neg_smul, sub_eq_add_neg]

/-- `exp((i β) • A)` is unitary whenever `A` is Hermitian with `A² = 1`. -/
lemma exp_I_smul_mem_unitaryGroup {A : Matrix ι ι ℂ} (hH : A.IsHermitian) (hA : A * A = 1)
    (β : ℝ) :
    NormedSpace.exp ((Complex.I * (β : ℂ)) • A) ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, exp_I_smul_conjTranspose hH hA β,
    exp_neg_I_smul_of_sq_eq_one hA β, exp_I_smul_of_sq_eq_one hA β]
  simp only [sub_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hA, smul_smul]
  have htrig : ((Real.cos β : ℂ) * (Real.cos β : ℂ) -
      Complex.I * (Real.sin β : ℂ) * (Complex.I * (Real.sin β : ℂ))) = 1 := by
    have hcs : (Real.cos β) ^ 2 + (Real.sin β) ^ 2 = 1 := Real.cos_sq_add_sin_sq β
    calc
      (Real.cos β : ℂ) * (Real.cos β : ℂ) -
          Complex.I * (Real.sin β : ℂ) * (Complex.I * (Real.sin β : ℂ))
          = ((Real.cos β ^ 2 + Real.sin β ^ 2 : ℝ) : ℂ) := by
              rw [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_pow]
              linear_combination -(Real.sin β : ℂ) ^ 2 * Complex.I_sq
      _ = 1 := by rw [hcs, Complex.ofReal_one]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination (1 : Matrix ι ι ℂ) i j * htrig

/-- **Lemma A.1 (`lem:param_rule`, Supplementary Note 11)**: for any involutory matrix `A`
(`A * A = 1`) and any matrix `ρ`,
`[A, ρ] = i (e^{-i π A / 4} ρ e^{i π A / 4} - e^{i π A / 4} ρ e^{-i π A / 4})`. -/
theorem commutator_eq_exp_sub_exp {A : Matrix ι ι ℂ} (hA : A * A = 1) (ρ : Matrix ι ι ℂ) :
    commutator A ρ =
      Complex.I •
        (NormedSpace.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) • A) * ρ *
            NormedSpace.exp ((Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) • A) -
          NormedSpace.exp ((Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) • A) * ρ *
            NormedSpace.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) • A)) := by
  have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hdiff : NormedSpace.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) • A) * ρ *
        NormedSpace.exp ((Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) • A) -
      NormedSpace.exp ((Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) • A) * ρ *
        NormedSpace.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) • A) =
      (-Complex.I) • commutator A ρ := by
    rw [exp_I_pi_div_four_smul hA, exp_neg_I_pi_div_four_smul hA]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.add_mul, Matrix.mul_add, one_mul, mul_one, commutator_def]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_div, Complex.ofReal_ofNat]
    linear_combination (Complex.I * ((ρ * A) i j - (A * ρ) i j) / 2) * h2
  rw [hdiff, smul_smul]
  have hII : Complex.I * (-Complex.I) = 1 := by linear_combination -Complex.I_sq
  rw [hII, one_smul]

end ParameterShift

/-! ### 3. Ancilla observable representation for commutators (Lemma 4, `lem:obs_commutator`) -/

section AncillaCommutator

/-- Computational basis ket `|0⟩ = ![1, 0]` on one ancilla qubit. -/
def ket0 : Fin 2 → ℂ := ![1, 0]

/-- Computational basis ket `|1⟩ = ![0, 1]` on one ancilla qubit. -/
def ket1 : Fin 2 → ℂ := ![0, 1]

/-- Hadamard plus state `|+⟩ = (1 / √2) (|0⟩ + |1⟩)` on one ancilla qubit. -/
def ketPlus : Fin 2 → ℂ := ![(Real.sqrt 2 : ℂ)⁻¹, (Real.sqrt 2 : ℂ)⁻¹]

private lemma inv_sqrt_two_mul_self :
    (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (1 / 2 : ℂ) := by
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num)
  rw [← mul_inv, h2, one_div]

private lemma pureDensity_ket0_mul_ket0 :
    pureDensity ket0 * pureDensity ket0 = pureDensity ket0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ket0]

private lemma pureDensity_ket1_mul_ket1 :
    pureDensity ket1 * pureDensity ket1 = pureDensity ket1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ket1]

private lemma pureDensity_ket0_mul_ket1 :
    pureDensity ket0 * pureDensity ket1 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ket0, ket1]

private lemma pureDensity_ket1_mul_ket0 :
    pureDensity ket1 * pureDensity ket0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ket0, ket1]

private lemma pureDensity_ket0_add_ket1 :
    pureDensity ket0 + pureDensity ket1 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ket0, ket1]

private lemma trace_ket0_ketPlus_ket0 :
    (pureDensity ket0 * pureDensity ketPlus * pureDensity ket0).trace = (1 / 2 : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, pureDensity_apply,
    ket0, ketPlus, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def]
  simp only [map_one, map_zero, map_inv₀, Complex.conj_ofReal]
  ring_nf
  simpa [sq] using inv_sqrt_two_mul_self

private lemma trace_ket1_ketPlus_ket1 :
    (pureDensity ket1 * pureDensity ketPlus * pureDensity ket1).trace = (1 / 2 : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, pureDensity_apply,
    ket1, ketPlus, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def]
  simp only [map_one, map_zero, map_inv₀, Complex.conj_ofReal]
  ring_nf
  simpa [sq] using inv_sqrt_two_mul_self

private lemma trace_ket0_ketPlus_ket1 :
    (pureDensity ket0 * pureDensity ketPlus * pureDensity ket1).trace = 0 := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, ket0, ket1]

private lemma trace_ket1_ketPlus_ket0 :
    (pureDensity ket1 * pureDensity ketPlus * pureDensity ket0).trace = 0 := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, ket0, ket1]

/-- Ancilla observable `O = B ⊗ (|0⟩⟨0| - |1⟩⟨1|)` of Lemma 4 (`lem:obs_commutator`). -/
def ancillaObs {ι : Type*} (B : Matrix ι ι ℂ) : Matrix (ι × Fin 2) (ι × Fin 2) ℂ :=
  Matrix.kroneckerMap (· * ·) B (pureDensity ket0 - pureDensity ket1)

/-- Controlled-rotation ancilla unitary `V = e^{i π A / 4} ⊗ |0⟩⟨0| + e^{-i π A / 4} ⊗ |1⟩⟨1|`
of Lemma 4 (`lem:obs_commutator`) and Algorithm 3 (`alg:gradientEst`). -/
def ancillaUnitary {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    Matrix (ι × Fin 2) (ι × Fin 2) ℂ :=
  Matrix.kroneckerMap (· * ·)
      (NormedSpace.exp ((Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) • A)) (pureDensity ket0) +
    Matrix.kroneckerMap (· * ·)
      (NormedSpace.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) • A)) (pureDensity ket1)

/-- Ancilla-extended state `ρ̃ = ρ ⊗ |+⟩⟨+|` of Lemma 4 (`lem:obs_commutator`). -/
def ancillaState {ι : Type*} (ρ : Matrix ι ι ℂ) : Matrix (ι × Fin 2) (ι × Fin 2) ℂ :=
  Matrix.kroneckerMap (· * ·) ρ (pureDensity ketPlus)

/-- Conjugate transpose of `ancillaUnitary A` swaps `e^{i π A / 4}` and `e^{-i π A / 4}` when
`A` is Hermitian with `A² = 1`. -/
lemma ancillaUnitary_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hH : A.IsHermitian) (hA : A * A = 1) :
    (ancillaUnitary A)ᴴ =
      Matrix.kroneckerMap (· * ·)
          (NormedSpace.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) • A)) (pureDensity ket0) +
        Matrix.kroneckerMap (· * ·)
          (NormedSpace.exp ((Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) • A)) (pureDensity ket1) := by
  have h1 := exp_I_smul_conjTranspose hH hA (Real.pi / 4)
  have h2 : (NormedSpace.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) • A))ᴴ =
      NormedSpace.exp ((Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) • A) := by
    rw [← h1, Matrix.conjTranspose_conjTranspose]
  simp only [ancillaUnitary, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker,
    h1, h2, (pureDensity_isHermitian ket0).eq, (pureDensity_isHermitian ket1).eq]

/-- `ancillaUnitary A` is unitary whenever `A` is Hermitian with `A² = 1` (Lemma 4). -/
theorem ancillaUnitary_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hH : A.IsHermitian) (hA : A * A = 1) :
    ancillaUnitary A ∈ Matrix.unitaryGroup (ι × Fin 2) ℂ := by
  let E := NormedSpace.exp ((Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) • A)
  have hE_u : E ∈ Matrix.unitaryGroup ι ℂ := exp_I_smul_mem_unitaryGroup hH hA (Real.pi / 4)
  have hE_adj : Eᴴ = NormedSpace.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) • A) :=
    exp_I_smul_conjTranspose hH hA (Real.pi / 4)
  have hE'E : Eᴴ * E = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').1 hE_u
  have hEE' : E * Eᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).1 hE_u
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    ancillaUnitary_conjTranspose hH hA, ancillaUnitary, ← hE_adj]
  change (Eᴴ ⊗ₖ pureDensity ket0 + E ⊗ₖ pureDensity ket1) *
      (E ⊗ₖ pureDensity ket0 + Eᴴ ⊗ₖ pureDensity ket1) = 1
  simp only [add_mul, mul_add, ← Matrix.mul_kronecker_mul, pureDensity_ket0_mul_ket0,
    pureDensity_ket1_mul_ket1, pureDensity_ket0_mul_ket1, pureDensity_ket1_mul_ket0,
    Matrix.kronecker_zero, add_zero, zero_add, hE'E, hEE', ← Matrix.kronecker_add,
    pureDensity_ket0_add_ket1, Matrix.one_kronecker_one]

/-- Trace against `B ⊗ |0⟩⟨0|` after applying `ancillaUnitary A` to `ρ ⊗ |+⟩⟨+|`. -/
lemma trace_kronecker_ket0_ancillaUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hH : A.IsHermitian) (hA : A * A = 1) (B ρ : Matrix ι ι ℂ) :
    ((B ⊗ₖ pureDensity ket0) * ancillaUnitary A * ancillaState ρ * (ancillaUnitary A)ᴴ).trace =
      (1 / 2 : ℂ) *
        (B * NormedSpace.exp ((Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) • A) * ρ *
          NormedSpace.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) • A)).trace := by
  let E_pos := NormedSpace.exp ((Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) • A)
  let E_neg := NormedSpace.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) • A)
  rw [ancillaUnitary_conjTranspose hH hA]
  change ((B ⊗ₖ pureDensity ket0) * (E_pos ⊗ₖ pureDensity ket0 + E_neg ⊗ₖ pureDensity ket1) *
      (ρ ⊗ₖ pureDensity ketPlus) *
      (E_neg ⊗ₖ pureDensity ket0 + E_pos ⊗ₖ pureDensity ket1)).trace =
    (1 / 2 : ℂ) * (B * E_pos * ρ * E_neg).trace
  simp only [mul_add, ← Matrix.mul_kronecker_mul, pureDensity_ket0_mul_ket0,
    pureDensity_ket0_mul_ket1, Matrix.kronecker_zero, add_zero, Matrix.trace_add,
    Matrix.trace_kronecker, trace_ket0_ketPlus_ket0, trace_ket0_ketPlus_ket1, mul_zero]
  ring

/-- Trace against `B ⊗ |1⟩⟨1|` after applying `ancillaUnitary A` to `ρ ⊗ |+⟩⟨+|`. -/
lemma trace_kronecker_ket1_ancillaUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hH : A.IsHermitian) (hA : A * A = 1) (B ρ : Matrix ι ι ℂ) :
    ((B ⊗ₖ pureDensity ket1) * ancillaUnitary A * ancillaState ρ * (ancillaUnitary A)ᴴ).trace =
      (1 / 2 : ℂ) *
        (B * NormedSpace.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) • A) * ρ *
          NormedSpace.exp ((Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) • A)).trace := by
  let E_pos := NormedSpace.exp ((Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) • A)
  let E_neg := NormedSpace.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) • A)
  rw [ancillaUnitary_conjTranspose hH hA]
  change ((B ⊗ₖ pureDensity ket1) * (E_pos ⊗ₖ pureDensity ket0 + E_neg ⊗ₖ pureDensity ket1) *
      (ρ ⊗ₖ pureDensity ketPlus) *
      (E_neg ⊗ₖ pureDensity ket0 + E_pos ⊗ₖ pureDensity ket1)).trace =
    (1 / 2 : ℂ) * (B * E_neg * ρ * E_pos).trace
  simp only [mul_add, ← Matrix.mul_kronecker_mul, pureDensity_ket1_mul_ket1,
    pureDensity_ket1_mul_ket0, Matrix.kronecker_zero, zero_add, Matrix.trace_add,
    Matrix.trace_kronecker, trace_ket1_ketPlus_ket1, trace_ket1_ketPlus_ket0, mul_zero]
  ring

private lemma trace_commutator_mul_eq_neg {ι : Type*} [Fintype ι] (A B ρ : Matrix ι ι ℂ) :
    (commutator A B * ρ).trace = -(B * commutator A ρ).trace := by
  simp only [commutator_def, sub_mul, mul_sub, Matrix.trace_sub]
  have h1 : (A * B * ρ).trace = (B * (ρ * A)).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have h2 : (B * A * ρ).trace = (B * (A * ρ)).trace := by rw [Matrix.mul_assoc]
  rw [h1, h2]
  ring

/-- **Lemma 4 (`lem:obs_commutator`, Supplementary Note 11)**: for Hermitian involutory `A`
(`A * A = 1`) and any operators `B, ρ`,
`Tr([A, B] ρ) = 2 i Tr(O V ρ̃ Vᴴ)`. -/
theorem trace_commutator_eq_ancilla_obs {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hH : A.IsHermitian) (hA : A * A = 1) (B ρ : Matrix ι ι ℂ) :
    (commutator A B * ρ).trace =
      (2 * Complex.I) *
        (ancillaObs B * ancillaUnitary A * ancillaState ρ * (ancillaUnitary A)ᴴ).trace := by
  let E_pos := NormedSpace.exp ((Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) • A)
  let E_neg := NormedSpace.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) • A)
  have hobs : ancillaObs B = B ⊗ₖ pureDensity ket0 - B ⊗ₖ pureDensity ket1 := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [ancillaObs, Matrix.kroneckerMap_apply, Matrix.sub_apply]
    ring
  have htr : (ancillaObs B * ancillaUnitary A * ancillaState ρ * (ancillaUnitary A)ᴴ).trace =
      (1 / 2 : ℂ) * (B * (E_pos * ρ * E_neg - E_neg * ρ * E_pos)).trace := by
    rw [hobs, sub_mul, sub_mul, sub_mul, Matrix.trace_sub,
      trace_kronecker_ket0_ancillaUnitary hH hA B ρ,
      trace_kronecker_ket1_ancillaUnitary hH hA B ρ]
    simp only [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
    ring
  rw [htr, trace_commutator_mul_eq_neg, commutator_eq_exp_sub_exp hA ρ, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul]
  have hneg : (B * (E_neg * ρ * E_pos - E_pos * ρ * E_neg)).trace =
      -(B * (E_pos * ρ * E_neg - E_neg * ρ * E_pos)).trace := by
    simp only [Matrix.mul_sub, Matrix.trace_sub]; ring
  rw [hneg]
  ring

/-- Dual sign form matching Algorithm 3 (`alg:gradientEst`):
`-(i / 2) Tr(B [A, ρ]) = -Tr(O V ρ̃ Vᴴ)`. -/
theorem neg_I_div_two_trace_mul_commutator {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hH : A.IsHermitian) (hA : A * A = 1) (B ρ : Matrix ι ι ℂ) :
    -(Complex.I / 2 : ℂ) * (B * commutator A ρ).trace =
      -(ancillaObs B * ancillaUnitary A * ancillaState ρ * (ancillaUnitary A)ᴴ).trace := by
  have h4 := trace_commutator_eq_ancilla_obs hH hA B ρ
  rw [trace_commutator_mul_eq_neg] at h4
  have hmul : (B * commutator A ρ).trace =
      -(2 * Complex.I) *
        (ancillaObs B * ancillaUnitary A * ancillaState ρ * (ancillaUnitary A)ᴴ).trace := by
    linear_combination -h4
  rw [hmul]
  linear_combination
    (ancillaObs B * ancillaUnitary A * ancillaState ρ * (ancillaUnitary A)ᴴ).trace * Complex.I_sq

/-- Adjoint-unitary sign form of Lemma 4:
`-(i / 2) Tr(B [A, ρ]) = Tr(O Vᴴ ρ̃ V)`. -/
theorem neg_I_div_two_trace_mul_commutator_adj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hH : A.IsHermitian) (hA : A * A = 1) (B ρ : Matrix ι ι ℂ) :
    -(Complex.I / 2 : ℂ) * (B * commutator A ρ).trace =
      (ancillaObs B * (ancillaUnitary A)ᴴ * ancillaState ρ * ancillaUnitary A).trace := by
  have hnegH : (-A).IsHermitian := by rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, hH.eq]
  have hnegSq : (-A) * (-A) = 1 := by simpa using hA
  have hVneg : ancillaUnitary (-A) = (ancillaUnitary A)ᴴ := by
    rw [ancillaUnitary_conjTranspose hH hA, ancillaUnitary]
    simp [smul_neg, neg_smul]
  have hcomm_neg : commutator (-A) ρ = -commutator A ρ := by
    simp only [commutator_def, neg_mul, mul_neg]
    abel
  have h := neg_I_div_two_trace_mul_commutator hnegH hnegSq B ρ
  rw [hVneg, Matrix.conjTranspose_conjTranspose, hcomm_neg, Matrix.mul_neg, Matrix.trace_neg] at h
  linear_combination -h

end AncillaCommutator

/-! ### 4. Algorithm 3 (`alg:gradientEst`) and per-coordinate unbiasedness (`eqn:1cGrad_est`) -/

section CoordGradEstimator

/-- Measurement outcome probability `P(ŷ, b | θ, |φ⟩)` of the ancilla gradient-estimation
circuit in Algorithm 3 (`alg:gradientEst`) for coordinate `(a, p)`. -/
@[expose]
def gradOutcomeProb {d L : ℕ} {γ : Type*} [Fintype γ]
    (C : LayeredPQC d L) (θ : Fin L × Fin d → ℝ)
    (Λ : QuantumInformation.QuantumObservable (QubitIdx d) γ)
    (a : Fin L) (p : Fin d) (φ : QubitIdx d → ℂ) (o : γ × Fin 2) : ℝ :=
  let Φa := C.layerProd θ 0 a.1 * pureDensity φ * (C.layerProd θ 0 a.1)ᴴ
  let V := ancillaUnitary (C.sigmaOp a p)
  let W := Matrix.kroneckerMap (· * ·) (C.layerProd θ a.1 L) (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let E := Matrix.kroneckerMap (· * ·) (CStarMatrix.ofMatrix.symm (Λ o.1))
    (pureDensity (if o.2 = 0 then ket0 else ket1))
  (E * (W * V * ancillaState Φa * Vᴴ * Wᴴ)).trace.re

private lemma bornProb_eq_trace_re {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq ι]
    (Λ : QuantumInformation.QuantumObservable ι γ) (U : Matrix ι ι ℂ) (φ : ι → ℂ) (yhat : γ) :
    bornProb Λ U φ yhat =
      (CStarMatrix.ofMatrix.symm (Λ yhat) * (U * pureDensity φ * Uᴴ)).trace.re := rfl

private lemma trace_kronecker_conj_ancilla {ι : Type*} [Fintype ι]
    (Lmat W_hi : Matrix ι ι ℂ) (P : Matrix (Fin 2) (Fin 2) ℂ)
    (V S : Matrix (ι × Fin 2) (ι × Fin 2) ℂ) :
    ((Lmat ⊗ₖ P) * ((W_hi ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * V * S * Vᴴ *
        (W_hi ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ)).trace =
      (((W_hiᴴ * Lmat * W_hi) ⊗ₖ P) * V * S * Vᴴ).trace := by
  have hW_conj : (W_hi ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ = W_hiᴴ ⊗ₖ 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  rw [hW_conj, ← Matrix.mul_assoc, Matrix.trace_mul_comm _ (W_hiᴴ ⊗ₖ 1)]
  simp only [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, one_mul, mul_one]

private lemma trace_re_half_mul_conj_eq {ι : Type*} [Fintype ι]
    (Lmat W_hi W_lo E1 E2 : Matrix ι ι ℂ) (φ : ι → ℂ) (hE : E1ᴴ = E2) :
    ((1 / 2 : ℂ) * (W_hiᴴ * Lmat * W_hi * E1 * (W_lo * pureDensity φ * W_loᴴ) * E2).trace).re =
      (1 / 2 : ℝ) * (Lmat * ((W_hi * E1 * W_lo) * pureDensity φ *
        (W_hi * E1 * W_lo)ᴴ)).trace.re := by
  have hcyc : (W_hiᴴ * Lmat * W_hi * E1 * (W_lo * pureDensity φ * W_loᴴ) * E2).trace =
      (Lmat * ((W_hi * E1 * W_lo) * pureDensity φ * (W_hi * E1 * W_lo)ᴴ)).trace := by
    rw [Matrix.mul_assoc W_hiᴴ, Matrix.mul_assoc W_hiᴴ, Matrix.mul_assoc W_hiᴴ,
      Matrix.mul_assoc W_hiᴴ, Matrix.trace_mul_comm W_hiᴴ]
    simp only [Matrix.conjTranspose_mul, hE, Matrix.mul_assoc]
  rw [hcyc, Complex.mul_re]
  norm_num

private lemma half_bornProb_diff_eq_commutator {ι : Type*} [Fintype ι]
    (Lmat W_hi W_lo A E_pos E_neg : Matrix ι ι ℂ) (φ : ι → ℂ)
    (hE_pos : E_posᴴ = E_neg) (hE_neg : E_negᴴ = E_pos)
    (hparam : commutator A (W_lo * pureDensity φ * W_loᴴ) =
      Complex.I • (E_neg * (W_lo * pureDensity φ * W_loᴴ) * E_pos -
        E_pos * (W_lo * pureDensity φ * W_loᴴ) * E_neg)) :
    (1 / 2 : ℝ) * (Lmat * ((W_hi * E_neg * W_lo) * pureDensity φ *
        (W_hi * E_neg * W_lo)ᴴ)).trace.re -
      (1 / 2 : ℝ) * (Lmat * ((W_hi * E_pos * W_lo) * pureDensity φ *
        (W_hi * E_pos * W_lo)ᴴ)).trace.re =
    (-(Complex.I / 2 : ℂ) *
      (Lmat * W_hi * commutator A (W_lo * pureDensity φ * W_loᴴ) * W_hiᴴ).trace).re := by
  rw [hparam]
  have hmat : -(Complex.I / 2 : ℂ) *
      (Lmat * W_hi * (Complex.I • (E_neg * (W_lo * pureDensity φ * W_loᴴ) * E_pos -
        E_pos * (W_lo * pureDensity φ * W_loᴴ) * E_neg)) * W_hiᴴ).trace =
      (1 / 2 : ℂ) * (Lmat * ((W_hi * E_neg * W_lo) * pureDensity φ *
        (W_hi * E_neg * W_lo)ᴴ)).trace -
      (1 / 2 : ℂ) * (Lmat * ((W_hi * E_pos * W_lo) * pureDensity φ *
        (W_hi * E_pos * W_lo)ᴴ)).trace := by
    simp only [Matrix.conjTranspose_mul, hE_pos, hE_neg, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.trace_smul, smul_eq_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub,
      Matrix.mul_assoc]
    linear_combination
      -((1 / 2 : ℂ) *
        ((Lmat * (W_hi * (E_neg * (W_lo * (pureDensity φ * (W_loᴴ * (E_pos * W_hiᴴ))))))).trace -
          (Lmat * (W_hi * (E_pos * (W_lo * (pureDensity φ * (W_loᴴ * (E_neg * W_hiᴴ))))))).trace))
        * Complex.I_sq
  rw [hmat, Complex.sub_re, Complex.mul_re, Complex.mul_re]
  norm_num

/-- For ancilla outcome `b = 0`, `gradOutcomeProb` equals `(1 / 2)` times the Born probability
with the `+π/4` parameter shift inserted at layer `a`, qubit `p`. -/
lemma gradOutcomeProb_zero {d L : ℕ} {γ : Type*} [Fintype γ]
    (C : LayeredPQC d L) (θ : Fin L × Fin d → ℝ)
    (Λ : QuantumInformation.QuantumObservable (QubitIdx d) γ)
    (a : Fin L) (p : Fin d) (φ : QubitIdx d → ℂ) (yhat : γ) :
    gradOutcomeProb C θ Λ a p φ (yhat, 0) =
      (1 / 2 : ℝ) * bornProb Λ
        (C.layerProd θ a.1 L *
          NormedSpace.exp ((Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) • C.sigmaOp a p) *
          C.layerProd θ 0 a.1) φ yhat := by
  rw [bornProb_eq_trace_re, gradOutcomeProb]
  simp only [↓reduceIte]
  rw [trace_kronecker_conj_ancilla,
    trace_kronecker_ket0_ancillaUnitary (C.sigmaOp_isHermitian a p) (C.sigmaOp_mul_self a p)]
  exact trace_re_half_mul_conj_eq _ _ _ _ _ φ
    (exp_I_smul_conjTranspose (C.sigmaOp_isHermitian a p) (C.sigmaOp_mul_self a p) (Real.pi / 4))

/-- For ancilla outcome `b = 1`, `gradOutcomeProb` equals `(1 / 2)` times the Born probability
with the `-π/4` parameter shift inserted at layer `a`, qubit `p`. -/
lemma gradOutcomeProb_one {d L : ℕ} {γ : Type*} [Fintype γ]
    (C : LayeredPQC d L) (θ : Fin L × Fin d → ℝ)
    (Λ : QuantumInformation.QuantumObservable (QubitIdx d) γ)
    (a : Fin L) (p : Fin d) (φ : QubitIdx d → ℂ) (yhat : γ) :
    gradOutcomeProb C θ Λ a p φ (yhat, 1) =
      (1 / 2 : ℝ) * bornProb Λ
        (C.layerProd θ a.1 L *
          NormedSpace.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) • C.sigmaOp a p) *
          C.layerProd θ 0 a.1) φ yhat := by
  rw [bornProb_eq_trace_re, gradOutcomeProb]
  have h10 : ¬ ((1 : Fin 2) = 0) := by decide
  simp only [h10, ↓reduceIte]
  rw [trace_kronecker_conj_ancilla,
    trace_kronecker_ket1_ancillaUnitary (C.sigmaOp_isHermitian a p) (C.sigmaOp_mul_self a p)]
  refine trace_re_half_mul_conj_eq _ _ _ _ _ φ ?_
  have h := exp_I_smul_conjTranspose (C.sigmaOp_isHermitian a p) (C.sigmaOp_mul_self a p)
    (Real.pi / 4)
  rw [← h, Matrix.conjTranspose_conjTranspose]

/-- Every Algorithm 3 measurement outcome probability is nonnegative. -/
theorem gradOutcomeProb_nonneg {d L : ℕ} {γ : Type*} [Fintype γ]
    (C : LayeredPQC d L) (θ : Fin L × Fin d → ℝ)
    (Λ : QuantumInformation.QuantumObservable (QubitIdx d) γ)
    (a : Fin L) (p : Fin d) (φ : QubitIdx d → ℂ) (o : γ × Fin 2) :
    0 ≤ gradOutcomeProb C θ Λ a p φ o := by
  rcases o with ⟨yhat, b⟩
  fin_cases b
  · change 0 ≤ gradOutcomeProb C θ Λ a p φ (yhat, 0)
    rw [gradOutcomeProb_zero]
    exact mul_nonneg (by norm_num) (bornProb_nonneg Λ _ φ yhat)
  · change 0 ≤ gradOutcomeProb C θ Λ a p φ (yhat, 1)
    rw [gradOutcomeProb_one]
    exact mul_nonneg (by norm_num) (bornProb_nonneg Λ _ φ yhat)

/-- Algorithm 3 measurement outcome probabilities sum to `1` for any normalized state `φ`. -/
theorem sum_gradOutcomeProb_eq_one {d L : ℕ} {γ : Type*} [Fintype γ]
    (C : LayeredPQC d L) (θ : Fin L × Fin d → ℝ)
    (Λ : QuantumInformation.QuantumObservable (QubitIdx d) γ)
    (a : Fin L) (p : Fin d) {φ : QubitIdx d → ℂ} (hφ : ∑ i, ‖φ i‖ ^ 2 = 1) :
    ∑ yhat : γ, ∑ b : Fin 2, gradOutcomeProb C θ Λ a p φ (yhat, b) = 1 := by
  have hE_pos := exp_I_smul_mem_unitaryGroup (C.sigmaOp_isHermitian a p)
    (C.sigmaOp_mul_self a p) (Real.pi / 4)
  have hE_neg : NormedSpace.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) • C.sigmaOp a p) ∈
      Matrix.unitaryGroup (QubitIdx d) ℂ := by
    have hc : -(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) = Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hc]
    exact exp_I_smul_mem_unitaryGroup (C.sigmaOp_isHermitian a p) (C.sigmaOp_mul_self a p)
      (-(Real.pi / 4))
  let U_pos : Matrix.unitaryGroup (QubitIdx d) ℂ :=
    ⟨C.layerProd θ a.1 L *
      NormedSpace.exp ((Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) • C.sigmaOp a p) *
      C.layerProd θ 0 a.1,
      Submonoid.mul_mem _ (Submonoid.mul_mem _ (C.layerProd_mem_unitaryGroup θ a.1 L) hE_pos)
        (C.layerProd_mem_unitaryGroup θ 0 a.1)⟩
  let U_neg : Matrix.unitaryGroup (QubitIdx d) ℂ :=
    ⟨C.layerProd θ a.1 L *
      NormedSpace.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) • C.sigmaOp a p) *
      C.layerProd θ 0 a.1,
      Submonoid.mul_mem _ (Submonoid.mul_mem _ (C.layerProd_mem_unitaryGroup θ a.1 L) hE_neg)
        (C.layerProd_mem_unitaryGroup θ 0 a.1)⟩
  have hsum : ∑ yhat : γ, ∑ b : Fin 2, gradOutcomeProb C θ Λ a p φ (yhat, b) =
      (1 / 2 : ℝ) * (∑ yhat : γ, bornProb Λ (U_pos : Matrix (QubitIdx d) (QubitIdx d) ℂ) φ yhat) +
        (1 / 2 : ℝ) *
          (∑ yhat : γ, bornProb Λ (U_neg : Matrix (QubitIdx d) (QubitIdx d) ℂ) φ yhat) := by
    simp only [Fin.sum_univ_two, gradOutcomeProb_zero, gradOutcomeProb_one,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  rw [hsum, sum_bornProb_eq_one Λ U_pos hφ, sum_bornProb_eq_one Λ U_neg hφ]
  norm_num

/-- Single-shot per-coordinate gradient estimator `g_{(a,p)} = (-1)^{1 + b} ℓ(y, ŷ)` from
Algorithm 3 (`alg:gradientEst`). -/
@[expose]
def coordGradEst {γ : Type*} (ℓ : γ → γ → ℝ) (y : γ) (o : γ × Fin 2) : ℝ :=
  (-1 : ℝ) ^ (1 + o.2.1) * ℓ y o.1

/-- **Per-coordinate unbiasedness (`eqn:1cGrad_est`, Algorithm 3)**: conditional on sample
`(|φ⟩, y)`, the expectation of `coordGradEst` over Algorithm 3 measurement outcomes equals the
exact partial derivative `∂_{(a,p)} L(θ, |φ⟩, y)`. -/
theorem unbiased_coordGradEst {d L : ℕ} {γ : Type*} [Fintype γ]
    (C : LayeredPQC d L) (θ : Fin L × Fin d → ℝ)
    (Λ : QuantumInformation.QuantumObservable (QubitIdx d) γ) (ℓ : γ → γ → ℝ)
    (a : Fin L) (p : Fin d) (φ : QubitIdx d → ℂ) (y : γ) :
    ∑ yhat : γ, ∑ b : Fin 2,
        gradOutcomeProb C θ Λ a p φ (yhat, b) * coordGradEst ℓ y (yhat, b) =
      deriv (fun t : ℝ ↦ perSampleLoss Λ ℓ (C.unitary (Function.update θ (a, p) t)) φ y)
        (θ (a, p)) := by
  rw [perSampleLoss_partialDeriv C θ a p Λ ℓ φ y]
  refine Finset.sum_congr rfl fun yhat _ ↦ ?_
  have hsum2 : ∑ b : Fin 2, gradOutcomeProb C θ Λ a p φ (yhat, b) * coordGradEst ℓ y (yhat, b) =
      ℓ y yhat * (gradOutcomeProb C θ Λ a p φ (yhat, 1) -
        gradOutcomeProb C θ Λ a p φ (yhat, 0)) := by
    simp only [Fin.sum_univ_two, coordGradEst, Fin.val_zero, Fin.val_one]
    ring
  rw [hsum2, gradOutcomeProb_one, gradOutcomeProb_zero, bornProb_eq_trace_re, bornProb_eq_trace_re]
  have hE_pos := exp_I_smul_conjTranspose (C.sigmaOp_isHermitian a p)
    (C.sigmaOp_mul_self a p) (Real.pi / 4)
  have hE_neg : (NormedSpace.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) • C.sigmaOp a p))ᴴ =
      NormedSpace.exp ((Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) • C.sigmaOp a p) := by
    rw [← hE_pos, Matrix.conjTranspose_conjTranspose]
  rw [half_bornProb_diff_eq_commutator _ _ _ (C.sigmaOp a p) _ _ φ hE_pos hE_neg
    (commutator_eq_exp_sub_exp (C.sigmaOp_mul_self a p) _)]
  have hreal : ∀ z : ℂ, ℓ y yhat * (-(Complex.I / 2 : ℂ) * z).re =
      (-(Complex.I / 2 : ℂ) * (ℓ y yhat : ℂ) * z).re := fun z ↦ by
    simp [Complex.mul_re, Complex.mul_im]; ring
  exact hreal _

/-- Uniform second-moment bound for `coordGradEst`: if `|ℓ(y, ŷ)| ≤ B`, then
`(coordGradEst ℓ y o)² ≤ B²` for every measurement outcome `o`. -/
theorem coordGradEst_sq_le {γ : Type*} {ℓ : γ → γ → ℝ} {B : ℝ}
    (hB : ∀ y yhat, |ℓ y yhat| ≤ B) (y : γ) (o : γ × Fin 2) :
    (coordGradEst ℓ y o) ^ 2 ≤ B ^ 2 := by
  unfold coordGradEst
  have hsign : ((-1 : ℝ) ^ (1 + o.2.1)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [mul_pow, hsign, one_mul, ← sq_abs (ℓ y o.1)]
  exact pow_le_pow_left₀ (abs_nonneg _) (hB y o.1) 2

end CoordGradEstimator

/-! ### 5. Pairwise one-shot gradient estimator unbiasedness (Lemma 5, `thm:unbiasedgrad`) -/

section PairwiseGradEstimator

/-- Sparse pairwise gradient estimator `g(i, j) = (c / 2) (g_i e_i + g_j e_j)`
(Equation `eqn:gradEst`, Algorithm 3). -/
def gradEstimator {κ : Type*} [DecidableEq κ] (c : ℕ) (i j : κ) (gi gj : ℝ) : κ → ℝ :=
  ((c : ℝ) / 2) • (gi • Pi.single i 1 + gj • Pi.single j 1)

/-- Coordinate evaluation of `gradEstimator`. -/
lemma gradEstimator_apply {κ : Type*} [DecidableEq κ] (c : ℕ) (i j k : κ) (gi gj : ℝ) :
    gradEstimator c i j gi gj k =
      ((c : ℝ) / 2) * (gi * (if k = i then 1 else 0) + gj * (if k = j then 1 else 0)) := by
  simp [gradEstimator, Pi.single_apply]

/-- First active coordinate of `gradEstimator` when `i ≠ j`. -/
lemma gradEstimator_apply_fst {κ : Type*} [DecidableEq κ] (c : ℕ) {i j : κ} (hij : i ≠ j)
    (gi gj : ℝ) :
    gradEstimator c i j gi gj i = ((c : ℝ) / 2) * gi := by
  simp [gradEstimator, Pi.single_eq_of_ne hij]

/-- Second active coordinate of `gradEstimator` when `i ≠ j`. -/
lemma gradEstimator_apply_snd {κ : Type*} [DecidableEq κ] (c : ℕ) {i j : κ} (hij : i ≠ j)
    (gi gj : ℝ) :
    gradEstimator c i j gi gj j = ((c : ℝ) / 2) * gj := by
  simp [gradEstimator, Pi.single_eq_of_ne hij.symm]

/-- Inactive coordinates of `gradEstimator` vanish. -/
lemma gradEstimator_apply_of_ne {κ : Type*} [DecidableEq κ] (c : ℕ) {i j k : κ}
    (hki : k ≠ i) (hkj : k ≠ j) (gi gj : ℝ) :
    gradEstimator c i j gi gj k = 0 := by
  simp [gradEstimator, Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]

/-- Exact squared Euclidean norm of `gradEstimator` for distinct coordinates `i ≠ j`. -/
theorem norm_sq_gradEstimator {κ : Type*} [Fintype κ] [DecidableEq κ] (c : ℕ) {i j : κ}
    (hij : i ≠ j) (gi gj : ℝ) :
    ∑ k : κ, (gradEstimator c i j gi gj k) ^ 2 = ((c : ℝ) / 2) ^ 2 * (gi ^ 2 + gj ^ 2) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase _ _ hjmem]
  have hzero : ∑ k ∈ (Finset.univ.erase i).erase j, (gradEstimator c i j gi gj k) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [gradEstimator_apply_of_ne c (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      (Finset.mem_erase.mp hk).1, zero_pow two_ne_zero]
  rw [hzero, add_zero, gradEstimator_apply_fst c hij, gradEstimator_apply_snd c hij]
  ring

/-- Squared Euclidean norm bound for `gradEstimator` when `|gi| ≤ B` and `|gj| ≤ B`. -/
theorem norm_sq_gradEstimator_le {κ : Type*} [Fintype κ] [DecidableEq κ] (c : ℕ) {i j : κ}
    (hij : i ≠ j) {gi gj B : ℝ} (hgi : |gi| ≤ B) (hgj : |gj| ≤ B) :
    ∑ k : κ, (gradEstimator c i j gi gj k) ^ 2 ≤ ((c : ℝ) ^ 2 / 2) * B ^ 2 := by
  rw [norm_sq_gradEstimator c hij]
  have h1 : gi ^ 2 ≤ B ^ 2 := by rw [← sq_abs gi]; exact pow_le_pow_left₀ (abs_nonneg _) hgi 2
  have h2 : gj ^ 2 ≤ B ^ 2 := by rw [← sq_abs gj]; exact pow_le_pow_left₀ (abs_nonneg _) hgj 2
  nlinarith [sq_nonneg ((c : ℝ) / 2)]

private lemma sum_offDiag_eq_sum_erase {κ : Type*} [Fintype κ] [DecidableEq κ]
    (f : κ → κ → ℝ) :
    ∑ p ∈ (Finset.univ : Finset κ).offDiag, f p.1 p.2 =
      ∑ i : κ, ∑ j ∈ Finset.univ.erase i, f i j := by
  have hoff : (Finset.univ : Finset κ).offDiag =
      (Finset.univ.sigma fun i : κ ↦ Finset.univ.erase i).map
        ⟨fun s ↦ (s.1, s.2), fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by cases h; rfl⟩ := by
    ext ⟨i, j⟩
    simp only [Finset.mem_offDiag, Finset.mem_map, Finset.mem_sigma, Finset.mem_univ,
      Finset.mem_erase, true_and, and_true, Sigma.exists]
    exact ⟨fun h ↦ ⟨i, j, h.symm, rfl⟩, fun ⟨a, b, h, hab⟩ ↦ by cases hab; exact h.symm⟩
  rw [hoff, Finset.sum_map, Finset.sum_sigma]
  rfl

/-- Abstract unbiasedness of the sparse pairwise gradient estimator: given any independent
per-coordinate unbiased estimators `(P k, G k)` of a target vector `v : κ → ℝ`, averaging
`gradEstimator (Fintype.card κ) i j (G i ω₁) (G j ω₂)` over uniformly random distinct coordinate
pairs `(i, j)` and independent samples `(ω₁, ω₂)` recovers `v` exactly. -/
theorem unbiased_pairwise_gradEstimator {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [Fintype Ω]
    (hc : 2 ≤ Fintype.card κ)
    (P : κ → Ω → ℝ) (G : κ → Ω → ℝ) (v : κ → ℝ)
    (hP_sum : ∀ k, ∑ ω : Ω, P k ω = 1)
    (hG_unbiased : ∀ k, ∑ ω : Ω, P k ω * G k ω = v k) :
    let c := Fintype.card κ
    ((c * (c - 1) : ℝ))⁻¹ •
      ∑ p ∈ (Finset.univ : Finset κ).offDiag,
        ∑ ω₁ : Ω, ∑ ω₂ : Ω,
          (P p.1 ω₁ * P p.2 ω₂) • gradEstimator c p.1 p.2 (G p.1 ω₁) (G p.2 ω₂) = v := by
  intro c
  funext k
  have hinner : ∀ p : κ × κ,
      (∑ ω₁ : Ω, ∑ ω₂ : Ω,
        (P p.1 ω₁ * P p.2 ω₂) • gradEstimator c p.1 p.2 (G p.1 ω₁) (G p.2 ω₂)) k =
      ((c : ℝ) / 2) *
        (v p.1 * (if k = p.1 then 1 else 0) + v p.2 * (if k = p.2 then 1 else 0)) := by
    intro p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, gradEstimator_apply]
    have hsplit : ∀ ω₁ ω₂ : Ω,
        P p.1 ω₁ * P p.2 ω₂ *
          (((c : ℝ) / 2) *
            (G p.1 ω₁ * (if k = p.1 then 1 else 0) + G p.2 ω₂ * (if k = p.2 then 1 else 0))) =
        ((c : ℝ) / 2) *
          ((P p.1 ω₁ * G p.1 ω₁ * (if k = p.1 then 1 else 0)) * P p.2 ω₂ +
            P p.1 ω₁ * (P p.2 ω₂ * G p.2 ω₂ * (if k = p.2 then 1 else 0))) := fun ω₁ ω₂ ↦ by ring
    simp_rw [hsplit, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hP_sum, mul_one, one_mul, hG_unbiased]
  rw [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  simp_rw [hinner, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hsum1 : ∑ p ∈ (Finset.univ : Finset κ).offDiag, v p.1 * (if k = p.1 then 1 else 0) =
      ((c - 1 : ℕ) : ℝ) * v k := by
    rw [sum_offDiag_eq_sum_erase (fun i _ ↦ v i * (if k = i then 1 else 0))]
    simp_rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ]
    rw [Finset.sum_eq_single k (fun i _ hik ↦ by simp [hik.symm])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp [c]
  have hsum2 : ∑ p ∈ (Finset.univ : Finset κ).offDiag, v p.2 * (if k = p.2 then 1 else 0) =
      ((c - 1 : ℕ) : ℝ) * v k := by
    rw [sum_offDiag_eq_sum_erase (fun _ j ↦ v j * (if k = j then 1 else 0))]
    have hinner2 : ∀ i : κ, ∑ j ∈ Finset.univ.erase i, v j * (if k = j then 1 else 0) =
        if k = i then 0 else v k := by
      intro i
      by_cases hki : k = i
      · subst hki
        simp only [↓reduceIte]
        exact Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1.symm]
      · simp only [hki, ↓reduceIte]
        rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk.symm])
          (fun hk ↦ absurd (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩) hk)]
        simp
    simp_rw [hinner2]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
    have hfilt : (Finset.univ.filter (fun i : κ ↦ ¬k = i)) = Finset.univ.erase k := by
      ext i; simp [eq_comm]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ]
  rw [hsum1, hsum2]
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hc1_pos : (0 : ℝ) < (c : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    linarith
  rw [Nat.cast_sub (by omega : 1 ≤ c), Nat.cast_one]
  have hne : (c : ℝ) * ((c : ℝ) - 1) ≠ 0 := mul_ne_zero hc_pos.ne' hc1_pos.ne'
  field_simp [hne]
  ring

/-- **Lemma 5 (`thm:unbiasedgrad`, Supplementary Note 12)**: for `2 ≤ L * d`, any data
distribution `Q` with `∑ Q = 1`, and normalized pure states `φ`, the expectation of the
Algorithm 3 gradient estimator `gradEstimator` over uniformly random distinct coordinate pairs,
two i.i.d. labeled quantum samples, and ancilla measurement outcomes equals the exact gradient of
`expectedLoss`. -/
theorem unbiased_gradEstimator {d L : ℕ} {χ γ : Type*} [Fintype χ] [Fintype γ]
    (hc : 2 ≤ Fintype.card (Fin L × Fin d))
    (Q : χ × γ → ℝ) (hQ_sum : ∑ xy : χ × γ, Q xy = 1)
    (φ : χ → (QubitIdx d → ℂ)) (hφ : ∀ x, ∑ i, ‖φ x i‖ ^ 2 = 1)
    (C : LayeredPQC d L) (θ : Fin L × Fin d → ℝ)
    (Λ : QuantumInformation.QuantumObservable (QubitIdx d) γ) (ℓ : γ → γ → ℝ) :
    let c := Fintype.card (Fin L × Fin d)
    ((c * (c - 1) : ℝ))⁻¹ •
      ∑ p ∈ (Finset.univ : Finset (Fin L × Fin d)).offDiag,
        ∑ xy₁ : χ × γ, ∑ xy₂ : χ × γ,
          ∑ o₁ : γ × Fin 2, ∑ o₂ : γ × Fin 2,
            (Q xy₁ * gradOutcomeProb C θ Λ p.1.1 p.1.2 (φ xy₁.1) o₁ *
              (Q xy₂ * gradOutcomeProb C θ Λ p.2.1 p.2.2 (φ xy₂.1) o₂)) •
              gradEstimator c p.1 p.2
                (coordGradEst ℓ xy₁.2 o₁) (coordGradEst ℓ xy₂.2 o₂) =
      fun k ↦ deriv (fun t : ℝ ↦ expectedLoss Q φ Λ ℓ (C.unitary (Function.update θ k t)))
        (θ k) := by
  intro c
  let P : (Fin L × Fin d) → (χ × γ) × (γ × Fin 2) → ℝ :=
    fun k s ↦ Q s.1 * gradOutcomeProb C θ Λ k.1 k.2 (φ s.1.1) s.2
  let G : (Fin L × Fin d) → (χ × γ) × (γ × Fin 2) → ℝ :=
    fun _ s ↦ coordGradEst ℓ s.1.2 s.2
  let v : (Fin L × Fin d) → ℝ :=
    fun k ↦ deriv (fun t : ℝ ↦ expectedLoss Q φ Λ ℓ (C.unitary (Function.update θ k t))) (θ k)
  have hP_sum : ∀ k, ∑ s : (χ × γ) × (γ × Fin 2), P k s = 1 := by
    intro k
    rw [Fintype.sum_prod_type]
    have hinner : ∀ xy : χ × γ, ∑ o : γ × Fin 2, P k (xy, o) = Q xy := fun xy ↦ by
      simp only [P, ← Finset.mul_sum, Fintype.sum_prod_type]
      rw [sum_gradOutcomeProb_eq_one C θ Λ k.1 k.2 (hφ xy.1), mul_one]
    simp_rw [hinner, hQ_sum]
  have hG_unbiased : ∀ k, ∑ s : (χ × γ) × (γ × Fin 2), P k s * G k s = v k := by
    intro k
    dsimp only [v]
    rw [Fintype.sum_prod_type, expectedLoss_partialDeriv Q φ C θ k Λ ℓ]
    refine Finset.sum_congr rfl fun xy _ ↦ ?_
    simp only [P, G, mul_assoc, ← Finset.mul_sum, Fintype.sum_prod_type]
    congr 1
    exact unbiased_coordGradEst C θ Λ ℓ k.1 k.2 (φ xy.1) xy.2
  have habs := unbiased_pairwise_gradEstimator hc P G v hP_sum hG_unbiased
  change _ = v
  rw [← habs]
  refine congrArg (((c * (c - 1) : ℝ))⁻¹ • ·) (Finset.sum_congr rfl fun p _ ↦ ?_)
  symm
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun xy₁ _ ↦ ?_
  conv_lhs => arg 2; ext o₁; rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]

end PairwiseGradEstimator

/-! ### 6. Holevo–Helstrom optimal expected loss (`eqn:optimalLoss`) -/

section HolevoHelstrom

/-- Binary `0-1` classification loss `ℓ(y, ŷ) = 1_{y ≠ ŷ}`. -/
@[expose]
def zeroOneLoss : Bool → Bool → ℝ :=
  fun y yhat ↦ if y = yhat then 0 else 1

/-- Signed empirical ensemble operator `(1 / N) ∑_j y_j |φ_j⟩⟨φ_j|` (`y_j ∈ {+1, -1}`)
appearing in the Holevo–Helstrom optimal expected loss (`eqn:optimalLoss`). -/
def helstromOperator {N : ℕ} {ι : Type*} (φ : Fin N → (ι → ℂ)) (y : Fin N → Bool) :
    Matrix ι ι ℂ :=
  ((N : ℂ)⁻¹) • ∑ j : Fin N, (if y j then (1 : ℂ) else -1) • pureDensity (φ j)

/-- Definitional unfolding of `helstromOperator`. -/
lemma helstromOperator_def {N : ℕ} {ι : Type*} (φ : Fin N → (ι → ℂ)) (y : Fin N → Bool) :
    helstromOperator φ y =
      ((N : ℂ)⁻¹) • ∑ j : Fin N, (if y j then (1 : ℂ) else -1) • pureDensity (φ j) := by rfl

/-- `helstromOperator φ y` is Hermitian for every labeled batch `(φ, y)`. -/
lemma helstromOperator_isHermitian {N : ℕ} {ι : Type*} (φ : Fin N → (ι → ℂ)) (y : Fin N → Bool) :
    (helstromOperator φ y).IsHermitian := by
  rw [Matrix.IsHermitian, helstromOperator, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  have hNstar : star ((N : ℂ)⁻¹) = (N : ℂ)⁻¹ := by simp
  rw [hNstar]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.conjTranspose_smul, (pureDensity_isHermitian (φ j)).eq]
  cases y j <;> simp

private lemma perSampleLoss_eq {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq ι]
    (Λ : QuantumInformation.QuantumObservable ι γ) (ℓ : γ → γ → ℝ)
    (U : Matrix ι ι ℂ) (φ : ι → ℂ) (y : γ) :
    perSampleLoss Λ ℓ U φ y = ∑ yhat : γ, ℓ y yhat * bornProb Λ U φ yhat := rfl

private lemma avgPerSampleLoss_eq {n : ℕ} {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq ι]
    (samples : Fin n → (ι → ℂ) × γ) (Λ : QuantumInformation.QuantumObservable ι γ)
    (ℓ : γ → γ → ℝ) (U : Matrix ι ι ℂ) :
    avgPerSampleLoss samples Λ ℓ U =
      (n : ℝ)⁻¹ * ∑ i : Fin n, perSampleLoss Λ ℓ U (samples i).1 (samples i).2 := rfl

/-- Exact representation of the empirical binary `0-1` expected loss on a normalized batch in terms
of the Helstrom operator `H = helstromOperator φ y` and `S = Λ true - Λ false`. -/
lemma avgPerSampleLoss_zeroOneLoss_eq {N : ℕ} (hN : 0 < N)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : Fin N → (ι → ℂ)) (hφ : ∀ j, ∑ i, ‖φ j i‖ ^ 2 = 1) (y : Fin N → Bool)
    (Λ : QuantumInformation.QuantumObservable ι Bool) :
    avgPerSampleLoss (fun j ↦ (φ j, y j)) Λ zeroOneLoss 1 =
      (1 / 2 : ℝ) *
        (1 - ((CStarMatrix.ofMatrix.symm (Λ true) - CStarMatrix.ofMatrix.symm (Λ false)) *
          helstromOperator φ y).trace.re) := by
  let M_t : Matrix ι ι ℂ := CStarMatrix.ofMatrix.symm (Λ true)
  let M_f : Matrix ι ι ℂ := CStarMatrix.ofMatrix.symm (Λ false)
  have hsumM : M_t + M_f = 1 := by
    have h := congrArg CStarMatrix.ofMatrix.symm Λ.sum_eq_one
    rw [Fintype.sum_bool] at h
    exact h
  have hsingle : ∀ j : Fin N,
      perSampleLoss Λ zeroOneLoss 1 (φ j) (y j) =
        (1 / 2 : ℝ) *
          (1 - ((M_t - M_f) *
            ((if y j then (1 : ℂ) else -1) • pureDensity (φ j))).trace.re) := by
    intro j
    have htr1 : (pureDensity (φ j)).trace = 1 := by
      rw [pureDensity_trace, hφ j, Complex.ofReal_one]
    have hadd_re : (M_t * pureDensity (φ j)).trace.re + (M_f * pureDensity (φ j)).trace.re = 1 := by
      have h : (M_t * pureDensity (φ j)).trace + (M_f * pureDensity (φ j)).trace = 1 := by
        rw [← Matrix.trace_add, ← add_mul, hsumM, one_mul, htr1]
      simpa using congrArg Complex.re h
    rw [perSampleLoss_eq, Fintype.sum_bool]
    simp only [bornProb_eq_trace_re, zeroOneLoss]
    cases hy : y j
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, zero_mul, add_zero,
        Matrix.conjTranspose_one, Matrix.mul_one, neg_smul, one_smul, Matrix.mul_neg,
        sub_mul, Matrix.trace_neg, Matrix.trace_sub, Complex.neg_re, Complex.sub_re]
      change (M_t * pureDensity (φ j)).trace.re = _
      linarith
    · simp only [Bool.true_eq_false, ↓reduceIte, one_mul, zero_mul, zero_add,
        Matrix.conjTranspose_one, Matrix.mul_one, one_smul, sub_mul, Matrix.trace_sub,
        Complex.sub_re]
      change (M_f * pureDensity (φ j)).trace.re = _
      linarith
  rw [avgPerSampleLoss_eq]
  simp_rw [hsingle]
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  have htr_H : ((M_t - M_f) * helstromOperator φ y).trace.re =
      (N : ℝ)⁻¹ * ∑ j : Fin N,
        ((M_t - M_f) * ((if y j then (1 : ℂ) else -1) • pureDensity (φ j))).trace.re := by
    rw [helstromOperator, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sum,
      Matrix.trace_sum, Complex.mul_re, Complex.re_sum]
    have hre : ((N : ℂ)⁻¹).re = (N : ℝ)⁻¹ := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
    have him : ((N : ℂ)⁻¹).im = 0 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]
    rw [hre, him, zero_mul, sub_zero]
  rw [htr_H]
  field_simp [hNne]

/-- **Holevo–Helstrom lower bound (`eqn:optimalLoss`)**: for every binary POVM `Λ`, the average
`0-1` expected loss on a normalized labeled batch `(φ, y)` of size `N > 0` is at least
`(1 / 2) (1 - ‖(1 / N) ∑_j y_j |φ_j⟩⟨φ_j|‖₁)`. -/
theorem holevo_helstrom_lower_bound {N : ℕ} (hN : 0 < N)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : Fin N → (ι → ℂ)) (hφ : ∀ j, ∑ i, ‖φ j i‖ ^ 2 = 1) (y : Fin N → Bool)
    (Λ : QuantumInformation.QuantumObservable ι Bool) :
    (1 / 2 : ℝ) * (1 - (helstromOperator φ y).traceNorm) ≤
      avgPerSampleLoss (fun j ↦ (φ j, y j)) Λ zeroOneLoss 1 := by
  rw [avgPerSampleLoss_zeroOneLoss_eq hN φ hφ y Λ]
  let H := helstromOperator φ y
  have hH : H.IsHermitian := helstromOperator_isHermitian φ y
  let U : Matrix.unitaryGroup ι ℂ := hH.eigenvectorUnitary
  let M_t : Matrix ι ι ℂ := CStarMatrix.ofMatrix.symm (Λ true)
  let M_f : Matrix ι ι ℂ := CStarMatrix.ofMatrix.symm (Λ false)
  let S : Matrix ι ι ℂ := M_t - M_f
  let T : Matrix ι ι ℂ := (U : Matrix ι ι ℂ)ᴴ * S * (U : Matrix ι ι ℂ)
  have htr_eig : (S * H).trace.re = ∑ i : ι, (T i i).re * hH.eigenvalues i := by
    have hHspec : H = (U : Matrix ι ι ℂ) *
        Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * (U : Matrix ι ι ℂ)ᴴ := by
      simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
    have hcyc : (S * H).trace =
        (T * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)).trace := by
      conv_lhs => rw [hHspec]
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm _ (U : Matrix ι ι ℂ)ᴴ]
      simp only [T, Matrix.mul_assoc]
    rw [hcyc, Matrix.trace, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.mul_diagonal]
  have hMt_psd : M_t.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (Λ.nonneg true)
  have hMf_psd : M_f.PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp (Λ.nonneg false)
  have hsumM : M_t + M_f = 1 := by
    have h := congrArg CStarMatrix.ofMatrix.symm Λ.sum_eq_one
    rw [Fintype.sum_bool] at h
    exact h
  have hT_abs : ∀ i : ι, |(T i i).re| ≤ 1 := by
    intro i
    have hAt := hMt_psd.conjTranspose_mul_mul_same (U : Matrix ι ι ℂ)
    have hAf := hMf_psd.conjTranspose_mul_mul_same (U : Matrix ι ι ℂ)
    have ha_nn : 0 ≤ (((U : Matrix ι ι ℂ)ᴴ * M_t * (U : Matrix ι ι ℂ)) i i).re :=
      (Complex.nonneg_iff.mp hAt.diag_nonneg).1
    have hb_nn : 0 ≤ (((U : Matrix ι ι ℂ)ᴴ * M_f * (U : Matrix ι ι ℂ)) i i).re :=
      (Complex.nonneg_iff.mp hAf.diag_nonneg).1
    have hsum_ab : ((U : Matrix ι ι ℂ)ᴴ * M_t * (U : Matrix ι ι ℂ)) +
        ((U : Matrix ι ι ℂ)ᴴ * M_f * (U : Matrix ι ι ℂ)) = 1 := by
      have hU'U : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').1 U.2
      rw [← add_mul, ← mul_add, hsumM, mul_one, hU'U]
    have hdiag_sum : (((U : Matrix ι ι ℂ)ᴴ * M_t * (U : Matrix ι ι ℂ)) i i).re +
        (((U : Matrix ι ι ℂ)ᴴ * M_f * (U : Matrix ι ι ℂ)) i i).re = 1 := by
      simpa using congrArg (fun M : Matrix ι ι ℂ ↦ (M i i).re) hsum_ab
    have hT_eq : (T i i).re = (((U : Matrix ι ι ℂ)ᴴ * M_t * (U : Matrix ι ι ℂ)) i i).re -
        (((U : Matrix ι ι ℂ)ᴴ * M_f * (U : Matrix ι ι ℂ)) i i).re := by
      have hsub : T = ((U : Matrix ι ι ℂ)ᴴ * M_t * (U : Matrix ι ι ℂ)) -
          ((U : Matrix ι ι ℂ)ᴴ * M_f * (U : Matrix ι ι ℂ)) := by simp [T, S, mul_sub, sub_mul]
      rw [hsub]; simp
    rw [hT_eq, abs_le]
    constructor <;> linarith
  have hle : (S * H).trace.re ≤ H.traceNorm := by
    rw [htr_eig, hH.traceNorm_eq_sum_abs_eigenvalues]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc
      (T i i).re * hH.eigenvalues i ≤ |(T i i).re * hH.eigenvalues i| := le_abs_self _
      _ = |(T i i).re| * |hH.eigenvalues i| := abs_mul _ _
      _ ≤ 1 * |hH.eigenvalues i| := mul_le_mul_of_nonneg_right (hT_abs i) (abs_nonneg _)
      _ = |hH.eigenvalues i| := one_mul _
  linarith

/-- **Holevo–Helstrom attainment (`eqn:optimalLoss`)**: the spectral positive/negative projection
POVM of `helstromOperator φ y` attains the exact Holevo–Helstrom optimal expected loss
`(1 / 2) (1 - ‖(1 / N) ∑_j y_j |φ_j⟩⟨φ_j|‖₁)`. -/
theorem holevo_helstrom_attained {N : ℕ} (hN : 0 < N)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : Fin N → (ι → ℂ)) (hφ : ∀ j, ∑ i, ‖φ j i‖ ^ 2 = 1) (y : Fin N → Bool) :
    ∃ Λ : QuantumInformation.QuantumObservable ι Bool,
      avgPerSampleLoss (fun j ↦ (φ j, y j)) Λ zeroOneLoss 1 =
        (1 / 2 : ℝ) * (1 - (helstromOperator φ y).traceNorm) := by
  let H := helstromOperator φ y
  have hH : H.IsHermitian := helstromOperator_isHermitian φ y
  let U : Matrix.unitaryGroup ι ℂ := hH.eigenvectorUnitary
  let dTrue : ι → ℂ := fun i ↦ if 0 ≤ hH.eigenvalues i then 1 else 0
  let dFalse : ι → ℂ := fun i ↦ if 0 ≤ hH.eigenvalues i then 0 else 1
  let PTrue : Matrix ι ι ℂ := (U : Matrix ι ι ℂ) * Matrix.diagonal dTrue * (U : Matrix ι ι ℂ)ᴴ
  let PFalse : Matrix ι ι ℂ := (U : Matrix ι ι ℂ) * Matrix.diagonal dFalse * (U : Matrix ι ι ℂ)ᴴ
  have hPTrue_psd : PTrue.PosSemidef :=
    (Matrix.PosSemidef.diagonal fun i ↦ by dsimp [dTrue]; split_ifs <;> simp)
      |>.mul_mul_conjTranspose_same (U : Matrix ι ι ℂ)
  have hPFalse_psd : PFalse.PosSemidef :=
    (Matrix.PosSemidef.diagonal fun i ↦ by dsimp [dFalse]; split_ifs <;> simp)
      |>.mul_mul_conjTranspose_same (U : Matrix ι ι ℂ)
  have hP_sum : PTrue + PFalse = 1 := by
    have hd_sum : Matrix.diagonal dTrue + Matrix.diagonal dFalse = (1 : Matrix ι ι ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [dTrue, dFalse]; split_ifs <;> simp
      · simp [hij]
    have hUU' : (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).1 U.2
    simp only [PTrue, PFalse, ← add_mul, ← mul_add, hd_sum, mul_one, hUU']
  let Λ : QuantumInformation.QuantumObservable ι Bool :=
    QuantumInformation.QuantumObservable.mk
      (fun b ↦ CStarMatrix.ofMatrix (if b then PTrue else PFalse))
      (fun b ↦ by
        cases b
        · exact CStarMatrix.nonneg_iff_posSemidef.mpr hPFalse_psd
        · exact CStarMatrix.nonneg_iff_posSemidef.mpr hPTrue_psd)
      (by
        rw [Fintype.sum_bool]
        ext i j
        exact congrFun (congrFun hP_sum i) j)
  refine ⟨Λ, ?_⟩
  rw [avgPerSampleLoss_zeroOneLoss_eq hN φ hφ y Λ]
  congr 2
  have hHspec : H = (U : Matrix ι ι ℂ) *
      Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * (U : Matrix ι ι ℂ)ᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  have hU'U : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').1 U.2
  have hmid : (Matrix.diagonal dTrue - Matrix.diagonal dFalse) *
      Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) =
      Matrix.diagonal (fun i ↦ ((|hH.eigenvalues i| : ℝ) : ℂ)) := by
    have hdiag_sub : Matrix.diagonal dTrue - Matrix.diagonal dFalse =
        Matrix.diagonal (fun i ↦ dTrue i - dFalse i) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hdiag_sub, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    dsimp only [dTrue, dFalse, Function.comp_apply]
    split_ifs with hi
    · rw [sub_zero, one_mul, abs_of_nonneg hi]; rfl
    · push Not at hi
      rw [zero_sub, neg_one_mul, abs_of_neg hi, Complex.ofReal_neg]; rfl
  have hprod : (PTrue - PFalse) * H =
      (U : Matrix ι ι ℂ) * Matrix.diagonal (fun i ↦ ((|hH.eigenvalues i| : ℝ) : ℂ)) *
        (U : Matrix ι ι ℂ)ᴴ := by
    have hsub : PTrue - PFalse =
        (U : Matrix ι ι ℂ) * (Matrix.diagonal dTrue - Matrix.diagonal dFalse) *
          (U : Matrix ι ι ℂ)ᴴ := by simp only [PTrue, PFalse, mul_sub, sub_mul]
    rw [hsub]
    conv_lhs => rw [hHspec]
    calc
      (U : Matrix ι ι ℂ) * (Matrix.diagonal dTrue - Matrix.diagonal dFalse) *
          (U : Matrix ι ι ℂ)ᴴ *
          ((U : Matrix ι ι ℂ) * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
            (U : Matrix ι ι ℂ)ᴴ)
          = (U : Matrix ι ι ℂ) * (Matrix.diagonal dTrue - Matrix.diagonal dFalse) *
              ((U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)) *
              Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * (U : Matrix ι ι ℂ)ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = (U : Matrix ι ι ℂ) *
            ((Matrix.diagonal dTrue - Matrix.diagonal dFalse) *
              Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)) * (U : Matrix ι ι ℂ)ᴴ := by
            rw [hU'U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (U : Matrix ι ι ℂ) * Matrix.diagonal (fun i ↦ ((|hH.eigenvalues i| : ℝ) : ℂ)) *
            (U : Matrix ι ι ℂ)ᴴ := by rw [hmid]
  have htr : ((CStarMatrix.ofMatrix.symm (Λ true) - CStarMatrix.ofMatrix.symm (Λ false)) *
      H).trace = (Matrix.diagonal (fun i ↦ ((|hH.eigenvalues i| : ℝ) : ℂ))).trace := by
    change ((PTrue - PFalse) * H).trace = _
    rw [hprod, Matrix.trace_mul_comm _ (U : Matrix ι ι ℂ)ᴴ, ← Matrix.mul_assoc, hU'U,
      Matrix.one_mul]
  change ((CStarMatrix.ofMatrix.symm (Λ true) - CStarMatrix.ofMatrix.symm (Λ false)) *
      H).trace.re = H.traceNorm
  rw [htr, Matrix.trace_diagonal, hH.traceNorm_eq_sum_abs_eigenvalues, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Complex.ofReal_re _

end HolevoHelstrom

end Papers.arxiv_2407_13858
