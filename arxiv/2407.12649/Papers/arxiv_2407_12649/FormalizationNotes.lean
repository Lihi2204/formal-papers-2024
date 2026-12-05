module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Cudby, Sergii Strelchuk, "Learning
   Gaussian Operations and the Matchgate Hierarchy", arXiv:2407.12649,
   https://arxiv.org/abs/2407.12649. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_12649.Distance
public import Papers.arxiv_2407_12649.Gaussian
public import Papers.arxiv_2407_12649.Majorana
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Formalization Notes: Concrete Witnesses for Proof Adjustments

This module provides compiling, standard-Lean-axiom counterexample theorems witnessing the
intermediate proof adjustments documented in `Papers/arxiv_2407_12649/README.md`
(`## Formalization Notes`). Every headline result of Cudby and Strelchuk (`arXiv:2407.12649`)
— Lemma 1, Lemma 2, Lemma 3, Theorem 1, and Theorem 2 — is unconditionally true and proved in
full in the companion modules; these witnesses document why the formalization uses stronger
replacement proofs for five intermediate steps in the paper:

* `skewHermitian_goldenThompson_counterexample`: witnesses that the Golden–Thompson inequality
  `Tr(e^{A+B}) ≤ Tr(e^A e^B)` fails for skew-Hermitian matrices `A, B` (`main.tex:668-671`).
* `trace_conj_majorana_eq_zero`: witnesses that the identity Majorana coefficient
  `c_∅(α M γ_μ M†)` vanishes identically (`main.tex:471`).
* `sqrt_additive_error_counterexample`: witnesses that `|p̂ - p| ≤ η` does not imply
  `|√p̂ - √p| ≤ η / 2` near `p = 0` (`main.tex:243`).
* `blockDiagonal_twoMinor_vanishes` and `rowSign_product_flip_nonorthogonal`: witness the
  block-diagonal vanishing and `t_{2l-1} t_{2l}` sign ambiguity in `main.tex:291-307`.
* `paper_recurrence_exponent_gap`: witnesses that `(4n)^{k-2} (n / (η / (4n)^{k-2}))²` evaluates
  to `4^{3(k-2)} n^{3(k-2)} (n / η)²` rather than `4^{3(k-2)} n^{2(k-2)} (n / η)²`
  (`main.tex:525-526`), whereas our sharp `√n` Majorana–Fourier bound recovers the paper's exact
  `n^{2(k-2)}` exponent.

## Main results

* `skewHermitian_goldenThompson_counterexample` (`main.tex:668-671`).
* `trace_conj_majorana_eq_zero` (`main.tex:471`).
* `sqrt_additive_error_counterexample` (`main.tex:243`).
* `blockDiagonal_twoMinor_vanishes` and `rowSign_product_flip_nonorthogonal` (`main.tex:291-307`).
* `paper_recurrence_exponent_gap` (`main.tex:525-526`).
-/

public section

namespace Papers.arxiv_2407_12649

open Matrix Finset Cslib.Quantum

private noncomputable def clmOfBoolMat :
    Matrix Bool Bool ℂ ≃ₐ[ℂ] ((Bool → ℂ) →L[ℂ] (Bool → ℂ)) where
  toFun A := (Matrix.toLin' A).toContinuousLinearMap
  invFun T := LinearMap.toMatrix' T.toLinearMap
  left_inv A := LinearMap.toMatrix'_toLin' A
  right_inv T := by
    ext x i
    change ((Matrix.toLin' (LinearMap.toMatrix' T.toLinearMap)) x) i = T x i
    rw [Matrix.toLin'_toMatrix']
    rfl
  map_mul' A B := by
    ext x i
    change (Matrix.toLin' (A * B) x) i = (Matrix.toLin' A (Matrix.toLin' B x)) i
    rw [Matrix.toLin'_mul]
    rfl
  map_add' A B := by
    ext x i
    change (Matrix.toLin' (A + B) x) i = (Matrix.toLin' A x) i + (Matrix.toLin' B x) i
    simp
  commutes' c := by
    ext x i
    change (Matrix.toLin' (algebraMap ℂ (Matrix Bool Bool ℂ) c) x) i =
      (algebraMap ℂ ((Bool → ℂ) →L[ℂ] (Bool → ℂ)) c x) i
    simp [Algebra.algebraMap_eq_smul_one]

private theorem clmOfBoolMat_symm_continuous : Continuous clmOfBoolMat.symm := by
  refine continuous_matrix fun i j => ?_
  have h : (fun T : (Bool → ℂ) →L[ℂ] (Bool → ℂ) => clmOfBoolMat.symm T i j) =
      fun T => T (Pi.single j 1) i := by
    funext T
    have h1 : clmOfBoolMat (clmOfBoolMat.symm T) (Pi.single j 1) i =
        clmOfBoolMat.symm T i j := by
      change (clmOfBoolMat.symm T *ᵥ Pi.single j 1) i = clmOfBoolMat.symm T i j
      rw [Matrix.mulVec_single_one]; rfl
    rw [← h1, AlgEquiv.apply_symm_apply]
  rw [h]
  exact (continuous_apply i).comp
    (ContinuousLinearMap.apply ℂ (Bool → ℂ) (Pi.single j 1)).continuous

private theorem clmOfBoolMat_map_exp (A : Matrix Bool Bool ℂ) :
    clmOfBoolMat (NormedSpace.exp A) = NormedSpace.exp (clmOfBoolMat A) := by
  rw [NormedSpace.exp_eq_tsum ℂ, NormedSpace.exp_eq_tsum ℂ]
  dsimp only
  have hsum_end : Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • (clmOfBoolMat A) ^ k) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_summable (𝕂 := ℂ) (clmOfBoolMat A)
  have hhas_mat : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • A ^ k)
      (clmOfBoolMat.symm (∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • (clmOfBoolMat A) ^ k)) := by
    have h := hsum_end.hasSum.map clmOfBoolMat.symm.toAddMonoidHom clmOfBoolMat_symm_continuous
    simpa [Function.comp_def, map_smul, map_pow] using h
  rw [hhas_mat.tsum_eq, AlgEquiv.apply_symm_apply]

/-- Euler formula for involutive `2 × 2` matrices: if `P² = I`, then
`exp (i θ P) = cos θ • I + (i sin θ) • P`. -/
private theorem exp_I_mul_involutive {P : Matrix Bool Bool ℂ} (hP : P * P = 1) (θ : ℝ) :
    NormedSpace.exp ((Complex.I * (θ : ℂ)) • P) =
      ((Real.cos θ : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) +
      (Complex.I * (Real.sin θ : ℂ)) • P := by
  let A : Matrix Bool Bool ℂ := (Complex.I * (θ : ℂ)) • P
  let TA : (Bool → ℂ) →L[ℂ] (Bool → ℂ) := clmOfBoolMat A
  let TP : (Bool → ℂ) →L[ℂ] (Bool → ℂ) := clmOfBoolMat P
  let g : ℝ → (Bool → ℂ) →L[ℂ] (Bool → ℂ) := fun t =>
    Real.cos (t * θ) • (1 : (Bool → ℂ) →L[ℂ] (Bool → ℂ)) +
    Real.sin (t * θ) • (Complex.I • TP)
  let F : ℝ → (Bool → ℂ) →L[ℂ] (Bool → ℂ) := fun t => NormedSpace.exp (t • (-TA)) * g t
  have hTP2 : TP * TP = 1 := by
    dsimp only [TP]; rw [← map_mul, hP, map_one]
  have hTA_eq : TA = (Complex.I * (θ : ℂ)) • TP := by
    dsimp only [TA, A, TP]; exact map_smul clmOfBoolMat _ _
  have hreal_smul_clm : ∀ (r : ℝ) (T : (Bool → ℂ) →L[ℂ] (Bool → ℂ)),
      r • T = (r : ℂ) • T := fun r T => by
    ext x i; simp [Complex.real_smul]
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (TA * g t) t := by
    intro t
    have hmul_t : HasDerivAt (fun u : ℝ => u * θ) θ t := by
      simpa using (hasDerivAt_id t).mul_const θ
    have hcos : HasDerivAt (fun u : ℝ => Real.cos (u * θ)) (-(Real.sin (t * θ)) * θ) t := by
      simpa [neg_mul] using hmul_t.cos
    have hsin : HasDerivAt (fun u : ℝ => Real.sin (u * θ)) (Real.cos (t * θ) * θ) t := by
      simpa using hmul_t.sin
    have h1 := hcos.smul_const (1 : (Bool → ℂ) →L[ℂ] (Bool → ℂ))
    have h2 := hsin.smul_const (Complex.I • TP)
    have hadd := h1.add h2
    convert hadd using 1
    dsimp only [g]
    simp only [hreal_smul_clm]
    rw [hTA_eq, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
        mul_smul_comm, mul_one, hTP2, smul_smul, smul_smul, smul_smul, smul_smul, add_comm]
    congr 1
    · congr 1
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      rw [Complex.ofReal_mul, Complex.ofReal_neg]
      calc
        Complex.I * (θ : ℂ) * (Real.sin (t * θ) : ℂ) * Complex.I
            = (Complex.I * Complex.I) * ((Real.sin (t * θ) : ℂ) * (θ : ℂ)) := by ring
        _ = -(Real.sin (t * θ) : ℂ) * (θ : ℂ) := by rw [hI2]; ring
    · congr 1; rw [Complex.ofReal_mul]; ring
  have hF_deriv : ∀ t : ℝ, HasDerivAt F 0 t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • (-TA)))
        (NormedSpace.exp (t • (-TA)) * (-TA)) t := hasDerivAt_exp_smul_const (-TA) t
    have hprod := h1.mul (hg_deriv t)
    convert hprod using 1
    simp only [mul_neg, neg_mul, mul_assoc, neg_add_cancel]
  have hF_const : F 1 = F 0 := is_const_of_deriv_eq_zero
    (fun t => (hF_deriv t).differentiableAt) (fun t => (hF_deriv t).deriv) 1 0
  have hF0 : F 0 = 1 := by simp [F, g]
  have hF1 : F 1 = NormedSpace.exp (-TA) * g 1 := by simp [F]
  have hunit : NormedSpace.exp TA * NormedSpace.exp (-TA) = 1 := by
    have hA : NormedSpace.exp A * NormedSpace.exp (-A) = 1 := by
      rw [← Matrix.exp_add_of_commute A (-A) (Commute.neg_right (Commute.refl A)), add_neg_cancel,
          NormedSpace.exp_zero]
    have h := congr_arg clmOfBoolMat hA
    simpa only [map_mul, map_one, clmOfBoolMat_map_exp, map_neg] using h
  have hg1_eq : g 1 = NormedSpace.exp TA := by
    calc
      g 1 = (NormedSpace.exp TA * NormedSpace.exp (-TA)) * g 1 := by rw [hunit, one_mul]
      _ = NormedSpace.exp TA * F 1 := by rw [hF1, mul_assoc]
      _ = NormedSpace.exp TA := by rw [hF_const, hF0, mul_one]
  have hclm : clmOfBoolMat (NormedSpace.exp A) =
      clmOfBoolMat (((Real.cos θ : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) +
        (Complex.I * (Real.sin θ : ℂ)) • P) := by
    rw [clmOfBoolMat_map_exp, ← hg1_eq]
    simp only [g, TP, one_mul, hreal_smul_clm, smul_smul, map_add, map_smul, map_one]
    congr 2; ring
  exact clmOfBoolMat.injective hclm

/-- **Counterexample to the skew-Hermitian Golden–Thompson step** (`main.tex:668-671`, Appendix B):
there exist skew-Hermitian `2 × 2` matrices `A, B` (`A† = -A`, `B† = -B`) such that
`Re(Tr(e^A e^B)) = 0 < 2 = Re(Tr(e^{A + B}))`. -/
theorem skewHermitian_goldenThompson_counterexample :
    ∃ A B : Matrix Bool Bool ℂ,
      Aᴴ = -A ∧ Bᴴ = -B ∧
      (Matrix.trace (NormedSpace.exp A * NormedSpace.exp B)).re <
        (Matrix.trace (NormedSpace.exp (A + B))).re := by
  let A : Matrix Bool Bool ℂ := (Complex.I * (-(Real.pi / 2) : ℝ)) • pauliX
  let B : Matrix Bool Bool ℂ := (Complex.I * ((Real.sqrt 15 * Real.pi / 2 : ℝ) : ℂ)) • pauliY
  refine ⟨A, B, ?_, ?_, ?_⟩
  · dsimp only [A]
    rw [Matrix.conjTranspose_smul, pauliX_isHermitian.eq, star_mul', Complex.star_def,
        Complex.conj_I, Complex.conj_ofReal, ← neg_smul]
    congr 1; ring
  · dsimp only [B]
    rw [Matrix.conjTranspose_smul, pauliY_isHermitian.eq, star_mul', Complex.star_def,
        Complex.conj_I, Complex.conj_ofReal, ← neg_smul]
    congr 1; ring
  · have hA_exp : NormedSpace.exp A = (-Complex.I) • pauliX := by
      have h := exp_I_mul_involutive pauliX_mul_self (-(Real.pi / 2))
      rw [Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two] at h
      simpa [A] using h
    have hB_exp : NormedSpace.exp B =
        ((Real.cos (Real.sqrt 15 * Real.pi / 2) : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) +
        (Complex.I * (Real.sin (Real.sqrt 15 * Real.pi / 2) : ℂ)) • pauliY :=
      exp_I_mul_involutive pauliY_mul_self (Real.sqrt 15 * Real.pi / 2)
    have htr_prod : Matrix.trace (NormedSpace.exp A * NormedSpace.exp B) = 0 := by
      rw [hA_exp, hB_exp, Matrix.mul_add, Matrix.trace_add]
      have h1 : Matrix.trace (((-Complex.I) • pauliX) *
          (((Real.cos (Real.sqrt 15 * Real.pi / 2) : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ))) = 0 := by
        rw [Matrix.smul_mul, Matrix.mul_smul, mul_one, Matrix.trace_smul, Matrix.trace_smul]
        have htrX : Matrix.trace pauliX = 0 := by simp [Matrix.trace, Matrix.diag_apply]
        rw [htrX]; simp
      have h2 : Matrix.trace (((-Complex.I) • pauliX) *
          ((Complex.I * (Real.sin (Real.sqrt 15 * Real.pi / 2) : ℂ)) • pauliY)) = 0 := by
        rw [Matrix.smul_mul, Matrix.mul_smul, pauliX_mul_pauliY, Matrix.trace_smul,
            Matrix.trace_smul, Matrix.trace_smul]
        have htrZ : Matrix.trace pauliZ = 0 := by simp [Matrix.trace, Matrix.diag_apply]
        rw [htrZ]; simp
      rw [h1, h2, add_zero]
    let P : Matrix Bool Bool ℂ :=
      ((-(1 / 4 : ℝ) : ℝ) : ℂ) • pauliX + ((Real.sqrt 15 / 4 : ℝ) : ℂ) • pauliY
    have hP2 : P * P = 1 := by
      have h15 : Real.sqrt 15 * Real.sqrt 15 = 15 := Real.mul_self_sqrt (by norm_num)
      have hYX : pauliY * pauliX = -(pauliX * pauliY) := by
        have h := congr_arg Matrix.conjTranspose pauliX_mul_pauliY
        rw [Matrix.conjTranspose_mul, pauliX_isHermitian.eq, pauliY_isHermitian.eq,
            Matrix.conjTranspose_smul, pauliZ_isHermitian.eq, Complex.star_def, Complex.conj_I,
            neg_smul, ← pauliX_mul_pauliY] at h
        exact h
      set a : ℂ := ((-(1 / 4 : ℝ) : ℝ) : ℂ)
      set b : ℂ := ((Real.sqrt 15 / 4 : ℝ) : ℂ)
      have hsum1 : a * a + b * b = 1 := by
        dsimp only [a, b]; norm_cast; nlinarith
      change (a • pauliX + b • pauliY) * (a • pauliX + b • pauliY) = 1
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauliX_mul_self, pauliY_mul_self,
        hYX, smul_neg]
      rw [mul_comm b a]
      calc
        (a * a) • (1 : Matrix Bool Bool ℂ) + (a * b) • (pauliX * pauliY) +
            (-((a * b) • (pauliX * pauliY)) + (b * b) • (1 : Matrix Bool Bool ℂ))
            = (a * a + b * b) • (1 : Matrix Bool Bool ℂ) +
              ((a * b) • (pauliX * pauliY) + -((a * b) • (pauliX * pauliY))) := by
              rw [add_smul]; abel
        _ = 1 := by rw [hsum1, one_smul, add_neg_cancel, add_zero]
    have hAB_eq : A + B = (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) • P := by
      dsimp only [A, B, P]
      rw [smul_add, smul_smul, smul_smul]
      congr 2 <;> push_cast <;> ring
    have hAB_exp : NormedSpace.exp (A + B) = 1 := by
      rw [hAB_eq, exp_I_mul_involutive hP2 (2 * Real.pi), Real.cos_two_pi, Real.sin_two_pi]
      simp
    have htr_sum : Matrix.trace (NormedSpace.exp (A + B)) = 2 := by
      rw [hAB_exp, Matrix.trace_one, Fintype.card_bool]; norm_num
    rw [htr_prod, htr_sum]
    norm_num

/-- **Vanishing of the identity Majorana coefficient** (`main.tex:471`, Section 4):
for every `n`, every `M ∈ U(2^n)`, every phase `α : ℂ`, and every generator `μ`,
`c_∅(α M γ_μ M†) = 2^{-n} Tr(α M γ_μ M†) = 0`. -/
theorem trace_conj_majorana_eq_zero {n : ℕ}
    {M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (α : ℂ) (μ : Fin (2 * n)) :
    majoranaCoeff (α • (M * majorana μ * Mᴴ)) ∅ = 0 := by
  rw [majoranaCoeff_empty, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm,
      ← Matrix.mul_assoc]
  have hM' : Mᴴ * M = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hM; rwa [Matrix.star_eq_conjTranspose] at h
  rw [hM', one_mul, ← majoranaMonomial_singleton μ, trace_majoranaMonomial]
  simp

/-- **Counterexample to linear square-root error propagation near zero** (`main.tex:243`,
Section 2.1): for every `0 < η < 1/4`, `p = 0` and `p̂ = η` satisfy `|p̂ - p| ≤ η` yet
`|√p̂ - √p| > η / 2`. -/
theorem sqrt_additive_error_counterexample {η : ℝ} (hη0 : 0 < η) (hη4 : η < 1 / 4) :
    ∃ p pHat : ℝ, 0 ≤ p ∧ 0 ≤ pHat ∧ |pHat - p| ≤ η ∧ η / 2 < |Real.sqrt pHat - Real.sqrt p| := by
  refine ⟨0, η, le_refl 0, le_of_lt hη0, by rw [sub_zero, abs_of_pos hη0], ?_⟩
  rw [Real.sqrt_zero, sub_zero, abs_of_nonneg (Real.sqrt_nonneg η)]
  have hsq : (η / 2) ^ 2 < Real.sqrt η ^ 2 := by
    rw [Real.sq_sqrt (le_of_lt hη0)]
    nlinarith
  nlinarith [Real.sqrt_nonneg η]

/-- **Block-diagonal vanishing of the Section 2.2 two-minor estimator** (`main.tex:283-307`):
for the block-diagonal rotation `Q = diag(R(π/2), R(π/2)) ∈ SO(4)`, every `2 × 2` minor
involving rows `{2, 3}` and column `0` vanishes identically. -/
theorem blockDiagonal_twoMinor_vanishes :
    ∃ Q : Matrix (Fin 4) (Fin 4) ℝ,
      Q ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ ∧
      ∀ k : Fin 4, Q 2 0 * Q 3 k - Q 3 0 * Q 2 k = 0 := by
  let Q : Matrix (Fin 4) (Fin 4) ℝ :=
    !![0, -1, 0, 0;
       1,  0, 0, 0;
       0,  0, 0, -1;
       0,  0, 1,  0]
  refine ⟨Q, ?_, fun k => by fin_cases k <;> simp [Q]⟩
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_four]
  · rw [Matrix.det_succ_row_zero]
    simp [Q, Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]

/-- **Row-sign product ambiguity in `D̃^{±±}_{lk}`** (`main.tex:291-307`):
taking the orthogonal Walsh–Hadamard matrix `Q ∈ O(4)` and flipping columns `{1, 2, 3}` of rows
`{0, 1}` (the effect of an unknown `t_0 t_1 = -1` inside `D̃_{0,k}`) produces a non-orthogonal
matrix `Qbar ∉ O(4)`. -/
theorem rowSign_product_flip_nonorthogonal :
    ∃ Q Qbar : Matrix (Fin 4) (Fin 4) ℝ,
      Q ∈ Matrix.orthogonalGroup (Fin 4) ℝ ∧
      (∀ i j : Fin 4, |Qbar i j| = |Q i j|) ∧
      (∀ j : Fin 4, Qbar 0 j = (if j = 0 then 1 else -1) * Q 0 j) ∧
      (∀ j : Fin 4, Qbar 1 j = (if j = 0 then 1 else -1) * Q 1 j) ∧
      (∀ j : Fin 4, Qbar 2 j = Q 2 j) ∧
      (∀ j : Fin 4, Qbar 3 j = Q 3 j) ∧
      Qbar ∉ Matrix.orthogonalGroup (Fin 4) ℝ := by
  let Q : Matrix (Fin 4) (Fin 4) ℝ :=
    (1 / 2 : ℝ) • !![1,  1,  1,  1;
                     1, -1,  1, -1;
                     1,  1, -1, -1;
                     1, -1, -1,  1]
  let Qbar : Matrix (Fin 4) (Fin 4) ℝ :=
    fun i j => (if i = 0 ∨ i = 1 then (if j = 0 then 1 else -1) else 1) * Q i j
  refine ⟨Q, Qbar, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  · intro i j
    dsimp only [Qbar]
    rw [abs_mul]
    have h1 : |(if i = 0 ∨ i = 1 then (if j = 0 then (1 : ℝ) else -1) else 1)| = 1 := by
      split_ifs <;> norm_num
    rw [h1, one_mul]
  · intro j; simp [Qbar]
  · intro j; simp [Qbar]
  · intro j; simp [Qbar]
  · intro j; simp [Qbar]
  · intro hmem
    have hmul := (Matrix.mem_orthogonalGroup_iff (n := Fin 4) (R := ℝ)).mp hmem
    have h02 := congr_fun (congr_fun hmul 0) 2
    rw [Matrix.mul_apply, Fin.sum_univ_four] at h02
    simp only [Matrix.transpose_apply, Matrix.one_apply] at h02
    simp only [Qbar, Q] at h02
    norm_num at h02

/-- **Arithmetic witness for the `main.tex:525-526` recurrence substitution**:
substituting `η₂ = η / (4 n)^{k - 2}` into `(4 n)^{k - 2} (n / η₂)²` yields
`4^{3(k-2)} n^{3(k-2)} (n / η)²`, which strictly exceeds `4^{3(k-2)} n^{2(k-2)} (n / η)²`
whenever `k ≥ 3` and `n ≥ 2`. Our formalization achieves the paper's exact claimed `n^{2(k-2)}`
exponent via the sharp `√n` Majorana–Fourier bound
(`two_mul_distPhaseInsens_sq_le_sum_distPlus_sq`). -/
theorem paper_recurrence_exponent_gap {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) {η : ℝ} (hη : 0 < η) :
    (4 * (n : ℝ)) ^ (k - 2) * ((n : ℝ) / (η / (4 * (n : ℝ)) ^ (k - 2))) ^ 2 =
      (4 : ℝ) ^ (3 * (k - 2)) * (n : ℝ) ^ (3 * (k - 2)) * ((n : ℝ) / η) ^ 2 ∧
    (4 : ℝ) ^ (3 * (k - 2)) * (n : ℝ) ^ (2 * (k - 2)) * ((n : ℝ) / η) ^ 2 <
      (4 : ℝ) ^ (3 * (k - 2)) * (n : ℝ) ^ (3 * (k - 2)) * ((n : ℝ) / η) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  constructor
  · have hstep : (n : ℝ) / (η / (4 * (n : ℝ)) ^ (k - 2)) =
        ((n : ℝ) / η) * (4 * (n : ℝ)) ^ (k - 2) := by
      rw [div_div_eq_mul_div, mul_div_right_comm]
    rw [hstep, mul_pow ((n : ℝ) / η), ← pow_mul, mul_left_comm, ← pow_add,
        show (k - 2) + (k - 2) * 2 = 3 * (k - 2) by omega, mul_comm, mul_pow]
  · have hlt : (n : ℝ) ^ (2 * (k - 2)) < (n : ℝ) ^ (3 * (k - 2)) := by
      have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
      exact pow_lt_pow_right₀ hn1 (by omega)
    have hfac : 0 < (4 : ℝ) ^ (3 * (k - 2)) * ((n : ℝ) / η) ^ 2 := by positivity
    nlinarith

end Papers.arxiv_2407_12649
