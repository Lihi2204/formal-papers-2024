module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongshun Yao, Yingjian Liu, Tengxiang Lin,
   Xin Wang, "Sample-Efficient Estimation of Nonlinear Quantum State Functions",
   arXiv:2412.01696, https://arxiv.org/abs/2412.01696. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01696.Defs
public import Papers.arxiv_2412_01696.QSF
public import Papers.arxiv_2412_01696.LowerBounds
public import Papers.arxiv_2412_01696.Entropy
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Quantum state fidelity estimation and refutation of Proposition 2

This module formalizes Section 3.2 (`\label{sec:fidelity}`, `main.tex:703-721`, Fig. S4) of
Yao et al., *Sample-Efficient Estimation of Nonlinear Quantum State Functions* (`arXiv:2412.01696`):

1. **Equation (6) (`\label{eq: fid}`, `main.tex:710`)**: `trace_cyclicPermMatrix_mul_altTensorPower`
   and `trace_altTensorPower_mul_cyclicPermMatrix_conjTranspose`, proving
   $\mathrm{Tr}[(\rho \otimes \sigma)^{\otimes n} P_{2k}] = \mathrm{Tr}[(\rho \sigma)^k]$ for
   all $1 \le k \le n$.
2. **Extended bivariate QSF circuit**: `bivariateQsfReducedAncilla`, `bivariateQsfOutcomePMF`, and
   exact Pauli-$X$ expectation value `bivariateQsf_pauliX_expectation_re` for arbitrary
   state-preparation unitaries $V \in U(n)$ and angles $\theta$.
3. **Spectral fidelity identities & explicit polynomial approximation**:
   - `rootFidelity_eq_re_trace_sqrt` and `rootFidelity_eq_sum_sqrt_eigenvalues` linking
     `Cslib.Quantum.rootFidelity ρ σ` to the eigenvalues of `fidelityGramMatrix ρ σ =
     √ρ · σ · √ρ`;
   - `trace_pow_mul_eq_trace_pow_fidelityGramMatrix`: $\mathrm{Tr}((\rho\sigma)^k) =
     \mathrm{Tr}((\sqrt{\rho}\sigma\sqrt{\rho})^k)$ for all $k \ge 1$;
   - `scalar_sqrt_poly_approx` & `abs_fidelityPoly_sub_rootFidelity_le`: explicit degree-$N$
     polynomial $p_N(x) = x \sum_{k=0}^{N-1} c_k (1 - x)^k = \sum_{j=1}^N \alpha_j x^j$
     ($p_N(0) = 0$) satisfying $|p_N(\rho, \sigma) - \sqrt{F(\rho, \sigma)}| \le \varepsilon / 4$
     for $N \ge \ln(4/(\varepsilon\kappa))/\ln(1/(1-\kappa))$;
   - `fidelity_qsf_estimate_explicit_gamma`: valid explicit-$\gamma_N^2$ QSF fidelity estimation
     guarantee with $[0, 1]$-clamped squaring.
4. **Refutation of Proposition 2 (`main.tex:715-717`)**:
   - `fidelity_qsf_universal_copy_lower_bound` and `refute_proposition_fidelity_sample_complexity`:
     comparing two explicit pairs of diagonal states on `Fin (2 * r + 1)` with exact minimal
     nonzero eigenvalue $\kappa = 1/(4 r^2)$, identical overlap $\mathrm{Tr}(\rho_1\sigma_1) =
     \mathrm{Tr}(\rho_2\sigma_2) = 1/(2r)$, higher power traces $\le \kappa$, and fidelity gap
     $> 7/8$, we prove that **any** bivariate QSF circuit (any degree $n \ge 1$, any unitary
     $V \in U(n)$, any angles $\theta$) and **any** classical estimator requires
     $M \ge \frac{3}{13\kappa^2}$ measurement rounds (and hence $\ge \frac{3}{13\kappa^2}$ copies
     even under state recycling), unconditionally refuting the claimed
     $\tilde{\mathcal{O}}(1/(\varepsilon^2\kappa))$ sample complexity for every constant $C > 0$
     and every polylogarithmic power $p \in \mathbb{N}$.
-/

public section

namespace Papers.arxiv_2412_01696

open Matrix
open scoped ComplexOrder MatrixOrder Kronecker

section BivariateCircuitAndEq6

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem orderedProd_alt (n : ℕ) (ρ σ : Matrix ι ι ℂ) (k : ℕ) (hkn : k ≤ n) :
    orderedProd (2 * k) (by omega)
      (fun i : Fin (2 * n) ↦ if i.1 % 2 = 0 then ρ else σ) = (ρ * σ) ^ k := by
  induction k with
  | zero =>
    simp [orderedProd_zero]
  | succ m ih =>
    change orderedProd (2 * m + 1 + 1) (by omega)
        (fun i : Fin (2 * n) ↦ if i.1 % 2 = 0 then ρ else σ) = (ρ * σ) ^ (m + 1)
    rw [orderedProd_succ, orderedProd_succ, ih (by omega)]
    have hodd : (2 * m + 1) % 2 ≠ 0 := by omega
    have heven : (2 * m) % 2 = 0 := by omega
    simp only [hodd, heven, ↓reduceIte, Matrix.mul_assoc, pow_succ]

private theorem trace_pow_mul_comm (ρ σ : Matrix ι ι ℂ) (k : ℕ) :
    ((σ * ρ) ^ k).trace = ((ρ * σ) ^ k).trace := by
  cases k with
  | zero => rfl
  | succ m =>
    have hshift : ∀ r : ℕ, (σ * ρ) ^ (r + 1) = σ * (ρ * σ) ^ r * ρ := by
      intro r
      induction r with
      | zero => simp
      | succ s ih =>
        rw [pow_succ, ih, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc ρ σ ρ,
          ← Matrix.mul_assoc ((ρ * σ) ^ s), ← pow_succ, Matrix.mul_assoc]
    rw [hshift m, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← pow_succ']

/-- **Equation (6) (`\label{eq: fid}`, `main.tex:710`)**:
$\mathrm{Tr}[P_{2k} (\rho \otimes \sigma)^{\otimes n}] = \mathrm{Tr}[(\rho \sigma)^k]$ for all
$1 \le k \le n$. -/
theorem trace_cyclicPermMatrix_mul_altTensorPower {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {ρ σ : Matrix ι ι ℂ} (hρ : ρ.trace = 1) (hσ : σ.trace = 1) :
    (cyclicPermMatrix (2 * n) (2 * k) ι * altTensorPower n ρ σ).trace = ((ρ * σ) ^ k).trace := by
  rw [altTensorPower_eq_tensorProd,
    trace_cyclicPermMatrix_mul_tensorProd (by omega) (by omega) _
      (fun i _ ↦ by split_ifs <;> assumption)]
  rw [orderedProd_alt n ρ σ k hkn]

/-- Adjoint form of Equation (6):
$\mathrm{Tr}[(\rho \otimes \sigma)^{\otimes n} P_{2k}^\dagger] = \mathrm{Tr}[(\rho \sigma)^k]$
for all $1 \le k \le n$. -/
theorem trace_altTensorPower_mul_cyclicPermMatrix_conjTranspose {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) {ρ σ : Matrix ι ι ℂ} (hρ : ρ.trace = 1) (hσ : σ.trace = 1) :
    (altTensorPower n ρ σ * (cyclicPermMatrix (2 * n) (2 * k) ι)ᴴ).trace =
      ((ρ * σ) ^ k).trace := by
  rw [altTensorPower_eq_tensorProd,
    trace_tensorProd_mul_cyclicPermMatrix_conjTranspose (by omega) (by omega) _
      (fun i _ ↦ by split_ifs <;> assumption)]
  have hfun : (fun i : Fin (2 * n) ↦ (if i.1 % 2 = 0 then ρ else σ)ᵀ) =
      (fun i : Fin (2 * n) ↦ if i.1 % 2 = 0 then ρᵀ else σᵀ) := by
    ext i a b; split_ifs <;> rfl
  rw [hfun, orderedProd_alt n ρᵀ σᵀ k hkn, ← Matrix.transpose_mul, ← Matrix.transpose_pow,
    Matrix.trace_transpose, trace_pow_mul_comm]

/-- Reduced ancilla density matrix on qubit $A'$ for the extended bivariate QSF circuit acting on
`altTensorPower n ρ σ` with controlled permutations $P_{2(j+1)}$ (`main.tex:708-712`, Fig. S4). -/
noncomputable def bivariateQsfReducedAncilla {n : ℕ} (hn : 0 < n)
    (V : Matrix (Fin n) (Fin n) ℂ) (θ : Fin n → ℝ) (ρ σ : Matrix ι ι ℂ) : Matrix Bool Bool ℂ :=
  Cslib.Quantum.partialTraceRight
    (Cslib.Quantum.partialTraceLeft
      (generalQsfOutput hn V
        (fun j ↦ qsfBranchUnitary (2 * n) (2 * (j.1 + 1)) (θ j) ι)
        (ket0Proj ⊗ₖ altTensorPower n ρ σ)))

theorem isDensityMatrix_bivariateQsfReducedAncilla {n : ℕ} (hn : 0 < n)
    {V : Matrix (Fin n) (Fin n) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ) (θ : Fin n → ℝ)
    {ρ σ : Matrix ι ι ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ)
    (hσ : Cslib.Quantum.IsDensityMatrix σ) :
    Cslib.Quantum.IsDensityMatrix (bivariateQsfReducedAncilla hn V θ ρ σ) := by
  have hinit : Cslib.Quantum.IsDensityMatrix (ket0Proj ⊗ₖ altTensorPower n ρ σ) :=
    { posSemidef := isDensityMatrix_ket0Proj.posSemidef.kronecker
        (isDensityMatrix_altTensorPower n hρ hσ).posSemidef
      trace_eq_one := by
        rw [Matrix.trace_kronecker, isDensityMatrix_ket0Proj.trace_eq_one,
          (isDensityMatrix_altTensorPower n hρ hσ).trace_eq_one, mul_one] }
  have hfull := isDensityMatrix_generalQsfOutput hn hV
    (fun j ↦ qsfBranchUnitary_mem_unitaryGroup (2 * n) (2 * (j.1 + 1)) (θ j)) hinit
  exact hfull.partialTraceLeft.partialTraceRight

/-- Pauli-$X$ outcome PMF of one run of the extended bivariate QSF circuit on `(ρ, σ)`. -/
noncomputable def bivariateQsfOutcomePMF {n : ℕ} (hn : 0 < n)
    {V : Matrix (Fin n) (Fin n) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ) (θ : Fin n → ℝ)
    {ρ σ : Matrix ι ι ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ)
    (hσ : Cslib.Quantum.IsDensityMatrix σ) : PMF Bool :=
  pauliXPOVM.measureDensity (bivariateQsfReducedAncilla hn V θ ρ σ)
    (isDensityMatrix_bivariateQsfReducedAncilla hn hV θ hρ hσ)

theorem bivariateQsfOutcomePMF_eq_measureDensity {n : ℕ} (hn : 0 < n)
    {V : Matrix (Fin n) (Fin n) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ) (θ : Fin n → ℝ)
    {ρ σ : Matrix ι ι ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ)
    (hσ : Cslib.Quantum.IsDensityMatrix σ) :
    bivariateQsfOutcomePMF hn hV θ hρ hσ =
      pauliXPOVM.measureDensity (bivariateQsfReducedAncilla hn V θ ρ σ)
        (isDensityMatrix_bivariateQsfReducedAncilla hn hV θ hρ hσ) := by
  rfl

/-- Exact Pauli-$X$ expectation value of the extended bivariate QSF circuit for any unitary
`V` and rotation angles `θ` (`main.tex:708-712`). -/
theorem bivariateQsf_pauliX_expectation_re {n : ℕ} (hn : 0 < n)
    (V : Matrix (Fin n) (Fin n) ℂ) (θ : Fin n → ℝ)
    {ρ σ : Matrix ι ι ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ)
    (hσ : Cslib.Quantum.IsDensityMatrix σ) :
    (Cslib.Quantum.pauliX * bivariateQsfReducedAncilla hn V θ ρ σ).trace.re =
      ∑ j : Fin n, prepWeight hn V j * Real.sin (θ j) * ((ρ * σ) ^ (j.1 + 1)).trace.re := by
  have htr : ∀ τ : Matrix (Bool × (Fin (2 * n) → ι)) (Bool × (Fin (2 * n) → ι)) ℂ,
      (Cslib.Quantum.pauliX * Cslib.Quantum.partialTraceRight τ).trace =
        ((Cslib.Quantum.pauliX ⊗ₖ
          (1 : Matrix (Fin (2 * n) → ι) (Fin (2 * n) → ι) ℂ)) * τ).trace := by
    intro τ
    rw [Matrix.trace, Matrix.trace, Fintype.sum_prod_type]
    simp only [Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      Cslib.Quantum.partialTraceRight_apply, Matrix.kroneckerMap_apply, Cslib.Quantum.pauliX_apply,
      Matrix.one_apply, Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte, zero_mul, one_mul, Finset.sum_const_zero, zero_add, add_zero, ite_mul,
      Finset.sum_ite_eq, Finset.mem_univ]
  have hcomplex : (Cslib.Quantum.pauliX * bivariateQsfReducedAncilla hn V θ ρ σ).trace =
      ∑ j : Fin n,
        ((prepWeight hn V j * Real.sin (θ j) : ℝ) : ℂ) * ((ρ * σ) ^ (j.1 + 1)).trace := by
    unfold bivariateQsfReducedAncilla
    rw [partialTraceLeft_generalQsfOutput, Cslib.Quantum.partialTraceRight_sum, Matrix.mul_sum,
      Matrix.trace_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Cslib.Quantum.partialTraceRight_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      htr, trace_pauliX_kronecker_branch]
    simp only [Matrix.one_mul]
    rw [trace_cyclicPermMatrix_mul_altTensorPower (Nat.succ_pos j.1) j.2 hρ.trace_eq_one
        hσ.trace_eq_one,
      trace_altTensorPower_mul_cyclicPermMatrix_conjTranspose (Nat.succ_pos j.1) j.2
        hρ.trace_eq_one hσ.trace_eq_one]
    have hw_im : (V j ⟨0, hn⟩ * star (V j ⟨0, hn⟩)).im = 0 := by
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_im]
    have hw_eq : V j ⟨0, hn⟩ * star (V j ⟨0, hn⟩) = ((prepWeight hn V j : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [prepWeight_eq, Complex.ofReal_re]
      · rw [Complex.ofReal_im, hw_im]
    rw [hw_eq]
    push_cast
    ring
  rw [hcomplex, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Specialized Pauli-$X$ expectation for Algorithm 1 on `altTensorPower n ρ σ`:
$\langle X_{A'} \rangle = \frac{1}{\gamma} \sum_{j=1}^n \alpha_j \mathrm{Tr}((\rho\sigma)^j)$. -/
theorem bivariateQsfStd_pauliX_expectation_re {n : ℕ} (hn : 0 < n) {α : Fin n → ℝ}
    (hγ : 0 < coeffL1Norm α) {ρ σ : Matrix ι ι ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (hσ : Cslib.Quantum.IsDensityMatrix σ) :
    (Cslib.Quantum.pauliX *
      bivariateQsfReducedAncilla hn (qsfStatePrepUnitary hn α)
        (fun j ↦ qsfAngle (α j)) ρ σ).trace.re =
      polyBivariateFn 0 α ρ σ / coeffL1Norm α := by
  rw [bivariateQsf_pauliX_expectation_re hn _ _ hρ hσ, polyBivariateFn_eq_sum, zero_add,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hw : prepWeight hn (qsfStatePrepUnitary hn α) j = |α j| / coeffL1Norm α := by
    rw [prepWeight_eq, qsfStatePrepUnitary_col_zero hn hγ j, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (abs_nonneg _) hγ.le),
      Complex.ofReal_re]
  rw [hw, div_mul_eq_mul_div, abs_mul_sin_qsfAngle, div_mul_eq_mul_div]

end BivariateCircuitAndEq6

section SpectralFidelityAndPolyApprox

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Positive semidefinite Gram operator $M(\rho, \sigma) = \sqrt{\rho}\,\sigma\,\sqrt{\rho}$
whose eigenvalues coincide with those of $\rho \sigma$ (`main.tex:706-708`). -/
noncomputable def fidelityGramMatrix (ρ σ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  CFC.sqrt ρ * σ * CFC.sqrt ρ

theorem fidelityGramMatrix_eq (ρ σ : Matrix ι ι ℂ) :
    fidelityGramMatrix ρ σ = CFC.sqrt ρ * σ * CFC.sqrt ρ := by
  rfl

theorem posSemidef_fidelityGramMatrix (ρ : Matrix ι ι ℂ) {σ : Matrix ι ι ℂ}
    (hσ : σ.PosSemidef) :
    (fidelityGramMatrix ρ σ).PosSemidef := by
  have hS : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
  rw [fidelityGramMatrix_eq]
  simpa only [hS] using hσ.mul_mul_conjTranspose_same (CFC.sqrt ρ)

/-- Equation (6) preamble (`main.tex:706`): Uhlmann root fidelity equals
$\mathrm{Tr}(\sqrt{\sqrt{\rho}\sigma\sqrt{\rho}})$. -/
theorem rootFidelity_eq_re_trace_sqrt (ρ : Matrix ι ι ℂ) {σ : Matrix ι ι ℂ}
    (hσ : σ.PosSemidef) :
    Cslib.Quantum.rootFidelity ρ σ = (CFC.sqrt (fidelityGramMatrix ρ σ)).trace.re := by
  have hSρ : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
  have hSσ : (CFC.sqrt σ)ᴴ = CFC.sqrt σ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian.eq
  have hσ_sq : CFC.sqrt σ * CFC.sqrt σ = σ := CFC.sqrt_mul_sqrt_self σ hσ.nonneg
  change (CFC.sqrt ρ * CFC.sqrt σ).traceNorm = _
  rw [← Matrix.traceNorm_conjTranspose]
  unfold Matrix.traceNorm
  rw [conjTranspose_conjTranspose, conjTranspose_mul, hSρ, hSσ, Matrix.mul_assoc,
    ← Matrix.mul_assoc (CFC.sqrt σ) (CFC.sqrt σ), hσ_sq, ← Matrix.mul_assoc, fidelityGramMatrix_eq]

private theorem cfc_sqrt_eq_cfc {M : Matrix ι ι ℂ} (hM : M.PosSemidef) :
    CFC.sqrt M = cfc Real.sqrt M := by
  have hH := hM.isHermitian
  have hR_eq : cfc Real.sqrt M =
      Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary
        (Matrix.diagonal fun i ↦ (Real.sqrt (hH.eigenvalues i) : ℂ)) := by
    rw [hH.cfc_eq]
    rfl
  have hR_psd : (cfc Real.sqrt M).PosSemidef := by
    rw [hR_eq, Unitary.conjStarAlgAut_apply]
    have hdiag : (Matrix.diagonal fun i ↦ (Real.sqrt (hH.eigenvalues i) : ℂ)).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr fun i ↦
        Complex.nonneg_iff.mpr ⟨by simp [Real.sqrt_nonneg], by simp⟩
    simpa [Matrix.star_eq_conjTranspose] using
      hdiag.mul_mul_conjTranspose_same (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hR_sq : cfc Real.sqrt M * cfc Real.sqrt M = M := by
    rw [hR_eq, ← map_mul, Matrix.diagonal_mul_diagonal]
    have hdiag : (Matrix.diagonal fun i ↦
        (Real.sqrt (hH.eigenvalues i) : ℂ) * (Real.sqrt (hH.eigenvalues i) : ℂ)) =
        Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
      congr 1
      ext i
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hM.eigenvalues_nonneg i)]
      rfl
    rw [hdiag, ← hH.spectral_theorem]
  exact CFC.sqrt_unique hR_sq hR_psd.nonneg

/-- Spectral formula for root fidelity: $\sqrt{F(\rho, \sigma)} = \sum_i \sqrt{\lambda_i}$ where
$\{\lambda_i\}$ are the eigenvalues of $\sqrt{\rho}\sigma\sqrt{\rho}$. -/
theorem rootFidelity_eq_sum_sqrt_eigenvalues (ρ : Matrix ι ι ℂ) {σ : Matrix ι ι ℂ}
    (hσ : σ.PosSemidef) :
    Cslib.Quantum.rootFidelity ρ σ =
      ∑ i : ι, Real.sqrt ((posSemidef_fidelityGramMatrix ρ hσ).isHermitian.eigenvalues i) := by
  rw [rootFidelity_eq_re_trace_sqrt ρ hσ, cfc_sqrt_eq_cfc (posSemidef_fidelityGramMatrix ρ hσ),
    (posSemidef_fidelityGramMatrix ρ hσ).isHermitian.trace_cfc Real.sqrt, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re]

/-- Power-trace equivalence between $\rho \sigma$ and $\sqrt{\rho}\sigma\sqrt{\rho}$ for all
$k \ge 1$ (`main.tex:708`). -/
theorem trace_pow_mul_eq_trace_pow_fidelityGramMatrix {ρ σ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) {k : ℕ} (hk : 1 ≤ k) :
    ((ρ * σ) ^ k).trace = ((fidelityGramMatrix ρ σ) ^ k).trace := by
  set S := CFC.sqrt ρ
  have hS_sq : S * S = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
  have hpow : ∀ m : ℕ, (S * σ * S) ^ (m + 1) = S * σ * (ρ * σ) ^ m * S := by
    intro m
    induction m with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, ih]
      calc
        S * σ * (ρ * σ) ^ r * S * (S * σ * S)
          = S * σ * (ρ * σ) ^ r * (S * S) * σ * S := by simp only [Matrix.mul_assoc]
        _ = S * σ * ((ρ * σ) ^ r * (ρ * σ)) * S := by rw [hS_sq]; simp only [Matrix.mul_assoc]
        _ = S * σ * (ρ * σ) ^ (r + 1) * S := by rw [← pow_succ]
  cases k with
  | zero => omega
  | succ m =>
    rw [fidelityGramMatrix_eq, hpow m, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hS_sq, ← pow_succ']

/-- For density matrices $\rho, \sigma$, the trace (and every eigenvalue) of
$\sqrt{\rho}\sigma\sqrt{\rho}$ is at most $1$. -/
theorem fidelityGramMatrix_trace_le_one {ρ σ : Matrix ι ι ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (hσ : Cslib.Quantum.IsDensityMatrix σ) :
    (fidelityGramMatrix ρ σ).trace.re ≤ 1 := by
  have h1sub : (1 - σ).PosSemidef := by
    have hH := hσ.posSemidef.isHermitian
    have hsum : ∑ i : ι, hH.eigenvalues i = 1 := by
      have htr := hH.trace_eq_sum_eigenvalues
      rw [hσ.trace_eq_one] at htr
      have hre := congrArg Complex.re htr
      simpa [Complex.re_sum] using hre.symm
    have heig_le1 : ∀ i : ι, hH.eigenvalues i ≤ 1 := fun i ↦ by
      calc
        hH.eigenvalues i ≤ ∑ j : ι, hH.eigenvalues j :=
          Finset.single_le_sum (fun j _ ↦ hσ.posSemidef.eigenvalues_nonneg j) (Finset.mem_univ i)
        _ = 1 := hsum
    have hdiag : (Matrix.diagonal fun i ↦ ((1 - hH.eigenvalues i : ℝ) : ℂ)).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr fun i ↦
        Complex.nonneg_iff.mpr ⟨by simp; linarith [heig_le1 i], by simp⟩
    have hconj : 1 - σ = Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary
        (Matrix.diagonal fun i ↦ ((1 - hH.eigenvalues i : ℝ) : ℂ)) := by
      have hsub : (Matrix.diagonal fun i ↦ ((1 - hH.eigenvalues i : ℝ) : ℂ)) =
          1 - Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [hsub, map_sub, map_one, ← hH.spectral_theorem]
    rw [hconj, Unitary.conjStarAlgAut_apply]
    simpa [Matrix.star_eq_conjTranspose] using
      hdiag.mul_mul_conjTranspose_same (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hS : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
  have hdiff_psd : (ρ - fidelityGramMatrix ρ σ).PosSemidef := by
    have heq : ρ - fidelityGramMatrix ρ σ = CFC.sqrt ρ * (1 - σ) * (CFC.sqrt ρ)ᴴ := by
      rw [hS, fidelityGramMatrix_eq, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
        CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg]
    rw [heq]
    exact h1sub.mul_mul_conjTranspose_same (CFC.sqrt ρ)
  have htr_nonneg : 0 ≤ (ρ - fidelityGramMatrix ρ σ).trace.re :=
    (Complex.nonneg_iff.mp hdiff_psd.trace_nonneg).1
  rw [Matrix.trace_sub, hρ.trace_eq_one, Complex.sub_re, Complex.one_re] at htr_nonneg
  linarith

/-- Root fidelity of two density matrices lies in $[0, 1]$. -/
theorem rootFidelity_mem_Icc {ρ σ : Matrix ι ι ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (hσ : Cslib.Quantum.IsDensityMatrix σ) :
    0 ≤ Cslib.Quantum.rootFidelity ρ σ ∧ Cslib.Quantum.rootFidelity ρ σ ≤ 1 := by
  constructor
  · rw [rootFidelity_eq_sum_sqrt_eigenvalues ρ hσ.posSemidef]
    exact Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  · obtain ⟨U, hU, hmax, _⟩ := Matrix.traceNorm_eq_max_re_trace (CFC.sqrt ρ * CFC.sqrt σ)
    have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
    have hSρ : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
    have hSσ : (CFC.sqrt σ)ᴴ = CFC.sqrt σ :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian.eq
    let A := CFC.sqrt ρ * U - CFC.sqrt σ
    have hA_tr : 0 ≤ (Aᴴ * A).trace.re :=
      (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self A).trace_nonneg).1
    have hU_mul : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
    have hexp : Aᴴ * A =
        Uᴴ * ρ * U + σ - Uᴴ * (CFC.sqrt ρ * CFC.sqrt σ) - (CFC.sqrt σ * CFC.sqrt ρ) * U := by
      simp only [A, conjTranspose_sub, conjTranspose_mul, hSρ, hSσ, sub_mul, mul_sub]
      have h1 : Uᴴ * CFC.sqrt ρ * (CFC.sqrt ρ * U) = Uᴴ * ρ * U := by
        rw [Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc (CFC.sqrt ρ) (CFC.sqrt ρ),
          CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg, ← Matrix.mul_assoc]
      have h2 : CFC.sqrt σ * CFC.sqrt σ = σ := CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg
      rw [h1, h2]
      simp only [Matrix.mul_assoc]
      abel
    have htr_UρU : (Uᴴ * ρ * U).trace = 1 := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_mul, Matrix.one_mul, hρ.trace_eq_one]
    have htr_cross : ((CFC.sqrt σ * CFC.sqrt ρ) * U).trace.re =
        (Uᴴ * (CFC.sqrt ρ * CFC.sqrt σ)).trace.re := by
      have hct : ((Uᴴ * (CFC.sqrt ρ * CFC.sqrt σ))ᴴ).trace.re =
          (Uᴴ * (CFC.sqrt ρ * CFC.sqrt σ)).trace.re := by
        rw [Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
      rw [← hct, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hSρ, hSσ]
    rw [hexp, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add, htr_UρU, hσ.trace_eq_one,
      Complex.sub_re, Complex.sub_re, Complex.add_re, Complex.one_re, htr_cross, hmax] at hA_tr
    change (CFC.sqrt ρ * CFC.sqrt σ).traceNorm ≤ 1
    linarith

/-- Recursive Taylor coefficients $c_k = \frac{\binom{2k}{k}}{4^k}$ of $(1 - u)^{-1/2}$:
$c_0 = 1$ and $c_{k+1} = \frac{2k + 1}{2k + 2} c_k$. -/
noncomputable def sqrtTaylorWeight : ℕ → ℝ
  | 0 => 1
  | k + 1 => sqrtTaylorWeight k * (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)

theorem sqrtTaylorWeight_zero : sqrtTaylorWeight 0 = 1 := by rfl

theorem sqrtTaylorWeight_succ (k : ℕ) :
    sqrtTaylorWeight (k + 1) = sqrtTaylorWeight k * (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) := by
  rfl

theorem sqrtTaylorWeight_pos (k : ℕ) : 0 < sqrtTaylorWeight k := by
  induction k with
  | zero => norm_num [sqrtTaylorWeight_zero]
  | succ m ih =>
    rw [sqrtTaylorWeight_succ]
    positivity

theorem sqrtTaylorWeight_le_one (k : ℕ) : sqrtTaylorWeight k ≤ 1 := by
  induction k with
  | zero => norm_num [sqrtTaylorWeight_zero]
  | succ m ih =>
    rw [sqrtTaylorWeight_succ]
    have hfrac : (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hpos := sqrtTaylorWeight_pos m
    calc
      sqrtTaylorWeight m * (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)
        = sqrtTaylorWeight m * ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) := by ring
      _ ≤ 1 * 1 := mul_le_mul ih hfrac (by positivity) zero_le_one
      _ = 1 := one_mul 1

private theorem hasDerivAt_sqrt_one_sub {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 - s)) (-1 / (2 * Real.sqrt (1 - t))) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) - s) (-1 : ℝ) t := by
    have h0 := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
    simpa [Pi.sub_def] using h0
  have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (1 - t))) (1 - t) :=
    Real.hasDerivAt_sqrt (by linarith)
  have hcomp : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 - s))
      ((1 / (2 * Real.sqrt (1 - t))) * (-1)) t :=
    hsq.comp t h1
  exact hcomp.congr_deriv (by ring)

private theorem hasDerivAt_sqrt_mul_sum (N : ℕ) (hN : 1 ≤ N) {t : ℝ} (ht : t < 1) :
    HasDerivAt
      (fun s : ℝ ↦ Real.sqrt (1 - s) * ∑ k ∈ Finset.range N, sqrtTaylorWeight k * s ^ k)
      (-((N : ℝ) * sqrtTaylorWeight N * t ^ (N - 1) / Real.sqrt (1 - t))) t := by
  induction N with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hfn : (fun s : ℝ ↦ Real.sqrt (1 - s) *
          ∑ k ∈ Finset.range 1, sqrtTaylorWeight k * s ^ k) =
          fun s : ℝ ↦ Real.sqrt (1 - s) := by
        ext s; simp [sqrtTaylorWeight_zero]
      rw [hfn]
      refine (hasDerivAt_sqrt_one_sub ht).congr_deriv ?_
      simp only [Nat.sub_self, pow_zero, mul_one, sqrtTaylorWeight_succ,
        sqrtTaylorWeight_zero, Nat.cast_zero]
      ring
    · have hfn : (fun s : ℝ ↦ Real.sqrt (1 - s) *
          ∑ k ∈ Finset.range (m + 1), sqrtTaylorWeight k * s ^ k) =
          fun s : ℝ ↦
            Real.sqrt (1 - s) * (∑ k ∈ Finset.range m, sqrtTaylorWeight k * s ^ k) +
            sqrtTaylorWeight m * (Real.sqrt (1 - s) * s ^ m) := by
        ext s
        rw [Finset.sum_range_succ, mul_add]
        ring
      rw [hfn]
      have hd1 := ih hm
      have hd_pow : HasDerivAt (fun s : ℝ ↦ s ^ m) ((m : ℝ) * t ^ (m - 1)) t :=
        hasDerivAt_pow m t
      have hd_term : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 - s) * s ^ m)
          ((-1 / (2 * Real.sqrt (1 - t))) * t ^ m +
            Real.sqrt (1 - t) * ((m : ℝ) * t ^ (m - 1))) t :=
        (hasDerivAt_sqrt_one_sub ht).mul hd_pow
      have hd_add : HasDerivAt
          (fun s : ℝ ↦
            Real.sqrt (1 - s) * (∑ k ∈ Finset.range m, sqrtTaylorWeight k * s ^ k) +
            sqrtTaylorWeight m * (Real.sqrt (1 - s) * s ^ m))
          (-((m : ℝ) * sqrtTaylorWeight m * t ^ (m - 1) / Real.sqrt (1 - t)) +
            sqrtTaylorWeight m * ((-1 / (2 * Real.sqrt (1 - t))) * t ^ m +
              Real.sqrt (1 - t) * ((m : ℝ) * t ^ (m - 1)))) t :=
        hd1.add (hd_term.const_mul (sqrtTaylorWeight m))
      refine hd_add.congr_deriv ?_
      have hsq_pos : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr (by linarith)
      have hsq_sq : Real.sqrt (1 - t) ^ 2 = 1 - t := Real.sq_sqrt (by linarith)
      have htm : t ^ m = t * t ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      rw [Nat.add_sub_cancel, sqrtTaylorWeight_succ, htm]
      have hden : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
      field_simp [hsq_pos.ne', hden]
      rw [hsq_sq]
      push_cast
      ring

/-- **Elementary polynomial approximation bound for $\sqrt{x}$ on $(0, 1]$**: for every $N \ge 1$
and $x \in (0, 1]$,
$0 \le \sqrt{x} - x \sum_{k=0}^{N-1} c_k (1 - x)^k \le (1 - x)^N$. -/
theorem scalar_sqrt_poly_approx {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    0 ≤ Real.sqrt x - x * ∑ k ∈ Finset.range N, sqrtTaylorWeight k * (1 - x) ^ k ∧
    Real.sqrt x - x * ∑ k ∈ Finset.range N, sqrtTaylorWeight k * (1 - x) ^ k ≤ (1 - x) ^ N := by
  set u : ℝ := 1 - x
  have hu0 : 0 ≤ u := sub_nonneg.mpr hx1
  have hu1 : u < 1 := by linarith
  have h1u : 1 - u = x := by ring
  let g : ℝ → ℝ := fun s ↦
    1 - Real.sqrt (1 - s) * ∑ k ∈ Finset.range N, sqrtTaylorWeight k * s ^ k
  have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt g ((N : ℝ) * sqrtTaylorWeight N * s ^ (N - 1) / Real.sqrt (1 - s)) s := by
    intro s hs
    have hs1 : s < 1 := lt_of_le_of_lt hs.2 hu1
    have h := (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_sqrt_mul_sum N hN hs1)
    convert h using 1
    ring
  have hg_cont : ContinuousOn g (Set.Icc 0 u) :=
    fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt
  have hg_diff : DifferentiableOn ℝ g (interior (Set.Icc 0 u)) :=
    fun s hs ↦ (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
  have hg_mono : MonotoneOn g (Set.Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) hg_cont hg_diff fun s hs ↦ ?_
    have hs_mem := interior_subset hs
    rw [(hg_deriv s hs_mem).deriv]
    have hpos_c := sqrtTaylorWeight_pos N
    have hpos_s : 0 ≤ s := hs_mem.1
    have hpos_sq : 0 < Real.sqrt (1 - s) := Real.sqrt_pos.mpr (by linarith [hs_mem.2])
    positivity
  have hg0 : g 0 = 0 := by
    simp only [g, sub_zero, Real.sqrt_one, one_mul]
    rw [Finset.sum_eq_single 0]
    · simp [sqrtTaylorWeight_zero]
    · intro k _ hk0
      simp [zero_pow hk0]
    · intro h0
      exact absurd (Finset.mem_range.mpr hN) h0
  have hgu_nonneg : 0 ≤ g u := by
    rw [← hg0]
    exact hg_mono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  let h : ℝ → ℝ := fun s ↦ s ^ N / Real.sqrt (1 - u) - g s
  have hh_deriv : ∀ s ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt h
        ((N : ℝ) * s ^ (N - 1) / Real.sqrt (1 - u) -
          (N : ℝ) * sqrtTaylorWeight N * s ^ (N - 1) / Real.sqrt (1 - s)) s := by
    intro s hs
    have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ N / Real.sqrt (1 - u))
        ((N : ℝ) * s ^ (N - 1) / Real.sqrt (1 - u)) s :=
      (hasDerivAt_pow N s).div_const (Real.sqrt (1 - u))
    exact hd1.sub (hg_deriv s hs)
  have hh_cont : ContinuousOn h (Set.Icc 0 u) :=
    fun s hs ↦ (hh_deriv s hs).continuousAt.continuousWithinAt
  have hh_diff : DifferentiableOn ℝ h (interior (Set.Icc 0 u)) :=
    fun s hs ↦ (hh_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
  have hh_mono : MonotoneOn h (Set.Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) hh_cont hh_diff fun s hs ↦ ?_
    have hs_mem := interior_subset hs
    rw [(hh_deriv s hs_mem).deriv, sub_nonneg]
    have hsq_le : Real.sqrt (1 - u) ≤ Real.sqrt (1 - s) :=
      Real.sqrt_le_sqrt (by linarith [hs_mem.2])
    have hsq_u_pos : 0 < Real.sqrt (1 - u) := Real.sqrt_pos.mpr (by linarith)
    have hc_le1 : sqrtTaylorWeight N ≤ 1 := sqrtTaylorWeight_le_one N
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hs0 : 0 ≤ s ^ (N - 1) := pow_nonneg hs_mem.1 (N - 1)
    have hnum_nonneg : 0 ≤ (N : ℝ) * s ^ (N - 1) := mul_nonneg hN0 hs0
    have hnum_le : (N : ℝ) * sqrtTaylorWeight N * s ^ (N - 1) ≤ (N : ℝ) * s ^ (N - 1) := by
      have h1 : (N : ℝ) * sqrtTaylorWeight N ≤ (N : ℝ) := by nlinarith
      exact mul_le_mul_of_nonneg_right h1 hs0
    exact div_le_div₀ hnum_nonneg hnum_le hsq_u_pos hsq_le
  have hh0 : h 0 = 0 := by
    simp [h, hg0, zero_pow (Nat.ne_of_gt hN)]
  have hhu_nonneg : 0 ≤ h u := by
    rw [← hh0]
    exact hh_mono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  have hgu_le : g u ≤ u ^ N / Real.sqrt (1 - u) := sub_nonneg.mp hhu_nonneg
  have hsq_x_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hident : Real.sqrt x - x * ∑ k ∈ Finset.range N, sqrtTaylorWeight k * u ^ k =
      Real.sqrt x * g u := by
    simp only [g, h1u]
    rw [mul_sub, mul_one, ← mul_assoc, Real.mul_self_sqrt hx0.le]
  rw [hident]
  constructor
  · exact mul_nonneg hsq_x_pos.le hgu_nonneg
  · calc
      Real.sqrt x * g u ≤ Real.sqrt x * (u ^ N / Real.sqrt (1 - u)) :=
        mul_le_mul_of_nonneg_left hgu_le hsq_x_pos.le
      _ = u ^ N := by
        rw [h1u]
        field_simp [hsq_x_pos.ne']

/-- Explicit polynomial coefficients $\alpha_j = \sum_{k=0}^{N-1} (-1)^j \binom{k}{j} c_k$ for the
degree-$N$ fidelity approximation $p_N(\rho, \sigma) = \sum_{j=0}^{N-1} \alpha_j
\mathrm{Tr}((\rho\sigma)^{j+1})$. -/
noncomputable def fidelityPolyCoeff (N : ℕ) (j : Fin N) : ℝ :=
  ∑ k ∈ Finset.range N, (-1 : ℝ) ^ j.1 * (Nat.choose k j.1 : ℝ) * sqrtTaylorWeight k

theorem fidelityPolyCoeff_eq_sum (N : ℕ) (j : Fin N) :
    fidelityPolyCoeff N j =
      ∑ k ∈ Finset.range N, (-1 : ℝ) ^ j.1 * (Nat.choose k j.1 : ℝ) * sqrtTaylorWeight k := by
  rfl

theorem coeffL1Norm_fidelityPolyCoeff_pos {N : ℕ} (hN : 1 ≤ N) :
    0 < coeffL1Norm (fidelityPolyCoeff N) := by
  rw [coeffL1Norm_eq_sum]
  have hle : |fidelityPolyCoeff N ⟨0, hN⟩| ≤ ∑ j : Fin N, |fidelityPolyCoeff N j| :=
    Finset.single_le_sum (f := fun j : Fin N ↦ |fidelityPolyCoeff N j|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (⟨0, hN⟩ : Fin N))
  have h0 : 1 ≤ fidelityPolyCoeff N ⟨0, hN⟩ := by
    rw [fidelityPolyCoeff_eq_sum]
    have hmem : 0 ∈ Finset.range N := Finset.mem_range.mpr hN
    have h1 := Finset.single_le_sum
      (f := fun k : ℕ ↦ (-1 : ℝ) ^ (0 : ℕ) * (Nat.choose k 0 : ℝ) * sqrtTaylorWeight k)
      (fun k _ ↦ by simp [(sqrtTaylorWeight_pos k).le]) hmem
    simpa [sqrtTaylorWeight_zero] using h1
  have habs0 : 1 ≤ |fidelityPolyCoeff N ⟨0, hN⟩| := by
    rw [abs_of_nonneg (by linarith)]; exact h0
  linarith

/-- Spectral evaluation of `polyBivariateFn 0 (fidelityPolyCoeff N) ρ σ` on the eigenvalues
$\{\lambda_i\}$ of $\sqrt{\rho}\sigma\sqrt{\rho}$. -/
theorem polyBivariateFn_fidelityPolyCoeff_eq_sum_eigenvalues (N : ℕ)
    {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    polyBivariateFn 0 (fidelityPolyCoeff N) ρ σ =
      ∑ i : ι, (posSemidef_fidelityGramMatrix ρ hσ).isHermitian.eigenvalues i *
        ∑ k ∈ Finset.range N,
          sqrtTaylorWeight k *
            (1 - (posSemidef_fidelityGramMatrix ρ hσ).isHermitian.eigenvalues i) ^ k := by
  set M := fidelityGramMatrix ρ σ
  have hM : M.PosSemidef := posSemidef_fidelityGramMatrix ρ hσ
  have hH : M.IsHermitian := hM.isHermitian
  rw [polyBivariateFn_eq_sum, zero_add]
  have htr : ∀ j : Fin N, ((ρ * σ) ^ (j.1 + 1)).trace.re =
      ∑ i : ι, hH.eigenvalues i ^ (j.1 + 1) := by
    intro j
    rw [trace_pow_mul_eq_trace_pow_fidelityGramMatrix hρ (Nat.succ_pos _),
      hH.trace_pow_eq_sum_eigenvalues_pow (j.1 + 1), Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
  simp_rw [htr, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    ∑ j : Fin N, fidelityPolyCoeff N j * hH.eigenvalues i ^ (j.1 + 1)
      = ∑ j : Fin N, ∑ k ∈ Finset.range N,
          ((-1 : ℝ) ^ j.1 * (Nat.choose k j.1 : ℝ) * sqrtTaylorWeight k) *
            hH.eigenvalues i ^ (j.1 + 1) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [fidelityPolyCoeff_eq_sum, Finset.sum_mul]
    _ = ∑ k ∈ Finset.range N, ∑ j : Fin N,
          ((-1 : ℝ) ^ j.1 * (Nat.choose k j.1 : ℝ) * sqrtTaylorWeight k) *
            hH.eigenvalues i ^ (j.1 + 1) := Finset.sum_comm
    _ = ∑ k ∈ Finset.range N,
          hH.eigenvalues i * (sqrtTaylorWeight k * (1 - hH.eigenvalues i) ^ k) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkN : k < N := Finset.mem_range.mp hk
        have hbin : (1 - hH.eigenvalues i) ^ k =
            ∑ j : Fin N, (-1 : ℝ) ^ j.1 * (Nat.choose k j.1 : ℝ) * hH.eigenvalues i ^ j.1 := by
          rw [sub_eq_add_neg, add_comm (1 : ℝ) (-hH.eigenvalues i), add_pow]
          have hsub : Finset.range (k + 1) ⊆ Finset.range N := Finset.range_mono (by omega)
          rw [Finset.sum_subset hsub]
          · rw [Fin.sum_univ_eq_sum_range (fun j ↦ (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) *
                hH.eigenvalues i ^ j) N]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [one_pow, mul_one, neg_pow]
            ring
          · intro j _ hj
            have hlt : k < j := by simp only [Finset.mem_range] at hj; omega
            simp [Nat.choose_eq_zero_of_lt hlt]
        rw [hbin, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_succ']
        ring

/-- **Polynomial approximation guarantee for root fidelity (`main.tex:720`)**: for density matrices
$\rho, \sigma$ whose Gram operator $\sqrt{\rho}\sigma\sqrt{\rho}$ has all nonzero eigenvalues
$\ge \kappa \in (0, 1)$, precision $\varepsilon > 0$, and
$N \ge \frac{\ln(4/(\varepsilon\kappa))}{\ln(1/(1-\kappa))}$ ($N \ge 1$), the degree-$N$
bivariate polynomial satisfies $|p_N(\rho, \sigma) - \sqrt{F(\rho, \sigma)}| \le \varepsilon / 4$.
-/
theorem abs_fidelityPoly_sub_rootFidelity_le {ρ σ : Matrix ι ι ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (hσ : Cslib.Quantum.IsDensityMatrix σ)
    {κ ε : ℝ} (hκ : HasMinNonzeroEigenvalueGE (fidelityGramMatrix ρ σ) κ)
    (hκ1 : κ < 1) (hε : 0 < ε) {N : ℕ} (hN1 : 1 ≤ N)
    (hN : Real.log (4 / (ε * κ)) / Real.log (1 / (1 - κ)) ≤ (N : ℝ)) :
    |polyBivariateFn 0 (fidelityPolyCoeff N) ρ σ - Cslib.Quantum.rootFidelity ρ σ| ≤ ε / 4 := by
  rcases hasMinNonzeroEigenvalueGE_iff.mp hκ with ⟨hM, hκ0, hge⟩
  have hH : (fidelityGramMatrix ρ σ).IsHermitian := hM.isHermitian
  have hsum_le1 : ∑ i : ι, hH.eigenvalues i ≤ 1 := by
    have htr := hH.trace_eq_sum_eigenvalues
    have hre := congrArg Complex.re htr
    rw [Complex.re_sum] at hre
    have hle := fidelityGramMatrix_trace_le_one hρ hσ
    simpa [RCLike.ofReal_eq_complex_ofReal] using hre.symm.trans_le hle
  have heig_le1 : ∀ i : ι, hH.eigenvalues i ≤ 1 := fun i ↦
    (Finset.single_le_sum (fun j _ ↦ hM.eigenvalues_nonneg j) (Finset.mem_univ i)).trans hsum_le1
  have hdiff : Cslib.Quantum.rootFidelity ρ σ - polyBivariateFn 0 (fidelityPolyCoeff N) ρ σ =
      ∑ i : ι, (Real.sqrt (hH.eigenvalues i) -
        hH.eigenvalues i * ∑ k ∈ Finset.range N,
          sqrtTaylorWeight k * (1 - hH.eigenvalues i) ^ k) := by
    rw [rootFidelity_eq_sum_sqrt_eigenvalues ρ hσ.posSemidef,
      polyBivariateFn_fidelityPolyCoeff_eq_sum_eigenvalues N hρ.posSemidef hσ.posSemidef,
      Finset.sum_sub_distrib]
  have hnonneg : 0 ≤ Cslib.Quantum.rootFidelity ρ σ -
      polyBivariateFn 0 (fidelityPolyCoeff N) ρ σ := by
    rw [hdiff]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rcases hge i with h0 | hle
    · simp [h0]
    · exact (scalar_sqrt_poly_approx hN1 (lt_of_lt_of_le hκ0 hle) (heig_le1 i)).1
  have hle_pow : Cslib.Quantum.rootFidelity ρ σ -
      polyBivariateFn 0 (fidelityPolyCoeff N) ρ σ ≤ (1 - κ) ^ N / κ := by
    rw [hdiff]
    have hterm : ∀ i : ι,
        Real.sqrt (hH.eigenvalues i) -
          hH.eigenvalues i * ∑ k ∈ Finset.range N,
            sqrtTaylorWeight k * (1 - hH.eigenvalues i) ^ k ≤
          ((1 - κ) ^ N / κ) * hH.eigenvalues i := by
      intro i
      rcases hge i with h0 | hle
      · simp [h0]
      · have hsc := (scalar_sqrt_poly_approx hN1 (lt_of_lt_of_le hκ0 hle) (heig_le1 i)).2
        have hpow : (1 - hH.eigenvalues i) ^ N ≤ (1 - κ) ^ N :=
          pow_le_pow_left₀ (sub_nonneg.mpr (heig_le1 i)) (by linarith) N
        have hratio : 1 ≤ hH.eigenvalues i / κ := (one_le_div hκ0).mpr hle
        calc
          Real.sqrt (hH.eigenvalues i) -
              hH.eigenvalues i * ∑ k ∈ Finset.range N,
                sqrtTaylorWeight k * (1 - hH.eigenvalues i) ^ k
            ≤ (1 - κ) ^ N := hsc.trans hpow
          _ ≤ (1 - κ) ^ N * (hH.eigenvalues i / κ) :=
              le_mul_of_one_le_right (pow_nonneg (by linarith) N) hratio
          _ = ((1 - κ) ^ N / κ) * hH.eigenvalues i := by ring
    calc
      ∑ i : ι, (Real.sqrt (hH.eigenvalues i) -
          hH.eigenvalues i * ∑ k ∈ Finset.range N,
            sqrtTaylorWeight k * (1 - hH.eigenvalues i) ^ k)
        ≤ ∑ i : ι, ((1 - κ) ^ N / κ) * hH.eigenvalues i := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = ((1 - κ) ^ N / κ) * ∑ i : ι, hH.eigenvalues i := (Finset.mul_sum _ _ _).symm
      _ ≤ ((1 - κ) ^ N / κ) * 1 :=
          mul_le_mul_of_nonneg_left hsum_le1 (div_nonneg (pow_nonneg (by linarith) N) hκ0.le)
      _ = (1 - κ) ^ N / κ := mul_one _
  have h1k_pos : 0 < 1 - κ := sub_pos.mpr hκ1
  have hlog_den_pos : 0 < Real.log (1 / (1 - κ)) :=
    Real.log_pos ((one_lt_div h1k_pos).mpr (by linarith))
  have hlog_mul : Real.log (4 / (ε * κ)) ≤ (N : ℝ) * Real.log (1 / (1 - κ)) :=
    (div_le_iff₀ hlog_den_pos).mp hN
  have hpow_le : (1 - κ) ^ N ≤ ε * κ / 4 := by
    rw [← Real.log_pow] at hlog_mul
    have hexp := (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_mul
    rw [one_div, inv_pow] at hexp
    have hinv := inv_anti₀ (by positivity) hexp
    rw [inv_inv, inv_div] at hinv
    exact hinv
  have hle_eps : (1 - κ) ^ N / κ ≤ ε / 4 := by
    rw [div_le_iff₀ hκ0]
    linarith
  rw [abs_sub_comm, abs_of_nonneg hnonneg]
  exact hle_pow.trans hle_eps

/-- Clamp a real estimate to the physical unit interval $[0, 1]$ before squaring. -/
def clampUnit (x : ℝ) : ℝ := max 0 (min 1 x)

theorem clampUnit_mem_Icc (x : ℝ) : 0 ≤ clampUnit x ∧ clampUnit x ≤ 1 := by
  unfold clampUnit
  exact ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 x)⟩

theorem abs_clampUnit_sq_sub_sq_le {x r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    |clampUnit x ^ 2 - r ^ 2| ≤ 2 * |x - r| := by
  have hmem := clampUnit_mem_Icc x
  have hclamp : |clampUnit x - r| ≤ |x - r| := by
    unfold clampUnit
    rw [abs_le]
    rcases abs_le.mp (le_refl |x - r|) with ⟨hlo, hhi⟩
    constructor
    · by_cases hx1 : x ≤ 1
      · rw [min_eq_right hx1]
        linarith [le_max_right (0 : ℝ) x]
      · rw [min_eq_left (le_of_not_ge hx1)]
        linarith [le_max_right (0 : ℝ) 1, abs_nonneg (x - r)]
    · have hmin : min 1 x ≤ x := min_le_right 1 x
      have hmax : max 0 (min 1 x) ≤ r + |x - r| :=
        max_le (by linarith [abs_nonneg (x - r)]) (by linarith)
      linarith
  have hfac : |clampUnit x ^ 2 - r ^ 2| = |clampUnit x + r| * |clampUnit x - r| := by
    rw [← abs_mul]; congr 1; ring
  rw [hfac, abs_of_nonneg (by linarith)]
  exact mul_le_mul (by linarith) hclamp (abs_nonneg _) (by norm_num)

/-- **Valid explicit-$\gamma_N$ QSF fidelity estimation theorem** (the true theorem supported by
the proof of Proposition 2 at `main.tex:719-721` once the $\ell_1$-norm factor $\gamma_N^2$ is
retained and the root-fidelity estimate is clamped to $[0, 1]$ before squaring): running the
extended bivariate QSF circuit on `fidelityPolyCoeff N` for $M \ge \frac{32 \gamma_N^2}
{\varepsilon^2} \ln\frac{2}{\delta}$ rounds yields an estimator $\hat{F} =
\mathrm{clampUnit}(\hat{f}_N)^2$ satisfying $\mathbb{P}(|\hat{F} - F(\rho, \sigma)| \ge
\varepsilon) \le \delta$. -/
theorem fidelity_qsf_estimate_explicit_gamma {ρ σ : Matrix ι ι ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (hσ : Cslib.Quantum.IsDensityMatrix σ)
    {κ ε δ : ℝ} (hκ : HasMinNonzeroEigenvalueGE (fidelityGramMatrix ρ σ) κ)
    (hκ1 : κ < 1) (hε : 0 < ε) (hδ : 0 < δ)
    {N : ℕ} (hN1 : 1 ≤ N)
    (hN : Real.log (4 / (ε * κ)) / Real.log (1 / (1 - κ)) ≤ (N : ℝ))
    {M : ℕ}
    (hM : 32 * coeffL1Norm (fidelityPolyCoeff N) ^ 2 / ε ^ 2 * Real.log (2 / δ) ≤ M) :
    (Cslib.Probability.PMF.pi fun _ : Fin M ↦
      bivariateQsfOutcomePMF hN1 (qsfStatePrepUnitary_mem_unitaryGroup hN1 (fidelityPolyCoeff N))
        (fun j ↦ qsfAngle (fidelityPolyCoeff N j)) hρ hσ).toOuterMeasure
      {ω | ε ≤ |clampUnit (qsfSampleMean (coeffL1Norm (fidelityPolyCoeff N)) ω) ^ 2 -
        quantumFidelity ρ σ|} ≤ ENNReal.ofReal δ := by
  have hγpos : 0 < coeffL1Norm (fidelityPolyCoeff N) := coeffL1Norm_fidelityPolyCoeff_pos hN1
  have htrunc := abs_fidelityPoly_sub_rootFidelity_le hρ hσ hκ hκ1 hε hN1 hN
  have hmem := rootFidelity_mem_Icc hρ hσ
  have hsub :
      {ω : Fin M → Bool |
        ε ≤ |clampUnit (qsfSampleMean (coeffL1Norm (fidelityPolyCoeff N)) ω) ^ 2 -
          quantumFidelity ρ σ|} ⊆
      {ω : Fin M → Bool |
        ε / 4 ≤ |qsfSampleMean (coeffL1Norm (fidelityPolyCoeff N)) ω -
          polyBivariateFn 0 (fidelityPolyCoeff N) ρ σ|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, quantumFidelity_eq_sq] at hω ⊢
    have hsq := abs_clampUnit_sq_sub_sq_le
      (x := qsfSampleMean (coeffL1Norm (fidelityPolyCoeff N)) ω) hmem.1 hmem.2
    have htri : |qsfSampleMean (coeffL1Norm (fidelityPolyCoeff N)) ω -
        Cslib.Quantum.rootFidelity ρ σ| ≤
        |qsfSampleMean (coeffL1Norm (fidelityPolyCoeff N)) ω -
          polyBivariateFn 0 (fidelityPolyCoeff N) ρ σ| +
        |polyBivariateFn 0 (fidelityPolyCoeff N) ρ σ - Cslib.Quantum.rootFidelity ρ σ| := by
      simpa [sub_add_sub_cancel] using
        abs_add_le
          (qsfSampleMean (coeffL1Norm (fidelityPolyCoeff N)) ω -
            polyBivariateFn 0 (fidelityPolyCoeff N) ρ σ)
          (polyBivariateFn 0 (fidelityPolyCoeff N) ρ σ - Cslib.Quantum.rootFidelity ρ σ)
    linarith
  have hmean :
      coeffL1Norm (fidelityPolyCoeff N) *
        ∑ b : Bool,
          (bivariateQsfOutcomePMF hN1
            (qsfStatePrepUnitary_mem_unitaryGroup hN1 (fidelityPolyCoeff N))
            (fun j ↦ qsfAngle (fidelityPolyCoeff N j)) hρ hσ b).toReal * outcomeSign b =
      polyBivariateFn 0 (fidelityPolyCoeff N) ρ σ := by
    rw [bivariateQsfOutcomePMF_eq_measureDensity, sum_pauliXPOVM_mul_outcomeSign,
      bivariateQsfStd_pauliX_expectation_re hN1 hγpos hρ hσ, mul_div_cancel₀ _ hγpos.ne']
  have hM' : 2 * coeffL1Norm (fidelityPolyCoeff N) ^ 2 / (ε / 4) ^ 2 * Real.log (2 / δ) ≤ M := by
    have heq : 2 * coeffL1Norm (fidelityPolyCoeff N) ^ 2 / (ε / 4) ^ 2 * Real.log (2 / δ) =
        32 * coeffL1Norm (fidelityPolyCoeff N) ^ 2 / ε ^ 2 * Real.log (2 / δ) := by
      field_simp [hε.ne']
      ring
    rwa [heq]
  refine ((Cslib.Probability.PMF.pi _).toOuterMeasure.mono hsub).trans ?_
  rw [← hmean]
  exact qsf_hoeffding_bound _ hγpos (by positivity) hδ hM'

end SpectralFidelityAndPolyApprox

section RefutationOfProposition2

private theorem cfc_sqrt_diagonal_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    CFC.sqrt (Matrix.diagonal fun i ↦ (d i : ℂ)) =
      Matrix.diagonal fun i ↦ (Real.sqrt (d i) : ℂ) := by
  have hpsd : (Matrix.diagonal fun i ↦ (Real.sqrt (d i) : ℂ)).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦
      Complex.nonneg_iff.mpr ⟨by simp [Real.sqrt_nonneg], by simp⟩
  have hsq : (Matrix.diagonal fun i ↦ (Real.sqrt (d i) : ℂ)) *
      (Matrix.diagonal fun i ↦ (Real.sqrt (d i) : ℂ)) =
      Matrix.diagonal fun i ↦ (d i : ℂ) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hd i)]
  exact CFC.sqrt_unique hsq hpsd.nonneg

private theorem fidelityGramMatrix_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) :
    fidelityGramMatrix (Matrix.diagonal fun i ↦ (p i : ℂ))
      (Matrix.diagonal fun i ↦ (q i : ℂ)) =
      Matrix.diagonal fun i ↦ ((p i * q i : ℝ) : ℂ) := by
  rw [fidelityGramMatrix_eq, cfc_sqrt_diagonal_ofReal hp, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  have hsq : Real.sqrt (p i) * Real.sqrt (p i) = p i := Real.mul_self_sqrt (hp i)
  calc
    Real.sqrt (p i) * q i * Real.sqrt (p i) = (Real.sqrt (p i) * Real.sqrt (p i)) * q i := by ring
    _ = p i * q i := by rw [hsq]

private theorem rootFidelity_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    Cslib.Quantum.rootFidelity (Matrix.diagonal fun i ↦ (p i : ℂ))
      (Matrix.diagonal fun i ↦ (q i : ℂ)) =
      ∑ i : ι, Real.sqrt (p i * q i) := by
  have hσ : (Matrix.diagonal fun i ↦ (q i : ℂ)).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦ Complex.nonneg_iff.mpr ⟨by simp [hq i], by simp⟩
  rw [rootFidelity_eq_re_trace_sqrt _ hσ, fidelityGramMatrix_diagonal hp,
    cfc_sqrt_diagonal_ofReal (fun i ↦ mul_nonneg (hp i) (hq i)), Matrix.trace_diagonal,
    ← Complex.ofReal_sum, Complex.ofReal_re]

/-- **Universal $\Omega(1/\kappa^2)$ QSF sample-complexity lower bound for quantum state
fidelity**: for every $r \ge 8$ ($\kappa = 1/(4r^2)$), every precision $\varepsilon \in (0, 1/4]$,
every polynomial degree $n \ge 1$, every state-preparation unitary $V \in U(n)$ (covering both
Algorithm 1 and the Appendix A variant), every angle vector $\theta : \mathrm{Fin}\ n \to
\mathbb{R}$, and every classical estimator `est : (Fin M → Bool) → ℝ` achieving error
$< \varepsilon$ with failure probability $\le 1/3$ on all pairs $(\rho, \sigma)$ on
`Fin (2 * r + 1)` whose Gram matrix $\sqrt{\rho}\sigma\sqrt{\rho}$ has exact minimal nonzero
eigenvalue $\kappa$, the measurement round count (and hence copy complexity even under state
recycling) satisfies $M \ge \frac{3}{13 \kappa^2}$. -/
theorem fidelity_qsf_universal_copy_lower_bound {r : ℕ} (hr : 8 ≤ r)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    {n : ℕ} (hn : 0 < n) {V : Matrix (Fin n) (Fin n) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ) (θ : Fin n → ℝ)
    {M : ℕ} (est : (Fin M → Bool) → ℝ)
    (hall : ∀ (ρ σ : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) ℂ)
      (hρ : Cslib.Quantum.IsDensityMatrix ρ) (hσ : Cslib.Quantum.IsDensityMatrix σ),
      HasMinNonzeroEigenvalue (fidelityGramMatrix ρ σ) (1 / (4 * (r : ℝ) ^ 2)) →
      ((Cslib.Probability.PMF.pi fun _ : Fin M ↦
        bivariateQsfOutcomePMF hn hV θ hρ hσ).toOuterMeasure
        {ω | ε ≤ |est ω - quantumFidelity ρ σ|}).toReal ≤ 1 / 3) :
    (3 : ℝ) / (13 * (1 / (4 * (r : ℝ) ^ 2)) ^ 2) ≤ (M : ℝ) := by
  set κ : ℝ := 1 / (4 * (r : ℝ) ^ 2)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hr8 : (8 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hκ_pos : 0 < κ := by positivity
  let p₁ : Fin (2 * r + 1) → ℝ := fun i ↦ if i.1 < 2 * r then 1 / (2 * (r : ℝ)) else 0
  let p₂ : Fin (2 * r + 1) → ℝ := fun i ↦
    if i.1 = 0 then 1 / (2 * (r : ℝ)) else if i.1 = 1 then 1 - 1 / (2 * (r : ℝ)) else 0
  let q₂ : Fin (2 * r + 1) → ℝ := fun i ↦
    if i.1 = 0 then 1 / (2 * (r : ℝ))
    else if i.1 = 1 then 1 / (2 * (r : ℝ))
    else if i.1 = 2 then 1 - 1 / (r : ℝ) else 0
  let ρ₁ : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) ℂ := Matrix.diagonal fun i ↦ (p₁ i : ℂ)
  let ρ₂ : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) ℂ := Matrix.diagonal fun i ↦ (p₂ i : ℂ)
  let σ₂ : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) ℂ := Matrix.diagonal fun i ↦ (q₂ i : ℂ)
  have hp1_nonneg : ∀ i, 0 ≤ p₁ i := fun i ↦ by simp only [p₁]; split_ifs <;> positivity
  have hp2_nonneg : ∀ i, 0 ≤ p₂ i := fun i ↦ by
    simp only [p₂]
    split_ifs
    · positivity
    · rw [sub_nonneg, div_le_one (by positivity)]; linarith
    · exact le_rfl
  have hq2_nonneg : ∀ i, 0 ≤ q₂ i := fun i ↦ by
    simp only [q₂]
    split_ifs
    · positivity
    · positivity
    · rw [sub_nonneg, div_le_one hr_pos]; linarith
    · exact le_rfl
  have hcard_lt : (Finset.univ.filter fun i : Fin (2 * r + 1) ↦ i.1 < 2 * r).card = 2 * r := by
    have hbij : (Finset.univ.filter fun i : Fin (2 * r + 1) ↦ i.1 < 2 * r).card =
        (Finset.range (2 * r)).card :=
      Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
    simpa using hbij
  have hsum_p1 : ∀ c : ℝ,
      ∑ i : Fin (2 * r + 1), (if i.1 < 2 * r then c else 0) = (2 * (r : ℝ)) * c := by
    intro c
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hcard_lt]
    push_cast
    rfl
  have hsum_two : ∀ (a b : ℝ),
      ∑ i : Fin (2 * r + 1), (if i.1 = 0 then a else if i.1 = 1 then b else 0) = a + b := by
    intro a b
    have hpoint : ∀ i : Fin (2 * r + 1),
        (if i.1 = 0 then a else if i.1 = 1 then b else 0) =
          (if i = ⟨0, by omega⟩ then a else 0) + (if i = ⟨1, by omega⟩ then b else 0) := by
      intro i
      by_cases h0 : i.1 = 0
      · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
        have hi1 : i ≠ ⟨1, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
        rw [ite_eq_left h0, ite_eq_left hi0, ite_eq_right hi1, add_zero]
      · by_cases h1 : i.1 = 1
        · have hi0 : i ≠ ⟨0, by omega⟩ := fun h ↦ h0 (by simpa using congrArg Fin.val h)
          have hi1 : i = ⟨1, by omega⟩ := Fin.ext h1
          rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right hi0, ite_eq_left hi1, zero_add]
        · have hi0 : i ≠ ⟨0, by omega⟩ := fun h ↦ h0 (by simpa using congrArg Fin.val h)
          have hi1 : i ≠ ⟨1, by omega⟩ := fun h ↦ h1 (by simpa using congrArg Fin.val h)
          rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right hi0, ite_eq_right hi1, add_zero]
    simp only [hpoint, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsum_three : ∀ (a b c : ℝ),
      ∑ i : Fin (2 * r + 1),
        (if i.1 = 0 then a else if i.1 = 1 then b else if i.1 = 2 then c else 0) = a + b + c := by
    intro a b c
    have hpoint : ∀ i : Fin (2 * r + 1),
        (if i.1 = 0 then a else if i.1 = 1 then b else if i.1 = 2 then c else 0) =
          (if i = ⟨0, by omega⟩ then a else 0) + (if i = ⟨1, by omega⟩ then b else 0) +
          (if i = ⟨2, by omega⟩ then c else 0) := by
      intro i
      by_cases h0 : i.1 = 0
      · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
        have hi1 : i ≠ ⟨1, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
        have hi2 : i ≠ ⟨2, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
        rw [ite_eq_left h0, ite_eq_left hi0, ite_eq_right hi1, ite_eq_right hi2, add_zero, add_zero]
      · by_cases h1 : i.1 = 1
        · have hi0 : i ≠ ⟨0, by omega⟩ := fun h ↦ h0 (by simpa using congrArg Fin.val h)
          have hi1 : i = ⟨1, by omega⟩ := Fin.ext h1
          have hi2 : i ≠ ⟨2, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right hi0, ite_eq_left hi1, ite_eq_right hi2,
            zero_add, add_zero]
        · by_cases h2 : i.1 = 2
          · have hi0 : i ≠ ⟨0, by omega⟩ := fun h ↦ h0 (by simpa using congrArg Fin.val h)
            have hi1 : i ≠ ⟨1, by omega⟩ := fun h ↦ h1 (by simpa using congrArg Fin.val h)
            have hi2 : i = ⟨2, by omega⟩ := Fin.ext h2
            rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, ite_eq_right hi0,
              ite_eq_right hi1, ite_eq_left hi2, zero_add, zero_add]
          · have hi0 : i ≠ ⟨0, by omega⟩ := fun h ↦ h0 (by simpa using congrArg Fin.val h)
            have hi1 : i ≠ ⟨1, by omega⟩ := fun h ↦ h1 (by simpa using congrArg Fin.val h)
            have hi2 : i ≠ ⟨2, by omega⟩ := fun h ↦ h2 (by simpa using congrArg Fin.val h)
            rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right hi0,
              ite_eq_right hi1, ite_eq_right hi2, add_zero, add_zero]
    simp only [hpoint, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hρ₁ : Cslib.Quantum.IsDensityMatrix ρ₁ :=
    isDensityMatrix_diagonal hp1_nonneg (by
      rw [hsum_p1]
      field_simp [hr_pos.ne'])
  have hρ₂ : Cslib.Quantum.IsDensityMatrix ρ₂ :=
    isDensityMatrix_diagonal hp2_nonneg (by rw [hsum_two]; ring)
  have hσ₂ : Cslib.Quantum.IsDensityMatrix σ₂ :=
    isDensityMatrix_diagonal hq2_nonneg (by
      rw [hsum_three]
      field_simp [hr_pos.ne']
      ring)
  have hprod1 : ∀ i : Fin (2 * r + 1), p₁ i * p₁ i = if i.1 < 2 * r then κ else 0 := by
    intro i
    dsimp only [p₁]
    by_cases hi : i.1 < 2 * r
    · rw [ite_eq_left hi, ite_eq_left hi]
      change (1 / (2 * (r : ℝ))) * (1 / (2 * (r : ℝ))) = 1 / (4 * (r : ℝ) ^ 2)
      ring
    · rw [ite_eq_right hi, ite_eq_right hi, mul_zero]
  have hprod2 : ∀ i : Fin (2 * r + 1), p₂ i * q₂ i =
      if i.1 = 0 then κ else if i.1 = 1 then (2 * (r : ℝ) - 1) / (4 * (r : ℝ) ^ 2) else 0 := by
    intro i
    dsimp only [p₂, q₂]
    by_cases h0 : i.1 = 0
    · rw [ite_eq_left h0, ite_eq_left h0, ite_eq_left h0]
      change (1 / (2 * (r : ℝ))) * (1 / (2 * (r : ℝ))) = 1 / (4 * (r : ℝ) ^ 2)
      ring
    · by_cases h1 : i.1 = 1
      · rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right h0, ite_eq_left h1, ite_eq_right h0,
          ite_eq_left h1]
        field_simp [hr_pos.ne']
        ring
      · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h0, ite_eq_right h1, zero_mul,
          ite_eq_right h0, ite_eq_right h1]
  have hκ₁ : HasMinNonzeroEigenvalue (fidelityGramMatrix ρ₁ ρ₁) κ := by
    rw [fidelityGramMatrix_diagonal hp1_nonneg]
    refine hasMinNonzeroEigenvalue_diagonal hκ_pos
      (fun i ↦ mul_nonneg (hp1_nonneg i) (hp1_nonneg i))
      (fun i ↦ by
        rw [hprod1 i]
        split_ifs
        · exact Or.inr le_rfl
        · exact Or.inl rfl)
      ⟨⟨0, by omega⟩, by rw [hprod1]; simp [show (0 : ℕ) < 2 * r by omega]⟩
  have hκ₂ : HasMinNonzeroEigenvalue (fidelityGramMatrix ρ₂ σ₂) κ := by
    rw [fidelityGramMatrix_diagonal hp2_nonneg]
    refine hasMinNonzeroEigenvalue_diagonal hκ_pos
      (fun i ↦ mul_nonneg (hp2_nonneg i) (hq2_nonneg i))
      (fun i ↦ by
        rw [hprod2 i]
        split_ifs
        · exact Or.inr le_rfl
        · refine Or.inr ?_
          change 1 / (4 * (r : ℝ) ^ 2) ≤ (2 * (r : ℝ) - 1) / (4 * (r : ℝ) ^ 2)
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        · exact Or.inl rfl)
      ⟨⟨0, by omega⟩, by rw [hprod2]; simp⟩
  -- Fidelity values: `F(ρ₁, ρ₁) = 1` and `F(ρ₂, σ₂) ≤ (5/16)^2 = 25/256`.
  have hF₁ : quantumFidelity ρ₁ ρ₁ = 1 := by
    rw [quantumFidelity_eq_sq, rootFidelity_diagonal hp1_nonneg hp1_nonneg]
    have hsq : ∀ i : Fin (2 * r + 1), Real.sqrt (p₁ i * p₁ i) = p₁ i :=
      fun i ↦ Real.sqrt_mul_self (hp1_nonneg i)
    simp_rw [hsq]
    have h1 : ∑ i : Fin (2 * r + 1), p₁ i = 1 := by
      rw [hsum_p1]; field_simp [hr_pos.ne']
    rw [h1, one_pow]
  have hF₂ : quantumFidelity ρ₂ σ₂ ≤ 25 / 256 := by
    rw [quantumFidelity_eq_sq, rootFidelity_diagonal hp2_nonneg hq2_nonneg]
    have hrf_eq : ∑ i : Fin (2 * r + 1), Real.sqrt (p₂ i * q₂ i) =
        Real.sqrt κ + Real.sqrt ((2 * (r : ℝ) - 1) / (4 * (r : ℝ) ^ 2)) := by
      have hpoint : ∀ i : Fin (2 * r + 1), Real.sqrt (p₂ i * q₂ i) =
          if i.1 = 0 then Real.sqrt κ
          else if i.1 = 1 then Real.sqrt ((2 * (r : ℝ) - 1) / (4 * (r : ℝ) ^ 2)) else 0 := by
        intro i
        rw [hprod2 i]
        split_ifs <;> simp
      simp_rw [hpoint]
      exact hsum_two _ _
    rw [hrf_eq]
    have hsq1 : Real.sqrt κ ≤ 1 / 16 := by
      have hle : κ ≤ (1 / 16 : ℝ) ^ 2 := by
        change 1 / (4 * (r : ℝ) ^ 2) ≤ (1 / 16 : ℝ) ^ 2
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by norm_num))
    have hsq2 : Real.sqrt ((2 * (r : ℝ) - 1) / (4 * (r : ℝ) ^ 2)) ≤ 1 / 4 := by
      have hle : (2 * (r : ℝ) - 1) / (4 * (r : ℝ) ^ 2) ≤ (1 / 4 : ℝ) ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by norm_num))
    have hsum_le : Real.sqrt κ + Real.sqrt ((2 * (r : ℝ) - 1) / (4 * (r : ℝ) ^ 2)) ≤ 5 / 16 := by
      linarith
    have hnonneg : 0 ≤ Real.sqrt κ + Real.sqrt ((2 * (r : ℝ) - 1) / (4 * (r : ℝ) ^ 2)) := by
      positivity
    nlinarith
  have hsep : 2 * ε < |quantumFidelity ρ₁ ρ₁ - quantumFidelity ρ₂ σ₂| := by
    rw [hF₁, abs_of_pos (by linarith)]
    linarith
  -- Power traces of `ρ₁ * ρ₁` and `ρ₂ * σ₂`.
  have hmul1 : ρ₁ * ρ₁ = Matrix.diagonal fun i ↦ ((p₁ i * p₁ i : ℝ) : ℂ) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i; exact (Complex.ofReal_mul _ _).symm
  have hmul2 : ρ₂ * σ₂ = Matrix.diagonal fun i ↦ ((p₂ i * q₂ i : ℝ) : ℂ) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i; exact (Complex.ofReal_mul _ _).symm
  have htr1_one : ((ρ₁ * ρ₁) ^ 1).trace.re = 1 / (2 * (r : ℝ)) := by
    rw [pow_one, hmul1, Matrix.trace_diagonal, ← Complex.ofReal_sum, Complex.ofReal_re]
    simp_rw [hprod1]
    rw [hsum_p1]
    change 2 * (r : ℝ) * (1 / (4 * (r : ℝ) ^ 2)) = 1 / (2 * (r : ℝ))
    field_simp [hr_pos.ne']
    ring
  have htr2_one : ((ρ₂ * σ₂) ^ 1).trace.re = 1 / (2 * (r : ℝ)) := by
    rw [pow_one, hmul2, Matrix.trace_diagonal, ← Complex.ofReal_sum, Complex.ofReal_re]
    simp_rw [hprod2]
    rw [hsum_two]
    change 1 / (4 * (r : ℝ) ^ 2) + (2 * (r : ℝ) - 1) / (4 * (r : ℝ) ^ 2) = 1 / (2 * (r : ℝ))
    field_simp [hr_pos.ne']
    ring
  have htr1_pow : ∀ m : ℕ, 1 ≤ m →
      0 ≤ ((ρ₁ * ρ₁) ^ m).trace.re ∧ ((ρ₁ * ρ₁) ^ m).trace.re ≤ 1 / (2 * (r : ℝ)) := by
    intro m hm
    rw [hmul1, trace_diagonal_pow_re]
    have hpoint : ∀ i : Fin (2 * r + 1), (p₁ i * p₁ i) ^ m = if i.1 < 2 * r then κ ^ m else 0 := by
      intro i
      rw [hprod1 i]
      split_ifs
      · rfl
      · exact zero_pow (by omega)
    simp_rw [hpoint]
    rw [hsum_p1]
    have hκ1 : κ ≤ 1 := by
      change 1 / (4 * (r : ℝ) ^ 2) ≤ 1; rw [div_le_one (by positivity)]; nlinarith
    constructor
    · positivity
    · calc
        2 * (r : ℝ) * κ ^ m ≤ 2 * (r : ℝ) * κ ^ 1 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hκ_pos.le hκ1 hm) (by positivity)
        _ = 1 / (2 * (r : ℝ)) := by
          rw [pow_one]
          change 2 * (r : ℝ) * (1 / (4 * (r : ℝ) ^ 2)) = 1 / (2 * (r : ℝ))
          field_simp [hr_pos.ne']
          ring
  have htr1_ge2 : ∀ m : ℕ, 2 ≤ m →
      0 ≤ ((ρ₁ * ρ₁) ^ m).trace.re ∧ ((ρ₁ * ρ₁) ^ m).trace.re ≤ κ := by
    intro m hm
    rw [hmul1, trace_diagonal_pow_re]
    have hpoint : ∀ i : Fin (2 * r + 1), (p₁ i * p₁ i) ^ m = if i.1 < 2 * r then κ ^ m else 0 := by
      intro i
      rw [hprod1 i]
      split_ifs
      · rfl
      · exact zero_pow (by omega)
    simp_rw [hpoint]
    rw [hsum_p1]
    have hκ1 : κ ≤ 1 := by
      change 1 / (4 * (r : ℝ) ^ 2) ≤ 1; rw [div_le_one (by positivity)]; nlinarith
    constructor
    · positivity
    · calc
        2 * (r : ℝ) * κ ^ m ≤ 2 * (r : ℝ) * κ ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hκ_pos.le hκ1 hm) (by positivity)
        _ ≤ κ := by
          change 2 * (r : ℝ) * (1 / (4 * (r : ℝ) ^ 2)) ^ 2 ≤ 1 / (4 * (r : ℝ) ^ 2)
          rw [div_pow, one_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  have htr2_ge2 : ∀ m : ℕ, 2 ≤ m →
      0 ≤ ((ρ₂ * σ₂) ^ m).trace.re ∧ ((ρ₂ * σ₂) ^ m).trace.re ≤ κ := by
    intro m hm
    rw [hmul2, trace_diagonal_pow_re]
    set b : ℝ := (2 * (r : ℝ) - 1) / (4 * (r : ℝ) ^ 2)
    have hb0 : 0 ≤ b := div_nonneg (by linarith) (by positivity)
    have hb1 : b ≤ 1 := by
      change (2 * (r : ℝ) - 1) / (4 * (r : ℝ) ^ 2) ≤ 1
      rw [div_le_one (by positivity)]; nlinarith
    have hκ1 : κ ≤ 1 := by
      change 1 / (4 * (r : ℝ) ^ 2) ≤ 1; rw [div_le_one (by positivity)]; nlinarith
    have hpoint : ∀ i : Fin (2 * r + 1), (p₂ i * q₂ i) ^ m =
        if i.1 = 0 then κ ^ m else if i.1 = 1 then b ^ m else 0 := by
      intro i
      rw [hprod2 i]
      split_ifs
      · rfl
      · rfl
      · exact zero_pow (by omega)
    simp_rw [hpoint]
    rw [hsum_two]
    constructor
    · positivity
    · calc
        κ ^ m + b ^ m ≤ κ ^ 2 + b ^ 2 :=
          add_le_add (pow_le_pow_of_le_one hκ_pos.le hκ1 hm) (pow_le_pow_of_le_one hb0 hb1 hm)
        _ ≤ κ := by
          change (1 / (4 * (r : ℝ) ^ 2)) ^ 2 +
            ((2 * (r : ℝ) - 1) / (4 * (r : ℝ) ^ 2)) ^ 2 ≤ 1 / (4 * (r : ℝ) ^ 2)
          rw [div_pow, div_pow, one_pow, ← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  -- Apply `pauliX_leCam_sample_lower_bound` directly!
  have hmid : |(Cslib.Quantum.pauliX * bivariateQsfReducedAncilla hn V θ ρ₁ ρ₁).trace.re| ≤
      1 / 2 := by
    rw [bivariateQsf_pauliX_expectation_re hn V θ hρ₁ hρ₁]
    calc
      |∑ j : Fin n, prepWeight hn V j * Real.sin (θ j) * ((ρ₁ * ρ₁) ^ (j.1 + 1)).trace.re|
        ≤ ∑ j : Fin n, |prepWeight hn V j * Real.sin (θ j) * ((ρ₁ * ρ₁) ^ (j.1 + 1)).trace.re| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin n, prepWeight hn V j * (1 / 2 : ℝ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (prepWeight_nonneg hn V j)]
          have h1 := htr1_pow (j.1 + 1) (Nat.succ_pos _)
          have htr_le : |((ρ₁ * ρ₁) ^ (j.1 + 1)).trace.re| ≤ 1 / 2 := by
            rw [abs_of_nonneg h1.1]
            have h16 : 1 / (2 * (r : ℝ)) ≤ 1 / 2 :=
              one_div_le_one_div_of_le (by norm_num) (by linarith)
            linarith
          have hsin : |Real.sin (θ j)| ≤ 1 := Real.abs_sin_le_one (θ j)
          have hw := prepWeight_nonneg hn V j
          have hle1 : prepWeight hn V j * |Real.sin (θ j)| ≤ prepWeight hn V j := by nlinarith
          exact mul_le_mul hle1 htr_le (abs_nonneg _) hw
      _ = (∑ j : Fin n, prepWeight hn V j) * (1 / 2 : ℝ) := (Finset.sum_mul _ _ _).symm
      _ = 1 / 2 := by rw [sum_prepWeight_eq_one hn hV, one_mul]
  have hdiff : |(Cslib.Quantum.pauliX * bivariateQsfReducedAncilla hn V θ ρ₂ σ₂).trace.re -
      (Cslib.Quantum.pauliX * bivariateQsfReducedAncilla hn V θ ρ₁ ρ₁).trace.re| ≤
      2 * (κ / 2) := by
    rw [bivariateQsf_pauliX_expectation_re hn V θ hρ₁ hρ₁,
      bivariateQsf_pauliX_expectation_re hn V θ hρ₂ hσ₂, ← Finset.sum_sub_distrib]
    calc
      |∑ j : Fin n, (prepWeight hn V j * Real.sin (θ j) * ((ρ₂ * σ₂) ^ (j.1 + 1)).trace.re -
          prepWeight hn V j * Real.sin (θ j) * ((ρ₁ * ρ₁) ^ (j.1 + 1)).trace.re)|
        ≤ ∑ j : Fin n, |prepWeight hn V j * Real.sin (θ j) *
            (((ρ₂ * σ₂) ^ (j.1 + 1)).trace.re - ((ρ₁ * ρ₁) ^ (j.1 + 1)).trace.re)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          refine Finset.sum_congr rfl fun j _ ↦ by ring_nf
      _ ≤ ∑ j : Fin n, prepWeight hn V j * κ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          by_cases hj : 0 < j.1
          · rw [abs_mul, abs_mul, abs_of_nonneg (prepWeight_nonneg hn V j)]
            have h1 := htr1_ge2 (j.1 + 1) (by omega)
            have h2 := htr2_ge2 (j.1 + 1) (by omega)
            have htr_diff : |((ρ₂ * σ₂) ^ (j.1 + 1)).trace.re -
                ((ρ₁ * ρ₁) ^ (j.1 + 1)).trace.re| ≤ κ := by
              rw [abs_le]; constructor <;> linarith
            have hsin : |Real.sin (θ j)| ≤ 1 := Real.abs_sin_le_one (θ j)
            have hw := prepWeight_nonneg hn V j
            have hle1 : prepWeight hn V j * |Real.sin (θ j)| ≤ prepWeight hn V j := by nlinarith
            exact mul_le_mul hle1 htr_diff (abs_nonneg _) hw
          · have hj0 : j.1 = 0 := by omega
            simp only [hj0, zero_add, htr1_one, htr2_one, sub_self, mul_zero, abs_zero]
            exact mul_nonneg (prepWeight_nonneg hn V j) hκ_pos.le
      _ = (∑ j : Fin n, prepWeight hn V j) * κ := (Finset.sum_mul _ _ _).symm
      _ = 2 * (κ / 2) := by rw [sum_prepWeight_eq_one hn hV, one_mul]; ring
  have hall1 := hall ρ₁ ρ₁ hρ₁ hρ₁ hκ₁
  have hall2 := hall ρ₂ σ₂ hρ₂ hσ₂ hκ₂
  simp_rw [bivariateQsfOutcomePMF_eq_measureDensity] at hall1 hall2
  have hM := pauliX_leCam_sample_lower_bound
    (isDensityMatrix_bivariateQsfReducedAncilla hn hV θ hρ₁ hρ₁)
    (isDensityMatrix_bivariateQsfReducedAncilla hn hV θ hρ₂ hσ₂)
    est (half_pos hκ_pos) hsep hmid hdiff hall1 hall2
  have heq : (3 : ℝ) / (52 * (κ / 2) ^ 2) = (3 : ℝ) / (13 * κ ^ 2) := by
    field_simp [hκ_pos.ne']
    ring
  linarith

/-- **Refutation of Proposition 2 (`main.tex:715-717`, `arXiv:2412.01696`)**: for every constant
$C > 0$ and every polylogarithmic power $p \in \mathbb{N}$, it is false that the extended QSF
framework (with any polynomial degree $n \ge 1$, any state-preparation unitary $V \in U(n)$, any
rotation angles $\theta$, and any classical post-processing estimator of $M$ Pauli-$X$ outcomes)
can approximate $F(\rho, \sigma)$ up to precision $\varepsilon$ with failure probability $\le 1/3$
using $M \le C \cdot \frac{(\ln(2/(\varepsilon\kappa)))^p}{\varepsilon^2 \kappa}$ circuit rounds
(and hence copies, since every bivariate branch consumes at least one copy of $\rho$ and one of
$\sigma$) on all density matrices whose Gram matrix $\sqrt{\rho}\sigma\sqrt{\rho}$ has exact
minimal nonzero eigenvalue $\kappa$. -/
theorem refute_proposition_fidelity_sample_complexity (C : ℝ) (p : ℕ) :
    ¬ (∀ (r : ℕ), 8 ≤ r →
      ∀ (ε : ℝ), 0 < ε → ε ≤ 1 / 4 →
      let κ : ℝ := 1 / (4 * (r : ℝ) ^ 2)
      ∃ (n : ℕ) (hn : 0 < n) (V : Matrix (Fin n) (Fin n) ℂ)
        (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ) (θ : Fin n → ℝ)
        (M : ℕ) (est : (Fin M → Bool) → ℝ),
        (M : ℝ) ≤ C * Real.log (2 / (ε * κ)) ^ p / (ε ^ 2 * κ) ∧
        ∀ (ρ σ : Matrix (Fin (2 * r + 1)) (Fin (2 * r + 1)) ℂ)
          (hρ : Cslib.Quantum.IsDensityMatrix ρ) (hσ : Cslib.Quantum.IsDensityMatrix σ),
          HasMinNonzeroEigenvalue (fidelityGramMatrix ρ σ) κ →
          ((Cslib.Probability.PMF.pi fun _ : Fin M ↦
            bivariateQsfOutcomePMF hn hV θ hρ hσ).toOuterMeasure
            {ω | ε ≤ |est ω - quantumFidelity ρ σ|}).toReal ≤ 1 / 3) := by
  intro hclaim
  obtain ⟨r, hr8, hlt⟩ := exists_nat_ge_mul_log_pow_lt 8
    (A := 32) (C := 64 * C * (2 : ℝ) ^ p) (c := 48 / 13) (by norm_num) (by norm_num) p
  obtain ⟨n, hn, V, hV, θ, M, est, hbound, hall⟩ :=
    hclaim r hr8 (1 / 4) (by norm_num) le_rfl
  have hlb := fidelity_qsf_universal_copy_lower_bound hr8 (by norm_num) le_rfl hn hV θ est hall
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  have hlb' : (48 / 13 : ℝ) * (r : ℝ) ^ 4 ≤ (M : ℝ) := by
    have heq : (3 : ℝ) / (13 * (1 / (4 * (r : ℝ) ^ 2)) ^ 2) = (48 / 13 : ℝ) * (r : ℝ) ^ 4 := by
      field_simp [hr_pos.ne']
      ring
    linarith
  have harg : (2 : ℝ) / ((1 / 4 : ℝ) * (1 / (4 * (r : ℝ) ^ 2))) = 32 * (r : ℝ) ^ 2 := by
    field_simp [hr_pos.ne']
    ring
  have hlog_le : Real.log (32 * (r : ℝ) ^ 2) ≤ 2 * Real.log (32 * (r : ℝ)) := by
    have hsq : 32 * (r : ℝ) ^ 2 ≤ (32 * (r : ℝ)) ^ 2 := by nlinarith
    calc
      Real.log (32 * (r : ℝ) ^ 2) ≤ Real.log ((32 * (r : ℝ)) ^ 2) :=
        Real.log_le_log (by positivity) hsq
      _ = 2 * Real.log (32 * (r : ℝ)) := by rw [Real.log_pow]; norm_num
  have hlog_nonneg : 0 ≤ Real.log (32 * (r : ℝ) ^ 2) :=
    Real.log_nonneg (by nlinarith)
  have hpow_le : Real.log (32 * (r : ℝ) ^ 2) ^ p ≤
      (2 : ℝ) ^ p * Real.log (32 * (r : ℝ)) ^ p := by
    calc
      Real.log (32 * (r : ℝ) ^ 2) ^ p ≤ (2 * Real.log (32 * (r : ℝ))) ^ p :=
        pow_le_pow_left₀ hlog_nonneg hlog_le p
      _ = (2 : ℝ) ^ p * Real.log (32 * (r : ℝ)) ^ p := mul_pow _ _ p
  rw [harg] at hbound
  have hrhs : C * Real.log (32 * (r : ℝ) ^ 2) ^ p /
      ((1 / 4 : ℝ) ^ 2 * (1 / (4 * (r : ℝ) ^ 2))) =
      64 * C * Real.log (32 * (r : ℝ) ^ 2) ^ p * (r : ℝ) ^ 2 := by
    field_simp [hr_pos.ne']
    ring
  rw [hrhs] at hbound
  by_cases hC : 0 ≤ C
  · have h1 := mul_le_mul_of_nonneg_left hpow_le (show 0 ≤ 64 * C by linarith)
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (r : ℝ) ^ 2 by positivity)
    have hbound' : (M : ℝ) ≤
        (64 * C * (2 : ℝ) ^ p * Real.log (32 * (r : ℝ)) ^ p) * (r : ℝ) ^ 2 := by linarith
    have hle_r4 : (48 / 13 : ℝ) * (r : ℝ) ^ 4 ≤
        (64 * C * (2 : ℝ) ^ p * Real.log (32 * (r : ℝ)) ^ p) * (r : ℝ) ^ 2 :=
      hlb'.trans hbound'
    have hle_r2 : (48 / 13 : ℝ) * (r : ℝ) ^ 2 ≤
        64 * C * (2 : ℝ) ^ p * Real.log (32 * (r : ℝ)) ^ p := by
      nlinarith [sq_pos_of_pos hr_pos]
    have hr_le_sq : (r : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
    linarith
  · push Not at hC
    have hpow0 : 0 ≤ Real.log (32 * (r : ℝ) ^ 2) ^ p := pow_nonneg hlog_nonneg p
    have hnonpos : 64 * C * Real.log (32 * (r : ℝ) ^ 2) ^ p * (r : ℝ) ^ 2 ≤ 0 := by
      have hc0 : 64 * C * Real.log (32 * (r : ℝ) ^ 2) ^ p ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hpow0
      exact mul_nonpos_of_nonpos_of_nonneg hc0 (sq_nonneg _)
    have hpos : 0 < (48 / 13 : ℝ) * (r : ℝ) ^ 4 := by positivity
    linarith

/-- Concrete non-degenerate joint-hypothesis witness confirming the standing hypotheses of
Proposition 2 and `fidelity_qsf_estimate_explicit_gamma` are jointly satisfiable:
$\rho = \mathrm{diag}(3/4, 1/4)$, $\sigma = \mathrm{diag}(1/2, 1/2)$ with exact minimal nonzero
eigenvalue $\kappa = 1/8$ of $\sqrt{\rho}\sigma\sqrt{\rho}$, $\varepsilon = 1/2$, $\delta = 1/10$,
and degree $N = 36$. -/
theorem proposition_fidelity_standing_witness :
    ∃ (ρ σ : Matrix Bool Bool ℂ) (hρ : Cslib.Quantum.IsDensityMatrix ρ)
      (hσ : Cslib.Quantum.IsDensityMatrix σ),
      HasMinNonzeroEigenvalue (fidelityGramMatrix ρ σ) (1 / 8) ∧
      |polyBivariateFn 0 (fidelityPolyCoeff 36) ρ σ - Cslib.Quantum.rootFidelity ρ σ| ≤
        (1 / 2 : ℝ) / 4 ∧
      ∃ M : ℕ, 0 < M ∧
        (Cslib.Probability.PMF.pi fun _ : Fin M ↦
          bivariateQsfOutcomePMF (by decide : 0 < 36)
            (qsfStatePrepUnitary_mem_unitaryGroup (by decide) (fidelityPolyCoeff 36))
            (fun j ↦ qsfAngle (fidelityPolyCoeff 36 j)) hρ hσ).toOuterMeasure
          {ω | (1 / 2 : ℝ) ≤ |clampUnit (qsfSampleMean (coeffL1Norm (fidelityPolyCoeff 36)) ω) ^ 2 -
            quantumFidelity ρ σ|} ≤ ENNReal.ofReal (1 / 10 : ℝ) := by
  let p : Bool → ℝ := fun b ↦ if b then 1 / 4 else 3 / 4
  let q : Bool → ℝ := fun _ ↦ 1 / 2
  let ρ : Matrix Bool Bool ℂ := Matrix.diagonal fun b ↦ (p b : ℂ)
  let σ : Matrix Bool Bool ℂ := Matrix.diagonal fun b ↦ (q b : ℂ)
  have hp : ∀ b, 0 ≤ p b := fun b ↦ by cases b <;> norm_num [p]
  have hρ : Cslib.Quantum.IsDensityMatrix ρ :=
    isDensityMatrix_diagonal hp (by simp [p]; norm_num)
  have hσ : Cslib.Quantum.IsDensityMatrix σ :=
    isDensityMatrix_diagonal (fun _ ↦ by norm_num) (by simp [q])
  have hκ : HasMinNonzeroEigenvalue (fidelityGramMatrix ρ σ) (1 / 8) := by
    rw [fidelityGramMatrix_diagonal hp]
    refine hasMinNonzeroEigenvalue_diagonal (by norm_num)
      (fun b ↦ by cases b <;> norm_num [p, q])
      (fun b ↦ by cases b <;> norm_num [p, q])
      ⟨true, by norm_num [p, q]⟩
  have hN36 : Real.log (4 / ((1 / 2 : ℝ) * (1 / 8 : ℝ))) /
      Real.log (1 / (1 - (1 / 8 : ℝ))) ≤ (36 : ℝ) := by
    have hnum_eq : (4 : ℝ) / ((1 / 2 : ℝ) * (1 / 8 : ℝ)) = 64 := by norm_num
    have hden_eq : (1 : ℝ) / (1 - (1 / 8 : ℝ)) = 8 / 7 := by norm_num
    rw [hnum_eq, hden_eq]
    have hlog_den : (1 / 8 : ℝ) ≤ Real.log (8 / 7 : ℝ) := by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 8 / 7)
      norm_num at h
      exact h
    have hlog_num : Real.log 64 ≤ 9 / 2 := by
      have h64 : (64 : ℝ) ≤ (9 / 8 : ℝ) ^ 36 := by norm_num
      have h1 : Real.log 64 ≤ Real.log ((9 / 8 : ℝ) ^ 36) := Real.log_le_log (by norm_num) h64
      rw [Real.log_pow] at h1
      have h98 : Real.log (9 / 8 : ℝ) ≤ 1 / 8 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 8)]
      linarith
    rw [div_le_iff₀ (by linarith)]
    linarith
  set M := max 1 (Nat.ceil (32 * coeffL1Norm (fidelityPolyCoeff 36) ^ 2 / (1 / 2 : ℝ) ^ 2 *
    Real.log (2 / (1 / 10 : ℝ))))
  refine ⟨ρ, σ, hρ, hσ, hκ,
    abs_fidelityPoly_sub_rootFidelity_le hρ hσ hκ.toGE (by norm_num) (by norm_num) (by decide) hN36,
    M, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _), ?_⟩
  exact fidelity_qsf_estimate_explicit_gamma hρ hσ hκ.toGE (by norm_num) (by norm_num)
    (by norm_num) (by decide) hN36 (le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right _ _)))

end RefutationOfProposition2

end Papers.arxiv_2412_01696
