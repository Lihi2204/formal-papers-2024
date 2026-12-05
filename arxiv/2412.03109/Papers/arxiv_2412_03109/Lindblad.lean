module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhong-Xia Shang, "Pauli quantum computing:
   $I$ as $|0\rangle$ and $X$ as $|1\rangle$", arXiv:2412.03109,
   https://arxiv.org/abs/2412.03109. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2412_03109.PauliGates
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Lindblad Imaginary-Time Evolution in PQC (Section 3.1, Part 1)

This module formalizes the Lindblad master equation, PQC imaginary-time evolution ODE, CPTP
semigroup, and frustrated exponential decoherence from Section 3.1 (`\label{example1}`,
`main.tex:190-205`) of Zhong-Xia Shang, *"Pauli quantum computing: $I$ as $|0\rangle$ and $X$ as
$|1\rangle$"* (`arXiv:2412.03109`). Frustration-free stabilizer preparation, ground-subspace
dimension, and steady-state coherence continue in `StabilizerCoherence.lean`.

## Main definitions

* `lindbladian`: general GKSL/Lindblad master-equation generator $\mathcal{L}[\rho]$
  (Eq. `\label{lind}`, `main.tex:192-196`).
* `pqcPauliHamiltonian`: Pauli Hamiltonian $H_p = \sum_k \lambda_k P_k$ (`main.tex:197`).
* `pqcJumpOp`, `pqcLindbladian`, `pqcLindbladSuperOp`, `pqcLindbladEvolve`: block-diagonal Pauli
  jump operators $F_k = \mathrm{diag}(P_{1,k}, P_{2,k})$ for $-P_k$ and the exact Lindblad
  semigroup $\rho_{S,t} = e^{t \mathcal{L}}[\rho_{S,0}]$.

## Main results

* `isDensityMatrix_pqcLindbladEvolve`: for $\lambda_k \ge 0$ and $t \ge 0$, the PQC Lindblad
  semigroup preserves density matrices (CPTP).
* `hasDerivAt_pqcMap_of_lindblad`, `pqcMap_pqcLindbladEvolve`: exact imaginary-time evolution
  (Eq. `\label{ite}`, `main.tex:201-203`),
  $\frac{d}{dt}|\psi_{S,t}\rangle = (-H_p - (\sum_k \lambda_k) I)|\psi_{S,t}\rangle$.
* `norm_pqcMap_pqcLindbladEvolve_le`, `tendsto_pqcMap_frustrated`: exponential decay and total
  off-diagonal decoherence when $H_p \ge E_0 I$ with $E_0 > -\sum_k \lambda_k$ (`main.tex:205`).
-/

public section

namespace Papers.arxiv_2412_03109

open Matrix Finset Filter Cslib.Quantum Cslib.BitString
open scoped Kronecker ComplexOrder Topology

/-! ### Diamond-free Banach-algebra bridge for complex matrix exponentials -/

private noncomputable def toEndCLM {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℂ ≃ₐ[ℝ] ((ι → ℂ) →L[ℂ] (ι → ℂ)) where
  toFun A := (Matrix.toLin' A).toContinuousLinearMap
  invFun T := LinearMap.toMatrix' T.toLinearMap
  left_inv A := by
    change LinearMap.toMatrix' (Matrix.toLin' A) = A
    exact LinearMap.toMatrix'_toLin' A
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
    change (Matrix.toLin' (algebraMap ℝ (Matrix ι ι ℂ) c) x) i =
      (algebraMap ℝ ((ι → ℂ) →L[ℂ] (ι → ℂ)) c x) i
    simp [Algebra.algebraMap_eq_smul_one, smul_mulVec, Complex.real_smul]

private lemma toEndCLM_apply_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (i j : ι) :
    toEndCLM A (Pi.single j 1) i = A i j := by
  change (A *ᵥ Pi.single j 1) i = A i j
  rw [Matrix.mulVec_single_one]
  rfl

private lemma toEndCLM_symm_continuous {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Continuous (toEndCLM (ι := ι)).symm := by
  refine continuous_matrix fun i j => ?_
  have h : (fun T : (ι → ℂ) →L[ℂ] (ι → ℂ) => (toEndCLM (ι := ι)).symm T i j) =
      fun T => T (Pi.single j 1) i := by
    funext T
    rw [← toEndCLM_apply_single ((toEndCLM (ι := ι)).symm T) i j, AlgEquiv.apply_symm_apply]
  rw [h]
  exact (continuous_apply i).comp
    (ContinuousLinearMap.apply ℂ (ι → ℂ) (Pi.single j 1)).continuous

private lemma toEndCLM_map_exp {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    toEndCLM (NormedSpace.exp A) = NormedSpace.exp (toEndCLM A) := by
  rw [NormedSpace.exp_eq_tsum ℝ, NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  have hsum_end : Summable (fun k : ℕ => ((k.factorial : ℝ)⁻¹ : ℝ) • (toEndCLM A) ^ k) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_summable (𝕂 := ℝ) (toEndCLM A)
  have hhas_mat : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹ : ℝ) • A ^ k)
      ((toEndCLM (ι := ι)).symm (∑' k : ℕ, ((k.factorial : ℝ)⁻¹ : ℝ) • (toEndCLM A) ^ k)) := by
    have h := hsum_end.hasSum.map (toEndCLM (ι := ι)).symm.toAddMonoidHom toEndCLM_symm_continuous
    simpa [Function.comp_def, map_smul, map_pow] using h
  rw [hhas_mat.tsum_eq, AlgEquiv.apply_symm_apply]

/-- Power-series convergence for the complex matrix exponential in the product topology. -/
theorem matrix_expSeries_hasSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    HasSum (fun r : ℕ => ((r.factorial : ℝ)⁻¹ : ℝ) • A ^ r) (NormedSpace.exp A) := by
  have hsum_end : HasSum (fun r : ℕ => ((r.factorial : ℝ)⁻¹ : ℝ) • (toEndCLM A) ^ r)
      (NormedSpace.exp (toEndCLM A)) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (toEndCLM A)
  have h := hsum_end.map (toEndCLM (ι := ι)).symm.toAddMonoidHom toEndCLM_symm_continuous
  rw [← toEndCLM_map_exp] at h
  simpa [Function.comp_def, map_smul, map_pow, AlgEquiv.symm_apply_apply] using h

private theorem hasDerivAt_matrix_exp_smul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (t : ℝ) (i j : ι) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp (u • A) i j)
      ((A * NormedSpace.exp (t • A)) i j) t := by
  let evalIJ : ((ι → ℂ) →L[ℂ] (ι → ℂ)) →L[ℝ] ℂ :=
    ((ContinuousLinearMap.proj (R := ℂ) i).comp
      (ContinuousLinearMap.apply ℂ (ι → ℂ) (Pi.single j 1))).restrictScalars ℝ
  have hderiv_end :
      HasDerivAt (fun u : ℝ => NormedSpace.exp (u • toEndCLM A))
        (toEndCLM A * NormedSpace.exp (t • toEndCLM A)) t :=
    hasDerivAt_exp_smul_const' (toEndCLM A) t
  have hcomp := evalIJ.hasFDerivAt.comp_hasDerivAt t hderiv_end
  have hfun : (evalIJ ∘ fun u : ℝ => NormedSpace.exp (u • toEndCLM A)) =
      fun u : ℝ => NormedSpace.exp (u • A) i j := by
    funext u
    change (NormedSpace.exp (u • toEndCLM A)) (Pi.single j 1) i = NormedSpace.exp (u • A) i j
    rw [← map_smul, ← toEndCLM_map_exp, toEndCLM_apply_single]
  have hval : evalIJ (toEndCLM A * NormedSpace.exp (t • toEndCLM A)) =
      (A * NormedSpace.exp (t • A)) i j := by
    change (toEndCLM A * NormedSpace.exp (t • toEndCLM A)) (Pi.single j 1) i =
      (A * NormedSpace.exp (t • A)) i j
    rw [← map_smul, ← toEndCLM_map_exp, ← map_mul, toEndCLM_apply_single]
  rwa [hfun, hval] at hcomp

private theorem matrix_exp_real_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℝ) :
    NormedSpace.exp (c • (1 : Matrix ι ι ℂ)) = (Real.exp c : ℝ) • (1 : Matrix ι ι ℂ) := by
  have hdiag : c • (1 : Matrix ι ι ℂ) = Matrix.diagonal (fun _ : ι => (c : ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij, Complex.real_smul]
  have hdiag_exp : (Real.exp c : ℝ) • (1 : Matrix ι ι ℂ) =
      Matrix.diagonal (fun _ : ι => (Real.exp c : ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij, Complex.real_smul]
  rw [hdiag, Matrix.exp_diagonal, hdiag_exp]
  congr 1
  ext i
  rw [NormedSpace.exp_eq_tsum ℝ, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  have hreal : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹ : ℝ) • c ^ k)
      (∑' k : ℕ, ((k.factorial : ℝ)⁻¹ : ℝ) • c ^ k) := by
    refine Summable.hasSum ?_
    simpa [smul_eq_mul, div_eq_inv_mul] using Real.summable_pow_div_factorial c
  have hc : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹ : ℝ) • (c : ℂ) ^ k)
      ((∑' k : ℕ, ((k.factorial : ℝ)⁻¹ : ℝ) • c ^ k : ℝ) : ℂ) := by
    have h := hreal.map Complex.ofRealCLM.toAddMonoidHom Complex.ofRealCLM.continuous
    refine h.congr_fun fun k => ?_
    simp [Complex.real_smul]
  have hsum : Summable (fun k : ℕ => ((k.factorial : ℝ)⁻¹ : ℝ) • (fun _ : ι => (c : ℂ)) ^ k) :=
    Pi.summable.mpr fun _ => hc.summable
  rw [Pi.tsum_apply hsum]
  exact hc.tsum_eq

/-! ### General Lindbladian (`\label{lind}`, `main.tex:192-196`) -/

/-- General GKSL / Lindblad generator (Eq. `\label{lind}`, `main.tex:192-196`):
$$\mathcal{L}[\rho] = -i[H, \rho] + \sum_k \lambda_k \Big(F_k \rho F_k^\dagger -
\tfrac{1}{2}\{\rho, F_k^\dagger F_k\}\Big).$$
-/
noncomputable def lindbladian {ι : Type*} [Fintype ι]
    (H : Matrix ι ι ℂ) {m : ℕ} (lam : Fin m → ℝ) (F : Fin m → Matrix ι ι ℂ)
    (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (-Complex.I) • (H * ρ - ρ * H) +
    ∑ k : Fin m, (lam k : ℂ) •
      (F k * ρ * (F k)ᴴ - (2⁻¹ : ℂ) • (ρ * ((F k)ᴴ * F k) + ((F k)ᴴ * F k) * ρ))

theorem lindbladian_trace_zero {ι : Type*} [Fintype ι]
    (H : Matrix ι ι ℂ) {m : ℕ} (lam : Fin m → ℝ) (F : Fin m → Matrix ι ι ℂ)
    (ρ : Matrix ι ι ℂ) :
    (lindbladian H lam F ρ).trace = 0 := by
  simp only [lindbladian, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_sum,
    smul_eq_mul]
  rw [Matrix.trace_mul_comm H ρ, sub_self, mul_zero, zero_add]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm ρ ((F k)ᴴ * F k)]
  ring

theorem lindbladian_unitary_jumps {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (lam : Fin m → ℝ) (F : Fin m → Matrix ι ι ℂ)
    (hF : ∀ k, (F k)ᴴ * F k = 1) (ρ : Matrix ι ι ℂ) :
    lindbladian 0 lam F ρ = ∑ k : Fin m, (lam k : ℂ) • (F k * ρ * (F k)ᴴ - ρ) := by
  simp only [lindbladian, Matrix.zero_mul, Matrix.mul_zero, sub_self, smul_zero, zero_add]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hF k, Matrix.mul_one, Matrix.one_mul, ← two_smul ℂ ρ, smul_smul]
  norm_num

/-! ### PQC Pauli Hamiltonian and Lindbladian (`main.tex:197-203`) -/

/-- Pauli Hamiltonian $H_p = \sum_{k=1}^m \lambda_k P_k$ (`main.tex:197`). -/
noncomputable def pqcPauliHamiltonian {n m : ℕ} (lam : Fin m → ℝ) (P : Fin m → SignedPauli n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ k : Fin m, (lam k : ℂ) • (P k).matrix

theorem pqcPauliHamiltonian_eq_sum {n m : ℕ} (lam : Fin m → ℝ) (P : Fin m → SignedPauli n) :
    pqcPauliHamiltonian lam P = ∑ k : Fin m, (lam k : ℂ) • (P k).matrix := by
  rfl

theorem pqcPauliHamiltonian_isHermitian {n m : ℕ} (lam : Fin m → ℝ)
    (P : Fin m → SignedPauli n) :
    (pqcPauliHamiltonian lam P).IsHermitian := by
  rw [IsHermitian, pqcPauliHamiltonian, conjTranspose_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (P k).matrix_isHermitian.eq]

/-- Block-diagonal Pauli jump operator $F_k = \mathrm{diag}(P_{1,k}, P_{2,k})$ corresponding to
$-P_k$ (`main.tex:197-200`). -/
noncomputable def pqcJumpOp {n : ℕ} (P : SignedPauli n) :
    Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ :=
  blockDiag P.neg.leftOp P.neg.rightOp

theorem pqcJumpOp_eq_blockDiag {n : ℕ} (P : SignedPauli n) :
    pqcJumpOp P = blockDiag P.neg.leftOp P.neg.rightOp := by
  rfl

theorem pqcJumpOp_isHermitian {n : ℕ} (P : SignedPauli n) : (pqcJumpOp P).IsHermitian := by
  rw [IsHermitian, pqcJumpOp, blockDiag_conjTranspose, P.neg.leftOp_isHermitian.eq,
    P.neg.rightOp_isHermitian.eq]

theorem pqcJumpOp_conjTranspose_mul {n : ℕ} (P : SignedPauli n) :
    (pqcJumpOp P)ᴴ * pqcJumpOp P = 1 := by
  rw [pqcJumpOp, blockDiag_conjTranspose, blockDiag_mul_blockDiag, P.neg.leftOp_conjTranspose_mul,
    P.neg.rightOp_conjTranspose_mul, blockDiag_one]

/-- Exact CBE condition (`main.tex:200`):
$U_B^{\otimes n} (P_{1,k} \otimes P_{2,k}^*) U_B^{\dagger \otimes n} = -I_n \otimes P_k$. -/
theorem pqcJumpOp_cbe_identity {n : ℕ} (P : SignedPauli n) :
    bellCircuit n * (P.neg.leftOp ⊗ₖ entryConj P.neg.rightOp) * (bellCircuit n)ᴴ =
      (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ⊗ₖ (-P.matrix) := by
  rw [P.neg.leftOp_kronecker_entryConj_rightOp, P.matrix_neg, pqcTargetOp_eq_mul,
    ← Matrix.mul_assoc (bellCircuit n), ← Matrix.mul_assoc (bellCircuit n),
    bellCircuit_mul_conjTranspose, Matrix.one_mul, Matrix.mul_assoc,
    bellCircuit_mul_conjTranspose, Matrix.mul_one]

/-- The PQC Lindbladian with $H = 0$ and jump operators `pqcJumpOp (P k)` (`main.tex:197-200`). -/
noncomputable def pqcLindbladian {n m : ℕ} (lam : Fin m → ℝ) (P : Fin m → SignedPauli n)
    (ρ : Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ) :
    Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ :=
  lindbladian 0 lam (fun k => pqcJumpOp (P k)) ρ

theorem pqcLindbladian_eq_sum {n m : ℕ} (lam : Fin m → ℝ) (P : Fin m → SignedPauli n)
    (ρ : Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ) :
    pqcLindbladian lam P ρ =
      ∑ k : Fin m, (lam k : ℂ) • (pqcJumpOp (P k) * ρ * (pqcJumpOp (P k))ᴴ - ρ) :=
  lindbladian_unitary_jumps lam (fun k => pqcJumpOp (P k))
    (fun k => pqcJumpOp_conjTranspose_mul (P k)) ρ

private theorem vectorize_conj_eq {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    (vectorize (A * ρ * Bᴴ)).ofLp = (A ⊗ₖ entryConj B) *ᵥ (vectorize ρ).ofLp := by
  funext ⟨p, q⟩
  simp only [vectorize_apply, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
    entryConj_apply, Matrix.mul_apply, conjTranspose_apply]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring

/-- Action of a single signed Pauli jump on any matrix $S$ under `pqcMap` (`main.tex:200`):
$\mathcal{PQC}[P_1 S P_2^\dagger] = P \, \mathcal{PQC}[S]$. -/
theorem pqcMap_signedPauli_conj {n : ℕ} (P : SignedPauli n)
    (S : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    pqcMap (P.leftOp * S * P.rightOpᴴ) =
      WithLp.toLp 2 (P.matrix *ᵥ (pqcMap S).ofLp) := by
  have hsz : signVal (0 : Bool) = 1 := signVal_false
  have hpqc_eq (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (b : Fin n → Bool) :
      (pqcMap M).ofLp b = (bellCircuit n *ᵥ (vectorize M).ofLp) (0, b) := by
    rw [pqcMap_apply, bellCircuit_mulVec]
    simp only [vectorize_apply, dotProduct_zero, hsz, Complex.ofReal_one, one_mul]
  ext b
  rw [hpqc_eq]
  have hbell : bellCircuit n *ᵥ (vectorize (P.leftOp * S * P.rightOpᴴ)).ofLp =
      ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ⊗ₖ P.matrix) *ᵥ
        (bellCircuit n *ᵥ (vectorize S).ofLp) := by
    rw [vectorize_conj_eq, mulVec_mulVec, mulVec_mulVec, P.leftOp_kronecker_entryConj_rightOp,
      pqcTargetOp_eq_mul, ← Matrix.mul_assoc (bellCircuit n), ← Matrix.mul_assoc (bellCircuit n),
      bellCircuit_mul_conjTranspose, Matrix.one_mul]
  rw [hbell]
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (0 : Fin n → Bool) (fun c _ hc => by
    exact Finset.sum_eq_zero fun d _ => by simp [Ne.symm hc]) (by simp)]
  simp only [↓reduceIte, one_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [hpqc_eq]
  simp only [mulVec, dotProduct, Fintype.sum_prod_type]

/-- Exact action of `pqcLindbladian` on the encoded state `pqcMap (upperRightBlock ρ)`:
$$\mathcal{PQC}[(\mathcal{L}[\rho])_{01}] = \big(-H_p - (\textstyle\sum_k \lambda_k) I\big)
\mathcal{PQC}[\rho_{01}].$$
-/
theorem pqcMap_upperRightBlock_pqcLindbladian {n m : ℕ} (lam : Fin m → ℝ)
    (P : Fin m → SignedPauli n)
    (ρ : Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ) :
    pqcMap (upperRightBlock (pqcLindbladian lam P ρ)) =
      WithLp.toLp 2
        ((-pqcPauliHamiltonian lam P - ((∑ k : Fin m, lam k : ℝ) : ℂ) •
            (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) *ᵥ
          (pqcMap (upperRightBlock ρ)).ofLp) := by
  have hur : upperRightBlock (pqcLindbladian lam P ρ) =
      ∑ k : Fin m, (lam k : ℂ) •
        ((P k).neg.leftOp * upperRightBlock ρ * (P k).neg.rightOpᴴ - upperRightBlock ρ) := by
    ext y z
    rw [pqcLindbladian_eq_sum]
    simp only [upperRightBlock_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 2
    have h := upperRightBlock_blockDiag_mul_conjTranspose
      (P k).neg.leftOp (P k).neg.rightOp ρ
    rw [pqcJumpOp_eq_blockDiag]
    simpa [upperRightBlock_apply] using congrFun (congrFun h y) z
  have hpqc_sub (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
      pqcMap (A - B) = pqcMap A - pqcMap B := by
    rw [sub_eq_add_neg, pqcMap_add, ← neg_one_smul ℂ B, pqcMap_smul, neg_one_smul, ← sub_eq_add_neg]
  rw [hur, pqcMap_sum]
  ext b
  simp only [WithLp.ofLp_sum, Finset.sum_apply, pqcMap_smul, hpqc_sub, WithLp.ofLp_smul,
    WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, pqcMap_signedPauli_conj,
    SignedPauli.matrix_neg]
  rw [sub_mulVec, neg_mulVec, smul_mulVec, one_mulVec, pqcPauliHamiltonian, sum_mulVec,
    Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum,
    Finset.sum_apply, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_mulVec, neg_mulVec, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  ring

/-! ### Superoperator exponential and CPTP semigroup (`main.tex:192-203`) -/

/-- Vectorized superoperator matrix for `pqcLindbladian lam P`:
$\mathrm{vec}(\mathcal{L}[\rho]) = \hat{\mathcal{L}}\,\mathrm{vec}(\rho)$. -/
noncomputable def pqcLindbladSuperOp {n m : ℕ} (lam : Fin m → ℝ) (P : Fin m → SignedPauli n) :
    Matrix ((Bool × (Fin n → Bool)) × (Bool × (Fin n → Bool)))
      ((Bool × (Fin n → Bool)) × (Bool × (Fin n → Bool))) ℂ :=
  ∑ k : Fin m, (lam k : ℂ) •
    (pqcJumpOp (P k) ⊗ₖ entryConj (pqcJumpOp (P k)) - 1)

theorem vectorize_pqcLindbladian {n m : ℕ} (lam : Fin m → ℝ) (P : Fin m → SignedPauli n)
    (ρ : Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ) :
    (vectorize (pqcLindbladian lam P ρ)).ofLp =
      pqcLindbladSuperOp lam P *ᵥ (vectorize ρ).ofLp := by
  funext ⟨p, q⟩
  rw [vectorize_apply, pqcLindbladian_eq_sum, pqcLindbladSuperOp, sum_mulVec, Finset.sum_apply,
    Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_apply, Matrix.sub_apply, smul_mulVec, sub_mulVec, one_mulVec, Pi.smul_apply,
    Pi.sub_apply, ← vectorize_conj_eq (pqcJumpOp (P k)) (pqcJumpOp (P k)) ρ, vectorize_apply,
    vectorize_apply]

/-- Exact solution $\rho_{S,t} = e^{t \mathcal{L}}[\rho_{S,0}]$ of the PQC Lindblad master
equation (`main.tex:192-203`). -/
noncomputable def pqcLindbladEvolve {n m : ℕ} (lam : Fin m → ℝ) (P : Fin m → SignedPauli n)
    (t : ℝ) (ρ₀ : Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ) :
    Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ :=
  matrixize (WithLp.toLp 2 (NormedSpace.exp (t • pqcLindbladSuperOp lam P) *ᵥ (vectorize ρ₀).ofLp))

theorem pqcLindbladEvolve_zero {n m : ℕ} (lam : Fin m → ℝ) (P : Fin m → SignedPauli n)
    (ρ₀ : Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ) :
    pqcLindbladEvolve lam P 0 ρ₀ = ρ₀ := by
  ext p q
  simp [pqcLindbladEvolve, NormedSpace.exp_zero, matrixize_apply, vectorize_apply]

/-- `pqcLindbladEvolve` satisfies the Lindblad ODE
$\frac{d\rho_{S,t}}{dt} = \mathcal{L}[\rho_{S,t}]$ entrywise for every $t \in \mathbb{R}$. -/
theorem hasDerivAt_pqcLindbladEvolve_apply {n m : ℕ} (lam : Fin m → ℝ) (P : Fin m → SignedPauli n)
    (ρ₀ : Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ) (t : ℝ)
    (p q : Bool × (Fin n → Bool)) :
    HasDerivAt (fun u : ℝ => pqcLindbladEvolve lam P u ρ₀ p q)
      (pqcLindbladian lam P (pqcLindbladEvolve lam P t ρ₀) p q) t := by
  have hsum :
      HasDerivAt
        (fun u : ℝ => ∑ r, NormedSpace.exp (u • pqcLindbladSuperOp lam P) (p, q) r *
          (vectorize ρ₀).ofLp r)
        (∑ r, (pqcLindbladSuperOp lam P *
          NormedSpace.exp (t • pqcLindbladSuperOp lam P)) (p, q) r *
          (vectorize ρ₀).ofLp r) t := by
    refine HasDerivAt.fun_sum fun r _ => ?_
    exact (hasDerivAt_matrix_exp_smul_apply (pqcLindbladSuperOp lam P) t (p, q) r).mul_const _
  have hfun : (fun u : ℝ => pqcLindbladEvolve lam P u ρ₀ p q) =
      fun u : ℝ => ∑ r, NormedSpace.exp (u • pqcLindbladSuperOp lam P) (p, q) r *
        (vectorize ρ₀).ofLp r := by
    funext u
    rw [pqcLindbladEvolve, matrixize_apply]
    rfl
  have hrhs :
      (∑ r, (pqcLindbladSuperOp lam P *
          NormedSpace.exp (t • pqcLindbladSuperOp lam P)) (p, q) r *
          (vectorize ρ₀).ofLp r) =
        pqcLindbladian lam P (pqcLindbladEvolve lam P t ρ₀) p q := by
    have hv := congrFun (vectorize_pqcLindbladian lam P (pqcLindbladEvolve lam P t ρ₀)) (p, q)
    rw [vectorize_apply] at hv
    have hve : (vectorize (pqcLindbladEvolve lam P t ρ₀)).ofLp =
        NormedSpace.exp (t • pqcLindbladSuperOp lam P) *ᵥ (vectorize ρ₀).ofLp := by
      funext ⟨_, _⟩
      rw [vectorize_apply, pqcLindbladEvolve, matrixize_apply]
    rw [hve, mulVec_mulVec] at hv
    exact hv.symm
  rw [hfun, ← hrhs]
  exact hsum

/-- **Imaginary-time evolution ODE** (Eq. `\label{ite}`, `main.tex:201-203`):
for any differentiable density-matrix trajectory $\rho(t)$ solving the PQC Lindblad master
equation $\dot{\rho}(t) = \mathcal{L}[\rho(t)]$, its Pauli-encoded state
$|\psi_{S,t}\rangle = \mathcal{PQC}[\rho(t)_{01}]$ obeys
$$\frac{d}{dt}|\psi_{S,t}\rangle = \big(-H_p - (\textstyle\sum_k \lambda_k) I\big)
|\psi_{S,t}\rangle.$$
-/
theorem hasDerivAt_pqcMap_of_lindblad {n m : ℕ} (lam : Fin m → ℝ) (P : Fin m → SignedPauli n)
    {ρ : ℝ → Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ} {t : ℝ}
    (hode : ∀ p q, HasDerivAt (fun u => ρ u p q) (pqcLindbladian lam P (ρ t) p q) t) :
    HasDerivAt (fun u : ℝ => pqcMap (upperRightBlock (ρ u)))
      (WithLp.toLp 2
        ((-pqcPauliHamiltonian lam P - ((∑ k : Fin m, lam k : ℝ) : ℂ) •
            (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) *ᵥ
          (pqcMap (upperRightBlock (ρ t))).ofLp)) t := by
  rw [← pqcMap_upperRightBlock_pqcLindbladian lam P (ρ t)]
  have hpi :
      HasDerivAt (fun u : ℝ => (pqcMap (upperRightBlock (ρ u))).ofLp)
        (pqcMap (upperRightBlock (pqcLindbladian lam P (ρ t)))).ofLp t := by
    have hpi_eq :
        ContinuousLinearMap.toSpanSingleton ℝ
            (pqcMap (upperRightBlock (pqcLindbladian lam P (ρ t)))).ofLp =
          ContinuousLinearMap.pi fun b =>
            ContinuousLinearMap.toSpanSingleton ℝ
              ((pqcMap (upperRightBlock (pqcLindbladian lam P (ρ t)))).ofLp b) := by
      ext c; rfl
    rw [hasDerivAt_iff_hasFDerivAt, hpi_eq, hasFDerivAt_pi]
    intro b
    have hfn : (fun u : ℝ => (pqcMap (upperRightBlock (ρ u))).ofLp b) =
        fun u => (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) *
          ∑ c : Fin n → Bool, ρ u (false, c) (true, b + c) := by
      funext u
      simp only [pqcMap_apply, upperRightBlock_apply]
    have hval : (pqcMap (upperRightBlock (pqcLindbladian lam P (ρ t)))).ofLp b =
        (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) *
          ∑ c : Fin n → Bool, pqcLindbladian lam P (ρ t) (false, c) (true, b + c) := by
      simp only [pqcMap_apply, upperRightBlock_apply]
    have hb : HasDerivAt (fun u : ℝ => (pqcMap (upperRightBlock (ρ u))).ofLp b)
        ((pqcMap (upperRightBlock (pqcLindbladian lam P (ρ t)))).ofLp b) t := by
      rw [hfn, hval]
      exact (HasDerivAt.fun_sum fun c _ => hode (false, c) (true, b + c)).const_mul _
    exact hasDerivAt_iff_hasFDerivAt.mp hb
  exact ((EuclideanSpace.equiv (Fin n → Bool)
    ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars
    ℝ).hasFDerivAt.comp_hasDerivAt t hpi

private theorem pqcMap_upperRightBlock_iterate_pqcLindbladian {n m : ℕ}
    (lam : Fin m → ℝ) (P : Fin m → SignedPauli n)
    (ρ₀ : Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ) :
    ∀ r : ℕ,
      (pqcMap (upperRightBlock (matrixize (WithLp.toLp 2
        ((pqcLindbladSuperOp lam P ^ r) *ᵥ (vectorize ρ₀).ofLp))))).ofLp =
      ((-pqcPauliHamiltonian lam P - ((∑ k : Fin m, lam k : ℝ) : ℂ) •
          (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) ^ r) *ᵥ
        (pqcMap (upperRightBlock ρ₀)).ofLp := by
  intro r
  induction r with
  | zero =>
    simp [pow_zero, one_mulVec]
  | succ r ih =>
    rw [pow_succ', pow_succ', ← mulVec_mulVec, ← mulVec_mulVec]
    set ρr := matrixize (WithLp.toLp 2
      ((pqcLindbladSuperOp lam P ^ r) *ᵥ (vectorize ρ₀).ofLp))
    have hvr : (vectorize ρr).ofLp = (pqcLindbladSuperOp lam P ^ r) *ᵥ (vectorize ρ₀).ofLp := by
      funext ⟨_, _⟩
      rw [vectorize_apply]
      dsimp only [ρr]
      rw [matrixize_apply]
    rw [← hvr, ← vectorize_pqcLindbladian lam P ρr, matrixize_vectorize,
      pqcMap_upperRightBlock_pqcLindbladian, ih]

/-- Closed-form imaginary-time evolution under `pqcLindbladEvolve` (Eq. `\label{ite}`,
`main.tex:201-203`):
$$\mathcal{PQC}[(\rho_{S,t})_{01}] = \exp\!\big(t(-H_p - (\textstyle\sum_k \lambda_k) I)\big)
\mathcal{PQC}[(\rho_{S,0})_{01}].$$
-/
theorem pqcMap_pqcLindbladEvolve {n m : ℕ} (lam : Fin m → ℝ) (P : Fin m → SignedPauli n)
    (t : ℝ) (ρ₀ : Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ) :
    pqcMap (upperRightBlock (pqcLindbladEvolve lam P t ρ₀)) =
      WithLp.toLp 2
        (NormedSpace.exp (t • (-pqcPauliHamiltonian lam P - ((∑ k : Fin m, lam k : ℝ) : ℂ) •
            (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))) *ᵥ
          (pqcMap (upperRightBlock ρ₀)).ofLp) := by
  let G : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
    -pqcPauliHamiltonian lam P - ((∑ k : Fin m, lam k : ℝ) : ℂ) • 1
  let L := pqcLindbladSuperOp lam P
  have hL_sum := matrix_expSeries_hasSum (t • L)
  have hG_sum := matrix_expSeries_hasSum (t • G)
  ext b
  let ι := Bool × (Fin n → Bool)
  let evalL : Matrix (ι × ι) (ι × ι) ℂ →+ ℂ :=
    { toFun := fun M => (pqcMap (upperRightBlock (matrixize (WithLp.toLp 2
        (M *ᵥ (vectorize ρ₀).ofLp))))).ofLp b
      map_zero' := by
        simp only [zero_mulVec, pqcMap_apply, upperRightBlock_apply, matrixize_apply,
          Pi.zero_apply, Finset.sum_const_zero, mul_zero]
      map_add' := fun M N => by
        simp only [pqcMap_apply, upperRightBlock_apply, matrixize_apply, add_mulVec, Pi.add_apply,
          Finset.sum_add_distrib, mul_add] }
  have hevalL_cont : Continuous evalL := by
    have heq : (evalL : Matrix (ι × ι) (ι × ι) ℂ → ℂ) =
        fun M => (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) *
          ∑ c : Fin n → Bool,
            ∑ y : ι × ι, M ((false, c), (true, b + c)) y * (vectorize ρ₀).ofLp y := by
      funext M
      simp only [evalL, AddMonoidHom.coe_mk, ZeroHom.coe_mk, pqcMap_apply, upperRightBlock_apply,
        matrixize_apply, mulVec, dotProduct]
    rw [heq]
    fun_prop
  let evalG : Matrix (Fin n → Bool) (Fin n → Bool) ℂ →+ ℂ :=
    { toFun := fun M => (M *ᵥ (pqcMap (upperRightBlock ρ₀)).ofLp) b
      map_zero' := by simp
      map_add' := fun M N => by rw [add_mulVec, Pi.add_apply] }
  have hevalG_cont : Continuous evalG := by
    change Continuous fun M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ =>
      ∑ x : Fin n → Bool, M b x * (pqcMap (upperRightBlock ρ₀)).ofLp x
    fun_prop
  have h1 := hL_sum.map evalL hevalL_cont
  have h2 := hG_sum.map evalG hevalG_cont
  have hterm (r : ℕ) :
      evalL (((r.factorial : ℝ)⁻¹ : ℝ) • (t • L) ^ r) =
        evalG (((r.factorial : ℝ)⁻¹ : ℝ) • (t • G) ^ r) := by
    have hsmulL (c : ℝ) (M : Matrix (ι × ι) (ι × ι) ℂ) : evalL (c • M) = c • evalL M := by
      simp only [evalL, AddMonoidHom.coe_mk, ZeroHom.coe_mk, pqcMap_apply, upperRightBlock_apply,
        matrixize_apply, smul_mulVec, Pi.smul_apply, Complex.real_smul, ← Finset.mul_sum]
      ring
    have hsmulG (c : ℝ) (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
        evalG (c • M) = c • evalG M := by
      simp [evalG, smul_mulVec, Complex.real_smul]
    rw [smul_pow, smul_pow, hsmulL, hsmulL, hsmulG, hsmulG]
    congr 2
    exact congrFun (pqcMap_upperRightBlock_iterate_pqcLindbladian lam P ρ₀ r) b
  simp_rw [Function.comp_def, hterm] at h1
  exact h1.unique h2

/-- CPTP / density-matrix preservation of `pqcLindbladEvolve` for $\lambda_k \ge 0$ and
$t \ge 0$. -/
theorem isDensityMatrix_pqcLindbladEvolve {n m : ℕ} (lam : Fin m → ℝ)
    (hlam : ∀ k, 0 ≤ lam k) (P : Fin m → SignedPauli n)
    {t : ℝ} (ht : 0 ≤ t)
    {ρ₀ : Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ}
    (hρ₀ : IsDensityMatrix ρ₀) :
    IsDensityMatrix (pqcLindbladEvolve lam P t ρ₀) := by
  let ι := Bool × (Fin n → Bool)
  let Λ : ℝ := ∑ k : Fin m, lam k
  have hΛ : 0 ≤ Λ := Finset.sum_nonneg fun k _ => hlam k
  let MPhi : Matrix (ι × ι) (ι × ι) ℂ :=
    ∑ k : Fin m, (lam k : ℂ) • (pqcJumpOp (P k) ⊗ₖ entryConj (pqcJumpOp (P k)))
  let Phi : Matrix ι ι ℂ → Matrix ι ι ℂ :=
    fun ρ => ∑ k : Fin m, (lam k : ℂ) • (pqcJumpOp (P k) * ρ * (pqcJumpOp (P k))ᴴ)
  have hPhi_vec (ρ : Matrix ι ι ℂ) : (vectorize (Phi ρ)).ofLp = MPhi *ᵥ (vectorize ρ).ofLp := by
    funext ⟨p, q⟩
    simp only [vectorize_apply, Phi, MPhi, sum_mulVec, Finset.sum_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_apply, smul_mulVec, Pi.smul_apply,
      ← vectorize_conj_eq (pqcJumpOp (P k)) (pqcJumpOp (P k)) ρ, vectorize_apply]
  have hPhi_iter (r : ℕ) :
      matrixize (WithLp.toLp 2 ((MPhi ^ r) *ᵥ (vectorize ρ₀).ofLp)) = Phi^[r] ρ₀ := by
    induction r with
    | zero => ext _ _; simp [pow_zero, one_mulVec, matrixize_apply, vectorize_apply]
    | succ r ih =>
      rw [pow_succ', ← mulVec_mulVec, Function.iterate_succ_apply']
      set ρr := matrixize (WithLp.toLp 2 ((MPhi ^ r) *ᵥ (vectorize ρ₀).ofLp))
      have hv : (vectorize ρr).ofLp = (MPhi ^ r) *ᵥ (vectorize ρ₀).ofLp := by
        funext ⟨_, _⟩
        rw [vectorize_apply]
        dsimp only [ρr]
        rw [matrixize_apply]
      rw [← hv, ← hPhi_vec ρr, matrixize_vectorize, ← ih]
  have hPhi_psd (r : ℕ) : (Phi^[r] ρ₀).PosSemidef := by
    induction r with
    | zero => exact hρ₀.posSemidef
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      refine Matrix.posSemidef_sum _ fun k _ => ?_
      have h1 : (lam k : ℂ) • (pqcJumpOp (P k) * Phi^[r] ρ₀ * (pqcJumpOp (P k))ᴴ) =
          (lam k : ℝ) • (pqcJumpOp (P k) * Phi^[r] ρ₀ * (pqcJumpOp (P k))ᴴ) := by
        ext _ _; simp [Complex.real_smul]
      rw [h1]
      exact (ih.mul_mul_conjTranspose_same (pqcJumpOp (P k))).smul (hlam k)
  have hPhi_trace (r : ℕ) : (Phi^[r] ρ₀).trace = (Λ : ℂ) ^ r := by
    induction r with
    | zero => simpa using hρ₀.trace_eq_one
    | succ r ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      change (∑ k : Fin m, (lam k : ℂ) •
        (pqcJumpOp (P k) * Phi^[r] ρ₀ * (pqcJumpOp (P k))ᴴ)).trace = (Λ : ℂ) * (Λ : ℂ) ^ r
      simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
      have hterm (k : Fin m) :
          (pqcJumpOp (P k) * Phi^[r] ρ₀ * (pqcJumpOp (P k))ᴴ).trace = (Phi^[r] ρ₀).trace := by
        rw [Matrix.trace_mul_cycle, pqcJumpOp_conjTranspose_mul, Matrix.one_mul]
      simp_rw [hterm]
      rw [ih, ← Finset.sum_mul, ← Complex.ofReal_sum]
  have hL_split :
      pqcLindbladSuperOp lam P = MPhi + (-(Λ : ℂ)) • (1 : Matrix (ι × ι) (ι × ι) ℂ) := by
    ext p q
    simp only [pqcLindbladSuperOp, MPhi, Λ, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sub_apply, smul_eq_mul, Complex.ofReal_sum, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul]
    ring
  have hexp_split :
      NormedSpace.exp (t • pqcLindbladSuperOp lam P) =
        (Real.exp (-(t * Λ)) : ℝ) • NormedSpace.exp (t • MPhi) := by
    rw [hL_split, smul_add]
    have hcomm : Commute (t • MPhi) (t • ((-(Λ : ℂ)) • (1 : Matrix (ι × ι) (ι × ι) ℂ))) :=
      (((Commute.one_right MPhi).smul_right (-(Λ : ℂ))).smul_left t).smul_right t
    rw [Matrix.exp_add_of_commute _ _ hcomm]
    have hscalar :
        NormedSpace.exp (t • ((-(Λ : ℂ)) • (1 : Matrix (ι × ι) (ι × ι) ℂ))) =
          (Real.exp (-(t * Λ)) : ℝ) • (1 : Matrix (ι × ι) (ι × ι) ℂ) := by
      have h1 : t • ((-(Λ : ℂ)) • (1 : Matrix (ι × ι) (ι × ι) ℂ)) =
          (-(t * Λ) : ℝ) • (1 : Matrix (ι × ι) (ι × ι) ℂ) := by
        ext _ _; simp [Complex.real_smul]; ring
      rw [h1, matrix_exp_real_smul_one]
    rw [hscalar, Matrix.mul_smul, Matrix.mul_one]
  have hexp_hasSum := matrix_expSeries_hasSum (t • MPhi)
  have hevolve_entry (p q : ι) :
      HasSum (fun r : ℕ => (Real.exp (-(t * Λ)) * (r.factorial : ℝ)⁻¹ * t ^ r) •
          (Phi^[r] ρ₀ p q))
        (pqcLindbladEvolve lam P t ρ₀ p q) := by
    let evalPQ : Matrix (ι × ι) (ι × ι) ℂ →+ ℂ :=
      { toFun := fun M => (Real.exp (-(t * Λ)) : ℝ) • ((M *ᵥ (vectorize ρ₀).ofLp) (p, q))
        map_zero' := by simp
        map_add' := fun M N => by rw [add_mulVec, Pi.add_apply, smul_add] }
    have hevalPQ_cont : Continuous evalPQ := by
      change Continuous fun M : Matrix (ι × ι) (ι × ι) ℂ =>
        (Real.exp (-(t * Λ)) : ℝ) • (∑ y, M (p, q) y * (vectorize ρ₀).ofLp y)
      fun_prop
    have hs := hexp_hasSum.map evalPQ hevalPQ_cont
    have hval : evalPQ (NormedSpace.exp (t • MPhi)) = pqcLindbladEvolve lam P t ρ₀ p q := by
      simp only [evalPQ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, pqcLindbladEvolve, matrixize_apply,
        hexp_split, smul_mulVec, Pi.smul_apply]
    rw [hval] at hs
    refine hs.congr_fun fun r => ?_
    simp only [Function.comp_def, evalPQ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, smul_pow,
      smul_mulVec, Pi.smul_apply, smul_smul, mul_assoc]
    congr 1
    have hiter := congrFun (congrFun (hPhi_iter r) p) q
    simpa [matrixize_apply] using hiter.symm
  refine ⟨Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩, ?_⟩
  · ext p q
    rw [conjTranspose_apply]
    have h1 := (hevolve_entry q p).map Complex.conjCLE.toAddMonoidHom Complex.conjCLE.continuous
    have h2 := hevolve_entry p q
    have hcongr (r : ℕ) :
        (Real.exp (-(t * Λ)) * (r.factorial : ℝ)⁻¹ * t ^ r) • Phi^[r] ρ₀ p q =
          (Complex.conjCLE.toAddMonoidHom ∘ fun k =>
            (Real.exp (-(t * Λ)) * (k.factorial : ℝ)⁻¹ * t ^ k) • Phi^[k] ρ₀ q p) r := by
      symm
      change Complex.conjCLE ((Real.exp (-(t * Λ)) * (r.factorial : ℝ)⁻¹ * t ^ r) •
        Phi^[r] ρ₀ q p) = _
      rw [map_smul]
      congr 1
      have hh := congrFun (congrFun (hPhi_psd r).isHermitian.eq p) q
      simpa [conjTranspose_apply] using hh
    exact (h1.congr_fun hcongr).unique h2
  · intro v
    have hpair (p q : ι) :
        HasSum
          (fun r : ℕ => (Real.exp (-(t * Λ)) * (r.factorial : ℝ)⁻¹ * t ^ r) •
            (star (v p) * (Phi^[r] ρ₀ p q * v q)))
          (star (v p) * (pqcLindbladEvolve lam P t ρ₀ p q * v q)) := by
      have hs := ((hevolve_entry p q).mul_right (v q)).mul_left (star (v p))
      refine hs.congr_fun fun r => ?_
      simp only [Complex.real_smul]
      ring
    have hq_prod := hasSum_sum (s := (Finset.univ : Finset (ι × ι)))
      fun pq _ => hpair pq.1 pq.2
    have hq :
        HasSum (fun r : ℕ => (Real.exp (-(t * Λ)) * (r.factorial : ℝ)⁻¹ * t ^ r) •
            (star v ⬝ᵥ (Phi^[r] ρ₀ *ᵥ v)))
          (star v ⬝ᵥ (pqcLindbladEvolve lam P t ρ₀ *ᵥ v)) := by
      have hlhs (M : Matrix ι ι ℂ) :
          ∑ pq : ι × ι, star (v pq.1) * (M pq.1 pq.2 * v pq.2) = star v ⬝ᵥ (M *ᵥ v) := by
        rw [Fintype.sum_prod_type]
        simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
        rfl
      rw [hlhs] at hq_prod
      refine hq_prod.congr_fun fun r => ?_
      rw [← Finset.smul_sum, hlhs]
    have hre_sum := hq.map Complex.reCLM.toAddMonoidHom Complex.reCLM.continuous
    have him_sum := hq.map Complex.imCLM.toAddMonoidHom Complex.imCLM.continuous
    rw [Complex.le_def]
    refine ⟨?_, ?_⟩
    · change 0 ≤ Complex.reCLM.toAddMonoidHom (star v ⬝ᵥ (pqcLindbladEvolve lam P t ρ₀ *ᵥ v))
      rw [← hre_sum.tsum_eq]
      refine tsum_nonneg fun r => ?_
      have hc : 0 ≤ Real.exp (-(t * Λ)) * (r.factorial : ℝ)⁻¹ * t ^ r := by positivity
      have hge := (Complex.le_def.mp ((hPhi_psd r).dotProduct_mulVec_nonneg v)).1
      change 0 ≤ ((Real.exp (-(t * Λ)) * (r.factorial : ℝ)⁻¹ * t ^ r) •
        (star v ⬝ᵥ (Phi^[r] ρ₀ *ᵥ v))).re
      rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      exact mul_nonneg hc hge
    · change 0 = Complex.imCLM.toAddMonoidHom (star v ⬝ᵥ (pqcLindbladEvolve lam P t ρ₀ *ᵥ v))
      have him_zero : HasSum (fun _ : ℕ => (0 : ℝ)) 0 := hasSum_zero
      refine (him_zero.congr_fun fun r => ?_).unique him_sum
      have him0 := (Complex.le_def.mp ((hPhi_psd r).dotProduct_mulVec_nonneg v)).2
      change ((Real.exp (-(t * Λ)) * (r.factorial : ℝ)⁻¹ * t ^ r) •
        (star v ⬝ᵥ (Phi^[r] ρ₀ *ᵥ v))).im = 0
      rw [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, ← him0, Complex.zero_im, mul_zero]
  · have htr :
        HasSum (fun r : ℕ => (Real.exp (-(t * Λ)) * (r.factorial : ℝ)⁻¹ * t ^ r) •
            (Phi^[r] ρ₀).trace)
          (pqcLindbladEvolve lam P t ρ₀).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Finset.smul_sum]
      exact hasSum_sum fun p _ => hevolve_entry p p
    have htr' :
        HasSum (fun r : ℕ => ((Real.exp (-(t * Λ)) * ((t * Λ) ^ r / (r.factorial : ℝ)) : ℝ) : ℂ))
          (pqcLindbladEvolve lam P t ρ₀).trace := by
      refine htr.congr_fun fun r => ?_
      rw [hPhi_trace r, Complex.real_smul]
      push_cast
      ring
    have hexp_real :
        HasSum (fun r : ℕ => Real.exp (-(t * Λ)) * ((t * Λ) ^ r / (r.factorial : ℝ))) 1 := by
      have h0 : HasSum (fun r : ℕ => (t * Λ) ^ r / (r.factorial : ℝ)) (Real.exp (t * Λ)) := by
        simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (t * Λ)
      have h := h0.mul_left (Real.exp (-(t * Λ)))
      rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    have hexp_c :
        HasSum (fun r : ℕ => ((Real.exp (-(t * Λ)) * ((t * Λ) ^ r / (r.factorial : ℝ)) : ℝ) : ℂ))
          ((1 : ℝ) : ℂ) :=
      hexp_real.map Complex.ofRealCLM.toAddMonoidHom Complex.ofRealCLM.continuous
    simpa using htr'.unique hexp_c

/-! ### Frustrated exponential decoherence (`main.tex:205`) -/

/-- **Frustrated Hamiltonian exponential decay** (`main.tex:205`):
if $H_p \ge E_0 I$ with $E_0 + \sum_k \lambda_k > 0$, then for every $t \ge 0$,
$$\|\mathcal{PQC}[(\rho_{S,t})_{01}]\| \le e^{-t(E_0 + \sum_k \lambda_k)}
\|\mathcal{PQC}[(\rho_{S,0})_{01}]\|.$$
-/
theorem norm_pqcMap_pqcLindbladEvolve_le {n m : ℕ} (lam : Fin m → ℝ)
    (P : Fin m → SignedPauli n) {E₀ : ℝ}
    (hE₀ : (pqcPauliHamiltonian lam P - (E₀ : ℂ) • (1 : Matrix (Fin n → Bool) _ ℂ)).PosSemidef)
    (ρ₀ : Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖pqcMap (upperRightBlock (pqcLindbladEvolve lam P t ρ₀))‖ ≤
      Real.exp (-t * (E₀ + ∑ k : Fin m, lam k)) * ‖pqcMap (upperRightBlock ρ₀)‖ := by
  let Δ : ℝ := E₀ + ∑ k : Fin m, lam k
  let ψ : ℝ → Qubits n := fun u => pqcMap (upperRightBlock (pqcLindbladEvolve lam P u ρ₀))
  let G : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
    -pqcPauliHamiltonian lam P - ((∑ k : Fin m, lam k : ℝ) : ℂ) • 1
  have hψ_deriv (u : ℝ) : HasDerivAt ψ (WithLp.toLp 2 (G *ᵥ (ψ u).ofLp)) u :=
    hasDerivAt_pqcMap_of_lindblad lam P
      (fun p q => hasDerivAt_pqcLindbladEvolve_apply lam P ρ₀ u p q)
  let g : ℝ → ℝ := fun u => Real.exp (2 * Δ * u) * ‖ψ u‖ ^ 2
  have hg_deriv (u : ℝ) :
      HasDerivAt g
        (2 * Real.exp (2 * Δ * u) *
          (-(star (ψ u).ofLp ⬝ᵥ
            ((pqcPauliHamiltonian lam P - (E₀ : ℂ) • 1) *ᵥ (ψ u).ofLp)).re)) u := by
    have hnorm_sq : HasDerivAt (fun s => ‖ψ s‖ ^ 2)
        (2 * (∑ x : Fin n → Bool, (star ((ψ u).ofLp x) * (G *ᵥ (ψ u).ofLp) x)).re) u := by
      have hcoord (x : Fin n → Bool) :
          HasDerivAt (fun s => ((ψ s).ofLp x).re ^ 2 + ((ψ s).ofLp x).im ^ 2)
            (2 * (star ((ψ u).ofLp x) * (G *ᵥ (ψ u).ofLp) x).re) u := by
        have hx : HasDerivAt (fun s => (ψ s).ofLp x) ((G *ᵥ (ψ u).ofLp) x) u := by
          simpa [Function.comp_def] using
            ((EuclideanSpace.proj x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt u (hψ_deriv u)
        have hre : HasDerivAt (fun s => ((ψ s).ofLp x).re) ((G *ᵥ (ψ u).ofLp) x).re u :=
          Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hx
        have him : HasDerivAt (fun s => ((ψ s).ofLp x).im) ((G *ᵥ (ψ u).ofLp) x).im u :=
          Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hx
        have hsq := (hre.pow 2).add (him.pow 2)
        convert hsq using 1
        simp [Complex.mul_re]
        ring
      have hsum := HasDerivAt.fun_sum fun x (_ : x ∈ Finset.univ) => hcoord x
      have heq_fn : (fun s => ‖ψ s‖ ^ 2) =
          fun s => ∑ x : Fin n → Bool, (((ψ s).ofLp x).re ^ 2 + ((ψ s).ofLp x).im ^ 2) := by
        funext s
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
      rw [heq_fn]
      convert hsum using 1
      rw [Complex.re_sum, Finset.mul_sum]
    have hexp : HasDerivAt (fun s => Real.exp (2 * Δ * s)) (2 * Δ * Real.exp (2 * Δ * u)) u := by
      have h1 : HasDerivAt (fun s => 2 * Δ * s) (2 * Δ) u := by
        simpa using (hasDerivAt_id u).const_mul (2 * Δ)
      simpa [mul_comm] using h1.exp
    have hprod := hexp.mul hnorm_sq
    convert hprod using 1
    have hnorm_dot : (‖ψ u‖ ^ 2 : ℝ) = (star (ψ u).ofLp ⬝ᵥ (ψ u).ofLp).re := by
      rw [EuclideanSpace.norm_sq_eq, dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [Complex.conj_mul', ← Complex.ofReal_pow]
    have halg :
        Δ * (star (ψ u).ofLp ⬝ᵥ (ψ u).ofLp).re +
          (star (ψ u).ofLp ⬝ᵥ (G *ᵥ (ψ u).ofLp)).re =
          -(star (ψ u).ofLp ⬝ᵥ
            ((pqcPauliHamiltonian lam P - (E₀ : ℂ) • 1) *ᵥ (ψ u).ofLp)).re := by
      have hlin :
          (Δ : ℂ) * (star (ψ u).ofLp ⬝ᵥ (ψ u).ofLp) + (star (ψ u).ofLp ⬝ᵥ (G *ᵥ (ψ u).ofLp)) =
            -(star (ψ u).ofLp ⬝ᵥ
              ((pqcPauliHamiltonian lam P - (E₀ : ℂ) • 1) *ᵥ (ψ u).ofLp)) := by
        simp only [G, Δ, sub_mulVec, neg_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
          dotProduct_neg, dotProduct_smul, smul_eq_mul]
        push_cast
        ring
      have hre := congrArg Complex.re hlin
      simpa using hre
    rw [hnorm_dot]
    change 2 * Real.exp (2 * Δ * u) * _ =
      2 * Δ * Real.exp (2 * Δ * u) * (star (ψ u).ofLp ⬝ᵥ (ψ u).ofLp).re +
        Real.exp (2 * Δ * u) * (2 * (star (ψ u).ofLp ⬝ᵥ (G *ᵥ (ψ u).ofLp)).re)
    linear_combination 2 * Real.exp (2 * Δ * u) * halg.symm
  have hanti : Antitone g := by
    refine antitone_of_deriv_nonpos (fun u => (hg_deriv u).differentiableAt) fun u => ?_
    rw [(hg_deriv u).deriv]
    have hnn := (Complex.le_def.mp (hE₀.dotProduct_mulVec_nonneg (ψ u).ofLp)).1
    simp only [Complex.zero_re] at hnn
    have hexp_pos : 0 < Real.exp (2 * Δ * u) := Real.exp_pos _
    nlinarith
  have hle : g t ≤ g 0 := hanti ht
  simp only [g, mul_zero, Real.exp_zero, one_mul] at hle
  have hψ0 : ψ 0 = pqcMap (upperRightBlock ρ₀) := by simp [ψ, pqcLindbladEvolve_zero]
  rw [hψ0] at hle
  have hsq : ‖ψ t‖ ^ 2 ≤ (Real.exp (-t * Δ) * ‖pqcMap (upperRightBlock ρ₀)‖) ^ 2 := by
    have hexp_mul : Real.exp (-2 * Δ * t) * Real.exp (2 * Δ * t) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hmul : Real.exp (-2 * Δ * t) * (Real.exp (2 * Δ * t) * ‖ψ t‖ ^ 2) ≤
        Real.exp (-2 * Δ * t) * ‖pqcMap (upperRightBlock ρ₀)‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hle (le_of_lt (Real.exp_pos _))
    rw [← mul_assoc, hexp_mul, one_mul] at hmul
    have hsq_exp : Real.exp (-t * Δ) ^ 2 = Real.exp (-2 * Δ * t) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [mul_pow, hsq_exp]
    exact hmul
  have hnn : 0 ≤ Real.exp (-t * Δ) * ‖pqcMap (upperRightBlock ρ₀)‖ := by positivity
  nlinarith [norm_nonneg (ψ t),
    sq_nonneg (‖ψ t‖ - Real.exp (-t * Δ) * ‖pqcMap (upperRightBlock ρ₀)‖)]

/-- Total off-diagonal decoherence (`main.tex:205`): when $H_p \ge E_0 I$ with
$E_0 > -\sum_k \lambda_k$, $\mathcal{PQC}[(\rho_{S,t})_{01}] \to 0$ as $t \to +\infty$. -/
theorem tendsto_pqcMap_frustrated {n m : ℕ} (lam : Fin m → ℝ) (P : Fin m → SignedPauli n)
    {E₀ : ℝ}
    (hE₀ : (pqcPauliHamiltonian lam P - (E₀ : ℂ) • (1 : Matrix (Fin n → Bool) _ ℂ)).PosSemidef)
    (hfrust : -(∑ k : Fin m, lam k) < E₀)
    (ρ₀ : Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ) :
    Tendsto (fun t : ℝ => pqcMap (upperRightBlock (pqcLindbladEvolve lam P t ρ₀)))
      atTop (nhds 0) := by
  have hΔ : 0 < E₀ + ∑ k : Fin m, lam k := by linarith
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero_norm' (a := fun t => Real.exp (-t * (E₀ + ∑ k : Fin m, lam k)) *
      ‖pqcMap (upperRightBlock ρ₀)‖) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_pqcMap_pqcLindbladEvolve_le lam P hE₀ ρ₀ ht
  · have hmul : Tendsto (fun t : ℝ => t * (E₀ + ∑ k : Fin m, lam k)) atTop atTop :=
      Tendsto.atTop_mul_const hΔ tendsto_id
    have hexp :
        Tendsto (fun t : ℝ => Real.exp (-(t * (E₀ + ∑ k : Fin m, lam k)))) atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
    simpa [neg_mul] using hexp.mul_const ‖pqcMap (upperRightBlock ρ₀)‖

end Papers.arxiv_2412_03109
