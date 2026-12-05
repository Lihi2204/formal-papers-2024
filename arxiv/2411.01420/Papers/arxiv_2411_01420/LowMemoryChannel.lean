module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pulkit Sinha, "Dimension Independent and
   Computationally Efficient Shadow Tomography", arXiv:2411.01420,
   https://arxiv.org/abs/2411.01420. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Papers.arxiv_2411_01420.LowMemoryFourier

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace

/-!
# Appendix A Low-Memory Quantum Channel, Projective Factorization, and Exact Marginals

Formalizes the Algorithm 2 unitary $\exp(-i (\sum_{r=1}^n M_{(r)}) \otimes T)$, its Fourier-basis
and projector-eigenbasis block decompositions, the single-round and sequential $m$-round quantum
instruments and channels, the exact projector hypergeometric noise factorization, and the exact
Fourier phase-kickback marginal theorem for Algorithm 2 (`the_algorithm_low_mem`,
`main.tex:672-789`) of Pulkit Sinha, *Dimension Independent and Computationally Efficient Shadow
Tomography* (`arXiv:2411.01420`).

## Main definitions

- `algo2Unitary`, `algo2PhaseKickbackUnitary`, `algo2PhaseKickback`: Algorithm 2 unitary and
  single-copy phase-kickback operator $\rho \mapsto e^{-i \theta M} \rho e^{i \theta M}$.
- `eigenCount`: empirical count of eigenvalue-$1$ outcomes for a projector on $n$ copies.
- `algo2RoundInstrument`, `algo2RoundChannel`, `algo2SinglePMF`: single-round instrument,
  reduced channel, and outcome PMF (`main.tex:672-679`).
- `algo2SeqInstrument`, `algo2SeqChannel`, `algo2PMF`, `algo2PerturbedState`: $m$-round
  sequential instrument, channel, joint PMF, and Fourier-perturbed states (`main.tex:708-789`).

## Main results

- `algo2Unitary_fourier_block`, `algo2Unitary_eigen_block`: exact block diagonalizations.
- `algo2RoundChannel_tensorPow`: exact Fourier phase-kickback mixture on $\rho^{\otimes n}$.
- `algo2SinglePMF_eq_bind_eigen`: exact factorization into empirical projector sum plus
  independent `hyperNoisePMF p` when `p + n < N` (`main.tex:677,684`).
- `algo2PMF_map_eval`: exact $i$-th round marginal of Algorithm 2 (`main.tex:724,787-789`).
-/

public section

noncomputable section

open Cslib.Quantum Matrix TauCeti.Probability
open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.L2Operator Kronecker ComplexOrder

namespace Papers.arxiv_2411_01420

section Algo2Channel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Algorithm 2 joint unitary $\exp(-i (\sum_{r=1}^n M_{(r)}) \otimes T)$ (`main.tex:675,717`). -/
def algo2Unitary (M : Matrix ι ι ℂ) (n N : ℕ) :
    Matrix ((Fin n → ι) × Fin (2 * N)) ((Fin n → ι) × Fin (2 * N)) ℂ :=
  NormedSpace.exp (-Complex.I • (sumSingleFactor n M ⊗ₖ genT N))

/-- Single-copy phase-kickback unitary $\exp(-i \theta M)$ (`main.tex:789`). -/
def algo2PhaseKickbackUnitary (M : Matrix ι ι ℂ) (θ : ℝ) : Matrix ι ι ℂ :=
  NormedSpace.exp ((-Complex.I * (θ : ℂ)) • M)

theorem algo2PhaseKickbackUnitary_eq_exp (M : Matrix ι ι ℂ) (θ : ℝ) :
    algo2PhaseKickbackUnitary M θ = NormedSpace.exp ((-Complex.I * (θ : ℂ)) • M) := by
  rw [algo2PhaseKickbackUnitary]

theorem algo2PhaseKickbackUnitary_mem_unitaryGroup {M : Matrix ι ι ℂ} (hM : M.IsHermitian)
    (θ : ℝ) :
    algo2PhaseKickbackUnitary M θ ∈ Matrix.unitaryGroup ι ℂ := by
  let _ : NormedAlgebra ℚ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, algo2PhaseKickbackUnitary,
    ← Matrix.exp_conjTranspose, conjTranspose_smul, hM.eq]
  have hstar : star (-Complex.I * (θ : ℂ)) = -(-Complex.I * (θ : ℂ)) := by simp
  rw [hstar, neg_smul, ← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl _)),
    add_neg_cancel, NormedSpace.exp_zero]

/-- Single-copy phase-kickback update $\rho \mapsto e^{-i\theta M} \rho e^{i\theta M}$
(`main.tex:789`). -/
def algo2PhaseKickback (M : Matrix ι ι ℂ) (θ : ℝ) (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  algo2PhaseKickbackUnitary M θ * ρ * (algo2PhaseKickbackUnitary M θ)ᴴ

theorem algo2PhaseKickback_eq_conj (M : Matrix ι ι ℂ) (θ : ℝ) (ρ : Matrix ι ι ℂ) :
    algo2PhaseKickback M θ ρ =
      algo2PhaseKickbackUnitary M θ * ρ * (algo2PhaseKickbackUnitary M θ)ᴴ := by
  rw [algo2PhaseKickback]

theorem isDensityMatrix_algo2PhaseKickback {ρ M : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (hM : M.IsHermitian) (θ : ℝ) :
    IsDensityMatrix (algo2PhaseKickback M θ ρ) :=
  hρ.conj_unitary (algo2PhaseKickbackUnitary_mem_unitaryGroup hM θ)

/-- Full diagonalization of `algo2Unitary M n N` in the eigenbasis of $M^{\otimes n}$ tensored
with the discrete Fourier basis `fourierMat N`. -/
theorem algo2Unitary_eq_conj_diagonal {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (n : ℕ)
    {N : ℕ} (hN : 0 < N) :
    let U_A := tensorPow n (hM.eigenvectorUnitary : Matrix ι ι ℂ)
    let U := U_A ⊗ₖ fourierMat N
    algo2Unitary M n N = U * Matrix.diagonal (fun p : (Fin n → ι) × Fin (2 * N) ↦
      Complex.exp (-Complex.I * ((∑ r : Fin n, hM.eigenvalues (p.1 r) : ℝ) : ℂ) *
        (genTEigenval N p.2 : ℂ))) * Uᴴ := by
  intro U_A U
  have hUA : U_A ∈ Matrix.unitaryGroup (Fin n → ι) ℂ :=
    tensorPow_mem_unitaryGroup n hM.eigenvectorUnitary.2
  have hUB : fourierMat N ∈ Matrix.unitaryGroup (Fin (2 * N)) ℂ := fourierMat_mem_unitaryGroup hN
  have hUA_mul : U_A * U_Aᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hUA
  have hUB_mul : fourierMat N * (fourierMat N)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hUB
  have hU_mul : U * Uᴴ = 1 := by
    simp only [U, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      hUA_mul, hUB_mul, Matrix.one_kronecker_one]
  have hU_unit : IsUnit U := isUnit_iff_exists_inv.mpr ⟨Uᴴ, hU_mul⟩
  have hU_inv : U⁻¹ = Uᴴ := Matrix.inv_eq_right_inv hU_mul
  have hM_spec : M = (hM.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun a ↦ (hM.eigenvalues a : ℂ)) *
      (hM.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
    have h := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have hA_conj : sumSingleFactor n M =
      U_A * Matrix.diagonal (fun f : Fin n → ι ↦
        ((∑ r : Fin n, hM.eigenvalues (f r) : ℝ) : ℂ)) * U_Aᴴ := by
    conv_lhs => rw [hM_spec]
    rw [← sumSingleFactor_conj_tensorPow n hM.eigenvectorUnitary.2, sumSingleFactor_diagonal]
    congr 2; ext f g; by_cases hfg : f = g <;> simp [hfg]
  have hkron : -Complex.I • (sumSingleFactor n M ⊗ₖ genT N) =
      U * Matrix.diagonal (fun p : (Fin n → ι) × Fin (2 * N) ↦
        -Complex.I * ((∑ r : Fin n, hM.eigenvalues (p.1 r) : ℝ) : ℂ) *
          (genTEigenval N p.2 : ℂ)) * U⁻¹ := by
    rw [hU_inv, hA_conj, genT_eq]
    have h1 : ((U_A * Matrix.diagonal (fun f : Fin n → ι ↦
          ((∑ r : Fin n, hM.eigenvalues (f r) : ℝ) : ℂ)) * U_Aᴴ) ⊗ₖ
        (fourierMat N * Matrix.diagonal (fun l ↦ (genTEigenval N l : ℂ)) * (fourierMat N)ᴴ)) =
      U * (Matrix.diagonal (fun f : Fin n → ι ↦
          ((∑ r : Fin n, hM.eigenvalues (f r) : ℝ) : ℂ)) ⊗ₖ
        Matrix.diagonal (fun l ↦ (genTEigenval N l : ℂ))) * Uᴴ := by
      simp only [U, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    rw [h1, ← smul_mul_assoc, ← mul_smul_comm]
    congr 2
    ext ⟨f₁, l₁⟩ ⟨f₂, l₂⟩
    by_cases h1 : f₁ = f₂ <;> by_cases h2 : l₁ = l₂ <;>
      simp [h1, h2, Matrix.kroneckerMap_apply, mul_assoc]
  rw [algo2Unitary, hkron, Matrix.exp_conj _ _ hU_unit, hU_inv, Matrix.exp_diagonal]
  congr 2
  ext p q
  by_cases hpq : p = q
  · subst hpq
    simp only [Matrix.diagonal_apply_eq, Pi.exp_def]
    exact (Complex.exp_eq_exp_ℂ).symm ▸ rfl
  · simp [hpq]

theorem algo2Unitary_mem_unitaryGroup {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (n : ℕ)
    {N : ℕ} (hN : 0 < N) :
    algo2Unitary M n N ∈ Matrix.unitaryGroup ((Fin n → ι) × Fin (2 * N)) ℂ := by
  rw [algo2Unitary_eq_conj_diagonal hM n hN]
  let U_A := tensorPow n (hM.eigenvectorUnitary : Matrix ι ι ℂ)
  let U := U_A ⊗ₖ fourierMat N
  have hUA_mul : U_A * U_Aᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp (tensorPow_mem_unitaryGroup n hM.eigenvectorUnitary.2)
  have hUB_mul : fourierMat N * (fourierMat N)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp (fourierMat_mem_unitaryGroup hN)
  have hUAh_mul : U_Aᴴ * U_A = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (tensorPow_mem_unitaryGroup n hM.eigenvectorUnitary.2)
  have hUBh_mul : (fourierMat N)ᴴ * fourierMat N = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (fourierMat_mem_unitaryGroup hN)
  have hU_mul : U * Uᴴ = 1 := by
    simp only [U, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      hUA_mul, hUB_mul, Matrix.one_kronecker_one]
  have hUh_mul : Uᴴ * U = 1 := by
    simp only [U, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      hUAh_mul, hUBh_mul, Matrix.one_kronecker_one]
  let D : Matrix ((Fin n → ι) × Fin (2 * N)) ((Fin n → ι) × Fin (2 * N)) ℂ :=
    Matrix.diagonal fun p ↦
      Complex.exp (-Complex.I * ((∑ r : Fin n, hM.eigenvalues (p.1 r) : ℝ) : ℂ) *
        (genTEigenval N p.2 : ℂ))
  have hDDh : D * Dᴴ = 1 := by
    ext p q
    by_cases hpq : p = q
    · subst hpq
      simp only [D, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, Complex.star_def,
        ← Complex.exp_conj, ← Complex.exp_add]
      have hsum : (-Complex.I * ((∑ r : Fin n, hM.eigenvalues (p.1 r) : ℝ) : ℂ) *
            (genTEigenval N p.2 : ℂ)) +
          starRingEnd ℂ (-Complex.I * ((∑ r : Fin n, hM.eigenvalues (p.1 r) : ℝ) : ℂ) *
            (genTEigenval N p.2 : ℂ)) = 0 := by
        simp [mul_assoc]
      rw [hsum, Complex.exp_zero]
    · simp [D, hpq]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  calc
    U * D * Uᴴ * (U * D * Uᴴ)ᴴ
      = U * D * (Uᴴ * U) * Dᴴ * Uᴴ := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = U * (D * Dᴴ) * Uᴴ := by rw [hUh_mul, mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hDDh, mul_one, hU_mul]

/-- Fourier-basis block decomposition of `algo2Unitary M n N`: conjugating register $B$ by
`fourierMat N` makes the unitary block-diagonal in Fourier index `l`, with block
`(algo2PhaseKickbackUnitary M (genTEigenval N l))^⊗n` (`main.tex:724,789`). -/
theorem algo2Unitary_fourier_block {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (n : ℕ)
    {N : ℕ} (hN : 0 < N) (f f' : Fin n → ι) (l l' : Fin (2 * N)) :
    (((1 : Matrix (Fin n → ι) (Fin n → ι) ℂ) ⊗ₖ (fourierMat N)ᴴ) * algo2Unitary M n N *
        ((1 : Matrix (Fin n → ι) (Fin n → ι) ℂ) ⊗ₖ fourierMat N)) (f, l) (f', l') =
      if l = l' then tensorPow n (algo2PhaseKickbackUnitary M (genTEigenval N l)) f f' else 0 := by
  let U_A := tensorPow n (hM.eigenvectorUnitary : Matrix ι ι ℂ)
  let D : Matrix ((Fin n → ι) × Fin (2 * N)) ((Fin n → ι) × Fin (2 * N)) ℂ :=
    Matrix.diagonal fun p ↦
      Complex.exp (-Complex.I * ((∑ r : Fin n, hM.eigenvalues (p.1 r) : ℝ) : ℂ) *
        (genTEigenval N p.2 : ℂ))
  have hUBh : (fourierMat N)ᴴ * fourierMat N = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (fourierMat_mem_unitaryGroup hN)
  have hconj : ((1 : Matrix (Fin n → ι) (Fin n → ι) ℂ) ⊗ₖ (fourierMat N)ᴴ) *
        algo2Unitary M n N *
        ((1 : Matrix (Fin n → ι) (Fin n → ι) ℂ) ⊗ₖ fourierMat N) =
      (U_A ⊗ₖ (1 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ)) * D *
        (U_Aᴴ ⊗ₖ (1 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ)) := by
    rw [algo2Unitary_eq_conj_diagonal hM n hN]
    have hL : ((1 : Matrix (Fin n → ι) (Fin n → ι) ℂ) ⊗ₖ (fourierMat N)ᴴ) *
        (U_A ⊗ₖ fourierMat N) = U_A ⊗ₖ 1 := by
      rw [← Matrix.mul_kronecker_mul, one_mul, hUBh]
    have hR : (U_A ⊗ₖ fourierMat N)ᴴ *
        ((1 : Matrix (Fin n → ι) (Fin n → ι) ℂ) ⊗ₖ fourierMat N) = U_Aᴴ ⊗ₖ 1 := by
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, mul_one, hUBh]
    calc
      (1 ⊗ₖ (fourierMat N)ᴴ) * (U_A ⊗ₖ fourierMat N * D * (U_A ⊗ₖ fourierMat N)ᴴ) *
          (1 ⊗ₖ fourierMat N)
        = ((1 ⊗ₖ (fourierMat N)ᴴ) * (U_A ⊗ₖ fourierMat N)) * D *
            ((U_A ⊗ₖ fourierMat N)ᴴ * (1 ⊗ₖ fourierMat N)) := by simp only [Matrix.mul_assoc]
      _ = (U_A ⊗ₖ 1) * D * (U_Aᴴ ⊗ₖ 1) := by rw [hL, hR]
  rw [hconj]
  simp only [D, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  rw [Fintype.sum_prod_type_right]
  by_cases hll' : l = l'
  · subst hll'
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single l]
    · simp only [↓reduceIte, mul_one]
      have hpk_diag : tensorPow n (algo2PhaseKickbackUnitary M (genTEigenval N l)) =
          U_A * Matrix.diagonal (fun a : Fin n → ι ↦
            Complex.exp (-Complex.I * ((∑ r : Fin n, hM.eigenvalues (a r) : ℝ) : ℂ) *
              (genTEigenval N l : ℂ))) * U_Aᴴ := by
        have hUA_mul : U_A * U_Aᴴ = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using
            Matrix.mem_unitaryGroup_iff.mp (tensorPow_mem_unitaryGroup n hM.eigenvectorUnitary.2)
        have hUA_unit : IsUnit U_A := isUnit_iff_exists_inv.mpr ⟨U_Aᴴ, hUA_mul⟩
        have hUA_inv : U_A⁻¹ = U_Aᴴ := Matrix.inv_eq_right_inv hUA_mul
        have hM_spec : M = (hM.eigenvectorUnitary : Matrix ι ι ℂ) *
            Matrix.diagonal (fun a ↦ (hM.eigenvalues a : ℂ)) *
            (hM.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
          have h := hM.spectral_theorem
          rw [Unitary.conjStarAlgAut_apply] at h
          exact h
        have hsum_conj : (-Complex.I * (genTEigenval N l : ℂ)) • sumSingleFactor n M =
            U_A * Matrix.diagonal (fun a : Fin n → ι ↦
              -Complex.I * ((∑ r : Fin n, hM.eigenvalues (a r) : ℝ) : ℂ) *
                (genTEigenval N l : ℂ)) * U_A⁻¹ := by
          rw [hUA_inv]
          conv_lhs => rw [hM_spec]
          rw [← sumSingleFactor_conj_tensorPow n hM.eigenvectorUnitary.2, sumSingleFactor_diagonal,
            ← smul_mul_assoc, ← mul_smul_comm]
          congr 2; ext a b; by_cases hab : a = b
          · subst hab
            simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul,
              Complex.ofReal_sum]
            ring
          · simp [hab]
        rw [algo2PhaseKickbackUnitary_eq_exp, ← exp_smul_sumSingleFactor n hM, hsum_conj,
          Matrix.exp_conj _ _ hUA_unit, hUA_inv, Matrix.exp_diagonal]
        congr 2; ext a b; by_cases hab : a = b
        · subst hab; simp only [Matrix.diagonal_apply_eq, Pi.exp_def]
          exact (Complex.exp_eq_exp_ℂ).symm ▸ rfl
        · simp [hab]
      rw [hpk_diag]
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    · intro k _ hkl
      refine Finset.sum_eq_zero fun a _ ↦ by simp [hkl]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [hll', ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases h1 : l = k
    · subst h1; simp [hll']
    · simp [h1]

/-- Number of copies (out of `n`) whose projector eigenstate has eigenvalue `1`. -/
def eigenCount {M : Matrix ι ι ℂ} (hM : IsProjector M) {n : ℕ} (a : Fin n → ι) : ℕ :=
  (Finset.univ.filter (fun r : Fin n ↦ hM.isHermitian.eigenvalues (a r) = 1)).card

theorem eigenCount_le {M : Matrix ι ι ℂ} (hM : IsProjector M) {n : ℕ} (a : Fin n → ι) :
    eigenCount hM a ≤ n := by
  rw [eigenCount]
  exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_fin])

theorem sum_eigenvalues_eq_eigenCount {M : Matrix ι ι ℂ} (hM : IsProjector M) {n : ℕ}
    (a : Fin n → ι) :
    (∑ r : Fin n, hM.isHermitian.eigenvalues (a r)) = (eigenCount hM a : ℝ) := by
  have hterm : ∀ r : Fin n, hM.isHermitian.eigenvalues (a r) =
      if hM.isHermitian.eigenvalues (a r) = 1 then (1 : ℝ) else 0 := fun r ↦ by
    rcases hM.eigenvalues_eq_zero_or_one (a r) with h0 | h1
    · simp [h0]
    · simp [h1]
  calc
    ∑ r : Fin n, hM.isHermitian.eigenvalues (a r)
      = ∑ r : Fin n, (if hM.isHermitian.eigenvalues (a r) = 1 then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun r _ ↦ hterm r
    _ = (eigenCount hM a : ℝ) := by rw [Finset.sum_boole, eigenCount]

/-- Eigenbasis block decomposition of `algo2Unitary M n N` for a projector `M`:
conjugating register $A$ by `U_A = (eigenvectorUnitary)^⊗n` makes the unitary block-diagonal
in eigenbasis label `a : Fin n → ι`, with block `(shiftOp N) ^ (eigenCount hM a)`
(`main.tex:677`). -/
theorem algo2Unitary_eigen_block {M : Matrix ι ι ℂ} (hM : IsProjector M) (n : ℕ)
    {N : ℕ} (hN : 0 < N) (a a' : Fin n → ι) (x x' : Fin (2 * N)) :
    let U_A := tensorPow n (hM.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
    ((U_Aᴴ ⊗ₖ (1 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ)) * algo2Unitary M n N *
        (U_A ⊗ₖ (1 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ))) (a, x) (a', x') =
      if a = a' then ((shiftOp N) ^ (eigenCount hM a)) x x' else 0 := by
  intro U_A
  let D : Matrix ((Fin n → ι) × Fin (2 * N)) ((Fin n → ι) × Fin (2 * N)) ℂ :=
    Matrix.diagonal fun p ↦
      Complex.exp (-Complex.I * ((∑ r : Fin n, hM.isHermitian.eigenvalues (p.1 r) : ℝ) : ℂ) *
        (genTEigenval N p.2 : ℂ))
  have hUAh : U_Aᴴ * U_A = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp
      (tensorPow_mem_unitaryGroup n hM.isHermitian.eigenvectorUnitary.2)
  have hconj : (U_Aᴴ ⊗ₖ (1 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ)) * algo2Unitary M n N *
        (U_A ⊗ₖ (1 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ)) =
      ((1 : Matrix (Fin n → ι) (Fin n → ι) ℂ) ⊗ₖ fourierMat N) * D *
        ((1 : Matrix (Fin n → ι) (Fin n → ι) ℂ) ⊗ₖ (fourierMat N)ᴴ) := by
    rw [algo2Unitary_eq_conj_diagonal hM.isHermitian n hN]
    have hL : (U_Aᴴ ⊗ₖ (1 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ)) * (U_A ⊗ₖ fourierMat N) =
        1 ⊗ₖ fourierMat N := by
      rw [← Matrix.mul_kronecker_mul, hUAh, one_mul]
    have hR : (U_A ⊗ₖ fourierMat N)ᴴ * (U_A ⊗ₖ (1 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ)) =
        1 ⊗ₖ (fourierMat N)ᴴ := by
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUAh, mul_one]
    calc
      (U_Aᴴ ⊗ₖ 1) * (U_A ⊗ₖ fourierMat N * D * (U_A ⊗ₖ fourierMat N)ᴴ) * (U_A ⊗ₖ 1)
        = ((U_Aᴴ ⊗ₖ 1) * (U_A ⊗ₖ fourierMat N)) * D *
            ((U_A ⊗ₖ fourierMat N)ᴴ * (U_A ⊗ₖ 1)) := by simp only [Matrix.mul_assoc]
      _ = (1 ⊗ₖ fourierMat N) * D * (1 ⊗ₖ (fourierMat N)ᴴ) := by rw [hL, hR]
  rw [hconj]
  simp only [D, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  rw [Fintype.sum_prod_type]
  by_cases haa' : a = a'
  · subst haa'
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte, one_mul, sum_eigenvalues_eq_eigenCount hM a]
      have hpow_shift : (shiftOp N) ^ (eigenCount hM a) =
          fourierMat N * Matrix.diagonal (fun l : Fin (2 * N) ↦
            Complex.exp (-Complex.I * ((eigenCount hM a : ℝ) : ℂ) * (genTEigenval N l : ℂ))) *
            (fourierMat N)ᴴ := by
        have hF := fourierMat_mem_unitaryGroup hN
        have hF_mul : fourierMat N * (fourierMat N)ᴴ = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hF
        have hF_unit : IsUnit (fourierMat N) :=
          isUnit_iff_exists_inv.mpr ⟨(fourierMat N)ᴴ, hF_mul⟩
        have hF_inv : (fourierMat N)⁻¹ = (fourierMat N)ᴴ := Matrix.inv_eq_right_inv hF_mul
        have hexp_pow : ∀ s : ℕ, (shiftOp N) ^ s =
            NormedSpace.exp (((s : ℕ) : ℂ) • (-Complex.I • genT N)) := fun s ↦ by
          let _ : NormedAlgebra ℚ (Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ) :=
            NormedAlgebra.restrictScalars ℚ ℂ _
          induction s with
          | zero => simp [NormedSpace.exp_zero]
          | succ s ih =>
            rw [pow_succ, ih, ← exp_neg_I_genT_eq_shiftOp hN]
            have hcomm : Commute (((s : ℕ) : ℂ) • (-Complex.I • genT N))
                (-Complex.I • genT N) :=
              (Commute.refl _).smul_left _
            rw [← NormedSpace.exp_add_of_commute hcomm]
            congr 1
            rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
        rw [hexp_pow (eigenCount hM a)]
        have hsmul : ((eigenCount hM a : ℕ) : ℂ) • (-Complex.I • genT N) =
            fourierMat N * Matrix.diagonal (fun l : Fin (2 * N) ↦
              -Complex.I * ((eigenCount hM a : ℝ) : ℂ) * (genTEigenval N l : ℂ)) *
              (fourierMat N)⁻¹ := by
          rw [hF_inv, genT_eq, smul_smul, ← smul_mul_assoc, ← mul_smul_comm]
          congr 2; ext l₁ l₂; by_cases h : l₁ = l₂
          · subst h
            simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul,
              Complex.ofReal_natCast]
            ring
          · simp [h]
        rw [hsmul, Matrix.exp_conj _ _ hF_unit, hF_inv, Matrix.exp_diagonal]
        congr 2; ext l₁ l₂; by_cases h : l₁ = l₂
        · subst h; simp only [Matrix.diagonal_apply_eq, Pi.exp_def]
          exact (Complex.exp_eq_exp_ℂ).symm ▸ rfl
        · simp [h]
      rw [hpow_shift]
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    · intro c _ hca
      refine Finset.sum_eq_zero fun l _ ↦ by simp [hca.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [haa', ↓reduceIte]
    refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases h1 : a = c
    · subst h1; simp [haa']
    · simp [h1]

/-- Single-round quantum instrument of Algorithm 2 on register $A$ (`main.tex:672-679,716-718`). -/
def algo2RoundInstrument (M : Matrix ι ι ℂ) (n N p : ℕ) (μ : Fin (2 * N))
    (σ : Matrix (Fin n → ι) (Fin n → ι) ℂ) : Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  (algo2Unitary M n N * (σ ⊗ₖ psiPMat N p) * (algo2Unitary M n N)ᴴ).submatrix
    (fun a ↦ (a, μ)) (fun a ↦ (a, μ))

theorem algo2RoundInstrument_eq_submatrix (M : Matrix ι ι ℂ) (n N p : ℕ) (μ : Fin (2 * N))
    (σ : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    algo2RoundInstrument M n N p μ σ =
      (algo2Unitary M n N * (σ ⊗ₖ psiPMat N p) * (algo2Unitary M n N)ᴴ).submatrix
        (fun a ↦ (a, μ)) (fun a ↦ (a, μ)) := by
  rw [algo2RoundInstrument]

theorem algo2RoundInstrument_smul (M : Matrix ι ι ℂ) (n N p : ℕ) (μ : Fin (2 * N))
    (c : ℂ) (σ : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    algo2RoundInstrument M n N p μ (c • σ) = c • algo2RoundInstrument M n N p μ σ := by
  ext a a'
  simp [algo2RoundInstrument, Matrix.smul_kronecker]

theorem algo2RoundInstrument_sum {α : Type*} (M : Matrix ι ι ℂ) (n N p : ℕ) (μ : Fin (2 * N))
    (s : Finset α) (f : α → Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    algo2RoundInstrument M n N p μ (∑ x ∈ s, f x) =
      ∑ x ∈ s, algo2RoundInstrument M n N p μ (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext a a'; simp [algo2RoundInstrument]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, ← ih]
    ext a a'
    simp [algo2RoundInstrument, Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul]

theorem posSemidef_algo2RoundInstrument (M : Matrix ι ι ℂ) (n N p : ℕ) (μ : Fin (2 * N))
    {σ : Matrix (Fin n → ι) (Fin n → ι) ℂ} (hσ : σ.PosSemidef) :
    (algo2RoundInstrument M n N p μ σ).PosSemidef := by
  have hkron : (σ ⊗ₖ psiPMat N p).PosSemidef := hσ.kronecker (posSemidef_psiPMat N p)
  have hconj : (algo2Unitary M n N * (σ ⊗ₖ psiPMat N p) * (algo2Unitary M n N)ᴴ).PosSemidef :=
    hkron.mul_mul_conjTranspose_same (algo2Unitary M n N)
  exact hconj.submatrix (fun a ↦ (a, μ))

theorem trace_algo2RoundInstrument_nonneg (M : Matrix ι ι ℂ) (n N p : ℕ) (μ : Fin (2 * N))
    {σ : Matrix (Fin n → ι) (Fin n → ι) ℂ} (hσ : σ.PosSemidef) :
    0 ≤ ((algo2RoundInstrument M n N p μ σ).trace).re := by
  have hpsd := posSemidef_algo2RoundInstrument M n N p μ hσ
  have htr : 0 ≤ (algo2RoundInstrument M n N p μ σ).trace := by
    simpa [Matrix.mul_one] using Matrix.PosSemidef.trace_mul_nonneg hpsd Matrix.PosSemidef.one
  exact (Complex.le_def.mp htr).1

/-- Reduced quantum channel on register $A$ after one round of Algorithm 2
(tracing out register $B$). -/
def algo2RoundChannel (M : Matrix ι ι ℂ) (n N p : ℕ)
    (σ : Matrix (Fin n → ι) (Fin n → ι) ℂ) : Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  ∑ μ : Fin (2 * N), algo2RoundInstrument M n N p μ σ

theorem sum_algo2RoundInstrument_eq_algo2RoundChannel (M : Matrix ι ι ℂ) (n N p : ℕ)
    (σ : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    ∑ μ : Fin (2 * N), algo2RoundInstrument M n N p μ σ = algo2RoundChannel M n N p σ := by
  rw [algo2RoundChannel]

theorem algo2RoundChannel_smul (M : Matrix ι ι ℂ) (n N p : ℕ) (c : ℂ)
    (σ : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    algo2RoundChannel M n N p (c • σ) = c • algo2RoundChannel M n N p σ := by
  simp only [algo2RoundChannel, algo2RoundInstrument_smul, Finset.smul_sum]

theorem algo2RoundChannel_sum {α : Type*} (M : Matrix ι ι ℂ) (n N p : ℕ) (s : Finset α)
    (f : α → Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    algo2RoundChannel M n N p (∑ x ∈ s, f x) =
      ∑ x ∈ s, algo2RoundChannel M n N p (f x) := by
  simp only [algo2RoundChannel, algo2RoundInstrument_sum]
  exact Finset.sum_comm

theorem trace_algo2RoundChannel {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (n : ℕ)
    {N p : ℕ} (hpN : p < N) (σ : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    (algo2RoundChannel M n N p σ).trace = σ.trace := by
  have hN : 0 < N := by omega
  have hU := algo2Unitary_mem_unitaryGroup hM n hN
  have hUh_mul : (algo2Unitary M n N)ᴴ * algo2Unitary M n N = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  calc
    (algo2RoundChannel M n N p σ).trace
      = ∑ μ : Fin (2 * N), ∑ a : Fin n → ι,
          (algo2Unitary M n N * (σ ⊗ₖ psiPMat N p) * (algo2Unitary M n N)ᴴ) (a, μ) (a, μ) := by
        simp only [algo2RoundChannel, algo2RoundInstrument, Matrix.trace, Matrix.diag_apply,
          Matrix.sum_apply, Matrix.submatrix_apply]
        exact Finset.sum_comm
    _ = (algo2Unitary M n N * (σ ⊗ₖ psiPMat N p) * (algo2Unitary M n N)ᴴ).trace := by
        rw [Matrix.trace, Fintype.sum_prod_type]
        exact Finset.sum_comm
    _ = ((algo2Unitary M n N)ᴴ * algo2Unitary M n N * (σ ⊗ₖ psiPMat N p)).trace := by
        rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    _ = (σ ⊗ₖ psiPMat N p).trace := by rw [hUh_mul, one_mul]
    _ = σ.trace * (psiPMat N p).trace := Matrix.trace_kronecker σ (psiPMat N p)
    _ = σ.trace := by rw [trace_psiPMat hpN, mul_one]

/-- Exact Fourier phase-kickback mixture formula for one round of Algorithm 2 (`main.tex:724,789`):
$\mathcal{E}_M(\rho^{\otimes n}) = \sum_{l \in R} f(l)
(e^{-i \theta_l M} \rho e^{i \theta_l M})^{\otimes n}$. -/
theorem algo2RoundChannel_tensorPow {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (n : ℕ)
    {N p : ℕ} (hpN : p < N) (ρ : Matrix ι ι ℂ) :
    algo2RoundChannel M n N p (tensorPow n ρ) =
      ∑ l : Fin (2 * N),
        (fourierProb N p l : ℂ) •
          tensorPow n (algo2PhaseKickback M (genTEigenval N l) ρ) := by
  have hN : 0 < N := by omega
  have hF := fourierMat_mem_unitaryGroup hN
  have hF_mul : fourierMat N * (fourierMat N)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hF
  have hFh_mul : (fourierMat N)ᴴ * fourierMat N = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hF
  let I_A : Matrix (Fin n → ι) (Fin n → ι) ℂ := 1
  let V : Matrix ((Fin n → ι) × Fin (2 * N)) ((Fin n → ι) × Fin (2 * N)) ℂ :=
    (I_A ⊗ₖ (fourierMat N)ᴴ) * algo2Unitary M n N * (I_A ⊗ₖ fourierMat N)
  let Ψ : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ := (fourierMat N)ᴴ * psiPMat N p * fourierMat N
  have hX : algo2Unitary M n N * (tensorPow n ρ ⊗ₖ psiPMat N p) * (algo2Unitary M n N)ᴴ =
      (I_A ⊗ₖ fourierMat N) * (V * (tensorPow n ρ ⊗ₖ Ψ) * Vᴴ) * (I_A ⊗ₖ (fourierMat N)ᴴ) := by
    have h1 : (I_A ⊗ₖ fourierMat N) * (I_A ⊗ₖ (fourierMat N)ᴴ) = 1 := by
      rw [← Matrix.mul_kronecker_mul, show I_A * I_A = 1 by simp [I_A], hF_mul,
        Matrix.one_kronecker_one]
    have hVh : Vᴴ = (I_A ⊗ₖ (fourierMat N)ᴴ) * (algo2Unitary M n N)ᴴ * (I_A ⊗ₖ fourierMat N) := by
      simp [V, I_A, conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.mul_assoc]
    have hmid : tensorPow n ρ ⊗ₖ Ψ =
        (I_A ⊗ₖ (fourierMat N)ᴴ) * (tensorPow n ρ ⊗ₖ psiPMat N p) * (I_A ⊗ₖ fourierMat N) := by
      simp [Ψ, I_A, ← Matrix.mul_kronecker_mul]
    rw [hVh, hmid]
    have hA1 : (I_A ⊗ₖ fourierMat N) * ((I_A ⊗ₖ (fourierMat N)ᴴ) * algo2Unitary M n N) =
        algo2Unitary M n N := by rw [← Matrix.mul_assoc, h1, one_mul]
    have hA2 : (I_A ⊗ₖ fourierMat N) * ((I_A ⊗ₖ (fourierMat N)ᴴ) *
          (tensorPow n ρ ⊗ₖ psiPMat N p)) = tensorPow n ρ ⊗ₖ psiPMat N p := by
      rw [← Matrix.mul_assoc, h1, one_mul]
    have hA3 : (I_A ⊗ₖ fourierMat N) * ((I_A ⊗ₖ (fourierMat N)ᴴ) *
          (algo2Unitary M n N)ᴴ) = (algo2Unitary M n N)ᴴ := by
      rw [← Matrix.mul_assoc, h1, one_mul]
    symm
    calc
      (I_A ⊗ₖ fourierMat N) * (V * ((I_A ⊗ₖ (fourierMat N)ᴴ) * (tensorPow n ρ ⊗ₖ psiPMat N p) *
          (I_A ⊗ₖ fourierMat N)) *
        ((I_A ⊗ₖ (fourierMat N)ᴴ) * (algo2Unitary M n N)ᴴ * (I_A ⊗ₖ fourierMat N))) *
        (I_A ⊗ₖ (fourierMat N)ᴴ)
        = ((I_A ⊗ₖ fourierMat N) * ((I_A ⊗ₖ (fourierMat N)ᴴ) * algo2Unitary M n N)) *
            ((I_A ⊗ₖ fourierMat N) * ((I_A ⊗ₖ (fourierMat N)ᴴ) *
              (tensorPow n ρ ⊗ₖ psiPMat N p))) *
            ((I_A ⊗ₖ fourierMat N) * ((I_A ⊗ₖ (fourierMat N)ᴴ) * (algo2Unitary M n N)ᴴ)) *
            ((I_A ⊗ₖ fourierMat N) * (I_A ⊗ₖ (fourierMat N)ᴴ)) := by
          simp only [V, Matrix.mul_assoc]
      _ = algo2Unitary M n N * (tensorPow n ρ ⊗ₖ psiPMat N p) * (algo2Unitary M n N)ᴴ := by
          rw [hA1, hA2, hA3, h1, mul_one]
  have htrB : ∀ (Z : Matrix ((Fin n → ι) × Fin (2 * N)) ((Fin n → ι) × Fin (2 * N)) ℂ)
      (a a' : Fin n → ι),
      (∑ μ : Fin (2 * N),
        ((I_A ⊗ₖ fourierMat N) * Z * (I_A ⊗ₖ (fourierMat N)ᴴ)) (a, μ) (a', μ)) =
      ∑ l : Fin (2 * N), Z (a, l) (a', l) := fun Z a a' ↦ by
    have hcell : ∀ μ : Fin (2 * N),
        ((I_A ⊗ₖ fourierMat N) * Z * (I_A ⊗ₖ (fourierMat N)ᴴ)) (a, μ) (a', μ) =
        ∑ l₁ : Fin (2 * N), ∑ l₂ : Fin (2 * N),
          fourierMat N μ l₁ * Z (a, l₁) (a', l₂) * (fourierMat N)ᴴ l₂ μ := fun μ ↦ by
      simp only [I_A, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single a']
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
        rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
        · simp only [↓reduceIte, one_mul, Finset.sum_mul]
        · intro c _ hca; refine Finset.sum_eq_zero fun _ _ ↦ by simp [hca.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro c _ hca'; refine Finset.sum_eq_zero fun _ _ ↦ by simp [hca']
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hcell]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
    rw [Finset.sum_comm]
    have hinner : ∀ l₂ : Fin (2 * N),
        (∑ μ : Fin (2 * N), fourierMat N μ l₁ * Z (a, l₁) (a', l₂) * (fourierMat N)ᴴ l₂ μ) =
        if l₂ = l₁ then Z (a, l₁) (a', l₁) else 0 := fun l₂ ↦ by
      have hre : (∑ μ : Fin (2 * N),
            fourierMat N μ l₁ * Z (a, l₁) (a', l₂) * (fourierMat N)ᴴ l₂ μ) =
          Z (a, l₁) (a', l₂) * ((fourierMat N)ᴴ * fourierMat N) l₂ l₁ := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ ↦ by ring
      rw [hre, hFh_mul, Matrix.one_apply]
      by_cases h : l₂ = l₁
      · subst h; simp
      · simp [h]
    simp_rw [hinner]
    simp
  have hΨ_diag : ∀ l : Fin (2 * N), Ψ l l = (fourierProb N p l : ℂ) := fun l ↦ by
    have hmul : Ψ l l =
        ((fourierMat N)ᴴ *ᵥ psiP N p) l * star (((fourierMat N)ᴴ *ᵥ psiP N p) l) := by
      simp only [Ψ, Matrix.mul_apply, psiPMat_apply, Matrix.conjTranspose_apply, Matrix.mulVec,
        dotProduct, star_sum, star_mul, star_star, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hmul, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      fourierProb_eq_norm_sq hpN l]
  have hV_apply : ∀ f f' l l',
      V (f, l) (f', l') =
        if l = l' then tensorPow n (algo2PhaseKickbackUnitary M (genTEigenval N l)) f f' else 0 :=
    fun f f' l l' ↦ algo2Unitary_fourier_block hM n hN f f' l l'
  have hVh_apply : ∀ f f' l l',
      Vᴴ (f, l) (f', l') =
        if l = l' then (tensorPow n (algo2PhaseKickbackUnitary M (genTEigenval N l)))ᴴ f f'
        else 0 := fun f f' l l' ↦ by
    rw [Matrix.conjTranspose_apply, hV_apply]
    by_cases hl : l = l'
    · subst hl; simp [Matrix.conjTranspose_apply]
    · simp [hl, Ne.symm hl]
  ext a a'
  simp only [algo2RoundChannel, algo2RoundInstrument, Matrix.sum_apply, Matrix.submatrix_apply,
    hX, Matrix.smul_apply, smul_eq_mul]
  rw [htrB (V * (tensorPow n ρ ⊗ₖ Ψ) * Vᴴ) a a']
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  let K_l := tensorPow n (algo2PhaseKickbackUnitary M (genTEigenval N l))
  have hcell : (V * (tensorPow n ρ ⊗ₖ Ψ) * Vᴴ) (a, l) (a', l) =
      Ψ l l * (K_l * tensorPow n ρ * K_lᴴ) a a' := by
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply]
    rw [Fintype.sum_prod_type_right, Finset.sum_eq_single l]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Fintype.sum_prod_type_right, Finset.sum_eq_single l]
      · simp only [hV_apply, hVh_apply, ↓reduceIte]
        rw [Finset.sum_mul]
        conv_rhs => rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        dsimp only [K_l]
        ring
      · intro k _ hkl
        refine Finset.sum_eq_zero fun d _ ↦ ?_
        rw [hV_apply, ite_eq_right_iff.mpr (fun h ↦ (hkl h.symm).elim)]
        simp
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro k _ hkl
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      rw [hVh_apply, ite_eq_right_iff.mpr (fun h ↦ (hkl h).elim)]
      simp
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hcell, hΨ_diag l]
  congr 1
  simp only [K_l, algo2PhaseKickback_eq_conj, tensorPow_conjTranspose, tensorPow_mul]

/-- Exact single-measurement outcome PMF of Algorithm 2 (`main.tex:672-679`). -/
def algo2SinglePMF (ρ : Matrix ι ι ℂ) (hρ : IsDensityMatrix ρ)
    (M : Matrix ι ι ℂ) (hM : M.IsHermitian) (n : ℕ) {N p : ℕ} (hpN : p < N) :
    PMF (Fin (2 * N)) :=
  PMF.ofFintype
    (fun μ ↦ ENNReal.ofReal ((algo2RoundInstrument M n N p μ (tensorPow n ρ)).trace).re)
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun μ _ ↦
            trace_algo2RoundInstrument_nonneg M n N p μ
              (isDensityMatrix_tensorPow n hρ).posSemidef),
        ← Complex.re_sum, ← Matrix.trace_sum, sum_algo2RoundInstrument_eq_algo2RoundChannel,
        trace_algo2RoundChannel hM n hpN, (isDensityMatrix_tensorPow n hρ).trace_eq_one,
        Complex.one_re, ENNReal.ofReal_one])

/-- Exact projector factorization of Algorithm 2 single-measurement outcomes (`main.tex:677,684`):
when `M` is an orthogonal projector and `p + n < N` (so no wrap-around occurs), measuring register
$B$ produces the EXACT sum of the empirical projector count `eigenCount hM a` (under the $n$-copy
product eigenbasis PMF `Cslib.Probability.PMF.pi`) and independent hypergeometric noise `y - p`
(under `hyperNoisePMF p`). -/
theorem algo2SinglePMF_eq_bind_eigen (ρ : Matrix ι ι ℂ) (hρ : IsDensityMatrix ρ)
    (M : Matrix ι ι ℂ) (hM : IsProjector M) (n N p : ℕ) (hpn : p + n < N) :
    algo2SinglePMF ρ hρ M hM.isHermitian n (by omega : p < N) =
      (Cslib.Probability.PMF.pi (fun _ : Fin n ↦ eigenPMF hM.isHermitian ρ hρ)).bind fun a ↦
        (hyperNoisePMF p).map fun y ↦
          ⟨N - p + y.1 + eigenCount hM a, by
            have := eigenCount_le hM a; omega⟩ := by
  have hN : 0 < N := by omega
  ext μ
  rw [algo2SinglePMF, PMF.ofFintype_apply, PMF.bind_apply, tsum_fintype]
  let U_A := tensorPow n (hM.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUA : U_A ∈ Matrix.unitaryGroup (Fin n → ι) ℂ :=
    tensorPow_mem_unitaryGroup n hM.isHermitian.eigenvectorUnitary.2
  have hUA_mul : U_A * U_Aᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hUA
  let W : Matrix ((Fin n → ι) × Fin (2 * N)) ((Fin n → ι) × Fin (2 * N)) ℂ :=
    (U_Aᴴ ⊗ₖ 1) * algo2Unitary M n N * (U_A ⊗ₖ 1)
  let D_A : Matrix (Fin n → ι) (Fin n → ι) ℂ := U_Aᴴ * tensorPow n ρ * U_A
  have htr_conj : (algo2RoundInstrument M n N p μ (tensorPow n ρ)).trace =
      ((W * (D_A ⊗ₖ psiPMat N p) * Wᴴ).submatrix (fun a ↦ (a, μ)) (fun a ↦ (a, μ))).trace := by
    have hconj : U_Aᴴ * algo2RoundInstrument M n N p μ (tensorPow n ρ) * U_A =
        (W * (D_A ⊗ₖ psiPMat N p) * Wᴴ).submatrix (fun a ↦ (a, μ)) (fun a ↦ (a, μ)) := by
      have h1 : (U_A ⊗ₖ (1 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ)) *
          (U_Aᴴ ⊗ₖ (1 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ)) = 1 := by
        rw [← Matrix.mul_kronecker_mul, hUA_mul, one_mul, Matrix.one_kronecker_one]
      have hWh : Wᴴ = (U_Aᴴ ⊗ₖ 1) * (algo2Unitary M n N)ᴴ * (U_A ⊗ₖ 1) := by
        simp [W, conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.mul_assoc]
      have hmid : D_A ⊗ₖ psiPMat N p =
          (U_Aᴴ ⊗ₖ 1) * (tensorPow n ρ ⊗ₖ psiPMat N p) * (U_A ⊗ₖ 1) := by
        simp [D_A, ← Matrix.mul_kronecker_mul]
      have hbig : W * (D_A ⊗ₖ psiPMat N p) * Wᴴ =
          (U_Aᴴ ⊗ₖ 1) * (algo2Unitary M n N * (tensorPow n ρ ⊗ₖ psiPMat N p) *
            (algo2Unitary M n N)ᴴ) * (U_A ⊗ₖ 1) := by
        rw [hWh, hmid]
        have hL : (U_A ⊗ₖ (1 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ)) *
            ((U_Aᴴ ⊗ₖ (1 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ)) *
              (tensorPow n ρ ⊗ₖ psiPMat N p)) = tensorPow n ρ ⊗ₖ psiPMat N p := by
          rw [← Matrix.mul_assoc, h1, one_mul]
        have hR : (U_A ⊗ₖ (1 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ)) *
            ((U_Aᴴ ⊗ₖ (1 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ)) *
              (algo2Unitary M n N)ᴴ) = (algo2Unitary M n N)ᴴ := by
          rw [← Matrix.mul_assoc, h1, one_mul]
        calc
          W * ((U_Aᴴ ⊗ₖ 1) * (tensorPow n ρ ⊗ₖ psiPMat N p) * (U_A ⊗ₖ 1)) *
              ((U_Aᴴ ⊗ₖ 1) * (algo2Unitary M n N)ᴴ * (U_A ⊗ₖ 1))
            = (U_Aᴴ ⊗ₖ 1) * algo2Unitary M n N *
                ((U_A ⊗ₖ 1) * ((U_Aᴴ ⊗ₖ 1) * (tensorPow n ρ ⊗ₖ psiPMat N p))) *
                ((U_A ⊗ₖ 1) * ((U_Aᴴ ⊗ₖ 1) * (algo2Unitary M n N)ᴴ)) * (U_A ⊗ₖ 1) := by
              simp only [W, Matrix.mul_assoc]
          _ = (U_Aᴴ ⊗ₖ 1) * (algo2Unitary M n N * (tensorPow n ρ ⊗ₖ psiPMat N p) *
                (algo2Unitary M n N)ᴴ) * (U_A ⊗ₖ 1) := by
              rw [hL, hR]; simp only [Matrix.mul_assoc]
      rw [hbig]
      ext a₁ a₂
      simp only [algo2RoundInstrument, Matrix.submatrix_apply, Matrix.mul_apply,
        Matrix.kroneckerMap_apply, Matrix.one_apply]
      rw [Fintype.sum_prod_type_right, Finset.sum_eq_single μ]
      · refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Fintype.sum_prod_type_right, Finset.sum_eq_single μ]
        · simp
        · intro y _ hy; refine Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hy]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro z _ hz; refine Finset.sum_eq_zero fun _ _ ↦ by simp [hz]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [← hconj, Matrix.trace_mul_cycle, hUA_mul, one_mul]
  have hW_apply : ∀ a a' x x',
      W (a, x) (a', x') = if a = a' then ((shiftOp N) ^ (eigenCount hM a)) x x' else 0 :=
    fun a a' x x' ↦ algo2Unitary_eigen_block hM n hN a a' x x'
  have hWh_apply : ∀ a a' x x',
      Wᴴ (a, x) (a', x') = if a = a' then ((shiftOp N) ^ (eigenCount hM a))ᴴ x x' else 0 :=
    fun a a' x x' ↦ by
      rw [Matrix.conjTranspose_apply, hW_apply]
      by_cases ha : a = a'
      · subst ha; simp [Matrix.conjTranspose_apply]
      · simp [ha, Ne.symm ha]
  have hshift_prob : ∀ a : Fin n → ι,
      (((shiftOp N) ^ (eigenCount hM a) * psiPMat N p *
          ((shiftOp N) ^ (eigenCount hM a))ᴴ) μ μ) =
      (((if N - p + eigenCount hM a ≤ μ.1 ∧ μ.1 ≤ N + p + eigenCount hM a then
          ((Nat.choose (2 * p) (μ.1 - (N - p + eigenCount hM a)) : ℝ) ^ 2) /
            (Nat.choose (4 * p) (2 * p) : ℝ)
        else 0) : ℝ) : ℂ) := fun a ↦ by
    set s := eigenCount hM a
    have hs_le : s ≤ n := eigenCount_le hM a
    have hmul : (((shiftOp N) ^ s * psiPMat N p * ((shiftOp N) ^ s)ᴴ) μ μ) =
        (((shiftOp N) ^ s *ᵥ psiP N p) μ) * star (((shiftOp N) ^ s *ᵥ psiP N p) μ) := by
      simp only [Matrix.mul_apply, psiPMat_apply, Matrix.conjTranspose_apply, Matrix.mulVec,
        dotProduct, star_sum, star_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hmul, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    congr 1
    have hvec : ((shiftOp N) ^ s *ᵥ psiP N p) μ =
        if N - p + s ≤ μ.1 ∧ μ.1 ≤ N + p + s then
          (((Nat.choose (2 * p) (μ.1 - (N - p + s)) : ℝ) /
            Real.sqrt (Nat.choose (4 * p) (2 * p) : ℝ) : ℝ) : ℂ)
        else 0 := by
      simp only [Matrix.mulVec, dotProduct, shiftOp_pow_apply hN s]
      by_cases hrange : N - p + s ≤ μ.1 ∧ μ.1 ≤ N + p + s
      · simp only [hrange, and_self, ↓reduceIte]
        let x0 : Fin (2 * N) := ⟨μ.1 - s, by omega⟩
        rw [Finset.sum_eq_single x0]
        · have hmod : (x0.1 + s) % (2 * N) = μ.1 := by
            simp only [x0, Nat.sub_add_cancel (by omega : s ≤ μ.1), Nat.mod_eq_of_lt μ.2]
          simp only [hmod, ↓reduceIte, one_mul, psiP_apply]
          have hx0_ge : N - p ≤ x0.1 := by simp only [x0]; omega
          have hsub_eq : x0.1 - (N - p) = μ.1 - (N - p + s) := by simp only [x0]; omega
          simp [hx0_ge, hsub_eq]
        · intro x _ hx
          by_cases hcond : μ.1 = (x.1 + s) % (2 * N)
          · have hneq : x.1 ≠ μ.1 - s := fun heq ↦ hx (Fin.ext heq)
            by_cases h1 : N - p ≤ x.1
            · by_cases h2 : x.1 ≤ N + p
              · exfalso
                have hlt : x.1 + s < 2 * N := by omega
                rw [Nat.mod_eq_of_lt hlt] at hcond
                omega
              · have hgt : 2 * p < x.1 - (N - p) := by omega
                simp [psiP_apply, h1, Nat.choose_eq_zero_of_lt hgt]
            · simp [psiP_apply, h1]
          · simp [hcond]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [hrange, ↓reduceIte]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        by_cases h1 : N - p ≤ x.1
        · by_cases h2 : x.1 ≤ N + p
          · have hlt : x.1 + s < 2 * N := by omega
            have hne : μ.1 ≠ (x.1 + s) % (2 * N) := by
              rw [Nat.mod_eq_of_lt hlt]; omega
            simp [hne]
          · have hgt : 2 * p < x.1 - (N - p) := by omega
            simp [psiP_apply, h1, Nat.choose_eq_zero_of_lt hgt]
        · simp [psiP_apply, h1]
    rw [hvec]
    have hch_pos : (0 : ℝ) < (Nat.choose (4 * p) (2 * p) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hch_pos.le]
    · simp
  have htr_re : ((algo2RoundInstrument M n N p μ (tensorPow n ρ)).trace).re =
      ∑ a : Fin n → ι,
        (∏ r : Fin n, eigenProb hM.isHermitian ρ (a r)) *
        (if N - p + eigenCount hM a ≤ μ.1 ∧ μ.1 ≤ N + p + eigenCount hM a then
          ((Nat.choose (2 * p) (μ.1 - (N - p + eigenCount hM a)) : ℝ) ^ 2) /
            (Nat.choose (4 * p) (2 * p) : ℝ)
        else 0) := by
    rw [htr_conj, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    let S_a := (shiftOp N) ^ (eigenCount hM a)
    have hcell : ((W * (D_A ⊗ₖ psiPMat N p) * Wᴴ).submatrix
        (fun a ↦ (a, μ)) (fun a ↦ (a, μ))).diag a =
        D_A a a * (S_a * psiPMat N p * S_aᴴ) μ μ := by
      simp only [Matrix.diag_apply, Matrix.submatrix_apply, Matrix.mul_apply,
        Matrix.kroneckerMap_apply]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
        · simp only [hW_apply, hWh_apply, ↓reduceIte]
          rw [Finset.sum_mul]
          conv_rhs => rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          dsimp only [S_a]; ring
        · intro c _ hca
          refine Finset.sum_eq_zero fun z _ ↦ ?_
          rw [hW_apply, ite_eq_right_iff.mpr (fun h ↦ (hca h.symm).elim)]; simp
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro c _ hca
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        rw [hWh_apply, ite_eq_right_iff.mpr (fun h ↦ (hca h).elim)]; simp
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hcell, hshift_prob a]
    have hA_val : D_A a a =
        ((∏ r : Fin n, eigenProb hM.isHermitian ρ (a r) : ℝ) : ℂ) := by
      have hDA_eq : D_A =
          tensorPow n ((hM.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * ρ *
            (hM.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)) := by
        simp only [D_A, U_A, tensorPow_conjTranspose, tensorPow_mul]
      rw [hDA_eq, tensorPow_apply, Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      have hpsd := hρ.posSemidef.mul_mul_conjTranspose_same
        (hM.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ
      simp only [conjTranspose_conjTranspose] at hpsd
      have him : (((hM.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * ρ *
          (hM.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)) (a r) (a r)).im = 0 := by
        have hdiag := congrArg (fun M ↦ M (a r) (a r)) hpsd.isHermitian.eq
        simp only [Matrix.conjTranspose_apply, Complex.star_def] at hdiag
        exact Complex.conj_eq_iff_im.mp hdiag
      apply Complex.ext
      · simp [eigenProb_eq]
      · simp [him]
    rw [hA_val, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [htr_re, ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ mul_nonneg
    (Finset.prod_nonneg fun r _ ↦ eigenProb_nonneg hM.isHermitian hρ.posSemidef (a r))
    (by split_ifs <;> positivity))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun r _ ↦
        eigenProb_nonneg hM.isHermitian hρ.posSemidef (a r)),
    Cslib.Probability.PMF.pi_apply,
    ENNReal.ofReal_prod_of_nonneg (fun r _ ↦
      eigenProb_nonneg hM.isHermitian hρ.posSemidef (a r))]
  simp_rw [eigenPMF_apply]
  congr 1
  rw [PMF.map_apply, tsum_fintype]
  by_cases hrange : N - p + eigenCount hM a ≤ μ.1 ∧ μ.1 ≤ N + p + eigenCount hM a
  · simp only [hrange, and_self, ↓reduceIte]
    let y0 : Fin (2 * p + 1) := ⟨μ.1 - (N - p + eigenCount hM a), by omega⟩
    rw [Finset.sum_eq_single y0]
    · have heq : μ = ⟨N - p + y0.1 + eigenCount hM a, by
        have := eigenCount_le hM a; omega⟩ := Fin.ext (by simp only [y0]; omega)
      simp only [heq, ↓reduceIte]
      have hneT : hyperNoisePMF p y0 ≠ ⊤ := PMF.apply_ne_top _ _
      rw [← ENNReal.ofReal_toReal hneT, hyperNoisePMF_toReal]
      have hidx : N - p + y0.1 + eigenCount hM a - (N - p + eigenCount hM a) = y0.1 := by omega
      congr 3
      rw [hidx]
    · intro y _ hy
      have hne : ¬ μ = ⟨N - p + y.1 + eigenCount hM a, by
          have := eigenCount_le hM a; omega⟩ := by
        intro heq
        have hval : μ.1 = N - p + y.1 + eigenCount hM a := congrArg Fin.val heq
        exact hy (Fin.ext (by dsimp only [y0]; omega))
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [hrange, ↓reduceIte, ENNReal.ofReal_zero]
    symm
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    have hne : ¬ μ = ⟨N - p + y.1 + eigenCount hM a, by
        have := eigenCount_le hM a; omega⟩ := by
      intro heq
      have hval := congrArg Fin.val heq
      simp only at hval
      omega
    simp [hne]

/-- Sequential $m$-round instrument of Algorithm 2 (`main.tex:708-722`). -/
def algo2SeqInstrument {m : ℕ} (M : Fin m → Matrix ι ι ℂ) (n N p : ℕ)
    (μ : Fin m → Fin (2 * N)) (σ : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  match m with
  | 0 => σ
  | m' + 1 =>
    algo2RoundInstrument (M (Fin.last m')) n N p (μ (Fin.last m'))
      (algo2SeqInstrument (fun j : Fin m' ↦ M j.castSucc) n N p
        (fun j : Fin m' ↦ μ j.castSucc) σ)

theorem posSemidef_algo2SeqInstrument {m : ℕ} (M : Fin m → Matrix ι ι ℂ) (n N p : ℕ)
    (μ : Fin m → Fin (2 * N)) {σ : Matrix (Fin n → ι) (Fin n → ι) ℂ} (hσ : σ.PosSemidef) :
    (algo2SeqInstrument M n N p μ σ).PosSemidef := by
  induction m with
  | zero => exact hσ
  | succ m ih => exact posSemidef_algo2RoundInstrument _ n N p _ (ih _ _)

/-- Exact sequential $m$-round reduced channel of Algorithm 2. -/
def algo2SeqChannel {m : ℕ} (M : Fin m → Matrix ι ι ℂ) (n N p : ℕ)
    (σ : Matrix (Fin n → ι) (Fin n → ι) ℂ) : Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  match m with
  | 0 => σ
  | m' + 1 =>
    algo2RoundChannel (M (Fin.last m')) n N p
      (algo2SeqChannel (fun j : Fin m' ↦ M j.castSucc) n N p σ)

theorem sum_algo2SeqInstrument_eq_algo2SeqChannel {m : ℕ} (M : Fin m → Matrix ι ι ℂ)
    (n N p : ℕ) (σ : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    ∑ μ : Fin m → Fin (2 * N), algo2SeqInstrument M n N p μ σ =
      algo2SeqChannel M n N p σ := by
  induction m with
  | zero => simp [algo2SeqInstrument, algo2SeqChannel]
  | succ m' ih =>
    let e : (Fin (m' + 1) → Fin (2 * N)) ≃ (Fin m' → Fin (2 * N)) × Fin (2 * N) :=
      { toFun := fun μ ↦ (fun j ↦ μ j.castSucc, μ (Fin.last m'))
        invFun := fun q ↦ Fin.snoc q.1 q.2
        left_inv := fun μ ↦ by ext j; refine Fin.lastCases ?_ ?_ j <;> simp
        right_inv := fun ⟨μ', μm⟩ ↦ by ext <;> simp }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hstep : ∀ (μ' : Fin m' → Fin (2 * N)) (μm : Fin (2 * N)),
        algo2SeqInstrument M n N p (e.symm (μ', μm)) σ =
          algo2RoundInstrument (M (Fin.last m')) n N p μm
            (algo2SeqInstrument (fun j : Fin m' ↦ M j.castSucc) n N p μ' σ) := fun _ _ ↦ by
      simp [e, algo2SeqInstrument]
    simp_rw [hstep, sum_algo2RoundInstrument_eq_algo2RoundChannel, ← algo2RoundChannel_sum, ih]
    rfl

theorem trace_algo2SeqChannel {m : ℕ} {M : Fin m → Matrix ι ι ℂ} (hM : ∀ j, (M j).IsHermitian)
    (n : ℕ) {N p : ℕ} (hpN : p < N) (σ : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
    (algo2SeqChannel M n N p σ).trace = σ.trace := by
  induction m with
  | zero => rfl
  | succ m' ih =>
    rw [algo2SeqChannel, trace_algo2RoundChannel (hM (Fin.last m')) n hpN,
      ih (fun j ↦ hM j.castSucc)]

/-- Exact joint measurement PMF of Algorithm 2 (`main.tex:708-722`) over all $m$ rounds. -/
def algo2PMF {m : ℕ} (ρ : Matrix ι ι ℂ) (hρ : IsDensityMatrix ρ)
    (M : Fin m → Matrix ι ι ℂ) (hM : ∀ j, IsProjector (M j)) (n : ℕ)
    {N p : ℕ} (hpN : p < N) : PMF (Fin m → Fin (2 * N)) :=
  PMF.ofFintype
    (fun μ ↦ ENNReal.ofReal ((algo2SeqInstrument M n N p μ (tensorPow n ρ)).trace).re)
    (by
      have hnonneg : ∀ μ, 0 ≤ ((algo2SeqInstrument M n N p μ (tensorPow n ρ)).trace).re := by
        intro μ
        have hpsd := posSemidef_algo2SeqInstrument M n N p μ
          (isDensityMatrix_tensorPow n hρ).posSemidef
        have htr : 0 ≤ (algo2SeqInstrument M n N p μ (tensorPow n ρ)).trace := by
          simpa [Matrix.mul_one] using
            Matrix.PosSemidef.trace_mul_nonneg hpsd Matrix.PosSemidef.one
        exact (Complex.le_def.mp htr).1
      rw [← ENNReal.ofReal_sum_of_nonneg (fun μ _ ↦ hnonneg μ), ← Complex.re_sum,
        ← Matrix.trace_sum, sum_algo2SeqInstrument_eq_algo2SeqChannel,
        trace_algo2SeqChannel (fun j ↦ (hM j).isHermitian) n hpN,
        (isDensityMatrix_tensorPow n hρ).trace_eq_one, Complex.one_re, ENNReal.ofReal_one])

/-- Intermediate perturbed state
$\rho_{j+1} = e^{-i \theta_{l_j} M_j} \rho_j e^{i \theta_{l_j} M_j}$ evolving over prior
Fourier outcomes `l : Fin t → Fin (2 * N)` (`main.tex:789`). -/
def algo2PerturbedState {m : ℕ} (ρ : Matrix ι ι ℂ) (M : Fin m → Matrix ι ι ℂ) (N : ℕ) :
    ∀ {t : ℕ} (_ht : t ≤ m), (Fin t → Fin (2 * N)) → Matrix ι ι ℂ
  | 0, _, _ => ρ
  | t + 1, ht, l =>
    algo2PhaseKickback (M ⟨t, ht⟩) (genTEigenval N (l (Fin.last t)))
      (algo2PerturbedState ρ M N (Nat.le_of_succ_le ht) (fun j : Fin t ↦ l j.castSucc))

theorem algo2PerturbedState_zero {m : ℕ} (ρ : Matrix ι ι ℂ) (M : Fin m → Matrix ι ι ℂ) (N : ℕ)
    (h0 : 0 ≤ m) (l : Fin 0 → Fin (2 * N)) :
    algo2PerturbedState ρ M N h0 l = ρ := by
  rw [algo2PerturbedState]

theorem algo2PerturbedState_succ {m : ℕ} (ρ : Matrix ι ι ℂ) (M : Fin m → Matrix ι ι ℂ) (N : ℕ)
    {t : ℕ} (ht : t + 1 ≤ m) (l : Fin (t + 1) → Fin (2 * N)) :
    algo2PerturbedState ρ M N ht l =
      algo2PhaseKickback (M ⟨t, ht⟩) (genTEigenval N (l (Fin.last t)))
        (algo2PerturbedState ρ M N (Nat.le_of_succ_le ht) (fun j : Fin t ↦ l j.castSucc)) := by
  rw [algo2PerturbedState]

theorem isDensityMatrix_algo2PerturbedState {m : ℕ} {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    {M : Fin m → Matrix ι ι ℂ} (hM : ∀ j, (M j).IsHermitian) (N : ℕ) :
    ∀ {t : ℕ} (ht : t ≤ m) (l : Fin t → Fin (2 * N)),
      IsDensityMatrix (algo2PerturbedState ρ M N ht l)
  | 0, _, _ => hρ
  | t + 1, ht, _ =>
    isDensityMatrix_algo2PhaseKickback
      (isDensityMatrix_algo2PerturbedState hρ hM N (Nat.le_of_succ_le ht) _)
      (hM ⟨t, ht⟩) _

/-- Inductive Fourier phase-kickback mixture identity for `algo2SeqChannel` (`main.tex:724,789`). -/
theorem algo2SeqChannel_tensorPow {m : ℕ} (ρ : Matrix ι ι ℂ) {M : Fin m → Matrix ι ι ℂ}
    (hM : ∀ j, (M j).IsHermitian) (n : ℕ) {N p : ℕ} (hpN : p < N) :
    ∀ {t : ℕ} (ht : t ≤ m),
      algo2SeqChannel (fun j : Fin t ↦ M ⟨j.1, lt_of_lt_of_le j.2 ht⟩) n N p (tensorPow n ρ) =
        ∑ l : Fin t → Fin (2 * N),
          ((∏ j : Fin t, fourierProb N p (l j) : ℝ) : ℂ) •
            tensorPow n (algo2PerturbedState ρ M N ht l)
  | 0, _ => by
    have huniq : ∀ l : Fin 0 → Fin (2 * N), l = Fin.elim0 := fun l ↦ funext fun i ↦ Fin.elim0 i
    rw [algo2SeqChannel, Finset.sum_eq_single Fin.elim0]
    · simp [algo2PerturbedState]
    · intro l _ hl; exact (hl (huniq l)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  | t + 1, ht => by
    have ih := algo2SeqChannel_tensorPow ρ hM n hpN (Nat.le_of_succ_le ht)
    rw [algo2SeqChannel]
    have hfn : (fun j : Fin t ↦ M ⟨(j.castSucc).1, lt_of_lt_of_le j.castSucc.2 ht⟩) =
        (fun j : Fin t ↦ M ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le ht)⟩) := rfl
    have hlast : M ⟨(Fin.last t).1, lt_of_lt_of_le (Fin.last t).2 ht⟩ = M ⟨t, ht⟩ := rfl
    rw [hfn, hlast, ih, algo2RoundChannel_sum]
    simp_rw [algo2RoundChannel_smul, algo2RoundChannel_tensorPow (hM ⟨t, ht⟩) n hpN,
      Finset.smul_sum, smul_smul]
    let e : (Fin (t + 1) → Fin (2 * N)) ≃ (Fin t → Fin (2 * N)) × Fin (2 * N) :=
      { toFun := fun l ↦ (fun j ↦ l j.castSucc, l (Fin.last t))
        invFun := fun q ↦ Fin.snoc q.1 q.2
        left_inv := fun l ↦ by ext j; refine Fin.lastCases ?_ ?_ j <;> simp
        right_inv := fun ⟨l', lt⟩ ↦ by ext <;> simp }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l' _ ↦ Finset.sum_congr rfl fun lt _ ↦ ?_
    rw [Fin.prod_univ_castSucc]
    simp [e, algo2PerturbedState, Complex.ofReal_mul]

/-- Marginal trace lemma for `algo2SeqInstrument`. -/
theorem sum_algo2SeqInstrument_marginal {m : ℕ} {M : Fin m → Matrix ι ι ℂ}
    (hM : ∀ j, (M j).IsHermitian) (n : ℕ) {N p : ℕ} (hpN : p < N)
    (σ : Matrix (Fin n → ι) (Fin n → ι) ℂ) (i : Fin m) (μi : Fin (2 * N)) :
    (∑ μ ∈ Finset.univ.filter (fun μ : Fin m → Fin (2 * N) ↦ μ i = μi),
      (algo2SeqInstrument M n N p μ σ).trace) =
    (algo2RoundInstrument (M i) n N p μi
      (algo2SeqChannel (fun j : Fin i.1 ↦ M ⟨j.1, lt_trans j.2 i.2⟩) n N p σ)).trace := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m' ih =>
    let e : (Fin (m' + 1) → Fin (2 * N)) ≃ (Fin m' → Fin (2 * N)) × Fin (2 * N) :=
      { toFun := fun μ ↦ (fun j ↦ μ j.castSucc, μ (Fin.last m'))
        invFun := fun q ↦ Fin.snoc q.1 q.2
        left_inv := fun μ ↦ by ext j; refine Fin.lastCases ?_ ?_ j <;> simp
        right_inv := fun ⟨μ', μm⟩ ↦ by ext <;> simp }
    have hfilter : (∑ μ ∈ Finset.univ.filter (fun μ : Fin (m' + 1) → Fin (2 * N) ↦ μ i = μi),
        (algo2SeqInstrument M n N p μ σ).trace) =
      ∑ q : (Fin m' → Fin (2 * N)) × Fin (2 * N),
        if e.symm q i = μi then (algo2SeqInstrument M n N p (e.symm q) σ).trace else 0 := by
      rw [Finset.sum_filter, ← Equiv.sum_comp e.symm]
    rw [hfilter, Fintype.sum_prod_type]
    have hstep : ∀ (μ' : Fin m' → Fin (2 * N)) (μm : Fin (2 * N)),
        algo2SeqInstrument M n N p (e.symm (μ', μm)) σ =
          algo2RoundInstrument (M (Fin.last m')) n N p μm
            (algo2SeqInstrument (fun j : Fin m' ↦ M j.castSucc) n N p μ' σ) := fun _ _ ↦ by
      simp [e, algo2SeqInstrument]
    refine Fin.lastCases ?_ ?_ i
    · have hcond : ∀ (μ' : Fin m' → Fin (2 * N)) (μm : Fin (2 * N)),
          e.symm (μ', μm) (Fin.last m') = μm := fun _ _ ↦ by simp [e]
      simp_rw [hcond, hstep]
      have hinner : ∀ μ' : Fin m' → Fin (2 * N),
          (∑ μm : Fin (2 * N), if μm = μi then
            (algo2RoundInstrument (M (Fin.last m')) n N p μm
              (algo2SeqInstrument (fun j : Fin m' ↦ M j.castSucc) n N p μ' σ)).trace else 0) =
          (algo2RoundInstrument (M (Fin.last m')) n N p μi
            (algo2SeqInstrument (fun j : Fin m' ↦ M j.castSucc) n N p μ' σ)).trace := fun μ' ↦ by
        rw [Finset.sum_eq_single μi]
        · simp
        · intro μm _ hμm; simp [hμm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hinner, ← Matrix.trace_sum, ← algo2RoundInstrument_sum,
        sum_algo2SeqInstrument_eq_algo2SeqChannel]
      rfl
    · intro i'
      have hcond : ∀ (μ' : Fin m' → Fin (2 * N)) (μm : Fin (2 * N)),
          e.symm (μ', μm) i'.castSucc = μ' i' := fun _ _ ↦ by simp [e]
      simp_rw [hcond, hstep]
      have hinner : ∀ μ' : Fin m' → Fin (2 * N),
          (∑ μm : Fin (2 * N), if μ' i' = μi then
            (algo2RoundInstrument (M (Fin.last m')) n N p μm
              (algo2SeqInstrument (fun j : Fin m' ↦ M j.castSucc) n N p μ' σ)).trace else 0) =
          if μ' i' = μi then
            (algo2SeqInstrument (fun j : Fin m' ↦ M j.castSucc) n N p μ' σ).trace else 0 :=
        fun μ' ↦ by
          by_cases hμ : μ' i' = μi
          · simp only [hμ, ↓reduceIte, ← Matrix.trace_sum,
              sum_algo2RoundInstrument_eq_algo2RoundChannel,
              trace_algo2RoundChannel (hM (Fin.last m')) n hpN]
          · simp [hμ]
      simp_rw [hinner, ← Finset.sum_filter]
      exact ih (fun j ↦ hM j.castSucc) i'

/-- Exact $i$-th marginal theorem for Algorithm 2 (`main.tex:724,787-789`):
for every `i : Fin m`, the $i$-th measurement outcome of Algorithm 2 on $\rho^{\otimes n}$ has the
exact distribution of sampling independent Fourier outcomes `l : Fin i.1 → Fin (2 * N)` from
`fourierPiPMF hpN i.1` and then running the single-projector procedure on
`(algo2PerturbedState ρ M N i.2.le l)^⊗n`. -/
theorem algo2PMF_map_eval {m : ℕ} (ρ : Matrix ι ι ℂ) (hρ : IsDensityMatrix ρ)
    (M : Fin m → Matrix ι ι ℂ) (hM : ∀ j, IsProjector (M j)) (n : ℕ)
    {N p : ℕ} (hpN : p < N) (i : Fin m) :
    (algo2PMF ρ hρ M hM n hpN).map (fun μ ↦ μ i) =
      (fourierPiPMF hpN i.1).bind fun l ↦
        algo2SinglePMF
          (algo2PerturbedState ρ M N i.2.le l)
          (isDensityMatrix_algo2PerturbedState hρ (fun j ↦ (hM j).isHermitian) N i.2.le l)
          (M i) (hM i).isHermitian n hpN := by
  ext μi
  have hL : ((algo2PMF ρ hρ M hM n hpN).map (fun μ ↦ μ i)) μi =
      ENNReal.ofReal ((algo2RoundInstrument (M i) n N p μi
        (algo2SeqChannel (fun j : Fin i.1 ↦ M ⟨j.1, lt_trans j.2 i.2⟩) n N p
          (tensorPow n ρ))).trace).re := by
    rw [PMF.map_apply, tsum_fintype]
    trans (∑ μ ∈ Finset.univ.filter (fun μ : Fin m → Fin (2 * N) ↦ μ i = μi),
        ENNReal.ofReal ((algo2SeqInstrument M n N p μ (tensorPow n ρ)).trace).re)
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      by_cases h : μ i = μi
      · simp [algo2PMF, h]
      · simp [h, Ne.symm h]
    · rw [← ENNReal.ofReal_sum_of_nonneg (fun μ _ ↦ by
        have hpsd := posSemidef_algo2SeqInstrument M n N p μ
          (isDensityMatrix_tensorPow n hρ).posSemidef
        have htr : 0 ≤ (algo2SeqInstrument M n N p μ (tensorPow n ρ)).trace := by
          simpa [Matrix.mul_one] using
            Matrix.PosSemidef.trace_mul_nonneg hpsd Matrix.PosSemidef.one
        exact (Complex.le_def.mp htr).1), ← Complex.re_sum,
        sum_algo2SeqInstrument_marginal (fun j ↦ (hM j).isHermitian) n hpN]
  rw [hL, PMF.bind_apply, tsum_fintype,
    algo2SeqChannel_tensorPow ρ (fun j ↦ (hM j).isHermitian) n hpN i.2.le,
    algo2RoundInstrument_sum, Matrix.trace_sum]
  simp_rw [algo2RoundInstrument_smul, Matrix.trace_smul, Complex.re_sum]
  have hterm : ∀ l : Fin i.1 → Fin (2 * N),
      (((∏ j : Fin i.1, fourierProb N p (l j) : ℝ) : ℂ) •
        (algo2RoundInstrument (M i) n N p μi
          (tensorPow n (algo2PerturbedState ρ M N i.2.le l))).trace).re =
      (∏ j : Fin i.1, fourierProb N p (l j)) *
        ((algo2RoundInstrument (M i) n N p μi
          (tensorPow n (algo2PerturbedState ρ M N i.2.le l))).trace).re := fun l ↦ by
    simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  simp_rw [hterm]
  rw [ENNReal.ofReal_sum_of_nonneg (fun l _ ↦ mul_nonneg
    (Finset.prod_nonneg fun j _ ↦ fourierProb_nonneg N p (l j))
    (trace_algo2RoundInstrument_nonneg (M i) n N p μi
      (isDensityMatrix_tensorPow n
        (isDensityMatrix_algo2PerturbedState hρ (fun j ↦ (hM j).isHermitian)
          N i.2.le l)).posSemidef))]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun j _ ↦ fourierProb_nonneg N p (l j)),
    fourierPiPMF_apply, algo2SinglePMF, PMF.ofFintype_apply,
    ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ fourierProb_nonneg N p (l j))]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ (fourierPMF_apply hpN (l j)).symm

end Algo2Channel

end Papers.arxiv_2411_01420
