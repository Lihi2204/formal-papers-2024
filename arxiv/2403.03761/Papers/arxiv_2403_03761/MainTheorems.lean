module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yin Mo, Lei Zhang, Yu-Ao Chen, Yingjian
   Liu, Tengxiang Lin, Xin Wang, "Parameterized quantum comb and simpler circuits for reversing
   unknown qubit-unitary operations", arXiv:2403.03761 (v2), https://arxiv.org/abs/2403.03761,
   DOI: https://doi.org/10.1038/s41534-025-00979-1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_03761.PQCombFramework
public import Papers.arxiv_2403_03761.PauliAndGates
public import Papers.arxiv_2403_03761.StageVerification

import PaperLib.InformationTheory.QuantumChannel.SequentialComb
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Main Theorems: Deterministic 3-Ancilla Qubit Unitary Inversion (`C_IV` and `C_V`)

This module formalizes the main theorems of Mo, Zhang, Chen, Liu, Lin, and Wang,
*"Parameterized quantum comb and simpler circuits for reversing unknown qubit-unitary operations"*
(`arXiv:2403.03761v2`), under standard Lean axioms, building on `StageVerification`:

1. **Theorem 1 (`thm:4 3`, 4 calls, 3 ancillas)**: `thm_4_3_partial_trace` (partial trace over
   qubits `2, 3` gives `|0⟩⟨0|₁ ⊗ U⁻¹|ψ⟩⟨ψ|U` for every `U ∈ U(2)` and every unitary `F` with
   `F|00⟩ = |0^⊥⟩`), `thm_4_3_circuitC4_exists`, `combC4Of_eval`, `combC4_eval`, and
   `combC4_haar_loss_eq_zero`.
2. **Corollary 2 (`coro:5 3`, 5 calls, 3 ancillas)**: `coro_5_3_su2` (exact vector equality
   `C_V(g)|000,ψ⟩ = |000⟩ ⊗ g⁻¹|ψ⟩` for `g ∈ SU(2)`), `coro_5_3_u2_phase` (exact scalar phase
   `(U.det)^3` and pure-state equality for all `U ∈ U(2)`), `coro_5_3_circuitC5_exists`,
   `combC5Of_eval`, `combC5_eval`, and `combC5_haar_loss_eq_zero`.
3. **Non-vacuity witnesses and errata counterexamples**: concrete verification at `hadamardH` and
   compiling counterexamples documenting the source discrepancies recorded in
   `README.md#formalization-notes`.

All declarations live in `namespace Papers.«arxiv-2403.03761»`.
-/

public section

noncomputable section

open QuantumInformation
open scoped CStarAlgebra ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2403_03761

/-! ### 1. Main Theorems: `thm:4 3` and `coro:5 3` on `U(2)` and `SU(2)` -/

section MainResults

/-- Index permutation moving ancillas `(q₂, q₃)` to the left of `(q₁, q₄)` for `Tr₂₃`. -/
def q4Split23Equiv : Qubit4 ≃ (Fin 2 × Fin 2) × (Fin 2 × Fin 2) where
  toFun p := (p.1.2, (p.1.1, p.2))
  invFun p := ((p.2.1, p.1), p.2.2)
  left_inv p := by rcases p with ⟨⟨_, _⟩, _⟩; rfl
  right_inv p := by rcases p with ⟨_, ⟨_, _⟩⟩; rfl

theorem q4Split23Equiv_symm_apply (a : Fin 2 × Fin 2) (b : Fin 2 × Fin 2) :
    q4Split23Equiv.symm (a, b) = ((b.1, a), b.2) := by rfl

private lemma unitary_inv_smul {α : ℂ} (hα : α * star α = 1)
    {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    (α • M)⁻¹ = star α • M⁻¹ := by
  have hM1 : M * M⁻¹ = 1 := by
    have hu : M * Mᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hM
    rw [Matrix.inv_eq_right_inv hu]
    exact hu
  refine Matrix.inv_eq_right_inv ?_
  rw [smul_mul_smul_comm, hα, one_smul, hM1]

private lemma circuitC4Of_unitary_mulVec
    {F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hF : F ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) (hF0 : F *ᵥ ket00 = ket0Perp)
    {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ∃ anc : Anc3 → ℂ, (∑ a : Anc3, anc a * star (anc a) = 1) ∧
      (∀ φ : Fin 2 → ℂ, circuitC4Of F U *ᵥ psiIn φ = kronVec anc (U⁻¹ *ᵥ φ)) ∧
      (∃ (β : ℂ) (g : TauCeti.SU2), β * star β = 1 ∧ anc = β • kronVec ket0 (chi23 g)) := by
  obtain ⟨α, g, hα, rfl⟩ := unitary_eq_phase_mul_su2 U hU
  have hgU : (g : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    Matrix.specialUnitaryGroup_le_unitaryGroup g.2
  have hinv : (α • (g : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ =
      star α • (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ := unitary_inv_smul hα hgU
  have hα' : star α * α = 1 := (mul_comm (star α) α).trans hα
  refine ⟨(α ^ 5) • kronVec ket0 (chi23 g), ?_, ?_, α ^ 5, g, ?_, rfl⟩
  · have hnorm1 : ∑ a : Anc3, kronVec ket0 (chi23 g) a * star (kronVec ket0 (chi23 g) a) = 1 := by
      rw [sum_mul_star_kronVec, ket0_norm, chi23_norm, mul_one]
    have hpow : (α ^ 5) * star (α ^ 5) = 1 := by
      rw [star_pow, ← mul_pow, hα, one_pow]
    calc ∑ a : Anc3, ((α ^ 5 • kronVec ket0 (chi23 g)) a) *
            star ((α ^ 5 • kronVec ket0 (chi23 g)) a)
        = (α ^ 5 * star (α ^ 5)) *
            ∑ a : Anc3, kronVec ket0 (chi23 g) a * star (kronVec ket0 (chi23 g) a) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp only [Pi.smul_apply, smul_eq_mul, star_mul']; ring
      _ = 1 := by rw [hpow, hnorm1, mul_one]
  · intro φ
    rw [circuitC4Of_smul, Matrix.smul_mulVec, circuitC4Of_su2_mulVec hF hF0 g φ, psiOut_def,
      hinv, Matrix.smul_mulVec, kronVec_smul_right, kronVec_smul_left, smul_smul]
    congr 2
    calc α ^ 4 = α ^ 4 * (star α * α) := by rw [hα', mul_one]
      _ = star α * α ^ 5 := by ring
  · rw [star_pow, ← mul_pow, hα, one_pow]

/-- **Theorem 1 (`thm:4 3`) — Partial-trace form for all `U ∈ U(2)` and unitary `F`**:
$$\mathrm{Tr}_{23}\bigl[C_{\mathrm{IV}}(U)\lvert 000,\psi\rangle\!\langle 000,\psi\rvert
C_{\mathrm{IV}}(U)^{\dagger}\bigr]
= \lvert 0\rangle\!\langle 0\rvert_1 \otimes U^{-1}\lvert\psi\rangle\!\langle\psi\rvert U.$$ -/
theorem thm_4_3_partial_trace
    {F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hF : F ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) (hF0 : F *ᵥ ket00 = ket0Perp)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (ψ : Fin 2 → ℂ) :
    CStarMatrix.partialTraceLeftCP (Fin 2 × Fin 2) (Fin 2 × Fin 2)
        (CStarMatrix.reindexₐ ℂ ℂ q4Split23Equiv
          (CStarMatrix.pureState (circuitC4Of F U *ᵥ psiIn ψ))) =
      CStarMatrix.ofMatrix
        (CStarMatrix.ofMatrix.symm (CStarMatrix.pureState ket0) ⊗ₖ
          CStarMatrix.ofMatrix.symm (CStarMatrix.pureState (U⁻¹ *ᵥ ψ))) := by
  obtain ⟨anc, _, hvec, β, g, hβ, rfl⟩ := circuitC4Of_unitary_mulVec hF hF0 hU
  rw [hvec ψ]
  have hre :
      CStarMatrix.reindexₐ ℂ ℂ q4Split23Equiv
          (CStarMatrix.pureState (kronVec (β • kronVec ket0 (chi23 g)) (U⁻¹ *ᵥ ψ))) =
        CStarMatrix.pureState
          (fun p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) ↦
            (β * chi23 g p.1) * kronVec ket0 (U⁻¹ *ᵥ ψ) p.2) := by
    ext ⟨q23₁, q1₁, q4₁⟩ ⟨q23₂, q1₂, q4₂⟩
    have hidx (M : CStarMatrix Qubit4 Qubit4 ℂ)
        (a b : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :
        CStarMatrix.reindexₐ ℂ ℂ q4Split23Equiv M a b =
          M (q4Split23Equiv.symm a) (q4Split23Equiv.symm b) := rfl
    rw [hidx, q4Split23Equiv_symm_apply, q4Split23Equiv_symm_apply]
    simp only [CStarMatrix.pureState_apply, kronVec_apply, Pi.smul_apply, smul_eq_mul, star_mul']
    ring
  rw [hre, partialTraceLeftCP_pureState_prod (fun q ↦ β * chi23 g q)
    (kronVec ket0 (U⁻¹ *ᵥ ψ))]
  have hnorm : ∑ q23 : Fin 2 × Fin 2,
      (β * chi23 g q23) * star (β * chi23 g q23) = 1 := by
    calc ∑ q23 : Fin 2 × Fin 2, (β * chi23 g q23) * star (β * chi23 g q23)
        = (β * star β) * ∑ q23 : Fin 2 × Fin 2, chi23 g q23 * star (chi23 g q23) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q23 _ ↦ ?_
          simp only [star_mul']; ring
      _ = 1 := by rw [hβ, chi23_norm g, mul_one]
  rw [hnorm, one_smul]
  ext ⟨q1₁, q4₁⟩ ⟨q1₂, q4₂⟩
  fin_cases q1₁ <;> fin_cases q1₂ <;> simp [CStarMatrix.pureState_apply, kronVec_apply]

/-- **Theorem 1 (`thm:4 3`) — Existential witness with explicit 4-call circuit `circuitC4`**:
there exists a 4-query 3-ancilla quantum circuit `C_IV(U)` built from five `U`-independent
unitary teeth `V : Fin 5 → U(Qubit4)` and four calls of `U` satisfying the partial-trace
inversion equation for every `U ∈ U(2)` and qubit state `ψ`. -/
theorem thm_4_3_circuitC4_exists :
    ∃ (C : Matrix (Fin 2) (Fin 2) ℂ → Matrix Qubit4 Qubit4 ℂ)
      (V : Fin 5 → Matrix Qubit4 Qubit4 ℂ),
      (∀ k : Fin 5, V k ∈ Matrix.unitaryGroup Qubit4 ℂ) ∧
      (∀ U : Matrix (Fin 2) (Fin 2) ℂ, C U = unitaryChainOp V (fun _ : Fin 4 ↦ U)) ∧
      (∀ {U}, U ∈ Matrix.unitaryGroup (Fin 2) ℂ → C U ∈ Matrix.unitaryGroup Qubit4 ℂ) ∧
      ∀ (U : Matrix (Fin 2) (Fin 2) ℂ), U ∈ Matrix.unitaryGroup (Fin 2) ℂ →
        ∀ (ψ : Fin 2 → ℂ),
          CStarMatrix.partialTraceLeftCP (Fin 2 × Fin 2) (Fin 2 × Fin 2)
              (CStarMatrix.reindexₐ ℂ ℂ q4Split23Equiv
                (CStarMatrix.pureState (C U *ᵥ psiIn ψ))) =
          CStarMatrix.ofMatrix
            (CStarMatrix.ofMatrix.symm (CStarMatrix.pureState ket0) ⊗ₖ
              CStarMatrix.ofMatrix.symm (CStarMatrix.pureState (U⁻¹ *ᵥ ψ))) :=
  ⟨circuitC4, teethC4 concreteGateF,
    teethC4_mem_unitary concreteGateF concreteGateF_mem_unitary,
    fun U ↦ by rw [circuitC4_def]; exact (unitaryChainOp_teethC4 concreteGateF U).symm,
    fun hU ↦ circuitC4_mem_unitary hU,
    fun U hU ψ ↦ by
      rw [circuitC4_def]
      exact thm_4_3_partial_trace concreteGateF_mem_unitary concreteGateF_mulVec_ket00 U hU ψ⟩

private lemma mul_outerProd_mul_conjTranspose {n : Type*} [Fintype n]
    (M : Matrix n n ℂ) (u v : n → ℂ) :
    M * Matrix.of (fun i j ↦ u i * star (v j)) * Mᴴ =
      Matrix.of fun i j ↦ (M *ᵥ u) i * star ((M *ᵥ v) j) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, Matrix.mulVec,
    dotProduct, star_sum, star_mul']
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

private lemma partialTraceLeft_kronVec_outerProd
    {A S : Type*} [Fintype A] [Fintype S]
    (anc : A → ℂ) (hanc : ∑ a : A, anc a * star (anc a) = 1) (u v : S → ℂ) :
    CStarMatrix.partialTraceLeftCP A S
        (CStarMatrix.ofMatrix (Matrix.of fun p q : A × S ↦
          kronVec anc u p * star (kronVec anc v q))) =
      CStarMatrix.ofMatrix (Matrix.of fun i j : S ↦ u i * star (v j)) := by
  ext i j
  simp only [CStarMatrix.partialTraceLeftCP_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
    kronVec_apply]
  have hsum :
      (∑ a : A, (anc a * u i) * star (anc a * v j)) =
        (∑ a : A, anc a * star (anc a)) * (u i * star (v j)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [star_mul']; ring
  rw [hsum, hanc, one_mul]

private lemma comb_eval_of_unitary_anc_reset {m : ℕ}
    (V : Fin (m + 1) → Matrix Qubit4 Qubit4 ℂ)
    (hV : ∀ k, V k ∈ Matrix.unitaryGroup Qubit4 ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (anc : Anc3 → ℂ) (hanc : ∑ a : Anc3, anc a * star (anc a) = 1)
    (hact : ∀ φ : Fin 2 → ℂ,
      unitaryChainOp V (fun _ ↦ U) *ᵥ psiIn φ = kronVec anc (U⁻¹ *ᵥ φ)) :
    (SequentialComb.ofUnitaryTeeth (CStarMatrix.pureState ket000)
        (CStarMatrix.isDensityMatrix_pureState ket000_norm) V hV).eval
        (fun _ ↦ QuantumChannel.ofUnitary U hU) =
      QuantumChannel.ofUnitary U⁻¹ (inv_mem_unitaryGroup hU) := by
  refine QuantumChannel.ext fun X ↦ ?_
  rw [CStarMatrix.matrix_eq_sum_stdBasis X]
  simp_rw [map_sum, map_smul]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  congr 1
  rw [SequentialComb.eval_ofUnitaryTeeth, QuantumChannel.ofUnitary_apply]
  have hkron :
      CStarMatrix.ofMatrix.symm (CStarMatrix.pureState ket000) ⊗ₖ
          CStarMatrix.ofMatrix.symm (CStarMatrix.stdBasis p q) =
        Matrix.of fun r s : Qubit4 ↦
          psiIn (Pi.single p 1) r * star (psiIn (Pi.single q 1) s) := by
    ext ⟨a₁, s₁⟩ ⟨a₂, s₂⟩
    simp only [Matrix.kronecker_apply, CStarMatrix.ofMatrix_symm_apply,
      CStarMatrix.pureState_apply, CStarMatrix.stdBasis_apply, Matrix.of_apply,
      psiIn_def, kronVec_apply, Pi.single_apply, star_mul']
    by_cases hp : p = s₁ <;> by_cases hq : q = s₂ <;>
      simp [hp, hq, eq_comm]
  rw [hkron, mul_outerProd_mul_conjTranspose, hact (Pi.single p 1), hact (Pi.single q 1),
    partialTraceLeft_kronVec_outerProd anc hanc]
  have hrhs :
      CStarMatrix.ofMatrix U⁻¹ * CStarMatrix.stdBasis p q *
          (CStarMatrix.ofMatrix U⁻¹).conjTranspose =
        CStarMatrix.ofMatrix
          (U⁻¹ * Matrix.of (fun i j ↦ (Pi.single p 1 : Fin 2 → ℂ) i *
            star ((Pi.single q 1 : Fin 2 → ℂ) j)) * (U⁻¹)ᴴ) := by
    apply CStarMatrix.ofMatrix.symm.injective
    simp only [CStarMatrix.ofMatrix_symm_mul, Equiv.symm_apply_apply]
    congr 1
    congr 1
    ext i j
    simp only [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.stdBasis_apply, Matrix.of_apply,
      Pi.single_apply]
    fin_cases i <;> fin_cases j <;> fin_cases p <;> fin_cases q <;> simp
  rw [hrhs, mul_outerProd_mul_conjTranspose]

/-- Sequential comb `combC4Of F hF` implements `QuantumChannel.ofUnitary U⁻¹`
for all `U ∈ U(2)`. -/
theorem combC4Of_eval {F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hF : F ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) (hF0 : F *ᵥ ket00 = ket0Perp)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    (combC4Of F hF).eval (fun _ ↦ QuantumChannel.ofUnitary U hU) =
      QuantumChannel.ofUnitary U⁻¹ (inv_mem_unitaryGroup hU) := by
  obtain ⟨anc, hanc, hact, _⟩ := circuitC4Of_unitary_mulVec hF hF0 hU
  rw [combC4Of_def]
  exact comb_eval_of_unitary_anc_reset (teethC4 F) (teethC4_mem_unitary F hF) U hU anc hanc
    fun φ ↦ by rw [unitaryChainOp_teethC4, hact φ]

/-- Concrete 4-slot sequential comb `combC4` implements `U⁻¹` for all `U ∈ U(2)`. -/
theorem combC4_eval (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    combC4.eval (fun _ ↦ QuantumChannel.ofUnitary U hU) =
      QuantumChannel.ofUnitary U⁻¹ (inv_mem_unitaryGroup hU) := by
  rw [combC4_def]
  exact combC4Of_eval concreteGateF_mem_unitary concreteGateF_mulVec_ket00 U hU

/-- **Theorem 1 in the PQComb framework**: `combC4` achieves unit Haar-averaged process fidelity
and zero normalized Haar comb loss against `haarInversionPerfOp 4`. -/
theorem combC4_haar_loss_eq_zero :
    (CStarMatrix.trace (combC4.choiOperator * ((4 : ℂ)⁻¹ • haarInversionPerfOp 4))).re = 1 ∧
      combLoss (fun _ : Unit ↦ combC4) ((4 : ℂ)⁻¹ • haarInversionPerfOp 4) () = 0 :=
  combLoss_haarInversionPerfOp_eq_zero_of_exact (fun _ : Unit ↦ combC4) () fun U ↦
    combC4_eval (U : Matrix (Fin 2) (Fin 2) ℂ) (Matrix.specialUnitaryGroup_le_unitaryGroup U.2)

/-- **Corollary 2 (`coro:5 3`) — Exact vector reset for all `g ∈ SU(2)`**:
$$C_{\mathrm{V}}(g)\lvert 000,\psi\rangle = \lvert 000\rangle \otimes g^{-1}\lvert\psi\rangle.$$ -/
theorem coro_5_3_su2 {F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hF : F ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) (hF0 : F *ᵥ ket00 = ket0Perp)
    (g : TauCeti.SU2) (ψ : Fin 2 → ℂ) :
    circuitC5Of F (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ psiIn ψ =
      kronVec ket000 ((g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ *ᵥ ψ) := by
  let U := (g : Matrix (Fin 2) (Fin 2) ℂ)
  let Uinv := U⁻¹
  have hIV : circuitC5Of F U *ᵥ psiIn ψ = (gateH23 * gateQU U) *ᵥ psiIV g ψ := by
    dsimp only [U]
    rw [circuitC5Of_def, ← stages_to_psiIV hF hF0 g ψ]
    simp only [Matrix.mulVec_mulVec, mul_assoc]
  have hterm (P : Matrix (Fin 2) (Fin 2) ℂ) (hP : P * P = 1) :
      (P * U * P) * (P * Uinv * P * Uinv) = Uinv := by
    calc (P * U * P) * (P * Uinv * P * Uinv)
        = (P * U * (P * P) * Uinv * P) * Uinv := by simp only [mul_assoc]
      _ = P * (U * Uinv) * P * Uinv := by rw [hP, mul_one]; simp only [mul_assoc]
      _ = (P * P) * Uinv := by rw [su2_mul_inv_self g, mul_one]
      _ = Uinv := by rw [hP, one_mul]
  have hUU : U * (Uinv * Uinv) = Uinv := by
    rw [← mul_assoc U Uinv Uinv, su2_mul_inv_self g, one_mul]
  rw [hIV, ← Matrix.mulVec_mulVec, psiIV_def, Matrix.mulVec_smul, gateQU_mulVec_linComb23]
  simp only [Matrix.mulVec_mulVec]
  dsimp only [U, Uinv]
  rw [hUU, hterm pauliX pauliX_mul_self, hterm pauliY pauliY_mul_self,
    hterm pauliZ pauliZ_mul_self, Matrix.mulVec_smul, gateH23_mulVec_linComb23, smul_smul]
  have hadd : (Uinv *ᵥ ψ + Uinv *ᵥ ψ + Uinv *ᵥ ψ + Uinv *ᵥ ψ) = (4 : ℂ) • (Uinv *ᵥ ψ) := by
    module
  have hsub : (Uinv *ᵥ ψ - Uinv *ᵥ ψ + Uinv *ᵥ ψ - Uinv *ᵥ ψ) = 0 := by module
  have hsub2 : (Uinv *ᵥ ψ + Uinv *ᵥ ψ - Uinv *ᵥ ψ - Uinv *ᵥ ψ) = 0 := by module
  have hsub3 : (Uinv *ᵥ ψ - Uinv *ᵥ ψ - Uinv *ᵥ ψ + Uinv *ᵥ ψ) = 0 := by module
  rw [hadd, hsub, hsub2, hsub3, linComb23_def]
  simp only [kronVec_zero_right, add_zero]
  rw [kronVec_smul_right, smul_smul, show (1 / 2 : ℂ) * (1 / 2 : ℂ) * (4 : ℂ) = 1 by norm_num,
    one_smul, ket000_def]

/-- **Corollary 2 (`coro:5 3`) — General `U(2)` phase law and pure-state equality**:
for every `U ∈ U(2)`, `C_V(U)|000,ψ⟩ = (det U)^3 (|000⟩ ⊗ U⁻¹|ψ⟩)` as a vector and
`pureState (C_V(U)|000,ψ⟩) = pureState (|000⟩ ⊗ U⁻¹|ψ⟩)` as a density matrix. -/
theorem coro_5_3_u2_phase {F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hF : F ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) (hF0 : F *ᵥ ket00 = ket0Perp)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (ψ : Fin 2 → ℂ) :
    circuitC5Of F U *ᵥ psiIn ψ = (U.det ^ 3) • kronVec ket000 (U⁻¹ *ᵥ ψ) ∧
      CStarMatrix.pureState (circuitC5Of F U *ᵥ psiIn ψ) =
        CStarMatrix.pureState (kronVec ket000 (U⁻¹ *ᵥ ψ)) := by
  obtain ⟨α, g, hα, rfl⟩ := unitary_eq_phase_mul_su2 U hU
  have hgU : (g : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    Matrix.specialUnitaryGroup_le_unitaryGroup g.2
  have hinv : (α • (g : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ =
      star α • (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ := unitary_inv_smul hα hgU
  have hdet : (α • (g : Matrix (Fin 2) (Fin 2) ℂ)).det = α ^ 2 := by
    rw [Matrix.det_smul, Fintype.card_fin, (Matrix.mem_specialUnitaryGroup_iff.mp g.2).2,
      mul_one]
  have hα' : star α * α = 1 := (mul_comm (star α) α).trans hα
  have hvec :
      circuitC5Of F (α • (g : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ psiIn ψ =
        ((α • (g : Matrix (Fin 2) (Fin 2) ℂ)).det ^ 3) •
          kronVec ket000 ((α • (g : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ *ᵥ ψ) := by
    rw [circuitC5Of_smul, Matrix.smul_mulVec, coro_5_3_su2 hF hF0 g ψ, hinv, Matrix.smul_mulVec,
      kronVec_smul_right, smul_smul, hdet]
    congr 1
    calc α ^ 5 = α ^ 5 * (star α * α) := by rw [hα', mul_one]
      _ = (α ^ 2) ^ 3 * star α := by ring
  refine ⟨hvec, ?_⟩
  rw [hvec]
  have hdet_unit : (α ^ 2) ^ 3 * star ((α ^ 2) ^ 3) = 1 := by
    have hp : (α * star α) ^ 6 = 1 := by rw [hα, one_pow]
    calc (α ^ 2) ^ 3 * star ((α ^ 2) ^ 3) = α ^ 6 * (star α) ^ 6 := by
          rw [star_pow, star_pow]; ring
      _ = (α * star α) ^ 6 := by ring
      _ = 1 := hp
  rw [hdet]
  ext p q
  simp only [CStarMatrix.pureState_apply, Pi.smul_apply, smul_eq_mul, star_mul']
  calc ((α ^ 2) ^ 3 * kronVec ket000 ((α • (g : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ *ᵥ ψ) p) *
        (star ((α ^ 2) ^ 3) *
          star (kronVec ket000 ((α • (g : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ *ᵥ ψ) q))
      = ((α ^ 2) ^ 3 * star ((α ^ 2) ^ 3)) *
          (kronVec ket000 ((α • (g : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ *ᵥ ψ) p *
            star (kronVec ket000 ((α • (g : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ *ᵥ ψ) q)) := by ring
    _ = kronVec ket000 ((α • (g : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ *ᵥ ψ) p *
          star (kronVec ket000 ((α • (g : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ *ᵥ ψ) q) := by
      rw [hdet_unit, one_mul]

/-- **Corollary 2 (`coro:5 3`) — Existential witness with explicit 5-call circuit `circuitC5`**:
there exists a 5-query 3-ancilla circuit `C_V(U)` built from six `U`-independent unitary
teeth `V : Fin 6 → U(Qubit4)` and five calls of `U` satisfying exact reset on `SU(2)` and exact
`(U.det ^ 3)` vector phase and density-matrix reset on `U(2)`. -/
theorem coro_5_3_circuitC5_exists :
    ∃ (C : Matrix (Fin 2) (Fin 2) ℂ → Matrix Qubit4 Qubit4 ℂ)
      (V : Fin 6 → Matrix Qubit4 Qubit4 ℂ),
      (∀ k : Fin 6, V k ∈ Matrix.unitaryGroup Qubit4 ℂ) ∧
      (∀ U : Matrix (Fin 2) (Fin 2) ℂ, C U = unitaryChainOp V (fun _ : Fin 5 ↦ U)) ∧
      (∀ {U}, U ∈ Matrix.unitaryGroup (Fin 2) ℂ → C U ∈ Matrix.unitaryGroup Qubit4 ℂ) ∧
      (∀ (g : TauCeti.SU2) (ψ : Fin 2 → ℂ),
        C (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ psiIn ψ =
          kronVec ket000 ((g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ *ᵥ ψ)) ∧
      (∀ (U : Matrix (Fin 2) (Fin 2) ℂ), U ∈ Matrix.unitaryGroup (Fin 2) ℂ →
        ∀ (ψ : Fin 2 → ℂ),
          C U *ᵥ psiIn ψ = (U.det ^ 3) • kronVec ket000 (U⁻¹ *ᵥ ψ) ∧
            CStarMatrix.pureState (C U *ᵥ psiIn ψ) =
              CStarMatrix.pureState (kronVec ket000 (U⁻¹ *ᵥ ψ))) :=
  ⟨circuitC5, teethC5 concreteGateF,
    teethC5_mem_unitary concreteGateF concreteGateF_mem_unitary,
    fun U ↦ by rw [circuitC5_def]; exact (unitaryChainOp_teethC5 concreteGateF U).symm,
    fun hU ↦ circuitC5_mem_unitary hU,
    fun g ψ ↦ by
      rw [circuitC5_def]
      exact coro_5_3_su2 concreteGateF_mem_unitary concreteGateF_mulVec_ket00 g ψ,
    fun U hU ψ ↦ by
      rw [circuitC5_def]
      exact coro_5_3_u2_phase concreteGateF_mem_unitary concreteGateF_mulVec_ket00 U hU ψ⟩

/-- Sequential comb `combC5Of F hF` implements `QuantumChannel.ofUnitary U⁻¹`
for all `U ∈ U(2)`. -/
theorem combC5Of_eval {F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hF : F ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) (hF0 : F *ᵥ ket00 = ket0Perp)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    (combC5Of F hF).eval (fun _ ↦ QuantumChannel.ofUnitary U hU) =
      QuantumChannel.ofUnitary U⁻¹ (inv_mem_unitaryGroup hU) := by
  have hdet_unit : U.det ^ 3 * star (U.det ^ 3) = 1 := by
    obtain ⟨α, g, hα, rfl⟩ := unitary_eq_phase_mul_su2 U hU
    rw [Matrix.det_smul, Fintype.card_fin, (Matrix.mem_specialUnitaryGroup_iff.mp g.2).2,
      mul_one, star_pow, star_pow]
    calc (α ^ 2) ^ 3 * ((star α) ^ 2) ^ 3 = (α * star α) ^ 6 := by ring
      _ = 1 := by rw [hα, one_pow]
  have hnorm : ∑ a : Anc3, (U.det ^ 3 • ket000) a * star ((U.det ^ 3 • ket000) a) = 1 := by
    calc ∑ a : Anc3, (U.det ^ 3 • ket000) a * star ((U.det ^ 3 • ket000) a)
        = (U.det ^ 3 * star (U.det ^ 3)) * ∑ a : Anc3, ket000 a * star (ket000 a) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp only [Pi.smul_apply, smul_eq_mul, star_mul']; ring
      _ = 1 := by rw [hdet_unit, ket000_norm, mul_one]
  rw [combC5Of_def]
  refine comb_eval_of_unitary_anc_reset (teethC5 F) (teethC5_mem_unitary F hF) U hU
    (U.det ^ 3 • ket000) hnorm fun φ ↦ ?_
  rw [unitaryChainOp_teethC5,
    (coro_5_3_u2_phase hF hF0 U hU φ).1, kronVec_smul_left]

/-- Concrete 5-slot sequential comb `combC5` implements `U⁻¹` for all `U ∈ U(2)`. -/
theorem combC5_eval (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    combC5.eval (fun _ ↦ QuantumChannel.ofUnitary U hU) =
      QuantumChannel.ofUnitary U⁻¹ (inv_mem_unitaryGroup hU) := by
  rw [combC5_def]
  exact combC5Of_eval concreteGateF_mem_unitary concreteGateF_mulVec_ket00 U hU

/-- **Corollary 2 in the PQComb framework**: `combC5` achieves unit Haar-averaged process
fidelity and zero normalized Haar comb loss against `haarInversionPerfOp 5`. -/
theorem combC5_haar_loss_eq_zero :
    (CStarMatrix.trace (combC5.choiOperator * ((4 : ℂ)⁻¹ • haarInversionPerfOp 5))).re = 1 ∧
      combLoss (fun _ : Unit ↦ combC5) ((4 : ℂ)⁻¹ • haarInversionPerfOp 5) () = 0 :=
  combLoss_haarInversionPerfOp_eq_zero_of_exact (fun _ : Unit ↦ combC5) () fun U ↦
    combC5_eval (U : Matrix (Fin 2) (Fin 2) ℂ) (Matrix.specialUnitaryGroup_le_unitaryGroup U.2)

end MainResults

/-! ### 2. Non-Vacuity Witnesses (`hadamardH` and `SU(2)`) -/

section NonVacuity

/-- `Complex.I • pauliZ` lies in `SU(2)`. -/
theorem i_pauliZ_mem_su2 :
    Complex.I • pauliZ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨smul_mem_unitaryGroup (by simp) pauliZ_mem_unitary, ?_⟩
  rw [Matrix.det_smul, Fintype.card_fin, pauliZ_def, TauCeti.det_pauli]
  simp [dotProduct, Fin.sum_univ_three]

/-- `Complex.I • pauliX` lies in `SU(2)`. -/
theorem i_pauliX_mem_su2 :
    Complex.I • pauliX ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨smul_mem_unitaryGroup (by simp) pauliX_mem_unitary, ?_⟩
  rw [Matrix.det_smul, Fintype.card_fin, pauliX_def, TauCeti.det_pauli]
  simp [dotProduct, Fin.sum_univ_three]

/-- `Complex.I • pauliY` lies in `SU(2)`. -/
theorem i_pauliY_mem_su2 :
    Complex.I • pauliY ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨smul_mem_unitaryGroup (by simp) pauliY_mem_unitary, ?_⟩
  rw [Matrix.det_smul, Fintype.card_fin, pauliY_def, TauCeti.det_pauli]
  simp [dotProduct, Fin.sum_univ_three]

/-- Non-vacuity check on non-diagonal `hadamardH ∈ U(2)`: both `combC4` and `combC5` invert
`QuantumChannel.ofUnitary hadamardH`, and `C_V(H)` maps `|000, 0⟩` to `(-1) • |000, +⟩` since
`det H = -1` (`det H ^ 3 = -1`). -/
theorem hadamardH_inversion_witness :
    combC4.eval (fun _ ↦ QuantumChannel.ofUnitary hadamardH hadamardH_mem_unitary) =
        QuantumChannel.ofUnitary hadamardH⁻¹ (inv_mem_unitaryGroup hadamardH_mem_unitary) ∧
      combC5.eval (fun _ ↦ QuantumChannel.ofUnitary hadamardH hadamardH_mem_unitary) =
        QuantumChannel.ofUnitary hadamardH⁻¹ (inv_mem_unitaryGroup hadamardH_mem_unitary) ∧
      circuitC5 hadamardH *ᵥ psiIn ket0 = (-1 : ℂ) • kronVec ket000 ketPlus := by
  have hdet : hadamardH.det = -1 := by
    rw [Matrix.det_fin_two]
    simp only [hadamardH_apply]
    have h2 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (1 / 2 : ℂ) := by
      have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
        exact_mod_cast Real.mul_self_sqrt (by norm_num)
      rw [← mul_inv, hs, one_div]
    calc ((Real.sqrt 2 : ℂ)⁻¹ * 1) * ((Real.sqrt 2 : ℂ)⁻¹ * -1) -
          ((Real.sqrt 2 : ℂ)⁻¹ * 1) * ((Real.sqrt 2 : ℂ)⁻¹ * 1)
        = -((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) -
          ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) := by ring
      _ = -1 := by rw [h2]; norm_num
  have hinv : hadamardH⁻¹ = hadamardH :=
    Matrix.inv_eq_right_inv hadamardH_mul_self
  refine ⟨combC4_eval hadamardH hadamardH_mem_unitary,
    combC5_eval hadamardH hadamardH_mem_unitary, ?_⟩
  rw [circuitC5_def,
    (coro_5_3_u2_phase concreteGateF_mem_unitary concreteGateF_mulVec_ket00
      hadamardH hadamardH_mem_unitary ket0).1,
    hdet, hinv, hadamardH_mulVec_ket0]
  norm_num

end NonVacuity

/-! ### 3. Compiling Counterexamples for `README.md#formalization-notes` -/

section ErrataCounterexamples

/-- **Erratum 1 (`coro:5 3` over `U(2)`)**: for `U = exp(iπ/6) • I ∈ U(2)`,
`det U ^ 3 = -1`, so exact vector equality `C_V(U)|000,0⟩ = |000⟩ ⊗ U⁻¹|0⟩` fails by sign `-1`. -/
theorem erratum_coro5_3_counterexample :
    let α : ℂ := Complex.exp (Complex.I * Real.pi / 6)
    let U : Matrix (Fin 2) (Fin 2) ℂ := α • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      circuitC5 U *ᵥ psiIn ket0 ≠ kronVec ket000 (U⁻¹ *ᵥ ket0) := by
  intro α U
  have hα : α * star α = 1 := by
    have hstar : star α = Complex.exp (-(Complex.I * Real.pi / 6)) := by
      rw [Complex.star_def, ← Complex.exp_conj, map_div₀, map_mul, Complex.conj_I,
        Complex.conj_ofReal, map_ofNat]
      simp [neg_div]
    rw [hstar, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    smul_mem_unitaryGroup hα (Submonoid.one_mem _)
  have hdet3 : U.det ^ 3 = -1 := by
    rw [show U = α • 1 from rfl, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    calc (α ^ 2) ^ 3 = α ^ 6 := by ring
      _ = Complex.exp (6 * (Complex.I * Real.pi / 6)) := by
          rw [← Complex.exp_nat_mul]; simp
      _ = Complex.exp ((Real.pi : ℂ) * Complex.I) := by
          congr 1; ring
      _ = -1 := Complex.exp_pi_mul_I
  refine ⟨hU, ?_⟩
  rw [circuitC5_def,
    (coro_5_3_u2_phase concreteGateF_mem_unitary concreteGateF_mulVec_ket00 U hU ket0).1,
    hdet3, neg_one_smul]
  intro heq
  have hcoord := congrFun heq ((0, (0, 0)), 0)
  have hinv : U⁻¹ = star α • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simpa [U] using unitary_inv_smul hα (Submonoid.one_mem _)
  have hval : kronVec ket000 (U⁻¹ *ᵥ ket0) ((0, (0, 0)), 0) = star α := by
    rw [hinv, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp
  rw [Pi.neg_apply, hval] at hcoord
  have hzero : star α = 0 := by
    have h2 : (2 : ℂ) * star α = 0 := by linear_combination -hcoord
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hcontr := hα
  rw [hzero, mul_zero] at hcontr
  exact zero_ne_one hcontr

/-- **Erratum 2 (Eq. (7) at `main.tex:301-307` and Appendix B output at `main.tex:718-722`)**:
at `g = ⟨iZ, ...⟩ ∈ SU(2)` (`θ = π`, `n = (0, 0, -1)`), the true output `circuitC4 (iZ) *ᵥ |000,0⟩`
has norm `1` and entry `-i` on `|0,11,0⟩`, whereas the printed expression
`(1/2)|0⟩⊗(-i n_z |11⟩)⊗(iZ)⁻¹|0⟩` evaluates to `+1/2` and has squared norm `1/4`. -/
theorem erratum_eq_8_psiOut_counterexample :
    let gZ : TauCeti.SU2 := ⟨Complex.I • pauliZ, i_pauliZ_mem_su2⟩
    let printedPsiOut : Qubit4 → ℂ :=
      (1 / 2 : ℂ) • kronVec (kronVec ket0 (Complex.I • ket11))
        ((gZ : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ *ᵥ ket0)
    circuitC4 (gZ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ psiIn ket0 ≠ printedPsiOut ∧
      (∑ p : Qubit4, printedPsiOut p * star (printedPsiOut p)) = (1 / 4 : ℂ) := by
  intro gZ printedPsiOut
  have hc4 : circuitC4 (gZ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ psiIn ket0 = psiOut gZ ket0 := by
    rw [circuitC4_def]
    exact circuitC4Of_su2_mulVec concreteGateF_mem_unitary concreteGateF_mulVec_ket00 gZ ket0
  have hsc : su2ScalarPart gZ = 0 := by
    simp [su2ScalarPart_def, gZ, Matrix.trace, Fin.sum_univ_two]
  have hvec : su2PauliVec gZ = ![0, 0, -1] := by
    have hm : ![0, 0, (-1 : ℝ)] = -![0, 0, 1] := by ext k; fin_cases k <;> simp
    have hdecomp := su2_eq_pauli_decomp gZ
    rw [hsc, Complex.ofReal_zero, zero_smul, zero_sub] at hdecomp
    have hlin : TauCeti.pauli (su2PauliVec gZ) = TauCeti.pauli ![0, 0, -1] := by
      have h0 : Complex.I • TauCeti.pauli (su2PauliVec gZ) =
          Complex.I • TauCeti.pauli ![0, 0, -1] := by
        calc Complex.I • TauCeti.pauli (su2PauliVec gZ)
            = -(gZ : Matrix (Fin 2) (Fin 2) ℂ) := by rw [hdecomp]; simp
          _ = -(Complex.I • pauliZ) := rfl
          _ = Complex.I • (-pauliZ) := by rw [smul_neg]
          _ = Complex.I • TauCeti.pauli ![0, 0, -1] := by rw [hm, map_neg, ← pauliZ_def]
      exact smul_right_injective (Matrix (Fin 2) (Fin 2) ℂ) (by simp) h0
    exact TauCeti.pauli_injective hlin
  have hinv : (gZ : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = (-Complex.I) • pauliZ := by
    rw [su2_inv_eq_conjTranspose]
    simp [gZ, Matrix.conjTranspose_smul]
  have hout_entry :
      (circuitC4 (gZ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ psiIn ket0) ((0, (1, 1)), 0) =
        -Complex.I := by
    rw [hc4, psiOut_def, chi23_def, hsc, hvec, hinv, Matrix.smul_mulVec, pauliZ_mulVec_ket0]
    simp [kronVec_apply]
  have hprt_entry : printedPsiOut ((0, (1, 1)), 0) = (1 / 2 : ℂ) := by
    simp only [printedPsiOut, hinv, Matrix.smul_mulVec, pauliZ_mulVec_ket0, Pi.smul_apply,
      smul_eq_mul, kronVec_apply, ket0_apply, ↓reduceIte, ket11_apply]
    calc (1 / 2 : ℂ) * (1 * (Complex.I * 1) * (-Complex.I * 1))
        = -(Complex.I * Complex.I) / 2 := by ring
      _ = (1 / 2 : ℂ) := by rw [Complex.I_mul_I]; norm_num
  have hne : circuitC4 (gZ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ psiIn ket0 ≠ printedPsiOut := by
    intro h
    have hc := congrFun h ((0, (1, 1)), 0)
    rw [hout_entry, hprt_entry] at hc
    have him := congrArg Complex.im hc
    simp at him
  refine ⟨hne, ?_⟩
  have hprt_eq : printedPsiOut = (1 / 2 : ℂ) • kronVec (kronVec ket0 (Complex.I • ket11))
      ((-Complex.I) • ket0) := by
    simp only [printedPsiOut, hinv, Matrix.smul_mulVec, pauliZ_mulVec_ket0]
  have hnorm_inner :
      ∑ p : Qubit4,
          kronVec (kronVec ket0 (Complex.I • ket11)) ((-Complex.I) • ket0) p *
            star (kronVec (kronVec ket0 (Complex.I • ket11)) ((-Complex.I) • ket0) p) = 1 := by
    rw [sum_mul_star_kronVec, sum_mul_star_kronVec, ket0_norm, one_mul]
    have hk11 :
        ∑ p : Fin 2 × Fin 2,
            (Complex.I • ket11) p * star ((Complex.I • ket11) p) = 1 := by
      calc ∑ p : Fin 2 × Fin 2, (Complex.I • ket11) p * star ((Complex.I • ket11) p)
          = (Complex.I * star Complex.I) * ∑ p : Fin 2 × Fin 2, ket11 p * star (ket11 p) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            simp only [Pi.smul_apply, smul_eq_mul, star_mul']; ring
        _ = 1 := by rw [ket11_norm, mul_one, Complex.star_def, Complex.conj_I]; norm_num
    have hk0 :
        ∑ i : Fin 2, ((-Complex.I) • ket0) i * star (((-Complex.I) • ket0) i) = 1 := by
      calc ∑ i : Fin 2, ((-Complex.I) • ket0) i * star (((-Complex.I) • ket0) i)
          = (-Complex.I * star (-Complex.I)) * ∑ i : Fin 2, ket0 i * star (ket0 i) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Pi.smul_apply, smul_eq_mul, star_mul']; ring
        _ = 1 := by rw [ket0_norm, mul_one, star_neg, Complex.star_def, Complex.conj_I]; norm_num
    rw [hk11, hk0, mul_one]
  calc ∑ p : Qubit4, printedPsiOut p * star (printedPsiOut p)
      = ((1 / 2 : ℂ) * star (1 / 2 : ℂ)) *
          ∑ p : Qubit4,
            kronVec (kronVec ket0 (Complex.I • ket11)) ((-Complex.I) • ket0) p *
              star (kronVec (kronVec ket0 (Complex.I • ket11)) ((-Complex.I) • ket0) p) := by
        rw [hprt_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul, star_mul']; ring
    _ = (1 / 4 : ℂ) := by
        rw [hnorm_inner, mul_one, show star (1 / 2 : ℂ) = (1 / 2 : ℂ) by norm_num]; norm_num

/-- **Erratum 3 (Appendix B commutator display at `main.tex:713-715`, missing `i` factor)**:
at `g = ⟨iX, ...⟩ ∈ SU(2)`, `g⁻¹ X - X g = (-2i) • I`, whereas `main.tex:714` omits the factor
`i` and evaluates to real `(-2) • I`. -/
theorem erratum_commutator_counterexample :
    let gX : TauCeti.SU2 := ⟨Complex.I • pauliX, i_pauliX_mem_su2⟩
    (gX : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * pauliX -
        pauliX * (gX : Matrix (Fin 2) (Fin 2) ℂ) =
      (-2 * Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      (gX : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * pauliX -
        pauliX * (gX : Matrix (Fin 2) (Fin 2) ℂ) ≠
      ((2 * (su2PauliVec gX 0 : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro gX
  have hvec : su2PauliVec gX 0 = -1 := by
    have hsc : su2ScalarPart gX = 0 := by
      simp [su2ScalarPart_def, gX, Matrix.trace]
    have hdecomp := su2_eq_pauli_decomp gX
    rw [hsc, Complex.ofReal_zero, zero_smul, zero_sub] at hdecomp
    have hm : ![(-1 : ℝ), 0, 0] = -![1, 0, 0] := by ext k; fin_cases k <;> simp
    have h0 : Complex.I • TauCeti.pauli (su2PauliVec gX) =
        Complex.I • TauCeti.pauli ![-1, 0, 0] := by
      calc Complex.I • TauCeti.pauli (su2PauliVec gX)
          = -(gX : Matrix (Fin 2) (Fin 2) ℂ) := by rw [hdecomp]; simp
        _ = -(Complex.I • pauliX) := rfl
        _ = Complex.I • (-pauliX) := by rw [smul_neg]
        _ = Complex.I • TauCeti.pauli ![-1, 0, 0] := by rw [hm, map_neg, ← pauliX_def]
    have hinj := TauCeti.pauli_injective
      (smul_right_injective (Matrix (Fin 2) (Fin 2) ℂ) (by simp) h0)
    exact congrFun hinj 0
  have hid := inv_mul_pauliX_sub gX
  rw [hvec] at hid
  refine ⟨by simpa [neg_mul] using hid, ?_⟩
  rw [hid, hvec]
  intro heq
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) heq
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one] at h00
  have him := congrArg Complex.im h00
  simp at him

/-- **Erratum 4a (Appendix B Stage I displays in `main.tex:622-640`)**: at `g = 1`
and `φ = |0⟩` with `F = concreteGateF`, the post-`O` state and `|Ψ_I⟩` carry `-1/2` (not `+1/2`)
and `(H ⊗ H) · ctrl0NegZ ≠ gateO` (the definition of `O` omits the trailing `H^{⊗2}` from
Fig. 2(d)). -/
theorem erratum_stage_I_counterexample :
    let U1 : Matrix (Fin 2) (Fin 2) ℂ := ((1 : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)
    let printedPostO : Qubit4 → ℂ := (1 / 2 : ℂ) • linComb23 ket0 ket0 ket0 ket0 ket0
    let printedPsiI : Qubit4 → ℂ :=
      (1 / 2 : ℂ) • (kronVec (kronVec ket1 ket0Perp) ket0 + kronVec (kronVec ket0 ket01) ket0 +
        kronVec (kronVec ket0 ket10) ket0 + kronVec (kronVec ket0 ket11) ket0)
    ((((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ gateO) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        gateQU U1 * gateH23) *ᵥ psiIn ket0 ≠ printedPostO ∧
      (gateG4 concreteGateF * gateQU U1 * gateH23) *ᵥ psiIn ket0 ≠ printedPsiI ∧
      (hadamardH ⊗ₖ hadamardH) * ctrl0NegZ ≠ gateO := by
  intro U1 printedPostO printedPsiI
  have hU1 : U1 = 1 := rfl
  have hQU1 : gateQU U1 = 1 := by
    rw [hU1, gateQU_def, Matrix.one_kronecker_one, mul_one, mul_assoc]
    rw [← mul_assoc ctrl24Y ctrl24Y _, ctrl24Y_mul_self, one_mul, ctrl34X_mul_self]
  have hpsiIn : psiIn ket0 = linComb23 ket0 ket0 0 0 0 := by
    rw [psiIn_def, ket000_def, linComb23_def]
    simp only [kronVec_zero_right, add_zero]
  have hH : (gateQU U1 * gateH23) *ᵥ psiIn ket0 =
      (1 / 2 : ℂ) • linComb23 ket0 ket0 ket0 ket0 ket0 := by
    rw [← Matrix.mulVec_mulVec, hQU1, Matrix.one_mulVec, hpsiIn, gateH23_mulVec_linComb23]
    simp only [add_zero, sub_zero]
  have hO :
      ((((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ gateO) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
          gateQU U1 * gateH23) *ᵥ psiIn ket0 =
        -(1 / 2 : ℂ) • linComb23 ket0 ket0 ket0 ket0 ket0 := by
    rw [mul_assoc, ← Matrix.mulVec_mulVec, hH, Matrix.mulVec_smul, linComb23_def]
    simp only [Matrix.mulVec_add, kronecker_mulVec_kronVec, Matrix.one_mulVec,
      gateO_mulVec_ket00, gateO_mulVec_ket01, gateO_mulVec_ket10, gateO_mulVec_ket11,
      kronVec_smul_right, kronVec_smul_left]
    ext ⟨⟨q1, q2, q3⟩, q4⟩
    fin_cases q2 <;> fin_cases q3 <;> simp [kronVec_apply] <;> split_ifs <;> ring
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hc := congrFun h ((0, (0, 0)), 0)
    rw [hO] at hc
    simp [printedPostO, linComb23_def] at hc
    norm_num at hc
  · rw [hU1]
    change (gateG4 concreteGateF * gateQU ((1 : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) *
        gateH23) *ᵥ psiIn ket0 ≠ printedPsiI
    rw [stage_I_eq concreteGateF_mulVec_ket00 1 ket0]
    intro h
    have hc := congrFun h ((0, (0, 1)), 0)
    simp [psiI_def, printedPsiI, kronVec_apply] at hc
    norm_num at hc
  · intro h
    have hc := congrArg (fun M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ ↦
      M (0, 0) (0, 1)) h
    have h2 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (1 / 2 : ℂ) := by
      have hs : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
        exact_mod_cast Real.mul_self_sqrt (by norm_num)
      rw [← mul_inv, hs, one_div]
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at hc
    simp only [Fin.sum_univ_two, Matrix.kronecker_apply, hadamardH_apply,
      ctrl0NegZ_apply, gateO_eq_pauli_sum, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.one_apply, pauliX_apply, smul_eq_mul] at hc
    simp [h2] at hc
    norm_num at hc

/-- **Erratum 4b (Appendix B Stage III displays in `main.tex:676-690`)**: at `g = 1` and
`φ = |0⟩` with `F = concreteGateF`, the printed `|Ψ_III⟩` swaps `|0⟩₁ ↔ |1⟩₁`, and
the post-`Q_{U_in}` display prints `-√3/2` instead of `-1/2` on the `|0⟩₁` branch. -/
theorem erratum_stage_III_counterexample :
    let U1 : Matrix (Fin 2) (Fin 2) ℂ := ((1 : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)
    let printedPsiIII : Qubit4 → ℂ :=
      -(Real.sqrt 3 / 2 : ℂ) • kronVec (kronVec ket0 ket0Perp) ket0 -
        (1 / (2 * Real.sqrt 3) : ℂ) • (kronVec (kronVec ket1 ket01) ket0 +
          kronVec (kronVec ket1 ket10) ket0 + kronVec (kronVec ket1 ket11) ket0)
    let printedPostQU : Qubit4 → ℂ :=
      -(1 / 2 : ℂ) • kronVec (kronVec ket1 ket0Perp) ket0 -
        (Real.sqrt 3 / 2 : ℂ) • (kronVec (kronVec ket0 ket01) ket0 +
          kronVec (kronVec ket0 ket10) ket0 + kronVec (kronVec ket0 ket11) ket0)
    (gateG4 concreteGateF * gateC0NegZ4 * gateQU U1) *ᵥ psiII 1 ket0 ≠ printedPsiIII ∧
      (gateQU U1 * gateX1) *ᵥ psiIII 1 ket0 ≠ printedPostQU := by
  intro U1 printedPsiIII printedPostQU
  have hsqrt3 : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hsq : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num)
  have hQU1 : gateQU U1 = 1 := by
    change gateQU (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1
    rw [gateQU_def, Matrix.one_kronecker_one, mul_one, mul_assoc]
    rw [← mul_assoc ctrl24Y ctrl24Y _, ctrl24Y_mul_self, one_mul, ctrl34X_mul_self]
  refine ⟨?_, ?_⟩
  · change (gateG4 concreteGateF * gateC0NegZ4 *
        gateQU ((1 : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ psiII 1 ket0 ≠ printedPsiIII
    rw [stage_III_eq concreteGateF_mulVec_ket00 1 ket0]
    intro h
    have hc := congrFun h ((0, (0, 1)), 0)
    have hlhs : psiIII 1 ket0 ((0, (0, 1)), 0) = -(1 / (2 * Real.sqrt 3 : ℂ)) := by
      simp [psiIII_def, ket0Perp_def, kronVec_apply, Matrix.one_mulVec]
    have hrhs : printedPsiIII ((0, (0, 1)), 0) = -(1 / 2 : ℂ) := by
      simp [printedPsiIII, ket0Perp_def, kronVec_apply]
      field_simp [hsqrt3]
    rw [hlhs, hrhs] at hc
    have h1 : (Real.sqrt 3 : ℂ) = 1 := by
      have hmul := congrArg (fun z : ℂ ↦ -(2 * (Real.sqrt 3 : ℂ)) * z) hc
      field_simp [hsqrt3] at hmul
      exact hmul.symm
    have h3 : (3 : ℂ) = 1 := by
      calc (3 : ℂ) = (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) := hsq.symm
        _ = 1 * 1 := by rw [h1]
        _ = 1 := one_mul 1
    norm_num at h3
  · rw [← Matrix.mulVec_mulVec, hQU1, Matrix.one_mulVec]
    have hX1 : gateX1 *ᵥ psiIII 1 ket0 =
        -(Real.sqrt 3 / 2 : ℂ) • kronVec (kronVec ket0 ket0Perp) ket0 -
          (1 / (2 * Real.sqrt 3) : ℂ) • (kronVec (kronVec ket1 ket01) ket0 +
            kronVec (kronVec ket1 ket10) ket0 + kronVec (kronVec ket1 ket11) ket0) := by
      simp only [psiIII_def, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_add,
        gateX1_def, kronecker_mulVec_kronVec, Matrix.one_mulVec, pauliX_mulVec_ket1,
        pauliX_mulVec_ket0, show ((1 : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = 1 by simp,
        pauliX_mul_self, pauliY_mul_self, pauliZ_mul_self, mul_one]
    rw [hX1]
    intro h
    have hc := congrFun h ((0, (0, 1)), 0)
    have hlhs : (-(Real.sqrt 3 / 2 : ℂ) • kronVec (kronVec ket0 ket0Perp) ket0 -
          (1 / (2 * Real.sqrt 3) : ℂ) • (kronVec (kronVec ket1 ket01) ket0 +
            kronVec (kronVec ket1 ket10) ket0 +
            kronVec (kronVec ket1 ket11) ket0)) ((0, (0, 1)), 0) = -(1 / 2 : ℂ) := by
      simp [ket0Perp_def, kronVec_apply]
      field_simp [hsqrt3]
    have hrhs : printedPostQU ((0, (0, 1)), 0) = -(Real.sqrt 3 / 2 : ℂ) := by
      simp [printedPostQU, ket0Perp_def, kronVec_apply]
    rw [hlhs, hrhs] at hc
    have h1 : (Real.sqrt 3 : ℂ) = 1 := by linear_combination 2 * hc
    have h3 : (3 : ℂ) = 1 := by
      calc (3 : ℂ) = (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) := hsq.symm
        _ = 1 * 1 := by rw [h1]
        _ = 1 := one_mul 1
    norm_num at h3

/-- **Erratum 4c (Appendix B Stage IV displays in `main.tex:692-712`)**:
at `g = ⟨iY, ...⟩ ∈ SU(2)`, `2 (Y g⁻¹ Y - g) = 4 i Y` while `(Y g⁻¹ Y - g) = 2 i Y` (differing
by factor `2`), and `pauliX * pauliY = I • pauliZ ≠ pauliZ`. -/
theorem erratum_stage_IV_counterexample :
    let gY : TauCeti.SU2 := ⟨Complex.I • pauliY, i_pauliY_mem_su2⟩
    let U := (gY : Matrix (Fin 2) (Fin 2) ℂ)
    let Uinv := U⁻¹
    Uinv - pauliX * Uinv * pauliX + pauliY * Uinv * pauliY - pauliZ * Uinv * pauliZ =
      (2 : ℂ) • (pauliY * Uinv * pauliY - U) ∧
    (pauliY * Uinv * pauliY - U) ≠
      (Uinv - pauliX * Uinv * pauliX + pauliY * Uinv * pauliY - pauliZ * Uinv * pauliZ) ∧
    pauliX * pauliY ≠ pauliZ := by
  intro gY U Uinv
  have hinv : Uinv = (-Complex.I) • pauliY := by
    change (gY : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = (-Complex.I) • pauliY
    rw [su2_inv_eq_conjTranspose]
    simp [gY, Matrix.conjTranspose_smul]
  have hY : pauliY * Uinv * pauliY - U = (-2 * Complex.I) • pauliY := by
    rw [hinv, mul_smul_comm, smul_mul_assoc, pauliY_mul_self, one_mul]
    change (-Complex.I) • pauliY - Complex.I • pauliY = (-2 * Complex.I) • pauliY
    module
  have hfull : Uinv - pauliX * Uinv * pauliX + pauliY * Uinv * pauliY - pauliZ * Uinv * pauliZ =
      (-4 * Complex.I) • pauliY := by
    rw [hinv]
    simp only [mul_smul_comm, smul_mul_assoc, pauliX_mul_pauliY_mul_pauliX,
      pauliY_mul_self, one_mul, pauliZ_mul_pauliY_mul_pauliZ]
    module
  refine ⟨?_, ?_, ?_⟩
  · rw [hfull, hY, smul_smul]; congr 1; ring
  · rw [hY, hfull]
    intro h
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) h
    simp only [Matrix.smul_apply, smul_eq_mul, pauliY_apply] at h10
    have hre := congrArg Complex.re h10
    norm_num at hre
  · rw [pauliX_mul_pauliY]
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
    simp only [Matrix.smul_apply, smul_eq_mul, pauliZ_apply] at h00
    have hre := congrArg Complex.re h00
    norm_num at hre

end ErrataCounterexamples

end Papers.arxiv_2403_03761

end

end
