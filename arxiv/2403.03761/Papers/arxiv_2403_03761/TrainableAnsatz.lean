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
public import Papers.arxiv_2403_03761.MainTheorems

import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Trainable PQComb Ansatzes (Appendix A) and `U(2)` Haar Performance Operator

This module formalizes Appendix A (`appendix:ansatz`, Fig. S1 = `fig:4 3 pqc` and `fig:5 3 pqc`,
`main.tex:365-399`) and the `U(2)` Haar performance operator
`haarInversionPerfOpU2` (`Eq. (5)`, `main.tex:211-212`) of Mo, Zhang, Chen, Liu, Lin, and Wang,
*"Parameterized quantum comb and simpler circuits for reversing unknown qubit-unitary operations"*
(`arXiv:2403.03761v2`), under standard Lean axioms:

1. **4-call trainable ansatz (`fig:4 3 pqc`)**: `ansatzCircuitC4`, `ansatzTeethC4`, `ansatzCombC4`,
   explicit optimal parameters `optimalParamsC4`, circuit reduction
   `ansatzCircuitC4_optimalParamsC4`, comb channel equivalence `ansatzCombC4_optimalParamsC4`, and
   zero normalized Haar comb loss `ansatzCombC4_concrete_haar_loss_eq_zero`.
2. **5-call trainable ansatz (`fig:5 3 pqc`)**: `ansatzCircuitC5`, `ansatzTeethC5`, `ansatzCombC5`,
   explicit optimal parameters `optimalParamsC5`, circuit reduction
   `ansatzCircuitC5_optimalParamsC5`, comb channel equivalence `ansatzCombC5_optimalParamsC5`, and
   zero normalized Haar comb loss `ansatzCombC5_concrete_haar_loss_eq_zero`.
3. **Full `U(2)` Haar performance operator (`Eq. (5)`)**: `haarInversionPerfOpU2`, positivity
   `haarInversionPerfOpU2_nonneg`, link-product trace identity
   `trace_choiOperator_mul_haarInversionPerfOpU2_eq_four_of_exact`, and zero normalized `U(2)` Haar
   comb loss `combC4_haarU2_loss_eq_zero` and `combC5_haarU2_loss_eq_zero`.

All declarations live in `namespace Papers.«arxiv-2403.03761»`.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_03761

open MeasureTheory QuantumInformation
open scoped CStarAlgebra ComplexOrder Kronecker Matrix MatrixOrder

universe v

/-! ### 1. Algebraic Commutation Helpers -/

section Helpers

private lemma conjTranspose_mem_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M ∈ Matrix.unitaryGroup n ℂ) :
    Mᴴ ∈ Matrix.unitaryGroup n ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose,
      ← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hM)

private lemma mul_kronecker_one_right {A B C : Type*} [Fintype B]
    (M : Matrix A B ℂ) (N : Matrix B C ℂ) (D : Type*) [Fintype D] [DecidableEq D] :
    (M * N) ⊗ₖ (1 : Matrix D D ℂ) =
      (M ⊗ₖ (1 : Matrix D D ℂ)) * (N ⊗ₖ (1 : Matrix D D ℂ)) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]

private lemma gateX1_entry (a b : Qubit4) :
    gateX1 a b = pauliX a.1.1 b.1.1 * (if a.1.2 = b.1.2 then 1 else 0) *
      (if a.2 = b.2 then 1 else 0) := by
  rw [gateX1_def, Matrix.kronecker_apply, Matrix.kronecker_apply,
    Matrix.one_apply, Matrix.one_apply]

private lemma gateX1_comm_anc23 (K : (Fin 2 × Fin 2) → Fin 2 → Fin 2 → ℂ) :
    gateX1 * Matrix.of (fun a b : Qubit4 ↦ if a.1 = b.1 then K a.1.2 a.2 b.2 else 0) =
      Matrix.of (fun a b : Qubit4 ↦ if a.1 = b.1 then K a.1.2 a.2 b.2 else 0) * gateX1 := by
  ext ⟨⟨a1, a23⟩, a4⟩ ⟨⟨b1, b23⟩, b4⟩
  rw [Matrix.mul_apply, Matrix.mul_apply]
  conv_lhs => rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [gateX1_entry, Matrix.of_apply]
  have hL :
      (∑ c1 : Fin 2, ∑ c23 : Fin 2 × Fin 2, ∑ c4 : Fin 2,
        (pauliX a1 c1 * (if a23 = c23 then 1 else 0) * (if a4 = c4 then 1 else 0)) *
          (if (c1, c23) = (b1, b23) then K c23 c4 b4 else 0)) =
        pauliX a1 b1 * (if a23 = b23 then K a23 a4 b4 else 0) := by
    rw [Finset.sum_eq_single b1]
    · rw [Finset.sum_eq_single a23]
      · rw [Finset.sum_eq_single a4]
        · by_cases h23 : a23 = b23 <;> simp [h23, Prod.mk.injEq]
        · intro c4 _ hc4; simp [Ne.symm hc4]
        · intro h; exact absurd (Finset.mem_univ a4) h
      · intro c23 _ hc23; simp [Ne.symm hc23]
      · intro h; exact absurd (Finset.mem_univ a23) h
    · intro c1 _ hc1; simp [hc1]
    · intro h; exact absurd (Finset.mem_univ b1) h
  have hR :
      (∑ c1 : Fin 2, ∑ c23 : Fin 2 × Fin 2, ∑ c4 : Fin 2,
        (if (a1, a23) = (c1, c23) then K a23 a4 c4 else 0) *
          (pauliX c1 b1 * (if c23 = b23 then 1 else 0) * (if c4 = b4 then 1 else 0))) =
        pauliX a1 b1 * (if a23 = b23 then K a23 a4 b4 else 0) := by
    rw [Finset.sum_eq_single a1]
    · rw [Finset.sum_eq_single a23]
      · rw [Finset.sum_eq_single b4]
        · by_cases h23 : a23 = b23 <;> simp [h23, mul_comm]
        · intro c4 _ hc4; simp [hc4]
        · intro h; exact absurd (Finset.mem_univ b4) h
      · intro c23 _ hc23; simp [Ne.symm hc23]
      · intro h; exact absurd (Finset.mem_univ a23) h
    · intro c1 _ hc1; simp [Ne.symm hc1]
    · intro h; exact absurd (Finset.mem_univ a1) h
  rw [hL, hR]

private lemma gateX1_comm_ctrl34X : gateX1 * ctrl34X = ctrl34X * gateX1 := by
  rw [ctrl34X_def]
  exact gateX1_comm_anc23 fun q23 i j ↦ if q23.2 = 1 then pauliX i j else if i = j then 1 else 0

private lemma gateX1_comm_ctrl24Y : gateX1 * ctrl24Y = ctrl24Y * gateX1 := by
  rw [ctrl24Y_def]
  exact gateX1_comm_anc23 fun q23 i j ↦ if q23.1 = 1 then pauliY i j else if i = j then 1 else 0

private lemma gateX1_comm_one_kronecker (U : Matrix (Fin 2) (Fin 2) ℂ) :
    gateX1 * ((1 : Matrix Anc3 Anc3 ℂ) ⊗ₖ U) = ((1 : Matrix Anc3 Anc3 ℂ) ⊗ₖ U) * gateX1 := by
  rw [gateX1_def, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]

private lemma gateX1_comm_gateQU (U : Matrix (Fin 2) (Fin 2) ℂ) :
    gateX1 * gateQU U = gateQU U * gateX1 := by
  rw [gateQU_def]
  calc gateX1 * ((ctrl34X * ctrl24Y) * ((1 : Matrix Anc3 Anc3 ℂ) ⊗ₖ U) * (ctrl24Y * ctrl34X))
      = (gateX1 * ctrl34X) * ctrl24Y * ((1 : Matrix Anc3 Anc3 ℂ) ⊗ₖ U) * (ctrl24Y * ctrl34X) := by
        simp only [mul_assoc]
    _ = ctrl34X * (gateX1 * ctrl24Y) * ((1 : Matrix Anc3 Anc3 ℂ) ⊗ₖ U) * (ctrl24Y * ctrl34X) := by
        rw [gateX1_comm_ctrl34X]; simp only [mul_assoc]
    _ = (ctrl34X * ctrl24Y) * (gateX1 * ((1 : Matrix Anc3 Anc3 ℂ) ⊗ₖ U)) * (ctrl24Y * ctrl34X) := by
        rw [gateX1_comm_ctrl24Y]; simp only [mul_assoc]
    _ = (ctrl34X * ctrl24Y) * ((1 : Matrix Anc3 Anc3 ℂ) ⊗ₖ U) * (gateX1 * ctrl24Y) * ctrl34X := by
        rw [gateX1_comm_one_kronecker]; simp only [mul_assoc]
    _ = (ctrl34X * ctrl24Y) * ((1 : Matrix Anc3 Anc3 ℂ) ⊗ₖ U) * ctrl24Y * (gateX1 * ctrl34X) := by
        rw [gateX1_comm_ctrl24Y]; simp only [mul_assoc]
    _ = ((ctrl34X * ctrl24Y) * ((1 : Matrix Anc3 Anc3 ℂ) ⊗ₖ U) * (ctrl24Y * ctrl34X)) * gateX1 := by
        rw [gateX1_comm_ctrl34X]; simp only [mul_assoc]

end Helpers

/-! ### 2. 4-Call Trainable Ansatz (`fig:4 3 pqc`, Appendix A) -/

section AnsatzC4

/-- 4-call parameterized unitary inversion ansatz circuit `C_IV^ansatz(W; U)` (`fig:4 3 pqc`,
Appendix A) parameterized by four general 3-qubit ancilla unitaries `W : Fin 4 → U(8)`. -/
def ansatzCircuitC4 (W : Fin 4 → Matrix Anc3 Anc3 ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix Qubit4 Qubit4 ℂ :=
  ctrl24X * ctrl34Y * (W 3 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * gateQU U *
    (W 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * gateQU U *
    (W 1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * gateQU U *
    (W 0 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * gateQU U * gateH23

/-- Definitional unfolding of `ansatzCircuitC4`. -/
theorem ansatzCircuitC4_def (W : Fin 4 → Matrix Anc3 Anc3 ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    ansatzCircuitC4 W U =
      ctrl24X * ctrl34Y * (W 3 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * gateQU U *
        (W 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * gateQU U *
        (W 1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * gateQU U *
        (W 0 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * gateQU U * gateH23 := (rfl)

/-- `ansatzCircuitC4 W U` is unitary whenever each `W k` and `U` are unitary. -/
theorem ansatzCircuitC4_mem_unitary {W : Fin 4 → Matrix Anc3 Anc3 ℂ}
    (hW : ∀ k : Fin 4, W k ∈ Matrix.unitaryGroup Anc3 ℂ)
    {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ansatzCircuitC4 W U ∈ Matrix.unitaryGroup Qubit4 ℂ := by
  rw [ansatzCircuitC4_def]
  have hWk (k : Fin 4) : (W k ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∈ Matrix.unitaryGroup Qubit4 ℂ :=
    Matrix.kronecker_mem_unitary (hW k) (Submonoid.one_mem _)
  have hQ := gateQU_mem_unitary hU
  iterate 10 apply Submonoid.mul_mem _
  all_goals first
    | exact ctrl24X_mem_unitary | exact ctrl34Y_mem_unitary | exact gateH23_mem_unitary
    | exact hQ | exact hWk 0 | exact hWk 1 | exact hWk 2 | exact hWk 3

/-- The five `U`-independent unitary comb teeth realizing `ansatzCircuitC4 W`. -/
def ansatzTeethC4 (W : Fin 4 → Matrix Anc3 Anc3 ℂ) : Fin 5 → Matrix Qubit4 Qubit4 ℂ
  | 0 => (ctrl24Y * ctrl34X) * gateH23
  | 1 => (ctrl24Y * ctrl34X) * (W 0 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (ctrl34X * ctrl24Y)
  | 2 => (ctrl24Y * ctrl34X) * (W 1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (ctrl34X * ctrl24Y)
  | 3 => (ctrl24Y * ctrl34X) * (W 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (ctrl34X * ctrl24Y)
  | 4 => ctrl24X * ctrl34Y * (W 3 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (ctrl34X * ctrl24Y)

/-- Each tooth in `ansatzTeethC4 W` is unitary when all `W k` are unitary. -/
theorem ansatzTeethC4_mem_unitary (W : Fin 4 → Matrix Anc3 Anc3 ℂ)
    (hW : ∀ k : Fin 4, W k ∈ Matrix.unitaryGroup Anc3 ℂ) :
    ∀ k : Fin 5, ansatzTeethC4 W k ∈ Matrix.unitaryGroup Qubit4 ℂ := by
  have henc := Submonoid.mul_mem _ ctrl24Y_mem_unitary ctrl34X_mem_unitary
  have hdec := Submonoid.mul_mem _ ctrl34X_mem_unitary ctrl24Y_mem_unitary
  have hWk (k : Fin 4) : (W k ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∈ Matrix.unitaryGroup Qubit4 ℂ :=
    Matrix.kronecker_mem_unitary (hW k) (Submonoid.one_mem _)
  let m {A B : Matrix Qubit4 Qubit4 ℂ} (hA : A ∈ Matrix.unitaryGroup Qubit4 ℂ)
      (hB : B ∈ Matrix.unitaryGroup Qubit4 ℂ) := Submonoid.mul_mem _ hA hB
  intro k; fin_cases k <;> dsimp [ansatzTeethC4]
  · exact m henc gateH23_mem_unitary
  · exact m (m henc (hWk 0)) hdec
  · exact m (m henc (hWk 1)) hdec
  · exact m (m henc (hWk 2)) hdec
  · exact m (m (m ctrl24X_mem_unitary ctrl34Y_mem_unitary) (hWk 3)) hdec

/-- Unitary chain contraction of `ansatzTeethC4 W` reproduces `ansatzCircuitC4 W U`. -/
theorem ansatzTeethC4_unitaryChainOp (W : Fin 4 → Matrix Anc3 Anc3 ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) :
    QuantumInformation.unitaryChainOp (ansatzTeethC4 W) (fun _ ↦ U) = ansatzCircuitC4 W U := by
  rw [QuantumInformation.unitaryChainOp_def]
  simp only [QuantumInformation.unitaryChainOpPrefix_succ,
    QuantumInformation.unitaryChainOpPrefix_zero]
  change ansatzTeethC4 W 4 * (((1 : Matrix Anc3 Anc3 ℂ) ⊗ₖ U) *
      (ansatzTeethC4 W 3 * (((1 : Matrix Anc3 Anc3 ℂ) ⊗ₖ U) *
        (ansatzTeethC4 W 2 * (((1 : Matrix Anc3 Anc3 ℂ) ⊗ₖ U) *
          (ansatzTeethC4 W 1 * (((1 : Matrix Anc3 Anc3 ℂ) ⊗ₖ U) * ansatzTeethC4 W 0))))))) =
    ansatzCircuitC4 W U
  dsimp only [ansatzTeethC4]
  simp only [ansatzCircuitC4_def, gateQU_def, mul_assoc]

/-- 4-slot `ParameterizedComb` (`fig:4 3 pqc`) over `Fin 4 → Matrix.unitaryGroup Anc3 ℂ`. -/
def ansatzCombC4 :
    ParameterizedComb (Fin 4 → Matrix.unitaryGroup Anc3 ℂ) 4 (Fin 2) (Fin 2)
      (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Anc3) :=
  fun θ ↦
    SequentialComb.ofUnitaryTeeth
      (CStarMatrix.pureState ket000) (CStarMatrix.isDensityMatrix_pureState ket000_norm)
      (ansatzTeethC4 fun k ↦ (θ k : Matrix Anc3 Anc3 ℂ))
      (ansatzTeethC4_mem_unitary (fun k ↦ (θ k : Matrix Anc3 Anc3 ℂ)) fun k ↦ (θ k).2)

/-- Definitional unfolding of `ansatzCombC4`. -/
theorem ansatzCombC4_def (θ : Fin 4 → Matrix.unitaryGroup Anc3 ℂ) :
    ansatzCombC4 θ =
      SequentialComb.ofUnitaryTeeth
        (CStarMatrix.pureState ket000) (CStarMatrix.isDensityMatrix_pureState ket000_norm)
        (ansatzTeethC4 fun k ↦ (θ k : Matrix Anc3 Anc3 ℂ))
        (ansatzTeethC4_mem_unitary (fun k ↦ (θ k : Matrix Anc3 Anc3 ℂ)) fun k ↦ (θ k).2) := (rfl)

/-- Explicit optimal 3-qubit ancilla parameters `optimalParamsC4 F hF : Fin 4 → U(8)` specializing
the 4-call ansatz `fig:4 3 pqc` to the exact deterministic circuit `C_IV` (`fig:4 3`). -/
def optimalParamsC4 (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hF : F ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) : Fin 4 → Matrix.unitaryGroup Anc3 ℂ
  | 0 => ⟨gateG F, gateG_mem_unitary hF⟩
  | 1 => ⟨(gateG F)ᴴ * (pauliX ⊗ₖ (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)),
      Submonoid.mul_mem _ (conjTranspose_mem_unitary (gateG_mem_unitary hF))
        (Matrix.kronecker_mem_unitary pauliX_mem_unitary (Submonoid.one_mem _))⟩
  | 2 => ⟨gateG F * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ ctrl0NegZ),
      Submonoid.mul_mem _ (gateG_mem_unitary hF)
        (Matrix.kronecker_mem_unitary (Submonoid.one_mem _) ctrl0NegZ_mem_unitary)⟩
  | 3 => ⟨((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (hadamardH ⊗ₖ hadamardH)) * (gateG F)ᴴ *
      (pauliX ⊗ₖ (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)),
      Submonoid.mul_mem _
        (Submonoid.mul_mem _
          (Matrix.kronecker_mem_unitary (Submonoid.one_mem _)
            (Matrix.kronecker_mem_unitary hadamardH_mem_unitary hadamardH_mem_unitary))
          (conjTranspose_mem_unitary (gateG_mem_unitary hF)))
        (Matrix.kronecker_mem_unitary pauliX_mem_unitary (Submonoid.one_mem _))⟩

/-- Specializing `ansatzCircuitC4` at `optimalParamsC4 F hF` yields `circuitC4Of F U`. -/
theorem ansatzCircuitC4_optimalParamsC4
    (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hF : F ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) :
    ansatzCircuitC4 (fun k ↦ (optimalParamsC4 F hF k : Matrix Anc3 Anc3 ℂ)) U =
      circuitC4Of F U := by
  have hw0 : (optimalParamsC4 F hF 0 : Matrix Anc3 Anc3 ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      gateG4 F := by
    change gateG F ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) = _
    rw [← gateG4_def]
  have hw1 : (optimalParamsC4 F hF 1 : Matrix Anc3 Anc3 ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      (gateG4 F)ᴴ * gateX1 := by
    change ((gateG F)ᴴ * (pauliX ⊗ₖ (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))) ⊗ₖ
      (1 : Matrix (Fin 2) (Fin 2) ℂ) = _
    rw [mul_kronecker_one_right, ← gateG4_conjTranspose, ← gateX1_def]
  have hw2 : (optimalParamsC4 F hF 2 : Matrix Anc3 Anc3 ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      gateG4 F * gateC0NegZ4 := by
    change (gateG F * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ ctrl0NegZ)) ⊗ₖ
      (1 : Matrix (Fin 2) (Fin 2) ℂ) = _
    rw [mul_kronecker_one_right, ← gateG4_def, ← gateC0NegZ4_def]
  have hw3 : (optimalParamsC4 F hF 3 : Matrix Anc3 Anc3 ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      gateH23 * (gateG4 F)ᴴ * gateX1 := by
    change (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (hadamardH ⊗ₖ hadamardH)) * (gateG F)ᴴ *
      (pauliX ⊗ₖ (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))) ⊗ₖ
      (1 : Matrix (Fin 2) (Fin 2) ℂ) = _
    rw [mul_kronecker_one_right, mul_kronecker_one_right, ← gateH23_def, ← gateG4_conjTranspose,
      ← gateX1_def]
  rw [ansatzCircuitC4_def, hw0, hw1, hw2, hw3, circuitC4Of_def]
  calc ctrl24X * ctrl34Y * (gateH23 * (gateG4 F)ᴴ * gateX1) * gateQU U *
        (gateG4 F * gateC0NegZ4) * gateQU U * ((gateG4 F)ᴴ * gateX1) * gateQU U *
        gateG4 F * gateQU U * gateH23
      = ctrl24X * ctrl34Y * gateH23 * (gateG4 F)ᴴ * (gateX1 * gateQU U) *
          gateG4 F * gateC0NegZ4 * gateQU U * (gateG4 F)ᴴ * (gateX1 * gateQU U) *
          gateG4 F * gateQU U * gateH23 := by simp only [mul_assoc]
    _ = ctrl24X * ctrl34Y * gateH23 * (gateG4 F)ᴴ * (gateQU U * gateX1) *
          gateG4 F * gateC0NegZ4 * gateQU U * (gateG4 F)ᴴ * (gateQU U * gateX1) *
          gateG4 F * gateQU U * gateH23 := by rw [gateX1_comm_gateQU]
    _ = ctrl24X * ctrl34Y * gateH23 * (gateG4 F)ᴴ * gateQU U * gateX1 *
          gateG4 F * gateC0NegZ4 * gateQU U * (gateG4 F)ᴴ * gateQU U * gateX1 *
          gateG4 F * gateQU U * gateH23 := by simp only [mul_assoc]

/-- Evaluating `ansatzCombC4 (optimalParamsC4 F hF)` on any uniform unitary slot `U` reproduces
the evaluation of `combC4Of F hF` (and the link-product pairing with `performanceTensor`). -/
theorem ansatzCombC4_optimalParamsC4
    (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hF : F ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    (ansatzCombC4 (optimalParamsC4 F hF)).eval (fun _ ↦ QuantumChannel.ofUnitary U hU) =
        (combC4Of F hF).eval (fun _ ↦ QuantumChannel.ofUnitary U hU) ∧
      ∀ T : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
        CStarMatrix.trace
            ((ansatzCombC4 (optimalParamsC4 F hF)).choiOperator *
              performanceTensor T (fun _ ↦ QuantumChannel.ofUnitary U hU)) =
          CStarMatrix.trace
            ((combC4Of F hF).choiOperator *
              performanceTensor T (fun _ ↦ QuantumChannel.ofUnitary U hU)) := by
  have heval :
      (ansatzCombC4 (optimalParamsC4 F hF)).eval (fun _ ↦ QuantumChannel.ofUnitary U hU) =
        (combC4Of F hF).eval (fun _ ↦ QuantumChannel.ofUnitary U hU) := by
    refine QuantumChannel.ext fun X ↦ ?_
    rw [ansatzCombC4_def, combC4Of_def,
      SequentialComb.eval_ofUnitaryTeeth, SequentialComb.eval_ofUnitaryTeeth,
      ansatzTeethC4_unitaryChainOp, ansatzCircuitC4_optimalParamsC4, unitaryChainOp_teethC4]
  refine ⟨heval, fun T ↦ ?_⟩
  rw [(ansatzCombC4 (optimalParamsC4 F hF)).trace_choiOperator_mul_performanceTensor,
    (combC4Of F hF).trace_choiOperator_mul_performanceTensor, heval]

/-- Instantiating `ansatzCombC4` at `optimalParamsC4 concreteGateF concreteGateF_mem_unitary`
achieves zero normalized Haar comb loss against `haarInversionPerfOp 4`. -/
theorem ansatzCombC4_concrete_haar_loss_eq_zero :
    combLoss ansatzCombC4 ((4 : ℂ)⁻¹ • haarInversionPerfOp 4)
      (optimalParamsC4 concreteGateF concreteGateF_mem_unitary) = 0 := by
  refine (combLoss_haarInversionPerfOp_eq_zero_of_exact ansatzCombC4
    (optimalParamsC4 concreteGateF concreteGateF_mem_unitary) fun U ↦ ?_).2
  rw [(ansatzCombC4_optimalParamsC4 concreteGateF concreteGateF_mem_unitary
    (U : Matrix (Fin 2) (Fin 2) ℂ) (Matrix.specialUnitaryGroup_le_unitaryGroup U.2)).1,
    ← combC4_def]
  exact combC4_eval (U : Matrix (Fin 2) (Fin 2) ℂ) (Matrix.specialUnitaryGroup_le_unitaryGroup U.2)

end AnsatzC4

/-! ### 3. 5-Call Trainable Ansatz (`fig:5 3 pqc`, Appendix A) -/

section AnsatzC5

/-- 5-call ancilla-resetting parameterized unitary inversion ansatz circuit `C_V^ansatz(W; U)`
(`fig:5 3 pqc`, Appendix A) parameterized by five 3-qubit ancilla unitaries `W : Fin 5 → U(8)`. -/
def ansatzCircuitC5 (W : Fin 5 → Matrix Anc3 Anc3 ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix Qubit4 Qubit4 ℂ :=
  (W 4 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * gateQU U *
    (W 3 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * gateQU U *
    (W 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * gateQU U *
    (W 1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * gateQU U *
    (W 0 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * gateQU U * gateH23

/-- Definitional unfolding of `ansatzCircuitC5`. -/
theorem ansatzCircuitC5_def (W : Fin 5 → Matrix Anc3 Anc3 ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    ansatzCircuitC5 W U =
      (W 4 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * gateQU U *
        (W 3 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * gateQU U *
        (W 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * gateQU U *
        (W 1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * gateQU U *
        (W 0 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * gateQU U * gateH23 := (rfl)

/-- `ansatzCircuitC5 W U` is unitary whenever each `W k` and `U` are unitary. -/
theorem ansatzCircuitC5_mem_unitary {W : Fin 5 → Matrix Anc3 Anc3 ℂ}
    (hW : ∀ k : Fin 5, W k ∈ Matrix.unitaryGroup Anc3 ℂ)
    {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ansatzCircuitC5 W U ∈ Matrix.unitaryGroup Qubit4 ℂ := by
  rw [ansatzCircuitC5_def]
  have hWk (k : Fin 5) : (W k ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∈ Matrix.unitaryGroup Qubit4 ℂ :=
    Matrix.kronecker_mem_unitary (hW k) (Submonoid.one_mem _)
  have hQ := gateQU_mem_unitary hU
  iterate 10 apply Submonoid.mul_mem _
  all_goals first
    | exact gateH23_mem_unitary | exact hQ
    | exact hWk 0 | exact hWk 1 | exact hWk 2 | exact hWk 3 | exact hWk 4

/-- The six `U`-independent unitary comb teeth realizing `ansatzCircuitC5 W`. -/
def ansatzTeethC5 (W : Fin 5 → Matrix Anc3 Anc3 ℂ) : Fin 6 → Matrix Qubit4 Qubit4 ℂ
  | 0 => (ctrl24Y * ctrl34X) * gateH23
  | 1 => (ctrl24Y * ctrl34X) * (W 0 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (ctrl34X * ctrl24Y)
  | 2 => (ctrl24Y * ctrl34X) * (W 1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (ctrl34X * ctrl24Y)
  | 3 => (ctrl24Y * ctrl34X) * (W 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (ctrl34X * ctrl24Y)
  | 4 => (ctrl24Y * ctrl34X) * (W 3 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (ctrl34X * ctrl24Y)
  | 5 => (W 4 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (ctrl34X * ctrl24Y)

/-- Each tooth in `ansatzTeethC5 W` is unitary when all `W k` are unitary. -/
theorem ansatzTeethC5_mem_unitary (W : Fin 5 → Matrix Anc3 Anc3 ℂ)
    (hW : ∀ k : Fin 5, W k ∈ Matrix.unitaryGroup Anc3 ℂ) :
    ∀ k : Fin 6, ansatzTeethC5 W k ∈ Matrix.unitaryGroup Qubit4 ℂ := by
  have henc := Submonoid.mul_mem _ ctrl24Y_mem_unitary ctrl34X_mem_unitary
  have hdec := Submonoid.mul_mem _ ctrl34X_mem_unitary ctrl24Y_mem_unitary
  have hWk (k : Fin 5) : (W k ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∈ Matrix.unitaryGroup Qubit4 ℂ :=
    Matrix.kronecker_mem_unitary (hW k) (Submonoid.one_mem _)
  let m {A B : Matrix Qubit4 Qubit4 ℂ} (hA : A ∈ Matrix.unitaryGroup Qubit4 ℂ)
      (hB : B ∈ Matrix.unitaryGroup Qubit4 ℂ) := Submonoid.mul_mem _ hA hB
  intro k; fin_cases k <;> dsimp [ansatzTeethC5]
  · exact m henc gateH23_mem_unitary
  · exact m (m henc (hWk 0)) hdec
  · exact m (m henc (hWk 1)) hdec
  · exact m (m henc (hWk 2)) hdec
  · exact m (m henc (hWk 3)) hdec
  · exact m (hWk 4) hdec

/-- Unitary chain contraction of `ansatzTeethC5 W` reproduces `ansatzCircuitC5 W U`. -/
theorem ansatzTeethC5_unitaryChainOp (W : Fin 5 → Matrix Anc3 Anc3 ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) :
    QuantumInformation.unitaryChainOp (ansatzTeethC5 W) (fun _ ↦ U) = ansatzCircuitC5 W U := by
  rw [QuantumInformation.unitaryChainOp_def]
  simp only [QuantumInformation.unitaryChainOpPrefix_succ,
    QuantumInformation.unitaryChainOpPrefix_zero]
  change ansatzTeethC5 W 5 * (((1 : Matrix Anc3 Anc3 ℂ) ⊗ₖ U) *
      (ansatzTeethC5 W 4 * (((1 : Matrix Anc3 Anc3 ℂ) ⊗ₖ U) *
        (ansatzTeethC5 W 3 * (((1 : Matrix Anc3 Anc3 ℂ) ⊗ₖ U) *
          (ansatzTeethC5 W 2 * (((1 : Matrix Anc3 Anc3 ℂ) ⊗ₖ U) *
            (ansatzTeethC5 W 1 * (((1 : Matrix Anc3 Anc3 ℂ) ⊗ₖ U) * ansatzTeethC5 W 0))))))))) =
    ansatzCircuitC5 W U
  dsimp only [ansatzTeethC5]
  simp only [ansatzCircuitC5_def, gateQU_def, mul_assoc]

/-- 5-slot `ParameterizedComb` (`fig:5 3 pqc`) over `Fin 5 → Matrix.unitaryGroup Anc3 ℂ`. -/
def ansatzCombC5 :
    ParameterizedComb (Fin 5 → Matrix.unitaryGroup Anc3 ℂ) 5 (Fin 2) (Fin 2)
      (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Anc3) :=
  fun θ ↦
    SequentialComb.ofUnitaryTeeth
      (CStarMatrix.pureState ket000) (CStarMatrix.isDensityMatrix_pureState ket000_norm)
      (ansatzTeethC5 fun k ↦ (θ k : Matrix Anc3 Anc3 ℂ))
      (ansatzTeethC5_mem_unitary (fun k ↦ (θ k : Matrix Anc3 Anc3 ℂ)) fun k ↦ (θ k).2)

/-- Definitional unfolding of `ansatzCombC5`. -/
theorem ansatzCombC5_def (θ : Fin 5 → Matrix.unitaryGroup Anc3 ℂ) :
    ansatzCombC5 θ =
      SequentialComb.ofUnitaryTeeth
        (CStarMatrix.pureState ket000) (CStarMatrix.isDensityMatrix_pureState ket000_norm)
        (ansatzTeethC5 fun k ↦ (θ k : Matrix Anc3 Anc3 ℂ))
        (ansatzTeethC5_mem_unitary (fun k ↦ (θ k : Matrix Anc3 Anc3 ℂ)) fun k ↦ (θ k).2) := (rfl)

/-- Explicit optimal 3-qubit ancilla parameters `optimalParamsC5 F hF : Fin 5 → U(8)` specializing
the 5-call ansatz `fig:5 3 pqc` to the exact ancilla-resetting circuit `C_V`
(`fig:5 3 deterministic`). -/
def optimalParamsC5 (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hF : F ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) : Fin 5 → Matrix.unitaryGroup Anc3 ℂ
  | 0 => ⟨gateG F, gateG_mem_unitary hF⟩
  | 1 => ⟨(gateG F)ᴴ * (pauliX ⊗ₖ (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)),
      Submonoid.mul_mem _ (conjTranspose_mem_unitary (gateG_mem_unitary hF))
        (Matrix.kronecker_mem_unitary pauliX_mem_unitary (Submonoid.one_mem _))⟩
  | 2 => ⟨gateG F * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ ctrl0NegZ),
      Submonoid.mul_mem _ (gateG_mem_unitary hF)
        (Matrix.kronecker_mem_unitary (Submonoid.one_mem _) ctrl0NegZ_mem_unitary)⟩
  | 3 => ⟨(gateG F)ᴴ * (pauliX ⊗ₖ (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)),
      Submonoid.mul_mem _ (conjTranspose_mem_unitary (gateG_mem_unitary hF))
        (Matrix.kronecker_mem_unitary pauliX_mem_unitary (Submonoid.one_mem _))⟩
  | 4 => ⟨(1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (hadamardH ⊗ₖ hadamardH),
      Matrix.kronecker_mem_unitary (Submonoid.one_mem _)
        (Matrix.kronecker_mem_unitary hadamardH_mem_unitary hadamardH_mem_unitary)⟩

/-- Specializing `ansatzCircuitC5` at `optimalParamsC5 F hF` yields `circuitC5Of F U`. -/
theorem ansatzCircuitC5_optimalParamsC5
    (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hF : F ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) :
    ansatzCircuitC5 (fun k ↦ (optimalParamsC5 F hF k : Matrix Anc3 Anc3 ℂ)) U =
      circuitC5Of F U := by
  have hw0 : (optimalParamsC5 F hF 0 : Matrix Anc3 Anc3 ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      gateG4 F := by
    change gateG F ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) = _
    rw [← gateG4_def]
  have hw1 : (optimalParamsC5 F hF 1 : Matrix Anc3 Anc3 ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      (gateG4 F)ᴴ * gateX1 := by
    change ((gateG F)ᴴ * (pauliX ⊗ₖ (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))) ⊗ₖ
      (1 : Matrix (Fin 2) (Fin 2) ℂ) = _
    rw [mul_kronecker_one_right, ← gateG4_conjTranspose, ← gateX1_def]
  have hw2 : (optimalParamsC5 F hF 2 : Matrix Anc3 Anc3 ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      gateG4 F * gateC0NegZ4 := by
    change (gateG F * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ ctrl0NegZ)) ⊗ₖ
      (1 : Matrix (Fin 2) (Fin 2) ℂ) = _
    rw [mul_kronecker_one_right, ← gateG4_def, ← gateC0NegZ4_def]
  have hw3 : (optimalParamsC5 F hF 3 : Matrix Anc3 Anc3 ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      (gateG4 F)ᴴ * gateX1 := hw1
  have hw4 : (optimalParamsC5 F hF 4 : Matrix Anc3 Anc3 ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      gateH23 := by
    change ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (hadamardH ⊗ₖ hadamardH)) ⊗ₖ
      (1 : Matrix (Fin 2) (Fin 2) ℂ) = _
    rw [← gateH23_def]
  rw [ansatzCircuitC5_def, hw0, hw1, hw2, hw3, hw4, circuitC5Of_def]
  calc gateH23 * gateQU U * ((gateG4 F)ᴴ * gateX1) * gateQU U *
        (gateG4 F * gateC0NegZ4) * gateQU U * ((gateG4 F)ᴴ * gateX1) * gateQU U *
        gateG4 F * gateQU U * gateH23
      = gateH23 * gateQU U * (gateG4 F)ᴴ * (gateX1 * gateQU U) *
          gateG4 F * gateC0NegZ4 * gateQU U * (gateG4 F)ᴴ * (gateX1 * gateQU U) *
          gateG4 F * gateQU U * gateH23 := by simp only [mul_assoc]
    _ = gateH23 * gateQU U * (gateG4 F)ᴴ * (gateQU U * gateX1) *
          gateG4 F * gateC0NegZ4 * gateQU U * (gateG4 F)ᴴ * (gateQU U * gateX1) *
          gateG4 F * gateQU U * gateH23 := by rw [gateX1_comm_gateQU]
    _ = gateH23 * gateQU U * (gateG4 F)ᴴ * gateQU U * gateX1 *
          gateG4 F * gateC0NegZ4 * gateQU U * (gateG4 F)ᴴ * gateQU U * gateX1 *
          gateG4 F * gateQU U * gateH23 := by simp only [mul_assoc]

/-- Evaluating `ansatzCombC5 (optimalParamsC5 F hF)` on any uniform unitary slot `U` reproduces
the evaluation of `combC5Of F hF` (and the link-product pairing with `performanceTensor`). -/
theorem ansatzCombC5_optimalParamsC5
    (F : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hF : F ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    (ansatzCombC5 (optimalParamsC5 F hF)).eval (fun _ ↦ QuantumChannel.ofUnitary U hU) =
        (combC5Of F hF).eval (fun _ ↦ QuantumChannel.ofUnitary U hU) ∧
      ∀ T : CStarMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
        CStarMatrix.trace
            ((ansatzCombC5 (optimalParamsC5 F hF)).choiOperator *
              performanceTensor T (fun _ ↦ QuantumChannel.ofUnitary U hU)) =
          CStarMatrix.trace
            ((combC5Of F hF).choiOperator *
              performanceTensor T (fun _ ↦ QuantumChannel.ofUnitary U hU)) := by
  have heval :
      (ansatzCombC5 (optimalParamsC5 F hF)).eval (fun _ ↦ QuantumChannel.ofUnitary U hU) =
        (combC5Of F hF).eval (fun _ ↦ QuantumChannel.ofUnitary U hU) := by
    refine QuantumChannel.ext fun X ↦ ?_
    rw [ansatzCombC5_def, combC5Of_def,
      SequentialComb.eval_ofUnitaryTeeth, SequentialComb.eval_ofUnitaryTeeth,
      ansatzTeethC5_unitaryChainOp, ansatzCircuitC5_optimalParamsC5, unitaryChainOp_teethC5]
  refine ⟨heval, fun T ↦ ?_⟩
  rw [(ansatzCombC5 (optimalParamsC5 F hF)).trace_choiOperator_mul_performanceTensor,
    (combC5Of F hF).trace_choiOperator_mul_performanceTensor, heval]

/-- Instantiating `ansatzCombC5` at `optimalParamsC5 concreteGateF concreteGateF_mem_unitary`
achieves zero normalized Haar comb loss against `haarInversionPerfOp 5`. -/
theorem ansatzCombC5_concrete_haar_loss_eq_zero :
    combLoss ansatzCombC5 ((4 : ℂ)⁻¹ • haarInversionPerfOp 5)
      (optimalParamsC5 concreteGateF concreteGateF_mem_unitary) = 0 := by
  refine (combLoss_haarInversionPerfOp_eq_zero_of_exact ansatzCombC5
    (optimalParamsC5 concreteGateF concreteGateF_mem_unitary) fun U ↦ ?_).2
  rw [(ansatzCombC5_optimalParamsC5 concreteGateF concreteGateF_mem_unitary
    (U : Matrix (Fin 2) (Fin 2) ℂ) (Matrix.specialUnitaryGroup_le_unitaryGroup U.2)).1,
    ← combC5_def]
  exact combC5_eval (U : Matrix (Fin 2) (Fin 2) ℂ) (Matrix.specialUnitaryGroup_le_unitaryGroup U.2)

end AnsatzC5

/-! ### 4. Full `U(2)` Haar Unitary Inversion Performance Operator (`Eq. (5)`) -/

section HaarU2PerformanceOperator

private def u2EntryCLM {W : Type*} [Fintype W] (i j : W) :
    CStarMatrix W W ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun M ↦ by
      rw [one_mul]
      exact CStarMatrix.norm_entry_le_norm (M := M) (i := i) (j := j)

private def u2TraceMulLeftCLM {W : Type*} [Fintype W] (A : CStarMatrix W W ℂ) :
    CStarMatrix W W ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ CStarMatrix.trace (A * M)
      map_add' := fun M N ↦ by rw [mul_add, CStarMatrix.trace_add]
      map_smul' := fun c M ↦ by rw [mul_smul_comm, CStarMatrix.trace_smul, smul_eq_mul]; rfl }
    ((Fintype.card W : ℝ) * ‖A‖) fun M ↦ by
      change ‖CStarMatrix.trace (A * M)‖ ≤ (Fintype.card W : ℝ) * ‖A‖ * ‖M‖
      calc
        ‖CStarMatrix.trace (A * M)‖
            = ‖∑ i : W, (A * M) i i‖ := rfl
        _ ≤ ∑ i : W, ‖(A * M) i i‖ := norm_sum_le Finset.univ _
        _ ≤ ∑ _ : W, ‖A * M‖ :=
          Finset.sum_le_sum fun i _ ↦ CStarMatrix.norm_entry_le_norm (M := A * M) (i := i) (j := i)
        _ = (Fintype.card W : ℝ) * ‖A * M‖ := by simp
        _ ≤ (Fintype.card W : ℝ) * (‖A‖ * ‖M‖) :=
          mul_le_mul_of_nonneg_left (norm_mul_le A M) (Nat.cast_nonneg _)
        _ = (Fintype.card W : ℝ) * ‖A‖ * ‖M‖ := by ring

/-- Haar-averaged unitary inversion performance operator (Eq. (5), `main.tex:211-212`) integrated
against the normalized Haar probability measure on the full unitary group `U(2)`. -/
def haarInversionPerfOpU2 (m : ℕ) :
    CStarMatrix (CombWire m (Fin 2) (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2))
      (CombWire m (Fin 2) (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2)) ℂ :=
  ∫ U : Matrix.unitaryGroup (Fin 2) ℂ,
    unitaryInversionPerfOp m (U : Matrix (Fin 2) (Fin 2) ℂ) U.2
    ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin 2) ℂ)

/-- Definitional unfolding of `haarInversionPerfOpU2`. -/
theorem haarInversionPerfOpU2_def (m : ℕ) :
    haarInversionPerfOpU2 m =
      ∫ U : Matrix.unitaryGroup (Fin 2) ℂ,
        unitaryInversionPerfOp m (U : Matrix (Fin 2) (Fin 2) ℂ) U.2
        ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin 2) ℂ) := by rfl

/-- `haarInversionPerfOpU2 m` is positive semidefinite in `CStarMatrix`. -/
theorem haarInversionPerfOpU2_nonneg (m : ℕ) : 0 ≤ haarInversionPerfOpU2 m := by
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
  intro x
  let W := CombWire m (Fin 2) (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2)
  let qCLM : CStarMatrix W W ℂ →L[ℂ] ℂ :=
    ∑ i : W, ∑ j : W, (star (x i) * x j) • u2EntryCLM i j
  have hq (M : CStarMatrix W W ℂ) : qCLM M = ∑ i : W, ∑ j : W, star (x i) * M i j * x j := by
    have hev (i j : W) : u2EntryCLM i j M = M i j := rfl
    simp only [qCLM, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, hev, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hquad :
      (∑ i : W, ∑ j : W, star (x i) * haarInversionPerfOpU2 m i j * x j) =
        ∫ U : Matrix.unitaryGroup (Fin 2) ℂ,
          qCLM (unitaryInversionPerfOp m (U : Matrix (Fin 2) (Fin 2) ℂ) U.2)
          ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin 2) ℂ) := by
    rw [← hq, haarInversionPerfOpU2_def,
      ← qCLM.integral_comp_comm (integrable_unitaryInversionPerfOp_u2 m)]
  have hq_int :
      Integrable (fun U : Matrix.unitaryGroup (Fin 2) ℂ ↦
        qCLM (unitaryInversionPerfOp m (U : Matrix (Fin 2) (Fin 2) ℂ) U.2))
        (TauCeti.haarProb (Matrix.unitaryGroup (Fin 2) ℂ)) :=
    qCLM.integrable_comp (integrable_unitaryInversionPerfOp_u2 m)
  have hpt (U : Matrix.unitaryGroup (Fin 2) ℂ) :
      0 ≤ qCLM (unitaryInversionPerfOp m (U : Matrix (Fin 2) (Fin 2) ℂ) U.2) := by
    rw [hq]
    exact CStarMatrix.nonneg_iff_forall_sum_nonneg.mp (unitaryInversionPerfOp_nonneg m _ _) x
  rw [hquad, Complex.nonneg_iff]
  refine ⟨?_, ?_⟩
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hq_int]
    exact integral_nonneg fun U ↦ (Complex.nonneg_iff.mp (hpt U)).1
  · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hq_int]
    have him :
        (fun U : Matrix.unitaryGroup (Fin 2) ℂ ↦
          Complex.imCLM (qCLM (unitaryInversionPerfOp m (U : Matrix (Fin 2) (Fin 2) ℂ) U.2))) =
          0 := by
      funext U
      exact ((Complex.nonneg_iff.mp (hpt U)).2).symm
    rw [him, Pi.zero_def, integral_zero]

/-- Link-product Haar trace identity for `haarInversionPerfOpU2 m` over `U(2)`. -/
theorem trace_choiOperator_mul_haarInversionPerfOpU2 {m : ℕ}
    {Aux : Fin (m + 2) → Type v} [∀ k, Fintype (Aux k)]
    (c : SequentialComb m (Fin 2) (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) Aux) :
    CStarMatrix.trace (c.choiOperator * haarInversionPerfOpU2 m) =
      ∫ U : Matrix.unitaryGroup (Fin 2) ℂ,
        CStarMatrix.trace
          (choiMatrixFlat
            (c.eval (fun _ ↦ QuantumChannel.ofUnitary (U : Matrix (Fin 2) (Fin 2) ℂ) U.2)) *
            choiVecProj (U : Matrix (Fin 2) (Fin 2) ℂ)⁻¹)
        ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin 2) ℂ) := by
  let L := u2TraceMulLeftCLM c.choiOperator
  have hL (M : CStarMatrix (CombWire m (Fin 2) (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2))
      (CombWire m (Fin 2) (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2)) ℂ) :
      L M = CStarMatrix.trace (c.choiOperator * M) := rfl
  rw [← hL, haarInversionPerfOpU2_def,
    ← L.integral_comp_comm (integrable_unitaryInversionPerfOp_u2 m)]
  congr 1
  funext U
  rw [hL, unitaryInversionPerfOp_def, c.trace_choiOperator_mul_performanceTensor]

/-- Exact unitary inversion across all `U ∈ U(2)` gives unnormalized `U(2)` Haar trace `4`. -/
theorem trace_choiOperator_mul_haarInversionPerfOpU2_eq_four_of_exact {m : ℕ}
    {Aux : Fin (m + 2) → Type v} [∀ k, Fintype (Aux k)]
    (c : SequentialComb m (Fin 2) (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) Aux)
    (hc : ∀ U : Matrix.unitaryGroup (Fin 2) ℂ,
      c.eval (fun _ ↦ QuantumChannel.ofUnitary (U : Matrix (Fin 2) (Fin 2) ℂ) U.2) =
      QuantumChannel.ofUnitary (U : Matrix (Fin 2) (Fin 2) ℂ)⁻¹
        (inv_mem_unitaryGroup U.2)) :
    CStarMatrix.trace (c.choiOperator * haarInversionPerfOpU2 m) = 4 := by
  rw [trace_choiOperator_mul_haarInversionPerfOpU2]
  have hconst :
      (fun U : Matrix.unitaryGroup (Fin 2) ℂ ↦
        CStarMatrix.trace
          (choiMatrixFlat
            (c.eval (fun _ ↦ QuantumChannel.ofUnitary (U : Matrix (Fin 2) (Fin 2) ℂ) U.2)) *
            choiVecProj (U : Matrix (Fin 2) (Fin 2) ℂ)⁻¹)) =
        fun _ : Matrix.unitaryGroup (Fin 2) ℂ ↦ (4 : ℂ) := by
    funext U
    rw [hc U, choiMatrixFlat_ofUnitary,
      trace_choiVecProj_mul_self_of_unitary _ (inv_mem_unitaryGroup U.2)]
    norm_num
  rw [hconst, integral_const, probReal_univ, one_smul]

/-- `combC4` achieves unit `U(2)` Haar-averaged process fidelity and zero normalized `U(2)` Haar
comb loss against `haarInversionPerfOpU2 4`. -/
theorem combC4_haarU2_loss_eq_zero :
    (CStarMatrix.trace (combC4.choiOperator * ((4 : ℂ)⁻¹ • haarInversionPerfOpU2 4))).re = 1 ∧
      combLoss (fun _ : Unit ↦ combC4) ((4 : ℂ)⁻¹ • haarInversionPerfOpU2 4) () = 0 := by
  have htr :
      CStarMatrix.trace (combC4.choiOperator * ((4 : ℂ)⁻¹ • haarInversionPerfOpU2 4)) = 1 := by
    rw [mul_smul_comm, CStarMatrix.trace_smul, smul_eq_mul,
      trace_choiOperator_mul_haarInversionPerfOpU2_eq_four_of_exact combC4 fun U ↦
        combC4_eval (U : Matrix (Fin 2) (Fin 2) ℂ) U.2]
    norm_num
  have hre :
      (CStarMatrix.trace (combC4.choiOperator * ((4 : ℂ)⁻¹ • haarInversionPerfOpU2 4))).re = 1 := by
    rw [htr]; simp
  refine ⟨hre, ?_⟩
  rw [combLoss_def, hre, sub_self]

/-- `combC5` achieves unit `U(2)` Haar-averaged process fidelity and zero normalized `U(2)` Haar
comb loss against `haarInversionPerfOpU2 5`. -/
theorem combC5_haarU2_loss_eq_zero :
    (CStarMatrix.trace (combC5.choiOperator * ((4 : ℂ)⁻¹ • haarInversionPerfOpU2 5))).re = 1 ∧
      combLoss (fun _ : Unit ↦ combC5) ((4 : ℂ)⁻¹ • haarInversionPerfOpU2 5) () = 0 := by
  have htr :
      CStarMatrix.trace (combC5.choiOperator * ((4 : ℂ)⁻¹ • haarInversionPerfOpU2 5)) = 1 := by
    rw [mul_smul_comm, CStarMatrix.trace_smul, smul_eq_mul,
      trace_choiOperator_mul_haarInversionPerfOpU2_eq_four_of_exact combC5 fun U ↦
        combC5_eval (U : Matrix (Fin 2) (Fin 2) ℂ) U.2]
    norm_num
  have hre :
      (CStarMatrix.trace (combC5.choiOperator * ((4 : ℂ)⁻¹ • haarInversionPerfOpU2 5))).re = 1 := by
    rw [htr]; simp
  refine ⟨hre, ?_⟩
  rw [combLoss_def, hre, sub_self]

end HaarU2PerformanceOperator

end Papers.arxiv_2403_03761

end

end
