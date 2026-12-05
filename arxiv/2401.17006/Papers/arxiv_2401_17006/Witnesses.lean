module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Nöller, Nikolai Miklin, Martin Kliesch,
   Mariami Gachechiladze, "Classical certification of quantum gates under the dimension
   assumption", arXiv:2401.17006, https://arxiv.org/abs/2401.17006, DOI:
   https://doi.org/10.22331/q-2025-08-08-1825. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17006.UniversalSelfTest
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete non-degenerate joint-hypothesis witnesses

This module instantiates the main theorems and lemmas of `arXiv:2401.17006` on concrete,
non-degenerate intended-domain quantum models and operators, confirming joint satisfiability of
all hypotheses and non-vacuity of every headline statement:

- **Theorem 3** (`witness_selftest_S_gate_noisy`): strictly mixed initial state
  `(99 / 100) |+⟩⟨+| + (1 / 100) |-⟩⟨-|` achieving single-round passing probability `99 / 100`
  (`ε = 1 / 100 > 0`).
- **Corollary 4** (`witness_sample_complexity_S_gate_rejected`): identity-gate model with average
  gate fidelity `2 / 3` against every unitary conjugate `U S U†`, violating
  `IsEpsCloseToSGateTarget` at `ε = 1 / 10` and triggering exponential acceptance decay.
- **Theorem 5** (`witness_selftest_universal_twisted_ZT`): non-trivially gauge-transformed
  (`U = H ≠ 1`), complex-conjugated (`conj = true`) realization of the `Z T` target model passing
  Protocol 1 with probability `1` under uniform sampling over `univGateSequences`.
- **Lemmas 6–8** (`witness_horn_block_ineq`, `witness_double_channel_purity`,
  `witness_unitarity_of_maps_onb_and_pure`): non-diagonal block-PSD matrix, Hadamard channel on
  `|+⟩`, and phase gate `S` on `{|0⟩, |1⟩}` and `|+⟩`.
-/

public section

namespace Papers.arxiv_2401_17006

open Matrix Finset
open scoped ComplexOrder

/-! ### Theorem 3 noisy mixed-state witness (`ε = 1 / 100`) -/

section Theorem3Witness

/-- Strictly mixed initial state `(99 / 100) |+⟩⟨+| + (1 / 100) |-⟩⟨-|` (`rank 2`, `≠ |+⟩⟨+|`). -/
noncomputable def noisyPlusState : Matrix Bool Bool ℂ :=
  (99 / 100 : ℝ) • projPlus + (1 / 100 : ℝ) • projMinus

theorem isDensityMatrix_noisyPlusState : Cslib.Quantum.IsDensityMatrix noisyPlusState := by
  refine ⟨?_, ?_⟩
  · exact (isDensityMatrix_projPlus.posSemidef.smul (by norm_num : (0 : ℝ) ≤ 99 / 100)).add
      (isDensityMatrix_projMinus.posSemidef.smul (by norm_num : (0 : ℝ) ≤ 1 / 100))
  · simp only [noisyPlusState, Matrix.trace_add, Matrix.trace_smul,
      isDensityMatrix_projPlus.trace_eq_one, isDensityMatrix_projMinus.trace_eq_one,
      Complex.real_smul, mul_one]
    norm_num

/-- A noisy single-qubit S-gate model with ideal `(S, S†)` gates and `{|+⟩⟨+|, |-⟩⟨-|}` POVM but
strictly mixed initial state `noisyPlusState`. -/
noncomputable def noisySGateModel : QuantumModel SGateLabel Outcome Bool where
  state := noisyPlusState
  state_isDensityMatrix := isDensityMatrix_noisyPlusState
  channel := sGateTargetModel.toQuantumModel.channel
  povm := pmPOVM

theorem noisyPlusState_ne_projPlus : noisyPlusState ≠ projPlus := by
  intro h
  have hft := congrFun (congrFun h false) true
  simp only [noisyPlusState, Matrix.add_apply, Matrix.smul_apply, projPlus_apply, projMinus_apply,
    Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, Complex.real_smul] at hft
  have hre := congrArg Complex.re hft
  norm_num at hre

private theorem projPlus_mul_projMinus : projPlus * projMinus = 0 := by
  ext a b
  cases a <;> cases b <;>
    simp [Matrix.mul_apply, projPlus_apply, projMinus_apply]

private theorem projMinus_mul_projPlus : projMinus * projPlus = 0 := by
  ext a b
  cases a <;> cases b <;>
    simp [Matrix.mul_apply, projPlus_apply, projMinus_apply]

private theorem zGate_conj_projPlus' : zGate * projPlus * zGateᴴ = projMinus := by
  ext a b
  cases a <;> cases b <;>
    simp [Cslib.Quantum.pauliZ_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      projPlus_apply, projMinus_apply]

private theorem zGate_conj_projMinus' : zGate * projMinus * zGateᴴ = projPlus := by
  ext a b
  cases a <;> cases b <;>
    simp [Cslib.Quantum.pauliZ_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      projPlus_apply, projMinus_apply]

/-- `noisySGateModel` achieves exact single-round passing probability `99 / 100 = 1 - 1 / 100`. -/
theorem noisySGateModel_passProb : sGateSingleRoundPassProb noisySGateModel = 99 / 100 := by
  have hS_Si : sGate * sGateᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp sGate_mem_unitaryGroup
  have hSi_S : sGateᴴ * sGate = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp sGate_mem_unitaryGroup
  have hSi_sq : sGateᴴ * sGateᴴ = zGate := by
    rw [← Matrix.conjTranspose_mul, sGate_mul_sGate, Cslib.Quantum.pauliZ_isHermitian.eq]
  have htr_pp : (projPlus * projPlus).trace.re = 1 := by
    rw [projPlus_eq_pureState, Cslib.Quantum.pureState_mul_self_of_norm_eq_one _ norm_ketPlus,
      ← projPlus_eq_pureState, isDensityMatrix_projPlus.trace_eq_one, Complex.one_re]
  have htr_mm : (projMinus * projMinus).trace.re = 1 := by
    rw [projMinus_eq_pureState, Cslib.Quantum.pureState_mul_self_of_norm_eq_one _ norm_ketMinus,
      ← projMinus_eq_pureState, isDensityMatrix_projMinus.trace_eq_one, Complex.one_re]
  have htr_p : (projPlus * noisyPlusState).trace.re = 99 / 100 := by
    simp only [noisyPlusState, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_smul,
      projPlus_mul_projMinus, smul_zero, add_zero, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, htr_pp]
    norm_num
  have hz_noisy : zGate * noisyPlusState * zGateᴴ =
      (99 / 100 : ℝ) • projMinus + (1 / 100 : ℝ) • projPlus := by
    simp only [noisyPlusState, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      zGate_conj_projPlus', zGate_conj_projMinus']
  have htr_mz : (projMinus * (zGate * noisyPlusState * zGateᴴ)).trace.re = 99 / 100 := by
    rw [hz_noisy]
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_smul, projMinus_mul_projPlus,
      smul_zero, add_zero, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, htr_mm]
    norm_num
  have hconj (A B σ : Matrix Bool Bool ℂ) : A * (B * σ * Bᴴ) * Aᴴ = (A * B) * σ * (A * B)ᴴ := by
    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [sGateSingleRoundPassProb_eq]
  have h0 : noisySGateModel.outcomeProb [] .plus = 99 / 100 := by
    rw [QuantumModel.outcomeProb_eq, QuantumModel.applySequence_nil]
    simpa [noisySGateModel] using htr_p
  have h1 : noisySGateModel.outcomeProb [.s, .sInv] .plus = 99 / 100 := by
    rw [QuantumModel.outcomeProb_eq, QuantumModel.applySequence_pair]
    simp only [noisySGateModel, UnitaryTargetModel.toQuantumModel_channel, sGateTargetModel_gate_s,
      sGateTargetModel_gate_sInv, pmPOVM_effect_plus, QuantumChannel.ofUnitary_apply]
    rw [hconj, hSi_S, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    exact htr_p
  have h2 : noisySGateModel.outcomeProb [.sInv, .s] .plus = 99 / 100 := by
    rw [QuantumModel.outcomeProb_eq, QuantumModel.applySequence_pair]
    simp only [noisySGateModel, UnitaryTargetModel.toQuantumModel_channel, sGateTargetModel_gate_s,
      sGateTargetModel_gate_sInv, pmPOVM_effect_plus, QuantumChannel.ofUnitary_apply]
    rw [hconj, hS_Si, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    exact htr_p
  have h3 : noisySGateModel.outcomeProb [.s, .s] .minus = 99 / 100 := by
    rw [QuantumModel.outcomeProb_eq, QuantumModel.applySequence_pair]
    simp only [noisySGateModel, UnitaryTargetModel.toQuantumModel_channel, sGateTargetModel_gate_s,
      pmPOVM_effect_minus, QuantumChannel.ofUnitary_apply]
    rw [hconj, sGate_mul_sGate]
    exact htr_mz
  have h4 : noisySGateModel.outcomeProb [.sInv, .sInv] .minus = 99 / 100 := by
    rw [QuantumModel.outcomeProb_eq, QuantumModel.applySequence_pair]
    simp only [noisySGateModel, UnitaryTargetModel.toQuantumModel_channel,
      sGateTargetModel_gate_sInv, pmPOVM_effect_minus, QuantumChannel.ofUnitary_apply]
    rw [hconj, hSi_sq]
    exact htr_mz
  rw [h0, h1, h2, h3, h4]
  norm_num

/-- Non-degenerate joint-hypothesis witness for **Theorem 3** (`selftest_S_gate_explicit`) at
strictly positive infidelity `ε = 1 / 100` (`noisyPlusState ≠ projPlus`). -/
theorem witness_selftest_S_gate_noisy :
    noisySGateModel.state ≠ projPlus ∧
    ∃ (U : Matrix Bool Bool ℂ) (hU : U ∈ Matrix.unitaryGroup Bool ℂ),
      1 - 750 * (1 / 100 : ℝ) ≤
        QuantumChannel.avgGateFidelity (noisySGateModel.channel .s)
          (QuantumChannel.ofUnitary (U * sGate * Uᴴ)
            (unitaryGroup_conj hU sGate_mem_unitaryGroup)) ∧
      1 - 750 * (1 / 100 : ℝ) ≤
        QuantumChannel.avgGateFidelity (noisySGateModel.channel .sInv)
          (QuantumChannel.ofUnitary (U * sGateᴴ * Uᴴ)
            (unitaryGroup_conj hU (unitaryGroup_conjTranspose sGate_mem_unitaryGroup))) ∧
      1 - (15 / 2 : ℝ) * (1 / 100 : ℝ) ≤
        (noisySGateModel.state * (U * projPlus * Uᴴ)).trace.re ∧
      ‖Matrix.toEuclideanCLM (n := Bool) (𝕜 := ℂ)
        (noisySGateModel.povm.effect .plus - U * projPlus * Uᴴ)‖ ≤ (5 / 2 : ℝ) * (1 / 100 : ℝ) :=
  ⟨noisyPlusState_ne_projPlus,
    selftest_S_gate_explicit noisySGateModel (1 / 100) (by rw [noisySGateModel_passProb]; norm_num)⟩

end Theorem3Witness

/-! ### Corollary 4 rejected-model witness (`identityGateModel`) -/

section Corollary4Witness

/-- A single-qubit model whose gates are all the identity channel `QuantumChannel.id`. -/
noncomputable def identityGateModel : QuantumModel SGateLabel Outcome Bool where
  state := projPlus
  state_isDensityMatrix := isDensityMatrix_projPlus
  channel _ := QuantumChannel.id
  povm := pmPOVM

/-- For every unitary gauge `U ∈ U(2)`, the average gate fidelity between the identity channel and
`U S U†` equals `2 / 3`. -/
theorem avgGateFidelity_id_conj_sGate (U : Matrix Bool Bool ℂ)
    (hU : U ∈ Matrix.unitaryGroup Bool ℂ) :
    QuantumChannel.avgGateFidelity (QuantumChannel.id : QuantumChannel Bool)
      (QuantumChannel.ofUnitary (U * sGate * Uᴴ) (unitaryGroup_conj hU sGate_mem_unitaryGroup)) =
        2 / 3 := by
  have hid_eq : (QuantumChannel.id : QuantumChannel Bool) =
      QuantumChannel.ofUnitary (1 : Matrix Bool Bool ℂ) (Submonoid.one_mem _) := by
    refine QuantumChannel.ext (LinearMap.ext fun X ↦ ?_)
    change QuantumChannel.id X = QuantumChannel.ofUnitary 1 _ X
    simp
  rw [QuantumChannel.avgGateFidelity_qubit, hid_eq, QuantumChannel.choiState_ofUnitary,
    QuantumChannel.choiState_ofUnitary, trace_pureState_mul_pureState, Complex.ofReal_re]
  have hinner :
      inner ℂ (QuantumChannel.choiVec (1 : Matrix Bool Bool ℂ))
        (QuantumChannel.choiVec (U * sGate * Uᴴ)) =
          (2 : ℂ)⁻¹ * (U * sGate * Uᴴ).trace := by
    have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
    simp only [QuantumChannel.choiVec_apply, Fintype.card_bool, Nat.cast_ofNat, Pi.star_apply,
      star_mul', Complex.star_def, Complex.conj_ofReal, Matrix.one_apply, Matrix.trace,
      Matrix.diag_apply, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
      mul_one, mul_zero, map_zero, map_one, zero_mul, add_zero, zero_add]
    calc
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (U * sGate * Uᴴ) true true) +
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (U * sGate * Uᴴ) false false)
          = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
              ((U * sGate * Uᴴ) true true + (U * sGate * Uᴴ) false false) := by ring
      _ = (2 : ℂ)⁻¹ * ((U * sGate * Uᴴ) true true + (U * sGate * Uᴴ) false false) := by rw [hsq]
  have hU2 : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have htr : (U * sGate * Uᴴ).trace = 1 + Complex.I := by
    rw [Matrix.trace_mul_cycle, hU2, Matrix.one_mul, Matrix.trace, Fintype.sum_bool]
    simp [Matrix.diag_apply, add_comm]
  rw [hinner, htr]
  have hnorm_sq : ‖(2 : ℂ)⁻¹ * (1 + Complex.I)‖ ^ 2 = 1 / 2 := by
    rw [Complex.sq_norm, map_mul, map_inv₀, Complex.normSq_ofNat, Complex.normSq_apply]
    norm_num
  rw [hnorm_sq]
  norm_num

/-- `identityGateModel` is not `(1 / 10)`-close to `sGateTargetModel`. -/
theorem not_isEpsClose_identityGateModel :
    ¬ IsEpsCloseToSGateTarget identityGateModel (1 / 10) := by
  intro h
  obtain ⟨U, hU, hS, -, -, -⟩ := (isEpsCloseToSGateTarget_iff _ _).mp h
  change 1 - (1 / 10 : ℝ) ≤
    QuantumChannel.avgGateFidelity QuantumChannel.id
      (QuantumChannel.ofUnitary (U * sGate * Uᴴ)
        (unitaryGroup_conj hU sGate_mem_unitaryGroup)) at hS
  rw [avgGateFidelity_id_conj_sGate U hU] at hS
  linarith

/-- Non-degenerate joint-hypothesis witness for **Corollary 4** (`sample_complexity_S_gate_iid`)
showing concrete acceptance rejection `≤ 1 / 10` for `identityGateModel` at `ε = δ = 1 / 10`. -/
theorem witness_sample_complexity_S_gate_rejected :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧
      protocolAcceptProb (fun _ : Fin N ↦ identityGateModel)
        sGateSequences sGateOutcome sGateUniformDist ≤ 1 / 10 := by
  obtain ⟨C, hC, hsound⟩ := sample_complexity_S_gate_iid
  let N : ℕ := Nat.ceil ((C / (1 / 10 : ℝ)) * Real.log (1 / 10 : ℝ)⁻¹)
  refine ⟨C, N, hC, ?_⟩
  rw [protocolAcceptProb_const, ← sGateSingleRoundPassProb_eq_singleRound]
  exact hsound (1 / 10) (1 / 10) (by norm_num) (by norm_num) (by norm_num) N
    (Nat.le_ceil _) identityGateModel not_isEpsClose_identityGateModel

end Corollary4Witness

/-! ### Theorem 5 twisted `U = H`, `conj = true`, `Z T` witness -/

section Theorem5Witness

/-- Non-trivially gauge-transformed (`U = H ≠ 1`) and complex-conjugated (`conj = true`)
realization of the alternative `Z T` universal target model (`univTargetModelZT`). -/
noncomputable def twistedUnivZTModel : QuantumModel UnivGateLabel Outcome Bool where
  state := hGate * optConj true univTargetModelZT.state * hGateᴴ
  state_isDensityMatrix := by
    have hconj_pp : optConj true univTargetModelZT.state = projPlus := by
      rw [univTargetModelZT_state]
      ext a b
      simp [optConj_true, matConj_apply, projPlus_apply]
    rw [hconj_pp]
    exact isDensityMatrix_projPlus.conj_unitary Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup
  channel x := QuantumChannel.ofUnitary
    (hGate * optConj true (univTargetModelZT.gate x) * hGateᴴ)
    (unitaryGroup_conj_optConj Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup
      (univTargetModelZT.gate_mem_unitaryGroup x) true)
  povm :=
    { effect a := hGate * optConj true (pmPOVM.effect a) * hGateᴴ
      posSemidef a := by
        have hrea : optConj true (pmPOVM.effect a) = pmPOVM.effect a := by
          cases a
          · ext i j; simp [optConj_true, matConj_apply, projPlus_apply]
          · ext i j; cases i <;> cases j <;> simp [optConj_true, matConj_apply, projMinus_apply]
        rw [hrea]
        exact (pmPOVM.posSemidef a).mul_mul_conjTranspose_same hGate
      sum_effect := by
        have hH1 : hGate * hGateᴴ = 1 := by
          simpa only [Matrix.star_eq_conjTranspose] using
            Matrix.mem_unitaryGroup_iff.mp Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup
        have hrea (a : Outcome) : optConj true (pmPOVM.effect a) = pmPOVM.effect a := by
          cases a
          · ext i j; simp [optConj_true, matConj_apply, projPlus_apply]
          · ext i j; cases i <;> cases j <;> simp [optConj_true, matConj_apply, projMinus_apply]
        change ∑ a ∈ ({.plus, .minus} : Finset Outcome),
          hGate * optConj true (pmPOVM.effect a) * hGateᴴ = 1
        rw [Finset.sum_pair (by decide), hrea .plus, hrea .minus, pmPOVM_effect_plus,
          pmPOVM_effect_minus, ← Matrix.add_mul, ← Matrix.mul_add, projPlus_add_projMinus,
          Matrix.mul_one, hH1] }

theorem twistedUnivZTModel_implementsCorrectly :
    ImplementsCorrectly univTargetModelZT twistedUnivZTModel :=
  (implementsCorrectly_iff _ _).mpr
    ⟨hGate, Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup, true, rfl, fun _ ↦ rfl,
      fun a ↦ by simp [twistedUnivZTModel, univTargetModelZT_povm]⟩

theorem twistedUnivZTModel_state_ne_projPlus : twistedUnivZTModel.state ≠ projPlus := by
  intro h
  have hft := congrFun (congrFun h false) true
  have hconj_pp : optConj true univTargetModelZT.state = projPlus := by
    rw [univTargetModelZT_state]
    ext a b
    simp [optConj_true, matConj_apply, projPlus_apply]
  change (hGate * optConj true univTargetModelZT.state * hGateᴴ) false true = projPlus false true
    at hft
  rw [hconj_pp] at hft
  simp only [Cslib.Quantum.Gate.hadamardMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
    projPlus_apply, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Bool.and_self,
    Bool.false_and, Bool.and_false, one_mul, star_mul', Complex.star_def,
    Complex.conj_ofReal] at hft
  have hre := congrArg Complex.re hft
  norm_num at hre

/-- Uniform sampling distribution `μ(x) = 1 / 12` over the 12 universal gate sequences. -/
noncomputable def univUniformDist : List UnivGateLabel → ℝ := fun _ ↦ (1 : ℝ) / 12

theorem sum_univUniformDist : ∑ xs ∈ univGateSequences, univUniformDist xs = 1 := by
  have hcard : univGateSequences.card = 12 := by decide
  simp only [univUniformDist, Finset.sum_const, hcard, nsmul_eq_mul]
  norm_num

/-- Non-degenerate joint-hypothesis witness for **Theorem 5** (`selftest_universal_gate_set` and
`selftest_universal_gate_set_implementsCorrectly`) on the non-trivially twisted `Z T` model. -/
theorem witness_selftest_universal_twisted_ZT :
    twistedUnivZTModel.state ≠ projPlus ∧
    (ImplementsCorrectly univTargetModel twistedUnivZTModel ∨
      ImplementsCorrectly univTargetModelZT twistedUnivZTModel) := by
  have hpass :
      twistedUnivZTModel.singleRoundPassProb univGateSequences univGateOutcome univUniformDist =
        1 := by
    rw [twistedUnivZTModel_implementsCorrectly.singleRoundPassProb_eq]
    exact univTargetModelZT_passProb_eq_one univUniformDist sum_univUniformDist
  exact ⟨twistedUnivZTModel_state_ne_projPlus,
    selftest_universal_gate_set_implementsCorrectly twistedUnivZTModel univUniformDist
      (fun _ _ ↦ by norm_num [univUniformDist]) sum_univUniformDist hpass⟩

end Theorem5Witness

/-! ### Appendix B (Lemmas 6–8) non-degenerate witnesses -/

section AppendixBWitnesses

/-- Non-degenerate witness for **Lemma 6** (`horn_block_posSemidef_ineq`) with nonzero off-diagonal
block `B = (1 / 2) • X`. -/
theorem witness_horn_block_ineq :
    ((1 / 2 : ℝ) • xGate) ≠ 0 ∧
    ∀ v w : Bool → ℂ,
      ‖star v ⬝ᵥ (((1 / 2 : ℝ) • xGate) *ᵥ w)‖ ^ 2 ≤
        (star v ⬝ᵥ ((1 : Matrix Bool Bool ℂ) *ᵥ v)).re *
          (star w ⬝ᵥ ((1 : Matrix Bool Bool ℂ) *ᵥ w)).re := by
  have hne : ((1 / 2 : ℝ) • xGate) ≠ 0 := by
    intro h
    have hft := congrFun (congrFun h false) true
    simp [Cslib.Quantum.pauliX_apply, Complex.real_smul] at hft
  have hpsd :
      (Matrix.fromBlocks (1 : Matrix Bool Bool ℂ) ((1 / 2 : ℝ) • xGate)
        ((1 / 2 : ℝ) • xGate)ᴴ (1 : Matrix Bool Bool ℂ)).PosSemidef := by
    let K : Matrix (Bool ⊕ Bool) (Bool ⊕ Bool) ℂ := Matrix.fromBlocks 1 0 xGate 0
    have hKK : K * Kᴴ = Matrix.fromBlocks (1 : Matrix Bool Bool ℂ) xGate xGate 1 := by
      simp only [K, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one,
        Matrix.conjTranspose_zero, Cslib.Quantum.pauliX_isHermitian.eq,
        Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero,
        add_zero, Cslib.Quantum.pauliX_mul_self]
    have hK_psd : (K * Kᴴ).PosSemidef := by
      simpa only [Matrix.mul_one] using Matrix.PosSemidef.one.mul_mul_conjTranspose_same K
    have hsum :
        Matrix.fromBlocks (1 : Matrix Bool Bool ℂ) ((1 / 2 : ℝ) • xGate)
          ((1 / 2 : ℝ) • xGate)ᴴ (1 : Matrix Bool Bool ℂ) =
          (1 / 2 : ℝ) • (K * Kᴴ) + (1 / 2 : ℝ) • (1 : Matrix (Bool ⊕ Bool) (Bool ⊕ Bool) ℂ) := by
      rw [hKK, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, Matrix.fromBlocks_smul,
        Matrix.fromBlocks_add, Matrix.conjTranspose_smul, star_trivial,
        Cslib.Quantum.pauliX_isHermitian.eq]
      congr 1 <;> simp [← add_smul] <;> norm_num
    rw [hsum]
    exact (hK_psd.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)).add
      (Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 1 / 2))
  exact ⟨hne, horn_block_posSemidef_ineq hpsd⟩

/-- Non-degenerate witness for **Lemma 7** (`double_channel_purity`) using the Hadamard channel on
`|+⟩`. -/
theorem witness_double_channel_purity :
    ∃ θ : EuclideanSpace ℂ Bool, ‖θ‖ = 1 ∧
      QuantumChannel.ofUnitary hGate Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup
        (Cslib.Quantum.pureState ketPlus) = Cslib.Quantum.pureState θ := by
  have hH_herm : hGateᴴ = hGate := Cslib.Quantum.Gate.star_hadamardMatrix
  have hH_sq : hGate * hGate = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup
    rw [Matrix.star_eq_conjTranspose] at h
    simpa [hH_herm] using h
  have hdouble :
      QuantumChannel.ofUnitary hGate Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup
        (QuantumChannel.ofUnitary hGate Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup
          (Cslib.Quantum.pureState ketPlus)) = Cslib.Quantum.pureState ketPlus := by
    simp only [QuantumChannel.ofUnitary_apply, hH_herm]
    calc
      hGate * (hGate * Cslib.Quantum.pureState ketPlus * hGate) * hGate
          = (hGate * hGate) * Cslib.Quantum.pureState ketPlus * (hGate * hGate) := by
            simp only [Matrix.mul_assoc]
      _ = Cslib.Quantum.pureState ketPlus := by rw [hH_sq, Matrix.one_mul, Matrix.mul_one]
  exact double_channel_purity
    (QuantumChannel.ofUnitary hGate Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup)
    norm_ketPlus norm_ketPlus hdouble

/-- Non-degenerate witness for **Lemma 8** (`unitarity_of_maps_onb_and_pure`) using the phase gate
`S` on the computational basis `{|0⟩, |1⟩}` and intermediate state `|+⟩`. -/
theorem witness_unitarity_of_maps_onb_and_pure :
    ∃ (U : Matrix Bool Bool ℂ) (hU : U ∈ Matrix.unitaryGroup Bool ℂ),
      QuantumChannel.ofUnitary sGate sGate_mem_unitaryGroup = QuantumChannel.ofUnitary U hU := by
  let k0 : EuclideanSpace ℂ Bool := WithLp.toLp 2 fun b ↦ if b then 0 else 1
  let k1 : EuclideanSpace ℂ Bool := WithLp.toLp 2 fun b ↦ if b then 1 else 0
  let kpI : EuclideanSpace ℂ Bool :=
    WithLp.toLp 2 fun b ↦ (if b then Complex.I else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  have hk0 : ‖k0‖ = 1 := by
    have hsq : ‖k0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]; simp [k0]
    nlinarith [norm_nonneg k0]
  have hk1 : ‖k1‖ = 1 := by
    have hsq : ‖k1‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]; simp [k1]
    nlinarith [norm_nonneg k1]
  have hko : inner ℂ k0 k1 = 0 := by
    rw [inner_eq_star_dotProduct, dotProduct, Fintype.sum_bool]; simp [k0, k1]
  have hkpI : ‖kpI‖ = 1 := by
    have hsq : ‖kpI‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
      simp only [kpI, ↓reduceIte, Bool.false_eq_true, one_mul, norm_mul,
        Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [norm_nonneg kpI]
  have hinner_sq : ‖inner ℂ ketPlus k0‖ ^ 2 = 1 / 2 := by
    have hval : inner ℂ ketPlus k0 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      rw [inner_eq_star_dotProduct, dotProduct, Fintype.sum_bool]; simp [ketPlus_apply, k0]
    rw [hval, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h0 : 0 < ‖inner ℂ ketPlus k0‖ := by nlinarith [norm_nonneg (inner ℂ ketPlus k0)]
  have h1 : ‖inner ℂ ketPlus k0‖ < 1 := by nlinarith [norm_nonneg (inner ℂ ketPlus k0)]
  have hm0 : QuantumChannel.ofUnitary sGate sGate_mem_unitaryGroup (Cslib.Quantum.pureState k0) =
      Cslib.Quantum.pureState k0 := by
    rw [QuantumChannel.ofUnitary_apply]
    ext a b
    cases a <;> cases b <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Cslib.Quantum.pureState_apply, k0]
  have hm1 : QuantumChannel.ofUnitary sGate sGate_mem_unitaryGroup (Cslib.Quantum.pureState k1) =
      Cslib.Quantum.pureState k1 := by
    rw [QuantumChannel.ofUnitary_apply]
    ext a b
    cases a <;> cases b <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Cslib.Quantum.pureState_apply, k1]
  have hmp :
      QuantumChannel.ofUnitary sGate sGate_mem_unitaryGroup (Cslib.Quantum.pureState ketPlus) =
        Cslib.Quantum.pureState kpI := by
    have hsq : (((Real.sqrt 2 : ℝ) : ℂ) ^ 2)⁻¹ = (2 : ℂ)⁻¹ := by
      have h : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
        exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      rw [h]
    rw [QuantumChannel.ofUnitary_apply, ← projPlus_eq_pureState]
    ext a b
    cases a <;> cases b <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, projPlus_apply,
        Cslib.Quantum.pureState_apply, kpI] <;>
      ring_nf <;>
      simp [hsq]
  exact unitarity_of_maps_onb_and_pure (QuantumChannel.ofUnitary sGate sGate_mem_unitaryGroup)
    hk0 hk1 hko hk0 hk1 hko norm_ketPlus hkpI h0 h1 hm0 hm1 hmp

end AppendixBWitnesses

end Papers.arxiv_2401_17006
