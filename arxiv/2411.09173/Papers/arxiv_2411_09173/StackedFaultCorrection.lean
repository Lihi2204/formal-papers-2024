module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Delfosse, Gilles Zémor, "Correction
   of circuit faults in a stacked quantum memory using rank-metric codes", arXiv:2411.09173
   (v1), https://arxiv.org/abs/2411.09173v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09173.QuantumGabidulin

/-!
# Stacked Clifford Circuit Output Code $Q'$ and Fault-Correction Protocol

This module formalizes the end-to-end Section 6 stacked Clifford circuit fault-correction protocol
(`main.tex`, lines 473–479) of Nicolas Delfosse and Gilles Zémor,
*"Correction of circuit faults in a stacked quantum memory using rank-metric codes"*
(`arXiv:2411.09173v1`):

1. **Circuit-level Clifford conjugation
   (`conjRowsCircuit`, `stackedCircuitUnitary_mul_pauli_mul_inv`)**:
   Iterates row-wise Clifford conjugation `conjRows` across an $s$-gate $n$-qubit Clifford circuit
   $C = (U_0, \dots, U_{s-1})$, proving that conjugation by the $n$-layer stacked circuit
   $\bar{C} = \mathrm{stackedCircuitUnitary}\,n\,U$ preserves `stackedRank` and maps
   `P.toPauliNUnitary` to `(conjRowsCircuit hU P).toPauliNUnitary` up to a global Pauli phase.
2. **Output stabilizer code $Q'$ and distance preservation (`qGabOutputStabilizerGroup`,
   `qGabOutputCodeSpace`, `qGabOutputIsStabilizerUpToPhase`, `qGabOutputMinRankDist`,
   `qGabOutputMinRankDist_eq`, `qGabOutput_minRankDist_ge`)**:
   Defines the output stabilizer group $S(Q') = \bar{C}\,S(Q)\,\bar{C}^{-1}$ and output code space
   $Q' = \bar{C}(Q)$ (`mem_qGabOutputCodeSpace_iff_forall_stabilizer`), proves that stacked
   Clifford conjugation preserves the exact minimum rank distance
   (`qGabOutputMinRankDist hα hfin r s U = qGabMinRankDist hα hfin r s`), and deduces
   $d_R(Q') \ge r + 1$ for $Q = \mathrm{QGab}(\alpha, r, r)$ ($n$ odd, $2r < n$).
3. **End-to-end fault detection and state recovery
   (`qGab_stacked_circuit_fault_detection_and_correction`)**:
   When an input state $\psi \in \mathrm{qGabCodeSpace}\,h\alpha\,h\mathrm{fin}\,r\,r$ is
   processed by a noisy $n$-layer stacked Clifford circuit with at most $t$ faulty 1- or 2-qubit
   gates satisfying $8t \le r$, the circuit produces an output stacked Pauli error `E_err` with
   `E_err.stackedRank ≤ 4 * t`, and for **every** candidate Pauli correction `E_hat` with
   `E_hat.stackedRank ≤ 4 * t` matching the $Q'$-syndrome of `E_err`, applying
   `(E_hat.toPauliNUnitary)⁻¹` to the faulty output state recovers the fault-free output state
   `Matrix.toEuclideanLin (stackedCircuitUnitary n U).1 ψ` up to a unit-modulus global Pauli
   phase `QuantumInformation.pauliPhase k_rec`.
4. **Concrete intended-domain witnesses (`exists_quantumGabidulinCode_nine_three`,
   `exists_quantumGabidulinCode_twentyOne_fault_correction_witness`)**:
   Exhibits both the $[[9, 3, d_R \ge 2]]$ code over $\mathbb{F}_8$ ($n = 3, r = 1$) and a
   full $n = 21, r = 8, t = 1$ ($8t \le r$, $2r < n$) single-gate fault-correction witness over
   $\mathbb{F}_{2^{21}}$ (`[[441, 105, d_R \ge 9]]`) with a non-identity single-cell circuit fault
   and exact output state recovery.

## Main declarations

- `Papers.arxiv_2411_09173.conjRowsCircuit`,
  `Papers.arxiv_2411_09173.stackedRank_conjRowsCircuit`,
  `Papers.arxiv_2411_09173.stackedCircuitUnitary_mul_pauli_mul_inv`
- `Papers.arxiv_2411_09173.qGabOutputStabilizerGroup`,
  `Papers.arxiv_2411_09173.qGabOutputCodeSpace`,
  `Papers.arxiv_2411_09173.mem_qGabOutputCodeSpace_iff_forall_stabilizer`,
  `Papers.arxiv_2411_09173.qGabOutputIsStabilizerUpToPhase`,
  `Papers.arxiv_2411_09173.qGabOutputMinRankDist`,
  `Papers.arxiv_2411_09173.qGabOutputMinRankDist_eq`,
  `Papers.arxiv_2411_09173.qGabOutput_minRankDist_ge`
- `Papers.arxiv_2411_09173.qGab_stacked_circuit_fault_detection_and_correction`
- `Papers.arxiv_2411_09173.exists_quantumGabidulinCode_nine_three`,
  `Papers.arxiv_2411_09173.exists_quantumGabidulinCode_twentyOne_fault_correction_witness`

## Source correspondence

- `main.tex` (`arXiv:2411.09173v1`):
  - Section 6 (`main.tex:473–479`): `qGabOutputStabilizerGroup`, `qGabOutputCodeSpace`,
    `qGabOutputMinRankDist`, `qGabOutputMinRankDist_eq`, `qGabOutput_minRankDist_ge`,
    `qGab_stacked_circuit_fault_detection_and_correction`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix MatrixGroups InnerProductSpace

namespace Papers.arxiv_2411_09173

section CircuitConjugation

private lemma phaseUnitary_comm' {N : ℕ} (k : ZMod 4)
    (U : Matrix.unitaryGroup (Fin N → Bool) ℂ) :
    QuantumInformation.pauliNUnitary k (fun _ ↦ false) (fun _ ↦ false) * U =
      U * QuantumInformation.pauliNUnitary k (fun _ ↦ false) (fun _ ↦ false) := by
  apply Subtype.ext
  ext a b
  simp only [Submonoid.coe_mul, QuantumInformation.coe_pauliNUnitary, Matrix.mul_apply,
    QuantumInformation.pauliNMat_def, QuantumInformation.pauliBitMat_false_false]
  have hdiag : ∀ c d : Fin N → Bool,
      (∏ i : Fin N, (1 : Matrix (Fin 2) (Fin 2) ℂ)
        (finTwoEquiv.symm (c i)) (finTwoEquiv.symm (d i))) =
      if c = d then 1 else 0 := by
    intro c d
    by_cases hcd : c = d
    · subst hcd; simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hcd
      simp only [hcd, ↓reduceIte]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      exact Matrix.one_apply_ne (finTwoEquiv.symm.injective.ne hi)
  simp_rw [hdiag]
  simp [mul_comm]

private lemma phaseUnitary_add {N : ℕ} (a b : ZMod 4) :
    QuantumInformation.pauliNUnitary (n := N) a (fun _ ↦ false) (fun _ ↦ false) *
      QuantumInformation.pauliNUnitary (n := N) b (fun _ ↦ false) (fun _ ↦ false) =
    QuantumInformation.pauliNUnitary (n := N) (a + b) (fun _ ↦ false) (fun _ ↦ false) := by
  simp [QuantumInformation.pauliNUnitary_mul]

private lemma toEuclideanLin_mul_apply' {N : ℕ}
    (A B : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (ψ : QuantumInformation.QubitSpace N) :
    Matrix.toEuclideanLin (A * B) ψ =
      Matrix.toEuclideanLin A (Matrix.toEuclideanLin B ψ) := by
  ext y
  change ((A * B) *ᵥ ψ.ofLp) y = (A *ᵥ (B *ᵥ ψ.ofLp)) y
  rw [Matrix.mulVec_mulVec]

private lemma toEuclideanLin_phaseUnitary {N : ℕ} (k : ZMod 4)
    (ψ : QuantumInformation.QubitSpace N) :
    Matrix.toEuclideanLin
        (QuantumInformation.pauliNUnitary (n := N) k (fun _ ↦ false) (fun _ ↦ false)).1 ψ =
      QuantumInformation.pauliPhase k • ψ := by
  ext y
  change ((QuantumInformation.pauliNMat (n := N) k (fun _ ↦ false) (fun _ ↦ false)) *ᵥ ψ.ofLp) y =
    QuantumInformation.pauliPhase k * ψ.ofLp y
  have hmat :
      QuantumInformation.pauliNMat (n := N) k (fun _ ↦ false) (fun _ ↦ false) =
        QuantumInformation.pauliPhase k • (1 : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) := by
    ext a b
    simp only [QuantumInformation.pauliNMat_def, QuantumInformation.pauliBitMat_false_false,
      Matrix.smul_apply, smul_eq_mul]
    by_cases hab : a = b
    · subst hab; simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
      rw [Matrix.one_apply_ne hab, mul_zero]
      have h0 : (1 : Matrix (Fin 2) (Fin 2) ℂ) (finTwoEquiv.symm (a i))
          (finTwoEquiv.symm (b i)) = 0 :=
        Matrix.one_apply_ne (finTwoEquiv.symm.injective.ne hi)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, mul_zero]
  rw [hmat, Matrix.smul_mulVec, Matrix.one_mulVec]
  rfl

private lemma commute_mul_phase_left_iff {N : ℕ} (k : ZMod 4)
    (A B : Matrix.unitaryGroup (Fin N → Bool) ℂ) :
    Commute (QuantumInformation.pauliNUnitary k (fun _ ↦ false) (fun _ ↦ false) * A) B ↔
      Commute A B := by
  constructor
  · intro h
    rw [Commute, SemiconjBy] at h ⊢
    have h1 : QuantumInformation.pauliNUnitary k (fun _ ↦ false) (fun _ ↦ false) * (A * B) =
        QuantumInformation.pauliNUnitary k (fun _ ↦ false) (fun _ ↦ false) * (B * A) := by
      calc QuantumInformation.pauliNUnitary k (fun _ ↦ false) (fun _ ↦ false) * (A * B) =
          (QuantumInformation.pauliNUnitary k (fun _ ↦ false) (fun _ ↦ false) * A) * B := by group
        _ = B * (QuantumInformation.pauliNUnitary k (fun _ ↦ false) (fun _ ↦ false) * A) := h
        _ = (B * QuantumInformation.pauliNUnitary k (fun _ ↦ false) (fun _ ↦ false)) * A := by group
        _ = (QuantumInformation.pauliNUnitary k (fun _ ↦ false) (fun _ ↦ false) * B) * A := by
            rw [← phaseUnitary_comm' k B]
        _ = QuantumInformation.pauliNUnitary k (fun _ ↦ false) (fun _ ↦ false) * (B * A) := by group
    exact mul_left_cancel h1
  · intro h
    rw [Commute, SemiconjBy] at h ⊢
    calc QuantumInformation.pauliNUnitary k (fun _ ↦ false) (fun _ ↦ false) * A * B =
        QuantumInformation.pauliNUnitary k (fun _ ↦ false) (fun _ ↦ false) * (A * B) := by group
      _ = QuantumInformation.pauliNUnitary k (fun _ ↦ false) (fun _ ↦ false) * (B * A) := by rw [h]
      _ = (QuantumInformation.pauliNUnitary k (fun _ ↦ false) (fun _ ↦ false) * B) * A := by group
      _ = (B * QuantumInformation.pauliNUnitary k (fun _ ↦ false) (fun _ ↦ false)) * A := by
          rw [phaseUnitary_comm' k B]
      _ = B * (QuantumInformation.pauliNUnitary k (fun _ ↦ false) (fun _ ↦ false) * A) := by group

/-- Iterated row-wise Clifford conjugation of an $\ell \times n$ stacked Pauli error `P` across an
$s$-gate Clifford circuit `U`. -/
noncomputable def conjRowsCircuit {ℓ n : ℕ} :
    ∀ {s : ℕ} {U : Fin s → Matrix.unitaryGroup (Fin n → Bool) ℂ},
      (∀ idx : Fin s, IsCliffordGate (U idx)) →
      StackedPauliError ℓ n → StackedPauliError ℓ n
  | 0, _, _, P => P
  | s + 1, U, hU, P =>
    conjRows (hU (Fin.last s))
      (conjRowsCircuit (U := fun r : Fin s ↦ U r.castSucc) (fun r ↦ hU r.castSucc) P)

/-- Iterated row-wise Clifford conjugation across a Clifford circuit preserves `stackedRank`. -/
theorem stackedRank_conjRowsCircuit {ℓ n s : ℕ}
    {U : Fin s → Matrix.unitaryGroup (Fin n → Bool) ℂ}
    (hU : ∀ idx : Fin s, IsCliffordGate (U idx)) (P : StackedPauliError ℓ n) :
    (conjRowsCircuit hU P).stackedRank = P.stackedRank := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [conjRowsCircuit, stackedRank_conjRows, ih]

/-- Conjugating a stacked Pauli error `P` by an $s$-gate stacked Clifford circuit
`stackedCircuitUnitary ℓ U` yields `(conjRowsCircuit hU P).toPauliNUnitary` up to a global Pauli
phase. -/
theorem stackedCircuitUnitary_mul_pauli_mul_inv {ℓ n s : ℕ}
    {U : Fin s → Matrix.unitaryGroup (Fin n → Bool) ℂ}
    (hU : ∀ idx : Fin s, IsCliffordGate (U idx)) (P : StackedPauliError ℓ n) :
    ∃ k : ZMod 4,
      stackedCircuitUnitary ℓ U * P.toPauliNUnitary * (stackedCircuitUnitary ℓ U)⁻¹ =
        QuantumInformation.pauliNUnitary k (fun _ ↦ false) (fun _ ↦ false) *
          (conjRowsCircuit hU P).toPauliNUnitary := by
  induction s with
  | zero =>
    refine ⟨0, ?_⟩
    rw [stackedCircuitUnitary_zero, conjRowsCircuit]
    simp [QuantumInformation.pauliNUnitary_zero_false_false]
  | succ s ih =>
    let U' : Fin s → Matrix.unitaryGroup (Fin n → Bool) ℂ := fun r ↦ U r.castSucc
    have hU' : ∀ r : Fin s, IsCliffordGate (U' r) := fun r ↦ hU r.castSucc
    obtain ⟨k₁, hk₁⟩ := ih hU'
    obtain ⟨k₂, hk₂⟩ :=
      stackedUnitary_mul_pauli_mul_inv (ℓ := ℓ) (hU (Fin.last s)) (conjRowsCircuit hU' P)
    refine ⟨k₁ + k₂, ?_⟩
    calc stackedCircuitUnitary ℓ U * P.toPauliNUnitary * (stackedCircuitUnitary ℓ U)⁻¹ =
        stackedUnitary ℓ (U (Fin.last s)) *
          (stackedCircuitUnitary ℓ U' * P.toPauliNUnitary * (stackedCircuitUnitary ℓ U')⁻¹) *
          (stackedUnitary ℓ (U (Fin.last s)))⁻¹ := by
          rw [stackedCircuitUnitary_succ, mul_inv_rev]; dsimp only [U']; group
      _ = stackedUnitary ℓ (U (Fin.last s)) *
          (QuantumInformation.pauliNUnitary k₁ (fun _ ↦ false) (fun _ ↦ false) *
            (conjRowsCircuit hU' P).toPauliNUnitary) *
          (stackedUnitary ℓ (U (Fin.last s)))⁻¹ := by rw [hk₁]
      _ = QuantumInformation.pauliNUnitary k₁ (fun _ ↦ false) (fun _ ↦ false) *
          (stackedUnitary ℓ (U (Fin.last s)) * (conjRowsCircuit hU' P).toPauliNUnitary *
            (stackedUnitary ℓ (U (Fin.last s)))⁻¹) := by
          rw [← mul_assoc, ← phaseUnitary_comm' k₁ (stackedUnitary ℓ (U (Fin.last s)))]; group
      _ = QuantumInformation.pauliNUnitary k₁ (fun _ ↦ false) (fun _ ↦ false) *
          (QuantumInformation.pauliNUnitary k₂ (fun _ ↦ false) (fun _ ↦ false) *
            (conjRows (hU (Fin.last s)) (conjRowsCircuit hU' P)).toPauliNUnitary) := by rw [hk₂]
      _ = QuantumInformation.pauliNUnitary (k₁ + k₂) (fun _ ↦ false) (fun _ ↦ false) *
          (conjRowsCircuit hU P).toPauliNUnitary := by
          rw [← mul_assoc, phaseUnitary_add]; rfl

/-- Inverse row-wise Clifford conjugation across a Clifford circuit `U`, satisfying
`stackedCircuitUnitary ℓ U⁻¹ * P * stackedCircuitUnitary ℓ U = i^k * conjRowsCircuitInv hU P`. -/
noncomputable def conjRowsCircuitInv {ℓ n : ℕ} :
    ∀ {s : ℕ} {U : Fin s → Matrix.unitaryGroup (Fin n → Bool) ℂ},
      (∀ idx : Fin s, IsCliffordGate (U idx)) →
      StackedPauliError ℓ n → StackedPauliError ℓ n
  | 0, _, _, P => P
  | s + 1, U, hU, P =>
    conjRowsCircuitInv (U := fun r : Fin s ↦ U r.castSucc) (fun r ↦ hU r.castSucc)
      (conjRows (isCliffordGate_inv (hU (Fin.last s))) P)

/-- Inverse circuit conjugation preserves `stackedRank`. -/
theorem stackedRank_conjRowsCircuitInv {ℓ n s : ℕ}
    {U : Fin s → Matrix.unitaryGroup (Fin n → Bool) ℂ}
    (hU : ∀ idx : Fin s, IsCliffordGate (U idx)) (P : StackedPauliError ℓ n) :
    (conjRowsCircuitInv hU P).stackedRank = P.stackedRank := by
  induction s generalizing P with
  | zero => rfl
  | succ s ih =>
    rw [conjRowsCircuitInv, ih, stackedRank_conjRows]

/-- Inverse conjugation identity:
`(stackedCircuitUnitary ℓ U)⁻¹ * P * stackedCircuitUnitary ℓ U = i^k * (conjRowsCircuitInv hU P)`.
-/
theorem stackedCircuitUnitary_inv_mul_pauli_mul {ℓ n s : ℕ}
    {U : Fin s → Matrix.unitaryGroup (Fin n → Bool) ℂ}
    (hU : ∀ idx : Fin s, IsCliffordGate (U idx)) (P : StackedPauliError ℓ n) :
    ∃ k : ZMod 4,
      (stackedCircuitUnitary ℓ U)⁻¹ * P.toPauliNUnitary * stackedCircuitUnitary ℓ U =
        QuantumInformation.pauliNUnitary k (fun _ ↦ false) (fun _ ↦ false) *
          (conjRowsCircuitInv hU P).toPauliNUnitary := by
  induction s generalizing P with
  | zero =>
    refine ⟨0, ?_⟩
    rw [stackedCircuitUnitary_zero, conjRowsCircuitInv]
    simp [QuantumInformation.pauliNUnitary_zero_false_false]
  | succ s ih =>
    let U' : Fin s → Matrix.unitaryGroup (Fin n → Bool) ℂ := fun r ↦ U r.castSucc
    have hU' : ∀ r : Fin s, IsCliffordGate (U' r) := fun r ↦ hU r.castSucc
    obtain ⟨k₁, hk₁⟩ :=
      stackedUnitary_mul_pauli_mul_inv (ℓ := ℓ) (isCliffordGate_inv (hU (Fin.last s))) P
    have hinv_step :
        (stackedUnitary ℓ (U (Fin.last s)))⁻¹ * P.toPauliNUnitary *
          stackedUnitary ℓ (U (Fin.last s)) =
        QuantumInformation.pauliNUnitary k₁ (fun _ ↦ false) (fun _ ↦ false) *
          (conjRows (isCliffordGate_inv (hU (Fin.last s))) P).toPauliNUnitary := by
      have h1 : stackedUnitary ℓ (U (Fin.last s))⁻¹ = (stackedUnitary ℓ (U (Fin.last s)))⁻¹ :=
        (stackedUnitary_inv ℓ (U (Fin.last s))).symm
      rw [h1, inv_inv] at hk₁
      exact hk₁
    obtain ⟨k₂, hk₂⟩ := ih hU' (conjRows (isCliffordGate_inv (hU (Fin.last s))) P)
    refine ⟨k₁ + k₂, ?_⟩
    calc (stackedCircuitUnitary ℓ U)⁻¹ * P.toPauliNUnitary * stackedCircuitUnitary ℓ U =
        (stackedCircuitUnitary ℓ U')⁻¹ *
          ((stackedUnitary ℓ (U (Fin.last s)))⁻¹ * P.toPauliNUnitary *
            stackedUnitary ℓ (U (Fin.last s))) *
          stackedCircuitUnitary ℓ U' := by
          rw [stackedCircuitUnitary_succ, mul_inv_rev]; dsimp only [U']; group
      _ = (stackedCircuitUnitary ℓ U')⁻¹ *
          (QuantumInformation.pauliNUnitary k₁ (fun _ ↦ false) (fun _ ↦ false) *
            (conjRows (isCliffordGate_inv (hU (Fin.last s))) P).toPauliNUnitary) *
          stackedCircuitUnitary ℓ U' := by rw [hinv_step]
      _ = QuantumInformation.pauliNUnitary k₁ (fun _ ↦ false) (fun _ ↦ false) *
          ((stackedCircuitUnitary ℓ U')⁻¹ *
            (conjRows (isCliffordGate_inv (hU (Fin.last s))) P).toPauliNUnitary *
            stackedCircuitUnitary ℓ U') := by
          rw [← mul_assoc, ← phaseUnitary_comm' k₁ (stackedCircuitUnitary ℓ U')⁻¹]; group
      _ = QuantumInformation.pauliNUnitary k₁ (fun _ ↦ false) (fun _ ↦ false) *
          (QuantumInformation.pauliNUnitary k₂ (fun _ ↦ false) (fun _ ↦ false) *
            (conjRowsCircuitInv hU P).toPauliNUnitary) := by rw [hk₂]; rfl
      _ = QuantumInformation.pauliNUnitary (k₁ + k₂) (fun _ ↦ false) (fun _ ↦ false) *
          (conjRowsCircuitInv hU P).toPauliNUnitary := by
          rw [← mul_assoc, phaseUnitary_add]

end CircuitConjugation

section OutputStabilizerCode

/-- The output stabilizer group $S(Q') = \bar{C}\,S(Q)\,\bar{C}^{-1}$ obtained by applying the
$n$-layer stacked circuit $\bar{C} = \mathrm{stackedCircuitUnitary}\,n\,U$ to
$Q = \mathrm{QGab}(\alpha, r, s)$ (`main.tex:474`). -/
noncomputable def qGabOutputStabilizerGroup {n s_gates : ℕ} {E : Type*} [Field E] [Finite E]
    [Algebra (ZMod 2) E] {α : E} (hα : Gabidulin.IsTraceOrthogonalNormalBasis (ZMod 2) α)
    (hfin : Module.finrank (ZMod 2) E = n) (r s : ℕ)
    (U : Fin s_gates → Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    Subgroup (Matrix.unitaryGroup (Fin (n * n) → Bool) ℂ) :=
  (qGabStabilizerGroup hα hfin r s).map (MulAut.conj (stackedCircuitUnitary n U)).toMonoidHom

/-- The output stabilizer code space $Q' = \bar{C}(Q) \le \mathrm{QubitSpace}(n^2)$ obtained by
applying $\bar{C} = \mathrm{stackedCircuitUnitary}\,n\,U$ to `qGabCodeSpace hα hfin r s`
(`main.tex:474`). -/
noncomputable def qGabOutputCodeSpace {n s_gates : ℕ} {E : Type*} [Field E] [Finite E]
    [Algebra (ZMod 2) E] {α : E} (hα : Gabidulin.IsTraceOrthogonalNormalBasis (ZMod 2) α)
    (hfin : Module.finrank (ZMod 2) E = n) (r s : ℕ)
    (U : Fin s_gates → Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    Submodule ℂ (QuantumInformation.QubitSpace (n * n)) :=
  (qGabCodeSpace hα hfin r s).map (Matrix.toEuclideanLin (stackedCircuitUnitary n U).1)

/-- A state $\phi \in \mathrm{QubitSpace}(n^2)$ lies in the output code space $Q'$ if and only if
every stabilizer $g' \in S(Q')$ fixes $\phi$. -/
theorem mem_qGabOutputCodeSpace_iff_forall_stabilizer {n s_gates : ℕ} {E : Type*} [Field E]
    [Finite E] [Algebra (ZMod 2) E] {α : E}
    (hα : Gabidulin.IsTraceOrthogonalNormalBasis (ZMod 2) α)
    (hfin : Module.finrank (ZMod 2) E = n) (r s : ℕ)
    (U : Fin s_gates → Matrix.unitaryGroup (Fin n → Bool) ℂ)
    {φ : QuantumInformation.QubitSpace (n * n)} :
    φ ∈ qGabOutputCodeSpace hα hfin r s U ↔
      ∀ g' ∈ qGabOutputStabilizerGroup hα hfin r s U, Matrix.toEuclideanLin g'.1 φ = φ := by
  let Cbar := stackedCircuitUnitary n U
  have hCinvC : Matrix.toEuclideanLin (Cbar⁻¹).1 (Matrix.toEuclideanLin Cbar.1 φ) = φ := by
    rw [← toEuclideanLin_mul_apply']
    have h1 : (Cbar⁻¹).1 * Cbar.1 = 1 := congrArg Subtype.val (inv_mul_cancel Cbar)
    rw [h1]; simp
  have hCCinv : Matrix.toEuclideanLin Cbar.1 (Matrix.toEuclideanLin (Cbar⁻¹).1 φ) = φ := by
    rw [← toEuclideanLin_mul_apply']
    have h1 : Cbar.1 * (Cbar⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel Cbar)
    rw [h1]; simp
  constructor
  · rintro ⟨ψ, hψ, rfl⟩ g' ⟨g, hg, rfl⟩
    have hfix : Matrix.toEuclideanLin g.1 ψ = ψ :=
      (QuantumInformation.mem_cssCodeSpace_iff_forall_stabilizer.mp hψ) g hg
    change Matrix.toEuclideanLin ((Cbar * g * Cbar⁻¹).1) (Matrix.toEuclideanLin Cbar.1 ψ) = _
    rw [← toEuclideanLin_mul_apply']
    have hmul : (Cbar * g * Cbar⁻¹).1 * Cbar.1 = Cbar.1 * g.1 := by
      have h1 : (Cbar * g * Cbar⁻¹) * Cbar = Cbar * g := by group
      exact congrArg Subtype.val h1
    rw [hmul, toEuclideanLin_mul_apply', hfix]
  · intro hall
    refine ⟨Matrix.toEuclideanLin (Cbar⁻¹).1 φ, ?_, hCCinv⟩
    rw [SetLike.mem_coe, qGabCodeSpace_def,
      QuantumInformation.mem_cssCodeSpace_iff_forall_stabilizer]
    intro g hg
    have hfix := hall (Cbar * g * Cbar⁻¹) ⟨g, hg, rfl⟩
    have h1 : Matrix.toEuclideanLin (Cbar⁻¹).1 (Matrix.toEuclideanLin (Cbar * g * Cbar⁻¹).1 φ) =
        Matrix.toEuclideanLin (Cbar⁻¹).1 φ := congrArg (Matrix.toEuclideanLin (Cbar⁻¹).1) hfix
    rw [← toEuclideanLin_mul_apply'] at h1
    have hmul : (Cbar⁻¹).1 * (Cbar * g * Cbar⁻¹).1 = g.1 * (Cbar⁻¹).1 := by
      have h2 : Cbar⁻¹ * (Cbar * g * Cbar⁻¹) = g * Cbar⁻¹ := by group
      exact congrArg Subtype.val h2
    rw [hmul, toEuclideanLin_mul_apply'] at h1
    exact h1

/-- Predicate asserting that an $n \times n$ stacked Pauli error $P$ belongs to the output
stabilizer group $S(Q')$ up to a global Pauli phase. -/
def qGabOutputIsStabilizerUpToPhase {n s_gates : ℕ} {E : Type*} [Field E] [Finite E]
    [Algebra (ZMod 2) E] {α : E} (hα : Gabidulin.IsTraceOrthogonalNormalBasis (ZMod 2) α)
    (hfin : Module.finrank (ZMod 2) E = n) (r s : ℕ)
    (U : Fin s_gates → Matrix.unitaryGroup (Fin n → Bool) ℂ) (P : StackedPauliError n n) : Prop :=
  ∃ k : ZMod 4,
    QuantumInformation.pauliNUnitary k (fun _ ↦ false) (fun _ ↦ false) * P.toPauliNUnitary ∈
      qGabOutputStabilizerGroup hα hfin r s U

/-- The minimum rank distance of the output stabilizer code $Q'$: the minimum `stackedRank` of an
$n \times n$ stacked Pauli error that commutes with every stabilizer in $S(Q')$ and is not in
$S(Q')$ up to global phase (`main.tex:474–475`). -/
noncomputable def qGabOutputMinRankDist {n s_gates : ℕ} {E : Type*} [Field E] [Finite E]
    [Algebra (ZMod 2) E] {α : E} (hα : Gabidulin.IsTraceOrthogonalNormalBasis (ZMod 2) α)
    (hfin : Module.finrank (ZMod 2) E = n) (r s : ℕ)
    (U : Fin s_gates → Matrix.unitaryGroup (Fin n → Bool) ℂ) : ℕ :=
  sInf {d : ℕ | ∃ P : StackedPauliError n n,
    P.stackedRank = d ∧
    (∀ g' ∈ qGabOutputStabilizerGroup hα hfin r s U, Commute P.toPauliNUnitary g') ∧
    ¬ qGabOutputIsStabilizerUpToPhase hα hfin r s U P}

/-- **Rank-distance preservation under stacked Clifford circuits (`main.tex:474–475`)**:
Applying an $n$-layer stacked Clifford circuit $\bar{C} = \mathrm{stackedCircuitUnitary}\,n\,U$
maps $Q = \mathrm{QGab}(\alpha, r, s)$ to the output stabilizer code $Q'$ with the **exact same**
minimum rank distance (`qGabOutputMinRankDist hα hfin r s U = qGabMinRankDist hα hfin r s`). -/
theorem qGabOutputMinRankDist_eq {n s_gates : ℕ} {E : Type*} [Field E] [Finite E]
    [Algebra (ZMod 2) E] {α : E} (hα : Gabidulin.IsTraceOrthogonalNormalBasis (ZMod 2) α)
    (hfin : Module.finrank (ZMod 2) E = n) (hodd : Odd n) {r s : ℕ} (hrs : r + s ≤ n)
    {U : Fin s_gates → Matrix.unitaryGroup (Fin n → Bool) ℂ}
    (hU : ∀ idx : Fin s_gates, IsCliffordGate (U idx)) :
    qGabOutputMinRankDist hα hfin r s U = qGabMinRankDist hα hfin r s := by
  let Cbar := stackedCircuitUnitary n U
  rw [qGabOutputMinRankDist, qGabMinRankDist_def]
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨P, rfl, hcomm, hnot⟩
    obtain ⟨k₀, hk₀⟩ := stackedCircuitUnitary_inv_mul_pauli_mul (ℓ := n) hU P
    refine ⟨conjRowsCircuitInv hU P, stackedRank_conjRowsCircuitInv hU P, ?_, ?_⟩
    · intro g hg
      have hcomm' : Commute P.toPauliNUnitary (Cbar * g * Cbar⁻¹) := hcomm _ ⟨g, hg, rfl⟩
      have hconj : Commute (Cbar⁻¹ * P.toPauliNUnitary * Cbar) g := by
        rw [Commute, SemiconjBy] at hcomm' ⊢
        calc Cbar⁻¹ * P.toPauliNUnitary * Cbar * g =
            Cbar⁻¹ * (P.toPauliNUnitary * (Cbar * g * Cbar⁻¹)) * Cbar := by group
          _ = Cbar⁻¹ * ((Cbar * g * Cbar⁻¹) * P.toPauliNUnitary) * Cbar := by rw [hcomm']
          _ = g * (Cbar⁻¹ * P.toPauliNUnitary * Cbar) := by group
      rw [hk₀, commute_mul_phase_left_iff] at hconj
      exact hconj
    · intro hstab
      rw [qGabIsStabilizerUpToPhase_iff hα hfin hodd hrs] at hstab
      obtain ⟨k₁, hk₁⟩ := hstab
      apply hnot
      refine ⟨k₁ - k₀, ?_⟩
      refine ⟨QuantumInformation.pauliNUnitary k₁ (fun _ ↦ false) (fun _ ↦ false) *
          (conjRowsCircuitInv hU P).toPauliNUnitary, hk₁, ?_⟩
      change Cbar * (QuantumInformation.pauliNUnitary k₁ (fun _ ↦ false) (fun _ ↦ false) *
          (conjRowsCircuitInv hU P).toPauliNUnitary) * Cbar⁻¹ = _
      have hP_eq : P.toPauliNUnitary =
          QuantumInformation.pauliNUnitary k₀ (fun _ ↦ false) (fun _ ↦ false) *
            (Cbar * (conjRowsCircuitInv hU P).toPauliNUnitary * Cbar⁻¹) := by
        calc P.toPauliNUnitary = Cbar * (Cbar⁻¹ * P.toPauliNUnitary * Cbar) * Cbar⁻¹ := by group
          _ = Cbar * (QuantumInformation.pauliNUnitary k₀ (fun _ ↦ false) (fun _ ↦ false) *
                (conjRowsCircuitInv hU P).toPauliNUnitary) * Cbar⁻¹ := by rw [hk₀]
          _ = QuantumInformation.pauliNUnitary k₀ (fun _ ↦ false) (fun _ ↦ false) *
                (Cbar * (conjRowsCircuitInv hU P).toPauliNUnitary * Cbar⁻¹) := by
              rw [← mul_assoc, ← phaseUnitary_comm' k₀ Cbar]; group
      rw [hP_eq, ← mul_assoc (QuantumInformation.pauliNUnitary (k₁ - k₀) _ _), phaseUnitary_add,
        sub_add_cancel, ← mul_assoc Cbar, ← phaseUnitary_comm' k₁ Cbar]
      group
  · rintro ⟨P, rfl, hcomm, hnot⟩
    obtain ⟨k₀, hk₀⟩ := stackedCircuitUnitary_mul_pauli_mul_inv (ℓ := n) hU P
    refine ⟨conjRowsCircuit hU P, stackedRank_conjRowsCircuit hU P, ?_, ?_⟩
    · rintro g' ⟨g, hg, rfl⟩
      have hcommg : Commute P.toPauliNUnitary g := hcomm g hg
      have hconj : Commute (Cbar * P.toPauliNUnitary * Cbar⁻¹) (Cbar * g * Cbar⁻¹) := by
        rw [Commute, SemiconjBy] at hcommg ⊢
        calc Cbar * P.toPauliNUnitary * Cbar⁻¹ * (Cbar * g * Cbar⁻¹) =
            Cbar * (P.toPauliNUnitary * g) * Cbar⁻¹ := by group
          _ = Cbar * (g * P.toPauliNUnitary) * Cbar⁻¹ := by rw [hcommg]
          _ = Cbar * g * Cbar⁻¹ * (Cbar * P.toPauliNUnitary * Cbar⁻¹) := by group
      rw [hk₀, commute_mul_phase_left_iff] at hconj
      exact hconj
    · rintro ⟨k₁, g, hg, hg_eq⟩
      apply hnot
      rw [qGabIsStabilizerUpToPhase_iff hα hfin hodd hrs]
      refine ⟨k₁ - k₀, ?_⟩
      have htarget : QuantumInformation.pauliNUnitary (k₁ - k₀) (fun _ ↦ false) (fun _ ↦ false) *
          P.toPauliNUnitary = g := by
        have hconj_eq : Cbar * g * Cbar⁻¹ =
            QuantumInformation.pauliNUnitary k₁ (fun _ ↦ false) (fun _ ↦ false) *
              (conjRowsCircuit hU P).toPauliNUnitary := hg_eq
        have h1 : Cbar *
            (QuantumInformation.pauliNUnitary (k₁ - k₀) (fun _ ↦ false) (fun _ ↦ false) *
              P.toPauliNUnitary) * Cbar⁻¹ = Cbar * g * Cbar⁻¹ := by
          calc Cbar * (QuantumInformation.pauliNUnitary (k₁ - k₀) (fun _ ↦ false) (fun _ ↦ false) *
                  P.toPauliNUnitary) * Cbar⁻¹ =
              QuantumInformation.pauliNUnitary (k₁ - k₀) (fun _ ↦ false) (fun _ ↦ false) *
                (Cbar * P.toPauliNUnitary * Cbar⁻¹) := by
                rw [← mul_assoc Cbar, ← phaseUnitary_comm' (k₁ - k₀) Cbar]; group
            _ = QuantumInformation.pauliNUnitary (k₁ - k₀) (fun _ ↦ false) (fun _ ↦ false) *
                (QuantumInformation.pauliNUnitary k₀ (fun _ ↦ false) (fun _ ↦ false) *
                  (conjRowsCircuit hU P).toPauliNUnitary) := by rw [hk₀]
            _ = QuantumInformation.pauliNUnitary k₁ (fun _ ↦ false) (fun _ ↦ false) *
                (conjRowsCircuit hU P).toPauliNUnitary := by
                rw [← mul_assoc, phaseUnitary_add, sub_add_cancel]
            _ = Cbar * g * Cbar⁻¹ := hconj_eq.symm
        exact mul_left_cancel (mul_right_cancel h1)
      rwa [htarget]

/-- For odd $n$ and $2r < n$, the output stabilizer code $Q'$ of an $n$-layer stacked Clifford
circuit on $\mathrm{QGab}(\alpha, r, r)$ has minimum rank distance at least $r + 1$
(`main.tex:474–475`). -/
theorem qGabOutput_minRankDist_ge {n r s_gates : ℕ} {E : Type*} [Field E] [Finite E]
    [Algebra (ZMod 2) E] {α : E} (hα : Gabidulin.IsTraceOrthogonalNormalBasis (ZMod 2) α)
    (hfin : Module.finrank (ZMod 2) E = n) (hodd : Odd n) (hr : 2 * r < n)
    {U : Fin s_gates → Matrix.unitaryGroup (Fin n → Bool) ℂ}
    (hU : ∀ idx : Fin s_gates, IsCliffordGate (U idx)) :
    r + 1 ≤ qGabOutputMinRankDist hα hfin r r U := by
  rw [qGabOutputMinRankDist_eq hα hfin hodd (by omega) hU]
  exact qGab_minRankDist_ge hα hfin hodd hr

end OutputStabilizerCode

section EndToEndFaultCorrection

private lemma commute_mul_iff_of_pauli_symplectic {N : ℕ}
    {P₁ P₂ g : Matrix.unitaryGroup (Fin N → Bool) ℂ}
    (hP₁ : P₁ ∈ QuantumInformation.pauliQubitGroup N)
    (hP₂ : P₂ ∈ QuantumInformation.pauliQubitGroup N)
    (hg : g ∈ QuantumInformation.pauliQubitGroup N) :
    Commute (P₁ * P₂) g ↔ (Commute P₁ g ↔ Commute P₂ g) := by
  obtain ⟨k₁, x₁, z₁, rfl⟩ := QuantumInformation.mem_pauliQubitGroup_iff.mp hP₁
  obtain ⟨k₂, x₂, z₂, rfl⟩ := QuantumInformation.mem_pauliQubitGroup_iff.mp hP₂
  obtain ⟨kg, xg, zg, rfl⟩ := QuantumInformation.mem_pauliQubitGroup_iff.mp hg
  have hcomm_iff : ∀ (k a b k' a' b'),
      Commute (QuantumInformation.pauliNUnitary (n := N) k a b)
        (QuantumInformation.pauliNUnitary (n := N) k' a' b') ↔
      (∑ i : Fin N, QuantumInformation.pauliMulPhase (a i) (b i) (a' i) (b' i)) =
        ∑ i : Fin N, QuantumInformation.pauliMulPhase (a' i) (b' i) (a i) (b i) := by
    intro k a b k' a' b'
    rw [Commute, SemiconjBy, QuantumInformation.pauliNUnitary_mul,
      QuantumInformation.pauliNUnitary_mul]
    have hx : (fun i ↦ xor (a i) (a' i)) = fun i ↦ xor (a' i) (a i) := by
      funext i; exact Bool.xor_comm _ _
    have hz : (fun i ↦ xor (b i) (b' i)) = fun i ↦ xor (b' i) (b i) := by
      funext i; exact Bool.xor_comm _ _
    rw [hx, hz]
    constructor
    · intro h
      have h1 := congrArg Prod.fst (@QuantumInformation.pauliNUnitary_injective N
        (k + k' + ∑ i, QuantumInformation.pauliMulPhase (a i) (b i) (a' i) (b' i),
          fun i ↦ a' i ^^ a i, fun i ↦ b' i ^^ b i)
        (k' + k + ∑ i, QuantumInformation.pauliMulPhase (a' i) (b' i) (a i) (b i),
          fun i ↦ a' i ^^ a i, fun i ↦ b' i ^^ b i) h)
      have h2 : k + k' + ∑ i, QuantumInformation.pauliMulPhase (a i) (b i) (a' i) (b' i) =
          k + k' + ∑ i, QuantumInformation.pauliMulPhase (a' i) (b' i) (a i) (b i) := by
        simpa [add_comm k' k] using h1
      exact add_left_cancel h2
    · intro h
      congr 1
      rw [add_comm k k', h]
  have hbit : ∀ a₁ b₁ a₂ b₂ ag bg : Bool,
      QuantumInformation.pauliMulPhase (xor a₁ a₂) (xor b₁ b₂) ag bg -
        QuantumInformation.pauliMulPhase ag bg (xor a₁ a₂) (xor b₁ b₂) =
      (QuantumInformation.pauliMulPhase a₁ b₁ ag bg -
        QuantumInformation.pauliMulPhase ag bg a₁ b₁) +
      (QuantumInformation.pauliMulPhase a₂ b₂ ag bg -
        QuantumInformation.pauliMulPhase ag bg a₂ b₂) := by
    decide
  have hbit_two : ∀ a b ag bg : Bool,
      QuantumInformation.pauliMulPhase a b ag bg -
        QuantumInformation.pauliMulPhase ag bg a b = 0 ∨
      QuantumInformation.pauliMulPhase a b ag bg -
        QuantumInformation.pauliMulPhase ag bg a b = 2 := by
    decide
  have hsum_two : ∀ (a b : Fin N → Bool),
      (∑ i : Fin N, (QuantumInformation.pauliMulPhase (a i) (b i) (xg i) (zg i) -
        QuantumInformation.pauliMulPhase (xg i) (zg i) (a i) (b i))) = 0 ∨
      (∑ i : Fin N, (QuantumInformation.pauliMulPhase (a i) (b i) (xg i) (zg i) -
        QuantumInformation.pauliMulPhase (xg i) (zg i) (a i) (b i))) = 2 := by
    intro a b
    have hgen : ∀ s : Finset (Fin N),
        (∑ i ∈ s, (QuantumInformation.pauliMulPhase (a i) (b i) (xg i) (zg i) -
          QuantumInformation.pauliMulPhase (xg i) (zg i) (a i) (b i))) = 0 ∨
        (∑ i ∈ s, (QuantumInformation.pauliMulPhase (a i) (b i) (xg i) (zg i) -
          QuantumInformation.pauliMulPhase (xg i) (zg i) (a i) (b i))) = 2 := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact Or.inl rfl
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi]
        rcases hbit_two (a i) (b i) (xg i) (zg i) with h1 | h1 <;> rcases ih with h2 | h2
        · exact Or.inl (by rw [h1, h2]; rfl)
        · exact Or.inr (by rw [h1, h2]; rfl)
        · exact Or.inr (by rw [h1, h2]; rfl)
        · exact Or.inl (by rw [h1, h2]; decide)
    exact hgen Finset.univ
  rw [QuantumInformation.pauliNUnitary_mul, hcomm_iff, hcomm_iff, hcomm_iff]
  rw [← sub_eq_zero (a := ∑ i : Fin N, QuantumInformation.pauliMulPhase (x₁ i ^^ x₂ i) _ _ _),
    ← sub_eq_zero (a := ∑ i : Fin N, QuantumInformation.pauliMulPhase (x₁ i) _ _ _),
    ← sub_eq_zero (a := ∑ i : Fin N, QuantumInformation.pauliMulPhase (x₂ i) _ _ _),
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  simp_rw [hbit]
  rw [Finset.sum_add_distrib]
  rcases hsum_two x₁ z₁ with h1 | h1 <;> rcases hsum_two x₂ z₂ with h2 | h2 <;>
    rw [h1, h2] <;> decide

private lemma qGabOutputStabilizerGroup_le_pauliQubitGroup {n s_gates : ℕ} {E : Type*} [Field E]
    [Finite E] [Algebra (ZMod 2) E] {α : E}
    (hα : Gabidulin.IsTraceOrthogonalNormalBasis (ZMod 2) α)
    (hfin : Module.finrank (ZMod 2) E = n) (r s : ℕ)
    {U : Fin s_gates → Matrix.unitaryGroup (Fin n → Bool) ℂ}
    (hU : ∀ idx : Fin s_gates, IsCliffordGate (U idx)) :
    qGabOutputStabilizerGroup hα hfin r s U ≤ QuantumInformation.pauliQubitGroup (n * n) := by
  rintro g' ⟨g, hg, rfl⟩
  have hgP : g ∈ QuantumInformation.pauliQubitGroup (n * n) :=
    QuantumInformation.cssStabilizerGroup_le_pauliQubitGroup _ _ hg
  obtain ⟨k, x, z, hgeq⟩ := QuantumInformation.mem_pauliQubitGroup_iff.mp hgP
  let P : StackedPauliError n n :=
    ⟨Matrix.of fun i j ↦ boolToZModTwo (x (finProdFinEquiv (i, j))),
     Matrix.of fun i j ↦ boolToZModTwo (z (finProdFinEquiv (i, j)))⟩
  have hP_eq : g = QuantumInformation.pauliNUnitary k (fun _ ↦ false) (fun _ ↦ false) *
      P.toPauliNUnitary := by
    rw [hgeq, StackedPauliError.toPauliNUnitary_def, QuantumInformation.pauliNUnitary_mul]
    simp only [QuantumInformation.pauliMulPhase_false_false_left, Finset.sum_const_zero,
      add_zero, Bool.false_xor]
    congr 1 <;> funext idx
    · simp only [StackedPauliError.flatX_def, P, Matrix.of_apply, zmodTwoToBool_boolToZModTwo]
      exact (congrArg x (finProdFinEquiv.apply_symm_apply idx)).symm
    · simp only [StackedPauliError.flatZ_def, P, Matrix.of_apply, zmodTwoToBool_boolToZModTwo]
      exact (congrArg z (finProdFinEquiv.apply_symm_apply idx)).symm
  obtain ⟨k', hk'⟩ := stackedCircuitUnitary_mul_pauli_mul_inv (ℓ := n) hU P
  change stackedCircuitUnitary n U * g * (stackedCircuitUnitary n U)⁻¹ ∈ _
  rw [hP_eq, ← mul_assoc (stackedCircuitUnitary n U),
    ← phaseUnitary_comm' k (stackedCircuitUnitary n U), mul_assoc, mul_assoc,
    ← mul_assoc (stackedCircuitUnitary n U), hk', ← mul_assoc, phaseUnitary_add]
  exact (QuantumInformation.pauliQubitGroup (n * n)).mul_mem
    (QuantumInformation.pauliNUnitary_mem_pauliQubitGroup _ _ _)
    (conjRowsCircuit hU P).toPauliNUnitary_mem_pauliQubitGroup

/-- **End-to-end stacked Clifford circuit fault detection and state recovery
(`main.tex`, Section 6, lines 473–479)**:
Let $Q = \mathrm{QGab}(\alpha, r, r)$ over an odd-degree binary extension $E / \mathbb{F}_2$
($[E : \mathbb{F}_2] = n$, $2r < n$), and let $C = (U_0, \dots, U_{s-1})$ be an $n$-qubit Clifford
circuit executed on the $n \times n$ stacked memory, producing the output stabilizer code $Q'$.
Whenever at most $t$ single- or two-qubit gates suffer faults with $8t \le r$:
1. The output stabilizer code $Q'$ preserves the exact minimum rank distance $d_R(Q') = r + 1$.
2. There exist a global phase $i^{k_{\mathrm{err}}}$ and an output stacked Pauli error
   $E_{\mathrm{err}}$ of `stackedRank ≤ 4 * t` factoring the faulty circuit as
   `faultyStackedCircuitUnitary n U P = i^{k_err} * E_err * stackedCircuitUnitary n U`, such that
   for **every** input codeword $\psi \in Q$ (`qGabCodeSpace hα hfin r r`) and **every** candidate
   Pauli correction $\hat{E}$ of `stackedRank ≤ 4 * t` matching the **$Q'$-syndrome** of
   $E_{\mathrm{err}}$
   (`∀ g' ∈ qGabOutputStabilizerGroup hα hfin r r U, Commute E_hat g' ↔ Commute E_err g'`),
   applying $(\hat{E}.\mathrm{toPauliNUnitary})^{-1}$ to the noisy output state recovers the
   fault-free output state $\bar{C}\psi$ up to a unit-modulus global Pauli phase
   `QuantumInformation.pauliPhase k_rec`. -/
theorem qGab_stacked_circuit_fault_detection_and_correction
    {n r s t : ℕ} {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    {α : E} (hα : Gabidulin.IsTraceOrthogonalNormalBasis (ZMod 2) α)
    (hfin : Module.finrank (ZMod 2) E = n) (hodd : Odd n) (hr : 2 * r < n) (ht : 8 * t ≤ r)
    (U : Fin s → Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (P : Fin s → StackedPauliError n n)
    (hU : ∀ idx : Fin s, IsCliffordGate (U idx))
    (hsupp : ∀ idx : Fin s, P idx ≠ 0 →
      ∃ S : Finset (Fin n), S.card ≤ 2 ∧ IsSupportedOnCells S (P idx))
    (hcount : ({idx : Fin s | P idx ≠ 0} : Set (Fin s)).ncard ≤ t) :
    qGabOutputMinRankDist hα hfin r r U = r + 1 ∧
    ∃ (k_err : ZMod 4) (E_err : StackedPauliError n n),
      E_err.stackedRank ≤ 4 * t ∧
      faultyStackedCircuitUnitary n U P =
        QuantumInformation.pauliNUnitary k_err (fun _ ↦ false) (fun _ ↦ false) *
          E_err.toPauliNUnitary * stackedCircuitUnitary n U ∧
      ∀ ψ ∈ qGabCodeSpace hα hfin r r,
        ∀ E_hat : StackedPauliError n n,
          E_hat.stackedRank ≤ 4 * t →
          (∀ g' ∈ qGabOutputStabilizerGroup hα hfin r r U,
            Commute E_hat.toPauliNUnitary g' ↔ Commute E_err.toPauliNUnitary g') →
          ∃ k_rec : ZMod 4,
            Matrix.toEuclideanLin (E_hat.toPauliNUnitary)⁻¹.1
              (Matrix.toEuclideanLin (faultyStackedCircuitUnitary n U P).1 ψ) =
              QuantumInformation.pauliPhase k_rec •
                Matrix.toEuclideanLin (stackedCircuitUnitary n U).1 ψ := by
  have hd_out : qGabOutputMinRankDist hα hfin r r U = r + 1 := by
    rw [qGabOutputMinRankDist_eq hα hfin hodd (by omega) hU, qGabMinRankDist_eq hα hfin hodd hr]
  obtain ⟨k_err, E_err, hcirc, hrank_err⟩ := stacked_faults_rank_le_four_mul U P hU hsupp hcount
  refine ⟨hd_out, k_err, E_err, hrank_err, hcirc, ?_⟩
  intro ψ hψ E_hat hrank_hat hsynd
  have hdiff_comm : ∀ g' ∈ qGabOutputStabilizerGroup hα hfin r r U,
      Commute (E_hat + E_err).toPauliNUnitary g' := by
    intro g' hg'
    obtain ⟨km, hkm⟩ := StackedPauliError.toPauliNUnitary_mul E_hat E_err
    have hmul_comm : Commute (E_hat.toPauliNUnitary * E_err.toPauliNUnitary) g' :=
      (commute_mul_iff_of_pauli_symplectic E_hat.toPauliNUnitary_mem_pauliQubitGroup
        E_err.toPauliNUnitary_mem_pauliQubitGroup
        (qGabOutputStabilizerGroup_le_pauliQubitGroup hα hfin r r hU hg')).mpr (hsynd g' hg')
    rw [hkm, commute_mul_phase_left_iff] at hmul_comm
    exact hmul_comm
  have hdiff_rank : (E_hat + E_err).stackedRank ≤ 8 * t := by
    calc (E_hat + E_err).stackedRank ≤ E_hat.stackedRank + E_err.stackedRank :=
          StackedPauliError.stackedRank_add_le _ _
      _ ≤ 4 * t + 4 * t := Nat.add_le_add hrank_hat hrank_err
      _ = 8 * t := by ring
  have hdiff_stab : qGabOutputIsStabilizerUpToPhase hα hfin r r U (E_hat + E_err) := by
    by_contra hnot
    have hle : qGabOutputMinRankDist hα hfin r r U ≤ (E_hat + E_err).stackedRank :=
      Nat.sInf_le ⟨E_hat + E_err, rfl, hdiff_comm, hnot⟩
    omega
  obtain ⟨k_stab, hstab_mem⟩ := hdiff_stab
  have hEhat_inv : ∃ k_inv : ZMod 4,
      (E_hat.toPauliNUnitary)⁻¹ =
        QuantumInformation.pauliNUnitary k_inv (fun _ ↦ false) (fun _ ↦ false) *
          E_hat.toPauliNUnitary := by
    obtain ⟨ksq, hsq⟩ := StackedPauliError.toPauliNUnitary_mul E_hat E_hat
    have hadd0 : E_hat + E_hat = 0 := by
      ext i j
      · exact CharTwo.add_self_eq_zero (E_hat.x i j)
      · exact CharTwo.add_self_eq_zero (E_hat.z i j)
    rw [hadd0, StackedPauliError.toPauliNUnitary_zero, mul_one] at hsq
    refine ⟨-ksq, ?_⟩
    apply inv_eq_of_mul_eq_one_left
    calc QuantumInformation.pauliNUnitary (-ksq) (fun _ ↦ false) (fun _ ↦ false) *
          E_hat.toPauliNUnitary * E_hat.toPauliNUnitary =
        QuantumInformation.pauliNUnitary (-ksq) (fun _ ↦ false) (fun _ ↦ false) *
          (E_hat.toPauliNUnitary * E_hat.toPauliNUnitary) := by group
      _ = QuantumInformation.pauliNUnitary (-ksq) (fun _ ↦ false) (fun _ ↦ false) *
          QuantumInformation.pauliNUnitary ksq (fun _ ↦ false) (fun _ ↦ false) := by rw [hsq]
      _ = 1 := by
          rw [phaseUnitary_add, neg_add_cancel, QuantumInformation.pauliNUnitary_zero_false_false]
  obtain ⟨k_inv, hinv_eq⟩ := hEhat_inv
  obtain ⟨k_mul, hmul_eq⟩ := StackedPauliError.toPauliNUnitary_mul E_hat E_err
  let g_stab : Matrix.unitaryGroup (Fin (n * n) → Bool) ℂ :=
    QuantumInformation.pauliNUnitary k_stab (fun _ ↦ false) (fun _ ↦ false) *
      (E_hat + E_err).toPauliNUnitary
  have hg_fix :
      Matrix.toEuclideanLin g_stab.1 (Matrix.toEuclideanLin (stackedCircuitUnitary n U).1 ψ) =
      Matrix.toEuclideanLin (stackedCircuitUnitary n U).1 ψ :=
    (mem_qGabOutputCodeSpace_iff_forall_stabilizer hα hfin r r U).mp
      ⟨ψ, hψ, rfl⟩ g_stab hstab_mem
  refine ⟨k_inv + k_err + k_mul - k_stab, ?_⟩
  rw [hcirc, ← toEuclideanLin_mul_apply']
  have hprod_eq :
      (E_hat.toPauliNUnitary)⁻¹ *
          (QuantumInformation.pauliNUnitary k_err (fun _ ↦ false) (fun _ ↦ false) *
            E_err.toPauliNUnitary * stackedCircuitUnitary n U) =
        QuantumInformation.pauliNUnitary (k_inv + k_err + k_mul - k_stab)
            (fun _ ↦ false) (fun _ ↦ false) *
          g_stab * stackedCircuitUnitary n U := by
    rw [hinv_eq]
    calc QuantumInformation.pauliNUnitary k_inv (fun _ ↦ false) (fun _ ↦ false) *
            E_hat.toPauliNUnitary *
          (QuantumInformation.pauliNUnitary k_err (fun _ ↦ false) (fun _ ↦ false) *
            E_err.toPauliNUnitary * stackedCircuitUnitary n U) =
        QuantumInformation.pauliNUnitary k_inv (fun _ ↦ false) (fun _ ↦ false) *
          (QuantumInformation.pauliNUnitary k_err (fun _ ↦ false) (fun _ ↦ false) *
            (E_hat.toPauliNUnitary * E_err.toPauliNUnitary)) *
          stackedCircuitUnitary n U := by
          have hcomm := phaseUnitary_comm' k_err E_hat.toPauliNUnitary
          have hstep :
              E_hat.toPauliNUnitary *
                QuantumInformation.pauliNUnitary k_err (fun _ ↦ false) (fun _ ↦ false) =
              QuantumInformation.pauliNUnitary k_err (fun _ ↦ false) (fun _ ↦ false) *
                E_hat.toPauliNUnitary := hcomm.symm
          calc QuantumInformation.pauliNUnitary k_inv (fun _ ↦ false) (fun _ ↦ false) *
                  E_hat.toPauliNUnitary *
                (QuantumInformation.pauliNUnitary k_err (fun _ ↦ false) (fun _ ↦ false) *
                  E_err.toPauliNUnitary * stackedCircuitUnitary n U) =
              QuantumInformation.pauliNUnitary k_inv (fun _ ↦ false) (fun _ ↦ false) *
                (E_hat.toPauliNUnitary *
                  QuantumInformation.pauliNUnitary k_err (fun _ ↦ false) (fun _ ↦ false)) *
                E_err.toPauliNUnitary * stackedCircuitUnitary n U := by group
            _ = QuantumInformation.pauliNUnitary k_inv (fun _ ↦ false) (fun _ ↦ false) *
                (QuantumInformation.pauliNUnitary k_err (fun _ ↦ false) (fun _ ↦ false) *
                  E_hat.toPauliNUnitary) *
                E_err.toPauliNUnitary * stackedCircuitUnitary n U := by rw [hstep]
            _ = QuantumInformation.pauliNUnitary k_inv (fun _ ↦ false) (fun _ ↦ false) *
                (QuantumInformation.pauliNUnitary k_err (fun _ ↦ false) (fun _ ↦ false) *
                  (E_hat.toPauliNUnitary * E_err.toPauliNUnitary)) *
                stackedCircuitUnitary n U := by group
      _ = QuantumInformation.pauliNUnitary (k_inv + k_err) (fun _ ↦ false) (fun _ ↦ false) *
            (QuantumInformation.pauliNUnitary k_mul (fun _ ↦ false) (fun _ ↦ false) *
              (E_hat + E_err).toPauliNUnitary) *
            stackedCircuitUnitary n U := by rw [← mul_assoc, phaseUnitary_add, hmul_eq]
      _ = QuantumInformation.pauliNUnitary (k_inv + k_err + k_mul) (fun _ ↦ false) (fun _ ↦ false) *
            (E_hat + E_err).toPauliNUnitary * stackedCircuitUnitary n U := by
          rw [← mul_assoc, phaseUnitary_add]
      _ = QuantumInformation.pauliNUnitary (k_inv + k_err + k_mul - k_stab)
              (fun _ ↦ false) (fun _ ↦ false) *
            (QuantumInformation.pauliNUnitary k_stab (fun _ ↦ false) (fun _ ↦ false) *
              (E_hat + E_err).toPauliNUnitary) *
            stackedCircuitUnitary n U := by
          rw [← mul_assoc (QuantumInformation.pauliNUnitary (k_inv + k_err + k_mul - k_stab) _ _),
            phaseUnitary_add, sub_add_cancel]
      _ = QuantumInformation.pauliNUnitary (k_inv + k_err + k_mul - k_stab)
              (fun _ ↦ false) (fun _ ↦ false) *
            g_stab * stackedCircuitUnitary n U := rfl
  have hval : ((E_hat.toPauliNUnitary)⁻¹).1 *
        (QuantumInformation.pauliNUnitary k_err (fun _ ↦ false) (fun _ ↦ false) *
          E_err.toPauliNUnitary * stackedCircuitUnitary n U).1 =
      (QuantumInformation.pauliNUnitary (k_inv + k_err + k_mul - k_stab)
          (fun _ ↦ false) (fun _ ↦ false)).1 *
        (g_stab.1 * (stackedCircuitUnitary n U).1) := by
    have h1 := congrArg Subtype.val hprod_eq
    simpa [Submonoid.coe_mul, mul_assoc] using h1
  rw [hval, toEuclideanLin_mul_apply', toEuclideanLin_mul_apply', hg_fix,
    toEuclideanLin_phaseUnitary]

end EndToEndFaultCorrection

section ConcreteWitnesses

/-- **Concrete non-vacuity witness (Theorem 2)**: the $[[9, 3, d_R \ge 2]]$ quantum Gabidulin code
over $\mathbb{F}_8 / \mathbb{F}_2$ ($n = 3, r = 1 < 3/2$) has code space of complex dimension
$2^{3(3 - 2)} = 8$ and minimum rank distance at least $2$. -/
theorem exists_quantumGabidulinCode_nine_three :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra (ZMod 2) E)
      (α : E) (hα : Gabidulin.IsTraceOrthogonalNormalBasis (ZMod 2) α)
      (hfin : Module.finrank (ZMod 2) E = 3),
      Module.finrank ℂ (qGabCodeSpace hα hfin 1 1) = 8 ∧
      2 ≤ qGabMinRankDist hα hfin 1 1 := by
  obtain ⟨E, instF, instFin, instAlg, hfin, α, hα⟩ :=
    Gabidulin.exists_isTraceOrthogonalNormalBasis_zmod_two_fin_three
  refine ⟨E, instF, instFin, instAlg, α, hα, hfin, ?_, ?_⟩
  · rw [finrank_qGabCodeSpace hα hfin (by decide : Odd 3) (by decide : 2 * 1 < 3)]
    norm_num
  · exact qGab_minRankDist_ge hα hfin (by decide : Odd 3) (by decide : 2 * 1 < 3)

private lemma pauliSiteX_isCliffordGate' {n : ℕ} (i : Fin n) :
    IsCliffordGate (QuantumInformation.pauliSiteX i) := by
  intro g hg
  exact (QuantumInformation.pauliQubitGroup n).mul_mem
    ((QuantumInformation.pauliQubitGroup n).mul_mem
      (QuantumInformation.pauliSiteX_mem_pauliQubitGroup i) hg)
    ((QuantumInformation.pauliQubitGroup n).inv_mem
      (QuantumInformation.pauliSiteX_mem_pauliQubitGroup i))

/-- **Concrete non-vacuity witness in the genuine fault-correcting regime ($t = 1 \ge 1$)**:
For $n = 21$ (odd), $r = 8$ ($2r = 16 < 21$), and $t = 1$ ($8t = 8 \le r$), the
$[[441, 105, d_R \ge 9]]$ quantum Gabidulin code over $\mathbb{F}_{2^{21}} / \mathbb{F}_2$
satisfies all hypotheses of `qGab_stacked_circuit_fault_detection_and_correction` on a nontrivial
1-gate stacked Clifford circuit with 1 single-cell fault (`P 0 ≠ 0`, `ncard = 1`), preserving
$9 \le d_R(Q')$ and recovering every codeword state up to global phase. -/
theorem exists_quantumGabidulinCode_twentyOne_fault_correction_witness :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra (ZMod 2) E)
      (α : E) (hα : Gabidulin.IsTraceOrthogonalNormalBasis (ZMod 2) α)
      (hfin : Module.finrank (ZMod 2) E = 21)
      (U : Fin 1 → Matrix.unitaryGroup (Fin 21 → Bool) ℂ)
      (P : Fin 1 → StackedPauliError 21 21),
      (∀ idx : Fin 1, IsCliffordGate (U idx)) ∧
      ({idx : Fin 1 | P idx ≠ 0} : Set (Fin 1)).ncard = 1 ∧
      Module.finrank ℂ (qGabCodeSpace hα hfin 8 8) = 2 ^ 105 ∧
      9 ≤ qGabOutputMinRankDist hα hfin 8 8 U ∧
      ∃ (k_err : ZMod 4) (E_err : StackedPauliError 21 21),
        0 < E_err.stackedRank ∧ E_err.stackedRank ≤ 4 ∧
        faultyStackedCircuitUnitary 21 U P =
          QuantumInformation.pauliNUnitary k_err (fun _ ↦ false) (fun _ ↦ false) *
            E_err.toPauliNUnitary * stackedCircuitUnitary 21 U ∧
        ∀ ψ ∈ qGabCodeSpace hα hfin 8 8,
          ∀ E_hat : StackedPauliError 21 21,
            E_hat.stackedRank ≤ 4 →
            (∀ g' ∈ qGabOutputStabilizerGroup hα hfin 8 8 U,
              Commute E_hat.toPauliNUnitary g' ↔ Commute E_err.toPauliNUnitary g') →
            ∃ k_rec : ZMod 4,
              Matrix.toEuclideanLin (E_hat.toPauliNUnitary)⁻¹.1
                (Matrix.toEuclideanLin (faultyStackedCircuitUnitary 21 U P).1 ψ) =
                QuantumInformation.pauliPhase k_rec •
                  Matrix.toEuclideanLin (stackedCircuitUnitary 21 U).1 ψ := by
  obtain ⟨E, instF, instFin, instAlg, hfin, α, hα⟩ :=
    Gabidulin.exists_isTraceOrthogonalNormalBasis_zmod_two_fin_twentyOne
  let U : Fin 1 → Matrix.unitaryGroup (Fin 21 → Bool) ℂ :=
    fun _ ↦ QuantumInformation.pauliSiteX (0 : Fin 21)
  let P₀ : StackedPauliError 21 21 :=
    ⟨Matrix.of fun i j : Fin 21 ↦ if i = 0 ∧ j = 0 then 1 else 0, 0⟩
  let P : Fin 1 → StackedPauliError 21 21 := fun _ ↦ P₀
  have hU : ∀ idx : Fin 1, IsCliffordGate (U idx) := fun _ ↦ pauliSiteX_isCliffordGate' 0
  have hP₀_ne : P₀ ≠ 0 := by
    intro h
    have hx00 := congrFun (congrFun (congrArg StackedPauliError.x h) 0) 0
    simp [P₀] at hx00
  have hsupp : ∀ idx : Fin 1, P idx ≠ 0 →
      ∃ S : Finset (Fin 21), S.card ≤ 2 ∧ IsSupportedOnCells S (P idx) := fun _ _ ↦ by
    refine ⟨{0}, by simp, fun i j hj ↦ ?_⟩
    have hj0 : j ≠ 0 := by simpa using hj
    simp [P, P₀, hj0]
  have hset : ({idx : Fin 1 | P idx ≠ 0} : Set (Fin 1)) = Set.univ := by
    ext idx; simp [P, hP₀_ne]
  have hcount : ({idx : Fin 1 | P idx ≠ 0} : Set (Fin 1)).ncard = 1 := by
    rw [hset, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hfin_code : Module.finrank ℂ (qGabCodeSpace hα hfin 8 8) = 2 ^ 105 := by
    rw [finrank_qGabCodeSpace hα hfin (by decide : Odd 21) (by decide : 2 * 8 < 21)]
  obtain ⟨hd_out_eq, k_err, E_err, hrank_err, hcirc, hrec⟩ :=
    qGab_stacked_circuit_fault_detection_and_correction hα hfin (by decide : Odd 21)
      (by decide : 2 * 8 < 21) (by decide : 8 * 1 ≤ 8) U P hU hsupp hcount.le
  have hE_ne : E_err ≠ 0 := by
    intro h0
    rw [h0, StackedPauliError.toPauliNUnitary_zero, mul_one] at hcirc
    have hstep : faultyStackedCircuitUnitary 21 U P =
        P₀.toPauliNUnitary * stackedCircuitUnitary 21 U := by
      rw [faultyStackedCircuitUnitary_succ, faultyStackedCircuitUnitary_zero,
        stackedCircuitUnitary_succ, stackedCircuitUnitary_zero, mul_one, mul_one]
    rw [hstep] at hcirc
    have hP_phase := mul_right_cancel hcirc
    have hsub_eq :
        (⟨P₀.toPauliNUnitary, P₀.toPauliNUnitary_mem_pauliQubitGroup⟩ :
          ↥(QuantumInformation.pauliQubitGroup (21 * 21))) =
        ⟨QuantumInformation.pauliNUnitary k_err (fun _ ↦ false) (fun _ ↦ false),
          QuantumInformation.pauliNUnitary_mem_pauliQubitGroup _ _ _⟩ :=
      Subtype.ext hP_phase
    have htriple := congrArg (QuantumInformation.equivPauliQubitGroup (21 * 21)).symm hsub_eq
    simp only [StackedPauliError.toPauliNUnitary_def,
      QuantumInformation.equivPauliQubitGroup_symm_apply, Prod.mk.injEq] at htriple
    have hx00 := congrFun htriple.2.1 (finProdFinEquiv (0, 0))
    simp [StackedPauliError.flatX_def, P₀] at hx00
  have hpos : 0 < E_err.stackedRank := by
    by_contra h0
    push Not at h0
    have hrank0 : E_err.stackedRank = 0 := Nat.le_zero.mp h0
    have hspan0 : Submodule.span (ZMod 2) (Set.range E_err.layerSymplectic) = ⊥ :=
      Submodule.finrank_eq_zero.mp hrank0
    apply hE_ne
    ext i j
    · have hrow : E_err.layerSymplectic i = 0 :=
        (Submodule.mem_bot (R := ZMod 2)).mp (hspan0 ▸ Submodule.subset_span ⟨i, rfl⟩)
      exact congrArg Prod.fst (congrFun hrow j)
    · have hrow : E_err.layerSymplectic i = 0 :=
        (Submodule.mem_bot (R := ZMod 2)).mp (hspan0 ▸ Submodule.subset_span ⟨i, rfl⟩)
      exact congrArg Prod.snd (congrFun hrow j)
  have hd_out : 9 ≤ qGabOutputMinRankDist hα hfin 8 8 U := by omega
  exact ⟨E, instF, instFin, instAlg, α, hα, hfin, U, P, hU, hcount, hfin_code, hd_out,
    k_err, E_err, hpos, by simpa using hrank_err, hcirc, fun ψ hψ E_hat hE hsynd ↦
      hrec ψ hψ E_hat (by simpa using hE) hsynd⟩

end ConcreteWitnesses

end Papers.arxiv_2411_09173
