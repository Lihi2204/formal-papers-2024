module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita A. Nemkov, Evgeniy O. Kiktenko,
   Aleksey K. Fedorov, "Barren plateaus are swamped with traps", arXiv:2405.05332,
   https://arxiv.org/abs/2405.05332, DOI: https://doi.org/10.1103/PhysRevA.111.012441. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_05332.PauliClifford
public import Papers.arxiv_2405_05332.TrigPoly
public import Papers.arxiv_2405_05332.VariationalCalculus
public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clifford+Pauli Variational Quantum Circuits and Structural Properties

This module formalizes the parameterized Clifford+Pauli variational quantum circuit ansatz
`U(φ) = ∏_k C_k e^{-i P_k φ_k / 2}` (Eq. (2)), Pauli-sum observables `O = ∑_i c_i P_i`, and the
resulting loss function `L(φ) = Tr[ρ U(φ)ᴴ O U(φ)]` (Eq. (1)) from *Barren plateaus are swamped
with traps* (`arXiv:2405.05332`).

## Main definitions

* `CliffordCircuit`: an `n`-qubit parameterized circuit with `m` Pauli rotations interleaved with
  `m + 1` fixed Clifford unitaries, and its evaluation `CliffordCircuit.unitary`.
* `PauliObservable`: a real-weighted sum of `M` Hermitian Pauli strings on `n` qubits.
* `CliffordVQA`: a variational quantum algorithm instance consisting of a stabilizer initial state,
  a `CliffordCircuit`, and a `PauliObservable`, with loss components `unweightedTermLoss`,
  `termLoss`, `loss`, `remainderLoss`, `subsetLoss`, and `subsetRemainderLoss`.
* `trigFactor`: elementary trigonometric factor (`1`, `cos`, `sin`) for Fourier expansions.
* `mergeSplit`: combines fixed coordinates (`k ∉ free`) and free coordinates (`k ∈ free`).

## Main results

* `CliffordVQA.loss_isTrigPolyDegOne`, `CliffordVQA.loss_sq_isTrigPolyDegTwo`: Appendix A.2,
  proving that `L` is coordinatewise degree-1 and `L^2` is degree-2.
* `CliffordCircuit.unitary_isClifford_at_cliffordPoint` and
  `CliffordVQA.unweightedTermLoss_clifford_values`: at Clifford points, `U(φ_c)` is Clifford and
  every unweighted Pauli expectation value lies in `{-1, 0, 1}`.
* `singlePauli_const_or_mean_zero`: Appendix A.3, proving that every single
  Pauli expectation value is either identically constant or has uniform mean zero.
* `singlePauli_fourier_term_count_le_two_pow`: Appendix A.4, proving that
  a single Pauli expectation value expands into at most `2^m` product trigonometric terms.
* `null_direction_of_commute`: Section 3.1 (Eq. (8)), proving that a generator commuting with the
  suffix-conjugated observable defines a null direction.
-/

public section

namespace Papers.arxiv_2405_05332

open Matrix MeasureTheory ProbabilityTheory
open Cslib.BitString Cslib.Quantum

/-! ### General Heisenberg conjugation of an arbitrary matrix by a Pauli rotation -/

/-- General Heisenberg conjugation identity for a Hermitian involution `P`:
`e^{i P t / 2} Q e^{-i P t / 2} = (Q + PQP)/2 + cos(t) (Q - PQP)/2 + sin(t) i(PQ - QP)/2`
(Appendix A.2, Eqs. (14)–(15)). -/
theorem pauliRotation_conj_general {n : ℕ}
    {P Q : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hH : P.IsHermitian) (hsq : P * P = 1) (t : ℝ) :
    (pauliRotation P t)ᴴ * Q * pauliRotation P t =
      ((1 / 2 : ℂ) • (Q + P * Q * P)) +
        (Real.cos t : ℂ) • ((1 / 2 : ℂ) • (Q - P * Q * P)) +
        (Real.sin t : ℂ) • ((Complex.I / 2 : ℂ) • (P * Q - Q * P)) := by
  rw [pauliRotation_conjTranspose hH hsq, pauliRotation_eq_cos_sub_sin hH hsq (-t),
    pauliRotation_eq_cos_sub_sin hH hsq t]
  simp only [neg_div, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, mul_neg, neg_smul,
    sub_neg_eq_add]
  have hcos_sq : (Real.cos (t / 2) : ℂ) * (Real.cos (t / 2) : ℂ) =
      (1 / 2 : ℂ) + (Real.cos t : ℂ) * (1 / 2 : ℂ) := by
    have h2 : t = 2 * (t / 2) := by ring
    have hcs : (Real.cos (t / 2) : ℂ) ^ 2 + (Real.sin (t / 2) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (t / 2)
    have hc2 : (Real.cos t : ℂ) =
        (Real.cos (t / 2) : ℂ) ^ 2 - (Real.sin (t / 2) : ℂ) ^ 2 := by
      conv_lhs => rw [h2, Real.cos_two_mul']
      push_cast; rfl
    linear_combination (1 / 2 : ℂ) * hcs - (1 / 2 : ℂ) * hc2
  have hsin_sq : -((Complex.I * (Real.sin (t / 2) : ℂ)) * (Complex.I * (Real.sin (t / 2) : ℂ))) =
      (1 / 2 : ℂ) - (Real.cos t : ℂ) * (1 / 2 : ℂ) := by
    have h2 : t = 2 * (t / 2) := by ring
    have hcs : (Real.cos (t / 2) : ℂ) ^ 2 + (Real.sin (t / 2) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (t / 2)
    have hc2 : (Real.cos t : ℂ) =
        (Real.cos (t / 2) : ℂ) ^ 2 - (Real.sin (t / 2) : ℂ) ^ 2 := by
      conv_lhs => rw [h2, Real.cos_two_mul']
      push_cast; rfl
    linear_combination (1 / 2 : ℂ) * hcs + (1 / 2 : ℂ) * hc2 -
      (Real.sin (t / 2) : ℂ) ^ 2 * Complex.I_sq
  have hsc : (Real.cos (t / 2) : ℂ) * (Complex.I * (Real.sin (t / 2) : ℂ)) =
      (Real.sin t : ℂ) * (Complex.I / 2 : ℂ) := by
    have h2 : t = 2 * (t / 2) := by ring
    have hs2 : (Real.sin t : ℂ) = 2 * (Real.sin (t / 2) : ℂ) * (Real.cos (t / 2) : ℂ) := by
      conv_lhs => rw [h2, Real.sin_two_mul]
      push_cast; rfl
    rw [hs2]; ring
  ext i j
  simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]
  linear_combination
    (Q i j) * hcos_sq + ((P * Q * P) i j) * hsin_sq + ((P * Q) i j - (Q * P) i j) * hsc

/-- Conjugation by a signed Pauli generator flips the rotation angle according to `signVal s`. -/
theorem pauliRotation_signVal_smul {n : ℕ} (s : Bool)
    (P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (φ : ℝ) :
    pauliRotation ((signVal s : ℂ) • P) φ = pauliRotation P (signVal s * φ) := by
  cases s
  · simp
  · simp [pauliRotation_neg_gen]

/-! ### Clifford+Pauli parameterized circuits -/

/-- Recursive product `cliff k * R_{gen (k-1)}(φ (k-1)) * ... * cliff 1 * R_{gen 0}(φ 0) * cliff 0`
defining the unitary of a Clifford+Pauli variational circuit (Eq. (2)). -/
noncomputable def cliffordLayerProd {n m : ℕ}
    (cliff : Fin (m + 1) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (gen : Fin m → PauliLabel n) (φ : Fin m → ℝ) :
    ∀ k : ℕ, k ≤ m → Matrix (Fin n → Bool) (Fin n → Bool) ℂ
  | 0, _ => cliff 0
  | k + 1, hk =>
    cliff ⟨k + 1, Nat.lt_succ_of_le hk⟩ *
      pauliRotation (hermitianPauli (gen ⟨k, hk⟩)) (φ ⟨k, hk⟩) *
      cliffordLayerProd cliff gen φ k (Nat.le_of_succ_le hk)

/-- Base case `k = 0` of `cliffordLayerProd`. -/
@[simp] theorem cliffordLayerProd_zero {n m : ℕ}
    (cliff : Fin (m + 1) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (gen : Fin m → PauliLabel n) (φ : Fin m → ℝ) (h0 : 0 ≤ m) :
    cliffordLayerProd cliff gen φ 0 h0 = cliff 0 := by
  rfl

/-- Inductive step `k + 1` of `cliffordLayerProd`. -/
theorem cliffordLayerProd_succ {n m : ℕ}
    (cliff : Fin (m + 1) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (gen : Fin m → PauliLabel n) (φ : Fin m → ℝ) (k : ℕ) (hk : k + 1 ≤ m) :
    cliffordLayerProd cliff gen φ (k + 1) hk =
      cliff ⟨k + 1, Nat.lt_succ_of_le hk⟩ *
        pauliRotation (hermitianPauli (gen ⟨k, hk⟩)) (φ ⟨k, hk⟩) *
        cliffordLayerProd cliff gen φ k (Nat.le_of_succ_le hk) := by
  rfl

/-- A parameterized `n`-qubit Clifford+Pauli quantum circuit with `m` rotation angles (Eq. (2)):
`U(φ) = C_m R_{P_{m-1}}(φ_{m-1}) ⋯ C_1 R_{P_0}(φ_0) C_0`. -/
@[ext]
structure CliffordCircuit (n m : ℕ) where
  /-- Fixed Clifford layers interleaved with the parameterized rotations. -/
  clifford : Fin (m + 1) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ
  /-- Proof that every fixed layer is a Clifford unitary. -/
  clifford_mem : ∀ k : Fin (m + 1), IsCliffordUnitary (clifford k)
  /-- Pauli string generators for each parameterized rotation gate. -/
  generator : Fin m → PauliLabel n

/-- The `2^n × 2^n` unitary matrix implemented by `c : CliffordCircuit n m` at parameter vector
`φ : Fin m → ℝ`. -/
noncomputable def CliffordCircuit.unitary {n m : ℕ} (c : CliffordCircuit n m)
    (φ : Fin m → ℝ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  cliffordLayerProd c.clifford c.generator φ m le_rfl

/-- Evaluation of `CliffordCircuit.unitary` as `cliffordLayerProd`. -/
theorem CliffordCircuit.unitary_eq_layerProd {n m : ℕ} (c : CliffordCircuit n m)
    (φ : Fin m → ℝ) :
    c.unitary φ = cliffordLayerProd c.clifford c.generator φ m le_rfl := by
  rfl

private theorem cliffordLayerProd_mem_unitaryGroup {n m : ℕ}
    (cliff : Fin (m + 1) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hcliff : ∀ k, IsCliffordUnitary (cliff k))
    (gen : Fin m → PauliLabel n) (φ : Fin m → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ m),
      cliffordLayerProd cliff gen φ k hk ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ
  | 0, _ => (hcliff 0).mem_unitaryGroup
  | k + 1, hk => by
    unfold cliffordLayerProd
    refine (Matrix.unitaryGroup _ ℂ).mul_mem ?_
      (cliffordLayerProd_mem_unitaryGroup cliff hcliff gen φ k (Nat.le_of_succ_le hk))
    refine (Matrix.unitaryGroup _ ℂ).mul_mem (hcliff _).mem_unitaryGroup ?_
    exact pauliRotation_mem_unitaryGroup (hermitianPauli_isHermitian _)
      (hermitianPauli_mul_self _) _

/-- Every `CliffordCircuit` evaluates to a unitary matrix at any parameter vector `φ`. -/
theorem CliffordCircuit.unitary_mem_unitaryGroup {n m : ℕ} (c : CliffordCircuit n m)
    (φ : Fin m → ℝ) :
    c.unitary φ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  cliffordLayerProd_mem_unitaryGroup c.clifford c.clifford_mem c.generator φ m le_rfl

private theorem cliffordLayerProd_isClifford_at_cliffordPoint {n m : ℕ}
    (cliff : Fin (m + 1) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hcliff : ∀ k, IsCliffordUnitary (cliff k))
    (gen : Fin m → PauliLabel n) (a : Fin m → Fin 4) :
    ∀ (k : ℕ) (hk : k ≤ m),
      IsCliffordUnitary (cliffordLayerProd cliff gen (cliffordPoint a) k hk)
  | 0, _ => hcliff 0
  | k + 1, hk => by
    unfold cliffordLayerProd
    refine ((hcliff _).mul ?_).mul
      (cliffordLayerProd_isClifford_at_cliffordPoint cliff hcliff gen a k (Nat.le_of_succ_le hk))
    simpa [cliffordPoint_apply] using pauliRotation_cliffordAngle_isClifford (gen ⟨k, hk⟩) _

/-- At any Clifford parameter vector `cliffordPoint a`, the circuit unitary is a Clifford unitary
(Section 2.2, line 137). -/
theorem CliffordCircuit.unitary_isClifford_at_cliffordPoint {n m : ℕ}
    (c : CliffordCircuit n m) (a : Fin m → Fin 4) :
    IsCliffordUnitary (c.unitary (cliffordPoint a)) :=
  cliffordLayerProd_isClifford_at_cliffordPoint c.clifford c.clifford_mem c.generator a m le_rfl

private theorem cliffordLayerProd_update_eq_of_le {n m : ℕ}
    (cliff : Fin (m + 1) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (gen : Fin m → PauliLabel n) (φ : Fin m → ℝ) (j : Fin m) (t : ℝ) :
    ∀ (k : ℕ) (hk : k ≤ m), k ≤ j.1 →
      cliffordLayerProd cliff gen (Function.update φ j t) k hk =
        cliffordLayerProd cliff gen φ k hk
  | 0, _, _ => rfl
  | k + 1, hk, hle => by
    have hne : (⟨k, hk⟩ : Fin m) ≠ j := by
      intro h
      have hv : k = j.1 := congrArg Fin.val h
      omega
    change cliff ⟨k + 1, Nat.lt_succ_of_le hk⟩ *
        pauliRotation (hermitianPauli (gen ⟨k, hk⟩)) (Function.update φ j t ⟨k, hk⟩) *
        cliffordLayerProd cliff gen (Function.update φ j t) k (Nat.le_of_succ_le hk) =
      cliff ⟨k + 1, Nat.lt_succ_of_le hk⟩ *
        pauliRotation (hermitianPauli (gen ⟨k, hk⟩)) (φ ⟨k, hk⟩) *
        cliffordLayerProd cliff gen φ k (Nat.le_of_succ_le hk)
    rw [Function.update_of_ne hne,
      cliffordLayerProd_update_eq_of_le cliff gen φ j t k (Nat.le_of_succ_le hk) (by omega)]

private theorem cliffordLayerProd_split_update {n m : ℕ}
    (cliff : Fin (m + 1) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hcliff : ∀ k, IsCliffordUnitary (cliff k))
    (gen : Fin m → PauliLabel n) (φ : Fin m → ℝ) (j : Fin m) :
    ∀ (k : ℕ) (hk : k ≤ m), j.1 < k →
      ∃ A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ,
        A ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ ∧
        B ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ ∧
        ∀ t : ℝ,
          cliffordLayerProd cliff gen (Function.update φ j t) k hk =
            A * pauliRotation (hermitianPauli (gen j)) t * B
  | 0, _, hlt => (Nat.not_lt_zero _ hlt).elim
  | k + 1, hk, hlt => by
    by_cases heq : j.1 = k
    · have hjeq : (⟨k, hk⟩ : Fin m) = j := Fin.ext heq.symm
      refine ⟨cliff ⟨k + 1, Nat.lt_succ_of_le hk⟩,
        cliffordLayerProd cliff gen φ k (Nat.le_of_succ_le hk),
        (hcliff _).mem_unitaryGroup,
        cliffordLayerProd_mem_unitaryGroup cliff hcliff gen φ k (Nat.le_of_succ_le hk), ?_⟩
      intro t
      change cliff ⟨k + 1, Nat.lt_succ_of_le hk⟩ *
          pauliRotation (hermitianPauli (gen ⟨k, hk⟩)) (Function.update φ j t ⟨k, hk⟩) *
          cliffordLayerProd cliff gen (Function.update φ j t) k (Nat.le_of_succ_le hk) = _
      rw [hjeq, Function.update_self,
        cliffordLayerProd_update_eq_of_le cliff gen φ j t k (Nat.le_of_succ_le hk) (by omega)]
    · have hlt' : j.1 < k := by omega
      rcases cliffordLayerProd_split_update cliff hcliff gen φ j k (Nat.le_of_succ_le hk) hlt' with
        ⟨A, B, hA, hB, hAB⟩
      have hne : (⟨k, hk⟩ : Fin m) ≠ j := by
        intro h
        exact heq (congrArg Fin.val h).symm
      refine ⟨cliff ⟨k + 1, Nat.lt_succ_of_le hk⟩ *
          pauliRotation (hermitianPauli (gen ⟨k, hk⟩)) (φ ⟨k, hk⟩) * A, B, ?_, hB, ?_⟩
      · refine (Matrix.unitaryGroup _ ℂ).mul_mem ?_ hA
        refine (Matrix.unitaryGroup _ ℂ).mul_mem (hcliff _).mem_unitaryGroup ?_
        exact pauliRotation_mem_unitaryGroup (hermitianPauli_isHermitian _)
          (hermitianPauli_mul_self _) _
      · intro t
        change cliff ⟨k + 1, Nat.lt_succ_of_le hk⟩ *
            pauliRotation (hermitianPauli (gen ⟨k, hk⟩)) (Function.update φ j t ⟨k, hk⟩) *
            cliffordLayerProd cliff gen (Function.update φ j t) k (Nat.le_of_succ_le hk) = _
        rw [Function.update_of_ne hne, hAB t]
        simp only [Matrix.mul_assoc]

/-- Isolating the `j`-th rotation gate: there exist unitaries `A, B` independent of `φ j` such that
`c.unitary (Function.update φ j t) = A * pauliRotation (hermitianPauli (c.generator j)) t * B`
for all `t : ℝ`. -/
theorem CliffordCircuit.unitary_split_update {n m : ℕ} (c : CliffordCircuit n m)
    (φ : Fin m → ℝ) (j : Fin m) :
    ∃ A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ,
      A ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ ∧
      B ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ ∧
      ∀ t : ℝ,
        c.unitary (Function.update φ j t) =
          A * pauliRotation (hermitianPauli (c.generator j)) t * B :=
  cliffordLayerProd_split_update c.clifford c.clifford_mem c.generator φ j m le_rfl j.2

/-- **Appendix A.2:** for any initial matrix `ρ` and observable matrix `O`,
the expectation value `φ ↦ expectVal ρ (c.unitary φ) O` is a coordinatewise degree-1 trigonometric
polynomial. -/
theorem CliffordCircuit.expectVal_isTrigPolyDegOne {n m : ℕ} (c : CliffordCircuit n m)
    (ρ O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    IsTrigPolyDegOne (fun φ : Fin m → ℝ ↦ expectVal ρ (c.unitary φ) O) := by
  refine isTrigPolyDegOne_of_slice fun φ j ↦ ?_
  rw [isTrigPolyDegOne1D_iff]
  rcases c.unitary_split_update φ j with ⟨A, B, _, _, hAB⟩
  set P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := hermitianPauli (c.generator j)
  set Q : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := Aᴴ * O * A
  set ρ' : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := B * ρ * Bᴴ
  set M₀ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := (1 / 2 : ℂ) • (Q + P * Q * P)
  set M₁ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := (1 / 2 : ℂ) • (Q - P * Q * P)
  set M₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := (Complex.I / 2 : ℂ) • (P * Q - Q * P)
  refine ⟨(ρ' * M₀).trace.re, (ρ' * M₁).trace.re, (ρ' * M₂).trace.re, fun t ↦ ?_⟩
  have hconj :
      (pauliRotation P t)ᴴ * Q * pauliRotation P t =
        M₀ + (Real.cos t : ℂ) • M₁ + (Real.sin t : ℂ) • M₂ :=
    pauliRotation_conj_general (hermitianPauli_isHermitian _) (hermitianPauli_mul_self _) t
  have hmul :
      ρ' * (pauliRotation P t)ᴴ * Q * pauliRotation P t =
        ρ' * ((pauliRotation P t)ᴴ * Q * pauliRotation P t) := by
    simp only [Matrix.mul_assoc]
  rw [hAB t, expectVal_mul_mul, expectVal_eq_re_trace, hmul, hconj]
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-! ### Section 3.1: Null directions from commuting generators -/

/-- **Section 3.1 (Eq. (8)):** if at parameter vector `φ`, the `j`-th Pauli generator commutes with
the suffix-conjugated observable `Aᴴ O A`, then varying `φ j` leaves the expectation value
invariant and hence `partialDeriv j ... φ = 0` (a null direction). -/
theorem null_direction_of_commute {n m : ℕ} (c : CliffordCircuit n m)
    (ρ O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (φ : Fin m → ℝ) (j : Fin m)
    (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hAB : ∀ t : ℝ, c.unitary (Function.update φ j t) =
      A * pauliRotation (hermitianPauli (c.generator j)) t * B)
    (hcomm : hermitianPauli (c.generator j) * (Aᴴ * O * A) =
      (Aᴴ * O * A) * hermitianPauli (c.generator j)) :
    (∀ t : ℝ, expectVal ρ (c.unitary (Function.update φ j t)) O =
      expectVal ρ (c.unitary φ) O) ∧
      partialDeriv j (fun ψ : Fin m → ℝ ↦ expectVal ρ (c.unitary ψ) O) φ = 0 := by
  have hconst : ∀ t : ℝ,
      expectVal ρ (c.unitary (Function.update φ j t)) O =
        expectVal ρ B (Aᴴ * O * A) := by
    intro t
    rw [hAB t, expectVal_eq_re_trace, expectVal_eq_re_trace, conjTranspose_mul, conjTranspose_mul]
    have hconj :
        (pauliRotation (hermitianPauli (c.generator j)) t)ᴴ * (Aᴴ * O * A) *
            pauliRotation (hermitianPauli (c.generator j)) t = Aᴴ * O * A :=
      pauliRotation_conj_of_commute (hermitianPauli_isHermitian _)
        (hermitianPauli_mul_self _) hcomm t
    have heq :
        ρ * (Bᴴ * ((pauliRotation (hermitianPauli (c.generator j)) t)ᴴ * Aᴴ)) * O *
            (A * pauliRotation (hermitianPauli (c.generator j)) t * B) =
          ρ * Bᴴ * ((pauliRotation (hermitianPauli (c.generator j)) t)ᴴ * (Aᴴ * O * A) *
            pauliRotation (hermitianPauli (c.generator j)) t) * B := by
      simp only [Matrix.mul_assoc]
    rw [heq, hconj]
  have hinv : ∀ t : ℝ,
      expectVal ρ (c.unitary (Function.update φ j t)) O = expectVal ρ (c.unitary φ) O := by
    intro t
    have hself := hconst (φ j)
    rw [Function.update_eq_self] at hself
    rw [hconst t, hself]
  refine ⟨hinv, ?_⟩
  have hplus : φ + Pi.single j (Real.pi / 2) = Function.update φ j (φ j + Real.pi / 2) := by
    ext k; by_cases hk : k = j <;> simp [hk]
  have hminus : φ - Pi.single j (Real.pi / 2) = Function.update φ j (φ j - Real.pi / 2) := by
    ext k; by_cases hk : k = j <;> simp [hk]
  rw [partialDeriv_eq_paramShift (c.expectVal_isTrigPolyDegOne ρ O), hplus, hminus, hinv, hinv,
    sub_self, mul_zero]

/-! ### Pauli observables and Clifford VQA instances -/

/-- A real-weighted linear combination `O = ∑_{i : Fin M} c_i P_i` of `M` Hermitian Pauli strings
on `n` qubits (Section 2, line 114). -/
@[ext]
structure PauliObservable (n M : ℕ) where
  /-- Real weight `c_i` of each Pauli string. -/
  coeff : Fin M → ℝ
  /-- Pauli label `P_i` of each term. -/
  pauli : Fin M → PauliLabel n

/-- The `2^n × 2^n` Hermitian operator matrix `∑_i c_i P_i` of a `PauliObservable`. -/
noncomputable def PauliObservable.matrix {n M : ℕ} (O : PauliObservable n M) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ i : Fin M, (O.coeff i : ℂ) • hermitianPauli (O.pauli i)

/-- Every `PauliObservable` has a Hermitian operator matrix. -/
theorem PauliObservable.matrix_isHermitian {n M : ℕ} (O : PauliObservable n M) :
    O.matrix.IsHermitian := by
  rw [Matrix.IsHermitian, PauliObservable.matrix, conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    (hermitianPauli_isHermitian (O.pauli i)).eq]

/-- A Clifford+Pauli variational quantum algorithm (VQA) instance consisting of an `n`-qubit
stabilizer initial state `ρ`, an `m`-parameter `CliffordCircuit`, and an `M`-term
`PauliObservable` (Section 2, Eqs. (1)–(2)). -/
@[ext]
structure CliffordVQA (n m M : ℕ) where
  /-- Initial quantum state `ρ`. -/
  initState : Matrix (Fin n → Bool) (Fin n → Bool) ℂ
  /-- Proof that `initState` is a stabilizer state (Section 2.2, line 141). -/
  initState_stabilizer : IsStabilizerState initState
  /-- Parameterized Clifford+Pauli circuit `U(φ)`. -/
  circuit : CliffordCircuit n m
  /-- Pauli-sum observable `O = ∑_i c_i P_i`. -/
  observable : PauliObservable n M

/-- Unweighted expectation value `Tr[ρ U(φ)ᴴ P_i U(φ)]` of the `i`-th Pauli string. -/
noncomputable def CliffordVQA.unweightedTermLoss {n m M : ℕ} (vqa : CliffordVQA n m M)
    (i : Fin M) (φ : Fin m → ℝ) : ℝ :=
  expectVal vqa.initState (vqa.circuit.unitary φ) (hermitianPauli (vqa.observable.pauli i))

/-- Evaluation of `unweightedTermLoss` in terms of `expectVal`. -/
theorem CliffordVQA.unweightedTermLoss_eq {n m M : ℕ} (vqa : CliffordVQA n m M)
    (i : Fin M) (φ : Fin m → ℝ) :
    vqa.unweightedTermLoss i φ =
      expectVal vqa.initState (vqa.circuit.unitary φ)
        (hermitianPauli (vqa.observable.pauli i)) := by
  rfl

/-- Weighted `i`-th term loss `L_i(φ) = c_i Tr[ρ U(φ)ᴴ P_i U(φ)]`. -/
noncomputable def CliffordVQA.termLoss {n m M : ℕ} (vqa : CliffordVQA n m M)
    (i : Fin M) (φ : Fin m → ℝ) : ℝ :=
  vqa.observable.coeff i * vqa.unweightedTermLoss i φ

/-- Evaluation of `termLoss` as `coeff i * unweightedTermLoss i φ`. -/
theorem CliffordVQA.termLoss_eq_mul {n m M : ℕ} (vqa : CliffordVQA n m M)
    (i : Fin M) (φ : Fin m → ℝ) :
    vqa.termLoss i φ = vqa.observable.coeff i * vqa.unweightedTermLoss i φ := by
  rfl

/-- Total VQA loss function `L(φ) = Tr[ρ U(φ)ᴴ O U(φ)]` (Eq. (1)). -/
noncomputable def CliffordVQA.loss {n m M : ℕ} (vqa : CliffordVQA n m M) (φ : Fin m → ℝ) : ℝ :=
  expectVal vqa.initState (vqa.circuit.unitary φ) vqa.observable.matrix

/-- Remainder loss `R_i(φ) = ∑_{j ≠ i} L_j(φ)` excluding term `i` (Eq. (9)). -/
noncomputable def CliffordVQA.remainderLoss {n m M : ℕ} (vqa : CliffordVQA n m M)
    (i : Fin M) (φ : Fin m → ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, vqa.termLoss j φ

/-- Sum expansion of `remainderLoss`. -/
theorem CliffordVQA.remainderLoss_eq_sum {n m M : ℕ} (vqa : CliffordVQA n m M)
    (i : Fin M) (φ : Fin m → ℝ) :
    vqa.remainderLoss i φ = ∑ j ∈ Finset.univ.erase i, vqa.termLoss j φ := by
  rfl

/-- Subset loss `L_I(φ) = ∑_{i ∈ I} L_i(φ)` for a subset `I ⊆ Fin M` (Section 3.5). -/
noncomputable def CliffordVQA.subsetLoss {n m M : ℕ} (vqa : CliffordVQA n m M)
    (I : Finset (Fin M)) (φ : Fin m → ℝ) : ℝ :=
  ∑ i ∈ I, vqa.termLoss i φ

/-- Sum expansion of `subsetLoss`. -/
theorem CliffordVQA.subsetLoss_eq_sum {n m M : ℕ} (vqa : CliffordVQA n m M)
    (I : Finset (Fin M)) (φ : Fin m → ℝ) :
    vqa.subsetLoss I φ = ∑ i ∈ I, vqa.termLoss i φ := by
  rfl

/-- Subset remainder loss `R_I(φ) = ∑_{j ∉ I} L_j(φ)` (Section 3.5). -/
noncomputable def CliffordVQA.subsetRemainderLoss {n m M : ℕ} (vqa : CliffordVQA n m M)
    (I : Finset (Fin M)) (φ : Fin m → ℝ) : ℝ :=
  ∑ j ∈ Finset.univ \ I, vqa.termLoss j φ

/-- Sum expansion of `subsetRemainderLoss`. -/
theorem CliffordVQA.subsetRemainderLoss_eq_sum {n m M : ℕ} (vqa : CliffordVQA n m M)
    (I : Finset (Fin M)) (φ : Fin m → ℝ) :
    vqa.subsetRemainderLoss I φ = ∑ j ∈ Finset.univ \ I, vqa.termLoss j φ := by
  rfl

/-- Decomposition of the total loss into Pauli terms `L(φ) = ∑_i L_i(φ)`. -/
theorem CliffordVQA.loss_eq_sum_termLoss {n m M : ℕ} (vqa : CliffordVQA n m M) (φ : Fin m → ℝ) :
    vqa.loss φ = ∑ i : Fin M, vqa.termLoss i φ := by
  simpa [CliffordVQA.loss, CliffordVQA.termLoss, CliffordVQA.unweightedTermLoss,
    PauliObservable.matrix] using
    expectVal_sum_smul Finset.univ vqa.initState (vqa.circuit.unitary φ)
      vqa.observable.coeff (fun i ↦ hermitianPauli (vqa.observable.pauli i))

/-- Decomposition `L(φ) = L_i(φ) + R_i(φ)` (Eq. (9)). -/
theorem CliffordVQA.loss_eq_termLoss_add_remainderLoss {n m M : ℕ} (vqa : CliffordVQA n m M)
    (i : Fin M) (φ : Fin m → ℝ) :
    vqa.loss φ = vqa.termLoss i φ + vqa.remainderLoss i φ := by
  rw [vqa.loss_eq_sum_termLoss, CliffordVQA.remainderLoss,
    ← Finset.add_sum_erase Finset.univ (fun j ↦ vqa.termLoss j φ) (Finset.mem_univ i)]

/-- Decomposition `L(φ) = L_I(φ) + R_I(φ)` for any subset `I ⊆ Fin M` (Section 3.5). -/
theorem CliffordVQA.loss_eq_subsetLoss_add_subsetRemainderLoss {n m M : ℕ}
    (vqa : CliffordVQA n m M) (I : Finset (Fin M)) (φ : Fin m → ℝ) :
    vqa.loss φ = vqa.subsetLoss I φ + vqa.subsetRemainderLoss I φ := by
  rw [vqa.loss_eq_sum_termLoss, CliffordVQA.subsetLoss, CliffordVQA.subsetRemainderLoss,
    add_comm, Finset.sum_sdiff (Finset.subset_univ I)]

/-- Every unweighted Pauli term loss is coordinatewise degree-1 trigonometric. -/
theorem CliffordVQA.unweightedTermLoss_isTrigPolyDegOne {n m M : ℕ} (vqa : CliffordVQA n m M)
    (i : Fin M) : IsTrigPolyDegOne (vqa.unweightedTermLoss i) :=
  vqa.circuit.expectVal_isTrigPolyDegOne vqa.initState (hermitianPauli (vqa.observable.pauli i))

/-- Every weighted Pauli term loss is coordinatewise degree-1 trigonometric. -/
theorem CliffordVQA.termLoss_isTrigPolyDegOne {n m M : ℕ} (vqa : CliffordVQA n m M)
    (i : Fin M) : IsTrigPolyDegOne (vqa.termLoss i) :=
  (vqa.unweightedTermLoss_isTrigPolyDegOne i).const_mul (vqa.observable.coeff i)

/-- **Appendix A.2:** the total VQA loss `L` is a coordinatewise degree-1
trigonometric polynomial. -/
theorem CliffordVQA.loss_isTrigPolyDegOne {n m M : ℕ} (vqa : CliffordVQA n m M) :
    IsTrigPolyDegOne vqa.loss :=
  vqa.circuit.expectVal_isTrigPolyDegOne vqa.initState vqa.observable.matrix

/-- The squared loss `L^2` is a coordinatewise degree-2 trigonometric polynomial (Appendix A.2). -/
theorem CliffordVQA.loss_sq_isTrigPolyDegTwo {n m M : ℕ} (vqa : CliffordVQA n m M) :
    IsTrigPolyDegTwo (fun φ ↦ vqa.loss φ ^ 2) :=
  vqa.loss_isTrigPolyDegOne.sq

/-- The remainder loss `R_i` is a coordinatewise degree-1 trigonometric polynomial. -/
theorem CliffordVQA.remainderLoss_isTrigPolyDegOne {n m M : ℕ} (vqa : CliffordVQA n m M)
    (i : Fin M) : IsTrigPolyDegOne (vqa.remainderLoss i) :=
  isTrigPolyDegOne_sum _ _ fun j _ ↦ vqa.termLoss_isTrigPolyDegOne j

/-- The subset loss `L_I` is a coordinatewise degree-1 trigonometric polynomial. -/
theorem CliffordVQA.subsetLoss_isTrigPolyDegOne {n m M : ℕ} (vqa : CliffordVQA n m M)
    (I : Finset (Fin M)) : IsTrigPolyDegOne (vqa.subsetLoss I) :=
  isTrigPolyDegOne_sum _ _ fun j _ ↦ vqa.termLoss_isTrigPolyDegOne j

/-- The subset remainder loss `R_I` is a coordinatewise degree-1 trigonometric polynomial. -/
theorem CliffordVQA.subsetRemainderLoss_isTrigPolyDegOne {n m M : ℕ} (vqa : CliffordVQA n m M)
    (I : Finset (Fin M)) : IsTrigPolyDegOne (vqa.subsetRemainderLoss I) :=
  isTrigPolyDegOne_sum _ _ fun j _ ↦ vqa.termLoss_isTrigPolyDegOne j

/-- Every unweighted Pauli term satisfies `|Tr[ρ U(φ)ᴴ P_i U(φ)]| ≤ 1` (Section 3.1). -/
theorem CliffordVQA.abs_unweightedTermLoss_le_one {n m M : ℕ} (vqa : CliffordVQA n m M)
    (i : Fin M) (φ : Fin m → ℝ) :
    |vqa.unweightedTermLoss i φ| ≤ 1 :=
  abs_expectVal_hermitianPauli_le_one vqa.initState_stabilizer.isDensityMatrix
    (vqa.circuit.unitary_mem_unitaryGroup φ) (vqa.observable.pauli i)

/-- Every weighted Pauli term satisfies `|L_i(φ)| ≤ |c_i|` (Section 3.1, line 174). -/
theorem CliffordVQA.abs_termLoss_le_abs_coeff {n m M : ℕ} (vqa : CliffordVQA n m M)
    (i : Fin M) (φ : Fin m → ℝ) :
    |vqa.termLoss i φ| ≤ |vqa.observable.coeff i| := by
  rw [CliffordVQA.termLoss, abs_mul]
  calc
    |vqa.observable.coeff i| * |vqa.unweightedTermLoss i φ|
      ≤ |vqa.observable.coeff i| * 1 :=
        mul_le_mul_of_nonneg_left (vqa.abs_unweightedTermLoss_le_one i φ) (abs_nonneg _)
    _ = |vqa.observable.coeff i| := mul_one _

/-- Global lower bound `L_i(φ) ≥ -|c_i|` (Section 3.1). -/
theorem CliffordVQA.termLoss_ge_neg_abs_coeff {n m M : ℕ} (vqa : CliffordVQA n m M)
    (i : Fin M) (φ : Fin m → ℝ) :
    -|vqa.observable.coeff i| ≤ vqa.termLoss i φ :=
  (abs_le.mp (vqa.abs_termLoss_le_abs_coeff i φ)).1

/-- Any parameter vector where `L_i(φ) = -|c_i|` is a global (hence local) minimum of `L_i`
(Section 3.1). -/
theorem CliffordVQA.isLocalMin_termLoss_of_eq_neg_abs {n m M : ℕ} (vqa : CliffordVQA n m M)
    (i : Fin M) {φ : Fin m → ℝ} (hmin : vqa.termLoss i φ = -|vqa.observable.coeff i|) :
    IsLocalMin (vqa.termLoss i) φ := by
  refine Filter.Eventually.of_forall fun ψ ↦ ?_
  rw [hmin]
  exact vqa.termLoss_ge_neg_abs_coeff i ψ

/-- Any parameter vector where `L_I(φ) = -∑_{i ∈ I} |c_i|` is a global (hence local) minimum of
`L_I` (Section 3.5). -/
theorem CliffordVQA.isLocalMin_subsetLoss_of_eq_neg_sum_abs {n m M : ℕ} (vqa : CliffordVQA n m M)
    (I : Finset (Fin M)) {φ : Fin m → ℝ}
    (hmin : vqa.subsetLoss I φ = -∑ i ∈ I, |vqa.observable.coeff i|) :
    IsLocalMin (vqa.subsetLoss I) φ := by
  refine Filter.Eventually.of_forall fun ψ ↦ ?_
  rw [hmin, CliffordVQA.subsetLoss, ← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum fun i _ ↦ vqa.termLoss_ge_neg_abs_coeff i ψ

/-- At any Clifford parameter vector `cliffordPoint a`, every unweighted Pauli term loss takes
values strictly in `{0, 1, -1}` (Section 2.2, line 142). -/
theorem CliffordVQA.unweightedTermLoss_clifford_values {n m M : ℕ} (vqa : CliffordVQA n m M)
    (i : Fin M) (a : Fin m → Fin 4) :
    vqa.unweightedTermLoss i (cliffordPoint a) = 0 ∨
      vqa.unweightedTermLoss i (cliffordPoint a) = 1 ∨
      vqa.unweightedTermLoss i (cliffordPoint a) = -1 :=
  vqa.initState_stabilizer.expectVal_clifford_values
    (vqa.circuit.unitary_isClifford_at_cliffordPoint a) (vqa.observable.pauli i)

/-! ### Commuting Clifford layers to the left (Appendices A.3 and A.4) -/

/-- Pure Pauli rotation product without interleaved Clifford layers, used after commuting all
Clifford gates to the left of a `CliffordCircuit` (Appendix A.3). -/
private noncomputable def purePauliProd {n m : ℕ}
    (s : Fin m → Bool) (q : Fin m → PauliLabel n) (φ : Fin m → ℝ) :
    ∀ k : ℕ, k ≤ m → Matrix (Fin n → Bool) (Fin n → Bool) ℂ
  | 0, _ => 1
  | k + 1, hk =>
    pauliRotation (hermitianPauli (q ⟨k, hk⟩)) (signVal (s ⟨k, hk⟩) * φ ⟨k, hk⟩) *
      purePauliProd s q φ k (Nat.le_of_succ_le hk)

private theorem purePauliProd_congr {n m : ℕ}
    (s : Fin m → Bool) (q : Fin m → PauliLabel n)
    {φ ψ : Fin m → ℝ} {k : ℕ} (hk : k ≤ m)
    (h : ∀ j : Fin m, j.1 < k → φ j = ψ j) :
    purePauliProd s q φ k hk = purePauliProd s q ψ k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold purePauliProd
    rw [h ⟨k, hk⟩ (Nat.lt_succ_self k),
      ih (Nat.le_of_succ_le hk) (fun j hj ↦ h j (Nat.lt_succ_of_lt hj))]

private theorem cliffordLayerProd_commute_left {n m : ℕ}
    (cliff : Fin (m + 1) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hcliff : ∀ k, IsCliffordUnitary (cliff k))
    (gen : Fin m → PauliLabel n) :
    ∀ (k : ℕ) (hk : k ≤ m),
      ∃ (C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
        (s : Fin m → Bool) (q : Fin m → PauliLabel n),
        IsCliffordUnitary C ∧
        ∀ φ : Fin m → ℝ,
          cliffordLayerProd cliff gen φ k hk = C * purePauliProd s q φ k hk
  | 0, _ => ⟨cliff 0, fun _ ↦ false, fun _ ↦ (0, 0), hcliff 0, fun _ ↦ by
      simp [cliffordLayerProd, purePauliProd]⟩
  | k + 1, hk => by
    rcases cliffordLayerProd_commute_left cliff hcliff gen k (Nat.le_of_succ_le hk) with
      ⟨C, s, q, hC, hEq⟩
    rcases hC.conj_pauli (gen ⟨k, hk⟩) with ⟨sk, qk, hqk⟩
    let s' : Fin m → Bool := Function.update s ⟨k, hk⟩ sk
    let q' : Fin m → PauliLabel n := Function.update q ⟨k, hk⟩ qk
    refine ⟨cliff ⟨k + 1, Nat.lt_succ_of_le hk⟩ * C, s', q', (hcliff _).mul hC, fun φ ↦ ?_⟩
    have hpure_eq :
        purePauliProd s' q' φ k (Nat.le_of_succ_le hk) =
          purePauliProd s q φ k (Nat.le_of_succ_le hk) := by
      have hrec : ∀ (r : ℕ) (hr : r ≤ m), r ≤ k →
          purePauliProd s' q' φ r hr = purePauliProd s q φ r hr := by
        intro r
        induction r with
        | zero => intro _ _; rfl
        | succ r ih =>
          intro hr hle
          have hne : (⟨r, hr⟩ : Fin m) ≠ ⟨k, hk⟩ := by
            intro h
            have hv : r = k := congrArg Fin.val h
            omega
          change pauliRotation (hermitianPauli (q' ⟨r, hr⟩)) (signVal (s' ⟨r, hr⟩) * φ ⟨r, hr⟩) *
              purePauliProd s' q' φ r (Nat.le_of_succ_le hr) =
            pauliRotation (hermitianPauli (q ⟨r, hr⟩)) (signVal (s ⟨r, hr⟩) * φ ⟨r, hr⟩) *
              purePauliProd s q φ r (Nat.le_of_succ_le hr)
          simp only [s', q', Function.update_of_ne hne]
          rw [ih (Nat.le_of_succ_le hr) (by omega)]
      exact hrec k (Nat.le_of_succ_le hk) le_rfl
    have hC_mul : C * Cᴴ = 1 := by
      simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hC.mem_unitaryGroup
    have hrot :
        pauliRotation (hermitianPauli (gen ⟨k, hk⟩)) (φ ⟨k, hk⟩) * C =
          C * pauliRotation (hermitianPauli qk) (signVal sk * φ ⟨k, hk⟩) := by
      have hconj := pauliRotation_conj_unitary hC.conjTranspose.mem_unitaryGroup (φ ⟨k, hk⟩)
        (P := hermitianPauli (gen ⟨k, hk⟩))
      rw [Matrix.conjTranspose_conjTranspose, hqk, pauliRotation_signVal_smul] at hconj
      calc
        pauliRotation (hermitianPauli (gen ⟨k, hk⟩)) (φ ⟨k, hk⟩) * C
          = (C * Cᴴ) * pauliRotation (hermitianPauli (gen ⟨k, hk⟩)) (φ ⟨k, hk⟩) * C := by
            rw [hC_mul, Matrix.one_mul]
        _ = C * (Cᴴ * pauliRotation (hermitianPauli (gen ⟨k, hk⟩)) (φ ⟨k, hk⟩) * C) := by
            simp only [Matrix.mul_assoc]
        _ = C * pauliRotation (hermitianPauli qk) (signVal sk * φ ⟨k, hk⟩) := by rw [hconj]
    change cliff ⟨k + 1, Nat.lt_succ_of_le hk⟩ *
        pauliRotation (hermitianPauli (gen ⟨k, hk⟩)) (φ ⟨k, hk⟩) *
        cliffordLayerProd cliff gen φ k (Nat.le_of_succ_le hk) =
      cliff ⟨k + 1, Nat.lt_succ_of_le hk⟩ * C *
        (pauliRotation (hermitianPauli (q' ⟨k, hk⟩)) (signVal (s' ⟨k, hk⟩) * φ ⟨k, hk⟩) *
          purePauliProd s' q' φ k (Nat.le_of_succ_le hk))
    rw [hEq φ, hpure_eq]
    simp only [s', q', Function.update_self]
    calc
      cliff ⟨k + 1, Nat.lt_succ_of_le hk⟩ *
          pauliRotation (hermitianPauli (gen ⟨k, hk⟩)) (φ ⟨k, hk⟩) *
          (C * purePauliProd s q φ k (Nat.le_of_succ_le hk))
        = cliff ⟨k + 1, Nat.lt_succ_of_le hk⟩ *
            (pauliRotation (hermitianPauli (gen ⟨k, hk⟩)) (φ ⟨k, hk⟩) * C) *
            purePauliProd s q φ k (Nat.le_of_succ_le hk) := by simp only [Matrix.mul_assoc]
      _ = cliff ⟨k + 1, Nat.lt_succ_of_le hk⟩ *
            (C * pauliRotation (hermitianPauli qk) (signVal sk * φ ⟨k, hk⟩)) *
            purePauliProd s q φ k (Nat.le_of_succ_le hk) := by rw [hrot]
      _ = cliff ⟨k + 1, Nat.lt_succ_of_le hk⟩ * C *
            (pauliRotation (hermitianPauli qk) (signVal sk * φ ⟨k, hk⟩) *
              purePauliProd s q φ k (Nat.le_of_succ_le hk)) := by simp only [Matrix.mul_assoc]

/-! ### Appendix A.3: Constant-or-zero-mean dichotomy for single Pauli strings -/

private theorem purePauliProd_conj_const_or_osc {n m : ℕ}
    (s : Fin m → Bool) (q : Fin m → PauliLabel n) :
    ∀ (k : ℕ) (hk : k ≤ m) (p : PauliLabel n),
      (∀ φ : Fin m → ℝ,
        (purePauliProd s q φ k hk)ᴴ * hermitianPauli p * purePauliProd s q φ k hk =
          hermitianPauli p) ∨
      ∃ (r : Fin m) (A B : (Fin m → ℝ) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
        (∀ φ t, A (Function.update φ r t) = A φ) ∧
        (∀ φ t, B (Function.update φ r t) = B φ) ∧
        ∀ φ : Fin m → ℝ,
          (purePauliProd s q φ k hk)ᴴ * hermitianPauli p * purePauliProd s q φ k hk =
            (Real.cos (φ r) : ℂ) • A φ + (Real.sin (φ r) : ℂ) • B φ
  | 0, _, p => Or.inl fun _ ↦ by simp [purePauliProd]
  | k + 1, hk, p => by
    have hk' : k ≤ m := Nat.le_of_succ_le hk
    by_cases hcomm : sympInner (q ⟨k, hk⟩) p = false
    · have hc : hermitianPauli (q ⟨k, hk⟩) * hermitianPauli p =
          hermitianPauli p * hermitianPauli (q ⟨k, hk⟩) := by
        rw [hermitianPauli_mul_comm_or_anticomm, hcomm, signVal_false, Complex.ofReal_one,
          one_smul]
      have hstep : ∀ φ : Fin m → ℝ,
          (purePauliProd s q φ (k + 1) hk)ᴴ * hermitianPauli p *
              purePauliProd s q φ (k + 1) hk =
            (purePauliProd s q φ k hk')ᴴ * hermitianPauli p * purePauliProd s q φ k hk' := by
        intro φ
        change (pauliRotation (hermitianPauli (q ⟨k, hk⟩)) (signVal (s ⟨k, hk⟩) * φ ⟨k, hk⟩) *
              purePauliProd s q φ k hk')ᴴ * hermitianPauli p *
            (pauliRotation (hermitianPauli (q ⟨k, hk⟩)) (signVal (s ⟨k, hk⟩) * φ ⟨k, hk⟩) *
              purePauliProd s q φ k hk') = _
        rw [conjTranspose_mul]
        calc
          (purePauliProd s q φ k hk')ᴴ *
              (pauliRotation (hermitianPauli (q ⟨k, hk⟩)) (signVal (s ⟨k, hk⟩) * φ ⟨k, hk⟩))ᴴ *
              hermitianPauli p *
              (pauliRotation (hermitianPauli (q ⟨k, hk⟩)) (signVal (s ⟨k, hk⟩) * φ ⟨k, hk⟩) *
                purePauliProd s q φ k hk')
            = (purePauliProd s q φ k hk')ᴴ *
                ((pauliRotation (hermitianPauli (q ⟨k, hk⟩))
                    (signVal (s ⟨k, hk⟩) * φ ⟨k, hk⟩))ᴴ *
                  hermitianPauli p *
                  pauliRotation (hermitianPauli (q ⟨k, hk⟩))
                    (signVal (s ⟨k, hk⟩) * φ ⟨k, hk⟩)) *
                purePauliProd s q φ k hk' := by simp only [Matrix.mul_assoc]
          _ = (purePauliProd s q φ k hk')ᴴ * hermitianPauli p * purePauliProd s q φ k hk' := by
              rw [pauliRotation_conj_of_commute (hermitianPauli_isHermitian _)
                (hermitianPauli_mul_self _) hc]
      rcases purePauliProd_conj_const_or_osc s q k hk' p with hconst | ⟨r, A, B, hA, hB, hAB⟩
      · exact Or.inl fun φ ↦ by rw [hstep φ, hconst φ]
      · exact Or.inr ⟨r, A, B, hA, hB, fun φ ↦ by rw [hstep φ, hAB φ]⟩
    · have hanti_bool : sympInner (q ⟨k, hk⟩) p = true :=
        Bool.eq_true_of_not_eq_false hcomm
      have hanti : hermitianPauli (q ⟨k, hk⟩) * hermitianPauli p =
          -(hermitianPauli p * hermitianPauli (q ⟨k, hk⟩)) := by
        rw [hermitianPauli_mul_comm_or_anticomm, hanti_bool, signVal_true, Complex.ofReal_neg,
          Complex.ofReal_one, neg_one_smul]
      rcases I_smul_hermitianPauli_mul_of_anticommute hanti_bool with ⟨s', hs'⟩
      let r : Fin m := ⟨k, hk⟩
      let A : (Fin m → ℝ) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
        fun φ ↦ (purePauliProd s q φ k hk')ᴴ * hermitianPauli p * purePauliProd s q φ k hk'
      let B : (Fin m → ℝ) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
        fun φ ↦
          ((signVal (s r) * signVal s' : ℝ) : ℂ) •
            ((purePauliProd s q φ k hk')ᴴ *
              hermitianPauli ((q r).1 + p.1, (q r).2 + p.2) * purePauliProd s q φ k hk')
      have hpure_upd : ∀ φ t,
          purePauliProd s q (Function.update φ r t) k hk' = purePauliProd s q φ k hk' := by
        intro φ t
        refine purePauliProd_congr s q hk' fun j hj ↦ ?_
        have hne : j ≠ r := by
          intro h; subst h; exact Nat.lt_irrefl k hj
        exact Function.update_of_ne hne t φ
      refine Or.inr ⟨r, A, B, fun φ t ↦ by simp [A, hpure_upd],
        fun φ t ↦ by simp [B, hpure_upd], fun φ ↦ ?_⟩
      change (pauliRotation (hermitianPauli (q r)) (signVal (s r) * φ r) *
            purePauliProd s q φ k hk')ᴴ * hermitianPauli p *
          (pauliRotation (hermitianPauli (q r)) (signVal (s r) * φ r) *
            purePauliProd s q φ k hk') = _
      rw [conjTranspose_mul]
      have hcos_sign : Real.cos (signVal (s r) * φ r) = Real.cos (φ r) := by
        cases s r <;> simp
      have hsin_sign : Real.sin (signVal (s r) * φ r) = signVal (s r) * Real.sin (φ r) := by
        cases s r <;> simp
      calc
        (purePauliProd s q φ k hk')ᴴ *
            (pauliRotation (hermitianPauli (q r)) (signVal (s r) * φ r))ᴴ *
            hermitianPauli p *
            (pauliRotation (hermitianPauli (q r)) (signVal (s r) * φ r) *
              purePauliProd s q φ k hk')
          = (purePauliProd s q φ k hk')ᴴ *
              ((pauliRotation (hermitianPauli (q r)) (signVal (s r) * φ r))ᴴ *
                hermitianPauli p *
                pauliRotation (hermitianPauli (q r)) (signVal (s r) * φ r)) *
              purePauliProd s q φ k hk' := by simp only [Matrix.mul_assoc]
        _ = (purePauliProd s q φ k hk')ᴴ *
              ((Real.cos (signVal (s r) * φ r) : ℂ) • hermitianPauli p +
                (Real.sin (signVal (s r) * φ r) : ℂ) •
                  ((signVal s' : ℂ) • hermitianPauli ((q r).1 + p.1, (q r).2 + p.2))) *
              purePauliProd s q φ k hk' := by
            rw [pauliRotation_conj_of_anticommute (hermitianPauli_isHermitian _)
              (hermitianPauli_mul_self _) hanti, hs']
        _ = (Real.cos (φ r) : ℂ) • A φ + (Real.sin (φ r) : ℂ) • B φ := by
            rw [hcos_sign, hsin_sign]
            simp only [A, B, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
              smul_smul, Complex.ofReal_mul]
            congr 2
            ring

/-- **Appendix A.3:** for any `CliffordCircuit`, initial matrix `ρ`, and
Hermitian Pauli string `p`, the expectation value `L_p(φ) = expectVal ρ (c.unitary φ) P` is
either identically constant in `φ` or has uniform expectation zero over `[0, 2π]^m`. -/
theorem singlePauli_const_or_mean_zero {n m : ℕ} (c : CliffordCircuit n m)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (p : PauliLabel n) :
    (∀ φ ψ : Fin m → ℝ,
      expectVal ρ (c.unitary φ) (hermitianPauli p) =
        expectVal ρ (c.unitary ψ) (hermitianPauli p)) ∨
    ∫ φ, expectVal ρ (c.unitary φ) (hermitianPauli p) ∂uniformAnglePiMeasure (Fin m) = 0 := by
  rcases cliffordLayerProd_commute_left c.clifford c.clifford_mem c.generator m le_rfl with
    ⟨C, s, q, hC, hEq⟩
  rcases hC.conj_pauli p with ⟨s₀, p₀, hp₀⟩
  have hrew : ∀ φ : Fin m → ℝ,
      expectVal ρ (c.unitary φ) (hermitianPauli p) =
        signVal s₀ *
          (ρ * ((purePauliProd s q φ m le_rfl)ᴴ * hermitianPauli p₀ *
            purePauliProd s q φ m le_rfl)).trace.re := by
    intro φ
    rw [expectVal_eq_re_trace, CliffordCircuit.unitary, hEq φ, conjTranspose_mul]
    have hmat :
        ρ * ((purePauliProd s q φ m le_rfl)ᴴ * Cᴴ) * hermitianPauli p *
            (C * purePauliProd s q φ m le_rfl) =
          (signVal s₀ : ℂ) •
            (ρ * ((purePauliProd s q φ m le_rfl)ᴴ * hermitianPauli p₀ *
              purePauliProd s q φ m le_rfl)) := by
      calc
        ρ * ((purePauliProd s q φ m le_rfl)ᴴ * Cᴴ) * hermitianPauli p *
            (C * purePauliProd s q φ m le_rfl)
          = ρ * ((purePauliProd s q φ m le_rfl)ᴴ * (Cᴴ * hermitianPauli p * C) *
              purePauliProd s q φ m le_rfl) := by simp only [Matrix.mul_assoc]
        _ = ρ * ((purePauliProd s q φ m le_rfl)ᴴ * ((signVal s₀ : ℂ) • hermitianPauli p₀) *
              purePauliProd s q φ m le_rfl) := by rw [hp₀]
        _ = (signVal s₀ : ℂ) •
              (ρ * ((purePauliProd s q φ m le_rfl)ᴴ * hermitianPauli p₀ *
                purePauliProd s q φ m le_rfl)) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul]
    rw [hmat, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  rcases purePauliProd_conj_const_or_osc s q m le_rfl p₀ with hconst | ⟨r, A, B, hA, hB, hAB⟩
  · left
    intro φ ψ
    rw [hrew φ, hrew ψ, hconst φ, hconst ψ]
  · right
    let F : (Fin m → ℝ) → ℝ := fun φ ↦ expectVal ρ (c.unitary φ) (hermitianPauli p)
    have hF_deg : IsTrigPolyDegOne F := c.expectVal_isTrigPolyDegOne ρ (hermitianPauli p)
    rw [integral_uniformAnglePiMeasure_update hF_deg.toDegTwo r]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun φ ↦ ?_)
    have hslice : ∀ t : ℝ,
        F (Function.update φ r t) =
          0 + (signVal s₀ * (ρ * A φ).trace.re) * Real.cos t +
            (signVal s₀ * (ρ * B φ).trace.re) * Real.sin t +
            0 * Real.cos (2 * t) + 0 * Real.sin (2 * t) := by
      intro t
      dsimp only [F]
      rw [hrew (Function.update φ r t), hAB (Function.update φ r t), hA φ t, hB φ t,
        Function.update_self]
      simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
        Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
    simp_rw [hslice]
    exact integral_uniformAngleMeasure_trigPolyDegTwo1D

/-- Corollary of Appendix A.3: if a single Pauli term has nonzero variance, its uniform mean is
strictly zero. -/
theorem singlePauli_mean_eq_zero_of_variance_ne_zero {n m : ℕ} (c : CliffordCircuit n m)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (p : PauliLabel n)
    (hvar : variance (fun φ : Fin m → ℝ ↦ expectVal ρ (c.unitary φ) (hermitianPauli p))
      (uniformAnglePiMeasure (Fin m)) ≠ 0) :
    ∫ φ, expectVal ρ (c.unitary φ) (hermitianPauli p) ∂uniformAnglePiMeasure (Fin m) = 0 := by
  rcases singlePauli_const_or_mean_zero c ρ p with hconst | hzero
  · exfalso
    apply hvar
    let val : ℝ := expectVal ρ (c.unitary 0) (hermitianPauli p)
    have heq : (fun φ : Fin m → ℝ ↦ expectVal ρ (c.unitary φ) (hermitianPauli p)) =
        fun _ ↦ val := funext fun φ ↦ hconst φ 0
    rw [heq, variance_eq_clifford_avg (isTrigPolyDegOne_const val)]
    simp [integral_const]
  · exact hzero

/-! ### Appendix A.4: Fourier expansion bound `≤ 2^m` terms -/

/-- Elementary trigonometric factor for Fourier monomials: `0 ↦ 1`, `1 ↦ cos`, `2 ↦ sin`. -/
noncomputable def trigFactor : Fin 3 → ℝ → ℝ
  | ⟨0, _⟩, _ => 1
  | ⟨1, _⟩, x => Real.cos x
  | ⟨2, _⟩, x => Real.sin x

@[simp] theorem trigFactor_zero (x : ℝ) : trigFactor 0 x = 1 := by rfl
@[simp] theorem trigFactor_one (x : ℝ) : trigFactor 1 x = Real.cos x := by rfl
@[simp] theorem trigFactor_two (x : ℝ) : trigFactor 2 x = Real.sin x := by rfl

private theorem purePauliProd_fourier_expansion {n m : ℕ}
    (s : Fin m → Bool) (q : Fin m → PauliLabel n) :
    ∀ (k : ℕ) (hk : k ≤ m) (p : PauliLabel n),
      ∃ (N : ℕ) (_ : N ≤ 2 ^ k)
        (coeff : Fin N → ℝ) (freq : Fin N → Fin m → Fin 3) (lab : Fin N → PauliLabel n),
        (∀ α (j : Fin m), k ≤ j.1 → freq α j = 0) ∧
        ∀ φ : Fin m → ℝ,
          (purePauliProd s q φ k hk)ᴴ * hermitianPauli p * purePauliProd s q φ k hk =
            ∑ α : Fin N,
              ((coeff α * ∏ j : Fin m, trigFactor (freq α j) (φ j)) : ℂ) •
                hermitianPauli (lab α)
  | 0, _, p => by
    refine ⟨1, by norm_num, fun _ ↦ 1, fun _ _ ↦ 0, fun _ ↦ p, fun _ _ _ ↦ rfl, fun φ ↦ ?_⟩
    simp [purePauliProd]
  | k + 1, hk, p => by
    have hk' : k ≤ m := Nat.le_of_succ_le hk
    by_cases hcomm : sympInner (q ⟨k, hk⟩) p = false
    · have hc : hermitianPauli (q ⟨k, hk⟩) * hermitianPauli p =
          hermitianPauli p * hermitianPauli (q ⟨k, hk⟩) := by
        rw [hermitianPauli_mul_comm_or_anticomm, hcomm, signVal_false, Complex.ofReal_one,
          one_smul]
      rcases purePauliProd_fourier_expansion s q k hk' p with
        ⟨N, hN, coeff, freq, lab, hsupp, hexp⟩
      refine ⟨N, hN.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)),
        coeff, freq, lab, fun α j hj ↦ hsupp α j (by omega), fun φ ↦ ?_⟩
      change (pauliRotation (hermitianPauli (q ⟨k, hk⟩)) (signVal (s ⟨k, hk⟩) * φ ⟨k, hk⟩) *
            purePauliProd s q φ k hk')ᴴ * hermitianPauli p *
          (pauliRotation (hermitianPauli (q ⟨k, hk⟩)) (signVal (s ⟨k, hk⟩) * φ ⟨k, hk⟩) *
            purePauliProd s q φ k hk') = _
      rw [conjTranspose_mul]
      calc
        (purePauliProd s q φ k hk')ᴴ *
            (pauliRotation (hermitianPauli (q ⟨k, hk⟩)) (signVal (s ⟨k, hk⟩) * φ ⟨k, hk⟩))ᴴ *
            hermitianPauli p *
            (pauliRotation (hermitianPauli (q ⟨k, hk⟩)) (signVal (s ⟨k, hk⟩) * φ ⟨k, hk⟩) *
              purePauliProd s q φ k hk')
          = (purePauliProd s q φ k hk')ᴴ *
              ((pauliRotation (hermitianPauli (q ⟨k, hk⟩))
                  (signVal (s ⟨k, hk⟩) * φ ⟨k, hk⟩))ᴴ *
                hermitianPauli p *
                pauliRotation (hermitianPauli (q ⟨k, hk⟩))
                  (signVal (s ⟨k, hk⟩) * φ ⟨k, hk⟩)) *
              purePauliProd s q φ k hk' := by simp only [Matrix.mul_assoc]
        _ = (purePauliProd s q φ k hk')ᴴ * hermitianPauli p * purePauliProd s q φ k hk' := by
            rw [pauliRotation_conj_of_commute (hermitianPauli_isHermitian _)
              (hermitianPauli_mul_self _) hc]
        _ = _ := hexp φ
    · have hanti_bool : sympInner (q ⟨k, hk⟩) p = true :=
        Bool.eq_true_of_not_eq_false hcomm
      have hanti : hermitianPauli (q ⟨k, hk⟩) * hermitianPauli p =
          -(hermitianPauli p * hermitianPauli (q ⟨k, hk⟩)) := by
        rw [hermitianPauli_mul_comm_or_anticomm, hanti_bool, signVal_true, Complex.ofReal_neg,
          Complex.ofReal_one, neg_one_smul]
      rcases I_smul_hermitianPauli_mul_of_anticommute hanti_bool with ⟨s', hs'⟩
      let r : Fin m := ⟨k, hk⟩
      let p' : PauliLabel n := ((q r).1 + p.1, (q r).2 + p.2)
      rcases purePauliProd_fourier_expansion s q k hk' p with
        ⟨N₁, hN₁, c₁, f₁, l₁, hsupp₁, hexp₁⟩
      rcases purePauliProd_fourier_expansion s q k hk' p' with
        ⟨N₂, hN₂, c₂, f₂, l₂, hsupp₂, hexp₂⟩
      let coeff : Fin (N₁ + N₂) → ℝ := Fin.addCases c₁ (fun β ↦ signVal (s r) * signVal s' * c₂ β)
      let freq : Fin (N₁ + N₂) → Fin m → Fin 3 :=
        Fin.addCases (fun α ↦ Function.update (f₁ α) r 1) (fun β ↦ Function.update (f₂ β) r 2)
      let lab : Fin (N₁ + N₂) → PauliLabel n := Fin.addCases l₁ l₂
      have hN : N₁ + N₂ ≤ 2 ^ (k + 1) := by
        rw [pow_succ]; omega
      refine ⟨N₁ + N₂, hN, coeff, freq, lab, ?_, fun φ ↦ ?_⟩
      · intro γ j hj
        have hne : j ≠ r := by
          intro h
          have hv : j.1 = k := congrArg Fin.val h
          omega
        refine Fin.addCases (motive := fun γ ↦ freq γ j = 0) ?_ ?_ γ
        · intro α
          simp only [freq, Fin.addCases_left, Function.update_of_ne hne]
          exact hsupp₁ α j (by omega)
        · intro β
          simp only [freq, Fin.addCases_right, Function.update_of_ne hne]
          exact hsupp₂ β j (by omega)
      · have hprod_upd : ∀ (f : Fin m → Fin 3) (v : Fin 3), f r = 0 →
            ∏ j : Fin m, trigFactor (Function.update f r v j) (φ j) =
              trigFactor v (φ r) * ∏ j : Fin m, trigFactor (f j) (φ j) := by
          intro f v hfr
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
            Function.update_self, hfr, trigFactor_zero, one_mul]
          congr 1
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        have hcos_sign : Real.cos (signVal (s r) * φ r) = Real.cos (φ r) := by
          cases s r <;> simp
        have hsin_sign : Real.sin (signVal (s r) * φ r) = signVal (s r) * Real.sin (φ r) := by
          cases s r <;> simp
        change (pauliRotation (hermitianPauli (q r)) (signVal (s r) * φ r) *
              purePauliProd s q φ k hk')ᴴ * hermitianPauli p *
            (pauliRotation (hermitianPauli (q r)) (signVal (s r) * φ r) *
              purePauliProd s q φ k hk') = _
        rw [conjTranspose_mul]
        have hstep :
            (purePauliProd s q φ k hk')ᴴ *
                (pauliRotation (hermitianPauli (q r)) (signVal (s r) * φ r))ᴴ *
                hermitianPauli p *
                (pauliRotation (hermitianPauli (q r)) (signVal (s r) * φ r) *
                  purePauliProd s q φ k hk') =
              (Real.cos (φ r) : ℂ) •
                  ((purePauliProd s q φ k hk')ᴴ * hermitianPauli p *
                    purePauliProd s q φ k hk') +
                ((signVal (s r) * signVal s' * Real.sin (φ r) : ℝ) : ℂ) •
                  ((purePauliProd s q φ k hk')ᴴ * hermitianPauli p' *
                    purePauliProd s q φ k hk') := by
          calc
            (purePauliProd s q φ k hk')ᴴ *
                (pauliRotation (hermitianPauli (q r)) (signVal (s r) * φ r))ᴴ *
                hermitianPauli p *
                (pauliRotation (hermitianPauli (q r)) (signVal (s r) * φ r) *
                  purePauliProd s q φ k hk')
              = (purePauliProd s q φ k hk')ᴴ *
                  ((pauliRotation (hermitianPauli (q r)) (signVal (s r) * φ r))ᴴ *
                    hermitianPauli p *
                    pauliRotation (hermitianPauli (q r)) (signVal (s r) * φ r)) *
                  purePauliProd s q φ k hk' := by simp only [Matrix.mul_assoc]
            _ = (purePauliProd s q φ k hk')ᴴ *
                  ((Real.cos (signVal (s r) * φ r) : ℂ) • hermitianPauli p +
                    (Real.sin (signVal (s r) * φ r) : ℂ) •
                      ((signVal s' : ℂ) • hermitianPauli p')) *
                  purePauliProd s q φ k hk' := by
                rw [pauliRotation_conj_of_anticommute (hermitianPauli_isHermitian _)
                  (hermitianPauli_mul_self _) hanti, hs']
            _ = _ := by
                rw [hcos_sign, hsin_sign]
                simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
                  smul_smul, Complex.ofReal_mul]
                congr 2
                ring
        rw [hstep, hexp₁ φ, hexp₂ φ, Fin.sum_univ_add, Finset.smul_sum, Finset.smul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun α _ ↦ ?_
          simp only [coeff, freq, lab, Fin.addCases_left, smul_smul,
            hprod_upd (f₁ α) 1 (hsupp₁ α r le_rfl), trigFactor_one, Complex.ofReal_mul]
          congr 1
          ring
        · refine Finset.sum_congr rfl fun β _ ↦ ?_
          simp only [coeff, freq, lab, Fin.addCases_right, smul_smul,
            hprod_upd (f₂ β) 2 (hsupp₂ β r le_rfl), trigFactor_two, Complex.ofReal_mul]
          congr 1
          ring

/-- **Appendix A.4:** for any `m`-parameter `CliffordCircuit`, initial
matrix `ρ`, and Pauli string `p`, the expectation value `φ ↦ expectVal ρ (c.unitary φ) P` has a
Fourier expansion as a sum of at most `2^m` product trigonometric monomials. -/
theorem singlePauli_fourier_term_count_le_two_pow {n m : ℕ} (c : CliffordCircuit n m)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (p : PauliLabel n) :
    ∃ (N : ℕ) (_ : N ≤ 2 ^ m) (coeff : Fin N → ℝ) (freq : Fin N → Fin m → Fin 3),
      ∀ φ : Fin m → ℝ,
        expectVal ρ (c.unitary φ) (hermitianPauli p) =
          ∑ α : Fin N, coeff α * ∏ j : Fin m, trigFactor (freq α j) (φ j) := by
  rcases cliffordLayerProd_commute_left c.clifford c.clifford_mem c.generator m le_rfl with
    ⟨C, s, q, hC, hEq⟩
  rcases hC.conj_pauli p with ⟨s₀, p₀, hp₀⟩
  rcases purePauliProd_fourier_expansion s q m le_rfl p₀ with
    ⟨N, hN, c₀, freq, lab, _, hexp⟩
  refine ⟨N, hN, fun α ↦ signVal s₀ * c₀ α * (ρ * hermitianPauli (lab α)).trace.re, freq, ?_⟩
  intro φ
  rw [expectVal_eq_re_trace, CliffordCircuit.unitary, hEq φ, conjTranspose_mul]
  have hmat :
      ρ * ((purePauliProd s q φ m le_rfl)ᴴ * Cᴴ) * hermitianPauli p *
          (C * purePauliProd s q φ m le_rfl) =
        (signVal s₀ : ℂ) •
          (ρ * ((purePauliProd s q φ m le_rfl)ᴴ * hermitianPauli p₀ *
            purePauliProd s q φ m le_rfl)) := by
    calc
      ρ * ((purePauliProd s q φ m le_rfl)ᴴ * Cᴴ) * hermitianPauli p *
          (C * purePauliProd s q φ m le_rfl)
        = ρ * ((purePauliProd s q φ m le_rfl)ᴴ * (Cᴴ * hermitianPauli p * C) *
            purePauliProd s q φ m le_rfl) := by simp only [Matrix.mul_assoc]
      _ = ρ * ((purePauliProd s q φ m le_rfl)ᴴ * ((signVal s₀ : ℂ) • hermitianPauli p₀) *
            purePauliProd s q φ m le_rfl) := by rw [hp₀]
      _ = (signVal s₀ : ℂ) •
            (ρ * ((purePauliProd s q φ m le_rfl)ᴴ * hermitianPauli p₀ *
              purePauliProd s q φ m le_rfl)) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul]
  rw [hmat, hexp φ, Matrix.mul_sum, Finset.smul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-! ### Coordinate splitting (`θ` fixed, `φ` free) for Theorem 2 -/

/-- Combines a fixed parameter assignment `θ : {k // k ∉ free} → ℝ` and a free parameter assignment
`φ : {k // k ∈ free} → ℝ` into a full parameter vector `Fin m → ℝ` (Section 3.2). -/
def mergeSplit {m : ℕ} (free : Finset (Fin m))
    (θ : {k : Fin m // k ∉ free} → ℝ) (φ : {k : Fin m // k ∈ free} → ℝ) : Fin m → ℝ :=
  fun k ↦ if h : k ∈ free then φ ⟨k, h⟩ else θ ⟨k, h⟩

/-- Evaluation of `mergeSplit` on a free coordinate. -/
@[simp] theorem mergeSplit_of_mem {m : ℕ} (free : Finset (Fin m))
    (θ : {k : Fin m // k ∉ free} → ℝ) (φ : {k : Fin m // k ∈ free} → ℝ)
    {k : Fin m} (hk : k ∈ free) :
    mergeSplit free θ φ k = φ ⟨k, hk⟩ := by
  simp [mergeSplit, hk]

/-- Evaluation of `mergeSplit` on a fixed coordinate. -/
@[simp] theorem mergeSplit_of_notMem {m : ℕ} (free : Finset (Fin m))
    (θ : {k : Fin m // k ∉ free} → ℝ) (φ : {k : Fin m // k ∈ free} → ℝ)
    {k : Fin m} (hk : k ∉ free) :
    mergeSplit free θ φ k = θ ⟨k, hk⟩ := by
  simp [mergeSplit, hk]

/-- Updating a free coordinate commutes with `mergeSplit`. -/
theorem mergeSplit_update_free {m : ℕ} (free : Finset (Fin m))
    (θ : {k : Fin m // k ∉ free} → ℝ) (φ : {k : Fin m // k ∈ free} → ℝ)
    (j : {k : Fin m // k ∈ free}) (t : ℝ) :
    mergeSplit free θ (Function.update φ j t) =
      Function.update (mergeSplit free θ φ) j.1 t := by
  ext k
  by_cases hkj : k = j.1
  · subst hkj
    simp [mergeSplit, j.2]
  · by_cases hk : k ∈ free
    · have hne : (⟨k, hk⟩ : {x : Fin m // x ∈ free}) ≠ j := fun h ↦ hkj (congrArg Subtype.val h)
      simp [mergeSplit, hk, hkj, hne]
    · simp [mergeSplit, hk, hkj]

/-- Updating a fixed coordinate commutes with `mergeSplit`. -/
theorem mergeSplit_update_fixed {m : ℕ} (free : Finset (Fin m))
    (θ : {k : Fin m // k ∉ free} → ℝ) (φ : {k : Fin m // k ∈ free} → ℝ)
    (j : {k : Fin m // k ∉ free}) (t : ℝ) :
    mergeSplit free (Function.update θ j t) φ =
      Function.update (mergeSplit free θ φ) j.1 t := by
  ext k
  by_cases hkj : k = j.1
  · subst hkj
    simp [mergeSplit, j.2]
  · by_cases hk : k ∈ free
    · simp [mergeSplit, hk, hkj]
    · have hne : (⟨k, hk⟩ : {x : Fin m // x ∉ free}) ≠ j := fun h ↦ hkj (congrArg Subtype.val h)
      simp [mergeSplit, hk, hkj, hne]

/-- Restricting a coordinatewise degree-1 trigonometric polynomial to the free coordinates yields a
coordinatewise degree-1 trigonometric polynomial. -/
theorem IsTrigPolyDegOne.restrictFree {m : ℕ} {F : (Fin m → ℝ) → ℝ}
    (hF : IsTrigPolyDegOne F) (free : Finset (Fin m)) (θ : {k : Fin m // k ∉ free} → ℝ) :
    IsTrigPolyDegOne (fun φ : {k : Fin m // k ∈ free} → ℝ ↦ F (mergeSplit free θ φ)) := by
  refine isTrigPolyDegOne_of_slice fun φ j ↦ ?_
  have heq : (fun t ↦ F (mergeSplit free θ (Function.update φ j t))) =
      fun t ↦ F (Function.update (mergeSplit free θ φ) j.1 t) := by
    ext t; rw [mergeSplit_update_free]
  rw [heq]
  exact hF.slice (mergeSplit free θ φ) j.1

/-- Merging a Clifford fixed assignment and a Clifford free assignment produces a full Clifford
parameter point. -/
theorem mergeSplit_cliffordPoint {m : ℕ} (free : Finset (Fin m))
    (a : {k : Fin m // k ∉ free} → Fin 4) (b : {k : Fin m // k ∈ free} → Fin 4) :
    mergeSplit free (cliffordPoint a) (cliffordPoint b) =
      cliffordPoint (fun k : Fin m ↦ if h : k ∈ free then b ⟨k, h⟩ else a ⟨k, h⟩) := by
  ext k
  by_cases hk : k ∈ free
  · simp [mergeSplit, cliffordPoint_apply, hk]
  · simp [mergeSplit, cliffordPoint_apply, hk]

end Papers.arxiv_2405_05332
