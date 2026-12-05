module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lila Cadi Tazi, David Muñoz Ramo, Alex J.
   W. Thom, "Shallow Quantum Scalar Products with Phase Information", arXiv:2411.19072 (v1),
   https://arxiv.org/abs/2411.19072v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.QuantumGates
public import Papers.arxiv_2411_19072.SingleQubitGates
public import Papers.arxiv_2411_19072.BipartiteRegisters
public import Papers.arxiv_2411_19072.RegisterSwaps
public import Papers.arxiv_2411_19072.SingleQubitLift

import PaperLib.LinearAlgebra.QuantumInformation.Basic

/-!
# Fredkin (CSWAP) Decomposition into 8 CNOTs and $8n$ / $16n$ Gate-Count Bounds

This module formalizes the concrete universal Clifford+$T$+$X$ circuit gate set (`CliffordTGate`,
`cliffordTCircuitUnitary`, `cliffordTCountCX`), the 6-CNOT Barenco / Nielsen–Chuang decomposition
of the Toffoli gate (`toffoliOp_eq_six_cnot_clifford_t`), the 8-CNOT decomposition of the
single-qubit Fredkin gate `qubitCSwap` (`qubitCSwap_eq_cnot_toffoli_cnot`,
`qubitCSwap_eq_eight_cnot_clifford_t`), the $8n$-CNOT decomposition of `cswap12 n`
(`cswap12_eq_cliffordTCircuit`, `cswap12CliffordTCircuit_countCX`), and the $16n$-CNOT
decomposition of the two CSWAP operations in the zero-control test
(`zeroControlSwaps_eq_cliffordTCircuit`, `zeroControlSwapsCliffordTCircuit_countCX`),
as cited in arXiv:2411.19072v1 (`main.tex`).

## Main declarations

- `Papers.arxiv_2411_19072.CliffordTGate`, `Papers.arxiv_2411_19072.cliffordTCircuitUnitary`,
  `Papers.arxiv_2411_19072.cliffordTCountCX`: concrete $\{\mathrm{CX}, H, T, T^\dagger, X\}$
  circuit language, unitary semantics, and exact CNOT gate counter.
- `Papers.arxiv_2411_19072.toffoliCliffordTCircuit`,
  `Papers.arxiv_2411_19072.toffoliOp_eq_six_cnot_clifford_t`: 6-CNOT Clifford+$T$
  decomposition of `toffoliOp`.
- `Papers.arxiv_2411_19072.qubitCSwap`,
  `Papers.arxiv_2411_19072.qubitCSwap_eq_cnot_toffoli_cnot`,
  `Papers.arxiv_2411_19072.qubitCSwap_eq_eight_cnot_clifford_t`,
  `Papers.arxiv_2411_19072.qubitCSwapCliffordTCircuit_countCX`: single-qubit Fredkin gate and
  its 8-CNOT decomposition.
- `Papers.arxiv_2411_19072.cswap12CliffordTCircuit`,
  `Papers.arxiv_2411_19072.cswap12_eq_cliffordTCircuit`,
  `Papers.arxiv_2411_19072.cswap12CliffordTCircuit_countCX`: decomposition of `cswap12 n` into
  $8n$ CNOTs (`main.tex:137, 406`).
- `Papers.arxiv_2411_19072.zeroControlSwapsCliffordTCircuit`,
  `Papers.arxiv_2411_19072.zeroControlSwaps_eq_cliffordTCircuit`,
  `Papers.arxiv_2411_19072.zeroControlSwapsCliffordTCircuit_countCX`: decomposition of the two
  controlled swaps of the zero-control test into $16n$ CNOTs (`main.tex:331-332`).

## Source correspondence

- `main.tex` (`arXiv:2411.19072v1`):
  - CSWAP decomposition into $8$ CNOTs per qubit pair ($8n$ total, `main.tex:137, 406`):
    `qubitCSwap_eq_cnot_toffoli_cnot`, `cswap12_eq_cliffordTCircuit`,
    `cswap12CliffordTCircuit_countCX`
  - Two CSWAPs of zero-control test decomposing into $16n$ CNOTs (`main.tex:331-332`):
    `zeroControlSwaps_eq_cliffordTCircuit`, `zeroControlSwapsCliffordTCircuit_countCX`

## Formalization Notes

None in this decomposition module.
-/

public section

namespace Papers.arxiv_2411_19072

open QuantumInformation
open scoped BigOperators InnerProductSpace ComplexOrder

section CliffordTCircuits

/-- Concrete universal gate set $\{\mathrm{CX}, H, T, T^\dagger, X\}$ on `n` qubits for exact
CNOT gate counting in CSWAP decompositions. -/
inductive CliffordTGate (n : ℕ) : Type
  | cx (c t : Fin n) (h : c ≠ t)
  | h (q : Fin n)
  | t (q : Fin n)
  | tDag (q : Fin n)
  | x (q : Fin n)

/-- Unitary semantics of a single `CliffordTGate n` on `QubitSpace n`. -/
noncomputable def cliffordTGateUnitary {n : ℕ} :
    CliffordTGate n → (QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n)
  | .cx _ _ h => cnotOp h
  | .h q => applyAt q hadamardGate
  | .t q => applyAt q tGate
  | .tDag q => applyAt q tDagGate
  | .x q => applyAt q xGate

/-- Unitary semantics of a list of `CliffordTGate n` gates applied in left-to-right circuit
order. -/
noncomputable def cliffordTCircuitUnitary {n : ℕ} :
    List (CliffordTGate n) → (QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n)
  | [] => LinearIsometryEquiv.refl ℂ (QubitSpace n)
  | g :: gs => (cliffordTGateUnitary g).trans (cliffordTCircuitUnitary gs)

/-- Evaluation of `cliffordTCircuitUnitary` on empty list. -/
@[simp] lemma cliffordTCircuitUnitary_nil (n : ℕ) :
    cliffordTCircuitUnitary ([] : List (CliffordTGate n)) =
      LinearIsometryEquiv.refl ℂ (QubitSpace n) := by
  rfl

/-- Evaluation of `cliffordTCircuitUnitary` on cons. -/
@[simp] lemma cliffordTCircuitUnitary_cons {n : ℕ} (g : CliffordTGate n)
    (gs : List (CliffordTGate n)) :
    cliffordTCircuitUnitary (g :: gs) =
      (cliffordTGateUnitary g).trans (cliffordTCircuitUnitary gs) := by
  rfl

/-- Composition law for `cliffordTCircuitUnitary` under list append. -/
@[simp] lemma cliffordTCircuitUnitary_append {n : ℕ} (gs₁ gs₂ : List (CliffordTGate n)) :
    cliffordTCircuitUnitary (gs₁ ++ gs₂) =
      (cliffordTCircuitUnitary gs₁).trans (cliffordTCircuitUnitary gs₂) := by
  induction gs₁ with
  | nil =>
    refine LinearIsometryEquiv.ext fun ψ ↦ ?_
    simp
  | cons g gs ih =>
    rw [List.cons_append, cliffordTCircuitUnitary_cons, ih, cliffordTCircuitUnitary_cons,
      LinearIsometryEquiv.trans_assoc]

/-- Exact CNOT (`cx`) gate count of a `CliffordTGate n` circuit. -/
def cliffordTCountCX {n : ℕ} : List (CliffordTGate n) → ℕ
  | [] => 0
  | .cx _ _ _ :: gs => cliffordTCountCX gs + 1
  | _ :: gs => cliffordTCountCX gs

/-- CNOT count of empty list. -/
@[simp] lemma cliffordTCountCX_nil (n : ℕ) :
    cliffordTCountCX ([] : List (CliffordTGate n)) = 0 := by
  rfl

/-- CNOT count adds under list append. -/
@[simp] lemma cliffordTCountCX_append {n : ℕ} (gs₁ gs₂ : List (CliffordTGate n)) :
    cliffordTCountCX (gs₁ ++ gs₂) = cliffordTCountCX gs₁ + cliffordTCountCX gs₂ := by
  induction gs₁ with
  | nil => simp
  | cons g gs ih =>
    cases g <;> simp [cliffordTCountCX, ih]; omega

end CliffordTCircuits

section SixCNOTToffoli

/-- Standard 6-CNOT Barenco / Nielsen–Chuang Clifford+$T$ circuit implementing `toffoliOp h₁ h₂`
when controls `c₁ ≠ c₂` and target `t` are pairwise distinct. -/
def toffoliCliffordTCircuit {n : ℕ} {c₁ c₂ t : Fin n}
    (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t) (h₁₂ : c₁ ≠ c₂) : List (CliffordTGate n) :=
  [ .h t
  , .cx c₂ t h₂
  , .tDag t
  , .cx c₁ t h₁
  , .t t
  , .cx c₂ t h₂
  , .tDag t
  , .cx c₁ t h₁
  , .t c₂
  , .t t
  , .cx c₁ c₂ h₁₂
  , .h t
  , .t c₁
  , .tDag c₂
  , .cx c₁ c₂ h₁₂
  ]

/-- The Nielsen–Chuang Toffoli circuit uses exactly $6$ CNOT gates. -/
@[simp] lemma toffoliCliffordTCircuit_countCX {n : ℕ} {c₁ c₂ t : Fin n}
    (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t) (h₁₂ : c₁ ≠ c₂) :
    cliffordTCountCX (toffoliCliffordTCircuit h₁ h₂ h₁₂) = 6 := by
  unfold toffoliCliffordTCircuit cliffordTCountCX
  rfl

private def bits3 {n : ℕ} (c₁ c₂ t : Fin n) (x₀ : Fin n → Bool) (a b c : Bool) :
    Fin n → Bool :=
  Function.update (Function.update (Function.update x₀ c₁ a) c₂ b) t c

private lemma bits3_c₁ {n : ℕ} {c₁ c₂ t : Fin n} (h₁ : c₁ ≠ t) (h₁₂ : c₁ ≠ c₂)
    (x₀ : Fin n → Bool) (a b c : Bool) : bits3 c₁ c₂ t x₀ a b c c₁ = a := by
  unfold bits3; simp [h₁, h₁₂]

private lemma bits3_c₂ {n : ℕ} {c₁ c₂ t : Fin n} (h₂ : c₂ ≠ t)
    (x₀ : Fin n → Bool) (a b c : Bool) : bits3 c₁ c₂ t x₀ a b c c₂ = b := by
  unfold bits3; simp [h₂]

private lemma bits3_t {n : ℕ} {c₁ c₂ t : Fin n} (x₀ : Fin n → Bool) (a b c : Bool) :
    bits3 c₁ c₂ t x₀ a b c t = c := by
  unfold bits3; simp

private lemma bits3_update_t {n : ℕ} {c₁ c₂ t : Fin n} (x₀ : Fin n → Bool) (a b c d : Bool) :
    Function.update (bits3 c₁ c₂ t x₀ a b c) t d = bits3 c₁ c₂ t x₀ a b d := by
  unfold bits3; ext j; by_cases hj : j = t <;> simp [hj]

private lemma bitFlip_t_bits3 {n : ℕ} {c₁ c₂ t : Fin n} (x₀ : Fin n → Bool) (a b c : Bool) :
    bitFlip t (bits3 c₁ c₂ t x₀ a b c) = bits3 c₁ c₂ t x₀ a b (!c) := by
  unfold bits3
  ext j
  rw [bitFlip_apply]
  by_cases hj : j = t
  · subst hj; simp
  · simp [hj]

private lemma bitFlip_c₂_bits3 {n : ℕ} {c₁ c₂ t : Fin n} (h₂ : c₂ ≠ t)
    (x₀ : Fin n → Bool) (a b c : Bool) :
    bitFlip c₂ (bits3 c₁ c₂ t x₀ a b c) = bits3 c₁ c₂ t x₀ a (!b) c := by
  unfold bits3
  ext j
  rw [bitFlip_apply]
  by_cases hjt : j = t
  · subst hjt; simp [h₂, Ne.symm h₂]
  · by_cases hj2 : j = c₂
    · subst hj2; simp [hjt]
    · simp [hjt, hj2]

private lemma bits3_of_eval {n : ℕ} (c₁ c₂ t : Fin n) (x : Fin n → Bool) :
    x = bits3 c₁ c₂ t x (x c₁) (x c₂) (x t) := by
  unfold bits3
  simp

private lemma applyAt_hadamard_bits3_t {n : ℕ} (c₁ c₂ t : Fin n) (x₀ : Fin n → Bool)
    (a b c : Bool) :
    applyAt t hadamardGate (ket (bits3 c₁ c₂ t x₀ a b c)) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
        (ket (bits3 c₁ c₂ t x₀ a b false) +
          (if c then (-1 : ℂ) else 1) • ket (bits3 c₁ c₂ t x₀ a b true)) := by
  rw [applyAt_hadamard_ket, bits3_t, bits3_update_t, bits3_update_t]

private lemma applyAt_tGate_bits3_t {n : ℕ} (c₁ c₂ t : Fin n) (x₀ : Fin n → Bool)
    (a b c : Bool) :
    applyAt t tGate (ket (bits3 c₁ c₂ t x₀ a b c)) =
      (if c then tPhase else 1) • ket (bits3 c₁ c₂ t x₀ a b c) := by
  rw [applyAt_tGate_ket, bits3_t]

private lemma applyAt_tDagGate_bits3_t {n : ℕ} (c₁ c₂ t : Fin n) (x₀ : Fin n → Bool)
    (a b c : Bool) :
    applyAt t tDagGate (ket (bits3 c₁ c₂ t x₀ a b c)) =
      (if c then starRingEnd ℂ tPhase else 1) • ket (bits3 c₁ c₂ t x₀ a b c) := by
  rw [applyAt_tDagGate_ket, bits3_t]

private lemma applyAt_tGate_bits3_c₂ {n : ℕ} {c₁ c₂ t : Fin n} (h₂ : c₂ ≠ t)
    (x₀ : Fin n → Bool) (a b c : Bool) :
    applyAt c₂ tGate (ket (bits3 c₁ c₂ t x₀ a b c)) =
      (if b then tPhase else 1) • ket (bits3 c₁ c₂ t x₀ a b c) := by
  rw [applyAt_tGate_ket, bits3_c₂ h₂]

private lemma applyAt_tDagGate_bits3_c₂ {n : ℕ} {c₁ c₂ t : Fin n} (h₂ : c₂ ≠ t)
    (x₀ : Fin n → Bool) (a b c : Bool) :
    applyAt c₂ tDagGate (ket (bits3 c₁ c₂ t x₀ a b c)) =
      (if b then starRingEnd ℂ tPhase else 1) • ket (bits3 c₁ c₂ t x₀ a b c) := by
  rw [applyAt_tDagGate_ket, bits3_c₂ h₂]

private lemma applyAt_tGate_bits3_c₁ {n : ℕ} {c₁ c₂ t : Fin n} (h₁ : c₁ ≠ t) (h₁₂ : c₁ ≠ c₂)
    (x₀ : Fin n → Bool) (a b c : Bool) :
    applyAt c₁ tGate (ket (bits3 c₁ c₂ t x₀ a b c)) =
      (if a then tPhase else 1) • ket (bits3 c₁ c₂ t x₀ a b c) := by
  rw [applyAt_tGate_ket, bits3_c₁ h₁ h₁₂]

private lemma cnotOp_bits3_c₂_t {n : ℕ} {c₁ c₂ t : Fin n} (h₂ : c₂ ≠ t)
    (x₀ : Fin n → Bool) (a b c : Bool) :
    cnotOp h₂ (ket (bits3 c₁ c₂ t x₀ a b c)) =
      ket (bits3 c₁ c₂ t x₀ a b (if b then !c else c)) := by
  rw [cnotOp_ket, bits3_c₂ h₂, bitFlip_t_bits3]
  cases b <;> rfl

private lemma cnotOp_bits3_c₁_t {n : ℕ} {c₁ c₂ t : Fin n} (h₁ : c₁ ≠ t) (h₁₂ : c₁ ≠ c₂)
    (x₀ : Fin n → Bool) (a b c : Bool) :
    cnotOp h₁ (ket (bits3 c₁ c₂ t x₀ a b c)) =
      ket (bits3 c₁ c₂ t x₀ a b (if a then !c else c)) := by
  rw [cnotOp_ket, bits3_c₁ h₁ h₁₂, bitFlip_t_bits3]
  cases a <;> rfl

private lemma cnotOp_bits3_c₁_c₂ {n : ℕ} {c₁ c₂ t : Fin n} (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t)
    (h₁₂ : c₁ ≠ c₂) (x₀ : Fin n → Bool) (a b c : Bool) :
    cnotOp h₁₂ (ket (bits3 c₁ c₂ t x₀ a b c)) =
      ket (bits3 c₁ c₂ t x₀ a (if a then !b else b) c) := by
  rw [cnotOp_ket, bits3_c₁ h₁ h₁₂, bitFlip_c₂_bits3 h₂]
  cases a <;> rfl

private lemma cnotOp_bits3_t_c₂ {n : ℕ} {c₁ c₂ t : Fin n} (h₂ : c₂ ≠ t)
    (x₀ : Fin n → Bool) (a b c : Bool) :
    cnotOp h₂.symm (ket (bits3 c₁ c₂ t x₀ a b c)) =
      ket (bits3 c₁ c₂ t x₀ a (if c then !b else b) c) := by
  rw [cnotOp_ket, bits3_t, bitFlip_c₂_bits3 h₂]
  cases c <;> rfl

private lemma toffoliOp_bits3 {n : ℕ} {c₁ c₂ t : Fin n} (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t)
    (h₁₂ : c₁ ≠ c₂) (x₀ : Fin n → Bool) (a b c : Bool) :
    toffoliOp h₁ h₂ (ket (bits3 c₁ c₂ t x₀ a b c)) =
      ket (bits3 c₁ c₂ t x₀ a b (if a && b then !c else c)) := by
  rw [toffoliOp_ket, bits3_c₁ h₁ h₁₂, bits3_c₂ h₂, bitFlip_t_bits3]
  cases a && b <;> rfl

private lemma tPhase_conj_eq_neg_I_mul :
    starRingEnd ℂ tPhase = -Complex.I * tPhase := by
  calc starRingEnd ℂ tPhase
      = (-Complex.I * Complex.I) * starRingEnd ℂ tPhase := by
          rw [neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    _ = -Complex.I * (tPhase ^ 2 * starRingEnd ℂ tPhase) := by
          rw [tPhase_sq]; ring
    _ = -Complex.I * (tPhase * (tPhase * starRingEnd ℂ tPhase)) := by ring
    _ = -Complex.I * tPhase := by rw [tPhase_mul_conj, mul_one]

private lemma tPhase_pow3_eq : tPhase ^ 3 = Complex.I * tPhase := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, tPhase_sq]

private lemma tPhase_pow4_eq : tPhase ^ 4 = -1 := by
  calc tPhase ^ 4 = (tPhase ^ 2) ^ 2 := by ring
    _ = Complex.I ^ 2 := by rw [tPhase_sq]
    _ = -1 := Complex.I_sq

private lemma tPhase_pow5_eq : tPhase ^ 5 = -tPhase := by
  rw [show (5 : ℕ) = 4 + 1 from rfl, pow_succ, tPhase_pow4_eq, neg_one_mul]

private lemma inv_sqrt2_sq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
  rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

private lemma I_pow_three : Complex.I ^ 3 = -Complex.I := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, Complex.I_sq]; ring

private lemma bits3_false_ne_true {n : ℕ} {c₁ c₂ t : Fin n} (x₀ : Fin n → Bool) (a b : Bool) :
    bits3 c₁ c₂ t x₀ a b false ≠ bits3 c₁ c₂ t x₀ a b true := by
  intro h
  have h1 := congr_fun h t
  simp [bits3_t] at h1

private def toffoliPrefix {n : ℕ} {c₁ c₂ t : Fin n}
    (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t) : List (CliffordTGate n) :=
  [ .h t
  , .cx c₂ t h₂
  , .tDag t
  , .cx c₁ t h₁
  , .t t
  , .cx c₂ t h₂
  , .tDag t
  , .cx c₁ t h₁
  , .t c₂
  , .t t
  ]

private def toffoliSuffix {n : ℕ} {c₁ c₂ : Fin n} (t : Fin n)
    (h₁₂ : c₁ ≠ c₂) : List (CliffordTGate n) :=
  [ .cx c₁ c₂ h₁₂
  , .h t
  , .t c₁
  , .tDag c₂
  , .cx c₁ c₂ h₁₂
  ]

private lemma toffoliCliffordTCircuit_eq_append {n : ℕ} {c₁ c₂ t : Fin n}
    (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t) (h₁₂ : c₁ ≠ c₂) :
    toffoliCliffordTCircuit h₁ h₂ h₁₂ = toffoliPrefix h₁ h₂ ++ toffoliSuffix t h₁₂ := by
  rfl

private lemma toffoliPrefix_bits3 {n : ℕ} {c₁ c₂ t : Fin n} (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t)
    (h₁₂ : c₁ ≠ c₂) (x₀ : Fin n → Bool) (a b c : Bool) :
    cliffordTCircuitUnitary (toffoliPrefix h₁ h₂) (ket (bits3 c₁ c₂ t x₀ a b c)) =
      match a, b with
      | false, false => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
          (ket (bits3 c₁ c₂ t x₀ false false false) +
            (if c then (-1 : ℂ) else 1) • ket (bits3 c₁ c₂ t x₀ false false true))
      | false, true => (tPhase * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) •
          (ket (bits3 c₁ c₂ t x₀ false true false) +
            (if c then (-1 : ℂ) else 1) • ket (bits3 c₁ c₂ t x₀ false true true))
      | true, false => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
          (ket (bits3 c₁ c₂ t x₀ true false false) +
            (if c then (-1 : ℂ) else 1) • ket (bits3 c₁ c₂ t x₀ true false true))
      | true, true => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
          (starRingEnd ℂ tPhase • ket (bits3 c₁ c₂ t x₀ true true false) +
            ((if c then (1 : ℂ) else -1) * starRingEnd ℂ tPhase) •
              ket (bits3 c₁ c₂ t x₀ true true true)) := by
  ext y
  have hne := bits3_false_ne_true (c₁ := c₁) (c₂ := c₂) (t := t) x₀ a b
  by_cases hF : y = bits3 c₁ c₂ t x₀ a b false
  · by_cases hT : y = bits3 c₁ c₂ t x₀ a b true
    · exact absurd (hF.symm.trans hT) hne
    · subst hF
      dsimp only [toffoliPrefix, cliffordTCircuitUnitary, cliffordTGateUnitary,
        LinearIsometryEquiv.trans_apply]
      cases a <;> cases b <;> cases c <;>
        simp only [LinearIsometryEquiv.coe_refl, id_eq, applyAt_hadamard_bits3_t, map_smul,
          map_add, cnotOp_bits3_c₂_t h₂, cnotOp_bits3_c₁_t h₁ h₁₂, applyAt_tDagGate_bits3_t,
          applyAt_tGate_bits3_t, applyAt_tGate_bits3_c₂ h₂, Bool.false_eq_true, ↓reduceIte,
          Bool.not_false, Bool.not_true, smul_add, smul_smul, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, ket_apply, hne] <;>
        (repeat rw [tPhase_conj_eq_neg_I_mul]) <;>
        ring_nf <;>
        (repeat first
          | rw [tPhase_pow3_eq]
          | rw [tPhase_sq]) <;>
        ring_nf <;>
        (repeat first | rw [I_pow_three] | rw [Complex.I_sq]) <;>
        ring
  · by_cases hT : y = bits3 c₁ c₂ t x₀ a b true
    · subst hT
      dsimp only [toffoliPrefix, cliffordTCircuitUnitary, cliffordTGateUnitary,
        LinearIsometryEquiv.trans_apply]
      cases a <;> cases b <;> cases c <;>
        simp only [LinearIsometryEquiv.coe_refl, id_eq, applyAt_hadamard_bits3_t, map_smul,
          map_add, cnotOp_bits3_c₂_t h₂, cnotOp_bits3_c₁_t h₁ h₁₂, applyAt_tDagGate_bits3_t,
          applyAt_tGate_bits3_t, applyAt_tGate_bits3_c₂ h₂, Bool.false_eq_true, ↓reduceIte,
          Bool.not_false, Bool.not_true, smul_add, smul_smul, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, ket_apply, hne.symm] <;>
        (repeat rw [tPhase_conj_eq_neg_I_mul]) <;>
        ring_nf <;>
        (repeat first
          | rw [tPhase_pow4_eq]
          | rw [tPhase_pow3_eq]
          | rw [tPhase_sq]) <;>
        ring_nf <;>
        (repeat rw [Complex.I_sq]) <;>
        ring
    · dsimp only [toffoliPrefix, cliffordTCircuitUnitary, cliffordTGateUnitary,
        LinearIsometryEquiv.trans_apply]
      cases a <;> cases b <;> cases c
      all_goals
        simp only [LinearIsometryEquiv.coe_refl, id_eq, applyAt_hadamard_bits3_t, map_smul,
          map_add, cnotOp_bits3_c₂_t h₂, cnotOp_bits3_c₁_t h₁ h₁₂, applyAt_tDagGate_bits3_t,
          applyAt_tGate_bits3_t, applyAt_tGate_bits3_c₂ h₂, Bool.false_eq_true, ↓reduceIte,
          Bool.not_false, Bool.not_true, smul_add, smul_smul, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, ket_apply, hF, hT, mul_zero, add_zero]

/-- Correctness of the 6-CNOT Barenco / Nielsen–Chuang Clifford+$T$ decomposition of Toffoli. -/
theorem toffoliOp_eq_six_cnot_clifford_t {n : ℕ} {c₁ c₂ t : Fin n}
    (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t) (h₁₂ : c₁ ≠ c₂) :
    cliffordTCircuitUnitary (toffoliCliffordTCircuit h₁ h₂ h₁₂) = toffoliOp h₁ h₂ := by
  refine linearIsometryEquiv_eq_of_ket fun x ↦ ?_
  conv_lhs => rw [bits3_of_eval c₁ c₂ t x]
  conv_rhs => rw [bits3_of_eval c₁ c₂ t x]
  rw [toffoliCliffordTCircuit_eq_append, cliffordTCircuitUnitary_append,
    LinearIsometryEquiv.trans_apply, toffoliPrefix_bits3 h₁ h₂ h₁₂, toffoliOp_bits3 h₁ h₂ h₁₂]
  generalize x c₁ = a
  generalize x c₂ = b
  generalize x t = c
  ext y
  have hne := bits3_false_ne_true (c₁ := c₁) (c₂ := c₂) (t := t) x a b
  by_cases hF : y = bits3 c₁ c₂ t x a b false
  · by_cases hT : y = bits3 c₁ c₂ t x a b true
    · exact absurd (hF.symm.trans hT) hne
    · subst hF
      dsimp only [toffoliSuffix, cliffordTCircuitUnitary, cliffordTGateUnitary,
        LinearIsometryEquiv.trans_apply]
      cases a <;> cases b <;> cases c <;>
        simp only [LinearIsometryEquiv.coe_refl, id_eq, map_smul, map_add,
          cnotOp_bits3_c₁_c₂ h₁ h₂ h₁₂, applyAt_hadamard_bits3_t, applyAt_tGate_bits3_c₁ h₁ h₁₂,
          applyAt_tDagGate_bits3_c₂ h₂, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
          Bool.not_true, Bool.true_and, Bool.false_and, smul_add, smul_smul, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, ket_apply, hne] <;>
        (repeat rw [tPhase_conj_eq_neg_I_mul]) <;>
        ring_nf <;>
        (repeat first | rw [tPhase_sq] | rw [inv_sqrt2_sq]) <;>
        ring_nf <;>
        (repeat rw [Complex.I_sq]) <;>
        ring
  · by_cases hT : y = bits3 c₁ c₂ t x a b true
    · subst hT
      dsimp only [toffoliSuffix, cliffordTCircuitUnitary, cliffordTGateUnitary,
        LinearIsometryEquiv.trans_apply]
      cases a <;> cases b <;> cases c <;>
        simp only [LinearIsometryEquiv.coe_refl, id_eq, map_smul, map_add,
          cnotOp_bits3_c₁_c₂ h₁ h₂ h₁₂, applyAt_hadamard_bits3_t, applyAt_tGate_bits3_c₁ h₁ h₁₂,
          applyAt_tDagGate_bits3_c₂ h₂, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
          Bool.not_true, Bool.true_and, Bool.false_and, smul_add, smul_smul, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, ket_apply, hne.symm] <;>
        (repeat rw [tPhase_conj_eq_neg_I_mul]) <;>
        ring_nf <;>
        (repeat first | rw [tPhase_sq] | rw [inv_sqrt2_sq]) <;>
        ring_nf <;>
        (repeat rw [Complex.I_sq]) <;>
        ring
    · dsimp only [toffoliSuffix, cliffordTCircuitUnitary, cliffordTGateUnitary,
        LinearIsometryEquiv.trans_apply]
      cases a <;> cases b <;> cases c
      all_goals
        simp only [LinearIsometryEquiv.coe_refl, id_eq, map_smul, map_add,
          cnotOp_bits3_c₁_c₂ h₁ h₂ h₁₂, applyAt_hadamard_bits3_t, applyAt_tGate_bits3_c₁ h₁ h₁₂,
          applyAt_tDagGate_bits3_c₂ h₂, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
          Bool.not_true, Bool.true_and, Bool.false_and, smul_add, smul_smul, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, ket_apply, hF, hT, mul_zero, add_zero]

end SixCNOTToffoli

section FredkinEightCNOT

/-- Bitstring bijection for the single-qubit controlled swap (Fredkin gate) controlled on qubit `c`
and swapping qubits `t₁` and `t₂`. -/
def qubitSwapBitEquiv {n : ℕ} {c t₁ t₂ : Fin n} (hc₁ : c ≠ t₁) (hc₂ : c ≠ t₂) :
    (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun x := if x c then fun j ↦ x (Equiv.swap t₁ t₂ j) else x
  invFun x := if x c then fun j ↦ x (Equiv.swap t₁ t₂ j) else x
  left_inv x := by
    by_cases hx : x c = true
    · have hxc : (fun j ↦ x (Equiv.swap t₁ t₂ j)) c = true := by
        simpa [Equiv.swap_apply_of_ne_of_ne hc₁ hc₂] using hx
      ext j
      simp [hx, hxc]
    · simp [hx]
  right_inv x := by
    by_cases hx : x c = true
    · have hxc : (fun j ↦ x (Equiv.swap t₁ t₂ j)) c = true := by
        simpa [Equiv.swap_apply_of_ne_of_ne hc₁ hc₂] using hx
      ext j
      simp [hx, hxc]
    · simp [hx]

/-- Evaluating `(qubitSwapBitEquiv hc₁ hc₂).symm = qubitSwapBitEquiv hc₁ hc₂`. -/
@[simp] lemma qubitSwapBitEquiv_symm {n : ℕ} {c t₁ t₂ : Fin n} (hc₁ : c ≠ t₁) (hc₂ : c ≠ t₂) :
    (qubitSwapBitEquiv hc₁ hc₂).symm = qubitSwapBitEquiv hc₁ hc₂ := by
  rfl

/-- Single-qubit Fredkin (CSWAP) unitary operator controlled on `c` and swapping `t₁, t₂`. -/
noncomputable def qubitCSwap {n : ℕ} {c t₁ t₂ : Fin n} (hc₁ : c ≠ t₁) (hc₂ : c ≠ t₂) :
    QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (qubitSwapBitEquiv hc₁ hc₂)

/-- Action of `qubitCSwap hc₁ hc₂` on computational basis state `ket x`. -/
@[simp] lemma qubitCSwap_ket {n : ℕ} {c t₁ t₂ : Fin n} (hc₁ : c ≠ t₁) (hc₂ : c ≠ t₂)
    (x : Fin n → Bool) :
    qubitCSwap hc₁ hc₂ (ket x) = ket (qubitSwapBitEquiv hc₁ hc₂ x) := by
  ext y
  unfold qubitCSwap
  rw [LinearIsometryEquiv.piLpCongrLeft_apply]
  simp only [ket_apply]
  have hiff : (qubitSwapBitEquiv hc₁ hc₂ y = x) ↔ (y = qubitSwapBitEquiv hc₁ hc₂ x) := by
    constructor <;> intro h
    · rw [← h]; exact ((qubitSwapBitEquiv hc₁ hc₂).left_inv y).symm
    · rw [h]; exact (qubitSwapBitEquiv hc₁ hc₂).left_inv x
  simp [hiff]

private lemma qubitCSwap_bits3 {n : ℕ} {c t₁ t₂ : Fin n} (hc₁ : c ≠ t₁) (hc₂ : c ≠ t₂)
    (h₁₂ : t₁ ≠ t₂) (x₀ : Fin n → Bool) (a b d : Bool) :
    qubitCSwap hc₁ hc₂ (ket (bits3 c t₁ t₂ x₀ a b d)) =
      ket (bits3 c t₁ t₂ x₀ a (if a then d else b) (if a then b else d)) := by
  rw [qubitCSwap_ket]
  congr 1
  ext j
  simp only [qubitSwapBitEquiv, Equiv.coe_fn_mk, bits3_c₁ hc₂ hc₁]
  cases a
  · simp
  · simp only [↓reduceIte]
    unfold bits3
    by_cases hjt2 : j = t₂
    · subst hjt2; simp [h₁₂]
    · by_cases hjt1 : j = t₁
      · subst hjt1; simp [hjt2]
      · simp [Equiv.swap_apply_of_ne_of_ne hjt1 hjt2, hjt1, hjt2]

/-- Single-qubit Fredkin gate equals $\mathrm{CX}(t_2, t_1) \circ \mathrm{Toffoli}(c, t_1, t_2)
\circ \mathrm{CX}(t_2, t_1)$. -/
theorem qubitCSwap_eq_cnot_toffoli_cnot {n : ℕ} {c t₁ t₂ : Fin n}
    (hc₁ : c ≠ t₁) (hc₂ : c ≠ t₂) (h₁₂ : t₁ ≠ t₂) :
    qubitCSwap hc₁ hc₂ =
      (cnotOp h₁₂.symm).trans ((toffoliOp hc₂ h₁₂).trans (cnotOp h₁₂.symm)) := by
  refine linearIsometryEquiv_eq_of_ket fun x ↦ ?_
  conv_lhs => rw [bits3_of_eval c t₁ t₂ x]
  conv_rhs => rw [bits3_of_eval c t₁ t₂ x]
  rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    qubitCSwap_bits3 hc₁ hc₂ h₁₂]
  cases x c <;> cases x t₁ <;> cases x t₂ <;>
    simp [cnotOp_bits3_t_c₂ h₁₂, toffoliOp_bits3 hc₂ h₁₂ hc₁]

/-- 8-CNOT Clifford+$T$ circuit implementing `qubitCSwap hc₁ hc₂` on distinct qubits
`c, t₁, t₂`. -/
def qubitCSwapCliffordTCircuit {n : ℕ} {c t₁ t₂ : Fin n}
    (hc₁ : c ≠ t₁) (hc₂ : c ≠ t₂) (h₁₂ : t₁ ≠ t₂) : List (CliffordTGate n) :=
  [.cx t₂ t₁ h₁₂.symm] ++ toffoliCliffordTCircuit hc₂ h₁₂ hc₁ ++ [.cx t₂ t₁ h₁₂.symm]

/-- The Fredkin decomposition `qubitCSwapCliffordTCircuit` uses exactly $8$ CNOT gates. -/
@[simp] lemma qubitCSwapCliffordTCircuit_countCX {n : ℕ} {c t₁ t₂ : Fin n}
    (hc₁ : c ≠ t₁) (hc₂ : c ≠ t₂) (h₁₂ : t₁ ≠ t₂) :
    cliffordTCountCX (qubitCSwapCliffordTCircuit hc₁ hc₂ h₁₂) = 8 := by
  simp [qubitCSwapCliffordTCircuit, cliffordTCountCX]

/-- Correctness of the 8-CNOT Clifford+$T$ decomposition of the single-qubit Fredkin gate. -/
theorem qubitCSwap_eq_eight_cnot_clifford_t {n : ℕ} {c t₁ t₂ : Fin n}
    (hc₁ : c ≠ t₁) (hc₂ : c ≠ t₂) (h₁₂ : t₁ ≠ t₂) :
    cliffordTCircuitUnitary (qubitCSwapCliffordTCircuit hc₁ hc₂ h₁₂) = qubitCSwap hc₁ hc₂ := by
  rw [qubitCSwapCliffordTCircuit, cliffordTCircuitUnitary_append, cliffordTCircuitUnitary_append,
    toffoliOp_eq_six_cnot_clifford_t]
  have hsing : ∀ (g : CliffordTGate n),
      cliffordTCircuitUnitary [g] = cliffordTGateUnitary g := by
    intro g
    refine LinearIsometryEquiv.ext fun ψ ↦ ?_
    simp
  rw [hsing]
  simp only [cliffordTGateUnitary]
  exact (qubitCSwap_eq_cnot_toffoli_cnot hc₁ hc₂ h₁₂).symm

end FredkinEightCNOT

section MultiQubitCSWAPCount

private lemma fin_append_addNat {n : ℕ} (x y : Fin n → Bool) (k : Fin n) :
    Fin.append x y (k.addNat n) = y k := by
  have h : k.addNat n = Fin.natAdd n k := Fin.ext (Nat.add_comm _ _)
  rw [h, Fin.append_right]

private def multiCSwapPrefix {N n : ℕ} (c : Fin N) (L R : Fin n → Fin N)
    (hcL : ∀ k, c ≠ L k) (hcR : ∀ k, c ≠ R k) (hLR : ∀ k, L k ≠ R k) :
    (m : ℕ) → m ≤ n → List (CliffordTGate N)
  | 0, _ => []
  | m + 1, hm =>
      multiCSwapPrefix c L R hcL hcR hLR m (by omega) ++
        qubitCSwapCliffordTCircuit (hcL ⟨m, hm⟩) (hcR ⟨m, hm⟩) (hLR ⟨m, hm⟩)

private lemma multiCSwapPrefix_countCX {N n : ℕ} (c : Fin N) (L R : Fin n → Fin N)
    (hcL : ∀ k, c ≠ L k) (hcR : ∀ k, c ≠ R k) (hLR : ∀ k, L k ≠ R k) (m : ℕ) (hm : m ≤ n) :
    cliffordTCountCX (multiCSwapPrefix c L R hcL hcR hLR m hm) = 8 * m := by
  induction m with
  | zero => simp [multiCSwapPrefix]
  | succ m ih =>
    simp [multiCSwapPrefix, cliffordTCountCX_append, ih (by omega),
      qubitCSwapCliffordTCircuit_countCX, mul_add]

private noncomputable def prefixSwapPerm {N n : ℕ} (L R : Fin n → Fin N) :
    (m : ℕ) → m ≤ n → Equiv.Perm (Fin N)
  | 0, _ => Equiv.refl (Fin N)
  | m + 1, hm =>
      (Equiv.swap (L ⟨m, hm⟩) (R ⟨m, hm⟩)).trans (prefixSwapPerm L R m (by omega))

private lemma prefixSwapPerm_eq_self_of_outside {N n : ℕ} (L R : Fin n → Fin N)
    (m : ℕ) (hm : m ≤ n) {i : Fin N}
    (hiL : ∀ k : Fin n, k.val < m → i ≠ L k)
    (hiR : ∀ k : Fin n, k.val < m → i ≠ R k) :
    prefixSwapPerm L R m hm i = i := by
  induction m with
  | zero => simp [prefixSwapPerm]
  | succ m ih =>
    simp only [prefixSwapPerm, Equiv.trans_apply]
    have hmL : i ≠ L ⟨m, hm⟩ := hiL ⟨m, hm⟩ (by simp)
    have hmR : i ≠ R ⟨m, hm⟩ := hiR ⟨m, hm⟩ (by simp)
    rw [Equiv.swap_apply_of_ne_of_ne hmL hmR]
    exact ih (by omega) (fun k hk ↦ hiL k (by omega)) (fun k hk ↦ hiR k (by omega))

private lemma prefixSwapPerm_apply_left {N n : ℕ} (L R : Fin n → Fin N)
    (hLinj : Function.Injective L) (hRinj : Function.Injective R)
    (hLRdisj : ∀ k j, L k ≠ R j) (m : ℕ) (hm : m ≤ n) (k : Fin n) (hk : k.val < m) :
    prefixSwapPerm L R m hm (L k) = R k := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [prefixSwapPerm, Equiv.trans_apply]
    by_cases hkm : k.val = m
    · have hk_eq : k = ⟨m, hm⟩ := Fin.ext hkm
      rw [hk_eq, Equiv.swap_apply_left]
      exact prefixSwapPerm_eq_self_of_outside L R m (by omega)
        (fun j hj h ↦ by have := hLRdisj j ⟨m, hm⟩; exact this h.symm)
        (fun j hj h ↦ by have h1 := hRinj h; rw [← h1] at hj; exact Nat.lt_irrefl _ hj)
    · have hklt : k.val < m := by omega
      have hneL : L k ≠ L ⟨m, hm⟩ := fun h ↦ by
        have h1 := hLinj h; rw [h1] at hklt; exact Nat.lt_irrefl _ hklt
      have hneR : L k ≠ R ⟨m, hm⟩ := hLRdisj k ⟨m, hm⟩
      rw [Equiv.swap_apply_of_ne_of_ne hneL hneR]
      exact ih (by omega) hklt

private lemma prefixSwapPerm_apply_right {N n : ℕ} (L R : Fin n → Fin N)
    (hLinj : Function.Injective L) (hRinj : Function.Injective R)
    (hLRdisj : ∀ k j, L k ≠ R j) (m : ℕ) (hm : m ≤ n) (k : Fin n) (hk : k.val < m) :
    prefixSwapPerm L R m hm (R k) = L k := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [prefixSwapPerm, Equiv.trans_apply]
    by_cases hkm : k.val = m
    · have hk_eq : k = ⟨m, hm⟩ := Fin.ext hkm
      rw [hk_eq, Equiv.swap_apply_right]
      exact prefixSwapPerm_eq_self_of_outside L R m (by omega)
        (fun j hj h ↦ by have h1 := hLinj h; rw [← h1] at hj; exact Nat.lt_irrefl _ hj)
        (fun j hj h ↦ by have := hLRdisj ⟨m, hm⟩ j; exact this h)
    · have hklt : k.val < m := by omega
      have hneL : R k ≠ L ⟨m, hm⟩ := fun h ↦ hLRdisj ⟨m, hm⟩ k h.symm
      have hneR : R k ≠ R ⟨m, hm⟩ := fun h ↦ by
        have h1 := hRinj h; rw [h1] at hklt; exact Nat.lt_irrefl _ hklt
      rw [Equiv.swap_apply_of_ne_of_ne hneL hneR]
      exact ih (by omega) hklt

private lemma multiCSwapPrefix_ket {N n : ℕ} (c : Fin N) (L R : Fin n → Fin N)
    (hcL : ∀ k, c ≠ L k) (hcR : ∀ k, c ≠ R k) (hLRdisj : ∀ k j, L k ≠ R j)
    (hLinj : Function.Injective L) (hRinj : Function.Injective R)
    (m : ℕ) (hm : m ≤ n) (z : Fin N → Bool) :
    cliffordTCircuitUnitary (multiCSwapPrefix c L R hcL hcR (fun k ↦ hLRdisj k k) m hm) (ket z) =
      ket (if z c then fun j ↦ z (prefixSwapPerm L R m hm j) else z) := by
  induction m with
  | zero =>
    simp [multiCSwapPrefix, prefixSwapPerm]
  | succ m ih =>
    rw [multiCSwapPrefix, cliffordTCircuitUnitary_append, LinearIsometryEquiv.trans_apply,
      ih (by omega), qubitCSwap_eq_eight_cnot_clifford_t, qubitCSwap_ket]
    have hcm : prefixSwapPerm L R m (by omega) c = c :=
      prefixSwapPerm_eq_self_of_outside L R m (by omega) (fun k _ ↦ hcL k) (fun k _ ↦ hcR k)
    have hmL : prefixSwapPerm L R m (by omega) (L ⟨m, hm⟩) = L ⟨m, hm⟩ :=
      prefixSwapPerm_eq_self_of_outside L R m (by omega)
        (fun k hk h ↦ by have h1 := hLinj h; rw [← h1] at hk; exact Nat.lt_irrefl _ hk)
        (fun k _ h ↦ hLRdisj ⟨m, hm⟩ k h)
    have hmR : prefixSwapPerm L R m (by omega) (R ⟨m, hm⟩) = R ⟨m, hm⟩ :=
      prefixSwapPerm_eq_self_of_outside L R m (by omega)
        (fun k _ h ↦ hLRdisj k ⟨m, hm⟩ h.symm)
        (fun k hk h ↦ by have h1 := hRinj h; rw [← h1] at hk; exact Nat.lt_irrefl _ hk)
    by_cases hzc : z c = true
    · simp only [hzc, ↓reduceIte, qubitSwapBitEquiv, Equiv.coe_fn_mk, hcm]
      congr 1
    · simp [hzc, qubitSwapBitEquiv]

private def anc2Idx (n : ℕ) : Fin (1 + (n + n)) := Fin.castAdd (n + n) 0
private def reg12L (n : ℕ) (k : Fin n) : Fin (1 + (n + n)) := Fin.natAdd 1 (Fin.castAdd n k)
private def reg12R (n : ℕ) (k : Fin n) : Fin (1 + (n + n)) := Fin.natAdd 1 (Fin.natAdd n k)

private lemma anc2_ne_reg12L (n : ℕ) (k : Fin n) : anc2Idx n ≠ reg12L n k := by
  intro h
  have hval := congr_arg Fin.val h
  simp only [anc2Idx, reg12L, Fin.val_castAdd, Fin.val_natAdd] at hval
  omega

private lemma anc2_ne_reg12R (n : ℕ) (k : Fin n) : anc2Idx n ≠ reg12R n k := by
  intro h
  have hval := congr_arg Fin.val h
  simp only [anc2Idx, reg12R, Fin.val_natAdd, Fin.val_castAdd] at hval
  omega

private lemma reg12LR_disj (n : ℕ) (k j : Fin n) : reg12L n k ≠ reg12R n j := by
  intro h
  have hval := congr_arg Fin.val h
  simp only [reg12L, reg12R, Fin.val_natAdd, Fin.val_castAdd] at hval
  omega

private lemma reg12L_inj (n : ℕ) : Function.Injective (reg12L n) := by
  intro a b h
  have hval := congr_arg Fin.val h
  simp only [reg12L, Fin.val_natAdd, Fin.val_castAdd] at hval
  exact Fin.ext (by omega)

private lemma reg12R_inj (n : ℕ) : Function.Injective (reg12R n) := by
  intro a b h
  have hval := congr_arg Fin.val h
  simp only [reg12R, Fin.val_natAdd] at hval
  exact Fin.ext (by omega)

/-- Explicit Clifford+$T$ circuit implementing the two-register controlled swap `cswap12 n` using
exactly $8n$ CNOT gates (`main.tex:137, 406`). -/
def cswap12CliffordTCircuit (n : ℕ) : List (CliffordTGate (1 + (n + n))) :=
  multiCSwapPrefix (anc2Idx n) (reg12L n) (reg12R n)
    (anc2_ne_reg12L n) (anc2_ne_reg12R n) (fun k ↦ reg12LR_disj n k k) n le_rfl

/-- Exact CNOT count of `cswap12CliffordTCircuit n`: $8n$. -/
@[simp] lemma cswap12CliffordTCircuit_countCX (n : ℕ) :
    cliffordTCountCX (cswap12CliffordTCircuit n) = 8 * n := by
  exact multiCSwapPrefix_countCX _ _ _ _ _ _ n le_rfl

/-- Correctness of the $8n$-CNOT Clifford+$T$ decomposition of `cswap12 n` (`main.tex:137, 406`). -/
theorem cswap12_eq_cliffordTCircuit (n : ℕ) :
    cliffordTCircuitUnitary (cswap12CliffordTCircuit n) = cswap12 n := by
  refine linearIsometryEquiv_eq_of_ket fun z ↦ ?_
  unfold cswap12CliffordTCircuit
  rw [multiCSwapPrefix_ket (anc2Idx n) (reg12L n) (reg12R n)
    (anc2_ne_reg12L n) (anc2_ne_reg12R n) (reg12LR_disj n) (reg12L_inj n) (reg12R_inj n)]
  obtain ⟨⟨a, w⟩, rfl⟩ := (splitFinAdd 1 (n + n)).symm.surjective z
  obtain ⟨⟨x, y⟩, rfl⟩ := (splitFinAdd n n).symm.surjective w
  rw [splitFinAdd_symm_apply, splitFinAdd_symm_apply, ← tensorQubit_ket, ← tensorQubit_ket]
  have hanc : (Fin.append a (Fin.append x y)) (anc2Idx n) = a 0 := by
    simp [anc2Idx, Fin.append_left]
  rw [hanc]
  have ha : a = ![false] ∨ a = ![true] := by
    cases h0 : a 0
    · left; ext i; fin_cases i; exact h0
    · right; ext i; fin_cases i; exact h0
  rcases ha with rfl | rfl
  · simp only [Matrix.cons_val_zero, Bool.false_eq_true, ↓reduceIte]
    rw [← ket0_def, cswap12_tensorQubit_ket0, ket0_def, tensorQubit_ket, tensorQubit_ket]
  · simp only [Matrix.cons_val_zero, ↓reduceIte]
    rw [← ket1_def, cswap12_tensorQubit_ket1, ket1_def, tensorQubit_ket, tensorQubit_ket]
    congr 1
    ext j
    refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) j
    · fin_cases i
      have hfix : prefixSwapPerm (reg12L n) (reg12R n) n le_rfl (Fin.castAdd (n + n) 0) =
          Fin.castAdd (n + n) 0 :=
        prefixSwapPerm_eq_self_of_outside (reg12L n) (reg12R n) n le_rfl
          (fun _ _ ↦ anc2_ne_reg12L n _) (fun _ _ ↦ anc2_ne_reg12R n _)
      simp [Fin.append_left, hfix]
    · refine Fin.addCases (fun k₁ ↦ ?_) (fun k₂ ↦ ?_) k
      · have hp := prefixSwapPerm_apply_left (reg12L n) (reg12R n)
          (reg12L_inj n) (reg12R_inj n) (reg12LR_disj n) n le_rfl k₁ k₁.isLt
        change (Fin.append ![true] (Fin.append x y))
            (prefixSwapPerm (reg12L n) (reg12R n) n le_rfl (reg12L n k₁)) =
          (Fin.append ![true] (Fin.append y x)) (Fin.natAdd 1 (Fin.castAdd n k₁))
        rw [hp]
        simp [reg12R, Fin.append_right, Fin.append_left, fin_append_addNat]
      · have hp := prefixSwapPerm_apply_right (reg12L n) (reg12R n)
          (reg12L_inj n) (reg12R_inj n) (reg12LR_disj n) n le_rfl k₂ k₂.isLt
        change (Fin.append ![true] (Fin.append x y))
            (prefixSwapPerm (reg12L n) (reg12R n) n le_rfl (reg12R n k₂)) =
          (Fin.append ![true] (Fin.append y x)) (Fin.natAdd 1 (Fin.natAdd n k₂))
        rw [hp]
        simp [reg12L, Fin.append_right, Fin.append_left, fin_append_addNat]

private def anc3Idx (n : ℕ) : Fin (1 + (n + (n + n))) := Fin.castAdd (n + (n + n)) 0
private def reg31 (n : ℕ) (k : Fin n) : Fin (1 + (n + (n + n))) :=
  Fin.natAdd 1 (Fin.castAdd (n + n) k)
private def reg32 (n : ℕ) (k : Fin n) : Fin (1 + (n + (n + n))) :=
  Fin.natAdd 1 (Fin.natAdd n (Fin.castAdd n k))
private def reg33 (n : ℕ) (k : Fin n) : Fin (1 + (n + (n + n))) :=
  Fin.natAdd 1 (Fin.natAdd n (Fin.natAdd n k))

private lemma anc3_ne_reg31 (n : ℕ) (k : Fin n) : anc3Idx n ≠ reg31 n k := by
  intro h
  have hval := congr_arg Fin.val h
  simp only [anc3Idx, reg31, Fin.val_castAdd, Fin.val_natAdd] at hval
  omega

private lemma anc3_ne_reg32 (n : ℕ) (k : Fin n) : anc3Idx n ≠ reg32 n k := by
  intro h
  have hval := congr_arg Fin.val h
  simp only [anc3Idx, reg32, Fin.val_castAdd, Fin.val_natAdd] at hval
  omega

private lemma anc3_ne_reg33 (n : ℕ) (k : Fin n) : anc3Idx n ≠ reg33 n k := by
  intro h
  have hval := congr_arg Fin.val h
  simp only [anc3Idx, reg33, Fin.val_castAdd, Fin.val_natAdd] at hval
  omega

private lemma reg31_reg32_disj (n : ℕ) (k j : Fin n) : reg31 n k ≠ reg32 n j := by
  intro h
  have hval := congr_arg Fin.val h
  simp only [reg31, reg32, Fin.val_natAdd, Fin.val_castAdd] at hval
  omega

private lemma reg31_reg33_disj (n : ℕ) (k j : Fin n) : reg31 n k ≠ reg33 n j := by
  intro h
  have hval := congr_arg Fin.val h
  simp only [reg31, reg33, Fin.val_natAdd, Fin.val_castAdd] at hval
  omega

private lemma reg31_inj (n : ℕ) : Function.Injective (reg31 n) := by
  intro a b h
  have hval := congr_arg Fin.val h
  simp only [reg31, Fin.val_natAdd, Fin.val_castAdd] at hval
  exact Fin.ext (by omega)

private lemma reg32_inj (n : ℕ) : Function.Injective (reg32 n) := by
  intro a b h
  have hval := congr_arg Fin.val h
  simp only [reg32, Fin.val_natAdd, Fin.val_castAdd] at hval
  exact Fin.ext (by omega)

private lemma reg33_inj (n : ℕ) : Function.Injective (reg33 n) := by
  intro a b h
  have hval := congr_arg Fin.val h
  simp only [reg33, Fin.val_natAdd] at hval
  exact Fin.ext (by omega)

private lemma applyAt_zero_xGate_eq_onLeft (m : ℕ) :
    applyAt (Fin.castAdd m 0) xGate = onLeft (n := m) xGate := by
  refine linearIsometryEquiv_eq_of_ket fun z ↦ ?_
  obtain ⟨⟨a, y⟩, rfl⟩ := (splitFinAdd 1 m).symm.surjective z
  rw [splitFinAdd_symm_apply, applyAt_xGate_ket, ← tensorQubit_ket, onLeft_tensorQubit]
  have ha : a = ![false] ∨ a = ![true] := by
    cases h0 : a 0
    · left; ext i; fin_cases i; exact h0
    · right; ext i; fin_cases i; exact h0
  rcases ha with rfl | rfl
  · rw [← ket0_def, xGate_ket0, ket1_def, tensorQubit_ket]
    congr 1; ext j
    refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) j
    · fin_cases i; simp
    · rw [bitFlip_apply]
      have hne : Fin.natAdd 1 k ≠ Fin.castAdd m 0 := fun h ↦ by
        have hval := congr_arg Fin.val h; simp at hval
      simp [hne]
  · rw [← ket1_def, xGate_ket1, ket0_def, tensorQubit_ket]
    congr 1; ext j
    refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) j
    · fin_cases i; simp
    · rw [bitFlip_apply]
      have hne : Fin.natAdd 1 k ≠ Fin.castAdd m 0 := fun h ↦ by
        have hval := congr_arg Fin.val h; simp at hval
      simp [hne]

private lemma cswap12Three_eq_multiCSwap (n : ℕ) :
    cliffordTCircuitUnitary (multiCSwapPrefix (anc3Idx n) (reg31 n) (reg32 n)
      (anc3_ne_reg31 n) (anc3_ne_reg32 n) (fun k ↦ reg31_reg32_disj n k k) n le_rfl) =
      cswap12Three n := by
  refine linearIsometryEquiv_eq_of_ket fun z ↦ ?_
  rw [multiCSwapPrefix_ket (anc3Idx n) (reg31 n) (reg32 n)
    (anc3_ne_reg31 n) (anc3_ne_reg32 n) (reg31_reg32_disj n) (reg31_inj n) (reg32_inj n)]
  obtain ⟨⟨a, w⟩, rfl⟩ := (splitFinAdd 1 (n + (n + n))).symm.surjective z
  obtain ⟨⟨x, y, u⟩, rfl⟩ := (splitFinAdd3 n).symm.surjective w
  rw [splitFinAdd_symm_apply, splitFinAdd3_symm_apply, ← tensorQubit_ket, ← tensorQubit_ket,
    ← tensorQubit_ket]
  have hanc : (Fin.append a (Fin.append x (Fin.append y u))) (anc3Idx n) = a 0 := by
    simp [anc3Idx, Fin.append_left]
  rw [hanc]
  have ha : a = ![false] ∨ a = ![true] := by
    cases h0 : a 0
    · left; ext i; fin_cases i; exact h0
    · right; ext i; fin_cases i; exact h0
  rcases ha with rfl | rfl
  · simp only [Matrix.cons_val_zero, Bool.false_eq_true, ↓reduceIte]
    rw [← ket0_def, cswap12Three_ket0, ket0_def, tensorQubit_ket, tensorQubit_ket,
      tensorQubit_ket]
  · simp only [Matrix.cons_val_zero, ↓reduceIte]
    rw [← ket1_def, cswap12Three_ket1, ket1_def, tensorQubit_ket, tensorQubit_ket,
      tensorQubit_ket]
    congr 1
    ext j
    refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) j
    · fin_cases i
      have hfix : prefixSwapPerm (reg31 n) (reg32 n) n le_rfl (anc3Idx n) = anc3Idx n :=
        prefixSwapPerm_eq_self_of_outside (reg31 n) (reg32 n) n le_rfl
          (fun _ _ ↦ anc3_ne_reg31 n _) (fun _ _ ↦ anc3_ne_reg32 n _)
      simp only [anc3Idx] at hfix
      simp [Fin.append_left, hfix]
    · refine Fin.addCases (fun k₁ ↦ ?_) (fun k₂₃ ↦ ?_) k
      · have hp := prefixSwapPerm_apply_left (reg31 n) (reg32 n)
          (reg31_inj n) (reg32_inj n) (reg31_reg32_disj n) n le_rfl k₁ k₁.isLt
        change (Fin.append ![true] (Fin.append x (Fin.append y u)))
            (prefixSwapPerm (reg31 n) (reg32 n) n le_rfl (reg31 n k₁)) =
          (Fin.append ![true] (Fin.append y (Fin.append x u))) (reg31 n k₁)
        rw [hp]
        simp [reg31, reg32, Fin.append_right, Fin.append_left]
      · refine Fin.addCases (fun k₂ ↦ ?_) (fun k₃ ↦ ?_) k₂₃
        · have hp := prefixSwapPerm_apply_right (reg31 n) (reg32 n)
            (reg31_inj n) (reg32_inj n) (reg31_reg32_disj n) n le_rfl k₂ k₂.isLt
          change (Fin.append ![true] (Fin.append x (Fin.append y u)))
              (prefixSwapPerm (reg31 n) (reg32 n) n le_rfl (reg32 n k₂)) =
            (Fin.append ![true] (Fin.append y (Fin.append x u))) (reg32 n k₂)
          rw [hp]
          simp [reg31, reg32, Fin.append_right, Fin.append_left]
        · have hne1 : ∀ k : Fin n, k.val < n → reg33 n k₃ ≠ reg31 n k :=
            fun k _ h ↦ reg31_reg33_disj n k k₃ h.symm
          have hne2 : ∀ k : Fin n, k.val < n → reg33 n k₃ ≠ reg32 n k := fun k _ h ↦ by
            have hval := congr_arg Fin.val h
            simp only [reg32, reg33, Fin.val_natAdd, Fin.val_castAdd] at hval
            omega
          have hfix := prefixSwapPerm_eq_self_of_outside (reg31 n) (reg32 n) n le_rfl hne1 hne2
          change (Fin.append ![true] (Fin.append x (Fin.append y u)))
              (prefixSwapPerm (reg31 n) (reg32 n) n le_rfl (reg33 n k₃)) =
            (Fin.append ![true] (Fin.append y (Fin.append x u))) (reg33 n k₃)
          rw [hfix]
          simp [reg33, Fin.append_right, fin_append_addNat]

private lemma ctrl1_swapReg13_eq_multiCSwap (n : ℕ) :
    cliffordTCircuitUnitary (multiCSwapPrefix (anc3Idx n) (reg31 n) (reg33 n)
      (anc3_ne_reg31 n) (anc3_ne_reg33 n) (fun k ↦ reg31_reg33_disj n k k) n le_rfl) =
      ctrl1 (swapReg13 n) := by
  refine linearIsometryEquiv_eq_of_ket fun z ↦ ?_
  rw [multiCSwapPrefix_ket (anc3Idx n) (reg31 n) (reg33 n)
    (anc3_ne_reg31 n) (anc3_ne_reg33 n) (reg31_reg33_disj n) (reg31_inj n) (reg33_inj n)]
  obtain ⟨⟨a, w⟩, rfl⟩ := (splitFinAdd 1 (n + (n + n))).symm.surjective z
  obtain ⟨⟨x, y, u⟩, rfl⟩ := (splitFinAdd3 n).symm.surjective w
  rw [splitFinAdd_symm_apply, splitFinAdd3_symm_apply, ← tensorQubit_ket, ← tensorQubit_ket,
    ← tensorQubit_ket]
  have hanc : (Fin.append a (Fin.append x (Fin.append y u))) (anc3Idx n) = a 0 := by
    simp [anc3Idx, Fin.append_left]
  rw [hanc]
  have ha : a = ![false] ∨ a = ![true] := by
    cases h0 : a 0
    · left; ext i; fin_cases i; exact h0
    · right; ext i; fin_cases i; exact h0
  rcases ha with rfl | rfl
  · simp only [Matrix.cons_val_zero, Bool.false_eq_true, ↓reduceIte]
    rw [← ket0_def, ctrl1_tensorQubit_ket0, ket0_def, tensorQubit_ket, tensorQubit_ket,
      tensorQubit_ket]
  · simp only [Matrix.cons_val_zero, ↓reduceIte]
    rw [← ket1_def, ctrl1_tensorQubit_ket1, swapReg13_tensorQubit, ket1_def, tensorQubit_ket,
      tensorQubit_ket, tensorQubit_ket]
    congr 1
    ext j
    refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) j
    · fin_cases i
      have hfix : prefixSwapPerm (reg31 n) (reg33 n) n le_rfl (anc3Idx n) = anc3Idx n :=
        prefixSwapPerm_eq_self_of_outside (reg31 n) (reg33 n) n le_rfl
          (fun _ _ ↦ anc3_ne_reg31 n _) (fun _ _ ↦ anc3_ne_reg33 n _)
      simp only [anc3Idx] at hfix
      simp [Fin.append_left, hfix]
    · refine Fin.addCases (fun k₁ ↦ ?_) (fun k₂₃ ↦ ?_) k
      · have hp := prefixSwapPerm_apply_left (reg31 n) (reg33 n)
          (reg31_inj n) (reg33_inj n) (reg31_reg33_disj n) n le_rfl k₁ k₁.isLt
        change (Fin.append ![true] (Fin.append x (Fin.append y u)))
            (prefixSwapPerm (reg31 n) (reg33 n) n le_rfl (reg31 n k₁)) =
          (Fin.append ![true] (Fin.append u (Fin.append y x))) (reg31 n k₁)
        rw [hp]
        simp [reg31, reg33, Fin.append_right, Fin.append_left, fin_append_addNat]
      · refine Fin.addCases (fun k₂ ↦ ?_) (fun k₃ ↦ ?_) k₂₃
        · have hne1 : ∀ k : Fin n, k.val < n → reg32 n k₂ ≠ reg31 n k :=
            fun k _ h ↦ reg31_reg32_disj n k k₂ h.symm
          have hne3 : ∀ k : Fin n, k.val < n → reg32 n k₂ ≠ reg33 n k := fun k _ h ↦ by
            have hval := congr_arg Fin.val h
            simp only [reg32, reg33, Fin.val_natAdd, Fin.val_castAdd] at hval
            omega
          have hfix := prefixSwapPerm_eq_self_of_outside (reg31 n) (reg33 n) n le_rfl hne1 hne3
          change (Fin.append ![true] (Fin.append x (Fin.append y u)))
              (prefixSwapPerm (reg31 n) (reg33 n) n le_rfl (reg32 n k₂)) =
            (Fin.append ![true] (Fin.append u (Fin.append y x))) (reg32 n k₂)
          rw [hfix]
          simp [reg32, Fin.append_right, Fin.append_left]
        · have hp := prefixSwapPerm_apply_right (reg31 n) (reg33 n)
            (reg31_inj n) (reg33_inj n) (reg31_reg33_disj n) n le_rfl k₃ k₃.isLt
          change (Fin.append ![true] (Fin.append x (Fin.append y u)))
              (prefixSwapPerm (reg31 n) (reg33 n) n le_rfl (reg33 n k₃)) =
            (Fin.append ![true] (Fin.append u (Fin.append y x))) (reg33 n k₃)
          rw [hp]
          simp [reg31, reg33, Fin.append_right, Fin.append_left, fin_append_addNat]

/-- Explicit Clifford+$T$+$X$ circuit implementing the two controlled swaps of the zero-control
test (`(cswap12Three n).trans (zeroCswap13Three n)`) using $16n$ CNOT gates (`main.tex:331-332`).
-/
def zeroControlSwapsCliffordTCircuit (n : ℕ) : List (CliffordTGate (1 + (n + (n + n)))) :=
  multiCSwapPrefix (anc3Idx n) (reg31 n) (reg32 n)
      (anc3_ne_reg31 n) (anc3_ne_reg32 n) (fun k ↦ reg31_reg32_disj n k k) n le_rfl ++
    ([.x (anc3Idx n)] ++
      multiCSwapPrefix (anc3Idx n) (reg31 n) (reg33 n)
        (anc3_ne_reg31 n) (anc3_ne_reg33 n) (fun k ↦ reg31_reg33_disj n k k) n le_rfl ++
      [.x (anc3Idx n)])

/-- Exact CNOT count of `zeroControlSwapsCliffordTCircuit n`: $16n$. -/
@[simp] lemma zeroControlSwapsCliffordTCircuit_countCX (n : ℕ) :
    cliffordTCountCX (zeroControlSwapsCliffordTCircuit n) = 16 * n := by
  unfold zeroControlSwapsCliffordTCircuit
  simp [cliffordTCountCX_append, cliffordTCountCX, multiCSwapPrefix_countCX]
  omega

/-- Correctness of the $16n$-CNOT Clifford+$T$+$X$ decomposition of `(cswap12Three n).trans
(zeroCswap13Three n)` (`main.tex:331-332`). -/
theorem zeroControlSwaps_eq_cliffordTCircuit (n : ℕ) :
    cliffordTCircuitUnitary (zeroControlSwapsCliffordTCircuit n) =
      (cswap12Three n).trans (zeroCswap13Three n) := by
  unfold zeroControlSwapsCliffordTCircuit
  rw [cliffordTCircuitUnitary_append, cliffordTCircuitUnitary_append,
    cliffordTCircuitUnitary_append, cswap12Three_eq_multiCSwap, ctrl1_swapReg13_eq_multiCSwap]
  have hx : cliffordTCircuitUnitary [.x (anc3Idx n)] = onLeft (n := n + (n + n)) xGate := by
    have h1 : cliffordTCircuitUnitary [.x (anc3Idx n)] = applyAt (anc3Idx n) xGate := by
      refine LinearIsometryEquiv.ext fun ψ ↦ ?_; simp [cliffordTGateUnitary]
    rw [h1]
    exact applyAt_zero_xGate_eq_onLeft (n + (n + n))
  rw [hx, zeroCswap13Three_def, zeroControl_eq_conj_pauliX]
  congr 1

end MultiQubitCSWAPCount

end Papers.arxiv_2411_19072

end
