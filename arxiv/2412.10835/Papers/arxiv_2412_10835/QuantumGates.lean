module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hasan Ozgur Cildiroglu, Oguz Yayla, "Qubit
   Optimized Quantum Implementation of SLIM", arXiv:2412.10835,
   https://arxiv.org/abs/2412.10835, DOI: https://doi.org/10.1088/1402-4896/ae1336. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Reversible Quantum Gates, Circuit Composition, and Resource Metrics

This module formalizes the quantum state space, elementary gate set (`NOT`, `H`, `CNOT`,
`CCNOT`, `SWAP`), reversible circuit composition, wire embedding, and gate-cost / quantum-depth
metrics from Section 3 (`main.tex:204-245`) and Section 4 (`main.tex:345, 369-372`) of
H. O. Cildiroglu and O. Yayla, *Qubit Optimized Quantum Implementation of SLIM*
(`arXiv:2412.10835`), built directly on `Cslib.Quantum` (`Cslib.Quantum.Qubits`,
`Cslib.Quantum.Gate`, `Cslib.Quantum.PlacedGate`, `Cslib.Quantum.Circuit`).

## Main definitions

* `qubitState`: single-qubit superposition `a|1⟩ + b|0⟩ ∈ Cslib.Quantum.Qubits 1`.
* `gateSwap`: the 2-qubit unitary `SWAP` gate as a `Cslib.Quantum.Gate 2`.
* `NctSwapGate`, `RevCircuit`: typed reversible circuits over `{NOT, CNOT, CCNOT, SWAP}`
  compiling directly into `Cslib.Quantum.Circuit n` via `RevCircuit.toQuantumCircuit`.
* `RevCircuit.embed`, `xorLayer`, `swapLayer`, `swapSeq`: compositional wire-embedding,
  parallel-CNOT, parallel-SWAP, and permutation-SWAP builders.
* `notCount`, `cnotCount`, `ccnotCount`, `swapCount`, `nctGateCount`, `quantumCost`,
  `quantumDepth`: exact gate counters, the Shende–Markov quantum cost metric
  (`NOT = 1`, `CNOT = 1`, `CCNOT = 5`, `SWAP = 0`), and ASAP quantum depth with
  Toffoli decomposition depth `7` (`main.tex:345, 369`).

## Main results

* `norm_qubitState_eq_one_iff`, `exists_sq_sum_eq_one_norm_ne_one`,
  `exists_unit_qubit_sq_sum_ne_one`: Hilbert-space normalization of a single qubit and
  formalization note contrasting `‖a‖² + ‖b‖² = 1` with `a² + b² = 1` (`main.tex:209`).
* `RevCircuit.toQuantumCircuit_eval_ket`, `RevCircuit.toQuantumCircuit_reverse_eval`:
  exact agreement of `Cslib.Quantum.Circuit.eval` with classical basis-state evaluation and
  unitary invertibility of gate-reversed circuits on arbitrary superpositions `ψ : Qubits n`.
* `RevCircuit.evalBit_embed_on`, `RevCircuit.evalBit_embed_off`, `evalBit_xorLayer_dst`,
  `evalBit_swapSeq`: compositional verification lemmas for embedded circuits, parallel CNOTs,
  and SWAP wire permutations.
* `quantumDepth_append_le`, `quantumDepth_embed`, `quantumDepth_flatMap_disjoint_le`:
  compositional bounds for ASAP quantum circuit depth.
-/

public section

namespace Papers.arxiv_2412_10835

open Cslib.Quantum

/-! ### Single-qubit state space and Eq. `(1)` (`main.tex:209`) -/

/-- A single-qubit state `|ψ⟩ = a|1⟩ + b|0⟩` in `Cslib.Quantum.Qubits 1` (`main.tex:209`). -/
noncomputable def qubitState (a b : ℂ) : Qubits 1 :=
  a • ket (fun _ : Fin 1 ↦ true) + b • ket (fun _ : Fin 1 ↦ false)

/-- Squared Hilbert-space norm of `qubitState a b` equals `‖a‖² + ‖b‖²`. -/
theorem norm_sq_qubitState (a b : ℂ) :
    ‖qubitState a b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [← measureProb_univ, measureProb]
  have huniv : (Finset.univ : Finset (Fin 1 → Bool)) =
      {fun _ ↦ true, fun _ ↦ false} := by
    ext f
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases hf : f 0 with
    | true =>
      left
      funext i
      rw [Subsingleton.elim i 0, hf]
    | false =>
      right
      funext i
      rw [Subsingleton.elim i 0, hf]
  have hne : (fun _ : Fin 1 ↦ true) ≠ (fun _ : Fin 1 ↦ false) := by
    intro h
    exact absurd (congrFun h 0) (by decide)
  rw [huniv, Finset.sum_pair hne]
  simp [qubitState, hne, hne.symm]

/-- A single-qubit state `a|1⟩ + b|0⟩` is normalized iff `‖a‖² + ‖b‖² = 1`. -/
theorem norm_qubitState_eq_one_iff (a b : ℂ) :
    ‖qubitState a b‖ = 1 ↔ ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
  constructor
  · intro h
    rw [← norm_sq_qubitState, h, one_pow]
  · intro h
    have hsq : ‖qubitState a b‖ ^ 2 = 1 ^ 2 := by
      rw [norm_sq_qubitState, h, one_pow]
    have hnn : 0 ≤ ‖qubitState a b‖ := norm_nonneg _
    nlinarith

/-- Formalization note (`main.tex:209`, Eq. `(1)`): for complex amplitudes `a, b ∈ ℂ`, the
algebraic condition `a² + b² = 1` does not imply unit Hilbert norm (`a = √2`, `b = i` satisfies
`a² + b² = 1` while `‖a|1⟩ + b|0⟩‖² = 3 ≠ 1`). -/
theorem exists_sq_sum_eq_one_norm_ne_one :
    ∃ a b : ℂ, a ^ 2 + b ^ 2 = 1 ∧ ‖qubitState a b‖ ≠ 1 := by
  refine ⟨((Real.sqrt 2 : ℝ) : ℂ), Complex.I, ?_, ?_⟩
  · have h2 : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = (2 : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [h2, Complex.I_sq]
    norm_num
  · intro h
    have hsq := (norm_qubitState_eq_one_iff _ _).mp h
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.norm_I] at hsq
    norm_num at hsq

/-- Formalization note (`main.tex:209`, Eq. `(1)`): conversely, a normalized complex qubit state
need not satisfy `a² + b² = 1` (`a = 0`, `b = i` has `‖0|1⟩ + i|0⟩‖ = 1` yet `a² + b² = -1`). -/
theorem exists_unit_qubit_sq_sum_ne_one :
    ∃ a b : ℂ, ‖qubitState a b‖ = 1 ∧ a ^ 2 + b ^ 2 ≠ 1 := by
  refine ⟨0, Complex.I, ?_, ?_⟩
  · rw [norm_qubitState_eq_one_iff]
    simp
  · rw [zero_pow (by norm_num), zero_add, Complex.I_sq]
    norm_num

/-! ### 2-qubit SWAP gate (`main.tex:234-244`, Fig. 5) -/

/-- Classical bit-swapping permutation on two bits. -/
def swapBits (x : Fin 2 → Bool) : Fin 2 → Bool :=
  fun i ↦ if i = 0 then x 1 else x 0

/-- `swapBits` is an involution. -/
theorem swapBits_involutive : Function.Involutive swapBits := by
  intro x
  funext i
  fin_cases i <;> rfl

/-- The 2-qubit unitary `SWAP` gate `|x, y⟩ ↦ |y, x⟩` in `Cslib.Quantum.Gate 2`. -/
noncomputable def gateSwap : Gate 2 :=
  Gate.ofInvolutive swapBits swapBits_involutive

private theorem ofInvolutive_mul_self {k : ℕ} (f : (Fin k → Bool) → Fin k → Bool)
    (hf : Function.Involutive f) :
    Gate.ofInvolutive f hf * Gate.ofInvolutive f hf = 1 := by
  apply Subtype.ext
  have hsq : hf.toPerm f * hf.toPerm f = 1 :=
    Equiv.ext fun x ↦ hf x
  simp only [Submonoid.coe_mul, OneMemClass.coe_one, Gate.ofInvolutive, Gate.ofPerm,
    ← Matrix.permMatrix_mul, ← mul_inv_rev, hsq, inv_one, Matrix.permMatrix_one]

/-- The 2-qubit `SWAP` gate is self-inverse (`SWAP * SWAP = 1`). -/
theorem gateSwap_mul_self : gateSwap * gateSwap = 1 :=
  ofInvolutive_mul_self swapBits swapBits_involutive

/-- `Gate.not` is self-inverse (`X * X = 1`). -/
theorem gateNot_mul_self : Gate.not * Gate.not = 1 :=
  ofInvolutive_mul_self _ _

/-- `Gate.cnot` is self-inverse (`CNOT * CNOT = 1`). -/
theorem gateCnot_mul_self : Gate.cnot * Gate.cnot = 1 :=
  ofInvolutive_mul_self _ _

/-- `Gate.toffoli` is self-inverse (`CCNOT * CCNOT = 1`). -/
theorem gateToffoli_mul_self : Gate.toffoli * Gate.toffoli = 1 :=
  ofInvolutive_mul_self _ _

/-! ### Typed reversible circuits over `{NOT, CNOT, CCNOT, SWAP}` -/

/-- Elementary reversible gate on `n` qubits from `{NOT, CNOT, CCNOT, SWAP}` (`main.tex:234-244`).
Each gate is self-inverse and compiles directly to a `Cslib.Quantum.PlacedGate n`. -/
inductive NctSwapGate (n : ℕ) where
  /-- Single-qubit `NOT` (`X`) gate on wire `t`. -/
  | x (t : Fin n)
  /-- Two-qubit `CNOT` gate with control `c` and target `t` (`c ≠ t`). -/
  | cx (c t : Fin n) (hct : c ≠ t)
  /-- Three-qubit Toffoli (`CCNOT`) gate with controls `c₁, c₂` and target `t`. -/
  | ccx (c₁ c₂ t : Fin n) (h₁₂ : c₁ ≠ c₂) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t)
  /-- Two-qubit `SWAP` gate exchanging wires `a` and `b` (`a ≠ b`). -/
  | swap (a b : Fin n) (hab : a ≠ b)
  deriving DecidableEq

/-- A reversible quantum circuit on `n` qubits over `{NOT, CNOT, CCNOT, SWAP}`, applied first to
last. -/
abbrev RevCircuit (n : ℕ) := List (NctSwapGate n)

namespace NctSwapGate

/-- Wire embedding of a 1-qubit gate on wire `t`. -/
private def wire1 {n : ℕ} (t : Fin n) : Fin 1 ↪ Fin n :=
  ⟨![t], fun i j _ ↦ Subsingleton.elim i j⟩

/-- Wire embedding of a 2-qubit gate on distinct wires `a, b`. -/
private def wire2 {n : ℕ} (a b : Fin n) (hab : a ≠ b) : Fin 2 ↪ Fin n :=
  ⟨![a, b], fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hab
    · exact absurd hij.symm hab
    · rfl⟩

/-- Wire embedding of a 3-qubit gate on pairwise distinct wires `a, b, c`. -/
private def wire3 {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Fin 3 ↪ Fin n :=
  ⟨![a, b, c], fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hab
    · exact absurd hij hac
    · exact absurd hij.symm hab
    · rfl
    · exact absurd hij hbc
    · exact absurd hij.symm hac
    · exact absurd hij.symm hbc
    · rfl⟩

/-- Compile an `NctSwapGate n` into a genuine `Cslib.Quantum.PlacedGate n`. -/
noncomputable def toPlacedGate {n : ℕ} : NctSwapGate n → PlacedGate n
  | x t => ⟨1, Gate.not, wire1 t⟩
  | cx c t hct => ⟨2, Gate.cnot, wire2 c t hct⟩
  | ccx c₁ c₂ t h₁₂ h₁ h₂ => ⟨3, Gate.toffoli, wire3 c₁ c₂ t h₁₂ h₁ h₂⟩
  | swap a b hab => ⟨2, gateSwap, wire2 a b hab⟩

/-- Classical basis-state action of an `NctSwapGate n` on `Fin n → Bool`. -/
@[expose]
def evalBit {n : ℕ} : NctSwapGate n → (Fin n → Bool) → (Fin n → Bool)
  | x t, v => Function.update v t (!v t)
  | cx c t _, v => Function.update v t (v t ^^ v c)
  | ccx c₁ c₂ t _ _ _, v => Function.update v t (v t ^^ (v c₁ && v c₂))
  | swap a b _, v => v ∘ Equiv.swap a b

/-- Every `NctSwapGate` acts as an involution on computational basis strings. -/
theorem evalBit_involutive {n : ℕ} (g : NctSwapGate n) : Function.Involutive g.evalBit := by
  intro v
  cases g with
  | x t =>
    funext i
    by_cases hi : i = t <;> simp [evalBit, hi]
  | cx c t hct =>
    funext i
    by_cases hi : i = t
    · subst hi
      simp [evalBit, hct]
    · simp [evalBit, hi]
  | ccx c₁ c₂ t h₁₂ h₁ h₂ =>
    funext i
    by_cases hi : i = t
    · subst hi
      simp [evalBit, h₁, h₂]
    · simp [evalBit, hi]
  | swap a b hab =>
    funext i
    simp [evalBit]

private theorem placedGate_matrix_mul_self {n k : ℕ} (U : Gate k) (A : Fin k ↪ Fin n)
    (hU : U * U = 1) :
    (PlacedGate.mk k U A).matrix * (PlacedGate.mk k U A).matrix = 1 := by
  change place A U * place A U = 1
  rw [← map_mul, hU, map_one]

/-- Every compiled `NctSwapGate` unitary is self-inverse (`U * U = 1`). -/
theorem toPlacedGate_matrix_mul_self {n : ℕ} (g : NctSwapGate n) :
    g.toPlacedGate.matrix * g.toPlacedGate.matrix = 1 := by
  cases g with
  | x t => exact placedGate_matrix_mul_self Gate.not (wire1 t) gateNot_mul_self
  | cx c t hct => exact placedGate_matrix_mul_self Gate.cnot (wire2 c t hct) gateCnot_mul_self
  | ccx c₁ c₂ t h₁₂ h₁ h₂ =>
    exact placedGate_matrix_mul_self Gate.toffoli
      (wire3 c₁ c₂ t h₁₂ h₁ h₂) gateToffoli_mul_self
  | swap a b hab => exact placedGate_matrix_mul_self gateSwap (wire2 a b hab) gateSwap_mul_self

private theorem eval_ofInvolutive_ket {k n : ℕ} (f : (Fin k → Bool) → Fin k → Bool)
    (hf : Function.Involutive f) (A : Fin k ↪ Fin n) (v : Fin n → Bool) :
    (PlacedGate.mk k (Gate.ofInvolutive f hf) A).eval (ket v) =
      ket ((splitEquiv A).symm (f (v ∘ A), (splitEquiv A v).2)) :=
  PlacedGate.eval_ofPerm_ket (hf.toPerm f) A v

private theorem wire1_zero {n : ℕ} (t : Fin n) : wire1 t 0 = t := rfl
private theorem wire2_zero {n : ℕ} (a b : Fin n) (hab : a ≠ b) : wire2 a b hab 0 = a := rfl
private theorem wire2_one {n : ℕ} (a b : Fin n) (hab : a ≠ b) : wire2 a b hab 1 = b := rfl
private theorem wire3_zero {n : ℕ} (a b c : Fin n) (h₁ : a ≠ b) (h₂ : a ≠ c) (h₃ : b ≠ c) :
    wire3 a b c h₁ h₂ h₃ 0 = a := rfl
private theorem wire3_one {n : ℕ} (a b c : Fin n) (h₁ : a ≠ b) (h₂ : a ≠ c) (h₃ : b ≠ c) :
    wire3 a b c h₁ h₂ h₃ 1 = b := rfl
private theorem wire3_two {n : ℕ} (a b c : Fin n) (h₁ : a ≠ b) (h₂ : a ≠ c) (h₃ : b ≠ c) :
    wire3 a b c h₁ h₂ h₃ 2 = c := rfl

/-- Exact bridge theorem: `g.toPlacedGate.eval` maps computational basis state `|v⟩` to
`|g.evalBit v⟩` in `Cslib.Quantum.Qubits n`. -/
theorem eval_toPlacedGate_ket {n : ℕ} (g : NctSwapGate n) (v : Fin n → Bool) :
    g.toPlacedGate.eval (ket v) = ket (g.evalBit v) := by
  cases g with
  | x t =>
    refine (eval_ofInvolutive_ket _ _ (wire1 t) v).trans ?_
    congr 1
    funext j
    by_cases hj : j = t
    · subst hj
      have hw := splitEquiv_symm_apply_wire (wire1 j)
        ((fun x _ ↦ !x 0) (v ∘ wire1 j)) (splitEquiv (wire1 j) v).2 0
      simpa [wire1_zero, evalBit] using hw
    · have hnot : ¬∃ i : Fin 1, wire1 t i = j := by
        rintro ⟨i, hi⟩
        rw [Subsingleton.elim i 0] at hi
        exact hj hi.symm
      rw [splitEquiv_symm_apply_of_not _ _ _ _ hnot, splitEquiv_apply_snd]
      simp [evalBit, hj]
  | cx c t hct =>
    refine (eval_ofInvolutive_ket _ _ (wire2 c t hct) v).trans ?_
    congr 1
    funext j
    by_cases hjt : j = t
    · subst hjt
      have hw := splitEquiv_symm_apply_wire (wire2 c j hct)
        ((fun x ↦ Function.update x 1 (x 1 ^^ x 0)) (v ∘ wire2 c j hct))
        (splitEquiv (wire2 c j hct) v).2 1
      simpa [wire2_zero, wire2_one, evalBit] using hw
    · by_cases hjc : j = c
      · subst hjc
        have hw := splitEquiv_symm_apply_wire (wire2 j t hct)
          ((fun x ↦ Function.update x 1 (x 1 ^^ x 0)) (v ∘ wire2 j t hct))
          (splitEquiv (wire2 j t hct) v).2 0
        simpa [wire2_zero, wire2_one, evalBit, hjt] using hw
      · have hnot : ¬∃ i : Fin 2, wire2 c t hct i = j := by
          rintro ⟨i, hi⟩
          fin_cases i
          · exact hjc hi.symm
          · exact hjt hi.symm
        rw [splitEquiv_symm_apply_of_not _ _ _ _ hnot, splitEquiv_apply_snd]
        simp [evalBit, hjt]
  | ccx c₁ c₂ t h₁₂ h₁ h₂ =>
    refine (eval_ofInvolutive_ket _ _ (wire3 c₁ c₂ t h₁₂ h₁ h₂) v).trans ?_
    congr 1
    funext j
    by_cases hjt : j = t
    · subst hjt
      have hw := splitEquiv_symm_apply_wire (wire3 c₁ c₂ j h₁₂ h₁ h₂)
        ((fun x ↦ Function.update x 2 (x 2 ^^ (x 0 && x 1))) (v ∘ wire3 c₁ c₂ j h₁₂ h₁ h₂))
        (splitEquiv (wire3 c₁ c₂ j h₁₂ h₁ h₂) v).2 2
      simpa [wire3_zero, wire3_one, wire3_two, evalBit] using hw
    · by_cases hj1 : j = c₁
      · subst hj1
        have hw := splitEquiv_symm_apply_wire (wire3 j c₂ t h₁₂ h₁ h₂)
          ((fun x ↦ Function.update x 2 (x 2 ^^ (x 0 && x 1))) (v ∘ wire3 j c₂ t h₁₂ h₁ h₂))
          (splitEquiv (wire3 j c₂ t h₁₂ h₁ h₂) v).2 0
        simpa [wire3_zero, wire3_one, wire3_two, evalBit, hjt] using hw
      · by_cases hj2 : j = c₂
        · subst hj2
          have hw := splitEquiv_symm_apply_wire (wire3 c₁ j t h₁₂ h₁ h₂)
            ((fun x ↦ Function.update x 2 (x 2 ^^ (x 0 && x 1))) (v ∘ wire3 c₁ j t h₁₂ h₁ h₂))
            (splitEquiv (wire3 c₁ j t h₁₂ h₁ h₂) v).2 1
          simpa [wire3_zero, wire3_one, wire3_two, evalBit, hjt] using hw
        · have hnot : ¬∃ i : Fin 3, wire3 c₁ c₂ t h₁₂ h₁ h₂ i = j := by
            rintro ⟨i, hi⟩
            fin_cases i
            · exact hj1 hi.symm
            · exact hj2 hi.symm
            · exact hjt hi.symm
          rw [splitEquiv_symm_apply_of_not _ _ _ _ hnot, splitEquiv_apply_snd]
          simp [evalBit, hjt]
  | swap a b hab =>
    refine (eval_ofInvolutive_ket swapBits swapBits_involutive (wire2 a b hab) v).trans ?_
    congr 1
    funext j
    by_cases hja : j = a
    · subst hja
      have hw := splitEquiv_symm_apply_wire (wire2 j b hab)
        (swapBits (v ∘ wire2 j b hab)) (splitEquiv (wire2 j b hab) v).2 0
      simpa [wire2_zero, wire2_one, evalBit, swapBits] using hw
    · by_cases hjb : j = b
      · subst hjb
        have hw := splitEquiv_symm_apply_wire (wire2 a j hab)
          (swapBits (v ∘ wire2 a j hab)) (splitEquiv (wire2 a j hab) v).2 1
        simpa [wire2_zero, wire2_one, evalBit, swapBits] using hw
      · have hnot : ¬∃ i : Fin 2, wire2 a b hab i = j := by
          rintro ⟨i, hi⟩
          fin_cases i
          · exact hja hi.symm
          · exact hjb hi.symm
        rw [splitEquiv_symm_apply_of_not _ _ _ _ hnot, splitEquiv_apply_snd]
        simp [evalBit, Equiv.swap_apply_of_ne_of_ne hja hjb]

/-- Embed an `NctSwapGate m` into an `n`-qubit register along a wire embedding
`e : Fin m ↪ Fin n`. -/
def embed {m n : ℕ} (e : Fin m ↪ Fin n) : NctSwapGate m → NctSwapGate n
  | x t => x (e t)
  | cx c t hct => cx (e c) (e t) (e.injective.ne hct)
  | ccx c₁ c₂ t h₁₂ h₁ h₂ =>
    ccx (e c₁) (e c₂) (e t) (e.injective.ne h₁₂) (e.injective.ne h₁) (e.injective.ne h₂)
  | swap a b hab => swap (e a) (e b) (e.injective.ne hab)

/-- Action of an embedded gate on wires inside the image of `e`. -/
theorem evalBit_embed_on {m n : ℕ} (e : Fin m ↪ Fin n) (g : NctSwapGate m) (v : Fin n → Bool)
    (i : Fin m) : (g.embed e).evalBit v (e i) = g.evalBit (v ∘ e) i := by
  cases g with
  | x t =>
    by_cases hit : i = t
    · subst hit; simp [embed, evalBit]
    · simp [embed, evalBit, e.injective.ne hit, hit]
  | cx c t hct =>
    by_cases hit : i = t
    · subst hit; simp [embed, evalBit]
    · simp [embed, evalBit, e.injective.ne hit, hit]
  | ccx c₁ c₂ t h₁₂ h₁ h₂ =>
    by_cases hit : i = t
    · subst hit; simp [embed, evalBit]
    · simp [embed, evalBit, e.injective.ne hit, hit]
  | swap a b hab =>
    simp only [embed, evalBit, Function.comp_apply]
    by_cases hia : i = a
    · subst hia; simp
    · by_cases hib : i = b
      · subst hib; simp
      · simp [Equiv.swap_apply_of_ne_of_ne hia hib,
          Equiv.swap_apply_of_ne_of_ne (e.injective.ne hia) (e.injective.ne hib)]

/-- An embedded gate leaves wires outside the image of `e` unchanged. -/
theorem evalBit_embed_off {m n : ℕ} (e : Fin m ↪ Fin n) (g : NctSwapGate m) (v : Fin n → Bool)
    (j : Fin n) (hj : ∀ i, e i ≠ j) : (g.embed e).evalBit v j = v j := by
  cases g with
  | x t => simp [embed, evalBit, (hj t).symm]
  | cx c t hct => simp [embed, evalBit, (hj t).symm]
  | ccx c₁ c₂ t h₁₂ h₁ h₂ => simp [embed, evalBit, (hj t).symm]
  | swap a b hab =>
    simp [embed, evalBit, Equiv.swap_apply_of_ne_of_ne (hj a).symm (hj b).symm]

/-- ASAP wire-timestamp update for a single gate (`NOT = 1`, `CNOT = 1`, `CCNOT = 7`, `SWAP = 0`
wire relabeling; `main.tex:369-372`). -/
@[expose]
def stepWireDepth {n : ℕ} : NctSwapGate n → (Fin n → ℕ) → (Fin n → ℕ)
  | x t, wt => Function.update wt t (wt t + 1)
  | cx c t _, wt =>
    let s := max (wt c) (wt t) + 1
    Function.update (Function.update wt c s) t s
  | ccx c₁ c₂ t _ _ _, wt =>
    let s := max (max (wt c₁) (wt c₂)) (wt t) + 7
    Function.update (Function.update (Function.update wt c₁ s) c₂ s) t s
  | swap a b _, wt => wt ∘ Equiv.swap a b

/-- `stepWireDepth` is pointwise monotone in the input wire timestamps. -/
theorem stepWireDepth_mono {n : ℕ} (g : NctSwapGate n) {wt₁ wt₂ : Fin n → ℕ}
    (h : ∀ i, wt₁ i ≤ wt₂ i) (i : Fin n) :
    g.stepWireDepth wt₁ i ≤ g.stepWireDepth wt₂ i := by
  cases g with
  | x t =>
    by_cases hit : i = t
    · subst hit; simpa [stepWireDepth] using Nat.add_le_add_right (h i) 1
    · simpa [stepWireDepth, hit] using h i
  | cx c t hct =>
    simp only [stepWireDepth]
    by_cases hit : i = t
    · subst hit
      simp only [Function.update_self]
      exact Nat.add_le_add_right (max_le_max (h c) (h i)) 1
    · by_cases hic : i = c
      · subst hic
        simp only [Function.update_of_ne hit, Function.update_self]
        exact Nat.add_le_add_right (max_le_max (h i) (h t)) 1
      · simp only [Function.update_of_ne hit, Function.update_of_ne hic]
        exact h i
  | ccx c₁ c₂ t h₁₂ h₁ h₂ =>
    simp only [stepWireDepth]
    by_cases hit : i = t
    · subst hit
      simp only [Function.update_self]
      exact Nat.add_le_add_right (max_le_max (max_le_max (h c₁) (h c₂)) (h i)) 7
    · by_cases hi2 : i = c₂
      · subst hi2
        simp only [Function.update_of_ne hit, Function.update_self]
        exact Nat.add_le_add_right (max_le_max (max_le_max (h c₁) (h i)) (h t)) 7
      · by_cases hi1 : i = c₁
        · subst hi1
          simp only [Function.update_of_ne hit, Function.update_of_ne hi2, Function.update_self]
          exact Nat.add_le_add_right (max_le_max (max_le_max (h i) (h c₂)) (h t)) 7
        · simp only [Function.update_of_ne hit, Function.update_of_ne hi2,
          Function.update_of_ne hi1]
          exact h i
  | swap a b hab =>
    exact h (Equiv.swap a b i)

/-- `stepWireDepth` commutes with adding a uniform constant `d` to every wire timestamp. -/
theorem stepWireDepth_add_const {n : ℕ} (g : NctSwapGate n) (wt : Fin n → ℕ) (d : ℕ) (i : Fin n) :
    g.stepWireDepth (fun j ↦ wt j + d) i = g.stepWireDepth wt i + d := by
  cases g with
  | x t =>
    by_cases hit : i = t
    · subst hit; simp [stepWireDepth]; omega
    · simp [stepWireDepth, hit]
  | cx c t hct =>
    simp only [stepWireDepth]
    by_cases hit : i = t
    · subst hit; simp only [Function.update_self]; omega
    · by_cases hic : i = c
      · subst hic; simp only [Function.update_of_ne hit, Function.update_self]; omega
      · simp only [Function.update_of_ne hit, Function.update_of_ne hic]
  | ccx c₁ c₂ t h₁₂ h₁ h₂ =>
    simp only [stepWireDepth]
    by_cases hit : i = t
    · subst hit; simp only [Function.update_self]; omega
    · by_cases hi2 : i = c₂
      · subst hi2; simp only [Function.update_of_ne hit, Function.update_self]; omega
      · by_cases hi1 : i = c₁
        · subst hi1
          simp only [Function.update_of_ne hit, Function.update_of_ne hi2, Function.update_self]
          omega
        · simp only [Function.update_of_ne hit, Function.update_of_ne hi2,
          Function.update_of_ne hi1]
  | swap a b hab =>
    rfl

/-- `stepWireDepth` of an embedded gate acts on image wires as the inner gate. -/
theorem stepWireDepth_embed_on {m n : ℕ} (e : Fin m ↪ Fin n) (g : NctSwapGate m)
    (wt : Fin n → ℕ) (i : Fin m) :
    (g.embed e).stepWireDepth wt (e i) = g.stepWireDepth (wt ∘ e) i := by
  cases g with
  | x t =>
    by_cases hit : i = t
    · subst hit; simp [embed, stepWireDepth]
    · simp [embed, stepWireDepth, e.injective.ne hit, hit]
  | cx c t hct =>
    by_cases hit : i = t
    · subst hit; simp [embed, stepWireDepth]
    · by_cases hic : i = c
      · subst hic; simp [embed, stepWireDepth, e.injective.ne hit, hit]
      · simp [embed, stepWireDepth, e.injective.ne hit, e.injective.ne hic, hit, hic]
  | ccx c₁ c₂ t h₁₂ h₁ h₂ =>
    by_cases hit : i = t
    · subst hit; simp [embed, stepWireDepth]
    · by_cases hi2 : i = c₂
      · subst hi2; simp [embed, stepWireDepth, e.injective.ne hit, hit]
      · by_cases hi1 : i = c₁
        · subst hi1
          simp [embed, stepWireDepth, e.injective.ne hit, e.injective.ne hi2, hit, hi2]
        · simp [embed, stepWireDepth, e.injective.ne hit, e.injective.ne hi2,
            e.injective.ne hi1, hit, hi2, hi1]
  | swap a b hab =>
    simp only [embed, stepWireDepth, Function.comp_apply]
    by_cases hia : i = a
    · subst hia; simp
    · by_cases hib : i = b
      · subst hib; simp
      · simp [Equiv.swap_apply_of_ne_of_ne hia hib,
          Equiv.swap_apply_of_ne_of_ne (e.injective.ne hia) (e.injective.ne hib)]

/-- `stepWireDepth` of an embedded gate leaves wires outside the image of `e` untouched. -/
theorem stepWireDepth_embed_off {m n : ℕ} (e : Fin m ↪ Fin n) (g : NctSwapGate m)
    (wt : Fin n → ℕ) (j : Fin n) (hj : ∀ i, e i ≠ j) :
    (g.embed e).stepWireDepth wt j = wt j := by
  cases g with
  | x t => simp [embed, stepWireDepth, (hj t).symm]
  | cx c t hct => simp [embed, stepWireDepth, (hj t).symm, (hj c).symm]
  | ccx c₁ c₂ t h₁₂ h₁ h₂ =>
    simp [embed, stepWireDepth, (hj t).symm, (hj c₂).symm, (hj c₁).symm]
  | swap a b hab =>
    simp [embed, stepWireDepth, Equiv.swap_apply_of_ne_of_ne (hj a).symm (hj b).symm]

end NctSwapGate

namespace RevCircuit

/-- Compile a `RevCircuit n` into a genuine `Cslib.Quantum.Circuit n`. -/
noncomputable def toQuantumCircuit {n : ℕ} (C : RevCircuit n) : Circuit n :=
  C.map NctSwapGate.toPlacedGate

/-- Compiling the empty circuit gives the empty `Cslib.Quantum.Circuit`. -/
@[simp]
theorem toQuantumCircuit_nil {n : ℕ} : toQuantumCircuit ([] : RevCircuit n) = [] := by rfl

/-- Compiling a cons prepends the compiled gate. -/
@[simp]
theorem toQuantumCircuit_cons {n : ℕ} (g : NctSwapGate n) (C : RevCircuit n) :
    toQuantumCircuit (g :: C) = g.toPlacedGate :: toQuantumCircuit C := by
  rfl

/-- Compiling a concatenation appends the compiled circuits. -/
@[simp]
theorem toQuantumCircuit_append {n : ℕ} (C D : RevCircuit n) :
    toQuantumCircuit (C ++ D) = toQuantumCircuit C ++ toQuantumCircuit D :=
  List.map_append

/-- Classical basis-state action of a `RevCircuit n`, applying gates first to last. -/
@[expose]
def evalBit {n : ℕ} (C : RevCircuit n) (v : Fin n → Bool) : Fin n → Bool :=
  C.foldl (fun acc g ↦ g.evalBit acc) v

/-- Empty circuit acts as the identity on basis strings. -/
@[simp]
theorem evalBit_nil {n : ℕ} (v : Fin n → Bool) : evalBit ([] : RevCircuit n) v = v := by rfl

/-- Evaluating a cons applies the head gate first. -/
@[simp]
theorem evalBit_cons {n : ℕ} (g : NctSwapGate n) (C : RevCircuit n) (v : Fin n → Bool) :
    evalBit (g :: C) v = evalBit C (g.evalBit v) := by
  rfl

/-- Evaluating a concatenated circuit composes the two basis-state actions. -/
@[simp]
theorem evalBit_append {n : ℕ} (C D : RevCircuit n) (v : Fin n → Bool) :
    evalBit (C ++ D) v = evalBit D (evalBit C v) :=
  List.foldl_append

/-- Running `C.reverse` after `C` restores every basis string. -/
@[simp]
theorem evalBit_reverse_evalBit {n : ℕ} (C : RevCircuit n) (v : Fin n → Bool) :
    evalBit C.reverse (evalBit C v) = v := by
  induction C generalizing v with
  | nil => rfl
  | cons g rest ih =>
    rw [List.reverse_cons, evalBit_cons, evalBit_append, ih, evalBit_cons, evalBit_nil,
      g.evalBit_involutive]

/-- Running `C` after `C.reverse` restores every basis string. -/
@[simp]
theorem evalBit_evalBit_reverse {n : ℕ} (C : RevCircuit n) (v : Fin n → Bool) :
    evalBit C (evalBit C.reverse v) = v := by
  simpa using evalBit_reverse_evalBit C.reverse v

/-- Exact quantum bridge theorem: `toQuantumCircuit C` maps `|v⟩` to `|C.evalBit v⟩` in
`Cslib.Quantum.Qubits n`. -/
theorem toQuantumCircuit_eval_ket {n : ℕ} (C : RevCircuit n) (v : Fin n → Bool) :
    (toQuantumCircuit C).eval (ket v) = ket (evalBit C v) := by
  induction C generalizing v with
  | nil => simp
  | cons g rest ih =>
    simp only [toQuantumCircuit_cons, Circuit.eval_cons, g.eval_toPlacedGate_ket, evalBit_cons]
    exact ih (g.evalBit v)

/-- The unitary of `C.reverse` is a left inverse of the unitary of `C`. -/
theorem toQuantumCircuit_reverse_matrix_mul {n : ℕ} (C : RevCircuit n) :
    (toQuantumCircuit C.reverse).matrix * (toQuantumCircuit C).matrix = 1 := by
  induction C with
  | nil => simp
  | cons g rest ih =>
    rw [List.reverse_cons, toQuantumCircuit_append, toQuantumCircuit_cons,
      Circuit.matrix_append, Circuit.matrix_cons, toQuantumCircuit_cons, toQuantumCircuit_nil,
      Circuit.matrix_cons, Circuit.matrix_nil, one_mul]
    calc
      (g.toPlacedGate.matrix * (toQuantumCircuit rest.reverse).matrix) *
          ((toQuantumCircuit rest).matrix * g.toPlacedGate.matrix)
          = g.toPlacedGate.matrix *
              (((toQuantumCircuit rest.reverse).matrix * (toQuantumCircuit rest).matrix) *
                g.toPlacedGate.matrix) := by
            simp only [mul_assoc]
      _ = g.toPlacedGate.matrix * g.toPlacedGate.matrix := by rw [ih, one_mul]
      _ = 1 := g.toPlacedGate_matrix_mul_self

/-- Running `C.reverse` after `C` is the identity on every quantum superposition
`ψ : Cslib.Quantum.Qubits n`. -/
theorem toQuantumCircuit_reverse_eval {n : ℕ} (C : RevCircuit n) (ψ : Qubits n) :
    (toQuantumCircuit C.reverse).eval ((toQuantumCircuit C).eval ψ) = ψ := by
  rw [← Circuit.eval_append, ← toQuantumCircuit_append]
  simp only [Circuit.eval, toQuantumCircuit_append, Circuit.matrix_append,
    toQuantumCircuit_reverse_matrix_mul, unitaryEquiv_one]

/-- Running `C` after `C.reverse` is the identity on every quantum superposition
`ψ : Cslib.Quantum.Qubits n`. -/
theorem toQuantumCircuit_eval_reverse {n : ℕ} (C : RevCircuit n) (ψ : Qubits n) :
    (toQuantumCircuit C).eval ((toQuantumCircuit C.reverse).eval ψ) = ψ := by
  simpa using toQuantumCircuit_reverse_eval C.reverse ψ

/-- Embed a `RevCircuit m` into an `n`-qubit register along `e : Fin m ↪ Fin n`. -/
def embed {m n : ℕ} (e : Fin m ↪ Fin n) (C : RevCircuit m) : RevCircuit n :=
  C.map (NctSwapGate.embed e)

/-- Embedding the empty circuit yields the empty circuit. -/
@[simp]
theorem embed_nil {m n : ℕ} (e : Fin m ↪ Fin n) : embed e ([] : RevCircuit m) = [] := by rfl

/-- Embedding a cons embeds the head gate and the tail. -/
@[simp]
theorem embed_cons {m n : ℕ} (e : Fin m ↪ Fin n) (g : NctSwapGate m) (C : RevCircuit m) :
    embed e (g :: C) = g.embed e :: embed e C := by
  rfl

/-- Embedding distributes over concatenation. -/
@[simp]
theorem embed_append {m n : ℕ} (e : Fin m ↪ Fin n) (C D : RevCircuit m) :
    embed e (C ++ D) = embed e C ++ embed e D :=
  List.map_append

/-- Embedding commutes with gate reversal. -/
@[simp]
theorem embed_reverse {m n : ℕ} (e : Fin m ↪ Fin n) (C : RevCircuit m) :
    embed e C.reverse = (embed e C).reverse :=
  List.map_reverse

/-- Embedding along composed wire embeddings composes. -/
theorem embed_embed {k m n : ℕ} (e₁ : Fin k ↪ Fin m) (e₂ : Fin m ↪ Fin n) (C : RevCircuit k) :
    embed e₂ (embed e₁ C) = embed (e₁.trans e₂) C := by
  induction C with
  | nil => rfl
  | cons g rest ih =>
    rw [embed_cons, embed_cons, embed_cons, ih]
    congr 1
    cases g <;> rfl

/-- An embedded circuit acts on wires in the image of `e` as the inner circuit on `v ∘ e`. -/
theorem evalBit_embed_on {m n : ℕ} (e : Fin m ↪ Fin n) (C : RevCircuit m) (v : Fin n → Bool)
    (i : Fin m) : evalBit (embed e C) v (e i) = evalBit C (v ∘ e) i := by
  induction C generalizing v with
  | nil => rfl
  | cons g rest ih =>
    rw [embed_cons, evalBit_cons, evalBit_cons]
    have hcomp : (g.embed e).evalBit v ∘ e = g.evalBit (v ∘ e) :=
      funext (g.evalBit_embed_on e v)
    rw [ih ((g.embed e).evalBit v), hcomp]

/-- An embedded circuit leaves wires outside the image of `e` untouched. -/
theorem evalBit_embed_off {m n : ℕ} (e : Fin m ↪ Fin n) (C : RevCircuit m) (v : Fin n → Bool)
    (j : Fin n) (hj : ∀ i, e i ≠ j) : evalBit (embed e C) v j = v j := by
  induction C generalizing v with
  | nil => rfl
  | cons g rest ih =>
    rw [embed_cons, evalBit_cons, ih ((g.embed e).evalBit v), g.evalBit_embed_off e v j hj]

/-! ### Parallel CNOT, parallel SWAP, and permutation SWAP layers -/

/-- A parallel layer of `k` CNOT gates XORing wire `src i` into wire `dst i` for each `i : Fin k`
on disjoint registers `src` and `dst`. -/
def xorLayer {k n : ℕ} (src dst : Fin k ↪ Fin n) (hdisj : ∀ i j, src i ≠ dst j) :
    RevCircuit n :=
  (List.finRange k).map fun i ↦ NctSwapGate.cx (src i) (dst i) (hdisj i i)

private theorem evalBit_xorLayer_aux {k n : ℕ} (src dst : Fin k ↪ Fin n)
    (hdisj : ∀ i j, src i ≠ dst j) (l : List (Fin k)) (hl : l.Nodup) (v : Fin n → Bool) :
    (∀ i ∈ l, evalBit (l.map fun r ↦ NctSwapGate.cx (src r) (dst r) (hdisj r r)) v (dst i) =
      (v (dst i) ^^ v (src i))) ∧
    (∀ j : Fin n, (∀ i ∈ l, dst i ≠ j) →
      evalBit (l.map fun r ↦ NctSwapGate.cx (src r) (dst r) (hdisj r r)) v j = v j) := by
  induction l generalizing v with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨ha, hrest⟩ := List.nodup_cons.mp hl
    have hstep := ih hrest ((NctSwapGate.cx (src a) (dst a) (hdisj a a)).evalBit v)
    constructor
    · intro i hi
      simp only [List.map_cons, evalBit_cons]
      rcases List.mem_cons.mp hi with rfl | hmem
      · have hnot : ∀ r ∈ rest, dst r ≠ dst i := fun r hr h ↦ ha (dst.injective h ▸ hr)
        rw [hstep.2 (dst i) hnot]
        simp [NctSwapGate.evalBit]
      · rw [hstep.1 i hmem]
        have hne1 : dst i ≠ dst a := fun h ↦ ha (dst.injective h ▸ hmem)
        have hne2 : src i ≠ dst a := hdisj i a
        simp [NctSwapGate.evalBit, hne1, hne2]
    · intro j hj
      simp only [List.map_cons, evalBit_cons]
      rw [hstep.2 j (fun r hr ↦ hj r (List.mem_cons_of_mem a hr))]
      have hne : j ≠ dst a := (hj a (List.mem_cons_self ..)).symm
      simp [NctSwapGate.evalBit, hne]

/-- `xorLayer` XORs `v (src i)` into `v (dst i)` at every destination wire `dst i`. -/
theorem evalBit_xorLayer_dst {k n : ℕ} (src dst : Fin k ↪ Fin n) (hdisj : ∀ i j, src i ≠ dst j)
    (v : Fin n → Bool) (i : Fin k) :
    evalBit (xorLayer src dst hdisj) v (dst i) = (v (dst i) ^^ v (src i)) :=
  (evalBit_xorLayer_aux src dst hdisj (List.finRange k) (List.nodup_finRange k) v).1 i
    (List.mem_finRange i)

/-- `xorLayer` leaves every wire outside the range of `dst` unchanged. -/
theorem evalBit_xorLayer_other {k n : ℕ} (src dst : Fin k ↪ Fin n) (hdisj : ∀ i j, src i ≠ dst j)
    (v : Fin n → Bool) (j : Fin n) (hj : ∀ i, dst i ≠ j) :
    evalBit (xorLayer src dst hdisj) v j = v j :=
  (evalBit_xorLayer_aux src dst hdisj (List.finRange k) (List.nodup_finRange k) v).2 j
    (fun i _ ↦ hj i)

/-- A parallel layer of `k` SWAP gates exchanging disjoint registers `a` and `b`. -/
def swapLayer {k n : ℕ} (a b : Fin k ↪ Fin n) (hdisj : ∀ i j, a i ≠ b j) : RevCircuit n :=
  (List.finRange k).map fun i ↦ NctSwapGate.swap (a i) (b i) (hdisj i i)

private theorem evalBit_swapLayer_aux {k n : ℕ} (a b : Fin k ↪ Fin n)
    (hdisj : ∀ i j, a i ≠ b j) (l : List (Fin k)) (hl : l.Nodup) (v : Fin n → Bool) :
    (∀ i ∈ l, evalBit (l.map fun r ↦ NctSwapGate.swap (a r) (b r) (hdisj r r)) v (a i) =
      v (b i)) ∧
    (∀ i ∈ l, evalBit (l.map fun r ↦ NctSwapGate.swap (a r) (b r) (hdisj r r)) v (b i) =
      v (a i)) ∧
    (∀ j : Fin n, (∀ i ∈ l, a i ≠ j ∧ b i ≠ j) →
      evalBit (l.map fun r ↦ NctSwapGate.swap (a r) (b r) (hdisj r r)) v j = v j) := by
  induction l generalizing v with
  | nil => simp
  | cons r rest ih =>
    obtain ⟨hr, hrest⟩ := List.nodup_cons.mp hl
    have hstep := ih hrest ((NctSwapGate.swap (a r) (b r) (hdisj r r)).evalBit v)
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      simp only [List.map_cons, evalBit_cons]
      rcases List.mem_cons.mp hi with rfl | hmem
      · rw [hstep.2.2 (a i) (fun s hs ↦ ⟨fun h ↦ hr (a.injective h ▸ hs), (hdisj i s).symm⟩)]
        simp [NctSwapGate.evalBit]
      · rw [hstep.1 i hmem]
        have h1 : b i ≠ a r := (hdisj r i).symm
        have h2 : b i ≠ b r := fun h ↦ hr (b.injective h ▸ hmem)
        simp [NctSwapGate.evalBit, Equiv.swap_apply_of_ne_of_ne h1 h2]
    · intro i hi
      simp only [List.map_cons, evalBit_cons]
      rcases List.mem_cons.mp hi with rfl | hmem
      · rw [hstep.2.2 (b i) (fun s hs ↦ ⟨hdisj s i, fun h ↦ hr (b.injective h ▸ hs)⟩)]
        simp [NctSwapGate.evalBit]
      · rw [hstep.2.1 i hmem]
        have h1 : a i ≠ a r := fun h ↦ hr (a.injective h ▸ hmem)
        have h2 : a i ≠ b r := hdisj i r
        simp [NctSwapGate.evalBit, Equiv.swap_apply_of_ne_of_ne h1 h2]
    · intro j hj
      simp only [List.map_cons, evalBit_cons]
      rw [hstep.2.2 j (fun s hs ↦ hj s (List.mem_cons_of_mem r hs))]
      have h1 : j ≠ a r := (hj r (List.mem_cons_self ..)).1.symm
      have h2 : j ≠ b r := (hj r (List.mem_cons_self ..)).2.symm
      simp [NctSwapGate.evalBit, Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- `swapLayer` moves `v (b i)` into wire `a i`. -/
theorem evalBit_swapLayer_left {k n : ℕ} (a b : Fin k ↪ Fin n) (hdisj : ∀ i j, a i ≠ b j)
    (v : Fin n → Bool) (i : Fin k) :
    evalBit (swapLayer a b hdisj) v (a i) = v (b i) :=
  (evalBit_swapLayer_aux a b hdisj (List.finRange k) (List.nodup_finRange k) v).1 i
    (List.mem_finRange i)

/-- `swapLayer` moves `v (a i)` into wire `b i`. -/
theorem evalBit_swapLayer_right {k n : ℕ} (a b : Fin k ↪ Fin n) (hdisj : ∀ i j, a i ≠ b j)
    (v : Fin n → Bool) (i : Fin k) :
    evalBit (swapLayer a b hdisj) v (b i) = v (a i) :=
  (evalBit_swapLayer_aux a b hdisj (List.finRange k) (List.nodup_finRange k) v).2.1 i
    (List.mem_finRange i)

/-- `swapLayer` leaves wires outside `a` and `b` unchanged. -/
theorem evalBit_swapLayer_other {k n : ℕ} (a b : Fin k ↪ Fin n) (hdisj : ∀ i j, a i ≠ b j)
    (v : Fin n → Bool) (j : Fin n) (ha : ∀ i, a i ≠ j) (hb : ∀ i, b i ≠ j) :
    evalBit (swapLayer a b hdisj) v j = v j :=
  (evalBit_swapLayer_aux a b hdisj (List.finRange k) (List.nodup_finRange k) v).2.2 j
    (fun i _ ↦ ⟨ha i, hb i⟩)

/-- A circuit built purely from a list of distinct wire-swap pairs. -/
def swapSeq {n : ℕ} (ps : List { p : Fin n × Fin n // p.1 ≠ p.2 }) : RevCircuit n :=
  ps.map fun p ↦ NctSwapGate.swap p.1.1 p.1.2 p.2

/-- `swapSeq` on a cons prepends the head `SWAP` gate. -/
@[simp]
theorem swapSeq_cons {n : ℕ} (p : { p : Fin n × Fin n // p.1 ≠ p.2 })
    (ps : List { p : Fin n × Fin n // p.1 ≠ p.2 }) :
    swapSeq (p :: ps) = NctSwapGate.swap p.1.1 p.1.2 p.2 :: swapSeq ps := by
  rfl

/-- The index permutation realized by `swapSeq ps` on bit strings (`evalBit (swapSeq ps) v =
v ∘ swapSeqPerm ps`). -/
@[expose]
def swapSeqPerm {n : ℕ} : List { p : Fin n × Fin n // p.1 ≠ p.2 } → Equiv.Perm (Fin n)
  | [] => Equiv.refl (Fin n)
  | p :: ps => (swapSeqPerm ps).trans (Equiv.swap p.1.1 p.1.2)

/-- Evaluating `swapSeq ps` on a basis string `v` composes `v` with `swapSeqPerm ps`. -/
theorem evalBit_swapSeq {n : ℕ} (ps : List { p : Fin n × Fin n // p.1 ≠ p.2 })
    (v : Fin n → Bool) :
    evalBit (swapSeq ps) v = v ∘ swapSeqPerm ps := by
  induction ps generalizing v with
  | nil => rfl
  | cons p rest ih =>
    rw [swapSeq_cons, evalBit_cons, ih]
    funext i
    rfl

/-! ### Gate counts, Shende–Markov quantum cost, and ASAP quantum depth (`main.tex:345, 369`) -/

/-- Number of `NOT` (`X`) gates in a reversible circuit. -/
def notCount {n : ℕ} : RevCircuit n → ℕ
  | [] => 0
  | NctSwapGate.x _ :: C => notCount C + 1
  | _ :: C => notCount C

/-- Number of `CNOT` (`CX`) gates in a reversible circuit. -/
def cnotCount {n : ℕ} : RevCircuit n → ℕ
  | [] => 0
  | NctSwapGate.cx _ _ _ :: C => cnotCount C + 1
  | _ :: C => cnotCount C

/-- Number of Toffoli (`CCNOT` / `CCX`) gates in a reversible circuit. -/
def ccnotCount {n : ℕ} : RevCircuit n → ℕ
  | [] => 0
  | NctSwapGate.ccx _ _ _ _ _ _ :: C => ccnotCount C + 1
  | _ :: C => ccnotCount C

/-- Number of `SWAP` gates in a reversible circuit. -/
def swapCount {n : ℕ} : RevCircuit n → ℕ
  | [] => 0
  | NctSwapGate.swap _ _ _ :: C => swapCount C + 1
  | _ :: C => swapCount C

/-- Total non-SWAP (`NOT + CNOT + CCNOT`) gate count (`main.tex:355`). -/
def nctGateCount {n : ℕ} (C : RevCircuit n) : ℕ :=
  notCount C + cnotCount C + ccnotCount C

/-- Quantum cost metric of Shende–Markov (`main.tex:345`): `NOT = 1`, `CNOT = 1`,
`CCNOT = 5`, `SWAP = 0`. -/
def quantumCost {n : ℕ} (C : RevCircuit n) : ℕ :=
  notCount C + cnotCount C + 5 * ccnotCount C

/-- The empty circuit has `0` NOT gates. -/
@[simp]
theorem notCount_nil {n : ℕ} : notCount ([] : RevCircuit n) = 0 := by rfl

/-- The empty circuit has `0` CNOT gates. -/
@[simp]
theorem cnotCount_nil {n : ℕ} : cnotCount ([] : RevCircuit n) = 0 := by rfl

/-- The empty circuit has `0` CCNOT gates. -/
@[simp]
theorem ccnotCount_nil {n : ℕ} : ccnotCount ([] : RevCircuit n) = 0 := by rfl

/-- `notCount` increments on an `x` gate. -/
@[simp]
theorem notCount_cons_x {n : ℕ} (t : Fin n) (C : RevCircuit n) :
    notCount (NctSwapGate.x t :: C) = notCount C + 1 := by rfl

/-- `notCount` ignores a `cx` gate. -/
@[simp]
theorem notCount_cons_cx {n : ℕ} (c t : Fin n) (h : c ≠ t) (C : RevCircuit n) :
    notCount (NctSwapGate.cx c t h :: C) = notCount C := by rfl

/-- `notCount` ignores a `ccx` gate. -/
@[simp]
theorem notCount_cons_ccx {n : ℕ} (c₁ c₂ t : Fin n) (h₁₂ : c₁ ≠ c₂) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t)
    (C : RevCircuit n) :
    notCount (NctSwapGate.ccx c₁ c₂ t h₁₂ h₁ h₂ :: C) = notCount C := by rfl

/-- `notCount` ignores a `swap` gate. -/
@[simp]
theorem notCount_cons_swap {n : ℕ} (a b : Fin n) (h : a ≠ b) (C : RevCircuit n) :
    notCount (NctSwapGate.swap a b h :: C) = notCount C := by rfl

/-- `cnotCount` ignores an `x` gate. -/
@[simp]
theorem cnotCount_cons_x {n : ℕ} (t : Fin n) (C : RevCircuit n) :
    cnotCount (NctSwapGate.x t :: C) = cnotCount C := by rfl

/-- `cnotCount` increments on a `cx` gate. -/
@[simp]
theorem cnotCount_cons_cx {n : ℕ} (c t : Fin n) (h : c ≠ t) (C : RevCircuit n) :
    cnotCount (NctSwapGate.cx c t h :: C) = cnotCount C + 1 := by rfl

/-- `cnotCount` ignores a `ccx` gate. -/
@[simp]
theorem cnotCount_cons_ccx {n : ℕ} (c₁ c₂ t : Fin n) (h₁₂ : c₁ ≠ c₂) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t)
    (C : RevCircuit n) :
    cnotCount (NctSwapGate.ccx c₁ c₂ t h₁₂ h₁ h₂ :: C) = cnotCount C := by rfl

/-- `cnotCount` ignores a `swap` gate. -/
@[simp]
theorem cnotCount_cons_swap {n : ℕ} (a b : Fin n) (h : a ≠ b) (C : RevCircuit n) :
    cnotCount (NctSwapGate.swap a b h :: C) = cnotCount C := by rfl

/-- `ccnotCount` ignores an `x` gate. -/
@[simp]
theorem ccnotCount_cons_x {n : ℕ} (t : Fin n) (C : RevCircuit n) :
    ccnotCount (NctSwapGate.x t :: C) = ccnotCount C := by rfl

/-- `ccnotCount` ignores a `cx` gate. -/
@[simp]
theorem ccnotCount_cons_cx {n : ℕ} (c t : Fin n) (h : c ≠ t) (C : RevCircuit n) :
    ccnotCount (NctSwapGate.cx c t h :: C) = ccnotCount C := by rfl

/-- `ccnotCount` increments on a `ccx` gate. -/
@[simp]
theorem ccnotCount_cons_ccx {n : ℕ} (c₁ c₂ t : Fin n) (h₁₂ : c₁ ≠ c₂) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t)
    (C : RevCircuit n) :
    ccnotCount (NctSwapGate.ccx c₁ c₂ t h₁₂ h₁ h₂ :: C) = ccnotCount C + 1 := by rfl

/-- `ccnotCount` ignores a `swap` gate. -/
@[simp]
theorem ccnotCount_cons_swap {n : ℕ} (a b : Fin n) (h : a ≠ b) (C : RevCircuit n) :
    ccnotCount (NctSwapGate.swap a b h :: C) = ccnotCount C := by rfl

/-- `nctGateCount` equals the sum of NOT, CNOT, and CCNOT counts. -/
theorem nctGateCount_eq_sum {n : ℕ} (C : RevCircuit n) :
    nctGateCount C = notCount C + cnotCount C + ccnotCount C := by
  rfl

/-- `quantumCost` equals `NOT + CNOT + 5 * CCNOT`. -/
theorem quantumCost_eq_weighted_sum {n : ℕ} (C : RevCircuit n) :
    quantumCost C = notCount C + cnotCount C + 5 * ccnotCount C := by
  rfl

/-- `notCount` is additive under circuit concatenation. -/
@[simp]
theorem notCount_append {n : ℕ} (C D : RevCircuit n) :
    notCount (C ++ D) = notCount C + notCount D := by
  induction C with
  | nil => simp
  | cons g rest ih =>
    cases g <;> simp [ih]
    omega

/-- `cnotCount` is additive under circuit concatenation. -/
@[simp]
theorem cnotCount_append {n : ℕ} (C D : RevCircuit n) :
    cnotCount (C ++ D) = cnotCount C + cnotCount D := by
  induction C with
  | nil => simp
  | cons g rest ih =>
    cases g <;> simp [ih]
    omega

/-- `ccnotCount` is additive under circuit concatenation. -/
@[simp]
theorem ccnotCount_append {n : ℕ} (C D : RevCircuit n) :
    ccnotCount (C ++ D) = ccnotCount C + ccnotCount D := by
  induction C with
  | nil => simp
  | cons g rest ih =>
    cases g <;> simp [ih]
    omega

/-- `notCount` is preserved by gate reversal. -/
@[simp]
theorem notCount_reverse {n : ℕ} (C : RevCircuit n) : notCount C.reverse = notCount C := by
  induction C with
  | nil => rfl
  | cons g rest ih => cases g <;> simp [ih]

/-- `cnotCount` is preserved by gate reversal. -/
@[simp]
theorem cnotCount_reverse {n : ℕ} (C : RevCircuit n) : cnotCount C.reverse = cnotCount C := by
  induction C with
  | nil => rfl
  | cons g rest ih => cases g <;> simp [ih]

/-- `ccnotCount` is preserved by gate reversal. -/
@[simp]
theorem ccnotCount_reverse {n : ℕ} (C : RevCircuit n) : ccnotCount C.reverse = ccnotCount C := by
  induction C with
  | nil => rfl
  | cons g rest ih => cases g <;> simp [ih]

/-- `notCount` is preserved by wire embedding. -/
@[simp]
theorem notCount_embed {m n : ℕ} (e : Fin m ↪ Fin n) (C : RevCircuit m) :
    notCount (embed e C) = notCount C := by
  induction C with
  | nil => rfl
  | cons g rest ih => cases g <;> simp [embed_cons, NctSwapGate.embed, ih]

/-- `cnotCount` is preserved by wire embedding. -/
@[simp]
theorem cnotCount_embed {m n : ℕ} (e : Fin m ↪ Fin n) (C : RevCircuit m) :
    cnotCount (embed e C) = cnotCount C := by
  induction C with
  | nil => rfl
  | cons g rest ih => cases g <;> simp [embed_cons, NctSwapGate.embed, ih]

/-- `ccnotCount` is preserved by wire embedding. -/
@[simp]
theorem ccnotCount_embed {m n : ℕ} (e : Fin m ↪ Fin n) (C : RevCircuit m) :
    ccnotCount (embed e C) = ccnotCount C := by
  induction C with
  | nil => rfl
  | cons g rest ih => cases g <;> simp [embed_cons, NctSwapGate.embed, ih]

/-- `nctGateCount` is additive under circuit concatenation. -/
@[simp]
theorem nctGateCount_append {n : ℕ} (C D : RevCircuit n) :
    nctGateCount (C ++ D) = nctGateCount C + nctGateCount D := by
  simp only [nctGateCount, notCount_append, cnotCount_append, ccnotCount_append]
  omega

/-- `quantumCost` is additive under circuit concatenation. -/
@[simp]
theorem quantumCost_append {n : ℕ} (C D : RevCircuit n) :
    quantumCost (C ++ D) = quantumCost C + quantumCost D := by
  simp only [quantumCost, notCount_append, cnotCount_append, ccnotCount_append]
  omega

/-- `quantumCost` is preserved by gate reversal. -/
@[simp]
theorem quantumCost_reverse {n : ℕ} (C : RevCircuit n) :
    quantumCost C.reverse = quantumCost C := by
  simp [quantumCost]

/-- `quantumCost` is preserved by wire embedding. -/
@[simp]
theorem quantumCost_embed {m n : ℕ} (e : Fin m ↪ Fin n) (C : RevCircuit m) :
    quantumCost (embed e C) = quantumCost C := by
  simp [quantumCost]

/-- `xorLayer` contains `0` NOT gates. -/
@[simp]
theorem notCount_xorLayer {k n : ℕ} (src dst : Fin k ↪ Fin n) (hdisj : ∀ i j, src i ≠ dst j) :
    notCount (xorLayer src dst hdisj) = 0 := by
  have h : ∀ l : List (Fin k),
      notCount (l.map fun i ↦ NctSwapGate.cx (src i) (dst i) (hdisj i i)) = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons _ _ ih => simpa using ih
  exact h (List.finRange k)

/-- `xorLayer` contains `k` CNOT gates. -/
@[simp]
theorem cnotCount_xorLayer {k n : ℕ} (src dst : Fin k ↪ Fin n) (hdisj : ∀ i j, src i ≠ dst j) :
    cnotCount (xorLayer src dst hdisj) = k := by
  have h : ∀ l : List (Fin k),
      cnotCount (l.map fun i ↦ NctSwapGate.cx (src i) (dst i) (hdisj i i)) = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons _ _ ih => simpa using ih
  simpa [xorLayer] using h (List.finRange k)

/-- `xorLayer` contains `0` CCNOT gates. -/
@[simp]
theorem ccnotCount_xorLayer {k n : ℕ} (src dst : Fin k ↪ Fin n) (hdisj : ∀ i j, src i ≠ dst j) :
    ccnotCount (xorLayer src dst hdisj) = 0 := by
  have h : ∀ l : List (Fin k),
      ccnotCount (l.map fun i ↦ NctSwapGate.cx (src i) (dst i) (hdisj i i)) = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons _ _ ih => simpa using ih
  exact h (List.finRange k)

/-- `swapLayer` has zero NOT, CNOT, and CCNOT gates. -/
@[simp]
theorem notCount_swapLayer {k n : ℕ} (a b : Fin k ↪ Fin n) (hdisj : ∀ i j, a i ≠ b j) :
    notCount (swapLayer a b hdisj) = 0 := by
  have h : ∀ l : List (Fin k),
      notCount (l.map fun i ↦ NctSwapGate.swap (a i) (b i) (hdisj i i)) = 0 := by
    intro l; induction l with | nil => rfl | cons _ _ ih => simpa using ih
  exact h (List.finRange k)

/-- `swapLayer` has zero CNOT gates. -/
@[simp]
theorem cnotCount_swapLayer {k n : ℕ} (a b : Fin k ↪ Fin n) (hdisj : ∀ i j, a i ≠ b j) :
    cnotCount (swapLayer a b hdisj) = 0 := by
  have h : ∀ l : List (Fin k),
      cnotCount (l.map fun i ↦ NctSwapGate.swap (a i) (b i) (hdisj i i)) = 0 := by
    intro l; induction l with | nil => rfl | cons _ _ ih => simpa using ih
  exact h (List.finRange k)

/-- `swapLayer` has zero CCNOT gates. -/
@[simp]
theorem ccnotCount_swapLayer {k n : ℕ} (a b : Fin k ↪ Fin n) (hdisj : ∀ i j, a i ≠ b j) :
    ccnotCount (swapLayer a b hdisj) = 0 := by
  have h : ∀ l : List (Fin k),
      ccnotCount (l.map fun i ↦ NctSwapGate.swap (a i) (b i) (hdisj i i)) = 0 := by
    intro l; induction l with | nil => rfl | cons _ _ ih => simpa using ih
  exact h (List.finRange k)

/-- `swapSeq` has zero NOT gates. -/
@[simp]
theorem notCount_swapSeq {n : ℕ} (ps : List { p : Fin n × Fin n // p.1 ≠ p.2 }) :
    notCount (swapSeq ps) = 0 := by
  induction ps with | nil => rfl | cons _ _ ih => simpa [swapSeq] using ih

/-- `swapSeq` has zero CNOT gates. -/
@[simp]
theorem cnotCount_swapSeq {n : ℕ} (ps : List { p : Fin n × Fin n // p.1 ≠ p.2 }) :
    cnotCount (swapSeq ps) = 0 := by
  induction ps with | nil => rfl | cons _ _ ih => simpa [swapSeq] using ih

/-- `swapSeq` has zero CCNOT gates. -/
@[simp]
theorem ccnotCount_swapSeq {n : ℕ} (ps : List { p : Fin n × Fin n // p.1 ≠ p.2 }) :
    ccnotCount (swapSeq ps) = 0 := by
  induction ps with | nil => rfl | cons _ _ ih => simpa [swapSeq] using ih

/-- `swapSeq` has zero quantum cost (`main.tex:324`). -/
@[simp]
theorem quantumCost_swapSeq {n : ℕ} (ps : List { p : Fin n × Fin n // p.1 ≠ p.2 }) :
    quantumCost (swapSeq ps) = 0 := by
  simp [quantumCost]

/-- `swapLayer` has zero quantum cost. -/
@[simp]
theorem quantumCost_swapLayer {k n : ℕ} (a b : Fin k ↪ Fin n) (hdisj : ∀ i j, a i ≠ b j) :
    quantumCost (swapLayer a b hdisj) = 0 := by
  simp [quantumCost]

/-- ASAP per-wire timestamps after executing circuit `C` starting from initial timestamps `init`. -/
@[expose]
def wireDepths {n : ℕ} (C : RevCircuit n) (init : Fin n → ℕ) : Fin n → ℕ :=
  C.foldl (fun wt g ↦ g.stepWireDepth wt) init

/-- `wireDepths` on the empty circuit returns `init`. -/
@[simp]
theorem wireDepths_nil {n : ℕ} (init : Fin n → ℕ) : wireDepths ([] : RevCircuit n) init = init := by
  rfl

/-- `wireDepths` on a cons steps the head gate first. -/
@[simp]
theorem wireDepths_cons {n : ℕ} (g : NctSwapGate n) (C : RevCircuit n) (init : Fin n → ℕ) :
    wireDepths (g :: C) init = wireDepths C (g.stepWireDepth init) := by
  rfl

/-- `wireDepths` on a concatenation composes sequentially. -/
@[simp]
theorem wireDepths_append {n : ℕ} (C D : RevCircuit n) (init : Fin n → ℕ) :
    wireDepths (C ++ D) init = wireDepths D (wireDepths C init) :=
  List.foldl_append

/-- `wireDepths` is pointwise monotone in the initial timestamp profile. -/
theorem wireDepths_mono {n : ℕ} (C : RevCircuit n) {wt₁ wt₂ : Fin n → ℕ}
    (h : ∀ i, wt₁ i ≤ wt₂ i) (i : Fin n) :
    wireDepths C wt₁ i ≤ wireDepths C wt₂ i := by
  induction C generalizing wt₁ wt₂ with
  | nil => exact h i
  | cons g rest ih => exact ih (g.stepWireDepth_mono h)

/-- `wireDepths` commutes with uniform constant shifts. -/
theorem wireDepths_add_const {n : ℕ} (C : RevCircuit n) (wt : Fin n → ℕ) (d : ℕ) (i : Fin n) :
    wireDepths C (fun j ↦ wt j + d) i = wireDepths C wt i + d := by
  induction C generalizing wt with
  | nil => rfl
  | cons g rest ih =>
    simp only [wireDepths_cons]
    have hstep : g.stepWireDepth (fun j ↦ wt j + d) = fun j ↦ g.stepWireDepth wt j + d :=
      funext (g.stepWireDepth_add_const wt d)
    rw [hstep, ih]

/-- `wireDepths` of an embedded circuit on image wires equals the inner circuit's `wireDepths`. -/
theorem wireDepths_embed_on {m n : ℕ} (e : Fin m ↪ Fin n) (C : RevCircuit m) (wt : Fin n → ℕ)
    (i : Fin m) : wireDepths (embed e C) wt (e i) = wireDepths C (wt ∘ e) i := by
  induction C generalizing wt with
  | nil => rfl
  | cons g rest ih =>
    rw [embed_cons, wireDepths_cons, wireDepths_cons]
    have hcomp : (g.embed e).stepWireDepth wt ∘ e = g.stepWireDepth (wt ∘ e) :=
      funext (g.stepWireDepth_embed_on e wt)
    rw [ih, hcomp]

/-- `wireDepths` of an embedded circuit leaves wires outside `e` untouched. -/
theorem wireDepths_embed_off {m n : ℕ} (e : Fin m ↪ Fin n) (C : RevCircuit m) (wt : Fin n → ℕ)
    (j : Fin n) (hj : ∀ i, e i ≠ j) : wireDepths (embed e C) wt j = wt j := by
  induction C generalizing wt with
  | nil => rfl
  | cons g rest ih =>
    rw [embed_cons, wireDepths_cons, ih, g.stepWireDepth_embed_off e wt j hj]

/-- ASAP quantum circuit depth (`main.tex:369-372`): maximum completion layer across all `n` wires
starting from layer `0`, with Toffoli decomposition depth `7`, single/CNOT depth `1`, and
zero-depth wire-relabeling `SWAP`. -/
@[expose]
def quantumDepth {n : ℕ} (C : RevCircuit n) : ℕ :=
  Finset.univ.sup (wireDepths C 0)

/-- The empty circuit has zero quantum depth. -/
@[simp]
theorem quantumDepth_nil {n : ℕ} : quantumDepth ([] : RevCircuit n) = 0 := by
  simp [quantumDepth]

/-- Every wire finishes by `quantumDepth C`. -/
theorem wireDepths_zero_le_quantumDepth {n : ℕ} (C : RevCircuit n) (i : Fin n) :
    wireDepths C 0 i ≤ quantumDepth C :=
  Finset.le_sup (f := wireDepths C 0) (Finset.mem_univ i)

/-- Subadditivity of ASAP quantum depth under sequential composition:
`quantumDepth (C ++ D) ≤ quantumDepth C + quantumDepth D`. -/
theorem quantumDepth_append_le {n : ℕ} (C D : RevCircuit n) :
    quantumDepth (C ++ D) ≤ quantumDepth C + quantumDepth D := by
  refine Finset.sup_le fun i _ ↦ ?_
  rw [wireDepths_append]
  have h1 : wireDepths D (wireDepths C 0) i ≤ wireDepths D (fun _ ↦ quantumDepth C) i :=
    wireDepths_mono D (fun j ↦ wireDepths_zero_le_quantumDepth C j) i
  have h2 : wireDepths D (fun _ ↦ quantumDepth C) i = wireDepths D 0 i + quantumDepth C := by
    simpa [Pi.zero_apply] using wireDepths_add_const D 0 (quantumDepth C) i
  have h3 : wireDepths D 0 i ≤ quantumDepth D := wireDepths_zero_le_quantumDepth D i
  omega

/-- Embedding a circuit into a larger register preserves its ASAP quantum depth. -/
@[simp]
theorem quantumDepth_embed {m n : ℕ} (e : Fin m ↪ Fin n) (C : RevCircuit m) :
    quantumDepth (embed e C) = quantumDepth C := by
  apply le_antisymm
  · refine Finset.sup_le fun j _ ↦ ?_
    by_cases hj : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [wireDepths_embed_on]
      exact Finset.le_sup (f := wireDepths C 0) (Finset.mem_univ i)
    · rw [wireDepths_embed_off e C 0 j (fun i h ↦ hj ⟨i, h⟩)]
      exact Nat.zero_le _
  · refine Finset.sup_le fun i _ ↦ ?_
    have h := wireDepths_zero_le_quantumDepth (embed e C) (e i)
    simpa [wireDepths_embed_on] using h

/-- Pure SWAP sequences add zero quantum depth (`main.tex:324`). -/
@[simp]
theorem quantumDepth_swapSeq {n : ℕ} (ps : List { p : Fin n × Fin n // p.1 ≠ p.2 }) :
    quantumDepth (swapSeq ps) = 0 := by
  have h : ∀ l : List { p : Fin n × Fin n // p.1 ≠ p.2 }, wireDepths (swapSeq l) 0 = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons p rest ih =>
      rw [swapSeq_cons, wireDepths_cons]
      have hz : (NctSwapGate.swap p.1.1 p.1.2 p.2).stepWireDepth 0 = 0 := rfl
      rw [hz, ih]
  simp [quantumDepth, h ps]

/-- A parallel SWAP layer has zero quantum depth. -/
@[simp]
theorem quantumDepth_swapLayer {k n : ℕ} (a b : Fin k ↪ Fin n) (hdisj : ∀ i j, a i ≠ b j) :
    quantumDepth (swapLayer a b hdisj) = 0 := by
  have h : ∀ l : List (Fin k),
      wireDepths (l.map fun i ↦ NctSwapGate.swap (a i) (b i) (hdisj i i)) 0 = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons r rest ih =>
      simp only [List.map_cons, wireDepths_cons]
      have hz : (NctSwapGate.swap (a r) (b r) (hdisj r r)).stepWireDepth 0 = 0 := rfl
      rw [hz, ih]
  simp [quantumDepth, swapLayer, h (List.finRange k)]

/-- A parallel layer of `k` disjoint CNOTs has ASAP quantum depth at most `1` (and exactly `1`
when `0 < k`). -/
theorem quantumDepth_xorLayer_le_one {k n : ℕ} (src dst : Fin k ↪ Fin n)
    (hdisj : ∀ i j, src i ≠ dst j) : quantumDepth (xorLayer src dst hdisj) ≤ 1 := by
  have hcomm : ∀ (l' : List (Fin k)) (wt : Fin n → ℕ) (j : Fin n),
      (∀ i ∈ l', src i ≠ j ∧ dst i ≠ j) →
      wireDepths (l'.map fun i ↦ NctSwapGate.cx (src i) (dst i) (hdisj i i)) wt j = wt j := by
    intro l' wt j hj
    induction l' generalizing wt with
    | nil => rfl
    | cons r rs ihrs =>
      simp only [List.map_cons, wireDepths_cons]
      rw [ihrs _ (fun i hi ↦ hj i (List.mem_cons_of_mem r hi))]
      have hne := hj r (List.mem_cons_self ..)
      simp [NctSwapGate.stepWireDepth, hne.1.symm, hne.2.symm]
  have htouch : ∀ (l' : List (Fin k)), l'.Nodup →
      ∀ (wt : Fin n → ℕ), (∀ i ∈ l', wt (src i) = 0 ∧ wt (dst i) = 0) →
      ∀ j : Fin n, (∃ i ∈ l', src i = j ∨ dst i = j) →
      wireDepths (l'.map fun i ↦ NctSwapGate.cx (src i) (dst i) (hdisj i i)) wt j ≤ 1 := by
    intro l' hl' wt hwt j hj
    induction l' generalizing wt with
    | nil => simp at hj
    | cons r rs ihrs =>
      obtain ⟨hr, hrs⟩ := List.nodup_cons.mp hl'
      simp only [List.map_cons, wireDepths_cons]
      rcases hj with ⟨i, hi, hior⟩
      rcases List.mem_cons.mp hi with rfl | hmem
      · have hnot : ∀ s ∈ rs, src s ≠ j ∧ dst s ≠ j := by
          intro s hs
          rcases hior with rfl | rfl
          · exact ⟨fun h ↦ hr (src.injective h ▸ hs), (hdisj i s).symm⟩
          · exact ⟨hdisj s i, fun h ↦ hr (dst.injective h ▸ hs)⟩
        rw [hcomm rs _ j hnot]
        have h0 := hwt i (List.mem_cons_self ..)
        rcases hior with rfl | rfl
        · simp [NctSwapGate.stepWireDepth, h0.1, h0.2, hdisj i i]
        · simp [NctSwapGate.stepWireDepth, h0.1, h0.2]
      · refine ihrs hrs _ (fun s hs ↦ ?_) ⟨i, hmem, hior⟩
        have h0 := hwt s (List.mem_cons_of_mem r hs)
        have hs1 : src s ≠ src r := fun h ↦ hr (src.injective h ▸ hs)
        have hs2 : src s ≠ dst r := hdisj s r
        have hd1 : dst s ≠ src r := (hdisj r s).symm
        have hd2 : dst s ≠ dst r := fun h ↦ hr (dst.injective h ▸ hs)
        simp [NctSwapGate.stepWireDepth, hs1, hs2, hd1, hd2, h0.1, h0.2]
  refine Finset.sup_le fun j _ ↦ ?_
  by_cases hj : ∃ i ∈ List.finRange k, src i = j ∨ dst i = j
  · exact htouch (List.finRange k) (List.nodup_finRange k) 0 (fun _ _ ↦ ⟨rfl, rfl⟩) j hj
  · have hnot : ∀ i ∈ List.finRange k, src i ≠ j ∧ dst i ≠ j :=
      fun i hi ↦ ⟨fun h ↦ hj ⟨i, hi, Or.inl h⟩, fun h ↦ hj ⟨i, hi, Or.inr h⟩⟩
    rw [xorLayer, hcomm (List.finRange k) 0 j hnot]
    exact Nat.zero_le 1

/-- Parallel composition of identical circuits on pairwise disjoint wire blocks does not increase
the ASAP quantum depth beyond that of a single block. -/
theorem quantumDepth_flatMap_disjoint_le {m n : ℕ} {ι : Type*} (l : List ι)
    (emb : ι → Fin m ↪ Fin n) (C : RevCircuit m)
    (hdisj : l.Pairwise fun a b ↦ ∀ i j, emb a i ≠ emb b j) :
    quantumDepth (l.flatMap fun a ↦ embed (emb a) C) ≤ quantumDepth C := by
  have hwt : ∀ wt : Fin n → ℕ,
      (∀ a ∈ l, ∀ i : Fin m, wt (emb a i) = 0) →
      ∀ j : Fin n,
        wireDepths (l.flatMap fun a ↦ embed (emb a) C) wt j ≤ max (wt j) (quantumDepth C) := by
    induction l with
    | nil =>
      intro wt _ j
      exact le_max_left _ _
    | cons a rest ih =>
      intro wt hwt0 j
      obtain ⟨ha, hrest⟩ := List.pairwise_cons.mp hdisj
      rw [List.flatMap_cons, wireDepths_append]
      have hwt1 : ∀ b ∈ rest, ∀ i : Fin m,
          wireDepths (embed (emb a) C) wt (emb b i) = 0 := by
        intro b hb i
        rw [wireDepths_embed_off (emb a) C wt (emb b i) (fun r ↦ ha b hb r i)]
        exact hwt0 b (List.mem_cons_of_mem a hb) i
      have hstep := ih hrest (wireDepths (embed (emb a) C) wt) hwt1 j
      by_cases hja : ∃ i, emb a i = j
      · obtain ⟨i, rfl⟩ := hja
        have ha0 : wt ∘ emb a = 0 := funext fun r ↦ hwt0 a (List.mem_cons_self ..) r
        rw [wireDepths_embed_on, ha0] at hstep
        have hle : wireDepths C 0 i ≤ quantumDepth C := wireDepths_zero_le_quantumDepth C i
        omega
      · rw [wireDepths_embed_off (emb a) C wt j (fun r h ↦ hja ⟨r, h⟩)] at hstep
        exact hstep
  refine Finset.sup_le fun j _ ↦ ?_
  simpa using hwt 0 (fun _ _ _ ↦ rfl) j

end RevCircuit

end Papers.arxiv_2412_10835
