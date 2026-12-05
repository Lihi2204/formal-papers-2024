module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Guseynov, Nana Liu, "Efficient
   explicit circuit for quantum state preparation of piecewise continuous functions",
   arXiv:2411.01131, https://arxiv.org/abs/2411.01131, DOI: https://doi.org/10.1103/plc3-2jyx.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Quantum State Preparation of Piecewise Continuous Functions

Core mathematical and quantum-circuit definitions for Guseynov & Liu (`arXiv:2411.01131`,
"Efficient explicit circuit for quantum state preparation of piecewise continuous functions"),
built directly on `Cslib.Quantum` (`Qubits`, `Gate`, `PlacedGate`, `Circuit`, `ket`,
`Gate.hadamard`, `Gate.cnot`, `Gate.not`, `Gate.toffoli`) and `Mathlib` (`Matrix.unitaryGroup`,
`Polynomial`, `EuclideanSpace`).

## Main definitions

- `Papers.arxiv_2411_01131.bitsToNat`, `natToBits`, `bitsEquiv`, `binaryNorm`:
  computational-basis bit-string integer indexing and Hamming weight `|i|_b`.
- `Papers.arxiv_2411_01131.joinBits`, `splitBits`, `tensorState`, `ketZero`, `postSelectZero`:
  multi-register qubit state composition and zero-state post-selection.
- `Papers.arxiv_2411_01131.elementaryGateSet`, `oneQubitCount`, `cnotCount`, `adjointCircuit`:
  the elementary `{1-qubit unitaries, CNOT}` gate set and gate counting.
- `Papers.arxiv_2411_01131.multiControlOp`: multi-control unitary `C_U^b` (Definition 1).
- `Papers.arxiv_2411_01131.HasPureAncilla`: pure ancilla register (Definition 2).
- `Papers.arxiv_2411_01131.IsBlockEncoding`, `IsPostSelectedBlockEncoding`:
  strict block-encoding (Definition 3) and post-selected conditional-ancilla block-encoding.
- `Papers.arxiv_2411_01131.coordGrid`, `discreteFunctionState`:
  discretized coordinate grid `x_k = a + k Δx` and normalized quantum state `|ψ⟩^n` (Eqs. 2–3).
- `Papers.arxiv_2411_01131.IsValidPolyComponent`, `IsCoordPolyOracle`:
  parity/boundedness conditions and Coordinate-polynomial-oracle `Ô_{P_s}` (Definition 4).
- `Papers.arxiv_2411_01131.IsCoordSuperpositionUnitary`:
  Coordinate-superposition-unitary `U_x` (Definition 5).
- `Papers.arxiv_2411_01131.rotZ`, `rotY`, `phaseS`, `alternatingPhaseSeq`:
  elementary rotation/phase gates and Alternating phase modulation sequence `U_Φ` (Definition 6).
- `Papers.arxiv_2411_01131.evalPiecewisePoly`, `piecewiseBreakIndex`:
  piecewise polynomial evaluation and discrete breakpoint indexing (Appendix E).
-/

public section

namespace Papers.arxiv_2411_01131

open Cslib.Quantum Matrix Finset Complex
open scoped Real

/-! ### Bit-string indexing, binary norm, and multi-register operations -/

/-- All-zero bit string of length `n`. -/
@[expose] def zeroBits (n : ℕ) : Fin n → Bool := fun _ ↦ false

theorem zeroBits_apply {n : ℕ} (i : Fin n) : zeroBits n i = false := by rfl

/-- Computational-basis zero state `|0⟩^n` in `Qubits n`. -/
noncomputable def ketZero (n : ℕ) : Qubits n := ket (zeroBits n)

theorem ketZero_eq (n : ℕ) : ketZero n = ket (zeroBits n) := by rfl

@[simp]
theorem ketZero_apply_zeroBits (n : ℕ) : (ketZero n).ofLp (zeroBits n) = 1 := by
  simp [ketZero_eq]

/-- Convert a little-endian `n`-bit string `x : Fin n → Bool` to its natural number index
`∑ i, x_i * 2^i < 2^n`. -/
def bitsToNat {n : ℕ} (x : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if x i then 2 ^ (i : ℕ) else 0

theorem bitsToNat_eq_sum {n : ℕ} (x : Fin n → Bool) :
    bitsToNat x = ∑ i : Fin n, if x i then 2 ^ (i : ℕ) else 0 := by rfl

/-- Convert a natural number `k` to its `n`-bit little-endian bit string. -/
def natToBits (n k : ℕ) : Fin n → Bool := fun i ↦ Nat.testBit k (i : ℕ)

theorem natToBits_apply (n k : ℕ) (i : Fin n) :
    natToBits n k i = Nat.testBit k (i : ℕ) := by rfl

/-- Binary norm (Hamming weight) `|x|_b = ∑ i, x_i` of a bit string `x : Fin n → Bool`. -/
def binaryNorm {n : ℕ} (x : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if x i then 1 else 0

theorem binaryNorm_eq_sum {n : ℕ} (x : Fin n → Bool) :
    binaryNorm x = ∑ i : Fin n, if x i then 1 else 0 := by rfl

/-- Single-bit basis string `e_k` with `true` only at position `k : Fin n`. -/
def singleBit {n : ℕ} (k : Fin n) : Fin n → Bool := fun i ↦ decide (i = k)

theorem singleBit_apply {n : ℕ} (k i : Fin n) :
    singleBit k i = decide (i = k) := by rfl

/-- Concatenate bit strings of length `m` and `n` into a bit string of length `m + n`. -/
@[expose] def joinBits {m n : ℕ} (x : Fin m → Bool) (y : Fin n → Bool) : Fin (m + n) → Bool :=
  Fin.append x y

@[simp]
theorem joinBits_castAdd {m n : ℕ} (x : Fin m → Bool) (y : Fin n → Bool) (i : Fin m) :
    joinBits x y (Fin.castAdd n i) = x i := Fin.append_left x y i

@[simp]
theorem joinBits_natAdd {m n : ℕ} (x : Fin m → Bool) (y : Fin n → Bool) (j : Fin n) :
    joinBits x y (Fin.natAdd m j) = y j := Fin.append_right x y j

theorem joinBits_apply_lt {m n : ℕ} (x : Fin m → Bool) (y : Fin n → Bool)
    (k : Fin (m + n)) (hk : k.1 < m) : joinBits x y k = x ⟨k.1, hk⟩ := by
  have h : k = Fin.castAdd n ⟨k.1, hk⟩ := Fin.ext rfl
  conv_lhs => rw [h]
  exact joinBits_castAdd x y ⟨k.1, hk⟩

theorem joinBits_apply_ge {m n : ℕ} (x : Fin m → Bool) (y : Fin n → Bool)
    (k : Fin (m + n)) (hk : m ≤ k.1) : joinBits x y k = y ⟨k.1 - m, by omega⟩ := by
  have h : k = Fin.natAdd m ⟨k.1 - m, by omega⟩ := Fin.ext (by simp; omega)
  conv_lhs => rw [h]
  exact joinBits_natAdd x y ⟨k.1 - m, by omega⟩

/-- Split a bit string of length `m + n` into its length-`m` prefix and length-`n` suffix. -/
@[expose] def splitBits {m n : ℕ} (z : Fin (m + n) → Bool) :
    (Fin m → Bool) × (Fin n → Bool) :=
  (fun i ↦ z (Fin.castAdd n i), fun j ↦ z (Fin.natAdd m j))

@[simp]
theorem splitBits_fst {m n : ℕ} (z : Fin (m + n) → Bool) (i : Fin m) :
    (splitBits z).1 i = z (Fin.castAdd n i) := by rfl

@[simp]
theorem splitBits_snd {m n : ℕ} (z : Fin (m + n) → Bool) (j : Fin n) :
    (splitBits z).2 j = z (Fin.natAdd m j) := by rfl

/-- Equivalence `(Fin m → Bool) × (Fin n → Bool) ≃ (Fin (m + n) → Bool)`. -/
def joinBitsEquiv (m n : ℕ) : (Fin m → Bool) × (Fin n → Bool) ≃ (Fin (m + n) → Bool) where
  toFun p := joinBits p.1 p.2
  invFun z := splitBits z
  left_inv p := by
    ext i
    · simp [splitBits, joinBits, Fin.append_left]
    · simp [splitBits, joinBits, Fin.append_right]
  right_inv z := by
    ext k
    simp only [splitBits, joinBits]
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp [Fin.append_left]
    · simp [Fin.append_right]

@[simp]
theorem splitBits_joinBits {m n : ℕ} (x : Fin m → Bool) (y : Fin n → Bool) :
    splitBits (joinBits x y) = (x, y) :=
  (joinBitsEquiv m n).left_inv (x, y)

@[simp]
theorem joinBits_splitBits {m n : ℕ} (z : Fin (m + n) → Bool) :
    joinBits (splitBits z).1 (splitBits z).2 = z :=
  (joinBitsEquiv m n).right_inv z

@[simp]
theorem joinBits_zeroBits (m n : ℕ) :
    joinBits (zeroBits m) (zeroBits n) = zeroBits (m + n) := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;>
    simp [joinBits, zeroBits, Fin.append_left, Fin.append_right]

theorem bitsToNat_lt {n : ℕ} (x : Fin n → Bool) : bitsToNat x < 2 ^ n := by
  induction n with
  | zero => simp [bitsToNat]
  | succ n ih =>
    rw [bitsToNat, Fin.sum_univ_castSucc]
    have hprev : bitsToNat (fun i : Fin n ↦ x i.castSucc) < 2 ^ n := ih _
    have hlast : (if x (Fin.last n) then 2 ^ n else 0) ≤ 2 ^ n := by
      split_ifs <;> omega
    have hsum :
        (∑ i : Fin n, if x i.castSucc then 2 ^ (i : ℕ) else 0) =
          bitsToNat (fun i : Fin n ↦ x i.castSucc) := rfl
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [hsum, pow_succ]
    omega

theorem bitsToNat_natToBits {n k : ℕ} (hk : k < 2 ^ n) :
    bitsToNat (natToBits n k) = k := by
  induction n generalizing k with
  | zero =>
    simp only [pow_zero] at hk
    have : k = 0 := by omega
    subst this
    simp [bitsToNat]
  | succ n ih =>
    rw [bitsToNat, Fin.sum_univ_succ]
    have h0 : Nat.testBit k 0 = decide (k % 2 = 1) := by
      rw [Nat.testBit_zero]
    have htail :
        (∑ i : Fin n, if natToBits (n + 1) k i.succ then 2 ^ (i.succ : ℕ) else 0) =
          2 * bitsToNat (natToBits n (k / 2)) := by
      rw [bitsToNat, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [natToBits, Fin.val_succ, Nat.testBit_succ, pow_succ]
      by_cases hb : (k / 2).testBit i
      · simp [hb, mul_comm]
      · simp [hb]
    have hlt : k / 2 < 2 ^ n := by
      rw [pow_succ'] at hk
      omega
    rw [htail, ih hlt]
    simp only [natToBits, Fin.val_zero, pow_zero, h0]
    split_ifs with hm
    · have : k % 2 = 1 := of_decide_eq_true hm
      omega
    · have : k % 2 ≠ 1 := fun h ↦ hm (decide_eq_true h)
      omega

theorem natToBits_bitsToNat {n : ℕ} (x : Fin n → Bool) :
    natToBits n (bitsToNat x) = x := by
  induction n with
  | zero =>
    ext i
    exact Fin.elim0 i
  | succ n ih =>
    have hdecomp :
        bitsToNat x = (if x 0 then 1 else 0) + 2 * bitsToNat (fun i : Fin n ↦ x i.succ) := by
      rw [bitsToNat, Fin.sum_univ_succ, bitsToNat, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ']
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> ring
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [natToBits, Fin.val_zero, Nat.testBit_zero, hdecomp]
      cases hx : x 0 <;> simp
    · simp only [natToBits, Fin.val_succ, Nat.testBit_succ, hdecomp]
      have hdiv :
          ((if x 0 then 1 else 0) + 2 * bitsToNat (fun i : Fin n ↦ x i.succ)) / 2 =
            bitsToNat (fun i : Fin n ↦ x i.succ) := by
        cases x 0 <;> (simp only [↓reduceIte, Bool.false_eq_true]; omega)
      rw [hdiv]
      exact congrFun (ih (fun i : Fin n ↦ x i.succ)) j

/-- Equivalence between `n`-bit strings and `Fin (2 ^ n)`. -/
def bitsEquiv (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) where
  toFun x := ⟨bitsToNat x, bitsToNat_lt x⟩
  invFun k := natToBits n k.1
  left_inv x := natToBits_bitsToNat x
  right_inv k := Fin.ext (bitsToNat_natToBits k.2)

@[simp]
theorem bitsToNat_zeroBits (n : ℕ) : bitsToNat (zeroBits n) = 0 := by
  simp [bitsToNat, zeroBits]

@[simp]
theorem binaryNorm_zeroBits (n : ℕ) : binaryNorm (zeroBits n) = 0 := by
  simp [binaryNorm, zeroBits]

@[simp]
theorem bitsToNat_singleBit {n : ℕ} (k : Fin n) : bitsToNat (singleBit k) = 2 ^ (k : ℕ) := by
  simp [bitsToNat, singleBit]

@[simp]
theorem binaryNorm_singleBit {n : ℕ} (k : Fin n) : binaryNorm (singleBit k) = 1 := by
  simp [binaryNorm, singleBit]

theorem binaryNorm_eq_zero_iff {n : ℕ} {x : Fin n → Bool} :
    binaryNorm x = 0 ↔ x = zeroBits n := by
  constructor
  · intro h
    ext i
    have hi := Finset.sum_eq_zero_iff.mp h i (Finset.mem_univ i)
    simp only [zeroBits]
    cases hxi : x i
    · rfl
    · simp [hxi] at hi
  · rintro rfl
    exact binaryNorm_zeroBits n

theorem binaryNorm_le_one_iff {n : ℕ} {x : Fin n → Bool} :
    binaryNorm x ≤ 1 ↔ x = zeroBits n ∨ ∃ k : Fin n, x = singleBit k := by
  constructor
  · intro h
    by_cases h0 : binaryNorm x = 0
    · exact Or.inl (binaryNorm_eq_zero_iff.mp h0)
    · right
      have hex : ∃ k : Fin n, x k = true := by
        by_contra hall
        push Not at hall
        have hz : x = zeroBits n := funext fun i ↦ by
          cases hxi : x i
          · rfl
          · exact absurd hxi (hall i)
        exact h0 (binaryNorm_eq_zero_iff.mpr hz)
      obtain ⟨k, hk⟩ := hex
      refine ⟨k, funext fun i ↦ ?_⟩
      by_cases hik : i = k
      · subst hik; simp [singleBit, hk]
      · simp only [singleBit, decide_eq_false hik]
        cases hxi : x i
        · rfl
        · exfalso
          have hpair : ({k, i} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
          have hge :
              (∑ j ∈ ({k, i} : Finset (Fin n)), if x j then 1 else 0) ≤ binaryNorm x :=
            Finset.sum_le_sum_of_subset hpair
          rw [Finset.sum_pair (Ne.symm hik)] at hge
          simp only [hk, hxi, ↓reduceIte] at hge
          omega
  · rintro (rfl | ⟨k, rfl⟩)
    · simp
    · simp

/-- Tensor product of an `m`-qubit state and an `n`-qubit state in `Qubits (m + n)`. -/
noncomputable def tensorState {m n : ℕ} (ψ : Qubits m) (φ : Qubits n) : Qubits (m + n) :=
  WithLp.toLp 2 fun z ↦ ψ.ofLp (splitBits z).1 * φ.ofLp (splitBits z).2

@[simp]
theorem tensorState_apply {m n : ℕ} (ψ : Qubits m) (φ : Qubits n) (z : Fin (m + n) → Bool) :
    (tensorState ψ φ).ofLp z = ψ.ofLp (splitBits z).1 * φ.ofLp (splitBits z).2 := by
  rfl

theorem tensorState_ket {m n : ℕ} (x : Fin m → Bool) (y : Fin n → Bool) :
    tensorState (ket x) (ket y) = ket (joinBits x y) := by
  ext z
  simp only [tensorState_apply, ket_apply]
  have hiff : z = joinBits x y ↔ (splitBits z).1 = x ∧ (splitBits z).2 = y := by
    change z = joinBitsEquiv m n (x, y) ↔ (splitBits z).1 = x ∧ (splitBits z).2 = y
    rw [← (joinBitsEquiv m n).symm_apply_eq, Prod.ext_iff]
    rfl
  by_cases hz : z = joinBits x y
  · simp [hz]
  · simp only [hz, ↓reduceIte]
    by_cases h1 : (splitBits z).1 = x
    · have h2 : (splitBits z).2 ≠ y := fun h2 ↦ hz (hiff.mpr ⟨h1, h2⟩)
      simp [h1, h2]
    · simp [h1]

theorem tensorState_add_left {m n : ℕ} (ψ₁ ψ₂ : Qubits m) (φ : Qubits n) :
    tensorState (ψ₁ + ψ₂) φ = tensorState ψ₁ φ + tensorState ψ₂ φ := by
  ext z
  simp [add_mul]

theorem tensorState_add_right {m n : ℕ} (ψ : Qubits m) (φ₁ φ₂ : Qubits n) :
    tensorState ψ (φ₁ + φ₂) = tensorState ψ φ₁ + tensorState ψ φ₂ := by
  ext z
  simp [mul_add]

theorem tensorState_smul_left {m n : ℕ} (c : ℂ) (ψ : Qubits m) (φ : Qubits n) :
    tensorState (c • ψ) φ = c • tensorState ψ φ := by
  ext z
  simp [mul_assoc]

theorem tensorState_smul_right {m n : ℕ} (c : ℂ) (ψ : Qubits m) (φ : Qubits n) :
    tensorState ψ (c • φ) = c • tensorState ψ φ := by
  ext z
  simp [mul_left_comm]

theorem tensorState_sum_left {m n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Qubits m)
    (φ : Qubits n) :
    tensorState (∑ i ∈ s, f i) φ = ∑ i ∈ s, tensorState (f i) φ := by
  classical
  induction s using Finset.induction with
  | empty =>
    ext z; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, tensorState_add_left, ih]

theorem tensorState_sum_right {m n : ℕ} {ι : Type*} (s : Finset ι) (ψ : Qubits m)
    (f : ι → Qubits n) :
    tensorState ψ (∑ i ∈ s, f i) = ∑ i ∈ s, tensorState ψ (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    ext z; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, tensorState_add_right, ih]

theorem norm_sq_tensorState {m n : ℕ} (ψ : Qubits m) (φ : Qubits n) :
    ‖tensorState ψ φ‖ ^ 2 = ‖ψ‖ ^ 2 * ‖φ‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, tensorState_apply, norm_mul, mul_pow]
  rw [← (joinBitsEquiv m n).sum_comp, Fintype.sum_prod_type]
  simp only [joinBitsEquiv, Equiv.coe_fn_mk, splitBits_joinBits]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]

/-- Projecting the leading `s` qubits onto `|0⟩^s`, i.e., `(⟨0|^s ⊗ I^{\otimes n}) |φ⟩^{s+n}`. -/
noncomputable def postSelectZero (s n : ℕ) (φ : Qubits (s + n)) : Qubits n :=
  WithLp.toLp 2 fun y ↦ φ.ofLp (joinBits (zeroBits s) y)

@[simp]
theorem postSelectZero_apply (s n : ℕ) (φ : Qubits (s + n)) (y : Fin n → Bool) :
    (postSelectZero s n φ).ofLp y = φ.ofLp (joinBits (zeroBits s) y) := by
  rfl

@[simp]
theorem postSelectZero_tensorState (s n : ℕ) (ψ : Qubits s) (φ : Qubits n) :
    postSelectZero s n (tensorState ψ φ) = ψ.ofLp (zeroBits s) • φ := by
  ext y
  simp [postSelectZero_apply, tensorState_apply]

theorem postSelectZero_ketZero_tensor (s n : ℕ) (φ : Qubits n) :
    postSelectZero s n (tensorState (ketZero s) φ) = φ := by
  simp [ketZero]

theorem postSelectZero_add (s n : ℕ) (φ₁ φ₂ : Qubits (s + n)) :
    postSelectZero s n (φ₁ + φ₂) = postSelectZero s n φ₁ + postSelectZero s n φ₂ := by
  ext y; simp

theorem postSelectZero_smul (s n : ℕ) (c : ℂ) (φ : Qubits (s + n)) :
    postSelectZero s n (c • φ) = c • postSelectZero s n φ := by
  ext y; simp

/-- Success probability of measuring the leading `s` qubits of `φ : Qubits (s + n)` in `|0⟩^s`. -/
noncomputable def postSelectZeroProb (s n : ℕ) (φ : Qubits (s + n)) : ℝ :=
  measureProb φ (Finset.univ.filter fun z ↦ (splitBits z).1 = zeroBits s)

theorem postSelectZeroProb_eq_norm_sq (s n : ℕ) (φ : Qubits (s + n)) :
    postSelectZeroProb s n φ = ‖postSelectZero s n φ‖ ^ 2 := by
  rw [postSelectZeroProb, measureProb, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_nbij' (fun z ↦ (splitBits z).2) (fun y ↦ joinBits (zeroBits s) y)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun y _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
    (fun z hz ↦ ?_) (fun y _ ↦ by simp) (fun z hz ↦ ?_)
  · have h1 := (Finset.mem_filter.mp hz).2
    rw [← h1, joinBits_splitBits]
  · have h1 := (Finset.mem_filter.mp hz).2
    simp only [postSelectZero_apply]
    rw [← h1, joinBits_splitBits]

/-! ### Elementary gate set `{1-qubit unitaries, CNOT}` and gate counting -/

/-- The elementary gate set of `arXiv:2411.01131`: arbitrary single-qubit unitaries and CNOT. -/
def elementaryGateSet : Set (Σ k, Gate k) :=
  { p | p.1 = 1 ∨ ∃ h : p.1 = 2, h ▸ p.2 = Gate.cnot }

theorem mem_elementaryGateSet_iff (p : Σ k, Gate k) :
    p ∈ elementaryGateSet ↔ p.1 = 1 ∨ ∃ h : p.1 = 2, h ▸ p.2 = Gate.cnot :=
  Iff.rfl

/-- Number of single-qubit gates (`arity = 1`) in a quantum circuit `C`. -/
def oneQubitCount {N : ℕ} (C : Circuit N) : ℕ :=
  (C.filter fun g ↦ decide (g.arity = 1)).length

/-- Number of two-qubit gates (`arity = 2`, all CNOTs over `elementaryGateSet`) in `C`. -/
def cnotCount {N : ℕ} (C : Circuit N) : ℕ :=
  (C.filter fun g ↦ decide (g.arity = 2)).length

/-- Place a single-qubit gate `U` on wire `w` of an `N`-qubit register. -/
def placeOne {N : ℕ} (U : Gate 1) (w : Fin N) : PlacedGate N :=
  ⟨1, U, ⟨fun _ ↦ w, fun i j _ ↦ Subsingleton.elim i j⟩⟩

/-- Place a CNOT gate with control `c` and target `t` (`c ≠ t`) on an `N`-qubit register. -/
noncomputable def placeCnot {N : ℕ} (c t : Fin N) (h : c ≠ t) : PlacedGate N :=
  ⟨2, Gate.cnot, ⟨fun i ↦ if i = 0 then c else t, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩⟩

theorem placeOne_mem_elementary {N : ℕ} (U : Gate 1) (w : Fin N) :
    (⟨(placeOne U w).arity, (placeOne U w).gate⟩ : Σ k, Gate k) ∈ elementaryGateSet :=
  Or.inl rfl

theorem placeCnot_mem_elementary {N : ℕ} (c t : Fin N) (h : c ≠ t) :
    (⟨(placeCnot c t h).arity, (placeCnot c t h).gate⟩ : Σ k, Gate k) ∈ elementaryGateSet :=
  Or.inr ⟨rfl, rfl⟩

@[simp]
theorem oneQubitCount_nil {N : ℕ} : oneQubitCount ([] : Circuit N) = 0 := by rfl

@[simp]
theorem cnotCount_nil {N : ℕ} : cnotCount ([] : Circuit N) = 0 := by rfl

@[simp]
theorem oneQubitCount_cons {N : ℕ} (g : PlacedGate N) (C : Circuit N) :
    oneQubitCount (g :: C) = (if g.arity = 1 then 1 else 0) + oneQubitCount C := by
  by_cases h : g.arity = 1 <;> simp [oneQubitCount, h, Nat.add_comm]

@[simp]
theorem cnotCount_cons {N : ℕ} (g : PlacedGate N) (C : Circuit N) :
    cnotCount (g :: C) = (if g.arity = 2 then 1 else 0) + cnotCount C := by
  by_cases h : g.arity = 2 <;> simp [cnotCount, h, Nat.add_comm]

@[simp]
theorem placeOne_arity {N : ℕ} (U : Gate 1) (w : Fin N) : (placeOne U w).arity = 1 := by rfl

@[simp]
theorem placeCnot_arity {N : ℕ} (c t : Fin N) (h : c ≠ t) : (placeCnot c t h).arity = 2 := by rfl

@[simp]
theorem placeOne_wires {N : ℕ} (U : Gate 1) (w : Fin N) (i : Fin (placeOne U w).arity) :
    (placeOne U w).wires i = w := by rfl

theorem placeCnot_wires {N : ℕ} (c t : Fin N) (h : c ≠ t) (i : Fin (placeCnot c t h).arity) :
    (placeCnot c t h).wires i = if i.1 = 0 then c else t := by
  cases i with | mk v hv =>
  change (if (⟨v, hv⟩ : Fin 2) = 0 then c else t) = if v = 0 then c else t
  by_cases h0 : v = 0
  · subst h0; rfl
  · have hne : (⟨v, hv⟩ : Fin 2) ≠ 0 := fun heq ↦ h0 (congrArg Fin.val heq)
    simp [h0, hne]

/-- Exact action of a placed single-qubit gate `U` on wire `w` on a basis state `|x⟩`. -/
theorem eval_placeOne_ket {N : ℕ} (U : Gate 1) (w : Fin N) (x : Fin N → Bool) :
    (placeOne U w).eval (ket x) =
      (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ x w) •
          ket (Function.update x w false) +
        (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ true) (fun _ ↦ x w) •
          ket (Function.update x w true) := by
  let A : Fin 1 ↪ Fin N := ⟨fun _ ↦ w, fun i j _ ↦ Subsingleton.elim i j⟩
  have hpg : placeOne U w = ⟨1, U, A⟩ := rfl
  have hA (i : Fin 1) : A i = w := rfl
  ext y
  rw [hpg, PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, WithLp.ofLp_add, Pi.add_apply,
    WithLp.ofLp_smul, WithLp.ofLp_smul, Pi.smul_apply, Pi.smul_apply, ket_apply, ket_apply]
  simp only [smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hcond :
      (∀ j : Fin N, (¬∃ i : Fin 1, A i = j) → y j = x j) ↔
        ∀ j : Fin N, j ≠ w → y j = x j :=
    ⟨fun h j hj ↦ h j fun ⟨i, hw⟩ ↦ hj ((hA i).symm.trans hw).symm,
      fun h j hj ↦ h j fun hw ↦ hj ⟨0, hw.symm⟩⟩
  rw [if_congr hcond rfl rfl]
  by_cases hagree : ∀ j : Fin N, j ≠ w → y j = x j
  · rw [ite_eq_left hagree]
    have hy (b : Bool) : y = Function.update x w b ↔ y w = b := by
      constructor
      · intro h; rw [h, Function.update_self]
      · intro h; ext j
        by_cases hj : j = w
        · subst hj; simp [h]
        · simp [Function.update_of_ne hj, hagree j hj]
    have hcomp_y : y ∘ A = fun _ ↦ y w := funext fun i ↦ congrArg y (hA i)
    have hcomp_x : x ∘ A = fun _ ↦ x w := funext fun i ↦ congrArg x (hA i)
    rw [hcomp_y, hcomp_x, if_congr (hy false) rfl rfl, if_congr (hy true) rfl rfl]
    cases y w <;> simp
  · rw [ite_eq_right hagree]
    have hne (b : Bool) : y ≠ Function.update x w b := by
      intro h; apply hagree; intro j hj
      rw [h, Function.update_of_ne hj]
    simp [hne false, hne true]

/-- Exact action of a placed CNOT gate `(c, t)` on a computational basis state `|x⟩`. -/
theorem eval_placeCnot_ket {N : ℕ} (c t : Fin N) (h : c ≠ t) (x : Fin N → Bool) :
    (placeCnot c t h).eval (ket x) = ket (Function.update x t (x t ^^ x c)) := by
  let A : Fin 2 ↪ Fin N := ⟨fun i ↦ if i = 0 then c else t, by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all⟩
  have hpg : placeCnot c t h = ⟨2, Gate.cnot, A⟩ := rfl
  have hA0 : A 0 = c := rfl
  have hA1 : A 1 = t := rfl
  ext y
  rw [hpg, PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, ket_apply, Gate.cnot_apply]
  have hiff :
      (y = Function.update x t (x t ^^ x c)) ↔
        (∀ j, (¬∃ i : Fin 2, A i = j) → y j = x j) ∧
          (y ∘ A) = Function.update (x ∘ A) 1 ((x ∘ A) 1 ^^ (x ∘ A) 0) := by
    constructor
    · intro hy
      refine ⟨fun j hj ↦ ?_, ?_⟩
      · have hjt : j ≠ t := fun hjt ↦ hj ⟨1, hA1.trans hjt.symm⟩
        rw [hy, Function.update_of_ne hjt]
      · funext i
        fin_cases i
        · simp [hA0, hy, Function.update_of_ne h]
        · simp [hA0, hA1, hy, Function.update_self]
    · rintro ⟨hoff, hon⟩
      funext j
      by_cases hjt : j = t
      · subst hjt
        have h1 := congrFun hon 1
        simpa [hA0, hA1, Function.update_self] using h1
      · rw [Function.update_of_ne hjt]
        by_cases hjc : j = c
        · subst hjc
          have h0 := congrFun hon 0
          simpa [hA0, Function.update_of_ne] using h0
        · refine hoff j ?_
          rintro ⟨i, hi⟩
          fin_cases i
          · exact hjc (hA0.symm.trans hi).symm
          · exact hjt (hA1.symm.trans hi).symm
  by_cases hy : y = Function.update x t (x t ^^ x c)
  · have hp := hiff.mp hy
    rw [ite_eq_left hy, ite_eq_left hp.1, ite_eq_left hp.2]
  · rw [ite_eq_right hy]
    by_cases h1 : ∀ j, (¬∃ i : Fin 2, A i = j) → y j = x j
    · rw [ite_eq_left h1]
      have h2 : (y ∘ A) ≠ Function.update (x ∘ A) 1 ((x ∘ A) 1 ^^ (x ∘ A) 0) :=
        fun h2 ↦ hy (hiff.mpr ⟨h1, h2⟩)
      rw [ite_eq_right h2]
    · rw [ite_eq_right h1]

/-- Placing a product of two single-qubit gates on wire `w` equals applying them sequentially. -/
theorem eval_placeOne_mul {N : ℕ} (U V : Gate 1) (w : Fin N) (ψ : Qubits N) :
    (placeOne (U * V) w).eval ψ = (placeOne U w).eval ((placeOne V w).eval ψ) := by
  let A : Fin 1 ↪ Fin N := ⟨fun _ ↦ w, fun i j _ ↦ Subsingleton.elim i j⟩
  have h1 : placeOne (U * V) w = ⟨1, U * V, A⟩ := rfl
  have h2 : placeOne U w = ⟨1, U, A⟩ := rfl
  have h3 : placeOne V w = ⟨1, V, A⟩ := rfl
  rw [h1, h2, h3, PlacedGate.eval, PlacedGate.eval, PlacedGate.eval, ← unitaryEquiv_mul,
    PlacedGate.matrix, PlacedGate.matrix, PlacedGate.matrix]
  dsimp only
  rw [map_mul]

/-- Placing `1 : Gate 1` on wire `w` is the identity. -/
theorem eval_placeOne_one {N : ℕ} (w : Fin N) (ψ : Qubits N) :
    (placeOne 1 w).eval ψ = ψ := by
  let A : Fin 1 ↪ Fin N := ⟨fun _ ↦ w, fun i j _ ↦ Subsingleton.elim i j⟩
  have h1 : placeOne 1 w = ⟨1, 1, A⟩ := rfl
  rw [h1, PlacedGate.eval, PlacedGate.matrix]
  dsimp only
  rw [map_one, unitaryEquiv_one]

theorem placedGate_eq_placeOne {N : ℕ} (g : PlacedGate N) (h1 : g.arity = 1) :
    g = placeOne (h1 ▸ g.gate) (g.wires ⟨0, by omega⟩) := by
  cases g with | mk a u w =>
  dsimp only at h1 ⊢
  subst h1
  simp only [placeOne, PlacedGate.mk.injEq, heq_eq_eq, true_and]
  ext i
  rw [Fin.eq_zero i]
  rfl

theorem placedGate_eq_placeCnot {N : ℕ} (g : PlacedGate N) (h2 : g.arity = 2)
    (hc : h2 ▸ g.gate = Gate.cnot) :
    g = placeCnot (g.wires ⟨0, by omega⟩) (g.wires ⟨1, by omega⟩)
      (fun heq ↦ by have := g.wires.injective heq; simp at this) := by
  cases g with | mk a u w =>
  dsimp only at h2 hc ⊢
  subst h2
  subst hc
  simp only [placeCnot, PlacedGate.mk.injEq, heq_eq_eq, true_and]
  ext i
  fin_cases i <;> rfl

@[simp]
theorem oneQubitCount_append {N : ℕ} (C D : Circuit N) :
    oneQubitCount (C ++ D) = oneQubitCount C + oneQubitCount D := by
  simp [oneQubitCount, List.filter_append]

@[simp]
theorem cnotCount_append {N : ℕ} (C D : Circuit N) :
    cnotCount (C ++ D) = cnotCount C + cnotCount D := by
  simp [cnotCount, List.filter_append]

theorem oneQubitCount_placeOne {N : ℕ} (U : Gate 1) (w : Fin N) :
    oneQubitCount [placeOne U w] = 1 := by rfl

theorem cnotCount_placeOne {N : ℕ} (U : Gate 1) (w : Fin N) :
    cnotCount [placeOne U w] = 0 := by rfl

theorem oneQubitCount_placeCnot {N : ℕ} (c t : Fin N) (h : c ≠ t) :
    oneQubitCount [placeCnot c t h] = 0 := by rfl

theorem cnotCount_placeCnot {N : ℕ} (c t : Fin N) (h : c ≠ t) :
    cnotCount [placeCnot c t h] = 1 := by rfl

@[simp]
theorem oneQubitCount_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (C : Circuit m) :
    oneQubitCount (Circuit.mapWires e C) = oneQubitCount C := by
  induction C with
  | nil => rfl
  | cons g C ih =>
    simp only [Circuit.mapWires_cons, oneQubitCount, List.filter_cons, PlacedGate.mapWires]
    split_ifs <;> simp [oneQubitCount] at ih ⊢ <;> omega

@[simp]
theorem cnotCount_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (C : Circuit m) :
    cnotCount (Circuit.mapWires e C) = cnotCount C := by
  induction C with
  | nil => rfl
  | cons g C ih =>
    simp only [Circuit.mapWires_cons, cnotCount, List.filter_cons, PlacedGate.mapWires]
    split_ifs <;> simp [cnotCount] at ih ⊢ <;> omega

theorem isOver_append {N : ℕ} {B : Set (Σ k, Gate k)} {C D : Circuit N}
    (hC : C.IsOver B) (hD : D.IsOver B) : (C ++ D).IsOver B := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact hC g h
  · exact hD g h

theorem isOver_mapWires {m N : ℕ} {B : Set (Σ k, Gate k)} (e : Fin m ↪ Fin N)
    {C : Circuit m} (hC : C.IsOver B) : (Circuit.mapWires e C).IsOver B := by
  intro g hg
  obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
  exact hC g' hg'

theorem gate_inv_eq_self_cnot : (Gate.cnot)⁻¹ = Gate.cnot := by
  have hmul : Gate.cnot * Gate.cnot = 1 := by
    apply Subtype.ext
    ext a b
    let f : (Fin 2 → Bool) → (Fin 2 → Bool) :=
      fun v ↦ Function.update v 1 (v 1 ^^ v 0)
    have hinv : Function.Involutive f := by
      intro v; funext i; fin_cases i <;> simp [f, Function.update]
    have hc (u v : Fin 2 → Bool) :
        (Gate.cnot : Matrix _ _ ℂ) u v = if u = f v then 1 else 0 :=
      Gate.cnot_apply u v
    simp only [Submonoid.coe_mul, Matrix.mul_apply, OneMemClass.coe_one, Matrix.one_apply, hc]
    rw [Finset.sum_eq_single (f a)]
    · have ha : a = f (f a) := (hinv a).symm
      rw [ite_eq_left ha, one_mul]
      exact if_congr ⟨fun h ↦ by rw [← hinv b, ← h, hinv a], fun h ↦ by subst h; rfl⟩ rfl rfl
    · intro v _ hv
      have hne : a ≠ f v := fun h ↦ hv (by rw [h, hinv v])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact (eq_inv_of_mul_eq_one_left hmul).symm

/-- Adjoint (inverse) circuit obtained by reversing the gate list and inverting every gate. -/
noncomputable def adjointCircuit {N : ℕ} (C : Circuit N) : Circuit N :=
  C.reverse.map fun g ↦ ⟨g.arity, g.gate⁻¹, g.wires⟩

theorem matrix_adjointCircuit {N : ℕ} (C : Circuit N) :
    Circuit.matrix (adjointCircuit C) = (Circuit.matrix C)⁻¹ := by
  induction C with
  | nil => simp [adjointCircuit]
  | cons g C ih =>
    simp only [adjointCircuit, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil, one_mul]
    rw [show (C.reverse.map fun g' ↦ PlacedGate.mk g'.arity g'.gate⁻¹ g'.wires) =
        adjointCircuit C from rfl, ih, PlacedGate.matrix, PlacedGate.matrix, map_inv,
      _root_.mul_inv_rev]

theorem eval_adjointCircuit_eval {N : ℕ} (C : Circuit N) (ψ : Qubits N) :
    Circuit.eval (adjointCircuit C) (Circuit.eval C ψ) = ψ := by
  rw [Circuit.eval, Circuit.eval, ← unitaryEquiv_mul, matrix_adjointCircuit, inv_mul_cancel,
    unitaryEquiv_one]

theorem eval_eval_adjointCircuit {N : ℕ} (C : Circuit N) (ψ : Qubits N) :
    Circuit.eval C (Circuit.eval (adjointCircuit C) ψ) = ψ := by
  rw [Circuit.eval, Circuit.eval, ← unitaryEquiv_mul, matrix_adjointCircuit, mul_inv_cancel,
    unitaryEquiv_one]

theorem oneQubitCount_adjointCircuit {N : ℕ} (C : Circuit N) :
    oneQubitCount (adjointCircuit C) = oneQubitCount C := by
  simp [oneQubitCount, adjointCircuit, List.filter_map, Function.comp_def, List.filter_reverse]

theorem cnotCount_adjointCircuit {N : ℕ} (C : Circuit N) :
    cnotCount (adjointCircuit C) = cnotCount C := by
  simp [cnotCount, adjointCircuit, List.filter_map, Function.comp_def, List.filter_reverse]

theorem isOver_elementary_adjointCircuit {N : ℕ} {C : Circuit N}
    (hC : C.IsOver elementaryGateSet) : (adjointCircuit C).IsOver elementaryGateSet := by
  intro g hg
  obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
  have hmem := hC g' (List.mem_reverse.mp hg')
  rcases hmem with h1 | ⟨h2, hc⟩
  · exact Or.inl h1
  · refine Or.inr ⟨h2, ?_⟩
    cases g' with | mk a u w =>
    dsimp only at h2 hc ⊢
    subst h2
    subst hc
    exact gate_inv_eq_self_cnot

/-! ### Definition 1: Multi-control operator `C_U^b` (`main.tex:156-160`) -/

/-- Definition 1 (`def:multiconrol operator`, `main.tex:156-160`): the `(n + m)`-qubit
multi-control unitary `C_U^b = |b⟩⟨b| ⊗ U + ∑_{i ≠ b} |i⟩⟨i| ⊗ I^{\otimes m}` applying `U`
to the lower `m`-qubit register iff the upper `n`-qubit register is in basis state `|b⟩`. -/
noncomputable def multiControlOp {n m : ℕ} (b : Fin n → Bool) (U : Gate m) : Gate (n + m) :=
  ⟨Matrix.of fun y x ↦
      if (splitBits y).1 = (splitBits x).1 then
        if (splitBits x).1 = b then
          (U : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) (splitBits y).2 (splitBits x).2
        else if (splitBits y).2 = (splitBits x).2 then 1 else 0
      else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    let uMat : Matrix (Fin m → Bool) (Fin m → Bool) ℂ := U
    have hU : uMat * star uMat = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    rw [← (joinBitsEquiv n m).sum_comp, Fintype.sum_prod_type]
    simp only [joinBitsEquiv, Equiv.coe_fn_mk, splitBits_joinBits]
    have hyx : (y = x) ↔ (splitBits y).1 = (splitBits x).1 ∧ (splitBits y).2 = (splitBits x).2 :=
      by rw [← (joinBitsEquiv n m).symm.injective.eq_iff, Prod.ext_iff]; rfl
    rw [if_congr hyx rfl rfl]
    by_cases h1 : (splitBits y).1 = (splitBits x).1
    · rw [Finset.sum_eq_single (splitBits y).1]
      · simp only [h1, ↓reduceIte, true_and]
        by_cases hb : (splitBits x).1 = b
        · simp only [hb, ↓reduceIte]
          have hu := congrFun (congrFun hU (splitBits y).2) (splitBits x).2
          rw [Matrix.mul_apply, Matrix.one_apply] at hu
          simpa [Matrix.star_apply, uMat] using hu
        · simp only [hb, ↓reduceIte]
          rw [Finset.sum_eq_single (splitBits y).2]
          · by_cases h2 : (splitBits y).2 = (splitBits x).2
            · simp [h2]
            · simp [h2, Ne.symm h2]
          · intro z _ hz; simp [hz.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
      · intro z _ hz
        refine Finset.sum_eq_zero fun w _ ↦ ?_
        simp [Ne.symm hz]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [h1, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ ↦ Finset.sum_eq_zero fun w _ ↦ ?_
      by_cases hyz : (splitBits y).1 = z
      · have hxz : (splitBits x).1 ≠ z := fun hxz ↦ h1 (hyz.trans hxz.symm)
        simp [hyz, hxz]
      · simp [hyz]⟩

theorem multiControlOp_apply {n m : ℕ} (b : Fin n → Bool) (U : Gate m)
    (y x : Fin (n + m) → Bool) :
    (multiControlOp b U : Matrix _ _ ℂ) y x =
      if (splitBits y).1 = (splitBits x).1 then
        if (splitBits x).1 = b then
          (U : Matrix _ _ ℂ) (splitBits y).2 (splitBits x).2
        else if (splitBits y).2 = (splitBits x).2 then 1 else 0
      else 0 := by
  rfl

theorem unitaryEquiv_multiControlOp_tensor {n m : ℕ} (b : Fin n → Bool) (U : Gate m)
    (x : Fin n → Bool) (ψ : Qubits m) :
    unitaryEquiv (multiControlOp b U) (tensorState (ket x) ψ) =
      if x = b then tensorState (ket x) (unitaryEquiv U ψ) else tensorState (ket x) ψ := by
  by_cases hxb : x = b
  · rw [ite_eq_left hxb]
    ext z
    simp only [unitaryEquiv_apply, Matrix.mulVec, dotProduct, multiControlOp_apply,
      tensorState_apply, ket_apply]
    rw [← (joinBitsEquiv n m).sum_comp, Fintype.sum_prod_type]
    simp only [joinBitsEquiv, Equiv.coe_fn_mk, splitBits_joinBits]
    rw [Finset.sum_eq_single x]
    · simp only [hxb, ↓reduceIte, one_mul]
      by_cases hzb : (splitBits z).1 = b
      · simp [hzb]
      · simp [hzb]
    · intro u _ hu
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      simp [hu]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hxb]
    ext z
    simp only [unitaryEquiv_apply, Matrix.mulVec, dotProduct, multiControlOp_apply,
      tensorState_apply, ket_apply]
    rw [← (joinBitsEquiv n m).sum_comp, Fintype.sum_prod_type]
    simp only [joinBitsEquiv, Equiv.coe_fn_mk, splitBits_joinBits]
    rw [Finset.sum_eq_single x]
    · simp only [hxb, ↓reduceIte, one_mul]
      by_cases hzx : (splitBits z).1 = x
      · simp only [hzx, ↓reduceIte]
        rw [Finset.sum_eq_single (splitBits z).2]
        · simp
        · intro w _ hw; simp [Ne.symm hw]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [hzx]
    · intro u _ hu
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      simp [hu]
    · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Definitions 2 & 3: Pure ancilla & Block-encoding (`main.tex:162-176`) -/

/-- Definition 2 (`def:pure ancilla`, `main.tex:162-167`): the leading `m`-qubit register is a
pure ancilla register for the `(m + n)`-qubit unitary `U` if for every `n`-qubit state `|ψ⟩`,
`U (|0⟩^m ⊗ |ψ⟩) = |0⟩^m ⊗ |φ⟩` for some `n`-qubit state `|φ⟩`. -/
def HasPureAncilla (m n : ℕ) (U : Gate (m + n)) : Prop :=
  ∀ ψ : Qubits n, ∃ φ : Qubits n,
    unitaryEquiv U (tensorState (ketZero m) ψ) = tensorState (ketZero m) φ

theorem hasPureAncilla_iff (m n : ℕ) (U : Gate (m + n)) :
    HasPureAncilla m n U ↔
      ∀ ψ : Qubits n, ∃ φ : Qubits n,
        unitaryEquiv U (tensorState (ketZero m) ψ) = tensorState (ketZero m) φ :=
  Iff.rfl

/-- Definition 3 (strict, `main.tex:170-176`, modified Definition 43 from Gilyén et al. 2019):
`U` is an `(α, s, ε)`-block-encoding of the `n`-qubit operator `A` using `a` strict pure
ancillas if for every `|ψ⟩^n`, `U |0⟩^a |0⟩^s |ψ⟩^n = |0⟩^a |φ⟩^{s+n}` and
`(⟨0|^s ⊗ I^{\otimes n}) |φ⟩^{s+n} = Ã |ψ⟩^n` with `‖A - α Ã‖ ≤ ε` in operator norm. -/
def IsBlockEncoding (a s n : ℕ) (α ε : ℝ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (U : Gate (a + (s + n))) : Prop :=
  0 ≤ α ∧ 0 ≤ ε ∧
    ∃ A_tilde : Matrix (Fin n → Bool) (Fin n → Bool) ℂ,
      (∀ ψ : Qubits n, ∃ φ : Qubits (s + n),
        unitaryEquiv U (tensorState (ketZero a) (tensorState (ketZero s) ψ)) =
          tensorState (ketZero a) φ ∧
        postSelectZero s n φ = toEuclideanCLM (𝕜 := ℂ) A_tilde ψ) ∧
      ‖toEuclideanCLM (𝕜 := ℂ) (A - (α : ℂ) • A_tilde)‖ ≤ ε

theorem isBlockEncoding_iff (a s n : ℕ) (α ε : ℝ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (U : Gate (a + (s + n))) :
    IsBlockEncoding a s n α ε A U ↔
      0 ≤ α ∧ 0 ≤ ε ∧
        ∃ A_tilde : Matrix (Fin n → Bool) (Fin n → Bool) ℂ,
          (∀ ψ : Qubits n, ∃ φ : Qubits (s + n),
            unitaryEquiv U (tensorState (ketZero a) (tensorState (ketZero s) ψ)) =
              tensorState (ketZero a) φ ∧
            postSelectZero s n φ = toEuclideanCLM (𝕜 := ℂ) A_tilde ψ) ∧
          ‖toEuclideanCLM (𝕜 := ℂ) (A - (α : ℂ) • A_tilde)‖ ≤ ε :=
  Iff.rfl

/-- Post-selected conditional-ancilla `(α, s, ε)`-block-encoding using `a` ancillas:
projecting ONLY the `s` signal qubits onto `|0⟩^s` leaves the `a` ancilla qubits disentangled
in `|0⟩^a` and applies `Ã` to the `n`-qubit data register with `‖A - α Ã‖ ≤ ε`.
This is the exact block-encoding property satisfied by Rattew–Rebentrost's `U^{(S)}_{(p)}`
(`main.tex:546`, `567`) and preserved by QSVT (`main.tex:605-655`). -/
def IsPostSelectedBlockEncoding (s a n : ℕ) (α ε : ℝ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (U : Gate (s + (a + n))) : Prop :=
  0 ≤ α ∧ 0 ≤ ε ∧
    ∃ A_tilde : Matrix (Fin n → Bool) (Fin n → Bool) ℂ,
      (∀ ψ : Qubits n,
        postSelectZero s (a + n)
            (unitaryEquiv U (tensorState (ketZero s) (tensorState (ketZero a) ψ))) =
          tensorState (ketZero a) (toEuclideanCLM (𝕜 := ℂ) A_tilde ψ)) ∧
      ‖toEuclideanCLM (𝕜 := ℂ) (A - (α : ℂ) • A_tilde)‖ ≤ ε

theorem isPostSelectedBlockEncoding_iff (s a n : ℕ) (α ε : ℝ)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (U : Gate (s + (a + n))) :
    IsPostSelectedBlockEncoding s a n α ε A U ↔
      0 ≤ α ∧ 0 ≤ ε ∧
        ∃ A_tilde : Matrix (Fin n → Bool) (Fin n → Bool) ℂ,
          (∀ ψ : Qubits n,
            postSelectZero s (a + n)
                (unitaryEquiv U (tensorState (ketZero s) (tensorState (ketZero a) ψ))) =
              tensorState (ketZero a) (toEuclideanCLM (𝕜 := ℂ) A_tilde ψ)) ∧
          ‖toEuclideanCLM (𝕜 := ℂ) (A - (α : ℂ) • A_tilde)‖ ≤ ε :=
  Iff.rfl

theorem isPostSelectedBlockEncoding_exact_iff (s a n : ℕ) (α : ℝ) (hα : 0 ≤ α)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (U : Gate (s + (a + n))) :
    IsPostSelectedBlockEncoding s a n α 0 A U ↔
      ∃ A_tilde : Matrix (Fin n → Bool) (Fin n → Bool) ℂ,
        (∀ ψ : Qubits n,
          postSelectZero s (a + n)
              (unitaryEquiv U (tensorState (ketZero s) (tensorState (ketZero a) ψ))) =
            tensorState (ketZero a) (toEuclideanCLM (𝕜 := ℂ) A_tilde ψ)) ∧
        A = (α : ℂ) • A_tilde := by
  constructor
  · rintro ⟨-, -, A_tilde, hact, hnorm⟩
    refine ⟨A_tilde, hact, ?_⟩
    have h0 : toEuclideanCLM (𝕜 := ℂ) (A - (α : ℂ) • A_tilde) = 0 :=
      norm_le_zero_iff.mp hnorm
    have hsub : A - (α : ℂ) • A_tilde = 0 := by
      ext y x
      have hv := congrFun (congrArg WithLp.ofLp
        (DFunLike.congr_fun h0 (ket x))) y
      change ((A - (α : ℂ) • A_tilde) *ᵥ (ket x).ofLp) y = 0 at hv
      simpa [Matrix.mulVec, dotProduct, ket_apply] using hv
    exact sub_eq_zero.mp hsub
  · rintro ⟨A_tilde, hact, rfl⟩
    exact ⟨hα, le_refl 0, A_tilde, hact, by simp⟩

/-! ### Coordinate grid, discretized state, and polynomial conditions (Eqs. 2–4, Defs. 4–5) -/

/-- Discretized coordinate grid `x_k = a + k * (b - a) / (2^n - 1)` (`main.tex:211`). -/
noncomputable def coordGrid (n : ℕ) (a b : ℝ) (x : Fin n → Bool) : ℝ :=
  a + (bitsToNat x : ℝ) * ((b - a) / ((2 ^ n - 1 : ℕ) : ℝ))

theorem coordGrid_eq (n : ℕ) (a b : ℝ) (x : Fin n → Bool) :
    coordGrid n a b x = a + (bitsToNat x : ℝ) * ((b - a) / ((2 ^ n - 1 : ℕ) : ℝ)) := by rfl

/-- Unnormalized `n`-qubit state `∑_k f(x_k) |k⟩^n` of a discretized function `f`. -/
noncomputable def unnormFunctionState (n : ℕ) (a b : ℝ) (f : ℝ → ℂ) : Qubits n :=
  WithLp.toLp 2 fun x ↦ f (coordGrid n a b x)

theorem unnormFunctionState_apply (n : ℕ) (a b : ℝ) (f : ℝ → ℂ) (x : Fin n → Bool) :
    (unnormFunctionState n a b f).ofLp x = f (coordGrid n a b x) := by rfl

/-- Normalized `n`-qubit state `|ψ_f⟩^n` discretizing `f` on `coordGrid n a b`
(`main.tex:208`, `213`). -/
noncomputable def discreteFunctionState (n : ℕ) (a b : ℝ) (f : ℝ → ℂ) : Qubits n :=
  (‖unnormFunctionState n a b f‖⁻¹ : ℂ) • unnormFunctionState n a b f

theorem discreteFunctionState_eq (n : ℕ) (a b : ℝ) (f : ℝ → ℂ) :
    discreteFunctionState n a b f =
      (‖unnormFunctionState n a b f‖⁻¹ : ℂ) • unnormFunctionState n a b f := by rfl

theorem norm_discreteFunctionState {n : ℕ} {a b : ℝ} {f : ℝ → ℂ}
    (hf : unnormFunctionState n a b f ≠ 0) :
    ‖discreteFunctionState n a b f‖ = 1 := by
  rw [discreteFunctionState, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hf)]

/-- Conditions (1)–(3) of Section 3 (`main.tex:218-222`) & Definition 4 (`main.tex:389-394`):
a real polynomial `P ∈ ℝ[X]` of degree `≤ q`, parity `p mod 2`, and `|P(x)| < 1` on `[-1, 1]`. -/
def IsValidPolyComponent (q p : ℕ) (P : Polynomial ℝ) : Prop :=
  P.natDegree ≤ q ∧
    (∀ k : ℕ, k % 2 ≠ p % 2 → P.coeff k = 0) ∧
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| < 1)

theorem isValidPolyComponent_iff (q p : ℕ) (P : Polynomial ℝ) :
    IsValidPolyComponent q p P ↔
      P.natDegree ≤ q ∧
        (∀ k : ℕ, k % 2 ≠ p % 2 → P.coeff k = 0) ∧
        (∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| < 1) :=
  Iff.rfl

/-- Definition 4 (`def. Coordinate-polynomial-oracle`, `main.tex:387-398`):
a `(1, lam, 0)`-block-encoding (with `a` conditional ancillas) of `diag(P(x_k))`. -/
def IsCoordPolyOracle (lam a n : ℕ) (xgrid : (Fin n → Bool) → ℝ) (P : Polynomial ℝ)
    (U : Gate (lam + (a + n))) : Prop :=
  IsPostSelectedBlockEncoding lam a n 1 0
    (Matrix.diagonal fun k ↦ ((P.eval (xgrid k) : ℝ) : ℂ)) U

theorem isCoordPolyOracle_iff (lam a n : ℕ) (xgrid : (Fin n → Bool) → ℝ) (P : Polynomial ℝ)
    (U : Gate (lam + (a + n))) :
    IsCoordPolyOracle lam a n xgrid P U ↔
      IsPostSelectedBlockEncoding lam a n 1 0
        (Matrix.diagonal fun k ↦ ((P.eval (xgrid k) : ℝ) : ℂ)) U :=
  Iff.rfl

/-- Definition 5 (`def:Coordinate-superposition-unitary`, `main.tex:470-474`):
an `n`-qubit unitary `U_x` (possibly using `a` strict pure ancillas) preparing the normalized
coordinate superposition state `U_x |0⟩^a |0⟩^n = |0⟩^a ⊗ |x⟩^n`. -/
def IsCoordSuperpositionUnitary (a n : ℕ) (xgrid : (Fin n → Bool) → ℝ)
    (U : Gate (a + n)) : Prop :=
  let v : Qubits n := WithLp.toLp 2 fun k ↦ (xgrid k : ℂ)
  unitaryEquiv U (tensorState (ketZero a) (ketZero n)) =
    tensorState (ketZero a) ((‖v‖⁻¹ : ℂ) • v)

theorem isCoordSuperpositionUnitary_iff (a n : ℕ) (xgrid : (Fin n → Bool) → ℝ)
    (U : Gate (a + n)) :
    IsCoordSuperpositionUnitary a n xgrid U ↔
      let v : Qubits n := WithLp.toLp 2 fun k ↦ (xgrid k : ℂ)
      unitaryEquiv U (tensorState (ketZero a) (ketZero n)) =
        tensorState (ketZero a) ((‖v‖⁻¹ : ℂ) • v) :=
  Iff.rfl

/-! ### Elementary rotation/phase gates and Alternating phase modulation sequence (Def. 6) -/

private theorem exp_I_mul_star_eq_one (c : ℝ) :
    Complex.exp (Complex.I * (c : ℂ)) * (starRingEnd ℂ) (Complex.exp (Complex.I * (c : ℂ))) =
      1 := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  have h0 : Complex.I * (c : ℂ) + (starRingEnd ℂ) (Complex.I * (c : ℂ)) = 0 := by
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [h0, Complex.exp_zero]

/-- Single-qubit Z-rotation `R_z(θ) = diag(e^{-iθ/2}, e^{iθ/2})` (`main.tex:621-626`). -/
noncomputable def rotZ (θ : ℝ) : Gate 1 :=
  ⟨Matrix.of fun y x ↦
      if y 0 = x 0 then
        if x 0 then Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
        else Complex.exp (Complex.I * ((-(θ / 2) : ℝ) : ℂ))
      else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    have heq : (y = x) ↔ y 0 = x 0 :=
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩
    rw [if_congr heq rfl rfl]
    have hsum :
        (∑ z : Fin 1 → Bool,
          (if y 0 = z 0 then
            if z 0 then Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
            else Complex.exp (Complex.I * ((-(θ / 2) : ℝ) : ℂ))
          else 0) *
          star (if x 0 = z 0 then
            if z 0 then Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
            else Complex.exp (Complex.I * ((-(θ / 2) : ℝ) : ℂ))
          else 0)) =
        ∑ b : Bool,
          (if y 0 = b then
            if b then Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
            else Complex.exp (Complex.I * ((-(θ / 2) : ℝ) : ℂ))
          else 0) *
          star (if x 0 = b then
            if b then Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
            else Complex.exp (Complex.I * ((-(θ / 2) : ℝ) : ℂ))
          else 0) :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun _ ↦ rfl
    rw [hsum, Fintype.sum_bool]
    cases y 0 <;> cases x 0
    · simpa [RCLike.star_def] using exp_I_mul_star_eq_one (-(θ / 2))
    · simp
    · simp
    · simpa [RCLike.star_def] using exp_I_mul_star_eq_one (θ / 2)⟩

@[simp]
theorem rotZ_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (rotZ θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then
        if x 0 then Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
        else Complex.exp (Complex.I * ((-(θ / 2) : ℝ) : ℂ))
      else 0 := by
  rfl

/-- Single-qubit Y-rotation `R_y(θ) = [[cos(θ/2), -sin(θ/2)], [sin(θ/2), cos(θ/2)]]`. -/
noncomputable def rotY (θ : ℝ) : Gate 1 :=
  ⟨Matrix.of fun y x ↦
      if y 0 = x 0 then (Real.cos (θ / 2) : ℂ)
      else if y 0 then (Real.sin (θ / 2) : ℂ) else -(Real.sin (θ / 2) : ℂ), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    have heq : (y = x) ↔ y 0 = x 0 :=
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩
    rw [if_congr heq rfl rfl]
    have hsum :
        (∑ z : Fin 1 → Bool,
          (if y 0 = z 0 then (Real.cos (θ / 2) : ℂ)
          else if y 0 then (Real.sin (θ / 2) : ℂ) else -(Real.sin (θ / 2) : ℂ)) *
          star (if x 0 = z 0 then (Real.cos (θ / 2) : ℂ)
          else if x 0 then (Real.sin (θ / 2) : ℂ) else -(Real.sin (θ / 2) : ℂ))) =
        ∑ b : Bool,
          (if y 0 = b then (Real.cos (θ / 2) : ℂ)
          else if y 0 then (Real.sin (θ / 2) : ℂ) else -(Real.sin (θ / 2) : ℂ)) *
          star (if x 0 = b then (Real.cos (θ / 2) : ℂ)
          else if x 0 then (Real.sin (θ / 2) : ℂ) else -(Real.sin (θ / 2) : ℂ)) :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun _ ↦ rfl
    rw [hsum, Fintype.sum_bool]
    set c : ℝ := Real.cos (θ / 2)
    set s : ℝ := Real.sin (θ / 2)
    have hcs : (c : ℂ) * (c : ℂ) + (s : ℂ) * (s : ℂ) = 1 := by
      have h : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ / 2)
      have h' : ((c ^ 2 + s ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast h
      simpa [sq] using h'
    cases y 0 <;> cases x 0 <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, RCLike.star_def, map_neg,
        Complex.conj_ofReal]
    · linear_combination hcs
    · ring
    · ring
    · linear_combination hcs⟩

@[simp]
theorem rotY_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (rotY θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (Real.cos (θ / 2) : ℂ)
      else if y 0 then (Real.sin (θ / 2) : ℂ) else -(Real.sin (θ / 2) : ℂ) := by
  rfl

/-- Single-qubit phase gate `S = diag(1, i)` (`main.tex:555-560`). -/
noncomputable def phaseS : Gate 1 :=
  ⟨Matrix.of fun y x ↦ if y 0 = x 0 then (if x 0 then Complex.I else 1) else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    have heq : (y = x) ↔ y 0 = x 0 :=
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩
    rw [if_congr heq rfl rfl]
    have hsum :
        (∑ z : Fin 1 → Bool,
          (if y 0 = z 0 then (if z 0 then Complex.I else 1) else 0) *
          star (if x 0 = z 0 then (if z 0 then Complex.I else 1) else 0)) =
        ∑ b : Bool,
          (if y 0 = b then (if b then Complex.I else 1) else 0) *
          star (if x 0 = b then (if b then Complex.I else 1) else 0) :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun _ ↦ rfl
    rw [hsum, Fintype.sum_bool]
    cases y 0 <;> cases x 0 <;> simp [RCLike.star_def, Complex.conj_I]⟩

@[simp]
theorem phaseS_apply (y x : Fin 1 → Bool) :
    (phaseS : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (if x 0 then Complex.I else 1) else 0 := by
  rfl

/-- Signal-register phase reflection `e^{i φ (2 Π - I)}` where `Π = |0⟩^m⟨0|^m ⊗ I^{\otimes n}`
(`main.tex:617`). -/
noncomputable def phaseReflection (m n : ℕ) (φ : ℝ) : Gate (m + n) :=
  ⟨Matrix.diagonal fun z ↦
      if (splitBits z).1 = zeroBits m then Complex.exp (Complex.I * (φ : ℂ))
      else Complex.exp (Complex.I * ((-φ : ℝ) : ℂ)), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single y]
    · by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte, RCLike.star_def]
        split_ifs
        · exact exp_I_mul_star_eq_one φ
        · exact exp_I_mul_star_eq_one (-φ)
      · simp [Ne.symm hyx, hyx]
    · intro z _ hz
      simp [hz.symm]
    · intro h; exact absurd (Finset.mem_univ _) h⟩

theorem phaseReflection_apply (m n : ℕ) (φ : ℝ) (y x : Fin (m + n) → Bool) :
    (phaseReflection m n φ : Matrix _ _ ℂ) y x =
      if y = x then
        (if (splitBits y).1 = zeroBits m then Complex.exp (Complex.I * (φ : ℂ))
        else Complex.exp (Complex.I * ((-φ : ℝ) : ℂ)))
      else 0 := by
  simp [phaseReflection, Matrix.diagonal_apply]

/-- Definition 6 (`def:Alternating phase modulation sequence`, `main.tex:605-618`):
for an `(m + n)`-qubit unitary `U` and a phase vector `Φ : Fin q → ℝ`, the `q`-phased
alternating sequence `U_Φ` built from `e^{i φ_j (2 Π - I)}` and alternating `U` / `U†`. -/
noncomputable def alternatingPhaseSeq {m n : ℕ} (U : Gate (m + n)) :
    ∀ {q : ℕ}, (Fin q → ℝ) → Gate (m + n)
  | 0, _ => 1
  | 1, Φ => phaseReflection m n (Φ 0) * U
  | q + 2, Φ =>
      let tail : Fin q → ℝ := fun i ↦ Φ ⟨i.1 + 2, by omega⟩
      if q % 2 = 0 then
        phaseReflection m n (Φ 0) * U⁻¹ * phaseReflection m n (Φ 1) * U *
          alternatingPhaseSeq U tail
      else
        phaseReflection m n (Φ 0) * U *
          (phaseReflection m n (Φ 1) * U⁻¹ * alternatingPhaseSeq U tail)

theorem alternatingPhaseSeq_zero {m n : ℕ} (U : Gate (m + n)) (Φ : Fin 0 → ℝ) :
    alternatingPhaseSeq U Φ = 1 := by
  rfl

theorem alternatingPhaseSeq_one {m n : ℕ} (U : Gate (m + n)) (Φ : Fin 1 → ℝ) :
    alternatingPhaseSeq U Φ = phaseReflection m n (Φ 0) * U := by
  rfl

theorem alternatingPhaseSeq_two {m n : ℕ} (U : Gate (m + n)) (Φ : Fin 2 → ℝ) :
    alternatingPhaseSeq U Φ =
      phaseReflection m n (Φ 0) * U⁻¹ * phaseReflection m n (Φ 1) * U := by
  simp [alternatingPhaseSeq]

theorem alternatingPhaseSeq_succ_of_selfInv {m n : ℕ} {U : Gate (m + n)} (hU : U⁻¹ = U)
    {q : ℕ} (Φ : Fin (q + 1) → ℝ) :
    alternatingPhaseSeq U Φ =
      phaseReflection m n (Φ 0) * U * alternatingPhaseSeq U (fun i : Fin q ↦ Φ i.succ) := by
  match q with
  | 0 => simp [alternatingPhaseSeq]
  | 1 =>
    simp only [alternatingPhaseSeq, Nat.zero_mod, ↓reduceIte, mul_one, hU, mul_assoc]
    rfl
  | q + 2 =>
    have hq_succ := alternatingPhaseSeq_succ_of_selfInv hU (fun i : Fin (q + 2) ↦ Φ i.succ)
    have htail :
        (fun i : Fin (q + 1) ↦ Φ (Fin.succ i).succ) =
          (fun i : Fin (q + 1) ↦ Φ ⟨i.1 + 2, by omega⟩) := by
      funext i; rfl
    rw [htail] at hq_succ
    conv_lhs => unfold alternatingPhaseSeq
    by_cases hp : (q + 1) % 2 = 0 <;>
      simp only [hp, ↓reduceIte, hU, mul_assoc] <;>
      rw [hq_succ] <;>
      simp only [mul_assoc] <;>
      rfl

/-! ### Piecewise polynomial evaluation & breakpoints (`main.tex:247-263`, `664-726`) -/

/-- Exact discrete breakpoint index `K_n = ⌊(K - a) / Δx⌋ + 1` for a grid `x_k = a + k Δx`
(`Δx > 0`): `k ≥ K_n` iff `x_k > K` (matching `K_{g-1} < x ≤ K_g` even when
`(K - a) / Δx ∈ ℤ`). -/
noncomputable def piecewiseBreakIndex (n : ℕ) (a b K : ℝ) : ℕ :=
  if K < a then 0
  else Int.toNat (Int.floor ((K - a) / ((b - a) / ((2 ^ n - 1 : ℕ) : ℝ)))) + 1

/-- Index of the unique piece `g : Fin G` containing `x` relative to non-decreasing internal
breakpoints `K : Fin (G - 1) → ℝ`: piece `0` is `x ≤ K 0`, piece `g` is `K (g - 1) < x ≤ K g`,
and piece `G - 1` is `K (G - 2) < x`. -/
noncomputable def pieceIndex {G : ℕ} (hG : 0 < G) (K : Fin (G - 1) → ℝ) (x : ℝ) : Fin G :=
  ⟨(Finset.univ.filter fun j : Fin (G - 1) ↦ K j < x).card, by
    have hle : (Finset.univ.filter fun j : Fin (G - 1) ↦ K j < x).card ≤ G - 1 := by
      simpa using Finset.card_le_univ (Finset.univ.filter fun j : Fin (G - 1) ↦ K j < x)
    omega⟩

/-- Evaluate a `G`-piece piecewise polynomial family `f : Fin G → ℝ → ℂ` at `x`. -/
noncomputable def evalPiecewisePoly {G : ℕ} (hG : 0 < G) (K : Fin (G - 1) → ℝ)
    (pieces : Fin G → ℝ → ℂ) (x : ℝ) : ℂ :=
  pieces (pieceIndex hG K x) x

theorem evalPiecewisePoly_eq {G : ℕ} (hG : 0 < G) (K : Fin (G - 1) → ℝ)
    (pieces : Fin G → ℝ → ℂ) (x : ℝ) :
    evalPiecewisePoly hG K pieces x = pieces (pieceIndex hG K x) x := by rfl

theorem pieceIndex_eq_zero_iff {G : ℕ} (hG : 0 < G) (K : Fin (G - 1) → ℝ) (x : ℝ) :
    pieceIndex hG K x = ⟨0, hG⟩ ↔ ∀ j : Fin (G - 1), x ≤ K j := by
  simp only [pieceIndex, Fin.mk.injEq, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Finset.mem_univ, true_implies, not_lt]

theorem pieceIndex_of_mem_interval {G : ℕ} (hG : 0 < G) (K : Fin (G - 1) → ℝ)
    (hK : Monotone K) (g : Fin G) (x : ℝ)
    (hlo : ∀ h : 0 < g.1, K ⟨g.1 - 1, by omega⟩ < x)
    (hhi : ∀ h : g.1 < G - 1, x ≤ K ⟨g.1, h⟩) :
    pieceIndex hG K x = g := by
  ext
  simp only [pieceIndex]
  have hfilt :
      (Finset.univ.filter fun j : Fin (G - 1) ↦ K j < x) =
        Finset.univ.filter fun j : Fin (G - 1) ↦ j.1 < g.1 := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hlt
      by_contra hge
      have hgj : g.1 ≤ j.1 := by omega
      have hgb : g.1 < G - 1 := by omega
      have h1 : x ≤ K ⟨g.1, hgb⟩ := hhi hgb
      have h2 : K ⟨g.1, hgb⟩ ≤ K j := hK hgj
      linarith
    · intro hlt
      have hgpos : 0 < g.1 := by omega
      have h1 : K ⟨g.1 - 1, by omega⟩ < x := hlo hgpos
      have h2 : K j ≤ K ⟨g.1 - 1, by omega⟩ := hK (show j.1 ≤ g.1 - 1 by omega)
      linarith
  rw [hfilt]
  have hcard :
      (Finset.univ.filter fun j : Fin (G - 1) ↦ j.1 < g.1).card = g.1 := by
    refine (Finset.card_bij (fun (i : Fin g.1) _ ↦ (⟨i.1, by omega⟩ : Fin (G - 1)))
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
      (fun i₁ _ i₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)).symm.trans
      (by simp)
  exact hcard

theorem bitsToNat_ge_piecewiseBreakIndex_iff {n : ℕ} (hn : 0 < n) {a b K : ℝ}
    (hab : a < b) (haK : a ≤ K) (x : Fin n → Bool) :
    piecewiseBreakIndex n a b K ≤ bitsToNat x ↔ K < coordGrid n a b x := by
  have hpow : (1 : ℕ) < 2 ^ n := Nat.one_lt_pow hn.ne' (by norm_num)
  have hdenom_pos : (0 : ℝ) < ((2 ^ n - 1 : ℕ) : ℝ) := by
    have : 0 < 2 ^ n - 1 := by omega
    exact_mod_cast this
  have hdx_pos : 0 < (b - a) / ((2 ^ n - 1 : ℕ) : ℝ) := div_pos (sub_pos.mpr hab) hdenom_pos
  have hnot : ¬ K < a := not_lt.mpr haK
  simp only [piecewiseBreakIndex, hnot, ↓reduceIte, coordGrid]
  set r : ℝ := (K - a) / ((b - a) / ((2 ^ n - 1 : ℕ) : ℝ))
  have hr_nonneg : 0 ≤ r := div_nonneg (sub_nonneg.mpr haK) hdx_pos.le
  have hfl_nonneg : (0 : ℤ) ≤ Int.floor r := Int.floor_nonneg.mpr hr_nonneg
  constructor
  · intro hle
    have hgt_fl : ((Int.floor r : ℤ) : ℝ) + 1 ≤ (bitsToNat x : ℝ) := by
      have hnat : Int.toNat (Int.floor r) + 1 ≤ bitsToNat x := hle
      have hcast : ((Int.toNat (Int.floor r) + 1 : ℕ) : ℝ) ≤ (bitsToNat x : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_add, Nat.cast_one] at hcast
      have htoNat : ((Int.toNat (Int.floor r) : ℕ) : ℝ) = ((Int.floor r : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hfl_nonneg
      linarith
    have hlt_r : r < (bitsToNat x : ℝ) := by
      have := Int.lt_floor_add_one r
      linarith
    have hmul := (div_lt_iff₀ hdx_pos).mp hlt_r
    linarith
  · intro hlt
    have hmul : K - a < (bitsToNat x : ℝ) * ((b - a) / ((2 ^ n - 1 : ℕ) : ℝ)) := by linarith
    have hlt_r : r < (bitsToNat x : ℝ) := (div_lt_iff₀ hdx_pos).mpr hmul
    have hlt_int : Int.floor r < (bitsToNat x : ℤ) := by
      have : ((Int.floor r : ℤ) : ℝ) < ((bitsToNat x : ℤ) : ℝ) := by
        have hfl := Int.floor_le r
        push_cast
        linarith
      exact_mod_cast this
    omega

end Papers.arxiv_2411_01131
