module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Mata Ali, Adriano Mauricio Lusso,
   Edgar Mencia, "Full private delegated quantum computing tailored from user to industry",
   arXiv:2405.11608v1, https://arxiv.org/abs/2405.11608v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Protocols.Quantum.OneTimePad
public import Papers.arxiv_2405_11608.Gates
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quantum One-Time Pad, Clifford Key-Update Rules, and Measurement Privacy (`arXiv:2405.11608v1`)

This module builds on `Cslib.Crypto.Protocols.Quantum.OneTimePad` and `Cslib.Quantum.pauliString`
to establish the exact encryption/decryption algebra used across CBQC and Protocols 2–4 of
`arXiv:2405.11608v1`:

* **Pauli-OTP algebra**: exact composition of Pauli strings (`pauliString_mul`), key-composition on
  density matrices (`encrypt_encrypt`), and commutation of disjoint-wire client gates with server
  Pauli encryption (`place_comm_pauliString_of_zero`).
* **Clifford key-update rules** (`main.tex:170, 185, 229, 237, 279, 287`): exact key-update
  identities for `X`, `Z`, `H`, `S`, `CNOT`, `CZ`, and `wirePerm`/`SWAP` under `X^a Z^b`.
* **Non-Clifford `CCZ` analysis** (`main.tex:82, 185, 414, 420`): exact commutation under `Z`-only
  encryption (`a = 0`), exact `CZ`-corrected conjugation `CCZ · X₀ · CCZ = CZ₁₂ · X₀`, and proof
  that `CCZ · X₀ · CCZ` is not a scalar multiple of any Pauli string.
* **Encrypted measurement** (`main.tex:206, 239, 245, 289, 331`): exact client XOR-decryption and
  information-theoretic uniformity of server measurement outcomes averaged over the encryption key.
* **Zero-disturbance vulnerability of `|0⟩`/`|1⟩` auxiliary control qubits** (`main.tex:258`):
  computational-basis projective measurement leaves Pauli-encrypted basis states invariant.
-/

public section

namespace Papers.arxiv_2405_11608

open Matrix Finset Cslib.Quantum Cslib.BitString
open Cslib.Crypto.Protocols.Quantum

/-! ### Bit-string cancellation helpers and Pauli-string unitary wrapper -/

private theorem bitstring_add_cancel_right {n : ℕ} (x a : Fin n → Bool) : x + a + a = x := by
  ext j
  change xor (xor (x j) (a j)) (a j) = x j
  cases x j <;> cases a j <;> rfl

private theorem bitstring_add_cancel_left {n : ℕ} (m a : Fin n → Bool) : m + (m + a) = a := by
  ext j
  change xor (m j) (xor (m j) (a j)) = a j
  cases m j <;> cases a j <;> rfl

private theorem bitstring_eq_add_iff {n : ℕ} (x y a : Fin n → Bool) : x = y + a ↔ y = x + a := by
  constructor <;> rintro rfl
  · exact (bitstring_add_cancel_right y a).symm
  · exact (bitstring_add_cancel_right x a).symm

/-- A Pauli-OTP key `(a, b)` for an `n`-qubit register, where `X^a Z^b` is the encryption
operator (`main.tex:170, 185`). -/
abbrev OTPKey (n : ℕ) := (Fin n → Bool) × (Fin n → Bool)

/-- The Pauli string `X^a Z^b` packaged as an element of `unitaryGroup (Fin n → Bool) ℂ`. -/
noncomputable def pauliStringUnitary {n : ℕ} (k : OTPKey n) : unitaryGroup (Fin n → Bool) ℂ :=
  ⟨pauliString k.1 k.2, pauliString_mem_unitaryGroup k.1 k.2⟩

/-- Coercion of `pauliStringUnitary k` to a matrix is `pauliString k.1 k.2`. -/
@[simp] theorem coe_pauliStringUnitary {n : ℕ} (k : OTPKey n) :
    (pauliStringUnitary k : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliString k.1 k.2 := by
  rfl

/-- Composition of Pauli strings up to global sign `(-1)^{b₁ · a₂}`. -/
theorem pauliString_mul {n : ℕ} (a₁ b₁ a₂ b₂ : Fin n → Bool) :
    pauliString a₁ b₁ * pauliString a₂ b₂ =
      (signVal (a₂ ⬝ᵥ b₁) : ℂ) • pauliString (a₁ + a₂) (b₁ + b₂) := by
  rw [pauliString, pauliString, pauliString]
  calc
    pauliXPow a₁ * pauliZPow b₁ * (pauliXPow a₂ * pauliZPow b₂)
      = pauliXPow a₁ * (pauliZPow b₁ * pauliXPow a₂) * pauliZPow b₂ := by
        simp only [Matrix.mul_assoc]
    _ = pauliXPow a₁ * ((signVal (a₂ ⬝ᵥ b₁) : ℂ) • (pauliXPow a₂ * pauliZPow b₁)) *
          pauliZPow b₂ := by rw [pauliZPow_mul_pauliXPow]
    _ = (signVal (a₂ ⬝ᵥ b₁) : ℂ) •
          ((pauliXPow a₁ * pauliXPow a₂) * (pauliZPow b₁ * pauliZPow b₂)) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = (signVal (a₂ ⬝ᵥ b₁) : ℂ) • (pauliXPow (a₁ + a₂) * pauliZPow (b₁ + b₂)) := by
        rw [pauliXPow_mul, pauliZPow_mul]

/-- Zero-key Pauli string is the identity matrix. -/
@[simp] theorem pauliString_zero {n : ℕ} :
    pauliString (0 : Fin n → Bool) (0 : Fin n → Bool) = 1 := by
  rw [pauliString, pauliXPow_zero, pauliZPow_zero, Matrix.one_mul]

/-- Encrypting with the zero key is the identity channel. -/
@[simp] theorem encrypt_zero {n : ℕ} (ρ : OneTimePad.Op (Fin n)) :
    OneTimePad.encrypt ((0 : Fin n → Bool), (0 : Fin n → Bool)) ρ = ρ := by
  rw [OneTimePad.encrypt_def, pauliString_zero]
  simp

/-- Encrypting sequentially with `k₂` then `k₁` equals encrypting with `k₁ + k₂` (global sign
cancels in conjugation). -/
theorem encrypt_encrypt {n : ℕ} (a₁ b₁ a₂ b₂ : Fin n → Bool) (ρ : OneTimePad.Op (Fin n)) :
    OneTimePad.encrypt (a₁, b₁) (OneTimePad.encrypt (a₂, b₂) ρ) =
      OneTimePad.encrypt (a₁ + a₂, b₁ + b₂) ρ := by
  rw [OneTimePad.encrypt_def, OneTimePad.encrypt_def, OneTimePad.encrypt_def]
  have hL : pauliString a₁ b₁ * (pauliString a₂ b₂ * ρ * (pauliString a₂ b₂)ᴴ) *
      (pauliString a₁ b₁)ᴴ =
      (pauliString a₁ b₁ * pauliString a₂ b₂) * ρ *
        (pauliString a₁ b₁ * pauliString a₂ b₂)ᴴ := by
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hL, pauliString_mul, Matrix.conjTranspose_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def, Complex.conj_ofReal]
  have hsq : ((signVal (a₂ ⬝ᵥ b₁) : ℂ) * (signVal (a₂ ⬝ᵥ b₁) : ℂ)) = 1 := by
    cases a₂ ⬝ᵥ b₁ <;> simp [signVal]
  rw [hsq, one_smul]

/-- Helper: if `U * pauliString a b = c • (pauliString a' b' * U)` with `c * star c = 1`, then
conjugation by `U` maps `encrypt (a, b) ρ` to `encrypt (a', b') (U * ρ * Uᴴ)`. -/
theorem conj_encrypt_of_comm_phase {n : ℕ} {U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    {a b a' b' : Fin n → Bool} {c : ℂ} (hc : c * star c = 1)
    (hcomm : U * pauliString a b = c • (pauliString a' b' * U))
    (ρ : OneTimePad.Op (Fin n)) :
    U * OneTimePad.encrypt (a, b) ρ * Uᴴ =
      OneTimePad.encrypt (a', b') (U * ρ * Uᴴ) := by
  rw [OneTimePad.encrypt_def, OneTimePad.encrypt_def]
  have hcommH : (pauliString a b)ᴴ * Uᴴ = star c • (Uᴴ * (pauliString a' b')ᴴ) := by
    have h := congrArg Matrix.conjTranspose hcomm
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul] using h
  calc
    U * (pauliString a b * ρ * (pauliString a b)ᴴ) * Uᴴ
      = (U * pauliString a b) * ρ * ((pauliString a b)ᴴ * Uᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = (c • (pauliString a' b' * U)) * ρ * (star c • (Uᴴ * (pauliString a' b')ᴴ)) := by
        rw [hcomm, hcommH]
    _ = (c * star c) • (pauliString a' b' * (U * ρ * Uᴴ) * (pauliString a' b')ᴴ) := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
        rw [mul_comm (star c) c]
    _ = pauliString a' b' * (U * ρ * Uᴴ) * (pauliString a' b')ᴴ := by
        rw [hc, one_smul]

private theorem signVal_mul_star (b : Bool) :
    (signVal b : ℂ) * star (signVal b : ℂ) = 1 := by
  cases b <;> simp [signVal]

private theorem dotProduct_eq_of_eq_on_support {n : ℕ} (b x y : Fin n → Bool)
    (h : ∀ i, b i = true → x i = y i) : b ⬝ᵥ x = b ⬝ᵥ y := by
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hbi : b i
  · change (false && x i) = (false && y i); rfl
  · rw [h i hbi]

/-- **Client-server commutation**: any placed gate `U[A]` whose wires carry zero Pauli key
(`a (A i) = false ∧ b (A i) = false`) commutes identically with `pauliString a b`. -/
theorem place_comm_pauliString_of_zero {n k : ℕ} (A : Fin k ↪ Fin n) (U : Gate k)
    {a b : Fin n → Bool} (hzero : ∀ i, a (A i) = false ∧ b (A i) = false) :
    (place A U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * pauliString a b =
      pauliString a b * (place A U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  ext y x
  rw [Matrix.mul_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single (x + a) (fun z _ hz => by
      rw [pauliString_apply]
      have hne : x ≠ z + a := fun h => hz ((bitstring_eq_add_iff x z a).mp h)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne), mul_zero]) (by simp),
    Finset.sum_eq_single (y + a) (fun z _ hz => by
      rw [pauliString_apply, ite_eq_right_of_eq_false _ _ (eq_false hz), zero_mul]) (by simp)]
  rw [pauliString_apply, pauliString_apply, place_apply, place_apply]
  have hxa : x = (x + a) + a := (bitstring_add_cancel_right x a).symm
  rw [ite_eq_left_of_eq_true _ _ (eq_true hxa), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  have hoff : (∀ j, (¬∃ i, A i = j) → y j = (x + a) j) ↔
      (∀ j, (¬∃ i, A i = j) → (y + a) j = x j) := by
    constructor <;> intro h j hj
    · have := h j hj
      change xor (y j) (a j) = x j
      rw [this]; change xor (xor (x j) (a j)) (a j) = x j; cases x j <;> cases a j <;> rfl
    · have := h j hj
      change xor (y j) (a j) = x j at this
      change y j = xor (x j) (a j)
      rw [← this]; cases y j <;> cases a j <;> rfl
  have hcomp_x : (x + a) ∘ A = x ∘ A := by
    ext i; change xor (x (A i)) (a (A i)) = x (A i); simp [(hzero i).1]
  have hcomp_y : (y + a) ∘ A = y ∘ A := by
    ext i; change xor (y (A i)) (a (A i)) = y (A i); simp [(hzero i).1]
  split_ifs with h1 h2 h3
  · have hdot : b ⬝ᵥ x = b ⬝ᵥ (y + a) := by
      refine dotProduct_eq_of_eq_on_support b x (y + a) fun j hbj => ?_
      have hnot : ¬∃ i, A i = j := by
        rintro ⟨i, rfl⟩; exact absurd ((hzero i).2.symm.trans hbj) (by decide)
      exact (hoff.mp h1 j hnot).symm
    rw [hcomp_x, hcomp_y, hdot, mul_comm]
  · exact absurd (hoff.mp h1) h2
  · exact absurd (hoff.mpr h3) h1
  · simp

/-- Density-matrix corollary: any client gate acting strictly on decrypted (zero-key) qubits
commutes with server-side Pauli encryption. -/
theorem conj_encrypt_of_zero_key {n k : ℕ} (A : Fin k ↪ Fin n) (U : Gate k)
    {a b : Fin n → Bool} (hzero : ∀ i, a (A i) = false ∧ b (A i) = false)
    (ρ : OneTimePad.Op (Fin n)) :
    (place A U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * OneTimePad.encrypt (a, b) ρ *
        (place A U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ =
      OneTimePad.encrypt (a, b)
        ((place A U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * ρ *
          (place A U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ) :=
  conj_encrypt_of_comm_phase (c := 1) (by simp)
    (by simpa using place_comm_pauliString_of_zero A U hzero) ρ

/-! ### Exact Clifford key-update rules (`main.tex:170, 185, 229, 237, 279, 287`) -/

private theorem dotProduct_update_xor_left {n : ℕ} (b z : Fin n → Bool) (i : Fin n) (v : Bool) :
    Function.update b i (xor (b i) v) ⬝ᵥ z = xor (b ⬝ᵥ z) (v && z i) := by
  have h1 : Function.update b i (xor (b i) v) = b + (fun j => if j = i then v else false) := by
    ext j
    rw [Pi.add_apply]
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self, ↓reduceIte]; rfl
    · simp only [Function.update_of_ne hj, ite_eq_right_of_eq_false _ _ (eq_false hj)]
      change b j = xor (b j) false; simp
  rw [h1, add_dotProduct]
  change xor (b ⬝ᵥ z) (∑ j : Fin n, (if j = i then v else false) * z j) = _
  rw [Finset.sum_eq_single i (fun j _ hj => by
      rw [ite_eq_right_of_eq_false _ _ (eq_false hj)]
      change (false && z j) = false; rfl) (by simp)]
  simp only [↓reduceIte]
  rfl

private theorem dotProduct_update_left {n : ℕ} (b z : Fin n → Bool) (i : Fin n) (v : Bool) :
    Function.update b i v ⬝ᵥ z = xor (b ⬝ᵥ z) (xor (b i) v && z i) := by
  have h := dotProduct_update_xor_left b z i (xor (b i) v)
  have hupd : Function.update b i (xor (b i) (xor (b i) v)) = Function.update b i v := by
    congr 1; cases b i <;> cases v <;> rfl
  rwa [hupd] at h

private theorem dotProduct_update_right {n : ℕ} (b z : Fin n → Bool) (i : Fin n) (v : Bool) :
    b ⬝ᵥ Function.update z i v = xor (b ⬝ᵥ z) (b i && xor (z i) v) := by
  rw [dotProduct_comm, dotProduct_update_left, dotProduct_comm, Bool.and_comm]

/-- **Clifford key-update for `X` (`Gate.not`)**: `X_i (X^a Z^b) = (-1)^{b_i} (X^a Z^b) X_i`. -/
theorem placedNot_mul_pauliString {n : ℕ} (i : Fin n) (a b : Fin n → Bool) :
    ((placed1 Gate.not i).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * pauliString a b =
      (signVal (b i) : ℂ) • (pauliString a b *
        ((placed1 Gate.not i).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) := by
  ext y x
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  let x' := Function.update x i (!x i)
  rw [Finset.sum_eq_single (x + a) (fun z _ hz => by
      rw [pauliString_apply]
      have hne : x ≠ z + a := fun h => hz ((bitstring_eq_add_iff x z a).mp h)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne), mul_zero]) (by simp),
    Finset.sum_eq_single x' (fun z _ hz => by
      rw [placedNot_matrix_apply, ite_eq_right_of_eq_false _ _ (eq_false hz), mul_zero]) (by simp)]
  rw [placedNot_matrix_apply, pauliString_apply, pauliString_apply, placedNot_matrix_apply,
    ite_eq_left_of_eq_true _ _ (eq_true rfl), mul_one]
  have hxa : x = (x + a) + a := (bitstring_add_cancel_right x a).symm
  rw [ite_eq_left_of_eq_true _ _ (eq_true hxa)]
  have heq : (y = Function.update (x + a) i (!(x + a) i)) ↔ (x' = y + a) := by
    constructor <;> intro h <;> ext j
    · by_cases hj : j = i
      · subst hj
        have hy := congrFun h j
        simp only [Function.update_self] at hy
        dsimp only [x']
        rw [Function.update_self, Pi.add_apply, hy, Pi.add_apply]
        change (!x j) = xor (!(xor (x j) (a j))) (a j)
        cases x j <;> cases a j <;> rfl
      · have hy := congrFun h j
        simp only [Function.update_of_ne hj] at hy
        dsimp only [x']
        rw [Function.update_of_ne hj, Pi.add_apply, hy, Pi.add_apply]
        change x j = xor (xor (x j) (a j)) (a j)
        cases x j <;> cases a j <;> rfl
    · by_cases hj : j = i
      · subst hj
        have hx := congrFun h j
        simp only [x', Function.update_self, Pi.add_apply] at hx
        simp only [Function.update_self, Pi.add_apply]
        change (!x j) = xor (y j) (a j) at hx
        change y j = !(xor (x j) (a j))
        cases hxj : x j <;> cases hyj : y j <;> cases haj : a j <;> simp_all
      · have hx := congrFun h j
        simp only [x', Function.update_of_ne hj, Pi.add_apply] at hx
        simp only [Function.update_of_ne hj, Pi.add_apply]
        change x j = xor (y j) (a j) at hx
        change y j = xor (x j) (a j)
        cases hxj : x j <;> cases hyj : y j <;> cases haj : a j <;> simp_all
  split_ifs with h1 h2 h3
  · have hdot : b ⬝ᵥ x' = xor (b ⬝ᵥ x) (b i) := by
      have := dotProduct_update_right b x i (!x i)
      have hxor : xor (x i) (!x i) = true := by cases x i <;> rfl
      simpa [x', hxor] using this
    rw [one_mul, hdot, signVal_xor, Complex.ofReal_mul]
    have hsq : (signVal (b i) : ℂ) * (signVal (b i) : ℂ) = 1 := by
      cases b i <;> simp [signVal]
    calc
      (signVal (b ⬝ᵥ x) : ℂ)
        = (signVal (b i) : ℂ) * (signVal (b i) : ℂ) * (signVal (b ⬝ᵥ x) : ℂ) := by
          rw [hsq, one_mul]
      _ = (signVal (b i) : ℂ) * ((signVal (b ⬝ᵥ x) : ℂ) * (signVal (b i) : ℂ)) := by ring
  · exact absurd (heq.mp h1) h2
  · exact absurd (heq.mpr h3) h1
  · simp

/-- **Clifford key-update for `Z` (`Gate.pauliZ`)**: `Z_i (X^a Z^b) = (-1)^{a_i} (X^a Z^b) Z_i`. -/
theorem placedPauliZ_mul_pauliString {n : ℕ} (i : Fin n) (a b : Fin n → Bool) :
    ((placed1 Gate.pauliZ i).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * pauliString a b =
      (signVal (a i) : ℂ) • (pauliString a b *
        ((placed1 Gate.pauliZ i).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) := by
  ext y x
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single y (fun z _ hz => by
      rw [placedPauliZ_matrix_apply, ite_eq_right_of_eq_false _ _ (eq_false hz.symm), zero_mul])
      (by simp),
    Finset.sum_eq_single x (fun z _ hz => by
      rw [placedPauliZ_matrix_apply, ite_eq_right_of_eq_false _ _ (eq_false hz), mul_zero])
      (by simp)]
  rw [placedPauliZ_matrix_apply, placedPauliZ_matrix_apply, pauliString_apply,
    ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  split_ifs with h
  · have hxi : x i = xor (y i) (a i) := by rw [h]; rfl
    rw [hxi, signVal_xor, Complex.ofReal_mul]
    have hsq : (signVal (a i) : ℂ) * (signVal (a i) : ℂ) = 1 := by
      cases a i <;> simp [signVal]
    calc
      (signVal (y i) : ℂ) * (signVal (b ⬝ᵥ x) : ℂ)
        = (signVal (a i) : ℂ) * (signVal (a i) : ℂ) *
            ((signVal (y i) : ℂ) * (signVal (b ⬝ᵥ x) : ℂ)) := by rw [hsq, one_mul]
      _ = (signVal (a i) : ℂ) *
            ((signVal (b ⬝ᵥ x) : ℂ) * ((signVal (y i) : ℂ) * (signVal (a i) : ℂ))) := by ring
  · simp

/-- **Clifford key-update for `H` (`Gate.hadamard`)**: applying `H` to wire `i` swaps `(a i, b i)`
with global sign `(-1)^{a_i b_i}`. -/
theorem placedHadamard_mul_pauliString {n : ℕ} (i : Fin n) (a b : Fin n → Bool) :
    let a' := Function.update a i (b i)
    let b' := Function.update b i (a i)
    ((placed1 Gate.hadamard i).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * pauliString a b =
      (signVal (a i && b i) : ℂ) • (pauliString a' b' *
        ((placed1 Gate.hadamard i).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) := by
  intro a' b'
  ext y x
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (x + a) (fun z _ hz => by
      rw [pauliString_apply]
      have hne : x ≠ z + a := fun h => hz ((bitstring_eq_add_iff x z a).mp h)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne), mul_zero]) (by simp),
    Finset.sum_eq_single (y + a') (fun z _ hz => by
      rw [pauliString_apply, ite_eq_right_of_eq_false _ _ (eq_false hz), zero_mul]) (by simp)]
  rw [placedHadamard_matrix_apply, pauliString_apply, pauliString_apply,
    placedHadamard_matrix_apply]
  have hxa : x = (x + a) + a := (bitstring_add_cancel_right x a).symm
  rw [ite_eq_left_of_eq_true _ _ (eq_true hxa), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  have hoff : (∀ j, j ≠ i → y j = (x + a) j) ↔ (∀ j, j ≠ i → (y + a') j = x j) := by
    constructor <;> intro h j hj
    · have ha' : a' j = a j := Function.update_of_ne hj _ _
      have := h j hj
      change xor (y j) (a' j) = x j
      rw [ha', this]; change xor (xor (x j) (a j)) (a j) = x j; cases x j <;> cases a j <;> rfl
    · have ha' : a' j = a j := Function.update_of_ne hj _ _
      have := h j hj
      change xor (y j) (a' j) = x j at this
      rw [ha'] at this
      change y j = xor (x j) (a j)
      rw [← this]; cases y j <;> cases a j <;> rfl
  split_ifs with h1 h2 h3
  · have hdot : b' ⬝ᵥ (y + a') =
        xor (b ⬝ᵥ x) (xor (b i && x i) (a i && xor (y i) (b i))) := by
      have hsplit : ∀ f : Fin n → Bool,
          f ⬝ᵥ (y + a') = xor (f i && (y + a') i)
            (∑ j ∈ Finset.univ.erase i, f j * (y + a') j) := by
        intro f
        change ∑ j : Fin n, f j * (y + a') j = _
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        rfl
      have hsplit_x : b ⬝ᵥ x = xor (b i && x i) (∑ j ∈ Finset.univ.erase i, b j * x j) := by
        change ∑ j : Fin n, b j * x j = _
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        rfl
      have hrest : ∑ j ∈ Finset.univ.erase i, b' j * (y + a') j =
          ∑ j ∈ Finset.univ.erase i, b j * x j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        rw [show b' j = b j from Function.update_of_ne hji _ _, h2 j hji]
      rw [hsplit b', hrest, hsplit_x]
      have hbi' : b' i = a i := Function.update_self i _ _
      have hya' : (y + a') i = xor (y i) (b i) := by
        change xor (y i) (a' i) = _; simp [a']
      rw [hbi', hya']
      cases b i <;> cases x i <;> cases a i <;> cases y i <;>
        cases (∑ j ∈ Finset.univ.erase i, b j * x j) <;> rfl
    have hphase :
        (signVal (y i && (x + a) i) : ℂ) * (signVal (b ⬝ᵥ x) : ℂ) =
          (signVal (a i && b i) : ℂ) *
            ((signVal (b' ⬝ᵥ (y + a')) : ℂ) * (signVal ((y + a') i && x i) : ℂ)) := by
      rw [hdot, signVal_xor, signVal_xor]
      have hxa_i : (x + a) i = xor (x i) (a i) := rfl
      have hya_i : (y + a') i = xor (y i) (b i) := by
        change xor (y i) (a' i) = _; simp [a']
      rw [hxa_i, hya_i]
      push_cast
      cases a i <;> cases b i <;> cases x i <;> cases y i <;> cases (b ⬝ᵥ x) <;>
        simp [signVal]
    calc
      (signVal (y i && (x + a) i) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (signVal (b ⬝ᵥ x) : ℂ)
        = ((signVal (y i && (x + a) i) : ℂ) * (signVal (b ⬝ᵥ x) : ℂ)) *
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by ring
      _ = (signVal (a i && b i) : ℂ) *
            ((signVal (b' ⬝ᵥ (y + a')) : ℂ) * (signVal ((y + a') i && x i) : ℂ)) *
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by rw [hphase]
      _ = _ := by ring
  · exact absurd (hoff.mp h1) h2
  · exact absurd (hoff.mpr h3) h1
  · simp

/-- **Clifford key-update for `S` (`phaseS`)**: applying `S` to wire `i` updates `b i ↦ b i ⊕ a i`
up to a unit-modulus global phase `i^{a_i}`. -/
theorem placedPhaseS_mul_pauliString {n : ℕ} (i : Fin n) (a b : Fin n → Bool) :
    let b' := Function.update b i (xor (b i) (a i))
    let c : ℂ := if a i then Complex.I else 1
    ((placed1 phaseS i).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * pauliString a b =
      c • (pauliString a b' *
        ((placed1 phaseS i).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) := by
  intro b' c
  ext y x
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single y (fun z _ hz => by
      rw [placedPhaseS_matrix_apply, ite_eq_right_of_eq_false _ _ (eq_false hz.symm), zero_mul])
      (by simp),
    Finset.sum_eq_single x (fun z _ hz => by
      rw [placedPhaseS_matrix_apply, ite_eq_right_of_eq_false _ _ (eq_false hz), mul_zero])
      (by simp)]
  rw [placedPhaseS_matrix_apply, placedPhaseS_matrix_apply, pauliString_apply, pauliString_apply,
    ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  by_cases h : x = y + a
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h)]
    have hdot : b' ⬝ᵥ x = xor (b ⬝ᵥ x) (a i && x i) := dotProduct_update_xor_left b x i (a i)
    have hxi : x i = xor (y i) (a i) := by rw [h]; rfl
    rw [hdot, signVal_xor, Complex.ofReal_mul]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    dsimp only [c]
    cases hai : a i <;> cases hyi : y i
    · have hxi' : x i = false := by simp [hxi, hai, hyi]
      simp [hxi', signVal]
    · have hxi' : x i = true := by simp [hxi, hai, hyi]
      simp [hxi', signVal]; ring
    · have hxi' : x i = true := by simp [hxi, hai, hyi]
      simp only [hxi', ↓reduceIte, Bool.true_and, signVal]
      calc
        1 * (signVal (b ⬝ᵥ x) : ℂ) = -(Complex.I * Complex.I) * (signVal (b ⬝ᵥ x) : ℂ) := by
          rw [hI2]; ring
        _ = Complex.I * ((signVal (b ⬝ᵥ x) : ℂ) * (-1 : ℝ) * Complex.I) := by push_cast; ring
    · have hxi' : x i = false := by simp [hxi, hai, hyi]
      simp [hxi', signVal]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h)]
    simp

/-- **Clifford key-update for `CNOT` (`main.tex:170, 185, 229, 237`)**: applying `CNOT(c, t)`
updates `a t ↦ a t ⊕ a c` and `b c ↦ b c ⊕ b t` identically (global phase `+1`). -/
theorem placedCNOT_mul_pauliString {n : ℕ} {c t : Fin n} (hct : c ≠ t) (a b : Fin n → Bool) :
    let a' := Function.update a t (xor (a t) (a c))
    let b' := Function.update b c (xor (b c) (b t))
    ((placed2 Gate.cnot hct).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * pauliString a b =
      pauliString a' b' *
        ((placed2 Gate.cnot hct).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  intro a' b'
  ext y x
  rw [Matrix.mul_apply, Matrix.mul_apply]
  let x' := Function.update x t (xor (x t) (x c))
  rw [Finset.sum_eq_single (x + a) (fun z _ hz => by
      rw [pauliString_apply]
      have hne : x ≠ z + a := fun h => hz ((bitstring_eq_add_iff x z a).mp h)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne), mul_zero]) (by simp),
    Finset.sum_eq_single x' (fun z _ hz => by
      rw [placedCNOT_matrix_apply, ite_eq_right_of_eq_false _ _ (eq_false hz), mul_zero])
      (by simp)]
  rw [placedCNOT_matrix_apply, pauliString_apply, pauliString_apply, placedCNOT_matrix_apply,
    ite_eq_left_of_eq_true _ _ (eq_true rfl), mul_one]
  have hxa : x = (x + a) + a := (bitstring_add_cancel_right x a).symm
  rw [ite_eq_left_of_eq_true _ _ (eq_true hxa)]
  have heq : (y = Function.update (x + a) t (xor ((x + a) t) ((x + a) c))) ↔ (x' = y + a') := by
    constructor <;> intro h <;> ext j
    · by_cases hjt : j = t
      · subst hjt
        have hy := congrFun h j
        simp only [Function.update_self] at hy
        dsimp only [x']
        rw [Function.update_self, Pi.add_apply, hy]
        simp only [a', Function.update_self, Pi.add_apply]
        change xor (x j) (x c) = xor (xor (xor (x j) (a j)) (xor (x c) (a c))) (xor (a j) (a c))
        cases x j <;> cases x c <;> cases a j <;> cases a c <;> rfl
      · have hy := congrFun h j
        simp only [Function.update_of_ne hjt] at hy
        dsimp only [x']
        rw [Function.update_of_ne hjt, Pi.add_apply, hy]
        simp only [a', Function.update_of_ne hjt, Pi.add_apply]
        change x j = xor (xor (x j) (a j)) (a j)
        cases x j <;> cases a j <;> rfl
    · by_cases hjt : j = t
      · subst hjt
        have hx := congrFun h j
        simp only [x', a', Function.update_self, Pi.add_apply] at hx
        simp only [Function.update_self, Pi.add_apply]
        change xor (x j) (x c) = xor (y j) (xor (a j) (a c)) at hx
        change y j = xor (xor (x j) (a j)) (xor (x c) (a c))
        cases hxj : x j <;> cases hxc : x c <;> cases hyj : y j <;>
          cases haj : a j <;> cases hac : a c <;> simp_all
      · have hx := congrFun h j
        simp only [x', a', Function.update_of_ne hjt, Pi.add_apply] at hx
        simp only [Function.update_of_ne hjt, Pi.add_apply]
        change x j = xor (y j) (a j) at hx
        change y j = xor (x j) (a j)
        cases hxj : x j <;> cases hyj : y j <;> cases haj : a j <;> simp_all
  split_ifs with h1 h2 h3
  · have hdot : b' ⬝ᵥ x' = b ⬝ᵥ x := by
      rw [dotProduct_update_xor_left, dotProduct_update_right]
      have hxc : x' c = x c := Function.update_of_ne hct _ _
      have hxt : xor (x t) (xor (x t) (x c)) = x c := by cases x t <;> cases x c <;> rfl
      rw [hxc, hxt]
      cases b ⬝ᵥ x <;> cases b t <;> cases x c <;> rfl
    rw [one_mul, hdot]
  · exact absurd (heq.mp h1) h2
  · exact absurd (heq.mpr h3) h1
  · simp

/-- **Clifford key-update for `CZ` (`main.tex:170, 229, 416`)**: applying `CZ(u, v)` updates
`b u ↦ b u ⊕ a v` and `b v ↦ b v ⊕ a u`, with global sign `(-1)^{a_u a_v}`. -/
theorem placedCZ_mul_pauliString {n : ℕ} {u v : Fin n} (huv : u ≠ v) (a b : Fin n → Bool) :
    let b' := Function.update (Function.update b u (xor (b u) (a v))) v (xor (b v) (a u))
    ((placed2 cz huv).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * pauliString a b =
      (signVal (a u && a v) : ℂ) • (pauliString a b' *
        ((placed2 cz huv).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) := by
  intro b'
  ext y x
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single y (fun z _ hz => by
      rw [placedCZ_matrix_apply, ite_eq_right_of_eq_false _ _ (eq_false hz.symm), zero_mul])
      (by simp),
    Finset.sum_eq_single x (fun z _ hz => by
      rw [placedCZ_matrix_apply, ite_eq_right_of_eq_false _ _ (eq_false hz), mul_zero])
      (by simp)]
  rw [placedCZ_matrix_apply, placedCZ_matrix_apply, pauliString_apply, pauliString_apply,
    ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  by_cases h : x = y + a
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h)]
    have hxu : x u = xor (y u) (a u) := by rw [h]; rfl
    have hxv : x v = xor (y v) (a v) := by rw [h]; rfl
    have hdot : b' ⬝ᵥ x = xor (xor (b ⬝ᵥ x) (a v && x u)) (a u && x v) := by
      dsimp only [b']
      have hbv : Function.update b u (xor (b u) (a v)) v = b v :=
        Function.update_of_ne huv.symm _ _
      rw [← hbv, dotProduct_update_xor_left, dotProduct_update_xor_left]
    rw [hdot, signVal_xor, signVal_xor, Complex.ofReal_mul, Complex.ofReal_mul, hxu, hxv]
    cases y u <;> cases y v <;> cases a u <;> cases a v <;> cases (b ⬝ᵥ x) <;>
      simp [signVal]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h)]
    simp

/-- **Clifford key-update for wire permutations (`wirePerm σ`)**: permuting wires by `σ`
permutes the OTP key `(a, b) ↦ (a ∘ σ⁻¹, b ∘ σ⁻¹)` with global phase `+1`. -/
theorem wirePerm_mul_pauliString {n : ℕ} (σ : Equiv.Perm (Fin n)) (a b : Fin n → Bool) :
    (wirePerm σ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * pauliString a b =
      pauliString (a ∘ σ.symm) (b ∘ σ.symm) *
        (wirePerm σ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  ext y x
  rw [Matrix.mul_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single (x + a) (fun z _ hz => by
      rw [pauliString_apply]
      have hne : x ≠ z + a := fun h => hz ((bitstring_eq_add_iff x z a).mp h)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne), mul_zero]) (by simp),
    Finset.sum_eq_single (x ∘ σ.symm) (fun z _ hz => by
      rw [wirePerm_apply, ite_eq_right_of_eq_false _ _ (eq_false hz), mul_zero]) (by simp)]
  rw [wirePerm_apply, pauliString_apply, pauliString_apply, wirePerm_apply,
    ite_eq_left_of_eq_true _ _ (eq_true rfl), mul_one]
  have hxa : x = (x + a) + a := (bitstring_add_cancel_right x a).symm
  rw [ite_eq_left_of_eq_true _ _ (eq_true hxa)]
  have heq : (y = (x + a) ∘ σ.symm) ↔ (x ∘ σ.symm = y + a ∘ σ.symm) := by
    constructor <;> intro h <;> ext j
    · have := congrFun h j
      change x (σ.symm j) = xor (y j) (a (σ.symm j))
      rw [this]; change x (σ.symm j) = xor (xor (x (σ.symm j)) (a (σ.symm j))) (a (σ.symm j))
      cases x (σ.symm j) <;> cases a (σ.symm j) <;> rfl
    · have := congrFun h j
      change y j = xor (x (σ.symm j)) (a (σ.symm j))
      change x (σ.symm j) = xor (y j) (a (σ.symm j)) at this
      rw [this]; cases y j <;> cases a (σ.symm j) <;> rfl
  split_ifs with h1 h2 h3
  · have hdot : (b ∘ σ.symm) ⬝ᵥ (x ∘ σ.symm) = b ⬝ᵥ x :=
      Fintype.sum_equiv σ.symm (fun i => (b ∘ σ.symm) i * (x ∘ σ.symm) i) (fun i => b i * x i)
        (fun _ => rfl)
    rw [one_mul, hdot]
  · exact absurd (heq.mp h1) h2
  · exact absurd (heq.mpr h3) h1
  · simp

/-- Density-matrix Clifford key update for `X`. -/
theorem conj_encrypt_placedNot {n : ℕ} (i : Fin n) (a b : Fin n → Bool)
    (ρ : OneTimePad.Op (Fin n)) :
    ((placed1 Gate.not i).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
        OneTimePad.encrypt (a, b) ρ *
        ((placed1 Gate.not i).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ =
      OneTimePad.encrypt (a, b)
        (((placed1 Gate.not i).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * ρ *
          ((placed1 Gate.not i).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ) :=
  conj_encrypt_of_comm_phase (signVal_mul_star (b i)) (placedNot_mul_pauliString i a b) ρ

/-- Density-matrix Clifford key update for `Z`. -/
theorem conj_encrypt_placedPauliZ {n : ℕ} (i : Fin n) (a b : Fin n → Bool)
    (ρ : OneTimePad.Op (Fin n)) :
    ((placed1 Gate.pauliZ i).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
        OneTimePad.encrypt (a, b) ρ *
        ((placed1 Gate.pauliZ i).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ =
      OneTimePad.encrypt (a, b)
        (((placed1 Gate.pauliZ i).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * ρ *
          ((placed1 Gate.pauliZ i).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ) :=
  conj_encrypt_of_comm_phase (signVal_mul_star (a i)) (placedPauliZ_mul_pauliString i a b) ρ

/-- Density-matrix Clifford key update for `H`. -/
theorem conj_encrypt_placedHadamard {n : ℕ} (i : Fin n) (a b : Fin n → Bool)
    (ρ : OneTimePad.Op (Fin n)) :
    ((placed1 Gate.hadamard i).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
        OneTimePad.encrypt (a, b) ρ *
        ((placed1 Gate.hadamard i).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ =
      OneTimePad.encrypt (Function.update a i (b i), Function.update b i (a i))
        (((placed1 Gate.hadamard i).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * ρ *
          ((placed1 Gate.hadamard i).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ) :=
  conj_encrypt_of_comm_phase (signVal_mul_star (a i && b i))
    (placedHadamard_mul_pauliString i a b) ρ

/-- Density-matrix Clifford key update for `S`. -/
theorem conj_encrypt_placedPhaseS {n : ℕ} (i : Fin n) (a b : Fin n → Bool)
    (ρ : OneTimePad.Op (Fin n)) :
    ((placed1 phaseS i).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
        OneTimePad.encrypt (a, b) ρ *
        ((placed1 phaseS i).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ =
      OneTimePad.encrypt (a, Function.update b i (xor (b i) (a i)))
        (((placed1 phaseS i).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * ρ *
          ((placed1 phaseS i).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ) :=
  conj_encrypt_of_comm_phase (by cases a i <;> simp [Complex.I_mul_I])
    (placedPhaseS_mul_pauliString i a b) ρ

/-- Density-matrix Clifford key update for `CNOT`. -/
theorem conj_encrypt_placedCNOT {n : ℕ} {c t : Fin n} (hct : c ≠ t) (a b : Fin n → Bool)
    (ρ : OneTimePad.Op (Fin n)) :
    ((placed2 Gate.cnot hct).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
        OneTimePad.encrypt (a, b) ρ *
        ((placed2 Gate.cnot hct).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ =
      OneTimePad.encrypt
        (Function.update a t (xor (a t) (a c)), Function.update b c (xor (b c) (b t)))
        (((placed2 Gate.cnot hct).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * ρ *
          ((placed2 Gate.cnot hct).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ) :=
  conj_encrypt_of_comm_phase (c := 1) (by simp)
    (by simpa using placedCNOT_mul_pauliString hct a b) ρ

/-- Density-matrix Clifford key update for `CZ`. -/
theorem conj_encrypt_placedCZ {n : ℕ} {u v : Fin n} (huv : u ≠ v) (a b : Fin n → Bool)
    (ρ : OneTimePad.Op (Fin n)) :
    ((placed2 cz huv).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
        OneTimePad.encrypt (a, b) ρ *
        ((placed2 cz huv).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ =
      OneTimePad.encrypt
        (a, Function.update (Function.update b u (xor (b u) (a v))) v (xor (b v) (a u)))
        (((placed2 cz huv).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * ρ *
          ((placed2 cz huv).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ) :=
  conj_encrypt_of_comm_phase (signVal_mul_star (a u && a v))
    (placedCZ_mul_pauliString huv a b) ρ

/-- Density-matrix key update for `wirePerm σ`. -/
theorem conj_encrypt_wirePerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (a b : Fin n → Bool)
    (ρ : OneTimePad.Op (Fin n)) :
    (wirePerm σ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * OneTimePad.encrypt (a, b) ρ *
        (wirePerm σ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ =
      OneTimePad.encrypt (a ∘ σ.symm, b ∘ σ.symm)
        ((wirePerm σ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * ρ *
          (wirePerm σ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ) :=
  conj_encrypt_of_comm_phase (c := 1) (by simp)
    (by simpa using wirePerm_mul_pauliString σ a b) ρ

/-! ### Non-Clifford `CCZ` under `Z`-only vs. full `X^a Z^b` encryption (`main.tex:82, 414`) -/

/-- Under `Z`-only encryption (`a = 0`, `main.tex:82, 185`), `CCZ` commutes identically with
`pauliString 0 b = pauliZPow b`. -/
theorem ccz_comm_pauliZPow (b : Fin 3 → Bool) :
    (ccz : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) * pauliString 0 b =
      pauliString 0 b * (ccz : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) := by
  ext y x
  rw [Matrix.mul_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single y (fun z _ hz => by
      rw [ccz_apply, ite_eq_right_of_eq_false _ _ (eq_false hz.symm), zero_mul]) (by simp),
    Finset.sum_eq_single x (fun z _ hz => by
      rw [ccz_apply, ite_eq_right_of_eq_false _ _ (eq_false hz), mul_zero]) (by simp)]
  rw [ccz_apply, ccz_apply, pauliString_apply,
    ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  simp only [add_zero]
  by_cases h : x = y
  · subst h; simp [mul_comm]
  · simp [h]

/-- Under full `X^a Z^b` encryption, conjugating `X₀` by `CCZ` yields `CZ₁₂ · X₀` (an entangling
Clifford correction rather than a single-qubit Pauli). -/
theorem ccz_conj_pauliX_zero_eq :
    ccz * (placed1 Gate.not (0 : Fin 3)).matrix * ccz =
      (placed2 cz (by decide : (1 : Fin 3) ≠ 2)).matrix *
        (placed1 Gate.not (0 : Fin 3)).matrix := by
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single x (fun z _ hz => by
      rw [ccz_apply, ite_eq_right_of_eq_false _ _ (eq_false hz), mul_zero]) (by simp),
    Matrix.mul_apply,
    Finset.sum_eq_single y (fun z _ hz => by
      rw [ccz_apply, ite_eq_right_of_eq_false _ _ (eq_false hz.symm), zero_mul]) (by simp),
    Finset.sum_eq_single y (fun z _ hz => by
      rw [placedCZ_matrix_apply, ite_eq_right_of_eq_false _ _ (eq_false hz.symm), zero_mul])
      (by simp)]
  rw [ccz_apply, ccz_apply, placedCZ_matrix_apply, placedNot_matrix_apply,
    ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true rfl),
    ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  by_cases hy : y = Function.update x 0 (!x 0)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hy), hy]
    have h0 : Function.update x 0 (!x 0) 0 = !x 0 := Function.update_self 0 _ _
    have h1 : Function.update x 0 (!x 0) 1 = x 1 := Function.update_of_ne (by decide) _ _
    have h2 : Function.update x 0 (!x 0) 2 = x 2 := Function.update_of_ne (by decide) _ _
    rw [h0, h1, h2]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> simp [signVal]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hy)]
    simp

/-- `CCZ · X₀ · CCZ` is **not** a scalar multiple of any Pauli string `X^a Z^b`: full `X^a Z^b`
encryption through `CCZ` requires non-Pauli (Clifford `CZ`) decryption rules (`main.tex:414`). -/
theorem ccz_conj_pauliX_zero_not_pauliString :
    ¬∃ (c : ℂ) (a b : Fin 3 → Bool),
      ((ccz * (placed1 Gate.not (0 : Fin 3)).matrix * ccz :
          unitaryGroup (Fin 3 → Bool) ℂ) : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) =
        c • pauliString a b := by
  rintro ⟨c, a, b, h⟩
  rw [ccz_conj_pauliX_zero_eq] at h
  let f (x : Fin 3 → Bool) : Fin 3 → Bool := Function.update x 0 (!x 0)
  have heval (x : Fin 3 → Bool) :
      (((placed2 cz (by decide : (1 : Fin 3) ≠ 2)).matrix *
          (placed1 Gate.not (0 : Fin 3)).matrix : unitaryGroup (Fin 3 → Bool) ℂ) :
        Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) (f x) x =
        (signVal (x 1 && x 2) : ℂ) := by
    rw [Submonoid.coe_mul, Matrix.mul_apply]
    rw [Finset.sum_eq_single (f x) (fun z _ hz => by
        rw [placedNot_matrix_apply, ite_eq_right_of_eq_false _ _ (eq_false hz), mul_zero])
        (by simp)]
    rw [placedNot_matrix_apply, placedCZ_matrix_apply,
      ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true rfl), mul_one]
    have h1 : f x 1 = x 1 := Function.update_of_ne (by decide) _ _
    have h2 : f x 2 = x 2 := Function.update_of_ne (by decide) _ _
    rw [h1, h2]
  let x₀₀ : Fin 3 → Bool := ![false, false, false]
  let x₀₁ : Fin 3 → Bool := ![false, false, true]
  let x₁₀ : Fin 3 → Bool := ![false, true, false]
  let x₁₁ : Fin 3 → Bool := ![false, true, true]
  have hp (x : Fin 3 → Bool) :
      c * (if x = f x + a then (signVal (b ⬝ᵥ x) : ℂ) else 0) =
        (signVal (x 1 && x 2) : ℂ) := by
    have hx := congrFun (congrFun h (f x)) x
    rw [heval x, Matrix.smul_apply, smul_eq_mul, pauliString_apply] at hx
    exact hx.symm
  have h00 := hp x₀₀
  have h01 := hp x₀₁
  have h10 := hp x₁₀
  have h11 := hp x₁₁
  have ha : x₀₀ = f x₀₀ + a := by
    by_contra hne
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne), mul_zero] at h00
    simp [x₀₀, signVal] at h00
  have ha_eq : a = ![true, false, false] := by
    ext j
    have hj := congrFun ha j
    fin_cases j
    · change false = xor true (a 0) at hj
      cases ha0 : a 0
      · rw [ha0] at hj; cases hj
      · exact ha0
    · change false = xor false (a 1) at hj
      cases ha1 : a 1
      · exact ha1
      · rw [ha1] at hj; cases hj
    · change false = xor false (a 2) at hj
      cases ha2 : a 2
      · exact ha2
      · rw [ha2] at hj; cases hj
  have hfx (x : Fin 3 → Bool) : x = f x + a := by
    ext j; fin_cases j
    · change x 0 = xor (!x 0) (a 0); rw [ha_eq]; cases x 0 <;> rfl
    · change x 1 = xor (x 1) (a 1); rw [ha_eq]; cases x 1 <;> rfl
    · change x 2 = xor (x 2) (a 2); rw [ha_eq]; cases x 2 <;> rfl
  rw [ite_eq_left_of_eq_true _ _ (eq_true (hfx x₀₀))] at h00
  rw [ite_eq_left_of_eq_true _ _ (eq_true (hfx x₀₁))] at h01
  rw [ite_eq_left_of_eq_true _ _ (eq_true (hfx x₁₀))] at h10
  rw [ite_eq_left_of_eq_true _ _ (eq_true (hfx x₁₁))] at h11
  have hv00 : (signVal (x₀₀ 1 && x₀₀ 2) : ℂ) = 1 := by simp [x₀₀, signVal]
  have hv01 : (signVal (x₀₁ 1 && x₀₁ 2) : ℂ) = 1 := by simp [x₀₁, signVal]
  have hv10 : (signVal (x₁₀ 1 && x₁₀ 2) : ℂ) = 1 := by simp [x₁₀, signVal]
  have hv11 : (signVal (x₁₁ 1 && x₁₁ 2) : ℂ) = -1 := by simp [x₁₁, signVal]
  rw [hv00] at h00; rw [hv01] at h01; rw [hv10] at h10; rw [hv11] at h11
  have hdot_prod :
      (signVal (b ⬝ᵥ x₀₀) : ℂ) * (signVal (b ⬝ᵥ x₁₁) : ℂ) =
        (signVal (b ⬝ᵥ x₀₁) : ℂ) * (signVal (b ⬝ᵥ x₁₀) : ℂ) := by
    have hsum : b ⬝ᵥ x₀₀ + b ⬝ᵥ x₁₁ = b ⬝ᵥ x₀₁ + b ⬝ᵥ x₁₀ := by
      rw [← dotProduct_add, ← dotProduct_add]
      congr 1; ext j; fin_cases j <;> decide
    have hxor : xor (b ⬝ᵥ x₀₀) (b ⬝ᵥ x₁₁) = xor (b ⬝ᵥ x₀₁) (b ⬝ᵥ x₁₀) := hsum
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← signVal_xor, ← signVal_xor, hxor]
  have hprod1 : (c * (signVal (b ⬝ᵥ x₀₀) : ℂ)) * (c * (signVal (b ⬝ᵥ x₁₁) : ℂ)) = -1 := by
    rw [h00, h11]; norm_num
  have hprod2 : (c * (signVal (b ⬝ᵥ x₀₁) : ℂ)) * (c * (signVal (b ⬝ᵥ x₁₀) : ℂ)) = 1 := by
    rw [h01, h10]; norm_num
  have heq_prod : (c * (signVal (b ⬝ᵥ x₀₀) : ℂ)) * (c * (signVal (b ⬝ᵥ x₁₁) : ℂ)) =
      (c * (signVal (b ⬝ᵥ x₀₁) : ℂ)) * (c * (signVal (b ⬝ᵥ x₁₀) : ℂ)) := by
    calc
      (c * (signVal (b ⬝ᵥ x₀₀) : ℂ)) * (c * (signVal (b ⬝ᵥ x₁₁) : ℂ))
        = c * c * ((signVal (b ⬝ᵥ x₀₀) : ℂ) * (signVal (b ⬝ᵥ x₁₁) : ℂ)) := by ring
      _ = c * c * ((signVal (b ⬝ᵥ x₀₁) : ℂ) * (signVal (b ⬝ᵥ x₁₀) : ℂ)) := by rw [hdot_prod]
      _ = _ := by ring
  rw [hprod1, hprod2] at heq_prod
  norm_num at heq_prod

/-- Clifford byproduct operator
`CZ₁₂^{a₀} CZ₀₂^{a₁} CZ₀₁^{a₂} Z₀^{a₁ a₂} Z₁^{a₀ a₂} Z₂^{a₀ a₁}` arising when conjugating a
3-qubit Pauli string `X^a Z^b` by `CCZ` (`main.tex:82, 185, 414, 420`). -/
noncomputable def cczCliffordCorrection (a : Fin 3 → Bool) :
    unitaryGroup (Fin 3 → Bool) ℂ :=
  (if a 0 then (placed2 cz (by decide : (1 : Fin 3) ≠ 2)).matrix else 1) *
    (if a 1 then (placed2 cz (by decide : (0 : Fin 3) ≠ 2)).matrix else 1) *
    (if a 2 then (placed2 cz (by decide : (0 : Fin 3) ≠ 1)).matrix else 1) *
    (if a 1 && a 2 then (placed1 Gate.pauliZ (0 : Fin 3)).matrix else 1) *
    (if a 0 && a 2 then (placed1 Gate.pauliZ (1 : Fin 3)).matrix else 1) *
    (if a 0 && a 1 then (placed1 Gate.pauliZ (2 : Fin 3)).matrix else 1)

private theorem ccz_coe_eq_diagonal :
    (ccz : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) =
      Matrix.diagonal fun x => (signVal (x 0 && x 1 && x 2) : ℂ) := by
  ext y x
  rw [ccz_apply, Matrix.diagonal_apply]
  by_cases h : y = x
  · subst h; cases y 0 <;> cases y 1 <;> cases y 2 <;> simp [signVal]
  · simp [h]

private theorem placedCZ_ite_eq_diagonal {u v : Fin 3} (huv : u ≠ v) (c : Bool) :
    ((if c then (placed2 cz huv).matrix else 1 : unitaryGroup (Fin 3 → Bool) ℂ) :
        Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) =
      Matrix.diagonal fun x => (signVal (c && x u && x v) : ℂ) := by
  ext y x
  rw [Matrix.diagonal_apply]
  cases c
  · simp [Matrix.one_apply, signVal]
  · simp only [↓reduceIte, placedCZ_matrix_apply]
    by_cases h : y = x
    · subst h; cases y u <;> cases y v <;> simp [signVal]
    · simp [h]

private theorem placedPauliZ_ite_eq_diagonal (i : Fin 3) (c : Bool) :
    ((if c then (placed1 Gate.pauliZ i).matrix else 1 : unitaryGroup (Fin 3 → Bool) ℂ) :
        Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) =
      Matrix.diagonal fun x => (signVal (c && x i) : ℂ) := by
  ext y x
  rw [Matrix.diagonal_apply]
  cases c
  · simp [Matrix.one_apply, signVal]
  · simp only [↓reduceIte, placedPauliZ_matrix_apply]
    by_cases h : y = x
    · subst h; cases y i <;> simp [signVal]
    · simp [h]

private theorem ccz_xor_phase_identity (a₀ a₁ a₂ y₀ y₁ y₂ : Bool) :
    xor (y₀ && y₁ && y₂) (xor y₀ a₀ && xor y₁ a₁ && xor y₂ a₂) =
      xor (a₀ && a₁ && a₂)
        (xor (a₀ && y₁ && y₂)
          (xor (a₁ && y₀ && y₂)
            (xor (a₂ && y₀ && y₁)
              (xor (a₁ && a₂ && y₀)
                (xor (a₀ && a₂ && y₁) (a₀ && a₁ && y₂)))))) := by
  revert a₀ a₁ a₂ y₀ y₁ y₂
  decide

/-- **Full-OTP `CCZ` Clifford conjugation rule (`main.tex:82, 185, 414, 420`)**:
for any 3-qubit Pauli string `X^a Z^b`, conjugating by `CCZ` yields the Clifford byproduct
`(-1)^{a₀ a₁ a₂} · cczCliffordCorrection a · X^a Z^b`, reducing to exact commutation when
`a = 0` (`ccz_comm_pauliZPow`) and to `CZ₁₂ · X₀` when `a = ![true, false, false], b = 0`
(`ccz_conj_pauliX_zero_eq`). -/
theorem ccz_conj_pauliString (a b : Fin 3 → Bool) :
    (ccz : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) * pauliString a b *
        (ccz : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) =
      (signVal (a 0 && a 1 && a 2) : ℂ) •
        ((cczCliffordCorrection a : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) *
          pauliString a b) := by
  have hcorr :
      (cczCliffordCorrection a : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) =
        Matrix.diagonal fun y =>
          (signVal (a 0 && y 1 && y 2) : ℂ) *
            (signVal (a 1 && y 0 && y 2) : ℂ) *
            (signVal (a 2 && y 0 && y 1) : ℂ) *
            (signVal (a 1 && a 2 && y 0) : ℂ) *
            (signVal (a 0 && a 2 && y 1) : ℂ) *
            (signVal (a 0 && a 1 && y 2) : ℂ) := by
    simp only [cczCliffordCorrection, Submonoid.coe_mul, placedCZ_ite_eq_diagonal,
      placedPauliZ_ite_eq_diagonal, Matrix.diagonal_mul_diagonal]
  ext y x
  rw [ccz_coe_eq_diagonal, hcorr, Matrix.smul_apply, smul_eq_mul]
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, pauliString_apply]
  by_cases hx : x = y + a
  · subst hx
    simp only [↓reduceIte]
    have hid := congrArg (fun t => (signVal t : ℂ))
      (ccz_xor_phase_identity (a 0) (a 1) (a 2) (y 0) (y 1) (y 2))
    simp only [signVal_xor, Complex.ofReal_mul] at hid
    have hL : (signVal (y 0 && y 1 && y 2) : ℂ) * (signVal (b ⬝ᵥ (y + a)) : ℂ) *
          (signVal ((y + a) 0 && (y + a) 1 && (y + a) 2) : ℂ) =
        ((signVal (y 0 && y 1 && y 2) : ℂ) *
          (signVal (xor (y 0) (a 0) && xor (y 1) (a 1) && xor (y 2) (a 2)) : ℂ)) *
          (signVal (b ⬝ᵥ (y + a)) : ℂ) := by
      change _ = ((signVal (y 0 && y 1 && y 2) : ℂ) *
          (signVal ((y + a) 0 && (y + a) 1 && (y + a) 2) : ℂ)) *
          (signVal (b ⬝ᵥ (y + a)) : ℂ)
      ring
    change (signVal (y 0 && y 1 && y 2) : ℂ) * (signVal (b ⬝ᵥ (y + a)) : ℂ) *
        (signVal ((y + a) 0 && (y + a) 1 && (y + a) 2) : ℂ) = _
    rw [hL, hid]
    ring
  · simp [hx]

/-! ### Encrypted computational-basis measurement (`main.tex:206, 239, 245, 289, 331`) -/

/-- Amplitude of `X^a Z^b |ψ⟩` at basis string `m`: `(-1)^{b · (m + a)} ψ_{m + a}`. -/
theorem pauliStringUnitary_eval_apply {n : ℕ} (k : OTPKey n) (ψ : Qubits n) (m : Fin n → Bool) :
    (unitaryEquiv (pauliStringUnitary k) ψ).ofLp m =
      (signVal (k.2 ⬝ᵥ (m + k.1)) : ℂ) * ψ.ofLp (m + k.1) := by
  rw [unitaryEquiv_apply, coe_pauliStringUnitary, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (m + k.1) (fun z _ hz => by
      rw [pauliString_apply, ite_eq_right_of_eq_false _ _ (eq_false hz), zero_mul]) (by simp)]
  rw [pauliString_apply, ite_eq_left_of_eq_true _ _ (eq_true rfl)]

/-- **Server measurement probability on OTP-encrypted state**: measuring `X^a Z^b |ψ⟩` gives
outcome `m` with the exact same probability that measuring `|ψ⟩` gives `m + a`. -/
theorem encrypted_measure_apply {n : ℕ} (k : OTPKey n) (ψ : Qubits n) (hψ : ‖ψ‖ = 1)
    (m : Fin n → Bool) :
    Cslib.Quantum.measure (unitaryEquiv (pauliStringUnitary k) ψ)
        (by rw [(unitaryEquiv _).norm_map, hψ]) m =
      Cslib.Quantum.measure ψ hψ (m + k.1) := by
  rw [Cslib.Quantum.measure_apply, Cslib.Quantum.measure_apply, pauliStringUnitary_eval_apply,
    norm_mul]
  have hnorm : ‖(signVal (k.2 ⬝ᵥ (m + k.1)) : ℂ)‖ = 1 := by
    cases k.2 ⬝ᵥ (m + k.1) <;> simp [signVal]
  rw [hnorm, one_mul]

/-- **Client XOR-decryption of server measurement (`main.tex:239, 245, 289, 331`)**: pushing forward
the server's computational-basis measurement outcome `m` by `m ↦ m + a` recovers the exact
measurement distribution `measure ψ hψ`. -/
theorem encrypted_measure_decrypt {n : ℕ} (k : OTPKey n) (ψ : Qubits n) (hψ : ‖ψ‖ = 1) :
    (Cslib.Quantum.measure (unitaryEquiv (pauliStringUnitary k) ψ)
        (by rw [(unitaryEquiv _).norm_map, hψ])).map (fun m => m + k.1) =
      Cslib.Quantum.measure ψ hψ := by
  ext y
  rw [PMF.map_apply,
    tsum_eq_single (y + k.1) (fun m hm => by
      have hne : y ≠ m + k.1 := fun h => hm ((bitstring_eq_add_iff y m k.1).mp h)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne)])]
  have hy : y = (y + k.1) + k.1 := (bitstring_add_cancel_right y k.1).symm
  rw [ite_eq_left_of_eq_true _ _ (eq_true hy), encrypted_measure_apply, ← hy]

/-- **Information-theoretic measurement privacy (`main.tex:206, 245, 331`)**: averaging the server's
measurement outcome probability at any `m` over all `2^n` bit-flip keys `a : Fin n → Bool` gives
the uniform probability `2^{-n}`, independent of `ψ`. -/
theorem encrypted_measure_avg_eq_uniform {n : ℕ} (b : Fin n → Bool) (ψ : Qubits n) (hψ : ‖ψ‖ = 1)
    (m : Fin n → Bool) :
    ((2 ^ n : ℝ)⁻¹) *
        ∑ a : Fin n → Bool,
          ‖(unitaryEquiv (pauliStringUnitary (a, b)) ψ).ofLp m‖ ^ 2 =
      (2 ^ n : ℝ)⁻¹ := by
  have hterm : ∀ a : Fin n → Bool,
      ‖(unitaryEquiv (pauliStringUnitary (a, b)) ψ).ofLp m‖ ^ 2 = ‖ψ.ofLp (m + a)‖ ^ 2 := by
    intro a
    rw [pauliStringUnitary_eval_apply, norm_mul]
    have hnorm : ‖(signVal (b ⬝ᵥ (m + a)) : ℂ)‖ = 1 := by
      cases b ⬝ᵥ (m + a) <;> simp [signVal]
    rw [hnorm, one_mul]
  simp_rw [hterm]
  let eqv : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun a => m + a
      invFun := fun z => m + z
      left_inv := bitstring_add_cancel_left m
      right_inv := bitstring_add_cancel_left m }
  have hsum : ∑ a : Fin n → Bool, ‖ψ.ofLp (m + a)‖ ^ 2 =
      ∑ z : Fin n → Bool, ‖ψ.ofLp z‖ ^ 2 :=
    Fintype.sum_equiv eqv (fun a => ‖ψ.ofLp (m + a)‖ ^ 2) (fun z => ‖ψ.ofLp z‖ ^ 2)
      (fun _ => rfl)
  rw [hsum, ← EuclideanSpace.norm_sq_eq ψ, hψ, one_pow, mul_one]

/-! ### Zero-disturbance measurement on auxiliary `|0⟩`/`|1⟩` control qubits (`main.tex:258`) -/

/-- Computational-basis (`Z`-basis) projective measurement channel `ρ ↦ ∑_x |x⟩⟨x| ρ |x⟩⟨x|`,
equivalently projecting onto the diagonal. -/
def zBasisMeasureChannel {n : ℕ} (ρ : OneTimePad.Op (Fin n)) : OneTimePad.Op (Fin n) :=
  Matrix.diagonal (Matrix.diag ρ)

/-- Entry formula for `zBasisMeasureChannel ρ`. -/
theorem zBasisMeasureChannel_apply {n : ℕ} (ρ : OneTimePad.Op (Fin n)) (y x : Fin n → Bool) :
    zBasisMeasureChannel ρ y x = if y = x then ρ y x else 0 := by
  rw [zBasisMeasureChannel, Matrix.diagonal_apply]
  by_cases h : y = x
  · subst h; simp
  · simp [h]

/-- Single-qubit computational basis states `|0⟩, |1⟩` are eigenstates of `pauliZ`
(`main.tex:258`). -/
theorem pauliZ_mulVec_ket (c : Bool) :
    Cslib.Quantum.pauliZ *ᵥ (ket c).ofLp = (signVal c : ℂ) • (ket c).ofLp := by
  ext b
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, ket_apply,
    Finset.sum_eq_single c (fun x _ hx => by
      rw [ket_apply, ite_eq_right_of_eq_false _ _ (eq_false hx), mul_zero]) (by simp),
    ket_apply, ite_eq_left_of_eq_true _ _ (eq_true rfl), mul_one, Cslib.Quantum.pauliZ_apply]
  cases b <;> cases c <;> simp [signVal]

/-- Pauli encryption maps any computational basis state `|c⟩` to a computational basis state
`±|c + a⟩`. -/
theorem pauliStringUnitary_ket {n : ℕ} (k : OTPKey n) (c : Fin n → Bool) :
    unitaryEquiv (pauliStringUnitary k) (ket c) =
      (signVal (k.2 ⬝ᵥ c) : ℂ) • ket (c + k.1) := by
  ext m
  rw [pauliStringUnitary_eval_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply,
    ket_apply]
  have hiff : (m + k.1 = c) ↔ (m = c + k.1) := by
    rw [eq_comm, bitstring_eq_add_iff c m k.1, eq_comm]
  split_ifs with h1 h2 h3
  · rw [h1, mul_one]
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h3) h1
  · simp

/-- **Zero-disturbance vulnerability of auxiliary `|0⟩`/`|1⟩` trap controls (`main.tex:258`)**:
measuring an OTP-encrypted computational basis state `X^a Z^b |c⟩⟨c| (X^a Z^b)ᴴ` in the
computational (`Z`) basis leaves the density matrix **strictly unchanged**. -/
theorem zBasisMeasureChannel_encrypt_ket {n : ℕ} (k : OTPKey n) (c : Fin n → Bool) :
    zBasisMeasureChannel (OneTimePad.encrypt k (pureState (ket c))) =
      OneTimePad.encrypt k (pureState (ket c)) := by
  ext y x
  rw [zBasisMeasureChannel_apply, OneTimePad.encrypt_def, pauliString_mul_mul_conjTranspose_apply,
    pureState_apply, ket_apply, ket_apply]
  by_cases hyx : y = x
  · simp [hyx]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hyx)]
    by_cases h1 : y + k.1 = c
    · have h2 : x + k.1 ≠ c := fun h2 => by
        apply hyx
        have h3 : y + k.1 = x + k.1 := h1.trans h2.symm
        calc
          y = y + k.1 + k.1 := (bitstring_add_cancel_right y k.1).symm
          _ = x + k.1 + k.1 := by rw [h3]
          _ = x := bitstring_add_cancel_right x k.1
      simp [h1, h2]
    · simp [h1]

end Papers.arxiv_2405_11608
