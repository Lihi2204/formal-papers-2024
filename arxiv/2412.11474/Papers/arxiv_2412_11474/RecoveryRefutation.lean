module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Shuriya, S. Vimal Kumar, K.
   Bagyalakshmi, "Noise-Resilient Homomorphic Encryption: A Framework for Secure Data Processing
   in Health care Domain", arXiv:2412.11474, https://arxiv.org/abs/2412.11474. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_11474/README.md.
-/

public import CslibFrontier.Crypto.Computational.Homomorphic.FixedKey.Correctness
public import Papers.arxiv_2412_11474.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Refutation of HIM Data Recovery and Sound Positive Regimes

This module formally analyzes Theorem 1 (*Recovery of Original Data from Homomorphic Encryption*,
`main.tex`, lines 348–399, `arXiv:2412.11474`) together with
Equations (2)–(5) (`main.tex:159-178`).

## Main results

* `Papers.arxiv_2412_11474.bootstrapScalar_eq_of_mod_two_eq` and
  `Papers.arxiv_2412_11474.bootstrapMatrix_eq_of_mod_two_eq`: Equation (4) bootstrapping
  depends on an encrypted plaintext matrix only through the entrywise parity modulo 2, regardless
  of the key `r`, noise table `nc`, and rational weights `v`.
* `Papers.arxiv_2412_11474.refute_theorem_recovery_exact` and
  `Papers.arxiv_2412_11474.refute_theorem_recovery_approx`: formal disproofs of Theorem 1
  (`main.tex:348-399`) under all standing HIM hypotheses (`HIMKey.Valid`), showing that no
  recovery map can recover plaintext matrices on `[1, 100]` exactly or on `ℤ` within any
  approximation tolerance `ε ≥ 0` after Equation (4) bootstrapping.
* `Papers.arxiv_2412_11474.refute_decrypt_eq5_non_bit` and
  `Papers.arxiv_2412_11474.refute_decrypt_step5_non_bit`: literal Equation (5) and Step 5
  `mod 2` decryption (`main.tex:176, 273`) cannot recover any plaintext `d ∉ {0, 1}`.
* `Papers.arxiv_2412_11474.refute_evalAddMod_odd_modulus_parity` and
  `Papers.arxiv_2412_11474.refute_evalAddMod_worked_parity`: Equation (3) modular evaluation
  `(CT₁ + CT₂) mod a₀` (`main.tex:165`) fails to preserve plaintext parity modulo 2 for every
  odd modulus `a₀` (including `a₀ = 19` in Step 2).
* `Papers.arxiv_2412_11474.bit_decryptStep5_correct`,
  `Papers.arxiv_2412_11474.bit_unreduced_add_hom_mod_two`,
  `Papers.arxiv_2412_11474.bit_unreduced_mul_hom_mod_two`, and
  `Papers.arxiv_2412_11474.repaired_unreduced_matrix_recovery`: sound positive recovery results
  in the bit-plaintext (`{0, 1}`) and unreduced shift-tracked affine sub-regimes.
* `Papers.arxiv_2412_11474.cslib_fixedKey_bootstrapped_recovery`: genuine FHE recovery after
  bootstrapping via `Cslib.Crypto.Homomorphic.FixedKey.correct`.
-/

public section

namespace Papers.arxiv_2412_11474

open Cslib Cslib.Crypto.Homomorphic

/-! ### Part 1: Information Loss in Equation (4) Bootstrapping and Refutation of Theorem 1 -/

/-- Equation (4) bootstrapping on an Equation (2) ciphertext depends on the plaintext `d` solely
through `d % 2`, independent of the private keys `r₁, r₂`, noise tables `nc₁, nc₂`, and rational
weights `v`. -/
theorem bootstrapScalar_eq_of_mod_two_eq {β₁ β₂ S : ℕ} (r₁ r₂ : ℕ)
    (nc₁ : HIMNoiseTable β₁) (nc₂ : HIMNoiseTable β₂) (v : Fin (S + 1) → ℚ)
    {d₁ d₂ : ℤ} (hmod : d₁ % 2 = d₂ % 2) :
    bootstrapScalar v (encryptScalar r₁ nc₁ d₁) =
      bootstrapScalar v (encryptScalar r₂ nc₂ d₂) := by
  rw [bootstrapScalar_eq, bootstrapScalar_eq]
  apply ratModTwo_eq_of_int_mod_two_eq
  rw [encryptScalar_mod_two, encryptScalar_mod_two, hmod]

/-- Entrywise Equation (4) bootstrapping maps any two integer matrices agreeing entrywise modulo 2
to the exact same bootstrapped ciphertext matrix. -/
theorem bootstrapMatrix_eq_of_mod_two_eq {m n β S : ℕ} (r : ℕ) (nc : HIMNoiseTable β)
    (v : Fin (S + 1) → ℚ) {M₁ M₂ : Matrix (Fin m) (Fin n) ℤ}
    (hmod : ∀ i j, M₁ i j % 2 = M₂ i j % 2) :
    bootstrapMatrix v (encryptMatrix r nc M₁) =
      bootstrapMatrix v (encryptMatrix r nc M₂) := by
  ext i j
  simp only [bootstrapMatrix_apply, encryptMatrix_apply]
  exact bootstrapScalar_eq_of_mod_two_eq r r nc nc v (hmod i j)

/-- A distinct `2 × 2` plaintext matrix `[[15, 20], [5, 10]]` in the paper's dataset range
`[1, 100]` (`main.tex:432`) that has the exact same entrywise parity modulo 2 as `workedPlaintext`
(`[[5, 10], [15, 20]]`). -/
def swappedWorkedPlaintext : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 15
    | 0, 1 => 20
    | 1, 0 => 5
    | _, _ => 10

/-- `workedPlaintext` and `swappedWorkedPlaintext` are distinct matrices with all entries in
`[1, 100]`, yet their Equation (4) bootstrapped encryptions coincide for every key `r`, every
noise table `nc`, and every rational weight family `v`. -/
theorem worked_bootstrap_collision {β S : ℕ} (r : ℕ) (nc : HIMNoiseTable β)
    (v : Fin (S + 1) → ℚ) :
    workedPlaintext ≠ swappedWorkedPlaintext ∧
      (∀ i j, 1 ≤ workedPlaintext i j ∧ workedPlaintext i j ≤ 100) ∧
      (∀ i j, 1 ≤ swappedWorkedPlaintext i j ∧ swappedWorkedPlaintext i j ≤ 100) ∧
      bootstrapMatrix v (encryptMatrix r nc workedPlaintext) =
        bootstrapMatrix v (encryptMatrix r nc swappedWorkedPlaintext) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [swappedWorkedPlaintext] at h00
  · intro i j
    fin_cases i <;> fin_cases j <;> simp
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [swappedWorkedPlaintext]
  · apply bootstrapMatrix_eq_of_mod_two_eq
    intro i j
    fin_cases i <;> fin_cases j <;> simp [swappedWorkedPlaintext]

/-- **Refutation of Theorem 1 (Exact Recovery, `main.tex:348-399`)**:
For every HIM key `k` (in particular every key satisfying `k.Valid`), every noise table `nc`,
every rational bootstrapping weight family `v`, and every subsequent additive ciphertext matrix
`CT'`, there exists NO recovery function `recover` (even depending arbitrarily on the private key,
public key, noise table, bootstrapping weights, and `CT'`) that recovers every `2 × 2` plaintext
matrix `M` with entries in `[1, 100]` (`main.tex:432`) from
`bootstrapMatrix v (encryptMatrix k.r nc M) + CT'`. -/
theorem refute_theorem_recovery_exact {S : ℕ} (k : HIMKey)
    (nc : HIMNoiseTable k.beta) (v : Fin (S + 1) → ℚ)
    (CT' : Matrix (Fin 2) (Fin 2) ℚ) :
    ¬ ∃ recover : Matrix (Fin 2) (Fin 2) ℚ → Matrix (Fin 2) (Fin 2) ℤ,
      ∀ M : Matrix (Fin 2) (Fin 2) ℤ,
        (∀ i j, 1 ≤ M i j ∧ M i j ≤ 100) →
        recover (bootstrapMatrix v (encryptMatrix k.r nc M) + CT') = M := by
  rintro ⟨recover, hrec⟩
  obtain ⟨hne, h1, h2, hboot⟩ := worked_bootstrap_collision k.r nc v
  have hr1 := hrec workedPlaintext h1
  have hr2 := hrec swappedWorkedPlaintext h2
  rw [hboot] at hr1
  exact hne (hr1.symm.trans hr2)

/-- **Refutation of Theorem 1 (Approximate Recovery `d_adjusted ≈ M`, `main.tex:348-399`)**:
For every HIM key `k` (in particular every key satisfying `k.Valid`), every noise table `nc`,
every rational bootstrapping weight family `v`, every additive ciphertext `CT'`, and every
approximation tolerance `ε : ℚ`, there exists NO recovery function `recover` that approximates
every `2 × 2` integer plaintext matrix `M` entrywise within `ε` from
`bootstrapMatrix v (encryptMatrix k.r nc M) + CT'`. -/
theorem refute_theorem_recovery_approx {S : ℕ} (k : HIMKey)
    (nc : HIMNoiseTable k.beta) (v : Fin (S + 1) → ℚ)
    (CT' : Matrix (Fin 2) (Fin 2) ℚ) (ε : ℚ) :
    ¬ ∃ recover : Matrix (Fin 2) (Fin 2) ℚ → Matrix (Fin 2) (Fin 2) ℚ,
      ∀ M : Matrix (Fin 2) (Fin 2) ℤ, ∀ i j,
        |recover (bootstrapMatrix v (encryptMatrix k.r nc M) + CT') i j - (M i j : ℚ)| ≤ ε := by
  rintro ⟨recover, hrec⟩
  by_cases hε : 0 ≤ ε
  · let shift : ℤ := ⌈ε⌉ + 1
    let M₂ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ workedPlaintext i j + 2 * shift
    have hboot :
        bootstrapMatrix v (encryptMatrix k.r nc workedPlaintext) =
          bootstrapMatrix v (encryptMatrix k.r nc M₂) := by
      apply bootstrapMatrix_eq_of_mod_two_eq
      intro i j
      simp only [M₂, Matrix.of_apply]
      omega
    have hb1 := hrec workedPlaintext 0 0
    have hb2 := hrec M₂ 0 0
    rw [hboot] at hb1
    have hdiff :
        |((M₂ 0 0 : ℤ) : ℚ) - ((workedPlaintext 0 0 : ℤ) : ℚ)| ≤ 2 * ε := by
      let y : ℚ := recover (bootstrapMatrix v (encryptMatrix k.r nc M₂) + CT') 0 0
      have htri :
          |((M₂ 0 0 : ℤ) : ℚ) - ((workedPlaintext 0 0 : ℤ) : ℚ)| ≤
            |((M₂ 0 0 : ℤ) : ℚ) - y| + |y - ((workedPlaintext 0 0 : ℤ) : ℚ)| := by
        have heq :
            ((M₂ 0 0 : ℤ) : ℚ) - ((workedPlaintext 0 0 : ℤ) : ℚ) =
              (((M₂ 0 0 : ℤ) : ℚ) - y) + (y - ((workedPlaintext 0 0 : ℤ) : ℚ)) := by ring
        rw [heq]
        exact abs_add_le _ _
      have hsym : |((M₂ 0 0 : ℤ) : ℚ) - y| = |y - ((M₂ 0 0 : ℤ) : ℚ)| := abs_sub_comm _ _
      linarith
    have hshift : (ε : ℚ) ≤ (⌈ε⌉ : ℚ) := Int.le_ceil ε
    have hM2 : ((M₂ 0 0 : ℤ) : ℚ) - ((workedPlaintext 0 0 : ℤ) : ℚ) = 2 * (shift : ℚ) := by
      simp only [M₂, Matrix.of_apply, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
      ring
    have hshift_eq : (shift : ℚ) = (⌈ε⌉ : ℚ) + 1 := by
      simp only [shift, Int.cast_add, Int.cast_one]
    have hpos : (0 : ℚ) < 2 * (shift : ℚ) := by linarith
    rw [hM2, abs_of_pos hpos] at hdiff
    linarith
  · have hb := hrec workedPlaintext 0 0
    have habs := abs_nonneg
      (recover (bootstrapMatrix v (encryptMatrix k.r nc workedPlaintext) + CT') 0 0 -
        ((workedPlaintext 0 0 : ℤ) : ℚ))
    linarith

/-- Joint non-vacuous counterexample witnessing all standing hypotheses `k.Valid`, nonzero noise
sum, and the impossibility of exact recovery on `[1, 100]` simultaneously. -/
theorem exists_valid_key_refuting_recovery {S : ℕ} (v : Fin (S + 1) → ℚ)
    (CT' : Matrix (Fin 2) (Fin 2) ℚ) :
    ∃ (k : HIMKey) (nc : HIMNoiseTable k.beta),
      k.Valid ∧ nc.noiseSum ≠ 0 ∧
        ¬ ∃ recover : Matrix (Fin 2) (Fin 2) ℚ → Matrix (Fin 2) (Fin 2) ℤ,
          ∀ M : Matrix (Fin 2) (Fin 2) ℤ,
            (∀ i j, 1 ≤ M i j ∧ M i j ≤ 100) →
            recover (bootstrapMatrix v (encryptMatrix k.r nc M) + CT') = M := by
  refine ⟨⟨5, 10, 2, 19, 5, 42, 3 / 2⟩, HIMNoiseTable.const 2 3, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · simp only [HIMNoiseTable.noiseSum_const]
    norm_num
  · exact refute_theorem_recovery_exact ⟨5, 10, 2, 19, 5, 42, 3 / 2⟩
      (HIMNoiseTable.const 2 3) v CT'

/-! ### Part 2: Refutation of Literal Equation (5) and Step 5 Decryption (`mod 2`) -/

/-- Literal Equation (5) decryption (`main.tex:176`) always lies in `{0, 1}`, and therefore cannot
equal any plaintext `d ∉ {0, 1}` (including every entry `5, 10, 15, 20` of Step 1's matrix). -/
theorem refute_decrypt_eq5_non_bit {d : ℤ} (hd0 : d ≠ 0) (hd1 : d ≠ 1) (ct roundSum : ℤ) :
    decryptEq5 ct roundSum ≠ d := by
  intro h
  rcases decryptEq5_mem_zero_one ct roundSum with h0 | h1
  · exact hd0 (h.symm.trans h0)
  · exact hd1 (h.symm.trans h1)

/-- Literal Step 5 decryption (`main.tex:273`) always lies in `{0, 1}`, and therefore cannot
equal any plaintext `d ∉ {0, 1}`. -/
theorem refute_decrypt_step5_non_bit {d : ℤ} (hd0 : d ≠ 0) (hd1 : d ≠ 1) (r : ℕ) (ct : ℤ) :
    decryptStep5 r ct ≠ d := by
  intro h
  rcases decryptStep5_mem_zero_one r ct with h0 | h1
  · exact hd0 (h.symm.trans h0)
  · exact hd1 (h.symm.trans h1)

/-! ### Part 3: Refutation of Equation (3) Modular Evaluation (`mod a₀`) -/

/-- Concrete worked counterexample for Equation (3) (`main.tex:165`) using Step 2's `a₀ = 19`,
`r = 19`, zero noise, and Step 1's plaintexts `d₁ = 5`, `d₂ = 15`:
`((43 + 53) mod 19) mod 2 = 1 ≠ 0 = (5 + 15) mod 2`. -/
theorem refute_evalAddMod_worked_parity :
    evalAddMod workedKey.a₀
        (encryptScalar workedKey.r (HIMNoiseTable.zero 2) 5)
        (encryptScalar workedKey.r (HIMNoiseTable.zero 2) 15) % 2 ≠
      (5 + 15 : ℤ) % 2 := by
  simp [evalAddMod_eq, encryptScalar_zero_noise]

/-- General refutation of Equation (3) (`main.tex:165`): for EVERY odd modulus `a₀` (in particular
for every odd prime `r` with `q₀` odd, such as Step 2's `a₀ = 19`), every private key `r`, and
every noise table `nc`, there exist plaintexts `d₁, d₂` whose Equation (3) modular ciphertext sum
violates parity homomorphism modulo 2. -/
theorem refute_evalAddMod_odd_modulus_parity {β : ℕ} {a₀ : ℕ} (hodd : Odd a₀)
    (r : ℕ) (nc : HIMNoiseTable β) :
    ∃ d₁ d₂ : ℤ,
      evalAddMod a₀ (encryptScalar r nc d₁) (encryptScalar r nc d₂) % 2 ≠ (d₁ + d₂) % 2 := by
  obtain ⟨t, ht⟩ := hodd
  let c₀ : ℤ := encryptScalar r nc 0
  refine ⟨0, (a₀ : ℤ) - 2 * c₀, ?_⟩
  have hsum : encryptScalar r nc 0 + encryptScalar r nc ((a₀ : ℤ) - 2 * c₀) = (a₀ : ℤ) := by
    simp only [c₀, encryptScalar_eq]
    ring
  rw [evalAddMod_eq, hsum, Int.emod_self]
  have ha0_cast : (a₀ : ℤ) = 2 * (t : ℤ) + 1 := by
    rw [ht]
    push_cast
    ring
  rw [ha0_cast]
  omega

/-- For any positive modulus `a₀`, Equation (3) modular addition is non-injective in its first
plaintext argument (collapsing `d` and `d + a₀`). -/
theorem refute_evalAddMod_not_injective {β : ℕ} {a₀ : ℕ} (ha₀ : 0 < a₀)
    (r : ℕ) (nc : HIMNoiseTable β) (ct₂ : ℤ) :
    ¬ Function.Injective fun d : ℤ ↦ evalAddMod a₀ (encryptScalar r nc d) ct₂ := by
  intro hinj
  have heq :
      evalAddMod a₀ (encryptScalar r nc 0) ct₂ =
        evalAddMod a₀ (encryptScalar r nc (a₀ : ℤ)) ct₂ := by
    simp only [evalAddMod_eq, encryptScalar_eq]
    have hshift :
        (a₀ : ℤ) + 2 * (r : ℤ) + 2 * nc.noiseSum + ct₂ =
          (0 + 2 * (r : ℤ) + 2 * nc.noiseSum + ct₂) + (a₀ : ℤ) := by ring
    rw [hshift, Int.add_emod_right]
  have h0 := hinj heq
  omega

/-! ### Part 4: Sound Positive Regimes -/

/-- On bit plaintexts `d ∈ {0, 1}`, Step 5 decryption `(CT - 2 * r) mod 2` recovers `d` for
every key `r` and noise table `nc` (though without hiding `d`; see `SecurityRefutation.lean`). -/
theorem bit_decryptStep5_correct {β : ℕ} (r : ℕ) (nc : HIMNoiseTable β) {d : ℤ}
    (hbit : d = 0 ∨ d = 1) :
    decryptStep5 r (encryptScalar r nc d) = d := by
  rw [decryptStep5_eq, encryptScalar_eq]
  have h : d + 2 * (r : ℤ) + 2 * nc.noiseSum - 2 * (r : ℤ) = d + 2 * nc.noiseSum := by ring
  rw [h, Int.add_mul_emod_self_left]
  rcases hbit with rfl | rfl <;> norm_num

/-- Unreduced integer addition of Equation (2) ciphertexts is homomorphic modulo 2. -/
theorem bit_unreduced_add_hom_mod_two {β₁ β₂ : ℕ} (r : ℕ)
    (nc₁ : HIMNoiseTable β₁) (nc₂ : HIMNoiseTable β₂) (d₁ d₂ : ℤ) :
    (encryptScalar r nc₁ d₁ + encryptScalar r nc₂ d₂) % 2 = (d₁ + d₂) % 2 := by
  rw [Int.add_emod, encryptScalar_mod_two, encryptScalar_mod_two, ← Int.add_emod]

/-- Unreduced integer multiplication of Equation (2) ciphertexts is homomorphic modulo 2. -/
theorem bit_unreduced_mul_hom_mod_two {β₁ β₂ : ℕ} (r : ℕ)
    (nc₁ : HIMNoiseTable β₁) (nc₂ : HIMNoiseTable β₂) (d₁ d₂ : ℤ) :
    (encryptScalar r nc₁ d₁ * encryptScalar r nc₂ d₂) % 2 = (d₁ * d₂) % 2 := by
  rw [Int.mul_emod, encryptScalar_mod_two, encryptScalar_mod_two, ← Int.mul_emod]

/-- On bit plaintexts `d ∈ {0, 1}`, Equation (4) bootstrapping recovers `d` when the total
adjustment `∑ v_t` is an even integer `2 * k` (contrasting the fractional sum `0.6` in
Bootstrapping Step 2, `main.tex:307`). -/
theorem bit_bootstrap_even_shift_correct {β S : ℕ} (r : ℕ) (nc : HIMNoiseTable β)
    (v : Fin (S + 1) → ℚ) {k : ℤ} (hsum : ∑ t : Fin (S + 1), v t = 2 * (k : ℚ))
    {d : ℤ} (hbit : d = 0 ∨ d = 1) :
    bootstrapScalar v (encryptScalar r nc d) = (d : ℚ) := by
  rw [bootstrapScalar_eq, hsum, ratModTwo_sub_two_mul_int, ratModTwo_int, encryptScalar_mod_two]
  rcases hbit with rfl | rfl <;> norm_num

/-- **Repaired Unreduced Affine Recovery (Theorem 1 Proof Skeleton without Lossy Reductions)**:
When lossy Equation (3) `mod a₀` and Equation (4)/(5) `mod 2` reductions are omitted, applying any
tracked sequence of affine operations to an Equation (2) encrypted matrix, reversing the tracked
operations, and subtracting the encryption shift `2 * r + 2 * noiseSum` recovers the plaintext
matrix `M` identically. -/
theorem repaired_unreduced_matrix_recovery {m n β : ℕ} (r : ℕ) (nc : HIMNoiseTable β)
    (ops : List (TrackedAffineOp m n)) (M : Matrix (Fin m) (Fin n) ℤ) :
    recoverUnreducedTracked r nc ops
        (applyTrackedOps ops ((encryptMatrix r nc M).map (Int.cast : ℤ → ℚ))) =
      M.map (Int.cast : ℤ → ℚ) := by
  rw [recoverUnreducedTracked_eq, reverseTrackedOps_applyTrackedOps]
  ext i j
  simp only [Matrix.map_apply, encryptMatrix_apply, encryptScalar_eq]
  push_cast
  ring

/-! ### Part 5: Genuine FHE Bootstrapped Recovery via `CslibFrontier` -/

/-- Upstream `CslibFrontier` counterpart of Theorem 1: for any genuinely correct, fixed-width,
bootstrappable bit-homomorphic encryption scheme `E` with decryption circuits `D`, Gentry's
fixed-key bootstrapped scheme `FixedKey.scheme D` permits EVERY finite Boolean circuit `C` and
decrypts evaluated ciphertexts to the exact circuit output on the encrypted plaintext bits. -/
theorem cslib_fixedKey_bootstrapped_recovery {E : Scheme}
    {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (hE : E.Correct) (hwidth : E.FixedWidth secretWidth ciphertextWidth)
    (hD : Scheme.Bootstrappable D)
    (n : ℕ) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval ((FixedKey.scheme D).keyGen n)).support)
    (C : Σ m, Circuits.Circuit Circuits.Boolean.signature m 1)
    (bits : List Bool) (inputs : List (List Bool))
    (hbits : bits.length = C.1)
    (hinputs : (FixedKey.scheme D).FreshInputs n keys.1 bits inputs)
    (ct : List Bool)
    (hct : ct ∈ (ProbComp.eval ((FixedKey.scheme D).evaluate n keys.1 C inputs)).support) :
    (FixedKey.scheme D).decrypt n keys.2 ct =
      C.2.eval Circuits.Boolean.interpretation (BitString.ofList C.1 bits) 0 :=
  (FixedKey.correct D hE hwidth hD).decrypt_evaluate n keys hkeys C trivial bits inputs
    hbits hinputs ct hct

end Papers.arxiv_2412_11474
