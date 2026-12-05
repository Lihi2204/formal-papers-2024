module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saiyam Sakhuja, S. Balakrishnan,
   "Quantum-Enhanced Secure Approval Voting Protocol", arXiv:2406.19730,
   https://arxiv.org/abs/2406.19730. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_19730.Defs

import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Amplitude Encoding, Four-Candidate Circuit, Entanglement, and Measurement Limits

This module formalizes the quantum-state encoding, four-candidate example (Table 1 and Eq. (1)),
unitary reversibility, two-qubit entanglement characterization, and single-copy measurement bounds
for Saiyam Sakhuja and S. Balakrishnan, *"Quantum-Enhanced Secure Approval Voting Protocol"*
(`arXiv:2406.19730`, `main.tex:122–145, 162–208`).

## Main results

* `amplitudeEncode_support_iff`, `norm_amplitudeEncode`, `bornProb_amplitudeEncode_candidate`,
  `sum_bornProb_amplitudeEncode`, `amplitudeEncode_injective_up_to_phase`: support, unit
  normalization, Born-rule probabilities, and phase-invariant injectivity (`main.tex:123, 180`).
* `quantum_vote_roundtrip`, `tampered_state_recovery_iff`: exact unitary signature and entanglement
  inversion for arbitrary `n`-qubit unitary gates (`main.tex:124–144`).
* `aliceFourCandidateBallot`, `aliceFourCandidate_eq1`, `aliceFourCandidate_bornProbs`,
  `aliceFourCandidate_bell_signature_roundtrip`: exact formalization of Eq. (1) and Section 4
  (`main.tex:164, 180–205`) with Alice's `Z ⊗ X` signature and all four Bell circuits.
* `IsProductState2`, `isProductState2_iff_det_zero`, `bellState_not_isProductState2`,
  `aliceFourCandidate_bell_entangled`, `bellCircuit_not_always_entangling`: two-qubit separability
  criterion, genuine entanglement of all Bell states and of Alice's `'1101'` vote, together with
  the formalization-note witness showing `bellCircuit` maps the valid ballot `'1100'` to the
  separable product state `|+⟩ ⊗ |+⟩`.
* `single_shot_no_deterministic_decoder_four`, `overlapping_ballots_not_orthogonal`: formalization
  note proving that a single computational-basis shot on `2` qubits cannot deterministically decode
  all `15` valid `4`-candidate approval ballots, and that overlapping approval ballots are
  non-orthogonal.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2406_19730

open scoped BigOperators ComplexConjugate InnerProductSpace Matrix

/-! ### 1. Normalization, Born-rule, and injectivity theorems -/

/-- For a valid ballot, a candidate's basis amplitude is nonzero iff that candidate is approved
(`main.tex:180`). -/
theorem amplitudeEncode_support_iff {N n : ℕ} (h : N ≤ 2 ^ n)
    {v : ApprovalBallot N} (hv : IsValidBallot v) (c : Fin N) :
    amplitudeEncode h v (candidateBasisIndex h c) ≠ 0 ↔ v c = true := by
  rw [amplitudeEncode_apply_candidate]
  have hpos : (0 : ℝ) < Real.sqrt (approvedCandidates v).card :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (card_approvedCandidates_pos hv))
  have hne : ((1 / Real.sqrt (approvedCandidates v).card : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (div_ne_zero one_ne_zero hpos.ne')
  by_cases hc : v c = true
  · simp only [hc, ↓reduceIte, iff_true]
    exact hne
  · simp [hc]

/-- Every valid (nonempty) approval ballot encodes to a unit-norm quantum state
(`main.tex:180, 203`). -/
theorem norm_amplitudeEncode {N n : ℕ} (h : N ≤ 2 ^ n)
    {v : ApprovalBallot N} (hv : IsValidBallot v) :
    ‖amplitudeEncode h v‖ = 1 := by
  have hpos : (0 : ℝ) < (approvedCandidates v).card :=
    Nat.cast_pos.mpr (card_approvedCandidates_pos hv)
  have hsq : ‖amplitudeEncode h v‖ ^ 2 = 1 := by
    have hin := inner_amplitudeEncode h v v
    rw [Finset.inter_self, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hpos.le] at hin
    have hreal : ‖amplitudeEncode h v‖ ^ 2 =
        ((approvedCandidates v).card : ℝ) / ((approvedCandidates v).card : ℝ) :=
      Complex.ofReal_injective (by push_cast; exact hin)
    rw [hreal, div_self hpos.ne']
  nlinarith [norm_nonneg (amplitudeEncode h v)]

/-- Born-rule measurement probability of candidate `c` under `amplitudeEncode h v`. -/
theorem bornProb_amplitudeEncode_candidate {N n : ℕ} (h : N ≤ 2 ^ n)
    (v : ApprovalBallot N) (c : Fin N) :
    bornProb (amplitudeEncode h v) (candidateBasisIndex h c) =
      if v c = true then 1 / ((approvedCandidates v).card : ℝ) else 0 := by
  rw [bornProb_eq_norm_sq, amplitudeEncode_apply_candidate]
  split_ifs with hc
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_pow, one_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
  · simp

/-- Born probabilities of an amplitude-encoded valid ballot sum to `1`. -/
theorem sum_bornProb_amplitudeEncode {N n : ℕ} (h : N ≤ 2 ^ n)
    {v : ApprovalBallot N} (hv : IsValidBallot v) :
    ∑ k : Fin (2 ^ n), bornProb (amplitudeEncode h v) k = 1 := by
  rw [sum_bornProb_eq_norm_sq, norm_amplitudeEncode h hv, one_pow]

/-- Amplitude encoding is injective on valid ballots even up to an arbitrary unit global phase. -/
theorem amplitudeEncode_injective_up_to_phase {N n : ℕ} (h : N ≤ 2 ^ n)
    {v₁ v₂ : ApprovalBallot N} (hv₁ : IsValidBallot v₁) (hv₂ : IsValidBallot v₂)
    {ω : ℂ} (hω : ‖ω‖ = 1) (heq : amplitudeEncode h v₁ = ω • amplitudeEncode h v₂) :
    v₁ = v₂ := by
  have hω_ne : ω ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hω
    norm_num at hω
  funext c
  have hcoord : amplitudeEncode h v₁ (candidateBasisIndex h c) =
      ω * amplitudeEncode h v₂ (candidateBasisIndex h c) := by
    have hc := congrArg (fun ψ : QubitState n ↦ ψ (candidateBasisIndex h c)) heq
    simpa [PiLp.smul_apply, smul_eq_mul] using hc
  have hiff : v₁ c = true ↔ v₂ c = true := by
    rw [← amplitudeEncode_support_iff h hv₁ c, ← amplitudeEncode_support_iff h hv₂ c,
      hcoord, mul_ne_zero_iff]
    exact ⟨fun h2 ↦ h2.2, fun h2 ↦ ⟨hω_ne, h2⟩⟩
  cases h1 : v₁ c <;> cases h2 : v₂ c <;> simp [h1, h2] at hiff ⊢

/-! ### 2. General unitary voting-circuit reversibility and tamper detection -/

/-- Exact unitary roundtrip recovery (`main.tex:124–144`): Alice prepares
`U_sig (U_ent |ψ_v⟩)`, Charlie removes `U_sig` via `U_sigᴴ`, and Bob reverses `U_ent` via
`U_entᴴ`, recovering `|ψ_v⟩` identically. -/
theorem quantum_vote_roundtrip {N n : ℕ} (h : N ≤ 2 ^ n)
    (v : ApprovalBallot N)
    {U_ent U_sig : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hEnt : U_ent ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hSig : U_sig ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    applyGate U_entᴴ
      (applyGate U_sigᴴ
        (applyGate U_sig (applyGate U_ent (amplitudeEncode h v)))) =
      amplitudeEncode h v := by
  rw [applyGate_conjTranspose_cancel hSig, applyGate_conjTranspose_cancel hEnt]

/-- Adversarial tampering characterization (`main.tex:127, 154`): if an adversary applies a
unitary perturbation `E` in transit, Bob recovers Alice's exact ballot state `|ψ_v⟩` iff `E`
fixes the signed entangled state `U_sig (U_ent |ψ_v⟩)`. -/
theorem tampered_state_recovery_iff {N n : ℕ} (h : N ≤ 2 ^ n)
    (v : ApprovalBallot N)
    {U_ent U_sig E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hEnt : U_ent ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hSig : U_sig ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    applyGate U_entᴴ
        (applyGate U_sigᴴ
          (applyGate E (applyGate U_sig (applyGate U_ent (amplitudeEncode h v))))) =
        amplitudeEncode h v ↔
      applyGate E (applyGate U_sig (applyGate U_ent (amplitudeEncode h v))) =
        applyGate U_sig (applyGate U_ent (amplitudeEncode h v)) := by
  constructor
  · intro hrec
    have h1 := congrArg (applyGate U_ent) hrec
    have hEnt' : U_ent * U_entᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hEnt
    rw [← applyGate_mul, hEnt', applyGate_one] at h1
    have h2 := congrArg (applyGate U_sig) h1
    have hSig' : U_sig * U_sigᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hSig
    rw [← applyGate_mul, hSig', applyGate_one] at h2
    exact h2
  · intro hfix
    rw [hfix, applyGate_conjTranspose_cancel hSig, applyGate_conjTranspose_cancel hEnt]

/-! ### 3. Concrete four-candidate example (Eq. (1) and Section 4) -/

/-- Alice's four-candidate approval ballot `'1101'` from Section 5.1 (`main.tex:180`): approves
Candidates 1, 2, 4 (`0, 1, 3 : Fin 4`) and disapproves Candidate 3 (`2 : Fin 4`). -/
def aliceFourCandidateBallot : ApprovalBallot 4 :=
  ![true, true, false, true]

/-- Component values of Alice's `'1101'` ballot (`main.tex:180`). -/
theorem aliceFourCandidateBallot_values :
    aliceFourCandidateBallot 0 = true ∧ aliceFourCandidateBallot 1 = true ∧
      aliceFourCandidateBallot 2 = false ∧ aliceFourCandidateBallot 3 = true := by
  simp [aliceFourCandidateBallot]

/-- Alice's `'1101'` ballot is valid (approves 3 candidates). -/
theorem isValidBallot_aliceFourCandidate : IsValidBallot aliceFourCandidateBallot :=
  (isValidBallot_iff _).mpr ⟨0, by simp [aliceFourCandidateBallot]⟩

/-- The approved-candidate count of Alice's `'1101'` ballot is `3`. -/
@[simp]
theorem card_approvedCandidates_aliceFourCandidate :
    (approvedCandidates aliceFourCandidateBallot).card = 3 := by
  rw [card_approvedCandidates_eq_sum, Fin.sum_univ_four]
  simp [aliceFourCandidateBallot]

/-- Equation (1) (`main.tex:202–205`): Alice's `'1101'` ballot encodes to
`(1 / √3) (|00⟩ + |01⟩ + |11⟩)`. -/
theorem aliceFourCandidate_eq1 :
    amplitudeEncode four_le_two_pow_two aliceFourCandidateBallot =
      ((1 / Real.sqrt 3 : ℝ) : ℂ) •
        (basisKet 2 0 + basisKet 2 1 + basisKet 2 3) := by
  ext k
  have h0 : amplitudeEncode four_le_two_pow_two aliceFourCandidateBallot k =
      if aliceFourCandidateBallot k = true then
        ((1 / Real.sqrt 3 : ℝ) : ℂ) else 0 := by
    simpa [candidateBasisIndex_four, card_approvedCandidates_aliceFourCandidate] using
      amplitudeEncode_apply_candidate four_le_two_pow_two aliceFourCandidateBallot k
  rw [h0]
  fin_cases k <;> simp [aliceFourCandidateBallot, PiLp.smul_apply, PiLp.add_apply]

/-- Born measurement probabilities for Alice's `'1101'` vote: `1/3` on `|00⟩, |01⟩, |11⟩` and
`0` on the disapproved noise basis state `|10⟩` (`main.tex:180, 203`). -/
theorem aliceFourCandidate_bornProbs :
    bornProb (amplitudeEncode four_le_two_pow_two aliceFourCandidateBallot) 0 = 1 / 3 ∧
      bornProb (amplitudeEncode four_le_two_pow_two aliceFourCandidateBallot) 1 = 1 / 3 ∧
      bornProb (amplitudeEncode four_le_two_pow_two aliceFourCandidateBallot) 2 = 0 ∧
      bornProb (amplitudeEncode four_le_two_pow_two aliceFourCandidateBallot) 3 = 1 / 3 := by
  have h0 := bornProb_amplitudeEncode_candidate four_le_two_pow_two aliceFourCandidateBallot 0
  have h1 := bornProb_amplitudeEncode_candidate four_le_two_pow_two aliceFourCandidateBallot 1
  have h2 := bornProb_amplitudeEncode_candidate four_le_two_pow_two aliceFourCandidateBallot 2
  have h3 := bornProb_amplitudeEncode_candidate four_le_two_pow_two aliceFourCandidateBallot 3
  rw [candidateBasisIndex_four, card_approvedCandidates_aliceFourCandidate] at h0 h1 h2 h3
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [aliceFourCandidateBallot] using h0
  · simpa [aliceFourCandidateBallot] using h1
  · simpa [aliceFourCandidateBallot] using h2
  · simpa [aliceFourCandidateBallot] using h3

/-- Section 4 concrete roundtrip (`main.tex:164, 207`): for any Bell-state entangling circuit
`bellEntangleGate a b` and Alice's signature `aliceSignatureGate` (`Z ⊗ X`), Charlie removes the
signature by applying `Z ⊗ X` again and Bob reverses the Bell circuit via `(bellEntangleGate a b)ᴴ`,
recovering Alice's exact vote state from Eq. (1). -/
theorem aliceFourCandidate_bell_signature_roundtrip (a b : Fin 2) :
    applyGate (bellEntangleGate a b)ᴴ
      (applyGate aliceSignatureGate
        (applyGate aliceSignatureGate
          (applyGate (bellEntangleGate a b)
            (amplitudeEncode four_le_two_pow_two aliceFourCandidateBallot)))) =
      amplitudeEncode four_le_two_pow_two aliceFourCandidateBallot := by
  nth_rw 1 [← aliceSignatureGate_conjTranspose]
  exact quantum_vote_roundtrip four_le_two_pow_two aliceFourCandidateBallot
    (bellEntangleGate_mem_unitaryGroup a b) aliceSignatureGate_mem_unitaryGroup

/-! ### 4. Two-qubit entanglement criterion and formalization-note witnesses -/

/-- A two-qubit pure state `ψ : QubitState 2` is a separable product state if it factors as
`ψ_{ab} = α_a β_b` in computational basis order `|00⟩, |01⟩, |10⟩, |11⟩`. -/
def IsProductState2 (ψ : QubitState 2) : Prop :=
  ∃ α β : Fin 2 → ℂ,
    ψ 0 = α 0 * β 0 ∧ ψ 1 = α 0 * β 1 ∧ ψ 2 = α 1 * β 0 ∧ ψ 3 = α 1 * β 1

/-- Determinant criterion for two-qubit pure-state separability: `ψ` is a product state iff
`ψ 0 * ψ 3 = ψ 1 * ψ 2`. -/
theorem isProductState2_iff_det_zero (ψ : QubitState 2) :
    IsProductState2 ψ ↔ ψ 0 * ψ 3 = ψ 1 * ψ 2 := by
  constructor
  · rintro ⟨α, β, h0, h1, h2, h3⟩
    rw [h0, h1, h2, h3]
    ring
  · intro hdet
    by_cases h0 : ψ 0 ≠ 0
    · refine ⟨![1, ψ 2 / ψ 0], ![ψ 0, ψ 1], ?_, ?_, ?_, ?_⟩
      · simp
      · simp
      · simp [div_mul_cancel₀ _ h0]
      · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [div_mul_eq_mul_div, mul_comm (ψ 2), ← hdet, mul_div_cancel_left₀ _ h0]
    · push Not at h0
      rw [h0, zero_mul] at hdet
      rcases mul_eq_zero.mp hdet.symm with h1 | h2
      · refine ⟨![0, 1], ![ψ 2, ψ 3], ?_, ?_, ?_, ?_⟩ <;> simp [h0, h1]
      · refine ⟨![ψ 1, ψ 3], ![0, 1], ?_, ?_, ?_, ?_⟩ <;> simp [h0, h2]

/-- All four Bell states `bellCircuit |k⟩` (`k : Fin 4`) are genuinely entangled
(`¬ IsProductState2`). -/
theorem bellState_not_isProductState2 (k : Fin 4) :
    ¬ IsProductState2 (applyGate bellCircuit (basisKet 2 k)) := by
  rw [isProductState2_iff_det_zero]
  obtain ⟨h0, h1, h2, h3⟩ := applyGate_bellCircuit_entries (basisKet 2 k)
  rw [h0, h1, h2, h3]
  fin_cases k <;> simp [basisKet_apply]

/-- For Alice's concrete `'1101'` vote (`main.tex:180–205`), applying `bellCircuit` produces a
genuinely entangled state. -/
theorem aliceFourCandidate_bell_entangled :
    ¬ IsProductState2
      (applyGate bellCircuit (amplitudeEncode four_le_two_pow_two aliceFourCandidateBallot)) := by
  rw [isProductState2_iff_det_zero]
  set ψ := amplitudeEncode four_le_two_pow_two aliceFourCandidateBallot
  obtain ⟨h0, h1, h2, h3⟩ := applyGate_bellCircuit_entries ψ
  rw [h0, h1, h2, h3]
  have hp : ψ = ((1 / Real.sqrt 3 : ℝ) : ℂ) • (basisKet 2 0 + basisKet 2 1 + basisKet 2 3) :=
    aliceFourCandidate_eq1
  have hv0 : ψ 0 = ((1 / Real.sqrt 3 : ℝ) : ℂ) := by rw [hp]; simp
  have hv1 : ψ 1 = ((1 / Real.sqrt 3 : ℝ) : ℂ) := by rw [hp]; simp
  have hv2 : ψ 2 = 0 := by rw [hp]; simp
  have hv3 : ψ 3 = ((1 / Real.sqrt 3 : ℝ) : ℂ) := by rw [hp]; simp
  rw [hv0, hv1, hv2, hv3]
  have hc2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (div_ne_zero one_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne')
  have hc3 : ((1 / Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (div_ne_zero one_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne')
  intro h
  have hprod : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) *
      (((1 / Real.sqrt 3 : ℝ) : ℂ) * ((1 / Real.sqrt 3 : ℝ) : ℂ)) = 0 := by
    linear_combination h
  exact mul_ne_zero (mul_ne_zero hc2 hc2) (mul_ne_zero hc3 hc3) hprod

/-- Formalization-note witness (`main.tex:164, 207`): the standard Bell-state preparation gate
`bellCircuit = CNOT (H ⊗ I)` does NOT entangle every valid 4-candidate approval ballot. On the
valid ballot `'1100'` (approving Candidates 1 and 2), `bellCircuit` outputs the unentangled
product state `|+⟩ ⊗ |+⟩`. -/
theorem bellCircuit_not_always_entangling :
    let v : ApprovalBallot 4 := ![true, true, false, false]
    IsValidBallot v ∧
      IsProductState2 (applyGate bellCircuit (amplitudeEncode four_le_two_pow_two v)) := by
  intro v
  have hv : IsValidBallot v := (isValidBallot_iff _).mpr ⟨0, by simp [v]⟩
  refine ⟨hv, ?_⟩
  rw [isProductState2_iff_det_zero]
  obtain ⟨h0, h1, h2, h3⟩ := applyGate_bellCircuit_entries (amplitudeEncode four_le_two_pow_two v)
  rw [h0, h1, h2, h3]
  have hcard : (approvedCandidates v).card = 2 := by
    rw [card_approvedCandidates_eq_sum, Fin.sum_univ_four]
    simp [v]
  have e0 : amplitudeEncode four_le_two_pow_two v 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    simpa [candidateBasisIndex_four, v, hcard] using
      amplitudeEncode_apply_candidate four_le_two_pow_two v 0
  have e1 : amplitudeEncode four_le_two_pow_two v 1 = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    simpa [candidateBasisIndex_four, v, hcard] using
      amplitudeEncode_apply_candidate four_le_two_pow_two v 1
  have e2 : amplitudeEncode four_le_two_pow_two v 2 = 0 := by
    simpa [candidateBasisIndex_four, v, hcard] using
      amplitudeEncode_apply_candidate four_le_two_pow_two v 2
  have e3 : amplitudeEncode four_le_two_pow_two v 3 = 0 := by
    simpa [candidateBasisIndex_four, v, hcard] using
      amplitudeEncode_apply_candidate four_le_two_pow_two v 3
  rw [e0, e1, e2, e3]

/-! ### 5. Single-copy measurement and non-orthogonality obstructions -/

/-- Formalization-note witness (`main.tex:144, 164`): because there are `15` valid `4`-candidate
approval ballots and only `4` computational-basis outcomes on `2` qubits, no deterministic
single-shot computational-basis decoder `f : Fin 4 → ApprovalBallot 4` can recover every valid
approval ballot. -/
theorem single_shot_no_deterministic_decoder_four :
    ¬ ∃ f : Fin 4 → ApprovalBallot 4,
        ∀ v : ApprovalBallot 4, IsValidBallot v → ∃ k : Fin 4, f k = v := by
  classical
  rintro ⟨f, hf⟩
  have hsurj : (Finset.univ.filter fun v : ApprovalBallot 4 ↦ IsValidBallot v) ⊆
      Finset.univ.image f := by
    intro v hv
    rw [Finset.mem_filter] at hv
    obtain ⟨k, hk⟩ := hf v hv.2
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩
  have hcard_le := Finset.card_le_card hsurj
  have himg_le : (Finset.univ.image f).card ≤ 4 :=
    (Finset.card_image_le).trans (by simp)
  have hvalid_card :
      (Finset.univ.filter fun v : ApprovalBallot 4 ↦ IsValidBallot v).card = 15 := by
    have hcomp :
        (Finset.univ.filter fun v : ApprovalBallot 4 ↦ IsValidBallot v).card +
          (Finset.univ.filter fun v : ApprovalBallot 4 ↦ ¬ IsValidBallot v).card =
          (Finset.univ : Finset (ApprovalBallot 4)).card :=
      Finset.card_filter_add_card_filter_not _
    have hall : (Finset.univ : Finset (ApprovalBallot 4)).card = 16 := by simp
    have hinv :
        (Finset.univ.filter fun v : ApprovalBallot 4 ↦ ¬ IsValidBallot v) =
          {fun _ : Fin 4 ↦ false} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        isValidBallot_iff]
      constructor
      · intro h
        push Not at h
        funext c
        cases hc : v c
        · rfl
        · exact (h c hc).elim
      · rintro rfl ⟨c, hc⟩
        exact Bool.false_ne_true hc
    rw [hinv, Finset.card_singleton, hall] at hcomp
    omega
  omega

/-- Formalization-note witness (`main.tex:144, 164`): any two valid ballots sharing at least one
approved candidate encode to non-orthogonal quantum states, so no projective measurement in any
orthonormal basis can deterministically distinguish them from a single copy. -/
theorem overlapping_ballots_not_orthogonal {N n : ℕ} (h : N ≤ 2 ^ n)
    {v₁ v₂ : ApprovalBallot N} (hv₁ : IsValidBallot v₁) (hv₂ : IsValidBallot v₂)
    (hoverlap : ∃ c : Fin N, v₁ c = true ∧ v₂ c = true) :
    ⟪amplitudeEncode h v₁, amplitudeEncode h v₂⟫_ℂ ≠ 0 := by
  rw [inner_amplitudeEncode]
  obtain ⟨c, hc1, hc2⟩ := hoverlap
  have hinter_pos : (0 : ℝ) < (approvedCandidates v₁ ∩ approvedCandidates v₂).card := by
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr
      ⟨c, Finset.mem_inter.mpr ⟨mem_approvedCandidates.mpr hc1, mem_approvedCandidates.mpr hc2⟩⟩)
  have h1_pos : (0 : ℝ) < Real.sqrt (approvedCandidates v₁).card :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (card_approvedCandidates_pos hv₁))
  have h2_pos : (0 : ℝ) < Real.sqrt (approvedCandidates v₂).card :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (card_approvedCandidates_pos hv₂))
  exact_mod_cast (div_ne_zero hinter_pos.ne' (mul_ne_zero h1_pos.ne' h2_pos.ne'))

end Papers.arxiv_2406_19730
