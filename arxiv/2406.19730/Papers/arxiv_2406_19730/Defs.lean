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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.UnitaryGroup
public import PaperLib.LinearAlgebra.Matrix.Pauli
public import PaperLib.LinearAlgebra.Matrix.WalshHadamard

import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for the Quantum-Enhanced Secure Approval Voting Protocol

This module defines the mathematical objects underlying Sections 1–5 of
Saiyam Sakhuja and S. Balakrishnan, *"Quantum-Enhanced Secure Approval Voting Protocol"*
(`arXiv:2406.19730`, `main.tex:84–208`):

## Main definitions

* `Papers.arxiv_2406_19730.ApprovalBallot`, `approvedCandidates`, `IsValidBallot`,
  `approvalTally`, `IsApprovalWinner`: approval voting ballots, tallies, and winners.
* `Papers.arxiv_2406_19730.requiredQubits`, `four_le_two_pow_two`: the minimum qubit count
  `⌈log₂ N⌉` (`Nat.clog 2 N`) for `N` candidates (`main.tex:122, 164, 178`) and its `N = 4` capacity
  bound `4 ≤ 2 ^ 2`.
* `Papers.arxiv_2406_19730.QubitState`, `basisKet`, `bitBasisKet`, `candidateBasisIndex`,
  `candidateKet`, `applyGate`, `bornProb`: the `n`-qubit Hilbert space
  `EuclideanSpace ℂ (Fin (2 ^ n))`, computational basis states indexed via `Matrix.bitsEquiv`,
  unitary gate application, and Born-rule measurement probabilities.
* `Papers.arxiv_2406_19730.amplitudeEncode`: amplitude encoding of an approval ballot into
  `QubitState n` (`main.tex:123, 180–205`).
* `Papers.arxiv_2406_19730.hadamardGate`, `pauliXGate`, `pauliZGate`, `cnotGate`,
  `bellCircuit`, `bellEntangleGate`, `aliceSignatureGate`: single-qubit and two-qubit quantum
  gates built on `PaperLib.LinearAlgebra.Matrix.Pauli` and
  `PaperLib.LinearAlgebra.Matrix.WalshHadamard`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2406_19730

open scoped BigOperators ComplexConjugate InnerProductSpace Matrix

/-! ### 1. Approval voting ballots, tallies, and winners -/

/-- An approval ballot over `N` candidates (`true` for approval `'1'`, `false` for
disapproval `'0'`; `main.tex:87, 180`). -/
abbrev ApprovalBallot (N : ℕ) := Fin N → Bool

/-- The finset of candidates approved by an approval ballot `v`. -/
def approvedCandidates {N : ℕ} (v : ApprovalBallot N) : Finset (Fin N) :=
  Finset.univ.filter fun c ↦ v c = true

/-- Membership in `approvedCandidates v` holds iff `v c = true`. -/
@[simp]
theorem mem_approvedCandidates {N : ℕ} {v : ApprovalBallot N} {c : Fin N} :
    c ∈ approvedCandidates v ↔ v c = true := by
  simp [approvedCandidates]

/-- A ballot is valid for amplitude encoding when it approves at least one candidate, ensuring
that the normalization factor `1 / √|S_v|` is well-defined and nonzero (`main.tex:180`). -/
def IsValidBallot {N : ℕ} (v : ApprovalBallot N) : Prop :=
  (approvedCandidates v).Nonempty

/-- A ballot is valid iff some candidate is approved. -/
theorem isValidBallot_iff {N : ℕ} (v : ApprovalBallot N) :
    IsValidBallot v ↔ ∃ c : Fin N, v c = true := by
  simp [IsValidBallot, Finset.Nonempty]

/-- Cardinality of `approvedCandidates v` is strictly positive for any valid ballot. -/
theorem card_approvedCandidates_pos {N : ℕ} {v : ApprovalBallot N} (hv : IsValidBallot v) :
    0 < (approvedCandidates v).card :=
  Finset.card_pos.mpr hv

/-- Semantic counting formula for `(approvedCandidates v).card`. -/
theorem card_approvedCandidates_eq_sum {N : ℕ} (v : ApprovalBallot N) :
    (approvedCandidates v).card = ∑ c : Fin N, if v c = true then 1 else 0 := by
  rw [approvedCandidates, Finset.card_filter]

/-- The total approval tally received by candidate `c` under a finite voter profile. -/
def approvalTally {ι : Type*} [Fintype ι] {N : ℕ}
    (profile : ι → ApprovalBallot N) (c : Fin N) : ℕ :=
  (Finset.univ.filter fun i ↦ profile i c = true).card

/-- Semantic counting formula for `approvalTally profile c`. -/
theorem approvalTally_eq_sum {ι : Type*} [Fintype ι] {N : ℕ}
    (profile : ι → ApprovalBallot N) (c : Fin N) :
    approvalTally profile c = ∑ i : ι, if profile i c = true then 1 else 0 := by
  rw [approvalTally, Finset.card_filter]

/-- A candidate `w` is an approval winner if no candidate receives strictly more approvals
(`main.tex:87, 145`). -/
def IsApprovalWinner {ι : Type*} [Fintype ι] {N : ℕ}
    (profile : ι → ApprovalBallot N) (w : Fin N) : Prop :=
  ∀ c : Fin N, approvalTally profile c ≤ approvalTally profile w

/-- Characterization of `IsApprovalWinner` in terms of `approvalTally`. -/
theorem isApprovalWinner_iff {ι : Type*} [Fintype ι] {N : ℕ}
    (profile : ι → ApprovalBallot N) (w : Fin N) :
    IsApprovalWinner profile w ↔
      ∀ c : Fin N, approvalTally profile c ≤ approvalTally profile w := by
  rfl

/-- Reordering or anonymizing voters by a bijection preserves every candidate's approval tally. -/
theorem approvalTally_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] {N : ℕ}
    (e : κ ≃ ι) (profile : ι → ApprovalBallot N) (c : Fin N) :
    approvalTally (profile ∘ e) c = approvalTally profile c := by
  unfold approvalTally
  refine Finset.card_bij (fun k _ ↦ e k) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hk ⊢
    exact hk
  · intro k₁ _ k₂ _ h
    exact e.injective h
  · intro i hi
    refine ⟨e.symm i, ?_, e.apply_symm_apply i⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      Equiv.apply_symm_apply] at hi ⊢
    exact hi

/-- Every election with at least one candidate has at least one approval winner. -/
theorem exists_approvalWinner {ι : Type*} [Fintype ι] {N : ℕ} (hN : 0 < N)
    (profile : ι → ApprovalBallot N) :
    ∃ w : Fin N, IsApprovalWinner profile w := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  obtain ⟨w, _, hw⟩ := Finset.exists_max_image Finset.univ (approvalTally profile) hne
  exact ⟨w, fun c ↦ hw c (Finset.mem_univ c)⟩

/-! ### 2. Qubit count requirement -/

/-- Minimum number of qubits `⌈log₂ N⌉` required to encode `N` candidates in the computational
basis (`main.tex:122, 164, 178`). -/
@[expose] def requiredQubits (N : ℕ) : ℕ := Nat.clog 2 N

/-- `2 ^ requiredQubits N` is always at least `N`. -/
theorem le_two_pow_requiredQubits (N : ℕ) : N ≤ 2 ^ requiredQubits N :=
  Nat.le_pow_clog (by decide : 1 < 2) N

/-- `requiredQubits N` is the smallest natural number `n` satisfying `N ≤ 2 ^ n`. -/
theorem requiredQubits_le_iff {N n : ℕ} : requiredQubits N ≤ n ↔ N ≤ 2 ^ n :=
  Nat.clog_le_iff_le_pow (by decide : 1 < 2)

/-- Real-logarithm lower bound: `(requiredQubits N : ℝ) ≥ log₂ N` for all `N ≥ 1`
(`main.tex:122`). -/
theorem logb_two_le_requiredQubits {N : ℕ} (hN : 0 < N) :
    Real.logb 2 (N : ℝ) ≤ (requiredQubits N : ℝ) := by
  have hpow : (N : ℝ) ≤ (2 : ℝ) ^ requiredQubits N := by
    exact_mod_cast le_two_pow_requiredQubits N
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  calc Real.logb 2 (N : ℝ)
      ≤ Real.logb 2 ((2 : ℝ) ^ requiredQubits N) :=
        Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hNpos hpow
    _ = (requiredQubits N : ℝ) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]

/-- Minimality of `requiredQubits N` against `log₂ N`: every strictly smaller integer `k`
satisfies `(k : ℝ) < log₂ N` (`main.tex:122`). -/
theorem lt_logb_two_of_lt_requiredQubits {N k : ℕ} (hk : k < requiredQubits N) :
    (k : ℝ) < Real.logb 2 (N : ℝ) := by
  have hlt : 2 ^ k < N := by
    by_contra hle
    exact Nat.not_le_of_lt hk (requiredQubits_le_iff.mpr (Nat.le_of_not_lt hle))
  have hltR : (2 : ℝ) ^ k < (N : ℝ) := by exact_mod_cast hlt
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  calc (k : ℝ)
      = Real.logb 2 ((2 : ℝ) ^ k) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    _ < Real.logb 2 (N : ℝ) :=
        Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) h2pos hltR

/-- For `N = 4` candidates, `requiredQubits 4 = 2` (`main.tex:164, 178`). -/
@[simp]
theorem requiredQubits_four : requiredQubits 4 = 2 := by
  have h1 : requiredQubits 4 ≤ 2 := requiredQubits_le_iff.mpr (by decide)
  have h2 : ¬ requiredQubits 4 ≤ 1 := by
    rw [requiredQubits_le_iff]
    decide
  omega

/-- Qubit capacity bound `4 ≤ 2 ^ 2` for the four-candidate, two-qubit setting (`main.tex:164`). -/
theorem four_le_two_pow_two : 4 ≤ 2 ^ 2 := by decide

/-! ### 3. Qubit Hilbert space, computational basis, gates, and Born probabilities -/

/-- The `n`-qubit pure-state Hilbert space `ℂ^{2^n}` with the standard Euclidean `ℓ²` inner
product. -/
abbrev QubitState (n : ℕ) := EuclideanSpace ℂ (Fin (2 ^ n))

/-- The `k`-th computational basis ket `|k⟩` in `QubitState n`. -/
noncomputable def basisKet (n : ℕ) (k : Fin (2 ^ n)) : QubitState n :=
  EuclideanSpace.basisFun (Fin (2 ^ n)) ℂ k

/-- Coordinate evaluation of `basisKet`. -/
@[simp]
theorem basisKet_apply (n : ℕ) (k j : Fin (2 ^ n)) :
    basisKet n k j = if j = k then 1 else 0 := by
  simp [basisKet, EuclideanSpace.basisFun_apply]

/-- Every computational basis ket has unit norm. -/
@[simp]
theorem norm_basisKet (n : ℕ) (k : Fin (2 ^ n)) : ‖basisKet n k‖ = 1 :=
  (EuclideanSpace.basisFun (Fin (2 ^ n)) ℂ).orthonormal.1 k

/-- Inner product between computational basis kets. -/
@[simp]
theorem inner_basisKet (n : ℕ) (j k : Fin (2 ^ n)) :
    ⟪basisKet n j, basisKet n k⟫_ℂ = if j = k then 1 else 0 :=
  (orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin (2 ^ n)) ℂ).orthonormal) j k

/-- The computational basis ket `|b₀ ⋯ b_{n-1}⟩` indexed by an `n`-bit tuple via
`Matrix.bitsEquiv`. -/
noncomputable def bitBasisKet (n : ℕ) (b : Fin n → Fin 2) : QubitState n :=
  basisKet n (Matrix.bitsEquiv n b)

/-- Embedding of a candidate index `c : Fin N` into the `2^n`-element computational basis when
`N ≤ 2 ^ n`. -/
def candidateBasisIndex {N n : ℕ} (h : N ≤ 2 ^ n) (c : Fin N) : Fin (2 ^ n) :=
  Fin.castLE h c

/-- Value of `candidateBasisIndex`. -/
@[simp]
theorem candidateBasisIndex_val {N n : ℕ} (h : N ≤ 2 ^ n) (c : Fin N) :
    (candidateBasisIndex h c : ℕ) = c.val := by rfl

/-- `candidateBasisIndex` is injective. -/
theorem candidateBasisIndex_injective {N n : ℕ} (h : N ≤ 2 ^ n) :
    Function.Injective (candidateBasisIndex h) :=
  Fin.castLE_injective h

/-- `candidateBasisIndex` is the identity when `N = 2 ^ n`. -/
@[simp]
theorem candidateBasisIndex_refl {n : ℕ} (c : Fin (2 ^ n)) :
    candidateBasisIndex (le_refl (2 ^ n)) c = c := by
  ext
  rfl

/-- `candidateBasisIndex` is the identity for `N = 4` candidates on `n = 2` qubits. -/
theorem candidateBasisIndex_four (c : Fin 4) :
    candidateBasisIndex four_le_two_pow_two c = c := by
  ext
  rfl

/-- The computational basis ket `|c⟩` representing candidate `c : Fin N`. -/
noncomputable def candidateKet {N n : ℕ} (h : N ≤ 2 ^ n) (c : Fin N) : QubitState n :=
  basisKet n (candidateBasisIndex h c)

/-- Coordinate evaluation of `candidateKet`. -/
@[simp]
theorem candidateKet_apply {N n : ℕ} (h : N ≤ 2 ^ n) (c : Fin N) (k : Fin (2 ^ n)) :
    candidateKet h c k = if k = candidateBasisIndex h c then 1 else 0 :=
  basisKet_apply n (candidateBasisIndex h c) k

/-- Orthonormality inner product of candidate kets. -/
@[simp]
theorem inner_candidateKet {N n : ℕ} (h : N ≤ 2 ^ n) (c₁ c₂ : Fin N) :
    ⟪candidateKet h c₁, candidateKet h c₂⟫_ℂ = if c₁ = c₂ then 1 else 0 := by
  simp only [candidateKet, inner_basisKet, (candidateBasisIndex_injective h).eq_iff]

/-- Application of a `2^n × 2^n` matrix gate `U` to an `n`-qubit state `ψ`. -/
noncomputable def applyGate {n : ℕ} (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (ψ : QubitState n) : QubitState n :=
  Matrix.toEuclideanLin U ψ

/-- Coordinate formula for `applyGate`. -/
@[simp]
theorem applyGate_apply {n : ℕ} (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (ψ : QubitState n) (i : Fin (2 ^ n)) :
    applyGate U ψ i = ∑ j : Fin (2 ^ n), U i j * ψ j := by
  rw [applyGate, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_apply]
  simp [EuclideanSpace.basisFun_apply, Pi.single_apply, Matrix.mulVec, dotProduct]

/-- Applying the identity gate leaves any state unchanged. -/
@[simp]
theorem applyGate_one {n : ℕ} (ψ : QubitState n) :
    applyGate (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ψ = ψ := by
  ext i
  simp [Matrix.one_apply]

/-- Matrix multiplication composes gate applications. -/
theorem applyGate_mul {n : ℕ} (U V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (ψ : QubitState n) :
    applyGate (U * V) ψ = applyGate U (applyGate V ψ) := by
  ext i
  simp only [applyGate_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Gate application is linear in the scalar factor. -/
@[simp]
theorem applyGate_smul {n : ℕ} (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (c : ℂ) (ψ : QubitState n) :
    applyGate U (c • ψ) = c • applyGate U ψ :=
  (Matrix.toEuclideanLin U).map_smul c ψ

/-- Gate application is additive in the state vector. -/
@[simp]
theorem applyGate_add {n : ℕ} (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (ψ φ : QubitState n) :
    applyGate U (ψ + φ) = applyGate U ψ + applyGate U φ :=
  (Matrix.toEuclideanLin U).map_add ψ φ

/-- Applying a unitary gate followed by its conjugate transpose recovers the original state. -/
theorem applyGate_conjTranspose_cancel {n : ℕ} {U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) (ψ : QubitState n) :
    applyGate Uᴴ (applyGate U ψ) = ψ := by
  have hstar : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hU
  rw [← applyGate_mul, hstar, applyGate_one]

/-- Unitary gates preserve inner products on `QubitState n`. -/
theorem inner_applyGate_unitary {n : ℕ} {U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) (ψ φ : QubitState n) :
    ⟪applyGate U ψ, applyGate U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  have hstar : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hU
  simp only [PiLp.inner_apply, applyGate_apply, RCLike.inner_apply, map_sum, map_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  trans ∑ j : Fin (2 ^ n), ∑ k : Fin (2 ^ n),
      (∑ i : Fin (2 ^ n), star (U i j) * U i k) * (φ k * star (ψ j))
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.star_def]
    ring
  · have hentry : ∀ j k : Fin (2 ^ n),
        (∑ i : Fin (2 ^ n), star (U i j) * U i k) = if j = k then 1 else 0 := by
      intro j k
      have hjk := congrFun₂ hstar j k
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hjk
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [hentry]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Ne.symm hkj]
    · intro hm; exact (hm (Finset.mem_univ j)).elim

/-- Unitary gates preserve the Euclidean norm of quantum states. -/
theorem norm_applyGate_unitary {n : ℕ} {U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) (ψ : QubitState n) :
    ‖applyGate U ψ‖ = ‖ψ‖ := by
  have hsq : ‖applyGate U ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    have h1 := inner_applyGate_unitary hU ψ ψ
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    exact_mod_cast h1
  nlinarith [norm_nonneg (applyGate U ψ), norm_nonneg ψ]

/-- Born-rule computational-basis measurement probability `|⟨k | ψ⟩|²` of outcome `k`. -/
noncomputable def bornProb {n : ℕ} (ψ : QubitState n) (k : Fin (2 ^ n)) : ℝ :=
  ‖ψ k‖ ^ 2

/-- Born probability equals the squared modulus of the `k`-th amplitude. -/
theorem bornProb_eq_norm_sq {n : ℕ} (ψ : QubitState n) (k : Fin (2 ^ n)) :
    bornProb ψ k = ‖ψ k‖ ^ 2 := by rfl

/-- Born probabilities are nonnegative. -/
theorem bornProb_nonneg {n : ℕ} (ψ : QubitState n) (k : Fin (2 ^ n)) :
    0 ≤ bornProb ψ k :=
  sq_nonneg _

/-- Born probabilities sum to `‖ψ‖²` (hence to `1` for any unit state). -/
theorem sum_bornProb_eq_norm_sq {n : ℕ} (ψ : QubitState n) :
    ∑ k : Fin (2 ^ n), bornProb ψ k = ‖ψ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rfl

/-- Amplitude encoding of an approval ballot `v` into `n` qubits (`N ≤ 2 ^ n`):
`|\psi_v⟩ = (1 / √|S_v|) ∑_{c ∈ S_v} |c⟩` (`main.tex:123, 180–205`). -/
noncomputable def amplitudeEncode {N n : ℕ} (h : N ≤ 2 ^ n) (v : ApprovalBallot N) :
    QubitState n :=
  ((1 / Real.sqrt (approvedCandidates v).card : ℝ) : ℂ) •
    ∑ c ∈ approvedCandidates v, candidateKet h c

/-- Amplitude of `amplitudeEncode h v` at candidate `c`. -/
theorem amplitudeEncode_apply_candidate {N n : ℕ} (h : N ≤ 2 ^ n)
    (v : ApprovalBallot N) (c : Fin N) :
    amplitudeEncode h v (candidateBasisIndex h c) =
      if v c = true then ((1 / Real.sqrt (approvedCandidates v).card : ℝ) : ℂ) else 0 := by
  simp only [amplitudeEncode, PiLp.smul_apply, smul_eq_mul]
  have hsum :
      (∑ d ∈ approvedCandidates v, candidateKet h d) (candidateBasisIndex h c) =
        if v c = true then (1 : ℂ) else 0 := by
    have heval :
        (∑ d ∈ approvedCandidates v, candidateKet h d) (candidateBasisIndex h c) =
          ∑ d ∈ approvedCandidates v, candidateKet h d (candidateBasisIndex h c) := by
      change (WithLp.ofLp (∑ d ∈ approvedCandidates v, candidateKet h d))
        (candidateBasisIndex h c) = _
      rw [WithLp.ofLp_sum, Finset.sum_apply]
    rw [heval]
    by_cases hc : v c = true
    · have hmem : c ∈ approvedCandidates v := mem_approvedCandidates.mpr hc
      simp only [hc, ↓reduceIte]
      rw [Finset.sum_eq_single c]
      · simp
      · intro d _ hdc
        have hne : candidateBasisIndex h c ≠ candidateBasisIndex h d :=
          fun heq ↦ hdc (candidateBasisIndex_injective h heq).symm
        simp [hne]
      · intro habs; exact (habs hmem).elim
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      rw [Finset.sum_eq_zero]
      intro d hd
      have hdc : c ≠ d := fun heq ↦ hc (heq ▸ mem_approvedCandidates.mp hd)
      have hne : candidateBasisIndex h c ≠ candidateBasisIndex h d :=
        fun heq ↦ hdc (candidateBasisIndex_injective h heq)
      simp [hne]
  rw [hsum]
  split_ifs <;> simp

/-- Amplitude of `amplitudeEncode h v` vanishes on unused padding basis states `k ≥ N`. -/
theorem amplitudeEncode_apply_of_ge {N n : ℕ} (h : N ≤ 2 ^ n)
    (v : ApprovalBallot N) {k : Fin (2 ^ n)} (hk : N ≤ k.val) :
    amplitudeEncode h v k = 0 := by
  simp only [amplitudeEncode, PiLp.smul_apply, smul_eq_mul]
  have hsum : (∑ d ∈ approvedCandidates v, candidateKet h d) k = 0 := by
    have heval :
        (∑ d ∈ approvedCandidates v, candidateKet h d) k =
          ∑ d ∈ approvedCandidates v, candidateKet h d k := by
      change (WithLp.ofLp (∑ d ∈ approvedCandidates v, candidateKet h d)) k = _
      rw [WithLp.ofLp_sum, Finset.sum_apply]
    rw [heval, Finset.sum_eq_zero]
    intro d _
    have hne : k ≠ candidateBasisIndex h d := by
      intro heq
      have hval : k.val = d.val := congrArg Fin.val heq
      omega
    simp [hne]
  rw [hsum, mul_zero]

/-- Exact inner product between two amplitude-encoded approval ballots. -/
theorem inner_amplitudeEncode {N n : ℕ} (h : N ≤ 2 ^ n) (v₁ v₂ : ApprovalBallot N) :
    ⟪amplitudeEncode h v₁, amplitudeEncode h v₂⟫_ℂ =
      (((approvedCandidates v₁ ∩ approvedCandidates v₂).card : ℝ) /
        (Real.sqrt (approvedCandidates v₁).card * Real.sqrt (approvedCandidates v₂).card) : ℂ) := by
  unfold amplitudeEncode
  rw [inner_smul_left, inner_smul_right, sum_inner]
  simp_rw [inner_sum, inner_candidateKet]
  have hsum :
      (∑ c₁ ∈ approvedCandidates v₁, ∑ c₂ ∈ approvedCandidates v₂,
          if c₁ = c₂ then (1 : ℂ) else 0) =
        ((approvedCandidates v₁ ∩ approvedCandidates v₂).card : ℂ) := by
    trans ∑ c₁ ∈ approvedCandidates v₁,
        if c₁ ∈ approvedCandidates v₂ then (1 : ℂ) else 0
    · refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
      by_cases hc : c₁ ∈ approvedCandidates v₂
      · simp only [hc, ↓reduceIte]
        rw [Finset.sum_eq_single c₁]
        · simp
        · intro c₂ _ hne; simp [Ne.symm hne]
        · intro habs; exact (habs hc).elim
      · simp only [hc, ↓reduceIte]
        rw [Finset.sum_eq_zero]
        intro c₂ hc₂
        have hne : c₁ ≠ c₂ := fun heq ↦ hc (heq ▸ hc₂)
        simp [hne]
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hfilt : (approvedCandidates v₁).filter (· ∈ approvedCandidates v₂) =
          approvedCandidates v₁ ∩ approvedCandidates v₂ := by
        ext c
        simp [Finset.mem_inter]
      rw [hfilt]
  rw [hsum]
  simp only [Complex.conj_ofReal]
  push_cast
  ring

/-! ### 4. Standard single- and two-qubit quantum gates -/

/-- Normalized single-qubit Hadamard gate `H = (1 / √2) [[1, 1], [1, -1]]`, built from
`Matrix.hadamardCore2` in `PaperLib.LinearAlgebra.Matrix.WalshHadamard`. -/
noncomputable def hadamardGate : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (Matrix.hadamardCore2.map Complex.ofReal)

/-- Single-qubit Pauli-`X` gate from `PaperLib.LinearAlgebra.Matrix.Pauli`. -/
abbrev pauliXGate : Matrix (Fin 2) (Fin 2) ℂ := Matrix.pauliXFin ℂ

/-- Entrywise evaluation of `pauliXGate`. -/
@[simp]
theorem pauliXGate_apply (i j : Fin 2) : pauliXGate i j = if i = j then 0 else 1 := by rfl

/-- Single-qubit Pauli-`Z` gate from `PaperLib.LinearAlgebra.Matrix.Pauli`. -/
abbrev pauliZGate : Matrix (Fin 2) (Fin 2) ℂ := Matrix.pauliZFin ℂ

/-- Entrywise evaluation of `pauliZGate`. -/
@[simp]
theorem pauliZGate_apply (i j : Fin 2) :
    pauliZGate i j = if i = j then (if i = 0 then 1 else -1) else 0 := by rfl

/-- Entrywise evaluation of `hadamardGate`. -/
@[simp]
theorem hadamardGate_apply (a b : Fin 2) :
    hadamardGate a b =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (if a = 1 ∧ b = 1 then -1 else 1) := by
  simp only [hadamardGate, Matrix.smul_apply, Matrix.map_apply, Matrix.hadamardCore2_apply,
    smul_eq_mul]
  split_ifs <;> simp

/-- `hadamardGate` is Hermitian. -/
@[simp]
theorem hadamardGate_conjTranspose : hadamardGateᴴ = hadamardGate := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [hadamardGate, Matrix.conjTranspose_apply, Matrix.hadamardCore2_apply]

/-- `hadamardGate` is an involution (`H * H = I`). -/
@[simp]
theorem hadamardGate_mul_self : hadamardGate * hadamardGate = 1 := by
  have hcore : (Matrix.hadamardCore2.map Complex.ofReal) *
      (Matrix.hadamardCore2.map Complex.ofReal) = (2 : ℂ) • 1 := by
    have hm : Matrix.hadamardCore2.map Complex.ofReal =
        Matrix.hadamardCore2.map Complex.ofRealHom := rfl
    rw [hm, ← Matrix.map_mul, Matrix.hadamardCore2_mul_self]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    split_ifs <;> simp
  rw [hadamardGate, Matrix.smul_mul, Matrix.mul_smul, hcore, smul_smul, smul_smul]
  have hsq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) * 2 = 1 := by
    norm_cast
    field_simp
    norm_num
  rw [hsq, one_smul]

/-- `hadamardGate` is unitary. -/
theorem hadamardGate_mem_unitaryGroup : hadamardGate ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hadamardGate_conjTranspose,
    hadamardGate_mul_self]

/-- `pauliXGate` is unitary. -/
theorem pauliXGate_mem_unitaryGroup : pauliXGate ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.isHermitian_pauliXFin ℂ,
    Matrix.pauliXFin_mul_pauliXFin ℂ]

/-- `pauliZGate` is unitary. -/
theorem pauliZGate_mem_unitaryGroup : pauliZGate ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.isHermitian_pauliZFin ℂ,
    Matrix.pauliZFin_mul_pauliZFin ℂ]

/-- A tensor product of single-qubit unitary matrices via `Matrix.qubitTensor` is unitary. -/
theorem qubitTensor_mem_unitaryGroup (n : ℕ) (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (hM : ∀ i, M i ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    Matrix.qubitTensor n M ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.qubitTensor_conjTranspose,
    ← Matrix.qubitTensor_mul]
  have h1 : (fun i ↦ M i * (M i)ᴴ) = fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    funext i
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (hM i)
  rw [h1, Matrix.qubitTensor_one]

/-- Two-qubit controlled-NOT gate (`CNOT_{0 → 1}`) acting on `Fin 4` in big-endian basis order
`|00⟩, |01⟩, |10⟩, |11⟩`: fixes `|00⟩, |01⟩` and swaps `|10⟩ ↔ |11⟩`. -/
def cnotGate : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦
    if i = (if j = 2 then 3 else if j = 3 then 2 else j) then 1 else 0

/-- Entrywise evaluation of `cnotGate`. -/
@[simp]
theorem cnotGate_apply (i j : Fin 4) :
    cnotGate i j = if i = (if j = 2 then 3 else if j = 3 then 2 else j) then 1 else 0 := by rfl

/-- `cnotGate` is Hermitian (real symmetric). -/
@[simp]
theorem cnotGate_conjTranspose : cnotGateᴴ = cnotGate := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `cnotGate` is an involution (`CNOT * CNOT = I`). -/
@[simp]
theorem cnotGate_mul_self : cnotGate * cnotGate = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- `cnotGate` is unitary. -/
theorem cnotGate_mem_unitaryGroup : cnotGate ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, cnotGate_conjTranspose,
    cnotGate_mul_self]

/-- Standard two-qubit Bell-state preparation circuit `CNOT_{0→1} · (H ⊗ I)` mapping
computational basis states `|00⟩, |01⟩, |10⟩, |11⟩` to the four Bell states
`|Φ⁺⟩, |Ψ⁺⟩, |Φ⁻⟩, |Ψ⁻⟩` (`main.tex:164, 207`). -/
noncomputable def bellCircuit : Matrix (Fin 4) (Fin 4) ℂ :=
  cnotGate * Matrix.qubitTensor 2 ![hadamardGate, (1 : Matrix (Fin 2) (Fin 2) ℂ)]

/-- Parameterized family of the four Bell-state entangling gates `bellEntangleGate a b`, mapping
`|00⟩` to the `(a, b)`-th Bell state (`main.tex:164, 207`). -/
noncomputable def bellEntangleGate (a b : Fin 2) : Matrix (Fin 4) (Fin 4) ℂ :=
  bellCircuit * Matrix.qubitTensor 2
    ![if a = 0 then (1 : Matrix (Fin 2) (Fin 2) ℂ) else pauliXGate,
      if b = 0 then (1 : Matrix (Fin 2) (Fin 2) ℂ) else pauliXGate]

/-- Table 1 (`main.tex:182–199`): exact correspondence between the four candidates and the
two-qubit computational basis states `|00⟩, |01⟩, |10⟩, |11⟩`. -/
theorem table1_basis_correspondence :
    Matrix.bitsEquiv 2 ![0, 0] = 0 ∧
      Matrix.bitsEquiv 2 ![0, 1] = 1 ∧
      Matrix.bitsEquiv 2 ![1, 0] = 2 ∧
      Matrix.bitsEquiv 2 ![1, 1] = 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · apply Fin.ext
      rw [Matrix.bitsEquiv_val_eq_bitIndex]
      simp [Matrix.bitIndex_def, Fin.sum_univ_two]

private lemma sum_fin_two_pow_two {α : Type*} [AddCommMonoid α] (f : Fin (2 ^ 2) → α) :
    ∑ j : Fin (2 ^ 2), f j = f 0 + f 1 + f 2 + f 3 :=
  Fin.sum_univ_four f

/-- Coordinate action of `bellCircuit = CNOT (H ⊗ I)` on an arbitrary two-qubit state `ψ`. -/
theorem applyGate_bellCircuit_entries (ψ : QubitState 2) :
    applyGate bellCircuit ψ 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) * (ψ 0 + ψ 2) ∧
    applyGate bellCircuit ψ 1 = ((1 / Real.sqrt 2 : ℝ) : ℂ) * (ψ 1 + ψ 3) ∧
    applyGate bellCircuit ψ 2 = ((1 / Real.sqrt 2 : ℝ) : ℂ) * (ψ 1 - ψ 3) ∧
    applyGate bellCircuit ψ 3 = ((1 / Real.sqrt 2 : ℝ) : ℂ) * (ψ 0 - ψ 2) := by
  have htab := table1_basis_correspondence
  have hqt : ∀ (a₀ a₁ b₀ b₁ : Fin 2),
      Matrix.qubitTensor 2 ![hadamardGate, (1 : Matrix (Fin 2) (Fin 2) ℂ)]
        (Matrix.bitsEquiv 2 ![a₀, a₁]) (Matrix.bitsEquiv 2 ![b₀, b₁]) =
      hadamardGate a₀ b₀ * (1 : Matrix (Fin 2) (Fin 2) ℂ) a₁ b₁ := by
    intro a₀ a₁ b₀ b₁
    simpa [Fin.prod_univ_two] using Matrix.qubitTensor_bitsEquiv_apply 2
      ![hadamardGate, (1 : Matrix (Fin 2) (Fin 2) ℂ)] ![a₀, a₁] ![b₀, b₁]
  have e00 : Matrix.qubitTensor 2 ![hadamardGate, (1 : Matrix (Fin 2) (Fin 2) ℂ)] 0 0 =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    have := hqt 0 0 0 0; rw [htab.1] at this; simpa [hadamardGate_apply] using this
  have e01 : Matrix.qubitTensor 2 ![hadamardGate, (1 : Matrix (Fin 2) (Fin 2) ℂ)] 0 1 = 0 := by
    have := hqt 0 0 0 1; rw [htab.1, htab.2.1] at this; simpa using this
  have e02 : Matrix.qubitTensor 2 ![hadamardGate, (1 : Matrix (Fin 2) (Fin 2) ℂ)] 0 2 =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    have := hqt 0 0 1 0; rw [htab.1, htab.2.2.1] at this; simpa [hadamardGate_apply] using this
  have e03 : Matrix.qubitTensor 2 ![hadamardGate, (1 : Matrix (Fin 2) (Fin 2) ℂ)] 0 3 = 0 := by
    have := hqt 0 0 1 1; rw [htab.1, htab.2.2.2] at this; simpa using this
  have e10 : Matrix.qubitTensor 2 ![hadamardGate, (1 : Matrix (Fin 2) (Fin 2) ℂ)] 1 0 = 0 := by
    have := hqt 0 1 0 0; rw [htab.2.1, htab.1] at this; simpa using this
  have e11 : Matrix.qubitTensor 2 ![hadamardGate, (1 : Matrix (Fin 2) (Fin 2) ℂ)] 1 1 =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    have := hqt 0 1 0 1; rw [htab.2.1] at this; simpa [hadamardGate_apply] using this
  have e12 : Matrix.qubitTensor 2 ![hadamardGate, (1 : Matrix (Fin 2) (Fin 2) ℂ)] 1 2 = 0 := by
    have := hqt 0 1 1 0; rw [htab.2.1, htab.2.2.1] at this; simpa using this
  have e13 : Matrix.qubitTensor 2 ![hadamardGate, (1 : Matrix (Fin 2) (Fin 2) ℂ)] 1 3 =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    have := hqt 0 1 1 1; rw [htab.2.1, htab.2.2.2] at this; simpa [hadamardGate_apply] using this
  have e20 : Matrix.qubitTensor 2 ![hadamardGate, (1 : Matrix (Fin 2) (Fin 2) ℂ)] 2 0 =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    have := hqt 1 0 0 0; rw [htab.2.2.1, htab.1] at this; simpa [hadamardGate_apply] using this
  have e21 : Matrix.qubitTensor 2 ![hadamardGate, (1 : Matrix (Fin 2) (Fin 2) ℂ)] 2 1 = 0 := by
    have := hqt 1 0 0 1; rw [htab.2.2.1, htab.2.1] at this; simpa using this
  have e22 : Matrix.qubitTensor 2 ![hadamardGate, (1 : Matrix (Fin 2) (Fin 2) ℂ)] 2 2 =
      -((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    have := hqt 1 0 1 0; rw [htab.2.2.1] at this; simpa [hadamardGate_apply] using this
  have e23 : Matrix.qubitTensor 2 ![hadamardGate, (1 : Matrix (Fin 2) (Fin 2) ℂ)] 2 3 = 0 := by
    have := hqt 1 0 1 1; rw [htab.2.2.1, htab.2.2.2] at this; simpa using this
  have e30 : Matrix.qubitTensor 2 ![hadamardGate, (1 : Matrix (Fin 2) (Fin 2) ℂ)] 3 0 = 0 := by
    have := hqt 1 1 0 0; rw [htab.2.2.2, htab.1] at this; simpa using this
  have e31 : Matrix.qubitTensor 2 ![hadamardGate, (1 : Matrix (Fin 2) (Fin 2) ℂ)] 3 1 =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    have := hqt 1 1 0 1; rw [htab.2.2.2, htab.2.1] at this; simpa [hadamardGate_apply] using this
  have e32 : Matrix.qubitTensor 2 ![hadamardGate, (1 : Matrix (Fin 2) (Fin 2) ℂ)] 3 2 = 0 := by
    have := hqt 1 1 1 0; rw [htab.2.2.2, htab.2.2.1] at this; simpa using this
  have e33 : Matrix.qubitTensor 2 ![hadamardGate, (1 : Matrix (Fin 2) (Fin 2) ℂ)] 3 3 =
      -((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    have := hqt 1 1 1 1; rw [htab.2.2.2] at this; simpa [hadamardGate_apply] using this
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [bellCircuit, applyGate_mul, applyGate_apply, sum_fin_two_pow_two]
      simp only [cnotGate_apply, applyGate_apply, sum_fin_two_pow_two,
        e00, e01, e02, e03, e10, e11, e12, e13, e20, e21, e22, e23, e30, e31, e32, e33]
      norm_num
      ring

/-- Action of `bellEntangleGate a b` on the first two computational basis amplitudes (`0` and `1`)
of a two-qubit state `ψ`. -/
theorem applyGate_bellEntangleGate_01 (a b : Fin 2) (ψ : QubitState 2) :
    applyGate (bellEntangleGate a b) ψ 0 =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        (ψ (Matrix.bitsEquiv 2 ![a, b]) +
          ψ (Matrix.bitsEquiv 2 ![if a = 0 then 1 else 0, b])) ∧
    applyGate (bellEntangleGate a b) ψ 1 =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        (ψ (Matrix.bitsEquiv 2 ![a, if b = 0 then 1 else 0]) +
          ψ (Matrix.bitsEquiv 2 ![if a = 0 then 1 else 0, if b = 0 then 1 else 0])) := by
  have htab := table1_basis_correspondence
  set M := Matrix.qubitTensor 2
    ![if a = 0 then (1 : Matrix (Fin 2) (Fin 2) ℂ) else pauliXGate,
      if b = 0 then (1 : Matrix (Fin 2) (Fin 2) ℂ) else pauliXGate]
  have hqt : ∀ (r₀ r₁ c₀ c₁ : Fin 2),
      M (Matrix.bitsEquiv 2 ![r₀, r₁]) (Matrix.bitsEquiv 2 ![c₀, c₁]) =
      (if a = 0 then (1 : Matrix (Fin 2) (Fin 2) ℂ) else pauliXGate) r₀ c₀ *
        (if b = 0 then (1 : Matrix (Fin 2) (Fin 2) ℂ) else pauliXGate) r₁ c₁ := by
    intro r₀ r₁ c₀ c₁
    simpa [M, Fin.prod_univ_two] using Matrix.qubitTensor_bitsEquiv_apply 2
      ![if a = 0 then (1 : Matrix (Fin 2) (Fin 2) ℂ) else pauliXGate,
        if b = 0 then (1 : Matrix (Fin 2) (Fin 2) ℂ) else pauliXGate] ![r₀, r₁] ![c₀, c₁]
  have hM :
      applyGate M ψ 0 = ψ (Matrix.bitsEquiv 2 ![a, b]) ∧
      applyGate M ψ 1 = ψ (Matrix.bitsEquiv 2 ![a, if b = 0 then 1 else 0]) ∧
      applyGate M ψ 2 = ψ (Matrix.bitsEquiv 2 ![if a = 0 then 1 else 0, b]) ∧
      applyGate M ψ 3 =
        ψ (Matrix.bitsEquiv 2 ![if a = 0 then 1 else 0, if b = 0 then 1 else 0]) := by
    fin_cases a <;> fin_cases b <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · rw [applyGate_apply, sum_fin_two_pow_two]
        have h00 := hqt 0 0 0 0; have h01' := hqt 0 0 0 1
        have h02 := hqt 0 0 1 0; have h03 := hqt 0 0 1 1
        have h10 := hqt 0 1 0 0; have h11 := hqt 0 1 0 1
        have h12 := hqt 0 1 1 0; have h13 := hqt 0 1 1 1
        have h20 := hqt 1 0 0 0; have h21 := hqt 1 0 0 1
        have h22 := hqt 1 0 1 0; have h23 := hqt 1 0 1 1
        have h30 := hqt 1 1 0 0; have h31 := hqt 1 1 0 1
        have h32 := hqt 1 1 1 0; have h33 := hqt 1 1 1 1
        simp only [htab.1, htab.2.1, htab.2.2.1, htab.2.2.2] at h00 h01' h02 h03
        simp only [htab.1, htab.2.1, htab.2.2.1, htab.2.2.2] at h10 h11 h12 h13
        simp only [htab.1, htab.2.1, htab.2.2.1, htab.2.2.2] at h20 h21 h22 h23
        simp only [htab.1, htab.2.1, htab.2.2.1, htab.2.2.2] at h30 h31 h32 h33
        simp [h00, h01', h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33,
          htab.1, htab.2.1, htab.2.2.1, htab.2.2.2]
  rw [bellEntangleGate, applyGate_mul]
  have hb01 := applyGate_bellCircuit_entries (applyGate M ψ)
  exact ⟨by rw [hb01.1, hM.1, hM.2.2.1], by rw [hb01.2.1, hM.2.1, hM.2.2.2]⟩

/-- `bellCircuit` is unitary. -/
theorem bellCircuit_mem_unitaryGroup : bellCircuit ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  refine Submonoid.mul_mem _ cnotGate_mem_unitaryGroup ?_
  refine qubitTensor_mem_unitaryGroup 2 _ fun i ↦ ?_
  fin_cases i
  · exact hadamardGate_mem_unitaryGroup
  · exact Submonoid.one_mem _

/-- Every Bell-state entangling gate `bellEntangleGate a b` is unitary. -/
theorem bellEntangleGate_mem_unitaryGroup (a b : Fin 2) :
    bellEntangleGate a b ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  refine Submonoid.mul_mem _ bellCircuit_mem_unitaryGroup ?_
  refine qubitTensor_mem_unitaryGroup 2 _ fun i ↦ ?_
  fin_cases i <;> dsimp <;> split_ifs <;>
    first | exact Submonoid.one_mem _ | exact pauliXGate_mem_unitaryGroup

/-- Alice's concrete two-qubit signature gate `Z ⊗ X` from Section 4 (`main.tex:164`:
"applying a Z gate to the first qubit and an X gate to the second qubit"). -/
def aliceSignatureGate : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.qubitTensor 2 ![pauliZGate, pauliXGate]

/-- Alice's signature gate `Z ⊗ X` is Hermitian. -/
@[simp]
theorem aliceSignatureGate_conjTranspose : aliceSignatureGateᴴ = aliceSignatureGate := by
  change (Matrix.qubitTensor 2 ![pauliZGate, pauliXGate])ᴴ =
    Matrix.qubitTensor 2 ![pauliZGate, pauliXGate]
  rw [Matrix.qubitTensor_conjTranspose]
  congr 1
  funext i
  fin_cases i
  · exact (Matrix.isHermitian_pauliZFin ℂ).eq
  · exact (Matrix.isHermitian_pauliXFin ℂ).eq

/-- Alice's signature gate `Z ⊗ X` is self-inverse (`(Z ⊗ X)(Z ⊗ X) = I`), justifying Charlie's
signature-removal step (`main.tex:164`). -/
@[simp]
theorem aliceSignatureGate_mul_self : aliceSignatureGate * aliceSignatureGate = 1 := by
  rw [aliceSignatureGate, ← Matrix.qubitTensor_mul]
  have h1 : (fun i : Fin 2 ↦ ![pauliZGate, pauliXGate] i * ![pauliZGate, pauliXGate] i) =
      fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    funext i
    fin_cases i
    · exact Matrix.pauliZFin_mul_pauliZFin ℂ
    · exact Matrix.pauliXFin_mul_pauliXFin ℂ
  rw [h1, Matrix.qubitTensor_one]

/-- Alice's signature gate `Z ⊗ X` is unitary. -/
theorem aliceSignatureGate_mem_unitaryGroup :
    aliceSignatureGate ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, aliceSignatureGate_conjTranspose,
    aliceSignatureGate_mul_self]

end Papers.arxiv_2406_19730
