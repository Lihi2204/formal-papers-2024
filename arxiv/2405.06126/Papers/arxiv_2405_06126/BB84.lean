module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Saidur Rahman, Stephen DiAdamo,
   Miralem Mehic, Charles Fleming, "Quantum Secure Anonymous Communication Networks",
   arXiv:2405.06126, https://arxiv.org/abs/2405.06126. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# BB84 Quantum Key Distribution and Active-Relay Detection (`arXiv:2405.06126`)

Formalizes the quantum layer of the QKD-enabled Tor architecture (`main.tex:102, 115, 149, 168`)
directly on the finite-dimensional Hilbert space `EuclideanSpace ℂ Bool` and density-matrix API of
`CslibFrontier.Foundations.Quantum.{Measurement, DensityMatrix}`:

- The four BB84 single-qubit states `|0⟩, |1⟩, |+⟩, |−⟩` (`bb84State`) and basis-measurement Born
  probabilities (`bb84MeasureProb`).
- Deterministic key agreement on matching bases with a passive quantum relay (zero QBER) and
  uniformly random output (`1 / 2`) on mismatched bases (`main.tex:149`).
- Exact `1 / 4` sifted quantum bit error rate (QBER) under random-basis intercept-resend
  eavesdropping, with detection probability `1 - (3 / 4)ᵐ → 1` over `m` sifted check qubits
  (`main.tex:149, 168`).
- **Active-Relay No-Disturbance Theorem** (`main.tex:168`): any two-outcome projective measurement
  `{P, 1 - P}` performed by a dishonest quantum relay that causes zero error across the four BB84
  states must be trivial (`P = 0 ∨ P = 1`), yielding state-independent outcome probabilities and
  learning zero information; conversely, any informative projective measurement induces strictly
  positive QBER and is detectable by QKD.

## Main definitions

- `Papers.arxiv_2405_06126.BB84Basis`: the computational (`Z`) and Hadamard (`X`) bases.
- `Papers.arxiv_2405_06126.bb84State`: the four BB84 qubit states in `EuclideanSpace ℂ Bool`.
- `Papers.arxiv_2405_06126.bb84MeasureProb`: Born-rule measurement probability in a BB84 basis.
- `Papers.arxiv_2405_06126.interceptResendErrorProb` and
  `Papers.arxiv_2405_06126.randomInterceptResendQBER`: sifted QBER under intercept-resend attacks.
- `Papers.arxiv_2405_06126.relayMeasureChannel` and
  `Papers.arxiv_2405_06126.relayErrorProb`: post-measurement density matrix and error probability
  for an arbitrary projective measurement attempted by the quantum relay.

## Main results

- `Papers.arxiv_2405_06126.bb84MeasureProb_same_basis`: zero QBER with a passive relay.
- `Papers.arxiv_2405_06126.bb84MeasureProb_diff_basis`: mismatched bases yield random `1 / 2`.
- `Papers.arxiv_2405_06126.bb84_randomInterceptResend_qber`: intercept-resend QBER equals `1 / 4`.
- `Papers.arxiv_2405_06126.bb84_eavesdropper_detection_tendsto`: detection probability
  `1 - (3 / 4)ᵐ` converges to `1` as `m → ∞`.
- `Papers.arxiv_2405_06126.bb84_no_nontrivial_undisturbing_relay_measurement`: zero-error relay
  projective measurement must satisfy `P = 0 ∨ P = 1`.
- `Papers.arxiv_2405_06126.bb84_undisturbing_relay_learns_nothing`: any zero-error projective
  relay measurement has identical outcome probabilities on all qubit density matrices.
-/

public section

namespace Papers.arxiv_2405_06126

open Cslib.Quantum Matrix
open scoped ComplexOrder

/-- The two mutually unbiased BB84 preparation and measurement bases (`main.tex:149`). -/
inductive BB84Basis : Type
  /-- Computational (`Z`) basis `{|0⟩, |1⟩}`. -/
  | computational
  /-- Hadamard (`X`) superposition basis `{|+⟩, |−⟩}`. -/
  | hadamard
  deriving DecidableEq

/-- Flip between the computational and Hadamard bases. -/
def BB84Basis.flip : BB84Basis → BB84Basis
  | .computational => .hadamard
  | .hadamard => .computational

@[simp]
theorem BB84Basis.flip_computational : BB84Basis.computational.flip = .hadamard := by rfl

@[simp]
theorem BB84Basis.flip_hadamard : BB84Basis.hadamard.flip = .computational := by rfl

@[simp]
theorem BB84Basis.flip_flip (b : BB84Basis) : b.flip.flip = b := by
  cases b <;> rfl

/-- The four BB84 single-qubit states in `EuclideanSpace ℂ Bool`:
`|0⟩`, `|1⟩`, `|+⟩ = (|0⟩ + |1⟩) / √2`, and `|−⟩ = (|0⟩ - |1⟩) / √2` (`main.tex:115, 149`). -/
noncomputable def bb84State : BB84Basis → Bool → EuclideanSpace ℂ Bool
  | .computational, false => ket false
  | .computational, true => ket true
  | .hadamard, false => (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • (ket false + ket true)
  | .hadamard, true => (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) • (ket false - ket true)

@[simp]
theorem bb84State_computational (x : Bool) :
    bb84State .computational x = ket x := by
  cases x <;> rfl

private theorem bb84State_ofLp_false (b : BB84Basis) (x : Bool) :
    (bb84State b x).ofLp false =
      match b, x with
      | .computational, false => 1
      | .computational, true => 0
      | .hadamard, false => ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
      | .hadamard, true => ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
  cases b <;> cases x <;> simp [bb84State]

private theorem bb84State_ofLp_true (b : BB84Basis) (x : Bool) :
    (bb84State b x).ofLp true =
      match b, x with
      | .computational, false => 0
      | .computational, true => 1
      | .hadamard, false => ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
      | .hadamard, true => -((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
  cases b <;> cases x <;> simp [bb84State]

private theorem inv_sqrt_two_sq : ((Real.sqrt 2 : ℝ)⁻¹) ^ 2 = (1 / 2 : ℝ) := by
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

private theorem norm_inv_sqrt_two_complex :
    ‖((Real.sqrt 2 : ℂ)⁻¹)‖ = (Real.sqrt 2 : ℝ)⁻¹ := by
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2)]

private theorem conj_inv_sqrt_two_complex :
    star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]

/-- Inner product of two BB84 states in `EuclideanSpace ℂ Bool`. -/
private theorem inner_bb84State_eq (b₁ b₂ : BB84Basis) (x₁ x₂ : Bool) :
    inner ℂ (bb84State b₁ x₁) (bb84State b₂ x₂) =
      star ((bb84State b₁ x₁).ofLp false) * (bb84State b₂ x₂).ofLp false +
      star ((bb84State b₁ x₁).ofLp true) * (bb84State b₂ x₂).ofLp true := by
  rw [PiLp.inner_apply, Fintype.sum_bool, add_comm]
  simp [mul_comm]

/-- Every BB84 state is a unit vector (`‖bb84State b x‖ = 1`). -/
theorem norm_bb84State (b : BB84Basis) (x : Bool) : ‖bb84State b x‖ = 1 := by
  have hsq : ‖bb84State b x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
    cases b <;> cases x
    · simp [bb84State]
    · simp [bb84State]
    · simp only [bb84State_ofLp_false, bb84State_ofLp_true, norm_inv_sqrt_two_complex]
      linarith [inv_sqrt_two_sq]
    · simp only [bb84State_ofLp_false, bb84State_ofLp_true, norm_neg, norm_inv_sqrt_two_complex]
      linarith [inv_sqrt_two_sq]
  nlinarith [norm_nonneg (bb84State b x)]

/-- Each BB84 basis forms an orthonormal basis of `EuclideanSpace ℂ Bool`. -/
theorem orthonormal_bb84State (b : BB84Basis) : Orthonormal ℂ (bb84State b) := by
  rw [orthonormal_iff_ite]
  intro x₁ x₂
  rw [inner_bb84State_eq, bb84State_ofLp_false, bb84State_ofLp_false,
    bb84State_ofLp_true, bb84State_ofLp_true]
  cases b <;> cases x₁ <;> cases x₂
  · simp
  · simp
  · simp
  · simp
  · simp only [↓reduceIte, conj_inv_sqrt_two_complex, ← sq]
    have h : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
      rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [h]
    norm_num
  · simp
  · simp
  · simp only [↓reduceIte, star_neg, conj_inv_sqrt_two_complex, neg_mul_neg]
    have h : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
      rw [← sq, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [h]
    norm_num

/-- Every BB84 pure state `|ψ⟩⟨ψ|` is a valid density matrix. -/
theorem isDensityMatrix_bb84PureState (b : BB84Basis) (x : Bool) :
    IsDensityMatrix (pureState (bb84State b x)) :=
  isDensityMatrix_pureState (norm_bb84State b x)

/-- Born-rule probability of obtaining outcome `out` when measuring qubit `ψ` in BB84 basis `b`. -/
noncomputable def bb84MeasureProb (b : BB84Basis) (ψ : EuclideanSpace ℂ Bool) (out : Bool) : ℝ :=
  ‖inner ℂ (bb84State b out) ψ‖ ^ 2

/-- In the computational basis, `bb84MeasureProb` coincides with `Cslib.Quantum.measureProb`. -/
theorem bb84MeasureProb_computational_eq_measureProb (ψ : EuclideanSpace ℂ Bool) (out : Bool) :
    bb84MeasureProb .computational ψ out = measureProb ψ {out} := by
  unfold bb84MeasureProb measureProb
  rw [Finset.sum_singleton, bb84State_computational, PiLp.inner_apply, Fintype.sum_bool]
  cases out <;> simp

/-- **Passive-relay determinism on matching bases** (`main.tex:149, 168`):
if the sender prepares `bb84State b x` and the receiver measures in the same basis `b` without
disturbance, the receiver recovers `x` with probability `1` (zero error). -/
theorem bb84MeasureProb_same_basis (b : BB84Basis) (x y : Bool) :
    bb84MeasureProb b (bb84State b x) y = if x = y then 1 else 0 := by
  unfold bb84MeasureProb
  have horth := (orthonormal_iff_ite.mp (orthonormal_bb84State b)) y x
  rw [horth]
  by_cases h : x = y
  · subst h; simp
  · have h' : y ≠ x := Ne.symm h
    simp [h, h']

/-- **Basis-mismatch randomness** (`main.tex:149`):
if the receiver measures `bb84State b x` in the opposite basis `b.flip`, each outcome occurs with
probability `1 / 2`. -/
theorem bb84MeasureProb_diff_basis (b : BB84Basis) (x y : Bool) :
    bb84MeasureProb b.flip (bb84State b x) y = 1 / 2 := by
  unfold bb84MeasureProb
  rw [inner_bb84State_eq, bb84State_ofLp_false, bb84State_ofLp_false,
    bb84State_ofLp_true, bb84State_ofLp_true]
  cases b <;> cases x <;> cases y <;>
    simp only [BB84Basis.flip_computational, BB84Basis.flip_hadamard,
      conj_inv_sqrt_two_complex, star_neg, star_one, star_zero,
      one_mul, zero_mul, mul_one, mul_zero, add_zero, zero_add, mul_neg,
      neg_zero, norm_neg, norm_inv_sqrt_two_complex] <;>
    exact inv_sqrt_two_sq

/-- Sifted-round error probability when Alice sends `bb84State bA x`, an eavesdropper (or active
relay) intercepts and measures in basis `bE` and resends the collapsed state, and Bob measures in
Alice's basis `bA` (`main.tex:149, 168`). -/
noncomputable def interceptResendErrorProb (bA bE : BB84Basis) (x : Bool) : ℝ :=
  bb84MeasureProb bE (bb84State bA x) false * bb84MeasureProb bA (bb84State bE false) (!x) +
  bb84MeasureProb bE (bb84State bA x) true * bb84MeasureProb bA (bb84State bE true) (!x)

/-- Under intercept-resend in basis `bE`, the sifted error probability is `0` when `bE = bA` and
`1 / 2` when `bE ≠ bA`. -/
theorem bb84_interceptResend_errorProb (bA bE : BB84Basis) (x : Bool) :
    interceptResendErrorProb bA bE x = if bE = bA then 0 else 1 / 2 := by
  unfold interceptResendErrorProb
  by_cases h : bE = bA
  · subst h
    simp only [↓reduceIte, bb84MeasureProb_same_basis]
    cases x <;> norm_num
  · have hflip : bE = bA.flip := by
      cases bA <;> cases bE <;> simp_all [BB84Basis.flip]
    subst hflip
    have hne : bA.flip ≠ bA := by cases bA <;> decide
    have h1 : bb84MeasureProb bA (bb84State bA.flip false) (!x) = 1 / 2 := by
      simpa using bb84MeasureProb_diff_basis bA.flip false (!x)
    have h2 : bb84MeasureProb bA (bb84State bA.flip true) (!x) = 1 / 2 := by
      simpa using bb84MeasureProb_diff_basis bA.flip true (!x)
    simp only [hne, ↓reduceIte, bb84MeasureProb_diff_basis, h1, h2]
    norm_num

/-- Average sifted QBER when an eavesdropper (or active relay) guesses the measurement basis
uniformly at random between `computational` and `hadamard` (`main.tex:149`). -/
noncomputable def randomInterceptResendQBER (bA : BB84Basis) (x : Bool) : ℝ :=
  (interceptResendErrorProb bA .computational x + interceptResendErrorProb bA .hadamard x) / 2

/-- **Exact `1 / 4` QBER under random-basis intercept-resend** (`main.tex:149, 168`):
for any preparation basis `bA` and secret bit `x`, random-basis intercept-resend introduces an
exact sifted error rate of `1 / 4`. -/
theorem bb84_randomInterceptResend_qber (bA : BB84Basis) (x : Bool) :
    randomInterceptResendQBER bA x = 1 / 4 := by
  unfold randomInterceptResendQBER
  rw [bb84_interceptResend_errorProb, bb84_interceptResend_errorProb]
  cases bA <;> norm_num

/-- Over `m` independent sifted check qubits with per-qubit QBER `1 / 4`, the probability that an
intercept-resend eavesdropper escapes detection is `(3 / 4)ᵐ`, so detection probability
`1 - (3 / 4)ᵐ` approaches `1` as `m → ∞` (`main.tex:149, 168`). -/
theorem bb84_eavesdropper_detection_tendsto :
    Filter.Tendsto (fun m : ℕ ↦ 1 - (1 - (1 / 4 : ℝ)) ^ m) Filter.atTop (nhds 1) := by
  have hpow : Filter.Tendsto (fun m : ℕ ↦ (1 - (1 / 4 : ℝ)) ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using Filter.Tendsto.const_sub 1 hpow

/-- Post-measurement qubit density matrix after an active quantum relay performs a two-outcome
projective measurement `{P, 1 - P}` and forwards the resulting state without revealing its outcome
(`main.tex:168`). -/
noncomputable def relayMeasureChannel (P ρ : Matrix Bool Bool ℂ) : Matrix Bool Bool ℂ :=
  P * ρ * Pᴴ + (1 - P) * ρ * (1 - P)ᴴ

/-- A two-outcome projective measurement channel preserves density matrices. -/
theorem isDensityMatrix_relayMeasureChannel {P ρ : Matrix Bool Bool ℂ}
    (hHerm : P.IsHermitian) (hIdem : P * P = P) (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (relayMeasureChannel P ρ) := by
  constructor
  · exact (hρ.posSemidef.mul_mul_conjTranspose_same P).add
      (hρ.posSemidef.mul_mul_conjTranspose_same (1 - P))
  · unfold relayMeasureChannel
    have hP : Pᴴ * P = P := by rw [hHerm.eq, hIdem]
    have hQ : (1 - P)ᴴ * (1 - P) = 1 - P := by
      rw [conjTranspose_sub, conjTranspose_one, hHerm.eq, sub_mul, one_mul, mul_sub, mul_one,
        hIdem, sub_self, sub_zero]
    rw [Matrix.trace_add, Matrix.trace_mul_comm (P * ρ) Pᴴ, ← Matrix.mul_assoc, hP,
      Matrix.trace_mul_comm ((1 - P) * ρ) (1 - P)ᴴ, ← Matrix.mul_assoc, hQ,
      ← Matrix.trace_add, ← add_mul, add_sub_cancel, one_mul, hρ.trace_eq_one]

/-- Born-rule probability that the receiver obtains the wrong bit `!x` in basis `b` when the
quantum relay applies the projective measurement channel `relayMeasureChannel P` to
`bb84State b x` (`main.tex:168`). -/
noncomputable def relayErrorProb (P : Matrix Bool Bool ℂ) (b : BB84Basis) (x : Bool) : ℝ :=
  (pureState (bb84State b (!x)) * relayMeasureChannel P (pureState (bb84State b x))).trace.re

/-- Trace formula `Tr(|φ⟩⟨φ| · A |ψ⟩⟨ψ| Aᴴ) = ‖⟨φ | A | ψ⟩‖²` on `EuclideanSpace ℂ Bool`. -/
private theorem trace_pureState_mul_conj (φ ψ : EuclideanSpace ℂ Bool) (A : Matrix Bool Bool ℂ) :
    (pureState φ * (A * pureState ψ * Aᴴ)).trace =
      (((‖dotProduct (star φ.ofLp) (A *ᵥ ψ.ofLp)‖ ^ 2 : ℝ) : ℂ)) := by
  set z : ℂ := dotProduct (star φ.ofLp) (A *ᵥ ψ.ofLp)
  have h1 : (pureState φ * (A * pureState ψ * Aᴴ)).trace = z * star z := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply,
      conjTranspose_apply, z, dotProduct, mulVec, Pi.star_apply, Fintype.sum_bool,
      star_add, star_mul, star_star]
    ring
  rw [h1, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Exact formula for `relayErrorProb`: twice the squared transition amplitude `|⟨ψ⊥ | P | ψ⟩|²`. -/
theorem relayErrorProb_eq (P : Matrix Bool Bool ℂ) (b : BB84Basis) (x : Bool) :
    relayErrorProb P b x =
      2 * ‖dotProduct (star (bb84State b (!x)).ofLp) (P *ᵥ (bb84State b x).ofLp)‖ ^ 2 := by
  unfold relayErrorProb relayMeasureChannel
  rw [mul_add, Matrix.trace_add, trace_pureState_mul_conj, trace_pureState_mul_conj]
  have horth : dotProduct (star (bb84State b (!x)).ofLp) (bb84State b x).ofLp = 0 := by
    have h0 := (orthonormal_iff_ite.mp (orthonormal_bb84State b)) (!x) x
    have hne : (!x) ≠ x := by cases x <;> decide
    simp only [hne, ↓reduceIte] at h0
    rw [inner_bb84State_eq] at h0
    simpa [dotProduct, Fintype.sum_bool, add_comm] using h0
  have hsub : dotProduct (star (bb84State b (!x)).ofLp) ((1 - P) *ᵥ (bb84State b x).ofLp) =
      - dotProduct (star (bb84State b (!x)).ofLp) (P *ᵥ (bb84State b x).ofLp) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, horth, zero_sub]
  rw [hsub, norm_neg]
  simp only [Complex.add_re, Complex.ofReal_re]
  ring

/-- **Active-Relay No-Disturbance Theorem** (`main.tex:168`):
if a quantum relay performs a two-outcome projective measurement `{P, 1 - P}` that introduces zero
error on all four BB84 states, then `P = 0` or `P = 1`. Equivalently, any non-trivial projective
measurement attempted by the relay causes strictly positive QBER on at least one BB84 state and is
detectable by QKD. -/
theorem bb84_no_nontrivial_undisturbing_relay_measurement {P : Matrix Bool Bool ℂ}
    (hHerm : P.IsHermitian) (hIdem : P * P = P)
    (hZero : ∀ (b : BB84Basis) (x : Bool), relayErrorProb P b x = 0) :
    P = 0 ∨ P = 1 := by
  have hamp : ∀ (b : BB84Basis) (x : Bool),
      dotProduct (star (bb84State b (!x)).ofLp) (P *ᵥ (bb84State b x).ofLp) = 0 := by
    intro b x
    have hz := hZero b x
    rw [relayErrorProb_eq] at hz
    have hsq : ‖dotProduct (star (bb84State b (!x)).ofLp) (P *ᵥ (bb84State b x).ofLp)‖ ^ 2 = 0 :=
      by linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have h10 : P true false = 0 := by
    have hc := hamp .computational false
    simpa [dotProduct, mulVec, Fintype.sum_bool, bb84State_ofLp_false, bb84State_ofLp_true] using hc
  have h01 : P false true = 0 := by
    have h1 := congrFun (congrFun hHerm.eq false) true
    simp only [conjTranspose_apply, h10, star_zero] at h1
    exact h1.symm
  have hdiag : P false false = P true true := by
    have hh := hamp .hadamard false
    simp only [Bool.not_false, dotProduct, mulVec, Fintype.sum_bool, Pi.star_apply,
      bb84State_ofLp_false, bb84State_ofLp_true, h10, h01, zero_mul, add_zero, zero_add,
      star_neg, conj_inv_sqrt_two_complex] at hh
    have hne : ((Real.sqrt 2 : ℂ)⁻¹) ≠ 0 := by
      exact inv_ne_zero (by exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num))
    have hmul : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) ≠ 0 := mul_ne_zero hne hne
    have hfactor :
        (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) * (P false false - P true true) =
          0 := by
      linear_combination hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left hmul)
  have hsq : P false false * P false false = P false false := by
    have hid := congrFun (congrFun hIdem false) false
    simp only [Matrix.mul_apply, Fintype.sum_bool, h01, h10, mul_zero, zero_add] at hid
    exact hid
  have h0or1 : P false false = 0 ∨ P false false = 1 := by
    have : P false false * (P false false - 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp this with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rcases h0or1 with h0 | h1
  · left
    ext i j
    cases i <;> cases j <;> simp [h0, h01, h10, ← hdiag]
  · right
    ext i j
    cases i <;> cases j <;> simp [h1, h01, h10, ← hdiag]

/-- **Corollary (Undisturbing Relay Learns Nothing)** (`main.tex:168`):
any projective relay measurement causing zero error on the BB84 states assigns identical outcome
probabilities `Tr(P ρ₁) = Tr(P ρ₂)` to every pair of qubit density matrices `ρ₁, ρ₂`, learning
zero information about the transmitted quantum state. -/
theorem bb84_undisturbing_relay_learns_nothing {P : Matrix Bool Bool ℂ}
    (hHerm : P.IsHermitian) (hIdem : P * P = P)
    (hZero : ∀ (b : BB84Basis) (x : Bool), relayErrorProb P b x = 0)
    {ρ₁ ρ₂ : Matrix Bool Bool ℂ} (hρ₁ : IsDensityMatrix ρ₁) (hρ₂ : IsDensityMatrix ρ₂) :
    (P * ρ₁).trace = (P * ρ₂).trace := by
  rcases bb84_no_nontrivial_undisturbing_relay_measurement hHerm hIdem hZero with rfl | rfl
  · simp
  · simp [hρ₁.trace_eq_one, hρ₂.trace_eq_one]

/-- **Sharpness witness**: measuring in the computational basis `P = |0⟩⟨0|` is a valid projective
measurement that induces an exact `1 / 2` error probability on `|+⟩`, verifying detectability. -/
theorem bb84_computational_relay_measurement_detected :
    let P : Matrix Bool Bool ℂ := Matrix.single false false 1
    P.IsHermitian ∧ P * P = P ∧ relayErrorProb P .hadamard false = 1 / 2 := by
  intro P
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    cases i <;> cases j <;> simp [P, Matrix.single]
  · ext i j
    cases i <;> cases j <;> simp [P, Matrix.mul_apply, Matrix.single]
  · rw [relayErrorProb_eq]
    have hdot : dotProduct (star (bb84State .hadamard true).ofLp)
        (P *ᵥ (bb84State .hadamard false).ofLp) =
        ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) := by
      simp [P, dotProduct, mulVec, bb84State_ofLp_false, Matrix.single_apply]
    rw [Bool.not_false, hdot, norm_mul, norm_inv_sqrt_two_complex, ← sq, inv_sqrt_two_sq]
    norm_num

end Papers.arxiv_2405_06126
