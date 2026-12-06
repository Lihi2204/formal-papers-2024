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

public import Cslib.Probability.PMF
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2405_11608.OneTimePad
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Private Delegated Quantum Computing Protocols 1–4 (`arXiv:2405.11608v1`)

This module formalizes Protocols 1–4 and the client-resource regimes of Sections 3 and 4 of
Alejandro Mata Ali, Adriano Mauricio Lusso, and Edgar Mencia, *Full private delegated quantum
computing tailored from user to industry* (`arXiv:2405.11608v1`):

* **Protocol 1** (Protocol 1, `main.tex:186-194`): quantum random key generation by
  preparing `|+⟩ = H|0⟩` in each free slot and measuring in the computational basis
  (`protocol1_measure_eq_uniform`, `protocol1_rounds_sufficient`).
* **Protocol 2** (Protocol 2, `main.tex:180-248`): `M`-qubit universal client delegating
  an `N`-qubit circuit using `Q = ⌈N / M⌉` generation rounds, Pauli one-time pad encryption, and
  parallel server Clifford operations (`protocol2_total_qubits`, `protocol2_last_round_slots`,
  `protocol2_exec_correct`, `protocol2_memory_bound`, `protocol2_server_state_privacy`).
* **Protocol 3** (Protocol 3, `main.tex:249-296`): `M` one-qubit client devices using
  single-qubit operations, port `SWAP` permutations, decomposed `RZZ` gates, and trap multi-qubit
  gates (`protocol3_exec_correct`, `protocol3_rzz_vs_trap_indistinguishable`).
* **Section 4 user regimes** (`main.tex:297-317`): `M ≥ 2` nontrivial port permutations vs.
  impossibility of `SWAP` hiding at `M = 1` (`perm_fin_one_eq_one`), and `M` one-qubit partial
  computers using additive rotation splitting (`partialComputer_rz_split`).
* **Protocol 4** (Protocol 4, `main.tex:318-336`): `0`-qubit client with two
  non-communicating servers and a common permutation routing node (`protocol4_exec_correct`,
  `protocol4_measure_correct`, `protocol4_splitRZMod_measure_eq`,
  `protocol4_angle_privacy_server1`, `protocol4_angle_privacy_server2`,
  `protocol4_measurement_privacy`).
-/

public section

namespace Papers.arxiv_2405_11608

open Matrix Finset Cslib.Quantum Cslib.BitString Cslib.Probability
open Cslib.Crypto.Protocols.Quantum
open scoped Kronecker

/-! ### Protocol 1 (`main.tex:186-194`): Free-slot key generation -/

/-- The `f`-qubit Hadamard preparation circuit `H^{⊗ f}` acting on `f` free slots
(`main.tex:191`). -/
noncomputable def hadamardLayer (f : ℕ) : Circuit f :=
  (List.finRange f).map (placed1 Gate.hadamard)

private theorem eval_hadamard_list {f : ℕ} (L : List (Fin f)) (hnd : L.Nodup)
    (y : Fin f → Bool) :
    (Circuit.run (L.map (placed1 Gate.hadamard)) 0).ofLp y =
      if ∀ j, j ∉ L → y j = false then (((Real.sqrt 2)⁻¹ : ℝ) ^ L.length : ℂ) else 0 := by
  induction L generalizing y with
  | nil =>
    simp only [List.map_nil, Circuit.run, Circuit.eval_nil, ket_apply, List.not_mem_nil,
      not_false_eq_true, forall_const, List.length_nil, pow_zero]
    have hiff : (y = 0) ↔ (∀ j : Fin f, y j = false) := by
      constructor
      · rintro rfl j; rfl
      · intro h; ext j; exact h j
    by_cases h : ∀ j : Fin f, y j = false
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr h)),
        ite_eq_left_of_eq_true _ _ (eq_true h)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun hc => h (hiff.mp hc))),
        ite_eq_right_of_eq_false _ _ (eq_false h)]
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    have hcomm : Circuit.matrix ((a :: rest).map (placed1 Gate.hadamard)) =
        (placed1 Gate.hadamard a).matrix * Circuit.matrix (rest.map (placed1 Gate.hadamard)) := by
      simp only [List.map_cons, Circuit.matrix_cons]
      have hcomm_rest : ∀ L' : List (Fin f), a ∉ L' →
          Circuit.matrix (L'.map (placed1 Gate.hadamard)) * (placed1 Gate.hadamard a).matrix =
            (placed1 Gate.hadamard a).matrix * Circuit.matrix (L'.map (placed1 Gate.hadamard)) := by
        intro L' hL'
        induction L' with
        | nil => simp
        | cons b tl ihl =>
          have hab : a ≠ b := fun h => hL' (h ▸ List.mem_cons_self)
          have hatl : a ∉ tl := fun h => hL' (List.mem_cons_of_mem b h)
          simp only [List.map_cons, Circuit.matrix_cons, mul_assoc]
          have hdisj : (placed1 Gate.hadamard b).matrix * (placed1 Gate.hadamard a).matrix =
              (placed1 Gate.hadamard a).matrix * (placed1 Gate.hadamard b).matrix :=
            placed1_comm_of_ne hab.symm Gate.hadamard Gate.hadamard
          rw [hdisj, ← mul_assoc, ihl hatl, mul_assoc]
      exact hcomm_rest rest hnd.1
    have hrun : Circuit.run ((a :: rest).map (placed1 Gate.hadamard)) 0 =
        (placed1 Gate.hadamard a).eval (Circuit.run (rest.map (placed1 Gate.hadamard)) 0) := by
      rw [Circuit.run, Circuit.run, Circuit.eval, Circuit.eval, PlacedGate.eval, hcomm,
        unitaryEquiv_mul]
    rw [hrun, PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
    let y₀ := Function.update y a false
    have hsupp : ∀ z : Fin f → Bool, z ≠ y₀ →
        ((placed1 Gate.hadamard a).matrix : Matrix (Fin f → Bool) (Fin f → Bool) ℂ) y z *
          (Circuit.run (rest.map (placed1 Gate.hadamard)) 0).ofLp z = 0 := by
      intro z hz
      rw [placedHadamard_matrix_apply, ih hnd.2 z]
      split_ifs with h1 h2
      · exfalso; apply hz; ext j
        by_cases hja : j = a
        · subst hja; simp [y₀, h2 j hnd.1]
        · simp [y₀, hja, (h1 j hja).symm]
      · exact mul_zero _
      · exact zero_mul _
      · exact zero_mul _
    rw [Finset.sum_eq_single y₀ (fun z _ hz => hsupp z hz) (by simp),
      placedHadamard_matrix_apply, ih hnd.2 y₀]
    have hcond1 : ∀ j, j ≠ a → y j = y₀ j := fun j hj => by simp [y₀, hj]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hcond1)]
    have hcond2 : (∀ j, j ∉ rest → y₀ j = false) ↔ (∀ j, j ∉ a :: rest → y j = false) := by
      constructor
      · intro h j hj
        have hja : j ≠ a := fun hc => hj (hc ▸ List.mem_cons_self)
        have hjr : j ∉ rest := fun hc => hj (List.mem_cons_of_mem a hc)
        simpa [y₀, hja] using h j hjr
      · intro h j hj
        by_cases hja : j = a
        · subst hja; simp [y₀]
        · simp only [y₀, Function.update_of_ne hja]
          exact h j (fun hc => (List.mem_cons.mp hc).elim hja hj)
    have hy0a : y₀ a = false := Function.update_self a false y
    rw [hy0a, Bool.and_false]
    simp only [signVal, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_one, one_mul,
      List.length_cons, pow_succ]
    by_cases h : ∀ j, j ∉ a :: rest → y j = false
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hcond2.mpr h)),
        ite_eq_left_of_eq_true _ _ (eq_true h)]
      push_cast; ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun hc => h (hcond2.mp hc))),
        ite_eq_right_of_eq_false _ _ (eq_false h), mul_zero]

/-- **Protocol 1 (`main.tex:186-194`)**: preparing `|+⟩ = H|0⟩` in `f` free
slots and measuring in the computational basis produces the exact uniform distribution on
`Fin f → Bool` (every `f`-bit key has probability `2^{-f}`). -/
theorem protocol1_measure_eq_uniform (f : ℕ) :
    Circuit.measure (hadamardLayer f) 0 = PMF.uniformOfFintype (Fin f → Bool) := by
  ext y
  rw [Circuit.measure_apply, PMF.uniformOfFintype_apply, hadamardLayer,
    eval_hadamard_list (List.finRange f) (List.nodup_finRange f) y]
  have htriv : ∀ j : Fin f, j ∉ List.finRange f → y j = false :=
    fun j hj => absurd (List.mem_finRange j) hj
  rw [ite_eq_left_of_eq_true _ _ (eq_true htriv), List.length_finRange,
    norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), ← pow_mul, mul_comm f 2, pow_mul,
    inv_pow, Real.sq_sqrt (by norm_num), Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  rw [inv_pow, ENNReal.ofReal_inv_of_pos (by positivity)]
  simp [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]

/-- **Protocol 1 round count (`main.tex:192`)**: with `f > 0` free slots per round,
`⌈ℓ / f⌉ = (ℓ + f - 1) / f` is the minimal number of rounds producing at least `ℓ` key bits. -/
theorem protocol1_rounds_sufficient {f : ℕ} (hf : 0 < f) (ℓ : ℕ) :
    ℓ ≤ ((ℓ + f - 1) / f) * f ∧ ∀ r : ℕ, ℓ ≤ r * f → (ℓ + f - 1) / f ≤ r := by
  constructor
  · have hdiv := Nat.div_add_mod (ℓ + f - 1) f
    have hlt := Nat.mod_lt (ℓ + f - 1) hf
    rw [mul_comm] at hdiv
    omega
  · intro r hr
    exact (Nat.div_le_iff_le_mul_add_pred hf).mpr (by rw [mul_comm]; omega)

/-! ### Protocol 2 (`main.tex:180-248`): Round-partition arithmetic -/

/-- Number of generation rounds `Q = ⌈N / M⌉` (`main.tex:198`). -/
def numRounds (N M : ℕ) : ℕ :=
  (N + M - 1) / M

/-- Defining equation for `numRounds`. -/
theorem numRounds_def (N M : ℕ) : numRounds N M = (N + M - 1) / M := by rfl

/-- Size `N - (Q - 1) M` of the last qubit generation group (`main.tex:200`). -/
def lastGroupSize (N M : ℕ) : ℕ :=
  N - (numRounds N M - 1) * M

/-- Defining equation for `lastGroupSize`. -/
theorem lastGroupSize_def (N M : ℕ) :
    lastGroupSize N M = N - (numRounds N M - 1) * M := by rfl

/-- For `N > 0` and `M > 0`, `Q = ⌈N / M⌉ ≥ 1`. -/
theorem numRounds_pos {N M : ℕ} (hN : 0 < N) (hM : 0 < M) : 1 ≤ numRounds N M := by
  rw [numRounds, Nat.le_div_iff_mul_le hM]
  omega

/-- Exact ceiling bounds `(Q - 1) M < N ≤ Q M` (`main.tex:198-200`). -/
theorem protocol2_round_bounds {N M : ℕ} (hN : 0 < N) (hM : 0 < M) :
    (numRounds N M - 1) * M < N ∧ N ≤ numRounds N M * M := by
  have hQ : 1 ≤ numRounds N M := numRounds_pos hN hM
  have hdiv := Nat.div_add_mod (N + M - 1) M
  have hlt := Nat.mod_lt (N + M - 1) hM
  change M * numRounds N M + (N + M - 1) % M = N + M - 1 at hdiv
  rw [mul_comm] at hdiv
  have hmul : (numRounds N M - 1) * M + M = numRounds N M * M := by
    calc
      (numRounds N M - 1) * M + M = (numRounds N M - 1 + 1) * M := by rw [Nat.add_mul, one_mul]
      _ = numRounds N M * M := by rw [Nat.sub_add_cancel hQ]
  omega

/-- Last group size bounds `1 ≤ N - (Q - 1) M ≤ M` (`main.tex:200`). -/
theorem protocol2_lastGroupSize_bounds {N M : ℕ} (hN : 0 < N) (hM : 0 < M) :
    1 ≤ lastGroupSize N M ∧ lastGroupSize N M ≤ M := by
  have ⟨h1, h2⟩ := protocol2_round_bounds hN hM
  have hQ := numRounds_pos hN hM
  have hmul : (numRounds N M - 1) * M + M = numRounds N M * M := by
    calc
      (numRounds N M - 1) * M + M = (numRounds N M - 1 + 1) * M := by rw [Nat.add_mul, one_mul]
      _ = numRounds N M * M := by rw [Nat.sub_add_cancel hQ]
  rw [lastGroupSize]
  omega

/-- Total generated qubits across all `Q` rounds equal `N`:
`(Q - 1) M + (N - (Q - 1) M) = N` (`main.tex:198-200, 217-228`). -/
theorem protocol2_total_qubits {N M : ℕ} (hN : 0 < N) (hM : 0 < M) :
    (numRounds N M - 1) * M + lastGroupSize N M = N := by
  have ⟨h1, _⟩ := protocol2_round_bounds hN hM
  rw [lastGroupSize]
  omega

/-- **Last-round slot conservation (`main.tex:200, 229`)**: retaining `P` qubits from the previous
round (`P + lastGroupSize N M ≤ M`), generating the last `N - (Q - 1) M` qubits, and requesting
`Q M - N - P` qubits from the server fills all `M` client slots exactly. -/
theorem protocol2_last_round_slots {N M P : ℕ} (hN : 0 < N) (hM : 0 < M)
    (hP : P + lastGroupSize N M ≤ M) :
    P ≤ numRounds N M * M - N ∧
      P + lastGroupSize N M + (numRounds N M * M - N - P) = M := by
  have ⟨h1, h2⟩ := protocol2_round_bounds hN hM
  have hQ := numRounds_pos hN hM
  have hmul : (numRounds N M - 1) * M + M = numRounds N M * M := by
    calc
      (numRounds N M - 1) * M + M = (numRounds N M - 1 + 1) * M := by rw [Nat.add_mul, one_mul]
      _ = numRounds N M * M := by rw [Nat.sub_add_cancel hQ]
  rw [lastGroupSize] at hP ⊢
  omega

/-! ### Unified Execution Semantics for Protocols 2 and 3 (`main.tex:210-295`) -/

/-- Public Clifford operations executed by the external server on OTP-encrypted qubits with exact
Pauli-key update rules (`main.tex:170, 185, 223, 229, 237, 274, 287`). -/
inductive ServerClifford (N : ℕ) where
  /-- Pauli `X` on wire `i`. -/
  | not (i : Fin N)
  /-- Pauli `Z` on wire `i`. -/
  | pauliZ (i : Fin N)
  /-- Hadamard `H` on wire `i`. -/
  | hadamard (i : Fin N)
  /-- Phase gate `S` on wire `i`. -/
  | phaseS (i : Fin N)
  /-- Two-qubit `CNOT` on distinct wires `(c, t)`. -/
  | cnot {c t : Fin N} (hct : c ≠ t)
  /-- Two-qubit `CZ` on distinct wires `(u, v)`. -/
  | cz {u v : Fin N} (huv : u ≠ v)
  /-- Two-qubit `SWAP` on distinct wires `(u, v)`. -/
  | swap {u v : Fin N} (huv : u ≠ v)

/-- The placed quantum gate corresponding to a `ServerClifford` operation. -/
noncomputable def ServerClifford.toPlacedGate {N : ℕ} : ServerClifford N → PlacedGate N
  | .not i => placed1 Gate.not i
  | .pauliZ i => placed1 Gate.pauliZ i
  | .hadamard i => placed1 Gate.hadamard i
  | .phaseS i => placed1 Papers.arxiv_2405_11608.phaseS i
  | .cnot hct => placed2 Gate.cnot hct
  | .cz huv => placed2 Papers.arxiv_2405_11608.cz huv
  | .swap huv => placed2 Papers.arxiv_2405_11608.swap huv

/-- The finite set of physical wires touched by a `ServerClifford` operation. -/
def ServerClifford.wires {N : ℕ} : ServerClifford N → Finset (Fin N)
  | .not i => {i}
  | .pauliZ i => {i}
  | .hadamard i => {i}
  | .phaseS i => {i}
  | .cnot (c := c) (t := t) _ => {c, t}
  | .cz (u := u) (v := v) _ => {u, v}
  | .swap (u := u) (v := v) _ => {u, v}

/-- `toPlacedGate` of `ServerClifford.cnot`. -/
@[simp] theorem ServerClifford.toPlacedGate_cnot {N : ℕ} {c t : Fin N} (hct : c ≠ t) :
    (ServerClifford.cnot hct).toPlacedGate = placed2 Gate.cnot hct := by rfl

/-- `wires` of `ServerClifford.cnot`. -/
@[simp] theorem ServerClifford.wires_cnot {N : ℕ} {c t : Fin N} (hct : c ≠ t) :
    (ServerClifford.cnot hct).wires = {c, t} := by rfl

/-- Exact Pauli-OTP key update tracked classically by the client after the server applies `op`. -/
def ServerClifford.updateKey {N : ℕ} : ServerClifford N → OTPKey N → OTPKey N
  | .not _, k => k
  | .pauliZ _, k => k
  | .hadamard i, (a, b) => (Function.update a i (b i), Function.update b i (a i))
  | .phaseS i, (a, b) => (a, Function.update b i (xor (b i) (a i)))
  | .cnot (c := c) (t := t) _, (a, b) =>
      (Function.update a t (xor (a t) (a c)), Function.update b c (xor (b c) (b t)))
  | .cz (u := u) (v := v) _, (a, b) =>
      (a, Function.update (Function.update b u (xor (b u) (a v))) v (xor (b v) (a u)))
  | .swap (u := u) (v := v) _, (a, b) => (a ∘ (Equiv.swap u v).symm, b ∘ (Equiv.swap u v).symm)

/-- Every `ServerClifford` operation commutes through `OneTimePad.encrypt` via `updateKey`. -/
theorem ServerClifford.conj_encrypt {N : ℕ} (op : ServerClifford N) (k : OTPKey N)
    (ρ : OneTimePad.Op (Fin N)) :
    (op.toPlacedGate.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) *
        OneTimePad.encrypt k ρ *
        (op.toPlacedGate.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ =
      OneTimePad.encrypt (op.updateKey k)
        ((op.toPlacedGate.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) * ρ *
          (op.toPlacedGate.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ) := by
  rcases k with ⟨a, b⟩
  cases op with
  | not i => exact conj_encrypt_placedNot i a b ρ
  | pauliZ i => exact conj_encrypt_placedPauliZ i a b ρ
  | hadamard i => exact conj_encrypt_placedHadamard i a b ρ
  | phaseS i => exact conj_encrypt_placedPhaseS i a b ρ
  | cnot hct => exact conj_encrypt_placedCNOT hct a b ρ
  | cz huv => exact conj_encrypt_placedCZ huv a b ρ
  | swap huv =>
    dsimp only [ServerClifford.toPlacedGate, ServerClifford.updateKey]
    rw [placedSwap_eq_wirePerm huv]
    exact conj_encrypt_wirePerm (Equiv.swap _ _) a b ρ

/-- If `op.wires` is disjoint from a set `C`, then `op.updateKey` leaves zero keys on `C` zero. -/
theorem ServerClifford.updateKey_zero_on {N : ℕ} (op : ServerClifford N) {C : Finset (Fin N)}
    (hdisj : Disjoint op.wires C) {k : OTPKey N}
    (hzero : ∀ j ∈ C, k.1 j = false ∧ k.2 j = false) :
    ∀ j ∈ C, (op.updateKey k).1 j = false ∧ (op.updateKey k).2 j = false := by
  rcases k with ⟨a, b⟩
  intro j hj
  cases op with
  | not _ => exact hzero j hj
  | pauliZ _ => exact hzero j hj
  | hadamard i =>
    have hji : j ≠ i := fun h => Finset.disjoint_left.mp hdisj (Finset.mem_singleton.mpr h) hj
    simpa [ServerClifford.updateKey, hji] using hzero j hj
  | phaseS i =>
    have hji : j ≠ i := fun h => Finset.disjoint_left.mp hdisj (Finset.mem_singleton.mpr h) hj
    simpa [ServerClifford.updateKey, hji] using hzero j hj
  | @cnot c t hct =>
    have hjc : j ≠ c := fun h =>
      Finset.disjoint_left.mp hdisj (by simp [ServerClifford.wires, h]) hj
    have hjt : j ≠ t := fun h =>
      Finset.disjoint_left.mp hdisj (by simp [ServerClifford.wires, h]) hj
    simpa [ServerClifford.updateKey, hjc, hjt] using hzero j hj
  | @cz u v huv =>
    have hju : j ≠ u := fun h =>
      Finset.disjoint_left.mp hdisj (by simp [ServerClifford.wires, h]) hj
    have hjv : j ≠ v := fun h =>
      Finset.disjoint_left.mp hdisj (by simp [ServerClifford.wires, h]) hj
    simpa [ServerClifford.updateKey, hju, hjv] using hzero j hj
  | @swap u v huv =>
    have hju : j ≠ u := fun h =>
      Finset.disjoint_left.mp hdisj (by simp [ServerClifford.wires, h]) hj
    have hjv : j ≠ v := fun h =>
      Finset.disjoint_left.mp hdisj (by simp [ServerClifford.wires, h]) hj
    simp only [ServerClifford.updateKey, Function.comp_apply, Equiv.symm_swap,
      Equiv.swap_apply_of_ne_of_ne hju hjv]
    exact hzero j hj

/-- Restrict an OTP key `(a, b)` to a finite subset of wires `S`, setting all bits outside `S` to
`false`. -/
def restrictKey {N : ℕ} (S : Finset (Fin N)) (k : OTPKey N) : OTPKey N :=
  (fun j => if j ∈ S then k.1 j else false, fun j => if j ∈ S then k.2 j else false)

/-- Outside `S`, both components of `restrictKey S k` vanish. -/
theorem restrictKey_off {N : ℕ} (S : Finset (Fin N)) (k : OTPKey N) :
    ∀ j, j ∉ S → (restrictKey S k).1 j = false ∧ (restrictKey S k).2 j = false := by
  intro j hj
  simp [restrictKey, hj]

/-- Zero out an OTP key on a finite subset of wires `S`. -/
def clearKey {N : ℕ} (S : Finset (Fin N)) (k : OTPKey N) : OTPKey N :=
  (fun j => if j ∈ S then false else k.1 j, fun j => if j ∈ S then false else k.2 j)

private theorem restrictKey_add_clearKey {N : ℕ} (S : Finset (Fin N)) (k : OTPKey N) :
    (restrictKey S k).1 + (clearKey S k).1 = k.1 ∧
      (restrictKey S k).2 + (clearKey S k).2 = k.2 := by
  constructor <;> ext j <;> rw [Pi.add_apply] <;> by_cases hj : j ∈ S <;>
    simp only [restrictKey, clearKey, hj, ↓reduceIte]
  · change xor (k.1 j) false = k.1 j; simp
  · change xor false (k.1 j) = k.1 j; simp
  · change xor (k.2 j) false = k.2 j; simp
  · change xor false (k.2 j) = k.2 j; simp

private theorem clearKey_eq_add_restrictKey {N : ℕ} (S : Finset (Fin N)) (k : OTPKey N) :
    (restrictKey S k).1 + k.1 = (clearKey S k).1 ∧
      (restrictKey S k).2 + k.2 = (clearKey S k).2 := by
  constructor <;> ext j <;> rw [Pi.add_apply] <;> by_cases hj : j ∈ S <;>
    simp only [restrictKey, clearKey, hj, ↓reduceIte]
  · change xor (k.1 j) (k.1 j) = false; cases k.1 j <;> rfl
  · change xor false (k.1 j) = k.1 j; simp
  · change xor (k.2 j) (k.2 j) = false; cases k.2 j <;> rfl
  · change xor false (k.2 j) = k.2 j; simp

/-- An atomic communication/computation step of Protocols 2 and 3 (`main.tex:210-293`). -/
inductive DelegatedStep (N : ℕ) where
  /-- Client applies a gate `g` locally to qubits stored in its `M`-qubit memory. -/
  | clientGate (g : PlacedGate N)
  /-- Client applies a port permutation (`SWAP`s) `σ` on qubits stored in its memory
  (Protocol 3, `main.tex:256, 286`). -/
  | clientPerm (σ : Equiv.Perm (Fin N))
  /-- Client encrypts qubits `S` with fresh key `freshKey` and sends them to the server. -/
  | sendToServer (S : Finset (Fin N)) (freshKey : OTPKey N)
  /-- Client requests qubits `R` from the server and decrypts them with its stored key. -/
  | requestFromServer (R : Finset (Fin N))
  /-- Server applies a public Clifford operation `op` to encrypted qubits in server storage. -/
  | serverGate (op : ServerClifford N)

/-- Runtime configuration of a Protocol 2 / Protocol 3 execution on `N` qubits. -/
structure DelegatedState (N : ℕ) where
  /-- Physical wires currently residing on the client device (unencrypted). -/
  clientQubits : Finset (Fin N)
  /-- Current Pauli-OTP key encrypting all server-held qubits (zero on `clientQubits`). -/
  key : OTPKey N
  /-- Current logical-to-physical wire permutation tracked by the client. -/
  perm : Equiv.Perm (Fin N)
  /-- Current physical `N`-qubit density matrix across client + server. -/
  physRho : OneTimePad.Op (Fin N)

/-- Initial state before execution: all qubits unencrypted at client subset `initClient`
(or empty before generation), identity permutation, initial density matrix `ρ₀`. -/
def DelegatedState.init {N : ℕ} (initClient : Finset (Fin N))
    (ρ₀ : OneTimePad.Op (Fin N)) : DelegatedState N :=
  ⟨initClient, (0, 0), 1, ρ₀⟩

/-- Initial client qubit set of `DelegatedState.init`. -/
@[simp] theorem DelegatedState.init_clientQubits {N : ℕ} (initClient : Finset (Fin N))
    (ρ₀ : OneTimePad.Op (Fin N)) :
    (DelegatedState.init initClient ρ₀).clientQubits = initClient := by rfl

/-- Initial wire permutation of `DelegatedState.init`. -/
@[simp] theorem DelegatedState.init_perm {N : ℕ} (initClient : Finset (Fin N))
    (ρ₀ : OneTimePad.Op (Fin N)) :
    (DelegatedState.init initClient ρ₀).perm = 1 := by rfl

/-- Validity predicate for a single Protocol 2 step under client memory limit `M`. -/
def IsValidStep {N : ℕ} (M : ℕ) (st : DelegatedState N) : DelegatedStep N → Prop
  | .clientGate g => ∀ i : Fin g.arity, g.wires i ∈ st.clientQubits
  | .clientPerm σ => ∀ j : Fin N, σ j ≠ j → j ∈ st.clientQubits
  | .sendToServer S freshKey =>
      S ⊆ st.clientQubits ∧ ∀ j, j ∉ S → freshKey.1 j = false ∧ freshKey.2 j = false
  | .requestFromServer R =>
      Disjoint R st.clientQubits ∧ (st.clientQubits ∪ R).card ≤ M
  | .serverGate op => Disjoint op.wires st.clientQubits

/-- Validity characterization for a `clientGate` step. -/
theorem isValidStep_clientGate {N : ℕ} (M : ℕ) (st : DelegatedState N) (g : PlacedGate N) :
    IsValidStep M st (.clientGate g) ↔ ∀ i : Fin g.arity, g.wires i ∈ st.clientQubits := by rfl

/-- Validity characterization for a `clientPerm` step. -/
theorem isValidStep_clientPerm {N : ℕ} (M : ℕ) (st : DelegatedState N) (σ : Equiv.Perm (Fin N)) :
    IsValidStep M st (.clientPerm σ) ↔ ∀ j : Fin N, σ j ≠ j → j ∈ st.clientQubits := by rfl

/-- Validity characterization for a `sendToServer` step. -/
theorem isValidStep_sendToServer {N : ℕ} (M : ℕ) (st : DelegatedState N) (S : Finset (Fin N))
    (freshKey : OTPKey N) :
    IsValidStep M st (.sendToServer S freshKey) ↔
      S ⊆ st.clientQubits ∧ ∀ j, j ∉ S → freshKey.1 j = false ∧ freshKey.2 j = false := by rfl

/-- Validity characterization for a `requestFromServer` step. -/
theorem isValidStep_requestFromServer {N : ℕ} (M : ℕ) (st : DelegatedState N) (R : Finset (Fin N)) :
    IsValidStep M st (.requestFromServer R) ↔
      Disjoint R st.clientQubits ∧ (st.clientQubits ∪ R).card ≤ M := by rfl

/-- Validity characterization for a `serverGate` step. -/
theorem isValidStep_serverGate {N : ℕ} (M : ℕ) (st : DelegatedState N) (op : ServerClifford N) :
    IsValidStep M st (.serverGate op) ↔ Disjoint op.wires st.clientQubits := by rfl

/-- Execute one atomic step of Protocols 2 / 3 on `st`. -/
noncomputable def stepDelegated {N : ℕ} (st : DelegatedState N) :
    DelegatedStep N → DelegatedState N
  | .clientGate g =>
      ⟨st.clientQubits, st.key, st.perm,
        (g.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) * st.physRho *
          (g.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ⟩
  | .clientPerm σ =>
      ⟨st.clientQubits, st.key, σ * st.perm,
        (wirePerm σ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) * st.physRho *
          (wirePerm σ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ⟩
  | .sendToServer S freshKey =>
      ⟨st.clientQubits \ S, (freshKey.1 + st.key.1, freshKey.2 + st.key.2), st.perm,
        OneTimePad.encrypt freshKey st.physRho⟩
  | .requestFromServer R =>
      ⟨st.clientQubits ∪ R, clearKey R st.key, st.perm,
        OneTimePad.encrypt (restrictKey R st.key) st.physRho⟩
  | .serverGate op =>
      ⟨st.clientQubits, op.updateKey st.key, st.perm,
        (op.toPlacedGate.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) * st.physRho *
          (op.toPlacedGate.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ⟩

/-- Client qubit set after a `clientGate` step. -/
@[simp] theorem stepDelegated_clientQubits_clientGate {N : ℕ} (st : DelegatedState N)
    (g : PlacedGate N) : (stepDelegated st (.clientGate g)).clientQubits = st.clientQubits := by rfl

/-- Client qubit set after a `clientPerm` step. -/
@[simp] theorem stepDelegated_clientQubits_clientPerm {N : ℕ} (st : DelegatedState N)
    (σ : Equiv.Perm (Fin N)) :
    (stepDelegated st (.clientPerm σ)).clientQubits = st.clientQubits := by rfl

/-- Client qubit set after a `sendToServer` step. -/
@[simp] theorem stepDelegated_clientQubits_sendToServer {N : ℕ} (st : DelegatedState N)
    (S : Finset (Fin N)) (k : OTPKey N) :
    (stepDelegated st (.sendToServer S k)).clientQubits = st.clientQubits \ S := by rfl

/-- Client qubit set after a `requestFromServer` step. -/
@[simp] theorem stepDelegated_clientQubits_requestFromServer {N : ℕ} (st : DelegatedState N)
    (R : Finset (Fin N)) :
    (stepDelegated st (.requestFromServer R)).clientQubits = st.clientQubits ∪ R := by rfl

/-- Client qubit set after a `serverGate` step. -/
@[simp] theorem stepDelegated_clientQubits_serverGate {N : ℕ} (st : DelegatedState N)
    (op : ServerClifford N) :
    (stepDelegated st (.serverGate op)).clientQubits = st.clientQubits := by rfl

/-- Wire permutation after a `clientGate` step. -/
@[simp] theorem stepDelegated_perm_clientGate {N : ℕ} (st : DelegatedState N)
    (g : PlacedGate N) : (stepDelegated st (.clientGate g)).perm = st.perm := by rfl

/-- Wire permutation after a `clientPerm` step. -/
@[simp] theorem stepDelegated_perm_clientPerm {N : ℕ} (st : DelegatedState N)
    (σ : Equiv.Perm (Fin N)) :
    (stepDelegated st (.clientPerm σ)).perm = σ * st.perm := by rfl

/-- Wire permutation after a `sendToServer` step. -/
@[simp] theorem stepDelegated_perm_sendToServer {N : ℕ} (st : DelegatedState N)
    (S : Finset (Fin N)) (k : OTPKey N) :
    (stepDelegated st (.sendToServer S k)).perm = st.perm := by rfl

/-- Wire permutation after a `requestFromServer` step. -/
@[simp] theorem stepDelegated_perm_requestFromServer {N : ℕ} (st : DelegatedState N)
    (R : Finset (Fin N)) :
    (stepDelegated st (.requestFromServer R)).perm = st.perm := by rfl

/-- Wire permutation after a `serverGate` step. -/
@[simp] theorem stepDelegated_perm_serverGate {N : ℕ} (st : DelegatedState N)
    (op : ServerClifford N) :
    (stepDelegated st (.serverGate op)).perm = st.perm := by rfl

/-- Execute a full schedule of delegated steps. -/
noncomputable def runDelegated {N : ℕ} (st : DelegatedState N) :
    List (DelegatedStep N) → DelegatedState N
  | [] => st
  | s :: rest => runDelegated (stepDelegated st s) rest

/-- Running the empty delegated schedule returns `st`. -/
@[simp] theorem runDelegated_nil {N : ℕ} (st : DelegatedState N) :
    runDelegated st [] = st := by rfl

/-- Running a non-empty delegated schedule steps the head and recurses. -/
@[simp] theorem runDelegated_cons {N : ℕ} (st : DelegatedState N) (s : DelegatedStep N)
    (rest : List (DelegatedStep N)) :
    runDelegated st (s :: rest) = runDelegated (stepDelegated st s) rest := by rfl

/-- Validity of a full schedule under client memory limit `M`. -/
def IsValidSchedule {N : ℕ} (M : ℕ) : DelegatedState N → List (DelegatedStep N) → Prop
  | st, [] => st.clientQubits.card ≤ M
  | st, s :: rest =>
      st.clientQubits.card ≤ M ∧ IsValidStep M st s ∧
        IsValidSchedule M (stepDelegated st s) rest

/-- Validity of the empty schedule under client memory limit `M`. -/
@[simp] theorem isValidSchedule_nil {N : ℕ} (M : ℕ) (st : DelegatedState N) :
    IsValidSchedule M st [] ↔ st.clientQubits.card ≤ M := by rfl

/-- Validity of a cons schedule under client memory limit `M`. -/
theorem isValidSchedule_cons {N : ℕ} (M : ℕ) (st : DelegatedState N) (s : DelegatedStep N)
    (rest : List (DelegatedStep N)) :
    IsValidSchedule M st (s :: rest) ↔
      st.clientQubits.card ≤ M ∧ IsValidStep M st s ∧
        IsValidSchedule M (stepDelegated st s) rest := by rfl

/-- Additional Protocol 3 restriction (`main.tex:250, 261-293`): every local client gate is
strictly a 1-qubit gate (`g.arity = 1`). -/
def IsProtocol3Step {N : ℕ} : DelegatedStep N → Prop
  | .clientGate g => g.arity = 1
  | _ => True

/-- Protocol 3 step predicate on `clientGate`. -/
@[simp] theorem isProtocol3Step_clientGate {N : ℕ} (g : PlacedGate N) :
    IsProtocol3Step (.clientGate g) ↔ g.arity = 1 := by rfl

/-- Protocol 3 step predicate on `clientPerm`. -/
@[simp] theorem isProtocol3Step_clientPerm {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    IsProtocol3Step (.clientPerm σ) := by trivial

/-- Protocol 3 step predicate on `sendToServer`. -/
@[simp] theorem isProtocol3Step_sendToServer {N : ℕ} (S : Finset (Fin N)) (k : OTPKey N) :
    IsProtocol3Step (.sendToServer S k) := by trivial

/-- Protocol 3 step predicate on `requestFromServer`. -/
@[simp] theorem isProtocol3Step_requestFromServer {N : ℕ} (R : Finset (Fin N)) :
    IsProtocol3Step (.requestFromServer R) := by trivial

/-- Protocol 3 step predicate on `serverGate`. -/
@[simp] theorem isProtocol3Step_serverGate {N : ℕ} (op : ServerClifford N) :
    IsProtocol3Step (.serverGate op) := by trivial

/-- A Protocol 3 schedule is a valid schedule where all client gates are 1-qubit gates. -/
def IsProtocol3Schedule {N : ℕ} (M : ℕ) (st : DelegatedState N)
    (sched : List (DelegatedStep N)) : Prop :=
  IsValidSchedule M st sched ∧ ∀ s ∈ sched, IsProtocol3Step s

/-- Construct an `IsProtocol3Schedule` from schedule validity and the 1-qubit gate invariant. -/
theorem isProtocol3Schedule_mk {N : ℕ} {M : ℕ} {st : DelegatedState N}
    {sched : List (DelegatedStep N)} (hvalid : IsValidSchedule M st sched)
    (hp3 : ∀ s ∈ sched, IsProtocol3Step s) : IsProtocol3Schedule M st sched :=
  ⟨hvalid, hp3⟩

/-- A Protocol 2 schedule (without wire permutations) uses no `clientPerm` steps. -/
def IsProtocol2Step {N : ℕ} : DelegatedStep N → Prop
  | .clientPerm _ => False
  | _ => True

/-- `clientGate` is a Protocol 2 step. -/
@[simp] theorem isProtocol2Step_clientGate {N : ℕ} (g : PlacedGate N) :
    IsProtocol2Step (.clientGate g) := by trivial

/-- `sendToServer` is a Protocol 2 step. -/
@[simp] theorem isProtocol2Step_sendToServer {N : ℕ} (S : Finset (Fin N)) (k : OTPKey N) :
    IsProtocol2Step (.sendToServer S k) := by trivial

/-- `requestFromServer` is a Protocol 2 step. -/
@[simp] theorem isProtocol2Step_requestFromServer {N : ℕ} (R : Finset (Fin N)) :
    IsProtocol2Step (.requestFromServer R) := by trivial

/-- `serverGate` is a Protocol 2 step. -/
@[simp] theorem isProtocol2Step_serverGate {N : ℕ} (op : ServerClifford N) :
    IsProtocol2Step (.serverGate op) := by trivial

/-- The ideal logical circuit compiled from a delegated schedule, unpermuting every physical gate
through the client's tracked wire permutation `perm`. -/
noncomputable def idealCircuitAux {N : ℕ} (perm : Equiv.Perm (Fin N)) :
    List (DelegatedStep N) → Circuit N
  | [] => []
  | .clientGate g :: rest => g.mapWires perm⁻¹.toEmbedding :: idealCircuitAux perm rest
  | .clientPerm σ :: rest => idealCircuitAux (σ * perm) rest
  | .sendToServer _ _ :: rest => idealCircuitAux perm rest
  | .requestFromServer _ :: rest => idealCircuitAux perm rest
  | .serverGate op :: rest =>
      op.toPlacedGate.mapWires perm⁻¹.toEmbedding :: idealCircuitAux perm rest

/-- `idealCircuitAux` on the empty schedule. -/
@[simp] theorem idealCircuitAux_nil {N : ℕ} (perm : Equiv.Perm (Fin N)) :
    idealCircuitAux perm [] = [] := by rfl

/-- `idealCircuitAux` on a `clientGate` step. -/
@[simp] theorem idealCircuitAux_clientGate {N : ℕ} (perm : Equiv.Perm (Fin N)) (g : PlacedGate N)
    (rest : List (DelegatedStep N)) :
    idealCircuitAux perm (.clientGate g :: rest) =
      g.mapWires perm⁻¹.toEmbedding :: idealCircuitAux perm rest := by rfl

/-- `idealCircuitAux` on a `clientPerm` step. -/
@[simp] theorem idealCircuitAux_clientPerm {N : ℕ} (perm : Equiv.Perm (Fin N))
    (σ : Equiv.Perm (Fin N)) (rest : List (DelegatedStep N)) :
    idealCircuitAux perm (.clientPerm σ :: rest) = idealCircuitAux (σ * perm) rest := by rfl

/-- `idealCircuitAux` on a `sendToServer` step. -/
@[simp] theorem idealCircuitAux_sendToServer {N : ℕ} (perm : Equiv.Perm (Fin N))
    (S : Finset (Fin N)) (k : OTPKey N) (rest : List (DelegatedStep N)) :
    idealCircuitAux perm (.sendToServer S k :: rest) = idealCircuitAux perm rest := by rfl

/-- `idealCircuitAux` on a `requestFromServer` step. -/
@[simp] theorem idealCircuitAux_requestFromServer {N : ℕ} (perm : Equiv.Perm (Fin N))
    (R : Finset (Fin N)) (rest : List (DelegatedStep N)) :
    idealCircuitAux perm (.requestFromServer R :: rest) = idealCircuitAux perm rest := by rfl

/-- `idealCircuitAux` on a `serverGate` step. -/
@[simp] theorem idealCircuitAux_serverGate {N : ℕ} (perm : Equiv.Perm (Fin N))
    (op : ServerClifford N) (rest : List (DelegatedStep N)) :
    idealCircuitAux perm (.serverGate op :: rest) =
      op.toPlacedGate.mapWires perm⁻¹.toEmbedding :: idealCircuitAux perm rest := by rfl

/-- The ideal logical circuit of a schedule started from the identity permutation. -/
noncomputable def idealCircuit {N : ℕ} (sched : List (DelegatedStep N)) : Circuit N :=
  idealCircuitAux 1 sched

/-- Characterization of `idealCircuit` as `idealCircuitAux 1`. -/
@[simp] theorem idealCircuit_eq {N : ℕ} (sched : List (DelegatedStep N)) :
    idealCircuit sched = idealCircuitAux 1 sched := by rfl

/-- **Client memory bound (`main.tex:181, 213, 250`)**: at the end (and every intermediate step) of
any valid schedule under memory limit `M`, the client holds at most `M` qubits. -/
theorem protocol2_memory_bound {N : ℕ} {M : ℕ} {st : DelegatedState N}
    {sched : List (DelegatedStep N)} (hvalid : IsValidSchedule M st sched) :
    (runDelegated st sched).clientQubits.card ≤ M := by
  induction sched generalizing st with
  | nil => exact hvalid
  | cons s rest ih => exact ih hvalid.2.2

private noncomputable def stepIdealUnitary {N : ℕ} (perm : Equiv.Perm (Fin N)) :
    DelegatedStep N → unitaryGroup (Fin N → Bool) ℂ
  | .clientGate g => (g.mapWires perm⁻¹.toEmbedding).matrix
  | .clientPerm _ => 1
  | .sendToServer _ _ => 1
  | .requestFromServer _ => 1
  | .serverGate op => (op.toPlacedGate.mapWires perm⁻¹.toEmbedding).matrix

private theorem placedGate_conj_perm_op {N : ℕ} (g : PlacedGate N) (p : Equiv.Perm (Fin N))
    (U : unitaryGroup (Fin N → Bool) ℂ) (ρ₀ : OneTimePad.Op (Fin N)) :
    (g.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) *
        (((wirePerm p * U : unitaryGroup (Fin N → Bool) ℂ) :
            Matrix (Fin N → Bool) (Fin N → Bool) ℂ) * ρ₀ *
          ((wirePerm p * U : unitaryGroup (Fin N → Bool) ℂ) :
            Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ) *
        (g.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ =
      ((wirePerm p * ((g.mapWires p⁻¹.toEmbedding).matrix * U) :
          unitaryGroup (Fin N → Bool) ℂ) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) * ρ₀ *
        ((wirePerm p * ((g.mapWires p⁻¹.toEmbedding).matrix * U) :
          unitaryGroup (Fin N → Bool) ℂ) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ := by
  have hconj := wirePerm_conj_placedGate p⁻¹ g
  rw [← wirePerm_inv, inv_inv] at hconj
  have hmul : g.matrix * (wirePerm p * U) =
      wirePerm p * ((g.mapWires p⁻¹.toEmbedding).matrix * U) := by
    calc
      g.matrix * (wirePerm p * U)
        = (wirePerm p * (wirePerm p)⁻¹) * g.matrix * wirePerm p * U := by
          rw [mul_inv_cancel, one_mul, mul_assoc]
      _ = wirePerm p * ((wirePerm p)⁻¹ * g.matrix * wirePerm p) * U := by
          simp only [mul_assoc]
      _ = wirePerm p * ((g.mapWires p⁻¹.toEmbedding).matrix * U) := by
          rw [hconj, mul_assoc]
  have hmulM : (g.matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) *
      ((wirePerm p * U : unitaryGroup (Fin N → Bool) ℂ) :
        Matrix (Fin N → Bool) (Fin N → Bool) ℂ) =
      ((wirePerm p * ((g.mapWires p⁻¹.toEmbedding).matrix * U) :
        unitaryGroup (Fin N → Bool) ℂ) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) := by
    rw [← Submonoid.coe_mul, hmul]
  rw [← hmulM, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private theorem stepDelegated_invariant {N : ℕ} {M : ℕ} {st : DelegatedState N}
    {s : DelegatedStep N} (hs : IsValidStep M st s)
    (hzero : ∀ j ∈ st.clientQubits, st.key.1 j = false ∧ st.key.2 j = false)
    {U : unitaryGroup (Fin N → Bool) ℂ} {ρ₀ : OneTimePad.Op (Fin N)}
    (hphys : st.physRho = OneTimePad.encrypt st.key
      (((wirePerm st.perm * U : unitaryGroup (Fin N → Bool) ℂ) :
          Matrix (Fin N → Bool) (Fin N → Bool) ℂ) * ρ₀ *
        ((wirePerm st.perm * U : unitaryGroup (Fin N → Bool) ℂ) :
          Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ)) :
    let st' := stepDelegated st s
    (∀ j ∈ st'.clientQubits, st'.key.1 j = false ∧ st'.key.2 j = false) ∧
    st'.physRho = OneTimePad.encrypt st'.key
      (((wirePerm st'.perm * (stepIdealUnitary st.perm s * U) :
          unitaryGroup (Fin N → Bool) ℂ) :
          Matrix (Fin N → Bool) (Fin N → Bool) ℂ) * ρ₀ *
        ((wirePerm st'.perm * (stepIdealUnitary st.perm s * U) :
          unitaryGroup (Fin N → Bool) ℂ) :
          Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ) := by
  cases s with
  | clientGate g =>
    refine ⟨hzero, ?_⟩
    dsimp only [stepDelegated, stepIdealUnitary]
    rw [hphys]
    have hcomm := conj_encrypt_of_zero_key g.wires g.gate (fun i => hzero (g.wires i) (hs i))
    change (place g.wires g.gate : Matrix _ _ ℂ) * OneTimePad.encrypt st.key _ *
        (place g.wires g.gate : Matrix _ _ ℂ)ᴴ = _
    rw [hcomm]
    congr 1
    exact placedGate_conj_perm_op g st.perm U ρ₀
  | clientPerm σ =>
    refine ⟨hzero, ?_⟩
    dsimp only [stepDelegated, stepIdealUnitary]
    rw [one_mul, hphys]
    have hkey_fix : (st.key.1 ∘ σ.symm, st.key.2 ∘ σ.symm) = st.key := by
      rcases st with ⟨C, ⟨a, b⟩, p, r⟩
      dsimp only at hzero hs ⊢
      ext j
      · by_cases hfix : σ.symm j = j
        · simp [hfix]
        · have hne1 : σ (σ.symm j) ≠ σ.symm j := by simpa using Ne.symm hfix
          have hne2 : σ j ≠ j := fun h => hfix (σ.injective (by simpa using h.symm))
          have h1 := (hzero (σ.symm j) (hs (σ.symm j) hne1)).1
          have h2 := (hzero j (hs j hne2)).1
          simp only [Function.comp_apply, h1, h2]
      · by_cases hfix : σ.symm j = j
        · simp [hfix]
        · have hne1 : σ (σ.symm j) ≠ σ.symm j := by simpa using Ne.symm hfix
          have hne2 : σ j ≠ j := fun h => hfix (σ.injective (by simpa using h.symm))
          have h1 := (hzero (σ.symm j) (hs (σ.symm j) hne1)).2
          have h2 := (hzero j (hs j hne2)).2
          simp only [Function.comp_apply, h1, h2]
    rw [conj_encrypt_wirePerm σ st.key.1 st.key.2, hkey_fix]
    congr 1
    have hmulM : (wirePerm σ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) *
        ((wirePerm st.perm * U : unitaryGroup (Fin N → Bool) ℂ) :
          Matrix (Fin N → Bool) (Fin N → Bool) ℂ) =
        ((wirePerm (σ * st.perm) * U : unitaryGroup (Fin N → Bool) ℂ) :
          Matrix (Fin N → Bool) (Fin N → Bool) ℂ) := by
      rw [← Submonoid.coe_mul, ← mul_assoc, ← wirePerm_mul]
    rw [← hmulM, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  | sendToServer S freshKey =>
    refine ⟨?_, ?_⟩
    · intro j hj
      have hjC : j ∈ st.clientQubits := (Finset.mem_sdiff.mp hj).1
      have hjS : j ∉ S := (Finset.mem_sdiff.mp hj).2
      have h1 := hs.2 j hjS
      have h2 := hzero j hjC
      dsimp only [stepDelegated]
      constructor
      · change xor (freshKey.1 j) (st.key.1 j) = false; simp [h1.1, h2.1]
      · change xor (freshKey.2 j) (st.key.2 j) = false; simp [h1.2, h2.2]
    · dsimp only [stepDelegated, stepIdealUnitary]
      rw [one_mul, hphys, encrypt_encrypt]
  | requestFromServer R =>
    refine ⟨?_, ?_⟩
    · intro j hj
      dsimp only [stepDelegated]
      rcases Finset.mem_union.mp hj with hjC | hjR
      · by_cases hjR' : j ∈ R
        · simp [clearKey, hjR']
        · simp [clearKey, hjR', hzero j hjC]
      · simp [clearKey, hjR]
    · dsimp only [stepDelegated, stepIdealUnitary]
      rw [one_mul, hphys, encrypt_encrypt]
      have hclr := clearKey_eq_add_restrictKey R st.key
      rw [hclr.1, hclr.2]
  | serverGate op =>
    refine ⟨op.updateKey_zero_on hs hzero, ?_⟩
    dsimp only [stepDelegated, stepIdealUnitary]
    rw [hphys, op.conj_encrypt]
    congr 1
    exact placedGate_conj_perm_op op.toPlacedGate st.perm U ρ₀

private theorem runDelegated_invariant {N : ℕ} {M : ℕ} (sched : List (DelegatedStep N))
    (st : DelegatedState N) (hvalid : IsValidSchedule M st sched)
    (hzero : ∀ j ∈ st.clientQubits, st.key.1 j = false ∧ st.key.2 j = false)
    (U : unitaryGroup (Fin N → Bool) ℂ) (ρ₀ : OneTimePad.Op (Fin N))
    (hphys : st.physRho = OneTimePad.encrypt st.key
      (((wirePerm st.perm * U : unitaryGroup (Fin N → Bool) ℂ) :
          Matrix (Fin N → Bool) (Fin N → Bool) ℂ) * ρ₀ *
        ((wirePerm st.perm * U : unitaryGroup (Fin N → Bool) ℂ) :
          Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ)) :
    let final := runDelegated st sched
    final.physRho = OneTimePad.encrypt final.key
      (((wirePerm final.perm * (Circuit.matrix (idealCircuitAux st.perm sched) * U) :
          unitaryGroup (Fin N → Bool) ℂ) :
          Matrix (Fin N → Bool) (Fin N → Bool) ℂ) * ρ₀ *
        ((wirePerm final.perm * (Circuit.matrix (idealCircuitAux st.perm sched) * U) :
          unitaryGroup (Fin N → Bool) ℂ) :
          Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ) := by
  induction sched generalizing st U with
  | nil =>
    simpa [runDelegated, idealCircuitAux] using hphys
  | cons s rest ih =>
    obtain ⟨hzero', hphys'⟩ := stepDelegated_invariant hvalid.2.1 hzero hphys
    have hrec := ih (stepDelegated st s) hvalid.2.2 hzero' (stepIdealUnitary st.perm s * U) hphys'
    cases s with
    | clientGate g =>
      dsimp only [runDelegated, idealCircuitAux, stepDelegated, stepIdealUnitary] at hrec ⊢
      have hmul : Circuit.matrix
          (g.mapWires st.perm⁻¹.toEmbedding :: idealCircuitAux st.perm rest) * U =
          Circuit.matrix (idealCircuitAux st.perm rest) *
          ((g.mapWires st.perm⁻¹.toEmbedding).matrix * U) := by
        rw [Circuit.matrix_cons, mul_assoc]
      rw [hmul]
      exact hrec
    | clientPerm σ =>
      dsimp only [runDelegated, idealCircuitAux, stepDelegated, stepIdealUnitary] at hrec ⊢
      rw [one_mul] at hrec
      exact hrec
    | sendToServer S fk =>
      dsimp only [runDelegated, idealCircuitAux, stepDelegated, stepIdealUnitary] at hrec ⊢
      rw [one_mul] at hrec
      exact hrec
    | requestFromServer R =>
      dsimp only [runDelegated, idealCircuitAux, stepDelegated, stepIdealUnitary] at hrec ⊢
      rw [one_mul] at hrec
      exact hrec
    | serverGate op =>
      dsimp only [runDelegated, idealCircuitAux, stepDelegated, stepIdealUnitary] at hrec ⊢
      have hmul : Circuit.matrix (op.toPlacedGate.mapWires st.perm⁻¹.toEmbedding ::
          idealCircuitAux st.perm rest) * U =
          Circuit.matrix (idealCircuitAux st.perm rest) *
          ((op.toPlacedGate.mapWires st.perm⁻¹.toEmbedding).matrix * U) := by
        rw [Circuit.matrix_cons, mul_assoc]
      rw [hmul]
      exact hrec

private theorem runDelegated_perm_of_no_perm {N : ℕ} (st : DelegatedState N)
    (sched : List (DelegatedStep N)) (hno : ∀ s ∈ sched, IsProtocol2Step s) :
    (runDelegated st sched).perm = st.perm := by
  induction sched generalizing st with
  | nil => rfl
  | cons s rest ih =>
    have hs := hno s List.mem_cons_self
    have hrest : ∀ s' ∈ rest, IsProtocol2Step s' := fun s' h => hno s' (List.mem_cons_of_mem s h)
    cases s with
    | clientGate _ => exact ih _ hrest
    | clientPerm _ => exact False.elim hs
    | sendToServer _ _ => exact ih _ hrest
    | requestFromServer _ => exact ih _ hrest
    | serverGate _ => exact ih _ hrest

/-- **Protocol 3 Functional Correctness (`main.tex:261-293`)**:
for any valid Protocol 2/3 schedule started from `ρ₀`, decrypting the final physical state with
the client's tracked key and unpermuting by the client's tracked wire permutation recovers the
exact ideal circuit density matrix `U_ideal * ρ₀ * U_idealᴴ`. -/
theorem protocol3_exec_correct {N M : ℕ} (initClient : Finset (Fin N)) (ρ₀ : OneTimePad.Op (Fin N))
    (sched : List (DelegatedStep N))
    (hvalid : IsValidSchedule M (DelegatedState.init initClient ρ₀) sched) :
    let final := runDelegated (DelegatedState.init initClient ρ₀) sched
    let U_ideal : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
      (Circuit.matrix (idealCircuit sched) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    let P_inv : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
      (((wirePerm final.perm)⁻¹ : unitaryGroup (Fin N → Bool) ℂ) :
        Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    P_inv * OneTimePad.decrypt final.key final.physRho * P_invᴴ =
      U_ideal * ρ₀ * U_idealᴴ := by
  intro final U_ideal P_inv
  have hinv := runDelegated_invariant sched (DelegatedState.init initClient ρ₀) hvalid
    (fun _ _ => ⟨rfl, rfl⟩) 1 ρ₀ (by simp [DelegatedState.init])
  change final.physRho = _ at hinv
  rw [hinv, OneTimePad.decrypt_encrypt]
  have hmul : ((wirePerm final.perm)⁻¹ : unitaryGroup (Fin N → Bool) ℂ) *
      (wirePerm final.perm * (Circuit.matrix (idealCircuit sched) * 1)) =
      Circuit.matrix (idealCircuit sched) := by
    rw [mul_one, ← mul_assoc, inv_mul_cancel, one_mul]
  have hmulM : P_inv *
      ((wirePerm final.perm * (Circuit.matrix (idealCircuit sched) * 1) :
        unitaryGroup (Fin N → Bool) ℂ) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) = U_ideal := by
    dsimp only [P_inv, U_ideal]
    rw [← Submonoid.coe_mul, hmul]
  calc
    P_inv *
        (((wirePerm final.perm * (Circuit.matrix (idealCircuit sched) * 1) :
            unitaryGroup (Fin N → Bool) ℂ) : Matrix _ _ ℂ) * ρ₀ *
          ((wirePerm final.perm * (Circuit.matrix (idealCircuit sched) * 1) :
            unitaryGroup (Fin N → Bool) ℂ) : Matrix _ _ ℂ)ᴴ) * P_invᴴ
      = (P_inv * ((wirePerm final.perm * (Circuit.matrix (idealCircuit sched) * 1) :
            unitaryGroup (Fin N → Bool) ℂ) : Matrix _ _ ℂ)) * ρ₀ *
          (P_inv * ((wirePerm final.perm * (Circuit.matrix (idealCircuit sched) * 1) :
            unitaryGroup (Fin N → Bool) ℂ) : Matrix _ _ ℂ))ᴴ := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = U_ideal * ρ₀ * U_idealᴴ := by rw [hmulM]

/-- **Protocol 2 Functional Correctness (`main.tex:210-243`)**:
for any valid Protocol 2 schedule (no `clientPerm` steps), decrypting the final state with the
client's tracked key recovers `U_ideal * ρ₀ * U_idealᴴ` directly without unpermuting. -/
theorem protocol2_exec_correct {N M : ℕ} (initClient : Finset (Fin N)) (ρ₀ : OneTimePad.Op (Fin N))
    (sched : List (DelegatedStep N))
    (hvalid : IsValidSchedule M (DelegatedState.init initClient ρ₀) sched)
    (hnoPerm : ∀ s ∈ sched, IsProtocol2Step s) :
    let final := runDelegated (DelegatedState.init initClient ρ₀) sched
    let U_ideal : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
      (Circuit.matrix (idealCircuit sched) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    OneTimePad.decrypt final.key final.physRho = U_ideal * ρ₀ * U_idealᴴ := by
  intro final U_ideal
  have hperm : final.perm = 1 := runDelegated_perm_of_no_perm _ sched hnoPerm
  have h3 := protocol3_exec_correct initClient ρ₀ sched hvalid
  simpa [final, U_ideal, hperm] using h3

/-! ### Privacy Theorems for Protocols 2 & 3 (`main.tex:185, 254, 295`) -/

/-- **Server-state information-theoretic privacy (`main.tex:185, 245, 295`)**:
for any joint density matrix `ρ` split between server qubits `ι` and client/reference system `κ`,
encrypting the server qubits with a uniformly random Pauli OTP key decouples them as the maximally
mixed state `(2^{|ι|})⁻¹ • 1 ⊗ Tr_server(ρ)`, and the server's reduced density matrix is identically
`(2^{|ι|})⁻¹ • 1`, independent of `ρ`. -/
theorem protocol2_server_state_privacy {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {ρ : Matrix ((ι → Bool) × κ) ((ι → Bool) × κ) ℂ}
    (hρ : IsDensityMatrix ρ) :
    OneTimePad.averageCiphertextWith ρ =
        ((2 ^ Fintype.card ι : ℂ)⁻¹ • (1 : OneTimePad.Op ι)) ⊗ₖ partialTraceLeft ρ ∧
      partialTraceRight (OneTimePad.averageCiphertextWith ρ) =
        (2 ^ Fintype.card ι : ℂ)⁻¹ • (1 : OneTimePad.Op ι) := by
  have h1 := OneTimePad.averageCiphertextWith_eq ρ
  refine ⟨h1, ?_⟩
  rw [h1, partialTraceRight_kronecker, trace_partialTraceLeft, hρ.trace_eq_one, one_smul]

/-- **Protocol 3 trap vs. real `RZZ(θ)` indistinguishability (`main.tex:254`)**:
when the server returns a qubit (possibly entangled with remaining server register `κ`) to the
client, whether the client applies a secret rotation `RZ(θ)` (completing `RZZ(θ)`) or the identity
`RZ(0) = I` (trap pair cancelling `CNOT · CNOT = I`) before re-encrypting with a fresh random
1-qubit Pauli key, the key-averaged joint state observed by the server is **identically equal**. -/
theorem protocol3_rzz_vs_trap_indistinguishable {κ : Type*} [Fintype κ] [DecidableEq κ]
    (θ : ℝ) (ρ : Matrix ((Fin 1 → Bool) × κ) ((Fin 1 → Bool) × κ) ℂ) :
    let U_real : Matrix ((Fin 1 → Bool) × κ) ((Fin 1 → Bool) × κ) ℂ :=
      (rz θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) ⊗ₖ (1 : Matrix κ κ ℂ)
    let U_trap : Matrix ((Fin 1 → Bool) × κ) ((Fin 1 → Bool) × κ) ℂ :=
      (rz 0 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) ⊗ₖ (1 : Matrix κ κ ℂ)
    OneTimePad.averageCiphertextWith (U_real * ρ * U_realᴴ) =
      OneTimePad.averageCiphertextWith (U_trap * ρ * U_trapᴴ) := by
  intro U_real U_trap
  apply OneTimePad.averageCiphertextWith_eq_of_partialTraceLeft_eq
  rw [partialTraceLeft_conj_unitary (rz θ).2 ρ, partialTraceLeft_conj_unitary (rz 0).2 ρ]

/-! ### Section 4 User-Level Regimes (`main.tex:297-317`) -/

/-- **Sections 4.1–4.2 (`M ≥ 2`)**: any client with `M ≥ 2` qubits has nontrivial port
permutations (`SWAP`s) available for structure/angle hiding (`main.tex:256, 300-306`). -/
theorem nontrivial_perm_of_two_le {M : ℕ} (hM : 2 ≤ M) :
    Nontrivial (Equiv.Perm (Fin M)) := by
  let i₀ : Fin M := ⟨0, by omega⟩
  let i₁ : Fin M := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by
    intro h
    have hv := congrArg Fin.val h
    simp [i₀, i₁] at hv
  refine ⟨⟨1, Equiv.swap i₀ i₁, ?_⟩⟩
  intro h
  have h0 := congrFun (congrArg DFunLike.coe h) i₀
  simp only [Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left] at h0
  exact hne h0

/-- **Section 4.3 & 4.4 (`M = 1`, `main.tex:311, 316`)**: every port permutation on a 1-qubit
client is the identity, so `SWAP`-based structure and angle hiding are impossible at `M = 1`. -/
theorem perm_fin_one_eq_one (σ : Equiv.Perm (Fin 1)) : σ = 1 := by
  apply Equiv.ext
  intro i
  exact Subsingleton.elim _ _

/-- Accumulated physical unitary and final wire permutation for the Section 4.4 partial-computer
angle-splitting loop (`main.tex:314`): starting from permutation `p`, each step `(θ, σ)` applies
`RZ(θ)` on the current physical wire `p q` of logical qubit `q` followed by wire permutation `σ`. -/
noncomputable def partialComputerExec {N : ℕ} (q : Fin N) (p : Equiv.Perm (Fin N)) :
    List (ℝ × Equiv.Perm (Fin N)) → unitaryGroup (Fin N → Bool) ℂ × Equiv.Perm (Fin N)
  | [] => (1, p)
  | (θ, σ) :: rest =>
      let res := partialComputerExec q (σ * p) rest
      (res.1 * wirePerm σ * (placed1 (rz θ) (p q)).matrix, res.2)

/-- **Section 4.4 ($M$ one-qubit partial computers, `main.tex:314`)**:
splitting a rotation `RZ(θ)` into a sequence of server rotations `RZ(θ₁), …, RZ(θ_k)` with
`∑ θ_i = θ` interleaved with arbitrary client wire permutations `σ₁, …, σ_k` computes the exact
gate `RZ(θ)` on the tracked logical qubit `q`. -/
theorem partialComputer_rz_split {N : ℕ} (q : Fin N) (steps : List (ℝ × Equiv.Perm (Fin N))) :
    (partialComputerExec q 1 steps).1 =
      wirePerm (partialComputerExec q 1 steps).2 *
        (placed1 (rz (steps.map Prod.fst).sum) q).matrix := by
  suffices hgen : ∀ (p : Equiv.Perm (Fin N)) (l : List (ℝ × Equiv.Perm (Fin N))),
      (partialComputerExec q p l).1 * wirePerm p =
        wirePerm (partialComputerExec q p l).2 *
          (placed1 (rz (l.map Prod.fst).sum) q).matrix by
    simpa using hgen 1 steps
  intro p l
  induction l generalizing p with
  | nil =>
    simp [partialComputerExec]
  | cons hd rest ih =>
    rcases hd with ⟨θ, σ⟩
    have hrec := ih (σ * p)
    have hconj : (placed1 (rz θ) (p q)).matrix * wirePerm p =
        wirePerm p * (placed1 (rz θ) q).matrix := by
      have hc := wirePerm_conj_placedGate p (placed1 (rz θ) q)
      rw [placed1_mapWires_perm] at hc
      calc
        (placed1 (rz θ) (p q)).matrix * wirePerm p
          = (wirePerm p * (placed1 (rz θ) q).matrix * (wirePerm p)⁻¹) * wirePerm p := by rw [hc]
        _ = wirePerm p * (placed1 (rz θ) q).matrix := by
          rw [mul_assoc, inv_mul_cancel, mul_one]
    have hrz_mul : (placed1 (rz (rest.map Prod.fst).sum) q).matrix * (placed1 (rz θ) q).matrix =
        (placed1 (rz (θ + (rest.map Prod.fst).sum)) q).matrix := by
      rw [placed1_mul, rz_mul, add_comm]
    dsimp only [partialComputerExec, List.map_cons, List.sum_cons]
    calc
      (partialComputerExec q (σ * p) rest).1 * wirePerm σ *
          (placed1 (rz θ) (p q)).matrix * wirePerm p
        = (partialComputerExec q (σ * p) rest).1 * wirePerm σ *
            ((placed1 (rz θ) (p q)).matrix * wirePerm p) := by simp only [mul_assoc]
      _ = ((partialComputerExec q (σ * p) rest).1 * (wirePerm σ * wirePerm p)) *
            (placed1 (rz θ) q).matrix := by rw [hconj]; simp only [mul_assoc]
      _ = ((partialComputerExec q (σ * p) rest).1 * wirePerm (σ * p)) *
            (placed1 (rz θ) q).matrix := by rw [wirePerm_mul]
      _ = wirePerm (partialComputerExec q (σ * p) rest).2 *
            ((placed1 (rz (rest.map Prod.fst).sum) q).matrix * (placed1 (rz θ) q).matrix) := by
          rw [hrec, mul_assoc]
      _ = wirePerm (partialComputerExec q (σ * p) rest).2 *
            (placed1 (rz (θ + (rest.map Prod.fst).sum)) q).matrix := by rw [hrz_mul]

/-! ### Protocol 4 (`main.tex:318-336`): `0`-qubit client, 2 servers -/

/-- Atomic step of Protocol 4 (`main.tex:320-333`) with two
non-communicating servers and a common permutation routing node. -/
inductive TwoServerStep (N : ℕ) where
  /-- Active server `k` executes a public gate on physical wires. -/
  | publicGate (g : PlacedGate N)
  /-- Active server `k` applies `RZ(θ₁)` on physical wire `q`, common node applies wire
  permutation `σ` and sends to server `k ⊕ 1`, which applies `RZ(θ₂)` on `σ q` to complete
  `RZ(θ₁ + θ₂)`. -/
  | splitRZ (q : Fin N) (θ₁ θ₂ : ℝ) (σ : Equiv.Perm (Fin N))
  /-- Common routing node applies wire permutation `σ` and forwards all qubits to server `k ⊕ 1`. -/
  | routePerm (σ : Equiv.Perm (Fin N))

/-- State of a Protocol 4 execution (`activeServer : Bool`, tracked permutation `perm`,
physical unitary `physU`). -/
structure TwoServerState (N : ℕ) where
  /-- Currently active server (`false` = Server 1, `true` = Server 2). -/
  activeServer : Bool
  /-- Logical-to-physical wire permutation known to the client. -/
  perm : Equiv.Perm (Fin N)
  /-- Accumulated physical unitary on the `N` qubits. -/
  physU : unitaryGroup (Fin N → Bool) ℂ

/-- Execute one Protocol 4 step. -/
noncomputable def stepTwoServer {N : ℕ} (st : TwoServerState N) :
    TwoServerStep N → TwoServerState N
  | .publicGate g =>
      ⟨st.activeServer, st.perm, g.matrix * st.physU⟩
  | .splitRZ q θ₁ θ₂ σ =>
      ⟨!st.activeServer, σ * st.perm,
        (placed1 (rz θ₂) (σ q)).matrix * wirePerm σ * (placed1 (rz θ₁) q).matrix * st.physU⟩
  | .routePerm σ =>
      ⟨!st.activeServer, σ * st.perm, wirePerm σ * st.physU⟩

/-- Active server after a `splitRZ` step. -/
@[simp] theorem stepTwoServer_activeServer_splitRZ {N : ℕ} (st : TwoServerState N) (q : Fin N)
    (θ₁ θ₂ : ℝ) (σ : Equiv.Perm (Fin N)) :
    (stepTwoServer st (.splitRZ q θ₁ θ₂ σ)).activeServer = !st.activeServer := by rfl

/-- Wire permutation after a `splitRZ` step. -/
@[simp] theorem stepTwoServer_perm_splitRZ {N : ℕ} (st : TwoServerState N) (q : Fin N)
    (θ₁ θ₂ : ℝ) (σ : Equiv.Perm (Fin N)) :
    (stepTwoServer st (.splitRZ q θ₁ θ₂ σ)).perm = σ * st.perm := by rfl

/-- Execute a list of Protocol 4 steps. -/
noncomputable def runTwoServer {N : ℕ} (st : TwoServerState N) :
    List (TwoServerStep N) → TwoServerState N
  | [] => st
  | s :: rest => runTwoServer (stepTwoServer st s) rest

/-- Running an empty Protocol 4 schedule returns `st`. -/
@[simp] theorem runTwoServer_nil {N : ℕ} (st : TwoServerState N) :
    runTwoServer st [] = st := by rfl

/-- Running a non-empty Protocol 4 schedule steps the head and recurses. -/
@[simp] theorem runTwoServer_cons {N : ℕ} (st : TwoServerState N) (s : TwoServerStep N)
    (rest : List (TwoServerStep N)) :
    runTwoServer st (s :: rest) = runTwoServer (stepTwoServer st s) rest := by rfl

/-- Ideal logical circuit implemented by a Protocol 4 schedule. -/
noncomputable def twoServerIdealCircuit {N : ℕ} (perm : Equiv.Perm (Fin N)) :
    List (TwoServerStep N) → Circuit N
  | [] => []
  | .publicGate g :: rest => g.mapWires perm⁻¹.toEmbedding :: twoServerIdealCircuit perm rest
  | .splitRZ q θ₁ θ₂ σ :: rest =>
      placed1 (rz (θ₁ + θ₂)) (perm⁻¹ q) :: twoServerIdealCircuit (σ * perm) rest
  | .routePerm σ :: rest => twoServerIdealCircuit (σ * perm) rest

/-- `twoServerIdealCircuit` on the empty schedule. -/
@[simp] theorem twoServerIdealCircuit_nil {N : ℕ} (perm : Equiv.Perm (Fin N)) :
    twoServerIdealCircuit perm [] = [] := by rfl

/-- `twoServerIdealCircuit` on a `splitRZ` step. -/
@[simp] theorem twoServerIdealCircuit_splitRZ {N : ℕ} (perm : Equiv.Perm (Fin N)) (q : Fin N)
    (θ₁ θ₂ : ℝ) (σ : Equiv.Perm (Fin N)) (rest : List (TwoServerStep N)) :
    twoServerIdealCircuit perm (.splitRZ q θ₁ θ₂ σ :: rest) =
      placed1 (rz (θ₁ + θ₂)) (perm⁻¹ q) :: twoServerIdealCircuit (σ * perm) rest := by rfl

/-- **Protocol 4 Unitary Correctness (`main.tex:320-333`)**:
running any 2-server schedule with angle-split `RZ(θ₁) / σ / RZ(θ₂)` steps and routing permutations
produces `wirePerm final.perm * Circuit.matrix (twoServerIdealCircuit 1 sched)` identically.
See `protocol4_measure_correct` for the full encrypted measurement, XOR-decryption, and
unpermuting readout correctness of Steps 8–9. -/
theorem protocol4_exec_correct {N : ℕ} (sched : List (TwoServerStep N)) :
    let final := runTwoServer ⟨false, 1, 1⟩ sched
    final.physU = wirePerm final.perm * Circuit.matrix (twoServerIdealCircuit 1 sched) := by
  suffices hgen : ∀ (st : TwoServerState N) (U : unitaryGroup (Fin N → Bool) ℂ),
      st.physU = wirePerm st.perm * U →
      (runTwoServer st sched).physU =
        wirePerm (runTwoServer st sched).perm *
          (Circuit.matrix (twoServerIdealCircuit st.perm sched) * U) by
    simpa using hgen ⟨false, 1, 1⟩ 1 (by simp)
  induction sched with
  | nil =>
    intro st U hU
    simpa [runTwoServer, twoServerIdealCircuit] using hU
  | cons s rest ih =>
    intro st U hU
    cases s with
    | publicGate g =>
      dsimp only [runTwoServer, stepTwoServer, twoServerIdealCircuit]
      rw [Circuit.matrix_cons, mul_assoc]
      refine ih ⟨st.activeServer, st.perm, g.matrix * st.physU⟩
        ((g.mapWires st.perm⁻¹.toEmbedding).matrix * U) ?_
      have hconj := wirePerm_conj_placedGate st.perm⁻¹ g
      rw [← wirePerm_inv, inv_inv] at hconj
      calc g.matrix * st.physU
          = wirePerm st.perm * ((wirePerm st.perm)⁻¹ * g.matrix * wirePerm st.perm) * U := by
            rw [hU]; simp only [mul_assoc, mul_inv_cancel_left]
        _ = wirePerm st.perm * ((g.mapWires st.perm⁻¹.toEmbedding).matrix * U) := by
            rw [hconj, mul_assoc]
    | splitRZ q θ₁ θ₂ σ =>
      dsimp only [runTwoServer, stepTwoServer, twoServerIdealCircuit]
      rw [show Circuit.matrix
          (placed1 (rz (θ₁ + θ₂)) (st.perm⁻¹ q) :: twoServerIdealCircuit (σ * st.perm) rest) * U =
          Circuit.matrix (twoServerIdealCircuit (σ * st.perm) rest) *
            ((placed1 (rz (θ₁ + θ₂)) (st.perm⁻¹ q)).matrix * U) by
        rw [Circuit.matrix_cons, mul_assoc]]
      refine ih ⟨!st.activeServer, σ * st.perm,
          (placed1 (rz θ₂) (σ q)).matrix * wirePerm σ * (placed1 (rz θ₁) q).matrix * st.physU⟩
        ((placed1 (rz (θ₁ + θ₂)) (st.perm⁻¹ q)).matrix * U) ?_
      have h1 : (placed1 (rz θ₂) (σ q)).matrix * wirePerm σ =
          wirePerm σ * (placed1 (rz θ₂) q).matrix := by
        have hc := wirePerm_conj_placedGate σ (placed1 (rz θ₂) q)
        rw [placed1_mapWires_perm] at hc
        rw [← hc, mul_assoc, inv_mul_cancel, mul_one]
      have h2 : (placed1 (rz θ₂) q).matrix * (placed1 (rz θ₁) q).matrix =
          (placed1 (rz (θ₁ + θ₂)) q).matrix := by
        rw [placed1_mul, rz_mul, add_comm]
      have h3 : (placed1 (rz (θ₁ + θ₂)) q).matrix * wirePerm st.perm =
          wirePerm st.perm * (placed1 (rz (θ₁ + θ₂)) (st.perm⁻¹ q)).matrix := by
        have hc := wirePerm_conj_placedGate st.perm (placed1 (rz (θ₁ + θ₂)) (st.perm⁻¹ q))
        have hq : st.perm (st.perm⁻¹ q) = q := st.perm.apply_symm_apply q
        rw [placed1_mapWires_perm, hq] at hc
        rw [← hc, mul_assoc, inv_mul_cancel, mul_one]
      calc (placed1 (rz θ₂) (σ q)).matrix * wirePerm σ * (placed1 (rz θ₁) q).matrix * st.physU
          = wirePerm σ * ((placed1 (rz θ₂) q).matrix * (placed1 (rz θ₁) q).matrix) *
              (wirePerm st.perm * U) := by rw [hU, h1]; simp only [mul_assoc]
        _ = wirePerm σ * ((placed1 (rz (θ₁ + θ₂)) q).matrix * wirePerm st.perm) * U := by
            rw [h2]; simp only [mul_assoc]
        _ = wirePerm (σ * st.perm) *
              ((placed1 (rz (θ₁ + θ₂)) (st.perm⁻¹ q)).matrix * U) := by
            rw [h3]; simp only [← mul_assoc, wirePerm_mul]
    | routePerm σ =>
      dsimp only [runTwoServer, stepTwoServer, twoServerIdealCircuit]
      refine ih ⟨!st.activeServer, σ * st.perm, wirePerm σ * st.physU⟩ U ?_
      rw [hU, ← mul_assoc, ← wirePerm_mul]

private theorem wirePerm_measure_map {n : ℕ} (σ : Equiv.Perm (Fin n)) (φ : Qubits n)
    (hφ : ‖φ‖ = 1) :
    (Cslib.Quantum.measure (unitaryEquiv (wirePerm σ) φ)
        (by rw [(unitaryEquiv _).norm_map, hφ])).map (fun m => m ∘ σ) =
      Cslib.Quantum.measure φ hφ := by
  have heval : ∀ y : Fin n → Bool,
      (unitaryEquiv (wirePerm σ) φ).ofLp y = φ.ofLp (y ∘ σ) := by
    intro y
    rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single (y ∘ σ) (fun x _ hx => by
        have hne : y ≠ x ∘ σ.symm := fun h => hx (by ext i; simp [h])
        rw [wirePerm_apply, ite_eq_right_of_eq_false _ _ (eq_false hne), zero_mul]) (by simp)]
    have hy : y = (y ∘ σ) ∘ σ.symm := by ext i; simp
    rw [wirePerm_apply, ite_eq_left_of_eq_true _ _ (eq_true hy), one_mul]
  ext z
  rw [PMF.map_apply, tsum_eq_single (z ∘ σ.symm) (fun m hm => by
    have hne : z ≠ m ∘ σ := fun h => hm (by ext i; simp [h])
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne)])]
  have hz : z = (z ∘ σ.symm) ∘ σ := by ext i; simp
  rw [ite_eq_left_of_eq_true _ _ (eq_true hz), Cslib.Quantum.measure_apply,
    Cslib.Quantum.measure_apply, heval, ← hz]

/-- **Protocol 4 Encrypted Measurement & Decryption Correctness (`main.tex:330-331`)**:
after executing any 2-server schedule `sched` on initial state `ψ`, encrypting the output with
`k` at Server `final.activeServer`, measuring in the computational basis at Server
`!final.activeServer`, and XOR-decrypting + unpermuting `m ↦ (m + k.1) ∘ final.perm` recovers the
exact ideal measurement distribution of `twoServerIdealCircuit 1 sched` on `ψ`. -/
theorem protocol4_measure_correct {N : ℕ} (sched : List (TwoServerStep N))
    (k : OTPKey N) (ψ : Qubits N) (hψ : ‖ψ‖ = 1) :
    let final := runTwoServer ⟨false, 1, 1⟩ sched
    let encState := unitaryEquiv (pauliStringUnitary k) (unitaryEquiv final.physU ψ)
    (Cslib.Quantum.measure encState
        (by rw [(unitaryEquiv _).norm_map, (unitaryEquiv _).norm_map, hψ])).map
      (fun m => (m + k.1) ∘ final.perm) =
      Cslib.Quantum.measure
        (unitaryEquiv (Circuit.matrix (twoServerIdealCircuit 1 sched)) ψ)
        (by rw [(unitaryEquiv _).norm_map, hψ]) := by
  intro final encState
  have hcomp : (fun m : Fin N → Bool => (m + k.1) ∘ final.perm) =
      (fun m => m ∘ final.perm) ∘ (fun m => m + k.1) := rfl
  rw [hcomp, ← PMF.map_comp]
  rw [show (Cslib.Quantum.measure encState _).map (fun m => m + k.1) =
      Cslib.Quantum.measure (unitaryEquiv final.physU ψ)
        (by rw [(unitaryEquiv _).norm_map, hψ]) from
    encrypted_measure_decrypt k (unitaryEquiv final.physU ψ)
      (by rw [(unitaryEquiv _).norm_map, hψ])]
  have hphys : unitaryEquiv final.physU ψ =
      unitaryEquiv (wirePerm final.perm)
        (unitaryEquiv (Circuit.matrix (twoServerIdealCircuit 1 sched)) ψ) := by
    rw [protocol4_exec_correct, unitaryEquiv_mul]
  have hm_eq : Cslib.Quantum.measure (unitaryEquiv final.physU ψ)
        (by rw [(unitaryEquiv _).norm_map, hψ]) =
      Cslib.Quantum.measure (unitaryEquiv (wirePerm final.perm)
        (unitaryEquiv (Circuit.matrix (twoServerIdealCircuit 1 sched)) ψ))
        (by rw [(unitaryEquiv _).norm_map, (unitaryEquiv _).norm_map, hψ]) := by
    congr 1
  rw [hm_eq]
  exact wirePerm_measure_map final.perm _ (by rw [(unitaryEquiv _).norm_map, hψ])

/-- Joint additive angle-sharing distribution `(θ₁, θ - θ₁)` over `ZMod D` used in Protocol 4
(`main.tex:324-326`), where `θ₁` is drawn uniformly at random. -/
noncomputable def protocol4AngleShares (D : ℕ) [NeZero D] (θ : ZMod D) :
    PMF (ZMod D × ZMod D) :=
  (PMF.uniformOfFintype (ZMod D)).map fun θ₁ => (θ₁, θ - θ₁)

/-- Every pair `(θ₁, θ₂)` in the support of `protocol4AngleShares D θ` sums to `θ`. -/
theorem protocol4_angle_shares_sum (D : ℕ) [NeZero D] (θ : ZMod D) {p : ZMod D × ZMod D}
    (hp : p ∈ (protocol4AngleShares D θ).support) : p.1 + p.2 = θ := by
  rw [protocol4AngleShares, PMF.support_map] at hp
  rcases hp with ⟨θ₁, _, rfl⟩
  ring

/-- Support characterization of `protocol4AngleShares D θ`: `(θ₁, θ₂)` is in the support iff
`θ₁ + θ₂ = θ`. -/
theorem mem_protocol4AngleShares_support_iff (D : ℕ) [NeZero D] (θ : ZMod D)
    (p : ZMod D × ZMod D) :
    p ∈ (protocol4AngleShares D θ).support ↔ p.1 + p.2 = θ := by
  refine ⟨protocol4_angle_shares_sum D θ, fun hp => ?_⟩
  rw [protocol4AngleShares, PMF.support_map]
  refine ⟨p.1, (PMF.mem_support_iff _ _).mpr (by simp), ?_⟩
  ext <;> simp [← hp]

/-- Pointwise probability mass of `protocol4AngleShares D θ`. -/
theorem protocol4AngleShares_apply (D : ℕ) [NeZero D] (θ : ZMod D) (p : ZMod D × ZMod D) :
    protocol4AngleShares D θ p =
      if p.1 + p.2 = θ then ((Fintype.card (ZMod D) : ENNReal)⁻¹) else 0 := by
  rw [protocol4AngleShares, PMF.map_apply]
  split_ifs with hp
  · rw [tsum_eq_single p.1 (fun x hx => by
      have hne : p ≠ (x, θ - x) := fun h => hx (congrArg Prod.fst h).symm
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne)])]
    have hp_eq : p = (p.1, θ - p.1) := by ext <;> simp [← hp]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hp_eq), PMF.uniformOfFintype_apply]
  · simp [show ∀ x : ZMod D, p ≠ (x, θ - x) from fun x h => hp (by rw [h]; ring)]

/-- **Protocol 4 additive angle privacy for Server 1 (`main.tex:324-326`)**:
Server 1's marginal distribution over `protocol4AngleShares D θ` is identically
`PMF.uniformOfFintype (ZMod D)`, independent of the secret angle `θ`. -/
theorem protocol4_angle_privacy_server1 (D : ℕ) [NeZero D] (θ : ZMod D) :
    (protocol4AngleShares D θ).map Prod.fst = PMF.uniformOfFintype (ZMod D) := by
  rw [protocol4AngleShares, PMF.map_comp]
  exact PMF.map_id _

/-- **Protocol 4 additive angle privacy for Server 2 (`main.tex:324-326`)**:
Server 2's marginal distribution over `protocol4AngleShares D θ` is identically
`PMF.uniformOfFintype (ZMod D)`, revealing zero information about the secret angle `θ`. -/
theorem protocol4_angle_privacy_server2 (D : ℕ) [NeZero D] (θ : ZMod D) :
    (protocol4AngleShares D θ).map Prod.snd = PMF.uniformOfFintype (ZMod D) := by
  rw [protocol4AngleShares, PMF.map_comp]
  ext y
  rw [PMF.map_apply,
    tsum_eq_single (θ - y) (fun x hx => by
      dsimp only [Function.comp_apply]
      have hne : y ≠ θ - x := fun h => hx (by rw [h]; ring)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne)])]
  dsimp only [Function.comp_apply]
  have hy : y = θ - (θ - y) := by ring
  rw [ite_eq_left_of_eq_true _ _ (eq_true hy), PMF.uniformOfFintype_apply,
    PMF.uniformOfFintype_apply]

/-- Discrete rotation angle `2π · s / D` associated with a modular share `s : ZMod D`. -/
noncomputable def gridAngle (D : ℕ) (s : ZMod D) : ℝ :=
  2 * Real.pi * (s.val : ℝ) / (D : ℝ)

/-- Defining equation for `gridAngle`. -/
theorem gridAngle_def (D : ℕ) (s : ZMod D) :
    gridAngle D s = 2 * Real.pi * (s.val : ℝ) / (D : ℝ) := by rfl

/-- Protocol 4 two-server `splitRZ` step driven by discrete modular shares `(s₁, s₂) : ZMod D`
mapped via `gridAngle D`. -/
noncomputable def TwoServerStep.splitRZMod {N : ℕ} (D : ℕ) (q : Fin N) (s₁ s₂ : ZMod D)
    (σ : Equiv.Perm (Fin N)) : TwoServerStep N :=
  .splitRZ q (gridAngle D s₁) (gridAngle D s₂) σ

/-- **Modular-to-continuous `RZ` angle addition (`main.tex:324-326`)**:
composing `RZ(gridAngle D s₁)` and `RZ(gridAngle D s₂)` equals `RZ(gridAngle D (s₁ + s₂))` up to
global sign `(-1)^{1[D ≤ s₁.val + s₂.val]}` (`rz_add_two_pi`). -/
theorem rz_gridAngle_add (D : ℕ) [NeZero D] (s₁ s₂ : ZMod D) :
    ((rz (gridAngle D s₁) * rz (gridAngle D s₂) : Gate 1) :
        Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      (if D ≤ s₁.val + s₂.val then (-1 : ℂ) else 1) •
        (rz (gridAngle D (s₁ + s₂)) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
  have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
  have hpos : 0 < D := NeZero.pos D
  have hlt1 : s₁.val < D := ZMod.val_lt s₁
  have hlt2 : s₂.val < D := ZMod.val_lt s₂
  have hval : (s₁ + s₂).val = (s₁.val + s₂.val) % D := ZMod.val_add s₁ s₂
  rw [rz_mul]
  by_cases hwrap : D ≤ s₁.val + s₂.val
  · have hsub : (s₁.val + s₂.val) % D = s₁.val + s₂.val - D := by
      rw [Nat.mod_eq_sub_mod hwrap, Nat.mod_eq_of_lt (by omega)]
    have hnat : (s₁ + s₂).val + D = s₁.val + s₂.val := by rw [hval, hsub]; omega
    have hang : gridAngle D s₁ + gridAngle D s₂ = gridAngle D (s₁ + s₂) + 2 * Real.pi := by
      unfold gridAngle
      have hcast : ((s₁ + s₂).val : ℝ) + (D : ℝ) = (s₁.val : ℝ) + (s₂.val : ℝ) := by
        exact_mod_cast hnat
      field_simp [hD0]
      linarith
    rw [ite_eq_left_of_eq_true _ _ (eq_true hwrap), hang, rz_add_two_pi, neg_one_smul]
  · have hmod : (s₁.val + s₂.val) % D = s₁.val + s₂.val := Nat.mod_eq_of_lt (by omega)
    have hang : gridAngle D s₁ + gridAngle D s₂ = gridAngle D (s₁ + s₂) := by
      unfold gridAngle
      rw [hval, hmod, Nat.cast_add]
      ring
    rw [ite_eq_right_of_eq_false _ _ (eq_false hwrap), hang, one_smul]

private theorem placed1_rz_gridAngle_add {N D : ℕ} [NeZero D] (q : Fin N) (s₁ s₂ : ZMod D) :
    ((placed1 (rz (gridAngle D s₁ + gridAngle D s₂)) q).matrix :
        Matrix (Fin N → Bool) (Fin N → Bool) ℂ) =
      (if D ≤ s₁.val + s₂.val then (-1 : ℂ) else 1) •
        ((placed1 (rz (gridAngle D (s₁ + s₂))) q).matrix :
          Matrix (Fin N → Bool) (Fin N → Bool) ℂ) := by
  have hrz := rz_gridAngle_add D s₁ s₂
  rw [rz_mul] at hrz
  ext y x
  rw [Matrix.smul_apply, smul_eq_mul, placed1_matrix_apply, placed1_matrix_apply]
  by_cases h : ∀ j, j ≠ q → y j = x j
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h)]
    have h0 := congrFun (congrFun hrz (fun _ => y q)) (fun _ => x q)
    simpa [Matrix.smul_apply, smul_eq_mul] using h0
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h),
      mul_zero]

private theorem twoServerIdealCircuit_append {N : ℕ} (act : Bool) (perm : Equiv.Perm (Fin N))
    (U : unitaryGroup (Fin N → Bool) ℂ) (l₁ l₂ : List (TwoServerStep N)) :
    twoServerIdealCircuit perm (l₁ ++ l₂) =
      twoServerIdealCircuit perm l₁ ++
        twoServerIdealCircuit ((runTwoServer ⟨act, perm, U⟩ l₁).perm) l₂ := by
  induction l₁ generalizing act perm U with
  | nil => simp [twoServerIdealCircuit, runTwoServer]
  | cons s rest ih =>
    cases s with
    | publicGate g =>
      simp only [List.cons_append, twoServerIdealCircuit, runTwoServer, stepTwoServer]
      exact congrArg _ (ih act perm (g.matrix * U))
    | splitRZ q θ₁ θ₂ σ =>
      simp only [List.cons_append, twoServerIdealCircuit, runTwoServer, stepTwoServer]
      exact congrArg _ (ih (!act) (σ * perm) _)
    | routePerm σ =>
      simp only [List.cons_append, twoServerIdealCircuit, runTwoServer, stepTwoServer]
      exact ih (!act) (σ * perm) (wirePerm σ * U)

/-- **Protocol 4 `ZMod D` share-to-`RZ` equivalence (`main.tex:324-333`)**:
for any pair `(s₁, s₂)` drawn from `protocol4AngleShares D θ` and any surrounding schedule context
`pre`, `post`, executing `.splitRZMod D q s₁ s₂ σ` produces the **exact same** decrypted and
unpermuted measurement distribution as executing the secret angle `RZ(gridAngle D θ)` directly. -/
theorem protocol4_splitRZMod_measure_eq {N D : ℕ} [NeZero D] (θ : ZMod D)
    {p : ZMod D × ZMod D} (hp : p ∈ (protocol4AngleShares D θ).support)
    (pre post : List (TwoServerStep N)) (q : Fin N) (σ : Equiv.Perm (Fin N))
    (k : OTPKey N) (ψ : Qubits N) (hψ : ‖ψ‖ = 1) :
    let schedMod := pre ++ [TwoServerStep.splitRZMod D q p.1 p.2 σ] ++ post
    let schedIdeal := pre ++ [.splitRZ q (gridAngle D θ) 0 σ] ++ post
    let finalMod := runTwoServer ⟨false, 1, 1⟩ schedMod
    let encState := unitaryEquiv (pauliStringUnitary k) (unitaryEquiv finalMod.physU ψ)
    (Cslib.Quantum.measure encState
        (by rw [(unitaryEquiv _).norm_map, (unitaryEquiv _).norm_map, hψ])).map
      (fun m => (m + k.1) ∘ finalMod.perm) =
      Cslib.Quantum.measure
        (unitaryEquiv (Circuit.matrix (twoServerIdealCircuit 1 schedIdeal)) ψ)
        (by rw [(unitaryEquiv _).norm_map, hψ]) := by
  intro schedMod schedIdeal finalMod encState
  rw [protocol4_measure_correct schedMod k ψ hψ]
  have hsum : p.1 + p.2 = θ := protocol4_angle_shares_sum D θ hp
  let c : ℂ := if D ≤ p.1.val + p.2.val then (-1 : ℂ) else 1
  have hcnorm : ‖c‖ = 1 := by dsimp [c]; split_ifs <;> norm_num
  have hmat :
      (Circuit.matrix (twoServerIdealCircuit 1 schedMod) :
          Matrix (Fin N → Bool) (Fin N → Bool) ℂ) =
        c • (Circuit.matrix (twoServerIdealCircuit 1 schedIdeal) :
          Matrix (Fin N → Bool) (Fin N → Bool) ℂ) := by
    dsimp only [schedMod, schedIdeal]
    rw [List.append_assoc, List.append_assoc,
      twoServerIdealCircuit_append false 1 1 pre, twoServerIdealCircuit_append false 1 1 pre,
      Circuit.matrix_append, Circuit.matrix_append]
    set permPre := (runTwoServer ⟨false, (1 : Equiv.Perm (Fin N)), 1⟩ pre).perm
    simp only [TwoServerStep.splitRZMod, List.singleton_append, twoServerIdealCircuit_splitRZ,
      add_zero, Circuit.matrix_cons]
    have hstep :
        ((placed1 (rz (gridAngle D p.1 + gridAngle D p.2)) (permPre⁻¹ q)).matrix :
            Matrix (Fin N → Bool) (Fin N → Bool) ℂ) =
          c • ((placed1 (rz (gridAngle D θ)) (permPre⁻¹ q)).matrix :
            Matrix (Fin N → Bool) (Fin N → Bool) ℂ) := by
      simpa [c, hsum] using placed1_rz_gridAngle_add (permPre⁻¹ q) p.1 p.2
    simp only [Submonoid.coe_mul, hstep, Matrix.mul_smul, Matrix.smul_mul]
  ext z
  rw [Cslib.Quantum.measure_apply, Cslib.Quantum.measure_apply]
  have heval : (unitaryEquiv (Circuit.matrix (twoServerIdealCircuit 1 schedMod)) ψ).ofLp z =
      c * (unitaryEquiv (Circuit.matrix (twoServerIdealCircuit 1 schedIdeal)) ψ).ofLp z := by
    rw [unitaryEquiv_apply, unitaryEquiv_apply, hmat, Matrix.smul_mulVec]
    simp [Pi.smul_apply, smul_eq_mul]
  rw [heval, norm_mul, hcnorm, one_mul]

/-- **Protocol 4 final measurement privacy (`main.tex:330-331`)**:
after Server `k` encrypts the final state with key `(a, b)` and sends it to Server `k ⊕ 1`,
Server `k ⊕ 1`'s computational-basis measurement probabilities averaged over uniform `a` are
identically `2^{-N}`, independent of the circuit output state. -/
theorem protocol4_measurement_privacy {N : ℕ} (b : Fin N → Bool) (ψ : Qubits N) (hψ : ‖ψ‖ = 1)
    (m : Fin N → Bool) :
    ((2 ^ N : ℝ)⁻¹) *
        ∑ a : Fin N → Bool,
          ‖(unitaryEquiv (pauliStringUnitary (a, b)) ψ).ofLp m‖ ^ 2 =
      (2 ^ N : ℝ)⁻¹ :=
  encrypted_measure_avg_eq_uniform b ψ hψ m

end Papers.arxiv_2405_11608
