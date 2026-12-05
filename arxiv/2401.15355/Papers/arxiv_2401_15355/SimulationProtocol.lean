module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mudit Aggarwal and Manuj Mukherjee,
   "Improved bounds on the interactive capacity via error pattern analysis",
   arXiv:2401.15355 (v1), https://arxiv.org/abs/2401.15355. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.CommunicationComplexity.InteractiveProtocol

/-!
# Deterministic Simulation Protocol and Progress Analysis (arXiv:2401.15355)

Formalization of the alternating interactive protocol model, the four-symbol erasure-channel
simulation algorithm, and the round-by-round progress invariants of Aggarwal and Mukherjee
(`arXiv:2401.15355v1`).

## Main declarations

- **Alternating interactive protocols**: `Papers.«arxiv-2401.15355».AlternatingProtocol`,
  `Papers.«arxiv-2401.15355».AlternatingProtocol.toInteractiveProtocol`,
  `Papers.«arxiv-2401.15355».AlternatingProtocol.transcript`,
  `Papers.«arxiv-2401.15355».AlternatingProtocol.paddedTranscript`.
- **Simulation state and transition dynamics**: `Papers.«arxiv-2401.15355».SimState`,
  `Papers.«arxiv-2401.15355».initState`, `Papers.«arxiv-2401.15355».stepState`,
  `Papers.«arxiv-2401.15355».runRounds`, `Papers.«arxiv-2401.15355».roundState`,
  `Papers.«arxiv-2401.15355».simEstimateA`, `Papers.«arxiv-2401.15355».simEstimateB`.
- **Parity-table invariant and transcript-length structural properties**:
  `Papers.«arxiv-2401.15355».ParityTableInvariant`,
  `Papers.«arxiv-2401.15355».parityTableInvariant_roundState`,
  `Papers.«arxiv-2401.15355».tm_length_gap_le_one`,
  `Papers.«arxiv-2401.15355».tm_length_odd_even_of_ne`,
  `Papers.«arxiv-2401.15355».tm_length_parity_of_eq`.
- **Round-by-round erasure transition laws, prefix invariant, and correctness**:
  `Papers.«arxiv-2401.15355».roundState_succ_of_eq_noErase`,
  `Papers.«arxiv-2401.15355».roundState_succ_of_eq_odd_erase`,
  `Papers.«arxiv-2401.15355».roundState_succ_of_eq_even_erase`,
  `Papers.«arxiv-2401.15355».roundState_succ_of_tmA_eq_tmB_add_one_odd`,
  `Papers.«arxiv-2401.15355».roundState_succ_of_tmA_eq_tmB_add_one_even`,
  `Papers.«arxiv-2401.15355».roundState_succ_of_tmB_eq_tmA_add_one_even`,
  `Papers.«arxiv-2401.15355».roundState_succ_of_tmB_eq_tmA_add_one_odd`,
  `Papers.«arxiv-2401.15355».tm_isPrefix_paddedTranscript`,
  `Papers.«arxiv-2401.15355».sim_correct_of_sum_length_ge`.
- **Non-vacuity witnesses**: `Papers.«arxiv-2401.15355».exProtocol`,
  `Papers.«arxiv-2401.15355».exProtocol_sim_correct_noErase`,
  `Papers.«arxiv-2401.15355».exProtocol_sim_correct_with_erasure`,
  `Papers.«arxiv-2401.15355».exProtocol_sim_correct_beyond_horizon`,
  `Papers.«arxiv-2401.15355».exProtocol_sim_incorrect_all_erased`.

## Source correspondence

Corresponds to Sections 2, 3, and 4.1 of Mudit Aggarwal and Manuj Mukherjee, *Improved bounds on
the interactive capacity via error pattern analysis* (`arXiv:2401.15355v1`):

- Section `\label{sec:prelim}` (alternating protocol $\pi$): `AlternatingProtocol`,
  `AlternatingProtocol.toInteractiveProtocol`, `AlternatingProtocol.transcript`,
  `AlternatingProtocol.paddedTranscript`.
- Section `\label{sec:alg}`, Algorithm `\label{alg:sim}`: `SimState`, `initState`, `stepState`,
  `runRounds`, `roundState`, `simEstimateA`, `simEstimateB`.
- Section `\label{sec:potential}`:
  - Table `\label{tab:status}`: `ParityTableInvariant`, `parityTableInvariant_roundState`.
  - Lemma `\label{lem:gap}`: `tm_length_gap_le_one`.
  - Corollary `\label{cor:oddeven}`: `tm_length_odd_even_of_ne`.
  - Lemma `\label{lem:eq}`: `tm_length_parity_of_eq`.
  - Lemma `\label{lem:erase1}`: `roundState_succ_of_eq_noErase`,
    `roundState_succ_of_eq_odd_erase`, `roundState_succ_of_eq_even_erase`,
    `roundState_succ_of_eq`, and the `stepState_length_of_eq_*` transition lemmas.
  - Lemma `\label{lem:erase2}`: `roundState_succ_of_tmA_eq_tmB_add_one_odd`,
    `roundState_succ_of_tmA_eq_tmB_add_one_even`,
    `roundState_succ_of_tmB_eq_tmA_add_one_even`,
    `roundState_succ_of_tmB_eq_tmA_add_one_odd`, and the `stepState_*_of_tm*` transition lemmas.
  - Lemma `\label{lem:prefix}`: `tm_isPrefix_paddedTranscript`.
  - Theorem `\label{th:correct}`: `sim_correct_of_sum_length_ge`.
-/

@[expose] public section

namespace Papers.arxiv_2401_15355

open CommunicationComplexity

/-! ### Alternating Interactive Protocols -/

section AlternatingProtocols

/-- An $n_0$-round deterministic alternating two-player bit-exchange protocol on inputs
$X_A \times X_B$, where Alice transmits on $0$-indexed even rounds (odd $1$-indexed rounds) and
Bob transmits on $0$-indexed odd rounds (even $1$-indexed rounds). -/
@[ext] structure AlternatingProtocol (X_A X_B : Type*) (n₀ : ℕ) where
  /-- Alice's next-bit function at $0$-indexed round $r < n_0$ given her input and prior
  transcript. -/
  aliceNext : ∀ r : Fin n₀, X_A → (Fin r.1 → Bool) → Bool
  /-- Bob's next-bit function at $0$-indexed round $r < n_0$ given his input and prior
  transcript. -/
  bobNext : ∀ r : Fin n₀, X_B → (Fin r.1 → Bool) → Bool

variable {X_A X_B : Type*} {n₀ : ℕ}

/-- Embeds an alternating protocol $\pi$ of length $n_0$ as a general deterministic interactive
protocol `InteractiveProtocol` outputting its complete $n_0$-bit transcript. -/
def AlternatingProtocol.toInteractiveProtocol (π : AlternatingProtocol X_A X_B n₀) :
    InteractiveProtocol X_A X_B (Fin n₀ → Bool) n₀ where
  aliceSpeaks r := decide (r.1 % 2 = 0)
  aliceBit := π.aliceNext
  bobBit := π.bobNext
  out := id

/-- Definitional equality unfolding `AlternatingProtocol.toInteractiveProtocol`. -/
lemma AlternatingProtocol.toInteractiveProtocol_def (π : AlternatingProtocol X_A X_B n₀) :
    π.toInteractiveProtocol =
      ⟨fun r ↦ decide (r.1 % 2 = 0), π.aliceNext, π.bobNext, id⟩ := rfl

/-- Speaker indicator of `AlternatingProtocol.toInteractiveProtocol`: Alice speaks iff
`r.1 % 2 = 0`. -/
@[simp, grind =] lemma AlternatingProtocol.toInteractiveProtocol_aliceSpeaks
    (π : AlternatingProtocol X_A X_B n₀) (r : Fin n₀) :
    π.toInteractiveProtocol.aliceSpeaks r = decide (r.1 % 2 = 0) := rfl

/-- Alice's next-bit function in `AlternatingProtocol.toInteractiveProtocol` is `π.aliceNext`. -/
@[simp, grind =] lemma AlternatingProtocol.toInteractiveProtocol_aliceBit
    (π : AlternatingProtocol X_A X_B n₀) :
    π.toInteractiveProtocol.aliceBit = π.aliceNext := rfl

/-- Bob's next-bit function in `AlternatingProtocol.toInteractiveProtocol` is `π.bobNext`. -/
@[simp, grind =] lemma AlternatingProtocol.toInteractiveProtocol_bobBit
    (π : AlternatingProtocol X_A X_B n₀) :
    π.toInteractiveProtocol.bobBit = π.bobNext := rfl

/-- Output map of `AlternatingProtocol.toInteractiveProtocol` is the identity on transcripts. -/
@[simp, grind =] lemma AlternatingProtocol.toInteractiveProtocol_out
    (π : AlternatingProtocol X_A X_B n₀) :
    π.toInteractiveProtocol.out = id := rfl

/-- Complete $n_0$-bit transcript $m^{n_0} : \mathrm{Fin}\,n_0 \to \mathrm{Bool}$ generated by an
alternating protocol $\pi$ on inputs $(x_A, x_B)$. -/
def AlternatingProtocol.transcript (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) :
    Fin n₀ → Bool :=
  π.toInteractiveProtocol.transcript xA xB

/-- Definitional equality relating `AlternatingProtocol.transcript` to
`InteractiveProtocol.transcript`. -/
lemma AlternatingProtocol.transcript_def (π : AlternatingProtocol X_A X_B n₀)
    (xA : X_A) (xB : X_B) :
    π.transcript xA xB = π.toInteractiveProtocol.transcript xA xB := rfl

/-- Running `π.toInteractiveProtocol` on $(x_A, x_B)$ returns `π.transcript xA xB`. -/
lemma AlternatingProtocol.toInteractiveProtocol_run
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) :
    π.toInteractiveProtocol.run xA xB = π.transcript xA xB := rfl

private lemma partialTranscript_eq_transcript {X Y Z : Type*} {c : ℕ}
    (P : InteractiveProtocol X Y Z c) (x : X) (y : Y) :
    ∀ (d m : ℕ) (_hmd : m + d = c) (hm : m ≤ c) (i : Fin m),
      P.partialTranscript x y m hm i = P.transcript x y ⟨i.1, lt_of_lt_of_le i.2 hm⟩
  | 0, m, hmd, hm, i => by
    obtain rfl : m = c := by simpa using hmd
    rfl
  | d + 1, m, hmd, hm, i => by
    have hmd' : (m + 1) + d = c := by omega
    have hm' : m + 1 ≤ c := by omega
    have ih := partialTranscript_eq_transcript P x y d (m + 1) hmd' hm'
      ⟨i.1, Nat.lt_succ_of_lt i.2⟩
    rw [← ih, P.partialTranscript_succ_lt x y m hm' i.2]

/-- Recursive bit-by-bit equation for `AlternatingProtocol.transcript` at $0$-indexed round
$r < n_0$. -/
theorem AlternatingProtocol.transcript_apply (π : AlternatingProtocol X_A X_B n₀)
    (xA : X_A) (xB : X_B) (r : Fin n₀) :
    π.transcript xA xB r =
      if r.1 % 2 = 0 then
        π.aliceNext r xA (fun j : Fin r.1 ↦ π.transcript xA xB ⟨j.1, lt_trans j.2 r.2⟩)
      else
        π.bobNext r xB (fun j : Fin r.1 ↦ π.transcript xA xB ⟨j.1, lt_trans j.2 r.2⟩) := by
  have h1 : π.toInteractiveProtocol.partialTranscript xA xB (r.1 + 1) r.2
      ⟨r.1, Nat.lt_succ_self r.1⟩ = π.transcript xA xB r :=
    partialTranscript_eq_transcript π.toInteractiveProtocol xA xB
      (n₀ - (r.1 + 1)) (r.1 + 1) (by omega) r.2 ⟨r.1, Nat.lt_succ_self r.1⟩
  rw [← h1, InteractiveProtocol.partialTranscript_succ_self, InteractiveProtocol.stepBit_eq,
    π.toInteractiveProtocol_aliceSpeaks, π.toInteractiveProtocol_aliceBit,
    π.toInteractiveProtocol_bobBit]
  have hhist : π.toInteractiveProtocol.partialTranscript xA xB r.1 (Nat.le_of_succ_le r.2) =
      fun j : Fin r.1 ↦ π.transcript xA xB ⟨j.1, lt_trans j.2 r.2⟩ := by
    ext j
    exact partialTranscript_eq_transcript π.toInteractiveProtocol xA xB
      (n₀ - r.1) r.1 (by omega) (Nat.le_of_succ_le r.2) j
  rw [hhist]
  by_cases hr : r.1 % 2 = 0 <;> simp [hr]

/-- At an even $0$-indexed round `r` (`r.1 % 2 = 0`), `π.transcript xA xB r` evaluates via
`π.aliceNext`. -/
lemma AlternatingProtocol.transcript_apply_even (π : AlternatingProtocol X_A X_B n₀)
    (xA : X_A) (xB : X_B) (r : Fin n₀) (hr : r.1 % 2 = 0) :
    π.transcript xA xB r =
      π.aliceNext r xA (fun j : Fin r.1 ↦ π.transcript xA xB ⟨j.1, lt_trans j.2 r.2⟩) := by
  rw [π.transcript_apply]
  simp [hr]

/-- At an odd $0$-indexed round `r` (`r.1 % 2 = 1`), `π.transcript xA xB r` evaluates via
`π.bobNext`. -/
lemma AlternatingProtocol.transcript_apply_odd (π : AlternatingProtocol X_A X_B n₀)
    (xA : X_A) (xB : X_B) (r : Fin n₀) (hr : r.1 % 2 = 1) :
    π.transcript xA xB r =
      π.bobNext r xB (fun j : Fin r.1 ↦ π.transcript xA xB ⟨j.1, lt_trans j.2 r.2⟩) := by
  have hne : r.1 % 2 ≠ 0 := by omega
  rw [π.transcript_apply]
  simp [hne]

/-- Zero-padded transcript `ℕ → Bool` extending `π.transcript xA xB` with `false` (`0`) at indices
$r \ge n_0$. -/
def AlternatingProtocol.paddedTranscript (π : AlternatingProtocol X_A X_B n₀)
    (xA : X_A) (xB : X_B) (r : ℕ) : Bool :=
  if h : r < n₀ then π.transcript xA xB ⟨r, h⟩ else false

/-- Definitional equality unfolding `AlternatingProtocol.paddedTranscript`. -/
lemma AlternatingProtocol.paddedTranscript_def (π : AlternatingProtocol X_A X_B n₀)
    (xA : X_A) (xB : X_B) (r : ℕ) :
    π.paddedTranscript xA xB r =
      if h : r < n₀ then π.transcript xA xB ⟨r, h⟩ else false := rfl

/-- Evaluation of `AlternatingProtocol.paddedTranscript` below the protocol length $n_0$. -/
@[simp, grind =] lemma AlternatingProtocol.paddedTranscript_of_lt
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) {r : ℕ} (hr : r < n₀) :
    π.paddedTranscript xA xB r = π.transcript xA xB ⟨r, hr⟩ := by
  simp [paddedTranscript_def, hr]

/-- Evaluation of `AlternatingProtocol.paddedTranscript` at or beyond the protocol length $n_0$. -/
@[simp, grind =] lemma AlternatingProtocol.paddedTranscript_of_le
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) {r : ℕ} (hr : n₀ ≤ r) :
    π.paddedTranscript xA xB r = false := by
  have hnot : ¬ r < n₀ := Nat.not_lt_of_ge hr
  simp [paddedTranscript_def, hnot]

/-- Evaluation of `AlternatingProtocol.paddedTranscript` on an index $r : \mathrm{Fin}\,n_0$. -/
lemma AlternatingProtocol.paddedTranscript_fin
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) (r : Fin n₀) :
    π.paddedTranscript xA xB r.1 = π.transcript xA xB r := by
  simp [r.2]

end AlternatingProtocols

/-! ### Simulation State, Round Dynamics, and Transcript Estimators -/

section SimulationAlgorithm

/-- Joint state of Alice and Bob during the erasure-channel simulation protocol, storing their
estimated prefix transcripts $\tilde{m}_A, \tilde{m}_B$, parity-check bits $p_A, p_B$, and most
recently transmitted message-parity pairs. -/
@[ext] structure SimState where
  /-- Alice's estimated prefix transcript $\tilde{m}_A$. -/
  tmA : List Bool
  /-- Bob's estimated prefix transcript $\tilde{m}_B$. -/
  tmB : List Bool
  /-- Alice's parity-check bit $p_A$. -/
  pA : Bool
  /-- Bob's parity-check bit $p_B$. -/
  pB : Bool
  /-- Last `(message, parity)` pair sent by Alice. -/
  lastA : Bool × Bool
  /-- Last `(message, parity)` pair sent by Bob. -/
  lastB : Bool × Bool
  deriving DecidableEq

/-- Initial simulation state before round $1$: empty estimated transcripts
$\tilde{m}_A = \tilde{m}_B = []$, parity bits $p_A = 0$ (`false`) and $p_B = 1$ (`true`), and
initial memory parity matching $(p_A, p_B)$. -/
def initState : SimState where
  tmA := []
  tmB := []
  pA := false
  pB := true
  lastA := (false, false)
  lastB := (false, true)

/-- Definitional equality unfolding `initState`. -/
lemma initState_def :
    initState = ⟨[], [], false, true, (false, false), (false, true)⟩ := rfl

/-- Initial estimated transcript of Alice in `initState` is empty. -/
@[simp, grind =] lemma initState_tmA : initState.tmA = [] := rfl

/-- Initial estimated transcript of Bob in `initState` is empty. -/
@[simp, grind =] lemma initState_tmB : initState.tmB = [] := rfl

/-- Initial parity bit $p_A$ in `initState` is `false`. -/
@[simp, grind =] lemma initState_pA : initState.pA = false := rfl

/-- Initial parity bit $p_B$ in `initState` is `true`. -/
@[simp, grind =] lemma initState_pB : initState.pB = true := rfl

/-- Initial stored message `lastA` in `initState` is `(false, false)`. -/
@[simp, grind =] lemma initState_lastA : initState.lastA = (false, false) := rfl

/-- Initial stored message `lastB` in `initState` is `(false, true)`. -/
@[simp, grind =] lemma initState_lastB : initState.lastB = (false, true) := rfl

/-- Single-round transition of the deterministic simulation at $0$-indexed round `r` (corresponding
to $1$-indexed round `r + 1`), where `erased = true` indicates that the transmitted pair $(t', p')$
was erased by the channel. When $|\tilde{m}_P| \ge n_0$, a fresh message bit defaults to `false`. -/
def stepState {X_A X_B : Type*} {n₀ : ℕ} (π : AlternatingProtocol X_A X_B n₀)
    (xA : X_A) (xB : X_B) (r : ℕ) (erased : Bool) (st : SimState) : SimState :=
  if r % 2 = 0 then
    let sent : Bool × Bool :=
      if st.tmA.length % 2 = 0 then
        let tA :=
          if h : st.tmA.length < n₀ then
            π.aliceNext ⟨st.tmA.length, h⟩ xA (fun j ↦ st.tmA[j.1])
          else false
        (tA, !st.pA)
      else st.lastA
    let tmA' := if st.tmA.length % 2 = 0 then st.tmA ++ [sent.1] else st.tmA
    let tmB' := if !erased && (sent.2 == st.pB) then st.tmB ++ [sent.1] else st.tmB
    { tmA := tmA'
      tmB := tmB'
      pA := sent.2
      pB := st.pB
      lastA := sent
      lastB := st.lastB }
  else
    let sent : Bool × Bool :=
      if st.tmB.length % 2 = 1 then
        let tB :=
          if h : st.tmB.length < n₀ then
            π.bobNext ⟨st.tmB.length, h⟩ xB (fun j ↦ st.tmB[j.1])
          else false
        (tB, !st.pB)
      else st.lastB
    let tmB' := if st.tmB.length % 2 = 1 then st.tmB ++ [sent.1] else st.tmB
    let tmA' := if !erased && (sent.2 == !st.pA) then st.tmA ++ [sent.1] else st.tmA
    { tmA := tmA'
      tmB := tmB'
      pA := st.pA
      pB := sent.2
      lastA := st.lastA
      lastB := sent }

/-- Definitional equality unfolding `stepState`. -/
lemma stepState_def {X_A X_B : Type*} {n₀ : ℕ} (π : AlternatingProtocol X_A X_B n₀)
    (xA : X_A) (xB : X_B) (r : ℕ) (erased : Bool) (st : SimState) :
    stepState π xA xB r erased st =
      if r % 2 = 0 then
        let sent : Bool × Bool :=
          if st.tmA.length % 2 = 0 then
            let tA :=
              if h : st.tmA.length < n₀ then
                π.aliceNext ⟨st.tmA.length, h⟩ xA (fun j ↦ st.tmA[j.1])
              else false
            (tA, !st.pA)
          else st.lastA
        let tmA' := if st.tmA.length % 2 = 0 then st.tmA ++ [sent.1] else st.tmA
        let tmB' := if !erased && (sent.2 == st.pB) then st.tmB ++ [sent.1] else st.tmB
        { tmA := tmA', tmB := tmB', pA := sent.2, pB := st.pB, lastA := sent, lastB := st.lastB }
      else
        let sent : Bool × Bool :=
          if st.tmB.length % 2 = 1 then
            let tB :=
              if h : st.tmB.length < n₀ then
                π.bobNext ⟨st.tmB.length, h⟩ xB (fun j ↦ st.tmB[j.1])
              else false
            (tB, !st.pB)
          else st.lastB
        let tmB' := if st.tmB.length % 2 = 1 then st.tmB ++ [sent.1] else st.tmB
        let tmA' := if !erased && (sent.2 == !st.pA) then st.tmA ++ [sent.1] else st.tmA
        { tmA := tmA', tmB := tmB', pA := st.pA, pB := sent.2, lastA := st.lastA,
          lastB := sent } :=
  rfl

/-- State reached after executing $k$ simulation rounds (`r = 0, ..., k - 1`) under erasure
indicator sequence `e : ℕ → Bool`. -/
def runRounds {X_A X_B : Type*} {n₀ : ℕ} (π : AlternatingProtocol X_A X_B n₀)
    (xA : X_A) (xB : X_B) (e : ℕ → Bool) : ℕ → SimState
  | 0 => initState
  | k + 1 => stepState π xA xB k (e k) (runRounds π xA xB e k)

/-- Running $0$ rounds leaves the simulation in `initState`. -/
@[simp, grind =] lemma runRounds_zero {X_A X_B : Type*} {n₀ : ℕ}
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) (e : ℕ → Bool) :
    runRounds π xA xB e 0 = initState := rfl

/-- Running $k + 1$ rounds applies `stepState` at $0$-indexed round $k$ to `runRounds ... k`. -/
@[simp, grind =] lemma runRounds_succ {X_A X_B : Type*} {n₀ : ℕ}
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) (e : ℕ → Bool) (k : ℕ) :
    runRounds π xA xB e (k + 1) =
      stepState π xA xB k (e k) (runRounds π xA xB e k) := rfl

/-- Simulation state at the beginning of $1$-indexed round $i \ge 1$ under erasure sequence
`e : ℕ → Bool` (where `e (i - 1)` is the erasure indicator for round $i$). -/
def roundState {X_A X_B : Type*} {n₀ : ℕ} (π : AlternatingProtocol X_A X_B n₀)
    (xA : X_A) (xB : X_B) (e : ℕ → Bool) (i : ℕ) : SimState :=
  runRounds π xA xB e (i - 1)

/-- Definitional equality relating `roundState` at $1$-indexed round $i$ to `runRounds` at
$i - 1$. -/
lemma roundState_def {X_A X_B : Type*} {n₀ : ℕ} (π : AlternatingProtocol X_A X_B n₀)
    (xA : X_A) (xB : X_B) (e : ℕ → Bool) (i : ℕ) :
    roundState π xA xB e i = runRounds π xA xB e (i - 1) := rfl

/-- At the beginning of $1$-indexed round $1$, the simulation state is `initState`. -/
@[simp, grind =] lemma roundState_one {X_A X_B : Type*} {n₀ : ℕ}
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) (e : ℕ → Bool) :
    roundState π xA xB e 1 = initState := rfl

/-- Round-to-round state transition from $1$-indexed round $i \ge 1$ to round $i + 1$. -/
lemma roundState_succ {X_A X_B : Type*} {n₀ : ℕ} (π : AlternatingProtocol X_A X_B n₀)
    (xA : X_A) (xB : X_B) (e : ℕ → Bool) {i : ℕ} (hi : 1 ≤ i) :
    roundState π xA xB e (i + 1) =
      stepState π xA xB (i - 1) (e (i - 1)) (roundState π xA xB e i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rfl

/-- Alice's final transcript estimate of length $n_0$, obtained by truncating `st.tmA` to
`Fin n₀ → Bool` (and padding with `false` if shorter). -/
def simEstimateA (n₀ : ℕ) (st : SimState) : Fin n₀ → Bool :=
  fun r ↦ if h : r.1 < st.tmA.length then st.tmA[r.1] else false

/-- Definitional equality unfolding `simEstimateA`. -/
lemma simEstimateA_def (n₀ : ℕ) (st : SimState) :
    simEstimateA n₀ st = fun r ↦ if h : r.1 < st.tmA.length then st.tmA[r.1] else false := rfl

/-- Coordinatewise evaluation of `simEstimateA` at index $r : \mathrm{Fin}\,n_0$. -/
@[simp, grind =] lemma simEstimateA_apply (n₀ : ℕ) (st : SimState) (r : Fin n₀) :
    simEstimateA n₀ st r = if h : r.1 < st.tmA.length then st.tmA[r.1] else false := rfl

/-- Bob's final transcript estimate of length $n_0$, obtained by truncating `st.tmB` to
`Fin n₀ → Bool` (and padding with `false` if shorter). -/
def simEstimateB (n₀ : ℕ) (st : SimState) : Fin n₀ → Bool :=
  fun r ↦ if h : r.1 < st.tmB.length then st.tmB[r.1] else false

/-- Definitional equality unfolding `simEstimateB`. -/
lemma simEstimateB_def (n₀ : ℕ) (st : SimState) :
    simEstimateB n₀ st = fun r ↦ if h : r.1 < st.tmB.length then st.tmB[r.1] else false := rfl

/-- Coordinatewise evaluation of `simEstimateB` at index $r : \mathrm{Fin}\,n_0$. -/
@[simp, grind =] lemma simEstimateB_apply (n₀ : ℕ) (st : SimState) (r : Fin n₀) :
    simEstimateB n₀ st r = if h : r.1 < st.tmB.length then st.tmB[r.1] else false := rfl

end SimulationAlgorithm

/-! ### Parity-Table Invariant, Length Gap, Erasure Transitions, and Correctness -/

section ProgressAnalysis

/-- Modulo-$4$ parity-bit invariant relating `(st.tmA.length % 4, st.pA)` and
`(st.tmB.length % 4, st.pB)`:
- $p_A = 1$ iff $|\tilde{m}_A| \bmod 4 \in \{1, 2\}$,
- $p_B = 1$ iff $|\tilde{m}_B| \bmod 4 \in \{0, 1\}$. -/
def ParityTableInvariant (st : SimState) : Prop :=
  (st.pA = true ↔ st.tmA.length % 4 = 1 ∨ st.tmA.length % 4 = 2) ∧
    (st.pB = true ↔ st.tmB.length % 4 = 0 ∨ st.tmB.length % 4 = 1)

/-- Definitional equality unfolding `ParityTableInvariant`. -/
lemma parityTableInvariant_def (st : SimState) :
    ParityTableInvariant st =
      ((st.pA = true ↔ st.tmA.length % 4 = 1 ∨ st.tmA.length % 4 = 2) ∧
        (st.pB = true ↔ st.tmB.length % 4 = 0 ∨ st.tmB.length % 4 = 1)) := rfl

/-- Characterization of `ParityTableInvariant` via modulo-$4$ residues of transcript lengths. -/
@[simp, grind =] lemma parityTableInvariant_iff {st : SimState} :
    ParityTableInvariant st ↔
      (st.pA = true ↔ st.tmA.length % 4 = 1 ∨ st.tmA.length % 4 = 2) ∧
        (st.pB = true ↔ st.tmB.length % 4 = 0 ∨ st.tmB.length % 4 = 1) := Iff.rfl

/-- The initial simulation state `initState` satisfies `ParityTableInvariant`. -/
lemma parityTableInvariant_initState : ParityTableInvariant initState := by
  simp

private lemma parityA_step_fresh {a : ℕ} {pA : Bool}
    (hpA : pA = true ↔ a % 4 = 1 ∨ a % 4 = 2) (heven : a % 2 = 0) :
    (!pA) = true ↔ (a + 1) % 4 = 1 ∨ (a + 1) % 4 = 2 := by
  cases pA <;> simp_all <;> omega

private lemma parityA_step_recv {a : ℕ} {pA : Bool}
    (hpA : pA = true ↔ a % 4 = 1 ∨ a % 4 = 2) (hodd : a % 2 = 1) :
    pA = true ↔ (a + 1) % 4 = 1 ∨ (a + 1) % 4 = 2 := by
  cases pA <;> simp_all <;> omega

private lemma parityB_step_fresh {b : ℕ} {pB : Bool}
    (hpB : pB = true ↔ b % 4 = 0 ∨ b % 4 = 1) (hodd : b % 2 = 1) :
    (!pB) = true ↔ (b + 1) % 4 = 0 ∨ (b + 1) % 4 = 1 := by
  cases pB <;> simp_all <;> omega

private lemma parityB_step_recv {b : ℕ} {pB : Bool}
    (hpB : pB = true ↔ b % 4 = 0 ∨ b % 4 = 1) (heven : b % 2 = 0) :
    pB = true ↔ (b + 1) % 4 = 0 ∨ (b + 1) % 4 = 1 := by
  cases pB <;> simp_all <;> omega

private lemma not_pA_eq_pB_of_eq_even {st : SimState} (hinv : ParityTableInvariant st)
    (heq : st.tmA.length = st.tmB.length) (heven : st.tmA.length % 2 = 0) :
    (!st.pA) = st.pB := by
  rcases hinv with ⟨hpA, hpB⟩
  cases h1 : st.pA <;> cases h2 : st.pB <;> simp_all <;> omega

private lemma not_pB_eq_not_pA_of_eq_odd {st : SimState} (hinv : ParityTableInvariant st)
    (heq : st.tmA.length = st.tmB.length) (hodd : st.tmB.length % 2 = 1) :
    (!st.pB) = !st.pA := by
  rcases hinv with ⟨hpA, hpB⟩
  cases h1 : st.pA <;> cases h2 : st.pB <;> simp_all <;> omega

private lemma pA_eq_pB_of_tmA_eq_tmB_add_one {st : SimState} (hinv : ParityTableInvariant st)
    (hgap : st.tmA.length = st.tmB.length + 1) (hodd : st.tmA.length % 2 = 1) :
    st.pA = st.pB := by
  rcases hinv with ⟨hpA, hpB⟩
  cases h1 : st.pA <;> cases h2 : st.pB <;> simp_all <;> omega

private lemma pB_eq_not_pA_of_tmB_eq_tmA_add_one {st : SimState} (hinv : ParityTableInvariant st)
    (hgap : st.tmB.length = st.tmA.length + 1) (heven : st.tmB.length % 2 = 0) :
    st.pB = !st.pA := by
  rcases hinv with ⟨hpA, hpB⟩
  cases h1 : st.pA <;> cases h2 : st.pB <;> simp_all <;> omega

private lemma prefix_append_singleton (xs : List Bool) (x : Bool) (f : ℕ → Bool)
    (hxs : ∀ (m : ℕ) (hm : m < xs.length), xs[m] = f m) (hx : x = f xs.length) :
    ∀ (m : ℕ) (hm : m < (xs ++ [x]).length), (xs ++ [x])[m] = f m := by
  intro m hm
  rw [List.length_append, List.length_singleton] at hm
  by_cases hlt : m < xs.length
  · rw [List.getElem_append_left hlt]
    exact hxs m hlt
  · have heq : m = xs.length := by omega
    subst heq
    simp [hx]

private lemma aliceNext_eq_paddedTranscript {X_A X_B : Type*} {n₀ : ℕ}
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B)
    (tmA : List Bool) (heven : tmA.length % 2 = 0)
    (hpref : ∀ (m : ℕ) (hm : m < tmA.length), tmA[m] = π.paddedTranscript xA xB m) :
    (if h : tmA.length < n₀ then
      π.aliceNext ⟨tmA.length, h⟩ xA (fun j ↦ tmA[j.1])
    else false) = π.paddedTranscript xA xB tmA.length := by
  by_cases h : tmA.length < n₀
  · simp only [h, ↓reduceDIte, π.paddedTranscript_of_lt xA xB h]
    rw [π.transcript_apply_even xA xB ⟨tmA.length, h⟩ heven]
    congr 1
    funext j
    rw [hpref j.1 j.2, π.paddedTranscript_of_lt xA xB (lt_trans j.2 h)]
  · have hle : n₀ ≤ tmA.length := Nat.le_of_not_lt h
    simp [h, π.paddedTranscript_of_le xA xB hle]

private lemma bobNext_eq_paddedTranscript {X_A X_B : Type*} {n₀ : ℕ}
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B)
    (tmB : List Bool) (hodd : tmB.length % 2 = 1)
    (hpref : ∀ (m : ℕ) (hm : m < tmB.length), tmB[m] = π.paddedTranscript xA xB m) :
    (if h : tmB.length < n₀ then
      π.bobNext ⟨tmB.length, h⟩ xB (fun j ↦ tmB[j.1])
    else false) = π.paddedTranscript xA xB tmB.length := by
  by_cases h : tmB.length < n₀
  · simp only [h, ↓reduceDIte, π.paddedTranscript_of_lt xA xB h]
    rw [π.transcript_apply_odd xA xB ⟨tmB.length, h⟩ hodd]
    congr 1
    funext j
    rw [hpref j.1 j.2, π.paddedTranscript_of_lt xA xB (lt_trans j.2 h)]
  · have hle : n₀ ≤ tmB.length := Nat.le_of_not_lt h
    simp [h, π.paddedTranscript_of_le xA xB hle]

private lemma stepState_even_of_even {X_A X_B : Type*} {n₀ : ℕ}
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) (r : ℕ) (erased : Bool)
    (st : SimState) (hr : r % 2 = 0) (ha : st.tmA.length % 2 = 0) :
    let tA := if h : st.tmA.length < n₀ then
      π.aliceNext ⟨st.tmA.length, h⟩ xA (fun j ↦ st.tmA[j.1]) else false
    stepState π xA xB r erased st =
      { tmA := st.tmA ++ [tA]
        tmB := if !erased && ((!st.pA) == st.pB) then st.tmB ++ [tA] else st.tmB
        pA := !st.pA
        pB := st.pB
        lastA := (tA, !st.pA)
        lastB := st.lastB } := by
  simp only [stepState_def, hr, ha, ↓reduceIte]

private lemma stepState_even_of_odd {X_A X_B : Type*} {n₀ : ℕ}
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) (r : ℕ) (erased : Bool)
    (st : SimState) (hr : r % 2 = 0) (ha : st.tmA.length % 2 ≠ 0) :
    stepState π xA xB r erased st =
      { tmA := st.tmA
        tmB := if !erased && (st.lastA.2 == st.pB) then st.tmB ++ [st.lastA.1] else st.tmB
        pA := st.lastA.2
        pB := st.pB
        lastA := st.lastA
        lastB := st.lastB } := by
  simp only [stepState_def, hr, ha, ↓reduceIte]

private lemma stepState_odd_of_odd {X_A X_B : Type*} {n₀ : ℕ}
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) (r : ℕ) (erased : Bool)
    (st : SimState) (hr : r % 2 ≠ 0) (hb : st.tmB.length % 2 = 1) :
    let tB := if h : st.tmB.length < n₀ then
      π.bobNext ⟨st.tmB.length, h⟩ xB (fun j ↦ st.tmB[j.1]) else false
    stepState π xA xB r erased st =
      { tmA := if !erased && ((!st.pB) == !st.pA) then st.tmA ++ [tB] else st.tmA
        tmB := st.tmB ++ [tB]
        pA := st.pA
        pB := !st.pB
        lastA := st.lastA
        lastB := (tB, !st.pB) } := by
  simp only [stepState_def, hr, hb, ↓reduceIte]

private lemma stepState_odd_of_even {X_A X_B : Type*} {n₀ : ℕ}
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) (r : ℕ) (erased : Bool)
    (st : SimState) (hr : r % 2 ≠ 0) (hb : st.tmB.length % 2 ≠ 1) :
    stepState π xA xB r erased st =
      { tmA := if !erased && (st.lastB.2 == !st.pA) then st.tmA ++ [st.lastB.1] else st.tmA
        tmB := st.tmB
        pA := st.pA
        pB := st.lastB.2
        lastA := st.lastA
        lastB := st.lastB } := by
  simp only [stepState_def, hr, hb, ↓reduceIte]

/-- Single-step transcript length updates from equal transcript lengths when Alice sends at even
$0$-indexed round `r`. -/
lemma stepState_length_of_eq_even {X_A X_B : Type*} {n₀ : ℕ}
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) (r : ℕ) (st : SimState)
    (hinv : ParityTableInvariant st) (heq : st.tmA.length = st.tmB.length)
    (heven : Even st.tmA.length) (hr : r % 2 = 0) :
    ((stepState π xA xB r false st).tmA.length = st.tmA.length + 1 ∧
      (stepState π xA xB r false st).tmB.length = st.tmA.length + 1) ∧
    ((stepState π xA xB r true st).tmA.length = st.tmB.length + 1 ∧
      (stepState π xA xB r true st).tmB.length = st.tmB.length) := by
  have ha2 : st.tmA.length % 2 = 0 := Nat.even_iff.mp heven
  have hp : (!st.pA) = st.pB := not_pA_eq_pB_of_eq_even hinv heq ha2
  rw [stepState_even_of_even π xA xB r false st hr ha2,
    stepState_even_of_even π xA xB r true st hr ha2]
  simp [hp, heq]

/-- Single-step transcript length updates from equal transcript lengths when Bob sends at odd
$0$-indexed round `r`. -/
lemma stepState_length_of_eq_odd {X_A X_B : Type*} {n₀ : ℕ}
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) (r : ℕ) (st : SimState)
    (hinv : ParityTableInvariant st) (heq : st.tmA.length = st.tmB.length)
    (hodd : Odd st.tmA.length) (hr : r % 2 = 1) :
    ((stepState π xA xB r false st).tmA.length = st.tmA.length + 1 ∧
      (stepState π xA xB r false st).tmB.length = st.tmA.length + 1) ∧
    ((stepState π xA xB r true st).tmB.length = st.tmA.length + 1 ∧
      (stepState π xA xB r true st).tmA.length = st.tmA.length) := by
  have hr0 : r % 2 ≠ 0 := by omega
  have hb2 : st.tmB.length % 2 = 1 := by rw [← heq]; exact Nat.odd_iff.mp hodd
  have hp : (!st.pB) = !st.pA := not_pB_eq_not_pA_of_eq_odd hinv heq hb2
  rw [stepState_odd_of_odd π xA xB r false st hr0 hb2,
    stepState_odd_of_odd π xA xB r true st hr0 hb2]
  simp [hp, heq]

/-- Single-step transcript length updates when $|\tilde{m}_A| = |\tilde{m}_B| + 1$ with
$|\tilde{m}_A|$ odd at even $0$-indexed round `r` (Alice retransmits). -/
lemma stepState_length_of_tmA_eq_tmB_add_one_even {X_A X_B : Type*} {n₀ : ℕ}
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) (r : ℕ) (st : SimState)
    (hinv : ParityTableInvariant st) (hlastA : st.lastA.2 = st.pA)
    (hgap : st.tmA.length = st.tmB.length + 1) (hodd : Odd st.tmA.length) (hr : r % 2 = 0) :
    ((stepState π xA xB r false st).tmA.length = st.tmA.length ∧
      (stepState π xA xB r false st).tmB.length = st.tmA.length) ∧
    ((stepState π xA xB r true st).tmA.length = st.tmA.length ∧
      (stepState π xA xB r true st).tmB.length + 1 = st.tmA.length) := by
  have ha2 : st.tmA.length % 2 = 1 := Nat.odd_iff.mp hodd
  have ha0 : st.tmA.length % 2 ≠ 0 := by omega
  have hp : st.lastA.2 = st.pB := hlastA.trans (pA_eq_pB_of_tmA_eq_tmB_add_one hinv hgap ha2)
  rw [stepState_even_of_odd π xA xB r false st hr ha0,
    stepState_even_of_odd π xA xB r true st hr ha0]
  simp [hp, hgap]

/-- Single-step invariance of transcripts when $|\tilde{m}_A| = |\tilde{m}_B| + 1$ with
$|\tilde{m}_A|$ odd at odd $0$-indexed round `r` (Bob retransmits and Alice rejects). -/
lemma stepState_tm_of_tmA_eq_tmB_add_one_odd {X_A X_B : Type*} {n₀ : ℕ}
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) (r : ℕ) (erased : Bool)
    (st : SimState) (hinv : ParityTableInvariant st) (hlastB : st.lastB.2 = st.pB)
    (hgap : st.tmA.length = st.tmB.length + 1) (hodd : Odd st.tmA.length) (hr : r % 2 = 1) :
    (stepState π xA xB r erased st).tmA = st.tmA ∧
      (stepState π xA xB r erased st).tmB = st.tmB := by
  have hr0 : r % 2 ≠ 0 := by omega
  have ha2 : st.tmA.length % 2 = 1 := Nat.odd_iff.mp hodd
  have hb1 : st.tmB.length % 2 ≠ 1 := by omega
  have hp : st.lastB.2 ≠ !st.pA := by
    rw [hlastB, ← pA_eq_pB_of_tmA_eq_tmB_add_one hinv hgap ha2]
    cases st.pA <;> decide
  rw [stepState_odd_of_even π xA xB r erased st hr0 hb1]
  simp [hp]

/-- Single-step transcript length updates when $|\tilde{m}_B| = |\tilde{m}_A| + 1$ with
$|\tilde{m}_B|$ even at odd $0$-indexed round `r` (Bob retransmits). -/
lemma stepState_length_of_tmB_eq_tmA_add_one_odd {X_A X_B : Type*} {n₀ : ℕ}
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) (r : ℕ) (st : SimState)
    (hinv : ParityTableInvariant st) (hlastB : st.lastB.2 = st.pB)
    (hgap : st.tmB.length = st.tmA.length + 1) (heven : Even st.tmB.length) (hr : r % 2 = 1) :
    ((stepState π xA xB r false st).tmB.length = st.tmB.length ∧
      (stepState π xA xB r false st).tmA.length = st.tmB.length) ∧
    ((stepState π xA xB r true st).tmB.length = st.tmB.length ∧
      (stepState π xA xB r true st).tmA.length + 1 = st.tmB.length) := by
  have hr0 : r % 2 ≠ 0 := by omega
  have hb2 : st.tmB.length % 2 = 0 := Nat.even_iff.mp heven
  have hb1 : st.tmB.length % 2 ≠ 1 := by omega
  have hp : st.lastB.2 = !st.pA :=
    hlastB.trans (pB_eq_not_pA_of_tmB_eq_tmA_add_one hinv hgap hb2)
  rw [stepState_odd_of_even π xA xB r false st hr0 hb1,
    stepState_odd_of_even π xA xB r true st hr0 hb1]
  simp [hp, hgap]

/-- Single-step invariance of transcripts when $|\tilde{m}_B| = |\tilde{m}_A| + 1$ with
$|\tilde{m}_B|$ even at even $0$-indexed round `r` (Alice retransmits and Bob rejects). -/
lemma stepState_tm_of_tmB_eq_tmA_add_one_even {X_A X_B : Type*} {n₀ : ℕ}
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) (r : ℕ) (erased : Bool)
    (st : SimState) (hinv : ParityTableInvariant st) (hlastA : st.lastA.2 = st.pA)
    (hgap : st.tmB.length = st.tmA.length + 1) (heven : Even st.tmB.length) (hr : r % 2 = 0) :
    (stepState π xA xB r erased st).tmA = st.tmA ∧
      (stepState π xA xB r erased st).tmB = st.tmB := by
  have hb2 : st.tmB.length % 2 = 0 := Nat.even_iff.mp heven
  have ha0 : st.tmA.length % 2 ≠ 0 := by omega
  have hp : st.lastA.2 ≠ st.pB := by
    rw [hlastA, pB_eq_not_pA_of_tmB_eq_tmA_add_one hinv hgap hb2]
    cases st.pA <;> decide
  rw [stepState_even_of_odd π xA xB r erased st hr ha0]
  simp [hp]

private structure SimStateInvariant {X_A X_B : Type*} {n₀ : ℕ}
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) (k : ℕ) (st : SimState) : Prop where
  table : ParityTableInvariant st
  lastA_snd : st.lastA.2 = st.pA
  lastB_snd : st.lastB.2 = st.pB
  lastA_fst : st.tmA.length % 2 = 1 →
    st.lastA.1 = π.paddedTranscript xA xB (st.tmA.length - 1)
  lastB_fst : 0 < st.tmB.length → st.tmB.length % 2 = 0 →
    st.lastB.1 = π.paddedTranscript xA xB (st.tmB.length - 1)
  prefA : ∀ (m : ℕ) (hm : m < st.tmA.length), st.tmA[m] = π.paddedTranscript xA xB m
  prefB : ∀ (m : ℕ) (hm : m < st.tmB.length), st.tmB[m] = π.paddedTranscript xA xB m
  regime :
    (st.tmA.length = st.tmB.length ∧ (k % 2 = 0 ↔ st.tmA.length % 2 = 0)) ∨
      (st.tmA.length = st.tmB.length + 1 ∧ st.tmA.length % 2 = 1) ∨
      (st.tmB.length = st.tmA.length + 1 ∧ st.tmB.length % 2 = 0)

private lemma simStateInvariant_init {X_A X_B : Type*} {n₀ : ℕ}
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) :
    SimStateInvariant π xA xB 0 initState where
  table := parityTableInvariant_initState
  lastA_snd := rfl
  lastB_snd := rfl
  lastA_fst h := by simp at h
  lastB_fst h _ := by simp at h
  prefA m hm := by simp at hm
  prefB m hm := by simp at hm
  regime := Or.inl ⟨rfl, by simp⟩

private lemma simStateInvariant_step_even {X_A X_B : Type*} {n₀ : ℕ}
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) (k : ℕ) (erased : Bool)
    (st : SimState) (h : SimStateInvariant π xA xB k st) (hk : k % 2 = 0) :
    SimStateInvariant π xA xB (k + 1) (stepState π xA xB k erased st) := by
  by_cases ha : st.tmA.length % 2 = 0
  · rw [stepState_even_of_even π xA xB k erased st hk ha]
    have heq : st.tmA.length = st.tmB.length := by
      rcases h.regime with ⟨heq, _⟩ | ⟨_, hodd⟩ | ⟨hgap, hb⟩
      · exact heq
      · omega
      · omega
    have hp : ((!st.pA) == st.pB) = true := by
      simp [not_pA_eq_pB_of_eq_even h.table heq ha]
    have htA := aliceNext_eq_paddedTranscript π xA xB st.tmA ha h.prefA
    set tA := if hlt : st.tmA.length < n₀ then
      π.aliceNext ⟨st.tmA.length, hlt⟩ xA (fun j ↦ st.tmA[j.1]) else false
    have hprefA : ∀ (m : ℕ) (hm : m < (st.tmA ++ [tA]).length),
        (st.tmA ++ [tA])[m] = π.paddedTranscript xA xB m :=
      prefix_append_singleton st.tmA tA _ h.prefA htA
    cases erased
    · simp only [Bool.not_false, hp, Bool.and_self, ↓reduceIte]
      refine
        { table := ⟨?_, ?_⟩
          lastA_snd := rfl
          lastB_snd := h.lastB_snd
          lastA_fst := fun _ ↦ by simpa using htA
          lastB_fst := fun _ hmod ↦ by simp at hmod; omega
          prefA := hprefA
          prefB := prefix_append_singleton st.tmB tA _ h.prefB (heq ▸ htA)
          regime := Or.inl ⟨by simp [heq], ⟨fun _ ↦ by omega, fun hmod ↦ by simp at hmod; omega⟩⟩ }
      · simpa using parityA_step_fresh h.table.1 ha
      · simpa using parityB_step_recv h.table.2 (heq ▸ ha)
    · simp only [Bool.not_true, Bool.false_and]
      refine
        { table := ⟨?_, h.table.2⟩
          lastA_snd := rfl
          lastB_snd := h.lastB_snd
          lastA_fst := fun _ ↦ by simpa using htA
          lastB_fst := h.lastB_fst
          prefA := hprefA
          prefB := h.prefB
          regime := Or.inr (Or.inl ⟨by simp [heq], by simp; omega⟩) }
      · simpa using parityA_step_fresh h.table.1 ha
  · rw [stepState_even_of_odd π xA xB k erased st hk ha]
    have ha1 : st.tmA.length % 2 = 1 := by omega
    rcases h.regime with ⟨_, hiff⟩ | ⟨hgap, _⟩ | ⟨hgap, hb2⟩
    · exact False.elim (ha (hiff.mp hk))
    · have hp : (st.lastA.2 == st.pB) = true := by
        simp [h.lastA_snd.trans (pA_eq_pB_of_tmA_eq_tmB_add_one h.table hgap ha1)]
      have hlastA1 : st.lastA.1 = π.paddedTranscript xA xB st.tmB.length := by
        have h1 := h.lastA_fst ha1
        rwa [hgap, Nat.add_sub_cancel] at h1
      cases erased
      · simp only [Bool.not_false, hp, Bool.and_self, ↓reduceIte]
        refine
          { table := ⟨?_, ?_⟩
            lastA_snd := rfl
            lastB_snd := h.lastB_snd
            lastA_fst := h.lastA_fst
            lastB_fst := fun _ hmod ↦ by simp at hmod; omega
            prefA := h.prefA
            prefB := prefix_append_singleton st.tmB st.lastA.1 _ h.prefB hlastA1
            regime := Or.inl ⟨by simp [hgap],
              ⟨by change (k + 1) % 2 = 0 → st.tmA.length % 2 = 0; intro _; omega,
               by change st.tmA.length % 2 = 0 → (k + 1) % 2 = 0; intro _; omega⟩⟩ }
        · simpa [h.lastA_snd] using h.table.1
        · simpa using parityB_step_recv h.table.2 (by omega)
      · simp only [Bool.not_true, Bool.false_and]
        refine
          { table := ⟨?_, h.table.2⟩
            lastA_snd := rfl
            lastB_snd := h.lastB_snd
            lastA_fst := h.lastA_fst
            lastB_fst := h.lastB_fst
            prefA := h.prefA
            prefB := h.prefB
            regime := Or.inr (Or.inl ⟨hgap, ha1⟩) }
        · simpa [h.lastA_snd] using h.table.1
    · have hp : (st.lastA.2 == st.pB) = false := by
        have hne : st.lastA.2 ≠ st.pB := by
          rw [h.lastA_snd, pB_eq_not_pA_of_tmB_eq_tmA_add_one h.table hgap hb2]
          cases st.pA <;> decide
        exact beq_false_of_ne hne
      simp only [hp, Bool.and_false]
      refine
        { table := ⟨?_, h.table.2⟩
          lastA_snd := rfl
          lastB_snd := h.lastB_snd
          lastA_fst := h.lastA_fst
          lastB_fst := h.lastB_fst
          prefA := h.prefA
          prefB := h.prefB
          regime := Or.inr (Or.inr ⟨hgap, hb2⟩) }
      · simpa [h.lastA_snd] using h.table.1

private lemma simStateInvariant_step_odd {X_A X_B : Type*} {n₀ : ℕ}
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) (k : ℕ) (erased : Bool)
    (st : SimState) (h : SimStateInvariant π xA xB k st) (hk : k % 2 = 1) :
    SimStateInvariant π xA xB (k + 1) (stepState π xA xB k erased st) := by
  have hk0 : k % 2 ≠ 0 := by omega
  by_cases hb : st.tmB.length % 2 = 1
  · rw [stepState_odd_of_odd π xA xB k erased st hk0 hb]
    have heq : st.tmA.length = st.tmB.length := by
      rcases h.regime with ⟨heq, _⟩ | ⟨hgap, ha⟩ | ⟨_, hbe⟩
      · exact heq
      · omega
      · omega
    have hp : ((!st.pB) == !st.pA) = true := by
      simp [not_pB_eq_not_pA_of_eq_odd h.table heq hb]
    have htB := bobNext_eq_paddedTranscript π xA xB st.tmB hb h.prefB
    set tB := if hlt : st.tmB.length < n₀ then
      π.bobNext ⟨st.tmB.length, hlt⟩ xB (fun j ↦ st.tmB[j.1]) else false
    have hprefB : ∀ (m : ℕ) (hm : m < (st.tmB ++ [tB]).length),
        (st.tmB ++ [tB])[m] = π.paddedTranscript xA xB m :=
      prefix_append_singleton st.tmB tB _ h.prefB htB
    cases erased
    · simp only [Bool.not_false, hp, Bool.and_self, ↓reduceIte]
      refine
        { table := ⟨?_, ?_⟩
          lastA_snd := h.lastA_snd
          lastB_snd := rfl
          lastA_fst := fun hmod ↦ by simp at hmod; omega
          lastB_fst := fun _ _ ↦ by simpa using htB
          prefA := prefix_append_singleton st.tmA tB _ h.prefA (heq ▸ htB)
          prefB := hprefB
          regime := Or.inl ⟨by simp [heq], ⟨fun _ ↦ by simp; omega, fun _ ↦ by omega⟩⟩ }
      · simpa using parityA_step_recv h.table.1 (heq ▸ hb)
      · simpa using parityB_step_fresh h.table.2 hb
    · simp only [Bool.not_true, Bool.false_and]
      refine
        { table := ⟨h.table.1, ?_⟩
          lastA_snd := h.lastA_snd
          lastB_snd := rfl
          lastA_fst := h.lastA_fst
          lastB_fst := fun _ _ ↦ by simpa using htB
          prefA := h.prefA
          prefB := hprefB
          regime := Or.inr (Or.inr ⟨by simp [heq], by simp; omega⟩) }
      · simpa using parityB_step_fresh h.table.2 hb
  · rw [stepState_odd_of_even π xA xB k erased st hk0 hb]
    have hb2 : st.tmB.length % 2 = 0 := by omega
    rcases h.regime with ⟨heq, hiff⟩ | ⟨hgap, ha1⟩ | ⟨hgap, _⟩
    · have ha0 : st.tmA.length % 2 = 0 := by omega
      have hk0' : k % 2 = 0 := hiff.mpr ha0
      omega
    · have hp : (st.lastB.2 == !st.pA) = false := by
        have hne : st.lastB.2 ≠ !st.pA := by
          rw [h.lastB_snd, ← pA_eq_pB_of_tmA_eq_tmB_add_one h.table hgap ha1]
          cases st.pA <;> decide
        exact beq_false_of_ne hne
      simp only [hp, Bool.and_false]
      refine
        { table := ⟨h.table.1, ?_⟩
          lastA_snd := h.lastA_snd
          lastB_snd := rfl
          lastA_fst := h.lastA_fst
          lastB_fst := h.lastB_fst
          prefA := h.prefA
          prefB := h.prefB
          regime := Or.inr (Or.inl ⟨hgap, ha1⟩) }
      · simpa [h.lastB_snd] using h.table.2
    · have hp : (st.lastB.2 == !st.pA) = true := by
        simp [h.lastB_snd.trans (pB_eq_not_pA_of_tmB_eq_tmA_add_one h.table hgap hb2)]
      have hlastB1 : st.lastB.1 = π.paddedTranscript xA xB st.tmA.length := by
        have h1 := h.lastB_fst (by omega) hb2
        rwa [hgap, Nat.add_sub_cancel] at h1
      cases erased
      · simp only [Bool.not_false, hp, Bool.and_self, ↓reduceIte]
        refine
          { table := ⟨?_, ?_⟩
            lastA_snd := h.lastA_snd
            lastB_snd := rfl
            lastA_fst := fun hmod ↦ by simp at hmod; omega
            lastB_fst := h.lastB_fst
            prefA := prefix_append_singleton st.tmA st.lastB.1 _ h.prefA hlastB1
            prefB := h.prefB
            regime := Or.inl ⟨by simp [hgap],
              ⟨fun _ ↦ by simp; omega, fun _ ↦ by omega⟩⟩ }
        · simpa using parityA_step_recv h.table.1 (by omega)
        · simpa [h.lastB_snd] using h.table.2
      · simp only [Bool.not_true, Bool.false_and]
        refine
          { table := ⟨h.table.1, ?_⟩
            lastA_snd := h.lastA_snd
            lastB_snd := rfl
            lastA_fst := h.lastA_fst
            lastB_fst := h.lastB_fst
            prefA := h.prefA
            prefB := h.prefB
            regime := Or.inr (Or.inr ⟨hgap, hb2⟩) }
        · simpa [h.lastB_snd] using h.table.2

private lemma simStateInvariant_runRounds {X_A X_B : Type*} {n₀ : ℕ}
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) (e : ℕ → Bool) :
    ∀ k : ℕ, SimStateInvariant π xA xB k (runRounds π xA xB e k)
  | 0 => simStateInvariant_init π xA xB
  | k + 1 => by
    by_cases hk : k % 2 = 0
    · exact simStateInvariant_step_even π xA xB k (e k) _
        (simStateInvariant_runRounds π xA xB e k) hk
    · exact simStateInvariant_step_odd π xA xB k (e k) _
        (simStateInvariant_runRounds π xA xB e k) (by omega)

/-- At every round $i$, `roundState π xA xB e i` satisfies `ParityTableInvariant`. -/
theorem parityTableInvariant_roundState {X_A X_B : Type*} {n₀ : ℕ}
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) (e : ℕ → Bool) (i : ℕ) :
    ParityTableInvariant (roundState π xA xB e i) :=
  (simStateInvariant_runRounds π xA xB e (i - 1)).table

/-- At every round $i$ (in particular for $1 \le i \le N$ and $i = N + 1$), the lengths of
Alice's and Bob's estimated transcripts differ by at most $1$:
$\bigl||\tilde{m}_A^{(i)}| - |\tilde{m}_B^{(i)}|\bigr| \le 1$. -/
theorem tm_length_gap_le_one {X_A X_B : Type*} {n₀ : ℕ}
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) (e : ℕ → Bool) (i : ℕ) :
    |(roundState π xA xB e i).tmA.length -
      ((roundState π xA xB e i).tmB.length : ℤ)| ≤ 1 := by
  rw [roundState_def, abs_le]
  rcases (simStateInvariant_runRounds π xA xB e (i - 1)).regime with
    ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega

/-- Whenever $|\tilde{m}_A^{(i)}| \ne |\tilde{m}_B^{(i)}|$ at round $i$, $|\tilde{m}_A^{(i)}|$
is odd and $|\tilde{m}_B^{(i)}|$ is even. -/
theorem tm_length_odd_even_of_ne {X_A X_B : Type*} {n₀ : ℕ}
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) (e : ℕ → Bool) (i : ℕ)
    (hne : (roundState π xA xB e i).tmA.length ≠ (roundState π xA xB e i).tmB.length) :
    Odd (roundState π xA xB e i).tmA.length ∧ Even (roundState π xA xB e i).tmB.length := by
  rw [roundState_def] at hne ⊢
  rw [Nat.odd_iff, Nat.even_iff]
  rcases (simStateInvariant_runRounds π xA xB e (i - 1)).regime with
    ⟨h, _⟩ | ⟨h, ha⟩ | ⟨h, hb⟩
  · exact False.elim (hne h)
  · exact ⟨ha, by omega⟩
  · exact ⟨by omega, hb⟩

/-- At any $1$-indexed round $i \ge 1$ where $|\tilde{m}_A^{(i)}| = |\tilde{m}_B^{(i)}|$:
1. if $|\tilde{m}_A^{(i)}|$ is even, then $i$ is odd;
2. if $|\tilde{m}_A^{(i)}|$ is odd, then $i$ is even. -/
theorem tm_length_parity_of_eq {X_A X_B : Type*} {n₀ : ℕ}
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) (e : ℕ → Bool)
    {i : ℕ} (hi : 1 ≤ i)
    (heq : (roundState π xA xB e i).tmA.length = (roundState π xA xB e i).tmB.length) :
    (Even (roundState π xA xB e i).tmA.length → Odd i) ∧
      (Odd (roundState π xA xB e i).tmA.length → Even i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  simp only [roundState_def, Nat.add_sub_cancel] at heq ⊢
  rcases (simStateInvariant_runRounds π xA xB e k).regime with
    ⟨_, hiff⟩ | ⟨hgap, _⟩ | ⟨hgap, _⟩
  · refine ⟨fun heven ↦ ?_, fun hodd ↦ ?_⟩
    · rw [Nat.odd_iff]
      have hk := hiff.mpr (Nat.even_iff.mp heven)
      omega
    · rw [Nat.even_iff]
      have ha1 := Nat.odd_iff.mp hodd
      have hk : k % 2 ≠ 0 := fun hk0 ↦ by have := hiff.mp hk0; omega
      omega
  · omega
  · omega

/-- If $|\tilde{m}_A^{(i)}| = |\tilde{m}_B^{(i)}|$ at $1$-indexed round $i \ge 1$ and round $i$
has no erasure (`e (i - 1) = false`), then both estimated transcripts grow by $1$. -/
theorem roundState_succ_of_eq_noErase {X_A X_B : Type*} {n₀ : ℕ}
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) (e : ℕ → Bool)
    {i : ℕ} (hi : 1 ≤ i)
    (heq : (roundState π xA xB e i).tmA.length = (roundState π xA xB e i).tmB.length)
    (hne : e (i - 1) = false) :
    (roundState π xA xB e (i + 1)).tmA.length = (roundState π xA xB e i).tmA.length + 1 ∧
      (roundState π xA xB e (i + 1)).tmB.length = (roundState π xA xB e i).tmA.length + 1 := by
  rw [roundState_succ π xA xB e hi, hne]
  have hinv := parityTableInvariant_roundState π xA xB e i
  rcases Nat.even_or_odd (roundState π xA xB e i).tmA.length with heven | hodd
  · have hodd_i := (tm_length_parity_of_eq π xA xB e hi heq).1 heven
    have hr : (i - 1) % 2 = 0 := by have := Nat.odd_iff.mp hodd_i; omega
    exact (stepState_length_of_eq_even π xA xB (i - 1) _ hinv heq heven hr).1
  · have heven_i := (tm_length_parity_of_eq π xA xB e hi heq).2 hodd
    have hr : (i - 1) % 2 = 1 := by have := Nat.even_iff.mp heven_i; omega
    exact (stepState_length_of_eq_odd π xA xB (i - 1) _ hinv heq hodd hr).1

/-- If $|\tilde{m}_A^{(i)}| = |\tilde{m}_B^{(i)}|$ at odd $1$-indexed round $i \ge 1$ and
round $i$ is erased (`e (i - 1) = true`), then
$|\tilde{m}_A^{(i+1)}| = |\tilde{m}_B^{(i+1)}| + 1 = |\tilde{m}_B^{(i)}| + 1$. -/
theorem roundState_succ_of_eq_odd_erase {X_A X_B : Type*} {n₀ : ℕ}
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) (e : ℕ → Bool)
    {i : ℕ} (hi : 1 ≤ i)
    (heq : (roundState π xA xB e i).tmA.length = (roundState π xA xB e i).tmB.length)
    (hodd : Odd i) (her : e (i - 1) = true) :
    (roundState π xA xB e (i + 1)).tmA.length = (roundState π xA xB e i).tmB.length + 1 ∧
      (roundState π xA xB e (i + 1)).tmB.length = (roundState π xA xB e i).tmB.length := by
  rw [roundState_succ π xA xB e hi, her]
  have hinv := parityTableInvariant_roundState π xA xB e i
  have hevenA : Even (roundState π xA xB e i).tmA.length := by
    rcases Nat.even_or_odd (roundState π xA xB e i).tmA.length with h | h
    · exact h
    · have heven_i := (tm_length_parity_of_eq π xA xB e hi heq).2 h
      exact False.elim (Nat.not_even_iff_odd.mpr hodd heven_i)
  have hr : (i - 1) % 2 = 0 := by have := Nat.odd_iff.mp hodd; omega
  exact (stepState_length_of_eq_even π xA xB (i - 1) _ hinv heq hevenA hr).2

/-- If $|\tilde{m}_A^{(i)}| = |\tilde{m}_B^{(i)}|$ at even $1$-indexed round $i \ge 1$ and
round $i$ is erased (`e (i - 1) = true`), then
$|\tilde{m}_B^{(i+1)}| = |\tilde{m}_A^{(i+1)}| + 1 = |\tilde{m}_A^{(i)}| + 1$. -/
theorem roundState_succ_of_eq_even_erase {X_A X_B : Type*} {n₀ : ℕ}
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) (e : ℕ → Bool)
    {i : ℕ} (hi : 1 ≤ i)
    (heq : (roundState π xA xB e i).tmA.length = (roundState π xA xB e i).tmB.length)
    (heven : Even i) (her : e (i - 1) = true) :
    (roundState π xA xB e (i + 1)).tmB.length = (roundState π xA xB e i).tmA.length + 1 ∧
      (roundState π xA xB e (i + 1)).tmA.length = (roundState π xA xB e i).tmA.length := by
  rw [roundState_succ π xA xB e hi, her]
  have hinv := parityTableInvariant_roundState π xA xB e i
  have hoddA : Odd (roundState π xA xB e i).tmA.length := by
    rcases Nat.even_or_odd (roundState π xA xB e i).tmA.length with h | h
    · have hodd_i := (tm_length_parity_of_eq π xA xB e hi heq).1 h
      exact False.elim (Nat.not_odd_iff_even.mpr heven hodd_i)
    · exact h
  have hr : (i - 1) % 2 = 1 := by have := Nat.even_iff.mp heven; omega
  exact (stepState_length_of_eq_odd π xA xB (i - 1) _ hinv heq hoddA hr).2

/-- Combined single-round transcript length evolution from equal lengths across erasure-free,
odd-erased, and even-erased cases. -/
theorem roundState_succ_of_eq {X_A X_B : Type*} {n₀ : ℕ}
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) (e : ℕ → Bool)
    {i : ℕ} (hi : 1 ≤ i)
    (heq : (roundState π xA xB e i).tmA.length = (roundState π xA xB e i).tmB.length) :
    (e (i - 1) = false →
      (roundState π xA xB e (i + 1)).tmA.length = (roundState π xA xB e i).tmA.length + 1 ∧
        (roundState π xA xB e (i + 1)).tmB.length = (roundState π xA xB e i).tmA.length + 1) ∧
    (Odd i → e (i - 1) = true →
      (roundState π xA xB e (i + 1)).tmA.length = (roundState π xA xB e i).tmB.length + 1 ∧
        (roundState π xA xB e (i + 1)).tmB.length = (roundState π xA xB e i).tmB.length) ∧
    (Even i → e (i - 1) = true →
      (roundState π xA xB e (i + 1)).tmB.length = (roundState π xA xB e i).tmA.length + 1 ∧
        (roundState π xA xB e (i + 1)).tmA.length = (roundState π xA xB e i).tmA.length) :=
  ⟨roundState_succ_of_eq_noErase π xA xB e hi heq,
    roundState_succ_of_eq_odd_erase π xA xB e hi heq,
    roundState_succ_of_eq_even_erase π xA xB e hi heq⟩

/-- If $|\tilde{m}_A^{(i)}| = |\tilde{m}_B^{(i)}| + 1$ at odd $1$-indexed round $i \ge 1$, then
without erasures $|\tilde{m}_A^{(i+1)}| = |\tilde{m}_B^{(i+1)}| = |\tilde{m}_A^{(i)}|$, whereas
with an erasure $|\tilde{m}_A^{(i+1)}| = |\tilde{m}_A^{(i)}| = |\tilde{m}_B^{(i+1)}| + 1$. -/
theorem roundState_succ_of_tmA_eq_tmB_add_one_odd {X_A X_B : Type*} {n₀ : ℕ}
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) (e : ℕ → Bool)
    {i : ℕ} (hi : 1 ≤ i)
    (hgap : (roundState π xA xB e i).tmA.length = (roundState π xA xB e i).tmB.length + 1)
    (hodd : Odd i) :
    (e (i - 1) = false →
      (roundState π xA xB e (i + 1)).tmA.length = (roundState π xA xB e i).tmA.length ∧
        (roundState π xA xB e (i + 1)).tmB.length = (roundState π xA xB e i).tmA.length) ∧
    (e (i - 1) = true →
      (roundState π xA xB e (i + 1)).tmA.length = (roundState π xA xB e i).tmA.length ∧
        (roundState π xA xB e (i + 1)).tmB.length + 1 = (roundState π xA xB e i).tmA.length) := by
  have hinv := parityTableInvariant_roundState π xA xB e i
  have hlastA := (simStateInvariant_runRounds π xA xB e (i - 1)).lastA_snd
  have hoddA : Odd (roundState π xA xB e i).tmA.length :=
    (tm_length_odd_even_of_ne π xA xB e i (by omega)).1
  have hr : (i - 1) % 2 = 0 := by have := Nat.odd_iff.mp hodd; omega
  have hstep := stepState_length_of_tmA_eq_tmB_add_one_even π xA xB (i - 1) _ hinv hlastA hgap
    hoddA hr
  refine ⟨fun hne ↦ ?_, fun her ↦ ?_⟩
  · rw [roundState_succ π xA xB e hi, hne]; exact hstep.1
  · rw [roundState_succ π xA xB e hi, her]; exact hstep.2

/-- If $|\tilde{m}_A^{(i)}| = |\tilde{m}_B^{(i)}| + 1$ at even $1$-indexed round $i \ge 1$, then
irrespective of erasures both estimated transcripts remain unchanged in round $i$. -/
theorem roundState_succ_of_tmA_eq_tmB_add_one_even {X_A X_B : Type*} {n₀ : ℕ}
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) (e : ℕ → Bool)
    {i : ℕ} (hi : 1 ≤ i)
    (hgap : (roundState π xA xB e i).tmA.length = (roundState π xA xB e i).tmB.length + 1)
    (heven : Even i) :
    (roundState π xA xB e (i + 1)).tmA = (roundState π xA xB e i).tmA ∧
      (roundState π xA xB e (i + 1)).tmB = (roundState π xA xB e i).tmB := by
  rw [roundState_succ π xA xB e hi]
  have hinv := parityTableInvariant_roundState π xA xB e i
  have hlastB := (simStateInvariant_runRounds π xA xB e (i - 1)).lastB_snd
  have hoddA : Odd (roundState π xA xB e i).tmA.length :=
    (tm_length_odd_even_of_ne π xA xB e i (by omega)).1
  have hr : (i - 1) % 2 = 1 := by have := Nat.even_iff.mp heven; omega
  exact stepState_tm_of_tmA_eq_tmB_add_one_odd π xA xB (i - 1) (e (i - 1)) _ hinv hlastB hgap
    hoddA hr

/-- If $|\tilde{m}_B^{(i)}| = |\tilde{m}_A^{(i)}| + 1$ at even $1$-indexed round $i \ge 1$, then
without erasures $|\tilde{m}_B^{(i+1)}| = |\tilde{m}_A^{(i+1)}| = |\tilde{m}_B^{(i)}|$, whereas
with an erasure $|\tilde{m}_B^{(i+1)}| = |\tilde{m}_B^{(i)}| = |\tilde{m}_A^{(i+1)}| + 1$. -/
theorem roundState_succ_of_tmB_eq_tmA_add_one_even {X_A X_B : Type*} {n₀ : ℕ}
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) (e : ℕ → Bool)
    {i : ℕ} (hi : 1 ≤ i)
    (hgap : (roundState π xA xB e i).tmB.length = (roundState π xA xB e i).tmA.length + 1)
    (heven : Even i) :
    (e (i - 1) = false →
      (roundState π xA xB e (i + 1)).tmB.length = (roundState π xA xB e i).tmB.length ∧
        (roundState π xA xB e (i + 1)).tmA.length = (roundState π xA xB e i).tmB.length) ∧
    (e (i - 1) = true →
      (roundState π xA xB e (i + 1)).tmB.length = (roundState π xA xB e i).tmB.length ∧
        (roundState π xA xB e (i + 1)).tmA.length + 1 = (roundState π xA xB e i).tmB.length) := by
  have hinv := parityTableInvariant_roundState π xA xB e i
  have hlastB := (simStateInvariant_runRounds π xA xB e (i - 1)).lastB_snd
  have hevenB : Even (roundState π xA xB e i).tmB.length :=
    (tm_length_odd_even_of_ne π xA xB e i (by omega)).2
  have hr : (i - 1) % 2 = 1 := by have := Nat.even_iff.mp heven; omega
  have hstep := stepState_length_of_tmB_eq_tmA_add_one_odd π xA xB (i - 1) _ hinv hlastB hgap
    hevenB hr
  refine ⟨fun hne ↦ ?_, fun her ↦ ?_⟩
  · rw [roundState_succ π xA xB e hi, hne]; exact hstep.1
  · rw [roundState_succ π xA xB e hi, her]; exact hstep.2

/-- If $|\tilde{m}_B^{(i)}| = |\tilde{m}_A^{(i)}| + 1$ at odd $1$-indexed round $i \ge 1$, then
irrespective of erasures both estimated transcripts remain unchanged in round $i$. -/
theorem roundState_succ_of_tmB_eq_tmA_add_one_odd {X_A X_B : Type*} {n₀ : ℕ}
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) (e : ℕ → Bool)
    {i : ℕ} (hi : 1 ≤ i)
    (hgap : (roundState π xA xB e i).tmB.length = (roundState π xA xB e i).tmA.length + 1)
    (hodd : Odd i) :
    (roundState π xA xB e (i + 1)).tmA = (roundState π xA xB e i).tmA ∧
      (roundState π xA xB e (i + 1)).tmB = (roundState π xA xB e i).tmB := by
  rw [roundState_succ π xA xB e hi]
  have hinv := parityTableInvariant_roundState π xA xB e i
  have hlastA := (simStateInvariant_runRounds π xA xB e (i - 1)).lastA_snd
  have hevenB : Even (roundState π xA xB e i).tmB.length :=
    (tm_length_odd_even_of_ne π xA xB e i (by omega)).2
  have hr : (i - 1) % 2 = 0 := by have := Nat.odd_iff.mp hodd; omega
  exact stepState_tm_of_tmB_eq_tmA_add_one_even π xA xB (i - 1) (e (i - 1)) _ hinv hlastA hgap
    hevenB hr

/-- At every round $i$, every entry of Alice's and Bob's estimated transcripts $\tilde{m}_A^{(i)}$
and $\tilde{m}_B^{(i)}$ agrees with the padded transcript of $\pi$. -/
theorem tm_isPrefix_paddedTranscript {X_A X_B : Type*} {n₀ : ℕ}
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) (e : ℕ → Bool) (i : ℕ) :
    (∀ (k : ℕ) (hk : k < (roundState π xA xB e i).tmA.length),
      (roundState π xA xB e i).tmA[k] = π.paddedTranscript xA xB k) ∧
    (∀ (k : ℕ) (hk : k < (roundState π xA xB e i).tmB.length),
      (roundState π xA xB e i).tmB[k] = π.paddedTranscript xA xB k) :=
  ⟨(simStateInvariant_runRounds π xA xB e (i - 1)).prefA,
    (simStateInvariant_runRounds π xA xB e (i - 1)).prefB⟩

/-- If after $N$ simulation rounds the combined estimated transcript length satisfies
$|\tilde{m}_A^{(N+1)}| + |\tilde{m}_B^{(N+1)}| \ge 2n_0$, then both Alice and Bob recover the
exact $n_0$-bit transcript of $\pi$. -/
theorem sim_correct_of_sum_length_ge {X_A X_B : Type*} {n₀ N : ℕ}
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) (e : ℕ → Bool)
    (hsum : (roundState π xA xB e (N + 1)).tmA.length +
      (roundState π xA xB e (N + 1)).tmB.length ≥ 2 * n₀) :
    simEstimateA n₀ (roundState π xA xB e (N + 1)) = π.transcript xA xB ∧
      simEstimateB n₀ (roundState π xA xB e (N + 1)) = π.transcript xA xB := by
  have hgap := abs_le.mp (tm_length_gap_le_one π xA xB e (N + 1))
  have hlenA : n₀ ≤ (roundState π xA xB e (N + 1)).tmA.length := by omega
  have hlenB : n₀ ≤ (roundState π xA xB e (N + 1)).tmB.length := by omega
  obtain ⟨hprefA, hprefB⟩ := tm_isPrefix_paddedTranscript π xA xB e (N + 1)
  refine ⟨funext fun r ↦ ?_, funext fun r ↦ ?_⟩
  · have hrA : r.1 < (roundState π xA xB e (N + 1)).tmA.length := lt_of_lt_of_le r.2 hlenA
    simp [hrA, hprefA r.1 hrA]
  · have hrB : r.1 < (roundState π xA xB e (N + 1)).tmB.length := lt_of_lt_of_le r.2 hlenB
    simp [hrB, hprefB r.1 hrB]

end ProgressAnalysis

/-! ### Non-Vacuity and Sharpness Witnesses on a Two-Bit Alternating Protocol -/

section NonVacuityWitnesses

/-- Concrete nontrivial $2$-bit alternating protocol on `Bool × Bool`: Alice sends her input bit
$x_A$ in round $0$, and Bob sends $x_A \oplus x_B$ in round $1$. -/
def exProtocol : AlternatingProtocol Bool Bool 2 where
  aliceNext _ xA _ := xA
  bobNext r xB hist := if h : 0 < r.1 then bne (hist ⟨0, h⟩) xB else xB

/-- Definitional equality unfolding `exProtocol`. -/
lemma exProtocol_def :
    exProtocol =
      ⟨fun _ xA _ ↦ xA, fun r xB hist ↦ if h : 0 < r.1 then bne (hist ⟨0, h⟩) xB else xB⟩ :=
  rfl

/-- First transcript bit of `exProtocol` equals Alice's input $x_A$. -/
@[simp, grind =] lemma exProtocol_transcript_zero (xA xB : Bool) :
    exProtocol.transcript xA xB 0 = xA :=
  exProtocol.transcript_apply_even xA xB 0 rfl

/-- Second transcript bit of `exProtocol` equals `bne xA xB`. -/
@[simp, grind =] lemma exProtocol_transcript_one (xA xB : Bool) :
    exProtocol.transcript xA xB 1 = bne xA xB := by
  have h := exProtocol.transcript_apply_odd xA xB 1 rfl
  have hb : exProtocol.bobNext 1 xB
      (fun j ↦ exProtocol.transcript xA xB ⟨j.1, lt_trans j.2 Nat.one_lt_two⟩) =
      bne (exProtocol.transcript xA xB ⟨0, lt_trans Nat.zero_lt_one Nat.one_lt_two⟩) xB := rfl
  have h0 : exProtocol.transcript xA xB ⟨0, lt_trans Nat.zero_lt_one Nat.one_lt_two⟩ = xA :=
    exProtocol_transcript_zero xA xB
  rw [h, hb, h0]

private lemma exProtocol_noErase_lengths (xA xB : Bool) :
    ∀ k : ℕ,
      (roundState exProtocol xA xB (fun _ ↦ false) (k + 1)).tmA.length = k ∧
      (roundState exProtocol xA xB (fun _ ↦ false) (k + 1)).tmB.length = k
  | 0 => by simp
  | k + 1 => by
    obtain ⟨hA, hB⟩ := exProtocol_noErase_lengths xA xB k
    obtain ⟨hA', hB'⟩ := roundState_succ_of_eq_noErase exProtocol xA xB (fun _ ↦ false)
      (Nat.succ_pos k) (hA.trans hB.symm) rfl
    exact ⟨hA'.trans (congrArg (· + 1) hA), hB'.trans (congrArg (· + 1) hA)⟩

/-- Non-vacuity witness: running $2$ erasure-free rounds of the simulation on `exProtocol`
achieves combined transcript length $4 = 2n_0$ and recovers `exProtocol.transcript xA xB`. -/
theorem exProtocol_sim_correct_noErase (xA xB : Bool) :
    (roundState exProtocol xA xB (fun _ ↦ false) 3).tmA.length +
      (roundState exProtocol xA xB (fun _ ↦ false) 3).tmB.length = 4 ∧
    simEstimateA 2 (roundState exProtocol xA xB (fun _ ↦ false) 3) =
      exProtocol.transcript xA xB ∧
    simEstimateB 2 (roundState exProtocol xA xB (fun _ ↦ false) 3) =
      exProtocol.transcript xA xB := by
  obtain ⟨hA, hB⟩ := exProtocol_noErase_lengths xA xB 2
  have hA3 : (roundState exProtocol xA xB (fun _ ↦ false) 3).tmA.length = 2 := hA
  have hB3 : (roundState exProtocol xA xB (fun _ ↦ false) 3).tmB.length = 2 := hB
  have hlen : (roundState exProtocol xA xB (fun _ ↦ false) 3).tmA.length +
      (roundState exProtocol xA xB (fun _ ↦ false) 3).tmB.length = 4 := by omega
  obtain ⟨h1, h2⟩ := sim_correct_of_sum_length_ge exProtocol xA xB (fun _ ↦ false) (N := 2)
    (by omega)
  exact ⟨hlen, h1, h2⟩

/-- Non-vacuity witness with channel erasure: erasing round $1$ (`e 0 = true`) and running $4$
rounds reaches combined length $4 \ge 2n_0$ and still recovers `exProtocol.transcript xA xB`. -/
theorem exProtocol_sim_correct_with_erasure (xA xB : Bool) :
    (roundState exProtocol xA xB (fun r ↦ decide (r = 0)) 5).tmA.length +
      (roundState exProtocol xA xB (fun r ↦ decide (r = 0)) 5).tmB.length = 4 ∧
    simEstimateA 2 (roundState exProtocol xA xB (fun r ↦ decide (r = 0)) 5) =
      exProtocol.transcript xA xB ∧
    simEstimateB 2 (roundState exProtocol xA xB (fun r ↦ decide (r = 0)) 5) =
      exProtocol.transcript xA xB := by
  let e : ℕ → Bool := fun r ↦ decide (r = 0)
  obtain ⟨h2A, h2B⟩ := roundState_succ_of_eq_odd_erase exProtocol xA xB e le_rfl rfl
    (by decide) rfl
  have h2A' : (roundState exProtocol xA xB e 2).tmA.length = 1 := by simpa using h2A
  have h2B' : (roundState exProtocol xA xB e 2).tmB.length = 0 := by simpa using h2B
  have h2gap : (roundState exProtocol xA xB e 2).tmA.length =
      (roundState exProtocol xA xB e 2).tmB.length + 1 := by omega
  obtain ⟨h3A, h3B⟩ := roundState_succ_of_tmA_eq_tmB_add_one_even exProtocol xA xB e
    (by omega) h2gap (by decide)
  have h3A' : (roundState exProtocol xA xB e 3).tmA.length = 1 := by
    simpa [h2A'] using congrArg List.length h3A
  have h3B' : (roundState exProtocol xA xB e 3).tmB.length = 0 := by
    simpa [h2B'] using congrArg List.length h3B
  have h3gap : (roundState exProtocol xA xB e 3).tmA.length =
      (roundState exProtocol xA xB e 3).tmB.length + 1 := by omega
  obtain ⟨h4A, h4B⟩ := (roundState_succ_of_tmA_eq_tmB_add_one_odd exProtocol xA xB e
    (by omega) h3gap (by decide)).1 rfl
  have h4A' : (roundState exProtocol xA xB e 4).tmA.length = 1 := by simpa [h3A'] using h4A
  have h4B' : (roundState exProtocol xA xB e 4).tmB.length = 1 := by simpa [h3A'] using h4B
  obtain ⟨h5A, h5B⟩ := roundState_succ_of_eq_noErase exProtocol xA xB e
    (by omega) (h4A'.trans h4B'.symm) rfl
  have h5A' : (roundState exProtocol xA xB e 5).tmA.length = 2 := by simpa [h4A'] using h5A
  have h5B' : (roundState exProtocol xA xB e 5).tmB.length = 2 := by simpa [h4A'] using h5B
  have hlen : (roundState exProtocol xA xB e 5).tmA.length +
      (roundState exProtocol xA xB e 5).tmB.length = 4 := by omega
  obtain ⟨hA, hB⟩ := sim_correct_of_sum_length_ge exProtocol xA xB e (N := 4) (by omega)
  exact ⟨hlen, hA, hB⟩

/-- Non-vacuity witness beyond $n_0$: running $4$ erasure-free rounds pads transcripts with
`false` past index $2$ (combined length $8$) while `simEstimateA` and `simEstimateB` truncate back
to `exProtocol.transcript xA xB`. -/
theorem exProtocol_sim_correct_beyond_horizon (xA xB : Bool) :
    (roundState exProtocol xA xB (fun _ ↦ false) 5).tmA.length +
      (roundState exProtocol xA xB (fun _ ↦ false) 5).tmB.length = 8 ∧
    simEstimateA 2 (roundState exProtocol xA xB (fun _ ↦ false) 5) =
      exProtocol.transcript xA xB ∧
    simEstimateB 2 (roundState exProtocol xA xB (fun _ ↦ false) 5) =
      exProtocol.transcript xA xB := by
  obtain ⟨hA, hB⟩ := exProtocol_noErase_lengths xA xB 4
  have hA5 : (roundState exProtocol xA xB (fun _ ↦ false) 5).tmA.length = 4 := hA
  have hB5 : (roundState exProtocol xA xB (fun _ ↦ false) 5).tmB.length = 4 := hB
  have hlen : (roundState exProtocol xA xB (fun _ ↦ false) 5).tmA.length +
      (roundState exProtocol xA xB (fun _ ↦ false) 5).tmB.length = 8 := by omega
  obtain ⟨h1, h2⟩ := sim_correct_of_sum_length_ge exProtocol xA xB (fun _ ↦ false) (N := 4)
    (by omega)
  exact ⟨hlen, h1, h2⟩

/-- Sharpness witness: when all $4$ rounds are erased (`e = fun _ ↦ true`), the combined
transcript length is $1 < 4$ and Bob's estimate fails to match `exProtocol.transcript true false`.
-/
theorem exProtocol_sim_incorrect_all_erased :
    (roundState exProtocol true false (fun _ ↦ true) 5).tmA.length +
      (roundState exProtocol true false (fun _ ↦ true) 5).tmB.length = 1 ∧
    simEstimateB 2 (roundState exProtocol true false (fun _ ↦ true) 5) ≠
      exProtocol.transcript true false := by
  let e : ℕ → Bool := fun _ ↦ true
  change (roundState exProtocol true false e 5).tmA.length +
      (roundState exProtocol true false e 5).tmB.length = 1 ∧
    simEstimateB 2 (roundState exProtocol true false e 5) ≠
      exProtocol.transcript true false
  obtain ⟨h2A, h2B⟩ := roundState_succ_of_eq_odd_erase exProtocol true false e le_rfl rfl
    (by decide) rfl
  have h2A' : (roundState exProtocol true false e 2).tmA.length = 1 := by simpa using h2A
  have h2B' : (roundState exProtocol true false e 2).tmB.length = 0 := by simpa using h2B
  have h2gap : (roundState exProtocol true false e 2).tmA.length =
      (roundState exProtocol true false e 2).tmB.length + 1 := by omega
  obtain ⟨h3A, h3B⟩ := roundState_succ_of_tmA_eq_tmB_add_one_even exProtocol true false e
    (by omega) h2gap (by decide)
  have h3A' : (roundState exProtocol true false e 3).tmA.length = 1 := by
    simpa [h2A'] using congrArg List.length h3A
  have h3B' : (roundState exProtocol true false e 3).tmB.length = 0 := by
    simpa [h2B'] using congrArg List.length h3B
  have h3gap : (roundState exProtocol true false e 3).tmA.length =
      (roundState exProtocol true false e 3).tmB.length + 1 := by omega
  obtain ⟨h4A, h4B⟩ := (roundState_succ_of_tmA_eq_tmB_add_one_odd exProtocol true false e
    (by omega) h3gap (by decide)).2 rfl
  have h4A' : (roundState exProtocol true false e 4).tmA.length = 1 := by simpa [h3A'] using h4A
  have h4B' : (roundState exProtocol true false e 4).tmB.length = 0 := by
    have : (roundState exProtocol true false e 4).tmB.length + 1 = 1 := by simpa [h3A'] using h4B
    omega
  have h4gap : (roundState exProtocol true false e 4).tmA.length =
      (roundState exProtocol true false e 4).tmB.length + 1 := by omega
  obtain ⟨h5A, h5B⟩ := roundState_succ_of_tmA_eq_tmB_add_one_even exProtocol true false e
    (by omega) h4gap (by decide)
  have h5A' : (roundState exProtocol true false e 5).tmA.length = 1 := by
    simpa [h4A'] using congrArg List.length h5A
  have h5B' : (roundState exProtocol true false e 5).tmB.length = 0 := by
    simpa [h4B'] using congrArg List.length h5B
  refine ⟨by omega, fun h ↦ ?_⟩
  have h0 := congr_fun h 0
  simp only [simEstimateB_apply, exProtocol_transcript_zero] at h0
  split_ifs at h0 with hlt
  omega

end NonVacuityWitnesses

end Papers.arxiv_2401_15355
