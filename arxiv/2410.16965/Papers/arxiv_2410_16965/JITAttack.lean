module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamie J. Pont, Joseph J. Kearney, Jack
   Moyler, Carlos A. Perez-Delgado, "Downtime Required for Bitcoin Quantum-Safety",
   arXiv:2410.16965, https://arxiv.org/abs/2410.16965. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_16965.DowntimeBounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Just-in-Time (JIT) Quantum Attacks and the Quantum-Safe Deadline

Formalizes Section 2 (`\label{sec:jit}`, `main.tex:68-86`) and its synthesis with the Section 4
downtime lower bounds (Abstract, Section 1, and Section 5) of Pont, Kearney, Moyler, and
Perez-Delgado, *"Downtime Required for Bitcoin Quantum-Safety"* (`arXiv:2410.16965`).

## Main definitions

* `ecdsaQuantumGates` and `keyRecoverySeconds`: quantum circuit gate-count model (`m^2` logical
  gates for an `m`-bit ECDSA key) and key-recovery latency at an effective logical clock speed
  (`main.tex:84`).
* `UTXOSpendEvent` and `JITAttacker`: mempool front-running model for post-BIP-16 hashed-output
  UTXOs whose public keys are revealed only when broadcast into the transaction pool
  (`main.tex:74-82`).
* `UTXOSpendEvent.IsJITHijacked` and `UTXOSpendEvent.IsJITSafe`: mempool race vulnerability and
  safety predicates.

## Main results

* `ecdsa256_quantum_gates`, `ecdsa256_crack_time_1kHz`, and `ecdsa256_crack_time_lt_blockTime`:
  breaking a `256`-bit ECDSA key requires `65,536` logical gates, taking `65.536` seconds
  (`≈ 66` seconds) at a `1 kHz` effective clock speed, strictly within the `600`-second
  (`10`-minute) Bitcoin blocktime (`main.tex:84`).
* `jit_hijack_ignores_hidden_key`: even when a UTXO's public key was never previously exposed
  on-chain (`priorPublicKeyExposed = false`, post-BIP-16), broadcasting a spend or upgrade at or
  after quantum arrival time `T_Q` is hijacked whenever `crackTime + frontRunOverhead` is
  strictly less than the confirmation delay (`main.tex:76-82`).
* `jit_safe_requires_broadcast_before_arrival`: preventing JIT hijacking requires every vulnerable
  UTXO's spend/upgrade transaction to be broadcast strictly before `T_Q` (`main.tex:86`).
* `quantum_safe_lead_time_ecdsa_2024` and `quantum_safe_lead_time_ecdsa_2024_from_jit_safety`:
  combines the Section 2 JIT deadline with the Section 4 downtime lower bounds, proving that any
  JIT-safe June 2024 Bitcoin ECDSA upgrade must begin strictly more than `1,827.96` hours
  (`> 76.16` days) before `T_Q` even at `100%` bandwidth, and strictly more than `7,311.83`
  hours (`> 304.66` days) before `T_Q` at `25%` bandwidth.
* `jit_attack_256bit_1kHz_witness`: unconditional non-vacuity witness on a post-BIP-16 UTXO.
-/

public section

namespace Papers.arxiv_2410_16965

/-! ### Quantum Circuit Depth and Key-Recovery Timing (Section 2, `main.tex:84`) -/

/-- Bitcoin ECDSA key search space in bits (`256` bits; `main.tex:84`). -/
abbrev bitcoinECDSAKeyBits : ℕ := 256

/-- Modest effective logical quantum clock speed in Hz (`1 kHz = 1,000` logical ops/sec;
`main.tex:84`). -/
abbrev modestQuantumClockHz : ℚ := 1000

/-- Bitcoin target blocktime in seconds (`10` minutes = `600` seconds; `main.tex:82-84`). -/
abbrev blockTimeSeconds : ℚ := 600

/-- Bitcoin target blocktime in hours (`1/6` hour = `10` minutes). -/
abbrev blockTimeHours : ℚ := 1 / 6

/-- Quantum logical gate estimate `m^2` for breaking an `m`-bit ECDSA key (`main.tex:84`). -/
def ecdsaQuantumGates (m : ℕ) : ℕ :=
  m ^ 2

/-- Key-recovery time in seconds given `gates` logical gates and effective clock speed `clockHz`
(in logical operations per second). -/
def keyRecoverySeconds (gates : ℕ) (clockHz : ℚ) : ℚ :=
  (gates : ℚ) / clockHz

@[simp]
theorem ecdsaQuantumGates_eq (m : ℕ) : ecdsaQuantumGates m = m ^ 2 := by
  simp [ecdsaQuantumGates]

@[simp]
theorem keyRecoverySeconds_eq (gates : ℕ) (clockHz : ℚ) :
    keyRecoverySeconds gates clockHz = (gates : ℚ) / clockHz := by
  simp [keyRecoverySeconds]

/-- Higher effective clock speed reduces key-recovery latency. -/
theorem keyRecoverySeconds_anti_clock {gates : ℕ} {f₁ f₂ : ℚ}
    (hf₁ : 0 < f₁) (hle : f₁ ≤ f₂) :
    keyRecoverySeconds gates f₂ ≤ keyRecoverySeconds gates f₁ := by
  simp only [keyRecoverySeconds_eq]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg gates) hf₁ hle

/-- Section 2 (`main.tex:84`): a `256`-bit ECDSA key requires `256^2 = 65,536` logical gates. -/
theorem ecdsa256_quantum_gates :
    ecdsaQuantumGates bitcoinECDSAKeyBits = 65_536 := by
  simp only [ecdsaQuantumGates_eq]
  decide

/-- Section 2 (`main.tex:84`): at an effective `1 kHz` logical clock speed, cracking a `256`-bit
ECDSA key takes `65.536` seconds (`8192 / 125` s), rounding to `66` seconds. -/
theorem ecdsa256_crack_time_1kHz :
    keyRecoverySeconds (ecdsaQuantumGates bitcoinECDSAKeyBits) modestQuantumClockHz = 8192 / 125 ∧
      65 < keyRecoverySeconds (ecdsaQuantumGates bitcoinECDSAKeyBits) modestQuantumClockHz ∧
      keyRecoverySeconds (ecdsaQuantumGates bitcoinECDSAKeyBits) modestQuantumClockHz < 66 := by
  rw [ecdsa256_quantum_gates, keyRecoverySeconds_eq]
  norm_num

/-- Section 2 (`main.tex:82-84`): at `1 kHz`, cracking `256`-bit ECDSA (`65.536` s) completes
comfortably within the `600`-second (`10`-minute) Bitcoin blocktime, leaving `> 534` seconds of
front-running margin. -/
theorem ecdsa256_crack_time_lt_blockTime :
    keyRecoverySeconds (ecdsaQuantumGates bitcoinECDSAKeyBits) modestQuantumClockHz <
        blockTimeSeconds ∧
      534 < blockTimeSeconds -
        keyRecoverySeconds (ecdsaQuantumGates bitcoinECDSAKeyBits) modestQuantumClockHz := by
  rw [ecdsa256_quantum_gates, keyRecoverySeconds_eq]
  norm_num

/-- Any quantum computer with effective logical clock speed exceeding `8192 / 75 ≈ 109.23 Hz`
breaks `256`-bit ECDSA strictly within the `600`-second Bitcoin blocktime. -/
theorem ecdsa256_crack_time_lt_blockTime_of_clock_gt {clockHz : ℚ}
    (hclock : (8192 : ℚ) / 75 < clockHz) :
    keyRecoverySeconds (ecdsaQuantumGates bitcoinECDSAKeyBits) clockHz < blockTimeSeconds := by
  rw [ecdsa256_quantum_gates, keyRecoverySeconds_eq]
  have hpos : (0 : ℚ) < clockHz := by linarith
  rw [div_lt_iff₀ hpos]
  dsimp only [blockTimeSeconds]
  norm_num
  linarith

/-! ### Mempool Front-Running and JIT Quantum Attack Model (Section 2, `main.tex:74-86`) -/

/-- A UTXO spend or upgrade transaction event in the Bitcoin mempool (`main.tex:74-82`). Time is
measured in a common rational unit (e.g., seconds or hours). -/
@[ext]
structure UTXOSpendEvent where
  /-- Whether the UTXO's public key was already exposed on-chain prior to this spend (`false` for
  post-BIP-16 hashed-output UTXOs; `main.tex:74-78`). -/
  priorPublicKeyExposed : Bool
  /-- Time at which the owner broadcasts the transaction, divulging the public key into the
  mempool. -/
  broadcastTime : ℚ
  /-- Time at which the owner's transaction is confirmed in a mined block. -/
  confirmTime : ℚ
  deriving DecidableEq

/-- A quantum attacker capable of Just-in-Time (JIT) key recovery and transaction front-running
(`main.tex:78-82`). -/
@[ext]
structure JITAttacker where
  /-- Time `T_Q` at which an ECDSA-breaking quantum computer becomes operational. -/
  arrivalTime : ℚ
  /-- Key-recovery latency `t_crack` once the target public key is observed in the mempool. -/
  crackTime : ℚ
  /-- Additional latency for broadcasting and prioritizing a competing spend (e.g. via higher
  miner fee or quantum mining advantage; `main.tex:80`). -/
  frontRunOverhead : ℚ
  deriving DecidableEq

namespace UTXOSpendEvent

/-- A UTXO spend event is **JIT-hijackable** (`main.tex:78-82`) when the attacker, starting as
soon as both the quantum device exists (`arrivalTime`) and the public key enters the mempool
(`broadcastTime`), recovers the private key and broadcasts a prioritized competing spend strictly
before the owner's transaction confirms (`confirmTime`). -/
def IsJITHijacked (att : JITAttacker) (ev : UTXOSpendEvent) : Prop :=
  max ev.broadcastTime att.arrivalTime + att.crackTime + att.frontRunOverhead < ev.confirmTime

/-- A UTXO spend event is **JIT-safe** against `att` when `att` cannot hijack it before
confirmation. -/
def IsJITSafe (att : JITAttacker) (ev : UTXOSpendEvent) : Prop :=
  ¬ ev.IsJITHijacked att

theorem isJITHijacked_iff (att : JITAttacker) (ev : UTXOSpendEvent) :
    ev.IsJITHijacked att ↔
      max ev.broadcastTime att.arrivalTime + att.crackTime + att.frontRunOverhead <
        ev.confirmTime := by
  simp [IsJITHijacked]

theorem isJITSafe_iff (att : JITAttacker) (ev : UTXOSpendEvent) :
    ev.IsJITSafe att ↔
      ev.confirmTime ≤
        max ev.broadcastTime att.arrivalTime + att.crackTime + att.frontRunOverhead := by
  simp [IsJITSafe, IsJITHijacked]

/-- **Section 2 Core Argument (`main.tex:76-82`)**: even when a UTXO's public key was never
previously divulged (`priorPublicKeyExposed = false`, post-BIP-16 hashed output), attempting to
spend or upgrade it at or after `att.arrivalTime` is JIT-hijacked whenever
`crackTime + frontRunOverhead < confirmTime - broadcastTime`. -/
theorem jit_hijack_ignores_hidden_key {att : JITAttacker} {ev : UTXOSpendEvent}
    (hpost : att.arrivalTime ≤ ev.broadcastTime)
    (hfast : att.crackTime + att.frontRunOverhead < ev.confirmTime - ev.broadcastTime) :
    ev.IsJITHijacked att := by
  rw [isJITHijacked_iff, max_eq_left hpost]
  linarith

/-- **Quantum-Safe Broadcast Deadline (`main.tex:86`)**: if a spend waits at least `blockTime` in
the mempool before confirmation and `att.crackTime + att.frontRunOverhead < blockTime`, then any
JIT-safe spend must be broadcast strictly before `att.arrivalTime`. -/
theorem jit_safe_requires_broadcast_before_arrival {att : JITAttacker} {ev : UTXOSpendEvent}
    {blockTime : ℚ}
    (hdelay : ev.broadcastTime + blockTime ≤ ev.confirmTime)
    (hfast : att.crackTime + att.frontRunOverhead < blockTime)
    (hsafe : ev.IsJITSafe att) :
    ev.broadcastTime < att.arrivalTime := by
  by_contra hnot
  push Not at hnot
  have hhij : ev.IsJITHijacked att :=
    jit_hijack_ignores_hidden_key hnot (by linarith)
  exact hsafe hhij

/-- Even for transactions broadcast before `att.arrivalTime`, JIT safety requires confirmation no
later than `att.arrivalTime + att.crackTime + att.frontRunOverhead`. -/
theorem jit_safe_confirm_le_arrival_plus_crack {att : JITAttacker} {ev : UTXOSpendEvent}
    (hsafe : ev.IsJITSafe att) :
    ev.confirmTime ≤ att.arrivalTime + att.crackTime + att.frontRunOverhead ∨
      ev.confirmTime ≤ ev.broadcastTime + att.crackTime + att.frontRunOverhead := by
  rw [isJITSafe_iff] at hsafe
  rcases le_total ev.broadcastTime att.arrivalTime with hle | hle
  · left
    rw [max_eq_right hle] at hsafe
    exact hsafe
  · right
    rw [max_eq_left hle] at hsafe
    exact hsafe

end UTXOSpendEvent

/-! ### Combined Quantum-Safe Deadline Theorems (Abstract, Sections 1, 2, 4, and 5) -/

/-- **Combined Quantum-Safe Lead-Time Bound (Abstract `main.tex:36`, §1 `main.tex:63-65`,
§2 `main.tex:86`)**: any valid interleaved June 2024 Bitcoin ECDSA upgrade starting at
`startHours` and completing by quantum arrival time `quantumArrivalHours` requires lead time
strictly exceeding the Table 1 lower bounds (`> 1827.96` h / `> 76.16` d at `100%`,
`> 3655.92` h at `50%`, `> 7311.83` h at `25%`). -/
theorem quantum_safe_lead_time_ecdsa_2024 {metaWU aggWitnessWU : ℕ} {s : InterleavedSchedule}
    {startHours quantumArrivalHours : ℚ}
    (hvalid : s.Valid maxBlockWU metaWU aggWitnessWU utxosJune2024 0)
    (hdeadline : startHours + blocksToHours s.totalBlocks ≤ quantumArrivalHours) :
    (s.bandwidth = 1 →
      (182796 : ℚ) / 100 < quantumArrivalHours - startHours ∧
        (7616 : ℚ) / 100 < (quantumArrivalHours - startHours) / 24) ∧
    (s.bandwidth = 1 / 2 →
      (365592 : ℚ) / 100 < quantumArrivalHours - startHours ∧
        (15233 : ℚ) / 100 < (quantumArrivalHours - startHours) / 24) ∧
    (s.bandwidth = 1 / 4 →
      (731183 : ℚ) / 100 < quantumArrivalHours - startHours ∧
        (30466 : ℚ) / 100 < (quantumArrivalHours - startHours) / 24) := by
  have htab := interleaved_ecdsa_2024_table1 hvalid
  have hday := blocksToDays_eq_hours_div_24 s.totalBlocks
  refine ⟨?_, ?_, ?_⟩
  · intro hβ
    obtain ⟨hh, hd⟩ := htab.2.2.2 hβ
    rw [hday] at hd
    exact ⟨by linarith, by linarith⟩
  · intro hβ
    obtain ⟨hh, hd⟩ := htab.2.1 hβ
    rw [hday] at hd
    exact ⟨by linarith, by linarith⟩
  · intro hβ
    obtain ⟨hh, hd⟩ := htab.1 hβ
    rw [hday] at hd
    exact ⟨by linarith, by linarith⟩

/-- **End-to-End JIT-Safety Deadline Theorem (`main.tex:36, 84-86, 194`)**: suppose a full-bandwidth
(`β = 1`) June 2024 ECDSA upgrade starts at `startHours`, and the final block's UTXO upgrade
transaction is broadcast at `startHours + blocksToHours (s.totalBlocks - 1)` and confirmed at
`startHours + blocksToHours s.totalBlocks`. If that final upgrade event is JIT-safe against an
attacker with `crackTime + frontRunOverhead < blockTimeHours` (`1/6` hour = `10` minutes, e.g.
the `1 kHz` 256-bit ECDSA attacker at `65.536` seconds), then even without assuming confirmation
precedes `att.arrivalTime`, the lead time `att.arrivalTime - startHours` strictly exceeds
`1,827.96` hours (`> 76.16` days). -/
theorem quantum_safe_lead_time_ecdsa_2024_from_jit_safety {metaWU aggWitnessWU : ℕ}
    {s : InterleavedSchedule} {att : JITAttacker} {startHours : ℚ}
    (hvalid : s.Valid maxBlockWU metaWU aggWitnessWU utxosJune2024 0)
    (hβ : s.bandwidth = 1)
    (hfast : att.crackTime + att.frontRunOverhead < blockTimeHours)
    (hfinalSafe :
      ({ priorPublicKeyExposed := false
         broadcastTime := startHours + blocksToHours (s.totalBlocks - 1)
         confirmTime := startHours + blocksToHours s.totalBlocks } : UTXOSpendEvent).IsJITSafe
        att) :
    (182796 : ℚ) / 100 < att.arrivalTime - startHours ∧
      (7616 : ℚ) / 100 < (att.arrivalTime - startHours) / 24 := by
  have hm := interleaved_ecdsa_2024_upgradeBlocks_ge hvalid
  have hlen : (s.upgradeBlocks.length : ℚ) ≤ s.bandwidth * (s.totalBlocks : ℚ) :=
    (InterleavedSchedule.valid_iff _ _ _ _ _ _).mp hvalid |>.2.2.1
  rw [hβ, one_mul] at hlen
  have htot : 10_969 ≤ s.totalBlocks := by
    have h1 : (10_969 : ℚ) ≤ (s.totalBlocks : ℚ) := (Nat.cast_le.mpr hm).trans hlen
    exact Nat.cast_le.mp h1
  have hdelay :
      (startHours + blocksToHours (s.totalBlocks - 1)) + blockTimeHours ≤
        startHours + blocksToHours s.totalBlocks := by
    have hsub : ((s.totalBlocks - 1 : ℕ) : ℚ) = (s.totalBlocks : ℚ) - 1 :=
      Nat.cast_sub (by omega : 1 ≤ s.totalBlocks)
    simp only [blocksToHours_eq_div, blockTimeHours]
    rw [hsub]
    linarith
  have hpre := UTXOSpendEvent.jit_safe_requires_broadcast_before_arrival hdelay hfast hfinalSafe
  have hpred : (10_968 : ℚ) ≤ ((s.totalBlocks - 1 : ℕ) : ℚ) := by
    have : 10_968 ≤ s.totalBlocks - 1 := by omega
    exact Nat.cast_le.mpr this
  simp only [blocksToHours_eq_div] at hpre
  constructor <;> linarith

/-- Unconditional non-vacuity witness for Section 2 (`main.tex:78-84`): a post-BIP-16 UTXO whose
public key was never previously exposed (`priorPublicKeyExposed = false`), broadcast at `T_Q`
with a `600`-second confirmation delay and `10`-second attacker front-running latency, is
genuinely JIT-hijacked by a `1 kHz` quantum computer breaking `256`-bit ECDSA (`65.536` s). -/
theorem jit_attack_256bit_1kHz_witness :
    let att : JITAttacker :=
      { arrivalTime := 0
        crackTime := keyRecoverySeconds (ecdsaQuantumGates bitcoinECDSAKeyBits)
          modestQuantumClockHz
        frontRunOverhead := 10 }
    let ev : UTXOSpendEvent :=
      { priorPublicKeyExposed := false
        broadcastTime := 0
        confirmTime := blockTimeSeconds }
    ev.priorPublicKeyExposed = false ∧
      att.crackTime < blockTimeSeconds ∧
      ev.IsJITHijacked att := by
  refine ⟨rfl, ecdsa256_crack_time_lt_blockTime.1, ?_⟩
  apply UTXOSpendEvent.jit_hijack_ignores_hidden_key le_rfl
  rw [ecdsa256_quantum_gates, keyRecoverySeconds_eq]
  norm_num

end Papers.arxiv_2410_16965
