module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Aaronson, Sabee Grewal, Vishnu Iyer,
   Simon C. Marshall, Ronak Ramachandran, "PDQMA = DQMA = NEXP: QMA With Hidden Variables and
   Non-collapsing Measurements", arXiv:2403.02543, https://arxiv.org/abs/2403.02543. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Classical
public import CslibFrontier.Computability.Circuit.Quantum.Code
public import Papers.arxiv_2403_02543.JuggleHashCore

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hash-Assisted Juggle Subroutines

Constructs the remapped 5-segment circuits `hashJuggleStep` and `hashEscapeStep` from any clean
reversible hash family (`exists_cleanHashCircuitFamily`), proves their well-formedness,
block-invariance, self-inverse state identity, isolated-seed block reduction
(`hashStep_isolated_seed_block`), and the `≥ 1 / (16 M)` swap lower bound
(`hvTrans_hashJuggleStep_pair_ge`) for equal-magnitude `±`-phase pairs inside a support of size
`≤ M`.

## Main definitions

* `Papers.arxiv_2403_02543.hashWireMap`, `hashFwdCodes`, `sliceBits`: wire placement and slice
  extraction.
* `Papers.arxiv_2403_02543.hashJuggleStep`, `hashEscapeStep`: 5-segment reversible hash-assisted
  juggle and escape circuits.

## Main results

* `Papers.arxiv_2403_02543.hashStep_isolated_seed_block`: isolated-seed 2-element block theorem.
* `Papers.arxiv_2403_02543.hvTrans_hashJuggleStep_pair_ge`: `≥ 1 / (16 M)` isolated-pair juggle
  lower bound.
-/

public section

namespace Papers.arxiv_2403_02543

open Cslib Cslib.Quantum Cslib.Quantum.GateCode Cslib.BitString Cslib.Probability
open Matrix Finset Real
open scoped BigOperators

/-! ### Part 1: Wire Placement, 5-Segment Circuits, and Basic Properties -/

/-- Piecewise-affine injective wire placement mapping `[0, xLen) ↦ [xStart, xStart + xLen)`
and `[xLen, ∞) ↦ [ancStart, ∞)`. -/
@[expose] def hashWireMap (xStart xLen ancStart : ℕ) (p : ℕ) : ℕ :=
  if p < xLen then xStart + p else ancStart + (p - xLen)

theorem hashWireMap_eq (xStart xLen ancStart p : ℕ) :
    hashWireMap xStart xLen ancStart p =
      if p < xLen then xStart + p else ancStart + (p - xLen) := rfl

theorem hashWireMap_injective {xStart xLen ancStart : ℕ} (hdisj : xStart + xLen ≤ ancStart) :
    Function.Injective (hashWireMap xStart xLen ancStart) := by
  intro a b hab
  unfold hashWireMap at hab
  split_ifs at hab <;> omega

theorem hashWireMap_lt {xStart xLen ancStart W₀ m : ℕ}
    (hdisj : xStart + xLen ≤ ancStart) (hW₀ : ancStart + W₀ ≤ m)
    {p : ℕ} (hp : p < W₀) : hashWireMap xStart xLen ancStart p < m := by
  unfold hashWireMap; split_ifs <;> omega

theorem hashWireMap_mem_range {xStart xLen ancStart p : ℕ} :
    (xStart ≤ hashWireMap xStart xLen ancStart p ∧
      hashWireMap xStart xLen ancStart p < xStart + xLen) ∨
    ancStart ≤ hashWireMap xStart xLen ancStart p := by
  unfold hashWireMap; split_ifs <;> omega

/-- Forward classical `GateCode` list computing `gfHash3Bits` on `[xStart, xStart + xLen)` with
seed on `[ancStart + k, ancStart + k + 6 * gfHalfDeg (xLen + k))` and hash output on
`[ancStart + (hashOutStart (xLen + k) - xLen), ...)`. -/
@[expose] def hashFwdCodes (hashGen : List Bool → List GateCode) (xStart xLen k ancStart : ℕ) :
    List GateCode :=
  (hashGen (hashParamBits xLen k)).map (remapGateCode (hashWireMap xStart xLen ancStart))

/-- 5-segment hash-assisted generalized juggle round on `[xStart, xStart + xLen)` using ancilla
block starting at `ancStart`. -/
@[expose] def hashJuggleStep (hashGen : List Bool → List GateCode)
    (xStart xLen k ancStart : ℕ) : List DQPGate :=
  let seedStart := ancStart + k
  let seedLen := 6 * gfHalfDeg (xLen + k)
  let fwdCodes := hashFwdCodes hashGen xStart xLen k ancStart
  hadamardSeq seedStart seedLen ++ codesToDQPGates fwdCodes ++ hadamardRound xStart xLen ++
    codesToDQPGates fwdCodes.reverse ++ (hadamardSeq seedStart seedLen).reverse

/-- 5-segment phase-agnostic hash-assisted escape subround `(d, kPhase)` on
`[xStart, xStart + xLen)` using ancilla block starting at `ancStart`. -/
@[expose] def hashEscapeStep (hashGen : List Bool → List GateCode)
    (xStart xLen k ancStart d kPhase : ℕ) : List DQPGate :=
  let seedStart := ancStart + k
  let seedLen := 6 * gfHalfDeg (xLen + k)
  let fwdCodes := hashFwdCodes hashGen xStart xLen k ancStart
  hadamardSeq seedStart seedLen ++ codesToDQPGates fwdCodes ++ escapeSubround xStart d kPhase ++
    codesToDQPGates fwdCodes.reverse ++ (hadamardSeq seedStart seedLen).reverse

theorem hashEscapeStep_eq (hashGen : List Bool → List GateCode)
    (xStart xLen k ancStart d kPhase : ℕ) :
    hashEscapeStep hashGen xStart xLen k ancStart d kPhase =
      let seedStart := ancStart + k
      let seedLen := 6 * gfHalfDeg (xLen + k)
      let fwdCodes := hashFwdCodes hashGen xStart xLen k ancStart
      hadamardSeq seedStart seedLen ++ codesToDQPGates fwdCodes ++
        escapeSubround xStart d kPhase ++ codesToDQPGates fwdCodes.reverse ++
        (hadamardSeq seedStart seedLen).reverse := rfl

/-- Read the `len`-bit slice `[start, start + len)` of a basis bitstring `z`. -/
@[expose] def sliceBits {m : ℕ} (start len : ℕ) (_h : start + len ≤ m)
    (z : Fin m → Bool) : Fin len → Bool :=
  fun i => z ⟨start + i.val, by omega⟩

theorem sliceBits_apply {m : ℕ} (start len : ℕ) (h : start + len ≤ m)
    (z : Fin m → Bool) (i : Fin len) :
    sliceBits start len h z i = z ⟨start + i.val, by omega⟩ := rfl

private theorem hashStep_fwd_setup {hashOutStart : ℕ → ℕ} {hashGen : List Bool → List GateCode}
    (hOS_ge : ∀ n, hashInLen n + n + 1 ≤ hashOutStart n)
    (hcls : ∀ x W, hashOutStart x.length + x.length ≤ W → IsClassical W (hashGen x))
    {m xStart xLen k ancStart : ℕ}
    (hdisj : xStart + xLen ≤ ancStart)
    (hanc : ancStart + (hashOutStart (xLen + k) + (xLen + k)) ≤ m) :
    IsClassical m (hashFwdCodes hashGen xStart xLen k ancStart) ∧
      ancStart + k + 6 * gfHalfDeg (xLen + k) ≤ m := by
  set n := xLen + k
  have hcl_raw : IsClassical (hashOutStart n + n) (hashGen (hashParamBits xLen k)) :=
    hcls _ _ (by rw [length_hashParamBits])
  exact ⟨isClassical_remapGateCode (fun p hp => hashWireMap_lt hdisj hanc hp)
      (fun a _ b _ h => hashWireMap_injective hdisj h) hcl_raw,
    by have := hOS_ge n; rw [hashInLen_eq] at this; omega⟩

theorem wellFormed_hashJuggleStep {hashOutStart : ℕ → ℕ} {hashGen : List Bool → List GateCode}
    (hOS_ge : ∀ n, hashInLen n + n + 1 ≤ hashOutStart n)
    (hcls : ∀ x W, hashOutStart x.length + x.length ≤ W → IsClassical W (hashGen x))
    {m xStart xLen k ancStart : ℕ}
    (hdisj : xStart + xLen ≤ ancStart)
    (hanc : ancStart + (hashOutStart (xLen + k) + (xLen + k)) ≤ m) :
    ∀ g ∈ hashJuggleStep hashGen xStart xLen k ancStart, g.WellFormed m := by
  obtain ⟨hcl_fwd, hseed⟩ := hashStep_fwd_setup hOS_ge hcls hdisj hanc
  intro g hg
  unfold hashJuggleStep at hg
  simp only [List.mem_append, List.mem_reverse] at hg
  rcases hg with ((((hg | hg) | hg) | hg) | hg)
  · exact wellFormed_hadamardSeq hseed g hg
  · exact wellFormed_codesToDQPGates hcl_fwd g hg
  · exact wellFormed_hadamardRound (by omega) g hg
  · exact wellFormed_codesToDQPGates (isClassical_reverse hcl_fwd) g hg
  · exact wellFormed_hadamardSeq hseed g hg

theorem wellFormed_hashEscapeStep {hashOutStart : ℕ → ℕ} {hashGen : List Bool → List GateCode}
    (hOS_ge : ∀ n, hashInLen n + n + 1 ≤ hashOutStart n)
    (hcls : ∀ x W, hashOutStart x.length + x.length ≤ W → IsClassical W (hashGen x))
    {m xStart xLen k ancStart d kPhase : ℕ} (hd : d < xLen)
    (hdisj : xStart + xLen ≤ ancStart)
    (hanc : ancStart + (hashOutStart (xLen + k) + (xLen + k)) ≤ m) :
    ∀ g ∈ hashEscapeStep hashGen xStart xLen k ancStart d kPhase, g.WellFormed m := by
  obtain ⟨hcl_fwd, hseed⟩ := hashStep_fwd_setup hOS_ge hcls hdisj hanc
  intro g hg
  unfold hashEscapeStep at hg
  simp only [List.mem_append, List.mem_reverse] at hg
  rcases hg with ((((hg | hg) | hg) | hg) | hg)
  · exact wellFormed_hadamardSeq hseed g hg
  · exact wellFormed_codesToDQPGates hcl_fwd g hg
  · exact wellFormed_escapeSubround (by omega) g hg
  · exact wellFormed_codesToDQPGates (isClassical_reverse hcl_fwd) g hg
  · exact wellFormed_hadamardSeq hseed g hg

/-- Any block `B` invariant under flipping wires inside `[xStart, xStart + xLen) ∪ [ancStart, m)`
is preserved by every gate of a 5-segment hash step whose middle circuit targets `[xStart, xStart +
xLen)`. -/
theorem isMatrixBlock_hashStep_of_invariant {hashOutStart : ℕ → ℕ}
    {hashGen : List Bool → List GateCode}
    (hOS_ge : ∀ n, hashInLen n + n + 1 ≤ hashOutStart n)
    (hcls : ∀ x W, hashOutStart x.length + x.length ≤ W → IsClassical W (hashGen x))
    {m xStart xLen k ancStart : ℕ}
    (hdisj : xStart + xLen ≤ ancStart)
    (hanc : ancStart + (hashOutStart (xLen + k) + (xLen + k)) ≤ m)
    {B : Set (Fin (2 ^ m))}
    (hB : ∀ (t : Fin m), ((xStart ≤ t.val ∧ t.val < xStart + xLen) ∨ ancStart ≤ t.val) →
      ∀ z : Fin m → Bool, BitString.equivFin m z ∈ B ↔
        BitString.equivFin m (Function.update z t (!z t)) ∈ B)
    {mid : List DQPGate}
    (hmid_wf : ∀ g ∈ mid, g.WellFormed m)
    (hmid_t : ∀ g ∈ mid, xStart ≤ g.targetWire ∧ g.targetWire < xStart + xLen) :
    let seedStart := ancStart + k
    let seedLen := 6 * gfHalfDeg (xLen + k)
    let fwdCodes := hashFwdCodes hashGen xStart xLen k ancStart
    let step := hadamardSeq seedStart seedLen ++ codesToDQPGates fwdCodes ++ mid ++
      codesToDQPGates fwdCodes.reverse ++ (hadamardSeq seedStart seedLen).reverse
    ∀ g ∈ step, IsMatrixBlock (g.unitary m : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) B := by
  intro seedStart seedLen fwdCodes step g hg
  have ⟨hcl_fwd, hseed⟩ := hashStep_fwd_setup hOS_ge hcls hdisj hanc
  change IsClassical m fwdCodes at hcl_fwd
  change seedStart + seedLen ≤ m at hseed
  have hgate_ok (hwf : g.WellFormed m)
      (ht : (xStart ≤ g.targetWire ∧ g.targetWire < xStart + xLen) ∨ ancStart ≤ g.targetWire) :
      IsMatrixBlock (g.unitary m : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) B :=
    isMatrixBlock_dqpGate_of_invariant hwf (hB ⟨g.targetWire, by
      cases g with
      | not _ | hadamard _ | phaseT _ => exact hwf
      | cnot _ _ => exact hwf.2.1
      | toffoli _ _ _ => exact hwf.2.2.1⟩ ht)
  have hfwd_ok (c : GateCode) (hc : c ∈ fwdCodes) :
      IsMatrixBlock ((gateCodeToDQPGate c).unitary m : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) B := by
    have hcc := hcl_fwd c hc
    have hwf := wellFormed_gateCodeToDQPGate hcc.1 hcc.2
    obtain ⟨c₀, _, rfl⟩ := List.mem_map.mp hc
    rcases c₀ with ⟨b, t, cs⟩
    have hb : b = false := hcc.1
    subst hb
    have htw : (gateCodeToDQPGate
        (remapGateCode (hashWireMap xStart xLen ancStart) (false, t, cs))).targetWire =
        hashWireMap xStart xLen ancStart t := by
      rcases cs with _ | ⟨c₁, _ | ⟨c₂, _ | _⟩⟩ <;> rfl
    have htw_lt : (gateCodeToDQPGate
        (remapGateCode (hashWireMap xStart xLen ancStart) (false, t, cs))).targetWire < m := by
      rw [htw]; exact hcc.2.2.2 _ List.mem_cons_self
    exact isMatrixBlock_dqpGate_of_invariant hwf
      (hB ⟨_, htw_lt⟩ (by dsimp only; rw [htw]; exact hashWireMap_mem_range))
  simp only [step, List.mem_append, List.mem_reverse] at hg
  rcases hg with ((((hg | hg) | hg) | hg) | hg)
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    have := List.mem_range.mp hj
    exact hgate_ok (by rw [DQPGate.wellFormed_hadamard]; omega)
      (Or.inr (by rw [DQPGate.targetWire_hadamard]; omega))
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
    exact hfwd_ok c hc
  · exact hgate_ok (hmid_wf g hg) (Or.inl (hmid_t g hg))
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
    exact hfwd_ok c (List.mem_reverse.mp hc)
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    have := List.mem_range.mp hj
    exact hgate_ok (by rw [DQPGate.wellFormed_hadamard]; omega)
      (Or.inr (by rw [DQPGate.targetWire_hadamard]; omega))

/-- Common 5-segment identity: if `mid` is a self-inverse circuit on `Qubits m`, then
`H(seed) · fwd · mid · fwd⁻¹ · H(seed)⁻¹` acts as the identity on every `Qubits m`. -/
theorem stateAt_fiveSeg_self {m seedStart seedLen : ℕ} (hseed : seedStart + seedLen ≤ m)
    {fwdCodes : List GateCode} (hfwd : IsClassical m fwdCodes)
    {mid : List DQPGate} (hmid : ∀ φ : Qubits m, stateAt m mid φ mid.length = φ)
    (ψ : Qubits m) :
    let step := hadamardSeq seedStart seedLen ++ codesToDQPGates fwdCodes ++ mid ++
      codesToDQPGates fwdCodes.reverse ++ (hadamardSeq seedStart seedLen).reverse
    stateAt m step ψ step.length = ψ := by
  intro step
  have hlen1 : (hadamardSeq seedStart seedLen).length = seedLen := length_hadamardSeq _ _
  have hlen2 : (codesToDQPGates fwdCodes).length = fwdCodes.length := by simp [codesToDQPGates_eq]
  have hlen4 : (codesToDQPGates fwdCodes.reverse).length = fwdCodes.length := by
    simp [codesToDQPGates_eq]
  have hlen5 : (hadamardSeq seedStart seedLen).reverse.length = seedLen := by
    simp [length_hadamardSeq]
  dsimp only [step]
  rw [List.length_append, stateAt_append_right,
    List.length_append, stateAt_append_right,
    List.length_append, stateAt_append_right,
    List.length_append, stateAt_append_right,
    hlen1, hlen2, hmid, hlen4, stateAt_codesToDQPGates_rev_cancel hfwd, hlen5,
    stateAt_hadamardSeq_rev_cancel hseed]

theorem stateAt_hashJuggleStep_self {hashOutStart : ℕ → ℕ} {hashGen : List Bool → List GateCode}
    (hOS_ge : ∀ n, hashInLen n + n + 1 ≤ hashOutStart n)
    (hcls : ∀ x W, hashOutStart x.length + x.length ≤ W → IsClassical W (hashGen x))
    {m xStart xLen k ancStart : ℕ}
    (hdisj : xStart + xLen ≤ ancStart)
    (hanc : ancStart + (hashOutStart (xLen + k) + (xLen + k)) ≤ m) (ψ : Qubits m) :
    stateAt m (hashJuggleStep hashGen xStart xLen k ancStart) ψ
      (hashJuggleStep hashGen xStart xLen k ancStart).length = ψ := by
  obtain ⟨hcl_fwd, hseed⟩ := hashStep_fwd_setup hOS_ge hcls hdisj hanc
  exact stateAt_fiveSeg_self hseed hcl_fwd (fun φ => by
    rw [length_hadamardRound]; exact stateAt_hadamardRound_self (by omega) φ) ψ

theorem stateAt_hashEscapeStep_self {hashOutStart : ℕ → ℕ} {hashGen : List Bool → List GateCode}
    (hOS_ge : ∀ n, hashInLen n + n + 1 ≤ hashOutStart n)
    (hcls : ∀ x W, hashOutStart x.length + x.length ≤ W → IsClassical W (hashGen x))
    {m xStart xLen k ancStart d kPhase : ℕ} (hd : d < xLen) (hk8 : kPhase ≤ 8)
    (hdisj : xStart + xLen ≤ ancStart)
    (hanc : ancStart + (hashOutStart (xLen + k) + (xLen + k)) ≤ m) (ψ : Qubits m) :
    stateAt m (hashEscapeStep hashGen xStart xLen k ancStart d kPhase) ψ
      (hashEscapeStep hashGen xStart xLen k ancStart d kPhase).length = ψ := by
  obtain ⟨hcl_fwd, hseed⟩ := hashStep_fwd_setup hOS_ge hcls hdisj hanc
  exact stateAt_fiveSeg_self hseed hcl_fwd (fun φ => by
    rw [length_escapeSubround _ _ _ hk8]; exact stateAt_escapeSubround_self (by omega) hk8 φ) ψ

/-! ### Part 2: Shared 5-Segment Composition and Isolated-Seed Block Lemma -/

private theorem fiveSeg_lengths (seedStart seedLen : ℕ) (fwdCodes : List GateCode)
    (mid : List DQPGate) :
    (hadamardSeq seedStart seedLen).length = seedLen ∧
    (codesToDQPGates fwdCodes).length = fwdCodes.length ∧
    (codesToDQPGates fwdCodes.reverse).length = fwdCodes.length ∧
    (hadamardSeq seedStart seedLen).reverse.length = seedLen ∧
    (hadamardSeq seedStart seedLen ++ codesToDQPGates fwdCodes).length =
      seedLen + fwdCodes.length ∧
    (hadamardSeq seedStart seedLen ++ codesToDQPGates fwdCodes ++ mid).length =
      seedLen + fwdCodes.length + mid.length ∧
    (hadamardSeq seedStart seedLen ++ codesToDQPGates fwdCodes ++ mid ++
      codesToDQPGates fwdCodes.reverse).length =
      seedLen + fwdCodes.length + mid.length + fwdCodes.length ∧
    (hadamardSeq seedStart seedLen ++ codesToDQPGates fwdCodes ++ mid ++
      codesToDQPGates fwdCodes.reverse ++ (hadamardSeq seedStart seedLen).reverse).length =
      seedLen + fwdCodes.length + mid.length + fwdCodes.length + seedLen := by
  have h1 : (hadamardSeq seedStart seedLen).length = seedLen := length_hadamardSeq _ _
  have h2 : (codesToDQPGates fwdCodes).length = fwdCodes.length := by simp [codesToDQPGates_eq]
  have h4 : (codesToDQPGates fwdCodes.reverse).length = fwdCodes.length := by
    simp [codesToDQPGates_eq]
  have h5 : (hadamardSeq seedStart seedLen).reverse.length = seedLen := by simp [h1]
  refine ⟨h1, h2, h4, h5, by simp [h1, h2], by simp [h1, h2]; omega,
    by simp [h1, h2, h4]; omega, by simp [h1, h2, h4, h5]; omega⟩

private theorem hvTrans_fiveSeg_states
    {hashOutStart : ℕ → ℕ} {hashGen : List Bool → List GateCode}
    (hOS_ge : ∀ n, hashInLen n + n + 1 ≤ hashOutStart n)
    (hcls : ∀ x W, hashOutStart x.length + x.length ≤ W → IsClassical W (hashGen x))
    (htgt : ∀ x c, c ∈ hashGen x → hashInLen x.length ≤ target c)
    (m xStart xLen k ancStart : ℕ)
    (hdisj : xStart + xLen ≤ ancStart)
    (hanc : ancStart + (hashOutStart (xLen + k) + (xLen + k)) ≤ m)
    (mid : List DQPGate) (hmid_self : ∀ φ : Qubits m, stateAt m mid φ mid.length = φ)
    (gs : List DQPGate) (ψ₀ : Qubits m) (a : ℕ)
    (hslice :
      let fwdCodes := hashFwdCodes hashGen xStart xLen k ancStart
      let step := hadamardSeq (ancStart + k) (6 * gfHalfDeg (xLen + k)) ++
        codesToDQPGates fwdCodes ++ mid ++ codesToDQPGates fwdCodes.reverse ++
        (hadamardSeq (ancStart + k) (6 * gfHalfDeg (xLen + k))).reverse
      ∀ s : ℕ, (hs : s < step.length) →
        ∃ hlt : a + s < gs.length, gs[a + s]'hlt = step[s]'hs)
    (hzero_anc : ∀ z : Fin m → Bool, (stateAt m gs ψ₀ a).ofLp z ≠ 0 →
      ∀ j : Fin m, ancStart ≤ j.val → z j = false) :
    let seedStart := ancStart + k; let seedLen := 6 * gfHalfDeg (xLen + k)
    let fwdCodes := hashFwdCodes hashGen xStart xLen k ancStart
    let step := hadamardSeq seedStart seedLen ++ codesToDQPGates fwdCodes ++ mid ++
      codesToDQPGates fwdCodes.reverse ++ (hadamardSeq seedStart seedLen).reverse
    let hseed : seedStart + seedLen ≤ m := by
      have := hOS_ge (xLen + k); rw [hashInLen_eq] at this
      dsimp only [seedStart, seedLen]; omega
    let t1 := a + seedLen
    let t2 := t1 + fwdCodes.length
    let t3 := t2 + mid.length
    let t4 := t3 + fwdCodes.length
    let InSet : Set (Fin m) := {i | i.val < ancStart + k + seedLen}
    (∀ c ∈ fwdCodes, ∀ i ∈ InSet, target c ≠ i.val) ∧
    (stateAt m gs ψ₀ t1 = stateAt m (hadamardSeq seedStart seedLen) (stateAt m gs ψ₀ a) seedLen) ∧
    (∀ z : Fin m → Bool, (stateAt m gs ψ₀ t1).ofLp z =
      if ∀ j : Fin m, ancStart ≤ j.val → (j.val < seedStart ∨ seedStart + seedLen ≤ j.val) →
          z j = false then
        (((Real.sqrt 2)⁻¹ ^ seedLen : ℝ) : ℂ) *
          (stateAt m gs ψ₀ a).ofLp (patchBits seedStart seedLen hseed z (fun _ => false))
      else 0) ∧
    (∀ u v : Fin m → Bool,
      (stateAt m gs ψ₀ t1).ofLp u ≠ 0 → (stateAt m gs ψ₀ t1).ofLp v ≠ 0 →
      (∀ i ∈ InSet, u i = v i) → u = v) ∧
    (stateAt m gs ψ₀ t2 =
      stateAt m (codesToDQPGates fwdCodes) (stateAt m gs ψ₀ t1) fwdCodes.length) ∧
    (stateAt m gs ψ₀ t3 = stateAt m gs ψ₀ t2) ∧
    (stateAt m gs ψ₀ t4 = stateAt m gs ψ₀ t1) ∧
    (stateAt m gs ψ₀ (a + step.length) = stateAt m gs ψ₀ a) ∧
    (∀ u v : Fin m → Bool,
      (stateAt m gs ψ₀ t3).ofLp u ≠ 0 → (stateAt m gs ψ₀ t3).ofLp v ≠ 0 →
      (∀ i ∈ InSet, u i = v i) → u = v) := by
  intro seedStart seedLen fwdCodes step hseed t1 t2 t3 t4 InSet
  have hslice' : ∀ s : ℕ, (hs : s < step.length) →
      ∃ hlt : a + s < gs.length, gs[a + s]'hlt = step[s]'hs := hslice
  let n := xLen + k
  set ψa := stateAt m gs ψ₀ a
  have hcl_fwd : IsClassical m fwdCodes := (hashStep_fwd_setup hOS_ge hcls hdisj hanc).1
  obtain ⟨hL1, hL2, hL4, hL5, hL12, hL123, hL1234, hstep_len⟩ :=
    fiveSeg_lengths seedStart seedLen fwdCodes mid
  have hstep_len : step.length =
      seedLen + fwdCodes.length + mid.length + fwdCodes.length + seedLen := hstep_len
  have hst_slice : ∀ t ≤ step.length, stateAt m gs ψ₀ (a + t) = stateAt m step ψa t := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [show a + (t + 1) = (a + t) + 1 by omega]
      obtain ⟨hlt, hgt⟩ := hslice' t (by omega)
      have h1 : gs[a + t]? = some (gs[a + t]'hlt) := List.getElem?_eq_getElem hlt
      have h2 : step[t]? = some (step[t]'(by omega)) := List.getElem?_eq_getElem (by omega)
      simp only [stateAt_succ, h1, h2, ih (by omega), hgt]
  have hfwd_disj : ∀ c ∈ fwdCodes, ∀ i ∈ InSet, target c ≠ i.val := by
    intro c hc i hi
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    have hge := htgt _ c₀ hc₀
    rw [length_hashParamBits] at hge
    rw [remapGateCode_target]
    rw [hashInLen_eq] at hge
    unfold hashWireMap
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    change i.val < ancStart + k + seedLen at hi
    dsimp only [seedLen] at hi ⊢; omega
  have hst_t1 : stateAt m gs ψ₀ t1 = stateAt m (hadamardSeq seedStart seedLen) ψa seedLen := by
    rw [hst_slice seedLen (by omega)]
    dsimp only [step]
    rw [stateAt_append_left m _ _ ψa (by rw [hL1234]; omega),
      stateAt_append_left m _ _ ψa (by rw [hL123]; omega),
      stateAt_append_left m _ _ ψa (by rw [hL12]; omega),
      stateAt_append_left m _ _ ψa (by rw [hL1])]
  have hst_t1_apply (z : Fin m → Bool) :
      (stateAt m gs ψ₀ t1).ofLp z =
        if ∀ j : Fin m, ancStart ≤ j.val → (j.val < seedStart ∨ seedStart + seedLen ≤ j.val) →
            z j = false then
          (((Real.sqrt 2)⁻¹ ^ seedLen : ℝ) : ℂ) *
            ψa.ofLp (patchBits seedStart seedLen hseed z (fun _ => false))
        else 0 := by
    rw [hst_t1, stateAt_hadamardSeq_apply hseed]
    by_cases hok : ∀ j : Fin m, ancStart ≤ j.val →
        (j.val < seedStart ∨ seedStart + seedLen ≤ j.val) → z j = false
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hok)]
      congr 1
      rw [Finset.sum_eq_single (fun _ => false)]
      · have hsg : hadSign seedStart seedLen hseed z (fun _ => false) = 1 := by
          rw [hadSign_eq]; exact Finset.prod_eq_one fun _ _ => by simp
        rw [hsg, one_mul]
      · intro u _ hne
        have h0 : ψa.ofLp (patchBits seedStart seedLen hseed z u) = 0 := by
          by_contra hamp; apply hne; funext j
          have h1 := hzero_anc _ hamp ⟨seedStart + j.val, by omega⟩ (by dsimp [seedStart]; omega)
          simpa [patchBits_apply, j.isLt] using h1
        rw [h0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hok)]
      have hsum0 : ∑ u : Fin seedLen → Bool,
          hadSign seedStart seedLen hseed z u *
            ψa.ofLp (patchBits seedStart seedLen hseed z u) = 0 := by
        refine Finset.sum_eq_zero fun u _ => ?_
        have h0 : ψa.ofLp (patchBits seedStart seedLen hseed z u) = 0 := by
          by_contra hamp; apply hok; intro j hj1 hj2
          have h1 := hzero_anc _ hamp j hj1
          simpa [patchBits_apply, show ¬ (seedStart ≤ j.val ∧ j.val < seedStart + seedLen) by omega]
            using h1
        rw [h0, mul_zero]
      rw [hsum0, mul_zero]
  have hfunc_t1 : ∀ u v : Fin m → Bool,
      (stateAt m gs ψ₀ t1).ofLp u ≠ 0 → (stateAt m gs ψ₀ t1).ofLp v ≠ 0 →
      (∀ i ∈ InSet, u i = v i) → u = v := by
    intro u v hu hv hag
    rw [hst_t1_apply] at hu hv
    split_ifs at hu with huok
    · split_ifs at hv with hvok
      · funext j
        by_cases hj : j.val < ancStart + k + seedLen
        · exact hag j hj
        · rw [huok j (by omega) (Or.inr (by dsimp [seedStart]; omega)),
            hvok j (by omega) (Or.inr (by dsimp [seedStart]; omega))]
      · exact absurd rfl hv
    · exact absurd rfl hu
  have hst_t2 : stateAt m gs ψ₀ t2 =
      stateAt m (codesToDQPGates fwdCodes) (stateAt m gs ψ₀ t1) fwdCodes.length := by
    rw [show t2 = a + (seedLen + fwdCodes.length) by dsimp [t1, t2]; omega,
      hst_slice (seedLen + fwdCodes.length) (by omega), hst_t1]
    dsimp only [step]
    rw [stateAt_append_left m _ _ ψa (by rw [hL1234]; omega),
      stateAt_append_left m _ _ ψa (by rw [hL123]; omega),
      stateAt_append_left m _ _ ψa (by rw [hL12]),
      show seedLen + fwdCodes.length = (hadamardSeq seedStart seedLen).length + fwdCodes.length
        by rw [hL1], stateAt_append_right, hL1]
  have hst_t3 : stateAt m gs ψ₀ t3 = stateAt m gs ψ₀ t2 := by
    rw [show t3 = a + (seedLen + fwdCodes.length + mid.length) by dsimp [t1, t2, t3]; omega,
      hst_slice (seedLen + fwdCodes.length + mid.length) (by omega), hst_t2, hst_t1]
    dsimp only [step]
    rw [stateAt_append_left m _ _ ψa (by rw [hL1234]; omega),
      stateAt_append_left m _ _ ψa (by rw [hL123]),
      show seedLen + fwdCodes.length + mid.length =
        (hadamardSeq seedStart seedLen ++ codesToDQPGates fwdCodes).length + mid.length
        by rw [hL12],
      stateAt_append_right, hmid_self, hL12,
      show seedLen + fwdCodes.length = (hadamardSeq seedStart seedLen).length + fwdCodes.length
        by rw [hL1], stateAt_append_right, hL1]
  have hst_t4 : stateAt m gs ψ₀ t4 = stateAt m gs ψ₀ t1 := by
    rw [show t4 = a + (seedLen + fwdCodes.length + mid.length + fwdCodes.length) by
        dsimp [t1, t2, t3, t4]; omega,
      hst_slice _ (by omega), hst_t1]
    dsimp only [step]
    rw [stateAt_append_left m _ _ ψa (by rw [hL1234]),
      show seedLen + fwdCodes.length + mid.length + fwdCodes.length =
        (hadamardSeq seedStart seedLen ++ codesToDQPGates fwdCodes ++ mid).length +
          fwdCodes.length by rw [hL123],
      stateAt_append_right,
      show (hadamardSeq seedStart seedLen ++ codesToDQPGates fwdCodes ++ mid).length =
        (hadamardSeq seedStart seedLen ++ codesToDQPGates fwdCodes).length + mid.length
        by rw [hL123, hL12],
      stateAt_append_right, hmid_self, hL12,
      show seedLen + fwdCodes.length = (hadamardSeq seedStart seedLen).length + fwdCodes.length
        by rw [hL1], stateAt_append_right, hL1, stateAt_codesToDQPGates_rev_cancel hcl_fwd]
  have hst_end : stateAt m gs ψ₀ (a + step.length) = ψa := by
    rw [hst_slice step.length le_rfl]
    exact stateAt_fiveSeg_self hseed hcl_fwd hmid_self ψa
  have hfunc_t3 : ∀ u v : Fin m → Bool,
      (stateAt m gs ψ₀ t3).ofLp u ≠ 0 → (stateAt m gs ψ₀ t3).ofLp v ≠ 0 →
      (∀ i ∈ InSet, u i = v i) → u = v := by
    intro u v hu hv hag
    rw [hst_t3, hst_t2, stateAt_codesToDQPGates_apply hcl_fwd] at hu hv
    have hinv_in (z : Fin m → Bool) (i : Fin m) (hi : i ∈ InSet) :
        classicalRun fwdCodes.reverse z i = z i := by
      have h1 := readBit_classicalRun_of_forall_ne (m := m) (gs := fwdCodes.reverse) (x := z)
        (q := i.val) (fun c hc => hfwd_disj c (List.mem_reverse.mp hc) i hi)
      simpa only [readBit_of_lt _ i.isLt] using h1
    have heq := hfunc_t1 _ _ hu hv fun i hi => by
      rw [hinv_in u i hi, hinv_in v i hi]; exact hag i hi
    have hu' : u = classicalRun fwdCodes (classicalRun fwdCodes.reverse u) := by
      rw [classicalRun_reverse_eq_classicalUnrun, classicalRun_classicalUnrun hcl_fwd]
    have hv' : v = classicalRun fwdCodes (classicalRun fwdCodes.reverse v) := by
      rw [classicalRun_reverse_eq_classicalUnrun, classicalRun_classicalUnrun hcl_fwd]
    rw [hu', hv', heq]
  exact ⟨hfwd_disj, hst_t1, hst_t1_apply, hfunc_t1, hst_t2, hst_t3, hst_t4, hst_end, hfunc_t3⟩

theorem hvTrans_fiveSeg_ge_sum_seeds {T : HiddenVariableTheory}
    (hM : MarginalizationAxiom T) (hI : IndifferenceAxiom T)
    {hashOutStart : ℕ → ℕ} {hashGen : List Bool → List GateCode}
    (hOS_ge : ∀ n, hashInLen n + n + 1 ≤ hashOutStart n)
    (hcls : ∀ x W, hashOutStart x.length + x.length ≤ W → IsClassical W (hashGen x))
    (htgt : ∀ x c, c ∈ hashGen x → hashInLen x.length ≤ target c)
    (m xStart xLen k ancStart : ℕ)
    (hdisj : xStart + xLen ≤ ancStart)
    (hanc : ancStart + (hashOutStart (xLen + k) + (xLen + k)) ≤ m)
    (mid : List DQPGate) (hmid_self : ∀ φ : Qubits m, stateAt m mid φ mid.length = φ)
    (gs : List DQPGate) {ψ₀ : Qubits m} (hψ₀ : ‖ψ₀‖ = 1) {a : ℕ}
    (hslice :
      let seedStart := ancStart + k
      let seedLen := 6 * gfHalfDeg (xLen + k)
      let fwdCodes := hashFwdCodes hashGen xStart xLen k ancStart
      let step := hadamardSeq seedStart seedLen ++ codesToDQPGates fwdCodes ++ mid ++
        codesToDQPGates fwdCodes.reverse ++ (hadamardSeq seedStart seedLen).reverse
      ∀ s : ℕ, (hs : s < step.length) →
        ∃ hlt : a + s < gs.length, gs[a + s]'hlt = step[s]'hs)
    (hzero_anc : ∀ z : Fin m → Bool, (stateAt m gs ψ₀ a).ofLp z ≠ 0 →
      ∀ j : Fin m, ancStart ≤ j.val → z j = false)
    (x y : Fin m → Bool)
    (hx_pos : 0 < ‖(stateAt m gs ψ₀ a).ofLp x‖ ^ 2)
    (hy_pos : 0 < ‖(stateAt m gs ψ₀ a).ofLp y‖ ^ 2)
    (r : ℕ) (hr : gfHalfDeg (xLen + k) = 3 ^ r)
    (GoodS : Finset (Fin (6 * 3 ^ r) → Bool)) (δ_mid : ℝ)
    (hmid_ge : ∀ s ∈ GoodS,
      let seedStart := ancStart + k
      let seedLen := 6 * gfHalfDeg (xLen + k)
      let fwdCodes := hashFwdCodes hashGen xStart xLen k ancStart
      let a_mid := a + seedLen + fwdCodes.length
      let s' : Fin seedLen → Bool := fun j => s ⟨j.val, by omega⟩
      let hseed : seedStart + seedLen ≤ m := by
        have := hOS_ge (xLen + k); unfold hashInLen at this; omega
      let xs := classicalRun fwdCodes (patchBits seedStart seedLen hseed x s')
      let ys := classicalRun fwdCodes (patchBits seedStart seedLen hseed y s')
      δ_mid ≤ hvTrans T m gs ψ₀ a_mid mid.length
        (BitString.equivFin m xs) (BitString.equivFin m ys)) :
    let seedStart := ancStart + k
    let seedLen := 6 * gfHalfDeg (xLen + k)
    let fwdCodes := hashFwdCodes hashGen xStart xLen k ancStart
    let step := hadamardSeq seedStart seedLen ++ codesToDQPGates fwdCodes ++ mid ++
      codesToDQPGates fwdCodes.reverse ++ (hadamardSeq seedStart seedLen).reverse
    ((GoodS.card : ℝ) / (2 : ℝ) ^ (6 * 3 ^ r)) * δ_mid ≤
      hvTrans T m gs ψ₀ a step.length (BitString.equivFin m x) (BitString.equivFin m y) := by
  intro seedStart seedLen fwdCodes step
  have hslice' : ∀ s : ℕ, (hs : s < step.length) →
      ∃ hlt : a + s < gs.length, gs[a + s]'hlt = step[s]'hs := hslice
  let n := xLen + k
  set ψa := stateAt m gs ψ₀ a
  have ⟨hcl_fwd, hseed⟩ := hashStep_fwd_setup hOS_ge hcls hdisj hanc
  change IsClassical m fwdCodes at hcl_fwd
  change seedStart + seedLen ≤ m at hseed
  obtain ⟨hL1, hL2, hL4, hL5, hL12, hL123, hL1234, hstep_len⟩ :=
    fiveSeg_lengths seedStart seedLen fwdCodes mid
  have hstep_len : step.length =
      seedLen + fwdCodes.length + mid.length + fwdCodes.length + seedLen := hstep_len
  let t1 := a + seedLen
  let t2 := t1 + fwdCodes.length
  let t3 := t2 + mid.length
  let t4 := t3 + fwdCodes.length
  let InSet : Set (Fin m) := {i | i.val < ancStart + k + seedLen}
  obtain ⟨hfwd_disj, _, hst_t1_apply, hfunc_t1, hst_t2, hst_t3, hst_t4, hst_end, hfunc_t3⟩ :=
    hvTrans_fiveSeg_states hOS_ge hcls htgt m xStart xLen k ancStart hdisj hanc mid hmid_self
      gs ψ₀ a hslice hzero_anc
  have hseedLen_eq : seedLen = 6 * 3 ^ r := by dsimp only [seedLen]; rw [hr]
  let toS' (s : Fin (6 * 3 ^ r) → Bool) : Fin seedLen → Bool := fun j => s ⟨j.val, by omega⟩
  have hseg1 (s : Fin (6 * 3 ^ r) → Bool) :
      hvTrans T m gs ψ₀ a seedLen (BitString.equivFin m x)
        (BitString.equivFin m (patchBits seedStart seedLen hseed x (toS' s))) =
        (1 / 2 : ℝ) ^ seedLen := by
    refine hvTrans_hadamardSeq_zero_eq hM hI m seedStart seedLen hseed gs hψ₀
      (fun j hj => ?_) (fun z hz j => hzero_anc z hz ⟨seedStart + j.val, by omega⟩
        (by dsimp [seedStart]; omega)) x hx_pos (toS' s)
    obtain ⟨hlt, hgj⟩ := hslice' j (by omega)
    refine ⟨hlt, ?_⟩
    rw [hgj]; dsimp only [step]
    rw [List.getElem_append_left (by rw [hL1234]; omega),
      List.getElem_append_left (by rw [hL123]; omega),
      List.getElem_append_left (by rw [hL12]; omega),
      List.getElem_append_left (by rw [hL1]; exact hj)]
    simp [hadamardSeq_eq]
  have hpos_t1 (z : Fin m → Bool) (hz_pos : 0 < ‖ψa.ofLp z‖ ^ 2)
      (s : Fin (6 * 3 ^ r) → Bool) :
      0 < ‖(stateAt m gs ψ₀ t1).ofLp (patchBits seedStart seedLen hseed z (toS' s))‖ ^ 2 := by
    have hz_ne : ψa.ofLp z ≠ 0 := fun h0 => by
      rw [h0, norm_zero, zero_pow two_ne_zero] at hz_pos; exact lt_irrefl 0 hz_pos
    rw [hst_t1_apply]
    have hok : ∀ j : Fin m, ancStart ≤ j.val →
        (j.val < seedStart ∨ seedStart + seedLen ≤ j.val) →
        patchBits seedStart seedLen hseed z (toS' s) j = false := fun j hj1 hj2 => by
      rw [patchBits_apply, dite_eq_right (by omega)]; exact hzero_anc z hz_ne j hj1
    rw [ite_eq_left_of_eq_true _ _ (eq_true hok)]
    have hp : patchBits seedStart seedLen hseed
        (patchBits seedStart seedLen hseed z (toS' s)) (fun _ => false) = z := by
      funext j; rw [patchBits_apply, patchBits_apply]
      by_cases hj : seedStart ≤ j.val ∧ j.val < seedStart + seedLen
      · rw [dite_eq_left hj]
        exact (hzero_anc z hz_ne j (by dsimp only [seedStart] at hj; omega)).symm
      · rw [dite_eq_right hj, dite_eq_right hj]
    rw [hp, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    positivity
  have hseg2 (s : Fin (6 * 3 ^ r) → Bool) :
      hvTrans T m gs ψ₀ t1 fwdCodes.length
        (BitString.equivFin m (patchBits seedStart seedLen hseed x (toS' s)))
        (BitString.equivFin m (classicalRun fwdCodes
          (patchBits seedStart seedLen hseed x (toS' s)))) = 1 := by
    refine hvTrans_codesToDQPGates_eq_one_of_functional hM hI m gs hψ₀ InSet fwdCodes hcl_fwd
      hfwd_disj (fun j hj => ?_) hfunc_t1 _ (hpos_t1 x hx_pos s)
    obtain ⟨hlt, hgj⟩ := hslice' (seedLen + j) (by omega)
    refine ⟨by omega, ?_⟩
    have hidx_eq : t1 + j = a + (seedLen + j) := by omega
    have hge' : gs[t1 + j]'(by omega) = step[seedLen + j]'(by omega) := by
      simp only [hidx_eq]; exact hgj
    rw [hge']; dsimp only [step]
    rw [List.getElem_append_left (by rw [hL1234]; omega),
      List.getElem_append_left (by rw [hL123]; omega),
      List.getElem_append_left (by rw [hL12]; omega),
      List.getElem_append_right (by rw [hL1]; omega)]
    have hsub : seedLen + j - (hadamardSeq seedStart seedLen).length = j := by rw [hL1]; omega
    simp only [hsub, codesToDQPGates_eq, List.getElem_map]
  have hseg4 (s : Fin (6 * 3 ^ r) → Bool) :
      hvTrans T m gs ψ₀ t3 fwdCodes.length
        (BitString.equivFin m (classicalRun fwdCodes
          (patchBits seedStart seedLen hseed y (toS' s))))
        (BitString.equivFin m (patchBits seedStart seedLen hseed y (toS' s))) = 1 := by
    have hrev_eq : classicalRun fwdCodes.reverse
        (classicalRun fwdCodes (patchBits seedStart seedLen hseed y (toS' s))) =
        patchBits seedStart seedLen hseed y (toS' s) := by
      rw [classicalRun_reverse_eq_classicalUnrun, classicalUnrun_classicalRun hcl_fwd]
    have hpos3 : 0 < ‖(stateAt m gs ψ₀ t3).ofLp
        (classicalRun fwdCodes (patchBits seedStart seedLen hseed y (toS' s)))‖ ^ 2 := by
      rw [hst_t3, hst_t2, stateAt_codesToDQPGates_apply hcl_fwd, hrev_eq]
      exact hpos_t1 y hy_pos s
    have h := hvTrans_codesToDQPGates_eq_one_of_functional hM hI m gs hψ₀ (a := t3) InSet
      fwdCodes.reverse (isClassical_reverse hcl_fwd)
      (fun c hc => hfwd_disj c (List.mem_reverse.mp hc))
      (fun j hj => ?_) hfunc_t3 _ hpos3
    · rw [List.length_reverse, hrev_eq] at h; exact h
    · rw [List.length_reverse] at hj
      obtain ⟨hlt, hgj⟩ := hslice' (seedLen + fwdCodes.length + mid.length + j) (by omega)
      refine ⟨by dsimp only [t1, t2, t3]; omega, ?_⟩
      have hidx_eq : t3 + j = a + (seedLen + fwdCodes.length + mid.length + j) := by
        dsimp only [t1, t2, t3]; omega
      have hge' : gs[t3 + j]'(by dsimp only [t1, t2, t3]; omega) =
          step[seedLen + fwdCodes.length + mid.length + j]'(by omega) := by
        simp only [hidx_eq]; exact hgj
      rw [hge']; dsimp only [step]
      rw [List.getElem_append_left (by rw [hL1234]; omega),
        List.getElem_append_right (by rw [hL123]; omega)]
      have hsub4 : seedLen + fwdCodes.length + mid.length + j -
          (hadamardSeq seedStart seedLen ++ codesToDQPGates fwdCodes ++ mid).length = j := by
        rw [hL123]; omega
      have hfin : (⟨seedLen + fwdCodes.length + mid.length + j -
          (hadamardSeq seedStart seedLen ++ codesToDQPGates fwdCodes ++ mid).length,
          by rw [hsub4, List.length_reverse]; exact hj⟩ : Fin fwdCodes.reverse.length) =
          ⟨j, by rw [List.length_reverse]; exact hj⟩ := Fin.ext hsub4
      simpa only [codesToDQPGates_eq, List.getElem_map] using
        congrArg (fun k : Fin fwdCodes.reverse.length =>
          gateCodeToDQPGate (fwdCodes.reverse[k.val]'k.isLt)) hfin
  have hseg5 (s : Fin (6 * 3 ^ r) → Bool) :
      hvTrans T m gs ψ₀ t4 seedLen
        (BitString.equivFin m (patchBits seedStart seedLen hseed y (toS' s)))
        (BitString.equivFin m y) = 1 := by
    have hy_ne : ψa.ofLp y ≠ 0 := fun h0 => by
      rw [h0, norm_zero, zero_pow two_ne_zero] at hy_pos; exact lt_irrefl 0 hy_pos
    refine hvTrans_hadamardSeq_rev_zero_eq_one hM hI m seedStart seedLen hseed gs hψ₀
      (fun j hj => ?_)
      (fun z hz j => by
        rw [show t4 + seedLen = a + step.length by dsimp only [t1, t2, t3, t4]; omega,
          hst_end] at hz
        exact hzero_anc z hz ⟨seedStart + j.val, by omega⟩ (by dsimp [seedStart]; omega))
      y (fun j => hzero_anc y hy_ne ⟨seedStart + j.val, by omega⟩ (by dsimp [seedStart]; omega))
      (toS' s) (by rw [hst_t4]; exact hpos_t1 y hy_pos s)
    obtain ⟨hlt, hgj⟩ := hslice' (seedLen + fwdCodes.length + mid.length + fwdCodes.length + j)
      (by omega)
    refine ⟨by dsimp only [t1, t2, t3, t4]; omega, ?_⟩
    have hidx_eq : t4 + j = a + (seedLen + fwdCodes.length + mid.length + fwdCodes.length + j) := by
      dsimp only [t1, t2, t3, t4]; omega
    have hge' : gs[t4 + j]'(by dsimp only [t1, t2, t3, t4]; omega) =
        step[seedLen + fwdCodes.length + mid.length + fwdCodes.length + j]'(by omega) := by
      simp only [hidx_eq]; exact hgj
    rw [hge']; dsimp only [step]
    rw [List.getElem_append_right (by rw [hL1234]; omega),
      List.getElem_reverse]
    simp only [hadamardSeq_eq, List.getElem_map, List.getElem_range]
    exact congrArg (fun k : ℕ => DQPGate.hadamard (seedStart + k)) (by
      simp only [List.length_append, codesToDQPGates_eq, List.length_map, List.length_range,
        List.length_reverse]; omega)
  have hchain (s : Fin (6 * 3 ^ r) → Bool) (hs : s ∈ GoodS) :
      δ_mid ≤ hvTrans T m gs ψ₀ t1 (fwdCodes.length + mid.length + fwdCodes.length + seedLen)
        (BitString.equivFin m (patchBits seedStart seedLen hseed x (toS' s)))
        (BitString.equivFin m y) := by
    have hst2 := isRowStochastic_hvTrans T m gs hψ₀ t1 fwdCodes.length
    have hst3 := isRowStochastic_hvTrans T m gs hψ₀ t2 mid.length
    have hst4 := isRowStochastic_hvTrans T m gs hψ₀ t3 fwdCodes.length
    have hst5 := isRowStochastic_hvTrans T m gs hψ₀ t4 seedLen
    have hst45 := isRowStochastic_hvTrans T m gs hψ₀ t3 (fwdCodes.length + seedLen)
    have hst345 := isRowStochastic_hvTrans T m gs hψ₀ t2 (mid.length + (fwdCodes.length + seedLen))
    rw [show fwdCodes.length + mid.length + fwdCodes.length + seedLen =
        fwdCodes.length + (mid.length + (fwdCodes.length + seedLen)) by omega,
      hvTrans_add, Matrix.mul_apply]
    set xs := classicalRun fwdCodes (patchBits seedStart seedLen hseed x (toS' s))
    set ys := classicalRun fwdCodes (patchBits seedStart seedLen hseed y (toS' s))
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => mul_nonneg (hst2.1 _ j) (hst345.1 j _))
      (Finset.mem_univ (BitString.equivFin m xs)))
    rw [hseg2 s, one_mul, hvTrans_add, Matrix.mul_apply]
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => mul_nonneg (hst3.1 _ j) (hst45.1 j _))
      (Finset.mem_univ (BitString.equivFin m ys)))
    have h45 : (1 : ℝ) ≤ hvTrans T m gs ψ₀ t3 (fwdCodes.length + seedLen)
        (BitString.equivFin m ys) (BitString.equivFin m y) := by
      rw [hvTrans_add, Matrix.mul_apply]
      refine le_trans ?_ (Finset.single_le_sum (fun j _ => mul_nonneg (hst4.1 _ j) (hst5.1 j _))
        (Finset.mem_univ (BitString.equivFin m (patchBits seedStart seedLen hseed y (toS' s)))))
      rw [hseg4 s, hseg5 s, mul_one]
    have hmid_s : δ_mid ≤ hvTrans T m gs ψ₀ t2 mid.length
        (BitString.equivFin m xs) (BitString.equivFin m ys) := hmid_ge s hs
    calc δ_mid = δ_mid * 1 := (mul_one _).symm
      _ ≤ hvTrans T m gs ψ₀ t2 mid.length (BitString.equivFin m xs) (BitString.equivFin m ys) *
            hvTrans T m gs ψ₀ t3 (fwdCodes.length + seedLen) (BitString.equivFin m ys)
              (BitString.equivFin m y) :=
          mul_le_mul hmid_s h45 (by norm_num) (hst3.1 _ _)
  have hxs_inj : Function.Injective fun s : Fin (6 * 3 ^ r) → Bool =>
      BitString.equivFin m (patchBits seedStart seedLen hseed x (toS' s)) := by
    intro s₁ s₂ h
    have h' := (BitString.equivFin m).injective h
    funext j
    have hj := congrFun h' ⟨seedStart + j.val, by omega⟩
    have hjlt : seedStart ≤ seedStart + j.val ∧ seedStart + j.val < seedStart + seedLen := by
      omega
    dsimp only [toS'] at hj; rw [patchBits_apply, patchBits_apply] at hj
    rw [dite_eq_left hjlt, dite_eq_left hjlt] at hj
    have hje : (⟨seedStart + j.val - seedStart, by omega⟩ : Fin (6 * 3 ^ r)) = j :=
      Fin.ext (by dsimp; omega)
    simpa only [hje] using hj
  rw [hstep_len, show seedLen + fwdCodes.length + mid.length + fwdCodes.length + seedLen =
      seedLen + (fwdCodes.length + mid.length + fwdCodes.length + seedLen) by omega,
    hvTrans_add, Matrix.mul_apply]
  have hst1 := isRowStochastic_hvTrans T m gs hψ₀ a seedLen
  have hstR := isRowStochastic_hvTrans T m gs hψ₀ t1
    (fwdCodes.length + mid.length + fwdCodes.length + seedLen)
  let fImg : (Fin (6 * 3 ^ r) → Bool) → Fin (2 ^ m) := fun s =>
    BitString.equivFin m (patchBits seedStart seedLen hseed x (toS' s))
  let wTerm : Fin (2 ^ m) → ℝ := fun k =>
    hvTrans T m gs ψ₀ a seedLen (BitString.equivFin m x) k *
      hvTrans T m gs ψ₀ t1 (fwdCodes.length + mid.length + fwdCodes.length + seedLen)
        k (BitString.equivFin m y)
  have h_eq1 : ((GoodS.card : ℝ) / (2 : ℝ) ^ (6 * 3 ^ r)) * δ_mid =
      ∑ _s ∈ GoodS, (1 / 2 : ℝ) ^ seedLen * δ_mid := by
    rw [Finset.sum_const, nsmul_eq_mul, hseedLen_eq, one_div, inv_pow]; ring
  have h_le1 : (∑ _s ∈ GoodS, (1 / 2 : ℝ) ^ seedLen * δ_mid) ≤ ∑ s ∈ GoodS, wTerm (fImg s) :=
    Finset.sum_le_sum fun s hs => by
      dsimp only [wTerm, fImg]; rw [hseg1 s]
      exact mul_le_mul_of_nonneg_left (hchain s hs) (by positivity)
  have h_eq2 : (∑ s ∈ GoodS, wTerm (fImg s)) = ∑ k ∈ GoodS.image fImg, wTerm k :=
    (Finset.sum_image (f := wTerm) fun s₁ _ s₂ _ h => hxs_inj h).symm
  have h_le2 : (∑ k ∈ GoodS.image fImg, wTerm k) ≤ ∑ k : Fin (2 ^ m), wTerm k :=
    Finset.sum_le_univ_sum_of_nonneg fun k => mul_nonneg (hst1.1 _ k) (hstR.1 k _)
  exact h_eq1.le.trans (h_le1.trans (h_eq2.le.trans h_le2))

/-- Shared isolated-seed block characterization at `ψ_mid = fwd · H(seed) · ψa`:
for any isolating seed `s`, the block `B_s = B ∩ {all wires outside [xStart, xStart + xLen) equal
xs}` contains only `{xs, ys}` in the support of `ψ_mid`, with exact amplitudes
`(1 / √2)^{seedLen} * ψa(x)` and `(1 / √2)^{seedLen} * ψa(y)`. -/
theorem hashStep_isolated_seed_block
    {hashOutStart : ℕ → ℕ} {hashGen : List Bool → List GateCode}
    (hOS_ge : ∀ n, hashInLen n + n + 1 ≤ hashOutStart n)
    (hcls : ∀ x W, hashOutStart x.length + x.length ≤ W → IsClassical W (hashGen x))
    (htgt : ∀ x c, c ∈ hashGen x → hashInLen x.length ≤ target c)
    (hsem : ∀ (xLen k W : ℕ),
      let n := xLen + k
      hashOutStart n + n ≤ W →
      ∀ (X : Fin W → Bool),
      (∀ p, hashInLen n ≤ p → p < hashOutStart n → readBit X p = false) →
      (∀ p, xLen ≤ p → p < n → readBit X p = false) →
      let xBits := (List.range xLen).map (readBit X)
      let seedBits := (List.range (6 * gfHalfDeg n)).map fun j => readBit X (n + j)
      ∀ p, readBit (classicalRun (hashGen (hashParamBits xLen k)) X) p =
        if hashOutStart n ≤ p ∧ p < hashOutStart n + k then
          readBit X p ^^
            (gfHash3Bits (gfHalfDeg n) k seedBits xBits).getD (p - hashOutStart n) false
        else readBit X p)
    {m xStart xLen k ancStart : ℕ}
    (hdisj : xStart + xLen ≤ ancStart)
    (hanc : ancStart + (hashOutStart (xLen + k) + (xLen + k)) ≤ m)
    {B : Set (Fin (2 ^ m))}
    (hB : ∀ (t : Fin m), ((xStart ≤ t.val ∧ t.val < xStart + xLen) ∨ ancStart ≤ t.val) →
      ∀ z : Fin m → Bool, BitString.equivFin m z ∈ B ↔
        BitString.equivFin m (Function.update z t (!z t)) ∈ B)
    (ψa : Qubits m)
    (hzero_anc : ∀ z : Fin m → Bool, ψa.ofLp z ≠ 0 →
      ∀ j : Fin m, ancStart ≤ j.val → z j = false)
    (x y : Fin m → Bool) (hxy : x ≠ y)
    (hxB : BitString.equivFin m x ∈ B) (hyB : BitString.equivFin m y ∈ B)
    (hagree : ∀ i : Fin m, (i.val < xStart ∨ xStart + xLen ≤ i.val) → x i = y i)
    (hx_ne : ψa.ofLp x ≠ 0) (hy_ne : ψa.ofLp y ≠ 0)
    {r : ℕ} (hr_eq : gfHalfDeg (xLen + k) = 3 ^ r)
    (s : Fin (6 * 3 ^ r) → Bool)
    (hs_iso :
      let hxl : xStart + xLen ≤ m := by omega
      gfHash3 r xLen k s (sliceBits xStart xLen hxl x) =
        gfHash3 r xLen k s (sliceBits xStart xLen hxl y) ∧
      ∀ z : Fin m → Bool, BitString.equivFin m z ∈ B → ψa.ofLp z ≠ 0 →
        sliceBits xStart xLen hxl z ≠ sliceBits xStart xLen hxl x →
        sliceBits xStart xLen hxl z ≠ sliceBits xStart xLen hxl y →
        gfHash3 r xLen k s (sliceBits xStart xLen hxl z) ≠
          gfHash3 r xLen k s (sliceBits xStart xLen hxl x)) :
    let n := xLen + k
    let seedStart := ancStart + k
    let seedLen := 6 * gfHalfDeg n
    let hseed : seedStart + seedLen ≤ m := by
      have := hOS_ge (xLen + k); rw [hashInLen_eq] at this
      dsimp only [seedStart, seedLen, n]; omega
    let fwdCodes := hashFwdCodes hashGen xStart xLen k ancStart
    let s' : Fin seedLen → Bool := fun j => s ⟨j.val, by
      have hj := j.isLt; dsimp only [seedLen, n] at hj; omega⟩
    let xs := classicalRun fwdCodes (patchBits seedStart seedLen hseed x s')
    let ys := classicalRun fwdCodes (patchBits seedStart seedLen hseed y s')
    let ψ_mid := stateAt m (codesToDQPGates fwdCodes)
      (stateAt m (hadamardSeq seedStart seedLen) ψa seedLen) fwdCodes.length
    let B_s : Set (Fin (2 ^ m)) :=
      B ∩ {i | ∀ j : Fin m, (j.val < xStart ∨ xStart + xLen ≤ j.val) →
        (BitString.equivFin m).symm i j = xs j}
    xs ≠ ys ∧
    BitString.equivFin m xs ∈ B_s ∧
    BitString.equivFin m ys ∈ B_s ∧
    (∀ i : Fin m, (i.val < xStart ∨ xStart + xLen ≤ i.val) → xs i = ys i) ∧
    (∀ j : Fin xLen, ∀ z : Fin m → Bool, BitString.equivFin m z ∈ B_s ↔
      BitString.equivFin m (Function.update z ⟨xStart + j.val, by omega⟩
        (!z ⟨xStart + j.val, by omega⟩)) ∈ B_s) ∧
    (∀ w : Fin m → Bool, BitString.equivFin m w ∈ B_s → w ≠ xs → w ≠ ys → ψ_mid.ofLp w = 0) ∧
    ψ_mid.ofLp xs = (((Real.sqrt 2)⁻¹ ^ seedLen : ℝ) : ℂ) * ψa.ofLp x ∧
    ψ_mid.ofLp ys = (((Real.sqrt 2)⁻¹ ^ seedLen : ℝ) : ℂ) * ψa.ofLp y := by
  intro n seedStart seedLen hseed fwdCodes s' xs ys ψ_mid B_s
  have hxl : xStart + xLen ≤ m := by omega
  have hcl_raw : IsClassical (hashOutStart n + n) (hashGen (hashParamBits xLen k)) :=
    hcls _ _ (by rw [length_hashParamBits])
  have hcl_fwd : IsClassical m fwdCodes :=
    isClassical_remapGateCode (fun p hp => hashWireMap_lt hdisj hanc hp)
      (fun a _ b _ h => hashWireMap_injective hdisj h) hcl_raw
  have hfwd_bits (z : Fin m → Bool) (hz0 : ∀ j : Fin m, ancStart ≤ j.val → z j = false) :
      let zs := classicalRun fwdCodes (patchBits seedStart seedLen hseed z s')
      (∀ j : Fin m, j.val < ancStart → zs j = z j) ∧
      (∀ j : Fin seedLen, zs ⟨seedStart + j.val, by omega⟩ = s' j) ∧
      (∀ j : Fin k, zs ⟨ancStart + (hashOutStart n - xLen) + j.val, by
          have := hOS_ge (xLen + k); rw [hashInLen_eq] at this; dsimp only [n]; omega⟩ =
        gfHash3 r xLen k s (sliceBits xStart xLen hxl z) j) ∧
      (∀ j : Fin m, ancStart ≤ j.val →
        (j.val < seedStart ∨ seedStart + seedLen ≤ j.val) →
        ¬ (ancStart + (hashOutStart n - xLen) ≤ j.val ∧
           j.val < ancStart + (hashOutStart n - xLen) + k) → zs j = false) := by
    intro zs
    let W₀ := hashOutStart n + n
    let σ := hashWireMap xStart xLen ancStart
    have hσ_lt : ∀ p < W₀, σ p < m := fun p hp => hashWireMap_lt hdisj hanc hp
    have hσ_inj : ∀ p₁ < W₀, ∀ p₂ < W₀, σ p₁ = σ p₂ → p₁ = p₂ :=
      fun p₁ _ p₂ _ h => hashWireMap_injective hdisj h
    let X_full := patchBits seedStart seedLen hseed z s'
    let X0 := pullbackBits (W₀ := W₀) σ hσ_lt X_full
    have hrem := classicalRun_remapGateCode hσ_lt hσ_inj hcl_raw X_full
    have hX0_scr : ∀ p, hashInLen n ≤ p → p < hashOutStart n → readBit X0 p = false := by
      intro p hp1 hp2
      have hpW : p < W₀ := by omega
      rw [readBit_of_lt X0 hpW]
      dsimp only [X0, X_full, σ]; rw [pullbackBits_apply, patchBits_apply]; dsimp only [hashWireMap]
      have hnp : ¬ p < xLen := by rw [hashInLen_eq] at hp1; dsimp only [n] at hp1; omega
      have hns : ¬ (seedStart ≤ ancStart + (p - xLen) ∧ ancStart + (p - xLen) < seedStart + seedLen)
          := by rw [hashInLen_eq] at hp1; dsimp only [seedStart, seedLen, n] at hp1 ⊢; omega
      simp only [hnp, ↓reduceIte, hns, ↓reduceDIte]
      exact hz0 _ (by dsimp only; omega)
    have hX0_pad : ∀ p, xLen ≤ p → p < n → readBit X0 p = false := by
      intro p hp1 hp2
      have hpW : p < W₀ := by have := hOS_ge n; rw [hashInLen_eq] at this; omega
      rw [readBit_of_lt X0 hpW]
      dsimp only [X0, X_full, σ]; rw [pullbackBits_apply, patchBits_apply]; dsimp only [hashWireMap]
      have hnp : ¬ p < xLen := by omega
      have hns : ¬ (seedStart ≤ ancStart + (p - xLen) ∧ ancStart + (p - xLen) < seedStart + seedLen)
          := by dsimp only [seedStart, n] at hp2 ⊢; omega
      simp only [hnp, ↓reduceIte, hns, ↓reduceDIte]
      exact hz0 _ (by dsimp only; omega)
    have hX0_sem := hsem xLen k W₀ le_rfl X0 hX0_scr hX0_pad
    have hxBits_eq : (List.range xLen).map (readBit X0) =
        List.ofFn (sliceBits xStart xLen hxl z) := by
      apply List.ext_getElem (by simp)
      intro i hi _
      rw [List.length_map, List.length_range] at hi
      have hiW : i < W₀ := by have := hOS_ge n; rw [hashInLen_eq] at this; omega
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, readBit_of_lt X0 hiW,
        X0, pullbackBits_apply, X_full, patchBits_apply, σ, hashWireMap, sliceBits]
      have hns : ¬ (seedStart ≤ xStart + i ∧ xStart + i < seedStart + seedLen) := by
        dsimp only [seedStart]; omega
      simp only [hi, ↓reduceIte, hns, ↓reduceDIte]
    have hseedBits_eq : (List.range (6 * gfHalfDeg n)).map (fun j => readBit X0 (n + j)) =
        List.ofFn s := by
      apply List.ext_getElem (by simp [n, hr_eq])
      intro i hi _
      rw [List.length_map, List.length_range] at hi
      have hiW : n + i < W₀ := by have := hOS_ge n; rw [hashInLen_eq] at this; omega
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
        readBit_of_lt X0 hiW, X0, pullbackBits_apply, X_full, patchBits_apply, σ, hashWireMap]
      have hnp : ¬ n + i < xLen := by dsimp only [n]; omega
      have hin : seedStart ≤ ancStart + (n + i - xLen) ∧
          ancStart + (n + i - xLen) < seedStart + seedLen := by
        dsimp only [seedStart, seedLen, n] at hi ⊢; omega
      simp only [hnp, ↓reduceIte, hin]
      dsimp only [s']; exact congrArg s (Fin.ext (by dsimp only [seedStart, n]; omega))
    have hhash_get (j : Fin k) :
        (gfHash3Bits (gfHalfDeg n) k ((List.range (6 * gfHalfDeg n)).map fun i =>
          readBit X0 (n + i)) ((List.range xLen).map (readBit X0))).getD j.val false =
        gfHash3 r xLen k s (sliceBits xStart xLen hxl z) j := by
      rw [hxBits_eq, hseedBits_eq, hr_eq]; rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j hj
      dsimp only [zs, fwdCodes, hashFwdCodes]
      by_cases hjx : xStart ≤ j.val ∧ j.val < xStart + xLen
      · let i₀ : Fin W₀ := ⟨j.val - xStart, by have := hOS_ge n; rw [hashInLen_eq] at this; omega⟩
        have hσi : (⟨σ i₀.val, hσ_lt i₀.val i₀.isLt⟩ : Fin m) = j := by
          apply Fin.ext; dsimp only [σ, hashWireMap, i₀]
          rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]; omega
        have h1 := hrem.1 i₀; rw [hσi] at h1
        have h2 := hX0_sem i₀.val
        rw [readBit_of_lt _ i₀.isLt, readBit_of_lt _ i₀.isLt] at h2
        rw [h1, h2, ite_eq_right_of_eq_false _ _ (eq_false (by
          have := hOS_ge (xLen + k); rw [hashInLen_eq] at this; dsimp only [i₀, n] at *; omega))]
        dsimp only [X0]; rw [pullbackBits_apply, hσi]
        dsimp only [X_full]; rw [patchBits_apply, dite_eq_right (by dsimp [seedStart]; omega)]
      · have hnot : ∀ i : Fin W₀, σ i.val ≠ j.val := fun i => by
          dsimp only [σ, hashWireMap]; split_ifs <;> omega
        rw [hrem.2 j hnot]
        dsimp only [X_full]; rw [patchBits_apply, dite_eq_right (by dsimp [seedStart]; omega)]
    · intro j
      dsimp only [zs, fwdCodes, hashFwdCodes]
      let i₀ : Fin W₀ := ⟨n + j.val, by have := hOS_ge n; rw [hashInLen_eq] at this; omega⟩
      have hσi : (⟨σ i₀.val, hσ_lt i₀.val i₀.isLt⟩ : Fin m) = ⟨seedStart + j.val, by omega⟩ := by
        apply Fin.ext; dsimp only [σ, hashWireMap, i₀, seedStart, n]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]; omega
      have h1 := hrem.1 i₀; rw [hσi] at h1
      have h2 := hX0_sem i₀.val
      rw [readBit_of_lt _ i₀.isLt, readBit_of_lt _ i₀.isLt] at h2
      rw [h1, h2, ite_eq_right_of_eq_false _ _ (eq_false (by
        have := hOS_ge (xLen + k); rw [hashInLen_eq] at this
        have hjlt := j.isLt; dsimp only [i₀, seedLen, n] at hjlt ⊢; omega))]
      dsimp only [X0]; rw [pullbackBits_apply, hσi]
      dsimp only [X_full]; rw [patchBits_apply]
      rw [dite_eq_left (show seedStart ≤ seedStart + j.val ∧
        seedStart + j.val < seedStart + seedLen by omega)]
      exact congrArg s' (Fin.ext (by dsimp; omega))
    · intro j
      dsimp only [zs, fwdCodes, hashFwdCodes]
      let i₀ : Fin W₀ := ⟨hashOutStart n + j.val, by omega⟩
      have hσi : (⟨σ i₀.val, hσ_lt i₀.val i₀.isLt⟩ : Fin m) =
          ⟨ancStart + (hashOutStart n - xLen) + j.val, by
            have := hOS_ge (xLen + k); rw [hashInLen_eq] at this; dsimp only [n]; omega⟩ := by
        apply Fin.ext; dsimp only [σ, hashWireMap, i₀]
        have := hOS_ge (xLen + k); rw [hashInLen_eq] at this; dsimp only [n]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]; omega
      have h1 := hrem.1 i₀; rw [hσi] at h1
      have h2 := hX0_sem i₀.val
      rw [readBit_of_lt _ i₀.isLt, readBit_of_lt _ i₀.isLt] at h2
      rw [h1, h2, ite_eq_left_of_eq_true _ _ (eq_true (by dsimp only [i₀, n]; omega))]
      have hsub : i₀.val - hashOutStart n = j.val := by dsimp only [i₀, n]; omega
      rw [hsub, hhash_get j]
      have hX0j : X0 i₀ = false := by
        dsimp only [X0]; rw [pullbackBits_apply, hσi]
        dsimp only [X_full]; rw [patchBits_apply]
        have := hOS_ge (xLen + k); rw [hashInLen_eq] at this
        rw [dite_eq_right (by dsimp only [seedStart, seedLen, n]; omega)]
        exact hz0 _ (by dsimp only; omega)
      rw [hX0j, Bool.false_xor]
    · intro j hj1 hj2 hj3
      dsimp only [zs, fwdCodes, hashFwdCodes]
      by_cases hltW : j.val - ancStart + xLen < W₀
      · let i₀ : Fin W₀ := ⟨j.val - ancStart + xLen, hltW⟩
        have hσi : (⟨σ i₀.val, hσ_lt i₀.val i₀.isLt⟩ : Fin m) = j := by
          apply Fin.ext; dsimp only [σ, hashWireMap, i₀]
          rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]; omega
        have h1 := hrem.1 i₀; rw [hσi] at h1
        have h2 := hX0_sem i₀.val
        rw [readBit_of_lt _ i₀.isLt, readBit_of_lt _ i₀.isLt] at h2
        have hnotk : ¬ (hashOutStart n ≤ i₀.val ∧ i₀.val < hashOutStart n + k) := by
          have := hOS_ge (xLen + k); rw [hashInLen_eq] at this; dsimp only [i₀, n] at hj3 ⊢; omega
        rw [h1, h2, ite_eq_right_of_eq_false _ _ (eq_false hnotk)]
        dsimp only [X0]; rw [pullbackBits_apply, hσi]
        dsimp only [X_full]; rw [patchBits_apply, dite_eq_right (by omega)]
        exact hz0 j hj1
      · have hnot : ∀ i : Fin W₀, σ i.val ≠ j.val := fun i => by
          dsimp only [σ, hashWireMap]; split_ifs <;> omega
        rw [hrem.2 j hnot]
        dsimp only [X_full]; rw [patchBits_apply, dite_eq_right (by omega)]
        exact hz0 j hj1
  have hxs_bits := hfwd_bits x (hzero_anc x hx_ne)
  have hys_bits := hfwd_bits y (hzero_anc y hy_ne)
  have hxs_ys_anc : ∀ j : Fin m, ancStart ≤ j.val → ys j = xs j := by
    intro j hj
    dsimp only [xs, ys]
    by_cases h1 : seedStart ≤ j.val ∧ j.val < seedStart + seedLen
    · have hje : (⟨seedStart + (j.val - seedStart), by omega⟩ : Fin m) = j :=
        Fin.ext (by dsimp; omega)
      have ha := hys_bits.2.1 ⟨j.val - seedStart, by omega⟩
      have hb := hxs_bits.2.1 ⟨j.val - seedStart, by omega⟩
      rw [hje] at ha hb; rw [ha, hb]
    · by_cases h2 : ancStart + (hashOutStart n - xLen) ≤ j.val ∧
          j.val < ancStart + (hashOutStart n - xLen) + k
      · have hje : (⟨ancStart + (hashOutStart n - xLen) +
            (j.val - (ancStart + (hashOutStart n - xLen))), by
              have := hOS_ge (xLen + k); rw [hashInLen_eq] at this
              dsimp only [n]; omega⟩ : Fin m) = j :=
          Fin.ext (by dsimp; omega)
        have ha := hys_bits.2.2.1 ⟨j.val - (ancStart + (hashOutStart n - xLen)), by omega⟩
        have hb := hxs_bits.2.2.1 ⟨j.val - (ancStart + (hashOutStart n - xLen)), by omega⟩
        rw [hje] at ha hb; rw [ha, hb, hs_iso.1]
      · rw [hys_bits.2.2.2 j hj (by omega) h2, hxs_bits.2.2.2 j hj (by omega) h2]
  have hxs_agree_ys : ∀ i : Fin m, (i.val < xStart ∨ xStart + xLen ≤ i.val) → xs i = ys i := by
    intro i hi
    by_cases hanc_i : ancStart ≤ i.val
    · exact (hxs_ys_anc i hanc_i).symm
    · dsimp only [xs, ys]
      rw [hxs_bits.1 i (by omega), hys_bits.1 i (by omega)]; exact hagree i hi
  have hxs_ne_ys : xs ≠ ys := fun h => hxy (funext fun i => by
    by_cases hi : xStart ≤ i.val ∧ i.val < xStart + xLen
    · have h1 := hxs_bits.1 i (by omega)
      have h2 := hys_bits.1 i (by omega)
      have h3 := congrFun h i
      dsimp only [xs, ys] at h3
      rw [h1, h2] at h3; exact h3
    · exact hagree i (by omega))
  have hB_agree_lt (u v : Fin m → Bool) (hu : BitString.equivFin m u ∈ B)
      (hag : ∀ j : Fin m, j.val < ancStart → u j = v j) : BitString.equivFin m v ∈ B := by
    have hstep : ∀ (t : ℕ) (ht : t ≤ m), BitString.equivFin m
        (fun j : Fin m => if j.val < t then v j else u j) ∈ B := by
      intro t; induction t with
      | zero => intro _; simpa using hu
      | succ t iht =>
        intro ht
        set w0 : Fin m → Bool := fun j => if j.val < t then v j else u j
        have hw0 := iht (by omega)
        set w1 : Fin m → Bool := fun j => if j.val < t + 1 then v j else u j
        by_cases hsame : v ⟨t, by omega⟩ = u ⟨t, by omega⟩
        · have heq : w1 = w0 := funext fun j => by
            dsimp only [w1, w0]
            by_cases hj : j.val < t
            · have h1 : j.val < t + 1 := by omega
              simp only [h1, hj, ↓reduceIte]
            · by_cases hjt : j.val = t
              · have hje : j = ⟨t, by omega⟩ := Fin.ext hjt
                rw [hje]; simp [hsame]
              · have h1 : ¬ j.val < t + 1 := by omega
                simp only [h1, hj, ↓reduceIte]
          rwa [heq]
        · have ht_anc : ancStart ≤ t := by
            by_contra hlt; exact hsame (hag ⟨t, by omega⟩ (by dsimp only; omega)).symm
          have heq : w1 = Function.update w0 ⟨t, by omega⟩ (!w0 ⟨t, by omega⟩) := funext fun j => by
            dsimp only [w1, w0]
            by_cases hjt : j.val = t
            · have hje : j = ⟨t, by omega⟩ := Fin.ext hjt
              rw [hje, Function.update_self]
              simp only [show t < t + 1 by omega, lt_irrefl, ↓reduceIte]
              cases hv : v ⟨t, by omega⟩ <;> cases hu' : u ⟨t, by omega⟩ <;> simp_all
            · have hne : j ≠ ⟨t, by omega⟩ := Fin.ne_of_val_ne hjt
              rw [Function.update_of_ne hne]
              have hiff : j.val < t + 1 ↔ j.val < t := by omega
              simp [hiff]
          rw [heq]; exact (hB ⟨t, by omega⟩ (Or.inr ht_anc) w0).mp hw0
    simpa [Fin.isLt] using hstep m le_rfl
  have hxsB : BitString.equivFin m xs ∈ B_s :=
    ⟨hB_agree_lt x xs hxB (fun j hj => (hxs_bits.1 j hj).symm), fun _ _ => by simp⟩
  have hysB : BitString.equivFin m ys ∈ B_s :=
    ⟨hB_agree_lt y ys hyB (fun j hj => (hys_bits.1 j hj).symm),
      fun j hj => by simpa using (hxs_agree_ys j hj).symm⟩
  have hBs_flip : ∀ j : Fin xLen, ∀ z : Fin m → Bool, BitString.equivFin m z ∈ B_s ↔
      BitString.equivFin m (Function.update z ⟨xStart + j.val, by omega⟩
        (!z ⟨xStart + j.val, by omega⟩)) ∈ B_s := by
    intro j z
    refine and_congr (hB ⟨xStart + j.val, by omega⟩
      (Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩) z) ?_
    simp only [Set.mem_ofPred_eq, Equiv.symm_apply_apply]
    refine forall_congr' fun i => imp_congr_right fun hi => ?_
    have hne : i ≠ ⟨xStart + j.val, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
    rw [Function.update_of_ne hne]
  have hamp_mid (z : Fin m → Bool) (hz0 : ∀ j : Fin m, ancStart ≤ j.val → z j = false) :
      ψ_mid.ofLp (classicalRun fwdCodes (patchBits seedStart seedLen hseed z s')) =
        (((Real.sqrt 2)⁻¹ ^ seedLen : ℝ) : ℂ) * ψa.ofLp z := by
    dsimp only [ψ_mid]
    rw [stateAt_codesToDQPGates_apply hcl_fwd, classicalRun_reverse_eq_classicalUnrun,
      classicalUnrun_classicalRun hcl_fwd, stateAt_hadamardSeq_apply hseed]
    congr 1
    rw [Finset.sum_eq_single (fun _ => false)]
    · have hp : patchBits seedStart seedLen hseed
          (patchBits seedStart seedLen hseed z s') (fun _ => false) = z := by
        funext j; rw [patchBits_apply, patchBits_apply]
        by_cases hj : seedStart ≤ j.val ∧ j.val < seedStart + seedLen
        · rw [dite_eq_left hj]; exact (hz0 j (by dsimp only [seedStart] at hj; omega)).symm
        · rw [dite_eq_right hj, dite_eq_right hj]
      have hsg : hadSign seedStart seedLen hseed (patchBits seedStart seedLen hseed z s')
          (fun _ => false) = 1 := by
        rw [hadSign_eq]; exact Finset.prod_eq_one fun _ _ => by simp
      rw [hp, hsg, one_mul]
    · intro u _ hne
      have h0 : ψa.ofLp (patchBits seedStart seedLen hseed
          (patchBits seedStart seedLen hseed z s') u) = 0 := by
        by_contra hamp; apply hne; funext j
        have h1 := hzero_anc _ hamp ⟨seedStart + j.val, by omega⟩ (by dsimp [seedStart]; omega)
        simpa [patchBits_apply, j.isLt] using h1
      rw [h0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsupp_Bs : ∀ w : Fin m → Bool, BitString.equivFin m w ∈ B_s → w ≠ xs → w ≠ ys →
      ψ_mid.ofLp w = 0 := by
    intro w ⟨hwB, hwOut⟩ hne1 hne2
    by_contra hne
    set w1 := classicalRun fwdCodes.reverse w
    have hw1_ne : (stateAt m (hadamardSeq seedStart seedLen) ψa seedLen).ofLp w1 ≠ 0 := by
      dsimp only [ψ_mid] at hne
      rwa [stateAt_codesToDQPGates_apply hcl_fwd] at hne
    set z0 := patchBits seedStart seedLen hseed w1 (fun _ => false)
    have hz0_ne : ψa.ofLp z0 ≠ 0 := by
      rw [stateAt_hadamardSeq_apply hseed] at hw1_ne
      intro h0
      apply hw1_ne
      have hsum0 : ∑ u : Fin seedLen → Bool,
          hadSign seedStart seedLen hseed w1 u *
            ψa.ofLp (patchBits seedStart seedLen hseed w1 u) = 0 := by
        refine Finset.sum_eq_zero fun u _ => ?_
        by_cases hu : u = fun _ => false
        · subst hu; rw [show patchBits seedStart seedLen hseed w1 (fun _ => false) = z0 from rfl,
            h0, mul_zero]
        · have hz : ψa.ofLp (patchBits seedStart seedLen hseed w1 u) = 0 := by
            by_contra hamp; apply hu; funext j
            have h1 := hzero_anc _ hamp ⟨seedStart + j.val, by omega⟩ (by dsimp [seedStart]; omega)
            simpa [patchBits_apply, j.isLt] using h1
          rw [hz, mul_zero]
      rw [hsum0, mul_zero]
    have hw1_seed : ∀ j : Fin seedLen, w1 ⟨seedStart + j.val, by omega⟩ = s' j := by
      intro j
      have hdisj' : ∀ c ∈ fwdCodes.reverse, target c ≠ seedStart + j.val := fun c hc => by
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hc)
        have hge := htgt _ c₀ hc₀; rw [length_hashParamBits] at hge
        rw [remapGateCode_target]; rw [hashInLen_eq] at hge; unfold hashWireMap
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
        have hjlt := j.isLt; dsimp only [seedStart, seedLen, n] at hjlt ⊢; omega
      have h1 := readBit_classicalRun_of_forall_ne (m := m) (gs := fwdCodes.reverse) (x := w)
        (q := seedStart + j.val) hdisj'
      rw [readBit_of_lt _ (by omega), readBit_of_lt _ (by omega)] at h1
      have h2 := hwOut ⟨seedStart + j.val, by omega⟩ (Or.inr (by dsimp [seedStart]; omega))
      simp only [Equiv.symm_apply_apply] at h2
      dsimp only [w1]
      rw [h1, h2]
      exact hxs_bits.2.1 j
    have hw1_eq : w1 = patchBits seedStart seedLen hseed z0 s' := by
      funext j; dsimp only [z0]; rw [patchBits_apply, patchBits_apply]
      by_cases hj : seedStart ≤ j.val ∧ j.val < seedStart + seedLen
      · rw [dite_eq_left hj]
        have h := hw1_seed ⟨j.val - seedStart, by omega⟩
        have hje : (⟨seedStart + (j.val - seedStart), by omega⟩ : Fin m) = j :=
          Fin.ext (by dsimp; omega)
        rw [hje] at h; exact h
      · rw [dite_eq_right hj, dite_eq_right hj]
    have hw_eq : w = classicalRun fwdCodes (patchBits seedStart seedLen hseed z0 s') := by
      rw [← hw1_eq]
      dsimp only [w1]
      rw [classicalRun_reverse_eq_classicalUnrun, classicalRun_classicalUnrun hcl_fwd]
    have hz0_bits := hfwd_bits z0 (hzero_anc z0 hz0_ne)
    have hz0B : BitString.equivFin m z0 ∈ B :=
      hB_agree_lt w z0 hwB (fun j hj => by rw [hw_eq]; exact hz0_bits.1 j hj)
    have hhash_eq : gfHash3 r xLen k s (sliceBits xStart xLen hxl z0) =
        gfHash3 r xLen k s (sliceBits xStart xLen hxl x) := by
      funext j
      have h1 := hz0_bits.2.2.1 j
      have h2 := hxs_bits.2.2.1 j
      have h3 := hwOut ⟨ancStart + (hashOutStart n - xLen) + j.val, by
        have := hOS_ge (xLen + k); rw [hashInLen_eq] at this; dsimp only [n]; omega⟩
        (Or.inr (by dsimp; omega))
      simp only [Equiv.symm_apply_apply] at h3
      rw [← h1, ← h2, ← hw_eq, h3]
    have hslice_eq : sliceBits xStart xLen hxl z0 = sliceBits xStart xLen hxl x ∨
        sliceBits xStart xLen hxl z0 = sliceBits xStart xLen hxl y := by
      by_contra hne_both; push Not at hne_both
      exact hs_iso.2 z0 hz0B hz0_ne hne_both.1 hne_both.2 hhash_eq
    have hz0_out (i : Fin m) (hi : i.val < xStart ∨ xStart + xLen ≤ i.val) : z0 i = x i := by
      by_cases hanc_i : ancStart ≤ i.val
      · rw [hzero_anc z0 hz0_ne i hanc_i, hzero_anc x hx_ne i hanc_i]
      · have h1 := hz0_bits.1 i (by omega)
        have h2 := hxs_bits.1 i (by omega)
        have h3 := hwOut i hi; simp only [Equiv.symm_apply_apply] at h3
        dsimp only [xs] at h3
        rw [← h1, ← hw_eq, h3, h2]
    rcases hslice_eq with hx_sl | hy_sl
    · have hz0x : z0 = x := funext fun i => by
        by_cases hi : xStart ≤ i.val ∧ i.val < xStart + xLen
        · have h := congrFun hx_sl ⟨i.val - xStart, by omega⟩
          have hie : (⟨xStart + (i.val - xStart), by omega⟩ : Fin m) = i :=
            Fin.ext (by dsimp; omega)
          simpa [sliceBits, hie] using h
        · exact hz0_out i (by omega)
      exact hne1 (by rw [hw_eq, hz0x])
    · have hz0y : z0 = y := funext fun i => by
        by_cases hi : xStart ≤ i.val ∧ i.val < xStart + xLen
        · have h := congrFun hy_sl ⟨i.val - xStart, by omega⟩
          have hie : (⟨xStart + (i.val - xStart), by omega⟩ : Fin m) = i :=
            Fin.ext (by dsimp; omega)
          simpa [sliceBits, hie] using h
        · rw [hz0_out i (by omega), hagree i (by omega)]
      exact hne2 (by rw [hw_eq, hz0y])
  exact ⟨hxs_ne_ys, hxsB, hysB, hxs_agree_ys, hBs_flip, hsupp_Bs,
    hamp_mid x (hzero_anc x hx_ne), hamp_mid y (hzero_anc y hy_ne)⟩

/-! ### Part 3: `hashJuggleStep` and `hashEscapeStep` Transition Lower Bounds -/

/-- **Hash-Assisted Generalized Juggle Transition Lower Bound (`≥ 1 / (16 M)`)**. -/
theorem hvTrans_hashJuggleStep_pair_ge {T : HiddenVariableTheory}
    (hM : MarginalizationAxiom T) (hI : IndifferenceAxiom T)
    {hashOutStart : ℕ → ℕ} {hashGen : List Bool → List GateCode}
    (hOS_ge : ∀ n, hashInLen n + n + 1 ≤ hashOutStart n)
    (hcls : ∀ x W, hashOutStart x.length + x.length ≤ W → IsClassical W (hashGen x))
    (htgt : ∀ x c, c ∈ hashGen x → hashInLen x.length ≤ target c)
    (hsem : ∀ (xLen k W : ℕ),
      let n := xLen + k
      hashOutStart n + n ≤ W →
      ∀ (X : Fin W → Bool),
      (∀ p, hashInLen n ≤ p → p < hashOutStart n → readBit X p = false) →
      (∀ p, xLen ≤ p → p < n → readBit X p = false) →
      let xBits := (List.range xLen).map (readBit X)
      let seedBits := (List.range (6 * gfHalfDeg n)).map fun j => readBit X (n + j)
      ∀ p, readBit (classicalRun (hashGen (hashParamBits xLen k)) X) p =
        if hashOutStart n ≤ p ∧ p < hashOutStart n + k then
          readBit X p ^^
            (gfHash3Bits (gfHalfDeg n) k seedBits xBits).getD (p - hashOutStart n) false
        else readBit X p)
    (m xStart xLen k ancStart M : ℕ)
    (hdisj : xStart + xLen ≤ ancStart)
    (hanc : ancStart + (hashOutStart (xLen + k) + (xLen + k)) ≤ m)
    (hM_pos : 1 ≤ M) (hk_lo : 2 * M ≤ 2 ^ k) (hk_hi : 2 ^ k ≤ 4 * M)
    (gs : List DQPGate) {ψ₀ : Qubits m} (hψ₀ : ‖ψ₀‖ = 1) {a : ℕ}
    (hslice : ∀ s : ℕ, (hs : s < (hashJuggleStep hashGen xStart xLen k ancStart).length) →
      ∃ hlt : a + s < gs.length,
        gs[a + s]'hlt = (hashJuggleStep hashGen xStart xLen k ancStart)[s]'hs)
    (B : Set (Fin (2 ^ m)))
    (hB : ∀ (t : Fin m), ((xStart ≤ t.val ∧ t.val < xStart + xLen) ∨ ancStart ≤ t.val) →
      ∀ z : Fin m → Bool, BitString.equivFin m z ∈ B ↔
        BitString.equivFin m (Function.update z t (!z t)) ∈ B)
    (hzero_anc : ∀ z : Fin m → Bool, (stateAt m gs ψ₀ a).ofLp z ≠ 0 →
      ∀ j : Fin m, ancStart ≤ j.val → z j = false)
    (hcard_le : (@Finset.filter _ (fun z : Fin m → Bool =>
      BitString.equivFin m z ∈ B ∧ (stateAt m gs ψ₀ a).ofLp z ≠ 0)
      (fun _ => Classical.propDecidable _) Finset.univ).card ≤ M)
    (x y : Fin m → Bool) (hxy : x ≠ y)
    (hxB : BitString.equivFin m x ∈ B) (hyB : BitString.equivFin m y ∈ B)
    (hagree : ∀ i : Fin m, (i.val < xStart ∨ xStart + xLen ≤ i.val) → x i = y i)
    (hx_pos : 0 < ‖(stateAt m gs ψ₀ a).ofLp x‖ ^ 2)
    (hsign : (stateAt m gs ψ₀ a).ofLp y = (stateAt m gs ψ₀ a).ofLp x ∨
      (stateAt m gs ψ₀ a).ofLp y = -(stateAt m gs ψ₀ a).ofLp x) :
    (1 / (16 * (M : ℝ))) ≤
      hvTrans T m gs ψ₀ a (hashJuggleStep hashGen xStart xLen k ancStart).length
        (BitString.equivFin m x) (BitString.equivFin m y) := by
  classical
  let n := xLen + k
  set ψa := stateAt m gs ψ₀ a
  set r := gfRank (xLen + k)
  have ⟨hr_eq, hr_le, _⟩ := gfHalfDeg_spec (xLen + k)
  have hr_def : r = gfRank (xLen + k) := rfl
  rw [← hr_def] at hr_eq
  rw [hr_eq] at hr_le
  have h3wise : IsKWiseIndependentHash 3 (gfHash3 r xLen k) :=
    isKWiseIndependentHash_gfHash3 r xLen k (by omega) (by omega)
  have hxl : xStart + xLen ≤ m := by omega
  let S_B : Finset (Fin m → Bool) :=
    Finset.univ.filter fun z => BitString.equivFin m z ∈ B ∧ ψa.ofLp z ≠ 0
  let SX : Finset (Fin xLen → Bool) := S_B.image (sliceBits xStart xLen hxl)
  have hx_ne : ψa.ofLp x ≠ 0 := fun h0 => by
    rw [h0, norm_zero, zero_pow two_ne_zero] at hx_pos; exact lt_irrefl 0 hx_pos
  have hy_pos : 0 < ‖ψa.ofLp y‖ ^ 2 := by
    rcases hsign with h | h <;> rw [h] <;> simp [hx_pos]
  have hy_ne : ψa.ofLp y ≠ 0 := fun h0 => by
    rw [h0, norm_zero, zero_pow two_ne_zero] at hy_pos; exact lt_irrefl 0 hy_pos
  have hx_SX : sliceBits xStart xLen hxl x ∈ SX :=
    Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxB, hx_ne⟩, rfl⟩
  have hy_SX : sliceBits xStart xLen hxl y ∈ SX :=
    Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyB, hy_ne⟩, rfl⟩
  have hxy_slice : sliceBits xStart xLen hxl x ≠ sliceBits xStart xLen hxl y := fun h => by
    apply hxy; funext i
    by_cases hi : xStart ≤ i.val ∧ i.val < xStart + xLen
    · have hi' := congrFun h ⟨i.val - xStart, by omega⟩
      have hie : (⟨xStart + (i.val - xStart), by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
      simpa [sliceBits, hie] using hi'
    · exact hagree i (by omega)
  have hSX_card : SX.card ≤ M := Finset.card_image_le.trans (by convert hcard_le)
  let GoodS : Finset (Fin (6 * 3 ^ r) → Bool) :=
    Finset.univ.filter fun s =>
      gfHash3 r xLen k s (sliceBits xStart xLen hxl x) =
        gfHash3 r xLen k s (sliceBits xStart xLen hxl y) ∧
      ∀ w ∈ SX, w ≠ sliceBits xStart xLen hxl x → w ≠ sliceBits xStart xLen hxl y →
        gfHash3 r xLen k s w ≠ gfHash3 r xLen k s (sliceBits xStart xLen hxl x)
  have hGoodS_dens : (1 / (8 * (M : ℝ))) ≤ (GoodS.card : ℝ) / (2 : ℝ) ^ (6 * 3 ^ r) := by
    have hcol := unique_pair_collision_threeWise h3wise (by simp) SX hx_SX hy_SX hxy_slice
    have hcardR : Fintype.card (Fin k → Bool) = 2 ^ k := by simp
    have hcardI : Fintype.card (Fin (6 * 3 ^ r) → Bool) = 2 ^ (6 * 3 ^ r) := by simp
    rw [hcardR] at hcol
    have hcol' : (1 / ((2 ^ k : ℕ) : ℝ)) * (1 - ((SX.card - 2 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)) ≤
        (GoodS.card : ℝ) / (2 : ℝ) ^ (6 * 3 ^ r) := by
      refine hcol.trans_eq ?_
      simp only [dens, NNRat.cast_div, NNRat.cast_natCast, hcardI]
      congr 1
      · congr 1; congr 1; ext s; simp [GoodS]
      · simp only [Nat.cast_pow, Nat.cast_ofNat]
    have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
    have hloR : 2 * (M : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hk_lo
    have hhiR : ((2 ^ k : ℕ) : ℝ) ≤ 4 * (M : ℝ) := by exact_mod_cast hk_hi
    have hSX_le : ((SX.card - 2 : ℕ) : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (by omega : SX.card - 2 ≤ M)
    have h1 : (1 / (4 * (M : ℝ))) ≤ 1 / ((2 ^ k : ℕ) : ℝ) := by
      rw [one_div_le_one_div (by positivity) h2k_pos]; exact hhiR
    have h2 : (1 / 2 : ℝ) ≤ 1 - ((SX.card - 2 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
      have : ((SX.card - 2 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ h2k_pos (by norm_num)]; linarith
      linarith
    have hprod : (1 / (8 * (M : ℝ))) ≤
        (1 / ((2 ^ k : ℕ) : ℝ)) * (1 - ((SX.card - 2 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)) := by
      calc (1 / (8 * (M : ℝ))) = (1 / (4 * (M : ℝ))) * (1 / 2) := by ring
        _ ≤ _ := mul_le_mul h1 h2 (by norm_num) (by positivity)
    exact hprod.trans hcol'
  have hfive := hvTrans_fiveSeg_ge_sum_seeds hM hI hOS_ge hcls htgt
    m xStart xLen k ancStart hdisj hanc (hadamardRound xStart xLen)
    (fun φ => by rw [length_hadamardRound]; exact stateAt_hadamardRound_self hxl φ)
    gs hψ₀ hslice hzero_anc x y hx_pos hy_pos r hr_eq GoodS (1 / 2) ?_
  · calc (1 / (16 * (M : ℝ))) = (1 / (8 * (M : ℝ))) * (1 / 2) := by ring
      _ ≤ ((GoodS.card : ℝ) / (2 : ℝ) ^ (6 * 3 ^ r)) * (1 / 2) :=
          mul_le_mul_of_nonneg_right hGoodS_dens (by norm_num)
      _ ≤ _ := hfive
  · intro s hs
    have hs_iso := (Finset.mem_filter.mp hs).2
    have hblk := hashStep_isolated_seed_block hOS_ge hcls htgt hsem hdisj hanc hB ψa hzero_anc
      x y hxy hxB hyB hagree hx_ne hy_ne hr_eq s ⟨hs_iso.1, fun z hzB hz_ne h1 h2 =>
        hs_iso.2 _ (Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hzB, hz_ne⟩, rfl⟩) h1 h2⟩
    dsimp only at hblk ⊢
    let seedStart := ancStart + k
    let seedLen := 6 * gfHalfDeg (xLen + k)
    let fwdCodes := hashFwdCodes hashGen xStart xLen k ancStart
    let a_mid := a + seedLen + fwdCodes.length
    obtain ⟨hL1, hL2, hL4, hL5, hL12, hL123, hL1234, hstep_len⟩ :=
      fiveSeg_lengths seedStart seedLen fwdCodes (hadamardRound xStart xLen)
    rw [length_hadamardRound] at hL123 hL1234 hstep_len
    change (hashJuggleStep hashGen xStart xLen k ancStart).length =
      seedLen + fwdCodes.length + 2 * xLen + fwdCodes.length + seedLen at hstep_len
    have hst_amid : stateAt m gs ψ₀ a_mid =
        stateAt m (codesToDQPGates fwdCodes)
          (stateAt m (hadamardSeq seedStart seedLen) ψa seedLen) fwdCodes.length := by
      have hst_sl : ∀ t ≤ (hashJuggleStep hashGen xStart xLen k ancStart).length,
          stateAt m gs ψ₀ (a + t) =
            stateAt m (hashJuggleStep hashGen xStart xLen k ancStart) ψa t := by
        intro t ht; induction t with
        | zero => rfl
        | succ t ih =>
          rw [show a + (t + 1) = (a + t) + 1 by omega]
          obtain ⟨hlt, hgt⟩ := hslice t (by omega)
          have htl : t < (hashJuggleStep hashGen xStart xLen k ancStart).length := by omega
          simp only [stateAt_succ, List.getElem?_eq_getElem hlt,
            List.getElem?_eq_getElem htl, ih (by omega), hgt]
      rw [show a_mid = a + (seedLen + fwdCodes.length) by dsimp only [a_mid]; omega,
        hst_sl (seedLen + fwdCodes.length) (by rw [hstep_len]; omega)]
      unfold hashJuggleStep; dsimp only
      rw [stateAt_append_left m _ _ ψa (by rw [hL1234]; omega),
        stateAt_append_left m _ _ ψa (by rw [hL123]; omega),
        stateAt_append_left m _ _ ψa (by rw [hL12]),
        show seedLen + fwdCodes.length = (hadamardSeq seedStart seedLen).length + fwdCodes.length
          by rw [hL1], stateAt_append_right, hL1]
    have hmid_slice : ∀ j : ℕ, (hj : j < 2 * xLen) →
        ∃ hlt : a_mid + j < gs.length, gs[a_mid + j]'hlt =
          (hadamardRound xStart xLen)[j]'(by rw [length_hadamardRound]; exact hj) := by
      intro j hj
      obtain ⟨hlt, hgj⟩ := hslice (seedLen + fwdCodes.length + j) (by rw [hstep_len]; omega)
      refine ⟨by dsimp only [a_mid]; omega, ?_⟩
      have hidx_eq : a_mid + j = a + (seedLen + fwdCodes.length + j) := by dsimp only [a_mid]; omega
      have hge' : gs[a_mid + j]'(by dsimp only [a_mid]; omega) =
          (hashJuggleStep hashGen xStart xLen k ancStart)[seedLen + fwdCodes.length + j]'(by
            rw [hstep_len]; omega) := by
        simp only [hidx_eq]; exact hgj
      rw [hge']; unfold hashJuggleStep; dsimp only
      rw [List.getElem_append_left (by rw [hL1234]; omega),
        List.getElem_append_left (by rw [hL123]; omega),
        List.getElem_append_right (by rw [hL12]; omega)]
      congr 1; rw [hL12]; omega
    let hseed : seedStart + seedLen ≤ m := by
      have := hOS_ge (xLen + k); rw [hashInLen_eq] at this
      dsimp only [seedStart, seedLen]; omega
    let s' : Fin seedLen → Bool := fun j => s ⟨j.val, by
      have hj := j.isLt; dsimp only [seedLen] at hj; omega⟩
    let xs := classicalRun fwdCodes (patchBits seedStart seedLen hseed x s')
    let B_s : Set (Fin (2 ^ m)) :=
      B ∩ {i | ∀ j : Fin m, (j.val < xStart ∨ xStart + xLen ≤ j.val) →
        (BitString.equivFin m).symm i j = xs j}
    have hBs_blk : ∀ j : ℕ, (hj : j < 2 * xLen) →
        IsMatrixBlock (((hadamardRound xStart xLen)[j]'(by
          rw [length_hadamardRound]; exact hj)).unitary m :
            Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) B_s := by
      intro j hj
      by_cases hlt : j < xLen
      · have hgt : (hadamardRound xStart xLen)[j]'(by rw [length_hadamardRound]; exact hj) =
            .hadamard (xStart + j) := by simp [hadamardRound_eq, hadamardSeq_eq, hlt]
        rw [hgt]
        exact isMatrixBlock_dqpGate_of_invariant (by rw [DQPGate.wellFormed_hadamard]; omega)
          (hblk.2.2.2.2.1 ⟨j, hlt⟩)
      · have hgt : (hadamardRound xStart xLen)[j]'(by rw [length_hadamardRound]; exact hj) =
            .hadamard (xStart + (2 * xLen - 1 - j)) := getElem_hadamardRound_right (by omega) hj
        rw [hgt]
        exact isMatrixBlock_dqpGate_of_invariant (by rw [DQPGate.wellFormed_hadamard]; omega)
          (hblk.2.2.2.2.1 ⟨2 * xLen - 1 - j, by omega⟩)
    have hres := hvTrans_hadamardRound_pair_eq_half hM hI m xStart xLen hxl gs hψ₀
      hmid_slice B_s hBs_blk _ _ hblk.1 hblk.2.1 hblk.2.2.1 hblk.2.2.2.1
      (by rw [hst_amid]; exact hblk.2.2.2.2.2.1)
      (by rw [hst_amid, hblk.2.2.2.2.2.2.1, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]; positivity)
      (by rw [hst_amid, hblk.2.2.2.2.2.2.1, hblk.2.2.2.2.2.2.2]
          rcases hsign with h | h
          · left; rw [h]
          · right; rw [h]; ring)
    rw [length_hadamardRound, hres]


end Papers.arxiv_2403_02543
