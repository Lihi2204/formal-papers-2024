module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Tom Gur, Siddhartha Jain, Jiawei
   Li, "Quantum Communication Advantage in TFNP", arXiv:2411.03296,
   https://arxiv.org/abs/2411.03296. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Communication.Randomized
public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Probability.Product
public import Mathlib.FieldTheory.Finite.GaloisField
public import PaperLib.InformationTheory.Coding.FoldedReedSolomon.Basic
public import PaperLib.InformationTheory.Coding.ListRecovery

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Quantum Communication Advantage in TFNP

This module defines the communication models, error-correcting code parameters, and bipartite
search problems of *Quantum Communication Advantage in TFNP* (Göös, Gur, Jain, Li,
`arXiv:2411.03296`):

## Main definitions

* `Papers.arxiv_2411_03296.QSMPProtocol`: quantum simultaneous message passing (QSMP) protocols
  without shared randomness or entanglement, built on `Cslib.Quantum.prodState` and
  `Cslib.Quantum.measure`.
* `Papers.arxiv_2411_03296.detDistributionalSuccess`,
  `Papers.arxiv_2411_03296.pubCoinDistributionalSuccess`,
  `Papers.arxiv_2411_03296.maxSuccessProb`: distributional success probabilities of classical
  two-way protocols (`Cslib.Communication.Protocol` and `Cslib.Communication.PublicCoin`).
* `Papers.arxiv_2411_03296.pBiasedBit`, `Papers.arxiv_2411_03296.pBiasedOracle`: the
  `p`-biased oracle distribution.
* `Papers.arxiv_2411_03296.NullCodewordRel`, `Papers.arxiv_2411_03296.BipartiteNullCodewordRel`:
  the Yamakawa–Zhandry NullCodeword (`NC`) and Bipartite NullCodeword (`BiNC`) search relations.
* `Papers.arxiv_2411_03296.foldWord`, `Papers.arxiv_2411_03296.unfoldWord`,
  `Papers.arxiv_2411_03296.foldedLinearCode`, `Papers.arxiv_2411_03296.dualFoldedCode`:
  `m`-folding of linear codes and their Euclidean duals.
* `Papers.arxiv_2411_03296.CodeParams`: the concrete folded Reed–Solomon code family
  `n = 2^t - 1`, `q = 2^{2t}`, `N = q - 1`, `m = 2^t + 1`, `k = ⌊0.1 N⌋`.
* `Papers.arxiv_2411_03296.IsListRecoverableCode`: `(ζ, ℓ, L)` list-recoverability matching
  `InformationTheory.IsListRecoverable`.

## Main results

* `Papers.arxiv_2411_03296.foldedLinearCode_euclideanDual`: `(C^⊥)^{(m)} = (C^{(m)})^⊥`.
* `Papers.arxiv_2411_03296.foldedReedSolomon_eq_frsCode`: identification of the folded
  Reed–Solomon code with `InformationTheory.frsCode`.
* `Papers.arxiv_2411_03296.exists_det_distributionalSuccess_ge`: averaging from public-coin
  protocols to deterministic protocols.
* `Papers.arxiv_2411_03296.maxSuccessProb_eq_det`: equality of public-coin and deterministic
  distributional maximum success probability.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_03296

open Finset Polynomial
open Cslib.Communication Cslib.Quantum Cslib.Probability
open scoped BigOperators ENNReal Matrix

/-! ### 1. Quantum Simultaneous Message Passing (QSMP) protocols -/

/-- A quantum simultaneous message passing (QSMP) protocol without shared randomness or
entanglement for a relation on `X × Y × O`. Alice encodes `x` into an `aliceQubits`-qubit unit
state `aliceState x`, Bob encodes `y` into a `bobQubits`-qubit unit state `bobState y`, and Charlie
combines them with a local ancilla unit state `charlieAnc`, applies a unitary linear isometry
`charlieUnitary`, measures in the computational basis, and applies `charlieDecode`. -/
structure QSMPProtocol (X Y O : Type*) where
  /-- Number of qubits sent by Alice. -/
  aliceQubits : ℕ
  /-- Number of qubits sent by Bob. -/
  bobQubits : ℕ
  /-- Hilbert-space dimension of Alice's message (`≤ 2 ^ aliceQubits`). -/
  aliceDim : ℕ
  /-- Hilbert-space dimension of Bob's message (`≤ 2 ^ bobQubits`). -/
  bobDim : ℕ
  /-- Hilbert-space dimension of Charlie's local ancilla register. -/
  ancDim : ℕ
  /-- Alice's message fits in `aliceQubits` qubits. -/
  aliceDim_le : aliceDim ≤ 2 ^ aliceQubits
  /-- Bob's message fits in `bobQubits` qubits. -/
  bobDim_le : bobDim ≤ 2 ^ bobQubits
  /-- Alice's pure message state for input `x`. -/
  aliceState : X → EuclideanSpace ℂ (Fin aliceDim)
  /-- Bob's pure message state for input `y`. -/
  bobState : Y → EuclideanSpace ℂ (Fin bobDim)
  /-- Charlie's fixed local ancilla state (no entanglement with Alice or Bob). -/
  charlieAnc : EuclideanSpace ℂ (Fin ancDim)
  /-- Alice sends unit states. -/
  norm_aliceState : ∀ x, ‖aliceState x‖ = 1
  /-- Bob sends unit states. -/
  norm_bobState : ∀ y, ‖bobState y‖ = 1
  /-- Charlie's ancilla is a unit state. -/
  norm_charlieAnc : ‖charlieAnc‖ = 1
  /-- Charlie's unitary processing operator. -/
  charlieUnitary :
    EuclideanSpace ℂ ((Fin aliceDim × Fin bobDim) × Fin ancDim) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Fin aliceDim × Fin bobDim) × Fin ancDim)
  /-- Classical readout map from Charlie's measurement outcome to `O`. -/
  charlieDecode : (Fin aliceDim × Fin bobDim) × Fin ancDim → O

namespace QSMPProtocol

variable {X Y O : Type*}

/-- Worst-case qubit communication cost `|P|` of a QSMP protocol: total qubits sent by Alice and
Bob. -/
@[expose] def cost (P : QSMPProtocol X Y O) : ℕ :=
  P.aliceQubits + P.bobQubits

theorem cost_eq (P : QSMPProtocol X Y O) : P.cost = P.aliceQubits + P.bobQubits := rfl

/-- Charlie's final quantum state before computational-basis measurement on input `(x, y)`. -/
@[expose] def finalState (P : QSMPProtocol X Y O) (x : X) (y : Y) :
    EuclideanSpace ℂ ((Fin P.aliceDim × Fin P.bobDim) × Fin P.ancDim) :=
  P.charlieUnitary (prodState (prodState (P.aliceState x) (P.bobState y)) P.charlieAnc)

theorem finalState_eq (P : QSMPProtocol X Y O) (x : X) (y : Y) :
    P.finalState x y =
      P.charlieUnitary (prodState (prodState (P.aliceState x) (P.bobState y)) P.charlieAnc) := rfl

/-- Charlie's final quantum state is a unit vector for every input `(x, y)`. -/
theorem norm_finalState (P : QSMPProtocol X Y O) (x : X) (y : Y) :
    ‖P.finalState x y‖ = 1 := by
  rw [finalState, LinearIsometryEquiv.norm_map, norm_prodState, norm_prodState,
    P.norm_aliceState, P.norm_bobState, P.norm_charlieAnc, mul_one, mul_one]

/-- Output distribution `P(x, y) : PMF O` produced by Charlie's Born-rule measurement. -/
def outputPMF (P : QSMPProtocol X Y O) (x : X) (y : Y) : PMF O :=
  (Cslib.Quantum.measure (P.finalState x y) (P.norm_finalState x y)).map P.charlieDecode

/-- Probability that `P` outputs a valid solution for `(x, y)` under relation `R`. -/
def successProb (P : QSMPProtocol X Y O) (R : X → Y → O → Prop) (x : X) (y : Y) : ℝ :=
  ((P.outputPMF x y).toOuterMeasure {o | R x y o}).toReal

/-- Distributional success probability of `P` on input distribution `μ`. -/
def distributionalSuccess (P : QSMPProtocol X Y O) (R : X → Y → O → Prop)
    (μ : PMF (X × Y)) : ℝ :=
  ((μ.bind fun xy => (P.outputPMF xy.1 xy.2).map fun o => (xy, o)).toOuterMeasure
    {p | R p.1.1 p.1.2 p.2}).toReal

/-- `P` solves `R` in the worst case with error at most `ε`. -/
@[expose] def Solves (P : QSMPProtocol X Y O) (R : X → Y → O → Prop) (ε : ℝ) : Prop :=
  ∀ x y, 1 - ε ≤ P.successProb R x y

theorem successProb_eq_measureProb (P : QSMPProtocol X Y O) (R : X → Y → O → Prop)
    (x : X) (y : Y) [DecidablePred fun z => R x y (P.charlieDecode z)] :
    P.successProb R x y =
      Cslib.Quantum.measureProb (P.finalState x y)
        (Finset.univ.filter fun z => R x y (P.charlieDecode z)) := by
  rw [successProb, outputPMF, PMF.toOuterMeasure_map_apply]
  have hpre : P.charlieDecode ⁻¹' {o | R x y o} =
      ↑(Finset.univ.filter fun z => R x y (P.charlieDecode z)) := by
    ext z
    simp
  rw [hpre, Cslib.Quantum.measure_toOuterMeasure_apply]
  exact ENNReal.toReal_ofReal (Cslib.Quantum.measureProb_nonneg _ _)

theorem successProb_nonneg (P : QSMPProtocol X Y O) (R : X → Y → O → Prop) (x : X) (y : Y) :
    0 ≤ P.successProb R x y :=
  ENNReal.toReal_nonneg

theorem successProb_le_one (P : QSMPProtocol X Y O) (R : X → Y → O → Prop) (x : X) (y : Y) :
    P.successProb R x y ≤ 1 :=
  Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _

theorem distributionalSuccess_eq_sum [Fintype X] [Fintype Y] (P : QSMPProtocol X Y O)
    (R : X → Y → O → Prop) (μ : PMF (X × Y)) :
    P.distributionalSuccess R μ =
      ∑ xy : X × Y, (μ xy).toReal * P.successProb R xy.1 xy.2 := by
  classical
  rw [distributionalSuccess]
  set E : Set ((X × Y) × O) := {p | R p.1.1 p.1.2 p.2}
  have hmeas :
      (μ.bind fun xy => (P.outputPMF xy.1 xy.2).map fun o => (xy, o)).toOuterMeasure E =
        ∑ xy : X × Y, μ xy * (P.outputPMF xy.1 xy.2).toOuterMeasure {o | R xy.1 xy.2 o} := by
    rw [PMF.toOuterMeasure_bind_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun xy _ => ?_
    congr 1
    rw [PMF.toOuterMeasure_map_apply]
    rfl
  rw [hmeas, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun xy _ => ?_
    rw [ENNReal.toReal_mul, successProb]
  · intro xy _
    exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)

end QSMPProtocol

/-! ### 2. Classical two-way randomized communication success probability -/

section ClassicalSuccess

variable {X Y Z : Type*}

/-- Distributional success probability of a deterministic two-way protocol `p` on `μ` for
relation `R`. -/
@[expose] def detDistributionalSuccess (p : Protocol X Y Z) (μ : PMF (X × Y))
    (R : X → Y → Z → Prop) : ℝ :=
  (μ.toOuterMeasure {xy | R xy.1 xy.2 (p.run xy.1 xy.2)}).toReal

theorem detDistributionalSuccess_eq (p : Protocol X Y Z) (μ : PMF (X × Y))
    (R : X → Y → Z → Prop) :
    detDistributionalSuccess p μ R =
      (μ.toOuterMeasure {xy | R xy.1 xy.2 (p.run xy.1 xy.2)}).toReal := rfl

/-- Distributional success probability of a public-coin two-way protocol `π` on `μ` for
relation `R`. -/
@[expose] def pubCoinDistributionalSuccess (π : PublicCoin X Y Z) (μ : PMF (X × Y))
    (R : X → Y → Z → Prop) : ℝ :=
  ((π.bind fun p => μ.map fun xy => (xy, p.run xy.1 xy.2)).toOuterMeasure
    {q | R q.1.1 q.1.2 q.2}).toReal

theorem pubCoinDistributionalSuccess_eq (π : PublicCoin X Y Z) (μ : PMF (X × Y))
    (R : X → Y → Z → Prop) :
    pubCoinDistributionalSuccess π μ R =
      ((π.bind fun p => μ.map fun xy => (xy, p.run xy.1 xy.2)).toOuterMeasure
        {q | R q.1.1 q.1.2 q.2}).toReal := rfl

theorem detDistributionalSuccess_nonneg (p : Protocol X Y Z) (μ : PMF (X × Y))
    (R : X → Y → Z → Prop) : 0 ≤ detDistributionalSuccess p μ R :=
  ENNReal.toReal_nonneg

theorem detDistributionalSuccess_le_one (p : Protocol X Y Z) (μ : PMF (X × Y))
    (R : X → Y → Z → Prop) : detDistributionalSuccess p μ R ≤ 1 :=
  Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _

theorem pubCoinDistributionalSuccess_nonneg (π : PublicCoin X Y Z) (μ : PMF (X × Y))
    (R : X → Y → Z → Prop) : 0 ≤ pubCoinDistributionalSuccess π μ R :=
  ENNReal.toReal_nonneg

theorem pubCoinDistributionalSuccess_le_one (π : PublicCoin X Y Z) (μ : PMF (X × Y))
    (R : X → Y → Z → Prop) : pubCoinDistributionalSuccess π μ R ≤ 1 :=
  Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _

theorem detDistributionalSuccess_eq_one_sub_error (p : Protocol X Y Z) (μ : PMF (X × Y))
    (R : X → Y → Z → Prop) :
    detDistributionalSuccess p μ R = 1 - p.distributionalError μ R := by
  have h := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ
    {xy : X × Y | R xy.1 xy.2 (p.run xy.1 xy.2)}
  have herr : p.distributionalError μ R =
      (μ.toOuterMeasure {xy : X × Y | R xy.1 xy.2 (p.run xy.1 xy.2)}ᶜ).toReal := rfl
  rw [detDistributionalSuccess, herr]
  linarith

theorem pubCoinDistributionalSuccess_pure (p : Protocol X Y Z) (μ : PMF (X × Y))
    (R : X → Y → Z → Prop) :
    pubCoinDistributionalSuccess (PMF.pure p) μ R = detDistributionalSuccess p μ R := by
  rw [pubCoinDistributionalSuccess, PMF.pure_bind, PMF.toOuterMeasure_map_apply,
    detDistributionalSuccess]
  rfl

/-- Averaging argument: for any public-coin protocol `π` of depth at most `C` and any input
distribution `μ`, some deterministic protocol `p` in the support of `π` has depth at most `C` and
distributional success probability at least that of `π`. -/
theorem exists_det_distributionalSuccess_ge (π : PublicCoin X Y Z) (μ : PMF (X × Y))
    (R : X → Y → Z → Prop) {C : ℕ} (hC : π.depth ≤ C) :
    ∃ p : Protocol X Y Z, p.depth ≤ C ∧
      pubCoinDistributionalSuccess π μ R ≤ detDistributionalSuccess p μ R := by
  classical
  set target := pubCoinDistributionalSuccess π μ R
  by_contra h
  push Not at h
  have hlt : ∀ p ∈ π.support,
      μ.toOuterMeasure {xy | R xy.1 xy.2 (p.run xy.1 xy.2)} <
        ENNReal.ofReal target := by
    intro p hp
    have hpC : p.depth ≤ C := by
      have hle : (p.depth : ℕ∞) ≤ π.depth := le_iSup₂ (f := fun q (_ : q ∈ π.support) =>
        (q.depth : ℕ∞)) p hp
      exact Nat.cast_le.mp (hle.trans hC)
    have hlt_real := h p hpC
    have hne : μ.toOuterMeasure {xy | R xy.1 xy.2 (p.run xy.1 xy.2)} ≠ ⊤ :=
      Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
    rw [← ENNReal.toReal_lt_toReal hne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (pubCoinDistributionalSuccess_nonneg π μ R)]
    exact hlt_real
  have hsum_eq :
      (π.bind fun p => μ.map fun xy => (xy, p.run xy.1 xy.2)).toOuterMeasure
          {q | R q.1.1 q.1.2 q.2} =
        ∑' p, π p * μ.toOuterMeasure {xy | R xy.1 xy.2 (p.run xy.1 xy.2)} := by
    rw [PMF.toOuterMeasure_bind_apply]
    refine tsum_congr fun p => ?_
    congr 1
    rw [PMF.toOuterMeasure_map_apply]
    rfl
  obtain ⟨p₀, hp₀⟩ := π.support_nonempty
  have hp₀_pos : 0 < π p₀ := pos_iff_ne_zero.mpr ((PMF.mem_support_iff _ _).mp hp₀)
  have hle : ∀ p, π p * μ.toOuterMeasure {xy | R xy.1 xy.2 (p.run xy.1 xy.2)} ≤
      π p * ENNReal.ofReal target := by
    intro p
    by_cases hp : p ∈ π.support
    · exact mul_le_mul_right (hlt p hp).le (π p)
    · rw [(PMF.apply_eq_zero_iff _ _).mpr hp, zero_mul, zero_mul]
  have hlt0 : π p₀ * μ.toOuterMeasure {xy | R xy.1 xy.2 (p₀.run xy.1 xy.2)} <
      π p₀ * ENNReal.ofReal target := by
    rw [mul_comm (π p₀), mul_comm (π p₀)]
    exact ENNReal.mul_lt_mul_left hp₀_pos.ne' (PMF.apply_ne_top _ _) (hlt p₀ hp₀)
  have hne_top_lhs :
      (∑' p, π p * μ.toOuterMeasure {xy | R xy.1 xy.2 (p.run xy.1 xy.2)}) ≠ ⊤ := by
    rw [← hsum_eq]
    exact Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
  have hstrict :
      ∑' p, π p * μ.toOuterMeasure {xy | R xy.1 xy.2 (p.run xy.1 xy.2)} <
        ∑' p, π p * ENNReal.ofReal target :=
    ENNReal.tsum_lt_tsum hne_top_lhs hle hlt0
  rw [ENNReal.tsum_mul_right, π.tsum_coe, one_mul, ← hsum_eq] at hstrict
  have hself :
      (π.bind fun p => μ.map fun xy => (xy, p.run xy.1 xy.2)).toOuterMeasure
        {q | R q.1.1 q.1.2 q.2} = ENNReal.ofReal target := by
    exact (ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)).symm
  exact lt_irrefl _ (hself ▸ hstrict)

/-- Maximum distributional success probability `suc(R, μ, C)` achievable by a public-coin two-way
communication protocol of communication cost at most `C`. -/
def maxSuccessProb (R : X → Y → Z → Prop) (μ : PMF (X × Y)) (C : ℕ) : ℝ :=
  sSup {s : ℝ | ∃ π : PublicCoin X Y Z, π.depth ≤ C ∧ pubCoinDistributionalSuccess π μ R = s}

/-- Maximum distributional success probability achievable by a deterministic protocol of depth at
most `C`. -/
def detMaxSuccessProb (R : X → Y → Z → Prop) (μ : PMF (X × Y)) (C : ℕ) : ℝ :=
  sSup {s : ℝ | ∃ p : Protocol X Y Z, p.depth ≤ C ∧ detDistributionalSuccess p μ R = s}

theorem maxSuccessProb_eq_det [Nonempty Z] (R : X → Y → Z → Prop) (μ : PMF (X × Y)) (C : ℕ) :
    maxSuccessProb R μ C = detMaxSuccessProb R μ C := by
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  have hne_det : {s : ℝ | ∃ p : Protocol X Y Z, p.depth ≤ C ∧
      detDistributionalSuccess p μ R = s}.Nonempty :=
    ⟨detDistributionalSuccess (.output z₀) μ R, .output z₀, by simp [Protocol.depth], rfl⟩
  have hne_pub : {s : ℝ | ∃ π : PublicCoin X Y Z, π.depth ≤ C ∧
      pubCoinDistributionalSuccess π μ R = s}.Nonempty :=
    ⟨pubCoinDistributionalSuccess (PMF.pure (.output z₀)) μ R, PMF.pure (.output z₀), by
      simp [PublicCoin.depth, PMF.maxCost, Protocol.depth], rfl⟩
  have hbdd_det : BddAbove {s : ℝ | ∃ p : Protocol X Y Z, p.depth ≤ C ∧
      detDistributionalSuccess p μ R = s} :=
    ⟨1, by rintro s ⟨p, -, rfl⟩; exact detDistributionalSuccess_le_one p μ R⟩
  have hbdd_pub : BddAbove {s : ℝ | ∃ π : PublicCoin X Y Z, π.depth ≤ C ∧
      pubCoinDistributionalSuccess π μ R = s} :=
    ⟨1, by rintro s ⟨π, -, rfl⟩; exact pubCoinDistributionalSuccess_le_one π μ R⟩
  apply le_antisymm
  · refine csSup_le hne_pub ?_
    rintro s ⟨π, hC, rfl⟩
    obtain ⟨p, hpC, hle⟩ := exists_det_distributionalSuccess_ge π μ R hC
    exact hle.trans (le_csSup hbdd_det ⟨p, hpC, rfl⟩)
  · refine csSup_le hne_det ?_
    rintro s ⟨p, hpC, rfl⟩
    refine le_csSup hbdd_pub ⟨PMF.pure p, ?_, pubCoinDistributionalSuccess_pure p μ R⟩
    simpa [PublicCoin.depth, PMF.maxCost] using hpC

theorem maxSuccessProb_le_iff [Nonempty Z] {R : X → Y → Z → Prop} {μ : PMF (X × Y)}
    {C : ℕ} {b : ℝ} :
    maxSuccessProb R μ C ≤ b ↔
      ∀ p : Protocol X Y Z, p.depth ≤ C → detDistributionalSuccess p μ R ≤ b := by
  rw [maxSuccessProb_eq_det, detMaxSuccessProb]
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  have hne : {s : ℝ | ∃ p : Protocol X Y Z, p.depth ≤ C ∧
      detDistributionalSuccess p μ R = s}.Nonempty :=
    ⟨detDistributionalSuccess (.output z₀) μ R, .output z₀, by simp [Protocol.depth], rfl⟩
  have hbdd : BddAbove {s : ℝ | ∃ p : Protocol X Y Z, p.depth ≤ C ∧
      detDistributionalSuccess p μ R = s} :=
    ⟨1, by rintro s ⟨p, -, rfl⟩; exact detDistributionalSuccess_le_one p μ R⟩
  constructor
  · intro h p hpC
    exact (le_csSup hbdd ⟨p, hpC, rfl⟩).trans h
  · intro h
    refine csSup_le hne ?_
    rintro s ⟨p, hpC, rfl⟩
    exact h p hpC

theorem pubCoinDistributionalSuccess_le_maxSuccessProb {R : X → Y → Z → Prop}
    {μ : PMF (X × Y)} {C : ℕ} {π : PublicCoin X Y Z} (hC : π.depth ≤ C) :
    pubCoinDistributionalSuccess π μ R ≤ maxSuccessProb R μ C := by
  have hbdd : BddAbove {s : ℝ | ∃ π : PublicCoin X Y Z, π.depth ≤ C ∧
      pubCoinDistributionalSuccess π μ R = s} :=
    ⟨1, by rintro s ⟨π, -, rfl⟩; exact pubCoinDistributionalSuccess_le_one π μ R⟩
  exact le_csSup hbdd ⟨π, hC, rfl⟩

end ClassicalSuccess

/-! ### 3. `p`-biased distributions, `NC`, and `BiNC` -/

section OraclesAndRelations

/-- A `p`-biased Boolean distribution: `true` (representing `1`) with probability `p`, and
`false` (representing `0`) with probability `1 - p`. -/
@[expose] def pBiasedBit (p : ℝ) (hp : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool => if b then ENNReal.ofReal p else 1 - ENNReal.ofReal p) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    exact add_tsub_cancel_of_le (by simpa using ENNReal.ofReal_le_ofReal hp))

@[simp]
theorem pBiasedBit_true {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (pBiasedBit p hp1 true).toReal = p := by
  simp [pBiasedBit, ENNReal.toReal_ofReal hp0]

@[simp]
theorem pBiasedBit_false {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (pBiasedBit p hp1 false).toReal = 1 - p := by
  have hle : ENNReal.ofReal p ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal hp1
  simp [pBiasedBit, ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top, ENNReal.toReal_ofReal hp0]

theorem pBiasedBit_apply {p : ℝ} (hp : p ≤ 1) (b : Bool) :
    pBiasedBit p hp b = if b then ENNReal.ofReal p else 1 - ENNReal.ofReal p := by
  simp [pBiasedBit]

/-- The `p`-biased distribution on a single oracle `H_i : Alpha → Bool` where every symbol maps to
`true` (`1`) independently with probability `p`. -/
@[expose] def pBiasedSingleOracle (Alpha : Type*) [Fintype Alpha] (p : ℝ) (hp : p ≤ 1) :
    PMF (Alpha → Bool) :=
  Cslib.Probability.PMF.pi fun _ : Alpha => pBiasedBit p hp

theorem pBiasedSingleOracle_eq_pi (Alpha : Type*) [Fintype Alpha] (p : ℝ) (hp : p ≤ 1) :
    pBiasedSingleOracle Alpha p hp = Cslib.Probability.PMF.pi fun _ : Alpha => pBiasedBit p hp :=
  rfl

theorem pBiasedSingleOracle_apply (Alpha : Type*) [Fintype Alpha] (p : ℝ) (hp : p ≤ 1)
    (h : Alpha → Bool) :
    pBiasedSingleOracle Alpha p hp h = ∏ a : Alpha, pBiasedBit p hp (h a) := by
  simp [pBiasedSingleOracle, Cslib.Probability.PMF.pi_apply]

/-- The `p`-biased input distribution over `H = (H_1, …, H_n)` (`defn: biased oracle`), where each
`H_i : Alpha → Bool` maps every symbol independently to `true` (`1`) with probability `p`. -/
@[expose] def pBiasedOracle (n : ℕ) (Alpha : Type*) [Fintype Alpha] (p : ℝ) (hp : p ≤ 1) :
    PMF (Fin n → Alpha → Bool) :=
  Cslib.Probability.PMF.pi fun _ : Fin n => pBiasedSingleOracle Alpha p hp

theorem pBiasedOracle_eq_pi (n : ℕ) (Alpha : Type*) [Fintype Alpha] (p : ℝ) (hp : p ≤ 1) :
    pBiasedOracle n Alpha p hp =
      Cslib.Probability.PMF.pi fun _ : Fin n => pBiasedSingleOracle Alpha p hp := rfl

theorem pBiasedOracle_apply (n : ℕ) (Alpha : Type*) [Fintype Alpha] (p : ℝ) (hp : p ≤ 1)
    (H : Fin n → Alpha → Bool) :
    pBiasedOracle n Alpha p hp H = ∏ i : Fin n, pBiasedSingleOracle Alpha p hp (H i) := by
  simp [pBiasedOracle, Cslib.Probability.PMF.pi_apply]

/-- The bipartite `p`-biased input distribution over `(H_A, H_B)` where Alice receives the first
`nA` oracles and Bob receives the remaining `nB` oracles. -/
@[expose] def pBiasedBipartiteOracle (nA nB : ℕ) (Alpha : Type*) [Fintype Alpha] (p : ℝ)
    (hp : p ≤ 1) :
    PMF ((Fin nA → Alpha → Bool) × (Fin nB → Alpha → Bool)) :=
  (pBiasedOracle nA Alpha p hp).bind fun hA => (pBiasedOracle nB Alpha p hp).map (hA, ·)

theorem pBiasedBipartiteOracle_eq_bind (nA nB : ℕ) (Alpha : Type*) [Fintype Alpha] (p : ℝ)
    (hp : p ≤ 1) :
    pBiasedBipartiteOracle nA nB Alpha p hp =
      (pBiasedOracle nA Alpha p hp).bind fun hA => (pBiasedOracle nB Alpha p hp).map (hA, ·) :=
  rfl

/-- Combine Alice's first `n / 2` oracles and Bob's remaining `n - n / 2` oracles into an
`n`-tuple of oracles `Fin n → Alpha → Bool`. -/
@[expose] def combineOracles {n : ℕ} {Alpha : Type*} (hA : Fin (n / 2) → Alpha → Bool)
    (hB : Fin (n - n / 2) → Alpha → Bool) : Fin n → Alpha → Bool :=
  fun i =>
    if hi : (i : ℕ) < n / 2 then hA ⟨i, hi⟩
    else hB ⟨(i : ℕ) - n / 2, by omega⟩

theorem combineOracles_apply {n : ℕ} {Alpha : Type*} (hA : Fin (n / 2) → Alpha → Bool)
    (hB : Fin (n - n / 2) → Alpha → Bool) (i : Fin n) :
    combineOracles hA hB i =
      if hi : (i : ℕ) < n / 2 then hA ⟨i, hi⟩ else hB ⟨(i : ℕ) - n / 2, by omega⟩ := rfl

/-- Split an `n`-tuple of oracles into Alice's first `n / 2` oracles and Bob's remaining
`n - n / 2` oracles. -/
@[expose] def splitOracles {n : ℕ} {Alpha : Type*} (H : Fin n → Alpha → Bool) :
    (Fin (n / 2) → Alpha → Bool) × (Fin (n - n / 2) → Alpha → Bool) :=
  (fun i => H ⟨i, by omega⟩, fun j => H ⟨n / 2 + j, by omega⟩)

theorem combineOracles_splitOracles {n : ℕ} {Alpha : Type*} (H : Fin n → Alpha → Bool) :
    combineOracles (splitOracles H).1 (splitOracles H).2 = H := by
  funext i e
  unfold combineOracles splitOracles
  split_ifs with hi
  · rfl
  · have heq : (⟨n / 2 + ((i : ℕ) - n / 2), by omega⟩ : Fin n) = i := by
      ext; dsimp; omega
    simp [heq]

theorem splitOracles_combineOracles {n : ℕ} {Alpha : Type*}
    (hA : Fin (n / 2) → Alpha → Bool) (hB : Fin (n - n / 2) → Alpha → Bool) :
    splitOracles (combineOracles hA hB) = (hA, hB) := by
  apply Prod.ext <;> funext i e
  · simp [splitOracles, combineOracles]
  · simp [splitOracles, combineOracles]

/-- Equivalence between `Fin n → Alpha → Bool` and the bipartite oracle split. -/
def oracleSplitEquiv (n : ℕ) (Alpha : Type*) :
    (Fin n → Alpha → Bool) ≃ (Fin (n / 2) → Alpha → Bool) × (Fin (n - n / 2) → Alpha → Bool) where
  toFun := splitOracles
  invFun p := combineOracles p.1 p.2
  left_inv := combineOracles_splitOracles
  right_inv p := splitOracles_combineOracles p.1 p.2

/-- Pushing the `p`-biased distribution through `splitOracles` yields the product bipartite
distribution `pBiasedBipartiteOracle (n / 2) (n - n / 2)`. -/
theorem map_splitOracles_pBiasedOracle (n : ℕ) (Alpha : Type*) [Fintype Alpha]
    (p : ℝ) (hp : p ≤ 1) :
    (pBiasedOracle n Alpha p hp).map splitOracles =
      pBiasedBipartiteOracle (n / 2) (n - n / 2) Alpha p hp := by
  classical
  ext ⟨hA, hB⟩
  have hmap :
      ((pBiasedOracle n Alpha p hp).map (oracleSplitEquiv n Alpha)) (hA, hB) =
        pBiasedOracle n Alpha p hp (combineOracles hA hB) :=
    Cslib.Probability.PMF.map_equiv_apply (pBiasedOracle n Alpha p hp)
      (oracleSplitEquiv n Alpha) (hA, hB)
  change ((pBiasedOracle n Alpha p hp).map (oracleSplitEquiv n Alpha)) (hA, hB) = _
  rw [hmap, pBiasedBipartiteOracle, Cslib.Probability.PMF.bind_map_prodMk_apply]
  simp only [pBiasedOracle, Cslib.Probability.PMF.pi_apply]
  let e : Fin (n / 2) ⊕ Fin (n - n / 2) ≃ Fin n :=
    (finSumFinEquiv).trans (finCongr (Nat.add_sub_of_le (Nat.div_le_self n 2)))
  rw [← Fintype.prod_equiv e (fun k => pBiasedSingleOracle Alpha p hp (combineOracles hA hB (e k)))
    (fun i => pBiasedSingleOracle Alpha p hp (combineOracles hA hB i)) (fun _ => rfl),
    Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    congr 1
    simp [e, combineOracles, i.isLt]
  · refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    have hge : ¬(n / 2 + (j : ℕ) < n / 2) := by omega
    simp [e, combineOracles, hge]

/-- The Yamakawa–Zhandry **NullCodeword** relation `YZ^C_n` (`def:YZ`): given
`H : Fin n → Alpha → Bool`, find a codeword `x ∈ C` such that `H i (x i) = false` (`0`) for every
`i : Fin n`. -/
@[expose] def NullCodewordRel {n : ℕ} {Alpha : Type*} (C : Set (Fin n → Alpha))
    (H : Fin n → Alpha → Bool) (x : Fin n → Alpha) : Prop :=
  x ∈ C ∧ ∀ i : Fin n, H i (x i) = false

theorem nullCodewordRel_iff {n : ℕ} {Alpha : Type*} {C : Set (Fin n → Alpha)}
    {H : Fin n → Alpha → Bool} {x : Fin n → Alpha} :
    NullCodewordRel C H x ↔ x ∈ C ∧ ∀ i : Fin n, H i (x i) = false := Iff.rfl

/-- The **Bipartite NullCodeword** relation `BiNC^C_n` (`defn:binc`): Alice receives the first
`n / 2` oracles, Bob receives the remaining `n - n / 2` oracles, and they must output a codeword
`x ∈ C` such that `H_i(x_i) = 0` for all `i : Fin n`. -/
@[expose] def BipartiteNullCodewordRel {n : ℕ} {Alpha : Type*} (C : Set (Fin n → Alpha))
    (hA : Fin (n / 2) → Alpha → Bool) (hB : Fin (n - n / 2) → Alpha → Bool)
    (x : Fin n → Alpha) : Prop :=
  NullCodewordRel C (combineOracles hA hB) x

theorem bipartiteNullCodewordRel_iff_nullCodewordRel {n : ℕ} {Alpha : Type*}
    {C : Set (Fin n → Alpha)} {hA : Fin (n / 2) → Alpha → Bool}
    {hB : Fin (n - n / 2) → Alpha → Bool} {x : Fin n → Alpha} :
    BipartiteNullCodewordRel C hA hB x ↔ NullCodewordRel C (combineOracles hA hB) x := Iff.rfl

theorem bipartiteNullCodewordRel_iff {n : ℕ} {Alpha : Type*} {C : Set (Fin n → Alpha)}
    {hA : Fin (n / 2) → Alpha → Bool} {hB : Fin (n - n / 2) → Alpha → Bool} {x : Fin n → Alpha} :
    BipartiteNullCodewordRel C hA hB x ↔
      x ∈ C ∧
        (∀ i : Fin (n / 2), hA i (x ⟨i, by omega⟩) = false) ∧
        (∀ j : Fin (n - n / 2), hB j (x ⟨n / 2 + j, by omega⟩) = false) := by
  constructor
  · rintro ⟨hxC, hH⟩
    refine ⟨hxC, fun i => ?_, fun j => ?_⟩
    · have := hH ⟨i, by omega⟩
      simpa [combineOracles, i.isLt] using this
    · have := hH ⟨n / 2 + j, by omega⟩
      simpa [combineOracles, show ¬(n / 2 + (j : ℕ) < n / 2) by omega] using this
  · rintro ⟨hxC, h1, h2⟩
    refine ⟨hxC, fun i => ?_⟩
    unfold combineOracles
    split_ifs with hi
    · exact h1 ⟨i, hi⟩
    · have heq : (⟨n / 2 + ((i : ℕ) - n / 2), by omega⟩ : Fin n) = i := by
        ext; dsimp; omega
      simpa [heq] using h2 ⟨(i : ℕ) - n / 2, by omega⟩

end OraclesAndRelations

/-! ### 4. Folding of linear codes, duals, and list-recoverability -/

section FoldedCodes

/-- Row-major equivalence between folded indices `Fin n × Fin m` and unfolded indices
`Fin (n * m)`, sending `(i, j)` to `i * m + j`. -/
@[expose] def foldIndexEquiv (n m : ℕ) : Fin n × Fin m ≃ Fin (n * m) where
  toFun p := ⟨(p.1 : ℕ) * m + (p.2 : ℕ), by
    have hm : 0 < m := p.2.pos
    have hi : (p.1 : ℕ) + 1 ≤ n := p.1.isLt
    calc (p.1 : ℕ) * m + (p.2 : ℕ)
        < (p.1 : ℕ) * m + m := Nat.add_lt_add_left p.2.isLt _
      _ = ((p.1 : ℕ) + 1) * m := by ring
      _ ≤ n * m := Nat.mul_le_mul_right m hi⟩
  invFun t :=
    have hm : 0 < m := Nat.pos_of_mul_pos_left t.pos
    (⟨(t : ℕ) / m, Nat.div_lt_of_lt_mul (mul_comm n m ▸ t.isLt)⟩,
      ⟨(t : ℕ) % m, Nat.mod_lt (t : ℕ) hm⟩)
  left_inv p := by
    rcases p with ⟨i, j⟩
    have hm : 0 < m := j.pos
    ext
    · simp [add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt j.isLt]
    · simp [Nat.mod_eq_of_lt j.isLt]
  right_inv t := by
    ext
    exact Nat.div_add_mod' (t : ℕ) m

@[simp]
theorem coe_foldIndexEquiv (n m : ℕ) (i : Fin n) (j : Fin m) :
    (foldIndexEquiv n m (i, j) : ℕ) = (i : ℕ) * m + (j : ℕ) := rfl

/-- Fold a vector `x : Fin (n * m) → F` into `n` blocks of length `m` over `F`. -/
@[expose] def foldWord {F : Type*} {n m : ℕ} (x : Fin (n * m) → F) : Fin n → Fin m → F :=
  fun i j => x (foldIndexEquiv n m (i, j))

theorem foldWord_apply {F : Type*} {n m : ℕ} (x : Fin (n * m) → F) (i : Fin n) (j : Fin m) :
    foldWord x i j = x (foldIndexEquiv n m (i, j)) := rfl

/-- Unfold a folded word `z : Fin n → Fin m → F` back to `Fin (n * m) → F`. -/
@[expose] def unfoldWord {F : Type*} {n m : ℕ} (z : Fin n → Fin m → F) : Fin (n * m) → F :=
  fun t => z ((foldIndexEquiv n m).symm t).1 ((foldIndexEquiv n m).symm t).2

theorem unfoldWord_apply {F : Type*} {n m : ℕ} (z : Fin n → Fin m → F) (t : Fin (n * m)) :
    unfoldWord z t = z ((foldIndexEquiv n m).symm t).1 ((foldIndexEquiv n m).symm t).2 := rfl

@[simp]
theorem unfoldWord_foldWord {F : Type*} {n m : ℕ} (x : Fin (n * m) → F) :
    unfoldWord (foldWord x) = x := by
  ext t
  simp [unfoldWord, foldWord]

@[simp]
theorem foldWord_unfoldWord {F : Type*} {n m : ℕ} (z : Fin n → Fin m → F) :
    foldWord (unfoldWord z) = z := by
  ext i j
  simp [foldWord, unfoldWord]

/-- Linear equivalence between unfolded words `Fin (n * m) → F` and folded words
`Fin n → Fin m → F`. -/
def foldLinearEquiv (F : Type*) [Field F] (n m : ℕ) :
    (Fin (n * m) → F) ≃ₗ[F] (Fin n → Fin m → F) where
  toFun := foldWord
  invFun := unfoldWord
  left_inv := unfoldWord_foldWord
  right_inv := foldWord_unfoldWord
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section FoldedLinear

variable {F : Type*} [Field F]

theorem foldLinearEquiv_apply {n m : ℕ} (x : Fin (n * m) → F) :
    foldLinearEquiv F n m x = foldWord x := by rfl

theorem foldLinearEquiv_symm_apply {n m : ℕ} (z : Fin n → Fin m → F) :
    (foldLinearEquiv F n m).symm z = unfoldWord z := by rfl

/-- The `m`-folded linear code `C^{(m)} ≤ (Fin n → Fin m → F)` of a linear code
`C ≤ (Fin (n * m) → F)`. -/
def foldedLinearCode {n m : ℕ} (C : Submodule F (Fin (n * m) → F)) :
    Submodule F (Fin n → Fin m → F) :=
  C.map (foldLinearEquiv F n m).toLinearMap

theorem foldedLinearCode_eq_map {n m : ℕ} (C : Submodule F (Fin (n * m) → F)) :
    foldedLinearCode C = C.map (foldLinearEquiv F n m).toLinearMap := by rfl

theorem mem_foldedLinearCode {n m : ℕ} {C : Submodule F (Fin (n * m) → F)}
    {z : Fin n → Fin m → F} :
    z ∈ foldedLinearCode C ↔ unfoldWord z ∈ C := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    change unfoldWord (foldWord x) ∈ C
    rwa [unfoldWord_foldWord]
  · intro hz
    exact ⟨unfoldWord z, hz, foldWord_unfoldWord z⟩

/-- Coordinatewise Euclidean inner product on folded words `Fin n → Fin m → F`. -/
def foldedDot {n m : ℕ} (x y : Fin n → Fin m → F) : F :=
  ∑ i : Fin n, ∑ j : Fin m, x i j * y i j

theorem foldedDot_eq_sum {n m : ℕ} (x y : Fin n → Fin m → F) :
    foldedDot x y = ∑ i : Fin n, ∑ j : Fin m, x i j * y i j := by rfl

theorem foldedDot_eq_dotProduct_unfold {n m : ℕ} (x y : Fin n → Fin m → F) :
    foldedDot x y = unfoldWord x ⬝ᵥ unfoldWord y := by
  unfold foldedDot dotProduct unfoldWord
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (foldIndexEquiv n m) _ _ fun p => by simp

/-- The Euclidean dual `(C^{(m)})^⊥` of a folded linear code `C ≤ (Fin n → Fin m → F)`. -/
def dualFoldedCode {n m : ℕ} (C : Submodule F (Fin n → Fin m → F)) :
    Submodule F (Fin n → Fin m → F) where
  carrier := {y | ∀ x ∈ C, foldedDot x y = 0}
  add_mem' {y₁ y₂} hy₁ hy₂ x hx := by
    change foldedDot x (y₁ + y₂) = 0
    have h1 : foldedDot x y₁ = 0 := hy₁ x hx
    have h2 : foldedDot x y₂ = 0 := hy₂ x hx
    calc foldedDot x (y₁ + y₂)
        = foldedDot x y₁ + foldedDot x y₂ := by
          simp only [foldedDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      _ = 0 := by rw [h1, h2, add_zero]
  zero_mem' x _ := by simp [foldedDot]
  smul_mem' c y hy x hx := by
    change foldedDot x (c • y) = 0
    have h : foldedDot x (c • y) = c * foldedDot x y := by
      simp only [foldedDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h, hy x hx, mul_zero]

theorem mem_dualFoldedCode {n m : ℕ} {C : Submodule F (Fin n → Fin m → F)}
    {y : Fin n → Fin m → F} :
    y ∈ dualFoldedCode C ↔ ∀ x ∈ C, foldedDot x y = 0 := by rfl

/-- `(C^⊥)^{(m)} = (C^{(m)})^⊥`: folding commutes with taking the Euclidean dual. -/
theorem foldedLinearCode_euclideanDual {n m : ℕ} (C : Submodule F (Fin (n * m) → F)) :
    foldedLinearCode (Submodule.euclideanDual C) = dualFoldedCode (foldedLinearCode C) := by
  ext y
  rw [mem_foldedLinearCode, Submodule.mem_euclideanDual]
  change (∀ x ∈ C, x ⬝ᵥ unfoldWord y = 0) ↔ ∀ z ∈ foldedLinearCode C, foldedDot z y = 0
  constructor
  · intro hy z hz
    rw [foldedDot_eq_dotProduct_unfold]
    exact hy (unfoldWord z) (mem_foldedLinearCode.mp hz)
  · intro hy x hx
    have hfold : foldWord x ∈ foldedLinearCode C := mem_foldedLinearCode.mpr (by simpa using hx)
    have hdot := hy (foldWord x) hfold
    rwa [foldedDot_eq_dotProduct_unfold, unfoldWord_foldWord] at hdot

/-- The `m`-folded Reed–Solomon code built from `TauCeti.reedSolomonCode` at consecutive powers
`γ^0, γ^1, …, γ^{n*m - 1}` coincides with `InformationTheory.frsCode γ m n K`. -/
theorem foldedReedSolomon_eq_frsCode (γ : F) (n m K : ℕ) :
    foldedLinearCode (TauCeti.reedSolomonCode (fun t : Fin (n * m) => γ ^ (t : ℕ)) K) =
      InformationTheory.frsCode γ m n K := by
  ext z
  rw [mem_foldedLinearCode, TauCeti.mem_reedSolomonCode, InformationTheory.mem_frsCode]
  constructor
  · rintro ⟨f, hf, hfz⟩
    refine ⟨f, hf, fun i j => ?_⟩
    have := hfz (foldIndexEquiv n m (i, j))
    simpa [unfoldWord] using this
  · rintro ⟨f, hf, hfz⟩
    refine ⟨f, hf, fun t => ?_⟩
    have := hfz ((foldIndexEquiv n m).symm t).1 ((foldIndexEquiv n m).symm t).2
    have hidx : (((foldIndexEquiv n m).symm t).1 : ℕ) * m +
        (((foldIndexEquiv n m).symm t).2 : ℕ) = (t : ℕ) := by
      have h := congrArg Fin.val ((foldIndexEquiv n m).apply_symm_apply t)
      rw [coe_foldIndexEquiv] at h
      exact h
    simpa [unfoldWord, hidx] using this

end FoldedLinear

/-- `(ζ, ℓ, L)` list-recoverability (`main.tex:405-408`): for any input lists
`S : Fin n → Finset Alpha` with `|S i| ≤ ℓ`, at most `L` codewords `x ∈ C` agree with `S` on at
least `ζ * n` coordinates. -/
@[expose] def IsListRecoverableCode {n : ℕ} {Alpha : Type*} [DecidableEq Alpha]
    (C : Set (Fin n → Alpha)) (ζ : ℝ) (ℓ L : ℕ) : Prop :=
  ∀ S : Fin n → Finset Alpha, (∀ i, (S i).card ≤ ℓ) →
    {x ∈ C | ζ * n ≤ ((InformationTheory.agreementFinset x S).card : ℝ)}.ncard ≤ L

theorem isListRecoverableCode_iff {n : ℕ} {Alpha : Type*} [DecidableEq Alpha]
    {C : Set (Fin n → Alpha)} {ζ : ℝ} {ℓ L : ℕ} :
    IsListRecoverableCode C ζ ℓ L ↔
      ∀ S : Fin n → Finset Alpha, (∀ i, (S i).card ≤ ℓ) →
        {x ∈ C | ζ * n ≤ ((InformationTheory.agreementFinset x S).card : ℝ)}.ncard ≤ L := by rfl

theorem isListRecoverable_paperLib_of_code {n : ℕ} {Alpha : Type*} [Finite Alpha]
    [DecidableEq Alpha] {C : Set (Fin n → Alpha)} {ζ : ℝ} {ℓ L : ℕ}
    (h : IsListRecoverableCode C ζ ℓ L) :
    InformationTheory.IsListRecoverable C (1 - ζ) ℓ L := by
  let _ : Fintype Alpha := Fintype.ofFinite Alpha
  rw [InformationTheory.isListRecoverable_iff_ncard]
  intro S hS
  have hball : C ∩ InformationTheory.listRecoveryBall (1 - ζ) S =
      {x ∈ C | ζ * n ≤ ((InformationTheory.agreementFinset x S).card : ℝ)} := by
    ext x
    simp [InformationTheory.mem_listRecoveryBall, sub_sub_cancel]
  rw [hball]
  exact h S fun i => (hS i).le

end FoldedCodes

/-! ### 5. Concrete folded Reed–Solomon code parameters (`def: code parameters`) -/

section CodeParameters

/-- Concrete folded Reed–Solomon code parameters indexed by `t ≥ 2` (`def: code parameters`):
`n = 2^t - 1`, `q = 2^{2t}`, `N = q - 1 = n * m`, `m = 2^t + 1`, `k = N / 10`. -/
structure CodeParams where
  /-- Index parameter `t ≥ 2`. -/
  t : ℕ
  /-- Non-degeneracy lower bound `2 ≤ t`. -/
  ht : 2 ≤ t

namespace CodeParams

/-- Block length `n = 2^t - 1`. -/
@[expose] def n (P : CodeParams) : ℕ := 2 ^ P.t - 1

theorem n_eq (P : CodeParams) : P.n = 2 ^ P.t - 1 := rfl

/-- Field size `q = 2^{2t}`. -/
@[expose] def q (P : CodeParams) : ℕ := 2 ^ (2 * P.t)

theorem q_eq (P : CodeParams) : P.q = 2 ^ (2 * P.t) := rfl

/-- Unfolded code length `N = q - 1`. -/
@[expose] def N (P : CodeParams) : ℕ := P.q - 1

theorem N_eq (P : CodeParams) : P.N = P.q - 1 := rfl

/-- Folding parameter `m = 2^t + 1`. -/
@[expose] def m (P : CodeParams) : ℕ := 2 ^ P.t + 1

theorem m_eq (P : CodeParams) : P.m = 2 ^ P.t + 1 := rfl

/-- Polynomial degree bound `k = ⌊0.1 * N⌋ = N / 10` (`degree ≤ k`, i.e. dimension `k + 1`). -/
@[expose] def k (P : CodeParams) : ℕ := P.N / 10

theorem k_eq (P : CodeParams) : P.k = P.N / 10 := rfl

theorem n_pos (P : CodeParams) : 0 < P.n := by
  have h4 : 4 ≤ 2 ^ P.t := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ P.t := Nat.pow_le_pow_right (by norm_num) P.ht
  unfold n
  omega

theorem m_pos (P : CodeParams) : 0 < P.m := by
  unfold m
  exact Nat.succ_pos _

theorem two_mul_t_pos (P : CodeParams) : 0 < 2 * P.t := by
  have := P.ht
  omega

theorem n_mul_m_eq_N (P : CodeParams) : P.n * P.m = P.N := by
  unfold n m N q
  have h1 : 1 ≤ 2 ^ P.t := Nat.one_le_pow _ _ (by norm_num)
  have hpow : 2 ^ (2 * P.t) = 2 ^ P.t * 2 ^ P.t := by
    rw [two_mul, pow_add]
  rw [hpow]
  have h2 : 1 ≤ 2 ^ P.t * 2 ^ P.t := Nat.mul_pos h1 h1
  zify [h1, h2]
  ring

theorem N_pos (P : CodeParams) : 0 < P.N := by
  rw [← P.n_mul_m_eq_N]
  exact Nat.mul_pos P.n_pos P.m_pos

/-- The finite field `𝔽_q` of order `2^{2t}`, defined as a dedicated wrapper around
`GaloisField 2 (2 * P.t)` carrying canonical `Field`, `Fintype`, `DecidableEq`, `CharP 2`, and
`Algebra (ZMod 2)` instances. -/
def Field (P : CodeParams) : Type := GaloisField 2 (2 * P.t)

instance instField (P : CodeParams) : _root_.Field P.Field :=
  inferInstanceAs (_root_.Field (GaloisField 2 (2 * P.t)))

instance instFinite (P : CodeParams) : Finite P.Field :=
  inferInstanceAs (Finite (GaloisField 2 (2 * P.t)))

instance instFintypeField (P : CodeParams) : Fintype P.Field :=
  Fintype.ofFinite P.Field

instance instDecidableEqField (P : CodeParams) : DecidableEq P.Field :=
  Classical.decEq P.Field

instance instAlgebraZMod (P : CodeParams) : Algebra (ZMod 2) P.Field :=
  inferInstanceAs (Algebra (ZMod 2) (GaloisField 2 (2 * P.t)))

instance instCharPTwo (P : CodeParams) : CharP P.Field 2 :=
  inferInstanceAs (CharP (GaloisField 2 (2 * P.t)) 2)

/-- The alphabet `Σ = 𝔽_q^m`. -/
abbrev Alphabet (P : CodeParams) : Type := Fin P.m → P.Field

theorem card_field (P : CodeParams) : Fintype.card P.Field = P.q := by
  have hne : 2 * P.t ≠ 0 := P.two_mul_t_pos.ne'
  have hcard : Nat.card (GaloisField 2 (2 * P.t)) = 2 ^ (2 * P.t) :=
    GaloisField.card 2 (2 * P.t) hne
  rw [← Nat.card_eq_fintype_card]
  exact hcard

theorem card_alphabet (P : CodeParams) : Fintype.card P.Alphabet = P.q ^ P.m := by
  simp [P.card_field]

/-- A chosen generator `γ ∈ 𝔽_q^*` of the cyclic multiplicative group `(P.Field)ˣ`. -/
def genUnit (P : CodeParams) : P.Fieldˣ :=
  (IsCyclic.exists_generator (α := P.Fieldˣ)).choose

theorem genUnit_spec (P : CodeParams) :
    ∀ u : P.Fieldˣ, u ∈ Subgroup.zpowers P.genUnit :=
  (IsCyclic.exists_generator (α := P.Fieldˣ)).choose_spec

/-- The underlying nonzero field element `γ : 𝔽_q`. -/
def gen (P : CodeParams) : P.Field := (P.genUnit : P.Field)

theorem gen_ne_zero (P : CodeParams) : P.gen ≠ 0 :=
  P.genUnit.ne_zero

theorem orderOf_gen (P : CodeParams) : orderOf P.gen = P.N := by
  have hord_u : orderOf P.genUnit = Fintype.card P.Fieldˣ := by
    rw [orderOf_eq_card_of_forall_mem_zpowers P.genUnit_spec, Nat.card_eq_fintype_card]
  rw [gen, orderOf_units, hord_u, Fintype.card_units, P.card_field, N]

theorem injective_gen_pow (P : CodeParams) :
    Function.Injective (fun t : Fin (P.n * P.m) => P.gen ^ (t : ℕ)) := by
  have hord : P.m * P.n ≤ orderOf P.gen := by
    rw [mul_comm, P.n_mul_m_eq_N, P.orderOf_gen]
  have hinj := InformationTheory.injective_pow_fin_of_le_orderOf P.gen_ne_zero hord
  intro t₁ t₂ ht
  have ht' : P.gen ^ (Fin.cast (mul_comm P.n P.m) t₁ : ℕ) =
      P.gen ^ (Fin.cast (mul_comm P.n P.m) t₂ : ℕ) := by
    simpa using ht
  have heq := hinj ht'
  exact Fin.ext (by simpa using congrArg Fin.val heq)

/-- The folded Reed–Solomon code `C_n = RS^{(m)}_{𝔽_q, γ, k}` (`degree ≤ k`,
i.e., `degreeLT (k + 1)`). -/
@[expose] def code (P : CodeParams) : Submodule P.Field (Fin P.n → P.Alphabet) :=
  InformationTheory.frsCode P.gen P.m P.n (P.k + 1)

/-- The unfolded Reed–Solomon code `RS_{𝔽_q, γ, k}` of length `N = n * m`. -/
@[expose] def unfoldedRS (P : CodeParams) : Submodule P.Field (Fin (P.n * P.m) → P.Field) :=
  TauCeti.reedSolomonCode (fun t : Fin (P.n * P.m) => P.gen ^ (t : ℕ)) (P.k + 1)

theorem folded_unfoldedRS_eq_code (P : CodeParams) :
    foldedLinearCode P.unfoldedRS = P.code :=
  foldedReedSolomon_eq_frsCode P.gen P.n P.m (P.k + 1)

theorem k_add_one_le_N (P : CodeParams) : P.k + 1 ≤ P.N := by
  have hq : 16 ≤ P.q := by
    have ht4 : 4 ≤ 2 * P.t := by have := P.ht; omega
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (2 * P.t) := Nat.pow_le_pow_right (by norm_num) ht4
  have hN : 15 ≤ P.N := by unfold N; omega
  unfold k
  omega

/-- The Euclidean dual code `C_n^⊥ = (RS^{(m)}_{𝔽_q, γ, k})^⊥` equals the folded GRS code of
dimension `N - (k + 1)` (degree at most `N - k - 2`). -/
theorem dualCode_eq_foldedGRS (P : CodeParams) :
    dualFoldedCode P.code =
      foldedLinearCode
        (TauCeti.grsCode (fun t : Fin (P.n * P.m) => P.gen ^ (t : ℕ))
          (TauCeti.grsNodalUnit P.injective_gen_pow) (P.n * P.m - (P.k + 1))) := by
  rw [← P.folded_unfoldedRS_eq_code, ← foldedLinearCode_euclideanDual]
  congr 1
  simpa [unfoldedRS, Fintype.card_fin] using
    TauCeti.euclideanDual_reedSolomonCode P.injective_gen_pow
      (k := P.k + 1) (by simpa [P.n_mul_m_eq_N] using P.k_add_one_le_N)

theorem card_code (P : CodeParams) : Nat.card P.code = P.q ^ (P.k + 1) := by
  have hord : P.m * P.n ≤ orderOf P.gen := by
    rw [mul_comm, P.n_mul_m_eq_N, P.orderOf_gen]
  have hle : P.k + 1 ≤ P.m * P.n := by
    rw [mul_comm, P.n_mul_m_eq_N]
    exact P.k_add_one_le_N
  have hcard := InformationTheory.natCard_frsCode
    (InformationTheory.injective_pow_fin_of_le_orderOf P.gen_ne_zero hord) hle
  rw [Nat.card_eq_fintype_card (α := P.Field), P.card_field] at hcard
  exact hcard

end CodeParams

end CodeParameters

end Papers.arxiv_2411_03296
