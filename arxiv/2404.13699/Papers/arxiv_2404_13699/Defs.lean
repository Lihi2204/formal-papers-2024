module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Malavolta, Tomoyuki Morimae, Michael
   Walter, Takashi Yamakawa, "Exponential Quantum One-Wayness and EFI Pairs", arXiv:2404.13699,
   https://arxiv.org/abs/2404.13699. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13699.QuantumModel
public import CslibFrontier.Crypto.Negligible.Basic
public import CslibFrontier.Crypto.Negligible.InversePolynomial
public import CslibFrontier.Probability.PairwiseIndependentHash
public import CslibFrontier.Probability.BitString.AffineHash
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Exponential Quantum One-Wayness and EFI Pairs

This module formalizes all eight definitions from Sections 2–4 of Malavolta, Morimae, Walter, and
Yamakawa, *"Exponential Quantum One-Wayness and EFI Pairs"* (`arXiv:2404.13699`):

1. `PairwiseIndependentHashFamily` (Definition 1, aliasing
   `Cslib.Probability.IsPairwiseIndependentHash`).
2. `ShadowTomographyProtocol` / `ShadowTomographySolvable` (Definition 2).
3. `EFIPair` (Definition 3).
4. `CanonicalBitCommitment` with computational/statistical hiding and binding (Definition 4) and
   the trace-distance characterization `isStatHidingEps_iff_traceDistance`
   (`eq:stat hiding via TD`).
5. `OWSG` (Definition 5).
6. `IVOWSG` (Definition 6) and `OWSG.toIVOWSG`.
7. `IVOWSG.ExpSecure` / `OWSG.ExpSecure` (Definition 7).
8. `SVSIOWSG` (Definition 8).

## Main definitions

* `Papers.arxiv_2404_13699.PairwiseIndependentHashFamily`
* `Papers.arxiv_2404_13699.ShadowTomographyProtocol`, `ShadowTomographySolvable`
* `Papers.arxiv_2404_13699.EFIPair`
* `Papers.arxiv_2404_13699.CanonicalBitCommitment`
* `Papers.arxiv_2404_13699.OWSG`, `IVOWSG`, `SVSIOWSG`

## Main results

* `Papers.arxiv_2404_13699.CanonicalBitCommitment.isStatHidingEps_iff_traceDistance`:
  equivalence between statistical `ε`-hiding and trace distance `≤ ε`.
* `Papers.arxiv_2404_13699.CanonicalBitCommitment.isStatBindingEps_iff_rootFidelity`:
  equivalence between statistical `δ`-binding and root fidelity `≤ δ`.
-/

public section

namespace Papers.arxiv_2404_13699

open Matrix Cslib Cslib.Crypto Cslib.Quantum Cslib.Probability Finset Filter
open scoped BigOperators NNReal ComplexOrder

/-! ### Definition 1: Pairwise-Independent Hash Family -/

/-- Definition 1 (`main.tex:1100`): a pairwise-independent hash family `H = {h : X → Y}`,
directly reusing `Cslib.Probability.IsPairwiseIndependentHash`. -/
abbrev PairwiseIndependentHashFamily {ι X Y : Type*} [Fintype ι] [Fintype Y] [DecidableEq Y]
    (h : ι → X → Y) : Prop :=
  Cslib.Probability.IsPairwiseIndependentHash h

/-! ### Definition 2: Shadow Tomography Problem -/

/-- A `t`-copy shadow tomography protocol for `M` binary POVM elements `E : Fin M → Matrix ι ι ℂ`
on a `|ι|`-dimensional quantum system, given by a finite-outcome POVM on `(Fin t → ι)` together
with a classical estimator mapping outcomes to `[0, 1]^M`. -/
structure ShadowTomographyProtocol (ι : Type*) [Fintype ι] [DecidableEq ι] (M t : ℕ) where
  /-- Classical measurement outcome type. -/
  Outcome : Type
  /-- Finiteness of the classical outcome type. -/
  [fintypeOutcome : Fintype Outcome]
  /-- Decidable equality on the classical outcome type. -/
  [decEqOutcome : DecidableEq Outcome]
  /-- Collective measurement POVM acting on `t` copies of the state. -/
  povm : POVM Outcome (Fin t → ι)
  /-- Classical estimator mapping each outcome to predicted expectation values in `[0, 1]^M`. -/
  est : Outcome → Fin M → ℝ
  est_mem_Icc : ∀ w j, 0 ≤ est w j ∧ est w j ≤ 1

/-- Scoped `Fintype` instance on a shadow tomography protocol's outcome type. -/
scoped instance instFintypeShadowTomographyOutcome
    {ι : Type*} [Fintype ι] [DecidableEq ι] {M t : ℕ}
    (P : ShadowTomographyProtocol ι M t) : Fintype P.Outcome :=
  P.fintypeOutcome

/-- Scoped `DecidableEq` instance on a shadow tomography protocol's outcome type. -/
scoped instance instDecidableEqShadowTomographyOutcome
    {ι : Type*} [Fintype ι] [DecidableEq ι] {M t : ℕ}
    (P : ShadowTomographyProtocol ι M t) : DecidableEq P.Outcome :=
  P.decEqOutcome

/-- Definition 2 (`main.tex:1112`): the shadow tomography problem for binary POVM elements
`E : Fin M → Matrix ι ι ℂ` (`0 ≤ E_j ≤ I`) is solvable with `t` copies, additive error `ε`, and
failure probability at most `ω`. -/
@[expose] def ShadowTomographySolvable (ι : Type*) [Fintype ι] [DecidableEq ι]
    (M t : ℕ) (ε ω : ℝ) (E : Fin M → Matrix ι ι ℂ) : Prop :=
  ∃ P : ShadowTomographyProtocol ι M t,
    ∀ ρ : Matrix ι ι ℂ, IsDensityMatrix ρ →
      1 - ω ≤
        ∑ w : P.Outcome,
          if ∀ j : Fin M, |P.est w j - (E j * ρ).trace.re| ≤ ε then
            P.povm.densityProb (tensorPowerMatrix t ρ) w
          else 0

/-! ### Definition 3: EFI Pairs -/

/-- Definition 3 (`main.tex:1136`): an EFI pair is a family `{ξ_{λ, b}}_{λ ∈ ℕ, b ∈ Bool}` of
efficiently generatable mixed quantum states that are statistically far (`TD ≥ 1 / poly(λ)`) yet
computationally indistinguishable against non-uniform QPT adversaries with quantum advice. -/
structure EFIPair where
  /-- Number of output qubits in each state `ξ_{λ, b}`. -/
  stateWires : ℕ → ℕ
  /-- Number of traced-out ancilla qubits used to prepare `ξ_{λ, b}`. -/
  ancWires : ℕ → ℕ
  stateWires_poly : Turing.MultiTapeTM.ComputableInPolyTime stateWires
    Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary
  ancWires_poly : Turing.MultiTapeTM.ComputableInPolyTime ancWires
    Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary
  /-- Uniform QPT circuit preparing the purification of `ξ_{λ, b}` for `b ∈ {false, true}`. -/
  gen : Bool → UniformQPTCircuit
  gen_wires : ∀ b n, (gen b).wires n = stateWires n + ancWires n
  statisticallyFar :
    ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ (∀ n, 0 < p n) ∧
      ∀ᶠ n in atTop,
        1 / (p n : ℝ) ≤
          traceDistance
            (partialTraceSuffix (stateWires n) (ancWires n)
              (Matrix.reindex (Equiv.arrowCongr (finCongr (gen_wires false n)) (Equiv.refl Bool))
                (Equiv.arrowCongr (finCongr (gen_wires false n)) (Equiv.refl Bool))
                (pureState ((gen false).evalState n))))
            (partialTraceSuffix (stateWires n) (ancWires n)
              (Matrix.reindex (Equiv.arrowCongr (finCongr (gen_wires true n)) (Equiv.refl Bool))
                (Equiv.arrowCongr (finCongr (gen_wires true n)) (Equiv.refl Bool))
                (pureState ((gen true).evalState n))))
  compIndistinguishable :
    ∀ A : NonUniformQPTDistinguisher stateWires,
      ∃ ε : ℕ → ℝ≥0, Negligible ε ∧
        ∀ᶠ n in atTop,
          |A.acceptProb n
              (partialTraceSuffix (stateWires n) (ancWires n)
                (Matrix.reindex (Equiv.arrowCongr (finCongr (gen_wires false n)) (Equiv.refl Bool))
                  (Equiv.arrowCongr (finCongr (gen_wires false n)) (Equiv.refl Bool))
                  (pureState ((gen false).evalState n)))) -
            A.acceptProb n
              (partialTraceSuffix (stateWires n) (ancWires n)
                (Matrix.reindex (Equiv.arrowCongr (finCongr (gen_wires true n)) (Equiv.refl Bool))
                  (Equiv.arrowCongr (finCongr (gen_wires true n)) (Equiv.refl Bool))
                  (pureState ((gen true).evalState n))))| ≤ (ε n : ℝ)

namespace EFIPair

/-- Pure state prepared by `E.gen b` reindexed onto `Qubits (E.stateWires n + E.ancWires n)`. -/
noncomputable def pureVec (E : EFIPair) (b : Bool) (n : ℕ) :
    Qubits (E.stateWires n + E.ancWires n) :=
  reindexVec (Equiv.arrowCongr (finCongr (E.gen_wires b n)) (Equiv.refl Bool))
    ((E.gen b).evalState n)

theorem pureVec_apply (E : EFIPair) (b : Bool) (n : ℕ)
    (x : Fin (E.stateWires n + E.ancWires n) → Bool) :
    (E.pureVec b n).ofLp x = ((E.gen b).evalState n).ofLp (x ∘ finCongr (E.gen_wires b n)) := by
  rw [pureVec, reindexVec_apply]; rfl

theorem norm_pureVec (E : EFIPair) (b : Bool) (n : ℕ) : ‖E.pureVec b n‖ = 1 := by
  rw [pureVec, norm_reindexVec, (E.gen b).norm_evalState]

/-- Mixed output state `ξ_{n, b}` on `E.stateWires n` qubits. -/
noncomputable def state (E : EFIPair) (b : Bool) (n : ℕ) :
    Matrix (Fin (E.stateWires n) → Bool) (Fin (E.stateWires n) → Bool) ℂ :=
  partialTraceSuffix (E.stateWires n) (E.ancWires n) (pureState (E.pureVec b n))

theorem state_eq (E : EFIPair) (b : Bool) (n : ℕ) :
    E.state b n =
      partialTraceSuffix (E.stateWires n) (E.ancWires n) (pureState (E.pureVec b n)) := by rfl

theorem state_eq_reindex (E : EFIPair) (b : Bool) (n : ℕ) :
    E.state b n =
      partialTraceSuffix (E.stateWires n) (E.ancWires n)
        (Matrix.reindex (Equiv.arrowCongr (finCongr (E.gen_wires b n)) (Equiv.refl Bool))
          (Equiv.arrowCongr (finCongr (E.gen_wires b n)) (Equiv.refl Bool))
          (pureState ((E.gen b).evalState n))) := by
  rw [state, pureVec, ← reindex_pureState]

theorem isDensityMatrix_state (E : EFIPair) (b : Bool) (n : ℕ) : IsDensityMatrix (E.state b n) :=
  isDensityMatrix_partialTraceSuffix _ _ (isDensityMatrix_pureState (E.norm_pureVec b n))

end EFIPair

/-! ### Definition 4: Canonical Quantum Bit Commitments -/

/-- Definition 4 (`main.tex:1156`): a canonical quantum bit commitment scheme consists of a family
`{Q_0(λ), Q_1(λ)}` of uniform QPT unitaries acting on commitment register `C` (`cWires λ` qubits)
and reveal register `R` (`rWires λ` qubits). -/
structure CanonicalBitCommitment where
  /-- Number of qubits in the commitment register `C`. -/
  cWires : ℕ → ℕ
  /-- Number of qubits in the reveal register `R`. -/
  rWires : ℕ → ℕ
  cWires_poly : Turing.MultiTapeTM.ComputableInPolyTime cWires
    Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary
  rWires_poly : Turing.MultiTapeTM.ComputableInPolyTime rWires
    Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary
  /-- Uniform QPT unitary `Q_b(1^λ)` preparing the commitment state for bit `b`. -/
  Q : Bool → UniformQPTCircuit
  Q_wires : ∀ b n, (Q b).wires n = cWires n + rWires n

namespace CanonicalBitCommitment

/-- Committed pure state `Q_b(1^n)|0...0⟩_{C, R}` on `cWires n + rWires n` qubits. -/
noncomputable def commitPure (C : CanonicalBitCommitment) (b : Bool) (n : ℕ) :
    Qubits (C.cWires n + C.rWires n) :=
  reindexVec (Equiv.arrowCongr (finCongr (C.Q_wires b n)) (Equiv.refl Bool)) ((C.Q b).evalState n)

theorem commitPure_apply (C : CanonicalBitCommitment) (b : Bool) (n : ℕ)
    (x : Fin (C.cWires n + C.rWires n) → Bool) :
    (C.commitPure b n).ofLp x =
      ((C.Q b).evalState n).ofLp (x ∘ finCongr (C.Q_wires b n)) := by
  rw [commitPure, reindexVec_apply]; rfl

theorem norm_commitPure (C : CanonicalBitCommitment) (b : Bool) (n : ℕ) :
    ‖C.commitPure b n‖ = 1 := by
  rw [commitPure, norm_reindexVec, (C.Q b).norm_evalState]

/-- Reduced commitment state `Tr_R(Q_b |0⟩⟨0| Q_b†)` on register `C`. -/
noncomputable def commitState (C : CanonicalBitCommitment) (b : Bool) (n : ℕ) :
    Matrix (Fin (C.cWires n) → Bool) (Fin (C.cWires n) → Bool) ℂ :=
  partialTraceSuffix (C.cWires n) (C.rWires n) (pureState (C.commitPure b n))

theorem commitState_eq (C : CanonicalBitCommitment) (b : Bool) (n : ℕ) :
    C.commitState b n =
      partialTraceSuffix (C.cWires n) (C.rWires n) (pureState (C.commitPure b n)) := by rfl

theorem commitState_eq_reindex (C : CanonicalBitCommitment) (b : Bool) (n : ℕ) :
    C.commitState b n =
      partialTraceSuffix (C.cWires n) (C.rWires n)
        (Matrix.reindex (Equiv.arrowCongr (finCongr (C.Q_wires b n)) (Equiv.refl Bool))
          (Equiv.arrowCongr (finCongr (C.Q_wires b n)) (Equiv.refl Bool))
          (pureState ((C.Q b).evalState n))) := by
  rw [commitState, commitPure, ← reindex_pureState]

theorem isDensityMatrix_commitState (C : CanonicalBitCommitment) (b : Bool) (n : ℕ) :
    IsDensityMatrix (C.commitState b n) :=
  isDensityMatrix_partialTraceSuffix _ _ (isDensityMatrix_pureState (C.norm_commitPure b n))

/-- Computational `ε`-hiding: every non-uniform QPT distinguisher has advantage `≤ ε n`. -/
@[expose] def IsCompHidingEps (C : CanonicalBitCommitment) (ε : ℕ → ℝ) : Prop :=
  ∀ A : NonUniformQPTDistinguisher C.cWires,
    ∀ᶠ n in atTop,
      |A.acceptProb n (C.commitState false n) - A.acceptProb n (C.commitState true n)| ≤ ε n

/-- Computational hiding: every non-uniform QPT distinguisher has negligible advantage. -/
@[expose] def IsCompHiding (C : CanonicalBitCommitment) : Prop :=
  ∀ A : NonUniformQPTDistinguisher C.cWires,
    ∃ ε : ℕ → ℝ≥0, Negligible ε ∧
      ∀ᶠ n in atTop,
        |A.acceptProb n (C.commitState false n) - A.acceptProb n (C.commitState true n)| ≤ (ε n : ℝ)

/-- Statistical `ε`-hiding: every unbounded binary POVM on register `C` has advantage `≤ ε n`. -/
@[expose] def IsStatHidingEps (C : CanonicalBitCommitment) (ε : ℕ → ℝ) : Prop :=
  ∀ M : ∀ n, POVM Bool (Fin (C.cWires n) → Bool),
    ∀ᶠ n in atTop,
      |(M n).densityProb (C.commitState false n) true -
        (M n).densityProb (C.commitState true n) true| ≤ ε n

/-- Statistical hiding: statistical `ε`-hiding for some negligible `ε`. -/
@[expose] def IsStatHiding (C : CanonicalBitCommitment) : Prop :=
  ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ C.IsStatHidingEps (fun n => (ε n : ℝ))

/-- Equation `eq:stat hiding via TD` (`main.tex:1184`): statistical `ε`-hiding is equivalent to
trace distance `TD(ρ_{n, 0}, ρ_{n, 1}) ≤ ε(n)`. -/
theorem isStatHidingEps_iff_traceDistance (C : CanonicalBitCommitment) (ε : ℕ → ℝ) :
    C.IsStatHidingEps ε ↔
      ∀ᶠ n in atTop, traceDistance (C.commitState false n) (C.commitState true n) ≤ ε n := by
  constructor
  · intro h
    let M : ∀ n, POVM Bool (Fin (C.cWires n) → Bool) := fun n =>
      let hΔ : (C.commitState false n - C.commitState true n).IsHermitian :=
        (C.isDensityMatrix_commitState false n).posSemidef.isHermitian.sub
          (C.isDensityMatrix_commitState true n).posSemidef.isHermitian
      (helstromPOVM hΔ).map Bool.not
    filter_upwards [h M] with n hn
    have hΔ : (C.commitState false n - C.commitState true n).IsHermitian :=
      (C.isDensityMatrix_commitState false n).posSemidef.isHermitian.sub
        (C.isDensityMatrix_commitState true n).posSemidef.isHermitian
    have htr : (C.commitState false n).trace.re = (C.commitState true n).trace.re := by
      rw [(C.isDensityMatrix_commitState false n).trace_eq_one,
        (C.isDensityMatrix_commitState true n).trace_eq_one]
    have hprob (ρ : Matrix (Fin (C.cWires n) → Bool) (Fin (C.cWires n) → Bool) ℂ) :
        (M n).densityProb ρ true = (helstromPOVM hΔ).densityProb ρ false := by
      simp only [POVM.densityProb, M, POVM.map_effect]
      have hfilt : (Finset.univ.filter fun a : Bool => (!a) = true) = {false} := by decide
      rw [hfilt, Finset.sum_singleton]
    rw [hprob, hprob, helstromPOVM_densityProb_sub_false hΔ htr,
      abs_of_nonneg (traceDistance_nonneg _ _)] at hn
    exact hn
  · intro h M
    filter_upwards [h] with n hn
    have htd := POVM.abs_sum_densityProb_sub_le_traceDistance (M n) {true}
      (C.isDensityMatrix_commitState false n) (C.isDensityMatrix_commitState true n)
    simp only [Finset.sum_singleton] at htd
    exact htd.trans hn

/-- Computational `δ`-binding: for every non-uniform QPT binding adversary `U_{R, Z}`,
`bindingNorm (Q_0|0⟩) (Q_1|0⟩) U ≤ δ n`. -/
@[expose] def IsCompBindingEps (C : CanonicalBitCommitment) (δ : ℕ → ℝ) : Prop :=
  ∀ A : NonUniformQPTBindingAdversary C.rWires,
    ∀ᶠ n in atTop,
      bindingNorm (C.commitPure false n) (C.commitPure true n) (A.unitary n).1 ≤ δ n

/-- Computational binding: every non-uniform QPT binding adversary has negligible binding norm. -/
@[expose] def IsCompBinding (C : CanonicalBitCommitment) : Prop :=
  ∀ A : NonUniformQPTBindingAdversary C.rWires,
    ∃ δ : ℕ → ℝ≥0, Negligible δ ∧
      ∀ᶠ n in atTop,
        bindingNorm (C.commitPure false n) (C.commitPure true n) (A.unitary n).1 ≤ (δ n : ℝ)

/-- Statistical `δ`-binding: for every polynomial-size auxiliary register `Z` and every unbounded
unitary `U_{R, Z}`, `bindingNorm (Q_0|0⟩) (Q_1|0⟩) U ≤ δ n`. -/
@[expose] def IsStatBindingEps (C : CanonicalBitCommitment) (δ : ℕ → ℝ) : Prop :=
  ∀ (zWires : ℕ → ℕ), PolynomiallyBounded zWires →
    ∀ U : ∀ n, unitaryGroup (Fin (C.rWires n + zWires n) → Bool) ℂ,
      ∀ᶠ n in atTop, bindingNorm (C.commitPure false n) (C.commitPure true n) (U n).1 ≤ δ n

/-- Statistical binding: statistical `δ`-binding for some negligible `δ`. -/
@[expose] def IsStatBinding (C : CanonicalBitCommitment) : Prop :=
  ∃ δ : ℕ → ℝ≥0, Negligible δ ∧ C.IsStatBindingEps (fun n => (δ n : ℝ))

/-- Uhlmann characterization of statistical `δ`-binding: statistical `δ`-binding is equivalent to
root fidelity `√F(ρ_{n, 0}, ρ_{n, 1}) ≤ δ(n)`. -/
theorem isStatBindingEps_iff_rootFidelity (C : CanonicalBitCommitment) (δ : ℕ → ℝ) :
    C.IsStatBindingEps δ ↔
      ∀ᶠ n in atTop, rootFidelity (C.commitState false n) (C.commitState true n) ≤ δ n := by
  constructor
  · intro h
    have hz0 : PolynomiallyBounded (fun _ : ℕ => 0) :=
      ⟨0, Filter.Eventually.of_forall fun _ => Nat.zero_le _⟩
    choose U hU_mem hU_eq using fun n =>
      exists_unitary_bindingNorm_eq_rootFidelity (C.commitPure false n) (C.commitPure true n)
    filter_upwards [h (fun _ => 0) hz0 (fun n => ⟨U n, hU_mem n⟩)] with n hn
    simpa only [commitState, ← hU_eq n] using hn
  · intro h zWires _ U
    filter_upwards [h] with n hn
    exact (bindingNorm_le_rootFidelity (C.commitPure false n) (C.commitPure true n) (U n).2).trans
      hn

end CanonicalBitCommitment

/-! ### Definitions 5–8: OWSGs, IV-OWSGs, Exponential Security, and SV-SI-OWSGs -/

/-- Shared syntax of key generation and state generation for OWSGs, IV-OWSGs, and SV-SI-OWSGs:
* `keyGen(1^λ)` is a uniform QPT circuit on `λ + keyAnc λ` qubits; measuring the first `λ` qubits
  in the computational basis outputs `k ∈ {0, 1}^λ`.
* `stateGen(k)` is a uniform QPT circuit on `stateWires λ + (λ + stateAnc λ)` qubits taking input
  key `k` on the middle `λ` wires `[stateWires λ, stateWires λ + λ)` with all other wires `|0⟩`,
  tracing out the last `λ + stateAnc λ` wires to output the mixed state `φ_k` on `stateWires λ`
  qubits. -/
structure StateGeneratorCore where
  /-- Number of ancilla qubits used by `keyGen` beyond the `λ` key qubits. -/
  keyAnc : ℕ → ℕ
  /-- Number of output qubits in the generated state `φ_k`. -/
  stateWires : ℕ → ℕ
  /-- Number of extra ancilla qubits used by `stateGen` beyond `stateWires + λ`. -/
  stateAnc : ℕ → ℕ
  keyAnc_poly : Turing.MultiTapeTM.ComputableInPolyTime keyAnc
    Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary
  stateWires_poly : Turing.MultiTapeTM.ComputableInPolyTime stateWires
    Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary
  stateAnc_poly : Turing.MultiTapeTM.ComputableInPolyTime stateAnc
    Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary
  /-- Uniform QPT circuit implementing `KeyGen(1^λ)`. -/
  keyGen : UniformQPTCircuit
  /-- Uniform QPT circuit implementing `StateGen(k)`. -/
  stateGen : UniformQPTCircuit
  keyGen_wires : ∀ n, keyGen.wires n = n + keyAnc n
  stateGen_wires : ∀ n, stateGen.wires n = stateWires n + (n + stateAnc n)

namespace StateGeneratorCore

/-- Pure state prepared by `keyGen(1^n)` reindexed onto `n + keyAnc n` qubits. -/
noncomputable def keyGenPure (G : StateGeneratorCore) (n : ℕ) : Qubits (n + G.keyAnc n) :=
  reindexVec (Equiv.arrowCongr (finCongr (G.keyGen_wires n)) (Equiv.refl Bool))
    (G.keyGen.evalState n)

theorem keyGenPure_apply (G : StateGeneratorCore) (n : ℕ) (x : Fin (n + G.keyAnc n) → Bool) :
    (G.keyGenPure n).ofLp x = (G.keyGen.evalState n).ofLp (x ∘ finCongr (G.keyGen_wires n)) := by
  rw [keyGenPure, reindexVec_apply]; rfl

theorem norm_keyGenPure (G : StateGeneratorCore) (n : ℕ) : ‖G.keyGenPure n‖ = 1 := by
  rw [keyGenPure, norm_reindexVec, G.keyGen.norm_evalState]

/-- Key distribution `Pr[k ← KeyGen(1^n)]`. -/
noncomputable def keyProb (G : StateGeneratorCore) (n : ℕ) (k : Fin n → Bool) : ℝ :=
  (measPrefixPOVM (n + G.keyAnc n) n (Nat.le_add_right n _)).densityProb
    (pureState (G.keyGenPure n)) k

theorem keyProb_eq (G : StateGeneratorCore) (n : ℕ) (k : Fin n → Bool) :
    G.keyProb n k =
      (measPrefixPOVM (n + G.keyAnc n) n (Nat.le_add_right n _)).densityProb
        (pureState (G.keyGenPure n)) k := by rfl

theorem keyProb_nonneg (G : StateGeneratorCore) (n : ℕ) (k : Fin n → Bool) :
    0 ≤ G.keyProb n k :=
  POVM.densityProb_nonneg _ (posSemidef_pureState _) k

theorem sum_keyProb (G : StateGeneratorCore) (n : ℕ) :
    ∑ k : Fin n → Bool, G.keyProb n k = 1 := by
  simp only [keyProb, POVM.sum_densityProb,
    (isDensityMatrix_pureState (G.norm_keyGenPure n)).trace_eq_one, Complex.one_re]

/-- Input basis string `|0^{stateWires}⟩ ⊗ |k⟩ ⊗ |0^{stateAnc}⟩` fed into `stateGen`. -/
def stateGenInput (G : StateGeneratorCore) (n : ℕ) (k : Fin n → Bool) :
    Fin (G.stateWires n + (n + G.stateAnc n)) → Bool :=
  (splitBitsEquiv (G.stateWires n) (n + G.stateAnc n)).symm
    (fun _ => false, (splitBitsEquiv n (G.stateAnc n)).symm (k, fun _ => false))

theorem stateGenInput_eq (G : StateGeneratorCore) (n : ℕ) (k : Fin n → Bool) :
    G.stateGenInput n k =
      (splitBitsEquiv (G.stateWires n) (n + G.stateAnc n)).symm
        (fun _ => false, (splitBitsEquiv n (G.stateAnc n)).symm (k, fun _ => false)) := by rfl

/-- Pure state `|Φ_k⟩_{A, B}` prepared by `stateGen` on key `k`, on
`stateWires n + (n + stateAnc n)` qubits. -/
noncomputable def stateGenPure (G : StateGeneratorCore) (n : ℕ) (k : Fin n → Bool) :
    Qubits (G.stateWires n + (n + G.stateAnc n)) :=
  reindexVec (Equiv.arrowCongr (finCongr (G.stateGen_wires n)) (Equiv.refl Bool))
    (QGateCode.eval (G.stateGen.wires n) (G.stateGen.gates n)
      (ket (G.stateGenInput n k ∘ finCongr (G.stateGen_wires n))))

theorem stateGenPure_apply (G : StateGeneratorCore) (n : ℕ) (k : Fin n → Bool)
    (x : Fin (G.stateWires n + (n + G.stateAnc n)) → Bool) :
    (G.stateGenPure n k).ofLp x =
      (QGateCode.eval (G.stateGen.wires n) (G.stateGen.gates n)
        (ket (G.stateGenInput n k ∘ finCongr (G.stateGen_wires n)))).ofLp
        (x ∘ finCongr (G.stateGen_wires n)) := by
  rw [stateGenPure, reindexVec_apply]; rfl

theorem norm_stateGenPure (G : StateGeneratorCore) (n : ℕ) (k : Fin n → Bool) :
    ‖G.stateGenPure n k‖ = 1 := by
  rw [stateGenPure, norm_reindexVec, LinearIsometryEquiv.norm_map, norm_ket]

/-- Mixed output state `φ_k = Tr_B(|Φ_k⟩⟨Φ_k|)` on `stateWires n` qubits. -/
noncomputable def state (G : StateGeneratorCore) (n : ℕ) (k : Fin n → Bool) :
    Matrix (Fin (G.stateWires n) → Bool) (Fin (G.stateWires n) → Bool) ℂ :=
  partialTraceSuffix (G.stateWires n) (n + G.stateAnc n) (pureState (G.stateGenPure n k))

theorem state_eq (G : StateGeneratorCore) (n : ℕ) (k : Fin n → Bool) :
    G.state n k =
      partialTraceSuffix (G.stateWires n) (n + G.stateAnc n) (pureState (G.stateGenPure n k)) := by
  rfl

theorem isDensityMatrix_state (G : StateGeneratorCore) (n : ℕ) (k : Fin n → Bool) :
    IsDensityMatrix (G.state n k) :=
  isDensityMatrix_partialTraceSuffix _ _ (isDensityMatrix_pureState (G.norm_stateGenPure n k))

/-- `t`-copy tensor power state `φ_k^{\otimes t}` reindexed onto `t * stateWires n` qubits. -/
noncomputable def tensorState (G : StateGeneratorCore) (t : ℕ → ℕ) (n : ℕ) (k : Fin n → Bool) :
    Matrix (Fin (t n * G.stateWires n) → Bool) (Fin (t n * G.stateWires n) → Bool) ℂ :=
  Matrix.reindex (tensorBitsEquiv (G.stateWires n) (t n)).symm
    (tensorBitsEquiv (G.stateWires n) (t n)).symm
    (tensorPowerMatrix (t n) (G.state n k))

theorem tensorState_eq (G : StateGeneratorCore) (t : ℕ → ℕ) (n : ℕ) (k : Fin n → Bool) :
    G.tensorState t n k =
      Matrix.reindex (tensorBitsEquiv (G.stateWires n) (t n)).symm
        (tensorBitsEquiv (G.stateWires n) (t n)).symm
        (tensorPowerMatrix (t n) (G.state n k)) := by rfl

theorem isDensityMatrix_tensorState (G : StateGeneratorCore) (t : ℕ → ℕ) (n : ℕ)
    (k : Fin n → Bool) : IsDensityMatrix (G.tensorState t n k) :=
  isDensityMatrix_reindex _ (isDensityMatrix_tensorPower (t n) (G.isDensityMatrix_state n k))

end StateGeneratorCore

/-- Definition 6 (`main.tex:1243`): an inefficiently-verifiable one-way state generator (IV-OWSG),
where `Ver(k', φ)` is an arbitrary (not necessarily efficient) binary POVM for each key `k'`. -/
structure IVOWSG extends StateGeneratorCore where
  /-- Arbitrary (not necessarily efficient) binary verification POVM `Ver(k', ·)`. -/
  ver : ∀ n, (Fin n → Bool) → POVM Bool (Fin (stateWires n) → Bool)
  correctness :
    ∃ ε : ℕ → ℝ≥0, Negligible ε ∧
      ∀ᶠ n in atTop,
        1 - (ε n : ℝ) ≤
          ∑ k : Fin n → Bool, toStateGeneratorCore.keyProb n k *
            (ver n k).densityProb (toStateGeneratorCore.state n k) true
  security :
    ∀ (t : ℕ → ℕ), PolynomiallyBounded t →
      ∀ A : NonUniformQPTKeyAdversary (fun n => t n * stateWires n) id,
        ∃ ε : ℕ → ℝ≥0, Negligible ε ∧
          ∀ᶠ n in atTop,
            ∑ k : Fin n → Bool, toStateGeneratorCore.keyProb n k *
              ∑ k' : Fin n → Bool,
                A.outputProb n (toStateGeneratorCore.tensorState t n k) k' *
                  (ver n k').densityProb (toStateGeneratorCore.state n k) true ≤ (ε n : ℝ)

namespace IVOWSG

/-- Verification probability `Pr[⊤ ← Ver(k', φ_k)]`. -/
noncomputable def verProb (G : IVOWSG) (n : ℕ) (k' k : Fin n → Bool) : ℝ :=
  (G.ver n k').densityProb (G.state n k) true

theorem verProb_eq (G : IVOWSG) (n : ℕ) (k' k : Fin n → Bool) :
    G.verProb n k' k = (G.ver n k').densityProb (G.state n k) true := by rfl

/-- Adversary winning probability `Pr[⊤ ← Ver(k', φ_k) : k ← KeyGen, k' ← A(φ_k^{\otimes t})]`. -/
noncomputable def winProb (G : IVOWSG) (t : ℕ → ℕ)
    (A : NonUniformQPTKeyAdversary (fun n => t n * G.stateWires n) id) (n : ℕ) : ℝ :=
  ∑ k : Fin n → Bool, G.keyProb n k *
    ∑ k' : Fin n → Bool, A.outputProb n (G.tensorState t n k) k' * G.verProb n k' k

theorem winProb_eq (G : IVOWSG) (t : ℕ → ℕ)
    (A : NonUniformQPTKeyAdversary (fun n => t n * G.stateWires n) id) (n : ℕ) :
    G.winProb t A n =
      ∑ k : Fin n → Bool, G.keyProb n k *
        ∑ k' : Fin n → Bool, A.outputProb n (G.tensorState t n k) k' * G.verProb n k' k := by rfl

/-- Definition 7 (`main.tex:1250`): `δ`-exponential security of an IV-OWSG: for every polynomial
`t` and every non-uniform QPT adversary `A`, `winProb ≤ 2^(-δ(λ))` for large `λ`. -/
@[expose] def ExpSecure (G : IVOWSG) (δ : ℕ → ℝ) : Prop :=
  ∀ (t : ℕ → ℕ), PolynomiallyBounded t →
    ∀ A : NonUniformQPTKeyAdversary (fun n => t n * G.stateWires n) id,
      ∀ᶠ n in atTop, G.winProb t A n ≤ (2 : ℝ) ^ (-δ n)

end IVOWSG

/-- Verification POVM induced by a uniform QPT circuit taking state `φ` on `[0, stateWires n)` and
key `k'` on `[stateWires n, stateWires n + n)` plus clean ancillas, outputting wire `0`. -/
noncomputable def owsgVerPOVM (verCircuit : UniformQPTCircuit) (stateWires verAnc : ℕ → ℕ)
    (hW : ∀ n, verCircuit.wires n = stateWires n + (n + verAnc n))
    (hPos : ∀ n, 0 < stateWires n + (n + verAnc n)) (n : ℕ) (k' : Fin n → Bool) :
    POVM Bool (Fin (stateWires n) → Bool) :=
  let e := Equiv.arrowCongr (finCongr (hW n)) (Equiv.refl Bool)
  let U := Matrix.reindex e e (verCircuit.unitary n).1
  let P := reindexMatrix (splitBitsEquiv (stateWires n) (n + verAnc n)).symm
  let V := appendPureIsometry (ι := Fin (stateWires n) → Bool)
    (ket ((splitBitsEquiv n (verAnc n)).symm (k', fun _ => false)))
  pullbackIsometryPOVM (measBit0POVM (stateWires n + (n + verAnc n)) (hPos n)) (U * P * V) (by
    have hU : Uᴴ * U = 1 := by
      let W : Matrix (Fin (verCircuit.wires n) → Bool) (Fin (verCircuit.wires n) → Bool) ℂ :=
        (verCircuit.unitary n).1
      have hWstar : Wᴴ * W = 1 :=
        congrArg Subtype.val (Unitary.star_mul_self (verCircuit.unitary n))
      have hUeq : U = reindexMatrix e * W * (reindexMatrix e)ᴴ :=
        reindex_eq_mul_conjTranspose e W
      calc Uᴴ * U
          = (reindexMatrix e * W * (reindexMatrix e)ᴴ)ᴴ *
              (reindexMatrix e * W * (reindexMatrix e)ᴴ) := by rw [hUeq]
        _ = reindexMatrix e * Wᴴ * ((reindexMatrix e)ᴴ * reindexMatrix e) * W *
              (reindexMatrix e)ᴴ := by
            simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = reindexMatrix e * (Wᴴ * W) * (reindexMatrix e)ᴴ := by
            rw [reindexMatrix_conjTranspose_mul, Matrix.mul_one, ← Matrix.mul_assoc,
              Matrix.mul_assoc (reindexMatrix e)]
        _ = reindexMatrix e * (reindexMatrix e)ᴴ := by rw [hWstar, Matrix.mul_one]
        _ = 1 := reindexMatrix_mul_conjTranspose e
    calc (U * P * V)ᴴ * (U * P * V)
        = Vᴴ * Pᴴ * (Uᴴ * U) * P * V := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = Vᴴ * (Pᴴ * P) * V := by
          rw [hU, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_assoc Vᴴ]
      _ = Vᴴ * V := by rw [reindexMatrix_conjTranspose_mul, Matrix.mul_one]
      _ = 1 := appendPureIsometry_conjTranspose_mul (norm_ket _))

/-- Definition 5 (`main.tex:1216`): a one-way state generator (OWSG), where `Ver(k', φ)` is a
uniform QPT quantum circuit taking `φ` on `[0, stateWires n)` and `k'` on
`[stateWires n, stateWires n + n)` plus clean ancillas, outputting wire `0`. -/
structure OWSG extends StateGeneratorCore where
  /-- Number of ancilla qubits used by the verification circuit. -/
  verAnc : ℕ → ℕ
  verAnc_poly : Turing.MultiTapeTM.ComputableInPolyTime verAnc
    Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary
  /-- Uniform QPT verification circuit implementing `Ver(k', φ)`. -/
  verCircuit : UniformQPTCircuit
  verCircuit_wires : ∀ n, verCircuit.wires n = stateWires n + (n + verAnc n)
  verCircuit_pos : ∀ n, 0 < stateWires n + (n + verAnc n)
  correctness :
    ∃ ε : ℕ → ℝ≥0, Negligible ε ∧
      ∀ᶠ n in atTop,
        1 - (ε n : ℝ) ≤
          ∑ k : Fin n → Bool, toStateGeneratorCore.keyProb n k *
            (owsgVerPOVM verCircuit stateWires verAnc verCircuit_wires verCircuit_pos
              n k).densityProb (toStateGeneratorCore.state n k) true
  security :
    ∀ (t : ℕ → ℕ), PolynomiallyBounded t →
      ∀ A : NonUniformQPTKeyAdversary (fun n => t n * stateWires n) id,
        ∃ ε : ℕ → ℝ≥0, Negligible ε ∧
          ∀ᶠ n in atTop,
            ∑ k : Fin n → Bool, toStateGeneratorCore.keyProb n k *
              ∑ k' : Fin n → Bool,
                A.outputProb n (toStateGeneratorCore.tensorState t n k) k' *
                  (owsgVerPOVM verCircuit stateWires verAnc verCircuit_wires verCircuit_pos
                    n k').densityProb (toStateGeneratorCore.state n k) true ≤ (ε n : ℝ)

namespace OWSG

/-- Every OWSG is in particular an IV-OWSG (forgetting efficiency of verification). -/
noncomputable def toIVOWSG (G : OWSG) : IVOWSG where
  toStateGeneratorCore := G.toStateGeneratorCore
  ver := owsgVerPOVM G.verCircuit G.stateWires G.verAnc G.verCircuit_wires G.verCircuit_pos
  correctness := G.correctness
  security := G.security

/-- Definition 7 (`main.tex:1250`) specialized to OWSGs. -/
@[expose] def ExpSecure (G : OWSG) (δ : ℕ → ℝ) : Prop :=
  G.toIVOWSG.ExpSecure δ

end OWSG

/-- Definition 8 (`main.tex:1266`): a secretly-verifiable and statistically-invertible one-way
state generator (SV-SI-OWSG). -/
structure SVSIOWSG extends StateGeneratorCore where
  statInvertible :
    ∃ (P : ∀ n, POVM (Fin n → Bool) (Fin (stateWires n) → Bool)) (ε : ℕ → ℝ≥0),
      Negligible ε ∧
      ∀ᶠ n in atTop,
        (∀ k : Fin n → Bool,
          1 - (ε n : ℝ) ≤ (P n).densityProb (toStateGeneratorCore.state n k) k) ∧
        (∀ k k' : Fin n → Bool, k ≠ k' →
          (P n).densityProb (toStateGeneratorCore.state n k) k' ≤ (ε n : ℝ))
  compNonInvertible :
    ∀ (t : ℕ → ℕ), PolynomiallyBounded t →
      ∀ A : NonUniformQPTKeyAdversary (fun n => t n * stateWires n) id,
        ∃ ε : ℕ → ℝ≥0, Negligible ε ∧
          ∀ᶠ n in atTop,
            ∑ k : Fin n → Bool, toStateGeneratorCore.keyProb n k *
              A.outputProb n (toStateGeneratorCore.tensorState t n k) k ≤ (ε n : ℝ)

/-! ### Non-Degenerate Domain Witnesses -/

/-- Non-degenerate witness that `PairwiseIndependentHashFamily` is inhabited on multi-bit domains
via affine maps over `GF(2)`. -/
theorem witness_pairwiseIndependentHashFamily :
    PairwiseIndependentHashFamily (Cslib.BitString.LinearHash.affineHash (k := 2) (n := 3)) :=
  Cslib.BitString.LinearHash.isPairwiseIndependentHash_affineHash 2 3

/-- Non-degenerate witness that `CanonicalBitCommitment` is inhabited by a genuine 2-qubit
statistically `0`-hiding commitment scheme (`Q_0 = Q_1 = H_0`). -/
theorem witness_canonicalBitCommitment_statHiding :
    ∃ C : CanonicalBitCommitment, C.IsStatHidingEps (fun _ => 0) := by
  let Q : UniformQPTCircuit :=
    { wires := fun _ => 2
      gates := fun _ => [QGateCode.hadamard 0]
      wires_poly := Turing.MultiTapeTM.ComputableInPolyTime.const _
      gates_poly := Turing.MultiTapeTM.ComputableInPolyTime.const _
      wellFormed := fun _ g hg => by
        rw [List.mem_singleton.mp hg]
        exact QGateCode.wellFormed_hadamard (by omega) }
  refine ⟨⟨fun _ => 1, fun _ => 1, Turing.MultiTapeTM.ComputableInPolyTime.const _,
    Turing.MultiTapeTM.ComputableInPolyTime.const _, fun _ => Q, fun _ _ => rfl⟩, ?_⟩
  rw [CanonicalBitCommitment.isStatHidingEps_iff_traceDistance]
  exact Filter.Eventually.of_forall fun n => by
    simp [CanonicalBitCommitment.commitState, CanonicalBitCommitment.commitPure, traceDistance_self]

end Papers.arxiv_2404_13699
