module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mason L. Rhodes, Sam Slezak, Anirban
   Chowdhury, Yiğit Subaşı, "Quantum Approximate Counting with Additive Error: Hardness and
   Optimality", arXiv:2411.02602, https://arxiv.org/abs/2411.02602. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.AcceptOperator
public import CslibFrontier.Computability.Circuit.Quantum.PhaseCode
public import CslibFrontier.Computability.Complexity.Classes.BQP
public import CslibFrontier.Computability.Complexity.Classes.QMA
public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.SharpP
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
public import CslibFrontier.Computability.Probabilistic.Oracle
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Quantum Approximate Counting with Additive Error

This module formalizes the seven core definitions of Rhodes, Slezak, Chowdhury, and Subaşı
(`arXiv:2411.02602`, Section 2 and Section 4.1) on top of canonical `CslibFrontier` and `Mathlib`
quantum-circuit, linear-algebra, and complexity carriers:

* `Papers.arxiv_2411_02602.countEigenvaluesGe`: the spectral eigenvalue-counting map
  `N_{≥ a}(H)` for Hermitian operators on finite-dimensional complex inner product spaces.
* `Papers.arxiv_2411_02602.PromiseQMAOp`: Definition 1 (`QMA`) formulated via operator norms
  `‖𝒱_x‖` of acceptance operators with inverse-polynomial promise gaps.
* `Papers.arxiv_2411_02602.SharpBQP` and `Papers.arxiv_2411_02602.UniformTHSVerifierFamily`:
  Definition 2 (`#BQP`) and circuit parameters `(w_r, a_r, t_r, h_r)` over both
  `{NOT, CNOT, Toffoli, H}` (`GateCode`) and `{NOT, CNOT, Toffoli, H, S}` (`PhaseGateCode`).
* `Papers.arxiv_2411_02602.PromiseBQP`: Definition 3 (`BQP` for promise problems with
  inverse-polynomial promise gaps).
* `Papers.arxiv_2411_02602.InputGeneratedCircuitFamily` and
  `Papers.arxiv_2411_02602.PromiseDQC1`: Definition 4 (`DQC₁` via `DQC_log` acceptance
  operators `𝒟_x` on input-generated circuits with `O(log |x|)` ancillas).
* `Papers.arxiv_2411_02602.IsAdditiveApprox`: Definition 5 (additive-error approximations to
  counting relations).
* `Papers.arxiv_2411_02602.SharpBQPInputGap`: Definition 6 (`#BQP_{(c^r, s^r)}` with
  input-dependent thresholds).
* `Papers.arxiv_2411_02602.avgAcceptProb`: Definition 7 (Average Accept Probability of Verifier
  Circuits).
* `Papers.arxiv_2411_02602.PromiseBPPWithOracle`: `BPP^A` for relational / approximation
  oracles via `Cslib.Probability.IsOraclePPTOn`.

## Main definitions

* `Papers.arxiv_2411_02602.HasInversePolyGap`, `Papers.arxiv_2411_02602.HasInputInversePolyGap`
* `Papers.arxiv_2411_02602.countEigenvaluesGe`
* `Papers.arxiv_2411_02602.PromiseQMAOp`, `Papers.arxiv_2411_02602.PromiseBQP`
* `Papers.arxiv_2411_02602.SharpBQP`, `Papers.arxiv_2411_02602.SharpBQPInputGap`
* `Papers.arxiv_2411_02602.UniformTHSVerifierFamily`, `Papers.arxiv_2411_02602.SharpBQPTHS`
* `Papers.arxiv_2411_02602.InputGeneratedCircuitFamily`, `Papers.arxiv_2411_02602.PromiseDQC1`
* `Papers.arxiv_2411_02602.IsAdditiveApprox`, `Papers.arxiv_2411_02602.avgAcceptProb`
* `Papers.arxiv_2411_02602.PromiseBPPWithOracle`, `Papers.arxiv_2411_02602.PromisePWithOracle`

## Main results

* `Papers.arxiv_2411_02602.HasInversePolyGap.lt`: `s n < c n` for every input length `n`.
* `Papers.arxiv_2411_02602.InputGeneratedCircuitFamily.isPositive_acceptOp`,
  `Papers.arxiv_2411_02602.UniformTHSVerifierFamily.isPositive_acceptOp`: positivity of
  acceptance operators for `DQC₁` and `{Toffoli, H, S}` verifier circuits.

## References

* Mason L. Rhodes, Sam Slezak, Anirban Chowdhury, Yiğit Subaşı,
  *Quantum Approximate Counting with Additive Error: Hardness and Optimality*, `arXiv:2411.02602`.
-/

public section

namespace Papers.arxiv_2411_02602

open Cslib Cslib.Quantum Cslib.Complexity Cslib.Probability
open Turing.MultiTapeTM
open Finset Module

/-! ### Promise gaps -/

/-- Completeness and soundness functions `c, s : ℕ → ℚ` taking values in `[0, 1]`, computable in
polynomial time from unary input length, with inverse-polynomial gap
`c n - s n ≥ 1 / (q n + 1)`. -/
structure HasInversePolyGap (c s : ℕ → ℚ) : Prop where
  /-- `c` is computable in polynomial time from unary `n`. -/
  computable_c : ComputableInPolyTime c encUnary encRat
  /-- `s` is computable in polynomial time from unary `n`. -/
  computable_s : ComputableInPolyTime s encUnary encRat
  /-- Soundness is nonnegative. -/
  nonneg_s : ∀ n, 0 ≤ s n
  /-- Completeness is at most `1`. -/
  le_one_c : ∀ n, c n ≤ 1
  /-- Inverse-polynomial promise gap `c(n) - s(n) ≥ 1 / (q(n) + 1)`. -/
  exists_gap : ∃ q : Polynomial ℕ, ∀ n : ℕ,
    (1 : ℝ) / (((q.eval n : ℕ) : ℝ) + 1) ≤ (c n : ℝ) - (s n : ℝ)

theorem HasInversePolyGap.lt {c s : ℕ → ℚ} (h : HasInversePolyGap c s) (n : ℕ) :
    (s n : ℝ) < (c n : ℝ) := by
  obtain ⟨q, hq⟩ := h.exists_gap
  have hpos : (0 : ℝ) < 1 / (((q.eval n : ℕ) : ℝ) + 1) := by positivity
  linarith [hq n]

theorem HasInversePolyGap.le {c s : ℕ → ℚ} (h : HasInversePolyGap c s) (n : ℕ) :
    (s n : ℝ) ≤ (c n : ℝ) :=
  (h.lt n).le

theorem HasInversePolyGap.nonneg_c {c s : ℕ → ℚ} (h : HasInversePolyGap c s) (n : ℕ) :
    (0 : ℝ) ≤ (c n : ℝ) := by
  have hs : (0 : ℝ) ≤ s n := by exact_mod_cast h.nonneg_s n
  linarith [h.lt n]

theorem HasInversePolyGap.le_one_s {c s : ℕ → ℚ} (h : HasInversePolyGap c s) (n : ℕ) :
    (s n : ℝ) ≤ 1 := by
  have hc : (c n : ℝ) ≤ 1 := by exact_mod_cast h.le_one_c n
  linarith [h.lt n]

/-- Input-dependent completeness and soundness functions `c, s : List Bool → ℚ` taking values in
`[0, 1]`, computable in polynomial time from `x`, with `c(x) - s(x) > 1 / (q(|x|) + 1)`
(`main.tex`, Definition 6, `def:sharp-BQP-new`). -/
structure HasInputInversePolyGap (c s : List Bool → ℚ) : Prop where
  /-- `c` is computable in polynomial time from `x`. -/
  computable_c : ComputableInPolyTime c encBits encRat
  /-- `s` is computable in polynomial time from `x`. -/
  computable_s : ComputableInPolyTime s encBits encRat
  /-- Soundness is nonnegative. -/
  nonneg_s : ∀ x, 0 ≤ s x
  /-- Completeness is at most `1`. -/
  le_one_c : ∀ x, c x ≤ 1
  /-- Inverse-polynomial promise gap `c(x) - s(x) > 1 / (q(|x|) + 1)`. -/
  exists_gap : ∃ q : Polynomial ℕ, ∀ x : List Bool,
    (1 : ℝ) / (((q.eval x.length : ℕ) : ℝ) + 1) < (c x : ℝ) - (s x : ℝ)

theorem HasInputInversePolyGap.lt {c s : List Bool → ℚ} (h : HasInputInversePolyGap c s)
    (x : List Bool) : (s x : ℝ) < (c x : ℝ) := by
  obtain ⟨q, hq⟩ := h.exists_gap
  have hpos : (0 : ℝ) < 1 / (((q.eval x.length : ℕ) : ℝ) + 1) := by positivity
  linarith [hq x]

theorem HasInputInversePolyGap.le {c s : List Bool → ℚ} (h : HasInputInversePolyGap c s)
    (x : List Bool) : (s x : ℝ) ≤ (c x : ℝ) :=
  (h.lt x).le

/-- Constant thresholds `(2/3, 1/3)` satisfy `HasInversePolyGap`. -/
theorem hasInversePolyGap_two_thirds_one_third :
    HasInversePolyGap (fun _ => (2 / 3 : ℚ)) (fun _ => (1 / 3 : ℚ)) where
  computable_c := ComputableInPolyTime.const _
  computable_s := ComputableInPolyTime.const _
  nonneg_s _ := by norm_num
  le_one_c _ := by norm_num
  exists_gap := ⟨Polynomial.C 3, fun _ => by norm_num⟩

/-! ### Spectral eigenvalue counting `N_{≥ a}(H)` -/

/-- The number of eigenvalues (counted with multiplicity) of a Hermitian linear operator `H` on a
finite-dimensional complex inner product space that are at least `a`
(`main.tex`, Section 2.3, Eq. (3)). -/
noncomputable def countEigenvaluesGe {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (H : E →ₗ[ℂ] E) (hH : H.IsSymmetric) (a : ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin (Module.finrank ℂ E) =>
    a ≤ hH.eigenvalues rfl i).card

theorem countEigenvaluesGe_eq_card {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (H : E →ₗ[ℂ] E) (hH : H.IsSymmetric) (a : ℝ) :
    countEigenvaluesGe H hH a =
      (Finset.univ.filter fun i : Fin (Module.finrank ℂ E) =>
        a ≤ hH.eigenvalues rfl i).card := by
  rfl

/-! ### Definition 1: `QMA` via acceptance operators -/

/-- Definition 1 (`def:QMA`, `main.tex:102-109`): `QMA(c, s)` for promise problems defined via
the operator norm `‖𝒱_x‖` of the verifier acceptance operator `V.acceptOp x`. -/
def PromiseQMAOp {α : Type} (c s : ℕ → ℚ) (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  {Q | HasInversePolyGap c s ∧ ∃ V : UniformVerifierFamily, ∀ a,
    (a ∈ Q.yes → (c (enc a).length : ℝ) ≤ ‖(V.acceptOp (enc a)).toContinuousLinearMap‖) ∧
    (a ∈ Q.no → ‖(V.acceptOp (enc a)).toContinuousLinearMap‖ ≤ (s (enc a).length : ℝ))}

theorem mem_PromiseQMAOp {α : Type} {c s : ℕ → ℚ} {enc : α ↪ List Bool}
    {Q : PromiseProblem α} :
    Q ∈ PromiseQMAOp c s enc ↔ HasInversePolyGap c s ∧ ∃ V : UniformVerifierFamily, ∀ a,
      (a ∈ Q.yes → (c (enc a).length : ℝ) ≤ ‖(V.acceptOp (enc a)).toContinuousLinearMap‖) ∧
      (a ∈ Q.no → ‖(V.acceptOp (enc a)).toContinuousLinearMap‖ ≤ (s (enc a).length : ℝ)) := by
  rfl

/-- Existential inverse-polynomial-gap `QMA` via acceptance operator norms. -/
def PromiseQMAOpAny {α : Type} (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  {Q | ∃ c s : ℕ → ℚ, Q ∈ PromiseQMAOp c s enc}

theorem mem_PromiseQMAOpAny {α : Type} {enc : α ↪ List Bool} {Q : PromiseProblem α} :
    Q ∈ PromiseQMAOpAny enc ↔ ∃ c s : ℕ → ℚ, Q ∈ PromiseQMAOp c s enc := by
  rfl

/-! ### Definition 2: `#BQP`, circuit parameters, and `{Toffoli, H, S}` verifiers -/

/-- The `#BQP` interval `[N_{≥ c(|x|)}(𝒱_x) .. N_{≥ s(|x|)}(𝒱_x)]` for a verifier family `V` and
length-dependent thresholds `c, s`. -/
noncomputable def sharpBQPInterval (V : UniformVerifierFamily) (c s : ℕ → ℚ) (x : List Bool) :
    Set ℕ :=
  Set.Icc
    (countEigenvaluesGe (V.acceptOp x) (V.isPositive_acceptOp x).isSymmetric (c x.length))
    (countEigenvaluesGe (V.acceptOp x) (V.isPositive_acceptOp x).isSymmetric (s x.length))

theorem mem_sharpBQPInterval {V : UniformVerifierFamily} {c s : ℕ → ℚ} {x : List Bool} {y : ℕ} :
    y ∈ sharpBQPInterval V c s x ↔
      countEigenvaluesGe (V.acceptOp x) (V.isPositive_acceptOp x).isSymmetric (c x.length) ≤ y ∧
      y ≤ countEigenvaluesGe (V.acceptOp x) (V.isPositive_acceptOp x).isSymmetric (s x.length) := by
  rfl

/-- Definition 2 (`def:sharp-BQP`, `main.tex:132-138`): a counting relation `r : List Bool → Set ℕ`
lies in `#BQP` when it is realized by the eigenvalue-count intervals of a polynomial-time uniform
verifier family with inverse-polynomial gap `(c, s)`. -/
def SharpBQP : Set (List Bool → Set ℕ) :=
  {r | ∃ (V : UniformVerifierFamily) (c s : ℕ → ℚ),
    HasInversePolyGap c s ∧ ∀ x, r x = sharpBQPInterval V c s x}

theorem mem_SharpBQP {r : List Bool → Set ℕ} :
    r ∈ SharpBQP ↔ ∃ (V : UniformVerifierFamily) (c s : ℕ → ℚ),
      HasInversePolyGap c s ∧ ∀ x, r x = sharpBQPInterval V c s x := by
  rfl

/-- Witness register size `w_r(n)` of a verifier family (`main.tex:142`). -/
@[expose] def witnessCount (V : UniformVerifierFamily) (n : ℕ) : ℕ := V.witnessLength n

/-- Ancilla register size `a_r(n)` of a verifier family (`main.tex:143`). -/
@[expose] def ancillaCount (V : UniformVerifierFamily) (n : ℕ) : ℕ :=
  V.width n - (n + V.witnessLength n)

/-- Total gate count `t_r(n)` of a verifier family (`main.tex:144`). -/
@[expose] def gateCount (V : UniformVerifierFamily) (n : ℕ) : ℕ := (V.gates n).length

/-- Hadamard gate count `h_r(n)` of a verifier family (`main.tex:145`). -/
@[expose] def hadamardGateCount (V : UniformVerifierFamily) (n : ℕ) : ℕ := hadamardCount (V.gates n)

/-- Predicate identifying the `{NOT, CNOT, Toffoli, H, S}` gate set (`main.tex:140`, Theorem 3)
as a subset of `Cslib.Quantum.PhaseGateCode`: either a standard `GateCode` (`NOT`, `CNOT`,
`Toffoli`, `H`) or a single-qubit `S = diag(1, i)` gate `(true, false, t, [])`. -/
@[expose] def IsTHSGateCode : PhaseGateCode → Prop
  | (false, _) => True
  | (true, inv, _, cs) => inv = false ∧ cs = []

instance : DecidablePred IsTHSGateCode
  | (false, _) => isTrue trivial
  | (true, inv, _, cs) => inferInstanceAs (Decidable (inv = false ∧ cs = []))

/-- Count of Hadamard gates in a `PhaseGateCode` list. -/
@[expose] def phaseHadamardCount : List PhaseGateCode → ℕ
  | [] => 0
  | (false, true, _, _) :: gs => phaseHadamardCount gs + 1
  | _ :: gs => phaseHadamardCount gs

@[simp] theorem phaseHadamardCount_nil : phaseHadamardCount [] = 0 := rfl

theorem phaseHadamardCount_cons (g : PhaseGateCode) (gs : List PhaseGateCode) :
    phaseHadamardCount (g :: gs) =
      phaseHadamardCount gs + (if g.1 = false ∧ g.2.1 = true then 1 else 0) := by
  rcases g with ⟨isP, isH, t, cs⟩
  cases isP <;> cases isH <;> rfl

/-- A polynomial-time uniform verifier family over the `{NOT, CNOT, Toffoli, H, S}` gate set
(`main.tex:140`, Theorem 3). -/
structure UniformTHSVerifierFamily where
  /-- Total register width on inputs of length `n`. -/
  width : ℕ → ℕ
  /-- Witness register size `w_r(n)`. -/
  witnessLength : ℕ → ℕ
  /-- Gate list in `{NOT, CNOT, Toffoli, H, S}`. -/
  gates : ℕ → List PhaseGateCode
  computableInPolyTime_width : ComputableInPolyTime width encUnary encUnary
  computableInPolyTime_witnessLength : ComputableInPolyTime witnessLength encUnary encUnary
  computableInPolyTime_gates : ComputableInPolyTime gates encUnary (encList encPhaseGateCode)
  add_witnessLength_le : ∀ n, n + witnessLength n ≤ width n
  width_pos : ∀ n, 0 < width n
  wellFormed : ∀ n, ∀ g ∈ gates n, g.WellFormed (width n)
  isTHS : ∀ n, ∀ g ∈ gates n, IsTHSGateCode g

namespace UniformTHSVerifierFamily

/-- Witness qubit embedding for a `{Toffoli, H, S}` verifier family. -/
@[expose] def witnessQubits (V : UniformTHSVerifierFamily) (n : ℕ) :
    Fin (V.witnessLength n) ↪ Fin (V.width n) :=
  blockEmb n (V.add_witnessLength_le n)

theorem glue_witnessQubits_inputState (V : UniformTHSVerifierFamily) (x : List Bool)
    (z : Fin (V.witnessLength x.length) → Bool) :
    glue (V.witnessQubits x.length) z (inputState (V.width x.length) x) =
      inputState (V.width x.length) (x ++ List.ofFn z) :=
  glue_blockEmb_inputState _ _ rfl z

/-- Acceptance map of a `{Toffoli, H, S}` verifier family on input `x`. -/
noncomputable def acceptMap (V : UniformTHSVerifierFamily) (x : List Bool) :
    Qubits (V.witnessLength x.length) →ₗ[ℂ] EuclideanSpace ℂ (accepting (V.width x.length)) :=
  restrictOutcomes (accepting (V.width x.length)) ∘ₗ
    (Circuit.eval (Circuit.ofPhaseCodes (V.width x.length) (V.gates x.length))).toLinearMap ∘ₗ
    (embedState (V.witnessQubits x.length) (inputState (V.width x.length) x)).toLinearMap

/-- On a basis witness `|z⟩`, `acceptMap` restricts the final state of the phase circuit run on
`x ++ z`. -/
theorem acceptMap_ket (V : UniformTHSVerifierFamily) (x : List Bool)
    (z : Fin (V.witnessLength x.length) → Bool) :
    V.acceptMap x (ket z) = restrictOutcomes (accepting (V.width x.length))
      (Circuit.run (Circuit.ofPhaseCodes (V.width x.length) (V.gates x.length))
        (inputState (V.width x.length) (x ++ List.ofFn z))) := by
  change restrictOutcomes _ (Circuit.eval _ (embedState _ _ (ket z))) = _
  rw [embedState_ket, witnessQubits, glue_blockEmb_inputState _ _ rfl]
  rfl

/-- Acceptance operator `𝒱_x = B_x† B_x` of a `{Toffoli, H, S}` verifier family on input `x`. -/
noncomputable def acceptOp (V : UniformTHSVerifierFamily) (x : List Bool) :
    Qubits (V.witnessLength x.length) →ₗ[ℂ] Qubits (V.witnessLength x.length) :=
  (V.acceptMap x).adjoint ∘ₗ V.acceptMap x

theorem isPositive_acceptOp (V : UniformTHSVerifierFamily) (x : List Bool) :
    (V.acceptOp x).IsPositive :=
  LinearMap.isPositive_adjoint_comp_self _

/-- The quadratic form of `V.acceptOp x` is `‖V.acceptMap x ψ‖ ^ 2`. -/
theorem re_inner_acceptOp (V : UniformTHSVerifierFamily) (x : List Bool)
    (ψ : Qubits (V.witnessLength x.length)) :
    RCLike.re (inner ℂ ψ (V.acceptOp x ψ)) = ‖V.acceptMap x ψ‖ ^ 2 := by
  rw [acceptOp, LinearMap.re_inner_adjoint_comp_self_apply]

/-- Matrix entries of `V.acceptOp x` in the computational witness basis. -/
theorem inner_ket_acceptOp_ket (V : UniformTHSVerifierFamily) (x : List Bool)
    (u v : Fin (V.witnessLength x.length) → Bool) :
    inner ℂ (ket u) (V.acceptOp x (ket v)) =
      ∑ y ∈ accepting (V.width x.length),
        star ((Circuit.run (Circuit.ofPhaseCodes (V.width x.length) (V.gates x.length))
          (inputState (V.width x.length) (x ++ List.ofFn u))).ofLp y) *
        (Circuit.run (Circuit.ofPhaseCodes (V.width x.length) (V.gates x.length))
          (inputState (V.width x.length) (x ++ List.ofFn v))).ofLp y := by
  rw [acceptOp, LinearMap.comp_apply, LinearMap.adjoint_inner_right, acceptMap_ket, acceptMap_ket,
    inner_restrictOutcomes]

/-- Ancilla count `a_r(n)` of a `{Toffoli, H, S}` verifier family. -/
@[expose] def ancillaCount (V : UniformTHSVerifierFamily) (n : ℕ) : ℕ :=
  V.width n - (n + V.witnessLength n)

/-- Total gate count `t_r(n)` of a `{Toffoli, H, S}` verifier family. -/
@[expose] def gateCount (V : UniformTHSVerifierFamily) (n : ℕ) : ℕ := (V.gates n).length

theorem gateCount_eq_length (V : UniformTHSVerifierFamily) (n : ℕ) :
    V.gateCount n = (V.gates n).length := rfl

/-- Hadamard gate count `h_r(n)` of a `{Toffoli, H, S}` verifier family. -/
@[expose] def hadamardCount (V : UniformTHSVerifierFamily) (n : ℕ) : ℕ :=
  phaseHadamardCount (V.gates n)

/-- `#BQP` output interval `[N_{≥ c(|x|)}(𝒱_x) .. N_{≥ s(|x|)}(𝒱_x)]` for a `{Toffoli, H, S}`
verifier family. -/
noncomputable def sharpBQPInterval (V : UniformTHSVerifierFamily) (c s : ℕ → ℚ) (x : List Bool) :
    Set ℕ :=
  Set.Icc
    (countEigenvaluesGe (V.acceptOp x) (V.isPositive_acceptOp x).isSymmetric (c x.length))
    (countEigenvaluesGe (V.acceptOp x) (V.isPositive_acceptOp x).isSymmetric (s x.length))

theorem mem_sharpBQPInterval (V : UniformTHSVerifierFamily) {c s : ℕ → ℚ} {x : List Bool} {y : ℕ} :
    y ∈ V.sharpBQPInterval c s x ↔
      countEigenvaluesGe (V.acceptOp x) (V.isPositive_acceptOp x).isSymmetric (c x.length) ≤ y ∧
      y ≤ countEigenvaluesGe (V.acceptOp x) (V.isPositive_acceptOp x).isSymmetric (s x.length) := by
  rfl

end UniformTHSVerifierFamily

/-- `#BQP` relations realized by `{NOT, CNOT, Toffoli, H, S}` verifier circuits. -/
def SharpBQPTHS : Set (List Bool → Set ℕ) :=
  {r | ∃ (V : UniformTHSVerifierFamily) (c s : ℕ → ℚ),
    HasInversePolyGap c s ∧ ∀ x, r x = V.sharpBQPInterval c s x}

theorem mem_SharpBQPTHS {r : List Bool → Set ℕ} :
    r ∈ SharpBQPTHS ↔ ∃ (V : UniformTHSVerifierFamily) (c s : ℕ → ℚ),
      HasInversePolyGap c s ∧ ∀ x, r x = V.sharpBQPInterval c s x := by
  rfl

/-! ### Definition 3: Promise `BQP` -/

/-- Promise `BQP(c, s)` with fixed thresholds `c, s : ℕ → ℚ`. -/
def PromiseBQPWithGap {α : Type} (c s : ℕ → ℚ) (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  {Q | ∃ F : UniformCircuitFamily, ∀ a,
    (a ∈ Q.yes → (c (enc a).length : ℝ) ≤ F.acceptProb (enc a)) ∧
    (a ∈ Q.no → F.acceptProb (enc a) ≤ (s (enc a).length : ℝ))}

theorem mem_PromiseBQPWithGap {α : Type} {c s : ℕ → ℚ} {enc : α ↪ List Bool}
    {Q : PromiseProblem α} :
    Q ∈ PromiseBQPWithGap c s enc ↔ ∃ F : UniformCircuitFamily, ∀ a,
      (a ∈ Q.yes → (c (enc a).length : ℝ) ≤ F.acceptProb (enc a)) ∧
      (a ∈ Q.no → F.acceptProb (enc a) ≤ (s (enc a).length : ℝ)) := by
  rfl

/-- Definition 3 (`main.tex:152-158`): `BQP` for promise problems with inverse-polynomial gap
`c(n) - s(n) = Ω(poly(n)⁻¹)`. -/
def PromiseBQP {α : Type} (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  {Q | ∃ c s : ℕ → ℚ, HasInversePolyGap c s ∧ Q ∈ PromiseBQPWithGap c s enc}

theorem mem_PromiseBQP {α : Type} {enc : α ↪ List Bool} {Q : PromiseProblem α} :
    Q ∈ PromiseBQP enc ↔ ∃ c s : ℕ → ℚ, HasInversePolyGap c s ∧ Q ∈ PromiseBQPWithGap c s enc := by
  rfl

/-! ### Definition 4: `DQC₁` via input-generated log-ancilla circuits -/

/-- An input-generated quantum circuit family `D^{(x)}` acting on `ancillaLength x` pure `|0⟩`
ancilla qubits (wires `0, ..., a - 1`) and `witnessLength x` maximally mixed witness qubits
(wires `a, ..., a + w - 1`), with `D^{(x)}` generated in polynomial time from `x`
(`main.tex`, Section 2.4, Eq. (4) and Definition 4). -/
structure InputGeneratedCircuitFamily where
  /-- Total number of qubits on input `x`. -/
  width : List Bool → ℕ
  /-- Number of witness (maximally mixed) qubits `w(x)`. -/
  witnessLength : List Bool → ℕ
  /-- Gate list of `D^{(x)}`. -/
  gates : List Bool → List GateCode
  computableInPolyTime_width : ComputableInPolyTime width encBits encUnary
  computableInPolyTime_witnessLength : ComputableInPolyTime witnessLength encBits encUnary
  computableInPolyTime_gates : ComputableInPolyTime gates encBits (encList encGateCode)
  witnessLength_le_width : ∀ x, witnessLength x ≤ width x
  width_pos : ∀ x, 0 < width x
  wellFormed : ∀ x, ∀ g ∈ gates x, g.WellFormed (width x)

namespace InputGeneratedCircuitFamily

/-- Number of pure `|0⟩` ancilla qubits `a(x) = width(x) - witnessLength(x)`. -/
@[expose] def ancillaLength (D : InputGeneratedCircuitFamily) (x : List Bool) : ℕ :=
  D.width x - D.witnessLength x

/-- Logarithmic ancilla bound `a(x) = O(log |x|)` (`main.tex:166`). -/
def IsLogAncilla (D : InputGeneratedCircuitFamily) : Prop :=
  ∃ C : ℕ, ∀ x, D.ancillaLength x ≤ C * (Nat.log 2 (x.length + 1) + 1)

theorem isLogAncilla_iff (D : InputGeneratedCircuitFamily) :
    D.IsLogAncilla ↔ ∃ C : ℕ, ∀ x, D.ancillaLength x ≤ C * (Nat.log 2 (x.length + 1) + 1) := by
  rfl

/-- Witness qubit embedding (placed after the `a(x)` pure ancilla qubits). -/
@[expose] def witnessQubits (D : InputGeneratedCircuitFamily) (x : List Bool) :
    Fin (D.witnessLength x) ↪ Fin (D.width x) :=
  blockEmb (D.ancillaLength x) (by unfold ancillaLength; have := D.witnessLength_le_width x; omega)

theorem ancillaLength_eq_sub (D : InputGeneratedCircuitFamily) (x : List Bool) :
    D.ancillaLength x = D.width x - D.witnessLength x := rfl

theorem ancillaLength_add_witnessLength (D : InputGeneratedCircuitFamily) (x : List Bool) :
    D.ancillaLength x + D.witnessLength x = D.width x := by
  unfold ancillaLength; have := D.witnessLength_le_width x; omega

theorem ancillaLength_le_width (D : InputGeneratedCircuitFamily) (x : List Bool) :
    D.ancillaLength x ≤ D.width x := Nat.sub_le _ _

theorem glue_witnessQubits_apply (D : InputGeneratedCircuitFamily) (x : List Bool)
    (z : Fin (D.witnessLength x) → Bool) (a : Fin (D.width x) → Bool)
    (i : Fin (D.width x)) :
    glue (D.witnessQubits x) z a i =
      if h : D.ancillaLength x ≤ i.1 ∧ i.1 < D.ancillaLength x + D.witnessLength x then
        z ⟨i.1 - D.ancillaLength x, by omega⟩
      else a i := by
  rw [witnessQubits, glue_blockEmb_apply]

/-- Acceptance map `Π_out D^{(x)} (|0^a⟩ ⊗ I_W)` (`main.tex`, Eq. (4)). -/
noncomputable def acceptMap (D : InputGeneratedCircuitFamily) (x : List Bool) :
    Qubits (D.witnessLength x) →ₗ[ℂ] EuclideanSpace ℂ (accepting (D.width x)) :=
  restrictOutcomes (accepting (D.width x)) ∘ₗ
    (Circuit.eval (Circuit.ofCodes (D.width x) (D.gates x))).toLinearMap ∘ₗ
    (embedState (D.witnessQubits x) (fun _ => false)).toLinearMap

theorem acceptMap_ket (D : InputGeneratedCircuitFamily) (x : List Bool)
    (z : Fin (D.witnessLength x) → Bool) :
    D.acceptMap x (ket z) = restrictOutcomes (accepting (D.width x))
      (Circuit.run (Circuit.ofCodes (D.width x) (D.gates x))
        (glue (D.witnessQubits x) z (fun _ => false))) := by
  change restrictOutcomes _ (Circuit.eval _ (embedState _ _ (ket z))) = _
  rw [embedState_ket]
  rfl

/-- Acceptance operator `𝒟_x = (⟨0^a| ⊗ I_W) D^{(x)†} Π_out D^{(x)} (|0^a⟩ ⊗ I_W)`
(`main.tex`, Eq. (4), L162). -/
noncomputable def acceptOp (D : InputGeneratedCircuitFamily) (x : List Bool) :
    Qubits (D.witnessLength x) →ₗ[ℂ] Qubits (D.witnessLength x) :=
  (D.acceptMap x).adjoint ∘ₗ D.acceptMap x

theorem isPositive_acceptOp (D : InputGeneratedCircuitFamily) (x : List Bool) :
    (D.acceptOp x).IsPositive :=
  LinearMap.isPositive_adjoint_comp_self _

theorem re_inner_acceptOp (D : InputGeneratedCircuitFamily) (x : List Bool)
    (ψ : Qubits (D.witnessLength x)) :
    RCLike.re (inner ℂ ψ (D.acceptOp x ψ)) = ‖D.acceptMap x ψ‖ ^ 2 := by
  rw [acceptOp, LinearMap.re_inner_adjoint_comp_self_apply]

/-- Normalized trace `Tr[𝒟_x] / 2^{w(x)}` (`main.tex:168-170`). -/
noncomputable def normTrace (D : InputGeneratedCircuitFamily) (x : List Bool) : ℝ :=
  RCLike.re (LinearMap.trace ℂ _ (D.acceptOp x)) / (2 : ℝ) ^ (D.witnessLength x)

theorem normTrace_eq (D : InputGeneratedCircuitFamily) (x : List Bool) :
    D.normTrace x =
      RCLike.re (LinearMap.trace ℂ _ (D.acceptOp x)) / (2 : ℝ) ^ (D.witnessLength x) := by
  rfl

/-- Input-generated `#BQP` interval `[N_{≥ c(|x|)}(𝒟_x) .. N_{≥ s(|x|)}(𝒟_x)]`
(`main.tex:407, 443`). -/
noncomputable def sharpBQPInterval (D : InputGeneratedCircuitFamily) (c s : ℕ → ℚ) (x : List Bool) :
    Set ℕ :=
  Set.Icc
    (countEigenvaluesGe (D.acceptOp x) (D.isPositive_acceptOp x).isSymmetric (c x.length))
    (countEigenvaluesGe (D.acceptOp x) (D.isPositive_acceptOp x).isSymmetric (s x.length))

theorem mem_sharpBQPInterval (D : InputGeneratedCircuitFamily) {c s : ℕ → ℚ} {x : List Bool}
    {y : ℕ} :
    y ∈ D.sharpBQPInterval c s x ↔
      countEigenvaluesGe (D.acceptOp x) (D.isPositive_acceptOp x).isSymmetric (c x.length) ≤ y ∧
      y ≤ countEigenvaluesGe (D.acceptOp x) (D.isPositive_acceptOp x).isSymmetric (s x.length) := by
  rfl

end InputGeneratedCircuitFamily

/-- Definition 4 (`def:dqc1`, `main.tex:165-172`): the single-circuit promise class `DQC₁`
characterized via `DQC_log` input-generated circuits with `a(x) = O(log |x|)` pure ancillas and
inverse-polynomial gap `(c, s)`. -/
def PromiseDQC1 {α : Type} (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  {Q | ∃ (c s : ℕ → ℚ) (D : InputGeneratedCircuitFamily),
    HasInversePolyGap c s ∧ D.IsLogAncilla ∧ ∀ a,
      (a ∈ Q.yes → (c (enc a).length : ℝ) ≤ D.normTrace (enc a)) ∧
      (a ∈ Q.no → D.normTrace (enc a) ≤ (s (enc a).length : ℝ))}

theorem mem_PromiseDQC1 {α : Type} {enc : α ↪ List Bool} {Q : PromiseProblem α} :
    Q ∈ PromiseDQC1 enc ↔ ∃ (c s : ℕ → ℚ) (D : InputGeneratedCircuitFamily),
      HasInversePolyGap c s ∧ D.IsLogAncilla ∧ ∀ a,
        (a ∈ Q.yes → (c (enc a).length : ℝ) ≤ D.normTrace (enc a)) ∧
        (a ∈ Q.no → D.normTrace (enc a) ≤ (s (enc a).length : ℝ)) := by
  rfl

/-! ### Definition 5: Additive-error approximations -/

/-- Definition 5 (`def:additive-error-approximations`, `main.tex:186-192`): `est` is an
additive-error approximation to relation `r` on input `x` with normalization `u` and precision `ε`
when there exists `y ∈ r x` with `|est - y| ≤ ε · u(|x|)`. -/
def IsAdditiveApprox (r : List Bool → Set ℕ) (u : ℕ → ℝ) (ε : ℝ) (x : List Bool) (est : ℝ) : Prop :=
  ∃ y ∈ r x, |est - (y : ℝ)| ≤ ε * u x.length

theorem isAdditiveApprox_iff {r : List Bool → Set ℕ} {u : ℕ → ℝ} {ε : ℝ} {x : List Bool}
    {est : ℝ} :
    IsAdditiveApprox r u ε x est ↔ ∃ y ∈ r x, |est - (y : ℝ)| ≤ ε * u x.length := by
  rfl

/-! ### Definition 6: `#BQP_{(c^r, s^r)}` -/

/-- Output interval `[N_{≥ c(x)}(𝒱_x) .. N_{≥ s(x)}(𝒱_x)]` for input-dependent thresholds. -/
noncomputable def sharpBQPInputInterval (V : UniformVerifierFamily) (c s : List Bool → ℚ)
    (x : List Bool) : Set ℕ :=
  Set.Icc
    (countEigenvaluesGe (V.acceptOp x) (V.isPositive_acceptOp x).isSymmetric (c x))
    (countEigenvaluesGe (V.acceptOp x) (V.isPositive_acceptOp x).isSymmetric (s x))

theorem mem_sharpBQPInputInterval {V : UniformVerifierFamily} {c s : List Bool → ℚ}
    {x : List Bool} {y : ℕ} :
    y ∈ sharpBQPInputInterval V c s x ↔
      countEigenvaluesGe (V.acceptOp x) (V.isPositive_acceptOp x).isSymmetric (c x) ≤ y ∧
      y ≤ countEigenvaluesGe (V.acceptOp x) (V.isPositive_acceptOp x).isSymmetric (s x) := by
  rfl

/-- Definition 6 (`def:sharp-BQP-new`, `main.tex:244-250`): `#BQP` with efficiently computable
input-dependent completeness and soundness thresholds. -/
def SharpBQPInputGap : Set (List Bool → Set ℕ) :=
  {r | ∃ (V : UniformVerifierFamily) (c s : List Bool → ℚ),
    HasInputInversePolyGap c s ∧ ∀ x, r x = sharpBQPInputInterval V c s x}

theorem mem_SharpBQPInputGap {r : List Bool → Set ℕ} :
    r ∈ SharpBQPInputGap ↔ ∃ (V : UniformVerifierFamily) (c s : List Bool → ℚ),
      HasInputInversePolyGap c s ∧ ∀ x, r x = sharpBQPInputInterval V c s x := by
  rfl

/-! ### Definition 7: Average Accept Probability of Verifier Circuits -/

/-- Normalized trace `Tr[𝒱_x] / 2^{w(|x|)}` of a uniform verifier family. -/
noncomputable def verifierAvgAcceptProb (V : UniformVerifierFamily) (x : List Bool) : ℝ :=
  RCLike.re (LinearMap.trace ℂ _ (V.acceptOp x)) / (2 : ℝ) ^ (V.witnessLength x.length)

theorem verifierAvgAcceptProb_eq (V : UniformVerifierFamily) (x : List Bool) :
    verifierAvgAcceptProb V x =
      RCLike.re (LinearMap.trace ℂ _ (V.acceptOp x)) / (2 : ℝ) ^ (V.witnessLength x.length) := by
  rfl

/-- Definition 7 (`def:avg-accp-verifier-circ`, `main.tex:254-261`): the promise problem of
deciding whether `Tr[𝒱_x] / 2^{w(|x|)} ≥ c(|x|)` or `≤ s(|x|)`. -/
noncomputable def avgAcceptProb (V : UniformVerifierFamily) (c s : ℕ → ℚ)
    (hgap : HasInversePolyGap c s) : PromiseProblem (List Bool) where
  yes := {x | (c x.length : ℝ) ≤ verifierAvgAcceptProb V x}
  no := {x | verifierAvgAcceptProb V x ≤ (s x.length : ℝ)}
  disjoint := Set.disjoint_left.2 fun x hyes hno => by
    change (c x.length : ℝ) ≤ verifierAvgAcceptProb V x at hyes
    change verifierAvgAcceptProb V x ≤ (s x.length : ℝ) at hno
    have hlt := hgap.lt x.length
    linarith

@[simp] theorem mem_avgAcceptProb_yes (V : UniformVerifierFamily) (c s : ℕ → ℚ)
    (hgap : HasInversePolyGap c s) (x : List Bool) :
    x ∈ (avgAcceptProb V c s hgap).yes ↔ (c x.length : ℝ) ≤ verifierAvgAcceptProb V x := by
  rfl

@[simp] theorem mem_avgAcceptProb_no (V : UniformVerifierFamily) (c s : ℕ → ℚ)
    (hgap : HasInversePolyGap c s) (x : List Bool) :
    x ∈ (avgAcceptProb V c s hgap).no ↔ verifierAvgAcceptProb V x ≤ (s x.length : ℝ) := by
  rfl

/-! ### Oracle `BPP^A` and `P^A` for relational / approximation oracles -/

/-- A deterministic word oracle handler `O` is admissible for a query encoding `encQuery` and
validity predicate `Valid` when every encoded query receives a valid reply. -/
def AdmissibleOracle {Query : Type} (encQuery : Query ↪ List Bool)
    (Valid : Query → List Bool → Prop) (O : Unit × List Bool → List Bool) : Prop :=
  ∀ q : Query, Valid q (O ((), encQuery q))

theorem admissibleOracle_iff {Query : Type} {encQuery : Query ↪ List Bool}
    {Valid : Query → List Bool → Prop} {O : Unit × List Bool → List Bool} :
    AdmissibleOracle encQuery Valid O ↔ ∀ q : Query, Valid q (O ((), encQuery q)) := by
  rfl

/-- Evaluating a `WordOracleComp Unit Bool` against a stateless deterministic word oracle `O`. -/
noncomputable def evalWordOracleComp (O : Unit × List Bool → List Bool)
    (prog : WordOracleComp Unit Bool) : PMF Bool :=
  (ProbOracleComp.runWith (fun q => StateT.pure (O q)) prog ()).map Prod.fst

theorem evalWordOracleComp_eq (O : Unit × List Bool → List Bool)
    (prog : WordOracleComp Unit Bool) :
    evalWordOracleComp O prog =
      (ProbOracleComp.runWith (fun q => StateT.pure (O q)) prog ()).map Prod.fst := by
  rfl

/-- Promise `BPP^A` relative to an admissible family of relational/approximation oracles: a single
strict oracle PPT program (`IsOraclePPTOn`) solves `Q` with bounded error `2/3` against every
admissible oracle `O`. -/
def PromiseBPPWithOracle {α Query : Type} (enc : α ↪ List Bool) (encQuery : Query ↪ List Bool)
    (Valid : Query → List Bool → Prop) : Set (PromiseProblem α) :=
  {Q | ∃ M : α → WordOracleComp Unit Bool,
    IsOraclePPTOn enc encBool M ∧
    ∀ O : Unit × List Bool → List Bool, AdmissibleOracle encQuery Valid O →
      (∀ a ∈ Q.yes, (2 / 3 : ℝ) ≤ (evalWordOracleComp O (M a) true).toReal) ∧
      (∀ a ∈ Q.no, (2 / 3 : ℝ) ≤ (evalWordOracleComp O (M a) false).toReal)}

theorem mem_PromiseBPPWithOracle {α Query : Type} {enc : α ↪ List Bool}
    {encQuery : Query ↪ List Bool} {Valid : Query → List Bool → Prop} {Q : PromiseProblem α} :
    Q ∈ PromiseBPPWithOracle enc encQuery Valid ↔
      ∃ M : α → WordOracleComp Unit Bool,
        IsOraclePPTOn enc encBool M ∧
        ∀ O : Unit × List Bool → List Bool, AdmissibleOracle encQuery Valid O →
          (∀ a ∈ Q.yes, (2 / 3 : ℝ) ≤ (evalWordOracleComp O (M a) true).toReal) ∧
          (∀ a ∈ Q.no, (2 / 3 : ℝ) ≤ (evalWordOracleComp O (M a) false).toReal) := by
  rfl

/-- Promise `P^A`: deterministic oracle PPT program solving `Q` with zero error against every
admissible oracle `O`. -/
def PromisePWithOracle {α Query : Type} (enc : α ↪ List Bool) (encQuery : Query ↪ List Bool)
    (Valid : Query → List Bool → Prop) : Set (PromiseProblem α) :=
  {Q | ∃ M : α → WordQueryComp Unit Bool,
    IsOraclePPTOn enc encBool (fun a => OracleComp.interpret ProbOracleComp.query (M a)) ∧
    ∀ O : Unit × List Bool → List Bool, AdmissibleOracle encQuery Valid O →
      (∀ a ∈ Q.yes, OracleComp.interpret (m := Id) O (M a) = true) ∧
      (∀ a ∈ Q.no, OracleComp.interpret (m := Id) O (M a) = false)}

theorem mem_PromisePWithOracle {α Query : Type} {enc : α ↪ List Bool}
    {encQuery : Query ↪ List Bool} {Valid : Query → List Bool → Prop} {Q : PromiseProblem α} :
    Q ∈ PromisePWithOracle enc encQuery Valid ↔
      ∃ M : α → WordQueryComp Unit Bool,
        IsOraclePPTOn enc encBool (fun a => OracleComp.interpret ProbOracleComp.query (M a)) ∧
        ∀ O : Unit × List Bool → List Bool, AdmissibleOracle encQuery Valid O →
          (∀ a ∈ Q.yes, OracleComp.interpret (m := Id) O (M a) = true) ∧
          (∀ a ∈ Q.no, OracleComp.interpret (m := Id) O (M a) = false) := by
  rfl

/-- Query encoding `(x, precDen)` for an additive-error approximation oracle, where `precDen` is
supplied in unary so `ε = 1 / (precDen + 1) = Ω(poly(|x|)⁻¹)`. -/
abbrev encApproxQuery : (List Bool × ℕ) ↪ List Bool := encPair encBits encUnary

theorem unframe_encApproxQuery (x : List Bool) (precDen : ℕ) :
    unframe (encApproxQuery (x, precDen)) = x := by
  simp [encApproxQuery]

theorem dropFrame_encApproxQuery (x : List Bool) (precDen : ℕ) :
    dropFrame (encApproxQuery (x, precDen)) = List.replicate precDen true := by
  simp [encApproxQuery, encUnary_apply]

theorem length_encApproxQuery (x : List Bool) (precDen : ℕ) :
    (encApproxQuery (x, precDen)).length = 2 * x.length + 1 + precDen := by
  simp only [encApproxQuery, length_encPair, encBits_apply, encUnary_apply, List.length_replicate]

/-- Validity predicate for an additive-error approximation oracle for a fixed `#BQP` verifier `V`
with thresholds `(c, s)` and normalization `u(n) = 2^{w_r(n)}` (`main.tex`, Theorem 1). The
denominator bound `est.den ≤ 2 * (q.2 + 1)` enforces standard polynomial-precision rational output
encoding so replies have polynomial bit-length in `|q|`. -/
def ValidSharpBQPApprox (V : UniformVerifierFamily) (c s : ℕ → ℚ) :
    (List Bool × ℕ) → List Bool → Prop :=
  fun q reply =>
    ∃ est : ℚ, reply = encRat est ∧ est.den ≤ 2 * (q.2 + 1) ∧
      IsAdditiveApprox (sharpBQPInterval V c s) (fun n => (2 : ℝ) ^ V.witnessLength n)
        (1 / ((q.2 : ℝ) + 1)) q.1 (est : ℝ)

theorem validSharpBQPApprox_iff (V : UniformVerifierFamily) (c s : ℕ → ℚ)
    (q : List Bool × ℕ) (reply : List Bool) :
    ValidSharpBQPApprox V c s q reply ↔
      ∃ est : ℚ, reply = encRat est ∧ est.den ≤ 2 * (q.2 + 1) ∧
        IsAdditiveApprox (sharpBQPInterval V c s) (fun n => (2 : ℝ) ^ V.witnessLength n)
          (1 / ((q.2 : ℝ) + 1)) q.1 (est : ℝ) := by
  rfl

/-- Validity predicate for an additive-error approximation oracle for an input-generated
log-ancilla circuit family `D` with thresholds `(c, s)` and normalization `u(x) = 2^{w(x)}`
(`main.tex`, Theorem 4 proof, L407 & L443). -/
def ValidLogAncillaApprox (D : InputGeneratedCircuitFamily) (c s : ℕ → ℚ) :
    (List Bool × ℕ) → List Bool → Prop :=
  fun q reply =>
    ∃ est : ℚ, reply = encRat est ∧ est.den ≤ 2 * (q.2 + 1) ∧
      ∃ y ∈ D.sharpBQPInterval c s q.1,
        |(est : ℝ) - (y : ℝ)| ≤ (1 / ((q.2 : ℝ) + 1)) * (2 : ℝ) ^ D.witnessLength q.1

theorem validLogAncillaApprox_iff (D : InputGeneratedCircuitFamily) (c s : ℕ → ℚ)
    (q : List Bool × ℕ) (reply : List Bool) :
    ValidLogAncillaApprox D c s q reply ↔
      ∃ est : ℚ, reply = encRat est ∧ est.den ≤ 2 * (q.2 + 1) ∧
        ∃ y ∈ D.sharpBQPInterval c s q.1,
          |(est : ℝ) - (y : ℝ)| ≤ (1 / ((q.2 : ℝ) + 1)) * (2 : ℝ) ^ D.witnessLength q.1 := by
  rfl

/-- Validity predicate for a `DQC₁` normalized-trace oracle: given `(x, precDen)`, returns a
rational estimate with denominator `≤ 2 * (precDen + 1)` within `1 / (precDen + 1)` of
`D.normTrace x`. -/
def ValidDQC1Trace (D : InputGeneratedCircuitFamily) : (List Bool × ℕ) → List Bool → Prop :=
  fun q reply =>
    ∃ est : ℚ, reply = encRat est ∧ est.den ≤ 2 * (q.2 + 1) ∧
      |(est : ℝ) - D.normTrace q.1| ≤ 1 / ((q.2 : ℝ) + 1)

theorem validDQC1Trace_iff (D : InputGeneratedCircuitFamily) (q : List Bool × ℕ)
    (reply : List Bool) :
    ValidDQC1Trace D q reply ↔
      ∃ est : ℚ, reply = encRat est ∧ est.den ≤ 2 * (q.2 + 1) ∧
        |(est : ℝ) - D.normTrace q.1| ≤ 1 / ((q.2 : ℝ) + 1) := by
  rfl

/-- Promise `BPP^{DQC₁}`: promise problems solved by a `BPP` machine with oracle access to
normalized-trace estimation of a log-ancilla `DQC₁` circuit family. -/
def PromiseBPPWithDQC1 {α : Type} (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  {Q | ∃ D : InputGeneratedCircuitFamily, D.IsLogAncilla ∧
    Q ∈ PromiseBPPWithOracle enc encApproxQuery (ValidDQC1Trace D)}

theorem mem_PromiseBPPWithDQC1 {α : Type} {enc : α ↪ List Bool} {Q : PromiseProblem α} :
    Q ∈ PromiseBPPWithDQC1 enc ↔ ∃ D : InputGeneratedCircuitFamily, D.IsLogAncilla ∧
      Q ∈ PromiseBPPWithOracle enc encApproxQuery (ValidDQC1Trace D) := by
  rfl

end Papers.arxiv_2411_02602
