module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miłosz Stypiński, Marcin Niemiec, "Weight
   Equalization Algorithm for Tree Parity Machines", arXiv:2406.00802,
   https://arxiv.org/abs/2406.00802. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Crypto.Primitives.ByteString
public import CslibFrontier.Crypto.Primitives.Hash.SHA2
public import CslibFrontier.Probability.Entropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Int.Interval

import CslibFrontier.Probability.PMF.Map
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for the Tree Parity Machine Weight Equalization Algorithm

This module formalizes the mathematical objects, equations, and three-phase weight equalization
algorithm introduced in Miłosz Stypiński and Marcin Niemiec, *Weight Equalization Algorithm for
Tree Parity Machines* (`arXiv:2406.00802`).

## Main definitions

* `WeightVal`, `InputVal`, `TreeParityMachine`: integer weight range `[-L, L]`, input range
  `[-M, M]`, and `K × N` hidden-layer weight matrix of a non-binary tree parity machine (NBTPM;
  `main.tex:72`).
* `alteredSignum`, `localField`, `neuronOutput`, `tpmOutput`: altered signum activation and
  hidden/output neuron computations (`neuron_output`, `main.tex:74-80`).
* `LearningRule`, `theta`, `rawLearningDelta`, `rawWeightUpdate`, `clipWeight`,
  `mutualLearningStep`, `mutualLearningRun`: Hebbian, Anti-Hebbian, and random-walk mutual
  learning rules (`eq_hebbian_lr`, `eq_antihebbian_lr`, `eq_random_walk_lr`, `main.tex:94-118`).
* `flattenWeights`, `unflattenWeights`, `empiricalPMF`, `weightEntropy`, `secretLength`:
  row-major weight vectorization, empirical distribution on `[-L, L]`, base-2 Shannon entropy
  via `Cslib.Probability.PMF.entropy`, and theoretical secret key length (`eq_key_length`,
  `main.tex:120-124`).
* `IsArgmax`, `IsArgmin`, `minArgmin`, `equalizeStep`, `equalizeListAux`, `equalizeList`,
  `equalizeTPM`: Phase 1 equalization (`algorithm_1`, `main.tex:135-157`).
* `dropoutAux`, `dropoutList`, `dropoutTPM`, `equalizeAndDropout`: Phase 2 entropy-guided
  dropout (`algorithm_2`, `main.tex:162-186`).
* `splitFullBlocks`, `substituteBlocks`, `sha256Substitution`, `encodeWeightsLE`,
  `fullWeightEqualization`: Phase 3 block-wise cryptographic hash substitution (`main.tex:188-195`,
  `main.tex:238`) instantiated with `Cslib.Crypto.SHA2.sha256Bytes`.
-/

public section

namespace Papers.arxiv_2406_00802

open Cslib.Crypto Cslib.Probability

/-! ### Section 2: Tree Parity Machine & NBTPM Architecture -/

/-- The finite integer weight domain `[-L, L] ∩ ℤ` of a tree parity machine (`main.tex:72`). -/
abbrev WeightVal (L : ℕ) : Type := Set.Icc (-(L : ℤ)) (L : ℤ)

/-- The finite integer input domain `[-M, M] ∩ ℤ` of a non-binary tree parity machine
(`main.tex:72`). -/
abbrev InputVal (M : ℕ) : Type := Set.Icc (-(M : ℤ)) (M : ℤ)

/-- Minimum allowed weight `-L ∈ [-L, L]`. -/
def minWeightVal (L : ℕ) : WeightVal L :=
  ⟨-(L : ℤ), by omega, by omega⟩

/-- Maximum allowed weight `L ∈ [-L, L]`. -/
def maxWeightVal (L : ℕ) : WeightVal L :=
  ⟨(L : ℤ), by omega, by omega⟩

/-- Zero weight `0 ∈ [-L, L]`. -/
def zeroWeightVal (L : ℕ) : WeightVal L :=
  ⟨0, by omega, by omega⟩

/-- The weight domain `[-L, L]` is always nonempty. -/
theorem weightVal_nonempty (L : ℕ) : Nonempty (WeightVal L) :=
  ⟨minWeightVal L⟩

/-- Coercion of `minWeightVal L` to `ℤ`. -/
@[simp]
theorem minWeightVal_val (L : ℕ) : (minWeightVal L : ℤ) = -(L : ℤ) := by
  rfl

/-- Coercion of `maxWeightVal L` to `ℤ`. -/
@[simp]
theorem maxWeightVal_val (L : ℕ) : (maxWeightVal L : ℤ) = (L : ℤ) := by
  rfl

/-- Coercion of `zeroWeightVal L` to `ℤ`. -/
@[simp]
theorem zeroWeightVal_val (L : ℕ) : (zeroWeightVal L : ℤ) = 0 := by
  rfl

/-- `minWeightVal L` is the least element of `WeightVal L`. -/
theorem minWeightVal_le (L : ℕ) (w : WeightVal L) : minWeightVal L ≤ w :=
  w.2.1

/-- `maxWeightVal L` is the greatest element of `WeightVal L`. -/
theorem le_maxWeightVal (L : ℕ) (w : WeightVal L) : w ≤ maxWeightVal L :=
  w.2.2

/-- Cardinality of the integer weight domain `[-L, L]` is `2 * L + 1`. -/
theorem card_weightVal (L : ℕ) : Fintype.card (WeightVal L) = 2 * L + 1 := by
  have hle : (-(L : ℤ)) ≤ (L : ℤ) + 1 := by omega
  have h : (Fintype.card (WeightVal L) : ℤ) = (L : ℤ) + 1 - -(L : ℤ) :=
    Int.card_fintype_Icc_of_le (a := -(L : ℤ)) (b := (L : ℤ)) hle
  omega

/-- Cardinality of the integer input domain `[-M, M]` is `2 * M + 1`. -/
theorem card_inputVal (M : ℕ) : Fintype.card (InputVal M) = 2 * M + 1 := by
  have hle : (-(M : ℤ)) ≤ (M : ℤ) + 1 := by omega
  have h : (Fintype.card (InputVal M) : ℤ) = (M : ℤ) + 1 - -(M : ℤ) :=
    Int.card_fintype_Icc_of_le (a := -(M : ℤ)) (b := (M : ℤ)) hle
  omega

/-- A tree parity machine with `K` hidden neurons, `N` inputs per neuron, and integer weights
constrained to `[-L, L]` (`main.tex:72`). -/
@[ext]
structure TreeParityMachine (K L N : ℕ) where
  /-- Synaptic weight matrix `w_{kn} ∈ [-L, L]` indexed by hidden neuron `k` and input `n`. -/
  weights : Fin K → Fin N → WeightVal L
  deriving DecidableEq

/-- Altered signum activation `f_{signum}` returning `-1` or `1` and never `0`; the flag `zeroPos`
selects the tie-breaking output at `0` (`1` if `true`, `-1` if `false`; `main.tex:74`). -/
def alteredSignum (zeroPos : Bool) (z : ℤ) : ℤ :=
  if 0 < z then 1 else if z < 0 then -1 else if zeroPos then 1 else -1

/-- `alteredSignum` returns `1` on strictly positive integers. -/
theorem alteredSignum_pos (zeroPos : Bool) {z : ℤ} (hz : 0 < z) :
    alteredSignum zeroPos z = 1 := by
  simp [alteredSignum, hz]

/-- `alteredSignum` returns `-1` on strictly negative integers. -/
theorem alteredSignum_neg (zeroPos : Bool) {z : ℤ} (hz : z < 0) :
    alteredSignum zeroPos z = -1 := by
  have hnot : ¬ (0 < z) := by omega
  simp [alteredSignum, hnot, hz]

/-- `alteredSignum true 0 = 1`. -/
@[simp]
theorem alteredSignum_zero_true : alteredSignum true 0 = 1 := by
  simp [alteredSignum]

/-- `alteredSignum false 0 = -1`. -/
@[simp]
theorem alteredSignum_zero_false : alteredSignum false 0 = -1 := by
  simp [alteredSignum]

/-- Local pre-activation sum `∑_{n=1}^N x_{kn} · w_{kn}` of hidden neuron `k` (`main.tex:77`). -/
def localField {K L N : ℕ} (tpm : TreeParityMachine K L N)
    (x : Fin K → Fin N → ℤ) (k : Fin K) : ℤ :=
  ∑ n : Fin N, x k n * (tpm.weights k n : ℤ)

/-- Expansion of `localField` as an explicit finite sum. -/
theorem localField_eq_sum {K L N : ℕ} (tpm : TreeParityMachine K L N)
    (x : Fin K → Fin N → ℤ) (k : Fin K) :
    localField tpm x k = ∑ n : Fin N, x k n * (tpm.weights k n : ℤ) := by
  rfl

/-- Output `y_k = f_{signum}(∑_{n=1}^N x_{kn} · w_{kn})` of hidden neuron `k`
(`neuron_output`, `main.tex:76-78`). -/
def neuronOutput {K L N : ℕ} (zeroPos : Bool) (tpm : TreeParityMachine K L N)
    (x : Fin K → Fin N → ℤ) (k : Fin K) : ℤ :=
  alteredSignum zeroPos (localField tpm x k)

/-- Characterization of `neuronOutput` in terms of `alteredSignum` and `localField`. -/
theorem neuronOutput_eq {K L N : ℕ} (zeroPos : Bool) (tpm : TreeParityMachine K L N)
    (x : Fin K → Fin N → ℤ) (k : Fin K) :
    neuronOutput zeroPos tpm x k = alteredSignum zeroPos (localField tpm x k) := by
  rfl

/-- Final parity output `O = ∏_{k=1}^K y_k` of a tree parity machine (`main.tex:80`). -/
def tpmOutput {K L N : ℕ} (zeroPos : Bool) (tpm : TreeParityMachine K L N)
    (x : Fin K → Fin N → ℤ) : ℤ :=
  ∏ k : Fin K, neuronOutput zeroPos tpm x k

/-- Expansion of `tpmOutput` as the product of hidden-neuron outputs. -/
theorem tpmOutput_eq_prod {K L N : ℕ} (zeroPos : Bool) (tpm : TreeParityMachine K L N)
    (x : Fin K → Fin N → ℤ) :
    tpmOutput zeroPos tpm x = ∏ k : Fin K, neuronOutput zeroPos tpm x k := by
  rfl

/-- Indicator `Θ(a, b)` returning `1` when `a = b` and `0` otherwise (`main.tex:115`). -/
def theta (a b : ℤ) : ℤ :=
  if a = b then 1 else 0

/-- `theta a b = 1` when `a = b`. -/
theorem theta_eq_one_of_eq {a b : ℤ} (h : a = b) : theta a b = 1 := by
  simp [theta, h]

/-- `theta a b = 0` when `a ≠ b`. -/
theorem theta_eq_zero_of_ne {a b : ℤ} (h : a ≠ b) : theta a b = 0 := by
  simp [theta, h]

/-- `theta a a = 1`. -/
@[simp]
theorem theta_self (a : ℤ) : theta a a = 1 :=
  theta_eq_one_of_eq rfl

/-- The three mutual-learning update rules described in `main.tex:100-115`. -/
inductive LearningRule : Type
  /-- Hebbian learning rule (`eq_hebbian_lr`, `main.tex:101-104`). -/
  | hebbian
  /-- Anti-Hebbian learning rule (`eq_antihebbian_lr`, `main.tex:106-109`). -/
  | antiHebbian
  /-- Random-walk learning rule (`eq_random_walk_lr`, `main.tex:111-114`). -/
  | randomWalk
  deriving DecidableEq

/-- Per-synapse weight increment prescribed by `rule` given TPM output `out`, hidden neuron
output `y`, and input `x` (`eq_hebbian_lr`, `eq_antihebbian_lr`, `eq_random_walk_lr`,
`main.tex:101-114`). -/
def rawLearningDelta (rule : LearningRule) (out y x : ℤ) : ℤ :=
  match rule with
  | .hebbian => out * x * theta y out
  | .antiHebbian => -(out * x * theta y out)
  | .randomWalk => x * theta y out

/-- Hebbian learning increment (`eq_hebbian_lr`). -/
@[simp]
theorem rawLearningDelta_hebbian (out y x : ℤ) :
    rawLearningDelta .hebbian out y x = out * x * theta y out := by
  rfl

/-- Anti-Hebbian learning increment (`eq_antihebbian_lr`). -/
@[simp]
theorem rawLearningDelta_antiHebbian (out y x : ℤ) :
    rawLearningDelta .antiHebbian out y x = -(out * x * theta y out) := by
  rfl

/-- Random-walk learning increment (`eq_random_walk_lr`). -/
@[simp]
theorem rawLearningDelta_randomWalk (out y x : ℤ) :
    rawLearningDelta .randomWalk out y x = x * theta y out := by
  rfl

/-- Unclipped weight update matching Equations (2)–(4) verbatim (`main.tex:101-114`). -/
def rawWeightUpdate {K L N : ℕ} (rule : LearningRule) (zeroPos : Bool)
    (tpm : TreeParityMachine K L N) (x : Fin K → Fin N → ℤ) (k : Fin K) (n : Fin N) : ℤ :=
  (tpm.weights k n : ℤ) +
    rawLearningDelta rule (tpmOutput zeroPos tpm x) (neuronOutput zeroPos tpm x k) (x k n)

/-- Formula for `rawWeightUpdate`. -/
theorem rawWeightUpdate_eq {K L N : ℕ} (rule : LearningRule) (zeroPos : Bool)
    (tpm : TreeParityMachine K L N) (x : Fin K → Fin N → ℤ) (k : Fin K) (n : Fin N) :
    rawWeightUpdate rule zeroPos tpm x k n =
      (tpm.weights k n : ℤ) +
        rawLearningDelta rule (tpmOutput zeroPos tpm x) (neuronOutput zeroPos tpm x k) (x k n) := by
  rfl

/-- Clips an integer weight into the bounded range `[-L, L]` (`main.tex:72`). -/
def clipWeight (L : ℕ) (z : ℤ) : WeightVal L :=
  ⟨max (-(L : ℤ)) (min (L : ℤ) z), by omega, by omega⟩

/-- Integer value of `clipWeight L z`. -/
@[simp]
theorem clipWeight_val (L : ℕ) (z : ℤ) :
    (clipWeight L z : ℤ) = max (-(L : ℤ)) (min (L : ℤ) z) := by
  rfl

/-- Clipping an already valid weight `w : WeightVal L` leaves it unchanged. -/
@[simp]
theorem clipWeight_of_weightVal {L : ℕ} (w : WeightVal L) : clipWeight L w.1 = w := by
  apply Subtype.ext
  have h1 : -(L : ℤ) ≤ w.1 := w.2.1
  have h2 : w.1 ≤ (L : ℤ) := w.2.2
  simp only [clipWeight_val]
  omega

/-- Clipped single-party weight update preserving `[-L, L]`. -/
def applyLearningRule {K L N : ℕ} (rule : LearningRule) (zeroPos : Bool)
    (tpm : TreeParityMachine K L N) (x : Fin K → Fin N → ℤ) : TreeParityMachine K L N where
  weights k n := clipWeight L (rawWeightUpdate rule zeroPos tpm x k n)

/-- Weight entries after `applyLearningRule`. -/
@[simp]
theorem applyLearningRule_weights {K L N : ℕ} (rule : LearningRule) (zeroPos : Bool)
    (tpm : TreeParityMachine K L N) (x : Fin K → Fin N → ℤ) (k : Fin K) (n : Fin N) :
    (applyLearningRule rule zeroPos tpm x).weights k n =
      clipWeight L (rawWeightUpdate rule zeroPos tpm x k n) := by
  rfl

/-- One iteration of mutual learning between two TPMs receiving public integer input matrix `x`
with entries in `[-M, M]`: both parties update iff their parity outputs agree
(`main.tex:95-118`). -/
def mutualLearningStep {K L M N : ℕ} (rule : LearningRule) (zeroPosA zeroPosB : Bool)
    (tpmA tpmB : TreeParityMachine K L N) (x : Fin K → Fin N → InputVal M) :
    TreeParityMachine K L N × TreeParityMachine K L N :=
  let xInt : Fin K → Fin N → ℤ := fun k n ↦ (x k n : ℤ)
  if tpmOutput zeroPosA tpmA xInt = tpmOutput zeroPosB tpmB xInt then
    (applyLearningRule rule zeroPosA tpmA xInt, applyLearningRule rule zeroPosB tpmB xInt)
  else
    (tpmA, tpmB)

/-- `mutualLearningStep` updates both TPMs when their outputs agree. -/
theorem mutualLearningStep_of_eq {K L M N : ℕ} (rule : LearningRule) (zeroPosA zeroPosB : Bool)
    (tpmA tpmB : TreeParityMachine K L N) (x : Fin K → Fin N → InputVal M)
    (h : tpmOutput zeroPosA tpmA (fun k n ↦ (x k n : ℤ)) =
      tpmOutput zeroPosB tpmB (fun k n ↦ (x k n : ℤ))) :
    mutualLearningStep rule zeroPosA zeroPosB tpmA tpmB x =
      (applyLearningRule rule zeroPosA tpmA (fun k n ↦ (x k n : ℤ)),
        applyLearningRule rule zeroPosB tpmB (fun k n ↦ (x k n : ℤ))) := by
  simp [mutualLearningStep, h]

/-- `mutualLearningStep` leaves both TPMs unchanged when their outputs disagree. -/
theorem mutualLearningStep_of_ne {K L M N : ℕ} (rule : LearningRule) (zeroPosA zeroPosB : Bool)
    (tpmA tpmB : TreeParityMachine K L N) (x : Fin K → Fin N → InputVal M)
    (h : tpmOutput zeroPosA tpmA (fun k n ↦ (x k n : ℤ)) ≠
      tpmOutput zeroPosB tpmB (fun k n ↦ (x k n : ℤ))) :
    mutualLearningStep rule zeroPosA zeroPosB tpmA tpmB x = (tpmA, tpmB) := by
  simp [mutualLearningStep, h]

/-- Iterates `mutualLearningStep` over a finite sequence of public input matrices. -/
def mutualLearningRun {K L M N : ℕ} (rule : LearningRule) (zeroPosA zeroPosB : Bool)
    (tpmA tpmB : TreeParityMachine K L N) :
    List (Fin K → Fin N → InputVal M) → TreeParityMachine K L N × TreeParityMachine K L N
  | [] => (tpmA, tpmB)
  | x :: xs =>
    let (tpmA', tpmB') := mutualLearningStep rule zeroPosA zeroPosB tpmA tpmB x
    mutualLearningRun rule zeroPosA zeroPosB tpmA' tpmB' xs

/-- Base case of `mutualLearningRun`. -/
@[simp]
theorem mutualLearningRun_nil {K L M N : ℕ} (rule : LearningRule) (zeroPosA zeroPosB : Bool)
    (tpmA tpmB : TreeParityMachine K L N) :
    mutualLearningRun rule zeroPosA zeroPosB tpmA tpmB ([] : List (Fin K → Fin N → InputVal M)) =
      (tpmA, tpmB) := by
  rfl

/-- Cons step of `mutualLearningRun`. -/
@[simp]
theorem mutualLearningRun_cons {K L M N : ℕ} (rule : LearningRule) (zeroPosA zeroPosB : Bool)
    (tpmA tpmB : TreeParityMachine K L N) (x : Fin K → Fin N → InputVal M)
    (xs : List (Fin K → Fin N → InputVal M)) :
    mutualLearningRun rule zeroPosA zeroPosB tpmA tpmB (x :: xs) =
      let p := mutualLearningStep rule zeroPosA zeroPosB tpmA tpmB x
      mutualLearningRun rule zeroPosA zeroPosB p.1 p.2 xs := by
  rfl

/-! ### Row-Major Flattening, Empirical PMF & Secret Length (Eq. 5) -/

/-- Flattens a `K × N` TPM weight matrix into a list `[w_{11}, ..., w_{1N}, w_{21}, ..., w_{KN}]`
in row-major order matching the nested loops of Algorithms 1 and 2 (`main.tex:140, 144-146`). -/
def flattenWeights {K L N : ℕ} (tpm : TreeParityMachine K L N) : List (WeightVal L) :=
  (List.finRange K).flatMap fun k ↦ List.ofFn fun n ↦ tpm.weights k n

/-- Reconstructs a `K × N` TPM weight matrix from a row-major list of length `K * N`. -/
def unflattenWeights {K L N : ℕ} (ws : List (WeightVal L)) (h : ws.length = K * N) :
    TreeParityMachine K L N where
  weights k n := ws[k.1 * N + n.1]'(by
    have hk : k.1 + 1 ≤ K := k.2
    have hmul : (k.1 + 1) * N ≤ K * N := Nat.mul_le_mul_right N hk
    have hn : n.1 < N := n.2
    rw [h]
    nlinarith)

/-- The row-major flattening of a `K × N` TPM has length `K * N`. -/
@[simp]
theorem length_flattenWeights {K L N : ℕ} (tpm : TreeParityMachine K L N) :
    (flattenWeights tpm).length = K * N := by
  simp [flattenWeights, List.length_flatMap]

/-- The row-major flattening of a TPM with `0 < K` and `0 < N` is nonempty. -/
theorem flattenWeights_ne_nil {K L N : ℕ} (tpm : TreeParityMachine K L N)
    (hK : 0 < K) (hN : 0 < N) : flattenWeights tpm ≠ [] := by
  intro h
  have hlen := length_flattenWeights tpm
  rw [h, List.length_nil] at hlen
  have hpos : 0 < K * N := Nat.mul_pos hK hN
  omega

/-- Element lookup in `flattenWeights tpm` at row-major index `k * N + n`. -/
theorem getElem_flattenWeights {K L N : ℕ} (tpm : TreeParityMachine K L N)
    (k : Fin K) (n : Fin N)
    (h : k.1 * N + n.1 < (flattenWeights tpm).length) :
    (flattenWeights tpm)[k.1 * N + n.1]'h = tpm.weights k n := by
  unfold flattenWeights
  have hchunk : ∀ (l : List (Fin K)) (j : ℕ) (hj : j < l.length)
      (hidx : j * N + n.1 < (l.flatMap fun k' ↦ List.ofFn fun n' ↦ tpm.weights k' n').length),
      (l.flatMap fun k' ↦ List.ofFn fun n' ↦ tpm.weights k' n')[j * N + n.1]'hidx =
        tpm.weights (l[j]'hj) n := by
    intro l
    induction l with
    | nil =>
      intro j hj
      cases hj
    | cons a tl ih =>
      intro j hj hidx
      cases j with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
        rw [List.getElem_append_left (by simp [n.2])]
        simp
      | succ j' =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        have hge : (List.ofFn fun n' ↦ tpm.weights a n').length ≤ (j' + 1) * N + n.1 := by
          simp only [List.length_ofFn]
          nlinarith
        rw [List.getElem_append_right hge]
        have heq : (j' + 1) * N + n.1 - (List.ofFn fun n' ↦ tpm.weights a n').length =
            j' * N + n.1 := by
          simp only [List.length_ofFn]
          rw [Nat.add_mul, Nat.one_mul]
          omega
        simp only [heq]
        exact ih j' (Nat.lt_of_succ_lt_succ hj) _
  have hres := hchunk (List.finRange K) k.1 (by simp) h
  simpa [List.getElem_finRange] using hres

/-- `unflattenWeights` is a left inverse to `flattenWeights`. -/
@[simp]
theorem unflattenWeights_flattenWeights {K L N : ℕ} (tpm : TreeParityMachine K L N) :
    unflattenWeights (flattenWeights tpm) (length_flattenWeights tpm) = tpm := by
  ext k n
  simp [unflattenWeights, getElem_flattenWeights]

/-- `flattenWeights` is a right inverse to `unflattenWeights`. -/
@[simp]
theorem flattenWeights_unflattenWeights {K L N : ℕ} (ws : List (WeightVal L))
    (h : ws.length = K * N) :
    flattenWeights (unflattenWeights ws h) = ws := by
  apply List.ext_getElem
  · rw [length_flattenWeights, h]
  · intro i hi₁ hi₂
    have hiKN : i < K * N := by rwa [length_flattenWeights] at hi₁
    have hNpos : 0 < N := by
      by_contra hN0
      have hN : N = 0 := by omega
      simp [hN] at hiKN
    have hk : i / N < K := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hn : i % N < N := Nat.mod_lt i hNpos
    have hdiv : (i / N) * N + i % N = i := by
      have := Nat.div_add_mod i N
      linarith
    have hget := getElem_flattenWeights (unflattenWeights ws h) ⟨i / N, hk⟩ ⟨i % N, hn⟩
      (by simpa [hdiv] using hi₁)
    simpa [unflattenWeights, hdiv] using hget

/-- Empirical probability mass function of a nonempty list `l`, defined as the pushforward of the
canonical `Cslib.Probability.PMF.uniformOfFintype (Fin l.length)` along indexing `i ↦ l[i]`. -/
noncomputable def empiricalPMF {α : Type*} (l : List α) (hl : l ≠ []) : PMF α :=
  have : Nonempty (Fin l.length) := ⟨⟨0, List.length_pos_of_ne_nil hl⟩⟩
  (PMF.uniformOfFintype (Fin l.length)).map fun i ↦ l[i]

/-- Exact `ℝ≥0∞` mass `(empiricalPMF l hl a) = (l.count a : ℝ≥0∞) / l.length`. -/
theorem empiricalPMF_apply {α : Type*} [BEq α] [LawfulBEq α] (l : List α) (hl : l ≠ []) (a : α) :
    empiricalPMF l hl a = (l.count a : ENNReal) / (l.length : ENNReal) := by
  classical
  have : Nonempty (Fin l.length) := ⟨⟨0, List.length_pos_of_ne_nil hl⟩⟩
  unfold empiricalPMF
  rw [PMF.uniformOfFintype_map_apply]
  have hcard : Nat.card {i : Fin l.length // l[i] = a} = l.count a := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hcard_eq : (Finset.univ.filter fun i : Fin l.length ↦ l[i] = a).card =
        ((List.finRange l.length).filter fun i ↦ l[i] == a).length := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
      congr 1
      ext i
      simp [beq_iff_eq]
    rw [hcard_eq, List.count_eq_length_filter]
    have hmap_id : (List.finRange l.length).map (fun i ↦ l[i]) = l := by
      apply List.ext_getElem
      · simp
      · intro i hi₁ hi₂
        simp
    have hfilt : l.filter (fun x ↦ x == a) =
        ((List.finRange l.length).filter (fun i ↦ l[i] == a)).map (fun i ↦ l[i]) := by
      conv_lhs => rw [← hmap_id]
      rw [List.filter_map]
      rfl
    rw [hfilt, List.length_map]
  rw [hcard, Fintype.card_fin]

/-- Exact real mass `(empiricalPMF l hl a).toReal = (l.count a : ℝ) / l.length`. -/
theorem empiricalPMF_apply_toReal {α : Type*} [BEq α] [LawfulBEq α] (l : List α) (hl : l ≠ [])
    (a : α) :
    (empiricalPMF l hl a).toReal = (l.count a : ℝ) / (l.length : ℝ) := by
  rw [empiricalPMF_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- Base-2 Shannon entropy `E(W)` of the empirical weight distribution of a TPM, defined via
`Cslib.Probability.PMF.entropy` (`main.tex:120-124`). -/
noncomputable def weightEntropy {K L N : ℕ} (tpm : TreeParityMachine K L N)
    (hK : 0 < K) (hN : 0 < N) : ℝ :=
  PMF.entropy (empiricalPMF (flattenWeights tpm) (flattenWeights_ne_nil tpm hK hN))

/-- Characterization of `weightEntropy` as `PMF.entropy` of the flattened weight vector. -/
theorem weightEntropy_eq {K L N : ℕ} (tpm : TreeParityMachine K L N)
    (hK : 0 < K) (hN : 0 < N) :
    weightEntropy tpm hK hN =
      PMF.entropy (empiricalPMF (flattenWeights tpm) (flattenWeights_ne_nil tpm hK hN)) := by
  rfl

/-- Theoretical secret key length `len_secret = K · N · E(W)` (`eq_key_length`,
`main.tex:121-124`). -/
noncomputable def secretLength {K L N : ℕ} (tpm : TreeParityMachine K L N)
    (hK : 0 < K) (hN : 0 < N) : ℝ :=
  (K * N : ℝ) * weightEntropy tpm hK hN

/-- Formula for `secretLength` in terms of `weightEntropy`. -/
theorem secretLength_eq {K L N : ℕ} (tpm : TreeParityMachine K L N)
    (hK : 0 < K) (hN : 0 < N) :
    secretLength tpm hK hN = (K * N : ℝ) * weightEntropy tpm hK hN := by
  rfl

/-! ### Section 3: Phase 1 (Equalization, Algorithm 1) -/

/-- `a` attains the maximum frequency in cache `F` (`a ∈ argmax F`, `main.tex:133, 147`). -/
def IsArgmax {α : Type*} (F : α → ℕ) (a : α) : Prop :=
  ∀ b : α, F b ≤ F a

/-- `a` attains the minimum frequency in cache `F` (`a ∈ argmin F`, `main.tex:133, 148`). -/
def IsArgmin {α : Type*} (F : α → ℕ) (a : α) : Prop :=
  ∀ b : α, F a ≤ F b

/-- Characterization of `IsArgmax F a`. -/
theorem isArgmax_iff {α : Type*} {F : α → ℕ} {a : α} :
    IsArgmax F a ↔ ∀ b : α, F b ≤ F a := by
  rfl

/-- Characterization of `IsArgmin F a`. -/
theorem isArgmin_iff {α : Type*} {F : α → ℕ} {a : α} :
    IsArgmin F a ↔ ∀ b : α, F a ≤ F b := by
  rfl

/-- Decidability of `IsArgmax` on a finite domain. -/
instance instDecidableIsArgmax {α : Type*} [Fintype α] (F : α → ℕ) (a : α) :
    Decidable (IsArgmax F a) :=
  decidable_of_iff (∀ b : α, F b ≤ F a) isArgmax_iff.symm

/-- Decidability of `IsArgmin` on a finite domain. -/
instance instDecidableIsArgmin {α : Type*} [Fintype α] (F : α → ℕ) (a : α) :
    Decidable (IsArgmin F a) :=
  decidable_of_iff (∀ b : α, F a ≤ F b) isArgmin_iff.symm

/-- The finite set `argmin F` of elements minimizing `F` is nonempty on any nonempty finite
type. -/
theorem argminFinset_nonempty {α : Type*} [Fintype α] [Nonempty α] (F : α → ℕ) :
    (Finset.univ.filter (IsArgmin F)).Nonempty := by
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ F Finset.univ_nonempty
  exact ⟨a, Finset.mem_filter.mpr
    ⟨Finset.mem_univ a, isArgmin_iff.mpr fun b ↦ ha b (Finset.mem_univ b)⟩⟩

/-- The least element `min(argmin F)` of `argmin F` (`main.tex:148`). -/
def minArgmin {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α] (F : α → ℕ) : α :=
  (Finset.univ.filter (IsArgmin F)).min' (argminFinset_nonempty F)

/-- `minArgmin F` minimizes `F`. -/
theorem minArgmin_isArgmin {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α] (F : α → ℕ) :
    IsArgmin F (minArgmin F) :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (argminFinset_nonempty F))).2

/-- `minArgmin F` is bounded above by every minimizer of `F`. -/
theorem minArgmin_le_of_isArgmin {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α]
    (F : α → ℕ) {a : α} (ha : IsArgmin F a) : minArgmin F ≤ a :=
  Finset.min'_le _ a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)

/-- Single inner-loop step of Algorithm 1 (`main.tex:147-150`): if `w ∈ argmax F`, replace `w`
with `min(argmin F)`, then increment `F` at the resulting weight. -/
def equalizeStep {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α]
    (F : α → ℕ) (w : α) : α × (α → ℕ) :=
  let w' := if IsArgmax F w then minArgmin F else w
  (w', Function.update F w' (F w' + 1))

/-- Output element of `equalizeStep` when `w ∈ argmax F`. -/
theorem equalizeStep_fst_of_isArgmax {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α]
    {F : α → ℕ} {w : α} (hw : IsArgmax F w) :
    (equalizeStep F w).1 = minArgmin F := by
  simp [equalizeStep, hw]

/-- Output element of `equalizeStep` when `w ∉ argmax F`. -/
theorem equalizeStep_fst_of_not_isArgmax {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α]
    {F : α → ℕ} {w : α} (hw : ¬ IsArgmax F w) :
    (equalizeStep F w).1 = w := by
  simp [equalizeStep, hw]

/-- Updated cache of `equalizeStep` increments `F` at the chosen output element. -/
theorem equalizeStep_snd {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α]
    (F : α → ℕ) (w : α) :
    (equalizeStep F w).2 = Function.update F (equalizeStep F w).1 (F (equalizeStep F w).1 + 1) := by
  simp [equalizeStep]

/-- Iterates `equalizeStep` sequentially over a list with running frequency cache `F`. -/
def equalizeListAux {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α]
    (F : α → ℕ) : List α → List α × (α → ℕ)
  | [] => ([], F)
  | w :: ws =>
    let (w', F') := equalizeStep F w
    let (ws', F'') := equalizeListAux F' ws
    (w' :: ws', F'')

/-- Base case of `equalizeListAux`. -/
@[simp]
theorem equalizeListAux_nil {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α] (F : α → ℕ) :
    equalizeListAux F [] = ([], F) := by
  rfl

/-- Cons step of `equalizeListAux`. -/
theorem equalizeListAux_cons {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α]
    (F : α → ℕ) (w : α) (ws : List α) :
    equalizeListAux F (w :: ws) =
      let p := equalizeStep F w
      let q := equalizeListAux p.2 ws
      (p.1 :: q.1, q.2) := by
  rfl

/-- Phase 1 (Equalization phase, Algorithm 1, `main.tex:135-157`) on a weight list starting from
the zero frequency cache `F = [0, ..., 0]`. -/
def equalizeList {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α] (W : List α) : List α :=
  (equalizeListAux (fun _ : α ↦ 0) W).1

/-- Characterization of `equalizeList` in terms of `equalizeListAux`. -/
theorem equalizeList_eq {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α] (W : List α) :
    equalizeList W = (equalizeListAux (fun _ : α ↦ 0) W).1 := by
  rfl

/-- `equalizeListAux` preserves list length. -/
@[simp]
theorem length_equalizeListAux {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α]
    (F : α → ℕ) (W : List α) : (equalizeListAux F W).1.length = W.length := by
  induction W generalizing F with
  | nil => rfl
  | cons w ws ih =>
    simp [equalizeListAux, ih]

/-- `equalizeList` preserves list length. -/
@[simp]
theorem length_equalizeList {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α] (W : List α) :
    (equalizeList W).length = W.length :=
  length_equalizeListAux _ W

/-- Phase 1 (Equalization phase, Algorithm 1, `main.tex:135-157`) acting on a `K × N` TPM weight
matrix in row-major `(k, n)` order. -/
def equalizeTPM {K L N : ℕ} (tpm : TreeParityMachine K L N) : TreeParityMachine K L N :=
  have : Nonempty (WeightVal L) := weightVal_nonempty L
  unflattenWeights (equalizeList (flattenWeights tpm))
    (by rw [length_equalizeList, length_flattenWeights])

/-- Flattening `equalizeTPM tpm` recovers `equalizeList (flattenWeights tpm)`. -/
@[simp]
theorem flattenWeights_equalizeTPM {K L N : ℕ} (tpm : TreeParityMachine K L N) :
    flattenWeights (equalizeTPM tpm) =
      @equalizeList (WeightVal L) _ _ (weightVal_nonempty L) (flattenWeights tpm) := by
  simp [equalizeTPM]

/-! ### Section 3: Phase 2 (Dropout, Algorithm 2) -/

/-- Inner loop of Algorithm 2 (`main.tex:170-183`): iterates through the weight list with 1-based
step counter `step + 1` and tracked bit length `lenCurrent`, appending `w` and adding bit-width `B`
whenever `lenCurrent < (step + 1) * E`. Returns `(W', finalLenCurrent)`. -/
noncomputable def dropoutAux {α : Type*} (B E : ℝ) (step : ℕ) (lenCurrent : ℝ) :
    List α → List α × ℝ
  | [] => ([], lenCurrent)
  | w :: ws => by
    classical
    let step' := step + 1
    exact if lenCurrent < (step' : ℝ) * E then
      let res := dropoutAux B E step' (lenCurrent + B) ws
      (w :: res.1, res.2)
    else
      dropoutAux B E step' lenCurrent ws

/-- Base case of `dropoutAux`. -/
@[simp]
theorem dropoutAux_nil {α : Type*} (B E : ℝ) (step : ℕ) (lenCurrent : ℝ) :
    dropoutAux B E step lenCurrent ([] : List α) = ([], lenCurrent) := by
  rfl

/-- Cons step of `dropoutAux` when `lenCurrent < (step + 1) * E`. -/
theorem dropoutAux_cons_of_lt {α : Type*} (B E : ℝ) (step : ℕ) (lenCurrent : ℝ)
    (w : α) (ws : List α) (h : lenCurrent < ((step + 1 : ℕ) : ℝ) * E) :
    dropoutAux B E step lenCurrent (w :: ws) =
      let res := dropoutAux B E (step + 1) (lenCurrent + B) ws
      (w :: res.1, res.2) := by
  classical
  rw [dropoutAux]
  dsimp only
  simp only [h, ↓reduceIte]

/-- Cons step of `dropoutAux` when `((step + 1 : ℕ) : ℝ) * E ≤ lenCurrent`. -/
theorem dropoutAux_cons_of_ge {α : Type*} (B E : ℝ) (step : ℕ) (lenCurrent : ℝ)
    (w : α) (ws : List α) (h : ((step + 1 : ℕ) : ℝ) * E ≤ lenCurrent) :
    dropoutAux B E step lenCurrent (w :: ws) =
      dropoutAux B E (step + 1) lenCurrent ws := by
  classical
  have hnot : ¬ (lenCurrent < ((step + 1 : ℕ) : ℝ) * E) := not_lt.mpr h
  rw [dropoutAux]
  dsimp only
  simp only [hnot, ↓reduceIte]

/-- Phase 2 (Dropout phase, Algorithm 2, `main.tex:162-186`) on a list with weight range `L` and
pre-equalization entropy `E`, using bit-width `log₂(2L + 1)` per weight. -/
noncomputable def dropoutList {α : Type*} (L : ℕ) (E : ℝ) (W : List α) : List α :=
  (dropoutAux (Real.logb 2 ((2 * L + 1 : ℕ) : ℝ)) E 0 0 W).1

/-- Characterization of `dropoutList` in terms of `dropoutAux`. -/
theorem dropoutList_eq {α : Type*} (L : ℕ) (E : ℝ) (W : List α) :
    dropoutList L E W = (dropoutAux (Real.logb 2 ((2 * L + 1 : ℕ) : ℝ)) E 0 0 W).1 := by
  rfl

/-- Final tracked secret length `len_current` returned by Algorithm 2 (`main.tex:170, 178`). -/
noncomputable def dropoutTrackedLength {α : Type*} (L : ℕ) (E : ℝ) (W : List α) : ℝ :=
  (dropoutAux (Real.logb 2 ((2 * L + 1 : ℕ) : ℝ)) E 0 0 W).2

/-- Characterization of `dropoutTrackedLength` in terms of `dropoutAux`. -/
theorem dropoutTrackedLength_eq {α : Type*} (L : ℕ) (E : ℝ) (W : List α) :
    dropoutTrackedLength L E W =
      (dropoutAux (Real.logb 2 ((2 * L + 1 : ℕ) : ℝ)) E 0 0 W).2 := by
  rfl

/-- Phase 2 applied to an equalized TPM `tpmEq` using the pre-equalization entropy `E(tpmOrig)`
(`main.tex:167-185`). -/
noncomputable def dropoutTPM {K L N : ℕ} (tpmOrig tpmEq : TreeParityMachine K L N)
    (hK : 0 < K) (hN : 0 < N) : List (WeightVal L) :=
  dropoutList L (weightEntropy tpmOrig hK hN) (flattenWeights tpmEq)

/-- Characterization of `dropoutTPM`. -/
theorem dropoutTPM_eq {K L N : ℕ} (tpmOrig tpmEq : TreeParityMachine K L N)
    (hK : 0 < K) (hN : 0 < N) :
    dropoutTPM tpmOrig tpmEq hK hN =
      dropoutList L (weightEntropy tpmOrig hK hN) (flattenWeights tpmEq) := by
  rfl

/-- Combined Phase 1 (Equalization) followed by Phase 2 (Dropout) on a synchronized TPM
(`main.tex:132-186`). -/
noncomputable def equalizeAndDropout {K L N : ℕ} (tpm : TreeParityMachine K L N)
    (hK : 0 < K) (hN : 0 < N) : List (WeightVal L) :=
  dropoutTPM tpm (equalizeTPM tpm) hK hN

/-- Characterization of `equalizeAndDropout`. -/
theorem equalizeAndDropout_eq {K L N : ℕ} (tpm : TreeParityMachine K L N)
    (hK : 0 < K) (hN : 0 < N) :
    equalizeAndDropout tpm hK hN = dropoutTPM tpm (equalizeTPM tpm) hK hN := by
  rfl

/-! ### Section 3: Phase 3 (Substitution & End-to-End Pipeline) -/

/-- Splits a list `s` into consecutive full blocks of exact length `b`, omitting any trailing
block strictly shorter than `b` (`main.tex:188`). -/
def splitFullBlocks {α : Type*} (b : ℕ) (hb : 0 < b) (s : List α) : List (List α) :=
  if s.length < b then
    []
  else
    s.take b :: splitFullBlocks b hb (s.drop b)
termination_by s.length
decreasing_by
  simp_wf
  exact ⟨Nat.lt_of_lt_of_le hb (Nat.not_lt.mp ‹_›), hb⟩

/-- `splitFullBlocks` returns `[]` whenever `s.length < b`. -/
theorem splitFullBlocks_of_lt {α : Type*} (b : ℕ) (hb : 0 < b) {s : List α} (h : s.length < b) :
    splitFullBlocks b hb s = [] := by
  rw [splitFullBlocks]
  simp [h]

/-- Recursive unfolding of `splitFullBlocks` when `b ≤ s.length`. -/
theorem splitFullBlocks_of_ge {α : Type*} (b : ℕ) (hb : 0 < b) {s : List α} (h : b ≤ s.length) :
    splitFullBlocks b hb s = s.take b :: splitFullBlocks b hb (s.drop b) := by
  rw [splitFullBlocks]
  have hnot : ¬ s.length < b := Nat.not_lt.mpr h
  simp [hnot]

/-- Phase 3 (Substitution phase, `main.tex:188`): divides `s` into full `b`-element blocks,
replaces each block `blk` with `H blk`, and omits any trailing partial block shorter than `b`. -/
def substituteBlocks {α : Type*} (b : ℕ) (hb : 0 < b) (H : List α → List α) (s : List α) :
    List α :=
  (splitFullBlocks b hb s).flatMap H

/-- Characterization of `substituteBlocks`. -/
theorem substituteBlocks_eq {α : Type*} (b : ℕ) (hb : 0 < b) (H : List α → List α) (s : List α) :
    substituteBlocks b hb H s = (splitFullBlocks b hb s).flatMap H := by
  rfl

/-- Phase 3 instantiated with SHA-256 (`Cslib.Crypto.SHA2.sha256Bytes`, 32-byte = 256-bit
blocks) as used in the paper's evaluation (`main.tex:195`). -/
def sha256Substitution (s : List Byte) : List Byte :=
  substituteBlocks 32 (by decide) SHA2.sha256Bytes s

/-- Characterization of `sha256Substitution`. -/
theorem sha256Substitution_eq (s : List Byte) :
    sha256Substitution s = substituteBlocks 32 (by decide) SHA2.sha256Bytes s := by
  rfl

/-- Encodes a single weight `w ∈ [-L, L]` (for `2 * L + 1 ≤ 256`) as an unsigned byte
`(w + L) mod 256`, giving a canonical deterministic 1-byte little-endian encoding
(`main.tex:238`). -/
def encodeWeightByte {L : ℕ} (w : WeightVal L) : Byte :=
  Fin.ofNat (2 ^ 8) (w.1 + (L : ℤ)).toNat

/-- Deterministic byte encoding of a weight sequence. -/
def encodeWeightsLE {L : ℕ} (ws : List (WeightVal L)) : List Byte :=
  ws.map encodeWeightByte

/-- Length of `encodeWeightsLE ws` equals `ws.length`. -/
@[simp]
theorem length_encodeWeightsLE {L : ℕ} (ws : List (WeightVal L)) :
    (encodeWeightsLE ws).length = ws.length := by
  simp [encodeWeightsLE]

/-- Complete three-phase weight equalization algorithm (Equalization → Dropout → Encoding →
SHA-256 Substitution) transforming a synchronized TPM into its distilled cryptographic key
(`main.tex:132-195`). -/
noncomputable def fullWeightEqualization {K L N : ℕ} (tpm : TreeParityMachine K L N)
    (hK : 0 < K) (hN : 0 < N) (encode : List (WeightVal L) → List Byte) : List Byte :=
  sha256Substitution (encode (equalizeAndDropout tpm hK hN))

/-- Characterization of `fullWeightEqualization`. -/
theorem fullWeightEqualization_eq {K L N : ℕ} (tpm : TreeParityMachine K L N)
    (hK : 0 < K) (hN : 0 < N) (encode : List (WeightVal L) → List Byte) :
    fullWeightEqualization tpm hK hN encode =
      sha256Substitution (encode (equalizeAndDropout tpm hK hN)) := by
  rfl

end Papers.arxiv_2406_00802
