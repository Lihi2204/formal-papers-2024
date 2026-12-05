module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Varun Puram, Ruthvik Rao Bobbili, Johnson P
   Thomas, "Quantum Algorithm for Jaccard Similarity", arXiv:2408.08940,
   https://arxiv.org/abs/2408.08940. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Papers.arxiv_2408_08940.Defs
public import Papers.arxiv_2408_08940.Gates
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Quantum Algorithms 1 and 2 for Jaccard Similarity

Formalizes Algorithm 1 (quantum intersection counter `#₁(x ∩ y)`), Algorithm 2 (quantum union
counter `#₁(x ∪ y)`), and the resulting Jaccard similarity identity `J(x, y) = a / b`
(Equation (8)) from Varun Puram, Ruthvik Rao Bobbili, and Johnson P Thomas, *Quantum Algorithm
for Jaccard Similarity* (`arXiv:2408.08940`, Methodology).

## Main definitions

* `Papers.arxiv_2408_08940.prepareCircuit`: state-preparation `X`-gate layer (Algorithm 1,
  Step 4) preparing `|x⟩ ⊗ |y⟩ ⊗ |0^m⟩` from `|0^{2N + m}⟩`.
* `Papers.arxiv_2408_08940.intersectionLoopCircuit`, `intersectionCircuit`: unitary controlled
  increment loop (Step 6) and complete Algorithm 1 circuit for `#₁(x ∩ y)`.
* `Papers.arxiv_2408_08940.cnotXYLayer`, `yCountLoopCircuit`, `unionOracleCircuit`,
  `unionCircuit`: CNOT XOR layer (`|x, y⟩ ↦ |x, y ⊕ x⟩`), `y`-controlled increment loop,
  and complete Algorithm 2 circuit for `#₁(x ∪ y)`.

## Main results

* `Papers.arxiv_2408_08940.run_intersectionCircuit`,
  `counterMeasureProb_intersectionCircuit`, `counterMeasurePMF_intersectionCircuit`: exact
  statevector and deterministic measurement correctness of Algorithm 1.
* `Papers.arxiv_2408_08940.run_unionCircuit`, `counterMeasureProb_unionCircuit`,
  `counterMeasurePMF_unionCircuit`: exact statevector and deterministic measurement correctness
  of Algorithm 2.
* `Papers.arxiv_2408_08940.eval_intersectionLoopCircuit_superposition`,
  `eval_unionOracleCircuit_superposition`: coherent unitary action on arbitrary input
  superpositions `∑ α(x, y) |x⟩ ⊗ |y⟩ ⊗ |0^m⟩`.
* `Papers.arxiv_2408_08940.quantum_jaccard_similarity_eq`,
  `existsUnique_quantum_jaccard_outcomes`: Equation (8), showing the ratio `a / b` of the
  probability-`1` decoded measurement outcomes of Algorithms 1 and 2 equals classical
  `jaccardSimilarity x y` (`Cslib.Probability.jaccard (support x) (support y)`).
-/

public section

namespace Papers.arxiv_2408_08940

open Cslib.Quantum Finset

/-! ### Helper lemma relating `List.finRange` counts to `Finset.univ` counts -/

private theorem countP_finRange_eq_card_filter {N : ℕ} (p : Fin N → Bool) :
    (List.finRange N).countP p = (univ.filter fun i : Fin N ↦ p i = true).card := by
  have hnodup : ((List.finRange N).filter p).Nodup := (List.nodup_finRange N).filter p
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext i
  simp

/-! ### Step 4: State preparation via single-qubit `X` gates -/

/-- State-preparation `X` gates for coordinate `i`: applies `X` to `x_i` if `x i = true` and `X`
to `y_i` if `y i = true` (Algorithm 1, Step 4). -/
noncomputable def prepareStep {N : ℕ} (x y : Fin N → Bool) (m : ℕ) (i : Fin N) :
    Circuit (2 * N + m) :=
  (if x i then [placedNot (xWire N m i)] else []) ++
    (if y i then [placedNot (yWire N m i)] else [])

/-- Complete state-preparation layer encoding binary vectors `x, y : Fin N → Bool` into registers
`Q_x^{⊗ N}` and `Q_y^{⊗ N}` from `|0^{2N + m}⟩` (Algorithm 1, Step 4). -/
noncomputable def prepareCircuit {N : ℕ} (x y : Fin N → Bool) (m : ℕ) : Circuit (2 * N + m) :=
  (List.finRange N).flatMap (prepareStep x y m)

private theorem eval_prepareStep_ket {N m : ℕ} (x y x₀ y₀ : Fin N → Bool) (a : Fin m → Bool)
    (i : Fin N) :
    (prepareStep x y m i).eval (ket (regState x₀ y₀ a)) =
      ket (regState (Function.update x₀ i (x₀ i ^^ x i))
        (Function.update y₀ i (y₀ i ^^ y i)) a) := by
  unfold prepareStep
  rw [Circuit.eval_append]
  cases hx : x i <;> cases hy : y i <;>
    simp [eval_placedNot_ket, update_regState_xWire, update_regState_yWire]

private theorem eval_prepareList_ket {N m : ℕ} (x y : Fin N → Bool) (l : List (Fin N))
    (hl : l.Nodup) (x₀ y₀ : Fin N → Bool) (a : Fin m → Bool) :
    Circuit.eval (l.flatMap (prepareStep x y m)) (ket (regState x₀ y₀ a)) =
      ket (regState (fun i ↦ if i ∈ l then x₀ i ^^ x i else x₀ i)
        (fun i ↦ if i ∈ l then y₀ i ^^ y i else y₀ i) a) := by
  induction l generalizing x₀ y₀ with
  | nil =>
    simp
  | cons i ls ih =>
    obtain ⟨hi, hls⟩ := List.nodup_cons.mp hl
    rw [List.flatMap_cons, Circuit.eval_append, eval_prepareStep_ket, ih hls]
    congr 2
    · funext j
      by_cases hj : j = i
      · subst hj
        simp [hi]
      · simp [hj]
    · funext j
      by_cases hj : j = i
      · subst hj
        simp [hi]
      · simp [hj]

/-- Exact action of `prepareCircuit`: maps `|0^{2N + m}⟩` to `|x⟩ ⊗ |y⟩ ⊗ |0^m⟩`. -/
theorem run_prepareCircuit {N : ℕ} (x y : Fin N → Bool) (m : ℕ) :
    (prepareCircuit x y m).run (fun _ ↦ false) = ket (regState x y (fun _ ↦ false)) := by
  rw [Circuit.run, ← regState_false N m, prepareCircuit,
    eval_prepareList_ket x y (List.finRange N) (List.nodup_finRange N)]
  congr 2
  · funext i; simp
  · funext i; simp

/-- `prepareCircuit x y m` uses exactly `#₁(x) + #₁(y)` single-qubit `X` gates. -/
theorem prepareCircuit_length {N : ℕ} (x y : Fin N → Bool) (m : ℕ) :
    (prepareCircuit x y m).length = (support x).card + (support y).card := by
  have hsum : ∀ l : List (Fin N),
      (l.flatMap (prepareStep x y m)).length = l.countP x + l.countP y := by
    intro l
    induction l with
    | nil => simp
    | cons i ls ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.countP_cons, List.countP_cons]
      unfold prepareStep
      cases x i <;> cases y i <;> simp <;> omega
  rw [prepareCircuit, hsum, countP_finRange_eq_card_filter, countP_finRange_eq_card_filter]
  congr 1 <;> (congr 1; ext i; simp)

/-! ### Algorithm 1: Quantum circuit for `#₁(x ∩ y)` -/

/-- Pair of external control wires `[x_i, y_i]` for coordinate `i` in Algorithm 1. -/
def xyCtrlWires (N m : ℕ) (i : Fin N) : Fin 2 ↪ Fin (2 * N + m) where
  toFun
    | ⟨0, _⟩ => xWire N m i
    | ⟨1, _⟩ => yWire N m i
  inj' a b h := by
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd h (xWire_ne_yWire N m i i)
    · exact absurd h.symm (xWire_ne_yWire N m i i)
    · rfl

theorem xyCtrlWires_zero (N m : ℕ) (i : Fin N) : xyCtrlWires N m i 0 = xWire N m i := by
  rfl

theorem xyCtrlWires_one (N m : ℕ) (i : Fin N) : xyCtrlWires N m i 1 = yWire N m i := by
  rfl

theorem xyCtrlWires_disj (N m : ℕ) (i : Fin N) (c : Fin 2) (r : Fin m) :
    xyCtrlWires N m i c ≠ cWire N m r := by
  fin_cases c
  · exact xWire_ne_cWire N m i r
  · exact yWire_ne_cWire N m i r

/-- Inner `j`-loop of Algorithm 1 for coordinate `i`: increments counter register `Q_a` by `1`
(mod `2 ^ m`) iff `x_i = 1` and `y_i = 1`. -/
noncomputable def intersectionStepCircuit (N m : ℕ) (i : Fin N) : Circuit (2 * N + m) :=
  ctrlIncCircuit (xyCtrlWires N m i) (xyCtrlWires_disj N m i)

/-- The least-significant-bit gate (`k = 0`) of Algorithm 1's inner loop is a Toffoli gate
(`Cslib.Quantum.Gate.toffoli`) controlled on `[x_i, y_i]`. -/
theorem intersectionStepCircuit_lsb_gate (N m : ℕ) (hm : 0 < m) (i : Fin N) :
    (⟨(incStepGate (xyCtrlWires N m i) (xyCtrlWires_disj N m i) ⟨0, hm⟩).arity,
      (incStepGate (xyCtrlWires N m i) (xyCtrlWires_disj N m i) ⟨0, hm⟩).gate⟩ :
      Σ d, Gate d) = ⟨3, Gate.toffoli⟩ := by
  rw [incStepGate_gate]
  simpa using congrArg (fun g ↦ (⟨3, g⟩ : Σ d, Gate d)) multiControlledNot_two

/-- Unitary outer `i`-loop of Algorithm 1 (Step 6): iterates `intersectionStepCircuit` over
`i = 0, …, N - 1`. This circuit is independent of the input vectors `(x, y)`. -/
noncomputable def intersectionLoopCircuit (N m : ℕ) : Circuit (2 * N + m) :=
  (List.finRange N).flatMap (intersectionStepCircuit N m)

/-- **Algorithm 1 (`Intersection(x, y, a)`)**: prepares `|x⟩ ⊗ |y⟩ ⊗ |0^m⟩` from `|0^{2N + m}⟩`
and applies `intersectionLoopCircuit N m`. -/
noncomputable def intersectionCircuit {N : ℕ} (x y : Fin N → Bool) (m : ℕ) :
    Circuit (2 * N + m) :=
  prepareCircuit x y m ++ intersectionLoopCircuit N m

private theorem eval_intersectionStepCircuit_natToBits {N m : ℕ} (i : Fin N)
    (x y : Fin N → Bool) (v : ℕ) :
    (intersectionStepCircuit N m i).eval (ket (regState x y (natToBits m v))) =
      ket (regState x y (natToBits m (v + if x i && y i then 1 else 0))) := by
  rw [intersectionStepCircuit, eval_ctrlIncCircuit_natToBits]
  have hcond : (∀ c : Fin 2, regState x y (natToBits m v) (xyCtrlWires N m i c) = true) ↔
      (x i && y i) = true := by
    simp only [Fin.forall_fin_two, xyCtrlWires_zero, xyCtrlWires_one, regState_xWire,
      regState_yWire, Bool.and_eq_true]
  congr 3
  by_cases h : (x i && y i) = true
  · simp [hcond.mpr h, h]
  · simp [show ¬(∀ c : Fin 2, regState x y (natToBits m v) (xyCtrlWires N m i c) = true) from
      fun hc ↦ h (hcond.mp hc), h]

private theorem eval_intersectionList_natToBits {N m : ℕ} (l : List (Fin N))
    (x y : Fin N → Bool) (v : ℕ) :
    Circuit.eval (l.flatMap (intersectionStepCircuit N m)) (ket (regState x y (natToBits m v))) =
      ket (regState x y (natToBits m (v + l.countP fun i ↦ x i && y i))) := by
  induction l generalizing v with
  | nil =>
    simp
  | cons i ls ih =>
    rw [List.flatMap_cons, Circuit.eval_append, eval_intersectionStepCircuit_natToBits, ih,
      List.countP_cons]
    congr 3
    cases x i <;> cases y i <;> simp; omega

/-- **Unitary action of Algorithm 1's intersection loop**: on any computational basis state
`|x⟩ ⊗ |y⟩ ⊗ |a⟩`, it leaves `|x⟩` and `|y⟩` unchanged and adds `#₁(x ∩ y)` modulo `2 ^ m` to
the counter register. -/
theorem eval_intersectionLoopCircuit_ket {N m : ℕ} (x y : Fin N → Bool) (a : Fin m → Bool) :
    (intersectionLoopCircuit N m).eval (ket (regState x y a)) =
      ket (regState x y (natToBits m (bitsToNat a + intersectionCount x y))) := by
  have h := eval_intersectionList_natToBits (m := m) (List.finRange N) x y (bitsToNat a)
  rw [natToBits_bitsToNat] at h
  rw [intersectionLoopCircuit, h]
  congr 4
  rw [countP_finRange_eq_card_filter, intersectionCount_eq_card_filter_and]

/-- **Coherent superposition action of Algorithm 1's intersection oracle**: acts linearly on any
superposition `∑ α(x, y) |x⟩ ⊗ |y⟩ ⊗ |0^m⟩` to compute `#₁(x ∩ y)` coherently in the counter
register. -/
theorem eval_intersectionLoopCircuit_superposition {N m : ℕ}
    (α : (Fin N → Bool) × (Fin N → Bool) → ℂ) :
    (intersectionLoopCircuit N m).eval
        (∑ p : (Fin N → Bool) × (Fin N → Bool),
          α p • ket (regState p.1 p.2 (fun _ ↦ false))) =
      ∑ p : (Fin N → Bool) × (Fin N → Bool),
        α p • ket (regState p.1 p.2 (natToBits m (intersectionCount p.1 p.2))) := by
  rw [map_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [map_smul, eval_intersectionLoopCircuit_ket, bitsToNat_false, zero_add]

/-- **Algorithm 1 statevector correctness**: starting from `|0^{2N + m}⟩`, Algorithm 1 prepares
the exact computational basis state `|x⟩ ⊗ |y⟩ ⊗ |natToBits m (#₁(x ∩ y))⟩`. -/
theorem run_intersectionCircuit {N : ℕ} (x y : Fin N → Bool) (m : ℕ) :
    (intersectionCircuit x y m).run (fun _ ↦ false) =
      ket (regState x y (natToBits m (intersectionCount x y))) := by
  rw [Circuit.run, intersectionCircuit, Circuit.eval_append, ← Circuit.run, run_prepareCircuit,
    eval_intersectionLoopCircuit_ket, bitsToNat_false, zero_add]

/-- **Algorithm 1 measurement probability (general width `m`)**: whenever `#₁(x ∩ y) < 2 ^ m`,
measuring the counter register `Q_a` after Algorithm 1 returns an outcome `a` with probability `1`
if `bitsToNat a = #₁(x ∩ y)` and `0` otherwise. -/
theorem counterMeasureProb_intersectionCircuit_of_lt {N m : ℕ} (x y : Fin N → Bool)
    (hm : intersectionCount x y < 2 ^ m) (a : Fin m → Bool) :
    counterMeasureProb ((intersectionCircuit x y m).run (fun _ ↦ false)) a =
      if bitsToNat a = intersectionCount x y then 1 else 0 := by
  rw [run_intersectionCircuit, counterMeasureProb_ket_regState]
  exact if_congr (eq_comm.trans (bitsToNat_eq_iff_eq_natToBits hm a).symm) rfl rfl

/-- **Algorithm 1 measurement probability (canonical width `m = ⌊log₂ N + 1⌋`)**: measuring `Q_a`
yields the binary encoding of `#₁(x ∩ y)` with certainty (probability `1`). -/
theorem counterMeasureProb_intersectionCircuit {N : ℕ} (x y : Fin N → Bool)
    (a : Fin (counterBits N) → Bool) :
    counterMeasureProb ((intersectionCircuit x y (counterBits N)).run (fun _ ↦ false)) a =
      if bitsToNat a = intersectionCount x y then 1 else 0 :=
  counterMeasureProb_intersectionCircuit_of_lt x y
    (intersectionCount_lt_two_pow_counterBits x y) a

/-- **Algorithm 1 marginal measurement distribution**: measuring register `Q_a` yields the point
mass `PMF.pure (natToBits (counterBits N) (#₁(x ∩ y)))`. -/
theorem counterMeasurePMF_intersectionCircuit {N : ℕ} (x y : Fin N → Bool) :
    counterMeasurePMF (intersectionCircuit x y (counterBits N)) (fun _ ↦ false) =
      PMF.pure (natToBits (counterBits N) (intersectionCount x y)) :=
  counterMeasurePMF_eq_pure (run_intersectionCircuit x y (counterBits N))

/-- Exact gate count of Algorithm 1's controlled-increment loop: `N * m` multi-controlled NOT
gates. -/
theorem intersectionLoopCircuit_length (N m : ℕ) :
    (intersectionLoopCircuit N m).length = N * m := by
  simp [intersectionLoopCircuit, intersectionStepCircuit, List.length_flatMap]

/-- Exact total gate count of Algorithm 1: `#₁(x) + #₁(y) + N * m`. -/
theorem intersectionCircuit_length {N : ℕ} (x y : Fin N → Bool) (m : ℕ) :
    (intersectionCircuit x y m).length = (support x).card + (support y).card + N * m := by
  rw [intersectionCircuit, List.length_append, prepareCircuit_length,
    intersectionLoopCircuit_length]

/-! ### Algorithm 2: Quantum circuit for `#₁(x ∪ y)` -/

/-- Step 5 of Algorithm 2: for `i = 0, …, N - 1`, applies CNOT with control `x_i` and target
`y_i`, transforming `|x⟩ ⊗ |y⟩ ⊗ |b⟩` into `|x⟩ ⊗ |y ⊕ x⟩ ⊗ |b⟩`. -/
noncomputable def cnotXYLayer (N m : ℕ) : Circuit (2 * N + m) :=
  (List.finRange N).map fun i ↦
    placedCnot (xWire N m i) (yWire N m i) (xWire_ne_yWire N m i i)

private theorem eval_cnotXYList_ket {N m : ℕ} (l : List (Fin N)) (hl : l.Nodup)
    (x y : Fin N → Bool) (b : Fin m → Bool) :
    Circuit.eval (l.map fun i ↦ placedCnot (xWire N m i) (yWire N m i) (xWire_ne_yWire N m i i))
        (ket (regState x y b)) =
      ket (regState x (fun i ↦ if i ∈ l then y i ^^ x i else y i) b) := by
  induction l generalizing y with
  | nil =>
    simp
  | cons i ls ih =>
    obtain ⟨hi, hls⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, Circuit.eval_cons, eval_placedCnot_ket, regState_xWire, regState_yWire,
      update_regState_yWire, ih hls]
    congr 2
    funext j
    by_cases hj : j = i
    · subst hj
      simp [hi]
    · simp [hj]

/-- **Step 5 of Algorithm 2**: `cnotXYLayer N m` maps `|x⟩ ⊗ |y⟩ ⊗ |b⟩` to
`|x⟩ ⊗ |y ⊕ x⟩ ⊗ |b⟩`. -/
theorem eval_cnotXYLayer_ket {N m : ℕ} (x y : Fin N → Bool) (b : Fin m → Bool) :
    (cnotXYLayer N m).eval (ket (regState x y b)) =
      ket (regState x (fun i ↦ y i ^^ x i) b) := by
  rw [cnotXYLayer, eval_cnotXYList_ket (List.finRange N) (List.nodup_finRange N)]
  congr 2
  funext i
  simp

/-- Explicit four-case CNOT truth table of Algorithm 2 Step 5 (`paper.md`, Section 2):
applying `cnotXYLayer 1 m` maps `(x₀, y₀) = (0, 0) ↦ y₀' = 0`, `(0, 1) ↦ 1`, `(1, 0) ↦ 1`,
and `(1, 1) ↦ 0`. -/
theorem cnotXY_truth_table {m : ℕ} (b : Fin m → Bool) :
    (cnotXYLayer 1 m).eval (ket (regState ![false] ![false] b)) =
        ket (regState ![false] ![false] b) ∧
      (cnotXYLayer 1 m).eval (ket (regState ![false] ![true] b)) =
        ket (regState ![false] ![true] b) ∧
      (cnotXYLayer 1 m).eval (ket (regState ![true] ![false] b)) =
        ket (regState ![true] ![true] b) ∧
      (cnotXYLayer 1 m).eval (ket (regState ![true] ![true] b)) =
        ket (regState ![true] ![false] b) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [eval_cnotXYLayer_ket]; congr 2; funext i; fin_cases i; decide)

/-- Single external control wire `[y_i]` for coordinate `i` in Step 7 of Algorithm 2. -/
def yCtrlWire (N m : ℕ) (i : Fin N) : Fin 1 ↪ Fin (2 * N + m) where
  toFun _ := yWire N m i
  inj' a b _ := Subsingleton.elim a b

theorem yCtrlWire_apply (N m : ℕ) (i : Fin N) (c : Fin 1) : yCtrlWire N m i c = yWire N m i := by
  rfl

theorem yCtrlWire_disj (N m : ℕ) (i : Fin N) (c : Fin 1) (r : Fin m) :
    yCtrlWire N m i c ≠ cWire N m r :=
  yWire_ne_cWire N m i r

/-- Inner `j`-loop of Algorithm 2 Step 7 for coordinate `i`: increments counter register `Q_b` by
`1` (mod `2 ^ m`) iff `y_i = 1`. -/
noncomputable def yCountStepCircuit (N m : ℕ) (i : Fin N) : Circuit (2 * N + m) :=
  ctrlIncCircuit (yCtrlWire N m i) (yCtrlWire_disj N m i)

/-- The least-significant-bit gate (`k = 0`) of Algorithm 2 Step 7's inner loop is a CNOT gate
(`Cslib.Quantum.Gate.cnot`) controlled on `y_i`. -/
theorem yCountStepCircuit_lsb_gate (N m : ℕ) (hm : 0 < m) (i : Fin N) :
    (⟨(incStepGate (yCtrlWire N m i) (yCtrlWire_disj N m i) ⟨0, hm⟩).arity,
      (incStepGate (yCtrlWire N m i) (yCtrlWire_disj N m i) ⟨0, hm⟩).gate⟩ :
      Σ d, Gate d) = ⟨2, Gate.cnot⟩ := by
  rw [incStepGate_gate]
  simpa using congrArg (fun g ↦ (⟨2, g⟩ : Σ d, Gate d)) multiControlledNot_one

/-- Outer `i`-loop of Algorithm 2 Step 7: increments `Q_b` for each `i = 0, …, N - 1` with
`y_i = 1`. -/
noncomputable def yCountLoopCircuit (N m : ℕ) : Circuit (2 * N + m) :=
  (List.finRange N).flatMap (yCountStepCircuit N m)

/-- Single coordinate step of Algorithm 2 Step 7: increments the encoded counter by `1`
(mod `2 ^ m`) iff `y i = true`. -/
theorem eval_yCountStepCircuit_natToBits {N m : ℕ} (i : Fin N)
    (x y : Fin N → Bool) (v : ℕ) :
    (yCountStepCircuit N m i).eval (ket (regState x y (natToBits m v))) =
      ket (regState x y (natToBits m (v + if y i then 1 else 0))) := by
  rw [yCountStepCircuit, eval_ctrlIncCircuit_natToBits]
  have hcond : (∀ c : Fin 1, regState x y (natToBits m v) (yCtrlWire N m i c) = true) ↔
      y i = true := by
    simp [yCtrlWire_apply]
  congr 3
  by_cases h : y i = true
  · simp [hcond.mpr h, h]
  · simp [show ¬(∀ c : Fin 1, regState x y (natToBits m v) (yCtrlWire N m i c) = true) from
      fun hc ↦ h (hcond.mp hc), h]

private theorem eval_yCountList_natToBits {N m : ℕ} (l : List (Fin N))
    (x y : Fin N → Bool) (v : ℕ) :
    Circuit.eval (l.flatMap (yCountStepCircuit N m)) (ket (regState x y (natToBits m v))) =
      ket (regState x y (natToBits m (v + l.countP y))) := by
  induction l generalizing v with
  | nil =>
    simp
  | cons i ls ih =>
    rw [List.flatMap_cons, Circuit.eval_append, eval_yCountStepCircuit_natToBits, ih,
      List.countP_cons]
    congr 3
    cases y i <;> simp; omega

/-- **Step 7 of Algorithm 2**: `yCountLoopCircuit N m` adds `#₁(y)` modulo `2 ^ m` into the
counter register while leaving `Q_x` and `Q_y` unchanged. -/
theorem eval_yCountLoopCircuit_ket {N m : ℕ} (x y : Fin N → Bool) (b : Fin m → Bool) :
    (yCountLoopCircuit N m).eval (ket (regState x y b)) =
      ket (regState x y (natToBits m (bitsToNat b + (support y).card))) := by
  have h := eval_yCountList_natToBits (m := m) (List.finRange N) x y (bitsToNat b)
  rw [natToBits_bitsToNat] at h
  rw [yCountLoopCircuit, h, countP_finRange_eq_card_filter]
  congr 5
  ext i
  simp

/-- Unitary core of Algorithm 2: executes the intersection loop, the `x → y` CNOT layer, and the
`y`-controlled counter loop. Independent of the inputs `(x, y)`. -/
noncomputable def unionOracleCircuit (N m : ℕ) : Circuit (2 * N + m) :=
  intersectionLoopCircuit N m ++ cnotXYLayer N m ++ yCountLoopCircuit N m

/-- **Algorithm 2 (`Union(x, y, b)`)**: prepares `|x⟩ ⊗ |y⟩ ⊗ |0^m⟩`, runs Algorithm 1's
intersection counter into `Q_b`, applies `CNOT(x_i, y_i)`, and runs the `y`-controlled increment
loop into `Q_b`. -/
noncomputable def unionCircuit {N : ℕ} (x y : Fin N → Bool) (m : ℕ) : Circuit (2 * N + m) :=
  prepareCircuit x y m ++ unionOracleCircuit N m

/-- Algorithm 2 literally composes Algorithm 1 with `cnotXYLayer` and `yCountLoopCircuit`. -/
theorem unionCircuit_eq_intersectionCircuit_append {N : ℕ} (x y : Fin N → Bool) (m : ℕ) :
    unionCircuit x y m =
      intersectionCircuit x y m ++ cnotXYLayer N m ++ yCountLoopCircuit N m := by
  simp [unionCircuit, unionOracleCircuit, intersectionCircuit, List.append_assoc]

/-- **Unitary action of Algorithm 2's union oracle**: on any computational basis state
`|x⟩ ⊗ |y⟩ ⊗ |b⟩`, it leaves `|x⟩` unchanged, transforms `|y⟩` to `|y ⊕ x⟩`, and adds
`#₁(x ∪ y) = #₁(x ∩ y) + #₁(x ⊕ y)` modulo `2 ^ m` into the counter register `Q_b`. -/
theorem eval_unionOracleCircuit_ket {N m : ℕ} (x y : Fin N → Bool) (b : Fin m → Bool) :
    (unionOracleCircuit N m).eval (ket (regState x y b)) =
      ket (regState x (fun i ↦ y i ^^ x i)
        (natToBits m (bitsToNat b + unionCount x y))) := by
  rw [unionOracleCircuit, Circuit.eval_append, Circuit.eval_append,
    eval_intersectionLoopCircuit_ket, eval_cnotXYLayer_ket, eval_yCountLoopCircuit_ket,
    bitsToNat_natToBits]
  rw [← natToBits_mod_two_pow, Nat.mod_add_mod, natToBits_mod_two_pow]
  rw [← xorCount_eq_card_support_xor, add_assoc, ← unionCount_eq_intersectionCount_add_xorCount]

/-- **Coherent superposition action of Algorithm 2's union oracle**: acts linearly on any input
superposition `∑ α(x, y) |x⟩ ⊗ |y⟩ ⊗ |0^m⟩` to compute `#₁(x ∪ y)` coherently in `Q_b`. -/
theorem eval_unionOracleCircuit_superposition {N m : ℕ}
    (α : (Fin N → Bool) × (Fin N → Bool) → ℂ) :
    (unionOracleCircuit N m).eval
        (∑ p : (Fin N → Bool) × (Fin N → Bool),
          α p • ket (regState p.1 p.2 (fun _ ↦ false))) =
      ∑ p : (Fin N → Bool) × (Fin N → Bool),
        α p • ket (regState p.1 (fun i ↦ p.2 i ^^ p.1 i)
          (natToBits m (unionCount p.1 p.2))) := by
  rw [map_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [map_smul, eval_unionOracleCircuit_ket, bitsToNat_false, zero_add]

/-- **Algorithm 2 statevector correctness**: starting from `|0^{2N + m}⟩`, Algorithm 2 prepares
the exact computational basis state `|x⟩ ⊗ |y ⊕ x⟩ ⊗ |natToBits m (#₁(x ∪ y))⟩`. -/
theorem run_unionCircuit {N : ℕ} (x y : Fin N → Bool) (m : ℕ) :
    (unionCircuit x y m).run (fun _ ↦ false) =
      ket (regState x (fun i ↦ y i ^^ x i) (natToBits m (unionCount x y))) := by
  rw [Circuit.run, unionCircuit, Circuit.eval_append, ← Circuit.run, run_prepareCircuit,
    eval_unionOracleCircuit_ket, bitsToNat_false, zero_add]

/-- **Algorithm 2 measurement probability (general width `m`)**: whenever `#₁(x ∪ y) < 2 ^ m`,
measuring register `Q_b` after Algorithm 2 returns an outcome `b` with probability `1` if
`bitsToNat b = #₁(x ∪ y)` and `0` otherwise. -/
theorem counterMeasureProb_unionCircuit_of_lt {N m : ℕ} (x y : Fin N → Bool)
    (hm : unionCount x y < 2 ^ m) (b : Fin m → Bool) :
    counterMeasureProb ((unionCircuit x y m).run (fun _ ↦ false)) b =
      if bitsToNat b = unionCount x y then 1 else 0 := by
  rw [run_unionCircuit, counterMeasureProb_ket_regState]
  exact if_congr (eq_comm.trans (bitsToNat_eq_iff_eq_natToBits hm b).symm) rfl rfl

/-- **Algorithm 2 measurement probability (canonical width `m = ⌊log₂ N + 1⌋`)**: measuring `Q_b`
yields the binary encoding of `#₁(x ∪ y)` with certainty (probability `1`). -/
theorem counterMeasureProb_unionCircuit {N : ℕ} (x y : Fin N → Bool)
    (b : Fin (counterBits N) → Bool) :
    counterMeasureProb ((unionCircuit x y (counterBits N)).run (fun _ ↦ false)) b =
      if bitsToNat b = unionCount x y then 1 else 0 :=
  counterMeasureProb_unionCircuit_of_lt x y (unionCount_lt_two_pow_counterBits x y) b

/-- **Algorithm 2 marginal measurement distribution**: measuring register `Q_b` yields the point
mass `PMF.pure (natToBits (counterBits N) (#₁(x ∪ y)))`. -/
theorem counterMeasurePMF_unionCircuit {N : ℕ} (x y : Fin N → Bool) :
    counterMeasurePMF (unionCircuit x y (counterBits N)) (fun _ ↦ false) =
      PMF.pure (natToBits (counterBits N) (unionCount x y)) :=
  counterMeasurePMF_eq_pure (run_unionCircuit x y (counterBits N))

/-- Exact gate count of `cnotXYLayer N m`: `N` CNOT gates. -/
theorem cnotXYLayer_length (N m : ℕ) : (cnotXYLayer N m).length = N := by
  simp [cnotXYLayer]

/-- Exact gate count of `yCountLoopCircuit N m`: `N * m` controlled NOT gates. -/
theorem yCountLoopCircuit_length (N m : ℕ) : (yCountLoopCircuit N m).length = N * m := by
  simp [yCountLoopCircuit, yCountStepCircuit, List.length_flatMap]

/-- Exact gate count of Algorithm 2's unitary union oracle: `2 * N * m + N` gates. -/
theorem unionOracleCircuit_length (N m : ℕ) :
    (unionOracleCircuit N m).length = 2 * N * m + N := by
  rw [unionOracleCircuit, List.length_append, List.length_append,
    intersectionLoopCircuit_length, cnotXYLayer_length, yCountLoopCircuit_length]
  ring

/-- Exact total gate count of Algorithm 2: `#₁(x) + #₁(y) + 2 * N * m + N` gates. -/
theorem unionCircuit_length {N : ℕ} (x y : Fin N → Bool) (m : ℕ) :
    (unionCircuit x y m).length = (support x).card + (support y).card + 2 * N * m + N := by
  rw [unionCircuit, List.length_append, prepareCircuit_length, unionOracleCircuit_length]
  ring

/-! ### Main Theorem (Equation (8)): Quantum Jaccard Similarity -/

/-- **Equation (8) (Quantum Jaccard Similarity)**: for any binary vectors `x, y : Fin N → Bool`
with nonempty union (`0 < unionCount x y`), any bit strings `a, b : Fin (counterBits N) → Bool`
measured with probability `1` from Algorithm 1 and Algorithm 2 respectively decode to
`a = #₁(x ∩ y)`, `b = #₁(x ∪ y)`, and satisfy `a / b = jaccardSimilarity x y`
(`= Cslib.Probability.jaccard (support x) (support y)`). -/
theorem quantum_jaccard_similarity_eq {N : ℕ} {x y : Fin N → Bool} (hpos : 0 < unionCount x y)
    {a b : Fin (counterBits N) → Bool}
    (ha : counterMeasureProb ((intersectionCircuit x y (counterBits N)).run (fun _ ↦ false)) a = 1)
    (hb : counterMeasureProb ((unionCircuit x y (counterBits N)).run (fun _ ↦ false)) b = 1) :
    bitsToNat a = intersectionCount x y ∧
      bitsToNat b = unionCount x y ∧
      (bitsToNat a : ℚ) / (bitsToNat b : ℚ) = jaccardSimilarity x y := by
  rw [counterMeasureProb_intersectionCircuit] at ha
  rw [counterMeasureProb_unionCircuit] at hb
  have ha' : bitsToNat a = intersectionCount x y := by
    by_contra hne
    simp [hne] at ha
  have hb' : bitsToNat b = unionCount x y := by
    by_contra hne
    simp [hne] at hb
  refine ⟨ha', hb', ?_⟩
  rw [ha', hb', jaccardSimilarity_eq_div hpos]

/-- **Existence and uniqueness of deterministic quantum Jaccard outcomes**: for any binary
vectors `x, y : Fin N → Bool` with `0 < unionCount x y`, Algorithms 1 and 2 with canonical
register width `m = ⌊log₂ N + 1⌋` admit unique probability-`1` counter measurement outcomes
`a, b : Fin (counterBits N) → Bool`, whose decoded ratio equals `jaccardSimilarity x y`. -/
theorem existsUnique_quantum_jaccard_outcomes {N : ℕ} {x y : Fin N → Bool}
    (hpos : 0 < unionCount x y) :
    (∃! a : Fin (counterBits N) → Bool,
      counterMeasureProb ((intersectionCircuit x y (counterBits N)).run (fun _ ↦ false)) a = 1) ∧
    (∃! b : Fin (counterBits N) → Bool,
      counterMeasureProb ((unionCircuit x y (counterBits N)).run (fun _ ↦ false)) b = 1) ∧
    ∀ a b : Fin (counterBits N) → Bool,
      counterMeasureProb ((intersectionCircuit x y (counterBits N)).run (fun _ ↦ false)) a = 1 →
      counterMeasureProb ((unionCircuit x y (counterBits N)).run (fun _ ↦ false)) b = 1 →
      (bitsToNat a : ℚ) / (bitsToNat b : ℚ) = jaccardSimilarity x y := by
  refine ⟨⟨natToBits (counterBits N) (intersectionCount x y), ?_, ?_⟩,
    ⟨natToBits (counterBits N) (unionCount x y), ?_, ?_⟩, fun a b ha hb ↦
      (quantum_jaccard_similarity_eq hpos ha hb).2.2⟩
  · dsimp only
    rw [counterMeasureProb_intersectionCircuit,
      bitsToNat_natToBits_of_lt (intersectionCount_lt_two_pow_counterBits x y)]
    simp
  · intro a ha
    rw [counterMeasureProb_intersectionCircuit] at ha
    have hval : bitsToNat a = intersectionCount x y := by
      by_contra hne
      simp [hne] at ha
    exact (bitsToNat_eq_iff_eq_natToBits (intersectionCount_lt_two_pow_counterBits x y) a).mp hval
  · dsimp only
    rw [counterMeasureProb_unionCircuit,
      bitsToNat_natToBits_of_lt (unionCount_lt_two_pow_counterBits x y)]
    simp
  · intro b hb
    rw [counterMeasureProb_unionCircuit] at hb
    have hval : bitsToNat b = unionCount x y := by
      by_contra hne
      simp [hne] at hb
    exact (bitsToNat_eq_iff_eq_natToBits (unionCount_lt_two_pow_counterBits x y) b).mp hval

end Papers.arxiv_2408_08940
