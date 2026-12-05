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

public import Papers.arxiv_2408_08940.Algorithms
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Worked Examples and Joint Non-Vacuity Witnesses

Formally verifies both worked examples from Varun Puram, Ruthvik Rao Bobbili, and Johnson P
Thomas, *Quantum Algorithm for Jaccard Similarity* (`arXiv:2408.08940`), together with a concrete
intended-domain joint non-vacuity witness for the headline quantum Jaccard similarity theorem:

1. **Methodology Example (Equations (2)–(3))**: `x = 100011011100`, `y = 110011100100` (`N = 12`,
   `m = 4`), giving `#₁(x ∩ y) = 4`, `#₁(x ∪ y) = 8`, and `J(x, y) = 4 / 8 = 1 / 2`.
2. **Results Example (Figures 1–4)**: `x = 1010`, `y = 1101` (`N = 4`, `m = ⌊log₂ 4 + 1⌋ = 3`),
   giving Algorithm 1 readout `a = 001` (`1`), Algorithm 2 post-CNOT register `y' = (y₀'…y₃') =
   1110`, first-iteration counter `010` (`2`), final Algorithm 2 readout `b = 100` (`4`), and
   `J(x, y) = 1 / 4`.

Conventions match Equations (4)–(7): a binary string written `x_{N-1} ⋯ x_0` has least significant
coordinate at index `0` and most significant coordinate at index `N - 1`.

## Main results

* `Papers.arxiv_2408_08940.example1_classical_jaccard`: Equations (2)–(3),
  `#₁(x ∩ y) = 4`, `#₁(x ∪ y) = 8`, `J(x, y) = 1 / 2`.
* `Papers.arxiv_2408_08940.example1_quantum_circuits`: Algorithm 1 and 2 probability-`1`
  measurement outcomes for the `N = 12, m = 4` Methodology example.
* `Papers.arxiv_2408_08940.example2_algorithm1_output`,
  `Papers.arxiv_2408_08940.example2_algorithm2_output`,
  `Papers.arxiv_2408_08940.example2_jaccard`: exact verification of the `N = 4, m = 3`
  Results example (Figures 1–4), including the intermediate CNOT and first-increment states.
* `Papers.arxiv_2408_08940.quantum_jaccard_nonvacuity_witness`: non-degenerate intended-domain
  witness inhabiting all hypotheses of `quantum_jaccard_similarity_eq` and
  `existsUnique_quantum_jaccard_outcomes`.
-/

public section

namespace Papers.arxiv_2408_08940

open Cslib.Quantum

/-! ### Example 1: Methodology (`N = 12`, Equations (2)–(3)) -/

/-- Binary vector `x = 100011011100` from the Methodology example (Equations (2)–(3)), indexed
with `x 0` as the rightmost bit `x₀` and `x 11` as the leftmost bit `x₁₁`. -/
def example1X : Fin 12 → Bool :=
  ![false, false, true, true, true, false, true, true, false, false, false, true]

/-- Binary vector `y = 110011100100` from the Methodology example (Equations (2)–(3)), indexed
with `y 0` as the rightmost bit `y₀` and `y 11` as the leftmost bit `y₁₁`. -/
def example1Y : Fin 12 → Bool :=
  ![false, false, true, false, false, true, true, true, false, false, true, true]

/-- Canonical counter register width for `N = 12`: `m = ⌊log₂ 12 + 1⌋ = 4`. -/
theorem counterBits_twelve : counterBits 12 = 4 := by
  decide

/-- **Equations (2)–(3)**: for `x = 100011011100` and `y = 110011100100`, `#₁(x ∩ y) = 4`,
`#₁(x ∪ y) = 8`, and `J(x, y) = 4 / 8 = 1 / 2`. -/
theorem example1_classical_jaccard :
    intersectionCount example1X example1Y = 4 ∧
      unionCount example1X example1Y = 8 ∧
      jaccardSimilarity example1X example1Y = 1 / 2 := by
  have hinter : intersectionCount example1X example1Y = 4 := by
    rw [intersectionCount_eq_card_filter_and]
    decide
  have hunion : unionCount example1X example1Y = 8 := by
    rw [unionCount_eq_card_filter_or]
    decide
  refine ⟨hinter, hunion, ?_⟩
  rw [jaccardSimilarity_eq_div (by omega), hinter, hunion]
  norm_num

/-- Quantum Algorithms 1 and 2 on the `N = 12, m = 4` Methodology example measure `a = 0100` (`4`)
and `b = 1000` (`8`) with probability `1`. -/
theorem example1_quantum_circuits :
    counterMeasureProb ((intersectionCircuit example1X example1Y 4).run (fun _ ↦ false))
        ![false, false, true, false] = 1 ∧
      counterMeasureProb ((unionCircuit example1X example1Y 4).run (fun _ ↦ false))
        ![false, false, false, true] = 1 := by
  obtain ⟨hinter, hunion, _⟩ := example1_classical_jaccard
  have h4 : natToBits 4 4 = ![false, false, true, false] := by
    funext k; rw [natToBits_apply]; fin_cases k <;> decide
  have h8 : natToBits 4 8 = ![false, false, false, true] := by
    funext k; rw [natToBits_apply]; fin_cases k <;> decide
  have ha : bitsToNat ![false, false, true, false] = 4 := by
    rw [← h4, bitsToNat_natToBits_of_lt (by norm_num)]
  have hb : bitsToNat ![false, false, false, true] = 8 := by
    rw [← h8, bitsToNat_natToBits_of_lt (by norm_num)]
  constructor
  · rw [counterMeasureProb_intersectionCircuit_of_lt example1X example1Y (by omega), ha, hinter]
    simp
  · rw [counterMeasureProb_unionCircuit_of_lt example1X example1Y (by omega), hb, hunion]
    simp

/-! ### Example 2: Results (`N = 4`, `m = 3`, Figures 1–4) -/

/-- Binary vector `x = 1010` (`x₃ = 1, x₂ = 0, x₁ = 1, x₀ = 0`) from the Results section. -/
def example2X : Fin 4 → Bool :=
  ![false, true, false, true]

/-- Binary vector `y = 1101` (`y₃ = 1, y₂ = 1, y₁ = 0, y₀ = 1`) from the Results section. -/
def example2Y : Fin 4 → Bool :=
  ![true, false, true, true]

/-- Canonical counter register width for `N = 4`: `m = ⌊log₂ 4 + 1⌋ = 3` (Results section). -/
theorem counterBits_four : counterBits 4 = 3 := by
  decide

/-- Classical counts for the Results example: `#₁(x ∩ y) = 1` and `#₁(x ∪ y) = 4`. -/
theorem example2_counts :
    intersectionCount example2X example2Y = 1 ∧
      unionCount example2X example2Y = 4 := by
  constructor
  · rw [intersectionCount_eq_card_filter_and]
    decide
  · rw [unionCount_eq_card_filter_or]
    decide

/-- **Results, Figures 1 and 3 (Algorithm 1)**: for `x = 1010` and `y = 1101` (`N = 4, m = 3`),
Algorithm 1 ends in `|1010⟩ ⊗ |1101⟩ ⊗ |001⟩` and measures `a = 001` (`bitsToNat a = 1`) with
probability `1`. -/
theorem example2_algorithm1_output :
    (intersectionCircuit example2X example2Y 3).run (fun _ ↦ false) =
        ket (regState example2X example2Y ![true, false, false]) ∧
      bitsToNat ![true, false, false] = 1 ∧
      counterMeasureProb ((intersectionCircuit example2X example2Y 3).run (fun _ ↦ false))
        ![true, false, false] = 1 := by
  have hinter : intersectionCount example2X example2Y = 1 := example2_counts.1
  have hbits : natToBits 3 1 = ![true, false, false] := by
    funext k
    rw [natToBits_apply]
    fin_cases k <;> decide
  have hdec : bitsToNat ![true, false, false] = 1 := by
    rw [← hbits, bitsToNat_natToBits_of_lt (by norm_num)]
  refine ⟨?_, hdec, ?_⟩
  · rw [run_intersectionCircuit, hinter, hbits]
  · rw [counterMeasureProb_intersectionCircuit_of_lt example2X example2Y (by omega), hdec, hinter]
    simp

/-- **Results, Figure 2 intermediate trace**: after Algorithm 1 and the CNOT layer on `x = 1010`,
`y = 1101`, register `Q_y` holds `(y₀', y₁', y₂', y₃') = (1, 1, 1, 0)` and the first iteration
(`i = 0`) of Algorithm 2's Step 7 increments register `Q_b` from `001` (`1`) to `010` (`2`). -/
theorem example2_algorithm2_intermediate_trace :
    (intersectionCircuit example2X example2Y 3 ++ cnotXYLayer 4 3).run (fun _ ↦ false) =
        ket (regState example2X ![true, true, true, false] ![true, false, false]) ∧
      (intersectionCircuit example2X example2Y 3 ++ cnotXYLayer 4 3 ++
          yCountStepCircuit 4 3 0).run (fun _ ↦ false) =
        ket (regState example2X ![true, true, true, false] ![false, true, false]) := by
  have h1 := example2_algorithm1_output.1
  have hxor : (fun i : Fin 4 ↦ example2Y i ^^ example2X i) = ![true, true, true, false] := by
    funext i
    fin_cases i <;> decide
  have hmid : (intersectionCircuit example2X example2Y 3 ++ cnotXYLayer 4 3).run (fun _ ↦ false) =
      ket (regState example2X ![true, true, true, false] ![true, false, false]) := by
    rw [Circuit.run, Circuit.eval_append, ← Circuit.run, h1, eval_cnotXYLayer_ket, hxor]
  refine ⟨hmid, ?_⟩
  rw [Circuit.run, Circuit.eval_append, ← Circuit.run, hmid]
  have h1bits : ![true, false, false] = natToBits 3 1 := by
    funext k; rw [natToBits_apply]; fin_cases k <;> decide
  have h2bits : natToBits 3 2 = ![false, true, false] := by
    funext k; rw [natToBits_apply]; fin_cases k <;> decide
  rw [h1bits, eval_yCountStepCircuit_natToBits]
  simpa using congrArg (fun b ↦ ket (regState example2X ![true, true, true, false] b)) h2bits

/-- **Results, Figures 2 and 4 (Algorithm 2)**: for `x = 1010` and `y = 1101` (`N = 4, m = 3`),
Algorithm 2 ends in `|1010⟩ ⊗ |0111⟩ ⊗ |100⟩` and measures `b = 100` (`bitsToNat b = 4`) with
probability `1`. -/
theorem example2_algorithm2_output :
    (unionCircuit example2X example2Y 3).run (fun _ ↦ false) =
        ket (regState example2X ![true, true, true, false] ![false, false, true]) ∧
      bitsToNat ![false, false, true] = 4 ∧
      counterMeasureProb ((unionCircuit example2X example2Y 3).run (fun _ ↦ false))
        ![false, false, true] = 1 := by
  have hunion : unionCount example2X example2Y = 4 := example2_counts.2
  have hxor : (fun i : Fin 4 ↦ example2Y i ^^ example2X i) = ![true, true, true, false] := by
    funext i
    fin_cases i <;> decide
  have hbits : natToBits 3 4 = ![false, false, true] := by
    funext k
    rw [natToBits_apply]
    fin_cases k <;> decide
  have hdec : bitsToNat ![false, false, true] = 4 := by
    rw [← hbits, bitsToNat_natToBits_of_lt (by norm_num)]
  refine ⟨?_, hdec, ?_⟩
  · rw [run_unionCircuit, hunion, hxor, hbits]
  · rw [counterMeasureProb_unionCircuit_of_lt example2X example2Y (by omega), hdec, hunion]
    simp

/-- Jaccard similarity for the Results example: `J(1010, 1101) = 1 / 4`. -/
theorem example2_jaccard : jaccardSimilarity example2X example2Y = 1 / 4 := by
  obtain ⟨hinter, hunion⟩ := example2_counts
  rw [jaccardSimilarity_eq_div (by omega), hinter, hunion]
  norm_num

/-! ### Non-degenerate intended-domain joint non-vacuity witness -/

/-- **Intended-domain joint non-vacuity witness**: exhibits non-degenerate binary vectors
(`N = 4`, `0 < #₁(x ∩ y) < #₁(x ∪ y) = 4`, nontrivial `J(x, y) = 1 / 4 ∈ (0, 1)`) together with
probability-`1` counter measurement outcomes satisfying all hypotheses of
`quantum_jaccard_similarity_eq` and `existsUnique_quantum_jaccard_outcomes`. -/
theorem quantum_jaccard_nonvacuity_witness :
    ∃ (N : ℕ) (x y : Fin N → Bool) (a b : Fin (counterBits N) → Bool),
      0 < intersectionCount x y ∧
      intersectionCount x y < unionCount x y ∧
      counterMeasureProb ((intersectionCircuit x y (counterBits N)).run (fun _ ↦ false)) a = 1 ∧
      counterMeasureProb ((unionCircuit x y (counterBits N)).run (fun _ ↦ false)) b = 1 ∧
      (bitsToNat a : ℚ) / (bitsToNat b : ℚ) = jaccardSimilarity x y ∧
      jaccardSimilarity x y = 1 / 4 := by
  obtain ⟨hinter, hunion⟩ := example2_counts
  refine ⟨4, example2X, example2Y,
    natToBits (counterBits 4) (intersectionCount example2X example2Y),
    natToBits (counterBits 4) (unionCount example2X example2Y), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · rw [counterMeasureProb_intersectionCircuit,
      bitsToNat_natToBits_of_lt (intersectionCount_lt_two_pow_counterBits example2X example2Y)]
    simp
  · rw [counterMeasureProb_unionCircuit,
      bitsToNat_natToBits_of_lt (unionCount_lt_two_pow_counterBits example2X example2Y)]
    simp
  · rw [bitsToNat_natToBits_of_lt (intersectionCount_lt_two_pow_counterBits example2X example2Y),
      bitsToNat_natToBits_of_lt (unionCount_lt_two_pow_counterBits example2X example2Y),
      jaccardSimilarity_eq_div (by omega)]
  · exact example2_jaccard

end Papers.arxiv_2408_08940
