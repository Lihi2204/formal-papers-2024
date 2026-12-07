# Quantum Algorithm for Jaccard Similarity (`arXiv:2408.08940`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the quantum circuit algorithms for Jaccard similarity
from Varun Puram, Ruthvik Rao Bobbili, and Johnson P Thomas, *Quantum Algorithm for Jaccard
Similarity* (`arXiv:2408.08940`), proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Quantum Algorithm for Jaccard Similarity*
- **Author(s)**: Varun Puram, Ruthvik Rao Bobbili, Johnson P Thomas
- **Copyright**: Copyright © 2024 Varun Puram, Ruthvik Rao Bobbili, Johnson P Thomas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.08940 (`arXiv:2408.08940v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Given two binary vectors $\vec{x}, \vec{y} \in \{0, 1\}^N$ with nonempty union
$\#_{1\text{'s}}(\vec{x} \cup \vec{y}) > 0$, their classical Jaccard similarity is
$$J(\vec{x}, \vec{y}) = \frac{\#_{1\text{'s}}(\vec{x} \cap \vec{y})}{\#_{1\text{'s}}(\vec{x} \cup \vec{y})}.$$
The paper constructs two reversible quantum circuits on $2N + m$ qubits, where
$m = \lfloor \log_2 N + 1 \rfloor$, over three registers
$Q_x^{\otimes N} \otimes Q_y^{\otimes N} \otimes Q_a^{\otimes m}$ (respectively $Q_b^{\otimes m}$):

1. **Algorithm 1 (`Intersection`)** prepares $|x\rangle \otimes |y\rangle \otimes |0^m\rangle$
   with single-qubit $X$ gates and applies a descending-order cascade of multi-controlled NOT
   gates controlled on $[x_i, y_i, a_0, \dots, a_{k-1}]$ targeting $a_k$ for each coordinate $i$.
   Measuring register $Q_a$ yields the binary encoding of $a = \#_{1\text{'s}}(\vec{x} \cap \vec{y})$
   with probability $1$.
2. **Algorithm 2 (`Union`)** runs Algorithm 1 into $Q_b$, applies a bitwise $\mathrm{CNOT}(x_i, y_i)$
   layer mapping $|y\rangle \mapsto |y \oplus x\rangle$, and applies a descending-order cascade of
   multi-controlled NOT gates controlled on $[y_i, b_0, \dots, b_{k-1}]$ targeting $b_k$.
   Because $\#_{1\text{'s}}(\vec{x} \cup \vec{y}) = \#_{1\text{'s}}(\vec{x} \cap \vec{y}) +
   \#_{1\text{'s}}(\vec{x} \oplus \vec{y})$, measuring register $Q_b$ yields the binary encoding of
   $b = \#_{1\text{'s}}(\vec{x} \cup \vec{y})$ with probability $1$, and the ratio $a / b$ equals
   $J(\vec{x}, \vec{y})$.

All mathematical statements, unitary statevector transitions, exact measurement probability
distributions, coherent superposition actions, gate counts, and both worked examples from the
paper are formally proved under standard Lean axioms. Empirical 1024-shot simulator histograms on
IBM Quantum Composer (Figures 3–4) are represented mathematically by exact probability-`1`
computational-basis measurement theorems for the corresponding circuits.

## Module Structure

- `Papers/arxiv_2408_08940.lean`: root export module.
- `Papers/arxiv_2408_08940/Defs.lean`: supports, intersection/union/XOR counts, classical
  Jaccard similarity (via `Cslib.Probability.jaccard`), canonical register width
  `counterBits N = Nat.log 2 N + 1 = ⌊log₂ N + 1⌋`, unsigned binary encoding/decoding, and the
  modulo-`2 ^ m` carry-chain increment theorem.
- `Papers/arxiv_2408_08940/Gates.lean`: arbitrary-arity multi-controlled NOT unitary gates
  `C^k X` generalizing `Cslib.Quantum.Gate.not`, `Gate.cnot`, and `Gate.toffoli`; three-register
  layout `Q_x^{⊗ N} ⊗ Q_y^{⊗ N} ⊗ Q_a^{⊗ m}` and tensor-product factorization; counter-register
  measurement probabilities and marginal PMFs; reusable descending-order controlled binary
  incrementer `ctrlIncCircuit`.
- `Papers/arxiv_2408_08940/Algorithms.lean`: state-preparation layer, Algorithm 1 (`intersectionCircuit`),
  Algorithm 2 (`unionCircuit`), coherent superposition linearity theorems, exact gate counts, and
  the main quantum Jaccard similarity theorems.
- `Papers/arxiv_2408_08940/Examples.lean`: verification of the `N = 12` Methodology example
  (Equations (2)–(3)), the `N = 4, m = 3` Results example (Figures 1–4, including intermediate
  post-CNOT and first-increment states), and an intended-domain joint non-vacuity witness.

## Main Results

| Source item (`paper.md`) | Lean declaration (`Papers.arxiv_2408_08940.*`) |
| :--- | :--- |
| Eq. (1): Classical Jaccard similarity | `jaccardSimilarity`, `jaccardSimilarity_eq_div` |
| Eqs. (2)–(3): Methodology example (`N = 12`) | `example1_classical_jaccard`, `example1_quantum_circuits` |
| Eqs. (4), (6): Three-register state `\|x⟩ ⊗ \|y⟩ ⊗ \|a⟩` | `regState`, `ket_regState_apply` |
| Eqs. (5), (7): Binary decoding & `m = ⌊log₂ N + 1⌋` | `counterBits`, `counterBits_eq_floor_log`, `lt_two_pow_counterBits`, `bitsToNat`, `bitsToNat_incBits` |
| Algorithm 1 (`Intersection`) statevector & measurement | `intersectionCircuit`, `run_intersectionCircuit`, `counterMeasureProb_intersectionCircuit`, `counterMeasurePMF_intersectionCircuit` |
| Algorithm 1 superposition oracle & gate count | `eval_intersectionLoopCircuit_ket`, `eval_intersectionLoopCircuit_superposition`, `intersectionCircuit_length` |
| Algorithm 2 Step 5 CNOT layer & truth table | `cnotXYLayer`, `eval_cnotXYLayer_ket`, `cnotXY_truth_table` |
| Algorithm 2 (`Union`) statevector & measurement | `unionCircuit`, `run_unionCircuit`, `counterMeasureProb_unionCircuit`, `counterMeasurePMF_unionCircuit` |
| Algorithm 2 superposition oracle & gate count | `eval_unionOracleCircuit_ket`, `eval_unionOracleCircuit_superposition`, `unionCircuit_length` |
| Eq. (8): Quantum Jaccard similarity `J(x, y) = a / b` | `quantum_jaccard_similarity_eq`, `existsUnique_quantum_jaccard_outcomes` |
| Results (Figures 1–4): `N = 4, m = 3` circuit trace & outputs | `counterBits_four`, `example2_algorithm1_output`, `example2_algorithm2_intermediate_trace`, `example2_algorithm2_output`, `example2_jaccard` |
| Joint non-vacuity witness | `quantum_jaccard_nonvacuity_witness` |

## Upstream Reuse

- `CslibFrontier.Computability.Circuit.Quantum.Basic`: `Cslib.Quantum.Qubits`, `Gate`,
  `PlacedGate`, `Circuit`, `Circuit.eval`, `Circuit.run`, `Circuit.measure`, `Gate.ofInvolutive`,
  `Gate.not`, `Gate.cnot`, `Gate.toffoli`.
- `CslibFrontier.Computability.Circuit.Quantum.Parallel`: `Cslib.Quantum.blockEmb`.
- `CslibFrontier.Computability.Circuit.Quantum.Code`: `Cslib.Quantum.PlacedGate.eval_ofPerm_ket_of_update`.
- `CslibFrontier.Foundations.Quantum.Measurement`: `Cslib.Quantum.ket`, `measureProb`.
- `CslibFrontier.Probability.LocalitySensitiveHash.MinHash`: `Cslib.Probability.jaccard` and its
  core properties (`jaccard_eq_div`, `jaccard_comm`, `jaccard_self`, `jaccard_nonneg`,
  `jaccard_le_one`, `jaccard_eq_one_iff`).

## Formalization Notes

- **Logarithm base and minimal counter width**: In Equation (5), `m = ⌊log N + 1⌋` denotes the
  base-2 logarithm (confirmed by `N = 4 ↦ m = 3` in the Results section). We formalize this as
  `counterBits N = Nat.log 2 N + 1`, prove `(counterBits N : ℤ) = ⌊Real.logb 2 (N : ℝ) + 1⌋` for
  all `N > 0`, and prove `N < 2 ^ counterBits N` (so no overflow occurs for any count in
  `{0, …, N}`).
- **Counter register indexing**: The text allocates `m`-qubit counter registers `Q_a^{⊗ m}` and
  `Q_b^{⊗ m}` (illustrated as `a_[3]` and `b_[3]` with qubits `a₀, a₁, a₂` and `b₀, b₁, b₂` in
  the Results section for `N = 4, m = 3`), while Equation (5) and the pseudocode loops of
  Algorithms 1 and 2 write indices `a_m, …, a_0` and `j = 0 to m` (and Algorithm 2's pseudocode
  refers to the third register by both `a` and `b`). Following the `m`-qubit register allocation
  and worked circuits in the Results section, we index the `m` counter qubits by `0, …, m - 1`
  with the inner loop targeting bits `m - 1, m - 2, …, 0` in descending order, and Algorithm 2
  targeting the third register `Q_b`. The circuit semantics are also proved for arbitrary counter
  width `m` modulo `2 ^ m` (with exact equality whenever the count is `< 2 ^ m`), covering both
  widths `m` and `m + 1`.
- **Nonempty union guard**: Equations (1) and (8) express `J(x, y)` as the quotient
  `#₁(x ∩ y) / #₁(x ∪ y)`. To avoid division by zero when `x = y = 0`, the quotient theorems
  require `0 < unionCount x y` (equivalently `(support x ∪ support y).Nonempty`), while
  `jaccardSimilarity` delegates to `Cslib.Probability.jaccard`, which assigns `1` when both
  supports are empty.
