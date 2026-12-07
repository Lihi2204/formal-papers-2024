# A Quantum "Lifting Theorem" for Constructions of Pseudorandom Generators from Random Oracles (`arXiv:2401.14319`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A `sorry`-free Lean 4 formalization of Jonathan Katz and Benjamin Sela, *"A Quantum 'Lifting Theorem' for Constructions of Pseudorandom Generators from Random Oracles"* (`arXiv:2401.14319`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Both headline lifting theorems — Theorem 8 for deterministic classical-query PRGs (`Adv_{B,G}^{PRG} ≥ ε / 2`) and the Section 4.3 lifting theorem for `δ`-deterministic quantum-query PRGs (`Adv_{B,G}^{PRG} ≥ ε / 2 - δ`) — are proved in full with their exact stated advantage bounds, together with all supporting quantum preliminaries, transcript-finding lemmas, and classical simulation of pseudo-deterministic quantum oracle algorithms. Four localized technical discrepancies in intermediate lemmas/pseudocode of the source preprint are documented with compiling counterexample theorems and sharp repairs in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *A Quantum "Lifting Theorem" for Constructions of Pseudorandom Generators from Random Oracles*
- **Author(s)**: Jonathan Katz, Benjamin Sela
- **Copyright**: Copyright © 2024 Jonathan Katz, Benjamin Sela (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.14319 (`arXiv:2401.14319`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2401_14319` and reuse canonical carriers from `Cslib` (`Cslib.BitString`, `Cslib.Quantum.*`, `Cslib.Probability.PMF.*`) and `CslibFrontier` (`ValueState`, `valueOracle`, `addStep`, `runValue`, `querySlice`, `measureOut`, `traceDistance`, `pureState`, `rootFidelity`).

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2401_14319.lean` | Umbrella re-exporting all six submodules |
| `Papers/arxiv_2401_14319/Defs.lean` | Oracles, partial functions, `QuantumOracleAlg`, `IsDeltaDeterministic`, `DeltaEquiv`, `ClassicalQueryTree`/`ClassicalDetAlg`/`ClassicalRandAlg`, PRG games, and conditional distributions `O_g`, `O_{g,h}`, `T_g`, `T_{g,h}` |
| `Papers/arxiv_2401_14319/QuantumPrelims.lean` | Section 2.1: Lemmas 1–3 (`traceDistance_pureState_le`, `swapping_lemma`, `reprogramming_lemma`) and Lemma 2 counterexample |
| `Papers/arxiv_2401_14319/TranscriptFinder.lean` | Section 3.2: Lemma 4 (`heavyQuery_lemma`), repaired Algorithm 2 (`findTranscriptTree`), Lemma 5 (`findTranscript_spec`), literal-limit counterexample, and Lemma 6 (`reprogram_transcript_dist_eq`) |
| `Papers/arxiv_2401_14319/ClassicalLifting.lean` | Section 3.1–3.3: repaired Algorithm 1 (`classicalDistinguisherOfDelta`), `Rand`-game invariance, Lemma 7 (`main_lemma`), Theorem 8 (`lifting_theorem_classical_prg`), and literal Algorithm 1 counterexample |
| `Papers/arxiv_2401_14319/PseudoDeterministic.lean` | Section 4.1–4.2: repaired Lemma 9 (`exists_critical_set`) with Deutsch counterexample, repaired Algorithms `update`/`getPoint`/`simOracle`, repaired Lemmas 10–11 (`addingPoints_spec`, `oracle_simulation`, `simulate_pseudo_deterministic`), and floor/off-by-one counterexamples |
| `Papers/arxiv_2401_14319/QuantumLifting.lean` | Section 4.3: Lemma 12 (`classical_quantum_prg_advantage`), sharp coupling bound, quantum-PRG lifting theorem (`lifting_theorem_quantum_prg`), and non-degenerate intended-domain witnesses |

## Main Results

All line numbers refer to the compiled text of `main.tex` (`arXiv:2401.14319`, excluding `\ignore{...}` blocks).

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2401_14319.*`) | Notes |
| :--- | :--- | :--- |
| Lemma 1 (`lemma:measure`, L176–179) | `traceDistance_pureState_le` | Exact trace-distance bound `ε√(1 - ε²/4) ≤ ε` |
| Lemma 2 (`lemma:swapping`, L205–211) | `swapping_lemma` | Repaired sharp factor `2`; counterexample `swapping_lemma_literal_counterexample` |
| Lemma 3 (`lemma:repro1`, L216–231) | `reprogramming_lemma`, `reprogramming_quantumOracleAlg` | Exact `2 Q √ε` bound for 3-phase reprogramming |
| Definition (`\delta`-deterministic, L239–254) | `IsDeltaDetDist`, `IsDeltaDeterministic`, `DeltaEquiv` | Equivalent to `Pr[y' ≠ y] ≤ δ` (`isDeltaDetDist_iff_prob_ne_le`) |
| PRG games & advantage (L262–267) | `prgExp`, `randExp`, `prgAdvantage` | Exact `|Pr[PRG = 1] - Pr[Rand = 1]|` |
| Conditional distributions (L344–440) | `condOracle`, `condTranscript`, `oracleGivenOutput`, `transcriptGivenOutput` | Exact `O_{g,h}`, `T_{g,h}`, `O_g`, `T_g` |
| Algorithm 1 (`alg:B`, L459–473) | `classicalDistinguisherOfDelta` | Repaired resampling fallback; counterexample `algB_literal_rand_counterexample` |
| Algorithm 2 (`alg:findTranscript`, L476–492) | `findTranscriptTree` | Repaired `x ∉ dom h` guard, pre-check, and limit `⌊Q_G / δ²⌋ + 1` |
| Lemma 4 (`lemma:heavyQuery`, L516–520) | `heavyQuery_lemma`, `heavyQuery_option_lemma` | Exact conditional hit-probability bound |
| Lemma 5 (`lemma:findTranscriptProof`, L525–537) | `findTranscript_spec` | Repaired limit; counterexample `findTranscript_literal_limit_counterexample` |
| Lemma 6 (`lemma:transition1`, L542–593) | `reprogram_transcript_dist_eq` | Exact distribution identity `O_{g,h}^{(τ \ h)} = O_{g, h ∪ τ}` |
| Lemma 7 (`lemma:mainLemma`, L595–683) | `main_lemma_of_delta`, `main_lemma` | Exact `≤ ε / 2` PRG-game discrepancy at `δ = (ε / (6 Q_A))²` |
| Theorem 8 (`theorem:lifting1`, L687–711) | `lifting_theorem_classical_prg` | Exact `Adv_{B,G}^{PRG} ≥ ε / 2` in `≤ ⌊1296 Q_G Q_A⁴ / ε⁴⌋ + 1` queries |
| Lemma 9 (`lemma:oracleDependance`, L720–757) | `exists_critical_set` | Repaired factor `16`; Deutsch counterexample `oracleDependance_literal_counterexample` |
| Algorithms `update`, `getPoint`, `simOracle` (L769–814) | `updateTree`, `getPointTree`, `simOracleTree` | Repaired threshold (no floor), `c < k` loop, and early-exit check |
| Lemma 10 (`lemma:addingPoints1`, L834–857) | `addingPoints_spec` | Repaired `j ≤ k`; counterexamples `update_floor_counterexample`, `addingPoints_literal_off_by_one_counterexample` |
| Lemma 11 (`lemma:OracleSimulation`, L861–876) | `oracle_simulation`, `simulate_pseudo_deterministic` | Classical simulation in `≤ 2 ⌈16 Q⁴ / (1 - 2δ)⁴⌉³` queries |
| Lemma 12 (`lemma:classical_quantum_prg_advantage`, L881–902) | `classical_quantum_prg_advantage` | Exact `Adv_{A₂,G₂}^{PRG} ≥ Adv_{A₁,G₁}^{PRG} - δ` |
| Section 4.3 lifting lemma (L905–921) | `lifting_theorem_quantum_prg` | Exact `Adv_{B,G}^{PRG} ≥ ε / 2 - δ` with explicit polynomial query bound |
| Non-degenerate witnesses | `classical_lifting_nondegenerate_witness`, `quantum_lifting_nondegenerate_witness` | Concrete `k = 1 < l = 2`, `Q_G = Q_A = 1`, `ε = 3/4` instances |

## Formalization Notes

During formalization of `arXiv:2401.14319` (`main.tex`), four localized discrepancies were identified in intermediate lemmas and pseudocode. Every discrepancy is repairable while preserving the exact conclusions of both headline lifting theorems, and each is accompanied by a compiling counterexample theorem under standard Lean axioms:

1. **Swapping Lemma factor of 2 (`lemma:swapping`, `main.tex:205–211`)**:
   The statement on `main.tex:209` writes `‖|φ_f⟩ - |φ_g⟩‖ ≤ √(Q · ∑_{x : f(x) ≠ g(x)} q_x^f)` without the factor `2` from the triangle inequality on a single oracle call (`‖O_f|ψ⟩ - O_g|ψ⟩‖ ≤ 2√(∑_{f(x) ≠ g(x)} q_x(|ψ⟩))`). This literal factor-1 bound is refuted by `Papers.arxiv_2401_14319.swapping_lemma_literal_counterexample`, where a 1-query algorithm mapping `|0, 0⟩ ↦ |0, 0⟩` under `f ≡ 0` and `|0, 0⟩ ↦ |0, 1⟩` under `g ≡ 1` attains Euclidean distance `√2 > 1`. The sharp bound `2 √(Q · ∑ q_x^f)` is proved in `Papers.arxiv_2401_14319.swapping_lemma` and suffices for Lemma 3 (`reprogramming_lemma`, where the stated `2 Q √ε` bound already holds with the factor `2`).

2. **Algorithm 1 (`alg:B`, `main.tex:459–473`), Algorithm 2 (`alg:findTranscript`, `main.tex:476–492`), and Lemma 5 (`lemma:findTranscriptProof`, `main.tex:525–537`)**:
   - In literal `findTranscript`, the loop omits the `x ∉ D_h` restriction on maximizing `x`, initializes `ε = 1` before checking whether any unqueried point exceeds `δ`, and sets the query limit to `⌈-ln(δ) · 4 Q_G² / δ²⌉ + 1`, which falls below `Q_G` when `δ` is close to `1` (`Papers.arxiv_2401_14319.findTranscript_literal_limit_counterexample` at `Q_G = 10, δ = 999/1000`). Checking `x ∉ dom h`, testing `max > δ` before querying, and setting `findTranscriptLimit Q_G δ = ⌊Q_G / δ²⌋ + 1` establishes all three properties of Lemma 5 for every `δ > 0` (`Papers.arxiv_2401_14319.findTranscript_spec`), with a cleaner `Q_G / δ²` query dependence.
   - In literal `alg:B`, returning `0` whenever `g ∉ range(G)` or `h = ⊥` alters the ideal-game acceptance probability `Pr[Rand_{B,G} = 1]` relative to `Pr[Rand_{A,G} = 1]`, violating the ideal-game invariance invoked at `main.tex:710`. This is witnessed by `Papers.arxiv_2401_14319.algB_literal_rand_counterexample` (constant PRG `G ≡ 0 ∈ {0,1}²` and distinguisher `A(g) = (g ≠ 0)`, where `Adv_{A,G}^{PRG} = 3/4` but `Adv_{B_lit,G}^{PRG} = 0`). Resampling `H' ← Func_{n,m}(h)` on the queried partial transcript `h` and simulating `A^{|H'⟩}(g)` restores exact equality `Rand_{B,G} = Rand_{A,G}` (`Papers.arxiv_2401_14319.randExp_classicalDistinguisher_eq`) and proves Theorem 8 with its exact stated bound `Adv_{B,G}^{PRG} ≥ ε / 2` (`Papers.arxiv_2401_14319.lifting_theorem_classical_prg`).

3. **Critical-set constants in Lemma 9 (`lemma:oracleDependance`, `main.tex:720–757`)**:
   Because the proof of Lemma 9 applies Lemma 2 twice (`main.tex:742, 749`), the missing factor `2` propagates to the literal bounds `|S| ≤ Q⁴ / (1 - 2δ)⁴` (`main.tex:724`) and `q_z^F ≥ (1 - 2δ)⁴ / Q³` (`main.tex:726`). Both literal inequalities are simultaneously refuted by Deutsch's 1-query exact (`Q = 1, δ = 0`) algorithm computing `F(0) ⊕ F(1)` in `Papers.arxiv_2401_14319.oracleDependance_literal_counterexample`, where every valid critical set has `|S| = 2 > 1` and both inputs have query magnitude `q_z^F = 1/2 < 1`. Propagating the sharp factor `2` from `swapping_lemma` yields `|S| ≤ 16 Q⁴ / (1 - 2δ)⁴` and `q_z^F ≥ (1 - 2δ)⁴ / (16 Q³)` (`Papers.arxiv_2401_14319.exists_critical_set`).

4. **Threshold floor and loop off-by-one in Section 4.2 (`alg:lazySamp1sub1`, `alg:lazysamp1sub2`, `lemma:addingPoints1`, `lemma:OracleSimulation`, `main.tex:769–876`)**:
   - Line 1 of `update` (`main.tex:771`) applies a floor `⌊(1 - 2δ)⁴ / Q³⌋`, which vanishes identically for all `Q ≥ 2` and `δ ∈ [0, 1/2]`, causing every `x ∈ {0,1}^n` to be queried (`Papers.arxiv_2401_14319.update_floor_counterexample` shows `2¹⁴ > 2 · 2¹²` queries in one call at `Q = 2, δ = 0, n = 14`). Removing the floor and using the repaired threshold `(1 - 2δ)⁴ / (16 Q³)` restores the polynomial bound.
   - Algorithm `getPoint` (`main.tex:789`) loops `while c ≤ k`, and Lemma 10 item (2) (`main.tex:843`) states `∃ j < k` rather than `∃ j ≤ k` (though its own proof at `main.tex:856` concludes with `f_k`). The strict inequality `j < ⌈Q⁴ / (1 - 2δ)⁴⌉` is refuted at `Q = 1, δ = 0` by `Papers.arxiv_2401_14319.addingPoints_literal_off_by_one_counterexample`. Using `c < k` in `getPointTree`, `j ≤ k` in `addingPoints_spec`, and checking whether the majority value remained unchanged after `getPoint` for early exit in `simOracleTree` proves Lemma 11 with query bound `2 ⌈16 Q⁴ / (1 - 2δ)⁴⌉³` (`Papers.arxiv_2401_14319.oracle_simulation`).
   - In Section 4.3 (`main.tex:905–921`), the stated bound `Adv_{B,G}^{PRG} ≥ ε / 2 - δ` holds verbatim and is proved directly in `Papers.arxiv_2401_14319.lifting_theorem_quantum_prg` via the sharp coupling inequality `abs_prgExp_sub_of_deltaEquiv_le` (avoiding the extra `δ` loss that would occur if `Adv_{B,G₂}` were converted back to `Adv_{B,G}` via a naive triangle inequality).
