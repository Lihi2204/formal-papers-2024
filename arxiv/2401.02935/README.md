# Towards a zk-SNARK Compiler for Wolfram Language (`arXiv:2401.02935`)

## Source & Attribution

- **Title**: *Towards a zk-SNARK compiler for Wolfram language*
- **Author(s)**: Armando B. Cruz
- **Copyright**: Copyright © 2024 Armando B. Cruz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.02935 (`arXiv:2401.02935`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes the mathematical definitions, polynomial encodings, arithmetic-circuit-to-QAP compiler, soundness bounds, and Pinocchio bilinear-pairing verification protocol presented in Armando B. Cruz, *Towards a zk-SNARK compiler for Wolfram language* (`arXiv:2401.02935`), verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The source preprint is an expository and implementation-oriented article describing the first four stages of a Pinocchio-style zk-SNARK compiler for a subset of the Wolfram Language. Its mathematical content spans:

1. **Interactive zero-knowledge proofs and NP-completeness reductions** (Section 1, `main.tex:69-116`, Table 1): the 3-step isomorphism-ciphering protocol, single-round and $k$-round cheating-probability bounds $(1/2)^k$, instantiations for `HamiltonianCycle` and `3-SAT`, Cook–Levin NP-completeness, and Tseitin Boolean-circuit compilation to 3-SAT.
2. **3-Coloring polynomial encoding** (Section 3.1, `main.tex:171-193`, Equations (2)–(3)): the 5-vertex wheel graph $G = (U, E)$, its chromatic number $3$, the polynomials $f_1$ and $f_2$, a verified counterexample to the sufficiency of $f_2 = 0$, and sharp repairs characterizing proper 3-colorings exactly.
3. **Arithmetic circuits and QAP compilation** (Sections 3.2–3.3, `main.tex:195-225`, Equation (4)): wire-solution semantics on canonical `Cslib.Circuits.Circuit (arithSignature F)` circuits, Lagrange-interpolation QAP compilation, degree/input/output/divisibility characterizations, and an explicit 24-gate arithmetic circuit computing $f_1$.
4. **QAP soundness and the Pinocchio pairing protocol** (Section 3.4, `main.tex:227-286`): Schwartz–Zippel false-acceptance bounds ($\le 2N / |\mathbb{F}|$), prime-order bilinear pairing groups, trapdoor-free homomorphic proving from the public evaluation key, verifier completeness, algebraic characterizations of all three pairing checks, soundness against bounded-degree cheating proofs, and an end-to-end Circuit-to-QAP-to-Pinocchio completeness theorem instantiated on $f_1$ over $\mathbb{Z}/101\mathbb{Z}$.

Non-mathematical application prose (Section 2 blockchain use cases), Wolfram Language paclet listings (Appendix A), and the cryptographic knowledge-of-exponent/homomorphic-hiding reductions (explicitly noted as out of scope in `main.tex:285`) are outside the formal theorem scope.

## Module Structure

| Module | Source section | Key declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2401_02935.InteractiveZK` | Section 1 (`main.tex:69-116`, Table 1) | `InteractiveProtocol`, `isomorphismProtocol`, `isomorphismProtocol_complete`, `isomorphismProtocol_specialSoundness`, `isomorphismProtocol_revealIso_independent_of_witness`, `cheating_accept_prob_le_half`, `parallelRepetition_cheating_accept_prob_le`, `hamiltonianProtocol`, `isHamiltonian_of_isHamiltonianOrdering`, `threeSATProtocol`, `cook_levin_sat_npComplete`, `threeSAT_npComplete`, `boolean_circuit_to_threeSAT` |
| `Papers.arxiv_2401_02935.ThreeColoring` | Section 3.1 (`main.tex:171-193`) | `wheelGraph5`, `wheelGraph5_chromaticNumber`, `polyF1`, `polyF2`, `polyF2Vertex`, `polyF2Sq`, `polyF1_ne_zero_iff_proper`, `polyF2_eq_zero_of_colors_in_three`, `fiveColorCounterexample`, `polyF2_counterexample_five_colors`, `polyF2_counterexample_zmod5`, `threeColoring_iff_polyF1_and_perVertex`, `threeColoring_iff_polyF1_and_polyF2Sq` |
| `Papers.arxiv_2401_02935.QAP` | Sections 3.2–3.3 (`main.tex:195-225`) | `IsCircuitSolution`, `isCircuitSolution_iff_eq_trace`, `QAP`, `lagrangeInterpolate`, `compileCircuitToQAP`, `compileCircuitToQAP_hasDegreeBound`, `compileCircuitToQAP_output_wire_iff`, `compileCircuitToQAP_input_wire_mul_iff`, `compileCircuitToQAP_input_wire_add_iff`, `compileCircuitToQAP_isSolution_iff`, `compileCircuitToQAP_exists_quotient_degree_le`, `non_distinct_roots_dvd_counterexample`, `circuitF1`, `circuitF1_computes`, `circuitF2Vertex`, `circuitF2Vertex_computes`, `circuitF1_qap_witness` |
| `Papers.arxiv_2401_02935.Pinocchio` | Section 3.4 (`main.tex:227-286`) | `qap_card_false_acceptance_le`, `qap_prob_false_acceptance_le`, `unbounded_quotient_exceeds_two_N_points`, `BilinearGroup`, `zmodBilinearGroup`, `pinocchioEvalKey`, `pinocchioVerifKey`, `pinocchioProve`, `PinocchioVerify`, `pinocchioProve_eq_trapdoor_eval`, `pinocchio_complete`, `checkDivisibility_iff_eval_eq`, `checkAlphaV_iff`, `checkConsistency_iff_eval_eq`, `pinocchio_polynomial_soundness_prob_le`, `pinocchio_end_to_end_circuit_complete`, `pinocchio_wheelGraph5_witness`, `literal_generator_typo_breaks_checkDivisibility`, `mult_group_order_mismatch_counterexample` |

## Upstream Libraries Used

- **Mathlib**: `SimpleGraph`, `SimpleGraph.Coloring`, `SimpleGraph.chromaticNumber`, `SimpleGraph.IsHamiltonian`, `SimpleGraph.cycleGraph`, `Polynomial`, `ZMod`, `MulAction`, `Equiv.Perm`, `Finset`, `Rat`.
- **Cslib**: `Cslib.Circuits.Circuit`, `Cslib.Circuits.Program`, `Cslib.Circuits.Wire`, `Cslib.Circuits.Boolean.signature`, `Cslib.Circuits.Boolean.interpretation`.
- **CslibFrontier**: `Cslib.Circuits.ArithOp`, `Cslib.Circuits.arithSignature`, `Cslib.Circuits.arithInterpretation`, `Cslib.Circuits.Boolean.tseitinSatCNF`, `Cslib.Circuits.Boolean.satisfiable_tseitinSatCNF_circuit_iff`, `Cslib.Complexity.CookLevin.SAT_npComplete`, `Cslib.Complexity.ThreeSAT_npComplete`, `Cslib.Logic.PL.CNF`.

## Formalization Notes

During formalization of `arXiv:2401.02935`, several statement discrepancies and typographical slips in `main.tex` were identified, each accompanied by a compiling counterexample theorem under standard Lean axioms and a sharp repair:

1. **3-Coloring color-domain polynomial `f₂` (`main.tex:187-192`, Equation (3))**: The paper states that `f₂(c₁, …, c₅) = ∑_{i=1}^5 (1 - cᵢ)(2 - cᵢ)(3 - cᵢ) = 0` ensures at most three colors are used. While every assignment with `cᵢ ∈ {1, 2, 3}` satisfies `f₂(c) = 0` (`Papers.arxiv_2401_02935.polyF2_eq_zero_of_colors_in_three`), terms of opposite sign can cancel. Over every integral domain with `2 ≠ 0` and `3 ≠ 0` (in particular every field of characteristic `≠ 2, 3`), `Papers.arxiv_2401_02935.polyF2_counterexample_five_colors` (and the concrete `ZMod 5` instance `Papers.arxiv_2401_02935.polyF2_counterexample_zmod5`) proves that `c = ![0, 4, 1, 2, 3]` satisfies both `f₁(c) ≠ 0` and `f₂(c) = 0` while assigning five pairwise distinct colors. Two sharp repairs are proved: enforcing the five per-vertex equations `(1 - cᵢ)(2 - cᵢ)(3 - cᵢ) = 0` characterizes proper 3-colorings `wheelGraph5.Coloring (Fin 3)` exactly over any integral domain with `2 ≠ 0` (`Papers.arxiv_2401_02935.threeColoring_iff_polyF1_and_perVertex`), and the sum of squares `∑_{i=1}^5 ((1 - cᵢ)(2 - cᵢ)(3 - cᵢ))² = 0` gives a single-polynomial characterization over any strict ordered ring (`Papers.arxiv_2401_02935.threeColoring_iff_polyF1_and_polyF2Sq`).

2. **Distinct gate roots for QAP divisibility (`main.tex:212,221`)**: The divisibility equivalence `T(x) ∣ F(x) ↔ ∀ d ∈ {1, …, N}, F(d) = 0` requires the gate evaluation points `1, …, N` to be distinct in `F` (satisfied when `char F = 0` or `N < char F`, or more generally for any injective `r : Fin N ↪ F`). When `char F ≤ N`, repeated linear factors in `T(x) = ∏_{d=1}^N (x - d)` break the equivalence, as verified by `Papers.arxiv_2401_02935.non_distinct_roots_dvd_counterexample` over `ZMod 2` with `N = 3`.

3. **Quotient degree bound in the `2N`-point soundness argument (`main.tex:228,237`)**: The statement that a false assignment satisfies `F(x) = H(x) T(x)` on at most `2N` points holds for every polynomial `H` of degree at most `N` (enforced by the evaluation-key powers `{g^{s^d}}_{d ≤ N}` at `main.tex:237`; proved in `Papers.arxiv_2401_02935.qap_card_false_acceptance_le` and `Papers.arxiv_2401_02935.qap_prob_false_acceptance_le`). Without the hypothesis `deg H ≤ N`, over any finite field with `|F| > 3N`, Lagrange interpolation on the complement of the `N` target roots yields a polynomial `H` with `F ≠ HT` agreeing on `|F| - N > 2N` points (`Papers.arxiv_2401_02935.unbounded_quotient_exceeds_two_N_points`).

4. **Pairing group order and Pinocchio notation (`main.tex:224,234,282`)**:
   - Line 224 identifies `G` with the multiplicative group `Fˣ` of `F`, which has order `p - 1` rather than `p = |F|`. Exponentiating a generator of `(ZMod 5)ˣ` by `ZMod 5` elements fails the additive homomorphism law `g^{(a+b) mod p} = g^a g^b` (`Papers.arxiv_2401_02935.mult_group_order_mismatch_counterexample`). The formalization uses a genuine prime-order cyclic bilinear pairing group `BilinearGroup p G GT` of exponent `p`, instantiated concretely by `zmodBilinearGroup p` on `Multiplicative (ZMod p)`.
   - Line 234 prints `g_v = g^{r_v}, g_v = g^{r_v}, g_k = g^{r_v}` where the Pinocchio protocol uses `g_v = g^{r_v}, g_w = g^{r_w}, g_k = g^{r_k}` with `r_k = r_v · r_w`. `Papers.arxiv_2401_02935.literal_generator_typo_breaks_checkDivisibility` verifies that Check 1 fails on honest QAP evaluations under the literal typo.
   - Line 282 writes `E(g_v{v^(s)}, g_w{w^(s)}, g_k{k^(s)}, g^{βγ})`, formalized as the standard Pinocchio binary pairing check `E(g_v^{v(s)} g_w^{w(s)} g_k^{k(s)}, g^{βγ})` (`checkConsistency`).
