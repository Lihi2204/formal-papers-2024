# Parity Quantum Computing as YZ-Plane Measurement-Based Quantum Computing (`arXiv:2401.10079`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Isaac D. Smith, Hendrik Poulsen Nautrup, and Hans J. Briegel, *Parity Quantum Computing as YZ-Plane Measurement-Based Quantum Computing* (`arXiv:2401.10079`, DOI: `10.1103/PhysRevLett.132.220602`).

All definitions, intermediate results, main theorems, the full Hilbert-space equivalence between deterministic Pauli-corrected MBQC and generalized flow (Browne et al., 2007, Theorems 2 and 3), and concrete witnesses are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero megatheorem axioms and zero open-conjecture axioms. All declarations live inside `namespace Papers.arxiv_2401_10079`, built directly on canonical `Mathlib` simple graphs (`SimpleGraph`, `IsBipartiteWith`, `IsBipartite`, `IsIndepSet`, `Connected`) and `PaperLib.InformationTheory.Coding.StabilizerCode.Defs` (`QubitHilbert`, `PauliOp`, `StabilizerCode`).

## Source & Attribution

- **Title**: *Parity Quantum Computing as YZ-Plane Measurement-Based Quantum Computing*
- **Author(s)**: Isaac D. Smith, Hendrik Poulsen Nautrup, Hans J. Briegel
- **Copyright**: Copyright © 2024 Isaac D. Smith, Hendrik Poulsen Nautrup, Hans J. Briegel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.10079 (`arXiv:2401.10079v2`); DOI: https://doi.org/10.1103/PhysRevLett.132.220602
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv-2401.10079.lean` | Public umbrella re-exporting all five submodules. |
| `Papers/arxiv-2401.10079/GFlow.lean` | Measurement planes (`XY`, `XZ`, `YZ`), odd neighborhoods, `withoutInputEdges`, generalized flow (`def:gflow`), Lemmas 1–3 (`lem:I_equal_O`, `lem:po_restricted`, `lem:no_g_neighbours`), Theorem 3 (`thm:rewrite`) in three sharp forms, and gflow counterexamples. |
| `Papers/arxiv-2401.10079/QuantumOps.lean` | Single-qubit Pauli, Hadamard, `R_Z`, and `R_X` gates, local tensor products, local Clifford equivalence of `StabilizerCode`s, `CNOT`/`CZ` gates, Bloch-plane measurement states and coordinates, projective contractions, and the stabilizer-code scalar-action theorem. |
| `Papers/arxiv-2401.10079/GraphCodes.lean` | Graph entangling unitaries `∏ CZ`, graph states with input `|G_ψ⟩`, graph stabilizer generators `K_v = X_v ⊗ Z_{N_v^G}`, graph codes, binary symplectic-subspace characterization, and the `2^|I|` codespace dimension theorem. |
| `Papers/arxiv-2401.10079/ParityCodes.lean` | Parity specifications `ParitySpec`, parity codes and CNOT encoding circuits `U_enc`, Proposition 1 (`prop:parity_is_bipartite`), state/decoding identities Eq. (6)–(9), Theorem 1 (`thm:parity_is_MBQC`), and explicit outcome-conditioned Pauli-`Z` corrections. |
| `Papers/arxiv-2401.10079/MBQCDeterminism.lean` | Uniform strong Pauli-deterministic MBQC strategies, Hilbert-space proof of Browne et al. (2007) Theorems 2 and 3 (`isPauliDeterministicMBQC_iff_hasGFlow`), Theorem 2 (`thm:MBQC_YZ_I_O`), Hilbert-space counterexamples, and the 6-qubit LHZ triangle joint witness (`lhzThree_joint_witness`). |

## Main Results Correspondence

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2401_10079.*`) | Summary |
| :--- | :--- | :--- |
| Graph codes (`main.tex:182–190`) | `graphStateWithInput`, `graphCode`, `finrank_codeSubspace_graphCode` | Isometric encoding `H_I → H_V` onto the `2^|I|`-dimensional graph codespace. |
| Proposition 1 (`prop:parity_is_bipartite`, `main.tex:202–205`) | `proposition_parity_is_bipartite` | Every parity code is local Clifford equivalent (via `H_{V \ I}`) to a bipartite graph code with data qubits `I` forming one partition. |
| Eq. (6)–(9) (`eq:PQC_MBQC_equal`, `main.tex:211–225`) | `parityEncodedState_eq_hadamard_graphState`, `parityDecodeOp_comp_hadamard`, `parityLayer_eq_yzMBQCLayer`, `blochCoordX_blochPlaneKet_yz`, `blochCoords_yz_pos` | `|LHZ_ψ⟩ = H_{V \ I} |G_ψ⟩`, `D_dec(θ) H_{V \ I} = ⨂ ⟨+_{θ_v, YZ}|`, single-layer equivalence, and Bloch-sphere `YZ`-plane coordinates. |
| Theorem 1 (`thm:parity_is_MBQC`, `main.tex:229–230`) | `theorem_parity_is_MBQC`, `yzMBQC_outcome_correction` | Multi-layer parity computation equals repeated `YZ`-plane MBQC on `parityGraph S` interleaved with local data rotations, with exact deterministic outcome-conditioned `Z`-corrections. |
| Browne et al. (2007) Theorems 2 & 3 (`main.tex:273–288`) | `isPauliDeterministicMBQC_iff_hasGFlow` | Full Hilbert-space equivalence between uniformly and strongly deterministic causal Pauli-correction strategies and generalized flow. |
| Theorem 2 (`thm:MBQC_YZ_I_O`, `main.tex:238–239`) | `theorem_MBQC_YZ_I_O_withoutInputEdges`, `theorem_MBQC_YZ_I_O_fixed_output`, `theorem_MBQC_YZ_I_O_exists_output` | Sharp characterizations of deterministic `YZ`-plane MBQC in terms of bipartiteness with partition `I` (see `## Formalization Notes`). |
| Definition 1 (`def:gflow`, `main.tex:277–286`) | `GFlow`, `HasGFlow` | Generalized flow `(g, <)` for `(G, I, O, ω)` with all five plane/causality criteria. |
| Theorem 3 (`thm:rewrite`, `main.tex:290–291`) | `theorem_rewrite_withoutInputEdges`, `theorem_rewrite_fixed_output`, `theorem_rewrite_exists_output` | Sharp characterizations of `YZ`-plane gflow in terms of bipartiteness with partition `I` (see `## Formalization Notes`). |
| Lemma 1 (`lem:I_equal_O`, `main.tex:295–299`) | `lemma_input_eq_output_of_hasGFlow_yz` | If `(G, I, O, ω ≡ YZ)` with `|I| = |O|` has gflow, then `I = O`. |
| Lemma 2 (`lem:po_restricted`, `main.tex:301–305`) | `lemma_maximal_gflow_eq_singleton_and_yz` | When `I = O`, every maximal element `v` of `<` on `V \ I` satisfies `g(v) = {v}` and `ω(v) = YZ`. |
| Lemma 3 (`lem:no_g_neighbours`, `main.tex:310–325`) | `lemma_no_gflow_neighbors`, `isIndepSet_compl_of_hasGFlow_yz` | When `I = O` and `ω ≡ YZ`, no element of `g(u)` is adjacent to any element of `g(v)`; in particular `V \ I` is independent. |
| Concrete witness | `lhzThree_joint_witness` | Non-degenerate 6-qubit LHZ triangle (`Fin 6`, 3 data + 3 parity qubits, 8-dimensional codespace) jointly witnessing connectedness, bipartiteness, local Clifford equivalence, gflow, deterministic MBQC, and parity/MBQC layer equality. |

## Formalization Notes

During formalization of `arXiv:2401.10079`, two boundary details in the statement of Theorem 3 (`thm:rewrite`, `main.tex:290–291`) and its main-text counterpart Theorem 2 (`thm:MBQC_YZ_I_O`, `main.tex:238–239`) required explicit disambiguation to make both directions of the biconditional hold cleanly:

1. **Fixed output set `O` versus choosing `O = I` in the converse direction (`main.tex:238, 290, 327`)**:
   - The literal statement of `thm:rewrite` (`main.tex:290`) writes that `(G, I, O, ω ≡ YZ)` with `|I| = |O|` has gflow if and only if `G` is bipartite with `I` forming one partition. If `O` is treated as fixed beforehand with `I ≠ O`, the converse direction fails even on a simple connected bipartite graph: on `K₂` (`Fin 2`) with `I = {0}` and `O = {1}`, `I` is independent, `K₂` is bipartite with `I` forming one partition, and `|I| = |O| = 1`, yet `(K₂, {0}, {1}, YZ)` admits neither gflow nor deterministic `YZ`-plane MBQC. This is formally witnessed by `Papers.arxiv_2401_10079.counterexample_rewrite_distinct_IO` and `Papers.arxiv_2401_10079.counterexample_MBQC_YZ_distinct_IO`.
   - As the proof in `main.tex:327` makes clear (*"with this choice of O, the requirement |I| = |O| is satisfied"*), the intended converse chooses `O = I`. We formalize both exact versions: the fixed-`O` biconditional with `I = O` on the right-hand side (`Papers.arxiv_2401_10079.theorem_rewrite_fixed_output`, `Papers.arxiv_2401_10079.theorem_MBQC_YZ_I_O_fixed_output`) and the existential-`O` biconditional (`Papers.arxiv_2401_10079.theorem_rewrite_exists_output`, `Papers.arxiv_2401_10079.theorem_MBQC_YZ_I_O_exists_output`).

2. **Edges with both endpoints inside `I` (`main.tex:182, 277, 290`)**:
   - In Section 1 (`main.tex:182`), the effective graph-state edge set `E` excludes edges with both endpoints in `I`, since `CZ` gates between input qubits do not belong to the encoding circuit. However, `def:gflow` (`main.tex:277–286`) and `thm:rewrite` (`main.tex:290`) do not repeat the hypothesis that `I` is an independent set of `G`. Under literal `def:gflow`, edges entirely inside `I` do not affect `Odd(K)` for any `K ⊆ V \ I` (nor do they affect `graphStateWithInput`), so the forward direction of literal `thm:rewrite` fails on `K₃` (`Fin 3`) with `I = O = {0, 1}`: `K₃` is simple and connected and `(K₃, {0, 1}, {0, 1}, YZ)` admits both gflow and deterministic `YZ`-plane MBQC, yet `K₃` is not bipartite. This is formally witnessed by `Papers.arxiv_2401_10079.counterexample_rewrite_input_edge` and `Papers.arxiv_2401_10079.counterexample_MBQC_YZ_input_edge`.
   - Under the `main.tex:182` edge convention, either assuming `G.IsIndepSet (I : Set V)` (`theorem_rewrite_fixed_output`, `theorem_MBQC_YZ_I_O_fixed_output`) or stating bipartiteness for the effective graph `withoutInputEdges G (I : Set V)` (`theorem_rewrite_withoutInputEdges`, `theorem_MBQC_YZ_I_O_withoutInputEdges`) yields exact unconditional biconditionals.
