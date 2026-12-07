# Formalization of `arXiv:2411.19351`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Aleksey Bolotnikov and Anwar Irmatov,
*"On the matching arrangement of a graph, improper weight function problem and its application"*
(`arXiv:2411.19351`, `v1`, `2024-11-28`), built over `Mathlib`, `TauCeti`, and `PaperLib`.

## Source & Attribution

- **Title**: *On the matching arrangement of a graph, improper weight function problem and its application*
- **Author(s)**: Aleksey Bolotnikov, Anwar Irmatov
- **Copyright**: Copyright © 2024 Aleksey Bolotnikov, Anwar Irmatov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.19351 (`arXiv:2411.19351v3`, `v1`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source correspondence & errata**: All sections (`§1`–`§4`, Propositions 1–3, Schrijver
  Theorem 25.3, Theorem 1, Alternating Weighted Path NP-completeness, easy `K_m` peeling,
  Bolotnikov–Irmatov cryptosystem correctness and even-path disambiguation, and Figures 1–7) are
  formalized from `bolotnikov_irmatov.tex` and its inspected
  `.eps.png` figures. Three repairable source discrepancies in `arXiv:2411.19351` are
  both disproved literally under standard Lean axioms and proved in repaired form; see
  [Formalization Notes](#formalization-notes).

## Module Map

### Shared Mathematical Foundation (`PaperLib`)

- [`PaperLib/Geometry/HyperplaneArrangement/MatchingArrangement.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/HyperplaneArrangement/MatchingArrangement.lean):
  paper-independent theory of alternating edge sums (`SimpleGraph.altEdgeSum`), matching sequences
  (`SimpleGraph.IsMatchingSequence`), proper/improper edge weight functions
  (`SimpleGraph.IsProperWeightFn`, `SimpleGraph.IsImproperWeightFn`), the matching hyperplane
  arrangement (`HyperplaneArrangement.matchingArrangement`), rationality, and Athanasiadis's
  finite-field complement correspondence
  (`mem_modComplement_matchingArrangement_iff_isProperWeightFn`).

### Paper Modules (`Papers.arxiv_2411_19351`)

- [`Papers/arxiv_2411_19351.lean`](Papers/arxiv_2411_19351/): public umbrella exporting all nine
  submodules below.
- [`Defs.lean`](Papers/arxiv_2411_19351/Defs.lean): canonical problem carriers and encodings
  (`ImproperWeightInstance`, `encodeImproperWeight`, `improperWeightLanguage`,
  `AltWeightedPathInstance`, `encodeAltWeightedPath`, `altWeightedPathLanguage`), `k3TailGraph`,
  `easyKmWeights`, `peelingStep`, `peelingLoop`, and `BolotnikovIrmatovCryptosystem`.
- [`MatchingCharPolyProp1.lean`](Papers/arxiv_2411_19351/MatchingCharPolyProp1.lean): Proposition 1 (`§2`,
  `bolotnikov_irmatov.tex:144-387`, Figure 1 `even_graph.eps.png`) computing
  `χ_{MA(C_n)}(x)` for even and odd cycles.
- [`MatchingCharPolyProp2.lean`](Papers/arxiv_2411_19351/MatchingCharPolyProp2.lean): Proposition 2 (`§2`,
  `bolotnikov_irmatov.tex:389-565`, Figures 2–3) computing `χ_{MA(G)}(x)` for `K_3` with a
  length-`t` tail (`k3TailGraph t`).
- [`MatchingPolytope.lean`](Papers/arxiv_2411_19351/MatchingPolytope.lean): matching polytope (`§3`,
  `bolotnikov_irmatov.tex:580-605`), Edmonds's `0,1`-vertex bijection
  (`bijOn_matchingIndicator_extremePoints_matchingPolytope`), both directions of Schrijver's
  matching polytope edge theorem (Theorem 25.3), exposed `1`-faces, and equivalence between
  properness and distinctness of weights on polytope-adjacent matchings.
- [`ImproperWeightInNP.lean`](Papers/arxiv_2411_19351/ImproperWeightInNP.lean): Theorem 1 part 1 (`§3`,
  `bolotnikov_irmatov.tex:616-640`), constructing an explicit polynomial-time `ArrayMachine`
  verifier for `improperWeightLanguage ∈ NP`.
- [`ChainReduction.lean`](Papers/arxiv_2411_19351/ChainReduction.lean): 3-SAT gadget chain graph `Z_0..Z_{n-1},
  Y_0..Y_{m-1}` (`§3`, `bolotnikov_irmatov.tex:642-755`, Figures 4–6), cycle elimination,
  endpoint forcing, and alternating coordinate sum lemmas.
- [`ImproperWeightNP.lean`](Papers/arxiv_2411_19351/ImproperWeightNP.lean): Theorem 1 part 2 (`§3`, source discrepancy #1
  disproof `literalPaperReduction_satWitness_notMem`, repaired reduction
  `reducedThreeSATToImproperWeight`, `improperWeightLanguage_isNPComplete`) and Proposition 3
  (`bolotnikov_irmatov.tex:839-873`, `χ_{MA(G)}(p^k)` count of proper weight functions).
- [`AltWeightedPathNP.lean`](Papers/arxiv_2411_19351/AltWeightedPathNP.lean): NP-completeness of the Alternating Weighted
  Path Problem (`§4`, `bolotnikov_irmatov.tex:877-894`, `altWeightedPathLanguage_inNP`,
  `altWeightedPathLanguage_isNPHard`, `altWeightedPathLanguage_isNPComplete`).
- [`Cryptosystem.lean`](Papers/arxiv_2411_19351/Cryptosystem.lean): Section 4 easy `K_m` peeling completeness (sharpened
  to `2 * 3^(m - 2) < p`, plus source discrepancy #2 `literalPeelingLookupSet` and
  `literalPeelingFormula_mismatch`), `BolotnikovIrmatovCryptosystem` decryption and even-path
  reversal disambiguation, and the Figure 7 (`crypt_simple.eps.png`) source discrepancy #3 disproof
  (`29`) and repaired verification (`19`).

## Claim Correspondence

| Paper Claim | Source Location | Formal Declaration(s) |
| --- | --- | --- |
| Defs: `MA(G)`, matching seqs, proper weights | `§1`, `bolotnikov_irmatov.tex:44-140` | `SimpleGraph.altEdgeSum`, `SimpleGraph.IsMatchingSequence`, `SimpleGraph.IsProperWeightFn`, `HyperplaneArrangement.matchingArrangement` |
| Prop. 1 (`C_n`, even & odd cycles) | `§2`, `bolotnikov_irmatov.tex:144-387`, Fig. 1 | `charPolySet_matchingArrangement_cycleGraph_even`, `charPolySet_matchingArrangement_cycleGraph_odd`, `charPolySet_matchingArrangement_cycleGraph_{three,four}` |
| Prop. 2 (`K_3` with tail of length `t`) | `§2`, `bolotnikov_irmatov.tex:389-565`, Figs. 2–3 | `charPolySet_matchingArrangement_k3TailGraph`, `charPolySet_matchingArrangement_k3TailGraph_of_two_le`, `charPolySet_matchingArrangement_k3TailGraph_{zero,one}` |
| Edmonds `0,1`-vertex bijection | `§3`, `bolotnikov_irmatov.tex:583-586` | `matchingIndicator_mem_extremePoints_matchingPolytope`, `mem_extremePoints_matchingPolytope_iff`, `bijOn_matchingIndicator_extremePoints_matchingPolytope` |
| Matching polytope adjacency (Schrijver Thm. 25.3) | `§3`, `bolotnikov_irmatov.tex:588-595` | `adjacentOnMatchingPolytope_iff_symmDiff_connected`, `adjacentOnMatchingPolytope_iff_exists_isMatchingSequence`, `adjacentOnMatchingPolytope_iff_exists_exposing_functional` |
| Proper weight functions via adjacent matchings | `§3`, `bolotnikov_irmatov.tex:596-605` | `isProperWeightFn_iff_forall_adjacent_matchings_ne`, `exists_adjacent_matchings_eq_weight_of_isImproperWeightFn` |
| Thm. 1 part 1 (`ImproperWeight ∈ NP`) | `§3`, `bolotnikov_irmatov.tex:616-640` | `improperWeightLanguage_inNP` |
| Thm. 1 part 2 (3-SAT reduction & Erratum #1) | `§3`, `bolotnikov_irmatov.tex:642-835`, Figs. 4–6 | `literalPaperReduction_satWitness_counterexample`, `reducedThreeSATToImproperWeight_iff`, `polyTimeManyOneReducible_threeSAT_to_improperWeight`, `improperWeightLanguage_isNPHard`, `improperWeightLanguage_isNPComplete` |
| Prop. 3 (`χ_{MA(G)}(p^k)` counts proper weights) | `§3`, `bolotnikov_irmatov.tex:839-873` | `charPolySet_matchingArrangement_eval_prime_pow_uniform`, `charPolySet_matchingArrangement_eval_prime_pow` |
| Alternating Weighted Path NP-completeness | `§4`, `bolotnikov_irmatov.tex:877-894` | `altWeightedPathLanguage_inNP`, `polyTimeManyOneReducible_improperWeight_to_altWeightedPath`, `altWeightedPathLanguage_isNPHard`, `altWeightedPathLanguage_isNPComplete` |
| Easy `K_m` peeling algorithm & Erratum #2 | `§4`, `bolotnikov_irmatov.tex:895-965` | `peelingLoop_of_isMatchingSequence`, `peelingLoop_of_isMatchingSequence_paper_bound`, `altWeightedPath_easyKm_iff`, `literalPeelingLookupSet`, `literalPeelingFormula_mismatch` |
| Cryptosystem decryption & disambiguation | `§4`, `bolotnikov_irmatov.tex:966-1025` | `cryptosystem_decrypt_eq`, `cryptosystem_decrypt_eq_of_paper_bound`, `encrypt_reverse_eq_of_odd`, `encrypt_rotate_two_eq`, `encrypt_reverse_eq_neg_of_even`, `easyKmWeights_isProperWeightFn`, `encrypt_reverse_ne_of_even` |
| Figure 7 numerical example & Erratum #3 | `§4`, `crypt_simple.eps.png`, lines `980-1024` | `fig7Matrices_det`, `fig7PrintedMat_mul_a_ne`, `fig7PrintedMat_peel_NO_eq_none`, `fig7Cryptosystem_privWeight`, `fig7Cryptosystem_isProperWeightFn`, `fig7Cryptosystem_encrypt_NO_and_disambiguate` |

## Formalization Notes

Source checked: Aleksey Bolotnikov and Anwar Irmatov, *"On the matching arrangement of a graph,
improper weight function problem and its application"*, `arXiv:2411.19351` (`v1`, `2024-11-28`,
`bolotnikov_irmatov.tex` and accompanying `.eps.png` figures).

All three discrepancies below are repairable: for each one, `Papers.arxiv_2411_19351`
commits an unconditional disproof theorem under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), together with the repaired construction and proofs of all
downstream results.

### 1. Section 3, Theorem 1 — `-1` Placement in the 3-SAT Reduction (`bolotnikov_irmatov.tex:707-725, 739-743`)

- **Compiled claim (`arXiv:2411.19351`, `bolotnikov_irmatov.tex:707-725`)**: In the polynomial-time
  reduction from 3-SAT (`n` variables, `m` clauses) to the Improper Weight Function Problem over
  `(ZMod p)^(3n+11m-1)`, the text defines edge weights on each clause gadget `Y_j` by putting `-1`
  in coordinate `3n + 8m - 1 + 3(j - 1) + r` on edges `(Q_j, R_{j,r})` (`e_{2n+2j}`), while putting
  `+1` on edges `(P_j, R_{j,r})` (`e_{2n+2j-1}`), and implicitly assumes every variable appears in
  at least one clause and `m ≥ 1`.
- **Discrepancy**: In any simple path traversing the chain `Z_1, ..., Z_n, Y_1, ..., Y_m` from
  `A_1` to `Q_m` (starting at `0`-based edge index `0`), edge `(P_j, R_{j,r})` sits at an even
  `0`-based index `2n + 2(j - 1)` (coefficient `+1` in `altEdgeSum`), whereas `(Q_j, R_{j,r})` sits
  at an odd `0`-based index `2n + 2(j - 1) + 1` (coefficient `-1` in `altEdgeSum`). Putting `-1`
  on `(Q_j, R_{j,r})` and `+1` on `(P_j, R_{j,r})` produces `(+1) * 1 + (-1) * (-1) = 2 ≠ 0 (mod p)`
  for every prime `p ≥ 3`. Similarly, unused variables leave `Z_i` uncoupled from clause coordinates,
  and `m = 0` is degenerate.
- **Formalized counterexample**: `Papers.arxiv_2411_19351.literalPaperReduction_satWitness_notMem`
  and `Papers.arxiv_2411_19351.literalPaperReduction_satWitness_counterexample`
  (`Papers/arxiv_2411_19351/ImproperWeightNP.lean`) prove that `satWitnessThreeSAT` is satisfiable
  (`∈ threeSATLanguage`), whereas for every prime `p ≥ 3`, the literal construction
  `literalPaperReduction p hp satWitnessThreeSAT _` lies outside `improperWeightLanguage`.
- **Repair**: `Papers.arxiv_2411_19351.reducedThreeSATToImproperWeight` places `-1` on
  `(P_j, R_{j,r})` (`useQ = false`), uses `p = 3`, maps empty-clause formulas to
  `yesWitnessImproperWeight`, and appends variable-covering tautology clauses
  `tautologyClauses Φ.numVars`. This yields `reducedThreeSATToImproperWeight_iff`,
  `improperWeightLanguage_isNPComplete`, and `altWeightedPathLanguage_isNPComplete`.

### 2. Section 4 — Lookup Table, Index Bounds, and Step-1 Edges in Easy `K_m` Peeling (`bolotnikov_irmatov.tex:898, 900-914, 934-950`)

- **Compiled claim (`arXiv:2411.19351`, `bolotnikov_irmatov.tex:900-914, 934-950`)**: Lines
  `900-903` define `w_t(e) = 3^(r - q - 1)` for `e = (v_q, v_r)` (`q < r`), `t = q` (and `1` at
  `t = r`). Lines `903-914` then build the lookup table from `{3^(i-1), p - 3^(i-1) | 1 ≤ i ≤ m} ∪
  {3^j - 3^i, p - 3^j + 3^i | 1 ≤ i < j ≤ m}` and state its cardinality is `m(m + 1)`. Lines
  `934-939` list options `a_1 = 3^b` (`b < m`) and `a_1 ≡ 3^b - 3^c` (`b < m, c < m`) yielding
  edges `(v_1, v_{b+2})` and `(v_1, v_{c+2})`, and lines `945-950` describe the first step at `v_1`
  by storing `(v_1, v_i)` and `(v_1, v_j)` and setting `B_1 = A - W((v_1, v_i))` (resp.
  `+ W((v_1, v_j))`).
- **Discrepancy**: Four related indexing slips occur in lines `903-950`:
  1. Starting pair differences at `1 ≤ i < j ≤ m` (`3^j - 3^i`) omits differences involving
     `3^0 = 1`, notably `3^1 - 3^0 = 2`, while allowing `3^m` (`j = m`), which exceeds `(p - 1)/2`
     under `p > 2 * 3^(m - 1)` and can collide modulo `p` (breaking the cardinality `m(m + 1)`).
  2. Lines `934-939` allow `b = m - 1`, giving out-of-bounds vertex `v_{m+1}` (beyond
     `{v_1, ..., v_m}`), and omit `b ≠ c`.
  3. At step 1 (vertex `v_1`), lines `945-950` write `(v_1, v_i)` and `(v_1, v_j)` instead of
     `(v_1, v_{i+2})` and `(v_1, v_{j+2})`, which fails to cancel `a_1` (for `i = 1`, `(v_1, v_1)` is
     not an edge; for `i = 2`, `W((v_1, v_2))_1 = 3^0 = 1 ≠ 3^2`).
  4. Because vertex `v_i` has neighbors `v_{i+1}, ..., v_m`, all incident weights at `v_i` use
     exponents `0, ..., m - 2`, so balanced base-3 uniqueness already holds sharply for
     `p > 2 * 3^(m - 2)` rather than needing `p > 2 * 3^(m - 1)` (`bolotnikov_irmatov.tex:898`).
- **Formalized mismatch**: `Papers.arxiv_2411_19351.literalPeelingFormula_mismatch`
  (`Papers/arxiv_2411_19351/Cryptosystem.lean`) proves on `K_3` (`p = 23`, satisfying the paper's
  bound `2 * 3^(3 - 1) = 18 < 23`): (1) the simple path `[s(0, 2), s(0, 1)]` realizes `a_1 = 2`,
  yet `2 ∉ literalPeelingLookupSet 3 23`; (2) `(literalPeelingLookupSet 3 23).card < 3 * (3 + 1)`
  (`10 < 12` due to `3^3 - 3^1 ≡ 3^0 mod 23`); and (3) at step 1 for `a_1 = 3^2`, subtracting
  `W(s(0, 1))` leaves `3^2 - 1 ≠ 0 (mod 23)`, whereas `(v_1, v_{2+2}) = s(0, 3)` on `K_4` cancels
  to `0`.
- **Repair**: `Papers.arxiv_2411_19351.peelingStep` searches `j > i` with exponent `j - i - 1`
  (equivalently `b ∈ {0, ..., m - 2}` and `(v_i, v_{i + b + 1})`), and completeness holds both
  under the sharp threshold `2 * 3^(m - 2) < p` (`peelingLoop_of_isMatchingSequence`,
  `cryptosystem_decrypt_eq`) and under the paper's bound `2 * 3^(m - 1) < p`
  (`peelingLoop_of_isMatchingSequence_paper_bound`, `cryptosystem_decrypt_eq_of_paper_bound`).

### 3. Section 4, Figure 7 — Matrix Entry `(4, 4)` in the Cryptosystem Example (`crypt_simple.eps.png`, `bolotnikov_irmatov.tex:980-1005`)

- **Compiled claim (`arXiv:2411.19351`, `crypt_simple.eps.png`, `bolotnikov_irmatov.tex:980-1005`)**:
  Figure 7 specifies a `K_4` cryptosystem over `ZMod 23` with public edge weights
  `a..f` and private `4 × 4` matrix `M` whose bottom-right entry `(4, 4)` is printed as `29`,
  stating that `M *ᵥ W` equals the canonical easy `K_4` weight `W'` and that `"NO"` (`[c, e]`)
  encrypts to `(3, 0, 17, 11) ≡ (3, 0, 17, -12) (mod 23)` and decrypts back to `{c, e}`.
- **Discrepancy**: With entry `(4, 4) = 29` (`fig7PrintedMat`, `det = 5 mod 23`),
  `M *ᵥ W(a) = (1, 1, 0, 11) ≠ (1, 1, 0, 0) = W'(a)`, and the `"NO"` ciphertext maps under
  `fig7PrintedMat` to `(9, 20, 0, 18)` (last entry `18` instead of `0`), causing `peelingLoop 4 23`
  to return `none`.
- **Formalized counterexample**: `Papers.arxiv_2411_19351.fig7Matrices_det`,
  `Papers.arxiv_2411_19351.fig7PrintedMat_mul_a_ne`, and
  `Papers.arxiv_2411_19351.fig7PrintedMat_peel_NO_eq_none`
  (`Papers/arxiv_2411_19351/Cryptosystem.lean`) prove both failures unconditionally.
- **Repair**: Setting entry `(4, 4) = 19` (`fig7RepairedMat`, `det = 7 mod 23`, explicit inverse
  `fig7RepairedInv`) gives `fig7Cryptosystem.privWeight = easyKmWeights 4 23` on all six edges
  (`fig7Cryptosystem_privWeight`), properness of `fig7Cryptosystem.pubWeight`
  (`fig7Cryptosystem_isProperWeightFn`), and end-to-end encryption, peeling decryption of `"NO"`,
  and reversal disambiguation (`fig7Cryptosystem_encrypt_NO_and_disambiguate`).
