# Formalization of `arXiv:2412.21118v4`: BP4-Based Approximate Degenerate OSD

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, algorithms, complexity analyses, and concrete code properties in Ching-Feng Kung, Kao-Yueh Kuo, and Ching-Yi Lai, *"Efficient Approximate Degenerate Ordered Statistics Decoding for Quantum Codes via Reliable Subset Reduction"* (`arXiv:2412.21118v4`).

## Formalization Notes

All references below refer to the compiled source `BPOSD_TIT_v4.4.tex` (`arXiv:2412.21118v4`).

### 1. Rotated Surface Code Stabilizer Weights and Generator-Sum vs. `4`-ADD (, lines 1202–1206)

### Statement in Source

In Section 5 (`BPOSD_TIT_v4.4.tex`, lines 1202–1206), the paper restricts $\delta$-ADD (Definition 1) to `4`-ADD on rotated surface codes via the following claims:

1. *"For the case of a rotated surface code [BM07], the stabilizer generators are of weight $2$ or $4$, and the next lowest stabilizer weight is $6$. Thus, $n$-ADD can be well approximated by $4$-ADD at error rates lower than $1\%$."* (line 1202)
2. Equation `(\ref{eq:4-ADD})` (lines 1203–1206):
   $$\hat{\mathbf{e}} = \operatorname{arg\,max}_{\mathbf{e}} \sum_{i=0}^{n-k} \Pr\{\mathbf{e} + \mathbf{H}_i\},$$
   where $\mathbf{S}_0 = I$ and $\{\mathbf{S}_i\}_{i=1}^{n-k}$ is a set of stabilizer generators for the rotated surface code.

### Observation and Counterexample

While the standard stabilizer generators of a $[[d^2, 1, d]]$ rotated surface code indeed have Pauli weight $2$ or $4$, products of adjacent weight-$4$ and weight-$2$ generators overlap on an edge and produce **non-generator** stabilizers of Pauli weight $4$ (so the next lowest stabilizer weight after $2$ and the generators of weight $4$ is still $4$, not $6$). Consequently:

- Even on candidate sets, the generator-only sum (`generatorADDScore`) strictly undercounts the `4`-ADD ball sum (`deltaADDScore Q 4`) whenever `0 < ε < 1`, because non-generator weight-$\le 4$ stabilizers are omitted.
- Moreover, for the `[[9, 1, 3]]` rotated surface code at error rate $\varepsilon = 1/200 < 1\%$, there exist valid syndrome-matching candidates where `deltaADDScore Q 4` strictly prefers a degenerate non-logical estimate over a logical error, whereas the generator-only sum in `(\ref{eq:4-ADD})` strictly prefers the logical error.

### Formal Verification and Resolution

- **Non-generator weight-4 stabilizer**: `Papers.arxiv_2412_21118.rotatedSurface9Weight4NonGen` (`X_0 X_2 X_3 X_4`, the product of `X_0 X_1 X_3 X_4` and `X_1 X_2`) is proved in `SurfaceCode4ADD.lean` (`rotatedSurface9Weight4NonGen_spec`) to belong to `rotatedSurface9Code.stabilizerSpace`, have Pauli weight `4`, and differ from `0` and all check-matrix rows.
- **Strict inequality and decision reversal**: `generatorADDScore_lt_deltaADDScore_four` proves `generatorADDScore < deltaADDScore rotatedSurface9Code 4` for all `0 < ε < 1`, and `rotatedSurface9_fourADD_vs_generatorADD_reversal` exhibits true error `X_0`, degenerate candidate `e₁ = X_2 X_3 X_4`, and logical error `e₂ = X_3 X_6` at `ε = 1 / 200` such that `4`-ADD chooses `e₁` while `generatorADDScore` chooses `e₂`.
- **Amended theorem and witness**: `ApproximateDegenerate.lean` proves `generatorADDScore_le_deltaADDScore` in general and establishes exact equality `generatorADDScore_eq_deltaADDScore` under the explicit assumption that `0` and the pairwise distinct nonzero check-matrix rows exhaust all stabilizers of Pauli weight `≤ δ`. `SurfaceCode4ADD.lean` verifies this hypothesis on `disjointPairFourQubitCSSCode` (`disjointPairFourQubitCode_generatorADD_eq_deltaADD`, `δ = 2`).

### 2. Weight-Enumerator Evaluation Ratio Under Depolarizing Noise (, line 1207)

### Statement in Source

Immediately following `(\ref{eq:4-ADD})` (`BPOSD_TIT_v4.4.tex`, line 1207), the paper writes:

> *"For practical implementation, let $W(x)$ be the (Pauli) weight enumerator of the set $\{\mathbf{E} + \mathbf{S}_i : i = 0, \dots, n - k\}$, and then the calculation of (\ref{eq:4-ADD}) can be approximated by using the dominating terms in $W(\epsilon / (1 - \epsilon))$ for error rate $\epsilon < 1\%$."*

### Observation and Amended Formula

Under the paper's independent depolarizing channel of total error rate $\varepsilon$ (where $\Pr(I) = 1 - \varepsilon$ and $\Pr(X) = \Pr(Y) = \Pr(Z) = \varepsilon / 3$, `BPOSD_TIT_v4.4.tex` line 410), a Pauli operator of weight $w$ on $n$ qubits has probability $(1 - \varepsilon)^{n - w}(\varepsilon / 3)^w = (1 - \varepsilon)^n \bigl(\frac{\varepsilon}{3(1 - \varepsilon)}\bigr)^w$. Accordingly, the exact normalized sum over $\{\mathbf{E} + \mathbf{S}_i\}_{i=0}^{n-k}$ is $(1 - \varepsilon)^n W\!\bigl(\frac{\varepsilon}{3(1 - \varepsilon)}\bigr)$, rather than evaluating $W$ at $\frac{\varepsilon}{1 - \varepsilon}$ (missing the factor $1/3$ from $\Pr(X) = \Pr(Y) = \Pr(Z) = \varepsilon/3$).

### Formal Verification and Resolution

- **Amended identity**: `ApproximateDegenerate.generatorADDScore_depolarizing_eq` proves for every stabilizer code `Q` on `ι`, every `ε ≠ 1`, and every estimate `eHat` that:
  $$\mathrm{generatorADDScore}\; Q\; (\mathrm{depolarizingProb}\; \varepsilon)\; \hat{e} = (1 - \varepsilon)^{|\iota|} \cdot \mathrm{cosetGeneratorWeightEnum}\; Q\; \hat{e}\; \Bigl(\frac{\varepsilon}{3(1 - \varepsilon)}\Bigr).$$
- **Concrete discrepancy witness**: `SurfaceCode4ADD.rotatedSurface9_weightEnum_ratio_lt` proves on `rotatedSurface9Code` at `ε = 1 / 200 < 1 / 100` and `eHat = 0` that the generator-sum objective equals $(1 - \varepsilon)^9 W(\varepsilon / (3(1 - \varepsilon)))$ and is strictly smaller than $(1 - \varepsilon)^9 W(\varepsilon / (1 - \varepsilon))$.

## Source & Attribution

- **Title**: *Efficient Approximate Degenerate Ordered Statistics Decoding for Quantum Codes via Reliable Subset Reduction*
- **Author(s)**: Ching-Feng Kung, Kao-Yueh Kuo, Ching-Yi Lai
- **Copyright**: Copyright © 2026 Ching-Feng Kung, Kao-Yueh Kuo, Ching-Yi Lai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.21118 (`arXiv:2412.21118v4`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Namespace Hygiene

- **Namespace**: All paper-specific declarations live strictly inside `namespace Papers.arxiv_2412_21118` exported via `Papers/arxiv_2412_21118.lean`.
- **Canonical Carriers**: Stabilizer codes, CSS codes, binary symplectic spaces, Hamming weights, and the multi-qubit Pauli group use canonical `Mathlib`, `TauCeti`, and `PaperLib` types (`QuantumCode.StabilizerCode`, `TauCeti.CSSCode`, `QuantumInformation.pauliQubitGroup`, `QuantumCode.symplecticInner`, `QuantumCode.symplecticWeight`).
- **Scope Boundary**: Sections 2–6 ( through ), Figure 1, and the low-error-rate $O(\varepsilon^{\lfloor(d-1)/2\rfloor + 1})$ scaling claim and rotated surface code properties in Section 7 are formalized in full mathematical detail. Monte Carlo LER plots, empirical threshold tables, and wall-clock benchmark measurements reported in Sections 7–9 (`sec:alpha_opt` through `sec:conclusion`) are experimental evaluations rather than mathematical theorems and lie outside mathematical formalization.
- **Formalization notes**: Two statement discrepancies in `BPOSD_TIT_v4.4.tex` lines 1202–1207 are documented in `## Formalization Notes`, with verified counterexamples on the `[[9, 1, 3]]` rotated surface code and corrected formulations proved in Lean.

## Module Overview

### Reusable Quantum Code Foundations (`PaperLib`)

- `PaperLib/InformationTheory/QuantumCode/SymplecticBinary.lean`: binary symplectic form, symplectic inner product and duals, symplectic weights on `ι ⊕ ι → ZMod 2`, and binary projection from `QuantumInformation.pauliQubitGroup n`.
- `PaperLib/InformationTheory/QuantumCode/Stabilizer.lean`: `QuantumCode.StabilizerCode`, CSS-to-stabilizer embedding, stabilizer/normalizer subspaces, minimum Pauli distance, logical operator matrices, Pauli stabilizer subgroups, and the `[[5, 1, 3]]` five-qubit code.

### Paper Modules (`Papers/arxiv_2412_21118/`)

- `ReliabilityBP.lean`: quaternary Pauli symbol encoding, quaternary probability distributions, depolarizing prior, online $\mathrm{BP}_4$ hard-decision run-length reliability tracking (`bp4Run`, `bp4TrackHistory`), soft marginal reliabilities ($\phi^X, \phi^Z$), lexicographic and marginal reliability preorders, MAP hard decisions (`quatHardDecision`), entropy and max-belief qubit metrics, and highly reliable coordinates.
- `OSD.lean`: systematic $[I_r \mid A]$ decomposition, greedy Gaussian-elimination pivot selection along arbitrary reliability orders, order-$0$ OSD reconstruction, bit-flip basis vectors, duplicate-free DFS enumeration (`dfsFlipList`), and $O(n^3)$ / $O(n m^2 + (n-k+1)\sum_{j=0}^w \binom{n+k}{j})$ complexity bounds.
- `ApproximateDegenerate.lean`: depolarizing error probabilities, full logical error predicate (`IsLogicalError`, capturing either an invalid syndrome or a nontrivial logical residual per `BPOSD_TIT_v4.4.tex` L430–437 and L517–524, equivalent to non-membership in the stabilizer space), $\delta$-approximate degenerate decoding (`deltaADDScore`), reduction of `0`-ADD to minimum Pauli weight (`0 < ε < 3/4`) and `n`-ADD to coset ML decoding, coset generator weight enumerators, and half-distance error correction with tightness.
- `HRSR.lean`: highly reliable subset selection (`highlyReliableSet`), column/row partitioning into active and high-only parity checks, exact reduced-syndrome equivalence, normalizer kernel lifting, candidate budgets (`osd2Budget`), and effective OSD order (`effectiveOrder`).
- `ADOSD.lean`: degeneracy-based reliable-column pruning (`nontrivialReliableCols`), logical-matrix commutation tests (`permutedLogicalSyndromeMat`) with $O((n-k)k)$ and $O(n^3)$ complexity bounds, operational column-weight pruning (`ReducedColWeightCondition`), and the $\mathrm{ADOSD}_4$ decoder (`adosd4Run`).
- `BPADOSD.lean`: embedding into `QuantumInformation.pauliQubitGroup n`, parameter-free `osd4Decode`, `mosd4Decode`, `adosd4Decode`, two-stage `bp4Osd4Decode` / `bp4Adosd4Decode` pipelines with unconditional syndrome validity, and $O(\varepsilon^{t+1})$ depolarizing logical error rate scaling (`depolarizingLER_isBigO_pow`) with invalid-syndrome failure accounting (`fiveQubitCode_zeroDecoder_depolarizingLER_ge`).
- `CircuitDEM.lean`: circuit-level detector error model (DEM) decoding (`IsDEMValidEstimate`, `IsDEMLogicalError`), unconditional pure-$Z$ stabilizer embedding (`demStabilizerCode`, `demLogicalMatrix`, `demEmbedError`, `demProjectError`), nonuniform DEM prior initialization (`demQuatInit`), DEM decoder pipelines with unconditional syndrome validity, and non-vacuous `3`-variable overlapping-row DEM witness (`dem3_concrete_witness`).
- `ConcreteCodes.lean`: exact 11-node Figure 1 DFS verification, non-CSS `[[5, 1, 3]]` and CSS `[[9, 1, 3]]` rotated surface code `HRSR + ADOSD_4` witnesses, and strict partial pruning and `0`-ADD sharpness witnesses.
- `SurfaceCode4ADD.lean`: formalized counterexamples on the `[[9, 1, 3]]` rotated surface code (`rotatedSurface9Weight4NonGen_spec`, `generatorADDScore_lt_deltaADDScore_four`, `rotatedSurface9_fourADD_vs_generatorADD_reversal`, `rotatedSurface9_weightEnum_ratio_lt`) and repaired disjoint-pair witness (`disjointPairFourQubitCode_generatorADD_eq_deltaADD`) for .
