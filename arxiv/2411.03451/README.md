# Redundancy Is All You Need (for CSP Sparsification)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Joshua Brakensiek and Venkatesan Guruswami, *Redundancy Is All You Need (for CSP Sparsification)*, `arXiv:2411.03451v2` (`arxiv-v2.tex`).

## Formalization Notes

Every item below cites the pinned TeX source `arxiv-v2.tex` (`arXiv:2411.03451v2`) and is accompanied in Lean 4 by both a compiling counterexample on objects satisfying all standing assumptions of the source and a formally proved amended statement.

### 1. Non-triviality condition `|C| ≥ 2` in Theorem 4.7 (§4.2)

- **Source location**: `arxiv-v2.tex`, `arXiv:2411.03451v2`, §4.2, Theorem 4.7.
- **Note**: The theorem states that for every OR-closed code `C ⊆ {0, 1}^m` and uniform distribution `D` over `C`, there exists `i ∈ [m]` with `E[D]_i ≥ 1/100`. When `C = {0^m}` (`|C| = 1`), `C` is nonempty and OR-closed, yet `E[D]_i = 0` for every coordinate `i`.
- **Lean counterexample**: `Papers.arxiv_2411_03451.exists_orClosed_card_one_coordExpect_zero` (`Papers/arxiv_2411_03451/ThetaSparse.lean`).
- **Formalized statement**: `Papers.arxiv_2411_03451.exists_coordExpect_ge_one_div_hundred` (`Papers/arxiv_2411_03451/ThetaSparse.lean`), proved under the explicit hypothesis `2 ≤ #C`.

### 2. Polylogarithmic exponent in Theorem 4.18 and downstream corollaries (§4.6; §1, §5, §6)

- **Source location**: `arxiv-v2.tex`, `arXiv:2411.03451v2`, §4.6, Theorem 4.18, propagating to Theorem 1.1, Theorem 1.2, Theorem 1.3, Theorem 1.4, §5 (Theorem 5.4, Theorem 5.5, Lemma 5.15, and Corollary 5.19 with `log^5` → `log^6`), §6 (Theorem 6.1, Theorem 6.3, Theorem 6.5, Theorem 6.7, Theorem 6.8, Theorem 6.10, and Theorem 6.12), and the `3LIN*_{ℤ/3ℤ}` and `BCK` sparsification bounds in §7–§8.
- **Note**: In the proof of Theorem 4.18 (`arxiv-v2.tex`, line 1151), setting `λ = 100 log_2^3(4m) / ε_0^2 = 400 log_2^5(4m) / ε^2` makes the overhead term `2 λ NRD(C) log_2^2(4m)` equal `800 NRD(C) log_2^7(4m) / ε^2` rather than `800 NRD(C) log_2^5(4m) / ε^2` as written in the proof. Additionally, summing `800 NRD(C) log_2^k(4m) / ε^2` across `log_2 m` recursive levels requires an extra factor of `log_2(4m)` unless the constant coefficient on the recursion target exceeds the additive step overhead.
- **Lean counterexample**: `Papers.arxiv_2411_03451.thmMainCodePrecise_line1094_counterexample` (`Papers/arxiv_2411_03451/CodeSparsifier.lean`), showing strict violation of the substitution inequality for every `m ≥ 1`, `NRD > 0`, and `ε > 0`.
- **Amended theorems**: Choosing `λ = 200 log_2^4(4m) / ε^2` (`|I| ≤ 400 NRD(C) log_2^6(4m) / ε^2` per level) proves `sprCode_le_precise` (`SPR(C, ε) ≤ 400 NRD(C) log_2^7(4m) / ε^2`), `sprCode_isBigO`, and `sprCSP_bounds` (`Papers/arxiv_2411_03451/CodeSparsifier.lean`), propagating to `(log_2(4n))^7` / `(log n)^8` in `Papers/arxiv_2411_03451/UnweightedCorollaries.lean`, `log_2^7(4m)` in `Papers/arxiv_2411_03451/WeightedChain.lean`, `Papers/arxiv_2411_03451/WeightedSparsifier.lean`, and `Papers/arxiv_2411_03451/WeightedCorollaries.lean`, and `log_2^6(4m)` in `wsprCodeFixed_le_log_ratio` (Corollary 5.19, `Papers/arxiv_2411_03451/WeightedSparsifier.lean`).

### 3. Surjectivity condition for direct-image projection in Theorems 6.6 and 6.7 (§6)

- **Source location**: `arxiv-v2.tex`, `arXiv:2411.03451v2`, §6, Theorem 6.6 item 1 and Theorem 6.7 item 1.
- **Note**: Item 1 defines the direct-image projection `R = {(a_{π(1)}, …, a_{π(s)}) ∈ D^s : a ∈ P}` for an arbitrary map `π : [s] → [r]` and claims `NRD(R, n) = O(NRD(P, n))`. When `π` is not surjective, existential elimination of unused coordinates can increase non-redundancy from `O(n)` to `Ω(n²)`: for `D = Fin 3`, `r = 3`, `s = 2`, `π = ![0, 1]`, and `P = {(0,1,0), (1,0,1), (1,1,2)}`, `P` is a conjunction of two biclique constraints with `NRD(P, n) ≤ 4n`, while `R = {(0,1), (1,0), (1,1)}` contains a `2`-subcube and satisfies `NRD(R, n) ≥ ⌊n/2⌋²`. Moreover, for `P = D^r` (`|D| ≥ 2`) and surjective non-injective `π` (e.g. `π = ![0, 0] : Fin 2 → Fin 1`), the projected equality predicate `R = {(a, a) : a ∈ D}` satisfies `NRD(R, n) = n - 1` (for `n ≥ 1`) while `NRD(P, n) = 0`, so `P ≠ Set.univ` is mathematically necessary for `NRD(R, n) = O(NRD(P, n))`.
- **Lean counterexample**: `Papers.arxiv_2411_03451.exists_counterexample_nrd_gadget_non_surjective` (`Papers/arxiv_2411_03451/Applications.lean`).
- **Amended theorems**: `nrdCSP_minor_le` (contravariant minor `{b | b ∘ τ ∈ P}` for arbitrary `τ`), `nrdCSP_proj_bijective_eq`, `nrdCSP_proj_surjective_le`, and `nrdCSP_proj_surjective_isBigO` (`P ≠ Set.univ`, `Function.Surjective π`) in `Papers/arxiv_2411_03451/Applications.lean`, together with `sprCSP_compl_minor_bound`, `sprCSP_compl_proj_bijective_bound`, and `sprCSP_compl_proj_surjective_isBigO` in `Papers/arxiv_2411_03451/UnweightedCorollaries.lean`.

### 4. `|V| = 1` boundary case in the bipartite induction lemma for zero-sum triples (§7)

- **Source location**: `arxiv-v2.tex`, `arXiv:2411.03451v2`, §7, the bipartite structural induction lemma bounding zero-sum triples incident to a linearly independent subset `I ⊆ V`.
- **Note**: For `V = I = {(1)} ⊆ (ℤ/3ℤ)¹` (`|V| = 1`), `I` is linearly independent and `(1, 1, 1)` is a zero-sum triple in `V³` incident to `I`, giving `1` triple whereas `6 |V| log_2 |V| = 0`. In the bipartite structural induction on `V ⊔ V`, each connected component `C` has size at most `2 |V|` rather than `|V|`, so the component bound should read `|C| log_2 |C| ≤ |C| log_2(2 |V|)` (yielding `3 |V| log_2(2 |V|)` triples for all `|V|`, and `6 |V| log_2 |V|` once `|V| ≥ 2` via `log_2(2 |V|) ≤ 2 log_2 |V|`).
- **Lean counterexample**: `Papers.arxiv_2411_03451.exists_counterexample_ind_ub_card_one` (`Papers/arxiv_2411_03451/MatchingVectors.lean`).
- **Amended theorems**: `Papers.arxiv_2411_03451.card_zero_sum_triples_incident_le` (bound `3 |V| log_2(2 |V|)` for all `V`) and `Papers.arxiv_2411_03451.card_zero_sum_triples_incident_le_six` (bound `6 |V| log_2 |V|` for `2 ≤ #V`) in `Papers/arxiv_2411_03451/MatchingVectors.lean`.

### 5. Accuracy threshold `ε < 1/2` in the chain-code example (§5)

- **Source location**: `arxiv-v2.tex`, `arXiv:2411.03451v2`, §5, the chain-code example (between Proposition 5.7 and Lemma 5.9).
- **Note**: For `C = {1^n 0^{m-n} : n ∈ [m]}` and weight function `w(i) = 2^i`, the text claims that every `ε`-sparsifier for `ε < 1/2` must retain all `m` coordinates because every pair of codewords differs in `w`-weight by at least a factor of `2`. Since preserving weights within `1 ± ε` forbids coalescing two codewords whose ratio is `≥ 2` only when `(1 + ε)/(1 - ε) < 2`, i.e., `ε < 1/3`, the `2`-factor weights fail at `ε ∈ [1/3, 1/2)`: for `m = 3` and `ε = 9/20 < 1/2`, the `2`-sparse weighting `![2, 6, 0]` `(w₀, ε)`-sparsifies `C` with `w₀(i) = 2^{i+1}`. (By `clCode_le_wsprCode` with steeper exponential weights, `wSPR(C, ε) = m` still holds for every `ε ∈ (0, 1)`.)
- **Lean counterexample**: `Papers.arxiv_2411_03451.example_chain_code_half_counterexample` (`Papers/arxiv_2411_03451/WeightedChain.lean`).
- **Formalized statement**: `Papers.arxiv_2411_03451.example_chain_code` (`Papers/arxiv_2411_03451/WeightedChain.lean`), proving `clCode (chainExampleCode m) = m ∧ nrdCode (chainExampleCode m) = 1 ∧ wsprCodeFixed (chainExampleCode m) (fun i ↦ 2 ^ (i.1 + 1)) ε = m` for all `0 < ε < 1/3` (which, together with `clCode_le_wsprCode` and `wsprCode_le_card`, yields `wSPR(C, ε) = m` for all `0 < ε < 1`).

## Source & Attribution

- **Title**: *Redundancy Is All You Need (for CSP Sparsification)*
- **Author(s)**: Joshua Brakensiek, Venkatesan Guruswami
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2411.03451 (`arXiv:2411.03451v2`); arXiv cs.DS (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: The formalization covers every formalizable compiled definition, proposition, lemma, theorem, example, and corollary in Sections 1–8 of `arXiv:2411.03451v2`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). (Sections 1.5–1.8 and Section 9 consist of survey exposition, subsequent-work discussion, and open questions; remarks in §7 discuss algorithmic kernelization and informal extensions.)
- **Explicit bounds and source conditions**:
  - **Polylogarithmic factors**: As detailed in [Formalization Notes](#formalization-notes), the exponent calculation in the proof of Theorem 4.18 (`log_2^5` vs `log_2^7`) together with the `O(log_2 m)` recursion depth adjusts the unweighted sparsification bound from `log_2^6(4m)` to `400 NRD(C) log_2^7(4m) / ε²` (`sprCode_le_precise`, `sprCode_isBigO`, `sprCSP_bounds`). Correspondingly, the unweighted applications in §6, §7, and §8 carry `log_2^7` (or `(log n)^8` for `3LIN*_{ℤ/3ℤ}` and `BCK`), and the weighted sparsification theorems in §5 and §6 establish `wSPR(C, ε) ≤ 4_000_000_000 CL(C) log_2^7(4m) / ε²` (and `log_2^6(4m)` in Corollary 5.19).
  - **Hypotheses made explicit**: As detailed in [Formalization Notes](#formalization-notes), Gilmer's theorem (Theorem 4.7) assumes `2 ≤ |C|`; direct-image projection in Theorem 6.6 item 1 assumes `π` surjective and `P ≠ Set.univ` (alongside the unconditional contravariant minor and bijective projection bounds); the bipartite induction lemma in §7 gives `3 |V| log_2(2|V|)` for all `V` and `6 |V| log_2 |V|` for `2 ≤ |V|`; and the chain-code example in §5 holds for `0 < ε < 1/3` with `w(i) = 2^{i+1}` (and for all `0 < ε < 1` over arbitrary positive weights).

## Shared Mathematical Prerequisites

- `PaperLib/Optimization/GameTheory/ZeroSum.lean` — two-player finite zero-sum matrix game minimax duality (von Neumann).
- `PaperLib/Combinatorics/BlockDesign/BiplaneSixteen.lean` — Kummer's symmetric `(16, 6, 2)` grid biplane on `Fin 4 × Fin 4`, its `IsSymmetricBIBD 16 6 2` proof, transport to arbitrary `16`-element `Finset`s, and the complete `6`-subset pair count `1001`.
- `PaperLib/Combinatorics/ExtremalGraphTheory/PartiteBoxTuran.lean` — the Erdős–Kővári–Sós–Turán `r`-partite box hypergraph extremal bound.
- `PaperLib/InformationTheory/Entropy/Shannon.lean`, `PaperLib/InformationTheory/Entropy/Conditional.lean`, and `PaperLib/InformationTheory/Entropy/SawinCalculus.lean` — base-2 discrete Shannon entropy, conditional entropy chain rules, and supporting analytic lemmas for Sawin's method.
- `PaperLib/Probability/Concentration/MultiplicativeChernoff.lean` — multiplicative Chernoff concentration inequalities.

## Module Inventory

| Source section | Lean module | Main contents |
|:--- |:--- |:--- |
| §2.1–§2.3, §5, §7 | `Papers/arxiv_2411_03451/Defs.lean` | `nrdCSP`, `sprCSP`, `nrdCode`, `sprCode`, `condNrdCSP`, `wsprCode`, `wsprCSP`, `clCode`, `clCSP`, CSP↔code bridges (Propositions 2.5, 2.9, 5.3, 5.11), and auxiliary code-level separation `exists_code_sprCode_lt_nrdCode` |
| §2.4, §3 | `Papers/arxiv_2411_03451/SimpleSparsifier.lean` | Bernoulli Chernoff bounds (Theorem 2.11, Lemmas 2.12–2.13), support bound (Lemma 3.3), and warmup sparsifier (Theorem 3.1) |
| §4.1–§4.2 (prep) | `Papers/arxiv_2411_03451/SawinEntropy.lean` | OR-closure, VC dimension (Proposition 4.3, Lemma 4.4, Corollary 4.5), entropy bound (Proposition 4.6), Bernstein helpers, and Sawin's supporting line |
| §4.2 (certificates) | `Papers/arxiv_2411_03451/SawinCerts.lean` | Four rational-Bernstein positivity certificates for Sawin's transformation |
| §4.2 (Lemma S1) | `Papers/arxiv_2411_03451/SawinSubmod.lean` | Proof of Sawin's binary-OR submodularity inequality (`sawinRatio_submod`) |
| §4.2–§4.3 | `Papers/arxiv_2411_03451/ThetaSparse.lean` | Sawin's theorem (Theorem 4.8), Gilmer's theorem (Theorem 4.7, with `2 ≤ |C|` witness), Corollary 4.9, Lemma 4.12, and Corollary 4.13 |
| §4.4 | `Papers/arxiv_2411_03451/Minimax.lean` | `HasThetaCover`, minimax dichotomy (Proposition 4.14), and iterative sparse removal (Lemma 4.15) |
| §4.5 | `Papers/arxiv_2411_03451/Decomposition.lean` | NRD decomposition theorem (Theorem 4.16) via monovariant (Claim 4.17) |
| §4.6, §1 | `Papers/arxiv_2411_03451/CodeSparsifier.lean` | `thmMainCodePrecise_line1094_counterexample`, `sprCode_le_precise` (Theorem 4.18), `sprCode_isBigO` (Theorem 1.1), and `sprCSP_bounds` (Theorem 1.2) |
| §6 (NRD/CL) | `Papers/arxiv_2411_03451/Applications.lean` | Non-Abelian group codes, Carbonnel maximum-size dichotomy (Theorem 6.2 and chain-length variant), Mal'tsev linear NRD/CL (Theorem 6.4 and chain-length variant), gadget reductions (Theorem 6.6), and projection counterexample |
| §7 | `Papers/arxiv_2411_03451/MatchingVectors.lean` | Conditional NRD, `GEnsemble`, `Ω(n^{1.5})` lower bound, polynomial dimension bound, bipartite induction lemma, and `|V| = 1` counterexample |
| §7–§8 | `Papers/arxiv_2411_03451/UnresolvedPredicates.lean` | `O_p(n^{2 - 2/(2p-1)} log n)` bound, `3LIN*_{ℤ/3ℤ}` NRD (Theorem 1.4), `BCK` upper bound, and quadratic non-representability of `LIN_{k,6,{0,1}}` |
| §6–§8 (SPR) | `Papers/arxiv_2411_03451/UnweightedCorollaries.lean` | Unweighted group (Theorem 6.1), Carbonnel (Theorem 6.3), Mal'tsev (Theorem 6.5), gadget (Theorem 6.7), `3LIN*_{ℤ/3ℤ}` (Theorem 1.4), and `BCK` sparsification corollaries |
| §5 (example/LB/ratio) | `Papers/arxiv_2411_03451/WeightedChain.lean` | Chain-code example (`ε < 1/3` proof and `ε = 9/20` counterexample), Lemma 5.9 (`CL(C) ≤ wSPR(C, ε)`), and bounded-ratio weighted lemma (Lemma 5.15) |
| §5, §1 | `Papers/arxiv_2411_03451/WeightedSparsifier.lean` | Bucketing proof of `wsprCode_bounds` (Theorem 5.4, Theorem 1.3), `wsprCodeFixed_le_of_nonneg`, `wsprCodeFixed_le_log_ratio` (Corollary 5.19), and `wsprCSP_bounds` (Theorem 5.5) |
| §6 (weighted) | `Papers/arxiv_2411_03451/WeightedCorollaries.lean` | Weighted group code sparsification, weighted Carbonnel dichotomy, and weighted Mal'tsev sparsification |
| Discrepancies | `## Formalization Notes` | Compiled-source statement discrepancies, counterexamples, and amended statements |
