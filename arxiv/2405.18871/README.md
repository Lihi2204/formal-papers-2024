# DFAMiner: Mining minimal separating DFAs from labelled samples

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of all mathematical definitions, algorithms, and theorems from
*"DFAMiner: Mining minimal separating DFAs from labelled samples"* (`arXiv:2405.18871`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *DFAMiner: Mining minimal separating DFAs from labelled samples*
- **Author(s)**: Daniele Dell'Erba, Yong Li, Sven Schewe
- **Copyright**: Copyright © 2024 Daniele Dell'Erba, Yong Li, Sven Schewe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.18871 (`arXiv:2405.18871v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Carriers Reused

- `Mathlib.Computability.DFA`: complete deterministic finite automata (`DFA`, `DFA.eval`,
  `DFA.accepts`, `DFA.reindex`, `Language.IsRegular`).
- `TauCeti.Computability.DFAO`: Moore machines / DFAs with output (`TauCeti.DFAO`,
  `TauCeti.DFAO.toDFA`, `TauCeti.DFAO.mem_accepts_toDFA`), used to certify regularity of the
  accepted and rejected languages of finite 3DFAs and to construct separating completions.
- `CslibFrontier.Logics.Propositional.CNF`: propositional CNF formulas (`Cslib.Logic.PL.CNF`,
  `Cslib.Logic.PL.Clause`, `Cslib.Logic.PL.Literal`, `CNF.eval`, `CNF.Satisfiable`,
  `CNF.relabel`, `Clause.imp`), used directly for `φ^N_n`, `φ^τ_n`, and `phiSafety`.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2405_18871.Defs` | `ThreeVal`, `LabelledSample`, `Partial3DFA`, `Multi3DFA`, regularity of finite 3DFA languages, `IsSeparatingDFA`, `IsMinimalSeparatingDFA`, dDFA construction `Multi3DFA.ofPair`. |
| `Papers.arxiv_2405_18871.MyhillNerode` | Sample equivalence `∼_S`, Fact 1 (`finite_sampleEquiv_quotient`), sharp `|prefixes(S)| + 1` bound + sharpness example, Rules 1–2 minimisation, APTA and minimal 3DFA quotient. |
| `Papers.arxiv_2405_18871.IncrementalBuilder` | Lexicographic order helpers, sorted sample lists, and full executable Algorithm 1 (`commonPrefix`, `replaceOrRegister`, `addSuffix`, `processSample`, `runAlgorithm1`). |
| `Papers.arxiv_2405_18871.IncrementalStep` | Core/spine invariants and invariant preservation across `replaceOrRegisterAux`. |
| `Papers.arxiv_2405_18871.IncrementalSuffix` | Specification and invariant preservation across `addSuffix`. |
| `Papers.arxiv_2405_18871.Incremental3DFA` | Theorems 1 & 3 (`incremental3DFA_isMinimal3DFA`, `incremental3DFAOfSorted_isMinimal3DFA`), intermediate `|prefixes(S)|` size bound, and `buildDoubleDFA`. |
| `Papers.arxiv_2405_18871.SATEncoding` | SAT encoding `φ^N_n` (D1–D5), `extractDFA`, Theorem 4 (`phiN_satisfiable_iff`), explicit `O(n^3 |α| + n^2 |Q| |α|)` clause bound, and parity-game safety constraints P1–P7 (`phiSafety`). |
| `Papers.arxiv_2405_18871.BFSRepresentative` | Reachability inflation (`exists_reachable_dfa_same_accepts`), BFS canonical ordering (`exists_bfsCanonical_of_reachable`), BFS representative constraints `φ^τ_n` (B1–B4), Theorem 5 (`phiNRep_and_phiTau_satisfiable_iff`), explicit `O(n^3 + n^2 c^2)` clause bound, and formal disproof of literal B4 (`phiTauLiteral_unsatisfiable`). |
| `Papers.arxiv_2405_18871.DFAMiner` | Size upper bounds (`1 ≤ n* ≤ |Q|`), DFAMiner 3DFA / dDFA / BFS-representative workflows, Theorem 2 (`dfaMiner3DFA_isMinimalSeparatingDFA`, `dfaMinerDDFA_isMinimalSeparatingDFA`, `dfaMinerRep_isMinimalSeparatingDFA`), and Table 1 & 2 benchmark witness (`parityWitness_summary`). |

## Main Results

| Source reference (`main.tex`) | Lean declaration (`Papers.arxiv_2405_18871.*`) |
| :--- | :--- |
| Section 2 (`main.tex:199`): Regularity of finite 3DFA languages | `Partial3DFA.isRegular_accepts`, `Partial3DFA.isRegular_rejects` |
| Fact 1 (`main.tex:213-215`): Finite index of `∼_S` | `finite_sampleEquiv_quotient`, `natCard_sampleEquiv_le` |
| Section 3.1 (`main.tex:233, 258-277`): APTA and Rules 1–2 minimisation | `apta_recognises`, `Partial3DFA.stateEquiv_iff_rules_1_2`, `aptaMinimal_isMinimal3DFA` |
| Theorem 1 (`main.tex:284-286`): Incremental construction produces minimal 3DFA | `incremental3DFA_isMinimal3DFA` |
| Section 3.2 (`main.tex:340-345`): dDFA `N = (D⁺, D⁻)` recognises `S` | `Multi3DFA.ofPair_recognises`, `buildDoubleDFA_recognises` |
| Theorem 2 (`main.tex:351-353`): DFAMiner outputs a minimal separating DFA | `dfaMiner3DFA_isMinimalSeparatingDFA`, `dfaMinerDDFA_isMinimalSeparatingDFA`, `dfaMinerRep_isMinimalSeparatingDFA` |
| Section 3.2 (`main.tex:356`): Intermediate 3DFA size `≤ |prefixes(S)|` | `foldl_processSample_card_le_prefixes` |
| Algorithm 1 & Theorem 3 (`main.tex:588-623`): Algorithm 1 minimality | `incremental3DFAOfSorted_isMinimal3DFA` |
| Appendix B.1 (`main.tex:638`): Separating DFA size bound `0 < n* ≤ |Q|` | `minSeparatingSize_pos`, `minSeparatingSize_le_incremental3DFA`, `minSeparatingSize_le_dDFA` |
| Theorem 4 (`main.tex:677-680`) & clause bound (`main.tex:682`) | `phiN_satisfiable_iff`, `phiN_satisfiable_iff_sample`, `phiN_length_le` |
| Theorem 5 (`main.tex:740-743`) & clause bound (`main.tex:745`) | `phiNRep_and_phiTau_satisfiable_iff`, `phiNRep_and_phiTau_satisfiable_iff_sample`, `phiTau_length_le` |
| Appendix C.2 (`main.tex:910-946`): Parity-game safety/co-safety encoding P1–P7 | `phiSafety`, `eval_phiSafety_eq_true_iff` |
| Tables 1 & 2 (`main.tex:493-508, 871`): 2-colour length-3 parity benchmark | `parityWitness_summary` (`#Pos = 3, #Neg = 5, APTA = 15, 3DFA = 8, dDFA = 12, Min-DFA = 3`) |

## Formalization Notes

Two minor formal discrepancies in `arXiv:2405.18871` were encountered during formalization and are
resolved with explicit, compiling witnesses under standard Lean axioms:

1. **Constraint B4 in the BFS representative encoding (`main.tex:736`, `arXiv:2405.18871`)**:
   - *Source text*: Constraint B4 states *"for each node $0 \le i < n$ in the BFS tree, we have that $\bigvee_{0 \le j < i} p_{j, i}$ holds."*
   - *Discrepancy*: Including the initial state $i = 0$ introduces the empty disjunction $\bot$, rendering the literal conjunction $\phi^{\mathcal{N}}_n \land \phi^{\tau}_{n,\mathrm{literal}}$ unsatisfiable for every $n > 0$ (and the subscript order $p_{j,i}$ reverses the convention $p_{j,i} \iff \text{}j \text{ is a child of } i\text{''}$ declared at `main.tex:717` and used in B1.1, B1.2, and B2.2).
   - *Formal witness*: `Papers.arxiv_2405_18871.phiTauLiteral_unsatisfiable` proves unsatisfiability for all $n > 0$ and all `Multi3DFA`s, and `Papers.arxiv_2405_18871.phiTauLiteral_counterexample` exhibits the concrete non-vacuous instance $S = (\{\varepsilon\}, \emptyset)$ over $\Sigma = \{0\}$ with $n = 1$ where a 1-state separating DFA exists yet literal $\phi^{\mathcal{N}}_1 \land \phi^{\tau}_{1,\mathrm{literal}}$ is unsatisfiable.
   - *Resolution*: `clausesB4` restricts the quantifier to non-initial states $1 \le j < n$ with $\bigvee_{0 \le i < j} p_{j, i}$, under which Theorem 5 holds (`phiNRep_and_phiTau_satisfiable_iff`).

2. **Upper bound on the index of $\sim_S$ preceding Fact 1 (`main.tex:212`, `arXiv:2405.18871`)**:
   - *Source text*: Prior to Fact 1, the text remarks that the number of equivalence classes of $\sim_S$ over $\Sigma^*$ is at most $|\mathsf{prefixes}(S)|$.
   - *Discrepancy*: Every word outside $\mathsf{prefixes}(S)$ has constant don't-care suffix behaviour and forms one additional dead equivalence class, so the sharp bound over $\Sigma^*$ is $|\mathsf{prefixes}(S)| + 1$ rather than $|\mathsf{prefixes}(S)|$.
   - *Formal witness*: `Papers.arxiv_2405_18871.sampleEquiv_index_exceeds_prefixes_example` proves that on $S = (\{[0]\}, \emptyset)$ over $\Sigma = \mathrm{Fin}\,1$, $|\mathsf{prefixes}(S)| = 2$ whereas $|\Sigma^* / {\sim_S}| = 3$.
   - *Resolution*: `natCard_sampleEquiv_le` proves $|\Sigma^* / {\sim_S}| \le |\mathsf{prefixes}(S)| + 1$, from which Fact 1 (`finite_sampleEquiv_quotient`) follows unconditionally.

3. **Minor boundary and notation clarifications**:
   - In B1.2 (`main.tex:726`) and B2.2 (`main.tex:733`), references to state $j + 1$ are guarded by $j + 1 < n$ (matching the index range $\{0, \dots, n - 1\}$), and prose requirement A1.2 (`main.tex:702`) is interpreted as $i \le k$ consistently with the sibling constraint B2.2 (`main.tex:733`).
   - In Algorithm 1 (`main.tex:602`), the final call `replace_or_register(ι)` is guarded by `has_children(ι)` so that empty and $\{\varepsilon\}$-only samples are handled uniformly.
   - In Appendix C.2 constraint P1 (`main.tex:925`), the apparent typographical `\odd{s}` is formalised as `\odd{c}` matching the alphabet $[0, c - 1]$ (`main.tex:916, 919`).
   - Theorems 4 and 5 (`main.tex:677-680, 740-743`) inherit the standing hypotheses $0 < n$ (`main.tex:638, 643`) and $0 < c$ (`main.tex:695`).
