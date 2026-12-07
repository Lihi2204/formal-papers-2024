# Formalization of `arXiv:2410.05247v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Stanislav Morozov, Dmitry Zheltkov, and Alexander Osinsky, *Accelerated alternating minimization algorithm for low-rank approximations in the Chebyshev norm* (`arXiv:2410.05247v2`).

## Formalization Notes

The notes below record verified mathematical discrepancies in Stanislav Morozov, Dmitry Zheltkov, and Alexander Osinsky, *Accelerated alternating minimization algorithm for low-rank approximations in the Chebyshev norm* (`arXiv:2410.05247v2`, compiled main file `wileyNJDv5_AMA.tex`).

### Missing correctness hypothesis at the limit point in Lemma 12 and Theorem 8

#### Compiled location
- `wileyNJDv5_AMA.tex`, Appendix A, Lemma 12
- `wileyNJDv5_AMA.tex`, Section 6.2, Theorem 8 (proof in Appendix A)

#### Issue
Both Lemma 12 and Theorem 8 assume that the alternating minimization method starting from $V^{(0)} = V$ is correct (all iterates $U^{(t)}, V^{(t)}$ are Chebyshev) and that a limit point $\Xi$ of the normalized sequence $\Xi^{(t)} = V^{(t)} / \|V^{(t)}\|_C$ is Chebyshev, **without** assuming that the alternating minimization method starting from $\Xi$ is itself correct (i.e., that all iterates generated from initial point $\Xi$ remain Chebyshev).

As the paper itself notes in Section 6.1 of `wileyNJDv5_AMA.tex`, a Chebyshev matrix $\Xi$ need not have $\phi(A, \Xi)$ Chebyshev. In the proof of Lemma 12 (Appendix A), the argument invokes upper semi-continuity of $E(A, \cdot)$ at $\Xi$ (Lemma 6(iii)) and then passes $E(A, \Xi) = \|A - \phi(A, \Xi)\Xi^T\|_C$ to Lemma 13, both of which explicitly require the alternating minimization method starting from $\Xi$ to be correct.

Without this hypothesis, alternating minimization starting from $\Xi$ need not be correct and the $2$-way alternance conclusion of Theorem 8 fails: there exists a $6 \times 6$ real matrix $A$ with $\mathrm{rank}\, A = 4 > 2$ and a Chebyshev $6 \times 2$ initial matrix $V^{(0)}$ such that:
1. every iterate $(U^{(t)}, V^{(t)})$ generated from $V^{(0)}$ is Chebyshev (`IsAMCorrect A V^{(0)}`);
2. the normalized sequence $\Xi^{(t)} = V^{(t)} / \|V^{(t)}\|_C$ converges to a Chebyshev limit matrix $\Xi$;
3. yet $\phi(A, \Xi)$ has repeated rows and is **not** Chebyshev, so alternating minimization starting from $\Xi$ is **not** correct (`¬ IsAMCorrect A Ξ`)—leaving $E(A, \Xi)$ ill-defined under Definition 3 and Lemma 6(iii) inapplicable in Lemma 12—and $(A, \phi(A, \Xi), \Xi)$ does **not** possess a $2$-way alternance of rank $2$ (every $3$-row submatrix of $\phi(A, \Xi)$ has a vanishing $2 \times 2$ row-omission minor), directly disproving the unmodified statement of Theorem 8.

#### Formal counterexample
Formalized in `Papers/arxiv_2410_05247/ErrataWitnesses.lean` as `Papers.arxiv_2410_05247.counterexample_unrepaired_2d_alternance`, using the explicit $6 \times 6$ integer block matrix $A_0 = \begin{bmatrix} B + p q^T & B - p q^T \\ B - p q^T & B + p q^T \end{bmatrix}$ (`errataA`) with
$$
B = \begin{bmatrix} 1 & 2 & 0 \\ 2 & 0 & 1 \\ 0 & 1 & 2 \end{bmatrix}, \qquad p = (1, 1, 1)^T, \qquad q = (1, 2, 4)^T,
$$
and initial $6 \times 2$ Chebyshev matrix `errataV0` with rows $(v_k^{(0)}, \pm q_k)$ where $v^{(0)} = (11/10, 1, 9/10)^T$.

#### Formalization
Adding the hypothesis that the alternating minimization method starting from the limit point $\Xi$ is correct (`IsAMCorrect A Ξ`, i.e., all iterates generated from $\Xi$ are Chebyshev) restores both Lemma 12 (`Papers.arxiv_2410_05247.existence_alternance1` in `Papers/arxiv_2410_05247/AlternatingMin.lean`) and Theorem 8 (`Papers.arxiv_2410_05247.two_way_alternance_of_limit_point` in `Papers/arxiv_2410_05247/MainTheorems.lean`).

## Source & Attribution

- **Title**: *Accelerated alternating minimization algorithm for low-rank approximations in the Chebyshev norm*
- **Author(s)**: Stanislav Morozov, Dmitry Zheltkov, Alexander Osinsky
- **Copyright**: Copyright © 2024–2025 Stanislav Morozov, Dmitry Zheltkov, Alexander Osinsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.05247 (`arXiv:2410.05247v2`); arXiv math.NA (2024; v2, 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, lemma, theorem, algorithm correctness property, and proof from the compiled manuscript (`wileyNJDv5_AMA.tex`) is formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems or conjecture hypotheses.

- Section 7 reports empirical numerical experiments (grayscale image approximation, Hilbert matrices, identity matrices, and function-generated matrices) containing no theorems or proofs; these empirical benchmarks are outside the mathematical theorem inventory.
- As documented in `## Formalization Notes`, Lemma 12 (Appendix A) and Theorem 8 (Section 6.2) require the additional hypothesis `IsAMCorrect A Ξ` (that alternating minimization starting from the limit point `Ξ` remains Chebyshev). Without it, an explicit $6 \times 6$, rank-$2$ counterexample in `ErrataWitnesses.lean` exhibits a Chebyshev limit `Ξ` for which `phi A Ξ` is not Chebyshev and `IsAMCorrect A Ξ` fails (leaving $E(A, \Xi)$ ill-defined under Definition 3 and Lemma 6(iii) inapplicable in Lemma 12) and directly disproves the unmodified $2$-way alternance conclusion of Theorem 8. The amended statements are formally proved in `AlternatingMin.lean` and `MainTheorems.lean`.

## Module Map

### Shared Library Prerequisites (`PaperLib/`)
- `PaperLib/NumericalAnalysis/Approximation/ChebyshevMatrix.lean`: discrete Haar/Chebyshev matrices (`Matrix.IsChebyshev`, Definition 1), best uniform approximation existence, uniqueness, and continuity (Theorem 1), active-point count (Lemma 1), characteristic sets (Definition 2, Theorem 2), and the Remez–Kolmogorov optimality criterion (Theorem 3).
- `PaperLib/NumericalAnalysis/Approximation/DzyadykFormula.lean`: row-omission minors (`Matrix.omitRowDet`), Dzyadyk's explicit `(r + 1) × r` best uniform approximation formula (Theorem 4), orthogonal complement minor identity (Lemma 2), and null-vector error formula (Lemma 3).

### Paper Formalization (`Papers/arxiv_2410_05247/`)
- `Papers/arxiv_2410_05247.lean`: public umbrella exporting all paper modules.
- `Papers/arxiv_2410_05247/Defs.lean`: elementwise matrix Chebyshev norm utilities, `AlternatingSigns`, `phi`/`psi` operators, alternating minimization sequences (`amStep`, `amV`, `amU`, `IsAMCorrect`, `IsAlternatingMinimization`), limit error `amLimitError`, active sets (`activeSet`, `activeRows`, `activeCols`), and `HasTwoWayAlternance` (Definitions 3 and 4).
- `Papers/arxiv_2410_05247/Equioscillation.lean`: Section 4 classical polynomial equioscillation bridge (Theorem 5), `(r + 1) × r` and `n × r` discrete equioscillation criteria (Lemma 4, Theorem 6), and rectangular Vandermonde reduction.
- `Papers/arxiv_2410_05247/InterchangeSign.lean`: Appendix B four-minor sign incompatibility (Lemma 14), replacement sign-table propagation (Lemma 15), alternating-row existence (Lemma 16), row-interchange sign-alternation (Lemma 9), and permutation/sorting invariance.
- `Papers/arxiv_2410_05247/AcceleratedAlg.lean`: Section 5 full QR representation (`SmallQR`), `O(r^2)` small-problem solver (Algorithm 1), rank-1 null-vector update and candidate error evaluation (Algorithm 2), strict error increase theorem, rank-1 QR update, and finite convergence of the accelerated best uniform approximation algorithm (Algorithm 3).
- `Papers/arxiv_2410_05247/AlternatingMin.lean`: Section 6.1 and Appendix A monotonicity and scaling invariance (Lemma 5), limit error properties and upper semi-continuity (Lemma 6), renormalized iteration equivalence (Algorithm 4), active-set and backward-propagation lemmas (Lemmas 7, 8, 10, and 11), and limit-point/stabilization lemmas (repaired Lemma 12, Lemma 13).
- `Papers/arxiv_2410_05247/MainTheorems.lean`: Section 6.2 main theorems (`necessary_cond` for Theorem 7 and `two_way_alternance_of_limit_point` for repaired Theorem 8) plus a concrete non-degenerate `3 × 3`, rank-`1` joint-satisfiability witness (`witness_necessary_cond_and_2d_alternance`).
- `Papers/arxiv_2410_05247/ErrataWitnesses.lean`: explicit `6 × 6`, rank-`2` counterexample (`counterexample_unrepaired_2d_alternance`) showing that omitting `IsAMCorrect A Ξ` breaks Chebyshevness and alternating-minimization correctness at `Ξ` (leaving `E(A, Ξ)` ill-defined in Lemma 12) and directly disproves Theorem 8.
