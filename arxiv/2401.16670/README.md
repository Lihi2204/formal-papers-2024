# Combinatorial Games Played Randomly: Chomp and Nim (`arXiv:2401.16670`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies and minor algebraic/typographical slips observed while formalizing Pat Devlin and Paulina Trifonova, *Combinatorial games played randomly: Chomp and nim* (`arXiv:2401.16670`, compiled file `RandomChomp.tex`). All mathematical conclusions of the paper remain valid with the minor domain or algebraic adjustments noted below.

### 1. Upper Bound in Theorem `\ref{chomp:corollary}` at $k = 1$ (`RandomChomp.tex:165–168`)

- **Source statement**: Theorem `\ref{chomp:corollary}` states that for all integers $n \ge k \ge 1$ with $(n, k) \neq (1, 1)$,
  $$P(n, k) \le \frac{1}{2} - \frac{(n + 1 - k)\sqrt{k}}{(n + k)(n + k - 1)(n + k - 2)} < \frac{1}{2}.$$
- **Discrepancy & counterexample**: At $k = 1$, Theorem `\ref{chomp:probability}` gives
  $$P(n, 1) = \frac{1}{2} - \frac{n - 1}{0! \cdot (n + 1) n (n - 1)} = \frac{1}{2} - \frac{1}{n(n + 1)}$$
  for all $n \ge 2$, whereas substituting $k = 1$ into the stated upper bound gives
  $$\frac{1}{2} - \frac{n}{(n + 1) n (n - 1)} = \frac{1}{2} - \frac{1}{(n + 1)(n - 1)} < \frac{1}{2} - \frac{1}{n(n + 1)} = P(n, 1).$$
  Specifically, at $(n, k) = (2, 1)$, $P(2, 1) = 1/3$, whereas the right-hand side evaluates to $1/2 - 2/(3 \cdot 2 \cdot 1) = 1/6 < 1/3$. In the proof (`RandomChomp.tex:409–424`), the central binomial estimate $\sqrt{k} \le 4^{k-1}[(k-1)!]^2 / (2(k-1))!$ requires $k \ge 2$ (at $k = 1$, both sides equal $1$, so the proof's step $\sqrt{k} \le \sqrt{2(k - 1)}$ at line 411 fails at $k = 1$).
- **Formalization**:
  - `Papers.arxiv_2401_16670.twoRowWinProb_two_one_counterexample` (`Papers/arxiv_2401_16670/TwoRowAsymptotics.lean`) machine-checks $P(2, 1) = 1/3$ and refutes the stated upper bound at $(2, 1)$.
  - `Papers.arxiv_2401_16670.twoRowWinProb_le_asymptotic` proves the stated upper bound for all $n \ge k \ge 2$.
  - `Papers.arxiv_2401_16670.twoRowWinProb_lt_half` proves the strict inequality $P(n, k) < 1/2$ for all $n \ge k \ge 1$ with $(n, k) \neq (1, 1)$ (using $P(n, 1) = 1/2 - 1/(n(n + 1)) < 1/2$ at $k = 1$).

### 2. Telescoping Index in the Proof of Lemma `\ref{lemma:induction}` (`RandomChomp.tex:369`)

- **Source statement**: For $g(n, k) = \sum_{j=k}^{n-1} C(j, k)$, the proof writes $g(n + 1, k) - g(n, k) = C(n + 1, k)$.
- **Note**: Because $g(n + 1, k) = \sum_{j=k}^n C(j, k)$ and $g(n, k) = \sum_{j=k}^{n-1} C(j, k)$, their difference is $C(n, k)$ rather than $C(n + 1, k)$.
- **Formalization**: Formalized accurately as `twoRowAuxG (n + 1) k - twoRowAuxG n k = twoRowTerm n k` in `Papers.arxiv_2401_16670.twoRowAuxG_step` (`Papers/arxiv_2401_16670/TwoRowFormula.lean`).

### 3. Omitted $k = 1$ Terms in the Base Case of Lemma `\ref{lemma:induction}` (`RandomChomp.tex:376`)

- **Source statement**: In the induction on $k \ge 2$ for
  $$(n + k) C(n, k) = \frac{1}{2} - \sum_{j=1}^{k-1} C(j, j) - \sum_{j=1}^{k-1} C(n, j) - g(n, k),$$
  the $k = 2$ base case is written as $(n + 2) C(n, 2) = 1/2 - g(n, 2)$.
- **Note**: At $k = 2$, the two sums over $1 \le j \le k - 1$ contribute $-C(1, 1) - C(n, 1) = 0 - 1/(n(n + 1))$, so the identity is $(n + 2) C(n, 2) = 1/2 - C(1, 1) - C(n, 1) - g(n, 2)$ (e.g., at $n = 2$, $(2 + 2) C(2, 2) = 1/3 = 1/2 - 0 - 1/6 - 0$, whereas $1/2 - g(2, 2) = 1/2$).
- **Formalization**: Formalized with the complete $j = 1$ terms in `Papers.arxiv_2401_16670.twoRowAuxG_identity` (`Papers/arxiv_2401_16670/TwoRowFormula.lean`).

### 4. Intermediate Algebra in the Proof of Theorem `\ref{chomp:corollary}` (`RandomChomp.tex:389, 401`)

- **Source statements**:
  1. Line 389 writes $(k^2 + k)\alpha_k - 3k^2 \beta_k + \beta_k = -\beta_{k+1} + (k^2 + k)\beta_k \le -\beta_{k+1}$.
  2. Line 401 writes $4k^2 \alpha_k \le 4(k + 1)k\alpha_k - (k - 1)\alpha_k \le \alpha_{k+1} \le 4(k + 1)k\alpha_k$.
- **Discrepancies**:
  1. Since $-\beta_{k+1} = k(k + 1)\alpha_k - (4k^2 - k - 1)\beta_k$, expanding $(k^2 + k)\alpha_k - 3k^2 \beta_k + \beta_k$ gives $-\beta_{k+1} + (k^2 - k)\beta_k$ rather than $-\beta_{k+1} + (k^2 + k)\beta_k$; for $k \ge 2$ and $\beta_k < 0$, $(k^2 - k)\beta_k \le 0$ still yields the desired inequality $\alpha_{k+1} \le -\beta_{k+1}$.
  2. For $k \ge 2$, $4(k + 1)k - (k - 1) = 4k^2 + 3k + 1 > 4k^2 + 1$, so $4(k + 1)k\alpha_k - (k - 1)\alpha_k$ exceeds $\alpha_{k+1}$ (for instance, at $k = 2$, $4 \cdot 3 \cdot 2 \cdot \alpha_2 - \alpha_2 = 92 > 68 = \alpha_3$). Using $\alpha_{k+1} = (4k^2 + k)\alpha_k + \beta_k \ge (4k^2 + 1)\alpha_k \ge 4k^2 \alpha_k$ directly yields $4k^2 \alpha_k \le \alpha_{k+1}$.
- **Formalization**: Both inequalities are proved with corrected intermediate algebra in `Papers.arxiv_2401_16670.alphaSeq_pos_and_neg_betaSeq` and `Papers.arxiv_2401_16670.alphaSeq_bounds` (`Papers/arxiv_2401_16670/TwoRowAsymptotics.lean`).

### 5. Minor Typographical Omissions (`RandomChomp.tex:258, 298`)

- **Line 258**: Defines lexicographic comparison $(a, b) \preceq_{\mathrm{lex}} (c, d)$ via "$a < c$ or $a = c$ and $b \le c$" (a typo for $b \le d$). Formalized with $b \le d$ in `Papers/arxiv_2401_16670/ChompGame.lean`.
- **Line 298**: The closing prose summary writes $\mathbb{E}[B'] = (1/2 + o(1)) \log(|B|)$ with the exponent $2$ omitted, whereas Theorem `\ref{chomp:extremal shapes}` (`RandomChomp.tex:78`) and the intermediate step (`RandomChomp.tex:286`) carry the square. Formalized with $(H_N)^2$ in `Papers/arxiv_2401_16670/ChompExtremal.lean`.

## Source & Attribution

- **Title**: *Combinatorial games played randomly: Chomp and nim*
- **Author(s)**: Pat Devlin, Paulina Trifonova
- **Copyright**: Copyright © 2024 Pat Devlin, Paulina Trifonova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.16670 (`arXiv:2401.16670v1`); arXiv math.CO (2024), submitted 2024-01-29 (single version staged).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all compiled theorems, lemmas, and definitions in `RandomChomp.tex` (`arXiv:2401.16670`), proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero custom axioms:

- **Random Chomp game dynamics & expected length** (`Papers/arxiv_2401_16670/ChompGame.lean`): models Chomp boards as finite Young diagrams (`YoungDiagram`), constructs the uniform-move discrete-time Markov chain (`chompKernel`, `chompPathLaw`) and absorption turn count (`chompTurns`, `chompTurnsLaw`), proves the one-step Markov recurrences for expected length and win probability, establishes the exact expected game length $\mathbb{E}[B] = \sum_{(x, y) \in B} \frac{1}{xy}$ (Theorem 1) and rectangular product $H_m H_n$, and proves the single-row harmonic lower bound $H_{|B|} \le \mathbb{E}[B]$ (Theorem 2, lower bound).
- **Extremal Chomp boards & asymptotics** (`Papers/arxiv_2401_16670/ChompExtremal.lean`): defines the hyperbolic boards $\mathcal{P}_t$ and greedy extremal boards of arbitrary size $N$, proves optimality over all boards of cardinality $N$, and establishes the sharp asymptotic upper bound $\mathbb{E}[B] \le (1/2 + o(1)) H_N^2$ with explicit minimum and maximum attainment for every $N \in \mathbb{N}$ (Theorem 2), building on Dirichlet's hyperbola method and divisor summatory asymptotics in `PaperLib.NumberTheory.ArithmeticFunction.DirichletHyperbola`.
- **Two-rowed Chomp exact win probabilities** (`Papers/arxiv_2401_16670/TwoRowFormula.lean`): derives the exact closed-form first-player win probability $P(n, k)$ on two-row boards via the mutual integer recurrence $(\alpha_k, \beta_k)$, its $2 \times 2$ matrix-vector form, verified values for $k = 1, \dots, 8$, and the telescoping induction identity (Lemma 1 and Theorem 3).
- **Two-rowed Chomp asymptotics & conjectures** (`Papers/arxiv_2401_16670/TwoRowAsymptotics.lean`): proves growth bounds on $\alpha_k$ and $\beta_k$ and central-binomial square-root estimates to establish upper and lower bounds on $P(n, k)$ (Theorem 4, including the repaired $n \ge k \ge 2$ upper bound and a machine-checked refutation at $(n, k) = (2, 1)$), states both open conjectures from the paper (`randomChompLtHalfConjecture` and `randomChompAsymptoticLtHalfConjecture`) as explicit `Prop` definitions, proves their implication, and proves both conjectures unconditionally for all boards having at most two rows.
- **Random Nim under normal and misère play** (`Papers/arxiv_2401_16670/RandomNim.lean`): formalizes $k$-pile random Nim for general pile-selection policies (including standard uniform move selection) under both normal and misère play rules, proves the exact coupling of per-pile turn counts to $k$ independent one-row Chomp games via product measures (`MeasureTheory.Measure.pi`) and mutual independence (`ProbabilityTheory.iIndepFun`), and derives the expected length $\sum_{i=1}^k H_{s_i}$, deterministic $k$-turn parity when all piles have size $1$, and fair $1/2$ win probability whenever any pile has size greater than $1$ (Theorem 5).

## Module Structure

| Module | Role |
|:--- |:--- |
| `Papers/arxiv_2401_16670.lean` | Umbrella module re-exporting all five formalization modules |
| `Papers/arxiv_2401_16670/ChompGame.lean` | Chomp Markov chain, recurrences, Theorem 1, and Theorem 2 lower bound |
| `Papers/arxiv_2401_16670/ChompExtremal.lean` | Hyperbolic boards, greedy extremal boards, and Theorem 2 upper bound & attainment |
| `Papers/arxiv_2401_16670/TwoRowFormula.lean` | Two-row mutual recurrence $(\alpha_k, \beta_k)$, Lemma 1, and Theorem 3 |
| `Papers/arxiv_2401_16670/TwoRowAsymptotics.lean` | Sequence growth bounds, Theorem 4, formalization note counterexample, and Conjectures 1 & 2 |
| `Papers/arxiv_2401_16670/RandomNim.lean` | General/uniform random Nim, coupling to 1-row Chomp, and Theorem 5 |

## Correspondence with `RandomChomp.tex`

| Paper Reference (`RandomChomp.tex`) | Lean Declaration(s) (`Papers.arxiv_2401_16670`) |
|:--- |:--- |
| Eq. `\eqref{eqn:chomp-expectation-recurrence}` (line 211) | `expectedTurns_succ` (`ChompGame.lean`) |
| Eq. `\eqref{eqn:chomp-probability-recurrence}` (line 217) | `winProb_succ` (`ChompGame.lean`) |
| Theorem `\ref{chomp:expected}` (Theorem 1, line 63) | `expectedTurns_eq_sum_cells`, `expectedTurns_rectBoard` (`ChompGame.lean`) |
| Theorem `\ref{chomp:extremal shapes}` (Theorem 2, line 75) | `harmonic_le_expectedTurns`, `expectedTurns_rowBoard` (`ChompGame.lean`), `expectedTurns_le_extremalBoard`, `tendsto_expectedTurns_extremalBoard_div_harmonic_sq`, `extremal_expectedTurns_bounds_and_attainment` (`ChompExtremal.lean`) |
| Theorem `\ref{chomp:probability}` (Theorem 3, line 85) | `twoRowWinProb_eq_zero_row`, `twoRowWinProb_one_one`, `twoRowWinProb_eq`, `twoRowWinProb_eq_formula` (`TwoRowFormula.lean`) |
| Matrix form & $P(n, 4)$ (lines 106–128) | `alphaBetaMatrix_mulVec`, `twoRowWinProb_four` (`TwoRowFormula.lean`) |
| Table `\ref{table:sequence values}` (Table 1, line 131) | `alphaSeq_betaSeq_table1` (`TwoRowFormula.lean`) |
| Lemma `\ref{lemma:induction}` (Lemma 1, line 343) | `twoRowAuxG_step`, `twoRowAuxG_eq_sum`, `twoRowAuxG_identity`, `twoRowTerm_induction_identity` (`TwoRowFormula.lean`) |
| Theorem `\ref{chomp:corollary}` (Theorem 4, line 154) | `alphaSeq_pos_and_neg_betaSeq`, `alphaSeq_bounds`, `centralBinom_ratio_bounds`, `twoRowWinProb_le_half`, `twoRowWinProb_lt_half`, `twoRowWinProb_le_asymptotic`, `twoRowWinProb_ge_asymptotic`, `twoRowWinProb_two_one_counterexample` (`TwoRowAsymptotics.lean`) |
| Conjecture 1 (line 177) | `randomChompLtHalfConjecture`, `twoRow_randomChompLtHalf` (`TwoRowAsymptotics.lean`) |
| Conjecture 2 (line 182) | `randomChompAsymptoticLtHalfConjecture`, `randomChompAsymptoticLtHalfConjecture_imp_ltHalf`, `twoRow_randomChompAsymptoticLtHalf` (`TwoRowAsymptotics.lean`) |
| Theorem `\ref{theorem:nim}` (Theorem 5, line 190) | `nimExpectedTurns_eq_sum_harmonic`, `nimWinProb_of_all_one`, `nimWinProb_eq_half_of_exists_one_lt`, `random_nim_main`, `uniform_random_nim_main` (`RandomNim.lean`) |
