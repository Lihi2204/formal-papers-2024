# Constructing Segments of Quadratic Length in $\mathrm{Spec}(T_n)$ Through Segments of Linear Length

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Artem Kravchuk's preprint *"Constructing segments of quadratic length in $Spec(T_n)$ through segments of linear length"* (`arXiv:2404.00410v1`).

## Formalization Notes

The notes below record statement and proof discrepancies observed while formalizing Artem Kravchuk's preprint *"Constructing segments of quadratic length in $Spec(T_n)$ through segments of linear length"* (`arXiv:2404.00410v1`).

### 1. Range of $n - n_1 \ge 31$ in the Proof of Theorem 4 (`main.tex`, Section 3, lines 260–263)

#### Source Location

`main.tex` (`arXiv:2404.00410v1`), Section 3, proof of Theorem , lines 260–263:

> *"By Theorem \ref{th-3}, we have that if $n-n_1 \geqslant 31$, then $[-(n-n_1), n-n_1] \in Spec(T_{n-n_1})$. Moreover, by Corollary \ref{cor-1}, to cover the segment $[-(n-n_1), n-n_1]$ we are able to choose such partitions that their first part does not exceed $\frac{n-n_1 + 3}{2}$. Inequality $n_1 \geqslant \frac{n-n_1 + 3}{2}$ can be rewritten as $n_1 \geqslant \frac{n}{3} + 1$. So, if $n_1 \geqslant \frac{n}{3} + 1$ and $n-n_1 \geqslant 31$, then $[-(n-n_1), (n-n_1)] \in \bm{\lambda_{n_1}}$.*
>
> *Thus, for any natural $n_1 \in [\frac{n}{3} + 1, \frac{2n+1}{3}]$ and $n-n_1 \geqslant 31$ we have that $[C_{n_1-1}^2 - 2(n-n_1), C_{n_1}^2]\in Spec(T_n)$. Therefore, $[C_{\lceil \frac{n}{3} \rceil + 1}^2 - 2(n - \lceil \frac{n}{3} \rceil - 1), C_{\lfloor \frac{2n + 1}{3} \rfloor}^2] \in Spec(T_n)$ when $n-n_1 \geqslant 31$. ... The inequalities $n - n_1 \geqslant 31$ and $n_1\geqslant \frac{n}{3} + 1$ imply that $n \geqslant 48$, which completes the proof."*

#### Note

1. **Quantifier mismatch on $n_1$**: The system of inequalities $n - n_1 \ge 31$ and $n_1 \ge \frac{n}{3} + 1$ has a *solution* $n_1$ (at the lower endpoint $n_1 = \lceil \frac{n}{3} \rceil + 1$) whenever $n \ge 48$. However, to cover the entire interval up to the upper endpoint $n_1 = \lfloor \frac{2n + 1}{3} \rfloor$, the proof requires $n - n_1 \ge 31$ to hold for *every* integer $n_1 \in \bigl[\lceil \frac{n}{3} \rceil + 1, \lfloor \frac{2n + 1}{3} \rfloor\bigr]$, which requires
   \[
     n - \left\lfloor \frac{2n + 1}{3} \right\rfloor \ge 31 \iff n \ge 92.
   \]
2. **Failure of $[-(n - n_1), n - n_1] \subseteq \mathrm{Spec}(T_{n - n_1})$ for $48 \le n \le 91$**: For $48 \le n \le 91$, the upper endpoint $n_1 = \lfloor \frac{2n + 1}{3} \rfloor$ gives $n - n_1 \in [16, 30]$, where Theorem  does not apply. In particular, at $n = 48$ and $n_1 = \lfloor \frac{2 \cdot 48 + 1}{3} \rfloor = 32$, we have $n - n_1 = 16$ and
   \[
     7 \notin \mathrm{Spec}(T_{16})
   \]
   (and similarly at $n = 48, n_1 = 30$, $n - n_1 = 18$ with $4, 16 \notin \mathrm{Spec}(T_{18})$). Thus $[-(n - n_1), n - n_1] \not\subseteq \bm{\lambda_{n_1}}$ at those pairs $(n, n_1)$.

#### Formal Counterexample and Full Proof of Theorem 4

- **Formal Counterexample** (`Papers.arxiv_2404_00410.erratum_seven_notMem_spectrum_transpositionGraph_16` and `Papers.arxiv_2404_00410.erratum_theorem_4_proof_gap_at_48` in [MainTheorems.lean](Papers/arxiv_2404_00410/MainTheorems.lean)): A pruned branch-and-bound verification over all integer partitions of $16$ proves formally that $(7 : \mathbb{R}) \notin \mathrm{Spec}(T_{16})$, giving a counterexample to $[-(48 - n_1), 48 - n_1] \subseteq \mathrm{Spec}(T_{48 - n_1})$ at the valid parameter $n = 48 \ge 48$, $n_1 = \lfloor (2 \cdot 48 + 1)/3 \rfloor = 32$.
- **Validity and Complete Proof of Theorem 4 for All $n \ge 48$** (`Papers.arxiv_2404_00410.theorem_4` and `Papers.arxiv_2404_00410.theorem_4_of_ge_92` in [MainTheorems.lean](Papers/arxiv_2404_00410/MainTheorems.lean)): Despite the gap in the proof for $48 \le n \le 91$, the statement of Theorem  holds unconditionally for **all** $n \ge 48$:
  - For $n \ge 92$ (and whenever $n - n_1 \ge 31$), the proof's direct reduction via Corollary  and Lemma  goes through verbatim (`theorem_4_of_ge_92`).
  - For $48 \le n \le 91$, $d = n - n_1$ ranges over $[16, 30]$:
    - For $d \in \{17\} \cup \{19, \dots, 30\}$, $[-d, d] \subseteq \mathrm{Spec}(T_d)$ still holds via partitions of $d$ whose first part is at most $\lfloor (d + 3)/2 \rfloor \le n_1$.
    - For $d = 16$ ($n \in \{48, 49\}$) and $d = 18$ ($48 \le n \le 55$), the remaining target integers $C_{n_1}^2 - 16 \pm 7$ and $C_{n_1}^2 - 18 \pm \{4, 16\}$ are realized directly by partitions of $n$ with first part $n_1 - 1$.

### 2. Minor Typographical Notes (Non-Formalization notes)

The following minor LaTeX slips in `main.tex` do not affect any theorem statement or proof validity:

- **Section 2, Corollary  (line 200)**: The statement text reads `used in the proof of Lemma \ref{s_1_lemma}` where `Lemma \ref{lemma-s2}` is intended (as reflected in the proof on line 375).
- **Section 4, Proof of Lemma  (lines 331, 345, 357)**: The inline formulas write $\lambda(p) = \lambda(p_l) + f(t_1, t_2, l)$ instead of $\lambda(p) = \lambda(p_l) - f(t_1, t_2, l)$ matching the definition of $f(t_1, t_2, l)$ in Lemma  (line 277).
- **Section 5, Discussion prose (line 662)**: The summary sentence writes `[-y_2, y_1] \in Spec(T_n)` where `[-y_2, -y_1] \in Spec(T_n)` is meant (matching Theorem  on line 162).

## Source & Attribution

- **Title**: *Constructing segments of quadratic length in $Spec(T_n)$ through segments of linear length*
- **Author(s)**: Artem Kravchuk
- **Copyright**: Copyright © 2024 Artem Kravchuk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.00410 (`arXiv:2404.00410v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Verification Scope

Let $T_n = \mathrm{Cay}(\mathfrak{S}_n, \{(i\; j) : i \ne j\})$ denote the transposition graph on the symmetric group $\mathfrak{S}_n$ (`SimpleGraph.transpositionGraph n`). By Zieschang's normal Cayley spectral theorem and Frobenius's transposition character formula, the adjacency eigenvalues of $T_n$ are precisely the integer total contents
\[
  \kappa(p) = \sum_{j=1}^k \frac{n_j(n_j - 2j + 1)}{2} \in \mathbb{Z}
\]
as $p = (n_1, \dots, n_k)$ ranges over all integer partitions of $n$, and $\mathrm{Spec}(T_n)$ is symmetric about $0$ because $T_n$ is bipartite.

### Verification Scope

- **Unconditional results under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):
  - Partition eigenvalue formulas (`transp_eigen_eq`, `conj_eigen_eq`, `totalContent_consPart`, `totalContent_append_replicate_two_one`, `totalContent_append_replicate_one`).
  - Linear-length spectral interval results:
    - **Theorem 1** (`theorem_1_kk22`, `theorem_1_kk22_explicit`): $[0, k] \cap \mathbb{Z} \subseteq \mathrm{Spec}(T_n)$ for all $n \ge 10k + 4$.
    - **Theorem 2** (`theorem_2_kk23`): $\bigl[-\frac{n - 4}{2}, \frac{n - 4}{2}\bigr] \cap \mathbb{Z} \subseteq \mathrm{Spec}(T_n)$ for all $n \ge 19$.
    - **Theorem 3** (`theorem_3`): $[-n, n] \cap \mathbb{Z} \subseteq \mathrm{Spec}(T_n)$ for all $n \ge 31$.
    - **Corollary 1** (`corollary_1`, `corollary_1_with_conjugate`): every integer $m \in [-n, n]$ ($n \ge 31$) is realized by a partition of $n$ whose first part (and conjugate first part) is at most $\lfloor (n + 3)/2 \rfloor$.
  - Quadratic-length spectral segment theorem:
    - **Theorem 4** (`theorem_4`, `theorem_4_pos`): for all $n \ge 48$, every integer in $[-y_2(n), -y_1(n)] \cup [y_1(n), y_2(n)]$ belongs to $\mathrm{Spec}(T_n)$, where
      \[
        y_1(n) = \binom{\lceil n/3 \rceil + 1}{2} - 2\bigl(\lfloor 2n/3 \rfloor - 1\bigr),
        \qquad
        y_2(n) = \binom{\lfloor (2n + 1)/3 \rfloor}{2}.
      \]
  - **Section 3 Proof-Gap Counterexample** (`erratum_seven_notMem_spectrum_transpositionGraph_16`, `erratum_theorem_4_proof_gap_at_48`): formal proof that $7 \notin \mathrm{Spec}(T_{16})$, showing that the intermediate condition $n - n_1 \ge 31$ in the proof of Theorem 4 holds across the entire range $n_1 \in [\lceil n/3 \rceil + 1, \lfloor (2n+1)/3 \rfloor]$ if and only if $n \ge 92$ (while Theorem 4 itself still holds for all $n \ge 48$; see `## Formalization Notes`).
- **Conditional conjecture reduction under standard Lean axioms**:
  - **Section 5 Conjecture Reduction** (`section_5_conjecture_reduction`, `section_5_conjecture_reduction_from_48`): assuming the open gap conjecture `SimpleGraph.TranspositionGapConjecture` ($[n + 1, y_1(n)] \cap \mathbb{Z} \subseteq \mathrm{Spec}(T_n)$ for sufficiently large $n$), proves the full quadratic-segment conjecture `SimpleGraph.TranspositionQuadraticSpectrumConjecture` ($[-y_2(n), y_2(n)] \cap \mathbb{Z} \subseteq \mathrm{Spec}(T_n)$ for sufficiently large $n$).

## Architecture & Source Correspondence

| Source Item (`arXiv:2404.00410v1`) | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Eq. `(\ref{transp_eigen})` (Sec. 1) | `transp_eigen_eq`, `totalContent_eq_listEigen` | [Partitions.lean](Papers/arxiv_2404_00410/Partitions.lean) |
| Eq. `(\ref{conj_eigen})` (Sec. 1) | `conj_eigen_eq` | [Partitions.lean](Papers/arxiv_2404_00410/Partitions.lean) |
| Theorem 1 (, Sec. 1) | `theorem_1_kk22`, `theorem_1_kk22_explicit` | [SegmentS1.lean](Papers/arxiv_2404_00410/SegmentS1.lean) |
| Theorem 2 (, Sec. 1) | `theorem_2_kk23`, `theorem_2_kk23_int` | [SegmentS1.lean](Papers/arxiv_2404_00410/SegmentS1.lean) |
| Theorem 3 (, Sec. 1–2) | `theorem_3` | [MainTheorems.lean](Papers/arxiv_2404_00410/MainTheorems.lean) |
| Corollary 1 (, Sec. 1–2) | `corollary_1`, `corollary_1_with_conjugate` | [MainTheorems.lean](Papers/arxiv_2404_00410/MainTheorems.lean) |
| Theorem 4 (, Sec. 1 & 3) | `theorem_4`, `theorem_4_pos`, `theorem_4_of_ge_92` | [MainTheorems.lean](Papers/arxiv_2404_00410/MainTheorems.lean) |
| Lemma 1 & Corollary 2 (, , `table_kk23.tex`) | `lemma_1_s1`, `lemma_1_s1_with_bounds`, `corollary_2_s1` | [SegmentS1.lean](Papers/arxiv_2404_00410/SegmentS1.lean) |
| Lemma 2 & Corollary 3 | `lemma_2_s2`, `lemma_2_s2_with_bounds`, `corollary_3_s2` | [SegmentsS2A1A2.lean](Papers/arxiv_2404_00410/SegmentsS2A1A2.lean) |
| Lemma 3 & Corollary 4 (, , Table `\ref{proof-a1}`) | `lemma_3_a1`, `lemma_3_a1_with_bounds`, `corollary_4_a1` | [SegmentsS2A1A2.lean](Papers/arxiv_2404_00410/SegmentsS2A1A2.lean) |
| Lemma 4 & Corollary 5 (, , Table `\ref{proof-a2}`) | `lemma_4_a2`, `lemma_4_a2_with_bounds`, `corollary_5_a2` | [SegmentsS2A1A2.lean](Papers/arxiv_2404_00410/SegmentsS2A1A2.lean) |
| Lemma (, Sec. 3) | `listEigen_cons`, `totalContent_consPart` | [Partitions.lean](Papers/arxiv_2404_00410/Partitions.lean) |
| Lemma (, Sec. 4) | `listEigen_append_replicate_two_one`, `totalContent_append_replicate_two_one` | [Partitions.lean](Papers/arxiv_2404_00410/Partitions.lean) |
| Corollary (, Sec. 4) | `listEigen_append_replicate_one`, `totalContent_append_replicate_one` | [Partitions.lean](Papers/arxiv_2404_00410/Partitions.lean) |
| Section 5 Conjectures & Reduction | `TranspositionGapConjecture`, `TranspositionQuadraticSpectrumConjecture`, `section_5_conjecture_reduction` | [TranspositionConjecture.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SpectralGraph/TranspositionConjecture.lean), [MainTheorems.lean](Papers/arxiv_2404_00410/MainTheorems.lean) |

## Building

```bash
lake build
```
