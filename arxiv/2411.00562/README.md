# An Alternating Colouring Function on Strings (`arXiv:2411.00562v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jonathan Garbe, *"An alternating colouring function on strings"* (`arXiv:2411.00562v1`, 2024).

## Formalization Notes

The notes below record three small-length boundary discrepancies encountered while formalizing Jonathan Garbe, *"An alternating colouring function on strings"* (`arXiv:2411.00562v1`, 2024). None of these boundary cases affect any main theorem or asymptotic formula of the paper (Theorem 2.12, Theorem 2.15, Theorem 4.2, Theorem 5.4, Corollaries 5.5–5.10, Theorem 6.5, Corollary 6.8, Theorem 7.8, or Theorem 7.10, which invoke these lemmas only at lengths $\ge 4$ or on non-empty strings).

---

### 1. Lower-Bound Threshold on $n$ in Lemma 2.13

- **Source location**: `arXiv:2411.00562v1`, `chapters/content.tex`, Section 2, Lemma 2.13 (equations `(2.20)`–`(2.26)`, lines 638–685).
- **Note**: Lemma 2.13 states seven equivalences characterizing $\xi(l(w))$ and $\xi(r(w))$ for strings $w \in \{0, 1\}^n$ with $\xi(m(w)) = 0$ under the single hypothesis $n \ge 2$.
  - At $n = 2$, $m(w) = \varepsilon$ satisfies $\xi(m(w)) = 0$ for every $w \in \{0, 1\}^2$, while $l(w)$ and $r(w)$ have length $1$ and therefore satisfy $\xi(l(w)) = \xi(r(w)) = 0$ (Table 1). Consequently, $w = \mathbf{01}$ and $w = \mathbf{10}$ satisfy $\xi(l(w)) = \xi(r(w)) = 0$ without belonging to $\{\mathbf{0}^2, \mathbf{1}^2\}$ in `(2.20)`, and satisfy $w = \mathbf{0}^{n - 1} \mathbf{1} = \mathbf{0} \mathbf{1}^{n - 1}$ and $w = \mathbf{1}^{n - 1} \mathbf{0} = \mathbf{1} \mathbf{0}^{n - 1}$ while failing the nonzero $\xi(l(w))$ or $\xi(r(w))$ side in `(2.23)`–`(2.26)` (the proof implicitly uses Lemma 2.7 on $n - 2 \ge 1$, i.e. $n \ge 3$).
  - At $n = 3$, $w = \mathbf{001} = \mathbf{0} T^2$ and $w = \mathbf{011} = T^2 \mathbf{1}$ have odd length $3$ and satisfy $\xi(m(w)) \in \{\xi(\mathbf{0}), \xi(\mathbf{1})\} = \{0\}$, yet $\xi(l(\mathbf{001})) = \xi(\mathbf{00}) = 0 \ne 1$ and $\xi(r(\mathbf{011})) = \xi(\mathbf{11}) = 0 \ne 1$ in `(2.21)`; complementarily, $w = \mathbf{100} = CT^2 \mathbf{0}$ and $w = \mathbf{110} = \mathbf{1} CT^2$ fail $\xi(l(w)) = \xi(r(w)) = -1$ in `(2.22)` (the proof implicitly uses Lemma 2.9 at $k = n - 2 \ge 2$, i.e. $n \ge 4$).
- **Counterexamples in Lean**: `Papers.arxiv_2411_00562.xi_middleInfix_zero_length_two_counterexample` and `Papers.arxiv_2411_00562.xi_middleInfix_zero_length_three_counterexample` in `Papers/arxiv_2411_00562/XiFunction.lean`.
- **Sharp amended statements**: `xi_left_eq_zero_and_xi_right_eq_zero_iff`, `xi_left_eq_zero_and_xi_right_eq_one_iff`, `xi_left_eq_zero_and_xi_right_eq_neg_one_iff`, `xi_left_eq_one_and_xi_right_eq_zero_iff`, and `xi_left_eq_neg_one_and_xi_right_eq_zero_iff` under `3 ≤ n`, and `xi_left_eq_one_and_xi_right_eq_one_iff` and `xi_left_eq_neg_one_and_xi_right_eq_neg_one_iff` under `4 ≤ n`.

---

### 2. Empty-String Boundary Case $w = \varepsilon$ in Lemma 7.3

- **Source location**: `arXiv:2411.00562v1`, `chapters/content.tex`, Section 7, Lemma 7.3 (lines 2112–2117).
- **Note**: Section 7 explicitly defines $\varepsilon \in \{0, 1\}^*$ to be the trivial colourability sink and source (line 2094) and relies on $\varepsilon$ being both a sink and a source in Corollary 7.4 (line 2120). Lemma 7.3 states for arbitrary $w \in \{0, 1\}^*$ (without writing *non-trivial*, i.e. $w \ne \varepsilon$, as in Corollary 7.4's proof on line 2123 and in Lemma 7.5 / Corollary 7.6) that if $w$ is a colourability sink then $\mathbf{0} w, \mathbf{1} w$ are colourable, and if $w$ is a colourability source then $w \mathbf{0}, w \mathbf{1}$ are colourable. At $w = \varepsilon$, $\mathbf{0} \varepsilon = \varepsilon \mathbf{0} = \mathbf{0}$ and $\mathbf{1} \varepsilon = \varepsilon \mathbf{1} = \mathbf{1}$ have $\psi(\mathbf{0}) = \psi(\mathbf{1}) = 0$ (Table 3) and are therefore not colourable; in the proof on line 2116, applying Lemma 2.7 and Corollary 2.8 to $\mathbf{1} \mathbf{0}^{\# w}$ and $\mathbf{0}^{\# w} \mathbf{1}$ requires $\# w \ge 1$.
- **Counterexample in Lean**: `Papers.arxiv_2411_00562.empty_sink_source_not_colourable_counterexample` in `Papers/arxiv_2411_00562/ColourabilitySinks.lean`.
- **Sharp amended statements**: `isColourableWord_cons_of_isColourableSink` and `isColourableWord_concat_of_isColourableSource` under `w ≠ []`.

---

### 3. Empty-String Boundary Case $w = \varepsilon$ in Lemma 7.7 Equations `(7.2)` and `(7.5)`

- **Source location**: `arXiv:2411.00562v1`, `chapters/content.tex`, Section 7, Lemma 7.7 (equations `(7.2)` and `(7.5)`, lines 2176–2210).
- **Note**: Lemma 7.7 states six identities `(7.1)`–`(7.6)` for colourability sinks and sources $w \in \{0, 1\}^*$, citing Lemma 7.5 and Corollary 7.6 (which hold for non-trivial sinks and sources $w \ne \varepsilon$). Equations `(7.1)`, `(7.3)`, `(7.4)`, and `(7.6)` hold unconditionally for every $w \in \{0, 1\}^*$, including $w = \varepsilon$ where both sides equal $0$. At the trivial sink and source $w = \varepsilon$, however, $\phi(\mathbf{0}) = -1$, $\phi(\mathbf{1}) = 1$, and $\phi(\varepsilon) = 0$ (Table 2), so $\phi(\mathbf{0} \varepsilon) = \phi(\mathbf{1} \varepsilon) = \phi(\varepsilon)$ in `(7.2)` and $\phi(\varepsilon \mathbf{0}) = \phi(\varepsilon \mathbf{1}) = -\phi(\varepsilon)$ in `(7.5)` require $w \ne \varepsilon$.
- **Counterexample in Lean**: `Papers.arxiv_2411_00562.empty_sink_source_phi_counterexample` in `Papers/arxiv_2411_00562/ColourabilitySinks.lean`.
- **Sharp amended statements**: `xi_cons_of_isColourableSink`, `psi_cons_of_isColourableSink`, `xi_concat_of_isColourableSource`, and `psi_concat_of_isColourableSource` unconditionally for all `w : List Bool`, and `phi_cons_of_isColourableSink` and `phi_concat_of_isColourableSource` under `w ≠ []`.

## Source & Attribution

- **Title**: *An alternating colouring function on strings*
- **Author(s)**: Jonathan Garbe (Lund University)
- **Copyright**: Copyright © 2024 Jonathan Garbe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.00562 (`arXiv:2411.00562v1`); arXiv `math.CO` (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled section (Sections 1–7), definition, observation, fact, lemma, theorem, corollary, value table, and inline example or counterexample of `arXiv:2411.00562v1` is formalized inside `namespace Papers.arxiv_2411_00562` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external megatheorems, and zero open-conjecture hypotheses.

Symbolic-dynamical statements on subshifts of finite type and topological mixing are formalized on `SymbolicDynamics.FullShift.Subshift Bool ℕ` (covering both `Dynamics.IsTopologicallyMixing` on the restricted shift map and `SymbolicDynamics.FullShift.Subshift.IsTopologicallyMixing`), and graph-theoretic statements on de Bruijn closed walks, isolated vertices, sources, and sinks are connected directly to `DeBruijnVertex Bool n` and `deBruijnDigraph Bool n`. Three small-length boundary discrepancies (`n = 2, 3` in Lemma 2.13 and the empty string $w = \varepsilon$ in Lemma 7.3 and equations `(7.2)`/`(7.5)` of Lemma 7.7) are documented in `## Formalization Notes` alongside explicit counterexamples and sharp amended theorems.

## Module Overview

| Paper section (`arXiv:2411.00562v1`) | Lean module | Main contents |
|:--- |:--- |:--- |
| Umbrella | `Papers/arxiv_2411_00562.lean` | Re-exports all seven modules of `Papers.arxiv_2411_00562` |
| Section 1 — *Notation* | `Papers/arxiv_2411_00562/WordOperations.lean` | Prefix/suffix/infix operators $l, r, m$, reversal $R$, complement $C$, constant and alternating words $\mathbf{0}^n, \mathbf{1}^n, T^n, CT^n$, Observation 1.1 commutation laws, contiguous slices, finite-length word `Finset`s, and subshift patterns |
| Section 2 — *The function $\xi$* (2.1–2.14) | `Papers/arxiv_2411_00562/XiFunction.lean` | Recursive definition of $\xi$, Table 1, reversal/complement antisymmetry, palindrome vanishing and length-`6` non-palindrome counterexample $\mathbf{001101}$, Lemmas 2.6–2.11, Theorem 2.12 (`xi_middleInfix_ne_zero`), sharp Lemma 2.13 classification with $n = 2, 3$ counterexamples, and Lemma 2.14 |
| Section 2 — *The function $\xi$* (2.15–2.16) | `Papers/arxiv_2411_00562/XiClosedWalks.lean` | Closed-walk sign-change theorem (`exists_xi_wordSlice_eq_neg_one`, `exists_xi_wordSlice_eq_one`), de Bruijn closed-walk corollaries, and emptiness of the monochromatic $\xi = 1$ subshift of finite type (`xiOneShift_eq_bot`) |
| Section 3 — *The function $\phi$* (3.1–3.14) | `Papers/arxiv_2411_00562/PhiFunction.lean` | Recursive definition of $\phi$, Table 2, reversal/complement laws, closed-form evaluations on $\mathbf{0}^i \mathbf{1}^j$, $\mathbf{1}^j \mathbf{0}^i$, $T^k$, $CT^k$, odd-length non-vanishing (`phi_ne_zero_of_odd`), and almost-constant characterization via $\Lambda^{\ge 2}$ |
| Section 4 — *Relations between $\xi$ and $\phi$* & Section 5 — *The alternating colouring function $\psi$* | `Papers/arxiv_2411_00562/AlternatingColouring.lean` | Lemmas 4.1–4.5, Theorem 4.2 (`phi_eq_zero_iff_even_and_xi_eq_zero`), $\psi(w) = (\xi(w))^{\# w} \phi(w)$, Table 3, `IsColourableWord`, `maxColourableShift` (with nonemptiness for every $n \ge 2$ via `blockAltSeq`), `IsColourableShift`, Theorem 5.4 strict alternation, Corollaries 5.5–5.9, and Corollary 5.10 non-mixing |
| Section 6 — *Counting the non-colourable strings* | `Papers/arxiv_2411_00562/CountingNonColourable.lean` | Observation 6.1 ($\# w \le 5$), Lemma 6.2, Corollary 6.3 recurrence for $K_n$ (`nonColourableCount`), Jacobsthal numbers $J_n$ (`jacobsthalNum`, Table 4, Fact 6.4), Theorem 6.5 ($K_{n + 2} = 2 (J_n + 1)$, Table 5), Corollaries 6.6–6.7, Corollary 6.8 ($\lim_{n \to \infty} K_n / 2^n = 1 / 6$), and Corollary 6.9 |
| Section 7 — *Colourability sources and sinks* | `Papers/arxiv_2411_00562/ColourabilitySinks.lean` | `IsColourableSink`, `IsColourableSource`, $S_n$ (`sinkCount`, `sourceCount`), Observations 7.1 and 7.9, Corollary 7.2, Lemmas 7.3, 7.5, 7.7 (with $w = \varepsilon$ boundary counterexamples), Theorem 7.8, Theorem 7.10 ($S_n = K_n - 4$ for $n \ge 3$, Table 6), and the colourable-edge de Bruijn subdigraph `colourableDeBruijnDigraph` |
