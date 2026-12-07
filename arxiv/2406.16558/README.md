# Formalization of *Unisingular Specht Modules* (`arXiv:2406.16558`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of John Cullinan's paper *Unisingular
Specht Modules* (`arXiv:2406.16558`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero external axiomatic hypotheses.

## Formalization Notes

Both main theorems of the paper — Theorem 1.2 ($n \ge 5$) and Theorem 1.4 / Theorem 4.13
($n \ge 5$) — hold without modification. Three compiled-claim discrepancies in `main.tex` were
identified, formally disproved, and paired with sharp amended theorems, as detailed below:

1. **Section 2.2 (line 254)**: $\bigwedge^n S^{(n)} \not\cong \mathrm{sgn}$ for $n \ge 2$
   (repaired by $\bigwedge^{n-1} S^{(n-1, 1)} \cong \mathrm{sgn}$).
2. **Sections 1, 4.1, and 5 (lines 180, 457, 459, 826)**: At $n = 4$, $S^{(2, 2)}$ fails
   unisingularity on $3$-cycles in $A_4$ ($\chi = \Phi_3$), so $S_4$ has $2$ unisingular Specht
   modules rather than $3$, and Lemma 4.1 holds sharply for $n \ge 5$.
3. **Sections 1 and 5 (lines 187, 830–831)**: For $S^{(2, 2, 2)}$ in $S_6$, $6$-cycles have
   characteristic polynomial $\Phi_1^2 \Phi_2 \Phi_3$ (not offending); the offending order-$6$
   conjugacy class with characteristic polynomial $\Phi_2 \Phi_3 \Phi_6$ is $C_{(3, 2, 1)}$.

---

### 1. Exterior Power Display Identity in Section 2.2 (`main.tex`, line 254)

- **Source statement**: Following Equation (2.5) ($\bigwedge^k S^{(n-1, 1)} \cong
  S^{(n-k, 1^k)}$), line 254 writes:
  $$\bigwedge^n \mathbf{1} = \bigwedge^n S^{(n)} = S^{(1^n)} = \mathrm{sgn}.$$
- **Note**: Since $\dim_{\mathbb{C}} S^{(n)} = 1$, its $n$-th exterior power
  has dimension $\binom{1}{n} = 0$ for every $n \ge 2$, whereas $\dim_{\mathbb{C}}
  \mathrm{sgn} = 1$. The intended $k = n - 1$ specialization of Equation (2.5) is the top
  exterior power of the $(n - 1)$-dimensional standard representation $S^{(n-1, 1)}$.
- **Formalized disproof & adjusted formulation** (`Papers/arxiv_2406_16558/LinearAlgebra.lean`):
  - Disproof for all $n \ge 2$:
    `Papers.arxiv_2406_16558.isEmpty_iso_exteriorPower_indiscrete_sign`
  - Sharp amended theorem ($\bigwedge^{n-1} S^{(n-1, 1)} \cong \mathrm{sgn}$ for $n \ge 2$):
    `Papers.arxiv_2406_16558.nonempty_iso_exteriorPower_top_spechtModuleℂ_hookPartition_one`

---

### 2. Boundary Case $n = 4$ for $S^{(2, 2)}$ (`main.tex`, lines 180, 187–188, 457, 459, and 826)

- **Source statement**:
  1. Section 4.1 (line 457) asserts that $S^{(n-2, 2)}$ is unisingular without excluding $n = 4$,
     and Lemma 4.1 (line 459) states that for all $n \ge 4$ every even permutation has $1$
     as an eigenvalue on $S^{(2^2, 1^{n-4})}$.
  2. Example 1.1(3)–(4) (lines 180, 187–188) states that $n = 6$ is the smallest $n$ admitting a
     non-hook non-unisingular Specht module and $n = 8$ is the smallest $n$ admitting a Specht
     module whose restriction to $A_n$ is non-unisingular for parity-independent reasons.
  3. The Section 5 data table (line 826) lists **3** unisingular Specht modules for $S_4$ (out of
     $5$ total).
- **Note**: At $n = 4$, the partition $(4 - 2, 2) = (2, 2) = (2^2, 1^0)$ is
  self-conjugate of dimension $\binom{4}{2} - \binom{4}{1} = 2$. Every $3$-cycle $\sigma \in
  C_{(3, 1)} \subseteq A_4$ acts on $M^{(3, 1)}$ with characteristic polynomial $(X^3 - 1)(X - 1)$
  and on $M^{(2, 2)}$ (the $6$-element set of $2$-subsets, split into two $3$-orbits) with
  characteristic polynomial $(X^3 - 1)^2$. Dividing gives
  $$\chi_{S^{(2, 2)}}(\sigma; X) = \frac{(X^3 - 1)^2}{(X^3 - 1)(X - 1)} = X^2 + X + 1 = \Phi_3(X),$$
  which takes the value $3 \neq 0$ at $X = 1$. Consequently:
  - $S^{(2, 2)}$ is **not** unisingular as an $S_4$-module or upon restriction to $A_4$;
  - Lemma 4.1 fails at $n = 4$ (on even $3$-cycles) and holds sharply for all $n \ge 5$
    (where the orbit-count inequality $\mathrm{orb}(\sigma) <
    \mathrm{orb}_{\binom{[n]}{2}}(\sigma)$ holds for every $\sigma \in S_n$);
  - For $n = 4$, among the $5$ irreducible Specht modules $S^{(4)}$, $S^{(3, 1)}$, $S^{(2, 2)}$,
    $S^{(2, 1, 1)}$, and $S^{(1^4)}$, exactly **2** ($S^{(4)}$ and $S^{(2, 1, 1)}$) are
    unisingular.
- **Formalized disproofs & adjusted formulations** (`Papers/arxiv_2406_16558/TwoTwoTabloids.lean` and
  `Papers/arxiv_2406_16558/SmallClassifications.lean`):
  - Characteristic polynomial $\Phi_3(X)$ on $C_{(3, 1)}$:
    `Papers.arxiv_2406_16558.charpoly_spechtModuleℂ_twoRow_two_four_three_cycle`
  - Even-permutation counterexample to Lemma 4.1 at $n = 4$:
    `Papers.arxiv_2406_16558.exists_even_perm_not_hasEigenvalue_one_twoRow_two_four`
  - Non-unisingularity of $S^{(2, 2)}$ on $S_4$ and $A_4$:
    `Papers.arxiv_2406_16558.not_isUnisingular_spechtModuleℂ_twoRow_two_four`,
    `Papers.arxiv_2406_16558.not_isUnisingular_res_alternatingGroup_twoRow_two_four`
  - Complete $S_4$ Specht unisingularity classification ($2$ of $5$ unisingular):
    `Papers.arxiv_2406_16558.isUnisingular_classification_four`
  - Sharp $n \ge 5$ theorems:
    `Papers.arxiv_2406_16558.isUnisingular_spechtModuleℂ_twoRow_two`,
    `Papers.arxiv_2406_16558.hasEigenvalue_one_twoTwoOnes_of_even`

---

### 3. Offending Conjugacy Class of $S^{(2, 2, 2)}$ in $S_6$ (`main.tex`, lines 187 and 830–831)

- **Source statement**: Example 1.1(3) (line 187) and the $n = 6$ row of the Section 5 table (lines
  830–831) state that the $5$-dimensional Specht module $S^{(2, 2, 2)}$ fails unisingularity on the
  $6$-cycles (`offending class` $(6)$), with characteristic polynomial $\Phi_2(X)\Phi_3(X)\Phi_6(X)$.
- **Note**: For a $6$-cycle $\sigma \in C_{(6)}$, the action on $2$-subsets has
  cycle type $(6, 6, 3)$ and the action on $3$-subsets has cycle type $(6, 6, 6, 2)$, so on
  $S^{(3, 3)}$ the characteristic polynomial is $\Phi_1(X)\Phi_2(X)^2\Phi_6(X)$. Since $\sigma$ is
  an odd permutation and $S^{(2, 2, 2)} \cong S^{(3, 3)} \otimes \mathrm{sgn}$, negating roots
  yields
  $$\chi_{S^{(2, 2, 2)}}(\sigma; X) = \Phi_1(X)^2 \Phi_2(X) \Phi_3(X) \qquad (\sigma \in C_{(6)}),$$
  which has $1$ as a root of multiplicity $2$; hence $C_{(6)}$ is **not** an offending class.
  The actual offending conjugacy class — whose elements also have order $6 = \mathrm{lcm}(3,
  2, 1)$, explaining the confusion between element order $6$ and cycle type $(6)$ — is
  $C_{(3, 2, 1)}$, on which $S^{(3, 3)}$ has characteristic polynomial
  $\Phi_1(X)\Phi_3(X)\Phi_6(X)$ and twisting by $\mathrm{sgn}(\sigma) = -1$ produces the
  stated polynomial $\Phi_2(X)\Phi_3(X)\Phi_6(X)$.
- **Formalized disproof & adjusted formulation** (`Papers/arxiv_2406_16558/ExamplesAndTable.lean`):
  - Characteristic polynomial $\Phi_1^2 \Phi_2 \Phi_3$ on $C_{(6)}$ and disproof of
    `IsOffendingClass` on $(6)$:
    `Papers.arxiv_2406_16558.charpoly_spechtModuleℂ_two_two_two_six_cycle`,
    `Papers.arxiv_2406_16558.not_isOffendingClass_two_two_two_indiscrete_six`
  - Adjusted formulation on $C_{(3, 2, 1)}$ with characteristic polynomial $\Phi_2 \Phi_3 \Phi_6$ and
    resulting non-unisingularity of $S^{(2, 2, 2)}$:
    `Papers.arxiv_2406_16558.charpoly_spechtModuleℂ_two_two_two_three_two_one`,
    `Papers.arxiv_2406_16558.isOffendingClass_two_two_two_partition321`,
    `Papers.arxiv_2406_16558.not_isUnisingular_spechtModuleℂ_two_two_two`

---

### Minor Proof-Internal Repairs (Theorem Statements Unaffected)

- **Section 3 (`main.tex`, lines 353, 361, and 448)**: In the proof of Theorem 3.2 for
  even $n$, lines 353 and 361 write a degree-$2n$ product over $j = 1, \dots, n$ when factoring
  $X^n - 1$, and in the proof of Theorem 3.5 (line 448), the $n$-cycle case assumes $1$ was
  selected among the $k'$ eigenvalues in Theorem 3.4 (whereas on an $n$-cycle $1$ has multiplicity
  $r - 1 = 0$ on $S^{(n-1, 1)}$). In `Papers/arxiv_2406_16558/GammaShaped.lean`, the factorization
  $X^n - 1 = (X + 1)\bigl(-\sum_{j=0}^{n-1} (-X)^j\bigr)$ and explicit root-of-unity subsets of
  product $-1$ establish both results cleanly for all $n \ge 5$ (generalizing the paper's $n \ge 7$
  hypothesis in Theorems 3.4 and 3.5 to include $n = 5, 6$).
- **Section 4.3 (`main.tex`, lines 726, 736, and 765)**: In the proof of Proposition 4.11,
  even parts $\mu_i \equiv 2 \pmod{4}$ ($\mu_i \ge 6$) have $\mu_i / 2$ odd, so
  Proposition 4.9(1) gives $-1$ with multiplicity $\mu_i / 2 - 1 \ge 2$ rather than $\mu_i / 2$,
  and $\mu = (2, 1^{n-2})$ has two odd parts of size $1$ rather than $\ge 3$. Both cases still
  exceed the single factor of $X + 1$ in $m_\mu(X)$ and are handled uniformly in
  `Papers.arxiv_2406_16558.hasEigenvalue_neg_one_specht_twoRow_two_of_odd_perm`.

## Source & Attribution

- **Title**: *Unisingular Specht Modules*
- **Author(s)**: John Cullinan
- **Copyright**: Copyright © 2024 John Cullinan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.16558 (`arXiv:2406.16558v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

A finite-dimensional representation $V$ of a finite group $G$ is **unisingular** if $\rho(g)$
admits $1$ as an eigenvalue for every $g \in G$. Writing $S^\lambda$ for the complex Specht module
associated to a partition $\lambda \vdash n$ of the symmetric group $S_n$:

1. **Gamma-shaped (hook) Specht modules (Theorem 1.2, $n \ge 5$)**:
   - $S^{(n-1, 1)}$ is never unisingular (unique offending conjugacy class $C_{(n)}$), while its
     restriction to $A_n$ is unisingular if and only if $n$ is even;
   - $S^{(n-k, 1^k)} \cong \bigwedge^k S^{(n-1, 1)}$ is unisingular for every $2 \le k \le n - 3$;
   - $S^{(2, 1^{n-2})}$ is unisingular if and only if $n$ is even (with unique offending class
     $C_{(n)}$ when $n$ is odd).
2. **Two-column Specht modules $S^{(2^2, 1^{n-4})}$ (Theorem 1.4 / Theorem 4.13, $n \ge 5$)**:
   - $S^{(n-2, 2)}$ is unisingular for all $n \ge 5$ via orbit counting on $2$-element subsets;
   - Using the Young permutation splitting $M^{(n-2, 2)} \cong S^{(n-2, 2)} \oplus M^{(n-1, 1)}$
     and sign twisting $S^{(2^2, 1^{n-4})} \cong S^{(n-2, 2)} \otimes \mathrm{sgn}$,
     $S^{(2^2, 1^{n-4})}$ ($n \ge 5$) is unisingular if and only if $n$ is even, and when $n$ is
     odd its unique offending conjugacy class is $C_{(n-2, 2)}$.
3. **Exceptional rectangular Specht modules and small-$n$ classifications (Sections 1 & 5)**:
   - Explicit spectral analysis of $S^{(1^n)}$, $S^{(2, 2)}$ ($n = 4$), $S^{(2, 2, 2)}$ ($n = 6$),
     $S^{(4, 4)}$ and $S^{(2, 2, 2, 2)}$ ($n = 8$, on $S_8$ and $A_8$), $S^{(2^5)}$ ($n = 10$),
     complete Specht classifications for $n = 2, 3, 4, 5$, and the hook-length dimension witness
     $\dim_{\mathbb{C}} S^{(4, 3, 2, 1)} = 768$ (Remark 5.1).

## Module Structure

### Paper Modules (`Papers/arxiv_2406_16558*`)

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2406_16558.lean` | Root umbrella re-exporting all paper modules |
| `Papers/arxiv_2406_16558/Defs.lean` | `IsUnisingular`, `permPartition`, `IsOffendingClass`, `evenPartCount` (Definition 4.2), parity/sign lemmas, `(2^2, 1^{n-4})` partition API |
| `Papers/arxiv_2406_16558/LinearAlgebra.lean` | Section 2: Young/Specht splittings, tensor & exterior-power spectra, `stdEigenvalues` (Proposition 2.9), Corollary 2.11, conjugate eigenvalue criteria (Proposition 2.12, Lemma 2.13), Section 2.2 exterior-power formalization note |
| `Papers/arxiv_2406_16558/GammaShaped.lean` | Section 3: Proposition 3.1, Example 1.1(2), Theorem 3.2, Theorems 3.4, 3.5, and 1.2 (`mainthm_gammaShaped`), hook offending-class characterizations |
| `Papers/arxiv_2406_16558/TwoTwoTabloids.lean` | Section 4.1–4.2: orbit-count inequality, unisingularity of $S^{(n-2, 2)}$ ($n \ge 5$), Lemma 4.1, Lemma 4.3, Proposition 4.4, tabloid subset action, odd-cycle subset orbits, Example 4.6 ($n = 7$) |
| `Papers/arxiv_2406_16558/TwoTwoUnisingular.lean` | Section 4.3: sum-block decomposition on $2$-subsets, Lemma 4.7, Corollary 4.8, even-cycle subset orbits, Proposition 4.9, Lemma 4.10, Proposition 4.11, Theorem 1.4 / Theorem 4.13 (`isUnisingular_spechtModuleℂ_twoTwoOnes_iff`) |
| `Papers/arxiv_2406_16558/SmallClassifications.lean` | Section 1 Example 1.1(1), Section 5 non-exceptional offending classes, two-row Young step & $r$-subset cycle decompositions, $n = 4$ $S^{(2, 2)}$ formalization note, and exhaustive $2 \le n \le 5$ Specht classifications |
| `Papers/arxiv_2406_16558/ExamplesAndTable.lean` | Section 1 Example 1.1(3)–(4) & Section 5 exceptional rectangular Specht counterexamples ($n = 6$ $S^{(2, 2, 2)}$ formalization note & adjusted formulation, $S_8$/$A_8$ $S^{(4, 4)}$ & $S^{(2, 2, 2, 2)}$, $S_{10}$ $S^{(2^5)}$) and $\dim_{\mathbb{C}} S^{(4, 3, 2, 1)} = 768$ (Remark 5.1) |

### Reusable Library Additions (`PaperLib/`)

- `PaperLib/LinearAlgebra/Charpoly/ExteriorPower.lean`: characteristic polynomial and
  eigenvalue-product criterion for exterior powers of endomorphisms and `FDRep` representations.
- `PaperLib/RepresentationTheory/Symmetric/ExteriorStandard.lean`: Stanley's hook character
  generating function via Murnaghan–Nakayama and $\bigwedge^k S^{(n-1, 1)} \cong S^{(n-k, 1^k)}$.
- `PaperLib/RepresentationTheory/Symmetric/TwoRowPermutation.lean`: $S_n$-equivariant bijection
  between $(n - r, r)$-tabloids and $r$-subsets, subset-action characteristic polynomials, and
  two-row Young decompositions.
