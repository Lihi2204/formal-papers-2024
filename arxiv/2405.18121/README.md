# Linear Algebra and Galois Theory (`arXiv:2405.18121`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system, standard Lean axioms
`propext`, `Classical.choice`, `Quot.sound`) of the compiled preprint *Linear Algebra and Galois
Theory* by Ashish Gupta and Sugata Mandal (`arXiv:2405.18121`).

## Formalization Notes

All statements below refer to the compiled text of Ashish Gupta and Sugata Mandal, *Linear
Algebra and Galois Theory*, `arXiv:2405.18121` (`main.tex`).

### 1. Missing degree-parity hypothesis in Subsection 1.3, Theorem 1.1

- **Source location**: `main.tex`, Subsection 1.3, lines 156–162
  (citing Gow–Quinlan Theorem 5).
- **Note**: Part (i) states that $\det B \in K$ if $\mathrm{char}(K) = 2$ or
  the Sylow $2$-subgroup of $G = \mathrm{Gal}(L/K)$ is not cyclic, and part (ii) states that
  $\det B = \mu \alpha$ with $\mu \in K$, $\alpha^2 \in K$, and $K(\alpha)$ the unique quadratic
  extension of $K$ in $L$ whenever $\mathrm{char}(K) \ne 2$ and $G$ has a cyclic Sylow
  $2$-subgroup. When $n = [L : K]$ is odd, the Sylow $2$-subgroup of $G$ is trivial (hence cyclic),
  while $G$ acts by even permutations (so $\det B \in K$) and $L$ contains no quadratic extension
  of $K$.
- **Lean counterexample**:
  `Papers.arxiv_2405_18121.Algebra.galoisMatrix_odd_degree_erratum_counterexample` in
  [GaloisDeterminant.lean](Papers/arxiv_2405_18121/GaloisDeterminant.lean) exhibits $K = \mathbb{F}_3$ (`ZMod 3`) and
  $L = \mathbb{F}_{27}$ (`GaloisField 3 3`), where $\mathrm{char}(K) = 3 \ne 2$, $[L : K] = 3$,
  every Sylow $2$-subgroup of $\mathrm{Gal}(L/K)$ is trivial (hence cyclic), $\det B \in K$, and
  no quadratic subfield exists in $L$.
- **Amended Lean statements**:
  `Papers.arxiv_2405_18121.Algebra.det_galoisMatrix_mem_range_of_char_two_or_odd_or_not_isCyclic`
  (including `Odd (Module.finrank K L)` in part (i)) and
  `Papers.arxiv_2405_18121.Algebra.exists_unique_quadraticField_and_det_galoisMatrix_eq_mul` /
  `Papers.arxiv_2405_18121.Algebra.det_galoisMatrix_eq_mul_of_eq_unique_quadraticField` (assuming
  `Even (Module.finrank K L)` in part (ii)) in [GaloisDeterminant.lean](Papers/arxiv_2405_18121/GaloisDeterminant.lean).

### 2. Missing degree-parity hypothesis in Subsection 1.3, Corollary 1.1

- **Source location**: `main.tex`, Subsection 1.3, lines 202–208
  (citing Gow–Quinlan Theorem 6).
- **Note**: The same omission of the degree-parity condition ($n$ odd vs. even)
  carries over from Theorem 1.1 to Corollary 1.1
  for $\det E_1$: when $\mathrm{char}(K) \ne 2$ and $n$ is odd, $\mathrm{Gal}(L/K)$ has trivial
  (hence cyclic) Sylow $2$-subgroups, yet $\det E_1 \in K$ and no quadratic subfield exists.
- **Lean counterexample**:
  `Papers.arxiv_2405_18121.Algebra.traceZeroHyperplaneMatrix_odd_degree_erratum_counterexample` in
  [HyperplaneDeterminants.lean](Papers/arxiv_2405_18121/HyperplaneDeterminants.lean) exhibits $K = \mathbb{F}_3$ and
  $L = \mathbb{F}_{27}$ with a $2$-dimensional trace-zero hyperplane $H_0$ and invertible
  $2 \times 2$ matrix $E_1$ satisfying $\det E_1 \in K$ while admitting no quadratic subfield of
  $L/K$.
- **Amended Lean statements**:
  `Papers.arxiv_2405_18121.Algebra.det_traceZeroHyperplaneMatrix_mem_range_of_char_two_or_odd_or_not_isCyclic`
  and
  `Papers.arxiv_2405_18121.Algebra.exists_unique_quadraticField_and_det_traceZeroHyperplaneMatrix_eq_mul`
  /
  `Papers.arxiv_2405_18121.Algebra.det_traceZeroHyperplaneMatrix_eq_mul_of_eq_unique_quadraticField`
  in [HyperplaneDeterminants.lean](Papers/arxiv_2405_18121/HyperplaneDeterminants.lean).

## Source & Attribution

- **Title**: *Linear Algebra and Galois Theory*
- **Authors**: Ashish Gupta, Sugata Mandal
- **Copyright**: Copyright © 2024 Ashish Gupta and Sugata Mandal (retained under the Creative
  Commons Attribution 4.0 International license)
- **Source**: [arXiv:2405.18121](https://arxiv.org/abs/2405.18121) (`arXiv:2405.18121v1`,
  `main.tex`)
- **Source Paper License**: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
  (Creative Commons Attribution 4.0 International; full legal code at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided as-is,
  without warranties or representations of any kind (see Section 5 of the CC BY 4.0 legal code at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2405_18121.lean`,
  `Papers/arxiv_2405_18121/*.lean`, and `README.md`) is an AI-generated adaptation
  translating the compiled mathematical definitions, theorems, and proofs of `arXiv:2405.18121`
  into machine-checked Lean 4. No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Scope & Parity Repairs

All compiled mathematical results in `main.tex` (Section 1,
Subsections 1.1–1.4, lines 49–299) are formalized `sorry`-free under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). Commented-out draft notes in
`main.tex` (lines 309–339) do not appear in the compiled paper and are not formalized.

As documented in [Formalization Notes](#formalization-notes), Theorem 1.1 and Corollary 1.1 in
Subsection 1.3 omit the degree-parity condition ($[L : K]$ odd vs. even) separating trivial and
nontrivial cyclic Sylow $2$-subgroups; the formalizations include the odd-degree case in part (i)
and assume `Even (Module.finrank K L)` in part (ii), with verified counterexamples over
$\mathbb{F}_{27}/\mathbb{F}_3$.

## Section-to-Module Mapping

| Source section | Contents | Lean module |
|:--- |:--- |:--- |
| §1 & §1.1 | $L$-action on $L^\ast$, trace duality $\theta : L \xrightarrow{\sim} L^\ast$, $(p,q)$-tensors, contraction, rank-one endomorphisms $a \otimes (\mathrm{Tr} \cdot b)$, operator trace, unique basis expansion | [DualAndRankOne.lean](Papers/arxiv_2405_18121/DualAndRankOne.lean) |
| §1.2 | Dual basis coordinate matrix $U = A^{-1}$, prime cyclotomic power-basis traces and explicit inverse block matrix $U$ for $p \ge 5$ | [DualAndRankOne.lean](Papers/arxiv_2405_18121/DualAndRankOne.lean) |
| §1.3 (Prop. 1.1, Thm. 1.1) | Left-regular permutation sign parity, basis invertibility criterion, Galois determinant equivariance and repaired quadratic-subfield factorization | [GaloisDeterminant.lean](Papers/arxiv_2405_18121/GaloisDeterminant.lean) |
| §1.3 (Thm. 1.2, Cor. 1.1, Thm. 1.3) | Trace-zero hyperplane $H_0 = \ker(\mathrm{Tr})$, $\theta(x) = \det E(x) = (\det E_1)\,\mathrm{Tr}(x)$, repaired parity cases for $E_1$, general hyperplane $\theta_H$ with norm factor $N_{L/K}(a^{-1}) \det E_1$ | [HyperplaneDeterminants.lean](Papers/arxiv_2405_18121/HyperplaneDeterminants.lean) |
| §1.4 (Thm. 1.4) | Linear independence criterion $\det(\sigma^i(b_j)) \ne 0$ in a cyclic Galois extension | [CyclicLinearIndependence.lean](Papers/arxiv_2405_18121/CyclicLinearIndependence.lean) |
| Umbrella re-export | Public module export of all formalization files | [../arxiv_2405_18121.lean](Papers/arxiv_2405_18121/) |

## Verification

Build, lint, module-system, and axiom checks for this paper target `Papers.arxiv_2405_18121`:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --module Papers.arxiv_2405_18121
```
