# Bounds on the Exceptional Set in the $abc$ Conjecture

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Bounds on the exceptional set in the $abc$ conjecture* (`arXiv:2410.12234`) by Christian Bernert, Tim Browning, Jared Duker Lichtman, and Joni Teräväinen. Every definition, lemma, proposition, and main theorem in the paper is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero external axiom assumptions.

## Formalization Notes

The notes below record two minor dyadic-endpoint and power-of-two constant discrepancies in Section 2 of Christian Bernert, Tim Browning, Jared Duker Lichtman, and Joni Teräväinen, *Bounds on the exceptional set in the $abc$ conjecture* (`arXiv:2410.12234`, `abc.tex`), together with their Lean counterexample witnesses in `Papers/arxiv_2410_12234/ErrataWitnesses.lean` and the amended formulations used in `Defs.lean` and `AnatomicReduction.lean`. Neither discrepancy affects the proofs or exponents of the paper's main results (Proposition 1.1, Theorem 1.2, and Theorem 1.3).

---

### 1. Half-open vs. half-closed dyadic intervals for unit anatomic factors (`abc.tex`, lines 218, 255, 272, 336)

- **Compiled source location (`arXiv:2410.12234`, `abc.tex`)**:
  - Notation subsection (line 218): *"We shall use $x \sim X$ to denote $x \in (X, 2X]$."*
  - Definition of $B_d(a_0, b_0, c_0, \mathbf{A}, \mathbf{B}, \mathbf{C})$ and Proposition 2.1 (`\label{prop:reduction}`, lines 255, 272, and proof line 336): $a_i \sim A_i, b_i \sim B_i, c_i \sim C_i$ with dyadic powers of two $A_i, B_i, C_i \in [1, X]$.
- **Note**:
  In Lemma 2.2, any coordinate $j \in \{1, \dots, d\}$ for which no prime power $p^j \parallel n$ occurs (for instance, all $j \in \{1, \dots, d\}$ when $n = 1$, or any $j$ outside the support of $n$'s prime-power exponents) produces $n_j = 1$. Under the strict lower inequality $A_i < a_i \le 2 A_i$ (`a_i ∈ (A_i, 2 A_i]`), there is no integer $A_i \ge 1$ covering $a_i = 1$ (which would require $A_i = 1/2 \notin \mathbb{N}$).
- **Lean counterexample witness**:
  `Papers.arxiv_2410_12234.one_eight_nine_no_strict_dyadic_cover` in `Papers/arxiv_2410_12234/ErrataWitnesses.lean` verifies that $(1, 8, 9) \in \mathrm{abcStarFinset}(9/10, 16)$ (with $\lambda = 9/10 \in (0, 2]$, $X = 16$, $c = 9 \ge X/2$, and $9^{9/10}/2 \le \mathrm{rad}(72) = 6 < 9^{9/10}$), yet for every $d \ge 1$ and every positive-integer factorization $1 = a_0 \prod_{i=1}^d a_i^i$, no vector $A : \mathrm{Fin}\;d \to \mathbb{N}$ with $\forall i,\, 1 \le A_i$ satisfies $\forall i,\, A_i < a_i \le 2 A_i$.
- **Formalized statement**:
  `Papers.arxiv_2410_12234.dyadicBox` (`Defs.lean`) defines the half-open dyadic interval $[A, 2A) \cap \mathbb{N}$ (`Finset.Ico A (2 * A)`), which has the same cardinality $A$ (`card_dyadicBox`) and partitions $\mathbb{N}_{\ge 1}$ cleanly across powers of two $2^k \ge 1$ (`mem_dyadicBox_two_pow_log`), covering $a_i = 1$ with $A_i = 1 = 2^0$.

---

### 2. Power-of-two factor in Proposition 2.1 (`\label{prop:reduction}`, `abc.tex`, lines 274 and 338–339)

- **Compiled source location (`arXiv:2410.12234`, `abc.tex`)**:
  - Proposition 2.1 (`\label{prop:reduction}`, line 274):
    $$\frac{1}{2^{d+1}} X^\lambda \le \prod_{j=1}^d A_j B_j C_j \le X^{\lambda + 3\varepsilon_0/4}.$$
  - Proof of Proposition 2.1 (lines 338–339):
    $$\frac{1}{2^{d+1}} X^\lambda \le \frac{\mathrm{rad}(a b c)}{2^d} \le \prod_{j=1}^d A_j B_j C_j.$$
- **Note**:
  Both steps on lines 338–339 omit factors of $2$:
  1. For $(a, b, c)$ counted by $N_\lambda^*(X)$, we have $c \ge X/2$ and $\mathrm{rad}(a b c) \ge c^\lambda / 2$, which yields $\mathrm{rad}(a b c) \ge (X/2)^\lambda / 2 = 2^{-(1 + \lambda)} X^\lambda$ rather than $2^{-1} X^\lambda$ whenever $\lambda > 1$ (under the paper's standing assumption $\lambda \in (0, 2]$, line 177).
  2. There are $3d$ dyadic factors $(a_j, b_j, c_j)_{j=1}^d$ with $a_j < 2 A_j$, $b_j < 2 B_j$, $c_j < 2 C_j$, so $\prod_{j=1}^d A_j B_j C_j > 2^{-3d} \prod_{j=1}^d a_j b_j c_j \ge 2^{-3d} \mathrm{rad}(a b c)$ (losing up to $2^{3d}$ rather than $2^d$ when $a_0 = b_0 = c_0 = 1$).
- **Lean counterexample witnesses**:
  In `Papers/arxiv_2410_12234/ErrataWitnesses.lean`:
  - `Papers.arxiv_2410_12234.prop_reduction_proof_chain_counterexample` shows that at $\lambda = 2 \in (0, 2]$, $X = 14$, and $d = \mathrm{anatomicDegree}(1) = 6$, the triple $(3, 4, 7)$ lies in $\mathrm{abcStarFinset}(2, 14)$ ($\mathrm{rad}(84) = 42 \in [49/2, 49)$), while $(1 / 2^{6+1}) \cdot 14^2 = 196 / 128 > 42 / 64 = \mathrm{rad}(84) / 2^6$.
  - `Papers.arxiv_2410_12234.prop_reduction_combined_bound_counterexample` shows that at $\lambda = 2 \in (0, 2]$, $X = 23474$, and $d = 6$, the coprime triple $(5850, 5887, 11737) = (26 \cdot 15^2, 7 \cdot 29^2, 97 \cdot 11^2)$ lies in $\mathrm{abcStarFinset}(2, 23474)$ ($\mathrm{rad}(5850 \cdot 5887 \cdot 11737) = 84474390 \in [11737^2 / 2, 11737^2)$), yet its canonical Lemma 2.2 anatomic factorization has unique dyadic powers of two satisfying $\prod_{j=1}^6 A_j B_j C_j = 2^{22} = 4194304 < 4304911.53125 = (1 / 2^{6+1}) X^2$.
- **Formalized statement**:
  `Papers.arxiv_2410_12234.IsAdmissibleReductionParams` and `exists_abcStarCount_le_monomialCount` (`AnatomicReduction.lean`) replace $2^{-(d+1)} X^\lambda$ by $2^{-(3d + 1 + \lambda)} X^\lambda$. Because $d = d(\varepsilon_0)$ and $\lambda$ are fixed whenever Proposition 2.1 is applied in Sections 5 and 6, $2^{-(3d + 1 + \lambda)}$ is absorbed into the implied constant of $X^\lambda \ll_{d, \lambda} \prod_{j=1}^d A_j B_j C_j$, leaving all downstream estimates unchanged.

## Source & Attribution

- **Title**: *Bounds on the exceptional set in the $abc$ conjecture*
- **Author(s)**: Christian Bernert, Tim Browning, Jared Duker Lichtman, Joni Teräväinen
- **Copyright**: Copyright © 2026 Christian Bernert, Tim Browning, Jared Duker Lichtman, Joni Teräväinen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.12234 (`arXiv:2410.12234v2`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary

For $\lambda > 0$ and $X \ge 1$, let $N_\lambda(X)$ (`Papers.arxiv_2410_12234.abcCount`) denote the number of coprime triples $(a, b, c) \in (\mathbb{N} \cap [1, X])^3$ satisfying $a + b = c$ and $\mathrm{rad}(a b c) < c^\lambda$, where $\mathrm{rad}(n) = \prod_{p \mid n} p$. While de Bruijn's smooth-number bound gives the baseline estimate $N_\lambda(X) \ll_{\lambda, \varepsilon} X^{2\lambda/3 + \varepsilon}$ (Proposition 1.1), this paper establishes unconditional power-saving improvements across $(9/11, 2]$ and specifically for $\lambda \in (0, 1)$:

1. **Theorem 1.2** (`abcCount_main_general`, `abcCount_main_general_sub_one`): For every $\lambda \in (0, 2]$ and $\varepsilon > 0$,
   $$N_\lambda(X) \ll_{\lambda, \varepsilon} X^{\frac{23\lambda + 3}{40} + \varepsilon},$$
   and in particular $N_\lambda(X) \ll_\lambda X^{13/20}$ (`0.65`) for every $\lambda \in (0, 1)$.
2. **Theorem 1.3** (`abcCount_main_optimal`): For every $\lambda \in (0, 1)$ and $\varepsilon > 0$,
   $$N_\lambda(X) \ll_{\lambda, \varepsilon} X^{3/5 + \varepsilon}.$$

The proof decomposes $a, b, c$ anatomically into $d = d(\varepsilon_0)$ power-weighted factors $n = n_0 \prod_{j=1}^d n_j^j$ (`exists_anatomic_factorization`), localizes $n_j$ into dyadic boxes to reduce $N_\lambda^*(X)$ to counting coprime solutions $B_d(a_0, b_0, c_0, \mathbf{A}, \mathbf{B}, \mathbf{C})$ of a $3d$-variable monomial equation (`exists_abcStarCount_le_monomialCount`), and combines three families of upper bounds on $B_d$:
- the divisor-function estimate $B_d \ll_\varepsilon X^\varepsilon \min(A B, A C, B C)$ (`monomialCount_le_min_prod`);
- Fourier-analytic $L^2$/$L^4$ moment interpolation on $[0, 1]$ (`monomialCount_fourier_bound`);
- Heath-Brown's geometry-of-numbers bound for primitive solutions to $a' x + b' y = c' z$ (`Nat.card_ternaryPrimitivePosFinset_le` and `monomialCount_geometry_bound`).

For $\lambda \in (0, 1)$, thirteen subset choices in the geometry-of-numbers bound and twenty-seven divisibility triples in the Fourier bound feed into a 22-inequality mixed-integer linear program (`linear_program_bound`), proved directly in Lean without external solver trust by branch-and-bound case-splitting into rational linear programming subgoals.

## Module Structure and Source Correspondence

All paper-specific declarations reside in `namespace Papers.arxiv_2410_12234`:

| Paper Section / Result | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Section 1 & Section 2 definitions, dyadic decomposition | `Papers/arxiv_2410_12234/Defs.lean` | `abcTripleFinset`, `abcCount`, `abcStarFinset`, `abcStarCount`, `dyadicBox`, `monomialFinset`, `monomialCount`, `abcCount_le_dyadic_sup`, `one_eight_nine_mem_abcTripleFinset` |
| Section 1 (Prop. 1.1) & Section 2 (Prop. 2.1, Lemma 2.2, Prop. 2.3) | `Papers/arxiv_2410_12234/AnatomicReduction.lean` | `anatomicDegree`, `exists_anatomic_factorization`, `IsAdmissibleReductionParams`, `exists_abcStarCount_le_monomialCount`, `monomialCount_le_min_prod`, `abcCount_trivial_bound` |
| Section 3, eqs. `(3.1)`–`(3.2)` ($L^2$ & $L^4$ exponential-sum moments) | `Papers/arxiv_2410_12234/ExponentialSums.lean` | `integral_stdExp_int_mul`, `monomialExpSum`, `monomialExpSum_second_moment_le`, `monomialExpSum_fourth_moment_le` |
| Section 3 (Prop. 3.1, Fourier-analytic monomial bound) | `Papers/arxiv_2410_12234/FourierBound.lean` | `monomialCount_fourier_bound` |
| Section 4, Heath-Brown's primitive ternary linear form bound | `PaperLib/NumberTheory/GeometryOfNumbers/TernaryLinear.lean` | `Int.ternaryPrimitiveSet`, `Int.ncard_ternaryPrimitiveSet_le`, `Nat.ternaryPrimitivePosFinset`, `Nat.card_ternaryPrimitivePosFinset_le` |
| Section 4 (Prop. 4.1, geometry-of-numbers monomial bound) | `Papers/arxiv_2410_12234/GeometryBound.lean` | `monomialCount_geometry_bound` |
| Section 6 & Appendix A (Prop. 6.1, 22-constraint LP bound $D \le 3/5$) | `Papers/arxiv_2410_12234/LinearProgram.lean` | `LinearProgramNonneg`, `LinearProgramConstraints`, `linear_program_bound`, `linear_program_bound_sharp` |
| Section 5 & Section 6 (Theorems 1.2 & 1.3) | `Papers/arxiv_2410_12234/MainTheorems.lean` | `abcCount_main_general`, `abcCount_main_general_sub_one`, `abcCount_main_optimal` |
| Formalization notes & counterexample witnesses | `Papers/arxiv_2410_12234/ErrataWitnesses.lean` | `one_eight_nine_no_strict_dyadic_cover`, `prop_reduction_proof_chain_counterexample`, `prop_reduction_combined_bound_counterexample` |

## Notes on Formalization Adjustments

Two minor endpoint and power-of-two constant adjustments in Section 2 (`dyadicBox A = [A, 2A) ∩ ℕ` in place of $(A, 2A]$, and $2^{-(3d + 1 + \lambda)} X^\lambda$ in place of $2^{-(d+1)} X^\lambda$ in Proposition 2.1) are documented in `## Formalization Notes` with counterexample witnesses in `ErrataWitnesses.lean`; neither affects the asymptotic bounds in Theorems 1.2 and 1.3. In addition, where `abc.tex` leaves fixed-$\lambda$ dependence of implied $O_\varepsilon(\cdot)$ constants tacit in Propositions 1.1 and Theorem 1.2(1), the formalized statements quantify $C > 0$ explicitly after $(\lambda, \varepsilon)$ (`∀ lam > 0, ∀ ε > 0, ∃ C > 0, ∀ X ≥ 1, ...`).
