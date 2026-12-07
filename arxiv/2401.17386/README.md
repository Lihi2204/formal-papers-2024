# Formalization of *Signs behaviour of sums of weighted numbers of compositions* (`arXiv:2401.17386v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Filip Gawron and Maciej Ulas
- **Paper**: *Signs behaviour of sums of weighted numbers of compositions* (`arXiv:2401.17386v1`, submitted `2024-01-30`; published in *The Ramanujan Journal*, 2025, DOI `10.1007/s11139-024-01006-1`)
- **Compiled TeX source**: `main.tex` (`arXiv:2401.17386v1`)
- **Lean modules**: `Papers.arxiv_2401_17386.*` (`Papers/arxiv_2401_17386/*.lean`)

## Formalization Notes

Reference source: `main.tex` (*Signs behaviour of sums of weighted
numbers of compositions*, by Filip Gawron and Maciej Ulas; `arXiv:2401.17386v1`, DOI
`10.1007/s11139-024-01006-1`).

### 1. Strict inequality between composition and partition counts (`main.tex:80`)

- **Compiled statement**: In Section 1 (`main.tex:80`), the paper writes that $c_A(n) > p_A(n)$
  for every $A \subset \mathbb{N}_+$ with $\#A \ge 2$ and $n > \min(A)$.
- **Note**: The non-strict bound $p_A(n) \le c_A(n)$ holds unconditionally, but strict
  inequality fails when every $A$-composition of $n$ consists of equal parts.
- **Counterexample (`Papers/arxiv_2401_17386/Defs.lean`)**:
  `Papers.arxiv_2401_17386.Combinatorics.compCount_not_gt_partCount_counterexample` verifies that
  for $A = \{1, 2, 3\}$ and $n = 2$, all stated assumptions hold ($A \subset \mathbb{N}_+$,
  $\#A = 3 \ge 2$, and $\min(A) = 1 < 2$), yet $p_A(2) = c_A(2) = 2$.
- **Amended statements**: `Papers.arxiv_2401_17386.Combinatorics.partCount_le_compCount` proves
  $p_A(n) \le c_A(n)$ for all $A$ and $n$, and
  `Papers.arxiv_2401_17386.Combinatorics.partCount_lt_compCount_iff_exists_ne` proves the sharp
  characterization that $p_A(n) < c_A(n)$ holds if and only if there exists an $A$-composition of
  $n$ containing at least two distinct parts (with
  `Papers.arxiv_2401_17386.Combinatorics.partCount_lt_compCount_of_add_mem` giving
  $p_A(a + b) < c_A(a + b)$ whenever $a, b \in A \cap \mathbb{N}_+$ are distinct).

### 2. Quantifier scope in the sign-preservation corollary (`main.tex:277`, `main.tex:284–288`)

- **Compiled statement**: Corollary 2.4 (`main.tex:269–278`) fixes $k, n \in \mathbb{N}$ and
  states: *"In particular, if $(-1)^n S_{A,0}(n) \ge 0$ then for each $k \in \mathbb{N}$ we have
  $(-1)^n S_{A,k}(n) \ge 0$."*
- **Note**: Under a single fixed index $n$, the hypothesis $(-1)^n S_{A,0}(n) \ge 0$ does not
  imply $(-1)^n S_{A,k}(n) \ge 0$ for $k \ge 1$, because the convolution recurrence expresses
  $S_{A,k}(n)$ in terms of $S_{A,j}(m)$ across all $0 \le m \le n$ (and the proof at `main.tex:284`
  implicitly quantifies over all $m$).
- **Counterexample (`Papers/arxiv_2401_17386/Identities.lean`)**:
  `Papers.arxiv_2401_17386.Combinatorics.erratum2_prodrec_single_n_counterexample` proves that for
  $A = \{1, 2\}$ (nonempty and contained in $\mathbb{N}_+$) and $n = 5$, we have
  $(-1)^5 S_{A,0}(5) = 0 \ge 0$, whereas $(-1)^5 S_{A,1}(5) = -2 < 0$.
- **Amended statements**: `Papers.arxiv_2401_17386.Combinatorics.nonneg_altSign_of_forall_le_zero`
  assumes $0 \le (-1)^m S_{A,0}(m)$ for all $m \le n$ and concludes $0 \le (-1)^n S_{A,k}(n)$ for
  every $k \in \mathbb{N}$; `Papers.arxiv_2401_17386.Combinatorics.nonneg_altSign_of_forall_zero`
  gives the global form assuming nonnegativity for all $m \in \mathbb{N}$.

### 3. Root-of-unity degree check in the proof of Corollary 3.10 (`main.tex:471`)

- **Compiled statement**: In proving Corollary 3.10 for $A = \{2, 3\}$ (`main.tex:471`), the proof
  observes $[\mathbb{Q}(\zeta) : \mathbb{Q}] \le 12$ for $\zeta = z / |z|$ and writes *"so it is
  enough to check that $\zeta^{12} \neq 1$"*.
- **Note**: An $N$-th primitive root of unity satisfies $[\mathbb{Q}(\zeta): \mathbb{Q}] =
  \varphi(N) \le 12$, which does not imply $N \mid 12$ (and hence does not force $\zeta^{12} = 1$).
- **Counterexample (`Papers/arxiv_2401_17386/NonperiodicSigns.lean`)**:
  `Papers.arxiv_2401_17386.Combinatorics.cyclotomic_five_root_counterexample_for_deg_le_twelve`
  proves that $\zeta = e^{2\pi i / 5}$ satisfies $|\zeta| = 1$, $\operatorname{Im}(\zeta) \ne 0$,
  $[\mathbb{Q}(\zeta) : \mathbb{Q}] \le 12$ (in fact $4$), and $\zeta^{12} \ne 1$, yet
  $\zeta^5 = 1$.
- **Amended proof and statements**: Corollary 3.10 itself holds unconditionally for both
  $A = \{2, 3\}$ and $A = \{1, 4\}$.
  `Papers.arxiv_2401_17386.Combinatorics.not_pow_eq_one_of_add_inv_isRoot_of_all_real` replaces the
  degree-$12$ check by showing that if $\zeta$ were a root of unity then every complex conjugate
  of $\zeta + \zeta^{-1}$ over $\mathbb{Q}$ would be real, which is ruled out for both
  $A = \{2, 3\}$
  (`Papers.arxiv_2401_17386.Combinatorics.not_isEventuallyPeriodic_intSign_altMomentSum_two_three`)
  and $A = \{1, 4\}$
  (`Papers.arxiv_2401_17386.Combinatorics.not_isEventuallyPeriodic_intSign_altMomentSum_one_four`).

## Source & Attribution

- **Title**: *Signs behaviour of sums of weighted numbers of compositions*
- **Author(s)**: Filip Gawron, Maciej Ulas
- **Copyright**: Copyright © 2024 Filip Gawron, Maciej Ulas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.17386v1 (`arXiv:2401.17386v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable definitions, lemmas, propositions, theorems, and corollaries across Sections 1–4 of `main.tex` are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- Three statement and proof discrepancies in the compiled source are documented in `## Formalization Notes`, each accompanied by a compiling counterexample and a sharp amended theorem.
- The open even-interval eventual-periodicity conjecture (Section 3, Conjecture 3.5) is stated as a `Prop` predicate `Papers.arxiv_2401_17386.Combinatorics.evenIntervalSignConjecture` (capturing eventual period `2(m+1)` and, for `k ≥ 2(m+1)`, eventual equality with a cyclic shift of the repeating block `(1_{m+1}, (-1)_{m+1})`). The proved optimality observation (Section 4, `Papers.arxiv_2401_17386.Combinatorics.optimal_extension_Icc_of_even`), the counting lower bound for $F(N)$ (`Papers.arxiv_2401_17386.Combinatorics.two_pow_le_nonnegSignSubsetCount`), and the disjoint-union generating-function identity (`Papers.arxiv_2401_17386.Combinatorics.inv_compBivarSeries_add_sub_union_of_disjoint`) are formalized as theorems.
- Routine typographical slips in `main.tex`—such as `(-1)^k` in the abstract (`main.tex:64`), `t^n` in the sums for $p_{A,n}(t)$ and $f_{A,n}(t)$ (`main.tex:88, 107`), $\delta^{(n)}$ in Lemma 2.1(4) (`main.tex:146`), $S_{A,k-j}(i)$ in Corollary 2.4's proof (`main.tex:286`), $\mathrm{sing}$ and $\pmod*{m}$ in Proposition 3.3 (`main.tex:327, 344`), omitted $\operatorname{sign}$ in Conjecture 3.5 (`main.tex:367`), and `\forall! n` in the definition of $F(N)$ (`main.tex:512`)—are resolved silently in the corresponding Lean definitions and theorem statements.

## Module Structure and Section Mapping

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2401_17386.EulerOperator` | Section 2, Lemma 2.1 (`main.tex:137–154`) | `Papers.arxiv_2401_17386.eulerDerivation_smul_add_smul`, `Papers.arxiv_2401_17386.natDegree_eulerDerivation_of_not_mem_range_C`, `Papers.arxiv_2401_17386.iterate_eulerDerivation_mul`, `Papers.arxiv_2401_17386.iterate_eulerDerivation_sum_range` |
| `Papers.arxiv_2401_17386.Defs` | Section 1 (`main.tex:71–113`) & Section 2 setup (`main.tex:156–163`) | `Papers.arxiv_2401_17386.Combinatorics.restrictedCompositions`, `Papers.arxiv_2401_17386.Combinatorics.restrictedPartitions`, `Papers.arxiv_2401_17386.Combinatorics.cutSet`, `Papers.arxiv_2401_17386.Combinatorics.charSeries`, `Papers.arxiv_2401_17386.Combinatorics.compSeries`, `Papers.arxiv_2401_17386.Combinatorics.partSeries`, `Papers.arxiv_2401_17386.Combinatorics.compPoly`, `Papers.arxiv_2401_17386.Combinatorics.partPoly`, `Papers.arxiv_2401_17386.Combinatorics.compBivarSeries`, `Papers.arxiv_2401_17386.Combinatorics.altMomentSum`, `Papers.arxiv_2401_17386.Combinatorics.hasProd_partSeries`, `Papers.arxiv_2401_17386.Combinatorics.partCount_le_compCount`, `Papers.arxiv_2401_17386.Combinatorics.compCount_not_gt_partCount_counterexample`, `Papers.arxiv_2401_17386.Combinatorics.partCount_lt_compCount_iff_exists_ne` |
| `Papers.arxiv_2401_17386.Identities` | Section 2 (Theorem 2.2, Theorem 2.3, Corollary 2.4, Remark 2.5 ratio) & Section 4 functional equation (`main.tex:534`) | `Papers.arxiv_2401_17386.Combinatorics.altMomentSum_eq_eval_neg_one_iterate_eulerDerivation`, `Papers.arxiv_2401_17386.Combinatorics.compPoly_eq_X_mul_sum_cutSet`, `Papers.arxiv_2401_17386.Combinatorics.sum_cutSet_mul_eulerDerivation_compPoly_eq`, `Papers.arxiv_2401_17386.Combinatorics.compPoly_add_comp_neg_X`, `Papers.arxiv_2401_17386.Combinatorics.sum_compPoly_oddPart_mul_add_eq`, `Papers.arxiv_2401_17386.Combinatorics.compPoly_comp_neg_X_of_evenPart_eq_empty`, `Papers.arxiv_2401_17386.Combinatorics.eulerDerivation_compPoly_eq_sum_charRatio`, `Papers.arxiv_2401_17386.Combinatorics.eulerDerivation_compPoly_eq_sum`, `Papers.arxiv_2401_17386.Combinatorics.altMomentSum_succ_eq_sum_charRatio`, `Papers.arxiv_2401_17386.Combinatorics.altMomentSum_succ_eq_sum_choose`, `Papers.arxiv_2401_17386.Combinatorics.erratum2_prodrec_single_n_counterexample`, `Papers.arxiv_2401_17386.Combinatorics.nonneg_altSign_of_forall_le_zero`, `Papers.arxiv_2401_17386.Combinatorics.charRatioSeries_one_two_three`, `Papers.arxiv_2401_17386.Combinatorics.inv_compBivarSeries_add_sub_union_of_disjoint` |
| `Papers.arxiv_2401_17386.SignPositivity` | Section 3 (Corollary 3.1, Proposition 3.3, Conjecture 3.5, Remark 3.6, Theorem 3.7, Theorem 3.8) & Section 4 (`main.tex:482, 512, 516`) | `Papers.arxiv_2401_17386.Combinatorics.altMomentSum_zero_of_forall_odd`, `Papers.arxiv_2401_17386.Combinatorics.nonneg_altSign_of_forall_odd`, `Papers.arxiv_2401_17386.Combinatorics.altSign_Icc_one_of_odd`, `Papers.arxiv_2401_17386.Combinatorics.nonneg_altSign_Icc_one_of_odd`, `Papers.arxiv_2401_17386.Combinatorics.altSign_Icc_one_of_even`, `Papers.arxiv_2401_17386.Combinatorics.evenIntervalSignConjecture`, `Papers.arxiv_2401_17386.Combinatorics.compPoly_Ici_one_of_one_le`, `Papers.arxiv_2401_17386.Combinatorics.altMomentSum_Ici_one_eq_zero_of_add_one_lt`, `Papers.arxiv_2401_17386.Combinatorics.altSign_sdiff_even_eq_compCount`, `Papers.arxiv_2401_17386.Combinatorics.nonneg_altSign_sdiff_even`, `Papers.arxiv_2401_17386.Combinatorics.nonemptySubsetSums`, `Papers.arxiv_2401_17386.Combinatorics.altSign_nonemptySubsetSums_eq_partCount`, `Papers.arxiv_2401_17386.Combinatorics.exists_finite_even_nonneg_altSign_of_odd_set`, `Papers.arxiv_2401_17386.Combinatorics.optimal_extension_Icc_of_even`, `Papers.arxiv_2401_17386.Combinatorics.nonnegSignSubsetCount`, `Papers.arxiv_2401_17386.Combinatorics.two_pow_le_nonnegSignSubsetCount` |
| `Papers.arxiv_2401_17386.NonperiodicSigns` | Remark 2.5 (`main.tex:296`), Theorem 3.9 (`main.tex:423–466`), Corollary 3.10 (`main.tex:467–472`) | `Papers.arxiv_2401_17386.Combinatorics.IsEventuallyPeriodic`, `Papers.arxiv_2401_17386.Combinatorics.not_isEventuallyPeriodic_sign_mul_inv_poly`, `Papers.arxiv_2401_17386.Combinatorics.not_isEventuallyPeriodic_sign_inv_poly`, `Papers.arxiv_2401_17386.Combinatorics.not_isEventuallyPeriodic_sign_coeff_inv_poly`, `Papers.arxiv_2401_17386.Combinatorics.not_isEventuallyPeriodic_sign_charRatio_one_two_three`, `Papers.arxiv_2401_17386.Combinatorics.not_pow_eq_one_of_add_inv_isRoot_of_all_real`, `Papers.arxiv_2401_17386.Combinatorics.not_isEventuallyPeriodic_intSign_altMomentSum_two_three`, `Papers.arxiv_2401_17386.Combinatorics.not_isEventuallyPeriodic_intSign_altMomentSum_one_four`, `Papers.arxiv_2401_17386.Combinatorics.cyclotomic_five_root_counterexample_for_deg_le_twelve` |

## Verification

```bash
lake build
lake exe runLinter --no-build Papers.arxiv_2401_17386.EulerOperator Papers.arxiv_2401_17386.Defs Papers.arxiv_2401_17386.Identities Papers.arxiv_2401_17386.SignPositivity Papers.arxiv_2401_17386.NonperiodicSigns
lake exe module-system Papers
lake exe axioms --root Papers
```
