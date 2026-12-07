# Forbidden Conductors and Sequences of $\pm 1$s (`arXiv:2408.10385v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, unconditional Lean 4 (`v4.36.0`, `module` system) formalization in Lean with standard
axioms of Maciej Radziejewski's paper establishing the density of forbidden conductors in $(0, 4)$
and positive accumulation points of rational forbidden conductors at $\frac{3 \pm \sqrt{5}}{2}$.

## Source & Attribution

- **Title**: *Forbidden conductors and sequences of $\pm 1$s*
- **Author**: Maciej Radziejewski
- **Source**: https://arxiv.org/abs/2408.10385v2 (`arXiv:2408.10385v2`); published in *Functiones et
  Approximatio Commentarii Mathematici* **71**(1): 127–136 (September 2024),
  DOI: https://doi.org/10.7169/facm/2121
- **Copyright**: Copyright © 2024 Maciej Radziejewski, retained under the Creative Commons
  Attribution 4.0 International license.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work is licensed "as-is" without warranties or conditions
  of any kind, as set forth in Section 5 of CC BY 4.0.
- **Modifications & Non-Endorsement**: The Lean 4 modules under `Papers/arxiv_2408_10385` and the
  accompanying `README.md` files are an AI-generated formalization adapted from the
  source paper; no endorsement by the original author or publisher is implied.

## Scope

All definitions, equations, facts, lemmas, propositions, main theorems, and concluding length-$5$
algebraic remarks of `arXiv:2408.10385v2` (Introduction and Sections 1–4) are formalized completely
in Lean 4 under standard Lean axioms.

## Module Architecture

| Module | Mathematical Scope |
|:--- |:--- |
| `Papers/arxiv_2408_10385.lean` | Top-level umbrella re-exporting all modules of the formalization. |
| `Papers/arxiv_2408_10385/Preliminaries.lean` | Introduction & Section 1: bottom-up `Option`-guarded evaluation of $c(q, \mathbf{m})$, conductor paths and loops $L(q)$, path weights $w(q, \mathbf{m})$, forbidden real and rational conductors, proper loops, the parity-index family $\mathcal{I}$ and continuant-type polynomials $f_n$, Fact 3, Lemma 4, and Lemma 5. |
| `Papers/arxiv_2408_10385/LongChain.lean` | Section 2: the threshold sequence $(x_n)_{n \ge 0}$ and chain-length invariant $C(q)$ for $2 < q < 4$, monotonicity and limit $\lim_{n \to \infty} x_n = 0$, the tail entry index $\ell$, and Proposition 6 on alternating $\pm 1$ chains inside non-zero proper loops. |
| `Papers/arxiv_2408_10385/AlternatingDensity.lean` | Section 3 & Theorem 1: additive character $e(x) = e^{2\pi i x}$, alternating polynomials $g_n(\lambda)$ and shifted sequences $(1, -1, \dots, (-1)^{n-1}, (-1)^n + c)$, Lemma 7 (root factorization), Lemma 8 ($g_n^2 + g_{n+1} g_{n-1} = 1$), Lemma 9 (non-unit loop weights), primitive root-square sets $U_n$ and $U$, and Theorem 1 proving density of forbidden conductors in $(0, 4)$. |
| `Papers/arxiv_2408_10385/RationalAccumulation.lean` | Section 4 & Theorem 2: rational length-$4$ shifted alternating loops $(1, -1, 1, -1, c)$, coprime divisibility and unit-norm reduction $b^2 - 3ab + a^2 = \pm 1$, unit factorization in $\mathbb{Z}[\frac{1 + \sqrt{5}}{2}]$ and explicit Fibonacci families, Theorem 2 establishing $\frac{3 \pm \sqrt{5}}{2}$ as accumulation points of forbidden rational conductors, and the concluding length-$5$ root upper bound $\le \frac{3 + \sqrt{5}}{2}$. |

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Module | Lean declaration(s) |
|:--- |:--- |:--- |
| Introduction, Eq. (1) (lines 65–74): nested fraction $c(q, \mathbf{m})$, paths, loops, $L(q)$, and prefix characterization | `Preliminaries.lean` | `Papers.arxiv_2408_10385.contFracInnerDenom`, `Papers.arxiv_2408_10385.contFracOption`, `Papers.arxiv_2408_10385.IsConductorPath`, `Papers.arxiv_2408_10385.contFracVal`, `Papers.arxiv_2408_10385.IsConductorLoop`, `Papers.arxiv_2408_10385.conductorLoopSet`, `Papers.arxiv_2408_10385.isConductorPath_iff_forall_prefix_not_loop`, `Papers.arxiv_2408_10385.zero_singleton_mem_conductorLoopSet`, `Papers.arxiv_2408_10385.double_zero_notMem_conductorLoopSet` |
| Introduction, Eqs. (2)–(3) (lines 75–94): path weight $w(q, \mathbf{m})$, unit-weight property on $L(q)$, and forbidden conductors | `Preliminaries.lean` | `Papers.arxiv_2408_10385.pathWeight`, `Papers.arxiv_2408_10385.pathWeight_singleton`, `Papers.arxiv_2408_10385.pathWeight_concat`, `Papers.arxiv_2408_10385.HasUnitLoopWeights`, `Papers.arxiv_2408_10385.IsForbiddenConductor`, `Papers.arxiv_2408_10385.isForbiddenConductor_iff`, `Papers.arxiv_2408_10385.forbiddenConductorSet`, `Papers.arxiv_2408_10385.forbiddenRatConductorSet` |
| Theorem 1 (lines 121–124): density of forbidden $q$ in $(0, 4)$ | `AlternatingDensity.lean` | `Papers.arxiv_2408_10385.Ioo_subset_closure_forbiddenConductorSet_inter`, `Papers.arxiv_2408_10385.Ioo_subset_closure_forbiddenConductorSet`, `Papers.arxiv_2408_10385.dense_forbiddenConductorSet_Ioo`, `Papers.arxiv_2408_10385.exists_forbiddenConductor_mem_Ioo` |
| Theorem 2 (lines 126–130): $\frac{3 - \sqrt{5}}{2}$ and $\frac{3 + \sqrt{5}}{2}$ are accumulation points of forbidden rational $q$ | `RationalAccumulation.lean` | `Papers.arxiv_2408_10385.goldenAccLower_mem_derivedSet_forbiddenRatConductorSet`, `Papers.arxiv_2408_10385.goldenAccUpper_mem_derivedSet_forbiddenRatConductorSet`, `Papers.arxiv_2408_10385.golden_pair_mem_derivedSet_forbiddenRatConductorSet`, `Papers.arxiv_2408_10385.golden_subset_derivedSet_forbiddenRatConductorSet`, `Papers.arxiv_2408_10385.abs_goldenAccLower_sub_approx`, `Papers.arxiv_2408_10385.abs_goldenAccUpper_sub_approx` |
| Introduction, Eq. (5) (lines 140–145): shifted alternating loops $(1, -1, \dots, (-1)^{n-1}, (-1)^n + c)$ and unit weight for $c \in \{0, (-1)^{n+1}\}$ | `AlternatingDensity.lean` | `Papers.arxiv_2408_10385.altShiftedSeq`, `Papers.arxiv_2408_10385.pathWeight_altShiftedSeq_eq_one_of_zero_or_sign` |
| Section 1 (lines 172–174): $e(x) = e^{2\pi i x}$ and proper / non-zero proper loops | `Preliminaries.lean`, `AlternatingDensity.lean` | `Papers.arxiv_2408_10385.expTwoPiI`, `Papers.arxiv_2408_10385.IsProperConductorLoop`, `Papers.arxiv_2408_10385.IsNonzeroProperConductorLoop`, `Papers.arxiv_2408_10385.isNonzeroProperConductorLoop_iff` |
| Section 1, Eq. (6) (lines 182–198) & Fact 3 (lines 202–205): parity-index sets $\mathcal{I}$, polynomials $f_n$, degree $n$, and leading coefficient $\prod_{i=0}^{n-1} m_i$ | `Preliminaries.lean` | `Papers.arxiv_2408_10385.IsParityIndexSet`, `Papers.arxiv_2408_10385.parityIndexFinsets`, `Papers.arxiv_2408_10385.contPoly`, `Papers.arxiv_2408_10385.contPolyList`, `Papers.arxiv_2408_10385.mvContPoly`, `Papers.arxiv_2408_10385.mvContPoly_natDegree`, `Papers.arxiv_2408_10385.mvContPoly_degree`, `Papers.arxiv_2408_10385.mvContPoly_leadingCoeff`, `Papers.arxiv_2408_10385.contPoly_coeff_self`, `Papers.arxiv_2408_10385.contPoly_natDegree_eq`, `Papers.arxiv_2408_10385.contPoly_leadingCoeff` |
| Section 1, Lemma 4 (lines 207–231): $f_0 = 1$, $f_1 = m_0 \lambda$, and $f_{n+1} = m_n \lambda f_n + f_{n-1}$ | `Preliminaries.lean` | `Papers.arxiv_2408_10385.contPoly_zero`, `Papers.arxiv_2408_10385.contPoly_one`, `Papers.arxiv_2408_10385.contPoly_add_two`, `Papers.arxiv_2408_10385.contPoly_succ_of_one_le`, `Papers.arxiv_2408_10385.contPolyList_concat` |
| Section 1, Lemma 5 (lines 232–252): $c(\lambda^2, \mathbf{m}) = f_{n+1} / (\lambda f_n)$ and $w(\lambda^2, \mathbf{m}) = \lvert f_n \rvert$ | `Preliminaries.lean` | `Papers.arxiv_2408_10385.contFracVal_sq_eq_contPoly_div`, `Papers.arxiv_2408_10385.contFracVal_sq_eq_contPolyList_div`, `Papers.arxiv_2408_10385.pathWeight_sq_eq_abs_contPoly`, `Papers.arxiv_2408_10385.pathWeight_sq_eq_abs_contPolyList`, `Papers.arxiv_2408_10385.isConductorPath_sq_iff`, `Papers.arxiv_2408_10385.isConductorLoop_sq_iff`, `Papers.arxiv_2408_10385.contFracVal_eq_contPoly_div`, `Papers.arxiv_2408_10385.pathWeight_eq_abs_contPoly` |
| Section 2 (lines 256–266): threshold sequence $(x_n)_{n \ge 0}$, monotonicity, absence of fixed points, $\lim_{n \to \infty} x_n = 0$, and $C(q)$ | `LongChain.lean` | `Papers.arxiv_2408_10385.loopThresholdReal`, `Papers.arxiv_2408_10385.loopThresholdSeq`, `Papers.arxiv_2408_10385.antitone_loopThresholdSeq`, `Papers.arxiv_2408_10385.one_sub_inv_mul_ne_self`, `Papers.arxiv_2408_10385.tendsto_loopThresholdReal_atTop`, `Papers.arxiv_2408_10385.tendsto_loopThresholdSeq_atTop`, `Papers.arxiv_2408_10385.maxChainLen`, `Papers.arxiv_2408_10385.le_maxChainLen_iff`, `Papers.arxiv_2408_10385.two_le_maxChainLen`, `Papers.arxiv_2408_10385.three_le_maxChainLen_of_golden` |
| Section 2, Proposition 6 (lines 267–322): $k \ge \ell + C(q)$ and $m_j = (-1)^j \varepsilon$ for $\ell \le j \le \ell + C(q) - 1$ on non-zero proper loops | `LongChain.lean` | `Papers.arxiv_2408_10385.tailEntryIndex`, `Papers.arxiv_2408_10385.long_chain_of_nonzero_proper_loop`, `Papers.arxiv_2408_10385.long_chain_of_nonzero_proper_loop_getElem`, `Papers.arxiv_2408_10385.long_chain_tailEntryIndex`, `Papers.arxiv_2408_10385.long_chain_tailEntryIndex_getElem`, `Papers.arxiv_2408_10385.five_halves_nonzeroProperLoop_witness` |
| Section 3, Lemma 7 (lines 326–379): $g_n(\lambda)$ binomial formula and root factorization $\pm \prod_{j=1}^n (\lambda - (e(j/(2n+2)) + e(-j/(2n+2))))$ | `AlternatingDensity.lean` | `Papers.arxiv_2408_10385.altContPoly`, `Papers.arxiv_2408_10385.altContPoly_eq_sum_choose`, `Papers.arxiv_2408_10385.exists_sign_altContPoly_map_complex_eq_prod`, `Papers.arxiv_2408_10385.altContPoly_map_complex_eq_prod`, `Papers.arxiv_2408_10385.altContPoly_map_real_eq_prod`, `Papers.arxiv_2408_10385.aeval_altContPoly_eq_zero_iff` |
| Section 3, Lemma 8 (lines 380–409): $g_n^2 + g_{n+1} g_{n-1} = 1$ ($n \ge 1$) | `AlternatingDensity.lean` | `Papers.arxiv_2408_10385.altContPoly_sq_add_mul_eq_one`, `Papers.arxiv_2408_10385.altContPoly_succ_sq_add_mul_eq_one` |
| Section 3, Lemma 9 (lines 410–440): $w(q, \mathbf{m}) \ne 1$ for $(1, -1, \dots, (-1)^{n-1}, (-1)^n + c) \in L(q)$ when $c \in \mathbb{Z} \setminus \{0, (-1)^{n+1}\}$ | `AlternatingDensity.lean` | `Papers.arxiv_2408_10385.pathWeight_altShiftedSeq_ne_one`, `Papers.arxiv_2408_10385.pathWeight_altShiftedSeq_eq_inv_sqrt` |
| Section 3 (lines 441–485): primitive root-square sets $U_n$, pairwise disjointness, density of $U = \bigcup_{n \ge 1} U_n$ in $[0, 4)$, and $U \subseteq \mathrm{derivedSet}(\text{forbidden})$ | `AlternatingDensity.lean` | `Papers.arxiv_2408_10385.primRootSqSet`, `Papers.arxiv_2408_10385.primRootSqUnion`, `Papers.arxiv_2408_10385.pairwise_disjoint_primRootSqSet`, `Papers.arxiv_2408_10385.Ico_subset_closure_primRootSqUnion`, `Papers.arxiv_2408_10385.primRootSqUnion_subset_derivedSet` |
| Section 4 (lines 489–541): length-$4$ evaluation, coprime unit-norm equivalence $b^2 - 3ab + a^2 = \pm 1$, sufficient rational loop criterion, and $\mathbb{Z}[\frac{1 + \sqrt{5}}{2}]$ unit / Fibonacci sequences | `RationalAccumulation.lean` | `Papers.arxiv_2408_10385.contFracVal_four_alt`, `Papers.arxiv_2408_10385.pathWeight_four_alt`, `Papers.arxiv_2408_10385.exists_four_alt_mem_conductorLoopSet_iff_dvd`, `Papers.arxiv_2408_10385.quadNorm_dvd_num_iff_unit`, `Papers.arxiv_2408_10385.div_mem_forbiddenRatConductorSet_of_unit_norm`, `Papers.arxiv_2408_10385.mul_sub_goldenAcc_eq_quadNorm`, `Papers.arxiv_2408_10385.exists_forbiddenRat_close_goldenAccUpper`, `Papers.arxiv_2408_10385.fib_ratio_upper_mem_forbiddenRatConductorSet`, `Papers.arxiv_2408_10385.fib_ratio_lower_mem_forbiddenRatConductorSet` |
| Section 4, Concluding Remark (lines 544–565): general length-$5$ non-zero formula and root bound $\omega_{1,2} \le \frac{3 + \sqrt{5}}{2}$ | `RationalAccumulation.lean` | `Papers.arxiv_2408_10385.contFracVal_rat_length_five`, `Papers.arxiv_2408_10385.eq_roots_of_length_five_quad_eq_zero`, `Papers.arxiv_2408_10385.length_five_root_le_goldenAccUpper`, `Papers.arxiv_2408_10385.exists_alt_triple_of_length_five_loop`, `Papers.arxiv_2408_10385.length_five_quad_root_le_goldenAccUpper` |

## Formalization Notes

All 9 numbered statements and concluding remarks of `arXiv:2408.10385v2` hold as stated. During formalization, the following minor proof-presentation details in the source paper were handled directly:

1. **Lemma 5 (proof)**: In the displayed intermediate step in the proof of Lemma 5, the inner denominator ratio is written as $f_n / f_{n-1}$ where the recurrence shift requires $f_n / (\lambda f_{n-1})$. The statement of Lemma 5 is unaffected; the formalization proves it directly via `path_sq_bundle`, and `aeval_contPoly_div_mul_eq_inv` records the exact ratio identity.
2. **Proposition 6 (proof)**: The proof partitions $(1 / q, +\infty]$ using $1 \le j \le h$ without explicitly defining $h = C(q) + 1$. At $j = C(q) + 1$, the bound $|1 / (q c(q, \mathbf{m}_i))| < 1$ follows directly from $|c(q, \mathbf{m}_i)| > 1 / q$, and the subsequent inductive arguments invoke the threshold intervals only for $1 \le j \le C(q)$ where $1 / (q x_j) \le 1$ holds.
3. **Theorem 1 (proof)**: When choosing $t_1 > t_0$ for $t_0 \in U_n$, the disjointness condition in the source proof lists $k \in \{1, \dots, n - 1, n + 1\}$ and omits $k = n$ (relevant when $|U_n| \ge 2$), and the subsequent expressions write $g_{n+1}(x)$ and $g_n(x)$ (with $\sqrt{x}$ for $\sqrt{q_k}$) in place of $g_{n+1}(\sqrt{x})$ and $g_n(\sqrt{x})$. The formalization excludes the full finite union $\bigcup_{k=1}^{n+1} U_k$ on $(t_0, t_1]$ and evaluates $g_{n+1}$ and $g_n$ at $\sqrt{x}$, establishing Theorem 1 as stated.
