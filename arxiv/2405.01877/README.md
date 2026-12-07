# A divisor generating $q$-series identity and its applications to probability theory and random graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Archit Agarwal, Subhash Chand Bhoria, Pramod Eyyunni, and Bibekananda Maji, *A divisor generating $q$-series identity and its applications to probability theory and random graphs* (`arXiv:2405.01877`).

## Formalization Notes

The following discrepancies were identified in the compiled LaTeX source of Archit Agarwal, Subhash Chand Bhoria, Pramod Eyyunni, and Bibekananda Maji, *A divisor generating $q$-series identity and its applications to probability theory and random graphs* (`arXiv:2405.01877`, `main.tex`). Each item cites the exact compiled location, the compiling Lean counterexample or refutation theorem, and the sharp amended statement formalized in `Papers.arxiv_2405_01877`.

1. **Corollary 2.3 (`main.tex` lines 310–315): omitted convergence hypothesis $|a| < 1$.**
   - *Statement in source*: Stated for complex numbers $a, b, c, \alpha$ with $|c| < 1$ (under the standing assumption $|q| < 1$), omitting the bound $|a| < 1$ needed for the left-hand series $\sum_{n=0}^{\infty} \frac{(b/a)_n a^n}{(1 - c q^n)^{\alpha} (q)_n}$ to converge.
   - *Counterexample*: `Papers.arxiv_2405_01877.counterexample_two_var_rajat_rahul_without_norm_a_lt_one` (`GeneralIdentity.lean`) verifies that at $q = 1/2$, $a = 3$, $b = 0$, $c = 0$, $\alpha = 1$, all stated hypotheses ($|q| < 1$, $|c| < 1$, $a \ne 0$) hold, yet the left-hand series diverges while the right-hand sum equals $1 / (3; 1/2)_\infty \ne 0$.
   - *Repair*: `tsum_two_var_rajat_rahul` restores $|a| < 1$ (with $a \ne 0$, and `tsum_two_var_rajat_rahul_a_zero` covers the $a \to 0$ limit).

2. **Section 2.1 (Eq. (2.3) and surrounding prose, `main.tex` lines 382–389, 408–417, 458–461, 1333): Dilcher's original $U_t(q)$ identity holds without error.**
   - *Statement in source*: Section 2.1 asserts that Dilcher's identity (Eq. (2.3)) contains an error because the right-hand side uses $U_t(q) = U_{t,1}(q)$ rather than the shifted tails $U_{t, j+t}(q)$ arising from setting $r = 1$ in Theorem 2.6. Additionally, the intermediate rewrite at lines 459–461 factors $C(k, r, t)$ outside a sum while leaving the bound summation index $j$ free inside $U_{t, r+j+t-1}(q)$.
   - *Refutation*: `Papers.arxiv_2405_01877.sum_uchimuraTail_eq_sum_uchimuraTail_one` (`DilcherIdentity.lean`) proves that for every $|q| < 1$ and $k \in \mathbb{N}$, the shifted-tail expression from $r = 1$ of Theorem 2.6 and Dilcher's original $U_t(q) = U_{t, 1}(q)$ expression are identically equal, because for each $m \ge 1$ and $1 \le n < m$, $\sum_{t=1}^{m} \frac{s(m, t)}{m!} n^t = \binom{n}{m} = 0$ annihilates the finite prefix difference $U_{t,1}(q) - U_{t,m}(q)$.
   - *Formalized results*: Both Theorem 2.6 (`tsum_dilcher_generalization`) and Dilcher's original identity (`tsum_dilcher_eq_sum_uchimuraTail_one`, `tsum_dilcher_eq_sum_dilcherSeq`) are proved unconditionally.

3. **Corollary 2.9 (`main.tex` lines 501–508): boundary failure at $j = 1$ for $\sum_{t=1}^j s(j, t) = 0$.**
   - *Statement in source*: Claims $\sum_{t=1}^j s(j, t) = 0$ for all $j \in \mathbb{N}$ (where $\mathbb{N} = \{1, 2, \dots\}$ in the paper's notation).
   - *Counterexample*: `Papers.arxiv_2405_01877.counterexample_sum_signedStirlingFirst_one` (`DilcherCombinatorics.lean`) verifies that at $j = 1$, $\sum_{t=1}^1 s(1, t) = s(1, 1) = 1 \ne 0$.
   - *Repair*: `sum_Icc_signedStirlingFirst_eq_zero` proves $\sum_{t=1}^j s(j, t) = 0$ for all $j \ge 2$ (while `sum_Icc_dilcherSeq_eq_one` holds for all $k \ge 1$).

4. **Theorem 2.10 (Eq. (2.18), `main.tex` lines 517–532): omitted convergence hypothesis $|a| < 1$.**
   - *Statement in source*: States Eq. (2.18) under $|ac| < 1$ and $|cq| < 1$ (plus standing $|q| < 1$), omitting $|a| < 1$ (which is explicitly required in Lemma 5.1 used in the proof).
   - *Counterexample*: `Papers.arxiv_2405_01877.counterexample_gupta_kumar_poly_without_norm_a_lt_one` (`GuptaKumarPolynomial.lean`) verifies that at $q = 1/2$, $c = 1/6$, $a = 3$, $k = 1$, all stated bounds ($|q| < 1$, $|ac| < 1$, $|cq| < 1$, $a \ne 0$, $c \ne 0$, and $a q^n \ne 1$ for all $n \ge 0$) hold, yet the left-hand series diverges while the right-hand side is nonzero.
   - *Repair*: `tsum_gupta_kumar_poly_generalization_explicit`, `tsum_gupta_kumar_poly_generalization_prod`, and `exists_poly_gupta_kumar_generalization` include $|a| < 1$ (and $c \ne 0$).

5. **Theorem 2.12 (`main.tex` lines 548–553) and Corollary 2.14 (`main.tex` lines 563–568): Bell-polynomial equality fails at $m = 0$.**
   - *Statement in source*: Both results state the three-way equality for every non-negative integer $m$, equating $M_{m, c}(q) = \sum_{n=1}^{\infty} n^m c^n q^n (q^{n+1})_\infty$ with the Eulerian–Ramanujan series and with $\frac{(q)_\infty}{(cq)_\infty} Y_m(K_{1,c}(q), \dots, K_{m,c}(q))$. While the first equality holds for all $m \ge 0$, the Bell-polynomial identity Eq. (1.11) holds only for $m \ge 1$: at $m = 0$, $M_{0,c}(q) = \frac{(q)_\infty}{(cq)_\infty} - (q)_\infty$ whereas $\frac{(q)_\infty}{(cq)_\infty} Y_0(\dots) = \frac{(q)_\infty}{(cq)_\infty}$ (and at $c = 1$, $M_{0,1}(q) = 1 - (q)_\infty \ne 1 = Y_0(\dots)$).
   - *Counterexamples*: `Papers.arxiv_2405_01877.counterexample_new_expression_abem_zero` and `Papers.arxiv_2405_01877.counterexample_uchimura_new_expression_zero` (`EulerianRamanujan.lean`) exhibit the failure at $m = 0$, $q = 1/2$ (and $c = 1$).
   - *Repair*: `uchimuraM_eq_tsum_eulerianPoly` and `uchimuraM_one_eq_tsum_eulerianPoly` prove the first equality for all $m \ge 0$, while `tsum_new_expression_abem` and `tsum_uchimura_identity_new_expression` establish the full three-way identity for all $m \ge 1$.

6. **Eq. (1.1) (`main.tex` lines 137–140), Theorem 2.12 (`main.tex` lines 548–553), and Corollary 2.13 (`main.tex` lines 555–560): omitted convergence hypothesis $|cq| < 1$.**
   - *Statement in source*: Stated for arbitrary $c \in \mathbb{C}$ (with $c q^n \ne 1$ in Eq. (1.1)) under $|q| < 1$, omitting the bound $|cq| < 1$ needed for the divisor series $\sum_{n=1}^\infty \frac{c^n q^n}{1 - q^n}$ and the Uchimura-type series $M_{m, c}(q) = \sum_{n=1}^\infty n^m c^n q^n (q^{n+1})_\infty$ to converge.
   - *Counterexamples*: `Papers.arxiv_2405_01877.counterexample_new_expression_abem_divergent` and `Papers.arxiv_2405_01877.counterexample_entry4_divergent` (`EulerianRamanujan.lean`) verify that at $c = 5$, $q = 1/4$ (where $|q| < 1$ and $c q^{n+1} \ne 1$ for every $n \ge 0$), the Eulerian–Ramanujan and Entry 4 series converge to nonzero values while both the divisor-type and Uchimura-type series diverge.
   - *Repair*: `tsum_new_expression_abem`, `tsum_ramanujan_entry4`, and `tsum_entry4_with_uchimura` include $|cq| < 1$.

7. **Theorem 3.2 (`main.tex` lines 673–687): omitted convergence hypothesis $|a| < 1$ (and unnecessary $a f(1) = 0$).**
   - *Statement in source*: States the polynomial limit formula for $t_\ell(a, q)$ (under Eq. (3.11) for $t_n(a, q)$) without explicitly listing the convergence bound $|a| < 1$ (which is stated in Theorem 3.3 and required for the series $P_j(a, q)$ to converge and for $1 - a q^n \ne 0$ for all $n \ge 1$), while assuming the unnecessary side condition $a f(1) = 0$.
   - *Repair*: `tendsto_genAcsSeq_polynomial` and `tendsto_genAcsSeq_polynomial_aeval` (`PolynomialLimits.lean`) include `‖a‖ < 1` (together with `‖q‖ < 1`) and drop the unnecessary $a f(1) = 0$ hypothesis, as the $a f(1) / (1 - a)$ boundary terms from telescoping and the generating function cancel identically.

## Source & Attribution

- **Title**: *A divisor generating q-series identity and its applications to probability theory and random graphs*
- **Author(s)**: Archit Agarwal, Subhash Chand Bhoria, Pramod Eyyunni, Bibekananda Maji
- **Copyright**: Copyright © 2024 Archit Agarwal, Subhash Chand Bhoria, Pramod Eyyunni, Bibekananda Maji (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.01877v1 (`arXiv:2405.01877v1`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All results are formalized in namespace `Papers.arxiv_2405_01877` (re-exported via `Papers/arxiv-2405.01877.lean`) using canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`TauCeti.qPochhammer`, `TauCeti.qPochhammerInf`, `Complex.polylog`, `Nat.signedStirlingFirst`, `Nat.stirlingSecond`, `ordBellPoly`, `Polynomial.hirzebruchEulerianPoly`, `MvPolynomial`, `Polynomial`, `ArithmeticFunction.sigma`, `PMF`, `Digraph (Fin n)`, and `ProbabilityTheory.prodPMF`). Every theorem, corollary, lemma, remark, and section application is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

Where a compiled statement in `arXiv:2405.01877` requires a missing convergence or index bound (e.g., $|a| < 1$, $|cq| < 1$, $m \ge 1$, or $j \ge 2$), the formalization provides both the sharp amended theorem and a compiling counterexample demonstrating necessity; see `## Formalization Notes` for details. For Theorems 3.2–3.3 and Corollary 3.4, the formalization establishes the limit formulas without needing the paper's simplifying hypothesis $a f(1) = 0$ (as the boundary contributions cancel identically), strictly strengthening the stated conditions.

## Module Map

| Module | Paper Coverage | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv-2405.01877/GeneralIdentity.lean` | §2 Thms 2.1–2.2, Cors 2.3–2.5; §4 Chu–Vandermonde | `tsum_general_f_identity`, `tsum_rajat_rahul_generalization`, `tsum_two_var_rajat_rahul`, `tsum_two_var_rajat_rahul_a_zero`, `tsum_gupta_kumar_extension`, `tsum_gupta_kumar_extension_gamma`, `tsum_uchimura_two_var`, `tsum_uchimura_two_var_gamma`, `sum_choose_mul_choose_eq_choose_add_sub_one` |
| `Papers/arxiv-2405.01877/DilcherCombinatorics.lean` | §2.1 Thms 2.7–2.8, Remark 1, Cor 2.9 | `dilcherA`, `dilcherC`, `dilcherSeq`, `dilcherA_recurrence`, `dilcherC_recurrence`, `dilcherSeq_recurrence`, `sum_dilcherA`, `sum_dilcherC`, `sum_Icc_signedStirlingFirst_eq_zero`, `sum_Icc_dilcherSeq_eq_one` |
| `Papers/arxiv-2405.01877/DilcherIdentity.lean` | §2.1 Thm 2.6, Dilcher specialization | `uchimuraTail`, `dilcherV`, `tsum_dilcher_generalization`, `tsum_dilcher_specialization_one`, `sum_uchimuraTail_eq_sum_uchimuraTail_one`, `tsum_dilcher_eq_sum_uchimuraTail_one`, `tsum_dilcher_eq_sum_dilcherSeq` |
| `Papers/arxiv-2405.01877/SpecialPolynomials.lean` | §1.1, §2.2 Bell & Eulerian polynomials | `completeBellPoly`, `bellMultiIndices`, `completeBellPoly_eq_sum_bellMultiIndices`, `eulerianPoly`, `eulerDeriv`, `eulerDeriv_iterate_div_one_sub`, `iteratedDeriv_eulerianGenFun_zero` |
| `Papers/arxiv-2405.01877/DivisorSeries.lean` | §1.1, §2.2 generalized divisor series | `weightedDivisorSum`, `uchimuraM`, `divisorK`, `divisorS`, `divisorR`, `divisorFrakS`, `divisorS_eq_divisorK`, `uchimuraM_eq_qPochhammerInf_div_mul_completeBellPoly`, `uchimuraM_one_eq_completeBellPoly` |
| `Papers/arxiv-2405.01877/RandomDigraph.lean` | §3.2 $G_{n,p}$ random acyclic digraphs | `edgeDigraph`, `gnpDagPMF`, `dagReachCount`, `dagReachPMF`, `dagReachPMF_toReal_eq_dagReachProb`, `dagReachMean_succ`, `tendsto_sub_dagReachMean`, `tendsto_sub_dagReach_expectation`, `tendsto_dagReachVar` |
| `Papers/arxiv-2405.01877/EulerianRamanujan.lean` | §2.2 Thm 2.12, Cors 2.13–2.14 | `uchimuraM_eq_tsum_eulerianPoly`, `tsum_new_expression_abem`, `tsum_ramanujan_entry4`, `tsum_entry4_with_uchimura`, `tsum_uchimura_three_way`, `uchimuraM_one_eq_tsum_eulerianPoly`, `tsum_uchimura_identity_new_expression` |
| `Papers/arxiv-2405.01877/HeapDistribution.lean` | §3.1 Uchimura heap distribution | `uchimuraProb`, `uchimuraPMF`, `uchimuraPGF`, `uchimuraPGF_eq`, `tsum_uchimuraProb_moment_eq_completeBellPoly`, `iteratedDeriv_log_uchimuraPGF_exp_zero`, `tsum_uchimuraProb_expectation`, `tsum_uchimuraProb_variance` |
| `Papers/arxiv-2405.01877/GenAcsRecurrence.lean` | §3.2 Thm 3.1, alternating case, master recurrence limits | `acsSeq`, `genAcsSeq`, `prodSubPow`, `tendsto_acsSeq_geom_sub`, `tendsto_acsSeq_geom_sub_of_lt_min`, `tendsto_acsSeq_alt_one_sub`, `tendsto_genAcsSeq_sub`, `tendsto_genAcsSeq_sub_qPochhammer` |
| `Papers/arxiv-2405.01877/GuptaKumarPolynomial.lean` | §2.2 Thm 2.10, Cor 2.11; §5 Lemmas 5.1–5.3 | `iteratedDeriv_qPochhammerInf_div_at_one`, `derivRatioPoly`, `exists_poly_iteratedDeriv_qPochhammerInf_div`, `divisorT_at_one_eq_sum_divisorFrakS`, `guptaKumarPoly`, `tsum_gupta_kumar_poly_generalization_explicit`, `tsum_gupta_kumar_poly_generalization_prod`, `exists_poly_gupta_kumar_generalization`, `exists_poly_andrews_crippa_simon_one_var` |
| `Papers/arxiv-2405.01877/PolynomialLimits.lean` | §3.2 Thm 3.2, Remark 2 | `acsPolyCoeff`, `guptaKumarSeries`, `tendsto_genAcsSeq_polynomial`, `tendsto_genAcsSeq_polynomial_aeval`, `tendsto_acsSeq_polynomial`, `tendsto_acsSeq_polynomial_aeval` |
| `Papers/arxiv-2405.01877/PeriodicLimits.lean` | §3.2 Thm 3.3, Cor 3.4 | `periodicFourierCoeff`, `periodic_eq_sum_fourier`, `tendsto_genAcsSeq_periodic`, `tendsto_acsSeq_periodic`, `sum_periodic_mul_ceil_eq`, `tendsto_genAcsSeq_periodic_ceil_prod`, `tendsto_genAcsSeq_periodic_ceil`, `tendsto_acsSeq_periodic_ceil` |

## Result-by-Result Correspondence

- **Theorem 2.1**: `tsum_general_f_identity`
- **Theorem 2.2**: `tsum_rajat_rahul_generalization`
- **Corollary 2.3**: `tsum_two_var_rajat_rahul` (and $a = 0$ limit `tsum_two_var_rajat_rahul_a_zero`)
- **Corollary 2.4**: `tsum_gupta_kumar_extension`, `tsum_gupta_kumar_extension_gamma`
- **Corollary 2.5**: `tsum_uchimura_two_var`, `tsum_uchimura_two_var_gamma`
- **Theorem 2.6**: `tsum_dilcher_generalization` (with $r = 1$ specialization `tsum_dilcher_specialization_one` and equivalence with Dilcher's original $U_t(q)$ sum `sum_uchimuraTail_eq_sum_uchimuraTail_one`, `tsum_dilcher_eq_sum_dilcherSeq`)
- **Theorem 2.7** and **Remark 1**: `dilcherA_one_one`, `dilcherA_recurrence`, `dilcherC_one_one`, `dilcherC_recurrence`, `dilcherA_self`, `dilcherC_self`, `dilcherSeq_one_one`, `dilcherSeq_recurrence`
- **Theorem 2.8**: `sum_dilcherA`, `sum_dilcherC`
- **Corollary 2.9** ($r = 1$ row-sum corollary): `sum_Icc_signedStirlingFirst_eq_zero`, `sum_Icc_dilcherSeq_eq_one`
- **Theorem 2.10**: `tsum_gupta_kumar_poly_generalization_explicit`, `tsum_gupta_kumar_poly_generalization_prod`, `exists_poly_gupta_kumar_generalization` (and $c = 1$ specialization `tsum_gupta_kumar_poly_explicit`, `tsum_gupta_kumar_poly_prod`)
- **Corollary 2.11** ($a \to 0$ Andrews–Crippa–Simon generalization): `tsum_andrews_crippa_simon_one_var_explicit`, `exists_poly_andrews_crippa_simon_one_var`, `tsum_andrews_crippa_simon_explicit`
- **Theorem 2.12**: `uchimuraM_eq_tsum_eulerianPoly`, `tsum_new_expression_abem`
- **Corollary 2.13**: `tsum_ramanujan_entry4`, `tsum_entry4_with_uchimura`, `tsum_entry4_with_uchimura_expanded`, `tsum_uchimura_three_way`
- **Corollary 2.14**: `uchimuraM_one_eq_tsum_eulerianPoly`, `tsum_uchimura_identity_new_expression`
- **Section 3.1** (Uchimura's heap distribution): `uchimuraPMF`, `uchimuraPGF_eq`, `tsum_uchimuraProb_moment_eq_completeBellPoly`, `iteratedDeriv_log_uchimuraPGF_exp_zero`, `tsum_uchimuraProb_expectation`, `tsum_uchimuraProb_variance`
- **Section 3.2** ($G_{n,p}$ random acyclic digraphs): `dagReachPMF_toReal_eq_dagReachProb`, `tendsto_sub_dagReachMean`, `tendsto_sub_dagReach_expectation`, `tendsto_dagReachVar`
- **Theorem 3.1** (Bringmann–Jennings-Shaffer geometric recurrence and alternating case): `tendsto_acsSeq_geom_sub`, `tendsto_acsSeq_geom_sub_of_lt_min`, `tendsto_acsSeq_alt_one_sub`
- **Theorem 3.2** and **Remark 2**: `tendsto_genAcsSeq_polynomial`, `tendsto_genAcsSeq_polynomial_aeval`, `tendsto_acsSeq_polynomial`, `tendsto_acsSeq_polynomial_aeval`
- **Theorem 3.3**: `tendsto_genAcsSeq_periodic`, `tendsto_acsSeq_periodic`
- **Corollary 3.4**: `sum_periodic_mul_ceil_eq`, `tendsto_genAcsSeq_periodic_ceil_prod`, `tendsto_genAcsSeq_periodic_ceil`, `tendsto_acsSeq_periodic_ceil`
- **Lemmas 5.1, 5.2, 5.3**: `iteratedDeriv_qPochhammerInf_div_at_one`, `iteratedDeriv_qPochhammerInf_div_eq_mul_eval_derivRatioPoly`, `exists_poly_iteratedDeriv_qPochhammerInf_div`, `divisorT_at_one_eq_sum_divisorFrakS`
