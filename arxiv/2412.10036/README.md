# Comparative Study on Higher Order Compact RBF-FD Formulas with Gaussian and Multiquadric Radial Functions (`arXiv:2412.10036v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

* **Authors**: Manoj Kumar Yadav, Chirala Satyanarayana, A. Sreedhar
* **Title**: *Comparative study on higher order compact RBF-FD formulas with Gaussian and Multiquadric radial functions*
* **Source**: `arXiv:2412.10036v1` (`main.tex`, CC BY 4.0)
* **Lean Namespace**: `Papers.arxiv_2412_10036`
* **Axioms**: Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)

## Formalization Notes

The notes below record mathematical and typographical discrepancies identified during the formal verification of Manoj Kumar Yadav, Chirala Satyanarayana, and A. Sreedhar, *"Comparative study on higher order compact RBF-FD formulas with Gaussian and Multiquadric radial functions"* (`arXiv:2412.10036v1`, `main.tex`). Each item below is accompanied by a verified counterexample and the amended formula in `namespace Papers.arxiv_2412_10036`.

---

### 1. Section 3: First-Derivative Formulas and Table 1

1. **Equation (8) (`\label{1D_Tenth_Order_Scheme}`, `main.tex` line 194) — Sign in antisymmetric sum**:
   * **Printed**: $\sum_{k=1}^3 \alpha_{-k}(u_{-k} + u_k)$ with a $+$ sign.
   * **Repaired**: $\sum_{k=1}^3 \alpha_{-k}(u_{-k} - u_k)$ with a $-$ sign, matching Table 1 ($\alpha_k = -\alpha_{-k}$) and Eq. (10). With $+$, the operator annihilates odd functions such as $u(x) = x$ at $x_0 = 0$.
   * **Formalization**: `paper_eq8_d1_ord10_sign_discrepancy` (`FirstDerivHighOrder.lean`).

2. **Table 1, Order 4 (`main.tex` line 285) — Sign of closed-form $\alpha_{-1}$**:
   * **Printed**: $\alpha_{-1} = -\alpha_1 = \dfrac{2\varepsilon^2 h e^{3\varepsilon^2 h^2}(-4\varepsilon^2 h^2 + e^{4\varepsilon^2 h^2} - 1)}{-8\varepsilon^2 h^2 e^{4\varepsilon^2 h^2} + e^{8\varepsilon^2 h^2} - 1}$ (`paperAlphaNeg1PrintedOrd4`, positive for $\varepsilon, h > 0$).
   * **Repaired**: For $t = \varepsilon^2 h^2 > 0$, $-4t + e^{4t} - 1 > 0$ and $-8t e^{4t} + e^{8t} - 1 > 0$, so the printed expression is positive near $t = 0$, whereas $\alpha_{-1} = -\frac{3}{4h} + O(\varepsilon^2 h) < 0$; the expression requires an overall minus sign (`alphaNeg1ClosedOrd4`).
   * **Formalization**: `d1Ord4_closed_form_solves_collocation` and `paper_table1_ord4_alpha_sign_counterexample` (`FirstDeriv.lean`).

3. **Table 1, Order 4, right column (`main.tex` line 295) — Compact-FD LTE coefficient**:
   * **Printed**: $\tau_0 \approx \dfrac{h^4}{30} u^{(5)}(x_0)$.
   * **Repaired**: $\tau_0 \approx -\dfrac{h^4}{120} u^{(5)}(x_0)$ (matching the $\varepsilon \to 0$ limit of the left column's $\frac{h^4}{120}(-60\varepsilon^4 u'(x_0) - 20\varepsilon^2 u^{(3)}(x_0) - u^{(5)}(x_0))$).
   * **Formalization**: `lteD1Ord4_isBigO` and `paper_table1_ord4_rhs_lte_discrepancy` (`FirstDeriv.lean`).

4. **Table 1, Order 6, right column (`main.tex` line 311) — Compact-FD LTE coefficient**:
   * **Printed**: $\tau_0 \approx -\dfrac{h^6}{420} u^{(7)}(x_0)$.
   * **Repaired**: $\tau_0 \approx +\dfrac{h^6}{1260} u^{(7)}(x_0)$ (matching the $\varepsilon \to 0$ limit of the left column's $+\frac{h^6}{1260} u^{(7)}(x_0)$).
   * **Formalization**: `lteD1Ord6_isBigO` and `paper_table1_ord6_rhs_lte_discrepancy` (`FirstDeriv.lean`).

5. **Table 1, Order 8 (`main.tex` line 317) — $\varepsilon^6 h^5$ coefficient of $\alpha_{-2}$, double sign in $\beta_{-1}$, and right-column LTE/symmetry**:
   * **Printed**: $\alpha_{-2}$ has $+\frac{3532}{18711}\varepsilon^6 h^5$; $\beta_{-1}$ writes $-\frac{4}{9} - \frac{-4}{9}\varepsilon^2 h^2$; the right column prints $-\alpha_{-2} = -\alpha_2 = -\frac{25}{216h}$ and $\tau_0 = -\frac{1}{630} h^8 u^{(9)}(x_0)$.
   * **Repaired**: Exact collocation gives $+\frac{46}{243}\varepsilon^6 h^5 = +\frac{3542}{18711}\varepsilon^6 h^5$ in $\alpha_{-2}$, $-\frac{4}{9} - \frac{4}{9}\varepsilon^2 h^2$ in $\beta_{-1}$, $\alpha_2 = -\alpha_{-2} = +\frac{25}{216h}$, and $\tau_0 = -\frac{1}{22680} h^8 u^{(9)}(x_0)$.
   * **Formalization**: `d1Ord8_alphaNeg2_t3_discrepancy`, `paper_table1_ord8_betaNeg1_double_neg_discrepancy`, and `paper_table1_ord8_rhs_lte_discrepancy` (`FirstDerivHighOrder.lean`).

6. **Table 1, Order 10 (`main.tex` lines 336–352) — $h^{20}$ matrix truncation in $O(\varepsilon^4 h^3)$ terms**:
   * **Printed**: $h\alpha_{-3}$ has $+\frac{7639616774597}{58982400000}\varepsilon^4 h^4$ (and similarly at $O(\varepsilon^4)$ in the remaining weights).
   * **Repaired**: Those $O(\varepsilon^4)$ coefficients arise from truncating each entry of the unscaled collocation system at $h^{20}$ prior to solving (`weightsD1Ord10Trunc`), whereas solving the exact Gaussian collocation system gives $-\frac{1257}{22000}\varepsilon^4 h^4$ in $h\alpha_{-3}$ (`weightsD1Ord10`).
   * **Formalization**: `weightsD1Ord10_isBigO`, `weightsD1Ord10Trunc_isBigO`, and `paper_table1_ord10_trunc_t2_divergence` (`FirstDerivHighOrder.lean`).

---

### 2. Section 4: Second-Derivative Formulas and Table 2

7. **Table 2, Order 4, right column (`main.tex` line 475) — Compact-FD LTE sign and factor**:
   * **Printed**: $\tau_0 \approx \dfrac{h^4}{90} u^{(6)}(x_i)$.
   * **Repaired**: $\tau_0 \approx -\dfrac{h^4}{200} u^{(6)}(x_0)$ (matching the $\varepsilon \to 0$ limit of the left column's $\frac{h^4}{200}(-140\varepsilon^4 u''(x_0) - 28\varepsilon^2 u^{(4)}(x_0) - u^{(6)}(x_0))$).
   * **Formalization**: `lteD2Ord4_isBigO` and `paper_table2_ord4_lte_discrepancy` (`SecondDeriv.lean`).

8. **Table 2, Order 6 (`main.tex` line 493) — LTE sign and denominator**:
   * **Printed**: Left column prints $\tau_0 = \dfrac{-23 h^6}{2520}\bigl(2520\varepsilon^6 u''(x_i) + 756\varepsilon^4 u^{(4)}(x_i) + 54\varepsilon^2 u^{(6)}(x_i) + u^{(8)}(x_i)\bigr)$ and right column prints $\tau_0 \approx \dfrac{-23 h^6}{5040} u^{(8)}(x_i)$.
   * **Repaired**: $\tau_0 = +\dfrac{23 h^6}{55440}\bigl(2520\varepsilon^6 u''(x_0) + 756\varepsilon^4 u^{(4)}(x_0) + 54\varepsilon^2 u^{(6)}(x_0) + u^{(8)}(x_0)\bigr) + O(h^8)$ (positive sign and denominator $55440$ on both sides).
   * **Formalization**: `lteD2Ord6_isBigO` and `paper_table2_ord6_lte_discrepancy` (`SecondDeriv.lean`).

9. **Table 2, Order 8 (`main.tex` lines 499, 515) — Sign of $\varepsilon^2$ term in $\alpha_{-2}$ and right-column LTE**:
   * **Printed**: $\alpha_{-2}$ prints $-\frac{337172}{463347}\varepsilon^2$; right column prints $\tau_0 = +\frac{79}{1260} h^8 u^{(9)}(x_0)$.
   * **Repaired**: Exact collocation requires $+\frac{337172}{463347}\varepsilon^2$ in $h^2\alpha_{-2}$ so that $\alpha_0 + 2\alpha_{-1} + 2\alpha_{-2} = 0$ (exactness on constants); the right-column compact-FD LTE is $\tau_0 = -\frac{79}{2971080} h^8 u^{(10)}(x_0)$.
   * **Formalization**: `paper_table2_ord8_alpha_sign_discrepancy` and `paper_table2_ord8_rhs_lte_discrepancy` (`SecondDerivHighOrder.lean`).

10. **Table 2, Order 10 (`main.tex` lines 520, 538) — Right-column symmetry sign and left-column LTE denominator**:
    * **Printed**: Right column writes $\alpha_{-2} = -\alpha_2 = \frac{519}{1798 h^2}$ (line 520); left column prints $\frac{h^{10}}{29904360}(\cdots + 619 u^{(12)}(x_0))$ (line 538).
    * **Repaired**: Even symmetry of the second-derivative stencil (Eq. 11) requires $\alpha_2 = +\alpha_{-2} = \frac{519}{1798 h^2}$; the exact LTE denominator is $299043360$ (matching the right column's $-\frac{619}{299043360} h^{10} u^{(12)}(x_0)$).
    * **Formalization**: `paper_table2_ord10_alphaNeg2_rhs_sign_discrepancy` and `paper_table2_ord10_lte_denom_discrepancy` (`SecondDerivHighOrder.lean`).

---

### 3. Section 5: 2D-Laplacian Formulas and Table 3

11. **Table 3, Order 2 (`main.tex` lines 688, 693) — $\varepsilon^6 h^4$ weight coefficients and LTE expression**:
    * **Printed**: $h^2\alpha_0$ has $+\frac{115}{24}\varepsilon^6 h^6$, $h^2\alpha_1$ has $-\frac{115}{96}\varepsilon^6 h^6$; $\tau_0 = \frac{h^2}{12}(u^{(4,0)} + u^{(0,4)}) + 9\varepsilon^2(u^{(2,0)} + u^{(0,2)})$; right column prints $\tau_0 \approx -\frac{h^2}{12}(u^{(4,0)} + u^{(0,4)})$.
    * **Repaired**: Exact collocation gives $+\frac{7}{24}\varepsilon^6 h^6$ in $h^2\alpha_0$ and $-\frac{7}{96}\varepsilon^6 h^6$ in $h^2\alpha_1$ (matching Bayona et al. Eq. 17); $\tau_0 = \frac{h^2}{12}(u^{(4,0)} + u^{(0,4)}) + \frac{3}{4}\varepsilon^2 h^2 (u^{(2,0)} + u^{(0,2)}) + O(h^4)$, and the right-column compact-FD LTE is $+\frac{h^2}{12}(u^{(4,0)} + u^{(0,4)})$.
    * **Formalization**: `paper_table3_lap2_weights_discrepancy` and `paper_table3_lap2_lte_discrepancy` (`Laplacian2D.lean`).

12. **Table 3, Order 4, right column (`main.tex` line 725) — Compact-FD LTE prefactor**:
    * **Printed**: $\tau_0 \approx \dfrac{h^4}{60}\bigl(3(u^{(6,0)} + u^{(0,6)}) - 5(u^{(2,4)} + u^{(4,2)})\bigr)$.
    * **Repaired**: $\tau_0 \approx \dfrac{h^4}{480}\bigl(-3(u^{(6,0)} + u^{(0,6)}) + 5(u^{(2,4)} + u^{(4,2)})\bigr)$ (matching the $\varepsilon \to 0$ limit of the left column, differing by $-1/8$).
    * **Formalization**: `lteLap4_isBigO` and `paper_table3_lap4_rhs_lte_scale_discrepancy` (`Laplacian2D.lean`).

13. **Table 3, Order 6 (`main.tex` lines 734, 762–765) — Sign of $\varepsilon^4 h^2$ in $\alpha_1$, $\varepsilon^4 u^{(2,2)}$ LTE coefficient, and right-column LTE**:
    * **Printed**: $h^2\alpha_1$ prints $-\frac{3697010966}{13288493225}\varepsilon^4 h^4$; $\tau_0$ prints $-13644\varepsilon^4 u^{(2,2)}$ in the numerator over $3052560$; right column prints $\frac{h^6}{1260}(-23(u^{(8,0)} + u^{(0,8)}) + 42(u^{(2,6)} + u^{(6,2)}))$.
    * **Repaired**: Constant exactness $\alpha_0 + 8\alpha_1 + 4\alpha_2 = 0$ requires $+\frac{3697010966}{13288493225}\varepsilon^4 h^4$ in $h^2\alpha_1$; the exact $u^{(2,2)}$ numerator is $-1364496\varepsilon^4$ ($-1364496/3052560 = -4061/9085$); the right-column compact-FD LTE is $\frac{h^6}{38640}(+23(u^{(8,0)} + u^{(0,8)}) - 42(u^{(2,6)} + u^{(6,2)}))$.
    * **Formalization**: `paper_table3_lap6_alpha1_sign_discrepancy`, `paper_table3_lap6_u22_discrepancy`, and `paper_table3_lap6_rhs_lte_discrepancy` (`Laplacian2DHighOrder.lean`).

---

### 4. Section 6: Optimal Shape Parameter Polynomials

14. **Section 6, Order-6 first-derivative LTE polynomial (`main.tex` lines 790–791) — Prefactor `1/1260` vs `1/120`**:
    * **Printed**: $a_0 = \frac{1}{120} u^{(7)}(x_0)$, $a_1 = \frac{42}{120} u^{(5)}(x_0)$, $a_2 = \frac{420}{120} u^{(3)}(x_0)$, $a_3 = \frac{840}{120} u'(x_0)$, followed on line 791 by unscaled coefficients for $u_1$ at $x_0 = 0.4$.
    * **Repaired**: From Table 1 / `lteD1Ord6_isBigO`, $\tau_0 = \frac{h^6}{1260}\bigl(840\varepsilon^6 u'(x_0) + 420\varepsilon^4 u^{(3)}(x_0) + 42\varepsilon^2 u^{(5)}(x_0) + u^{(7)}(x_0)\bigr) + O(h^8)$ (denominator `1260`, not `120`; the unscaled polynomial has the same roots).
    * **Formalization**: `lteD1Ord6_testFunU1_isBigO` and `paper_sec6_d1_ord6_poly_scale_discrepancy` (`OptimalShapeParam.lean`).

15. **Section 6, Order-6 second-derivative LTE polynomial on $u_1$ (`main.tex` line 797) — Leading coefficient $a_3$**:
    * **Printed**: $a_3 = 5120 k_1 - \frac{8192 k_2}{5} = 2560 u_1''(2/5)$ (while $a_0, a_1, a_2$ match $(1, 54, 756)$ on $(u_1^{(8)}, u_1^{(6)}, u_1^{(4)})$).
    * **Repaired**: From Table 2 / `lteD2Ord6_isBigO`, $\tau_0 = \frac{23 h^6}{55440}\bigl(2520\varepsilon^6 u_1'' + 756\varepsilon^4 u_1^{(4)} + 54\varepsilon^2 u_1^{(6)} + u_1^{(8)}\bigr) + O(h^8)$, giving $a_3 = 5040 k_1 - \frac{8064 k_2}{5} = 2520 u_1''(2/5)$ (which yields the paper's stated roots $z_1 \approx 1.8777, z_2 \approx 0.3487, z_3 \approx -0.7395$).
    * **Formalization**: `lteD2Ord6_testFunU1_isBigO` and `paper_sec6_d2_ord6_coeff_discrepancy` (`OptimalShapeParam.lean`).

16. **Section 6, Order-4 2D-Laplacian LTE polynomial on $u_5$ (`main.tex` lines 827–829) — Swap of $a_0$ and $a_2$**:
    * **Printed**: $a_0 = \frac{1756875000}{30664297}$, $a_1 = -\frac{33033466796875}{3004150512793}$, $a_2 = \frac{282820141259765625}{294313621587817417}$.
    * **Repaired**: $a_0$ and $a_2$ are swapped in lines 827–829: the constant term is $a_0 = \frac{282820141259765625}{294313621587817417}$ and the quadratic coefficient is $a_2 = \frac{1756875000}{30664297}$ (which is the value used on line 833 to compute $z = -a_1/(2a_2) = \frac{422828375}{4406253744} \approx 0.09596096811$).
    * **Formalization**: `lteLap4_testFunU5_isBigO` and `paper_sec6_lap4_u5_coeff_swap_discrepancy` (`OptimalShapeParam.lean`).

## Source & Attribution

Adapted (AI-generated Lean 4 formalization) from:
Manoj Kumar Yadav, Chirala Satyanarayana, A. Sreedhar, *"Comparative study on higher order compact RBF-FD formulas with Gaussian and Multiquadric radial functions"*, `arXiv:2412.10036v1` (v1), <https://arxiv.org/abs/2412.10036>.
Original paper copyright © 2024 the authors, licensed under CC BY 4.0 (<https://creativecommons.org/licenses/by/4.0/>), provided without warranties (see <https://creativecommons.org/licenses/by/4.0/legalcode>).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.

## Scope

This formalization covers all analytical mathematical derivations in Sections 2–6 of `arXiv:2412.10036v1` under standard Lean axioms:

* **Gaussian RBF-HFD saddle-point collocation systems (Sections 2–5)**: exact symmetry reductions from full augmented collocation systems to reduced dimensionless systems in $t = \varepsilon^2 h^2$ for 1D first derivatives, 1D second derivatives, and 2D Laplacians.
* **Analytical weight expansions and flat-limit convergence ($\varepsilon \to 0$)**:
  * 1D First Derivative (Section 3, Table 1): Orders 4, 6, 8, and 10 (both exact collocation weights and the paper's $h^{20}$-truncated system), converging in the flat limit to Lele's classical compact finite-difference stencils.
  * 1D Second Derivative (Section 4, Table 2): Orders 4, 6, 8, and 10 (both exact collocation weights and the paper's $h^{18}$/$h^{24}$-truncated systems), converging in the flat limit to Lele's classical compact finite-difference stencils.
  * 2D Laplacian (Section 5, Table 3): Order 2 RBF-FD, Order 4 RBF-HFD, and Order 6 RBF-HFD (both the paper's 4-weight orbit-tied stencil and the un-tied 5-weight stencil), converging in the flat limit to Collatz's classical compact finite-difference stencils.
* **Local truncation errors (LTEs)**: exact multivariate $C^N$ Taylor error expansions in $h$ and $\varepsilon$ for every scheme above, including verification of exact coefficients and lean counterexamples/repairs for typographical discrepancies in Tables 1–3 and Section 6 (cataloged in `## Formalization Notes`).
* **Optimal shape parameter selection (Section 6)**: formalization of the Bayona–Satyanarayana root/global-minimum criterion (`IsOptimalShapeParam`), exact derivative and LTE polynomial specializations for $u_1(x) = \sin(x^2)$ at $x_0 = 0.4$ (1D first and second derivative Order 6), $u_4(x, y)$ at $(0.25, 0.25)$ (2D Laplacian Order 4), and $u_5(x, y)$ at $(0, 0)$ (2D Laplacian Order 4), root bracketing via the Intermediate Value Theorem, and global vertex minimization.

Empirical benchmark error plots and pointwise derivative / 2D-Laplacian accuracy tables on test functions $u_1$–$u_9$ comparing Gaussian RBF-HFD against Multiquadric RBF-HFD in Sections 3–6 are numerical experiments and are not formalized as theorems.

## Module-to-Section Mapping

| Lean Module | Paper Section | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv_2412_10036/GaussianKernel.lean` | Sections 2–5 | `gaussian1D`, `gaussian2D`, `partialDeriv2D`, `laplacian2D`, `laplacian2D_gaussian2D`, `biharmonic2D_gaussian2D`, `taylor_shift_1D_isBigO` |
| `Papers/arxiv_2412_10036/ExpSeries.lean` | Sections 2–5 | `ExpTerm`, `ExpPoly`, `IntPoly`, `evalMatrix`, `evalVec`, `collocationSol`, `eventually_collocationSol_spec`, `isBigO_collocationSol_sub_nhds`, `continuousAt_collocationSol_zero` |
| `Papers/arxiv_2412_10036/FirstDeriv.lean` | Section 3.1, Table 1 (Orders 4, 6) | `testFunU1`, `testFunU2`, `fullD1System_iff_reduced`, `weightsD1Ord4`, `d1Ord4_closed_form_solves_collocation`, `lteD1Ord4_isBigO`, `weightsD1Ord6`, `weightsD1Ord6_flat_limit`, `lteD1Ord6_isBigO` |
| `Papers/arxiv_2412_10036/FirstDerivHighOrder.lean` | Sections 3.2–3.3, Table 1 (Orders 8, 10) | `weightsD1Ord8`, `weightsD1Ord8_flat_limit`, `lteD1Ord8_isBigO`, `weightsD1Ord10`, `weightsD1Ord10Trunc`, `weightsD1Ord10_flat_limit`, `lteD1Ord10_isBigO` |
| `Papers/arxiv_2412_10036/SecondDeriv.lean` | Section 4.1, Table 2 (Orders 4, 6) | `fullD2System_iff_reduced`, `weightsD2Ord4`, `lteD2Ord4_isBigO`, `weightsD2Ord6`, `weightsD2Ord6_flat_limit`, `lteD2Ord6_isBigO` |
| `Papers/arxiv_2412_10036/SecondDerivHighOrder.lean` | Sections 4.2–4.3, Table 2 (Orders 8, 10) | `weightsD2Ord8`, `weightsD2Ord8Trunc`, `weightsD2Ord8_flat_limit`, `lteD2Ord8_isBigO`, `weightsD2Ord10`, `weightsD2Ord10Trunc`, `weightsD2Ord10_flat_limit`, `lteD2Ord10_isBigO` |
| `Papers/arxiv_2412_10036/Taylor2D.lean` | Section 5 | `partialDeriv2D_10_01_comm`, `taylor_shift_2D_isBigO`, `taylor_shift_laplacian2D_isBigO`, `lap2DLTE_sub_polyTau_isBigO`, `gaussian2D_eq_exp_norm`, `laplacian2D_eq_innerProductSpace_laplacian` |
| `Papers/arxiv_2412_10036/Laplacian2D.lean` | Section 5.1, Table 3 (Orders 2, 4) | `fullLap2DSystem_iff_reduced`, `weightsLap2`, `weightsLap2_flat_limit`, `lteLap2_isBigO`, `weightsLap4`, `weightsLap4_flat_limit`, `lteLap4_isBigO` |
| `Papers/arxiv_2412_10036/Laplacian2DHighOrder.lean` | Section 5.2, Table 3 (Order 6) | `testFunU4`–`testFunU9`, `weightsLap6`, `weightsLap6_flat_limit`, `lteLap6_isBigO`, `weightsLap6Full5`, `weightsLap6Full5_flat_limit`, `lteLap6Full5_isBigO` |
| `Papers/arxiv_2412_10036/OptimalShapeParam.lean` | Section 6 | `IsOptimalShapeParam`, `lteD1Ord6_testFunU1_isBigO`, `polySec6D1Ord6U1_roots_and_opt`, `lteD2Ord6_testFunU1_isBigO`, `polySec6D2Ord6U1_roots_and_opt`, `lteLap4_testFunU4_isBigO`, `polySec6Lap4U4_roots_and_opt`, `lteLap4_testFunU5_isBigO`, `polySec6Lap4U5_global_min_opt` |
