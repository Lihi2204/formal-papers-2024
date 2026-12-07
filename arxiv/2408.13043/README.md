# Formalization of `arXiv:2408.13043`: *Commutator-free Cayley methods*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of the mathematical results
in:

> Boris Wembe, Christian Offen, Sofya Maslovskaya, Sina Ober-Blöbaum, and Pranav Singh,
> *"Commutator-free Cayley methods"*, `arXiv:2408.13043`,
> *Journal of Computational and Applied Mathematics*, Volume 477, 117184 (2026).

All declarations live in `namespace Papers.arxiv_2408_13043`, are re-exported by the umbrella
module `Papers.arxiv_2408_13043` (`Papers/arxiv_2408_13043.lean`), and depend solely on standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Commutator-free Cayley methods*
- **Author(s)**: Boris Wembe, Christian Offen, Sofya Maslovskaya, Sina Ober-Blöbaum, Pranav Singh
- **Copyright**: Copyright © 2026 Boris Wembe, Christian Offen, Sofya Maslovskaya, Sina Ober-Blöbaum, Pranav Singh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.13043 (`arXiv:2408.13043v3`); DOI: https://doi.org/10.1016/j.cam.2025.117184; Journal of Computational and Applied Mathematics, Volume 477, 117184 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Coverage

Every mathematical definition, lemma, proposition, corollary, remark, and analytical example in
`main_arxiv.tex` (Sections 1–4 and Appendices A–C) is formalized on
canonical `Mathlib` carriers (`Matrix n n ℂ` with operator norm `Matrix.Norms.Operator`,
`Matrix.unitaryGroup`, `spectrum ℂ`, `Polynomial.shiftedLegendre`, `HasDerivAt`, `intervalIntegral`,
and `Asymptotics.IsBigO`). Numerical simulation plots (`expsolve` / `RK45` figures in Section 4 and
Appendix B) and prose conclusion/acknowledgement remarks carry no theorem statements to prove; all
underlying mathematical properties of the Section 4 quantum systems (analytical Floquet solution,
stroboscopic power law, Breit–Wigner transition probability, and unconditional unitarity / discrete
$L^2$-norm conservation for CMT and CFCT) are proved in full.

Seven minor, locally repairable typographical discrepancies in the compiled source are documented
with formal counterexample witnesses and repairs in `README.md#formalization-notes`.

## Module Map

| Module | Source Coverage | Key Formalized Results |
|---|---|---|
| `Defs.lean` | Sections 1–4, Appendices A–C | Quadratic Lie group $G(J)$ & Lie algebra $\mathfrak{g}(J)$, $c$-Cayley & $1/2$-Cayley transforms, recursive Cayley–Magnus terms $\Omega_m$, shifted Legendre polynomials & coefficients $A_k$, 2-point Gauss–Legendre & 3-point quadrature rules, 2-/3-factor Cayley–BCH polynomials & remainders, CFCT coefficients $\alpha_{i,j}$ & propagator, driven two-level quantum system |
| `CayleyTransform.lean` | Section 1, Section 2.1 | Structure preservation of $c$-Cayley transform and products, bijection $\tilde{\mathfrak{g}} \simeq \widetilde{G}$, unitary/symplectic/Lorentz specializations, tangency equivalence, Remark 1 ($\tilde{\mathfrak{u}}_n(\mathbb{C}) = \mathfrak{u}_n(\mathbb{C})$), Lemma 2.1 (`lemma_one`, `lemma_one_init_zero`, `lemma_one_cayley_ode`, `lemma_one_hasDerivAt_cayley`, `lemma_one_representation`) |
| `CayleyMagnus.lean` | Section 2.2 | Continuity and Lie-algebra closure of $\Omega_m(t)$, recursive norm bounds, $\Omega_m(t) = O(t^m)$, exact Picard integral defect, Lemma 2.2 (`lemma_two_cayleyMagnusTrunc_isBigO`, `lemma_two_cayleyMagnusTrunc_isBigO_local`), Remark 2 (`remark_two_cayley_approx_isBigO`) |
| `LegendreExpansion.lean` | Section 2.3, Appendix B | Explicit $P_0, \dots, P_4$, symmetry, orthogonality, double/triple/product integrals, Proposition 2.1 (`prop_one_cayleyMagnusLegendre1/2/3`, `prop_one_cayleyMagnus_approx_isBigO`), Remark 3, 2-point Gauss–Legendre exactness & error bounds, Proposition 2.2 (`prop_two_cmtGenerator_approx_isBigO_local`, `prop_two_cmtGenerator_approx_isBigO`), Remark 4 & Appendix B 3-point rule (`altQuadratureRule_symm`, `altQuadratureRule_exact_of_natDegree_le_three`, `altQuadratureRule_error_isBigO`) |
| `CommutatorFreeScheme.lean` | Sections 3.1–3.2, Appendices A & C | Proposition 3.1 (`cayleyTransform_cayleyBCH3`, `appendix_c_cayleyBCH3Poly_identity`, `norm_cayleyBCH3Remainder_le`, `prop_cayley_bch_remainder_isBigO`), Corollary 3.1 (`corollary_bch2_composition`, `corollary_bch2_remainder_isBigO`), Corollary 3.2 (`corollary_sbch_composition`, `corollary_sbch_remainder_isBigO`), `eq:BCH-develop` (`cayleyBCH3Poly_linearComb_eq_bchDevelop`), Appendix A cubic root & order conditions (`cfctAlpha11_mul_one_sub_sq`, `cfctAlpha_*`, `cfctCubicCoeff_*`), Proposition 3.2 (`prop_cfct_fourth_order_isBigO`), Remark 8 (`remark_no_real_two_stage_fourth_order`) |
| `Examples.lean` | Sections 4.1–4.2 | Spin-$1/2$ Hamiltonian, analytical Floquet solution (`drivenTwoLevelSol_mem_unitaryGroup`, `det_drivenTwoLevelSol`, `hasDerivAt_drivenTwoLevelSol`, `drivenTwoLevelSol_floquet_pow`, `drivenTwoLevelTransitionProb_eq`), discretized Schrödinger equation, unconditional unitarity and discrete $L^2$ inner-product conservation (`cmtTrajectory_mem_unitaryGroup`, `cfctTrajectory_mem_unitaryGroup`, `cmtTrajectory_preserves_l2Inner`, `cfctTrajectory_preserves_l2Inner`) |
| `CFCTConvergence.lean` | Sections 2–4, Appendices A–C | End-to-end ODE-to-CMT & ODE-to-CFCT fourth-order convergence (`prop_two_cmt_step_fourth_order_of_ode`, `prop_cfct_fourth_order_of_ode`), concrete non-vacuity instantiation on the driven two-level system (`prop_cfct_fourth_order_drivenTwoLevel`), Remark 6 general $(c_1, c_2)$-Cayley BCH fourth-order expansion (`remark_six_cCayley_bch_isBigO`, `remark_six_cCayley_composition`), and errata witnesses (`cayleyMagnus_printed_sign_counterexample`, `remark_six_printed_scaling_counterexample`, `appendix_a_eq6_printed_misprint_nonzero`) |

## Formalization Notes

The following minor typographical discrepancies were identified in the compiled LaTeX source
(`main_arxiv.tex`, corresponding to `arXiv:2408.13043`, published as
*Journal of Computational and Applied Mathematics* **477** (2026), 117184). Each discrepancy is
local and repairable without affecting the validity of the main fourth-order CFCT scheme or any
downstream theorems; in each case, both the repaired statement and a formal counterexample to the
literal printed display are proved under standard Lean axioms in `Papers/arxiv_2408_13043/`.

1. **Sign typo in the recursive formula for $\Omega_m(t)$ ($m \ge 3$)**
   (`main_arxiv.tex:348, 360`):
   - **Printed display**: Line 360 prints
     $\Omega_m(t) = +\frac{1}{2}\int_0^t [\Omega_{m-1}(\xi), A(\xi)]\,d\xi - \frac{1}{4}\sum_{k=1}^{m-2}\int_0^t \Omega_{m-k-1}(\xi) A(\xi) \Omega_k(\xi)\,d\xi$
     (and line 348 places a minus sign outside brackets enclosing $\frac{1}{2}\int \cdots - \frac{1}{4}\sum\int \cdots$).
   - **Repair**: The leading sign on the commutator integral must be $-\frac{1}{2}$ (matching
     Eq. (3) and lines 344–345), so that substituting $\Omega_2 = -\frac{1}{2}\int[\Omega_1, A]$
     produces $+\frac{1}{4}\int\int\int [[A(\xi_3), A(\xi_2)], A(\xi_1)]$ in $\Omega_3(t)$ as
     printed at `main_arxiv.tex:372`.
   - **Formal witness**: `Papers.arxiv_2408_13043.cayleyMagnus_printed_sign_counterexample`
     (`CFCTConvergence.lean`) exhibits an explicit affine path $A(t) \in \mathfrak{u}_2(\mathbb{C})$
     on which the $+\frac{1}{2}$ sign disagrees with `cayleyMagnusTerm A 3 1`.

2. **Missing $(2x - 1)$ factor in the shifted Legendre recurrence**
   (`main_arxiv.tex:402`, Eq. (11)):
   - **Printed display**:
     $P_{n+1}(x) = \frac{2n+1}{n+1} P_n(x) - \frac{n}{n+1} P_{n-1}(x)$.
   - **Repair**: The standard three-term recurrence for shifted Legendre polynomials on $[0, 1]$ is
     $(n + 1) P_{n+1}(x) = (2n + 1)(2x - 1) P_n(x) - n P_{n-1}(x)$, which yields the explicit
     polynomials $P_2, P_3, P_4$ printed at `main_arxiv.tex:409`.
   - **Formal witness**:
     `Papers.arxiv_2408_13043.shiftedLegendre_printed_recurrence_counterexample`
     (`LegendreExpansion.lean`) shows that the literal printed expression at $n = 1, x = 0$
     evaluates to $-2 \ne 1 = P_2(0)$, while verifying the repaired recurrence for $n = 1, 2, 3$.

3. **Extra $-\frac{1}{120} A_2^3$ term in the display of $\Omega_3^{[2]}(\delta t)$ in
   Proposition 2.1** (`main_arxiv.tex:461`):
   - **Printed display**:
     $\Omega_3^{[2]}(\delta t) = -\frac{1}{12} A_1^3 - \frac{1}{120} A_2^3 + \frac{1}{60} A_1 A_2^2 - \frac{1}{30} A_2 A_1 A_2 + \frac{1}{60} A_2^2 A_1$.
   - **Repair**: Exact evaluation of the defining integral sum for $\Omega_3^{[2]}(\delta t)$ at
     `main_arxiv.tex:444–446` yields zero coefficient on $A_2^3$, because
     $\int_0^1 (\int_0^{x_1} P_1(x_2)\,dx_2)^2 P_1(x_1)\,dx_1 = \int_0^1 (x_1^2 - x_1)^2 (2x_1 - 1)\,dx_1 = 0$
     by anti-symmetry around $x_1 = 1/2$ (`product_integral_shiftedLegendrePoly_111`). Thus
     $\Omega_3^{[2]}(\delta t) = -\frac{1}{12} A_1^3 + \frac{1}{60} A_1 A_2^2 - \frac{1}{30} A_2 A_1 A_2 + \frac{1}{60} A_2^2 A_1$.
     Because $A_2 = O(\delta t^2)$, the extra term $-\frac{1}{120} A_2^3$ is $O(\delta t^6)$, so
     Eq. (13) (`prop_one_cayleyMagnus_approx_isBigO`) holds for both expressions.
   - **Formal witness**:
     `Papers.arxiv_2408_13043.prop_one_paperDisplay_ne_cayleyMagnusLegendre3_counterexample`
     (`LegendreExpansion.lean`) exhibits $A(t) = (2t - 1)\,\mathrm{diag}(i, -i) \in
     \mathfrak{u}_2(\mathbb{C})$ with $A_1 = 0, A_2 = \mathrm{diag}(i, -i)$ where the exact
     integral sum vanishes while the printed display equals $-\frac{1}{120} A_2^3 \ne 0$.

4. **Asymptotic error order of the 2-point Gauss–Legendre approximation to $A_2$**
   (`main_arxiv.tex:489`, Eq. (14)):
   - **Printed display**: $A_2 = \frac{\delta t \sqrt{3}}{2}(A^2 - A^1) + O(\delta t^5)$.
   - **Repair**: For general smooth $A$, the exact integral $A_2 = 3 \delta t \int_0^1 A(t_n + x \delta t) P_1(x)\,dx$
     differs from $\frac{\delta t \sqrt{3}}{2}(A^2 - A^1)$ at order $O(\delta t^4)$ (since
     $P_1(x) x^3$ has degree $4$, whereas 2-point Gauss–Legendre quadrature is exact only up to
     degree $3$). This does not affect Proposition 2.2 (`prop_two_cmtGenerator_approx_isBigO_local`),
     because $A_2$ enters the CMT generator only through $[A_1, A_2]$ with $A_1 = O(\delta t)$,
     making the induced generator error $O(\delta t^5)$.
   - **Formal witness**: `Papers.arxiv_2408_13043.gaussLegendreA2_approx_not_isBigO_five`
     (`LegendreExpansion.lean`) proves that for $A(t) = t^3\,\mathrm{diag}(i, -i) \in
     \mathfrak{u}_2(\mathbb{C})$, the quadrature error equals
     $\frac{\delta t^4}{30}\,\mathrm{diag}(i, -i)$, which is not $O(\delta t^5)$.

5. **Parameter inversion in the general $(c_1, c_2)$-Cayley BCH display in Remark 6**
   (`main_arxiv.tex:626–628`):
   - **Printed display**: Leading linear terms $\frac{2 x_1}{|c_1|^2} A + \frac{2 x_2}{|c_2|^2} B$
     with $c_k = x_k + i y_k$.
   - **Repair**: Under the paper's definition $\mathrm{Cay}(\Omega, c) = (I - c\Omega)^{-1}(I + c^*\Omega)$
     (`main_arxiv.tex:238`), expanding in powers of $A, B$ gives leading coefficient
     $c_k + c_k^* = 2 x_k$ rather than $2 x_k / |c_k|^2$ (which corresponds to replacing $c_k$ by
     $c_k^{-1}$). The repaired degree-$\le 3$ expansion is formalized as `cCayleyBCH2Poly`, proved
     to approximate $\mathrm{Cay}^{-1}(\mathrm{Cay}_{c_1}(s A)\,\mathrm{Cay}_{c_2}(s B))$ to order
     $O(s^4)$ for arbitrary $c_1, c_2 \in \mathbb{C}$ (`remark_six_cCayley_bch_isBigO`), and
     specializes cleanly to `cayleyBCH2Poly` at $c_1 = c_2 = 1/2$ (`remark_six_cCayley_composition`).
   - **Formal witness**:
     `Papers.arxiv_2408_13043.remark_six_printed_scaling_counterexample`
     (`CFCTConvergence.lean`) exhibits $A = \mathrm{diag}(i, -i), B = 0 \in \mathfrak{u}_2(\mathbb{C})$
     at $c_1 = c_2 = 1/2$, where the exact composition generator is $s A$ while the literal printed
     Remark 6 display (`printedRemarkSixPoly`) equals $4 s A$, leaving a linear error $-3 s A \ne O(s^4)$.

6. **Extra factor of $\frac{1}{2}$ in the specialized driven two-level Hamiltonian**
   (`main_arxiv.tex:780`, Section 4.1):
   - **Printed display**: Substituting $\vec{B}(t) = (2V \cos(2\omega t), 2V \sin(2\omega t), 2\Delta)$
     into $H(t) = \frac{1}{2}\begin{pmatrix} B_z & B_x - i B_y \\ B_x + i B_y & -B_z \end{pmatrix}$
     (`main_arxiv.tex:771–774`), line 780 retains an extra leading factor of $\frac{1}{2}$:
     $H(t) = \frac{1}{2}\begin{pmatrix} \Delta & V e^{-2i\omega t} \\ V e^{2i\omega t} & -\Delta \end{pmatrix}$.
   - **Repair**: The factor of $2$ in $\vec{B}(t)$ cancels the $\frac{1}{2}$ in the spin-$1/2$
     Hamiltonian, giving
     $H(t) = \begin{pmatrix} \Delta & V e^{-2i\omega t} \\ V e^{2i\omega t} & -\Delta \end{pmatrix}$
     (`drivenTwoLevelHamiltonian`), which matches both the substitution
     (`spinHalfMagneticHamiltonian_periodic_eq_drivenTwoLevelHamiltonian`) and the analytical
     Floquet solution $Y(t)$ (`main_arxiv.tex:796–803`, `hasDerivAt_drivenTwoLevelSol`).
   - **Formal witness**:
     `Papers.arxiv_2408_13043.drivenTwoLevelPaperHamiltonian_ode_mismatch_at_zero`
     (`Examples.lean`) proves that at the benchmark parameters $\Delta = V = 1/2, \omega = 1$
     (`main_arxiv.tex:821`), the analytical Floquet solution $Y(t)$ does not satisfy
     $\dot{Y}(0) = -i H_{\mathrm{printed}}(0) Y(0)$.

7. **Two typographical omissions in Appendices A and B**
   (`main_arxiv.tex:985, 1001`):
   - **Appendix A, Eq. (6)** (`main_arxiv.tex:985`): The sixth term prints $\alpha_{11} \alpha_{31}^2$
     in place of $\alpha_{12} \alpha_{31}^2$. The formal witness
     `Papers.arxiv_2408_13043.appendix_a_eq6_printed_misprint_nonzero` (`CFCTConvergence.lean`)
     proves that substituting the CFCT coefficients of Eq. (23) into the literal printed equation
     yields $\alpha_{11}^4 \ne 0$, whereas the true cubic coefficient $C_{0,1,0}(\alpha)$ of
     $A_1 A_2 A_1$ (`cfctCubicCoeff_0_1_0_eq_appendix_a_eq6_repaired`) vanishes
     (`cfctCubicCoeff_0_1_0`).
   - **Appendix B, Eq. (B.1)** (`main_arxiv.tex:1001`): The displayed 3-point quadrature rule
     $W(f) = \frac{1}{3}(2 f(a + \delta t/4) - f(a + \delta t/2) + 2 f(a + 3\delta t/4))$ omits the
     interval-length factor $\delta t$. Restoring $\delta t$ yields `altQuadratureRule`, which is
     symmetric, exact on polynomials of degree $\le 3$, and has $O(\delta t^5)$ quadrature error
     (`altQuadratureRule_symm`, `altQuadratureRule_exact_of_natDegree_le_three`,
     `altQuadratureRule_error_isBigO`). The formal witness
     `Papers.arxiv_2408_13043.altQuadratureRule_unscaled_counterexample`
     (`LegendreExpansion.lean`) shows the unscaled display fails on $f \equiv 1$ over $[0, 2]$.
