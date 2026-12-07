# $C^\infty$ Well-Posedness of Higher Order Hyperbolic Pseudo-Differential Equations with Multiplicities (`arXiv:2405.04927v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following discrepancies between the compiled LaTeX source (`higher-order-pseudos-final.tex`, `arXiv:2405.04927v1`, lines 1–1658) and the mathematically exact statements were identified during formalization, verified by compiling counterexamples on canonical symbol carriers, and repaired in `Papers/arxiv_2405_04927/`:

1. **Proposition 2.1 (`higher-order-pseudos-final.tex`, lines 425 and 578) — Unitarity of `T`**:
   - **Printed statement**: The proposition and its proof call the lower-triangular transformation matrix $T(t, \xi)$ "unitary" ($T^\ast T = I$).
   - **Note**: $T$ is lower-unitriangular ($\det T = 1$) rather than unitary whenever any off-diagonal entry $\omega_{j, k}$ is nonzero. In fact, for the constant-root $m = 2$ companion matrix $A(t, 0)$ with $\lambda_0 = \lambda_1 = \langle\xi\rangle$ (so $\lambda_0 = \lambda_1 = 1$ at $\xi = 0$), no unitary matrix $U$ satisfies $U^{-1} A(t, 0) U = P(t, 0)$.
   - **Lean verification and repair**: `Papers.arxiv_2405_04927.prop_schur_decomposition` states $\det T = 1$ and $T^{-1} A T = P$ via lower-unitriangularity; non-unitarity and non-existence of any unitary conjugate are proved in `Papers.arxiv_2405_04927.schurMatrixSym_not_unitary_two` (`SchurDecomposition.lean`) and `Papers.arxiv_2405_04927.erratum_prop_schur_not_unitary` (`ErrataCounterexamples.lean`).

2. **Corollary 3.3 (`higher-order-pseudos-final.tex`, lines 328, 855, and 869) — Factor $\langle \xi \rangle$ vs $\langle \xi \rangle^{-1}$**:
   - **Printed statement**: Line 855 writes $e_{m, m-1} = \sum_{h=1}^{m-1} D_t \lambda_h \langle \xi \rangle = D_t \lambda_{m-1} \langle \xi \rangle$, and lines 328 and 869 state the last Levi condition as $d_{m, m-1} - D_t \lambda_{m-1} \langle \xi \rangle \in C([0, T], S^{-1}(\mathbb{R}^{2n}))$.
   - **Note**: By line 570, $\omega_{m, m-1} = (\lambda_1 + \dots + \lambda_{m-1}) \langle \xi \rangle^{-1}$, so differentiating gives $e_{m, m-1} = (D_t \lambda_{m-1}) \langle \xi \rangle^{-1}$ when $\lambda_1, \dots, \lambda_{m-2}$ are constant in $t$. Taking $n = 1, m = 2, T = 1$, $\lambda_0(t, \xi) = t \langle \xi \rangle^{-1}$, $\lambda_1 = 0$, $A_2 = -i \langle \xi \rangle$, and $A_1 = t \langle \xi \rangle^{-1}$ makes $d_{2, 1} - (D_t \lambda_0) \langle \xi \rangle = 0 \in S^{-1}$, whereas $d_{2, 1} - e_{2, 1} = -i(1 - \langle \xi \rangle^{-2}) \notin S^{-1}$.
   - **Lean verification and repair**: Amended in `eMatrixSym_subdiag_last`, `meetsHyperbolicLevi_of_cor_roots`, and `cor_roots` (`MainTheorem.lean`); counterexample proved in `Papers.arxiv_2405_04927.erratum_cor_roots_bracket` (`ErrataCounterexamples.lean`).

3. **Section 3.2 Remark 3.4 (`higher-order-pseudos-final.tex`, lines 995–996) — Constancy of $\lambda_1$**:
   - **Printed statement**: Claims that for $m = 3$, the Levi conditions $e_{2, 1} = D_t \lambda_1 \langle \xi \rangle^{-1} \in C([0, T], S^{-1}(\mathbb{R}^{2n}))$ force $\lambda_1$ to be constant in $t$.
   - **Note**: Because $D_t \lambda_1 \langle \xi \rangle^{-1} \in S^{-1}$ only requires $D_t \lambda_1 \in S^0$, adding any smooth $t$-dependent order-$0$ term to $\lambda_1$ (e.g. $\lambda_0(t, \xi) = \xi_0 + t$ with $\lambda_1 = \lambda_2 = 0$, $A_1 = \xi_0 + t$, $A_2 = -i$, $A_3 = 0$ in the paper's $D_t^3 u - \sum_{j=0}^2 A_{3-j} D_t^j u = f$ convention, corresponding to Lean's 0-based `A 2 = ξ_0 + t, A 1 = -i, A 0 = 0`) satisfies both hyperbolicity and all three Levi conditions while $\lambda_0(0) \neq \lambda_0(1)$.
   - **Lean verification and repair**: Counterexample proved in `Papers.arxiv_2405_04927.erratum_remark_m3_nonconst_root` (`ErrataCounterexamples.lean`).

4. **Section 3.2 Example 3.5 (line 1157) and Section 4.2 Example 4.4 (line 1444) — Sign of pure $D_x^3$ term**:
   - **Printed statement**: Line 1157 prints $+a(t)b(t) D_x^3$ for roots $\xi, a(t)\xi, b(t)\xi$, and line 1444 prints $+\cos(t)(1 + \sin^2(t)) D_x^3$ for roots $\xi, \cos(t)\xi, (1 + \sin^2(t))\xi$.
   - **Note**: In the equation convention $D_t^3 - \sum_{j=0}^2 A_{3-j} D_t^j = (\tau - \lambda_1)(\tau - \lambda_2)(\tau - \lambda_3)$, the constant term in $\tau$ is $-\lambda_1 \lambda_2 \lambda_3 = -A_3$, so $A_3 = \lambda_1 \lambda_2 \lambda_3$ and the PDE carries $-a(t)b(t) D_x^3$ and $-\cos(t)(1 + \sin^2(t)) D_x^3$ respectively.
   - **Lean verification and repair**: Amended in `ex33Aprin` and verified via polynomial factorization in `example_3_3_hyperbolic_and_levi` and `example_4_3_hyperbolic_and_levi` (`Examples.lean`); counterexample to the printed $+a(t)b(t) D_x^3$ sign (for any $a, b$ with $a(0)b(0) \neq 0$, including $(1, 1)$ and $(\cos t, 1 + \sin^2 t)$) proved in `Papers.arxiv_2405_04927.erratum_ex33_sign_dx3` (`ErrataCounterexamples.lean`).

5. **Section 4.1 Example 4.1 (`higher-order-pseudos-final.tex`, lines 1318, 1330–1345) — Principal-part mixed sign, exponents $t^{\alpha}$ vs $t^{2\alpha}$, $t^{-1}$ singularity, and $[t_0, t_0 + T]$ domain shift**:
   - **Printed statement**: Starting from $\lambda_1 = t^{2\alpha}\xi$, $\lambda_2 = -t^{2\beta}\xi$ (line 1314), lines 1318, 1336, 1340, and 1344 print $D_t^2 + (t^{2\alpha} - t^{2\beta}) D_x D_t - t^{2\alpha + 2\beta} D_x^2$ (using $+ (t^{2\alpha} - t^{2\beta}) D_x D_t$, which corresponds to roots $-t^{2\alpha}\xi, +t^{2\beta}\xi$, instead of $-(t^{2\alpha} - t^{2\beta}) D_x D_t$); line 1330 writes $a_{0,1}(t) + t^{\alpha} a_{1,0}(t) = D_t t^{\alpha}$ instead of $t^{2\alpha}$; bullets 1–3 omit the factor $2$ and write $t^{\alpha - 1}$ in place of $t^{2\alpha - 1}$; and lines 1336, 1340, 1344 print $-t^{2\alpha} D_x^2 u$ without the $t^{2\beta}$ factor from line 1318 as well as flipped signs on the lower-order terms relative to $D_t^2 - A_1 D_t - A_2$.
   - **Note**: Expanding $(\tau - t^{2\alpha}\xi)(\tau + t^{2\beta}\xi) = \tau^2 - (t^{2\alpha} - t^{2\beta})\xi\tau - t^{2\alpha + 2\beta}\xi^2$ requires $A_{(1)} = (t^{2\alpha} - t^{2\beta})\xi$, i.e. $-(t^{2\alpha} - t^{2\beta}) D_x D_t$. Moreover, even after repairing $t^\alpha \to t^{2\alpha}$ and restoring the derivative factor $2$ in $a_{0,1}(t) + t^{2\alpha} a_{1,0}(t) = D_t(t^{2\alpha}) = -i(2\alpha) t^{2\alpha - 1}$, Bullets 1 ($a_{0,1} = 0 \implies a_{1,0}(t) = -i(2\alpha) t^{-1}$) and 3 ($a_{1,0}(t) = -i\alpha t^{-1}$) remain genuinely singular at $t = 0$ and violate $a_{1,0} \in C([0, T])$ on $[0, T]$. (For $\alpha = \beta = 1$, $t_0 = 0$, the printed second-bullet choice $a_{1,0} = 0, a_{0,1}(t) = -i$ satisfies line 1330 yet gives $d_{2,1} - e_{2,1} = -i(1 - 2t)\xi \langle\xi\rangle^{-1} \notin S^{-1}$ at $t = 0$.)
   - **Lean verification and repair**: `exOrderTwoAprin` repairs the line 1318 mixed-term sign to $A_{(1)} = ((t + t_0)^{2\alpha} - (t + t_0)^{2\beta})\xi$ (`-(t^{2\alpha} - t^{2\beta}) D_x D_t`) and restricts exponents to $\alpha, \beta \in \mathbb{N}$; `ex_order_two_bullet_two_wellPosed` establishes Bullet 2 unshifted at $t_0 = 0$ on $[0, T]$; and because Bullets 1 & 3 are singular at $t = 0$, `ex_order_two_shifted_bullets_wellPosed` shifts time $t \mapsto t + t_0$ with $t_0 > 0$ ($\alpha \ge 1$, posing the problem on $[t_0, t_0 + T]$, where $(t + t_0)^{2\alpha} > 0 > -(t + t_0)^{2\beta}$ removes the $t = 0$ root coalescence and makes Bullets 1 & 3 strictly hyperbolic on $[0, T]$). Unedited Bullet 2 counterexample proved in `erratum_ex_order_two_unrepaired` (`ErrataCounterexamples.lean`).

6. **Section 4.1 Example 4.2, $\cos^2(t)$ / $1 + \sin^2(t)$ (`higher-order-pseudos-final.tex`, lines 1368 and 1370) — Missing square in Levi identity**:
   - **Printed statement**: Lines 1368 and 1370 write $a_{0,1}(t) + \cos(t) a_{1,0}(t) = D_t \cos(t)$ and $a_{0,1}(t) = i \sin(t)$ when $a_{1,0} = 0$.
   - **Note**: Since $\lambda_1 = \cos^2(t)\xi$, the Levi condition requires $a_{0,1}(t) + \cos^2(t) a_{1,0}(t) = D_t(\cos^2 t) = 2 i \sin(t) \cos(t)$. Taking $a_{1,0} = 0$ and $a_{0,1}(t) = i \sin(t)$ violates $d_{2,1} - e_{2,1} \in C([0, 1], S^{-1})$ at $t = \pi / 6$.
   - **Lean verification and repair**: Amended in `ex_cos_sq_wellPosed` and `ex_cos_sq_zero_a10_wellPosed` (`SecondOrderComparisons.lean`); counterexample proved in `erratum_example_cos_sq_unrepaired` (`ErrataCounterexamples.lean`).

7. **Section 4.2 Zero-Root Operator (`higher-order-pseudos-final.tex`, lines 1410, 1420–1421) — Printed principal term and Levi equations**:
   - **Printed statement**: Line 1410 prints $+a(t)b(t) D_x^3$ for roots $(0, a(t)\xi, b(t)\xi)$ instead of $+a(t)b(t) D_x^2 D_t$, and lines 1420–1421 state $a_{0,2} + a_{1,1} + a_{2,0} = 0$ and $a_{0,1} + a_{1,0} = 0$.
   - **Note**: With $\lambda_1 = 0$, $d_{3,1} - e_{3,1} = b_1 - b_{(1)} = (a_{0,2}\xi^2 + a_{0,1}\xi + a_{0,0})\langle\xi\rangle^{-2}$, so membership in $S^{-2}$ requires $a_{0,2} = 0$ and $a_{0,1} = 0$. Taking $a_{2,0} = 1, a_{1,1} = 0, a_{0,2} = -1, a_{0,1} = a_{1,0} = a_{0,0} = 0$ satisfies lines 1419–1421 yet yields $d_{3,1} - e_{3,1} = -\xi^2 \langle\xi\rangle^{-2} \notin S^{-2}$.
   - **Lean verification and repair**: Amended in `section_4_2_zero_root_wellPosed` and `section_4_2_zero_root_split_wellPosed` (`Examples.lean`); counterexample proved in `erratum_section_4_2_zero_root` (`ErrataCounterexamples.lean`).

*(Minor intermediate display typos in `higher-order-pseudos-final.tex` — e.g. line 1281–1286 sign/index variations in Section 4.1 before eq. (17) at line 1291 alongside permuting the characteristic-root order to $\lambda_0 = +a(t)\xi, \lambda_1 = -a(t)\xi$ in `oleinikComparisonLam` to recover eq. (17) verbatim, line 1379 printing $\lambda_1$ twice, and `t` instead of `t, x` on individual lines — do not affect the formal statements above.)*

## Source & Attribution

- **Title**: *$C^\infty$ well-posedness of higher order hyperbolic pseudo-differential equations with multiplicities*
- **Author(s)**: Claudia Garetto, Bolys Sabitbek
- **Copyright**: Copyright © 2024 Claudia Garetto, Bolys Sabitbek (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.04927 (`arXiv:2405.04927v1`); arXiv math.AP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, propositions, main theorems, corollaries, third- and fourth-order examples, second-order Oleinik comparisons, and repaired examples in `higher-order-pseudos-final.tex` (`arXiv:2405.04927v1`, lines 1–1658).

- **Analytical setting ($C_c^\infty \subset \mathcal{S} \subset H^\infty \hookrightarrow C^\infty$)**: The paper proves $C^\infty$ well-posedness exclusively by applying Theorem 2.5 (line 644) across all Sobolev orders $s \in \mathbb{R}$ (line 798: *"We immediately obtain anisotropic Sobolev well-posedness of any order and therefore $C^\infty$ well-posedness"*), explicitly specifying on line 658 that *"the Cauchy problem is $C^\infty$ well-posed when we choose right-hand side and initial data that are smooth with respect to $x$ and compactly supported."* Moreover, global nonlocal pseudodifferential operators $A_{m-j}(t, x, D_x) \in C([0, T], \Psi^{m-j}_{1,0}(\mathbb{R}^n))$ and $\langle D_x \rangle^{m-k}$ do not act on arbitrary non-decaying $C^\infty(\mathbb{R}^n)$ functions (such as $e^{|x|^2} \notin \mathcal{S}'(\mathbb{R}^n)$). Accordingly, `main_theo` (Theorem 3.2) and `cor_roots` (Corollary 3.3) are stated in the full Sobolev-smooth carrier $H^\infty(\mathbb{R}^n, \mathbb{C}) = \bigcap_{s \in \mathbb{R}} H^s(\mathbb{R}^n, \mathbb{C})$ (`MemSmoothSobolev`, yielding a.e. spatial $C^\infty(\mathbb{R}^n, \mathbb{C})$ representatives via Sobolev embedding), which strictly contains both $C_c^\infty(\mathbb{R}^n, \mathbb{C})$ and $\mathcal{S}(\mathbb{R}^n, \mathbb{C})$; direct corollaries for classical compactly supported smooth data (`main_theo_compactSupport`, `cor_roots_compactSupport`) and Schwartz data (`main_theo_schwartz`, `cor_roots_schwartz`) are also proved in `MainTheorem.lean`. The two source figures referenced by `\includegraphics{2}` (line 1356, `2.png`, plotting $\lambda_1 = \cos^2 t$ and $\lambda_2 = 1 + \sin^2 t$ on $[0, 2\pi]$) and `\includegraphics{1}` (line 1439, `1.png`, plotting $\lambda_1 = 1$, $\lambda_2 = \cos t$, and $\lambda_3 = 1 + \sin^2 t$ on $[-2\pi, 2\pi]$) illustrate the multiplicity crossings defined algebraically in Examples 4.2 and 4.4.
- **Source repairs**: Seven mathematical discrepancies in `arXiv:2405.04927v1` are repaired or documented in the formalization and accompanied by explicit counterexamples to the unedited printed claims in `## Formalization Notes`.

## Module Map

### Shared PaperLib Modules (`PaperLib.Analysis.PseudodifferentialHyperbolic`)

- `CompanionSchur`: Algebraic Schur upper-triangularization of Sylvester companion matrices (`completeHomog`, `elemSymm`, `T`, `T⁻¹`, `T⁻¹ A T = P`, non-unitarity of `T`, and non-existence of unitary conjugation to `P`).
- `TimeDependentSymbols`: Uniform time-continuous and time-differentiable symbol families $C_{\mathrm{unif}}([0, T], S^m)$ and $C^1_{\mathrm{unif}}([0, T], S^m)$, `sobolevMap` bounds and spatial-constancy composition, Japanese bracket $\langle D_x \rangle^r$, and $H^\infty$ distributions `MemSmoothSobolev` with $C^\infty$ embedding.
- `UpperTriangularHyperbolic`: Admissibility `IsAnisotropicUpperTriangularSys`, anisotropic and smooth solution predicates, the `garettoJahRuzhansky_upperTriangular_wellPosed` theorem (proved under standard Lean axioms) and corollaries, plus base-case well-posedness and hypothesis-sharpness theorems.

### Paper Modules (`Papers/arxiv_2405_04927/`)

- `Defs.lean`: Reduced symbols $b_j, b_{(j)}$, `completeHomogSym`, `elemSymmSym`, matrix symbols $T, T^{-1}, P, D, E, L$, `IsHigherOrderHyperbolicOp`, `MeetsHyperbolicLevi`, and Sobolev / $H^\infty$ solution predicates.
- `SchurDecomposition.lean`: Symbol-level Schur decomposition (Proposition 2.1), non-unitarity of `T`, and Section 3.1 identities (`T⁻¹ B = B`, `D = B T`, `E = T⁻¹ D_t T`).
- `CompanionReduction.lean`: Sobolev companion reduction (`u ↔ U`), exact operator inversion `Op(T⁻¹) Op(T) = I` on $H^\infty$, and the upper-triangular admissibility bridge.
- `SmoothCompanion.lean`: Smooth $H^\infty$ companion reduction across all Sobolev scales $s \in \mathbb{R}$.
- `SmoothGauge.lean`, `SchurTimeDeriv.lean`, `BackwardGauge.lean`: Forward and backward smooth Schur gauge transformations (`U ↔ V = Op(T⁻¹) U`), `∂_t(T⁻¹) T + T⁻¹ ∂_t T = 0`, and companion solution uniqueness on `[0, T]`.
- `MainTheorem.lean`: Explicit $m = 2, 3, 4$ Schur matrices, `main_theo` (Theorem 3.2), `main_theo_schwartz` and `main_theo_compactSupport`, repaired `cor_roots` (Corollary 3.3), `cor_roots_schwartz` and `cor_roots_compactSupport`, and the Section 3.2 third-order model.
- `Examples.lean`: Example 3.5 (with a compactly supported non-constant spatial bump witness), Section 4.2 zero-root and trigonometric Example 4.4, and Example 4.5.
- `SecondOrderComparisons.lean`: Section 4.1 Oleinik comparison (equations (16) vs (17) at $a(t) = t$), repaired Example 4.1, repaired Example 4.2 ($\cos^2(t)/(1 + \sin^2(t))$), and 2D Example 4.3.
- `ErrataCounterexamples.lean`: Genuine-carrier counterexamples witnessing the source discrepancies documented in `## Formalization Notes`.
