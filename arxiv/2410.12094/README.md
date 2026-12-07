# Angelesco and AT Systems on the Unit Circle (`arXiv:2410.12094`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below refer to the compiled LaTeX source `main.tex` of
Rostyslav Kozhan and Marcus Vaktnäs, *"Angelesco and AT systems on the Unit Circle"*,
`arXiv:2410.12094` (2026-01-04). Each discrepancy is accompanied by a compiling Lean counterexample
on genuine unit-circle probability measures or unit-circle nodes inside
`namespace Papers.arxiv_2410_12094`, together with the corresponding amended statement proved
under standard Lean axioms.

---

### 1. Exponent Sign in the Polynomial-vs-Laurent Weight (`\label{rem:Phi-vs-phi}`, `main.tex` lines 424–427)

- **Compiled statement (`arXiv:2410.12094`, Section 2, Remark `\label{rem:Phi-vs-phi}`)**:
  States that $\mathbf{n}$ is $\Phi$-normal for $\boldsymbol{\mu} = (\mu_j)_{j=1}^r$ if and only if
  $\mathbf{n}$ is $\phi$-normal for $\widehat{\boldsymbol{\mu}} = (\widehat{\mu}_j)_{j=1}^r$ with
  $d\widehat{\mu}_j(z) = z^{(n_j - |\mathbf{n}|)/2}\,d\mu_j(z)$, and that in this case
  $\Phi_{\mathbf{n}}(z)$ with respect to $\boldsymbol{\mu}$ coincides with
  $z^{|\mathbf{n}|/2}\phi_{\mathbf{n}}(z)$ with respect to $\widehat{\boldsymbol{\mu}}$.
- **Note**:
  Substituting $\Phi(z) = z^{|\mathbf{n}|/2}\phi(z)$ into the polynomial orthogonality relation
  $\int_{\mathbb{T}} \Phi(z) z^{-k}\,d\mu_j(z) = 0$ ($0 \le k \le n_j - 1$) gives
  $$\int_{\mathbb{T}} \phi(z)\,z^{-(k - n_j/2)}\,z^{(|\mathbf{n}| - n_j)/2}\,d\mu_j(z) = 0,$$
  so the matching weight exponent is $(|\mathbf{n}| - n_j)/2$ rather than $(n_j - |\mathbf{n}|)/2$.
  For $r = 2$, $\mathbf{n} = (1, 1)$, $d\mu_1(\theta) = d\theta / (2\pi)$, and
  $d\mu_2(\theta) = (1 + \tfrac{1}{2}\cos\theta)\,d\theta / (2\pi)$, the unique monic polynomial
  solution is $\Phi_{(1,1)}(z) = z^2$, whereas weighting by $z^{(n_j - |\mathbf{n}|)/2} = z^{-1/2}$
  yields $z^{|\mathbf{n}|/2}\phi_{(1,1)}(z) = z^2 - 1 \neq z^2$.
- **Lean counterexample & amended theorem (`PhiVsPhi.lean`)**:
  - Counterexample: `remark_phi_vs_phi_sign_discrepancy`
  - Repaired equivalence and coincidence identity: `capPhiWeight`,
    `isCapPhiNormal_iff_weightedPhiNormal`, `capPhi_eval_eq_of_isWeightedPhiNormal`

---

### 2. Nonzero Multi-Index Guard $\mathbf{n} \neq \mathbf{0}$ for Unit-Normalized Type I Vectors (`\label{prop:typeI}`, `main.tex` lines 564–615; `\label{cor:HPvsMLOPUCtypeI}`, lines 1583–1590)

- **Compiled statements (`arXiv:2410.12094`, Section 2, Proposition `\label{prop:typeI}`, and Section 7, Corollary `\label{cor:HPvsMLOPUCtypeI}`)**:
  Proposition `\label{prop:typeI}` quantifies over all $\mathbf{n} \in \mathbb{N}^r$ (with
  $\mathbb{N} = \{0, 1, 2, \dots\}$ and $\mathbf{0}$ declared normal on line 353) and characterizes
  normality by existence and uniqueness of $\boldsymbol{\xi}_{\mathbf{n}}$ in
  $\mathrm{span}\{z^{-n_j/2}, \dots, z^{n_j/2 - 1}\}$ satisfying the unit normalization
  $\sum_{j=1}^r \int \xi_{\mathbf{n}, j}(z) z^{|\mathbf{n}|/2}\,d\mu_j(z) = 1$ (and analogously for
  $\boldsymbol{\xi}_{\mathbf{n}}^\sharp$). Corollary `\label{cor:HPvsMLOPUCtypeI}` states the same
  equivalence for the Type I two-point Hermite–Padé problem when all $n_j$ are even.
- **Note**:
  When $\mathbf{n} = \mathbf{0}$, each component span $\mathrm{span}\{z^{-n_j/2}, \dots, z^{n_j/2 - 1}\}$
  is empty ($\xi_{\mathbf{0}, j} = 0$), so the normalization sum evaluates to $0 \neq 1$ even though
  $\mathbf{0}$ is $\phi$-normal (note that the proof of Proposition `\label{prop:typeI}` on line 622
  invokes Proposition `\label{normality condition}`, which explicitly assumes
  $\mathbf{n} \neq \mathbf{0}$).
- **Lean counterexamples & amended theorems (`Defs.lean`, `Normality.lean`, `OneMeasure.lean`, `HermitePadeTypeI.lean`)**:
  - Counterexamples on infinite-support probability measures: `prop_typeI_zero_counterexample`
    (`OneMeasure.lean`), `cor_HPvsMLOPUCtypeI_zero_counterexample` (`HermitePadeTypeI.lean`), and
    `not_isTypeIVector_zero` / `not_isTypeISharpVector_zero` (`Defs.lean`)
  - Repaired characterizations for $\mathbf{n} \neq \mathbf{0}$:
    `isPhiNormal_iff_existsUnique_isTypeIVector`, `isPhiNormal_iff_existsUnique_isTypeISharpVector`
    (`Normality.lean`), and `existsUnique_normalized_laurentTypeIHermitePadeEven_iff_isPhiNormal`,
    `existsUnique_normalized_isTypeIHermitePadeEven_iff_isPhiNormal` (`HermitePadeTypeI.lean`)

---

### 3. Strict Upper Endpoint $\theta_N < t_0 + 2\pi$ in the Centered Vandermonde Formula (`\label{eq:vandEven2}`, `main.tex` lines 790–832)

- **Compiled statement (`arXiv:2410.12094`, Section 3, Lemma `\label{eq:vandEven2}`–`\label{eq:vandEven3}`)**:
  Under the half-open square-root branch $z^{1/2} = |z|^{1/2}\exp(i\arg_{[t_0, t_0 + 2\pi)} z / 2)$
  fixed in `\eqref{eq:sqrt}` (line 343), the lemma assumes $z_j = e^{i\theta_j} \in \mathbb{T}$ with
  weak inequalities $t_0 \le \theta_1 \le \dots \le \theta_N \le t_0 + 2\pi$ and concludes
  $V_N(\mathbf{z}) = (2i)^{N(N-1)/2}\prod_{j < k}\sin\tfrac{\theta_k - \theta_j}{2} =
  i^{N(N-1)/2}\prod_{j < k}|z_k - z_j|$.
- **Note**:
  When $N \ge 2$ and $\theta_N = t_0 + 2\pi$ with $\theta_1 < \theta_N$ (for instance $t_0 = 0$,
  $N = 2$, $\theta_1 = \pi$, $\theta_2 = 2\pi$, so $z_1 = -1$ and $z_2 = 1$), the half-open branch
  maps $z_2 = e^{i(t_0 + 2\pi)} = e^{i t_0}$ to angle $t_0$ rather than $t_0 + 2\pi$, multiplying
  $z_2^{1/2}$ by $-1$ relative to $e^{i\theta_2 / 2}$ and yielding $V_2(-1, 1) = -2i$ instead of
  $+2i$ (consistent with the exclusion of point masses at $e^{i t_0}$ in Section 4, line 868 and
  Remark `\label{rem:badAngelesco}`).
- **Lean counterexample & amended theorems (`Determinants.lean`, `AngelescoSimplex.lean`)**:
  - Counterexample on `branchSqrt 0`: `centeredVandermonde_icoBranch_endpoint_ne`
    (`Determinants.lean`)
  - Amended identities on `branchSqrt t₀` under $\theta_j \in [t_0, t_0 + 2\pi)$:
    `centeredVandermonde_branchSqrt_eq_sin_prod` and
    `centeredVandermonde_branchSqrt_eq_norm_sub_prod` (`Determinants.lean`, together with the
    half-angle helpers `centeredVandermonde_eq_sin_prod`, `centeredVandermonde_eq_norm_sub_prod`,
    and `det_halfAngle_vandermonde_eq_norm` in `AngelescoSimplex.lean`)

---

### 4. Odd-Block Constant-Mode Weight in $\mathrm{Trig}_m(f)$ for AT Systems (`\label{def:AT}`, `main.tex` lines 998–1045)

- **Compiled statement (`arXiv:2410.12094`, Section 5, Definition `\label{def:AT}` and Theorem `\label{thm:AT}`)**:
  Prior to Definition `\label{def:AT}` (lines 998–1004), the odd-$m$ case of $\mathrm{Trig}_m(f)$
  is written with unweighted $\{1\}$:
  $$\mathrm{Trig}_m(f) = \{1\} \cup \{f(\theta)\cos(k\theta), f(\theta)\sin(k\theta)\}_{k=1}^{(m-1)/2},$$
  whereas in the proof of Theorem `\label{thm:AT}` (`\eqref{eq:at determinant}`, lines 1029–1041),
  the $j$-th block of $\widetilde{W}_{\mathbf{n}}(\mathbf{z})$ has rows
  $w_j(z_c) z_c^{(n_j - 1)/2}, \dots, w_j(z_c) z_c^{-(n_j - 1)/2}$, whose middle row for odd $n_j$
  is $w_j(\theta_c)$ rather than $1$.
- **Note**:
  When two blocks have odd sizes (or an odd block has a nonconstant weight alongside an even block),
  row reduction of $\widetilde{W}_{\mathbf{n}}$ produces weighted $\{w_j(\theta)\}$ rather than
  $\{1\}$. Specifically, on $[\alpha, \beta] = [0, \pi]$ with $r = 2$, $\mathbf{n} = (1, 2)$,
  normalized arc-length probability measure $d\mu(e^{i\theta}) = d\theta / \pi$, smooth positive
  probability density $w_1(\theta) = 1 + (3 - \pi)\cos(2\theta) > 0$, and $w_2(\theta) = 1$, the
  literal system $\{1, \cos(\theta/2), \sin(\theta/2)\}$ is Chebyshev on $[0, \pi]$, yet
  $\det M_{(1, 2)} = 0$ so $(1, 2)$ is not $\phi$-normal.
- **Lean counterexample & amended theorems (`ATSystems.lean`)**:
  - Counterexample: `literalATSystem_counterexample_det_eq_zero`
  - Amended definition and normality theorems: `trigBlock`, `trigSystem`, `IsRepairedATSystem`,
    `det_momentMatrix_ne_zero_of_isRepairedATSystem`, `isPhiNormal_of_isRepairedATSystem` (together
    with `isPhiNormal_of_isLiteralATSystem` when all $n_j$ are even or odd-block weights equal $1$)

---

### 5. Leading Monomial Exponent $z^{|\mathbf{n}|/2}$ in Corollary 6.3 (`\label{cor:HPvsMLOPUC}`, `main.tex` lines 1217–1223)

- **Compiled statement (`arXiv:2410.12094`, Section 6.1, Corollary `\label{cor:HPvsMLOPUC}`)**:
  Assuming all $n_j$ are even ($n_j = 2\ell_j$, $|\boldsymbol{\ell}| = |\mathbf{n}|/2$), states that
  the Hermite–Padé problem `\eqref{eq:span}`–`\eqref{eq:two point hermite pade eq 2}` has a unique
  solution $\varphi_{\mathbf{n}}$ with "$z^{|\mathbf{n}|}$-coefficient equal to $1$" if and only if
  $\mathbf{n}$ is $\phi$-normal, given by $\varphi_{\mathbf{n}} = \phi_{\mathbf{n}}$.
- **Note**:
  In `\eqref{eq:span}`, $\varphi_{\mathbf{n}}$ belongs to
  $\mathrm{span}\{z^k\}_{k = -|\boldsymbol{\ell}|}^{|\boldsymbol{\ell}|} =
  \mathrm{span}\{z^k\}_{k = -|\mathbf{n}|/2}^{|\mathbf{n}|/2}$, and in Definition
  `\label{def:normal B}` (`\eqref{eq:monic type II mod}`), $\phi_{\mathbf{n}}(z) = z^{|\mathbf{n}|/2} + \dots$
  has leading $z^{|\mathbf{n}|/2}$-coefficient equal to $1$ (called a "monic solution" in Corollary
  `\label{cor:HPvsMLOPUCFull}`, line 1464). Whenever $\mathbf{n} \neq \mathbf{0}$ (for example
  $r = 1$, $\mathbf{n} = (2)$ with normalized Haar measure on $\mathbb{T}$), every
  $\varphi \in \mathrm{span}\{z^{-1}, 1, z\}$ has $z^{|\mathbf{n}|} = z^2$ coefficient equal to
  $0 \neq 1$.
- **Lean counterexample & amended theorems (`HermitePadeEven.lean`)**:
  - Counterexample: `cor_HPvsMLOPUC_literal_coeff_counterexample`
  - Repaired characterizations (unit $z^{|\mathbf{n}|/2} = z^{|\boldsymbol{\ell}|}$ coefficient):
    `existsUnique_monic_laurentTypeIIHermitePadeEven_iff_isPhiNormal`,
    `existsUnique_monic_laurentTypeIIHermitePadeEven_smul_iff_isPhiNormal`

## Source & Attribution

- **Title**: *Angelesco and AT systems on the Unit Circle*
- **Author(s)**: Rostyslav Kozhan, Marcus Vaktnäs
- **Copyright**: Copyright © 2026 Rostyslav Kozhan, Marcus Vaktnäs (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.12094 (`arXiv:2410.12094v2`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, proposition, lemma, theorem, corollary, and mathematical remark in
`main.tex` (`arXiv:2410.12094`, Sections 1–7 up to `\end{document}`)
is formalized inside `namespace Papers.arxiv_2410_12094` and proved under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorem axioms and zero
unformalized sections. Minor statement discrepancies noted during formalization are documented with
compiling counterexamples and amended statements in `## Formalization Notes`.

All statements are formulated on shared canonical carriers from `Mathlib`, `TauCeti`, and
`PaperLib`:

- Borel measures `MeasureTheory.Measure Circle` on the complex unit circle `Circle`
  (`Mathlib.Analysis.SpecialFunctions.Complex.Circle`, `Mathlib.MeasureTheory.Group.Circle`,
  `TauCeti.Topology.Circle.Arc`, `TauCeti.Topology.Circle.Metric`);
- Classical single-measure orthogonal polynomials on the unit circle `Polynomial.opucPhi`,
  `Polynomial.opucPhiStar`, `Polynomial.circleStar`, `Polynomial.opucNormSq`, and
  `MeasureTheory.circlePolyInner` (`PaperLib.Analysis.OrthogonalPolynomials.UnitCircle`);
- Carathéodory / Herglotz transforms `MeasureTheory.Measure.herglotzTransform`
  (`TauCeti.Analysis.Complex.Herglotz`);
- Algebraic Laurent polynomials `LaurentPolynomial ℂ` (`Mathlib.Algebra.Polynomial.Laurent`,
  `TauCeti.Algebra.Polynomial.Laurent.Basic`) and two-point asymptotic bounds via
  `Asymptotics.IsBigO` on `𝓝[≠] (0 : ℂ)` and `Bornology.cobounded ℂ`.

## Section-to-Module Mapping

| Paper Section | Lean Module(s) | Main Formalized Results |
|:--- |:--- |:--- |
| Section 1 (`Introduction`) | `Defs.lean` | Polynomial $\Phi$-orthogonality and $\Phi$-normality (`IsTypeIICapPhi`, `IsCapPhiNormal`); Laurent $\phi$-orthogonality and $\phi$-normality (`IsMonicPhi`, `IsPhiNormal`). |
| Section 2 | `Defs.lean`, `PhiVsPhi.lean`, `Normality.lean`, `OneMeasure.lean` | Square-root branches `branchSqrt` and `halfPow`; reversal `sharp`; moment matrix `momentMatrix`; determinant criterion `isPhiNormal_iff_det_momentMatrix_ne_zero`; polynomial-vs-Laurent correspondence `isCapPhiNormal_iff_weightedPhiNormal`; Heine determinantal formulas `heinePhi_isMonicPhi` and `heinePhiSharp_isMonicPhiSharp`; Type I existence/uniqueness `isPhiNormal_iff_existsUnique_isTypeIVector` and `isPhiNormal_iff_existsUnique_isTypeISharpVector`; single-measure OPUC formulas in `OneMeasure.lean`. |
| Section 3 | `Determinants.lean` | Generalized block Andréief identity `det_blockStackMatrix_integral_eq` and $L^2(\mu)$ probability-measure form `det_blockStackMatrix_integral_of_memLp`; iterated multi-block identity `det_multiBlockMatrix_integral_rev_eq`; centered half-power Vandermonde formulas `centeredVandermonde_branchSqrt_eq_sin_prod` and `centeredVandermonde_branchSqrt_eq_norm_sub_prod` (`\label{eq:vandEven}`–`\label{eq:vandEven3}`, plus general half-angle helpers `centeredVandermonde_eq_sin_prod` and `centeredVandermonde_eq_norm_sub_prod`). |
| Section 4 | `AngelescoArcs.lean`, `AngelescoDeterminant.lean`, `AngelescoSimplex.lean`, `AngelescoNormality.lean`, `AngelescoAdaptedDet.lean`, `AngelescoEndpoint.lean` | Closed circle arcs and Angelesco systems (`IsClosedCircleArc`, `IsAngelescoSystem`); two-point intersection rigidity `angelesco_card_inter_eq_two`; counterclockwise ordering `IsAngelescoSystem.exists_perm_isOrderedAngelescoSystem`; general multi-block Vandermonde integral `det_momentMatrix_eq`; chord-modulus integral positivity and $\phi$-normality `det_momentMatrix_angelesco_ne_zero`, `isPhiNormal_of_isOrderedAngelescoSystem`, `exists_branch_isPhiNormal_of_isAngelescoSystem`; adapted $(t_0, t_0 + 2\pi]$ branch normality `isAdaptedPhiNormal_of_isOrderedAngelescoSystem` and `exists_branch_perm_isAdaptedPhiNormal_of_isAngelescoSystem`. |
| Section 5 | `ATSystems.lean` | Chebyshev systems `IsChebyshevSystemOn` and strict constant-sign dichotomy; trigonometric blocks `trigBlock` / `trigSystem` and AT systems `IsRepairedATSystem`; row reduction `atEvalDet_eq_sign_mul_two_mul_I_pow_mul_chebyshevDet`; $\det M_{\mathbf{n}} \neq 0$ and $\phi$-normality `det_momentMatrix_ne_zero_of_isRepairedATSystem`, `isPhiNormal_of_isRepairedATSystem`. |
| Section 6.1 | `CaratheodoryKernel.lean`, `LaurentAsymptotics.lean`, `HermitePadeEven.lean` | Carathéodory series expansions `herglotzTransform_prob_eq_tsum_of_norm_lt_one` and `herglotzTransform_prob_eq_tsum_of_one_lt_norm`; Theorem 6.1 `laurentTypeIIHermitePadeEven_iff`; constant-term vanishing remark `integral_eq_zero_of_isLaurentTypeIIHermitePadeEven_pos`; Corollary 6.3 `existsUnique_monic_laurentTypeIIHermitePadeEven_iff_isPhiNormal`; $r = 1$ reduction `singleMeasure_laurentTypeIIHermitePadeEven`; reversed problem `laurentReversedTypeIIHermitePadeEven_iff`. |
| Sections 6.2–6.4 | `CaratheodoryKernel.lean`, `LaurentAsymptotics.lean`, `HermitePadeOdd.lean`, `HermitePadeFull.lean` | Half-integer kernel $G_j$ series `halfCaratheodoryFun_eq_tsum_of_norm_lt_one` and `halfCaratheodoryFun_eq_tsum_of_one_lt_norm` (`\label{eq:G}`–`\label{eq:Ginf}`); Theorem 6.5 `hermitePade_oddOdd_orthog_and_secondKind` & `isTypeIIHermitePadeOddOdd_of_orthog`; Theorem 6.7 `hermitePade_oddEven_orthog_and_secondKind` & `isTypeIIHermitePadeOddEven_of_orthog`; Corollary 6.9 `existsUnique_monic_hybridTypeIIHermitePade_iff_isPhiNormal`; Angelesco and AT uniqueness corollaries (`hybridHermitePade_of_isOrderedAngelescoSystem`, `hybridHermitePade_of_isRepairedATSystem`). |
| Section 7 | `HermitePadeTypeI.lean` | Theorem 7.1 `laurentTypeIHermitePadeEven_iff`; Corollary 7.2 `existsUnique_normalized_laurentTypeIHermitePadeEven_iff_isPhiNormal` and scalar-multiple characterization `laurentTypeIHermitePadeEven_eq_smul_of_isPhiNormal`; reversed Type I problem `laurentReversedTypeIHermitePadeEven_iff`. |

## Verification

Build and verify the formalization from the repository root via:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2410_12094'
```
