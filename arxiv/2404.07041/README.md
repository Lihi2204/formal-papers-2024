# Formalization of `arXiv:2404.07041` — *A note on spectral theory of integral-functional Volterra operators*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Formalization notes and statement discrepancies identified in Denis Sidorov, *A note on spectral
theory of integral-functional Volterra operators*
(`templateArxiv.tex`, `arXiv:2404.07041`, staged source dated
`2024-04-10`). For each item below, the Lean formalization provides both a compiling counterexample
on genuine mathematical carriers satisfying the remaining paper hypotheses and a repaired Lean
theorem.

---

### 1. Kernel Domain $D = \{s, t \mid -\infty < s \le t < +\infty\}$ for Negative $t$ (lines 85–88)

1. **Source location**: `templateArxiv.tex`, lines 85–88 (eq. (1)):
   $K(t,s)$ is introduced as continuous on $D = \{s, t \mid -\infty < s \le t < +\infty\}$, while
   line 88 specifies $|t| \le T$.
2. **Note**: For $T > 0$ and $t \in [-T, 0)$, the integral $\int_0^t K(t,s) x(s)\,ds$
   integrates over $s \in [t, 0]$, where $s \ge t$ (outside $D$ except at the endpoint $s = t$).
   Consequently, values of $K$ on $\{s \le t\}$ do not determine $\int_0^t K(t,s) x(s)\,ds$ for
   $t < 0$.
3. **Compiling Lean counterexample** (`Papers/arxiv_2404_07041/Defs.lean`):
   - `Papers.arxiv_2404_07041.exists_mem_volterraWedge_not_le`: for $0 < T$, $(-T, 0)$ lies in the
     symmetric integration wedge `Papers.arxiv_2404_07041.volterraWedge T` while violating $s \le t$.
   - `Papers.arxiv_2404_07041.volterraIntegral_ne_of_eqOn_lowerTriangle`: exhibits two globally
     continuous kernels $K_1(t, s) = 0$ and $K_2(t, s) = \max(0, s - t)$ that agree everywhere on
     $\{(t, s) \mid s \le t\}$ yet give different integrals $0 \ne -1/2$ at $t = -1$.
4. **Amended formulation** (`Papers/arxiv_2404_07041/Defs.lean`):
   Consistent with the Theorem statement on line 121 (*"Let $K(t,s)$ and $a(t)$ be continuous
   functions"*), `Papers.arxiv_2404_07041.volterraFunctionalCLM` requires continuity of $K$ on
   $[-T, T] \times [-T, T]$ (covering the compact symmetric wedge
   `Papers.arxiv_2404_07041.volterraWedge T`).

---

### 2. Proof-Step Continuity Claim and Formula Discrepancies in eq. (5) and Line 164 (lines 135–166)

1. **Source location**: `templateArxiv.tex`, lines 135–166
   (eq. (3)–(5) and contraction proof):
   - Line 135 writes $\varphi(t) = t^n + t^{n+\varepsilon} v_\varepsilon(t)$ for $|t| \le T$
     without absolute values on $t^\varepsilon$ for $t < 0$.
   - Line 147 (eq. (5)) omits the factor $1/a(0)$ on $\frac{a(t) - a(0)}{t^\varepsilon}$
     (and line 159 prints $t\varepsilon$ for $t^\varepsilon$).
   - Line 164 writes $\frac{a(t)}{a(0)} \alpha^n v_\varepsilon(\alpha t)$ instead of
     $\frac{a(t)}{a(0)} \alpha^\varepsilon v_\varepsilon(\alpha t)$.
   - Lines 157–160 claim that under Conditions 1–2,
     $\frac{a(t) - a(0)}{a(0)|t|^\varepsilon} + \frac{1}{a(0)\alpha^n t^n |t|^\varepsilon} \int_0^t K(t,s) s^n\,ds$
     is continuous (on $[-T, T]$).
2. **Note**: Condition 1 ($|a(t) - a(0)| \le l(t)|t|^\varepsilon$ with $l$ continuous)
   ensures boundedness of $(a(t) - a(0)) / (a(0)|t|^\varepsilon)$ near $0$, not continuity at
   $t = 0$. For instance, taking $K \equiv 0$, $T = 1$, $\alpha = \varepsilon = 1/2$, $l \equiv 1/4$,
   $q = 5/(4\sqrt{2}) < 1$, and $a(t) = 1 + \frac{1}{4}|t|^{1/2}\sin(\ln|t|)$ ($t \ne 0$, $a(0) = 1$)
   satisfies Conditions 1–2 and all hypotheses of the Theorem, yet
   $(a(t) - a(0))/(a(0)|t|^{1/2}) = \frac{1}{4}\sin(\ln|t|)$ oscillates between $\pm 1/4$ arbitrarily
   close to $0$ and admits no continuous extension across $0$. Nevertheless, the **Theorem itself
   remains true** without adding extra hypotheses because the fixed-point problem closes in
   $C_b([-T, T] \setminus \{0\})$ and the factor $t^n |t|^\varepsilon$ restores continuity at $0$.
3. **Compiling Lean counterexample** (`Papers/arxiv_2404_07041/WeightedContraction.lean`):
   - `Papers.arxiv_2404_07041.exists_cond1_cond2_discontinuous_quotient` proves all standing and
     Conditions 1–2 hypotheses hold for the oscillatory $a(t)$ above while no function continuous on
     $[-1, 1]$ agrees with the inhomogeneous term on $[-1, 1] \setminus \{0\}$.
4. **Repaired proof & Theorem** (`Papers/arxiv_2404_07041/WeightedContraction.lean`):
   - `Papers.arxiv_2404_07041.weightedContractionLinear` and
     `Papers.arxiv_2404_07041.symmBieleckiNorm_weightedContractionLinear_le` prove the contraction
     bound $\le q \|v\|_L$ using the corrected factor $\alpha^\varepsilon$ and $|t|^\varepsilon$.
   - `Papers.arxiv_2404_07041.exists_eigenvector_asymptotic_volterraFunctionalCLM` and
     `Papers.arxiv_2404_07041.hasEigenvalue_volterraFunctionalCLM` prove the full Theorem faithfully
     with no strengthened hypotheses by contracting on
     `BoundedContinuousFunction {t : Icc (-T) T // t ≠ 0} 𝕜`.

---

### 3. Homogeneous Example Series eq. (8)–(9) (lines 185–204)

1. **Source location**: `templateArxiv.tex`, lines 185–202
   (eq. (8), eq. (9)), for $\lambda = 1$, $a \equiv 1$, $\alpha = 1/2$, $K \equiv 1$ in
   eq. (7) ($\varphi(t) = \int_0^t \varphi(s)\,ds + \varphi(t/2)$):
   $$\varphi(t) = t + \sum_{n=2}^\infty \frac{1}{n!(1 - \frac{1}{2^2})(1 - \frac{1}{2^3})\cdots(1 - \frac{1}{2^n})} t^n.$$
2. **Note**: For $\lambda = 1 = a(0)\alpha^0$ ($n = 0$), the eigenfunction satisfies
   $\varphi(t) \sim t^0 = 1$ as $t \to 0$, not $\varphi(t) \sim t$. In eq. (8)–(9),
   the constant term $1$ and the $k = 1$ factor $(1 - 1/2)$ are omitted and the linear term is
   written as $t$ rather than $2t$ (with the recurrence on line 195 starting at $n = 2$). Consequently,
   the series in eq. (9) equals $(\varphi_{\mathrm{hom}}(t) - 1)/2$, whose coefficient of
   $t^1$ is $1$ on the left-hand side of eq. (7) and $1/2$ on the right-hand side.
3. **Compiling Lean counterexample** (`Papers/arxiv_2404_07041/HomogeneousExample.lean`):
   - `Papers.arxiv_2404_07041.paperEq9Series` defines the literal series from eq. (9) (proved
     entire via `Papers.arxiv_2404_07041.summable_paperEq9Coeff_mul_pow`), and
     `Papers.arxiv_2404_07041.not_isSol_paperEq9Series` proves it fails eq. (7) (at $t = 2$, and
     identically with residual $t / 2$).
4. **Amended theorem** (`Papers/arxiv_2404_07041/HomogeneousExample.lean`):
   - `Papers.arxiv_2404_07041.homCoeff` ($a_0 = 1$, $a_{n+1} = \frac{2^{n+1}}{(2^{n+1}-1)(n+1)} a_n$
     for all $n \ge 0$, closed form $\frac{1}{n!\prod_{k=1}^n(1 - 2^{-k})}$ via
     `Papers.arxiv_2404_07041.homCoeff_eq`) defines the entire analytic eigenfunction
     `Papers.arxiv_2404_07041.homEigenfn`, which solves eq. (7) for all $t \in \mathbb{R}$
     (`Papers.arxiv_2404_07041.homEigenfn_solves_eq7`), yields an actual $\lambda = 1$ eigenvector of
     `Papers.arxiv_2404_07041.volterraFunctionalCLM`
     (`Papers.arxiv_2404_07041.hasEigenvalue_one_example_CLM`), and is unique up to scalar multiples
     among continuous solutions on $[-T, T]$
     (`Papers.arxiv_2404_07041.eqOn_smul_homEigenfn_of_continuousOn`).

---

### 4. Inhomogeneous Recurrence for $b_i^*$ (line 229)

1. **Source location**: `templateArxiv.tex`, line 229:
   $$b_i^* = \left(\frac{2^i}{2^i - 1}\right) b_{i-1}, \quad i = 2, 3, \dots$$
2. **Note**: Line 229 omits the division by $i$ present in line 224
   ($(1 - (1/2)^i) b_i = b_{i-1}/i$). Without the $1/i$ factor, $b_2^*$ violates the $i = 2$
   relation $(1 - 1/2^2)b_2 = b_1/2$, and $b_i^* \ge 4/\ln 2 > 0$ for all $i \ge 1$, so the power
   series $\sum_{i=1}^\infty b_i^* t^i$ diverges for $|t| \ge 1$.
3. **Compiling Lean counterexample** (`Papers/arxiv_2404_07041/InhomogeneousExample.lean`):
   - `Papers.arxiv_2404_07041.paperInhomB_two_ne` proves
     `(1 - (1 / 2) ^ 2) * paperInhomB 2 ≠ paperInhomB 1 / 2`.
   - `Papers.arxiv_2404_07041.not_summable_paperInhomB_at_one` proves
     `¬ Summable (fun n ↦ paperInhomB n * (1 : ℝ) ^ n)`.
4. **Amended theorem** (`Papers/arxiv_2404_07041/InhomogeneousExample.lean`):
   - `Papers.arxiv_2404_07041.inhomB` (`inhomB n = (2 / Real.log 2) * homCoeff n`) satisfies
     `(1 - (1 / 2) ^ (n + 1)) * inhomB (n + 1) = inhomB n / (n + 1)`
     (`Papers.arxiv_2404_07041.one_sub_half_pow_mul_inhomB`) and defines an entire series
     `Papers.arxiv_2404_07041.inhomBSeries` (`Papers.arxiv_2404_07041.summable_inhomB_mul_pow`).

---

### 5. Inhomogeneous Coefficient $m_1$ (line 236)

1. **Source location**: `templateArxiv.tex`, line 236:
   $$m_1 = \left(-\ln 2 \cdot \frac{1}{2} b_1^* - \frac{2}{\ln 2}\right) / \left(1 - \frac{1}{2^1}\right).$$
2. **Note**: Equating the coefficient of $t^1$ between lines 231 and 232 includes $+t$
   (from $\int_0^t 1\,ds = t$) on the right-hand side, contributing $+1$ inside the numerator:
   $m_1 = (-\ln 2 \cdot \frac{1}{2} b_1 + 1 - \frac{2}{\ln 2})/(1 - 1/2) = -2 - \frac{4}{\ln 2}$.
   Omitting $+1$ gives $m_1 = -4 - \frac{4}{\ln 2}$, which propagates linearly through the recurrence
   as $-\mathrm{homCoeff}(n + 1)$ and shifts $\hat{x}(t)$ by $1 - \varphi_{\mathrm{hom}}(t)$, causing
   the resulting series to fail eq. (6) for every $t > 0$ with residual $-t$. (Line 237 also writes
   $b_i^*$ and $b_{i-1}^*$, and evaluating eq. (6) at $t = 0$ yields $x(0) = x(0) + 2$, so no
   everywhere-defined function satisfies eq. (6) at $t = 0$, as formalized in
   `Papers.arxiv_2404_07041.not_exists_sol_eq6_lambda_one_at_zero`.)
3. **Compiling Lean counterexample** (`Papers/arxiv_2404_07041/InhomogeneousExample.lean`):
   - `Papers.arxiv_2404_07041.paperInhomM_succ_sub_inhomM`,
     `Papers.arxiv_2404_07041.paperInhomXHat_eq`, and
     `Papers.arxiv_2404_07041.not_solves_eq6_paperInhomXHat` prove that using `paperInhomM1` makes
     `paperInhomXHat` fail `x t = ∫ s in 0..t, x s + x (t / 2) + 2` at every $t > 0$.
4. **Amended theorem** (`Papers/arxiv_2404_07041/InhomogeneousExample.lean`):
   - `Papers.arxiv_2404_07041.inhomM`
     (`Papers.arxiv_2404_07041.inhomM_one : inhomM 1 = -2 - 4 / Real.log 2`) converges globally
     (`Papers.arxiv_2404_07041.abs_inhomM_le`, `Papers.arxiv_2404_07041.summable_inhomM_mul_pow`),
     and `Papers.arxiv_2404_07041.inhomParticularSol` solves eq. (6) for every $t > 0$
     (`Papers.arxiv_2404_07041.inhomParticularSol_solves_eq6`), yielding the general solution
     `Papers.arxiv_2404_07041.generalSol_solves_eq6` and
     `Papers.arxiv_2404_07041.eqOn_generalSol_of_sub_continuousOn`.

---

### 6. Footnote Functional Equation Constant $B$ (line 250)

1. **Source location**: `templateArxiv.tex`, lines 248–250:
   for $x(t) = x(\alpha t) + 2$ with ansatz $x(t) = B \ln t$, the text prints $B = -2 / \ln t$.
2. **Note**: Substituting $x(t) = B \ln t$ into $B \ln t = B \ln(\alpha t) + 2 =
   B \ln \alpha + B \ln t + 2$ gives $B = -2 / \ln \alpha$ (a constant depending on $\alpha$),
   whereas $B(t) = -2 / \ln t$ yields $x(t) = -2$, which fails $-2 = -2 + 2$.
3. **Compiling Lean counterexample** (`Papers/arxiv_2404_07041/InhomogeneousExample.lean`):
   - `Papers.arxiv_2404_07041.not_solves_footnote_paper_B`: for $\alpha = 1/2$ and $t = 4$,
     $x(t) = (-2 / \ln t)\ln t$ satisfies `x 4 ≠ x ((1 / 2) * 4) + 2`.
4. **Amended theorem** (`Papers/arxiv_2404_07041/InhomogeneousExample.lean`):
   - `Papers.arxiv_2404_07041.footnote_log_sol`: for all $0 < \alpha < 1$ and $t > 0$,
     `(-2 / Real.log α) * Real.log t = (-2 / Real.log α) * Real.log (α * t) + 2`.

## Source & Attribution

- **Title**: *A note on spectral theory of integral-functional Volterra operators*
- **Author**: Denis Sidorov
- **Source**: [https://arxiv.org/abs/2404.07041](https://arxiv.org/abs/2404.07041) (`arXiv:2404.07041v1`, arXiv `math.DS`, publication date `2024-04-10`, staged source `templateArxiv.tex`)
- **Copyright**: Copyright © 2024 Denis Sidorov (retained under the Creative Commons Attribution 4.0 International license; the source preprint acknowledges support from the Ministry of Science and Higher Education of Russian Federation within project FZZS-2024-0003).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — canonical URL [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), legal code [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The source material and adapted formalization are provided without warranties of any kind (see Section 5 of the CC BY 4.0 Legal Code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2404_07041.lean`, `Papers/arxiv_2404_07041/*.lean`, and `Papers/arxiv_2404_07041/README.md`) is an AI-generated adaptation translating and formalizing the mathematical definitions, theorems, proofs, and worked examples of the preprint into Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Formalization Scope & Verification

- **Root umbrella**: [`Papers/arxiv_2404_07041.lean`](Papers/arxiv_2404_07041/) (`Papers.arxiv_2404_07041`)
- **Foundations reused**: `Mathlib` and `PaperLib.Analysis.IntegralEquation.Volterra.Resolvent`
- **Axiom & Completeness Status**: Every compiled mathematical definition, theorem, remark, and worked example in `templateArxiv.tex` is formalized under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), `0` errors, `0` warnings, `0` `sorry`s, and zero external theorem axioms.

## Mathematical Overview

1. **Integral-Functional Volterra Operator & Conventional Volterra Case ([`Defs.lean`](Papers/arxiv_2404_07041/Defs.lean))**:
   - Models the operator $(Ax)(t) = \int_0^t K(t,s) x(s)\,ds + a(t) x(\alpha t)$ directly as a bounded linear operator `Papers.arxiv_2404_07041.volterraFunctionalCLM` on the canonical Banach space `C(Set.Icc (-T) T, 𝕜)` for `[RCLike 𝕜]` (simultaneously covering $\mathbb{R}$ and $\mathbb{C}$), with operator-norm bound `norm_volterraFunctionalCLM_le` and Mathlib eigenspace equivalence `volterraFunctionalCLM_hasEigenvalue_iff`.
   - Proves the conventional Volterra spectral characterization (`a = 0`) using `PaperLib.Analysis.IntegralEquation.Volterra.Resolvent` on $[0, T]$ and reflected $[-T, 0]$: no nonzero scalar is an eigenvalue (`not_hasEigenvalue_volterraFunctionalCLM_zero_of_ne_zero`), every $\lambda \ne 0$ lies in `resolventSet 𝕜 A` (`mem_resolventSet_volterraFunctionalCLM_zero_of_ne_zero`), and `spectrum 𝕜 A = {0}` (`spectrum_volterraFunctionalCLM_zero_eq`).
   - Records the obstruction at $t = 0$ for everywhere-defined solutions of the inhomogeneous $\lambda = 1$ example (`not_exists_sol_eq6_lambda_one_at_zero`) and kernel-domain witnesses (`exists_mem_volterraWedge_not_le`, `volterraIntegral_ne_of_eqOn_lowerTriangle`).

2. **Weighted Bielecki Contraction & Main Spectral Theorem ([`WeightedContraction.lean`](Papers/arxiv_2404_07041/WeightedContraction.lean))**:
   - Formalizes the symmetric exponentially weighted Bielecki norm `Papers.arxiv_2404_07041.symmBieleckiNorm` on $[-T, T]$ and the sharp $\le q \|v\|_L$ contraction bound `symmBieleckiNorm_weightedContractionLinear_le` via exponential convexity.
   - Proves the main spectral theorem (`exists_eigenvector_asymptotic_volterraFunctionalCLM`, `hasEigenvalue_volterraFunctionalCLM`): under Conditions 1–2 on $[-T, T]$, every $\lambda_n = a(0)\alpha^n$ ($n \in \mathbb{N}$) is an eigenvalue of `volterraFunctionalCLM` with an eigenfunction $\varphi_n \in C([-T, T], \mathbb{k})$ satisfying $\varphi_n(t) \sim t^n$ as $t \to 0$. Solving the conjugated contraction on `BoundedContinuousFunction {t : Icc (-T) T // (t : ℝ) ≠ 0} 𝕜` avoids assuming continuity of $(a(t) - a(0))/(a(0)|t|^\varepsilon)$ at $0$ (shown false in general by `exists_cond1_cond2_discontinuous_quotient`) while recovering continuity of $\varphi_n$ on $[-T, T]$.
   - Proves the constant-coefficient remark (`hasEigenvalue_volterraFunctionalCLM_of_const`) and verifies joint hypothesis satisfiability on a non-constant kernel and coefficient (`main_theorem_nonconst_witness`).

3. **Homogeneous Example ([`HomogeneousExample.lean`](Papers/arxiv_2404_07041/HomogeneousExample.lean))**:
   - Constructs the repaired entire analytic eigenfunction `homEigenfn` (`homCoeff_eq`, `tendsto_homCoeff_ratio`, `continuous_homEigenfn`, `homEigenfn_solves_eq7`), connects it to `volterraFunctionalCLM` at $\lambda = 1$ (`hasEigenvalue_one_example_CLM`), proves uniqueness up to scalar multiples among continuous solutions (`eqOn_smul_homEigenfn_of_continuousOn`), and refutes the literal eq. (9) formula (`not_isSol_paperEq9Series`).

4. **Inhomogeneous Example & Footnote Equation ([`InhomogeneousExample.lean`](Papers/arxiv_2404_07041/InhomogeneousExample.lean))**:
   - Constructs the repaired logarithmic-analytic particular solution `inhomParticularSol` (`inhomB`, `inhomM`, `abs_inhomM_le`, `intervalIntegrable_inhomParticularSol`, `integral_inhomParticularSol`), proves it solves eq. (6) at $\lambda = 1$ for every $t > 0$ (`inhomParticularSol_solves_eq6`), proves the general solution characterization (`generalSol_solves_eq6`, `eqOn_generalSol_of_sub_continuousOn`), proves the repaired footnote logarithmic solution (`footnote_log_sol`), and provides compiling counterexamples for the three printed discrepancies (`not_summable_paperInhomB_at_one`, `not_solves_eq6_paperInhomXHat`, `not_solves_footnote_paper_B`).

## Source-to-Lean Correspondence

| Source Location (`templateArxiv.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Lines 79–89 (eq. (1)), operator $A$ | [`Defs.lean`](Papers/arxiv_2404_07041/Defs.lean) | `volterraWedge`, `volterraFunctionalApply`, `volterraFunctionalCLM`, `norm_volterraFunctionalCLM_le` |
| Lines 90–93, eigenvalue definition | [`Defs.lean`](Papers/arxiv_2404_07041/Defs.lean) | `volterraFunctionalCLM_hasEigenvalue_iff` |
| Lines 95–97, conventional Volterra case ($a \equiv 0$) | [`Defs.lean`](Papers/arxiv_2404_07041/Defs.lean) | `not_hasEigenvalue_volterraFunctionalCLM_zero_of_ne_zero`, `mem_resolventSet_volterraFunctionalCLM_zero_of_ne_zero`, `spectrum_volterraFunctionalCLM_zero_eq` |
| Lines 112–125, Conditions 1–2 & Main Theorem | [`WeightedContraction.lean`](Papers/arxiv_2404_07041/WeightedContraction.lean) | `exists_eigenvector_asymptotic_volterraFunctionalCLM`, `hasEigenvalue_volterraFunctionalCLM`, `main_theorem_nonconst_witness` |
| Lines 127–128, constant-$a$ Remark | [`WeightedContraction.lean`](Papers/arxiv_2404_07041/WeightedContraction.lean) | `hasEigenvalue_volterraFunctionalCLM_of_const` |
| Lines 130–168 (eq. (3)–(5)), Bielecki norm & contraction | [`WeightedContraction.lean`](Papers/arxiv_2404_07041/WeightedContraction.lean) | `symmBieleckiNorm`, `weightedContractionLinear`, `symmBieleckiNorm_weightedContractionLinear_le`, `exists_cond1_cond2_discontinuous_quotient` |
| Lines 173–205 (eq. (6)–(9)), homogeneous example | [`HomogeneousExample.lean`](Papers/arxiv_2404_07041/HomogeneousExample.lean) | `homCoeff`, `homCoeff_eq`, `tendsto_homCoeff_ratio`, `homEigenfn`, `homEigenfn_solves_eq7`, `hasEigenvalue_one_example_CLM`, `eqOn_smul_homEigenfn_of_continuousOn`, `not_isSol_paperEq9Series` |
| Lines 206–245 (eq. (6)), inhomogeneous & general solution | [`InhomogeneousExample.lean`](Papers/arxiv_2404_07041/InhomogeneousExample.lean) | `inhomB`, `inhomM`, `inhomParticularSol`, `inhomParticularSol_solves_eq6`, `generalSol_solves_eq6`, `eqOn_generalSol_of_sub_continuousOn`, `not_summable_paperInhomB_at_one`, `not_solves_eq6_paperInhomXHat` |
| Lines 246–250, footnote functional equation | [`InhomogeneousExample.lean`](Papers/arxiv_2404_07041/InhomogeneousExample.lean) | `footnote_log_sol`, `not_solves_footnote_paper_B` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `Papers/arxiv_2404_07041.lean` | 65 |
| `Papers/arxiv_2404_07041/Defs.lean` | 727 |
| `Papers/arxiv_2404_07041/WeightedContraction.lean` | 990 |
| `Papers/arxiv_2404_07041/HomogeneousExample.lean` | 776 |
| `Papers/arxiv_2404_07041/InhomogeneousExample.lean` | 986 |
