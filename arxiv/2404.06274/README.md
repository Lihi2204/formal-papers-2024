# Formalization of `arXiv:2404.06274` — *Blow-up of classical solutions of quasilinear wave equations in one space dimension*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Source Paper**: Yuki Haruyama and Hiroyuki Takamura, *Blow-up of classical solutions of
quasilinear wave equations in one space dimension* (`main.tex`,
*Nonlinear Analysis, RWA*, 81 (2025), Paper No. 104212, CC BY 4.0).  
**arXiv Record**: `arXiv:2404.06274v2` (updated 2024-09-03).  
**Umbrella Target**: `Papers.arxiv_2404_06274` (`Papers/arxiv_2404_06274.lean`).  
**Axiom Footprint**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound` only);
zero `sorry`, `admit`, `axiom`, or `native_decide`, zero external pillar axioms, and zero open
conjecture hypotheses.

## Formalization Notes

The notes below record three minor proof-step discrepancies in the compiled LaTeX source
`main.tex` (`arXiv:2404.06274v2`; *Nonlinear Analysis, RWA*, 81
(2025), Paper No. 104212). Each item occurs inside the Section 3 iteration calculation and is
formally witnessed and repaired in `Papers/arxiv_2404_06274/IterationLemma.lean`; none affects the
truth of Theorem 2.1, Theorem 2.2, or Remark 2.1.

### 1. Reversed inequality in the coefficient recurrence (`main.tex`, Section 3, line 490)

1. **Exact Source Location**: `main.tex`, Section 3, lines
   486–495:
   > *"Hence Eq. (3.14) is true for all $j\in\mathbf{N}$ if the sequence $\{C_j\}, \{a_j\},
   > \{b_j\}\ (j\in \mathbf{N})$ satisfy*
   > $$C_{j+1} \ge \frac{D C_j^p}{(p a_j + 2)^2}, \quad C_1 = B.$$"

2. **Note**: Advancing the inductive lower bound Eq. (3.14)
   $$H(t) \ge C_j (t - \sigma_1)^{a_j} t^{(1 - 2p)b_j}$$
   from the integral estimate on line 483 requires the upper bound
   $C_{j+1} \le D C_j^p / (p a_j + 2)^2$. Conversely, lines 503–515 use the lower bound
   $C_{j+1} \ge D C_j^p / a_{j+1}^2 = D C_j^p / (p a_j + 2)^2$ to bound $C_j$ below by an
   exponential. Imposing only the `≥` inequality at line 490 leaves $C_{j+1}$ unbounded above, so
   Eq. (3.14) can fail even when $H$ satisfies every hypothesis of Eq. (3.10) and
   Eq. (3.13).

3. **Machine-Checked Counterexample**: `Papers.arxiv_2404_06274.iterCoeff_ge_counterexample`
   (`Papers/arxiv_2404_06274/IterationLemma.lean`) exhibits the explicit smooth convex function
   $H(t) = t^2$ on $[0, 2)$ satisfying $H(0) = H'(0) = 0$, $H, H'' \ge 0$, $H(t) \ge t^2$ on
   $[1, 2)$, and $H''(t) \ge t^{1 - 2p} H(t)^p$ on $(1, 2)$ with $(p, \sigma_1, D, K, \varepsilon) =
   (2, 1, 1, 2, 1)$, together with the $0$-indexed sequence $C(0) = 1$, $C(k) = 100^{2^k}$
   ($k \ge 1$) satisfying $C(k + 1) \ge D\, C(k)^p / (p a_k + 2)^2$ for every $k \in \mathbb{N}$,
   for which Eq. (3.14) fails at $k = 1$ (corresponding to $j = 2$ in the paper's
   $1$-based indexing) and $t = 3/2$.

4. **Formalized statement**: Defining $C_j$ by recursive **equality**
   $C_{j+1} := D C_j^p / (p a_j + 2)^2$ (`Papers.arxiv_2404_06274.iterCoeff`) satisfies both directions
   simultaneously (`Papers.arxiv_2404_06274.iteration_step_bound` and `Papers.arxiv_2404_06274.exp_le_iterCoeff`).

### 2. Omitted index shift in the iteration series $E$ (`main.tex`, Section 3, line 522)

1. **Exact Source Location**: `main.tex`, Section 3, line 522:
   > $$E := \sum_{i=1}^\infty \frac{1}{p^i} \left(\log p^{2i} + \left|\log \frac{D(p-1)^2}{4}\right|\right) < \infty.$$

2. **Note**: Line 513 correctly accumulates the exponent $2(i+1)$ inside
   $\log p^{2(i+1)}$ for $i = 1, \dots, j$. When factoring out $p^j$ to form the convergent series
   $E$, line 522 drops the $+1$ shift from $p^{2(i+1)}$ to $p^{2i}$, underestimating the true series
   by $\sum_{i=1}^\infty 2 p^{-i} \log p = \frac{2 \log p}{p - 1}$.

3. **Machine-Checked Counterexample**: `Papers.arxiv_2404_06274.paper_iterSeries_counterexample` and
   `Papers.arxiv_2404_06274.paper_iterSeries_iterCoeff_counterexample`
   (`Papers/arxiv_2404_06274/IterationLemma.lean`) prove for $(p, D) = (2, 1)$ that the line-522
   series equals $6 \log 2$ (`paperIterSeries_two_one`), whereas the shifted series equals
   $8 \log 2$ (`repairedIterSeries_two_one`), and for every $B > 0$ both `exactIterCoeff 2 1 B 4`
   and `iterCoeff 2 1 B 4` are strictly smaller than $\exp(2^4(\log B - 6\log 2))$.

4. **Formalized statement**: Replacing `paperIterSeries` with the shifted series
   `Papers.arxiv_2404_06274.repairedIterSeries` (satisfying
   `repairedIterSeries_eq_paperIterSeries_add`) establishes `Papers.arxiv_2404_06274.exp_le_iterCoeff`
   for all $p > 1$, $D > 0$, $B > 0$, and $k \in \mathbb{N}$, leaving Theorem 2.1 intact with the
   `ε`-independent constant adjusted by a factor of $p^2$.

### 3. Treating the exponential lower bound as a definition of $C_j$ (`main.tex`, Section 3, line 518)

1. **Exact Source Location**: `main.tex`, Section 3, lines
   517–519:
   > *"Therefore $C_j$ should be defined by*
   > $$C_j := \exp\bigl\{p^{j-1}(\log B - E)\bigr\}.$$"

2. **Note**: While $\exp(p^{j-1}(\log B - E))$ is a valid *lower bound* for the
   recursively defined sequence $C_j$, defining $C_j$ directly by this exponential expression
   violates the inductive step inequality $C_{j+1} \le D C_j^p / (p a_j + 2)^2$ needed to advance
   Eq. (3.14) whenever $D < (p a_0 + 2)^2$, because the ratio of the left-hand side to the
   right-hand side simplifies to $(p a_0 + 2)^2 / D > 1$.

3. **Machine-Checked Counterexample**: `Papers.arxiv_2404_06274.exp_iterCoeff_step_counterexample`
   (`Papers/arxiv_2404_06274/IterationLemma.lean`) proves at $(p, D, B) = (2, 1, 1)$ (using
   `repairedIterSeries 2 1 = 8 \log 2` and 0-indexed Lean indices $0, 1$, corresponding to
   $j = 1, 2$ in `main.tex`, where `iterExpA 2 0 = 2`) that $C_1 = 2^{-16}$ whereas
   $D C_0^2 / (2 a_0 + 2)^2 = 2^{-16}/36$, directly refuting the step inequality
   $C_1 \le D C_0^2 / (2 a_0 + 2)^2$.

4. **Formalized statement**: Define the sequence recursively via `Papers.arxiv_2404_06274.iterCoeff` and
   prove $\exp(p^k(\log B - E)) \le C_k$ as the theorem `Papers.arxiv_2404_06274.exp_le_iterCoeff`.

## Source & Attribution

- **Title**: *Blow-up of classical solutions of quasilinear wave equations in one space dimension*
- **Author(s)**: Yuki Haruyama, Hiroyuki Takamura
- **Copyright**: Copyright © 2024 Yuki Haruyama, Hiroyuki Takamura (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.06274v2 (`arXiv:2404.06274v2`); DOI: https://doi.org/10.1016/j.nonrwa.2024.104212; Nonlinear Analysis, RWA, 81 (2025), Paper No.104212
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Highlights

This formalization covers all formal mathematical content in Sections 1–4 of `main.tex`
(Section 5 consists of informal discussion of open future directions):

- **Classical Solutions, Scaling, and Energy–Flux Finite Propagation Speed (`WavePrelims.lean`)**:
  Formalizes $C^2$ solutions on $\mathbb{R} \times [0, T)$ and $\mathbb{R} \times [0, T]$ for both
  the space-derivative equation
  $$v_{tt} - v_{xx} = A |v_x|^{p-2} v_x v_{xx}$$
  (`IsSpaceDerivWaveSolOn`, `IsSpaceDerivWaveSolOnIcc`) and the time-derivative equation
  $$v_{tt} - v_{xx} = A |v_t|^{p-2} v_t v_{tt}$$
  (`IsTimeDerivWaveSolOn`, `IsTimeDerivWaveSolOnIcc`), establishes exact scaling to $A = p$ for
  $p > 1$, proves global differentiability of $r \mapsto |r|^p$ at $r = 0$ even for $1 < p < 2$
  (`hasDerivAt_abs_rpow`), constructs the quasilinear energy–flux pairs (`spaceFlux`,
  `spaceEnergyPot`, `timeEnergyPot`), and proves backward-cone finite propagation speed
  (`eq_zero_of_abs_gt` on both `[0, T)` and `[0, T]`).
- **Inhomogeneous 1D Wave Duhamel Reduction (`SpaceAntideriv.lean`, `PaperLib.Analysis.Wave.Duhamel`)**:
  Constructs the spatial antiderivative $u(x, t) = \int_{-\infty}^x v(y, t)\,dy$
  (`spaceAntideriv`), proves joint $C^2$ regularity up to $t = 0$ (`contDiffOn_spaceAntideriv`),
  derives the inhomogeneous wave equation $u_{tt} - u_{xx} = |v_x|^p$, and applies the reusable
  1D Duhamel representation (`TauCeti.PDE.eq_dAlembert_add_waveDuhamel_of_Ico`) to obtain
  `spaceAntideriv_eq_dAlembert_add_waveDuhamel` and nonnegativity `spaceAntideriv_nonneg`.
- **Rammaha Weighted Functional and Fubini Cone Estimate (`RammahaFunctional.lean`)**:
  Defines Rammaha's functional $H(t)$ (`rammahaFunctional`), its first two derivatives $H'(t)$ and
  $H''(t)$ (`rammahaFunctional_calculus`), its Duhamel decomposition
  (`rammahaFunctionalDeriv2_eq_dAlembert_add_rammahaDuhamel`), and the Fubini cone-switching
  lower bound (`rammahaDuhamelTerm_lower_bound`, `rammahaFunctionalDeriv2_lower_bound`).
- **ODE Iteration and Space-Derivative Blow-Up (`IterationLemma.lean`, `SpaceDerivBlowup.lean`)**:
  Establishes the iteration frame (`iteration_frame`), step recurrence (`iteration_step_bound`),
  exponential lower bound (`exp_le_iterCoeff`), and finite-time blow-up
  (`not_exists_blowup_functional_of_le`), then pairs them with double integration by parts
  (`rammahaFunctional_ibp`) and 2D Hölder's inequality (`rammahaFunctional_odi`) under spatial
  translation (`IsSpaceDerivWaveSolOn.shift`) to prove Theorem 2.1 in both
  positivity regimes $f \not\equiv 0$ and $g \not\equiv 0$
  (`not_exists_spaceDerivWaveSolOn_of_blowup`, `not_exists_spaceDerivWaveSolOnIcc_of_blowup`).
- **Time-Derivative Blow-Up (`TimeDerivBlowup.lean`)**:
  Constructs the time antiderivative $u(x, t) = \int_0^t v(x, s)\,ds$ (`timeAntideriv`), proves
  joint $C^2$ regularity up to $t = 0$ (`contDiffOn_timeAntideriv`), establishes its inhomogeneous
  Duhamel representation (`timeAntideriv_eq_dAlembert_add_waveDuhamel`), proves triangular
  Duhamel bounds along $t = x + \sigma$ (`waveDuhamel_triangle_le`,
  `waveDuhamel_lower_left_triangle_le`, `timeAntideriv_diag_abs_rpow_le`), and closes Theorem 2.2
  via superlinear Volterra power comparison
  (`blowup_volterra_power_bound`, `not_exists_timeDerivWaveSolOn_of_blowup`).
- **Extended-Real Lifespans and Intended-Domain Non-Vacuity (`Lifespan.lean`)**:
  Closes Theorem 2.2 on `[0, T]` (`not_exists_timeDerivWaveSolOnIcc_of_blowup`), defines maximal
  existence times in $\mathbb{R}_{\ge 0}^\infty$ (`spaceDerivLifespan`, `spaceDerivLifespanIcc`,
  `timeDerivLifespan`, `timeDerivLifespanIcc`), proves Remark 2.1 upper bounds
  $T(\varepsilon) \le C \varepsilon^{-(p - 1)}$ (`spaceDerivLifespan_le`,
  `spaceDerivLifespanIcc_le`, `timeDerivLifespan_le`, `timeDerivLifespanIcc_le`), verifies `⊤`
  values on the explicit $p = 2$ polynomial benchmarks (`spaceDerivWaveBenchmark`,
  `timeDerivWaveBenchmark`), and checks joint satisfiability on compactly supported bump data
  (`unitBumpData`) in both positivity regimes.

## Module Architecture

| Module | Role & Source Coverage |
|:--- |:--- |
| `WavePrelims.lean` | Solution predicates on `[0, T)` and `[0, T]`, `A = p` scaling, exact energy–flux derivatives (`hasDerivAt_abs_rpow`), backward-cone finite propagation speed (Eq. (3.1)), $p = 2$ global polynomial benchmarks, and `unitBumpData`. |
| `SpaceAntideriv.lean` | Spatial translation invariance (`.shift`), closed light-cone vanishing, spatial antiderivative Eq. (3.2) (`spaceAntideriv`), $C^2$ regularity up to $t = 0$, inhomogeneous wave PDE, and Duhamel formula Eq. (3.4). |
| `RammahaFunctional.lean` | Rammaha weighted functional Eq. (3.6), first/second time derivatives (`rammahaFunctional_calculus`), Duhamel decomposition Eq. (3.7), and Fubini cone estimate Eq. (3.12). |
| `IterationLemma.lean` | Recursive iteration coefficients (`iterCoeff`, `repairedIterSeries`), exponential bound (`exp_le_iterCoeff`), ODE iteration frame (Eq. (3.15), Eq. (3.14), Eq. (3.16)), critical blow-up (Eq. (3.17), Eq. (3.18)), and Section 3 proof-step witnesses. |
| `SpaceDerivBlowup.lean` | Double integration by parts (`rammahaFunctional_ibp`), 2D Hölder ODE Eq. (3.13) (`rammahaFunctional_odi`), shifted base-step estimates (`f \not\equiv 0` and `g \not\equiv 0`), and Theorem 2.1. |
| `TimeDerivBlowup.lean` | Time antiderivative Eq. (4.1) (`timeAntideriv`), $C^2$ regularity up to $t = 0$, Duhamel formula Eq. (4.4), triangular bounds (Eq. (4.7)), diagonal IBP + Hölder Eq. (4.8), Volterra comparison Eq. (4.9), and `[0, T)` Theorem 2.2. |
| `Lifespan.lean` | `[0, T]` Theorem 2.2 (`not_exists_timeDerivWaveSolOnIcc_of_blowup`), `ℝ≥0∞` lifespans, Remark 2.1 upper bounds `T(ε) ≤ C ε^{-(p - 1)}`, global benchmark `= ⊤` checks, and `(unitBumpData, 0)` / `(0, unitBumpData)` non-vacuity checks. |
