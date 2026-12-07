# Can One Hear the Full Nonlinearity of a PDE from Its Small Excitations? (`arXiv:2407.05215v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of the inverse linearization protocol,
worked examples, distributional $\delta$-well analysis, and autonomous second-order ODE
classification from Maxim Olshanii and Danshyl Boodhoo, *Can one hear the full nonlinearity of a
PDE from its small excitations?* (`arXiv:2407.05215v2`).

## Formalization Notes

The notes below record five formula and statement discrepancies found in the compiled LaTeX source of
Maxim Olshanii and Danshyl Boodhoo, *Can one hear the full nonlinearity of a PDE from its small
excitations?*, `arXiv:2407.05215v2` (`main_V02.tex`, published as
SciPost Phys. Core 8, 055 (2025)). Each item includes a compiling Lean counterexample on genuine
objects satisfying the paper's assumptions and the corresponding amended statement.

---

### 1. Sine-Gordon substitution formula (`main_V02.tex`, Section 4, lines 366–379, eq. `sin-Gordon Solution`)

- **Compiled statement (`arXiv:2407.05215v2`)**: For the $n = 1$ Pöschl–Teller kink
  $\bar{u}(x) = A(B + 2 \arctan(e^x))$, lines 369 and 376 define
  $$u(x) = \frac{A}{2}\sin\!\left(\frac{2\bar{u}(x)}{A} - 2B\right)$$
  and then write
  $$F(\bar{u}) = \frac{A}{2}\sin\!\left(\frac{2}{A}\bar{u} - 2B\right) = \sin(u),$$
  referring on line 379 to $\bar{u} \mapsto u$ as a linear change of variables yielding the
  sine-Gordon equation in $u$.
- **Note**: The definition of $u(x)$ on line 369 duplicates the formula for $F(\bar{u})$
  instead of the intended affine argument $u(x) = \frac{2}{A}\bar{u}(x) - 2B$. For $A = 2$,
  $B = 0$, the printed formula sets $u(x) = \sin(4\arctan(e^x))$, so $\sin(u(x)) = \sin(\sin(4\arctan(e^x))) \neq \sin(4\arctan(e^x))$ whenever $\sin(4\arctan(e^x)) \neq 0$.
- **Lean counterexample**: `Papers.arxiv_2407_05215.InverseLinearization.sineGordon_substitution_counterexample`
  in [`PoschlTeller.lean`](Papers/arxiv_2407_05215/PoschlTeller.lean) evaluates at $A = 2$, $B = 0$, $x = \log\sqrt{3}$
  (where $4\arctan(e^x) = 4\pi/3$ and $\sin(4\pi/3) = -\sqrt{3}/2 \neq 0$) and proves
  $\frac{A}{2}\sin(\frac{2}{A}\bar{u}(x) - 2B) \neq \sin(u_{\mathrm{paper}}(x))$.
- **Formalized statement**: `Papers.arxiv_2407_05215.InverseLinearization.sineGordon_general_AB` in
  [`PoschlTeller.lean`](Papers/arxiv_2407_05215/PoschlTeller.lean) proves that for every $A \neq 0$ and $B \in \mathbb{R}$,
  $\bar{u}''(x) = \frac{A}{2}\sin(\frac{2}{A}\bar{u}(x) - 2B)$, and the affine change of
  variables $u(x) = \frac{2}{A}\bar{u}(x) - 2B$ equals $4\arctan(e^x)$ and satisfies
  $u''(x) = \sin(u(x))$.

---

### 2. Affine transformation inverse and transformed nonlinearity (`main_V02.tex`, Section 4, lines 381–391, eq. `Invert A,B`)

- **Compiled statement (`arXiv:2407.05215v2`)**: Given a stationary solution $u'' = F(u)$ and the
  affine transformation $v(x) = A(u(x) + B)$, line 384 states the inverse relation
  $$u(x) = \frac{v(x) - B}{A}$$
  and line 390 states the transformed blank-Gordon equation
  $$v'' = \bar{F}(v) := A F\!\left(\frac{v(x) - B}{A}\right) + B.$$
- **Note**:
  1. Inverting $v = A(u + B)$ for $A \neq 0$ yields $u = v/A - B = (v - AB)/A$, not $(v - B)/A$
     when $A \neq 1$ and $B \neq 0$.
  2. Differentiating $v(x) = A(u(x) + B)$ twice kills the additive constant $AB$, giving
     $v''(x) = A u''(x) = A F(u(x)) = A F(v(x)/A - B)$ with no $+ B$ term.
- **Lean counterexamples**: Using the paper's own stationary $\phi^4$ kink $u(x) = \tanh(x)$
  solving $u'' = -2u + 2u^3$ (`Papers.arxiv_2407_05215.InverseLinearization.isStationaryBlankGordon_tanh`):
  - `Papers.arxiv_2407_05215.InverseLinearization.affine_inverse_formula_counterexample` in
    [`InverseLinearization.lean`](Papers/arxiv_2407_05215/InverseLinearization.lean) proves for $A = 2$, $B = 1$ that
    $u(0) = 0 \neq \frac{1}{2} = (v(0) - B)/A$.
  - `Papers.arxiv_2407_05215.InverseLinearization.affine_nonlinearity_formula_counterexample` (at $A = 1$, $B = 1$, where
    the inverse formula agrees) and
    `Papers.arxiv_2407_05215.InverseLinearization.affine_nonlinearity_formula_counterexample_scale` (at $A = 2$, $B = 1$)
    in [`InverseLinearization.lean`](Papers/arxiv_2407_05215/InverseLinearization.lean) prove that
    $v''(0) \neq A F((v(0) - B)/A) + B$ and $v''(0) \neq A F(v(0)/A - B) + B$.
- **Amended statements**: `Papers.arxiv_2407_05215.InverseLinearization.isStationaryBlankGordon_affine_iff` (for
  $v(x) = A(u(x) + B)$ with $\bar{F}(v) = A F(v/A - B)$) and
  `Papers.arxiv_2407_05215.InverseLinearization.isStationaryBlankGordon_affine_add_iff` (for $v(x) = A u(x) + B$ with
  $\bar{F}(v) = A F((v - B)/A)$) in [`InverseLinearization.lean`](Papers/arxiv_2407_05215/InverseLinearization.lean).

---

### 3. Table 1, Row 4 ($n = 4$ Pöschl–Teller): kink profile exponent (`main_V02.tex`, Section 4, line 416)

- **Compiled statement (`arXiv:2407.05215v2`)**: Row 4 of Table 1 ($V(x) = -20\,\mathrm{sech}^2(x)$,
  $E_0 = -16$, $A = \frac{3}{2}$, $B = -\frac{2}{3}$) lists the kink profile as
  $$\bar{u}_{\mathrm{table}}(x) = \frac{3}{2}\tanh(x) - \frac{1}{2}\tanh^2(x).$$
- **Note**: Integrating the ground state $\delta u_0(x) = \mathrm{sech}^4(x)$ gives
  $$\int_{-\infty}^x \mathrm{sech}^4(t)\,dt = \tanh(x) - \frac{1}{3}\tanh^3(x) + \frac{2}{3},$$
  so the protocol formula $\bar{u}(x) = A\bigl(B + \int_{-\infty}^x \delta u_0(t)\,dt\bigr)$ with
  $A = \frac{3}{2}$, $B = -\frac{2}{3}$ produces $\frac{3}{2}\tanh(x) - \frac{1}{2}\tanh^3(x)$
  (cubic term $\tanh^3$, not quadratic $\tanh^2$).
- **Lean counterexample**: `Papers.arxiv_2407_05215.InverseLinearization.poschlTeller4_table_kink_counterexample` in
  [`PoschlTeller.lean`](Papers/arxiv_2407_05215/PoschlTeller.lean) proves at $x = \mathrm{artanh}(\frac{1}{2})$
  that $\bar{u}_{\mathrm{table}}(x) = \frac{5}{8} \neq \frac{11}{16} = \frac{3}{2}\bigl(-\frac{2}{3} + \int_{-\infty}^x \mathrm{sech}^4(t)\,dt\bigr)$
  and $\bar{u}_{\mathrm{table}}'(x) \neq \frac{3}{2}\,\mathrm{sech}^4(x)$.
- **Formalized statement**: `Papers.arxiv_2407_05215.InverseLinearization.poschlTeller4Kink_eq_integral` and
  `Papers.arxiv_2407_05215.InverseLinearization.kinkProfile_poschlTeller4` in [`PoschlTeller.lean`](Papers/arxiv_2407_05215/PoschlTeller.lean)
  and [`Integration.lean`](Papers/arxiv_2407_05215/Integration.lean).

---

### 4. Table 1, Row 4 ($n = 4$ Pöschl–Teller): missing square in the nonlinearity (`main_V02.tex`, Section 4, line 416)

- **Compiled statement (`arXiv:2407.05215v2`)**: Row 4 of Table 1 lists the revealed nonlinearity
  for $V(x) = -20\,\mathrm{sech}^2(x)$ as
  $$F_{\mathrm{table}}(u) = -12\varphi(u)\bigl(1 - 4\varphi^2(u)\bigr), \qquad
  \varphi(u) \equiv \sin\!\left(\frac{\arcsin(u)}{3}\right).$$
- **Note**: For the kink $\bar{u}(x) = \frac{3}{2}\tanh(x) - \frac{1}{2}\tanh^3(x)$, the
  triple-angle identity gives $\tanh(x) = 2\varphi(\bar{u}(x))$ and
  $\mathrm{sech}^2(x) = 1 - 4\varphi^2(\bar{u}(x))$. Differentiating
  $\bar{u}'(x) = \frac{3}{2}\,\mathrm{sech}^4(x)$ yields
  $$\bar{u}''(x) = -6\tanh(x)\,\mathrm{sech}^4(x)
    = -12\varphi(\bar{u}(x))\bigl(1 - 4\varphi^2(\bar{u}(x))\bigr)^2,$$
  so the factor $(1 - 4\varphi^2(u))$ must be squared. Without the square, $F_{\mathrm{table}}$
  satisfies neither $\bar{u}'' = F_{\mathrm{table}}(\bar{u})$ nor
  $F_{\mathrm{table}}'(\bar{u}(x)) = V(x) - E_0 = 16 - 20\,\mathrm{sech}^2(x)$.
- **Lean counterexample**: `Papers.arxiv_2407_05215.InverseLinearization.poschlTeller4_table_nonlinearity_counterexample`
  in [`PoschlTeller.lean`](Papers/arxiv_2407_05215/PoschlTeller.lean) proves at $x = \mathrm{artanh}(\frac{1}{2})$
  that $\bar{u}_4''(x) = -\frac{27}{16} \neq -\frac{9}{4} = F_{\mathrm{table}}(\bar{u}_4(x))$ and
  $F_{\mathrm{table}}'(\bar{u}_4(x)) = -\frac{4}{3} \neq 1 = V_4(x) - (-16)$.
- **Amended statements**: `Papers.arxiv_2407_05215.InverseLinearization.poschlTeller4_blankGordon`,
  `Papers.arxiv_2407_05215.InverseLinearization.hasDerivAt_poschlTeller4Nonlinearity`, and
  `Papers.arxiv_2407_05215.InverseLinearization.poschlTeller4_protocol_main` in [`PoschlTeller.lean`](Papers/arxiv_2407_05215/PoschlTeller.lean)
  and [`Integration.lean`](Papers/arxiv_2407_05215/Integration.lean) establish the identities for
  $F_4(u) = -12\varphi(u)(1 - 4\varphi^2(u))^2$.

---

### 5. Monotonicity of the $E = 0$ kink for the $n = 1$ Pöschl–Teller potential (`main_V02.tex`, Section 5, lines 441 and 452–454)

- **Compiled statement (`arXiv:2407.05215v2`)**: Section 5 states: *"For $V(x)$ supporting a
  single bound state or no bound states at all, the $E = 0$ eigenstate can be chosen to be
  monotonic, leading to a monotonic $\bar{u}(x)$."* As an example, lines 452–454 cite the $E = 0$
  eigenstate of the $n = 1$ Pöschl–Teller potential $V(x) = -2\,\mathrm{sech}^2(x)$ (which
  supports a single bound state at $E_0 = -1$), stating that it produces the Liouville equation,
  whose kink solitons grow linearly as $x \to \pm\infty$.
- **Note**: While the $E = 0$ eigenstate $\psi(x) = -2\tanh(x)$ of $V(x) = -2\,\mathrm{sech}^2(x)$
  is itself strictly monotonic and its antiderivative $\bar{u}(x) = -2\log(\cosh(x))$ indeed
  solves the Liouville equation $\bar{u}'' = -2e^{\bar{u}}$ with linear asymptotics
  $\bar{u}(x) + 2|x| \to 2\log 2$ as $|x| \to \infty$ and linearization $F'(\bar{u}(x)) = V(x)$,
  the resulting kink $\bar{u}(x)$ is **spatially even with a single global maximum at $x = 0$**
  (Case 2 of the paper's classification), not monotonic. More generally, because
  $V(x) = -2\,\mathrm{sech}^2(x)$ admits the positive bound state $\mathrm{sech}(x)$ at
  $E_0 = -1 < 0$, every nonzero solution of $-\psi'' - 2\,\mathrm{sech}^2(x)\psi = 0$
  (explicitly $\psi(x) = c_1\tanh(x) + c_2(x\tanh(x) - 1)$) changes sign on $\mathbb{R}$, so no
  non-constant antiderivative $\bar{u}$ of any $E = 0$ eigenstate of $V_1$ can be monotonic.
- **Lean counterexample**: `Papers.arxiv_2407_05215.InverseLinearization.not_monotone_antiderivative_poschlTeller1_zero_energy`
  in [`PoschlTeller.lean`](Papers/arxiv_2407_05215/PoschlTeller.lean) proves that any $C^2$ monotone or antitone function
  $\bar{u} \colon \mathbb{R} \to \mathbb{R}$ whose derivative solves
  $-\psi'' - 2\,\mathrm{sech}^2(x)\psi = 0$ must be constant.
- **Positive formalization of the Liouville example**: `Papers.arxiv_2407_05215.InverseLinearization.liouville_schrodinger_zero_energy`,
  `Papers.arxiv_2407_05215.InverseLinearization.liouville_blankGordon`, `Papers.arxiv_2407_05215.InverseLinearization.liouville_deriv_nonlinearity`,
  `Papers.arxiv_2407_05215.InverseLinearization.liouvilleKink_linear_asymptotics`, and `Papers.arxiv_2407_05215.InverseLinearization.liouville_goldstone`
  in [`PoschlTeller.lean`](Papers/arxiv_2407_05215/PoschlTeller.lean) and [`Integration.lean`](Papers/arxiv_2407_05215/Integration.lean) establish
  all valid properties of the $E = 0$ Liouville kink $\bar{u}(x) = -2\log(\cosh(x))$ as a Case 2
  instance.

## Source & Attribution

- **Title**: Can one hear the full nonlinearity of a PDE from its small excitations?
- **Authors**: Maxim Olshanii and Danshyl Boodhoo
- **Copyright**: Copyright © 2024–2025 Maxim Olshanii and Danshyl Boodhoo (retained by the
  authors under the source license; the preprint carries the placeholder notice "Copyright
  attribution to authors").
- **Source**: [https://arxiv.org/abs/2407.05215v2](https://arxiv.org/abs/2407.05215v2)
  (`arXiv:2407.05215v2`, `main_V02.tex`; published in
  *SciPost Phys. Core* **8**, 055 (2025), DOI:
  [10.21468/SciPostPhysCore.8.3.055](https://doi.org/10.21468/SciPostPhysCore.8.3.055)).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (full legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The original work is offered as-is and as-available without
  warranties of any kind, as set out in Section 5 of CC BY 4.0
  ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2407_05215.lean`,
  `Papers/arxiv_2407_05215/*.lean`, and `README.md`) is an AI-generated adaptation
  translating and formally verifying the mathematical definitions, statements, and proofs of the
  preprint in Lean 4, with five formula/statement discrepancies documented and repaired in
  `## Formalization Notes`. No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Scope

- **Scope**: Formalizes all mathematical results in the compiled source `main_V02.tex`
  (Sections 2–5, including the inverse linearization protocol, first-order PDE linearization,
  translational Goldstone mode, dynamical instability remark, affine covariance, all six rows of
  Table 1 including the distributional Dirac $\delta$-well / sawtooth-Gordon equation and the
  harmonic oscillator / inverse error function example, the $n = 1$, $E = 0$ Liouville example,
  the exhaustive three-case classification of stationary solutions of $\bar{u}'' = F(\bar{u})$,
  and the Case 2 $n = 2$ Pöschl–Teller first excited state example).
- **Discrepancies noted**: Five formula/statement discrepancies in `arXiv:2407.05215v2` are
  recorded with compiling Lean counterexamples and amended theorems in `## Formalization Notes`.

## Module Structure

Umbrella module: [`Papers/arxiv_2407_05215.lean`](Papers/arxiv_2407_05215/)
(`Papers.arxiv_2407_05215`, all declarations in `namespace Papers.arxiv_2407_05215.InverseLinearization`).

| Module | Source section (`main_V02.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2407_05215/InverseLinearization.lean`](Papers/arxiv_2407_05215/InverseLinearization.lean) | Sections 2–3, Section 4 (affine covariance), Section 5 (instability remark) | `IsSchrodingerEigenstate`, `IsStationaryBlankGordon`, `IsBlankGordonSol`, `IsLinearizedEigenmode`, `linearization_first_order_iff`, `isLinearizedEigenmode_deriv_of_stationary`, `exists_exponentially_growing_mode_of_lt`, `kinkProfile`, `kinkInv`, `reconstructedNonlinearity`, `isStationaryBlankGordon_kinkProfile`, `hasDerivAt_reconstructedNonlinearity`, `isLinearizedEigenmode_reconstructedNonlinearity_iff`, `isStationaryBlankGordon_affine_iff`, `affine_inverse_formula_counterexample`, `affine_nonlinearity_formula_counterexample` |
| [`Papers/arxiv_2407_05215/PoschlTeller.lean`](Papers/arxiv_2407_05215/PoschlTeller.lean) | Section 4 (Table 1 Rows 1–4, sine-Gordon substitution), Section 5 ($n = 1$, $E = 0$ Liouville) | `sech`, `poschlTellerPotential`, `schrodinger_poschlTeller_sech_pow`, `sineGordon_blankGordon`, `sineGordon_general_AB`, `sineGordon_substitution_counterexample`, `phi4_blankGordon`, `poschlTeller3_blankGordon`, `poschlTeller4_blankGordon`, `hasDerivAt_poschlTeller4Nonlinearity`, `poschlTeller4_table_kink_counterexample`, `poschlTeller4_table_nonlinearity_counterexample`, `liouville_blankGordon`, `liouvilleKink_linear_asymptotics`, `not_monotone_antiderivative_poschlTeller1_zero_energy` |
| [`Papers/arxiv_2407_05215/SingularAndGaussian.lean`](Papers/arxiv_2407_05215/SingularAndGaussian.lean) | Section 4 (Table 1 Rows 5–6: $\delta$-well / sawtooth-Gordon and harmonic oscillator) | `harmonicGroundState`, `schrodinger_harmonicOscillator`, `harmonic_kink_eq_erf`, `harmonicNonlinearity`, `harmonic_blankGordon`, `hasDerivAt_harmonicNonlinearity_erf`, `deltaWellGroundState`, `sawtoothKink`, `sawtoothNonlinearity`, `deltaWell_kink_eq_sawtoothKink`, `distributional_schrodinger_deltaWell`, `distributional_blankGordon_sawtooth`, `distributional_deriv_sawtoothNonlinearity`, `distributional_deriv_sawtoothNonlinearity_comp` |
| [`Papers/arxiv_2407_05215/Classification.lean`](Papers/arxiv_2407_05215/Classification.lean) | Section 5 (three-case ODE classification of $\bar{u}'' = F(\bar{u})$, $n = 2$ first excited state) | `secondOrder_ode_unique`, `even_about_of_deriv_eq_zero`, `periodic_abs_of_two_deriv_eq_zero`, `IsCase1Monotonic`, `IsCase2SingleExtremum`, `IsCase3Periodic`, `blankGordon_three_case_classification`, `blankGordon_three_case_classification_contDiff`, `blankGordon_three_cases_mutually_exclusive`, `tanhKink_case1`, `poschlTeller2_excited_case2`, `cosineWave_case3` |
| [`Papers/arxiv_2407_05215/Integration.lean`](Papers/arxiv_2407_05215/Integration.lean) | Sections 2–5 (instantiating the general protocol on all Table 1 and Section 5 examples) | `sineGordon_protocol_main`, `phi4_protocol_main`, `poschlTeller3_protocol_main`, `poschlTeller4_protocol_main`, `kinkProfile_deltaWell`, `harmonic_protocol_main`, `poschlTeller2_excited_goldstone`, `liouville_goldstone` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib
lake exe axioms --module Papers.arxiv_2407_05215
```
