# Casimir Energy of Hyperbolic Elements (`arXiv:2402.04107v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below concern compiled statements in `main.tex` (`arXiv:2402.04107v1`) that require correction under the paper's own standing assumptions. Each discrepancy is accompanied by a compiling Lean 4 counterexample and its repaired formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Section 3 (`main.tex`, line 2410): Sign of the exponent in the trace-power identity

- **Source statement**: In the discussion comparing Cartier–Voros's square-root kernel with the heat kernel (§3, `main.tex` line 2410), the paper writes:
  $$\mathrm{Tr}\,A^{-s} = \mathrm{Tr}\,\big(A^{1/2}\big)^{2s}.$$
- **Discrepancy & Counterexample**: The exponent on the right-hand side is missing a minus sign (`-2s`, not `2s`). On the positive-definite $2 \times 2$ diagonal matrix $A = \mathrm{diag}(4, 9)$ at $s = 1$,
  $$\mathrm{Tr}(A^{-1}) = \frac{1}{4} + \frac{1}{9} = \frac{13}{36} \ne 13 = (\sqrt{4})^2 + (\sqrt{9})^2 = \mathrm{Tr}\big((A^{1/2})^2\big).$$
  This counterexample is formalized both on eigenvalues (`Papers.arxiv_2402_04107.exists_pos_eigenvalues_trace_rpow_neg_ne_sqrt_rpow_two_mul`) and directly on positive-definite real matrices (`Papers.arxiv_2402_04107.exists_posDef_trace_rpow_neg_ne_sqrt_rpow_two_mul`) in [`IdentityZeta.lean`](Papers/arxiv_2402_04107/IdentityZeta.lean).
- **Formalization**: The identity holds with exponent `-2s`: $\mathrm{Tr}\,A^{-s} = \mathrm{Tr}\,(A^{1/2})^{-2s}$, proved on positive eigenvalues (`trace_rpow_neg_eq_sqrt_rpow_neg_two_mul`) and on arbitrary positive-definite matrices (`posDef_trace_rpow_neg_eq_sqrt_rpow_neg_two_mul`).

### 2. Section 4, eq. `(ser)` (`main.tex`, lines 2466–2471): Finite-$J$ tail substitution written as equality

- **Source statement**: In §4, eq. `(ser)`, replacing the true length sequence $l(j)$ by the asymptotic approximation $L(j) = \log j + \log\log j$ for $j \ge J + 1$ ($J = 50$) is written with exact equality `=`.
- **Discrepancy & Counterexample**: Whenever $l(j) \ne L(j)$ on $j \ge J + 1$, replacing $l(j)$ by $L(j)$ at finite cutoff $J$ strictly shifts the convergent tail sums for modes $m \ge 1$. For the explicit decreasing sequence `exampleLength j = L(j) + 1/j` ($j \ge 2$) at $s = -1/2$, $m = 1$, and $J = 50$, both tails converge and differ strictly (`tsum_polylogPathTerm_exampleLength_lt_asymptotic` and `sum_Icc_add_tsum_exampleLength_ne_asymptotic` in [`AsymptoticSeries.lean`](Papers/arxiv_2402_04107/AsymptoticSeries.lean)).
- **Formalization**: The substitution is asymptotically valid as $J \to \infty$: whenever $1 \le m$ and $l(j) - L(j) \to 0$, the ratio of the $l(j)$ tail sum to the $L(j)$ tail sum tends to $1$ (`tendsto_tsum_polylogPathTerm_div_asymptoticPolylogTerm`).

### 3. Section 5, eq. `(candv)` (`main.tex`, lines 2489–2493): Exponent $\kappa^{2s}$ in the Cartier–Voros integral

- **Source statement**: Section 5 displays the Cartier–Voros contour formula (`eq. (candv)`, `main.tex` line 2489) as
  $$Z_X(s, -1/4) = \frac{1-g}{\cos \pi s}\,\zeta_{S^2}(s, 1/4) + \frac{\sin \pi s}{\pi}\int_0^\infty \kappa^{2s}\,d\log\zeta_X(\kappa + 1/2 - i0),$$
  stated to converge for $\mathrm{Re}(s) < 0$.
- **Discrepancy & Counterexamples**: The integrand factor $\kappa^{2s}$ has the opposite sign in the exponent from what Mellin inversion requires ($\kappa^{-2s}$). Under the literal $\kappa^{2s}$ integrand (`cartierVorosLiteralTerm` in [`CartierVoros.lean`](Papers/arxiv_2402_04107/CartierVoros.lean)):
  1. **Divergence at the Casimir point ($s = -1/2$, inside $\mathrm{Re}(s) < 0$)**: Since $\kappa^{2(-1/2)} = \kappa^{-1}$, the integrand behaves as $c\,\kappa^{-1}$ ($c > 0$) near $\kappa = 0^+$ and fails to be integrable on $(0, \infty)$ for every geodesic length $l > 0$ and multiple $k \in \mathbb{N}$ (`not_integrableOn_cartierVorosLiteralTerm_neg_half`).
  2. **Incorrect value where convergent ($s = -1/4$)**: Even where $\kappa^{2(-1/4)} = \kappa^{-1/2}$ is integrable on $(0, \infty)$, at $l = 4$ and $k = 0$ the literal integral scales as $l^{1/2}$ with a mismatched Gamma factor and strictly differs from the corresponding `(hypzet2)` summand (`cartierVorosLiteralTerm_neg_fourth_ne_hypzet`).
- **Formalization**: Replacing $\kappa^{2s}$ by $\kappa^{-2s}$ (`cartierVorosIntegrandTerm` / `cartierVorosSingleGeodesicIntegrand`) gives absolute integrability on $(0, \infty)$ for all $\mathrm{Re}(s) < 1/2$ and recovers `(hypzet2)` and `(hypzet)` exactly (`cartierVorosSingleGeodesicIntegrand_integral_eq`, `cartierVorosSingleGeodesicIntegrand_integral_eq_polylog`).

### 4. Section 6 (`main.tex`, line 2523): Numerical evaluation of the $m = 0$ Ramanujan term

- **Source statement**: For $J = 50$ and $\sigma = 2$ ($s = -1/2$), §6 (`main.tex` line 2523) reports a contribution of $\approx -0.0000304036$ to $\zeta_h(-1/2)$.
- **Discrepancy & Counterexample**: In [`RamanujanRenorm.lean`](Papers/arxiv_2402_04107/RamanujanRenorm.lean), `convexOn_divSummand_two` proves that $f_2(x) = L(x)^{-1}\mathrm{Li}_2((x\log x)^{-1/2})$ is convex on $[3, \infty)$ with nondecreasing first derivative on $[51, \infty)$ (`monotoneOn_deriv_divSummand_two`). Consequently, the $M = 0$ Euler–Maclaurin periodic Bernoulli remainder integral is nonnegative, yielding the sharp lower bound
  $$C_{f_2}(50) \ge \frac{f_2(51)}{2} > \frac{1}{154}$$
  for every Euler–Maclaurin truncation order $M \in \mathbb{N}$ (`half_divSummand_two_51_le_ramanujanConstant`). Multiplying by the Casimir prefactor $-1/\pi$ therefore gives
  $$-\frac{1}{\pi}\,C_{f_2}(50) < -\frac{1}{500} = -0.002 \ne -0.0000304036$$
  for all $M \in \mathbb{N}$ (`neg_div_pi_mul_ramanujanConstant_divSummand_lt`).

### 5. Section 7 (`main.tex`, lines 2532–2535): Combined $(2, 3, 7)$ Casimir lower bound

- **Source statement**: Adding the first-50 geodesic contribution ($\approx -1.0757364$), the $m = 0$ Ramanujan term ($\approx -0.0000304036$), and the $m = 1..5$ tail ($\approx -0.00109004$), §7 (`main.tex` line 2534) writes:
  $$\zeta_h(-1/2) > -1,078160852.$$
- **Discrepancies & Refutation**:
  1. **Typographic decimal comma**: `-1,078160852` prints a comma instead of a decimal point `-1.078160852`.
  2. **Sum inconsistency**: The sum of the paper's three stated figures is $-1.0757364 - 0.0000304036 - 0.00109004 = -1.0768568436 \ne -1.078160852$.
  3. **Reversed bound under the corrected $m = 0$ term**: In [`TriangleCasimirEstimate.lean`](Papers/arxiv_2402_04107/TriangleCasimirEstimate.lean), `neg_div_pi_mul_tailM1To5_mem_Ioo` proves $-(1/\pi)\,\mathrm{tailM1To5}(50) \in (-0.0015, -0.0008)$. Combining any prefix satisfying `prefixHyperbolicCasimir l mMax ≤ -1.0757364` with the sharp $m = 0$ bound ($< -0.002$) and the $m = 1..5$ tail ($< -0.0008$) yields
     $$\mathrm{renormalizedHyperbolicCasimir}\;l\;mMax\;5\;M < -1.0785364 < -1.078160852$$
     for all $M \in \mathbb{N}$ (`section7_combined_estimate_lt_paper_bound`, jointly inhabited on strictly positive lengths via `section7_combined_estimate_nonvacuity`), giving a counterexample to the claimed lower bound $> -1.078160852$.

## Source & Attribution

- **Title**: *Casimir energy of hyperbolic elements*
- **Author(s)**: J. S. Dowker
- **Copyright**: Copyright © 2024 J. S. Dowker (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.04107 (`arXiv:2402.04107v1`); arXiv hep-th (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory formalizes the mathematical content of J. S. Dowker, *"Casimir energy of hyperbolic elements"* (`arXiv:2402.04107v1`), in Lean 4 on canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib`. All declarations lie strictly inside `namespace Papers.arxiv_2402_04107` and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

Formalization boundaries and formalization notes:

1. **Prime geodesic asymptotic length spectrum (§4, `eq. (ser)`)**: The paper cites a prime geodesic theorem conjecture $l(j) \downarrow \log j + \log\log j$ as $j \to \infty$ (with numerical evaluation of the 50 shortest geodesics of the $(2, 3, 7)$ triangle taken from external data). In `AsymptoticSeries.lean`, convergence, divergence, and asymptotic tail equivalence are proved for general sequences `l : ℕ → ℝ` satisfying `l j - asymptoticLength j → 0` (illustrated concretely by `exampleLength` and `asymptoticLength`). In `TriangleCasimirEstimate.lean`, the `(2, 3, 7)` signature and triangle group are instantiated on canonical geometric/group carriers (`hurwitz_triangle_group_instantiation`), and the Section 7 combined estimate takes the stated first-50 Casimir prefix `prefixHyperbolicCasimir l mMax ≤ -1.0757364` as an explicit hypothesis (`section7_combined_estimate_lt_paper_bound`), proved jointly satisfiable on positive geodesic lengths (`section7_combined_estimate_nonvacuity`).
2. **Cartier–Voros Euler product & contour recovery (§5, `eq. (candv)`)**: In `CartierVoros.lean`, the logarithmic derivative of `selbergEulerProduct Γ` is proved unconditionally on $\mathrm{Re}(w) > 2$ and conditionally on $\mathrm{Re}(w) > 1$ assuming primitive-norm summability `∀ σ > 1, Summable (fun P ↦ P.norm ^ (-σ))`. Termwise and single-geodesic Mellin recovery are proved unconditionally for all primitive geodesic lengths $l > 0$ and $\mathrm{Re}(s) < 1/2$ using the amended exponent $\kappa^{-2s}$.
3. **Statement discrepancies (§§3–7)**: Five mathematical/numerical discrepancies discovered in `arXiv:2402.04107v1` are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Map

| Module | Sections | Content |
|:--- |:--- |:--- |
| [`IdentityZeta.lean`](Papers/arxiv_2402_04107/IdentityZeta.lean) | §§2–3, §5 | `casimirEnergy`, `zetaId`, `zetaS2`, `zetaIdAlt`, Hurwitz/Gamma identities, analytic continuation across `s = -1/2`, Gauss–Bonnet covolume bridge, repaired trace-power identity `Tr(A^{-s}) = Tr((A^{1/2})^{-2s})` and `diag(4, 9)` counterexample. |
| [`GeodesicHeatKernelSum.lean`](Papers/arxiv_2402_04107/GeodesicHeatKernelSum.lean) | §4 | Conformal hyperbolic heat kernel `hyperbolicHeatKernelSurface`, Selberg minimal factor bridge, hyperbolic ball-packing proof of `∑_P exp(-c * P.length)` summability (`c > 2`), Fubini interchange, genus-`2` instantiation. |
| [`AsymptoticSeries.lean`](Papers/arxiv_2402_04107/AsymptoticSeries.lean) | §4 | `asymptoticLength`, `polylogPathTerm`, `asymptoticPolylogTerm`, `(ser)` prefix-tail split, `exampleLength` discrepancy counterexample and ratio-to-`1` repair, Bertrand `(ser2)` convergence dichotomy (`1 ≤ m` vs `m = 0`), asymptotic transfer. |
| [`HyperbolicZeta.lean`](Papers/arxiv_2402_04107/HyperbolicZeta.lean) | §4 | Single-geodesic `hyperbolicZetaCsch` (`(hypzet2)`) and `hyperbolicZetaPolylog` (`(hypzet)`), Mellin transform derivation (`Re(s) < 1/2`), continuation to `ℂ \ (1/2 + ℕ)`, simple poles at `1/2 + ℕ`, Casimir prefactor `-1/π`, weighted sum `totalHyperbolicZetaFormal`. |
| [`CartierVoros.lean`](Papers/arxiv_2402_04107/CartierVoros.lean) | §5 | `candvIdentityTerm` on `Γ_g`, `selbergEulerProduct` logarithmic derivative, repaired `κ^{-2s}` single-geodesic Mellin recovery, divergence (`s = -1/2`) and value (`s = -1/4`) counterexamples for literal `κ^{2s}`, genus-`2` non-vacuity. |
| [`DivSummand.lean`](Papers/arxiv_2402_04107/DivSummand.lean) | §§5–6 | Divergent `m = 0` summand `divSummand` (`(divsum)`), divergence for all real `σ`, `C^∞` smoothness on `(exp 1, ∞)`, all-orders derivative decay bounds, and integrability of derivatives on `(a, ∞)`. |
| [`RamanujanRenorm.lean`](Papers/arxiv_2402_04107/RamanujanRenorm.lean) | §6 | Euler–Maclaurin `ramanujanConstant` (`(ramc)`), limit characterization, `M`-independence for `divSummand σ`, convexity of `divSummand 2`, and sharp lower bound disproving `-0.0000304036`. |
| [`TriangleCasimirEstimate.lean`](Papers/arxiv_2402_04107/TriangleCasimirEstimate.lean) | §7 | Interval enclosure `-(1/π) * tailM1To5 50 ∈ (-0.0015, -0.0008)`, `(2, 3, 7)` Hurwitz and `TriangleGroup 2 3 7` instantiation with hyperbolic commutator witness, combined upper bound refuting `> -1.078160852`, and non-vacuity. |

## Verification

Built and checked against the frozen repository commit using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2402_04107'
lake exe axioms --module 'Papers.arxiv_2402_04107'
```
