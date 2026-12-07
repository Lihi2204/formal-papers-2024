# Formalization of *Vanishing coefficients in two $q$-series related to Legendre-signed partitions*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Taylor Daniels, *Vanishing coefficients in two $q$-series related to Legendre-signed partitions* (`arXiv:2401.07956v2`; Res. Number Theory 10 (2024), no. 4, Paper No. 81; DOI: `10.1007/s40993-024-00566-x`).

## Formalization Notes

The note below records a minor typographical discrepancy encountered in the compiled LaTeX source `vanishing.tex` of Taylor Daniels, *Vanishing coefficients in two $q$-series related to Legendre-signed partitions* (`arXiv:2401.07956v2`), together with the corresponding compiling counterexample and amended form in `Papers/arxiv_2401_07956/`. This does not affect the truth of Theorems 1.1 or 1.3.

1. **Section 5 (missing factor of `q^{10}` in the intermediate symbolic factorization of `(\mathfrak{X}_{[0]} - \mathfrak{Y}_{[0]})\mathcal{R}^{-1}`)**
   - *Source text*: In Section 5, the displayed factorization writes
     `(\mathfrak{X}_{[0]} - \mathfrak{Y}_{[0]})\mathcal{R}^{-1} = (\alpha^3\delta^2(\alpha\beta + q^{10}\gamma\delta) - \beta^2\gamma^3(\alpha\beta - q^{10}\gamma\delta))\left(\frac{\beta^3\gamma^4}{\alpha^5\delta^5} - \frac{5q^{10}}{\beta^2\gamma} - \frac{2\beta\gamma}{\alpha^2\delta^3}\right)`.
     As an equality of $q$-series, both sides vanish because the first factor is identically `0` by Corollary 4.1 (`U_fundamental_relation`). However, as an algebraic identity after eliminating `\Phi` and `\mathcal{R}` via steps (2)–(3) of Remark 4.2 (before invoking Corollary 4.1), the right-hand cofactor is missing an overall factor of `q^{10}`.
   - *Counterexample*: `Papers.arxiv_2401_07956.erratum_sec5_XY0_symbolic_factor_ne` in `Papers/arxiv_2401_07956/MainTheorems.lean` refutes the unscaled rational-function equality over `ℚ` at `q^{10} = 2`, `\alpha = \beta = \gamma = \delta = 1` (where the left-hand side evaluates to `-88` and the unscaled right-hand side evaluates to `-44`).
   - *Repaired factorization*: Used in `frakX_zero_eq_frakY_zero` (`Papers/arxiv_2401_07956/MainTheorems.lean`), including the overall factor `q^{10}` so the cleared-denominator algebraic identity holds identically before applying `U_fundamental_relation`.

*(Note: Two additional minor typographical slips from the initial `v1` preprint—writing `[Y^{-1}]_{[2]} = 0` instead of `[Y^{-1}]_{[6]} = 0` in Section 2, and repeating `q^{5-k}` instead of `q^{5+k}` in eq. (3.4)—are already corrected in `arXiv:2401.07956v2`. The corresponding sanity-check lemmas `Papers.arxiv_2401_07956.erratum_type10Comp_p5DagSeries_two_ne_zero` and `Papers.arxiv_2401_07956.erratum_u1_repeated_exponent_ne_uSeries` remain in `Papers/arxiv_2401_07956/MainTheorems.lean`.)*

## Source & Attribution

- **Title**: *Vanishing coefficients in two $q$-series related to Legendre-signed partitions*
- **Author(s)**: Taylor Daniels
- **Copyright**: Copyright © 2024 Taylor Daniels (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.07956v2 (`arXiv:2401.07956v2`); DOI: https://doi.org/10.1007/s40993-024-00566-x; Res. Number Theory 10 (2024), no. 4, Paper No. 81
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All paper-authored definitions, intermediate lemmas (Lemmas 3.1 and 3.3, Remark 3.2), Corollary 4.1, and both main theorems (Theorem 1.1 and Theorem 1.3) of `vanishing.tex` (`arXiv:2401.07956v2`) are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or conjectures.

Theorem 1.2 of `vanishing.tex` (stating that for an odd prime $p \neq 5$ with $p \not\equiv 1 \pmod 8$, the sequence $(\mathfrak{p}(n, \chi_p))_{n \in \mathbb{N}}$ does not vanish on any arithmetic progression) is an external background result cited from T. Daniels, *Legendre-signed partition numbers*, J. Math. Anal. Appl. 542 (2025), no. 1, Paper No. 128717, Theorem 1.10; it is not proved in `vanishing.tex` and is omitted from this formalization.

For the minor typographical discrepancy in Section 5 of the source preprint (and its compiling counterexample and amended form), see `## Formalization Notes`.

## Module Map

All declarations live inside `namespace Papers.arxiv_2401_07956` and are re-exported by `Papers/arxiv_2401_07956.lean`:

- **`Papers/arxiv_2401_07956/Defs.lean`**: Defines the Legendre character `chi5` (via `legendreSym 5`), signed partition weights `chi5Partition` and `negChi5Partition` on `Nat.Partition n`, and the Legendre-signed partition numbers `p5` and `p5Dag`. Defines the formal $q$-Pochhammer carrier `qPochSeries`, Euler's product `phiSeries`, `seriesX`, `seriesY`, `rogersR`, `rogersR10`, `phiFactor`, `uSeries`, `uDagSeries`, `USeries`, and the type-10 dissection operator `type10Comp`, together with their analytic counterparts (`phiC`, `XC`, `YC`, `rogersRC`) on the open unit disk `‖q‖ < 1` via `TauCeti.qPochhammerInf`. Proves the generating-function identities `seriesX * p5Series = 1`, `seriesY * p5DagSeries = 1`, analytic convergence `HasSum (fun n ↦ (p5 n : ℂ) * q ^ n) (XC q)⁻¹` and `HasSum (fun n ↦ (p5Dag n : ℂ) * q ^ n) (YC q)⁻¹` for `‖q‖ < 1`, and the basic algebraic relations from Sections 1–3.
- **`Papers/arxiv_2401_07956/FiveDissection.lean`**: Proves Ramanujan's 5-dissection of Euler's product `φ(q)` via the quintuple product identity, derives `(φ_5 / φ_25)^6 = R(q^5)⁻⁵ - 11 q^5 - q^{10} R(q^5)^5` using primitive 5th roots of unity, and establishes the 5-dissection of `1 / φ(q)` (eq. (3.2)) and the 10-dissection of `1 / φ_2(q)` (eq. (3.3)) both analytically on `‖q‖ < 1` and formally in `ℤ⟦X⟧`.
- **`Papers/arxiv_2401_07956/Dissections.lean`**: Proves the formal Jacobi Triple Product coefficient formulas for `u_k`, `u_k^\dagger`, and `U_k`; establishes all four 10-dissections of Lemma 3.1 (`u1_mul_u3Dag`, `u1Dag_mul_u3`, `u2_mul_u4Dag`, `u2Dag_mul_u4`) and Remark 3.2 (`type10Comp_u1_mul_u3Dag_odd`) via the 5-coset and 10-coset lattice bijections; proves Hirschhorn's product-sum identities (`seriesX_mul_phi5_sq`, `seriesY_mul_phi5_sq`) and Lemma 3.3 (`U1_mul_phiFactor_mul_rogersR10`, `U3_mul_phiFactor_mul_rogersR10Inv`); and deduces Corollary 4.1 (`U_fundamental_relation`).
- **`Papers/arxiv_2401_07956/MainTheorems.lean`**: Computes the scaled type-10 components `frakX` and `frakY` for residue classes `2, 6, 0, 8`, carries out the symbolic eliminations of `Φ` and `ℛ` using Lemma 3.3 and Corollary 4.1, and proves:
  - **Theorem 1.1 (`theorem_X2Y6`, `p5_ten_mul_add_two`, `p5Dag_ten_mul_add_six`)**: `p5 (10 * j + 2) = 0` and `p5Dag (10 * j + 6) = 0` for all `j : ℕ`.
  - **Theorem 1.3 (`theorem_XY8_XY0`, `p5Dag_ten_mul`, `p5Dag_ten_mul_add_eight`)**: `p5Dag (10 * j) = p5 (10 * j)` and `p5Dag (10 * j + 8) = -p5 (10 * j + 8)` for all `j : ℕ`.
  - Concrete non-vacuity checks (`mainTheorems_nonvacuous`) and counterexamples for minor source typos.
