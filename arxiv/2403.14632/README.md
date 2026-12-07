# Hyperbolic Jacobsthal Spinor Sequences (`arXiv:2403.14632`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *Hyperbolic Jacobsthal Spinor Sequences and Their Mathematical
Properties* by Selime Beyza Özçevik and Abdullah Dertli.

## Formalization Notes

The notes below record statement discrepancies found in the compiled LaTeX source
`main.tex` (*Hyperbolic Jacobsthal Spinor Sequences and Their
Mathematical Properties*, Selime Beyza Özçevik and Abdullah Dertli, `arXiv:2403.14632v1`). Each item is accompanied by a formal Lean 4
counterexample on canonical carriers satisfying all standing assumptions of the preprint, together
with the amended statement proved in the formalization.

1. **Section 2 (lines 83--90) — Isotropic quadratic form sign**:
   - *Source*: Writes the Minkowski null condition as $x_1^2 + x_2^2 - x_3^2 = 0$ while
     parametrizing $\alpha_1 = \varphi_1^2 - \varphi_2^2$, $\alpha_2 = j(\varphi_1^2 + \varphi_2^2)$
     (with $j^2 = 1$), $\alpha_3 = -2\varphi_1\varphi_2$.
   - *Discrepancy*: With $j^2 = 1$, $\alpha_2^2 = (\varphi_1^2 + \varphi_2^2)^2$, so the isotropic
     form is $\alpha_1^2 - \alpha_2^2 + \alpha_3^2 = 0$; at $\varphi = [1, 0]^T$ over $\mathbb{R}$,
     $\alpha_1^2 + \alpha_2^2 - \alpha_3^2 = 2 \neq 0$.
   - *Counterexample & repair*: `HyperbolicSpinor.spinorToNull_paper_sign_counterexample` and
     `HyperbolicSpinor.spinorToNull_isotropic` in [`Preliminaries.lean`](Papers/arxiv_2403_14632/Preliminaries.lean).

2. **Section 2 (lines 104--113) — Split-quaternion conjugation sign**:
   - *Source*: Defines the conjugate of $\alpha = a + bi + cj + dk$ as
     $\bar{\alpha} = a + bi - cj - dk$ while stating $N(\alpha) = \alpha\bar{\alpha} = a^2 + b^2 - c^2 - d^2$.
   - *Discrepancy*: Standard split-quaternion conjugation flips all three imaginary units,
     $\bar{\alpha} = a - bi - cj - dk$. With $+bi$, at $\alpha = 1 + i$ over $\mathbb{R}$ one has
     $\alpha(a + bi - cj - dk) = (1 + i)^2 = 2i \neq 2$.
   - *Counterexample & repair*: `HyperbolicSpinor.splitQuaternion_paper_conj_counterexample` and
     `HyperbolicSpinor.splitQuaternion_mul_star_eq` in [`Preliminaries.lean`](Papers/arxiv_2403_14632/Preliminaries.lean).

3. **Section 3, Theorem 3.2 (lines 170--198) — Binet formula coefficient for $HSJ_n$**:
   - *Source*: States $HSJ_n = \frac{1}{3}\bigl(2^n [1 + 8j, 4j]^T - (-1)^n [1 - j, 1 + j]^T\bigr)$.
   - *Discrepancy*: The real part $-2$ is omitted from the second component of the first spinor;
     the true spinor is $[1 + 8j, -2 + 4j]^T$. At $n = 0$ over $\mathbb{R}$, the printed formula
     has second real part $-1/3 \neq -1 = (HSJ_0)_1.\mathrm{re}$.
   - *Counterexample & repair*: `HyperbolicSpinor.hsj_binet_paper_counterexample`,
     `HyperbolicSpinor.three_smul_hsj`, and `HyperbolicSpinor.hsj_binet` in
     [`JacobsthalSpinor.lean`](Papers/arxiv_2403_14632/JacobsthalSpinor.lean).

4. **Section 3, Theorem 3.3 (lines 199--245) — Generating function for $HSJ_n$**:
   - *Source*: States $G_{HSJ_n}(x) = \frac{1}{1 - x - 2x^2}\bigl(x[3j, -1 + 2j]^T - [1 + 8j, -2 + 4j]^T\bigr)$.
   - *Discrepancy*: At $x = 0$, the printed right-hand side evaluates to $-[1 + 8j, -2 + 4j]^T$
     rather than $HSJ_0 = [3j, -1 + j]^T$. The true numerator is
     $HSJ_0 + x(HSJ_1 - HSJ_0) = [3j, -1 + j]^T + x[1 + 2j, 2j]^T$.
   - *Counterexample & repair*: `HyperbolicSpinor.hsj_gf_paper_counterexample`,
     `HyperbolicSpinor.hsj_powerSeries_mul`, `HyperbolicSpinor.hsj_powerSeries_eq_mul_inv`, and
     `HyperbolicSpinor.hsj_tsum_real` in [`JacobsthalSpinor.lean`](Papers/arxiv_2403_14632/JacobsthalSpinor.lean).

5. **Section 3, Theorem 3.5 (1) (lines 286--313) — Symmetric index sum $HSJ_{n+r} + HSJ_{n-r}$**:
   - *Source*: States
     $HSJ_{n+r} + HSJ_{n-r} = \frac{1}{3}\bigl((2^{n-r} + 2^{n+r})[8+j, 2+4j^j]^T - 2(-1)^{n-1}[1-j, 1+j]^T\bigr)$
     (with $[8+j, 2+4j]^T$ in the proof display).
   - *Discrepancy*: The first spinor has real and hyperbolic parts transposed and incorrect signs
     (it should be $[1 + 8j, -2 + 4j]^T$), and the sign exponent should be $(-1)^{n-r}$ rather than
     $(-1)^{n-1}$. The transposed vector fails at $n = 1, r = 1$ over $\mathbb{R}$, while using
     $(-1)^{n-1}$ fails whenever $r$ is even (for instance at $n = 2, r = 2$, even with the
     repaired first vector $[1 + 8j, -2 + 4j]^T$).
   - *Counterexample & repair*: `HyperbolicSpinor.hsj_add_paper_counterexample`,
     `HyperbolicSpinor.three_smul_hsj_add_add_sub`, `HyperbolicSpinor.hsj_add_add_hsj_sub`, and
     `HyperbolicSpinor.hsjZ_add_add_hsjZ_sub` in [`JacobsthalSpinor.lean`](Papers/arxiv_2403_14632/JacobsthalSpinor.lean).

6. **Section 3, Theorem 3.6 (lines 314--339) — Adjacent sum $HSJ_{n+1} + HSJ_n$**:
   - *Source*: States $HSJ_{n+1} + HSJ_n = 2^n [1 + 8j, 4j]^T$ for $n \ge 1$.
   - *Discrepancy*: The real part $-2$ is omitted from the second component; the true identity is
     $HSJ_{n+1} + HSJ_n = 2^n [1 + 8j, -2 + 4j]^T$. At $n = 1$ over $\mathbb{R}$, the second
     component has real part $0 \neq -4$.
   - *Counterexample & repair*: `HyperbolicSpinor.hsj_succ_add_paper_counterexample` and
     `HyperbolicSpinor.hsj_succ_add_hsj` in [`JacobsthalSpinor.lean`](Papers/arxiv_2403_14632/JacobsthalSpinor.lean).

7. **Section 3, Theorem 3.10 (lines 409--423) — Generating function for $HSJL_n$**:
   - *Source*: States
     $G_{HSJL_n}(x) = \frac{1}{1 - x - 2x^2}\bigl(x[2 + 7j, -1 + 5j]^T - 3[1 + 8j, -2 + 4j]^T\bigr)$.
   - *Discrepancy*: At $x = 0$, the printed formula gives $-3[1 + 8j, -2 + 4j]^T$ instead of
     $HSJL_0 = [2 + 7j, -1 + 5j]^T$. The true numerator is
     $HSJL_0 + x(HSJL_1 - HSJL_0) = [2 + 7j, -1 + 5j]^T + x[-1 + 10j, -4 + 2j]^T$.
   - *Counterexample & repair*: `HyperbolicSpinor.hsjl_gf_paper_counterexample`,
     `HyperbolicSpinor.hsjl_powerSeries_mul`, `HyperbolicSpinor.hsjl_powerSeries_eq_mul_inv`, and
     `HyperbolicSpinor.hsjl_tsum_real` in
     [`JacobsthalLucasSpinor.lean`](Papers/arxiv_2403_14632/JacobsthalLucasSpinor.lean).

8. **Section 3, Theorem 3.12 (2) (lines 435--457) — Symmetric difference $HSJL_{n+r} - HSJL_{n-r}$**:
   - *Source*: States $HSJL_{n+r} - HSJL_{n-r} = 3 \cdot 2^{n-1} [1 + 8j, -2 + 4j]^T$ for
     integers $n \ge 1, r \ge 1$.
   - *Discrepancy*: The printed right-hand side evaluates only the $r = 1$ specialization and omits
     the dependence on $r$. The general identity is
     $HSJL_{n+r} - HSJL_{n-r} = 2^{n-r}(2^{2r} - 1)[1 + 8j, -2 + 4j]^T$; at $n = 2, r = 2$ over
     $\mathbb{R}$, the printed coefficient gives $6 \neq 15$.
   - *Counterexample & repair*: `HyperbolicSpinor.hsjl_sub_paper_counterexample`,
     `HyperbolicSpinor.hsjl_add_sub_hsjl_sub`, and `HyperbolicSpinor.hsjlZ_add_sub_hsjlZ_sub` in
     [`JacobsthalLucasSpinor.lean`](Papers/arxiv_2403_14632/JacobsthalLucasSpinor.lean).

9. **Section 4, Theorem 4.1 (lines 515--536) — Binet formula for $HSJ_n(x)$**:
   - *Source*: States $HSJ_n(x) = \frac{1}{2c}\bigl(A(x)\alpha(x) + B(x)\beta(x)\bigr)$ with
     $c = \sqrt{8x + 1}$,
     $A(x) = [-1 + c + (4x + 1 + c)j,\ -1 - c + (4x + 1 + c)j]^T$, and
     $B(x) = [-2 + (c(2x + 1) - 6x - 1)j,\ -1 - c + (c - 4x - 1)j]^T$.
   - *Discrepancy*: The formula omits the powers $\alpha(x)^n$ and $\beta(x)^n$ and the
     nondegeneracy restriction $x > -1/8$ (where $c = \sqrt{8x + 1} > 0$). Moreover, $A(x)$ should
     have first component $2 + (1 + 6x + (2x + 1)c)j$, and $B(x)$ should have second real part
     $1 - c$ instead of $-1 - c$. At $x = 1, n = 0$ over $\mathbb{R}$, both the literal expression
     and the variant with $\alpha^0, \beta^0$ restored differ from $HSJ_0(1)$.
   - *Counterexample & repair*: `HyperbolicSpinor.hsjPolyAt_binet_paper_counterexample`,
     `HyperbolicSpinor.two_mul_sub_smul_hsjPolyAt`, `HyperbolicSpinor.hsjPolyAt_binet_field`, and
     `HyperbolicSpinor.hsjPolyAt_binet_real` in [`PolynomialSpinor.lean`](Papers/arxiv_2403_14632/PolynomialSpinor.lean).

10. **Section 4, Theorem 4.2 (lines 537--552) — Generating function for $HSJ_n(x)$**:
    - *Source*: States
      $G_{HSJ_n}(t, x) = \frac{1}{1 - t - 2xt^2}\bigl((1 - t)[(2x+1)j, -1+j]^T + [1 + (4x+1)j, -1 + (2x+1)j]^T\bigr)$.
    - *Discrepancy*: The factor $t$ multiplying $HSJ_1(x) = [1 + (4x+1)j, -1 + (2x+1)j]^T$ is
      omitted. At $x = 1, t = 0$ over $\mathbb{R}$, the printed expression evaluates to
      $[1 + 8j, -2 + 4j]^T \neq [3j, -1 + j]^T = HSJ_0(1)$.
    - *Counterexample & repair*: `HyperbolicSpinor.hsjPolyAt_gf_paper_counterexample`,
      `HyperbolicSpinor.hsjPoly_powerSeries_mul`, `HyperbolicSpinor.hsjPolyAt_powerSeries_mul`,
      `HyperbolicSpinor.hsjPolyAt_powerSeries_eq_mul_inv`, and
      `HyperbolicSpinor.hsjPolyAt_tsum_real` in [`PolynomialSpinor.lean`](Papers/arxiv_2403_14632/PolynomialSpinor.lean).

*Typographical notes (non-mathematical)*: Lines 117 and 119 write `SPQ` / `SPJQ` for `SJQ` /
`SJLQ`; lines 159, 366, 378, and 484/497 contain minor symbol slips (`H\tilde{S}_n J_n`, `JlL`,
`X` vs $\chi$, `HJSL_{2n-1}`); line 251 writes $HSJ_S$; line 284 writes "as the second"; line 428
writes $\sum_{S=0}^t$; and lines 492--494 omit intermediate cancelling cross terms $\pm (-2)^n(A-B)$
in the proof of Theorem 3.14 while reaching the correct identity.

## Source & Attribution

- **Title**: *Hyperbolic Jacobsthal Spinor Sequences and Their Mathematical Properties*
- **Authors**: Selime Beyza Özçevik and Abdullah Dertli
- **Copyright**: Original preprint copyright © 2024 Selime Beyza Özçevik and Abdullah Dertli,
  retained under the Creative Commons Attribution 4.0 International license.
- **Source**: [arXiv:2403.14632v1](https://arxiv.org/abs/2403.14632v1) (formalized directly from
  the staged LaTeX source `main.tex`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The original work is distributed under `CC BY 4.0` as-is and
  without warranties of any kind (see Section 5 of
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv-2403.14632.lean`,
  `Papers/arxiv-2403.14632/*.lean`, and `README.md`) is an AI-generated adapted work
  translating the definitions, theorems, and proofs of `arXiv:2403.14632` into Lean 4, including
  repaired statements and formal counterexamples documented in `## Formalization Notes`. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, recurrences, Binet formulas, generating functions, and identities in
Sections 2, 3, and 4 of `arXiv:2403.14632` are formalized and proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). Section 1 (Introduction) and Section 5 (Conclusion)
consist of historical and narrative commentary (together with a closing remark at the end of
Section 4 suggesting analogous Jacobsthal--Lucas polynomial spinors) and contain no formal
theorems.

Key formalization features:

- **Canonical algebraic carriers**: Hyperbolic (split-complex) numbers are realized as
  `SplitComplex R = QuadraticAlgebra R 1 0`, split quaternions as
  `SplitQuaternion R = QuaternionAlgebra R (-1) 0 1`, spinors as
  `HyperbolicSpinor R = Fin 2 → SplitComplex R`, and Jacobsthal, Jacobsthal--Lucas, and Jacobsthal
  polynomial sequences as `LinearRecurrence.lucasU` and `LinearRecurrence.lucasV`.
- **Natural generality**: Algebraic identities are proved in division-free form over arbitrary
  commutative rings `[CommRing R]` alongside field specializations `[Field K]` (`NeZero (2 : K)`,
  `NeZero (3 : K)`), `ℤ`-indexed extensions (`hsjZ`, `hsjlZ`) for all `n, r : ℤ`, formal power
  series in `(HyperbolicSpinor R)⟦X⟧`, and convergent real-analytic `tsum` identities on the
  respective convergence disks.
- **Discrepancy resolution**: Every statement discrepancy in the compiled source is accompanied by
  a formal Lean counterexample over `ℝ` and a proof of the amended identity; see
  `## Formalization Notes`.

## Module Overview

| Source section | Lean module | Contents |
|:--- |:--- |:--- |
| Sections 2 & 3 (lines 82--138) | [`Preliminaries.lean`](Papers/arxiv_2403_14632/Preliminaries.lean) | `HyperbolicSpinor`, `spinorToNull`, `spinorMatrixC`, `spinorConjBar`, `spinorConj`, `spinorMate`, `splitQuaternion_mul_star_eq`, `jacobsthal`, `jacobsthalLucas`, `splitJacobsthalQuat`, `splitJacobsthalLucasQuat`, `quatToSpinor`, non-surjectivity |
| Section 3, first half (lines 122--349) | [`JacobsthalSpinor.lean`](Papers/arxiv_2403_14632/JacobsthalSpinor.lean) | `hsj`, Definition 3.1 (`hsjQuatConj`, conjugates, mate), Theorem 3.2 (Binet), Theorem 3.3 (formal & real generating functions), Theorem 3.4 (sums), Theorem 3.5 (symmetric sum/diff on `ℕ` & `ℤ`), Theorem 3.6, Theorem 3.7 (even/odd sums) |
| Section 3, second half (lines 351--500) | [`JacobsthalLucasSpinor.lean`](Papers/arxiv_2403_14632/JacobsthalLucasSpinor.lean) | `hsjl`, Definition 3.8, Theorem 3.9 (Binet), Theorem 3.10 (formal & real generating functions), Theorem 3.11 (sum), Theorem 3.12 (adjacent sum & symmetric diff on `ℕ` & `ℤ`), Theorem 3.13, Theorem 3.14 |
| Section 4 (lines 502--554) | [`PolynomialSpinor.lean`](Papers/arxiv_2403_14632/PolynomialSpinor.lean) | `jacobsthalPoly`, `jacobsthalPolyAt`, `hsjPoly`, `hsjPolyAt`, specialization `hsjPolyAt_one`, Theorem 4.1 (algebraic, field, and real Binet formulas), Theorem 4.2 (formal & real generating functions) |
| Sections 2--4 | [`../arxiv-2403.14632.lean`](Papers/arxiv_2403_14632/) | Umbrella module re-exporting all submodules |
| Statement discrepancies | `## Formalization Notes` | Compiled-source discrepancies, counterexamples, and amended statements |
