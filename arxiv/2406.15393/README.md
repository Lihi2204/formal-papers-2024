# Fibonacci–Lucas Spinors Obtained from Hybrid Numbers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Selime Beyza Özçevik, Abdullah Dertli, and Savaş Karaahmetoğlu, *"Fibonacci-Lucas Spinors Obtained from Hybrid Numbers"* (`arXiv:2406.15393v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All notes below refer to the compiled LaTeX source `Manuscript.tex` (`arXiv:2406.15393v1`). Compiling Lean 4 witnesses for the literal source expressions are provided in `Papers/arxiv_2406_15393/Errata.lean`.

1. **Hybrid unit multiplication relation (Section 2, `Manuscript.tex:120`)**
   - *Source text*: States $i h = -h i = \varepsilon + i^2$.
   - *Formalization note*: Since $i^2 = -1$, $\varepsilon + i^2 = \varepsilon - 1$, which does not yield an associative algebra matching the paper's scalar product $g(Z_1, Z_2) = a_1 a_2 + b_1 b_2 - b_1 c_2 - b_2 c_1 - d_1 d_2$ (`Manuscript.tex:147`). In Özdemir's hybrid number algebra (*Adv. Appl. Clifford Algebras* 28, 2018), the relation is $i h = -h i = i + \varepsilon$, formalized in `QuaternionAlgebra.HybridNumber` (`erratum_hybrid_unit_relation`).

2. **Spinor matrix representation of left multiplication (Section 3, `Manuscript.tex:186`)**
   - *Source text*: Writes $p \times q \to L(p) q \to -h \hat{Q} H$.
   - *Formalization note*: Under the spinor map $\chi(a + b i + c \varepsilon + d h) = [a + h c, (c - b) + h d]^T$ (`Manuscript.tex:168-172`), left multiplication $L(p) q = p q$ corresponds directly to $\hat{Q}(p) \chi(q) = \chi(p q)$ (`spinorMatrix_mulVec_chi`), whereas $(-h \hat{Q}(p) H) [1, 0]^T = -h \chi(p)$ (`erratum_spinor_matrix_sign`).

3. **Signs in the expanded second entries of $\widetilde{FSH_n}$ and $F\check{S}H_n$ (Section 4, Definition, `Manuscript.tex:261, 270`)**
   - *Source text*: Defines $\widetilde{FSH_n} = h H \overline{FSH_n}$ and $F\check{S}H_n = -H \overline{FSH_n}$, expanding their second components as $F_{n+3} + h(F_{n+1} - F_{n+2})$ (`Manuscript.tex:261`) and $(F_{n+2} - F_{n+1}) - h F_{n+3}$ (`Manuscript.tex:270`).
   - *Formalization note*: Direct evaluation of $h H \overline{FSH_n}$ yields $F_{n+3} + h(F_{n+2} - F_{n+1})$, and direct evaluation of $-H \overline{FSH_n}$ yields $(F_{n+1} - F_{n+2}) - h F_{n+3} = -F_n - h F_{n+3}$. With these exact matrix definitions, Corollary 4.2(iv) $h \widetilde{FSH_n} = -F\check{S}H_n$ holds identically (`hUnit_smul_spinorConjFibSpinor`), while Corollary 4.2(iii) evaluates to $FSH_n + F\check{S}H_n = 2 [h F_{n+2}, 0]^T$ (`fibSpinor_add_mateFibSpinor`, `erratum_spinorConjFibSpinor_sign`, `erratum_mateFibSpinor_sign`).

4. **Generating function numerators for $FSH_n$, $LSH_n$, $FSH_n(x)$, and $LSH_n(x)$ (Sections 4–5, `Manuscript.tex:339-342, 433-439, 572-575, 615-621`)**
   - *Source text*: Writes numerators $[1 + h(3 - x), 1 + h(5 - 2x)]^T$ for $FSH_n$, $[3 + 7h, 3 + 11h]^T - x[2 + 3h, 2 + 4h]^T$ for $LSH_n$, and analogous unshifted $n=1$ terms for $FSH_n(x)$ and $LSH_n(x)$.
   - *Formalization note*: When shifting $\sum_{n=2}^{\infty} a_n x^{n-2} = x^{-2}(G(x) - a_0 - a_1 x)$ (`Manuscript.tex:362`), the factor $x$ multiplying $a_1$ was omitted in the proof, giving $a_1 - a_0 x$ instead of $a_0 + (a_1 - a_0)x$. The exact generating function numerators are $[x + h(1 + x), x + h(2 + x)]^T$ for $FSH_n$, $[2 - x + h(3 + x), 2 - x + h(4 + 3x)]^T$ for $LSH_n$, $[t + h(x + t), (x - 1 + t) + h(x^2 + 1 + x t)]^T$ for $FSH_n(x)$, and $[2 - x t + h(x^2 + 2 + x t), (x^2 - x + 2 + (x - 2)t) + h(x^3 + 3x + (x^2 + 2)t)]^T$ for $LSH_n(x)$ (`fibSpinorSeries_mul_denom`, `hasSum_fibSpinor`, `lucasSpinorSeries_mul_denom`, `hasSum_lucasSpinor`, `fibPolySpinorSeries_mul_denom`, `hasSum_evalFibPolySpinor`, `lucasPolySpinorSeries_mul_denom`, `hasSum_evalLucasPolySpinor`, `erratum_fibSpinor_gf_zero`, `erratum_lucasSpinor_gf_zero`).

5. **Expanded Binet formula coefficients for $LSH_n$, $FSH_n(x)$, and $LSH_n(x)$ (Sections 4–5, `Manuscript.tex:421, 424, 559-565, 599-609`)**
   - *Source text*: Omits `+` in $(2 + h(3\sqrt{5}))/2$ and `2 + h(...)` in $(3 - \sqrt{5} h)/2$ for $LSH_n$; writes $2 h x^2$ instead of $h x^2$ in $B(x)$ and simplifies the second component at $x = 1$ for $FSH_n(x)$; and writes $p(x) = h x^3 - 2 h x + b x$ instead of $h x (x^2 + 4)$ for $LSH_n(x)$.
   - *Formalization note*: Expressing the Binet coefficients directly via the roots $\alpha, \beta$ of $t^2 - x t - 1 = 0$ gives the exact formulas verified in `lucasSpinor_binet`, `evalFibPolySpinor_binet`, and `evalLucasPolySpinor_binet`.

6. **Initial value and polynomial recurrence factor in Section 5 (`Manuscript.tex:526, 548, 585-586, 592`)**
   - *Source text*: Writes $L_1(x) = 1$ (while listing $2, x, x^2 + 2, \ldots$ on line 529), omits the factor $x$ on $FSH_{n+1}(x)$ and $LSH_{n+1}(x)$ in the three-term recurrences (`Manuscript.tex:548, 592`), and writes $LSH_n(x)$ instead of $L_n(x)$ inside the entry display of $LSH_n(x)$ (`Manuscript.tex:585-586`).
   - *Formalization note*: Formalized with $L_1(x) = x$ and the three-term recurrences $FSH_{n+2}(X) = X \cdot FSH_{n+1}(X) + FSH_n(X)$ and $LSH_{n+2}(X) = X \cdot LSH_{n+1}(X) + LSH_n(X)$ (`fibPolySpinor_add_two`, `lucasPolySpinor_add_two`, `erratum_fibPolySpinor_rec_one`).

7. **Sign in the third polynomial companion identity (Section 5, `Manuscript.tex:630`)**
   - *Source text*: States $(a - b)^2 FSH_n(x) = LSH_{n+1}(x) + (-1)^{n+1} LSH_{n-1}(x)$.
   - *Formalization note*: Since $\alpha(x) \beta(x) = -1$ and $(\alpha(x) - \beta(x))^2 = x^2 + 4$, expanding $(\alpha - \beta)(\alpha^k - \beta^k)$ gives $(\alpha^{k+1} + \beta^{k+1}) - \alpha \beta (\alpha^{k-1} + \beta^{k-1}) = L_{k+1}(x) + L_{k-1}(x)$, with coefficient $+1$ rather than $(-1)^{n+1}$ (`X_sq_add_four_smul_fibPolySpinor`, `polyAlpha_sub_polyBeta_sq`, `erratum_poly_identity_iii_sign`).

## Source & Attribution

- **Title**: *Fibonacci-Lucas Spinors Obtained from Hybrid Numbers*
- **Author(s)**: Selime Beyza Özçevik, Abdullah Dertli, Savaş Karaahmetoğlu
- **Copyright**: Copyright © 2024 Selime Beyza Özçevik, Abdullah Dertli, Savaş Karaahmetoğlu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.15393 (`arXiv:2406.15393v1`); arXiv math.GM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, corollaries, and theorems in Sections 2–5 of `arXiv:2406.15393v1`, proved unconditionally under standard Lean axioms:

- **Hybrid numbers and hybrid spinors** (`HybridSpinor.lean`, building on `QuaternionAlgebra.HybridNumber` and `SplitComplex`):
  - The $R$-linear isomorphism $\chi : \mathbb{K}(R) \xrightarrow{\sim} \mathbb{HS}(R)$ from hybrid numbers over a commutative ring $R$ to two-component spinors over the hyperbolic (split-complex) algebra `SplitComplex R`.
  - Compatibility of $\chi$ with hybrid conjugation (`chi_star`) and left multiplication via the $2 \times 2$ hyperbolic spinor matrix $\hat{Q}(p)$ (`spinorMatrix_mulVec_chi`, `spinorMatrixAlgHom`, `det_spinorMatrix`).
- **Hybrid Fibonacci and Lucas spinors** (`FibLucasSpinor.lean`):
  - The sequences $FSH_n = \chi(HF_n)$ and $LSH_n = \chi(HL_n)$, their three-term recurrences, and the conjugate/mate spinors $\overline{FSH_n}$, $FSH_n^*$, $\widetilde{FSH_n}$, and $F\check{S}H_n$ together with all four identities of Corollary 4.2.
  - Binet formulas over $\mathbb{R}$ (`fibSpinor_binet`, `lucasSpinor_binet`), formal power series and analytic generating functions (`fibSpinorSeries_mul_denom`, `hasSum_fibSpinor`, `lucasSpinorSeries_mul_denom`, `hasSum_lucasSpinor`), Cassini's determinant formula $\det(Q_n) = 2 F_n^2 - F_{2n+5}$ (`det_fibSpinorMatrix`), and the linear/quadratic convolution identities of Theorems 4.8 and 4.9.
- **Hybrid Fibonacci and Lucas polynomial spinors** (`PolySpinor.lean`):
  - The polynomial spinor sequences $FSH_n(X)$ and $LSH_n(X)$ over $R[X]$, Binet formulas over $\mathbb{R}$ (`evalFibPolySpinor_binet`, `evalLucasPolySpinor_binet`), formal power series and analytic generating functions (`fibPolySpinorSeries_mul_denom`, `hasSum_evalFibPolySpinor`, `lucasPolySpinorSeries_mul_denom`, `hasSum_evalLucasPolySpinor`), and the three companion identities of Theorem 5.5.
- **Statement discrepancies and counterexamples** (`Errata.lean` and `## Formalization Notes`):
  - Explicit compiling counterexamples on the canonical carriers demonstrating minor typographical slips in the preprint text alongside the amended formulations.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2406_15393.lean` | Public re-export barrel for all paper modules |
| `Papers/arxiv_2406_15393/HybridSpinor.lean` | Hybrid spinor space `HybridSpinor R`, isomorphism `chi`, conjugation `spinorConj`, and spinor matrix `spinorMatrix` |
| `Papers/arxiv_2406_15393/FibLucasSpinor.lean` | Hybrid Fibonacci and Lucas spinors, Corollary 4.2, Binet formulas, generating functions, Cassini formula, and Theorems 4.8–4.9 |
| `Papers/arxiv_2406_15393/PolySpinor.lean` | Hybrid Fibonacci and Lucas polynomial spinors, Binet formulas, generating functions, and Theorem 5.5 |
| `Papers/arxiv_2406_15393/Errata.lean` | Compiling witnesses for typographical discrepancies in `Manuscript.tex` |
