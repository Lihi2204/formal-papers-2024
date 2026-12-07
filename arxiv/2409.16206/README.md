# $2$-Superirreducibility of Univariate Polynomials over $\mathbb{Q}$ and $\mathbb{Z}$

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lara Du, *$2$-superirreducibility of univariate polynomials over $\mathbb{Q}$ and $\mathbb{Z}$* (`arXiv:2409.16206v2`).

## Overview & Scope

For a commutative integral domain $R$ and $k \in \mathbb{N}$, a polynomial $f \in R[X]$ is **$k$-superirreducible** over $R$ if $f$ is irreducible over $R$ and $f(g(X))$ remains irreducible over $R$ for every non-constant $g \in R[X]$ of degree at most $k$. Similarly, $f$ is **weakly $k$-superirreducible** over $R$ if $f$ is irreducible over $R$ and $f(a X^j + b)$ is irreducible over $R$ for all $a, b \in R$ with $a \neq 0$ and $1 \le j \le k$.

- **Unconditional results (Sections 1–6)**: All core definitions, linear and scaling invariances, low-degree obstructions (degrees $1$, $2$, and $3$), Schinzel's degree-$d$ non-existence criterion over domains and fields, the relative polynomial norm factorization theorem with distinctness of norm factors, biconditional quadratic-composition criteria, Fermat infinite-descent lemmas for $X^4 + d Y^4 = Z^2$ ($d \in \{1, 2, p, 2p, 4p, -p\}$), Capelli irreducibility criteria (`Remark 5.5`) and the power-of-two irreducibility characterization for $X^n + a^n$, the infinite families of $2$-superirreducible quartics over $\mathbb{Q}$ (`Theorem 1.3`, `Remark 1.4`, `Remark 5.6`, and `Remark 5.8`), the Section 5 referee elliptic-curve criterion (`Nat.card E.toAffine.Point = 2` with witness $y^2 = x^3 + x$), the $3$-descent in $\mathbb{Z}[\sqrt{6}]$ and $\mathbb{Z}[\sqrt{-2}]$ showing that the Mordell curve $y^2 = x^3 + 6$ (`15552bp1`) has no affine rational points together with $2$-superirreducibility of $X^{6k} + 6 a^{6k}$ (`Remark 5.10`), the odd-degree trinomial analysis for $X^{2k+1} + 2X + 1$ ($k \ge 2$), and the Section 6 Galois group examples $X^4 + 16$ ($C_2 \times C_2$) and $X^3 + 2X + 1$ ($S_3$) are proved in Lean 4.
- **Verified source discrepancies and repairs**: Eight statements in `arXiv:2409.16206v2` fail under their literal hypotheses due to integer content factors, boundary degree parameters, or stem-field vs. splitting-field scope. Each is documented in [`## Formalization Notes`](#formalization-notes) with a compiling public `0`-`sorry` Lean counterexample on the paper's polynomial carriers and proved repaired theorems. Empirical bounded-search remarks cited from external software or prior literature (checking $|a|, |b|, |c| \le 1000$ for $X^4 + X^2 + 2X + 3$ in Bober–Fretwell–Martin–Wooley and Magma Galois-group checks for $5 \le 2n + 1 \le 99$) are historical commentary rather than theorems and are not asserted as axioms.

## Source & Attribution

- **Title**: *$2$-superirreducibility of univariate polynomials over $\mathbb{Q}$ and $\mathbb{Z}$*
- **Author(s)**: Lara Du
- **Copyright**: Copyright © 2025 Lara Du (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.16206 (`arXiv:2409.16206v2`, compiled TeX source `Superirreducibility_over_Z,_Q_v7.tex`); arXiv `math.NT` (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Section-to-Module Mapping

| Source Section (`arXiv:2409.16206v2`) | Key Results Covered | Lean Module & Declarations |
| :--- | :--- | :--- |
| Umbrella re-export | Re-exports all formalized modules | [`Papers/arxiv_2409_16206.lean`](Papers/arxiv_2409_16206/) |
| **Section 1** (`Superirreducibility_over_Z,_Q_v7.tex:314-373`) | $k$-superirreducibility, Remark 1.4 scaling, BFMW quartic $X^4 + X^2 + 2X + 3$, $\mathbb{Q}$ vs. $\mathbb{Z}$ counterexample & primitivity transfer | [`Defs.lean`](Papers/arxiv_2409_16206/Defs.lean) (`IsKSuperirreducible`, `scalePoly`, `isKSuperirreducible_scalePoly_iff`, `irreducible_bfmwPoly_int`, `irreducible_bfmwPoly_rat`, `not_isKSuperirreducible_two_bfmwPoly_rat`, `not_isKSuperirreducible_two_X_pow_four_add_one_int`, `irreducible_int_comp_iff_isPrimitive_of_isKSuperirreducible_rat`, `irreducible_int_comp_of_isKSuperirreducible_rat_of_monic`) |
| **Section 2** (`Superirreducibility_over_Z,_Q_v7.tex:375-390`) | Linear and quadratic obstructions, Proposition 2.1 repair, $q(X)f(X) + X$ construction, and counterexamples | [`Defs.lean`](Papers/arxiv_2409_16206/Defs.lean) (`not_isKSuperirreducible_two_linear_rat`, `not_isKSuperirreducible_two_linear_int`, `not_isKSuperirreducible_two_linear`, `not_isKSuperirreducible_one_int_of_natDegree_eq_one`, `not_irreducible_comp_mul_add_X`, `exists_natDegree_eq_and_not_irreducible_comp`, `not_isKSuperirreducible_add_of_natDegree_eq`, `not_isKSuperirreducible_two_quadratic`, `prop_degs1_2_counterexample_zero`, `prop_degs1_2_counterexample_one`) |
| **Section 3** & **Thm. 1.1 / Cor. 1.2** (`Superirreducibility_over_Z,_Q_v7.tex:321-331`, `392-451`) | Schinzel's $(d - 1)$-superirreducibility obstruction in degree $d \ge 3$ over fields & domains, degree $< 4$ obstruction | [`SchinzelCriterion.lean`](Papers/arxiv_2409_16206/SchinzelCriterion.lean) (`not_isKSuperirreducible_pred_of_field`, `not_isKSuperirreducible_pred_of_domain`, `not_isKSuperirreducible_pred`, `not_isKSuperirreducible_pred_rat`, `not_isKSuperirreducible_pred_int`, `not_isKSuperirreducible_two_cubic_rat`, `not_isKSuperirreducible_two_cubic_int`, `not_isKSuperirreducible_two_of_natDegree_lt_four`) |
| **Section 4** (`Superirreducibility_over_Z,_Q_v7.tex:455-477`) | Equivalent $2$-superirreducibility criterion, Lemma 4.1, Theorem 4.2 with distinct norm factors, Corollary 4.3(1)–(2) `↔` forms & counterexample | [`SchinzelCriterion.lean`](Papers/arxiv_2409_16206/SchinzelCriterion.lean), [`GaloisAndExtensions.lean`](Papers/arxiv_2409_16206/GaloisAndExtensions.lean) (`polyNorm`, `not_irreducible_comp_iff_exists_root_quadratic`, `isKSuperirreducible_two_iff_forall_quadratic_ne_root`, `eq_of_polyNorm_eq_of_dvd_sub`, `comp_quadratic_eq_prod_polyNorm`, `comp_eq_prod_polyNorm_distinct`, `comp_eq_prod_polyNorm_distinct_witness`, `irreducible_comp_iff_irreducible_sub`, `not_irreducible_comp_iff_splits_sub`, `cor_4_3_2_counterexample`) |
| **Section 5** (`Superirreducibility_over_Z,_Q_v7.tex:506-526`, `555-563`) | Lemmas 5.3 & 5.4 and Mordell p. 23 descents for $X^4 + d Y^4 = Z^2$ ($d \in \{1, 2, p, 2p, 4p, -p\}$) | [`DescentQuartics.lean`](Papers/arxiv_2409_16206/DescentQuartics.lean) (`no_nontrivial_rat_sol_X4_add_Y4_eq_Z2`, `no_nontrivial_rat_sol_X4_add_2Y4_eq_Z2`, `no_nontrivial_rat_sol_X4_add_pY4_eq_Z2`, `no_nontrivial_rat_sol_X4_add_2pY4_eq_Z2`, `no_nontrivial_rat_sol_X4_add_4pY4_and_sub_pY4_eq_Z2`) |
| **Section 5** (`Superirreducibility_over_Z,_Q_v7.tex:595-597`) | $3$-descent in $\mathbb{Z}[\sqrt{6}]$ and $\mathbb{Z}[\sqrt{-2}]$ for $y^2 = x^3 + 6$ (`15552bp1`) | [`MordellCurveSix.lean`](Papers/arxiv_2409_16206/MordellCurveSix.lean) (`no_rat_sol_y2_eq_x3_add_6`, `weierstrassCurve_six_point_eq_zero`) |
| **Section 5** & **Thm. 1.3** (`Superirreducibility_over_Z,_Q_v7.tex:341-356`, `482-597`) | Theorem 5.1, Corollary 5.2 (monic & general), Capelli criteria, Theorem 1.3 families, referee elliptic-curve criterion & $y^2 = x^3 + x$ witness, Remarks 5.6 & 5.8, Theorem 5.9 & $4X^4 + 3$ witness, $X^n + a^n$ power-of-two criterion, $X^{6k} + 6 a^{6k}$ | [`QuarticSuperirred.lean`](Papers/arxiv_2409_16206/QuarticSuperirred.lean), [`GaloisAndExtensions.lean`](Papers/arxiv_2409_16206/GaloisAndExtensions.lean) (`not_isKSuperirreducible_of_even_terms`, `not_isKSuperirreducible_two_monic_quartic`, `not_isKSuperirreducible_two_quartic`, `isKSuperirreducible_two_X_pow_four_add_one`, `isKSuperirreducible_two_X_pow_four_add_two`, `isKSuperirreducible_two_X_pow_four_add_of_card_point_eq_two`, `card_weierstrassCurve_one_point_eq_two`, `isKSuperirreducible_two_X_pow_four_mul_add_coeff_mul_pow_four_iff`, `irreducible_X_pow_add_pow_iff_exists_two_pow`, `isKSuperirreducible_two_C_mul_X_pow_four_mul_add_C_rat`, `isKSuperirreducible_two_four_X_pow_four_add_three_rat`, `isKSuperirreducible_two_X_pow_six_mul_add_six_mul_pow`, `intro_fraction_field_counterexample`) |
| **Section 6** & **Thm. 1.5** (`Superirreducibility_over_Z,_Q_v7.tex:361-363`, `608-681`) | Weak $2$-superirreducibility (Def. 6.1), Pellet irreducibility & discriminant of $X^{2k+1} + 2X + 1$, Corollary 6.3 stem-field repair, Theorems 1.5 & 6.2, Galois groups of $X^4 + 16$ and $X^3 + 2X + 1$ | [`OddWeakSuperirred.lean`](Papers/arxiv_2409_16206/OddWeakSuperirred.lean), [`GaloisAndExtensions.lean`](Papers/arxiv_2409_16206/GaloisAndExtensions.lean) (`trinomialInt`, `trinomialRat`, `irreducible_trinomialInt`, `discr_trinomialInt`, `odd_discr_trinomialInt`, `exists_odd_denom_ringOfIntegers_adjoin`, `irreducible_rat_trinomialInt_comp_monomial`, `irreducible_int_trinomialInt_comp_monomial_iff`, `irreducible_int_trinomialInt_comp_three_X_sq_add_one`, `isKSuperirreducible_two_X_pow_four_add_sixteen`, `gal_X_pow_four_add_sixteen_equiv`, `not_isKSuperirreducible_two_X_pow_three_add_two_X_add_one`, `gal_X_pow_three_add_two_X_add_one_equiv_perm_fin_three`) |

## Formalization Notes

This section records the statement discrepancies encountered while formalizing `arXiv:2409.16206v2` (`Superirreducibility_over_Z,_Q_v7.tex`), together with compiling public Lean 4 counterexamples and proved repaired formulations.

---

### 1. Proposition 2.1: Boundary Cases $n = 0$ and $(n, k) = (1, 0)$

- **Compiled source location**: `Superirreducibility_over_Z,_Q_v7.tex:381-387` (Section 2, Proposition 2.1).
- **Source statement**: For any integral domain $R$, any polynomial $f(x) \in R[x]$ of degree $n$, and any integer $k \ge 0$, $f$ is not $(n + k)$-superirreducible over $R$.
- **Discrepancy**: Two boundary cases require side conditions:
  1. When $n = 0$ (an irreducible constant in $R$, such as $f(X) = 2 \in \mathbb{Z}[X]$), $f \circ g = f$ is constant and irreducible for every polynomial $g$, so $f$ is $(0 + k)$-superirreducible for every $k \ge 0$ (in the source proof, $g(x) = x^k f(x) + x$ has degree $1 \neq 0$ when $k = 0$, and $f(g(x)) = f(x)$ remains irreducible).
  2. When $n = 1$ and $k = 0$ over a field $R = F$ (such as $f(X) = X \in \mathbb{Q}[X]$), every irreducible polynomial over $F$ is $1$-superirreducible (for linear $f$, $f \circ g$ is again linear whenever $\deg g = 1$, and $g(x) = f(x) + x$ can have degree $0$, e.g., when $f(x) = -x + 1$).
- **Compiling Lean counterexamples** ([`Defs.lean`](Papers/arxiv_2409_16206/Defs.lean)):
  - `Papers.arxiv_2409_16206.prop_degs1_2_counterexample_zero`: proves `(C 2 : ℤ[X]).natDegree = 0` and `IsKSuperirreducible (0 + k) (C 2 : ℤ[X])` for every $k : \mathbb{N}$.
  - `Papers.arxiv_2409_16206.prop_degs1_2_counterexample_one`: proves `(X : ℚ[X]).natDegree = 1` and `IsKSuperirreducible (1 + 0) (X : ℚ[X])`.
- **Repaired Lean theorems** ([`Defs.lean`](Papers/arxiv_2409_16206/Defs.lean)):
  - `Papers.arxiv_2409_16206.not_isKSuperirreducible_add_of_natDegree_eq`: assumes `1 ≤ n` and `2 ≤ n + k` and proves `¬ IsKSuperirreducible (n + k) f`.
  - `Papers.arxiv_2409_16206.not_isKSuperirreducible_one_int_of_natDegree_eq_one`: proves separately that over $\mathbb{Z}$, every degree-$1$ polynomial fails $1$-superirreducibility.

---

### 2. Corollary 4.3(2): Reducibility vs. Complete Splitting of $f(g(t))$ over $\mathbb{Q}$

- **Compiled source location**: `Superirreducibility_over_Z,_Q_v7.tex:471-477` (Section 4, Corollary 4.3(2)).
- **Source statement**: For a monic irreducible polynomial $f(x) \in \mathbb{Q}[x]$ with root $\alpha$ in its splitting field and a quadratic polynomial $g(t) \in \mathbb{Q}[t]$, if $g(t) - \alpha$ splits over $\mathbb{Q}(\alpha)$, then $f(g(t))$ splits over $\mathbb{Q}$.
- **Discrepancy**: By Theorem 4.2 (`Superirreducibility_over_Z,_Q_v7.tex:465-467`), when $g(t) - \alpha = a (t - \beta_1)(t - \beta_2)$ splits into linear factors over $\mathbb{Q}(\alpha)$, the composition $f(g(t))$ factors over $\mathbb{Q}$ as $a^d N_{\mathbb{Q}(\alpha)/\mathbb{Q}}(t - \beta_1) \, N_{\mathbb{Q}(\alpha)/\mathbb{Q}}(t - \beta_2)$, where each norm factor is monic and irreducible over $\mathbb{Q}$ of degree $[\mathbb{Q}(\alpha) : \mathbb{Q}] = \deg f$. Whenever $\deg f \ge 2$, $f(g(t))$ is reducible over $\mathbb{Q}$ rather than splitting into linear factors over $\mathbb{Q}$.
- **Compiling Lean counterexample** ([`SchinzelCriterion.lean`](Papers/arxiv_2409_16206/SchinzelCriterion.lean)):
  - `Papers.arxiv_2409_16206.cor_4_3_2_counterexample`: takes $f(X) = X^2 - 2 \in \mathbb{Q}[X]$ and $g(X) = X^2 - X - 2 \in \mathbb{Q}[X]$. For any root $\alpha$ of $f$ in `f.SplittingField`, $g(X) - \alpha = (X - (1 + \alpha))(X + \alpha)$ splits over $\mathbb{Q}(\alpha)$, whereas $f(g(X)) = (X^2 - 2X - 1)(X^2 - 2)$ has no rational roots and does not split over $\mathbb{Q}$.
- **Repaired Lean theorems** ([`SchinzelCriterion.lean`](Papers/arxiv_2409_16206/SchinzelCriterion.lean), [`GaloisAndExtensions.lean`](Papers/arxiv_2409_16206/GaloisAndExtensions.lean)):
  - `Papers.arxiv_2409_16206.not_irreducible_comp_of_splits_sub`: proves `¬ Irreducible (f.comp g)` over $\mathbb{Q}$ when $g(t) - \alpha$ splits over $\mathbb{Q}(\alpha)$.
  - `Papers.arxiv_2409_16206.not_irreducible_comp_iff_splits_sub`: proves the full equivalence `¬ Irreducible (f.comp g) ↔ (g.map (algebraMap ℚ ℚ⟮α⟯) - C α₀).Splits`.

---

### 3. Theorem 5.1: Lower Bound $N \ge 2$

- **Compiled source location**: `Superirreducibility_over_Z,_Q_v7.tex:486-492` (Section 5, Theorem 5.1).
- **Source statement**: If $f(x) \in \mathbb{Q}[x]$ has degree $2N$, its linear term has nonzero coefficient, and all of its other odd-degree terms have zero coefficients, then $f(x)$ is not $N$-superirreducible.
- **Discrepancy**: The hypothesis omits $N \ge 2$. When $N = 1$, $2N = 2$ and there are no odd-degree terms of degree $\ge 3$, while every irreducible quadratic polynomial over $\mathbb{Q}$ is $1$-superirreducible over $\mathbb{Q}$ (in the source proof, $g(x) = -a^{-1} F(x)$ has degree $N = 1$, giving a linear substitution when $N = 1$).
- **Compiling Lean counterexample** ([`QuarticSuperirred.lean`](Papers/arxiv_2409_16206/QuarticSuperirred.lean)):
  - `Papers.arxiv_2409_16206.thm_eventerms_counterexample`: shows that $f(X) = X^2 + X + 1 \in \mathbb{Q}[X]$ has degree $2 = 2 \cdot 1$, linear coefficient $1 \neq 0$, and zero coefficients on all higher odd powers, yet `IsKSuperirreducible 1 (X ^ 2 + X + 1 : ℚ[X])`.
- **Repaired Lean theorem** ([`QuarticSuperirred.lean`](Papers/arxiv_2409_16206/QuarticSuperirred.lean)):
  - `Papers.arxiv_2409_16206.not_isKSuperirreducible_of_even_terms`: assumes `2 ≤ N` and proves `¬ IsKSuperirreducible N f`.

---

### 4. Remark 5.8: Irreducibility Condition for $X^{4k} + D a^4$

- **Compiled source location**: `Superirreducibility_over_Z,_Q_v7.tex:573-575` (Section 5, Remark 5.8).
- **Source statement**: States that all polynomials in the families $\{x^{4k} + a^4\}$, $\{x^{4k} + 2a^4\}$, $\{x^{4k} - 3a^4\}$, $\{x^{4k} + 6a^4\}$, and $\{x^{4k} + 7a^4\}$ ($k \ge 1$, $a \in \mathbb{Q}^{\times}$) are $2$-superirreducible over $\mathbb{Q}$.
- **Discrepancy**: Because $2$-superirreducibility requires $f$ itself to be irreducible, $x^{4k} + D a^4$ must first be irreducible over $\mathbb{Q}$. When $k$ has an odd prime factor $p$, $x^{4k} + a^4$ is divisible by $x^{4k/p} + a^{4k/p}$ and is therefore reducible over $\mathbb{Q}$ (as noted in `Superirreducibility_over_Z,_Q_v7.tex:591-592`, formalized in `Papers.arxiv_2409_16206.irreducible_X_pow_add_pow_iff_exists_two_pow`).
- **Compiling Lean counterexample** ([`QuarticSuperirred.lean`](Papers/arxiv_2409_16206/QuarticSuperirred.lean)):
  - `Papers.arxiv_2409_16206.rmk_deg4best_counterexample`: for $k = 3, D = 1, a = 1$, proves `¬ IsKSuperirreducible 2 (X ^ (4 * 3) + C ((1 : ℚ) ^ 4) : ℚ[X])` via $X^{12} + 1 = (X^4 + 1)(X^8 - X^4 + 1)$.
- **Repaired Lean theorems** ([`QuarticSuperirred.lean`](Papers/arxiv_2409_16206/QuarticSuperirred.lean), [`GaloisAndExtensions.lean`](Papers/arxiv_2409_16206/GaloisAndExtensions.lean)):
  - `Papers.arxiv_2409_16206.isKSuperirreducible_two_X_pow_four_mul_add_coeff_mul_pow_four` and `Papers.arxiv_2409_16206.isKSuperirreducible_two_X_pow_four_mul_add_coeff_mul_pow_four_iff`: prove that for $D \in \{1, 2, -3, 6, 7\}$, $k \ge 1$, and $a \neq 0$, `IsKSuperirreducible 2 (X ^ (4 * k) + C (D * a ^ 4) : ℚ[X]) ↔ Irreducible (X ^ (4 * k) + C (D * a ^ 4) : ℚ[X])`.
  - `Papers.arxiv_2409_16206.isKSuperirreducible_two_X_pow_four_mul_two_pow_add_coeff_mul_pow_four`: proves both irreducibility and $2$-superirreducibility unconditionally over $\mathbb{Q}$ when $k = 2^m$ ($m : \mathbb{N}$).

---

### 5. Theorem 5.9: Norm Equation, Rational Descent, and Integer Content for $a X^{4k} + b$

- **Compiled source location**: `Superirreducibility_over_Z,_Q_v7.tex:580-586` (Section 5, Theorem 5.9).
- **Source statement**: For coprime integers $a, b$, the polynomial $f(x) = a x^{4k} + b$ is $2$-superirreducible over $\mathbb{Z}$ if it is irreducible and either $a$ is a non-square modulo $b$ or $b$ is a non-square modulo $a$.
- **Discrepancy**: Three issues affect the argument and statement:
  1. *Norm equation*: For a root $\alpha$ of $a X^{4k} + b = 0$ and quadratic $g(X) = B X^2 + C_1 X + D$, taking norms of $(2B\beta + C_1)^2 = m\alpha + n$ ($m = 4B$, $n = C_1^2 - 4BD$) yields $a (n^{2k})^2 + b (m^{2k})^2 = a z^2$ (`Papers.arxiv_2409_16206.genquartics_norm_identity`), rather than $a x^2 + b y^2 - z^2 = 0$; moreover, $a X^2 + b Y^2 = a Z^2$ always admits the integer solution $(X, Y, Z) = (ab - 1, 2a, ab + 1)$ (`Papers.arxiv_2409_16206.ternary_diag_universal_sol`).
  2. *Failure over both $\mathbb{Q}$ and $\mathbb{Z}$*: Even when $\gcd(a, b) = 1$, $a X^{4k} + b$ is irreducible, and $b$ is a non-square modulo $a$, the equation $a X^4 + b Y^4 = a Z^2$ can have non-trivial rational solutions that produce reducible compositions over both $\mathbb{Z}$ and $\mathbb{Q}$. For $a = 9, b = 11, k = 1$, $\gcd(9, 11) = 1$, $9X^4 + 11$ is irreducible over $\mathbb{Z}$ and $\mathbb{Q}$, and $11 \equiv 2 \pmod{9}$ is a non-square modulo $9$, yet $(9X^4 + 11) \circ (30X^2 + 14X) = (13500X^4 + 9900X^3 + 1320X^2 - 198X + 11)(540X^4 + 612X^3 + 204X^2 + 18X + 1)$ over both $\mathbb{Z}$ and $\mathbb{Q}$.
  3. *Integer content over $\mathbb{Z}$*: Even when $a X^{4k} + b$ is irreducible over $\mathbb{Z}$ and $\mathbb{Q}$ and $(a X^{4k} + b) \circ g$ remains irreducible over $\mathbb{Q}$, non-monic substitutions $g(X) \in \mathbb{Z}[X]$ can introduce non-unit integer content. For $a = 2, b = 3, k = 1$, $\gcd(2, 3) = 1$, $2$ is a non-square modulo $3$, $2X^4 + 3$ is irreducible over $\mathbb{Z}$ and $\mathbb{Q}$, and $(2X^4 + 3) \circ (5X^2 + 1)$ is irreducible over $\mathbb{Q}$, yet $(2X^4 + 3) \circ (5X^2 + 1) = 5(250X^8 + 200X^6 + 60X^4 + 8X^2 + 1)$ is reducible in $\mathbb{Z}[X]$.
- **Compiling Lean counterexamples** ([`QuarticSuperirred.lean`](Papers/arxiv_2409_16206/QuarticSuperirred.lean)):
  - `Papers.arxiv_2409_16206.genquartics_norm_identity` and `Papers.arxiv_2409_16206.ternary_diag_universal_sol`.
  - `Papers.arxiv_2409_16206.thm_genquartics_counterexample_rat_and_int`: $f(X) = 9 X^4 + 11$, $g(X) = 30 X^2 + 14 X$.
  - `Papers.arxiv_2409_16206.thm_genquartics_counterexample_int_content`: $f(X) = 2 X^4 + 3$, $g(X) = 5 X^2 + 1$.
- **Repaired Lean theorems & non-monic witnesses** ([`QuarticSuperirred.lean`](Papers/arxiv_2409_16206/QuarticSuperirred.lean), [`GaloisAndExtensions.lean`](Papers/arxiv_2409_16206/GaloisAndExtensions.lean)):
  - `Papers.arxiv_2409_16206.isKSuperirreducible_two_C_mul_X_pow_four_mul_add_C_rat`: over $\mathbb{Q}$, if $a \neq 0$, $k \ge 1$, $a X^{4k} + b$ is irreducible over $\mathbb{Q}$, and $a x^4 + b y^4 = a z^2$ has no non-trivial rational solution ($x = 0 \lor y = 0$), then $a X^{4k} + b$ is $2$-superirreducible over $\mathbb{Q}$.
  - `Papers.arxiv_2409_16206.irreducible_C_mul_X_pow_four_mul_add_C_comp_of_isPrimitive` and `Papers.arxiv_2409_16206.irreducible_C_mul_X_pow_four_mul_add_C_comp_of_monic`: prove irreducibility in $\mathbb{Z}[X]$ for primitive (and in particular monic, when $\gcd(|a|, |b|) = 1$) degree-$\le 2$ integer substitutions.
  - `Papers.arxiv_2409_16206.isKSuperirreducible_two_four_X_pow_four_add_three_rat` and `Papers.arxiv_2409_16206.irreducible_four_X_pow_four_add_three_comp_monic_int`: concrete non-monic ($a = 4, b = 3$) witnesses satisfying all hypotheses.

---

### 6. Corollary 6.3: Stem Field $\mathbb{Q}(\theta)$ vs. Splitting Field of $X^{2k+1} + 2X + 1$

- **Compiled source location**: `Superirreducibility_over_Z,_Q_v7.tex:628-632` (Section 6, Corollary 6.3).
- **Source statement**: Let $\theta$ be a root of $f(x) = x^{2k+1} + 2x + 1$. Since the discriminant of $x^{2k+1} + 2x + 1$ is odd, all elements of the ring of integers of the splitting field for $f$ take the form $\frac{a_0 + a_1 \theta + \dots + a_{2k} \theta^{2k}}{m}$ with $a_i \in \mathbb{Z}$, for some fixed odd $m$.
- **Discrepancy**: Proposition 9.1 of Janusz's *Algebraic Number Fields* applies to the simple stem extension $K = \mathbb{Q}(\theta)$ of degree $2k + 1$ generated by a root $\theta$ of $f$: the $\mathbb{Z}$-span $\mathbb{Z}[\theta] = \bigoplus_{i=0}^{2k} \mathbb{Z}\theta^i$ has finite odd index $m = [\mathcal{O}_{\mathbb{Q}(\theta)} : \mathbb{Z}[\theta]]$ dividing $\mathrm{disc}(f)$, so every element of $\mathcal{O}_{\mathbb{Q}(\theta)}$ has the stated form. When the splitting field $L$ of $f$ strictly contains $\mathbb{Q}(\theta)$, $[L : \mathbb{Q}] > 2k + 1$, so elements of $\mathcal{O}_L \setminus \mathbb{Q}(\theta)$ are not $\mathbb{Q}$-linear combinations of $1, \theta, \dots, \theta^{2k}$ for any denominator $m \neq 0$. Specifically, for $k = 2$, $f_2(X) = X^5 + 2X + 1$ has a real root in $(-1, 0)$ (so $\mathbb{Q}(\theta)$ embeds into $\mathbb{R}$), whereas $f_2$ does not split over $\mathbb{R}$, giving $[L : \mathbb{Q}] > 5$.
- **Compiling Lean counterexample** ([`OddWeakSuperirred.lean`](Papers/arxiv_2409_16206/OddWeakSuperirred.lean)):
  - `Papers.arxiv_2409_16206.cor_algint_splittingField_counterexample`: proves that for $f_2(X) = X^5 + 2X + 1$, for every root $\theta$ of $f_2$ in `f₂.SplittingField`, there exists $\eta \in \mathcal{O}_{f_2.\mathrm{SplittingField}}$ that cannot be written as $m^{-1} \sum_{i=0}^4 a_i \theta^i$ for any $m \in \mathbb{Z} \setminus \{0\}$ and $a_i \in \mathbb{Z}$.
- **Repaired Lean theorems** ([`OddWeakSuperirred.lean`](Papers/arxiv_2409_16206/OddWeakSuperirred.lean)):
  - `Papers.arxiv_2409_16206.exists_odd_denom_ringOfIntegers_adjoin` and `Papers.arxiv_2409_16206.exists_odd_denom_isIntegral_adjoinRoot`: prove that for every $k \ge 2$ and any root $\theta$ of `trinomialRat k` in a characteristic-zero field $L$, there exists a positive odd natural number $m$ such that every element of `NumberField.RingOfIntegers ℚ⟮θ⟯` has the form $m^{-1} \sum_{i=0}^{2k} A_i \theta^i$ with $A_i \in \mathbb{Z}$.

---

### 7. Theorems 1.5 and 6.2: Integer Content of $f_k(a X^2 + b)$ over $\mathbb{Z}$

- **Compiled source location**: `Superirreducibility_over_Z,_Q_v7.tex:361-363` (Section 1, Theorem 1.5) and `Superirreducibility_over_Z,_Q_v7.tex:618-620` (Section 6, Theorem 6.2).
- **Source statement**: Theorem 1.5 states that for $k \ge 2$ and $f_k(x) = x^{2k+1} + 2x + 1$, whenever $a, b \in \mathbb{Z}$ with $a \neq 0$, the polynomial $f_k(a x^2 + b)$ is irreducible over $\mathbb{Z}$; Theorem 6.2 states that for $k \ge 2$, all polynomials $x^{2k+1} + 2x + 1$ are weakly $2$-superirreducible over $\mathbb{Z}$.
- **Discrepancy**: The mod-$2$ and mod-$4$ descent in $\mathbb{Z}[\theta]$ proves that $f_k(a x^j + b)$ has no non-trivial factorization over $\mathbb{Q}$ for all $a, b \in \mathbb{Z}$ with $a \neq 0$ and $1 \le j \le 2$. Over $\mathbb{Z}$, however, a polynomial in $\mathbb{Z}[x]$ of positive degree is irreducible if and only if it is both primitive and irreducible over $\mathbb{Q}$. Because $f_k(a x^j + b) \equiv f_k(b) \pmod{a}$, any prime dividing both $a$ and $f_k(b)$ divides every coefficient of $f_k(a x^j + b)$ in $\mathbb{Z}[x]$. For $a = 2, b = 1$ (where $f_k(1) = 4$), $f_k(2 x^2 + 1)$ is divisible by the non-unit constant $2 \in \mathbb{Z}[x]$ and is therefore reducible over $\mathbb{Z}$.
- **Compiling Lean counterexample** ([`OddWeakSuperirred.lean`](Papers/arxiv_2409_16206/OddWeakSuperirred.lean)):
  - `Papers.arxiv_2409_16206.thm_deg5v1_and_mainweak_int_counterexample`: proves for every $k \ge 2$ that `¬ Irreducible ((trinomialInt k).comp (C 2 * X ^ 2 + 1))` in $\mathbb{Z}[X]$ and `¬ IsWeaklyKSuperirreducible 2 (trinomialInt k)`.
- **Repaired Lean theorems & witnesses** ([`OddWeakSuperirred.lean`](Papers/arxiv_2409_16206/OddWeakSuperirred.lean), [`GaloisAndExtensions.lean`](Papers/arxiv_2409_16206/GaloisAndExtensions.lean)):
  - `Papers.arxiv_2409_16206.irreducible_rat_trinomialInt_comp_quad` and `Papers.arxiv_2409_16206.irreducible_rat_trinomialInt_comp_monomial`: prove irreducibility over $\mathbb{Q}$ for all $k \ge 2$, $a \in \mathbb{Z} \setminus \{0\}$, $b \in \mathbb{Z}$, and $1 \le j \le 2$.
  - `Papers.arxiv_2409_16206.irreducible_int_trinomialInt_comp_quad_iff` and `Papers.arxiv_2409_16206.irreducible_int_trinomialInt_comp_monomial_iff`: prove the sharp equivalence over $\mathbb{Z}$, `Irreducible ((trinomialInt k).comp (C a * X ^ j + C b)) ↔ IsCoprime a ((trinomialInt k).eval b)`.
  - `Papers.arxiv_2409_16206.irreducible_int_trinomialInt_comp_monic_quad` and `Papers.arxiv_2409_16206.irreducible_int_trinomialInt_comp_three_X_sq_add_one`: prove irreducibility in $\mathbb{Z}[X]$ unconditionally for $X^2 + b$ and for the non-monic substitution $3 X^2 + 1$.

---

### 8. Section 1 prose remark: $2$-Superirreducibility over Fraction Field $F$ vs. Domain $R$

- **Compiled source location**: `Superirreducibility_over_Z,_Q_v7.tex:334` (Section 1).
- **Source statement**: States that if $f(x)$ is $2$-superirreducible over the fraction field $F$ of a domain $R$, then $f(x)$ must also be $2$-superirreducible over $R$.
- **Discrepancy**: Even when $f \in \mathbb{Z}[x]$ is monic and $2$-superirreducible over $\mathbb{Q}$, substituting a non-monic quadratic $g \in \mathbb{Z}[x]$ can introduce non-unit integer content in $f(g(x)) \in \mathbb{Z}[x]$. For $f(X) = X^4 + 1$, $f$ is $2$-superirreducible over $\mathbb{Q}$, yet $(X^4 + 1) \circ (2 X^2 + 1) = 2 (8 X^8 + 16 X^6 + 12 X^4 + 4 X^2 + 1)$ is divisible by $2$ and therefore reducible in $\mathbb{Z}[X]$.
- **Compiling Lean counterexamples** ([`Defs.lean`](Papers/arxiv_2409_16206/Defs.lean), [`QuarticSuperirred.lean`](Papers/arxiv_2409_16206/QuarticSuperirred.lean)):
  - `Papers.arxiv_2409_16206.not_isKSuperirreducible_two_X_pow_four_add_one_int`: proves `¬ IsKSuperirreducible 2 (X ^ 4 + 1 : ℤ[X])` via $g(X) = 2 X^2 + 1$.
  - `Papers.arxiv_2409_16206.intro_fraction_field_counterexample`: proves jointly `IsKSuperirreducible 2 (X ^ 4 + 1 : ℚ[X]) ∧ ¬ IsKSuperirreducible 2 (X ^ 4 + 1 : ℤ[X])`.
- **Repaired Lean theorems** ([`Defs.lean`](Papers/arxiv_2409_16206/Defs.lean)):
  - `Papers.arxiv_2409_16206.irreducible_int_comp_iff_isPrimitive_of_isKSuperirreducible_rat` and `Papers.arxiv_2409_16206.irreducible_int_comp_of_isKSuperirreducible_rat_of_monic`: prove that when $f \in \mathbb{Z}[X]$ has positive degree and is $k$-superirreducible over $\mathbb{Q}$, $f \circ g$ ($0 < \deg g \le k$) is irreducible in $\mathbb{Z}[X]$ if and only if $f \circ g$ is primitive (in particular whenever $f$ and $g$ are monic).
