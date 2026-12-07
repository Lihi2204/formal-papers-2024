# Towards Verified Polynomial Factorisation (`arXiv:2409.09533`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of James H. Davenport, *"Towards Verified Polynomial Factorisation"* (`arXiv:2409.09533`, 2024).

## Source & Attribution

- **Title**: *Towards Verified Polynomial Factorisation*
- **Author(s)**: James H. Davenport
- **Copyright**: Copyright © 2024 James H. Davenport (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.09533 (`arXiv:2409.09533v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper studies how a proof assistant can verify polynomial factorisation and irreducibility certificates in $\mathbb{Z}[X]$ produced by a computer algebra system:

1. **Factorisation and irreducibility certificates** (Sections 1 and 3): Bézout square-free certification ($\lambda f + \mu f' = 1$), verified irreducible factorisations (`Problem 1`, `eq:1`), and four irreducibility certificate hierarchies (`Simple`, `pre-Musser`, `Simple post-Musser`, and `Complex post-Musser`), plus a leading-coefficient-normalized pre-Musser certificate for non-monic primitive polynomials.
2. **Irreducibility modulo $p$ and distinct-degree factorisation** (Section 4): Theorem 1 (`Thm:DD`), Cantor–Zassenhaus Distinct-Degree Factorisation (Algorithm 1, `CZ1`), repeated squaring with intermediate modular reductions (Remark 1, `R1`/`CZ2`), the square-free-free irreducibility corollary, and Bézout modular irreducibility verification.
3. **Mignotte's $L^2$ norm lemma and factor coefficient bounds** (Section 5): Mignotte's Lemma 1a including the explicit expansions `(L1a)`, `(L1b)`, `(L1a-bis)`, `(L1b-bis)` and a witness for the summand inequality remark, together with an unconditional self-contained proof of Landau's inequality and Mignotte's factor coefficient bounds supplying assertion P.3.

## Module Structure

- `Papers/arxiv_2409_09533.lean` — root re-export module for `Papers.arxiv_2409_09533`.
- `Papers/arxiv_2409_09533/MignotteBound.lean` — Section 5: polynomial $L^2$ norm, equations `(L1a)`–`(L1b-bis)`, Mignotte Lemma 1a, Landau's inequality, and unconditional Mignotte factor coefficient bounds.
- `Papers/arxiv_2409_09533/DistinctDegree.lean` — Section 4: monic GCD, Theorem 1 (`Thm:DD`), Algorithm 1 (`CZ1`), Remark 1 (`R1`/`CZ2`) with binary modular exponentiation `powMod`, the irreducibility corollary without square-free assumption, and Bézout modular irreducibility verification.
- `Papers/arxiv_2409_09533/Certificates.lean` — Sections 1 and 3: Bézout square-free certification, `FactorisationCert`, symmetric modular lift `symModPoly`, uniqueness of monic Hensel lifts `hensel_unique_monic`, soundness of all certificate structures, and compiling counterexamples for omitted monicity / modular square-free hypotheses.
- `Papers/arxiv_2409_09533/Examples.lean` — worked examples and non-degenerate witnesses: Swinnerton-Dyer splitting of $X^4 + 1$ modulo every prime (and its lack of `SimpleCert` / `SimplePostMusserCert`), end-to-end irreducibility proofs for $X^4 + 1$, $X^4 + 2X^3 - X^2 + 2X - 1$, $X^2 + 1$, and $2X^2 + 1$, and a `FactorisationCert` on $(X^2 + 1)(X^4 + 1)$.

## Main Results

All declarations live in `namespace Papers.arxiv_2409_09533`.

| Paper Reference (`main.tex`) | Lean Declaration | Summary |
| --- | --- | --- |
| Section 1 (`main.tex:89`) | `squarefree_of_bezout_derivative` | $\lambda f + \mu f' = 1 \implies \mathrm{Squarefree}\,f$ |
| Problem 1 (`prob:fact`, `eq:1`, `main.tex:72-74,111-121`) | `FactorisationCert`, `FactorisationCert.exists_irreducible_factorisation`, `factorisationCert_example` | Verified irreducible factorisation $f = \prod f_i$ in $\mathbb{Z}[X]$ |
| Section 3.1 (`C:Simple`, `main.tex:125-127`) | `SimpleCert`, `SimpleCert.irreducible`, `SimpleCert.irreducible_of_monic`, `simpleCert_X_sq_add_one` | Irreducibility mod $p$ ($p \nmid \mathrm{lc}(f)$) implies irreducibility in $\mathbb{Z}[X]$ |
| Section 3.2 (`C:preM`, `main.tex:128-136`) | `hensel_unique_monic`, `PreMusserCert`, `PreMusserCert.irreducible`, `PreMusserNonMonicCert`, `PreMusserNonMonicCert.irreducible` | Hensel lift mod $p^n$ + Mignotte bound + subset divisibility test |
| Section 3.3 (`C:M`, `main.tex:137-147`) | `HasSubsetDegreeSum`, `SimplePostMusserCert`, `SimplePostMusserCert.irreducible`, `simplePostMusserCert_classic_deg4` | Multi-prime Musser degree-compatibility irreducibility certificate |
| Section 3.3 (`main.tex:147`) | `X_pow_four_add_one_splits_into_quadratics_mod_prime`, `no_simpleCert_X_pow_four_add_one`, `no_simplePostMusserCert_X_pow_four_add_one` | $X^4 + 1$ splits into two monic quadratics mod every prime $p$ |
| Section 3.4 (`C:Complex`, `main.tex:148-154`) | `ComplexPostMusserCert`, `ComplexPostMusserCert.irreducible`, `complexPostMusserCert_X_pow_four_add_one` | Combined Musser degree elimination and Hensel subset verification |
| Theorem 1 (`Thm:DD`, `main.tex:158-164`) | `X_pow_card_pow_sub_X_eq_prod_monicIrreducible` | $X^{q^i} - X$ equals the product of monic irreducibles in $\mathbb{F}_q[X]$ of degree dividing $i$ |
| Algorithm 1 (`CZ1`, `main.tex:166-176`) | `ddfRem`, `ddfFactor`, `ddfFactor_eq_prod_monicIrreducible_of_degree`, `ddf_prod_eq`, `ddfRem_eq_C_leadingCoeff_of_natDegree_le`, `ddf_full_factorization` | Correctness and termination of Distinct-Degree Factorisation |
| Remark 1 (`R1`/`CZ2`, `main.tex:177-183,191`) | `ddfFactor_eq_monicGcd_mod`, `powMod`, `powMod_eq_pow_mod`, `powMod_sub_X_mod_eq`, `monicGcd_powMod_sub_X_eq` | Modular reduction and binary repeated squaring modulo $f$ |
| Corollary to Theorem 1 (`main.tex:187-190`) | `irreducible_iff_forall_isCoprime_X_pow_sub_X`, `irreducible_iff_forall_monicGcd_mod_eq_one`, `irreducible_zmod_iff_forall_monicGcd_mod_eq_one`, `irreducible_zmod_iff_forall_monicGcd_powMod_eq_one` | Irreducibility iff $\gcd(f, X^{p^j} - X \bmod f) = 1$ for $1 \le j \le \lfloor n/2 \rfloor$ (no square-free hypothesis) |
| Section 4 (`main.tex:191`) | `irreducible_of_bezout_powMod` | Bézout modular irreducibility verification via `powMod` |
| Section 5.1 Lemma (`main.tex:204-250`) | `polyL2NormSq_X_add_C_mul_eq_L1a`, `norm_sq_mul_polyL2NormSq_X_add_inv_conj_mul_eq_L1b`, `summandL1a_ne_summandL1b_example`, `polyL2NormSq_X_add_C_mul_eq_L1a_bis`, `norm_sq_mul_polyL2NormSq_X_add_inv_conj_mul_eq_L1b_bis`, `mignotte_lemma_1a` | Mignotte Lemma 1a: $\|(X + \alpha)P\|_2 = |\alpha|\|(X + \bar\alpha^{-1})P\|_2$ and intermediate expansions |
| Section 5.2 (`main.tex:252-253`) | `landau_inequality`, `norm_coeff_le_choose_mul_rootMahlerMeasure`, `mignotte_factor_coeff_bound`, `mignotte_factor_coeff_bound_uniform`, `two_mul_abs_coeff_lt_of_mignotte` | Landau's inequality and unconditional Mignotte factor coefficient bounds |

## Formalization Notes

- **Monicity / leading-coefficient normalization in the pre-Musser and complex post-Musser certificates (Section 3.2 `C:preM`, `main.tex:128-136`; Section 3.4 `C:Complex`, `main.tex:148-154`, `arXiv:2409.09533`)**: Assertions P.1–P.4 in Section 3.2 (and their reuse in Section 3.4) do not explicitly require the lifted factors $f_j \in \mathbb{Z}[X]$ to be monic (or normalized against $\mathrm{lc}(f)$). Without requiring the lifted factors $f_j$ to be monic, assertions P.1–P.4 do not guarantee irreducibility even when $f$ is monic, primitive, square-free over $\mathbb{Z}$, and square-free modulo $p$: taking $f = X^2 - 1$, $p = 5$, $n = 2$, $f_0 = 2X - 2$, and $f_1 = 13X + 13$ satisfies P.1–P.4 literally (since $(2X - 2)(13X + 13) = 26(X^2 - 1) \equiv X^2 - 1 \pmod{25}$, every divisor of $X^2 - 1$ has coefficients in $\{-1, 0, 1\}$, and neither $2X - 2$ nor $-12X - 12$ divides $X^2 - 1$ in $\mathbb{Z}[X]$), while $X^2 - 1 = (X - 1)(X + 1)$ is reducible. This is formally witnessed in `Papers.arxiv_2409_09533.preMusser_without_monic_counterexample`. Accordingly, `PreMusserCert` and `ComplexPostMusserCert` require monic $f$ and monic lifted factors $f_j$, while `PreMusserNonMonicCert` formalizes the standard leading-coefficient-normalized version $f \equiv \mathrm{lc}(f)\prod f_j \pmod{p^n}$ for arbitrary primitive polynomials $f \in \mathbb{Z}[X]$ (witnessed on $2X^2 + 1$ in `preMusserNonMonicCert_two_X_sq_add_one`).
- **Square-freeness modulo $p$ in Hensel-based certificates (Section 2 Step 1, `main.tex:95`; Section 3.2 `C:preM`, `main.tex:128-136`, `arXiv:2409.09533`)**: The standing hypothesis from Section 2 Step 1 that $f \bmod p$ is square-free (used for uniqueness of Hensel lifting) is not repeated inside P.1–P.4, and is necessary even for monic $f$ and monic $f_j$: `Papers.arxiv_2409_09533.preMusser_without_squarefree_counterexample` proves that $f = X^2 + 16X = X(X + 16)$ with $p = 2$, $n = 6$, and $f_0 = f_1 = X + 8$ satisfies monicity and P.1–P.4 while being reducible. Both `PreMusserCert` and `ComplexPostMusserCert` carry the Section 2 Step 1 hypothesis `squarefree_mod : Squarefree (f.map (Int.castRingHom (ZMod p)))`.
