# Formalization of `arXiv:2409.06878`

> This formalization is of v6 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ronald Orozco López's paper *Deformed homogeneous polynomials and the deformed $q$-exponential operator* (journal/arXiv metadata title: *Deformed Homogeneous Polynomials and the Generalized $q$-Exponential Operator*), `arXiv:2409.06878`, published in *Communications in Mathematics* **34** (2026), no. 2, 7 (`https://doi.org/10.46298/cm.16723`).

All definitions, intermediate lemmas, propositions, theorems, corollaries, disproofs, and adjusted formulations across Sections 1–6.6 (`cimart.tex:46-1921`) are formalized in `namespace Papers.arxiv_2409_06878` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### Implicit Analytic Convergence and Non-Vanishing Domains

Where `cimart.tex` manipulates infinite $q$-series, infinite products, and the deformed $q$-exponential operator formally without repeating convergence or non-vanishing side conditions in individual statements, the Lean formalization exposes the sharp analytic hypotheses required to avoid Lean totalization artifacts (`tsum = 0` on non-summable series and `x / 0 = 0`):

- **Base and parameter convergence domains**: `‖q‖ < 1` (carrying forward the global convention of `cimart.tex:54, 244`), `‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖z‖ < 1)` for deformed $q$-exponential and ${}_2\Phi_1$/${}_2\mathrm{F}_1$ convergence (`BasicIdentities.lean`, `QDifferentialOps.lean`, `DeformedHypergeom.lean`, `DeformedPoly.lean`, `QExpOperator.lean`, `GenFuncsBinomial.lean`, `HeineTransform.lean`, `MehlerAndSrivastava.lean`, `PhiTransformations.lean`, `RogersFormulas.lean`), `‖u‖ ≤ 1` for joint $\mathbb{N} \times \mathbb{N}$ absolute summability in `deformedQExpOp_mul_deformedQExp` (`theo_opeE_prod_exp`), `deformedQExpOp_qPochhammerInf_mul` (`coro4`), `mehler_deformedHomogPoly` (`theo_mehler`), `srivastavaAgarwal_deformedHomogPoly` (`coro8`), `theo_rogers`, and `coro24`, and `< 1` norm bounds on $(a; q)_\infty^{-1}$ / $q$-binomial arguments (`‖z‖ < 1`, `‖x * t‖ < 1`, `‖a * x‖ < 1`, `‖t * z * x‖ < 1`, etc.). Note also three minor domain slips in `cimart.tex`: `cimart.tex:1165` (`theo_repre_DHP` / `deformedBasicHypergeomPoly_two_one`) writes `|b| < 1` instead of `‖x * b‖ < 1` and growth control on `(u, y * b)`; `cimart.tex:1291` (`theo_heine` / `heine_deformed_two_one`) writes `0 < |b| < 1` instead of `b ≠ 0`, `‖a‖ < 1`, `‖z‖ < 1`, `‖x * b‖ < 1`, and growth control on `(u, y * b)`; and `cimart.tex:1405` (`mehler_rogersSzego`) repeats `|t y w|` in place of `|t y z|` (`mehler_rogersSzego` includes all four bounds).
- **Non-vanishing denominators**: explicit guards `q ≠ 0`, `b ≠ 0`, `(q; q)_k ≠ 0`, and `∀ k : ℕ, c * q ^ k ≠ 1` (and `∀ k : ℕ, c + k ≠ 0` in `DeformedHypergeom.lean`) ensure all finite and infinite $q$-Pochhammer denominators remain nonzero. In `cimart.tex:67` (`eqn_iden1`), the stated restriction $a q^n \ne q^{-k}$ ($k = 1, 2, 3, \dots$) omits $k = 0$ ($a q^n \ne 1$); `qPochhammer_eq_qPochhammerInf_div` and `qPochhammer_eq_qPochhammerInf_div_of_forall` guard $(a q^n; q)_\infty \ne 0$ (via $a q^{n + k} \ne 1$ for all $k \in \mathbb{N}$). Finite-sum polynomial identities in `Defs.lean` and `DeformedPoly.lean` remain unguarded by `‖q‖ < 1` and hold over general commutative semirings/fields.

### Itemized Discrepancies, Counterexamples, and Repairs

Several sign, parameter, hypergeometric-index, and missing-hypothesis discrepancies in `cimart.tex` are disproved under standard Lean axioms (`*_cimart_false` / `not_tendsto_*`) and paired with proved, sharp amended theorems across all downstream sections (all dependent downstream claims are formalized using the amended statements):

### Section 1 (`BasicIdentities.lean`)

1. **`eqn_qbin_the` (`cimart.tex:98-103`, $q$-binomial theorem)**:
   - *Source statement*: writes ${}_1\phi_0(a; -; q, -z) = \frac{(az; q)_\infty}{(z; q)_\infty} = \sum_{n=0}^\infty \frac{(a; q)_n}{(q; q)_n} z^n$, placing $-z$ on the left-hand side against $+z$ in the infinite product and power series.
   - *Disproof*: `Papers.arxiv_2409_06878.qBinomial_cimart_neg_false` (at $a = 0, q = 1/2, z = 1/2$).
   - *Repair*: `Papers.arxiv_2409_06878.qBinomial_repaired` (using $+z$ consistently).

### Section 2 (`QDifferentialOps.lean`)

2. **`eqn_iden6` (`cimart.tex:228`, iterated $q$-derivative of $(a x, b x; q)_\infty$)**:
   - *Source statement*: omits the sign prefactor $(-1)^n$.
   - *Disproof*: `Papers.arxiv_2409_06878.iterate_chenLiuDeriv_qPochhammerInf_mul_cimart_false` (at $n = 1, a = 1, b = 0, q = 1/2, x = 1/2$).
   - *Repair*: `Papers.arxiv_2409_06878.iterate_chenLiuDeriv_qPochhammerInf_mul` (restoring $(-1)^n$).

### Section 3 (`DeformedHypergeom.lean`)

3. **Convergence/divergence theorem (`cimart.tex:318-324`, ${}_r\Phi_s$)**:
   - *Source statement*: claims divergence whenever $\lvert u q^{1 + s - r} \rvert > 1$, omitting $z \ne 0$, non-termination ($a_i q^k \ne 1$), and the entireness of the $u = 0$ case when $1 + s - r < 0$.
   - *Disproofs*: `Papers.arxiv_2409_06878.deformedBasicHypergeom_div_cimart_false_at_zero` (at $z = 0$) and `Papers.arxiv_2409_06878.deformedBasicHypergeom_div_cimart_false_terminating` (at $a_0 = 1, z = 1$).
   - *Repairs*: `Papers.arxiv_2409_06878.deformedBasicHypergeom_entire_of_norm_lt_one`, `Papers.arxiv_2409_06878.deformedBasicHypergeom_summable_of_norm_eq_one`, `Papers.arxiv_2409_06878.deformedBasicHypergeom_not_summable_of_one_lt_norm`, `Papers.arxiv_2409_06878.deformedBasicHypergeom_convergence_ne_zero`, and `Papers.arxiv_2409_06878.deformedBasicHypergeom_convergence_eq_zero`.

### Section 4 (`DeformedPoly.lean`)

4. **Inverse-base Rogers--Szegő specialization (`cimart.tex:419`, $\mathrm{R}_n(1, x; q, q \mid q)$)**:
   - *Source statement*: omits the prefactor $q^{\binom{n}{2}}$ when identifying $\mathrm{R}_n(1, x; q, q \mid q)$ with $\mathrm{h}_n(x \mid q^{-1})$.
   - *Disproof*: `Papers.arxiv_2409_06878.rogersSzegoUnivar_inv_cimart_false` (at $n = 2, x = 1, q = 2$).
   - *Repairs*: `Papers.arxiv_2409_06878.deformedHomogPoly₂_self_self` and `Papers.arxiv_2409_06878.deformedHomogPoly₂_self_self_eq_inv`.

5. **Stieltjes--Wigert specialization (`cimart.tex:171-175, 421`)**:
   - *Source statement*: drops the negation on $x$ in the specialization $\mathrm{R}_n(1, q x; 1, q^2 \mid q) = (q; q)_n \mathrm{S}_n(-x; q)$. At `cimart.tex:171-175`, the second equality $(q; q)_n \mathrm{S}_n(x; q) = {}_1\phi_1(q^{-n}; 0; q, -q^{n + 1} x)$ is internally consistent for $\mathrm{S}_n(+x; q)$, whereas the discrepancy is in the first equality $\mathrm{R}_n(1, q x; 1, q^2 \mid q) = (q; q)_n \mathrm{S}_n(-x; q) = {}_1\phi_1(q^{-n}; 0; q, +q^{n + 1} x)$ (and likewise at `cimart.tex:421`).
   - *Disproof*: `Papers.arxiv_2409_06878.deformedHomogPoly₂_stieltjesWigert_cimart_false` (at $n = 1, x = 1, q = 1/2$).
   - *Repairs*: `Papers.arxiv_2409_06878.deformedHomogPoly₂_stieltjesWigert` and `Papers.arxiv_2409_06878.deformedHomogPoly₂_stieltjesWigert_of_norm_lt_one`.

6. **Alternating $\sqrt{q}$-binomial formula for Exton polynomials (`cimart.tex:430`)**:
   - *Source statement*: writes $\sqrt{q}^{\binom{n}{2}}$ instead of $\sqrt{q}^{\binom{k}{2}}$ inside the $k$-sum.
   - *Disproof*: `Papers.arxiv_2409_06878.extonPoly_alt_cimart_false` (at $n = 2, x = 1, y = 0, q = 1/4$).
   - *Repairs*: `Papers.arxiv_2409_06878.extonPoly_eq_sum_sqrt` and `Papers.arxiv_2409_06878.extonPoly_eq_sum_sqrt_of_norm_lt_one`.

7. **Asymptotic limit $\lim_{n \to \infty} \mathrm{R}_n(1, x; u \mid q) = \mathrm{e}_q(x, u)$ (`cimart.tex:479-484`)**:
   - *Source statement*: assumes only $0 < \lvert q \rvert < 1$, which is insufficient without growth control on $(u, x)$.
   - *Disproof*: `Papers.arxiv_2409_06878.not_tendsto_deformedHomogPoly_at_one` (at $q = 1/2, u = 1, x = 1$, where $\mathrm{R}_n(1, 1; 1 \mid 1/2) \ge n + 1$).
   - *Repair*: `Papers.arxiv_2409_06878.tendsto_deformedHomogPoly_deformedQExp` (under $\lVert u \rVert < 1$, or $\lVert u \rVert \le 1$ and $\lVert x \rVert < 1$).

8. **Hypergeometric representation of $\mathrm{h}_n(x \mid q^{-1})$ (`cimart.tex:540-552`)**:
   - *Source statement*: retains an extraneous $q^{\binom{n}{2}}$ factor and writes malformed ${}_1\phi_1(q^{-n}, 0; -; q, q y)$ notation.
   - *Disproof*: `Papers.arxiv_2409_06878.rogersSzegoUnivar_inv_hypergeom_cimart_false` (at $n = 2, x = 1, q = 1/2$).
   - *Repair*: `Papers.arxiv_2409_06878.rogersSzegoUnivar_inv_eq_phi11`.

9. **${}_1\phi_1$ representation of $\mathrm{S}_n(x, y; q)$ (`cimart.tex:572-578`)**:
   - *Source statement*: writes argument $-q^{n + 1} y / x$ instead of $+q^{n + 1} y / x$.
   - *Disproof*: `Papers.arxiv_2409_06878.homogStieltjesWigert_phi11_cimart_false` (at $n = 1, x = 1, y = 1, q = 1/2$).
   - *Repair*: `Papers.arxiv_2409_06878.homogStieltjesWigert_eq_deformedPhi20_and_phi11`.

10. **Hypergeometric representation of $\mathrm{E}_n(x, y; q)$ (`cimart.tex:587-593`)**:
    - *Source statement*: gives a ${}_4\phi_2$ expression that fails to match $\mathrm{E}_n(x, y; q)$.
    - *Disproof*: `Papers.arxiv_2409_06878.extonPoly_phi42_cimart_false` (at $n = 1, x = 1, y = 1, q = 1/4$).
    - *Repairs*: `Papers.arxiv_2409_06878.extonPoly_eq_deformedPhi20_and_phi31` and `Papers.arxiv_2409_06878.extonPoly_eq_deformedPhi20_and_phi31_of_norm_lt_one` (proving the exact ${}_3\phi_1(q^{-n/2}, -q^{-n/2}, 0; -q^{1/2}; q^{1/2}, q^n y / x)$ representation).

### Section 5 (`QExpOperator.lean`)

11. **`prop_translation` (`cimart.tex:653`)**:
    - *Source typography*: writes $u, v$ in place of $u, y$ and omits the nonvanishing assumption $(q; q)_k \ne 0$ for $k \le n$.
    - *Formalization*: `Papers.arxiv_2409_06878.deformedQExpOp_pow` and `Papers.arxiv_2409_06878.deformedQExpOp_pow_of_norm_lt_one`.

12. **`eqn_ope_EII` (`cimart.tex:689-698`, Euler-II operator identity)**:
    - *Source statement*: writes $+a y$ instead of $-(a y)$ in the ${}_2\Phi_1$ argument.
    - *Disproof*: `Papers.arxiv_2409_06878.deformedQExpOp_qPochhammerInf_cimart_false` (at $a = 1, x = 0, y = 1/2, u = 1, q = 1/2$).
    - *Repairs*: `Papers.arxiv_2409_06878.deformedQExpOp_qPochhammerInf` and `Papers.arxiv_2409_06878.deformedQExpOp_qPochhammerInf_of_norm_lt_one`.

13. **`coro3` / `eqn_coro2b` (`cimart.tex:739-745`)**:
    - *Source statement*: omits the numerator factor $(b x; q)_k$.
    - *Disproof*: `Papers.arxiv_2409_06878.deformedQExpOp_qPochhammerInf_div_cimart_false` (at $a = 1/2, b = 1/2, x = 1, y = -1/2, u = 1, q = 1/2$).
    - *Repair*: `Papers.arxiv_2409_06878.deformedQExpOp_qPochhammerInf_div'`.

### Section 6.1 (`GenFuncsBinomial.lean`)

14. **`coro5` specialization at $v = q^2$ (`cimart.tex:845-854, 865-871`)**:
    - *Source statement*: writes $(y z; q)_\infty^{-1}$, $\sqrt{y z}$, $\sqrt{y z q}$, and $q^2 x z$ instead of $(q y z; q)_\infty^{-1}$, $\sqrt{q y z}$, $\sqrt{q^2 y z}$, and $q x z$.
    - *Disproof*: `Papers.arxiv_2409_06878.theo_v_gen_func_sq_cimart_false`.
    - *Repairs*: `Papers.arxiv_2409_06878.theo_v_gen_func_sq_of_sq` and `Papers.arxiv_2409_06878.theo_v_gen_func_sq`.

15. **`coro5` specialization at $v = \sqrt{q}$ (`cimart.tex:879-892`)**:
    - *Source statement*: places $y z$ and $\sqrt{q} y z$ in the denominator of a ${}_3\phi_4$ instead of the numerator of ${}_2\phi_3$.
    - *Disproof*: `Papers.arxiv_2409_06878.theo_v_gen_func_sqrt_cimart_false` (at $(x, y, z, q) = (1, 1, 1/2, 1/4)$).
    - *Repairs*: `Papers.arxiv_2409_06878.theo_v_gen_func_sqrt_of_sq` and `Papers.arxiv_2409_06878.theo_v_gen_func_sqrt`.

16. **`coro6`, $\mathrm{S}_n$ specialization (`cimart.tex:950, 954`)**:
    - *Source statement*: writes $(x y^{-1}; q)_\infty$ instead of $(x y; q)_\infty$.
    - *Disproof*: `Papers.arxiv_2409_06878.coro6_stieltjesWigert_cimart_false` (at $q = 1/2, x = 1/4, y = 1/2$).
    - *Repairs*: `Papers.arxiv_2409_06878.coro6_stieltjesWigert_rogersRamanujanQExp`, `Papers.arxiv_2409_06878.coro6_stieltjesWigert_one`, and `Papers.arxiv_2409_06878.coro6_stieltjesWigert_q`.

17. **`coro7`, $\mathrm{P}_n$ specialization (`cimart.tex:1007-1015`)**:
    - *Source statement*: writes $-y z$ instead of $+y z$ in ${}_0\phi_1(-; x z; q, y z)$.
    - *Disproof*: `Papers.arxiv_2409_06878.coro7_cauchyPoly_cimart_false` (at $(x, y, z, q) = (0, 1, 1/2, 1/2)$).
    - *Repair*: `Papers.arxiv_2409_06878.coro7_cauchyPoly`.

18. **`coro7`, $\mathrm{S}_n$ specialization (`cimart.tex:1017-1025`)**:
    - *Source statement*: drops the factor $q$ in $q y z$ and writes malformed ${}_0\phi_2(0; x z, 0; q, y z)$.
    - *Disproof*: `Papers.arxiv_2409_06878.coro7_stieltjesWigert_cimart_false` (counterexample to all three literal readings at $(x, y, z, q) = (0, 1, 1/2, 1/2)$).
    - *Repair*: `Papers.arxiv_2409_06878.coro7_stieltjesWigert` (as ${}_0\phi_2(-; x z, 0; q, q y z) = {}_1\phi_3(0; x z, 0, 0; q, q y z)$).

### Section 6.2 (`HeineTransform.lean`)

19. **${}_1\mathcal{R}_0$ identity (`cimart.tex:1136`)**:
    - *Source statement*: writes $\mathrm{e}_q(y t, u) / (x t; q)_\infty$ with $t$ in place of $z$.
    - *Disproof*: `Papers.arxiv_2409_06878.deformedBasicHypergeomPoly_one_zero_cimart_false` (at $(x, y, u, q, z, t) = (0, 1, 1, 1/2, 1/2, 0)$).
    - *Repair*: `Papers.arxiv_2409_06878.deformedBasicHypergeomPoly_one_zero`.

20. **`theo_repre_DHP` (`cimart.tex:1157`)**:
    - *Source statement*: writes ${}_1\mathcal{R}_1(x, y; u; z; a z; q, b)$ instead of ${}_2\mathcal{R}_1(x, y; u; z, 0; a z; q, b)$ (so $1 + 1 - 1 = 1$ inserts $(-1)^n q^{\binom{n}{2}}$).
    - *Disproof*: `Papers.arxiv_2409_06878.deformedBasicHypergeomPoly_one_one_cimart_false` (at $(x, y, u, a, z, q, b) = (1, 0, 1, 0, 1/2, 1/2, 1/2)$).
    - *Repairs*: `Papers.arxiv_2409_06878.deformedBasicHypergeomPoly_two_one`, `Papers.arxiv_2409_06878.rogersSzegoHypergeom_two_one`, `Papers.arxiv_2409_06878.cauchyHypergeom_two_one`, `Papers.arxiv_2409_06878.stieltjesWigertHypergeom_two_one`, and `Papers.arxiv_2409_06878.extonHypergeom_two_one`.

21. **`theo_heine` and its four polynomial specializations (`cimart.tex:1277-1289, 1305-1367`)**:
    - *Source statement*: uses ${}_1\mathcal{R}_1$ (and ${}_1\mathrm{R}_1$, ${}_1\mathrm{P}_1$, ${}_1\mathrm{S}_1$, ${}_1\mathrm{E}_1$) instead of ${}_2\mathcal{R}_1$ (and ${}_2\mathrm{R}_1$, ${}_2\mathrm{P}_1$, ${}_2\mathrm{S}_1$, ${}_2\mathrm{E}_1$).
    - *Disproofs*: `Papers.arxiv_2409_06878.heine_deformed_one_one_cimart_false` and `Papers.arxiv_2409_06878.heine_specializations_one_one_cimart_false`.
    - *Repairs*: `Papers.arxiv_2409_06878.heine_deformed_two_one`, `Papers.arxiv_2409_06878.rogersSzegoHypergeom_heine`, `Papers.arxiv_2409_06878.cauchyHypergeom_heine`, `Papers.arxiv_2409_06878.stieltjesWigertHypergeom_heine`, and `Papers.arxiv_2409_06878.extonHypergeom_heine`.

22. **Cauchy specialization of `theo_heine` (`cimart.tex:1303`)**:
    - *Source remark*: substituting $u = q, x = 1, y = -c/b, z = b, a = b$ yields only the diagonal identity ${}_2\phi_1(c/b, b; b^2; q, b) = {}_2\phi_1(c/b, b; b^2; q, b)$ (`Papers.arxiv_2409_06878.heine_deformed_two_one_cauchy_eq_special`), whereas `cauchyHypergeom_two_one` at $x = 1$ gives Heine's first transformation (`Papers.arxiv_2409_06878.cauchyHypergeom_two_one_eq_heine`) and `heine_deformed_two_one` at $u = q, x = 1, y = -a', z = b', a = c'/b', b = z'$ yields Heine's second transformation (`Papers.arxiv_2409_06878.heine_deformed_two_one_cauchy_eq`).

### Sections 6.3 and 6.4 (`MehlerAndSrivastava.lean`)

23. **Mehler formula for $\mathrm{S}_n \mathrm{S}_n$ (`cimart.tex:1418-1423`)**:
    - *Source statement*: writes $q^{4 k^2}$ and $(t x y)^k$ instead of $q^{2 k^2}$ and $(t w y)^k$.
    - *Disproof*: `Papers.arxiv_2409_06878.mehler_homogStieltjesWigert_cimart_false` (at $q = 1/4, t = 1/2, x = y = z = 1, w = 2$).
    - *Repair*: `Papers.arxiv_2409_06878.mehler_homogStieltjesWigert`.

24. **Mehler formula for $\mathrm{E}_n \mathrm{E}_n$ (`cimart.tex:1425-1443`)**:
    - *Source statement*: writes base $q$ instead of $\sqrt{q}$ in both ${}_1\phi_1$ factors.
    - *Disproof*: `Papers.arxiv_2409_06878.mehler_extonPoly_cimart_false` (at $q = 1/4, t = 1/2, x = y = z = w = 1$).
    - *Repair*: `Papers.arxiv_2409_06878.mehler_extonPoly`.

25. **Mehler formula for $\mathrm{r}_n \mathrm{S}_n$ (`cimart.tex:1459-1471`)**:
    - *Source statement*: writes prefactor $(t y z, t z w; q)_\infty^{-1}$ instead of $(t y z, t z x; q)_\infty^{-1}$ and exponent $q^{2 n - 1}$ instead of $q^{2 n + 1}$ in ${}_1\phi_2$.
    - *Disproofs*: `Papers.arxiv_2409_06878.mehler_rogersSzego_homogStieltjesWigert_cimart_false` and `Papers.arxiv_2409_06878.mehler_rogersSzego_homogStieltjesWigert_cimart_exp_false` (at $q = 1/4, t = 1/2, x = 1/2, y = z = w = 1$).
    - *Repair*: `Papers.arxiv_2409_06878.mehler_rogersSzego_homogStieltjesWigert`.

26. **Mehler formula for $\mathrm{S}_n \mathrm{E}_n$ (`cimart.tex:1491-1496`)**:
    - *Source statement*: writes $q^{(5 k^2 - k) / 2}$ instead of $q^{(5 k^2 - k) / 4}$.
    - *Disproof*: `Papers.arxiv_2409_06878.mehler_homogStieltjesWigert_extonPoly_cimart_false` (at $q = 1/16, t = 1/2, x = y = z = w = 1$).
    - *Repair*: `Papers.arxiv_2409_06878.mehler_homogStieltjesWigert_extonPoly`.

27. **Mehler formula for $\mathrm{E}_n \mathrm{P}_n$ (`cimart.tex:1498-1503`)**:
    - *Source statement*: omits the alternating $(-1)^k$ factor.
    - *Disproof*: `Papers.arxiv_2409_06878.mehler_extonPoly_cauchyPoly_cimart_false` (at $q = 1/4, t = 1/2, x = y = z = w = 1$).
    - *Repair*: `Papers.arxiv_2409_06878.mehler_extonPoly_cauchyPoly`.

28. **Srivastava--Agarwal formula for $\mathrm{E}_n$ (`cimart.tex:1548-1558`, `coro8` bullet 3)**:
    - *Source statement*: writes $(t y; q)_\infty$, $(t y; q)_k$, $(t a y)^k$, and $+t a x q^{k / 2}$ instead of $(a t x; q)_\infty$, $(a t x; q)_k$, $(-a t y)^k$, and $-t y q^{k / 2}$.
    - *Disproof*: `Papers.arxiv_2409_06878.srivastavaAgarwal_extonPoly_cimart_false` (at $a = 1/2, q = 1/4, t = 1/2, x = y = 1$).
    - *Repair*: `Papers.arxiv_2409_06878.srivastavaAgarwal_extonPoly`.

### Section 6.5 (`PhiTransformations.lean`)

29. **`eqn_e-phi` (`cimart.tex:1581`)**:
    - *Source statement*: omits $(b x; q)_k$ in the numerator.
    - *Disproof*: `Papers.arxiv_2409_06878.deformedPhi21_transform_deformedQExp_cimart_false` (at $u = 0$).
    - *Repair*: `Papers.arxiv_2409_06878.deformedPhi21_transform_deformedQExp`.

30. **Section 6.5 Corollary 1 (`cimart.tex:1592`)**:
    - *Source statement*: writes $a y$ in place of $b y$ in the left-hand side argument.
    - *Disproof*: `Papers.arxiv_2409_06878.phi21_transform_sum_phi11_cimart_false`.
    - *Repair*: `Papers.arxiv_2409_06878.phi21_transform_sum_phi11`.

31. **Section 6.5 Corollary 2 (`cimart.tex:1614`)**:
    - *Source statement*: writes $0$ in place of $b x$ in the ${}_1\phi_1$ numerator parameter (while keeping $a x$ in the denominator).
    - *Disproof*: `Papers.arxiv_2409_06878.phi21_transform_phi11_cimart_false`.
    - *Repair*: `Papers.arxiv_2409_06878.phi21_transform_phi11`.

32. **Section 6.5 Corollary 4 (`cimart.tex:1650-1656`)**:
    - *Source statement*: writes $+(b y)$ and $+(a y)$ instead of $-(b y)$ and $-(a y)$, and writes $0$ in place of $b x$ in the ${}_1\phi_2$ numerator parameter.
    - *Disproof*: `Papers.arxiv_2409_06878.phi11_transform_phi12_cimart_false`.
    - *Repair*: `Papers.arxiv_2409_06878.phi11_transform_phi12`.

33. **Section 6.5 Corollary 5 (`cimart.tex:1674, 1676`)**:
    - *Source statement*: the first identity writes $q^{2 k} a y$ instead of $q^{2 k + 1} a y$, and the second omits $(b x; q)_k$ in the numerator.
    - *Disproofs*: `Papers.arxiv_2409_06878.phi12_transform_sum_phi02_cimart_false` and `Papers.arxiv_2409_06878.phi12_transform_sum_rogersRamanujanQExp_cimart_false`.
    - *Repair*: `Papers.arxiv_2409_06878.phi12_transform_sum_phi02_and_rogersRamanujanQExp`.

### Section 6.6 (`RogersFormulas.lean`)

34. **`coro10` bullet 2 (`cimart.tex:1818-1824`, $\mathrm{P}_n$)**:
    - *Source statement*: writes $+(t y)^k$ and $-(q^k s y)$ instead of $(-t y)^k$ and $+(q^k s y)$.
    - *Disproof*: `Papers.arxiv_2409_06878.coro10_cauchyPoly_cimart_false` (at $x = 0, y = 1, t = 0, s = 1/2, q = 1/2$).
    - *Repair*: `Papers.arxiv_2409_06878.coro10_cauchyPoly`.

35. **`coro10` bullet 4 (`cimart.tex:1849`, $\mathrm{E}_n$)**:
    - *Source statement*: writes $-(q^{k / 2} s y)$ instead of $+(q^{k / 2} s y)$.
    - *Disproof*: `Papers.arxiv_2409_06878.coro10_extonPoly_cimart_false` (at $x = 0, y = 1, t = 0, s = 1/2, q = 1/4$).
    - *Repair*: `Papers.arxiv_2409_06878.coro10_extonPoly`.

36. **`coro24` bullet 2 (`cimart.tex:1886-1892`, $\mathrm{P}_n$)**:
    - *Source statement*: writes $q^{k^2}$, $(-t y)^k$, and $-(q^k s y)$ instead of $q^{k (k - 1)}$, $(t y)^k$, and $+(q^k s y)$.
    - *Disproof*: `Papers.arxiv_2409_06878.coro24_cauchyPoly_cimart_false` (at $x = 0, y = 1, t = 0, s = 1/2, q = 1/2$).
    - *Repair*: `Papers.arxiv_2409_06878.coro24_cauchyPoly`.

## Source & Attribution

- **Title**: *Deformed Homogeneous Polynomials and the Generalized $q$-Exponential Operator* (TeX title: *Deformed homogeneous polynomials and the deformed $q$-exponential operator*)
- **Author(s)**: Ronald Orozco López
- **Copyright**: Copyright © 2026 Ronald Orozco López (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.06878 (`arXiv:2409.06878v6`); DOI: https://doi.org/10.46298/cm.16723; Communications in Mathematics, Volume 34 (2026), Issue 2 (Special issue: Latin American mathematics) (February 10, 2026) cm:16723
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Canonical Upstream Carriers

All statements are built directly on canonical shared carriers without duplicating foundational definitions:

- `TauCeti.qPochhammer`, `TauCeti.qPochhammerInf` (`PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer`)
- `QAnalogue.qInt`, `QAnalogue.qFactorial`, `QAnalogue.qBinom` (`PaperLib.RingTheory.HabiroRing.QAnalogue`)
- `QCalculus.basicHypergeom`, `QCalculus.basicHypergeomTerm`, `phi01`, `phi11`, `phi21`, `phi32` (`PaperLib.Analysis.QCalculus.Basic`)
- `QCalculus.qBinom_eq_qPochhammer_div*`, `qPochhammer_inv_pow_eq`, `tsum_qBinomial`, `basicHypergeom_one_zero` (`PaperLib.Analysis.QCalculus.QBinomial`)
- `QCalculus.tsum_euler_qPochhammerInf`, `heine_first_transform`, `sum_qChuVandermonde*`, `qPochhammer_eq_sum_qBinom` (`PaperLib.Analysis.QCalculus.QGauss`)
- `QCalculus.rogersRamanujan_first`, `rogersRamanujan_second` (`PaperLib.Analysis.QCalculus.RogersRamanujan`)
- `QCalculus.deformedBasicHypergeom*`, `QCalculus.deformedQExp*`, `QCalculus.rogersRamanujanQExp*`, `QCalculus.extonQExp*` (`PaperLib.Analysis.QCalculus.Deformed`)
- `QCalculus.chenLiuDeriv`, `iterate_chenLiuDeriv_*` (`PaperLib.Analysis.QCalculus.ChenLiu`)
- `QCalculus.rogersSzego*`, `QCalculus.norm_qBinom_le` (`PaperLib.Analysis.QCalculus.Hahn`)
- `QCalculus.qAddPow*` (`PaperLib.Analysis.QCalculus.QExponential`)
- `QCalculus.stieltjesWigert*` (`PaperLib.Analysis.QCalculus.Laguerre`)
- `ordinaryHypergeometric` (`₂F₁`), `ordinaryHypergeometricCoefficient`, `ascPochhammer` (`Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric`)

## Module Map

- `Papers/arxiv_2409_06878/Defs.lean` (`cimart.tex:410-439, 626-650, 1061-1114`) — Deformed homogeneous polynomials (`deformedHomogPoly₂`, `deformedHomogPoly`), specializations (`rogersSzegoUnivar`, `cauchyPoly`, `homogStieltjesWigert`, `extonPoly`), polynomial-weighted basic hypergeometric series (`deformedBasicHypergeomPoly`, `rogersSzegoHypergeom`, `cauchyHypergeom`, `stieltjesWigertHypergeom`, `extonHypergeom`), deformed $q$-exponential operators (`deformedQExpOp`, `chenOp`, `saadOp`, `extonOp`, `rogersRamanujanOp`), bridges to canonical carriers, and non-degeneracy witnesses.
- `Papers/arxiv_2409_06878/BasicIdentities.lean` (`cimart.tex:46-199`, Section 1) — $q$-shifted factorial identities (`eqn_iden1`–`eqn_iden4`), triangular-number and Gaussian $q$-binomial recurrences (`eqn_pascal`), $q^{-n}$-reversal formula, disproof and repair of the $q$-binomial theorem (`eqn_qbin_the`), classical $q$-exponential reductions, and the $\mathrm{R}_n(x, y; u \mid q)$ generating function.
- `Papers/arxiv_2409_06878/QDifferentialOps.lean` (`cimart.tex:201-239`, Section 2) — Chen–Liu $q$-differential operator $D_q$ (`eqn_qdiff`), iterated $q$-Leibniz rule (`eqn_leibniz`), iterated derivatives of $\mathrm{e}_q(a x, u)$ and $\mathrm{e}_q(a x, u)\mathrm{e}_q(b x, v)$ (`eqn_kder_basic`, `eqn_lei_prod_exp`), disproof and $(-1)^n$-repair of `eqn_iden6`, and `eqn_iden7`–`eqn_iden8`.
- `Papers/arxiv_2409_06878/DeformedHypergeom.lean` (`cimart.tex:241-405`, Section 3) — Parameter specializations of ${}_r\Phi_s$, convergence/divergence theorems (with counterexamples at $z = 0$ and terminating parameters plus adjusted formulations), ${}_2\Phi_1$ $q$-difference equation (`eqn_qdiff_dbh`), ${}_2\mathrm{F}_1(a, b; c; u, z)$, its functional-differential equation (`eqn_fdiff_hyp`), classical $u = 1$ ODE, and formal $q \to 1$ coefficient limits.
- `Papers/arxiv_2409_06878/DeformedPoly.lean` (`cimart.tex:406-623`, Section 4) — Specializations ($\mathrm{r}_n$, $\mathrm{h}_n$, $\mathrm{P}_n$, $\mathrm{S}_n$, $\mathrm{E}_n$), $(u, v) \mapsto (1, u v)$ parameter reduction, Pascal-type recurrences and additive expansion, asymptotic limit $\lim_{n \to \infty} \mathrm{R}_n(1, x; u \mid q) = \mathrm{e}_q(x, u)$ (with divergence counterexample at $u = x = 1$ and dominated-convergence proof), ${}_2\Phi_0$ representations, and the proportional functional $q$-difference equation (`eqn_gpfde`).
- `Papers/arxiv_2409_06878/QExpOperator.lean` (`cimart.tex:624-798`, Section 5) — Operator specializations (`chenOp`, `saadOp`, `extonOp`, `rogersRamanujanOp`), translation identity (`prop_translation`), action on $\mathrm{e}_q(a x, v)$, Euler-I and Euler-II identities (`eqn_ope_EI`, `eqn_ope_EII` with sign disproof and repair), diagonalization, product-exponential theorem (`theo_opeE_prod_exp`), Corollaries 1–4 (with numerator factor repair in `coro3`), and Theorems `theo_oper_ax` / `theo_oper_bx`.
- `Papers/arxiv_2409_06878/GenFuncsBinomial.lean` (`cimart.tex:801-1036`, Section 6.1) — General $v$-deformed generating function (`theo_v_gen_func`), `coro5` and `eqn_qRq-`, $v = q^2$ and $v = \sqrt{q}$ specializations (disproofs and repairs), generalized $q$-binomial theorem (`coro6`) and its four polynomial specializations (including Rogers–Ramanujan identities for $\mathrm{S}_n$), and alternating $v = q$ generating function (`coro7`) with its four specializations.
- `Papers/arxiv_2409_06878/HeineTransform.lean` (`cimart.tex:1038-1368`, Section 6.2) — Classical Heine first transformation (`eqn_heine`), ${}_0\mathcal{R}_0$ and ${}_1\mathcal{R}_0$ identities, representation theorem `theo_repre_DHP` and its four corollaries (repaired from ${}_1\mathcal{R}_1$ to ${}_2\mathcal{R}_1$), and generalized Heine transformation `theo_heine` with Cauchy and four polynomial specializations.
- `Papers/arxiv_2409_06878/MehlerAndSrivastava.lean` (`cimart.tex:1369-1559`, Sections 6.3–6.4) — Bilinear Mehler formula (`theo_mehler`) and all 11 polynomial specializations, plus Srivastava–Agarwal generating functions (`coro8`) and all 3 polynomial specializations, with counterexamples and repairs for the six inaccurate specializations.
- `Papers/arxiv_2409_06878/PhiTransformations.lean` (`cimart.tex:1563-1717`, Section 6.5) — ${}_2\Phi_1$ transformation `eqn_e-phi2`, repaired `eqn_e-phi`, and Corollaries 1–7 with counterexamples and repairs for all five affected formulas.
- `Papers/arxiv_2409_06878/RogersFormulas.lean` (`cimart.tex:1719-1921`, Section 6.6) — General Rogers-type bilinear generating formula (`theo_rogers`) via $\mathbb{N} \times \mathbb{N}$ absolute summability, Corollary 9 (all 5 polynomial specializations), Corollary 10 (all 4 specializations with disproofs/repairs for $\mathrm{P}_n$ and $\mathrm{E}_n$), and Corollary 24 (all 4 specializations with disproof/repair for $\mathrm{P}_n$).
