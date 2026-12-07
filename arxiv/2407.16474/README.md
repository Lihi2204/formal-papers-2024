# Asymptotic Properties for a General Class of Szász–Mirakjan–Durrmeyer Operators

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Ulrich Abel, Ana Maria Acu, Margareta Heilmann, and Ioan Raşa, *Asymptotic properties for a general class of Szász-Mirakjan-Durrmeyer operators* (`arXiv:2407.16474v1`).

## Formalization Notes

Statement discrepancies and proof-step notes discovered while formalizing Ulrich Abel, Ana Maria Acu, Margareta Heilmann, and Ioan Raşa, *Asymptotic properties for a general class of Szász-Mirakjan-Durrmeyer operators*, [`arXiv:2407.16474v1`](https://arxiv.org/abs/2407.16474) (`main.tex`).

---

### 1. Statement Discrepancies with Lean Counterexamples and Amended Theorems

#### 1.1 Missing factorial `1 / k!` in Remark 5, item 2) after Proposition 4

- **Source location (`arXiv:2407.16474v1`)**: `main.tex`, Section 2, Remark 5, item 2) after Proposition 4, lines 294–302.
- **Note**: The displayed formula writes
  $$(S_{n,j} e_r)(x) = \sum_{k=0}^r \frac{1}{n^k} (\mathcal{D}_j^{2k} e_r)(x) - n^{-r} e^{-nx} \sum_{k=0}^{j-1-r} \frac{(nx)^k}{k!} (k + r - j)^{\underline{r}},$$
  omitting the factorial denominator `k!` inside `\frac{1}{n^k k!}` (whereas Eq. (6) at line 314 and Theorem 21 at line 911 include `k!`). Because `(\mathcal{D}_j^{2k} e_r)(x) = r^{\underline{k}} (r - j)^{\underline{k}} x^{r-k}` and `\binom{r}{k} = r^{\underline{k}} / k!`, matching Eq. (4) (lines 278–280) requires dividing by `k!`.
- **Lean counterexample**: `Papers.arxiv_2407_16474.not_szaszOp_monomial_eq_sum_without_factorial` in [`Moments.lean`](Papers/arxiv_2407_16474/Moments.lean) evaluates at the admissible parameters `n = 1`, `j = 0`, `r = 2`, `x = 1`:
  - `(S_{1,0} e_2)(1) = 1 + 4 \cdot 1 + 2 \cdot 1 = 7`,
  - `\sum_{k=0}^2 1^{-k} (\mathcal{D}_0^{2k} e_2)(1) = 1 + 4 + 4 = 9 \ne 7`,
  and proves the negation of the universally quantified formula without `k!`.
- **Amended Lean statements**: `Papers.arxiv_2407_16474.szaszOp_monomial_eq_sum_diffOp2Pow` (for `0 < n`, `1 ≤ r`, `x ≠ 0`) and `Papers.arxiv_2407_16474.szaszOp_monomial_eq_sum_diffOp2Pow_of_le` (for `0 < n`, `j ≤ r`, `x ≠ 0`) in [`Moments.lean`](Papers/arxiv_2407_16474/Moments.lean), restoring `1 / (n ^ k * k!)`.

#### 1.2 Exponential rate `c = δ^2 / 3` in Hardy's Lemma for `δ > 1`

- **Source location (`arXiv:2407.16474v1`)**: `main.tex`, Section 4, Lemma 19, lines 658–667.
- **Note**: The lemma states that for arbitrary `x, δ > 0`,
  $$e^{-x} \sum_{\substack{k \ge 0 \\ |k - \lfloor x \rfloor| > \delta x}} \frac{x^k}{k!} = O(e^{-cx}) \qquad (x \to \infty)$$
  with explicit constant `c = δ^2 / 3`. In the cited source (Hardy, *Divergent Series*, Theorem 137, Eq. (9.1.4)), the quadratic rate `c = δ^2 / 3` holds on `0 < δ ≤ 1`, whereas for large `δ > 1` the quadratic rate `δ^2 / 3` outpaces the true Poisson large-deviation exponent `((1 + δ) \log(1 + δ) - δ) x ~ δ (\log δ) x`.
- **Lean counterexample**: `Papers.arxiv_2407_16474.not_hardy_poisson_tail_two` in [`Localization.lean`](Papers/arxiv_2407_16474/Localization.lean) refutes `hardyPoissonTail 2 x =O[atTop] fun x ↦ Real.exp (-(2^2 / 3) * x)` (`c = 4 / 3` at `δ = 2`): taking `x = N ∈ ℕ` and keeping the single tail term `k = 3N + 1` gives `e^{4N/3} e^{-N} N^{3N+1} / (3N + 1)! > c_0 (e^{10/3} / 27)^N / N` with `e^{10/3} / 27 > 1`.
- **Amended Lean statements**:
  - `Papers.arxiv_2407_16474.hardy_poisson_tail_of_le_one` in [`Localization.lean`](Papers/arxiv_2407_16474/Localization.lean) establishes the explicit decay rate `c = δ^2 / 3` under `0 < δ` and `δ ≤ 1`.
  - `Papers.arxiv_2407_16474.hardy_poisson_tail` in [`Localization.lean`](Papers/arxiv_2407_16474/Localization.lean) establishes the existential statement `∃ c > 0, (fun x ↦ hardyPoissonTail δ x) =O[atTop] fun x ↦ Real.exp (-c * x)` for all `δ > 0` by monotonicity (`min δ 1 ≤ 1`).

---

### 2. Proof-Step and Notational Notes

These items note minor typographical slips or omitted boundary cases in proofs and remarks whose surrounding theorem statements hold (with standard hypotheses made explicit in Lean):

1. **Proof of Proposition 4 (Section 2, `main.tex` line 328)**: The intermediate expression writes `n^{-r} e^{-nx} (T_1 + T_2)` where `T_1 = \sum_{k=0}^\infty \dots` and `T_2 = \sum_{k=0}^{j-1} \dots`, whereas subtracting the initial segment requires `n^{-r} e^{-nx} (T_1 - T_2)` (matching Eq. (4) at line 279). Formalized directly in `szaszOp_monomial` ([`Moments.lean`](Papers/arxiv_2407_16474/Moments.lean)).
2. **Remark 9 after Proposition 8 (Section 2, `main.tex` lines 397–399)**: States `(s - k - j)^{\underline{s - 2k}} = 0` when `0 ≤ s - k - j ≤ s - 2k` (`k ≤ j`). At the endpoint `k = j` (`s ≥ 2j`), however, `(s - 2j)^{\underline{s - 2j}} = (s - 2j)! ≠ 0`. The exact vanishing condition is the strict inequality `0 ≤ s - k - j < s - 2k` (`k < j` and `k ≤ s - j`), which still yields the stated summation lower bounds `s - j + 1` and `j` in lines 403 and 413. Verified in `centralMomentMain_of_le_lt`, `centralMomentMain_two_mul_sub_one`, and `centralMomentMain_of_two_mul_le` ([`Moments.lean`](Papers/arxiv_2407_16474/Moments.lean)).
3. **Remark 10 after Proposition 8 (Section 2, `main.tex` lines 434–438)**: The definition of `K_{s,j}` prints `(nx)^k / k!` inside the supremum over `t ≥ 0` instead of `t^k / k!`. Formalized with `t^k / k!` in `centralMomentRemBound` ([`Moments.lean`](Papers/arxiv_2407_16474/Moments.lean)).
4. **Remark 11 after Proposition 8 (Section 2, `main.tex` lines 455–461)**: Evaluates Tricomi's confluent hypergeometric function `U(k - j + 1, k - j + 2 + s, -nx)` at a nonpositive integer first parameter `-(j - 1 - k)` and negative real argument `-nx` (outside the standard $\mathrm{Re}\, z > 0$ integral representation). Formalized via the entire polynomial continuation `kummerUPoly` / `kummerUPolyReal` in `terminating2F0_neg_nat_eq_kummerUPolyReal` ([`FiniteDiff.lean`](Papers/arxiv_2407_16474/FiniteDiff.lean)) and `centralMomentRem_eq_kummerUPolyReal` ([`Moments.lean`](Papers/arxiv_2407_16474/Moments.lean)).
5. **Proof of Lemma 20 (Section 4, `main.tex` lines 681–705)**: Chooses `b < 12 / (12 - β^2)` (requiring `β^2 < 12`) and applies Lemma 19 with rate `γ^2 / 3` instead of rescaling `δ = γ / (xb)` (which may exceed `1`). Proved unconditionally for all `x, β > 0` in `szasz_tail_mul_pow_isBigO_exp` ([`Localization.lean`](Papers/arxiv_2407_16474/Localization.lean)) via `β' = min β 1`, `δ = min (γ / (2x)) 1 ≤ 1`, and `B = 1 + min (1/2) (min (γ/(2x)) (δ^2 / 6))`.
6. **Proof of Theorem 17 (Section 4, `main.tex` lines 709–876)**:
   - At `x = 0, j ≤ 0` (lines 711–718), changing variables `t' = (n - A)t` omits the factor `(n / (n - A))^{-j+1}` and lower limit `(n - A)δ`;
   - In the `T_1` bound (lines 749–759), `k! / (k + j)! * (nx)^j ≤ (nx)^j` assumes `j ≥ 0`;
   - In the `V_{n,k}` bound (lines 787–830), dividing by `A` omits the `A = 0` bounded-function case.
   Resolved uniformly across all `j : ℤ` and `A ≥ 0` in `szaszOp_localization_zero`, `szaszOp_T1_term_major`, and `szaszOp_localization_isBigO_exp` ([`Localization.lean`](Papers/arxiv_2407_16474/Localization.lean)) by working with `max A 1` (`MemExpGrowthClass.mono`) and reindexing `m = k + j`.
7. **Sikkema's class $H^{(k)}(x)$ before Lemma 25 (Section 5, `main.tex` lines 955–961)**: Defines $H^{(k)}(x)$ with growth condition `f(t) = O(t^{-k})` as `t → +∞` rather than Sikkema's polynomial-growth condition `f(t) = O(t^k)` (used when applying Lemma 25 to compactly supported localizations, which satisfy both). [`AsymptoticExpansion.lean`](Papers/arxiv_2407_16474/AsymptoticExpansion.lean) formalizes both `MemSikkemaClass` (`O(t^k)`) and `MemSikkemaDecayClass` (`O(t^{-k})`), proving `MemSikkemaDecayClass.memSikkemaClass` and proving `sikkema_asymptotic` on the larger class `MemSikkemaClass`.
8. **Proof of Theorem 21 (Section 5, `main.tex` lines 1020–1033)**: Interchanging the summation order in `\sum_{s=0}^{2q} \sum_{k=\lfloor (s+1)/2 \rfloor}^s` also produces terms with `q < k ≤ 2q` (and inner index `s = k, ..., 2q`), which contribute `o(n^{-q})` and are absorbed into the remainder. Formalized with this exact split in `moment_coeff_reindexing_identity` ([`FiniteDiff.lean`](Papers/arxiv_2407_16474/FiniteDiff.lean)) and `szaszOp_compact_asymptotic_expansion` ([`AsymptoticExpansion.lean`](Papers/arxiv_2407_16474/AsymptoticExpansion.lean)).
9. **Proof of Theorem 26 (simultaneous expansion, formula for $d(k,j,m,i+m)$, Section 5, `main.tex` lines 1189–1244)**: Lines 1190–1191 and 1196–1197 print `q` in place of the summation variable `μ` in `(k + m - j)^{\underline{q}} (-m)^{\underline{k+p-i-q}}` and `(-m)^{\underline{k-p-q}}`, and lines 1242–1243 omit the alternating sign `(-1)^{k - i - p - μ}` in the intermediate `p`-sum (whose summand still has degree `k - i - 1` in `p`, so the difference still vanishes for `0 ≤ μ < k - i`). The closed-form coefficient identity is proved directly in `simultaneous_diff_coeff_identity` ([`FiniteDiff.lean`](Papers/arxiv_2407_16474/FiniteDiff.lean)).

## Source & Attribution

- **Title**: *Asymptotic properties for a general class of Szász-Mirakjan-Durrmeyer operators*
- **Authors**: Ulrich Abel, Ana Maria Acu, Margareta Heilmann, Ioan Raşa
- **Source**: `arXiv:2407.16474v1` ([https://arxiv.org/abs/2407.16474](https://arxiv.org/abs/2407.16474)), `math.CA` (2024-07-23)
- **Copyright**: Copyright © 2024 the author(s), retained under the source license (no separate copyright line appears in `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Pursuant to Section 5 of the CC BY 4.0 license ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)), the original work and this formalization are provided as-is without warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2407_16474.lean` and `Papers/arxiv_2407_16474/*.lean`), and `README.md` are an AI-generated adaptation of the source preprint, translating and formalizing its mathematical definitions, theorems, and proofs in Lean 4, including sharp repairs for two statement discrepancies documented in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Covered source**: All definitions, propositions, lemmas, theorems, corollaries, and remarks in the compiled source `main.tex` (`arXiv:2407.16474v1`, Sections 1–5).
- **Reusable mathematical prerequisites**: General Korovkin/modulus-of-continuity bounds on metric intervals (`PaperLib.Analysis.Approximation.Korovkin`), Pochhammer/Racah finite-difference and hypergeometric identities (`PaperLib.Analysis.SpecialFunctions.Racah`), and Stirling–Robbins factorial bounds (`PaperLib.Analysis.SpecialFunctions.StirlingBinet`).
- **Formalization notes & generalizations**: Two statements in `arXiv:2407.16474v1` admit explicit counterexamples as literally printed (missing `1 / k!` in Remark 5, item 2) after Proposition 4, and `c = δ² / 3` for `δ > 1` in Hardy's lemma); both have counterexamples formalized in Lean and repaired sharply—see `## Formalization Notes`. Several results are also generalized (e.g., `x ≥ 0` in `szaszOp_rate_of_convergence`, `x ∈ ℝ` in `sikkema_asymptotic`, and explicit `ContinuousAt` variants at order `0`).

## Module Overview & Source Correspondence

Entrypoint: [`Papers/arxiv_2407_16474.lean`](Papers/arxiv_2407_16474/) (re-exports all seven submodules below under namespace `Papers.arxiv_2407_16474`).

| Module | Paper Section / Labels | Key Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2407_16474/Defs.lean) | Section 1 (`E_A`, `E`, `S_{n,j}`, `s_{n,k}`, Lemma 2 + Remark 3), Section 5 (`(S_{n,j}f)^{(m)}`) | `MemExpGrowthClass`, `MemExpGrowthUnion`, `expGrowthSubmodule`, `szaszBasis`, `szaszOp`, `szaszOp_of_nonpos`, `szaszOp_one`, `szaszOp_pow_self`, `contDiff_szaszOp`, `iteratedDeriv_szaszOp`, `szaszOp_exp_le`, `szaszOp_memExpGrowthClass_two_mul` |
| [`DiffOp.lean`](Papers/arxiv_2407_16474/DiffOp.lean) | Section 1 (Eqs. (1)–(3)), Section 5 (`\mathcal{D}_j^{2k}` Leibniz & annihilation) | `HasIteratedDerivAt`, `HasIteratedDerivAt.taylor_isLittleO`, `diffOp2`, `diffOp2Pow`, `diffOp2Pow_eq_iterate`, `diffOp2Pow_eq_sum`, `iteratedDeriv_diffOp2Pow`, `iteratedDeriv_diffOp2Pow_eq_sum`, `diffOp2Pow_pow_self` |
| [`FiniteDiff.lean`](Papers/arxiv_2407_16474/FiniteDiff.lean) | Section 2 & Section 5 combinatorial / Kummer infrastructure | `sum_neg_one_pow_choose_mul_descPochhammer`, `centralMomentMain_poly_identity`, `moment_coeff_reindexing_identity`, `simultaneous_shift_coeff_identity`, `simultaneous_diff_coeff_identity`, `terminating2F0`, `kummerUPoly`, `kummerUPolyReal`, `terminating2F0_neg_nat_eq_kummerUPolyReal` |
| [`Moments.lean`](Papers/arxiv_2407_16474/Moments.lean) | Section 2 (Proposition 4, Remarks 5–7, Proposition 8, Remarks 9–11), Section 3 (Lemma 15 + Remark 16) | `szaszOp_monomial`, `szaszOp_monomial_of_le`, `szaszOp_monomial_eq_sum_diffOp2Pow`, `not_szaszOp_monomial_eq_sum_without_factorial`, `szaszOp_monomial_asymptotic`, `centralMomentMain`, `centralMomentRem`, `szaszOp_centralMoment`, `abs_centralMomentRem_le`, `centralMomentRem_eq_kummerUPolyReal`, `szaszOp_centralMoment_one_bounds`, `szaszOp_centralMoment_two_bounds`, `szaszOp_centralMoment_two_asymptotic`, `szaszOp_centralMoment_isBigO` |
| [`Localization.lean`](Papers/arxiv_2407_16474/Localization.lean) | Section 4 (Lemmas 18–20, Theorem 17) | `log_lt_sub_one_sub_half_sq`, `log_lt_sub_one_sub_half_sq_mul`, `hardyPoissonTail`, `hardy_poisson_tail_of_le_one`, `hardy_poisson_tail`, `not_hardy_poisson_tail_two`, `szasz_tail_mul_pow_isBigO_exp`, `szaszOp_localization_isBigO_exp` |
| [`RateOfConvergence.lean`](Papers/arxiv_2407_16474/RateOfConvergence.lean) | Section 3 (Lemma 14, Theorem 12, Corollary 13) & Section 1 (`x = 0` convergence) | `abs_apply_sub_le_modulusOfContinuityOn_Ici`, `szaszOpLinearMap`, `szaszOp_sub_le_modulusOfContinuityOn_of_pos`, `szaszOp_rate_of_convergence`, `szaszOp_rate_of_convergence_bcf`, `tendsto_szaszOp_of_continuousOn`, `tendsto_szaszOp_zero_of_nonpos`, `tendsto_szaszOp_zero`, `tendsto_szaszOp_Ici` |
| [`AsymptoticExpansion.lean`](Papers/arxiv_2407_16474/AsymptoticExpansion.lean) | Section 1 (`\mathcal{D}_j^2 e_j = 0`) & Section 5 (Lemma 25, Theorem 21 + Remarks 22–24, Theorem 26 / Eqs. (10)–(11)) | `diffOp2_pow_self`, `MemSikkemaClass`, `MemSikkemaDecayClass`, `sikkema_asymptotic`, `sikkema_asymptotic_of_moments`, `szaszOp_asymptotic_expansion`, `szaszOp_asymptotic_expansion_all_orders`, `szaszOp_asymptotic_expansion_zero`, `szaszOp_asymptotic_expansion_one`, `asympCoeff`, `iteratedDeriv_szaszOp_asymptotic_expansion`, `iteratedDeriv_szaszOp_asymptotic_expansion_explicit`, `iteratedDeriv_szaszOp_asymptotic_expansion_zero`, plus witnesses (`witness_exp_*`, `witness_sikkema_asymptotic`) |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2407_16474
lake exe axioms --module Papers.arxiv_2407_16474
```
