# Probabilistic Derangement Numbers and Polynomials (`arXiv:2401.03986v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record three statement discrepancies encountered while formalizing `main.tex` (`arXiv:2401.03986v1`, submitted 2024-01-08). For each item, the formalization provides both a compiling counterexample on `gammaMeasure 1 1` ($\Gamma(1, 1)$, satisfying all standing probability, moment-generating-function, and independence hypotheses of the paper) and the corresponding sharp amended theorem in `namespace Papers.arxiv_2401_03986`.

### 1. Theorem 2.3 and Equation (21) (`main.tex`, lines 203–213)

- **Compiled statement in `arXiv:2401.03986v1`**:
  $$\phi_n^Y(1 - x) = \sum_{l=0}^n \sum_{k=0}^l \binom{n}{l} {l \brace k}_Y D_k(x) (-1)^l E[Y^{n - l}].$$
- **Note**: In equation (21) (`main.tex`, line 203 to line 204), interchanging $\sum_{k=0}^{\infty} \sum_{l=k}^{\infty}$ to $\sum_{l=0}^{\infty} \sum_{k=0}^l$ replaced the factor $(-1)^k$ (from $(1 - E[e^{Yt}])^k = (-1)^k (E[e^{Yt}] - 1)^k$) with $(-1)^l$. For $Y \sim \Gamma(1, 1)$ at $n = 2$ and $x = 2$, $\phi_2^Y(-1) = -1$, whereas the printed double sum with $(-1)^l$ evaluates to $7$.
- **Lean counterexample**: `Papers.arxiv_2401_03986.gamma_counterexample_probBellPoly_outer_sign` (`Papers/arxiv_2401_03986/BellAndEuler.lean`).
- **Formalized statement**: Restoring $(-1)^k$ yields the identity valid for all $n \ge 0$, all $x \in \mathbb{R}$, and all random variables $Y$ whose moment generating function exists in a neighborhood of $0$:
  $$\phi_n^Y(1 - x) = \sum_{l=0}^n \sum_{k=0}^l \binom{n}{l} {l \brace k}_Y D_k(x) (-1)^k E[Y^{n - l}],$$
  proved in `Papers.arxiv_2401_03986.probBellPoly_one_sub_eq_sum`.

### 2. Theorem 2.4 and Equation (24) (`main.tex`, lines 222–240)

- **Compiled statement in `arXiv:2401.03986v1`**:
  $$\sum_{m=0}^n \binom{n}{m} \phi_m^Y(1 - x) E_{n - m}^Y = 2 e^{x - 1} \sum_{m=0}^{\infty} \frac{D_m(x)}{m!} (-1)^m E[S_m^n].$$
- **Note**: Equation (24) substitutes $u = -E[e^{Yt}]$ into $\frac{e^{(x - 1)u}}{1 - u} = \sum_{m=0}^{\infty} D_m(x) \frac{u^m}{m!}$, whose radius of convergence is $1$, and expands around $t = 0$ where $\lvert -E[e^{0 \cdot Y}]\rvert = 1$ lies on the boundary of the disk of convergence. Because $\lim_{m \to \infty} \frac{D_m(x)}{m!} = e^{x - 1} > 0$, at $n = 0$ (where $E[S_m^0] = 1$ for every $m \ge 0$) the general term $\frac{D_m(x)}{m!} (-1)^m E[S_m^0]$ has absolute value tending to $e^{x - 1} > 0$ rather than $0$, so the undamped series diverges on every probability space and for every $x \in \mathbb{R}$ (for instance, at $x = 1$ and $n = 0$ it becomes $2 \sum_{m=0}^{\infty} (-1)^m$, while the left-hand side equals $1$).
- **Lean counterexamples**: `Papers.arxiv_2401_03986.not_summable_derangementPoly_partialSum_zero` and `Papers.arxiv_2401_03986.gamma_counterexample_thm_2_4_not_summable` (`Papers/arxiv_2401_03986/BellAndEuler.lean`).
- **Amended statements**:
  1. **Generating-function convergence on $\{\,t \in \mathbb{R} : \lvert E[e^{tY}]\rvert < 1\,\}$** (such as $t < 0$ for every $Y \sim \Gamma(\alpha, \beta)$ with $\alpha, \beta > 0$, verified in `abs_mgf_lt_one_of_hasLaw_gammaMeasure_of_neg`):
     $$\frac{1}{1 + E[e^{tY}]} e^{(1 - x) E[e^{tY}]} = \sum_{m=0}^{\infty} \frac{D_m(x)}{m!} (-1)^m E[e^{t S_m}],$$
     proved in `Papers.arxiv_2401_03986.hasSum_derangementPoly_mgf_partialSum`.
  2. **Universal Abel-summability coefficient identity**: Because $\frac{e^{(x - 1)u}}{1 - u}$ is analytic at $u = -1$ (its sole singularity being $u = 1$), for every $Y$ satisfying the moment condition, every $n \ge 0$, every $x \in \mathbb{R}$, and every $\lvert z\rvert < 1$, the damped series $\sum_{m=0}^{\infty} \frac{D_m(x)}{m!} (-z)^m E[S_m^n]$ is summable and satisfies the radial limit
     $$\lim_{z \to 1^-} 2 e^{x - 1} \sum_{m=0}^{\infty} \frac{D_m(x)}{m!} (-z)^m E[S_m^n] = \sum_{m=0}^n \binom{n}{m} \phi_m^Y(1 - x) E_{n - m}^Y,$$
     proved in `Papers.arxiv_2401_03986.summable_damped_derangementPoly_partialSum` and `Papers.arxiv_2401_03986.tendsto_abelSum_derangementPoly_partialSum`.

### 3. Theorem 2.6 and Equation (28) at $r = 0$ (`main.tex`, lines 258–270)

- **Compiled statement in `arXiv:2401.03986v1`**: For $n \ge r \ge 0$,
  $$D_n^{(r, Y)} = n! \sum_{l=r}^n \binom{l - 1}{r - 1} \frac{D_{n - l}^Y}{(n - l)!}.$$
- **Note**: Equation (28) expands $\left(\frac{t}{1 - t}\right)^r = \sum_{l=r}^{\infty} \binom{l - 1}{r - 1} t^l$, which requires $r \ge 1$ under the standard integer binomial convention $\binom{m}{k} = 0$ for $k < 0$ (`intBinom`). At $r = 0$ and $n = 0$, $D_0^{(0, Y)} = D_0^Y = 1$, whereas $\binom{-1}{-1} = 0$ makes the right-hand side vanish.
- **Lean counterexample**: `Papers.arxiv_2401_03986.gamma_counterexample_probRDerangementNum_r_zero` (`Papers/arxiv_2401_03986/RDerangementAndType2.lean`).
- **Amended statements**:
  1. For $1 \le r \le n$, `Papers.arxiv_2401_03986.probRDerangementNum_eq_sum_choose_sub_one` proves $D_n^{(r, Y)} = n! \sum_{l=r}^n \binom{l - 1}{r - 1} \frac{D_{n - l}^Y}{(n - l)!}$.
  2. Writing the negative-binomial coefficient in upper-index form $\binom{l - 1}{l - r}$ (`Ring.choose ((l : ℤ) - 1) (l - r)`), `Papers.arxiv_2401_03986.probRDerangementNum_eq_sum_ringChoose_sub` proves $D_n^{(r, Y)} = n! \sum_{l=r}^n \binom{l - 1}{l - r} \frac{D_{n - l}^Y}{(n - l)!}$ for all $0 \le r \le n$.

## Source & Attribution

- **Title**: *Probabilistic derangement numbers and polynomials*
- **Author(s)**: Taekyun Kim, Dae San Kim
- **Copyright**: Copyright © 2024 Taekyun Kim, Dae San Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.03986 (`arXiv:2401.03986v1`, submitted 2024-01-08); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory contains a complete Lean 4 formalization of `arXiv:2401.03986v1` (*Probabilistic derangement numbers and polynomials*, by Taekyun Kim and Dae San Kim) proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero open-conjecture assumptions.

All paper-specific definitions, theorems, and counterexamples live inside `namespace Papers.arxiv_2401_03986` and are exported through `Papers/arxiv_2401_03986.lean`:

- Random variables are modeled on arbitrary measurable probability spaces `(Ω, P)` (`[MeasurableSpace Ω]`, `[IsProbabilityMeasure P]`), with the paper's standing moment-generating-function hypothesis $E[e^{tY}] = \sum_{n=0}^{\infty} E[Y^n] \frac{t^n}{n!}$ ($|t| < r$) represented by Mathlib's `0 ∈ interior (integrableExpSet Y P)` and proved equivalent to the existence of a positive radius on which `mgf Y P` admits that convergent moment expansion (`mem_interior_integrableExpSet_zero_iff_exists_hasSum`).
- Mutually independent copy sequences $(Y_j)_{j \ge 1}$ and their partial sums $S_k = \sum_{j=1}^k Y_j$ ($S_0 = 0$) are modeled via `ProbabilityTheory.iIndepFun` and `ProbabilityTheory.IdentDistrib` (`partialSum`), and canonically constructed on infinite product spaces via `MeasureTheory.Measure.infinitePi` (`iidMeasure`, `iidSeq`).
- All generating-function sequences ($D_n^{(r)}$, $D_n(x)$, $d_n(x)$, ${n \brace k}_Y$, $D_n^Y(x)$, $E_n^Y$, $D_n^{(r, Y)}$, and $d_n^Y(x)$) are defined directly via iterated Taylor derivatives at $t = 0$ of their exponential generating functions, so explicit finite-sum formulas and recurrences are proved as genuine theorems rather than definitional unfoldings.
- Gamma random variables $X \sim \Gamma(\alpha, \beta)$ ($\alpha, \beta > 0$) are modeled via `ProbabilityTheory.HasLaw X (gammaMeasure α β) P`, matching the paper's density $\frac{\beta}{\Gamma(\alpha)} e^{-\beta x} (\beta x)^{\alpha - 1}$ on $[0, \infty)$ (`gammaPDFReal_eq_paper_density`).
- Three statement discrepancies in `arXiv:2401.03986v1` (in Theorems 2.3, 2.4, and 2.6) are documented in `## Formalization Notes` alongside compiling $\Gamma(1, 1)$ counterexamples and sharp amended theorems.

## Module Guide & Source Mapping

| Source section (`main.tex`) | Lean module | Main formalized content |
|:--- |:--- |:--- |
| Section 1 (eqs. (1)–(14), lines 61–149) & Section 2 (eq. (15), Theorems 2.1–2.2, lines 150–199) | `Papers/arxiv_2401_03986/Preliminaries.lean` | Classical derangement numbers (`numDerangements`), $r$-derangement numbers (`rDerangementNum`), derangement polynomials (`derangementPoly`), type-2 derangement polynomials (`derangementPolyType2`), Fubini and Stirling generating series, MGF analyticity equivalence (`mem_interior_integrableExpSet_zero_iff_exists_hasSum`), i.i.d. partial sums (`partialSum`, `iidMeasure`, `iidSeq`), probabilistic Stirling numbers of the second kind (`probStirlingSecond`) and Bell polynomials (`probBellPoly`), Gamma distribution moments and $E[(X - 1 + p)^n] = D_n(p)$ for $X \sim \Gamma(1, 1)$ (`expect_sub_one_add_pow_eq_derangementPoly`), probabilistic derangement polynomials and numbers (`probDerangementPoly`, `probDerangementNum`), explicit sum and binomial convolution formulas (`probDerangementPoly_eq_factorial_mul_sum`, `probDerangementPoly_eq_sum_choose_mul`), and first-order recurrences (`probDerangementPoly_sub_mul_pred`, `probDerangementNum_sub_mul_pred`). |
| Section 2 (eqs. (21)–(25), Theorems 2.3–2.4, lines 200–240) | `Papers/arxiv_2401_03986/BellAndEuler.lean` | Expansion of $\phi_n^Y(1 - x)$ in classical derangement polynomials (`probBellPoly_one_sub_eq_sum`) and $\Gamma(1, 1)$ sign counterexample (`gamma_counterexample_probBellPoly_outer_sign`), probabilistic Euler numbers (`probEulerNum`) with EGF and Stirling expansion, undamped divergence at $n = 0$ (`not_summable_derangementPoly_partialSum_zero`, `gamma_counterexample_thm_2_4_not_summable`), convergent generating-function series on $\{t : \lvert E[e^{tY}]\rvert < 1\}$ (`hasSum_derangementPoly_mgf_partialSum`), and universal Abel-summability repair as $z \to 1^-$ (`summable_damped_derangementPoly_partialSum`, `tendsto_abelSum_derangementPoly_partialSum`). |
| Section 2 (eqs. (26)–(42), Theorems 2.5–2.12, lines 241–384) | `Papers/arxiv_2401_03986/RDerangementAndType2.lean` | Probabilistic $r$-derangement numbers (`probRDerangementNum`), Theorem 2.5 (`probRDerangementNum_eq_factorial_mul_sum`), Theorem 2.6 for $1 \le r \le n$ (`probRDerangementNum_eq_sum_choose_sub_one`) and for all $0 \le r \le n$ (`probRDerangementNum_eq_sum_ringChoose_sub`) with $r = 0$ boundary witness (`gamma_counterexample_probRDerangementNum_r_zero`), Theorem 2.7 (`moment_eq_factorial_mul_sum_probRDerangementNum`), Theorem 2.8 (`probRDerangementNum_add_eq_factorial_mul_sum`), probabilistic derangement polynomials of type 2 (`probDerangementPolyType2`), Theorem 2.9 (`probDerangementPolyType2_eq_factorial_mul_sum`, `probDerangementPolyType2_eq_mul_pred_add`), Theorem 2.10 (`sum_probDerangementPolyType2_mul_stirlingSecond_eq`), Theorem 2.11 (`probDerangementPolyType2_eq_sum_stirlingFirst`), Theorem 2.12 for $Y \sim \Gamma(1, 1)$ (`probDerangementPoly_of_hasLaw_gammaMeasure_one_one`), and intended-domain non-vacuity across $\Gamma(\alpha, \beta)$ laws (`gamma_domain_witness`). |
| Umbrella | `Papers/arxiv_2401_03986.lean` | Re-exports all three modules above. |
