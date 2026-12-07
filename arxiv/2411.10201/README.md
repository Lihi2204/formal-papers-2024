# Formalization of *A sharp higher order Sobolev embedding* (`arXiv:2411.10201v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results and proofs of Raul Hindov, Shahaf Nitzan,
Jan-Fredrik Olsen, and Eskil Rydhe, *"A sharp higher order Sobolev embedding"* (`arXiv:2411.10201v1`;
published in *Mathematika*, DOI: `10.1112/mtk.70012`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

All main results of Raul Hindov, Shahaf Nitzan, Jan-Fredrik Olsen, and Eskil Rydhe, *"A sharp
higher order Sobolev embedding"* (`arXiv:2411.10201v1`), including Theorem 1,
hold without modification. Below we record two minor boundary-index discrepancies in intermediate
statements of `main.tex` (`arXiv:2411.10201v1`), together with their
compiling Lean 4 counterexamples and sharp amended statements.

### 1. Boundary cases at $k = 1$ in Proposition 1(ii) and Proposition 2(iii)–(iv) (`main.tex` lines 180–182, 250–260)

In Section 2.1 (`main.tex` line 153), for integers $k \ge 1$, the kernel $b_k : \mathbb{R}^2 \to \mathbb{R}$
is defined by
$$b_k(x, y) = \frac{(x - y)^{k - 1}}{(k - 1)!}\left[\mathbbm{1}_{y < x < 0} - \mathbbm{1}_{y > x \ge 0}\right],$$
and for distinct nodes $y_1 < \dots < y_k$ with Lagrange basis $\{p_n\}_{n=1}^k$, line 243 defines
$B_k(x, y) = b_k(x, y) - \sum_{n=1}^k p_n(y) b_k(x, y_n)$. When $k \ge 2$, the factor
$(x - y)^{k - 1}$ vanishes at $x = y$, so all parts of Proposition 1 and Proposition 2 hold
verbatim. At the lowest order $k = 1$, where $(x - y)^0 = 1$ does not vanish on the diagonal
$x = y$:

1. **Proposition 1(ii) (`main.tex` lines 180–182)**:
   At $k = 1$ and $y = 0$, neither $0 < x < 0$ nor $0 > x \ge 0$ holds for any $x \in \mathbb{R}$,
   so $b_1(x, 0) = 0$ identically and $\lim_{x \to 0^-} b_1(x, 0) = 0$, whereas the displayed
   $y \le 0$ branch $\frac{(-y)^{k - 1}}{(k - 1)!}$ evaluates at $k = 1, y = 0$ to
   $\frac{0^0}{0!} = 1$ (under the polynomial convention $0^0 = 1$ used in line 153 and line 275).
   - **Counterexample**: `Papers.arxiv_2411_10201.not_tendsto_bKernel_one_zero_nhdsWithin_Iio_one`
     (and `tendsto_bKernel_one_zero_nhdsWithin_Iio`) in `LeftInverseKernel.lean`.
   - **Amended statements**: `tendsto_bKernel_nhdsWithin_Iio_zero_of_two_le` (verbatim for all
     $k \ge 2$) and `tendsto_bKernel_nhdsWithin_Iio_zero` (assigning $y = 0$ to the $0$ branch for
     all $k \ge 1$).
2. **Proposition 2(iii) (`main.tex` line 250)**:
   At $k = 1$, $p_1 \equiv 1$ and $B_1(x, y) = b_1(x, y) - b_1(x, y_1)$ is a nonzero indicator step
   function whenever $y \ne y_1$; for instance, with $y_1 = 1$ and $y = 2$,
   $B_1(x, 2) = -\mathbbm{1}_{[1, 2)}(x)$ has jump discontinuities at $x = 1$ and $x = 2$.
   - **Counterexample**: `Papers.arxiv_2411_10201.not_continuous_BKernel_one` in
     `LeftInverseKernel.lean`.
   - **Formalized statement**: `continuous_BKernel_fst` in `LeftInverseKernel.lean` establishes
     continuity of $x \mapsto B_k(x, y)$ for all integers $k \ge 2$ and all $y \in \mathbb{R}$.
3. **Proposition 2(iv) (`main.tex` lines 251–260)**:
   At $k = 1$, with $y_1 = 1$, $x = 1 \le y_1$, and $y = 0$, $B_1(1, 0) = b_1(1, 0) - b_1(1, 1) = 0$,
   whereas $\frac{(1 - 0)^0}{0!}\mathbbm{1}_{0 < 1} = 1$.
   - **Counterexample**: `Papers.arxiv_2411_10201.BKernel_one_ne_formula_at_first` in
     `LeftInverseKernel.lean`.
   - **Amended statements**: `BKernel_of_le_first` and `BKernel_of_last_le` hold verbatim for all
     $k \ge 2$; moreover, exterior vanishing outside $[-1, 1]$ (`BKernel_eq_zero_of_outside_Icc`)
     and the constant-sign property Proposition 2(v) (`BKernel_nonneg_or_nonpos`) hold for all
     integers $k \ge 1$ (since $t \mapsto b_1(x, t)$ is antitone for each fixed $x \in \mathbb{R}$),
     so Section 2.2 and Theorem 1 hold for all $k \ge 1$.

### 2. Order $k = 0$ in Lemma 2 of Section 2.3 (`main.tex` lines 397–402)

While Theorem 1 (`main.tex` line 92) and inequality (1) are stated for integers
$k \ge 1$, Lemma 2 (the lemma in Section 2.3, `main.tex` lines 397–402) writes
*"For all integers $k \ge 0$, we have equality in (1) if and only if $f$ is equal to a
constant multiple of the Landau kernel $L_k(x)$."*

At $k = 0$ (with $(-1)!! = 1$), the norm ratio identity
$\frac{\|L_0\|_{L^1(-1, 1)}}{\|L_0^{(0)}\|_{L^2(-1, 1)}} = \sqrt{2} = \frac{1}{(-1)!!\sqrt{0 + 1/2}}$
and the Cauchy–Schwarz bound $\|f\|_{L^1(-1, 1)} \le \sqrt{2}\|f\|_{L^2(-1, 1)}$ hold on
$W^{0, 2}_0(-1, 1) = L^2(-1, 1)$, but equality holds whenever $|f|$ is constant almost everywhere on
$(-1, 1)$. In particular, the sign step function
$f = \mathbbm{1}_{(0, 1)} - \mathbbm{1}_{(-1, 0)}$ belongs to $W^{0, 2}_0(-1, 1)$ and satisfies
$\|f\|_{L^1(-1, 1)} = 2 = \sqrt{2}\|f\|_{L^2(-1, 1)}$, yet is not equal (even almost everywhere on
$(-1, 1)$) to any constant multiple of $L_0(x) = 1$.

- **Counterexamples**: `Papers.arxiv_2411_10201.signStepWkp0_attains_equality_zero` and
  `not_exists_smul_landauKernelWkp0_zero_eq_signStepWkp0` (together with pointwise versions
  `signStepFun_attains_equality_zero` and
  `not_exists_const_mul_landauKernelExt_zero_ae_eq_signStepFun`) in `LandauNorms.lean`.
- **Amended statements**: The Landau norm ratio identity holds for all $k \ge 0$
  (`landauKernelExt_norm_ratio`), and the full `iff` extremal characterization holds for all
  integers $k \ge 1$ (`sharp_sobolev_eq_iff_wkp0_succ`, `sharp_sobolev_eq_iff`, and
  `sharp_sobolev_eq_iff_eqOn_Icc` in `SharpSobolevEmbedding.lean`).

## Source & Attribution

- **Title**: *A sharp higher order Sobolev embedding*
- **Author(s)**: Raul Hindov, Shahaf Nitzan, Jan-Fredrik Olsen, Eskil Rydhe
- **Copyright**: Copyright © 2024 Raul Hindov, Shahaf Nitzan, Jan-Fredrik Olsen, Eskil Rydhe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.10201v1 (`arXiv:2411.10201v1`, submitted 2024-11-15); published in *Mathematika* (DOI: https://doi.org/10.1112/mtk.70012)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All compiled theorems, propositions, lemmas, remarks, definitions, and motivational identities in
`main.tex` (`arXiv:2411.10201v1`) are formalized inside
`namespace Papers.arxiv_2411_10201` under standard Lean axioms, with no external axioms or
unproved hypotheses:

- **Main Theorem (Theorem 1 and inequality (1))**: For every integer $k \ge 1$
  and every $f \in W^{k,2}_0(-1, 1)$ (stated both on the canonical zero-trace Sobolev space
  `TauCeti.Wkp0 volume ⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2 k` and on the equivalent pointwise
  compactly supported function space `MemWkp0UnitInterval k 2 f`),
  $$\int_{-1}^1 |f(x)|\,dx \le \frac{1}{(2k-1)!!\sqrt{k + \frac{1}{2}}}
    \left(\int_{-1}^1 |f^{(k)}(x)|^2\,dx\right)^{1/2},$$
  with equality if and only if $f$ is a scalar multiple of the Landau kernel
  $L_k(x) = (1 - x^2)^k$ on $[-1, 1]$ (`sharp_higher_order_sobolev_embedding_wkp0`,
  `sharp_higher_order_sobolev_embedding`, `sharp_sobolev_eq_iff_eqOn_Icc`).
- **Introduction identities**: Coincidence of the sharp constant with Kalyabin's lower estimate at
  $q = 1$ (`kalyabinLowerBound_one_eq_sharpSobolevConst`) and the $k$-fold partial-integration
  Rayleigh-quotient identity (`integral_neg_one_pow_mul_iteratedDeriv_two_mul`,
  `integral_sign_mul_l1_mul_self`, `sInf_rayleigh_quotient`).
- **Section 2.1 — Explicit left-inverse kernels**: Construction and properties of $b_k(x, y)$
  (Proposition 1 and its discontinuity remark `not_continuousAt_bKernel_zero`), the
  truncated-monomial interpolation lemma (Lemma 1) and its shifted remark
  (`shifted_posMonomial_eq_eval_le_first_or_last_le`), and the Lagrange-interpolated left-inverse
  kernel $B_k(x, y)$ (Proposition 2), including constant sign in $x$ for all $k \ge 1$.
- **Section 2.2 — Monic Legendre minimization**: Integral representation and Cauchy–Schwarz
  reduction to monic polynomial minimization in $L^2(-1, 1)$, unique minimization by the monic
  Legendre polynomial $P_k(y) = \frac{k!}{(2k)!}\frac{d^k}{dy^k}[(y^2 - 1)^k]$ via orthogonal
  expansion, exact $L^2(-1, 1)$ norm formula, and strict Gauss–Legendre root factorization in
  $(-1, 1)$.
- **Section 2.3 — Sharpness and extremal characterization**: Exact $L^1(-1, 1)$ and $k$-th
  derivative $L^2(-1, 1)$ norms of the Landau kernel $L_k$ for all $k \ge 0$, together with the
  full equality characterization (Lemma 2) for all $k \ge 1$ (`sharp_sobolev_eq_iff_wkp0_succ`,
  `sharp_sobolev_eq_iff`, `sharp_sobolev_eq_iff_eqOn_Icc`). Boundary-index statement notes at
  $k = 1$ in Section 2.1 and $k = 0$ in Section 2.3 are documented in `## Formalization Notes`.

## Module Overview

- [`Papers/arxiv_2411_10201.lean`](Papers/arxiv_2411_10201/) — Umbrella module re-exporting all
  formalized components.
- [`Papers/arxiv_2411_10201/SobolevSpace.lean`](Papers/arxiv_2411_10201/SobolevSpace.lean) — Canonical zero-boundary
  Sobolev space `Wkp0UnitInterval`, scalar weak derivative extraction `weakDerivFun`, continuous
  $C^{k-1}(\mathbb{R})$ representative `sobolevRep`, equivalence with `MemWkp0UnitInterval`, and
  the Landau kernel `landauKernel` / `landauKernelExt` / `landauKernelWkp0`.
- [`Papers/arxiv_2411_10201/LeftInverseKernel.lean`](Papers/arxiv_2411_10201/LeftInverseKernel.lean) — Kernels `bKernel`
  and `BKernel`, Lagrange basis `lagrangeBasis`, Proposition 1 (i)–(ii) and $y$-axis jump
  discontinuity, Lemma 1 and its shifted remark, Proposition 2 (i), (iii)–(v), vertical nodal
  integral identities, and $k = 1$ boundary-case counterexamples.
- [`Papers/arxiv_2411_10201/LegendreMinimization.lean`](Papers/arxiv_2411_10201/LegendreMinimization.lean) — Sharp constant
  `sharpSobolevConst`, monic Legendre polynomials `monicLegendre`, Rodrigues and classical Legendre
  bridges, unique $L^2(-1, 1)$ minimization over monic polynomials, Gauss–Legendre roots
  `legendreRoots`, Landau polynomial norms, and Kalyabin's lower estimate at $q = 1$.
- [`Papers/arxiv_2411_10201/ReproducingInequality.lean`](Papers/arxiv_2411_10201/ReproducingInequality.lean) — Reproducing
  identities Proposition 1 (iii) and Proposition 2 (ii), Fubini and Cauchy–Schwarz kernel
  estimates, monic-polynomial upper bound, and the sharp Sobolev inequality `sharp_sobolev_ineq` /
  `sharp_sobolev_ineq_wkp0_succ`.
- [`Papers/arxiv_2411_10201/LandauNorms.lean`](Papers/arxiv_2411_10201/LandauNorms.lean) — Norm evaluations and equality
  attainment for scalar multiples of `landauKernelExt` and `landauKernelWkp0`, the $k = 0$
  non-uniqueness witness `signStepFun` / `signStepWkp0`, and the Section 1 Rayleigh partial
  integration identities.
- [`Papers/arxiv_2411_10201/SharpSobolevEmbedding.lean`](Papers/arxiv_2411_10201/SharpSobolevEmbedding.lean) — Equality
  rigidity (`only if` direction) for all $k \ge 1$, full Section 2.3 extremal characterization
  (Lemma 2), supremum/infimum best-constant theorems, headline Theorem 1
  (`sharp_higher_order_sobolev_embedding` and `sharp_higher_order_sobolev_embedding_wkp0`), and
  strict-inequality non-vacuity checks.
