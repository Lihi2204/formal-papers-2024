# Formalization of `arXiv:2404.11902`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xian-Jin Li, *"On the spectrum of a differential operator on a
Hilbert-Pólya space"* (`arXiv:2404.11902v1`, submitted `2024-04-18`;
`main.tex`). All declarations live inside
`namespace Papers.arxiv_2404_11902` and are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On the spectrum of a differential operator on a Hilbert-Pólya space*
- **Author(s)**: Xian-Jin Li
- **Copyright**: Copyright © 2024 Xian-Jin Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.11902 (`arXiv:2404.11902`); arXiv math.CA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **All paper results formalized under standard Lean axioms**: Every compiled definition,
  operator, equation, lemma, and theorem proved in `arXiv:2404.11902` — Equation `(1.1)`
  (`eq1_1`), Theorem 1.1 (`thm1_1`), Lemma 2.1 (`lem2_1`), Lemma 2.2 (`lem2_2`), Theorem 1.2
  (`thm1_2`), repaired Lemma 3.1 (`lem3_1`, `lem3_1_sided`), Lemma 3.2 (`lem3_2`, `lem3_2_memLp`),
  repaired Lemma 3.3 (`lem3_3`, `lem3_3_memLp`), Lemma 3.4 (`lem3_4`, `lem3_4_memLp`), and
  Theorem 1.3 (`thm1_3`, via Equations `(3.4)` and `(3.5)`) — is formalized in Lean 4 without
  `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Statement discrepancies and repairs**: Two compiled lemmas (Lemma 3.1 and Lemma 3.3) have
  statement-level discrepancies in `main.tex`: missing regularity/summability hypotheses and an
  omitted `t` in `\sin(2l+1)\pi` for Lemma 3.1, and the omitted hypothesis $\mathrm{Re}\,\rho < 1/2$
  for Lemma 3.3. Compiling standard-Lean-axioms counterexamples (`lem3_1_counterexample` and
  `lem3_3_counterexample`) and sharp repaired theorems (`lem3_1`, `lem3_1_sided`, `lem3_3`,
  `lem3_3_memLp`) are documented in [Formalization Notes](#formalization-notes), and every downstream theorem
  (`thm1_1`, `thm1_3`) is proved unconditionally from the repaired statements.
- **Background prose citations**: Section 1 (`main.tex:71–73`) cites Ge–Li–Wu–Xue `[glwx]` in
  introductory prose for the converse characterization that every eigenvalue of $D_-$ on
  $\mathcal{H}$ is a nontrivial zero of $\zeta$; the source paper itself constructs and proves
  the eigenfunction direction (`eq1_1` and `hilbertPolyaDiffOp_eigenfunction`), and does not
  state `[glwx]` as a numbered theorem.

## Module Map

- [Papers/arxiv_2404_11902.lean](Papers/arxiv_2404_11902/) — root export importing all 17 leaf
  modules.
- [HMinus.lean](Papers/arxiv_2404_11902/HMinus.lean) — `IsSchwartzMulPos` ($S(\mathbb{R}_+^\times)$), `IsHMinus`,
  `HMinus` ($\mathcal{H}_-$), `eulerDiffOp` / `eulerDiffLinear` ($D$), `zetaOp` ($Z$), `zetaInv`
  ($Z^{-1}$), and `deltaF` ($\delta_{l, F}$).
- [HilbertPolyaSpace.lean](Papers/arxiv_2404_11902/HilbertPolyaSpace.lean) — `fourier2Pi` ($\mathfrak{F}$), `IsHCap` /
  `HCap` ($\mathcal{H}_\cap$), `ZImageHCap` ($Z\mathcal{H}_\cap$), invariance under $D$,
  `HilbertPolyaSpace` ($\mathcal{H} = \mathcal{H}_-/Z\mathcal{H}_\cap$), and `hilbertPolyaDiffOp`
  ($D_-$).
- [Eigenfunction.lean](Papers/arxiv_2404_11902/Eigenfunction.lean) — Xian-Jin Li's kernel `liEta` / `liEtaSchwartz`
  ($\eta$), self-duality `fourier2Pi_liEta`, `liEta_mem_HCap`, `IsNontrivialZetaZero`,
  `eigenfunctionF` ($F_\rho$), `eq1_1`, `eigenfunctionF_mem_HMinus`, and
  `hilbertPolyaDiffOp_eigenfunction`.
- [MellinKernels.lean](Papers/arxiv_2404_11902/MellinKernels.lean) — vertical decay of Mellin transforms on
  $\mathcal{H}_-$, classical Mellin inversion on $\mathcal{H}_-$, and polynomial vertical lower
  bounds for $\zeta(s)$ near $\mathrm{Re}\,s = 1$.
- [ZetaInvMellin.lean](Papers/arxiv_2404_11902/ZetaInvMellin.lean) — Mellin transform identity
  $\widehat{Z^{-1}F}(s) = \widehat{F}(s)/\zeta(s)$ and contour shift to $\mathrm{Re}\,s = 1$.
- [ZetaInvL1.lean](Papers/arxiv_2404_11902/ZetaInvL1.lean) — global $L^1(\mathbb{R})$ integrability
  `integrable_zetaInv_of_isHMinus` for $F \in \mathcal{H}_-$.
- [ZetaInvFourier.lean](Papers/arxiv_2404_11902/ZetaInvFourier.lean) — `lem2_1` (Lemma 2.1), pointwise Möbius
  inversion `tsum_zetaInv_mul_eq`, and vanishing mean `fourier2Pi_zetaInv_zero`.
- [FourierDirichletKernel.lean](Papers/arxiv_2404_11902/FourierDirichletKernel.lean) — Dirichlet kernel identities, Jordan
  inequality, smooth `sincPiInv` and `cotPiDefect` bounds, `lem3_1_sided`, `lem3_1`, and
  `lem3_1_counterexample` (Lemma 3.1).
- [ZetaInversionLimit.lean](Papers/arxiv_2404_11902/ZetaInversionLimit.lean) — `fourier_dirichlet_error_decomp`
  (Equation (3.5)) and `thm1_1` (Theorem 1.1).
- [ExplicitDeltaFormula.lean](Papers/arxiv_2404_11902/ExplicitDeltaFormula.lean) — `lem2_2` (Lemma 2.2),
  `thm1_2_first`, `thm1_2_second`, and `thm1_2` (Theorem 1.2).
- [EigenfunctionZetaInvMellin.lean](Papers/arxiv_2404_11902/EigenfunctionZetaInvMellin.lean) — Mellin representation,
  Euler identity, and rapid vertical decay for $Z^{-1}F_\rho$.
- [L2ErrorLemmas.lean](Papers/arxiv_2404_11902/L2ErrorLemmas.lean) — vertical Mellin inversion bridge
  (`zetaInv_eigenfunctionF_mellin_data`, $\mathrm{Re}\,\rho < 2$) and $L^1(\mathbb{R})$
  integrability (`integrable_zetaInv_eigenfunctionF_of_re_lt_one`, $\mathrm{Re}\,\rho < 1$).
- [Section3Bounds.lean](Papers/arxiv_2404_11902/Section3Bounds.lean) — exact `(3.5)` decomposition
  `fourier_dirichlet_error_decomp_eigenfunctionF` for $Z^{-1}F_\rho$ when $\mathrm{Re}\,\rho < 1$.
- [RemainderL2Error.lean](Papers/arxiv_2404_11902/RemainderL2Error.lean) — equality of asymmetric and symmetric remainders
  for $Z^{-1}F_\rho$, `lem3_2` (Lemma 3.2), and `lem3_2_memLp`.
- [TailL2Error.lean](Papers/arxiv_2404_11902/TailL2Error.lean) — `lem3_4` (Lemma 3.4) and `lem3_4_memLp`.
- [Lem33Counterexample.lean](Papers/arxiv_2404_11902/Lem33Counterexample.lean) — critical-line counterexample
  `lem3_3_counterexample` to unguarded Lemma 3.3 at `riemannZetaCriticalLineZero 0`.
- [CotangentL2Error.lean](Papers/arxiv_2404_11902/CotangentL2Error.lean) — repaired `lem3_3` (Lemma 3.3),
  `lem3_3_memLp`, and **Theorem 1.3** (`thm1_3`).

## Shared Prerequisites Reused

- `PaperLib.Analysis.MellinTransform.{Strip,Differential,Inversion,Asymptotics}` — vertical
  strip analyticity, Mellin differentiation, vertical inversion, and asymptotics.
- `PaperLib.NumberTheory.ExplicitPrimeAbundancy.{ZetaBounds,ZetaGrowthBounds,ZetaLogDeriv}` —
  vertical bounds for $\zeta(s)$ and $\zeta'(s)/\zeta(s)$.
- `PaperLib.NumberTheory.LSeries.RiemannXi.HardyZeros` — existence and critical-line property
  of `riemannZetaCriticalLineZero`.

## Formalization Notes

This file records discrepancies between the compiled LaTeX source
(`main.tex`, `arXiv:2404.11902v1`, `2024-04-18`) and the exact
mathematical statements that hold unconditionally, together with compiling counterexamples and
repaired formalizations proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

### 1. Lemma 3.1 (`main.tex`, lines 203–216)

### Source discrepancy

In `main.tex` (lines 203–216), Lemma 3.1 states that for every even function $f \in L^1(\mathbb{R})$
with $\mathfrak{F}f(0) = 0$ and every positive integer $l$,
$$\frac{1}{x} \sum_{m=1}^l \mathfrak{F} f\!\left(\frac{m}{x}\right)
  = \sum_{m=1}^\infty \frac{f(mx + 0) + f(mx - 0)}{2}
    + \int_0^{1/2} f(xt)\frac{\sin(2l+1)\pi t}{\sin \pi t}\,dt + R(f, x),$$
where
$$R(f, x) = \sum_{m=1}^\infty \int_m^{m+1/2} \{f(tx) - f(mx + 0)\}\frac{\sin(2l+1)\pi}{\sin \pi t}\,dt
  + \sum_{m=1}^\infty \int_{m-1/2}^m \{f(tx) - f(mx - 0)\}\frac{\sin(2l+1)\pi t}{\sin \pi t}\,dt.$$

There are two discrepancies in this literal statement:

1. **Missing regularity and summability hypotheses**: Assuming only $f \in L^1(\mathbb{R})$ even
   with $\mathfrak{F}f(0) = 0$ (or even adding $f \in C^\infty(\mathbb{R})$ and $f(0) = 0$) does
   not ensure that the one-sided limits $f(mx \pm 0)$ exist, that
   $\sum_{m=1}^\infty \frac{f(mx+0)+f(mx-0)}{2}$ converges, or that the remainder series in
   $R(f, x)$ converge.
2. **Missing variable factor `t` in the first remainder integrand (`main.tex:211`)**: The first
   integral in $R(f, x)$ prints `\sin(2l+1)\pi` instead of `\sin(2l+1)\pi t` (cf. `main.tex:213`
   and Equation (3.5) at `main.tex:483`).

### Compiling counterexample

In [FourierDirichletKernel.lean](Papers/arxiv_2404_11902/FourierDirichletKernel.lean), the theorem
`Papers.arxiv_2404_11902.lem3_1_counterexample` constructs an explicit smooth, integrable, even
function $f : \mathbb{R} \to \mathbb{C}$ (`ContDiff ℝ (⊤ : ℕ∞) f`, `Integrable f`,
`∀ t, f (-t) = f t`, `f 0 = 0`, and `(∫ t, f t) = 0`) using a train of narrow smooth spikes
centered at $\pm m$ ($m \in \mathbb{N}_+$) balanced by a smooth inner bump on $[-1/2, 1/2]$, such
that `¬ Summable (fun m : ℕ+ ↦ f (m : ℝ))` and the literal `tsum` identity fails at $x = 1$,
$l = 1$ (proved under standard Lean axioms).

### Repaired formalization and downstream impact

In [FourierDirichletKernel.lean](Papers/arxiv_2404_11902/FourierDirichletKernel.lean), `dirichletRemainder` and
`dirichletRemainderSided` include the intended factor $t$ inside $\sin((2l+1)\pi t)$. The repaired
statements `Papers.arxiv_2404_11902.lem3_1_sided` (assuming summability of the one-sided limit
sequences `Filter.limUnder (𝓝[>] (m * x)) f` and `Filter.limUnder (𝓝[<] (m * x)) f`) and
`Papers.arxiv_2404_11902.lem3_1` (assuming `ContinuousOn f (Set.Ioi 0)` and
`Summable (fun m : ℕ+ ↦ f ((m : ℝ) * x))`) are proved in full. All downstream applications in
`ZetaInversionLimit.lean` (`thm1_1`), `Section3Bounds.lean`
(`fourier_dirichlet_error_decomp_eigenfunctionF`), and `CotangentL2Error.lean` (`thm1_3`) satisfy
these repaired hypotheses and are proved in full.

---

### 2. Lemma 3.3 (`main.tex`, lines 331–334)

### Source discrepancy

In `main.tex` (lines 331–334), Lemma 3.3 states:
> Let $f(t) = Z^{-1}F_\rho(t)$. Then
> $$\int_0^\infty \left|\int_0^{1/2} f(xt)\left(\frac{1}{\pi t} - \frac{1}{\sin\pi t}\right)\sin(2l+1)\pi t\,dt\right|^2 dx \ll \frac{1}{(2l+1)^2}.$$

Unlike Lemma 3.2 (`main.tex:219`) and Lemma 3.4 (`main.tex:426`), which both explicitly include
$\mathrm{Re}\,\rho < 1/2$, the statement of Lemma 3.3 omits the condition $\mathrm{Re}\,\rho < 1/2$.
In its proof (`main.tex:349–420`), shifting the Mellin inversion contour to
$\mathrm{Re}\,s = \mathrm{Re}\,\rho + \epsilon$ for $0 < x < 1$ produces an upper bound
$O(x^{-(\mathrm{Re}\,\rho + \epsilon)})$, whose square is integrable near $x = 0$ only when
$\mathrm{Re}\,\rho < 1/2$. On the critical line $\mathrm{Re}\,\rho = 1/2$, the integral admits a
nonvanishing asymptotic leading term $A x^{-\rho}$ ($A \neq 0$) as $x \to 0^+$, so its squared
norm behaves like $|A|^2 x^{-1}$ on $(0, 1]$ and fails to be in $L^2(0, \infty)$.

### Compiling counterexample

In [Lem33Counterexample.lean](Papers/arxiv_2404_11902/Lem33Counterexample.lean), the theorem
`Papers.arxiv_2404_11902.lem3_3_counterexample` takes the first critical-line nontrivial zeta
zero $\rho_0 = \mathrm{riemannZetaCriticalLineZero}\,0$ (satisfying `IsNontrivialZetaZero ρ₀` and
`ρ₀.re = 1 / 2`) and proves the existence of $l \ge 1$ for which the integrand
$x \mapsto \|\int_0^{1/2} Z^{-1}F_{\rho_0}(xt)((\pi t)^{-1} - (\sin\pi t)^{-1})\sin((2l+1)\pi t)\,dt\|^2$
is not `IntegrableOn` $(0, \infty)$ and the integral fails to belong to
`MemLp ... 2 (volume.restrict (Set.Ioi 0))` (proved under standard Lean axioms).

### Repaired formalization and downstream impact

In [CotangentL2Error.lean](Papers/arxiv_2404_11902/CotangentL2Error.lean), `Papers.arxiv_2404_11902.lem3_3` and
`Papers.arxiv_2404_11902.lem3_3_memLp` formalize the sharp repaired bound under the hypothesis
`ρ.re < 1 / 2`. Because Theorem 1.3 (`main.tex:109`) already assumes $\mathrm{Re}\,\rho < 1/2$, the
downstream main theorem `Papers.arxiv_2404_11902.thm1_3` holds as stated and is proved in full.
