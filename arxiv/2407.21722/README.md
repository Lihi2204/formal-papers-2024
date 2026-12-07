# Commutativity and Spectral Properties for a General Class of Szász-Mirakjan-Durrmeyer Operators

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> Ulrich Abel, Ana Maria Acu, Margareta Heilmann, and Ioan Rașa, *"Commutativity and spectral properties for a general class of Szász-Mirakjan-Durrmeyer operators"*, `arXiv:2407.21722v1` (`main.tex`).

## Source & Attribution

- **Title**: *Commutativity and spectral properties for a general class of Szasz-Mirakjan-Durrmeyer operators*
- **Author(s)**: Ulrich Abel, Ana Maria Acu, Margareta Heilmann, Ioan Rasa
- **Copyright**: Copyright © 2024 Ulrich Abel, Ana Maria Acu, Margareta Heilmann, Ioan Rasa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.21722 (`arXiv:2407.21722v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live strictly in `namespace Papers.arxiv_2407_21722`, built on canonical shared definitions and theorems from `Mathlib`, `TauCeti`, and `PaperLib` (`MeasureTheory.szaszBasis`, `MeasureTheory.HasExpGrowthOnIci`, `MeasureTheory.expGrowthSubmodule`, `MeasureTheory.szaszDurrmeyer`, `Real.besselJ`, `Complex.besselJ`, `Real.besselI`, `Complex.besselI`, and `Calculus.taylorWithinEval_isLittleO_of_hasIteratedDerivAt`).

Every formalizable definition, construction, lemma, proposition, theorem, corollary, and remark in `main.tex` is formalized and proved with zero `sorry`s **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems or preprint axioms. In particular, cited background results needed in the proofs — including `[Snj2, Lemma 2]` (exponential growth mapping), `[Snj2, Remark 3]` (exponential growth bound), and `[Snj2, Theorem 25]` (higher-order asymptotic expansion) — are proved directly in Lean under standard Lean axioms. Three minor source-statement discrepancies identified during formalization are documented with machine-verified counterexamples and repaired statements in [Formalization Notes](#formalization-notes).

## Module Map

- [Papers/arxiv_2407_21722.lean](Papers/arxiv_2407_21722/): top-level export module importing all eight sub-modules.
- [Defs.lean](Papers/arxiv_2407_21722/Defs.lean): union exponential growth space `expGrowthUnionSubmodule` ($E = \bigcup_{A \ge 0} E_A$), integer-indexed Szász–Mirakjan basis `szaszBasisZ` with derivative/moment formulas, operator `szaszMirakjanDurrmeyer` ($S_{n,j}$), and differential operators `diffOp2` ($\mathcal{D}_j^2$) and `diffOp2Iter` ($\mathcal{D}_j^{2l}$).
- [GrowthMapping.lean](Papers/arxiv_2407_21722/GrowthMapping.lean): series convergence, equivalence $S_{n,0} = S_n$, positive linearity, preservation of $e_0$ and $e_j$ ($j \ge 1$), continuity on $\mathbb{R}$, exponential bound, and growth-space mapping $E_A \to E_{An/(n-A)} \subseteq E_{2A}$.
- [Commutativity.lean](Papers/arxiv_2407_21722/Commutativity.lean): two-step exponential growth bounds (`abs_szaszMirakjanDurrmeyer_comp_le_iterated`, `abs_szaszMirakjanDurrmeyer_comp_le`) with counterexample `comp_bound_counterexample`, composition law $S_{m,j}(S_{n,j} f) = S_{mn/(m+n),j} f$ (Theorem 2), commutativity and iterate formula (Corollary 3), and iterative linear combination identity (Remark 4).
- [Derivatives.lean](Papers/arxiv_2407_21722/Derivatives.lean): growth propagation from higher derivatives, $C^\infty$-smoothness and termwise differentiation of $S_{n,j} f$, Proposition 5 (`iteratedDeriv_szaszMirakjanDurrmeyer`), Theorem 8 (`szaszMirakjanDurrmeyer_diffOp2_comm`), Proposition 9 (`diffOp2Iter_eq_iterate`), and Corollary 10 (`iterate_diffOp2_eq_sum`).
- [Moments.lean](Papers/arxiv_2407_21722/Moments.lean): monomial and centered-power action of $(\mathcal{D}_j^2)^k$, full Poisson-sum polynomial moments `fullSzaszMoment`, finite defect from $S_{n,j} e_r$, and central moment decay `centralMoment_isBigO`.
- [EigenSzasz.lean](Papers/arxiv_2407_21722/EigenSzasz.lean): eigenfunction family `eigenSzasz` ($g_{j,p}$), Theorem 11 (`szaszMirakjanDurrmeyer_eigenSzasz`), non-degeneracy (`eigenSzasz_ne_zero`), counterexample (`remark_besselI_counterexample`), and sharp real/complex modified Bessel representations (`eigenSzasz_eq_besselI_pos`, `eigenSzasz_eq_complex_besselI`).
- [EigenDiffBessel.lean](Papers/arxiv_2407_21722/EigenDiffBessel.lean): $\ker(\mathcal{D}_j^2)$ characterization on $(0,\infty)$ for $j \ne 0$ and $j = 0$ with counterexample `log_not_in_span_e0_disproof`, complex/real Bessel ODE transforms (Theorem 13), link to $J_j$ (Remark 14), smoothness `contDiff_eigenSzasz`, and $\mathcal{D}_j^2 g_{j,p} = p g_{j,p}$.
- [Asymptotics.lean](Papers/arxiv_2407_21722/Asymptotics.lean): Cauchy–Schwarz inequality for $S_{n,j}$, Peano–Taylor asymptotic expansion (`asymptoticExpansion_szaszMirakjanDurrmeyer`, proving `[Snj2, Theorem 25]`), Voronovskaja formula (`voronovskaja_szaszMirakjanDurrmeyer`), and Theorems 15 and 16 (`diffOp2_eigen_of_infinite_eigen`, `szaszMirakjanDurrmeyer_asymptotic_of_diffOp2_eigen`).

## Source-to-Lean Correspondence

All numbered environments in `main.tex` share the `[theorem]` counter (Definition 1, Theorem 2, Corollary 3, Remark 4, Proposition 5, Remarks 6–7, Theorem 8, Proposition 9, Corollary 10, Theorem 11, Remark 12, Theorem 13, Remark 14, Theorem 15, Theorem 16).

| Paper item (`main.tex`) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| $E_A$, $E := \bigcup_{A \ge 0} E_A$ (`L90-94`) | `MeasureTheory.expGrowthSubmodule`, `expGrowthUnionSubmodule` | Faithful |
| Definition 1: $S_{n,j}$ & $s_{n,k}$ (`L105-117`) | `szaszMirakjanDurrmeyer`, `szaszBasisZ`, `szaszMirakjanDurrmeyer_eq_tsum_int` | Faithful |
| Formulas for $j \le 0$ and $j = 0$ (`L120-126`) | `szaszMirakjanDurrmeyer_of_nonpos`, `szaszMirakjanDurrmeyer_zero_eq_szaszDurrmeyer` | Faithful |
| `[Snj2, Lemma 2]`: $S_{n,j} f \in E_{2A}$ (`L133`) | `szaszMirakjanDurrmeyer_mem_expGrowthSubmodule_two_mul`, `szaszMirakjanDurrmeyer_mem_expGrowthSubmodule` | Faithful (proved directly) |
| Preservation of $e_0$, $e_j$ ($j \ge 1$), value at $0$ (`L138-144`) | `szaszMirakjanDurrmeyer_one`, `szaszMirakjanDurrmeyer_monomial_self`, `szaszMirakjanDurrmeyer_at_zero` | Faithful |
| Formulas (1), (2), (3) (`L148-165`) | `hasDerivAt_szaszBasisZ`, `integral_szaszBasis_mul_pow_Ici`, `MeasureTheory.integral_szaszBasis_mul_Ici` | Faithful |
| `[Snj2, Remark 3]` single-step bound (`L177`) | `abs_szaszMirakjanDurrmeyer_le` | Faithful (proved directly) |
| Section 2 two-step bound (`L177-186`) | `abs_szaszMirakjanDurrmeyer_comp_le_iterated`, `abs_szaszMirakjanDurrmeyer_comp_le`, `comp_bound_counterexample` | Discrepancy repaired (see [Formalization Notes](#formalization-notes)) |
| Theorem 2 & Eq. (4) (`L188-194`) | `szaszMirakjanDurrmeyer_comp`, `szaszMirakjanDurrmeyer_comp_eq` | Faithful |
| Corollary 3 & Eq. (6) (`L383-392`) | `szaszMirakjanDurrmeyer_comm`, `szaszMirakjanDurrmeyer_iterate` | Faithful |
| Remark 4: iterative linear combinations (`L393-401`) | `szaszMirakjanDurrmeyer_iterated_combo_iterate`, `szaszMirakjanDurrmeyer_iterated_combo` | Faithful |
| Proposition 5 (`L418-427`) | `iteratedDeriv_szaszMirakjanDurrmeyer`, `iteratedDerivWithin_szaszMirakjanDurrmeyer` | Faithful |
| Remark 6: growth propagation (`L428-430`) | `expGrowthSubmodule_of_iteratedDerivWithin_pos`, `expGrowthSubmodule_of_iteratedDerivWithin_zero` | Faithful |
| Remark 7: $(S_{n,j} f)^{(l)} = S_{n,j-l} f^{(l)}$ for $j \le 1$ (`L431-436`) | `iteratedDeriv_szaszMirakjanDurrmeyer_of_le_one` | Faithful |
| $\mathcal{D}_j^2$ Eq. (7), factorization Eq. (8), $\mathcal{D}_j^2 e_j = 0$ (`L473-483`) | `diffOp2`, `diffOp2_eq_zpow_deriv_of_pos`, `diffOp2_zpow_self`, `diffOp2_monomial_self` | Faithful |
| Theorem 8 (`L485-494`) | `szaszMirakjanDurrmeyer_diffOp2_comm`, `szaszMirakjanDurrmeyer_diffOp2_comm_real` | Faithful |
| $\mathcal{D}_j^{2l}$ Eq. (9), Proposition 9 & Eq. (10) (`L549-563`) | `diffOp2Iter`, `diffOp2Iter_eq_iterate` | Faithful |
| Corollary 10 & $0 \le j \le l$ observation (`L589-607`) | `diffOp2Iter_eq_sum`, `iterate_diffOp2_eq_sum`, `iterate_diffOp2_eq_sum_of_nonneg_le` | Faithful |
| Theorem 11 (`L617-624`) | `eigenSzasz`, `szaszMirakjanDurrmeyer_eigenSzasz`, `eigenSzasz_ne_zero` | Faithful |
| Remark 12 & Eq. (11): modified Bessel representation (`L700-706`) | `remark_besselI_counterexample`, `eigenSzasz_eq_besselI_pos`, `eigenSzasz_eq_complex_besselI` | Discrepancy repaired (see [Formalization Notes](#formalization-notes)) |
| Kernel of $\mathcal{D}_j^2$ (`L735-738`) | `mem_ker_diffOp2_iff_of_ne_zero`, `mem_ker_diffOp2_zero_iff`, `log_not_in_span_e0_disproof` | Discrepancy repaired (see [Formalization Notes](#formalization-notes)) |
| Theorem 13 & Eq. (13) (`L741-755`) | `diffOp2_complex_bessel_eigen`, `diffOp2_complex_bessel_eigen_pos_slitPlane`, `diffOp2_complex_bessel_eigen_neg_slitPlane`, `diffOp2_real_bessel_eigen_of_neg` | Faithful |
| Remark 14: Bessel $J_j$–$I_j$–$g_{j,p}$ link (`L757-774`) | `besselJ_two_mul_I_mul`, `besselJ_eigen_eq_eigenSzasz`, `besselJ_eigen_eq_eigenSzasz_pos`, `besselJ_eigen_eq_eigenSzasz_neg`, `besselJ_neg_int_eigen_eq`, `diffOp2_eigenSzasz` | Faithful |
| Theorem 15 (`L834-839`) | `diffOp2_eigen_of_infinite_eigen` | Faithful |
| Voronovskaja formula (`L842-848`) | `voronovskaja_szaszMirakjanDurrmeyer`, `voronovskaja_szaszMirakjanDurrmeyer_isLittleO` | Faithful |
| Theorem 16 (`L867-876`) & `[Snj2, Theorem 25]` (`L880-887`) | `szaszMirakjanDurrmeyer_asymptotic_of_diffOp2_eigen`, `asymptoticExpansion_szaszMirakjanDurrmeyer` | Faithful (proved directly) |

## Formalization Notes

- **Convention on $\mathbb{N}$**: Throughout `main.tex`, $\mathbb{N} = \{1, 2, \dots\}$ (explicitly contrasted with $\mathbb{N}_0 = \{0, 1, \dots\}$ and $l = 0, 1, \dots$). Accordingly, Corollary 3 (`szaszMirakjanDurrmeyer_iterate`) and Proposition 5 (`iteratedDeriv_szaszMirakjanDurrmeyer`) carry `1 ≤ l`.
- **Eigenfunctions at $p = 0, j < 0$**: The series defining $g_{j,p}$ (`eigenSzasz`) vanishes identically when $p = 0$ and $j < 0$ (`eigenSzasz_eq_zero_of_neg_zero`). Theorem 11 (`szaszMirakjanDurrmeyer_eigenSzasz`) still holds for all $j \in \mathbb{Z}$ and $p \in \mathbb{R}$, while `eigenSzasz_ne_zero` proves non-degeneracy whenever $j \ge 0$ or $p \ne 0$ (and $e_0$ supplies a nontrivial eigenvalue-$1$ eigenfunction for every $j \in \mathbb{Z}$).
- **Complex domain in Theorem 13**: Because $2i\sqrt{px}$ is purely imaginary when $p > 0$ and $x > 0$, `diffOp2_complex_bessel_eigen` and its specializations formulate Theorem 13 for solutions $y$ on open complex domains $U \subseteq \mathbb{C}$ (such as the slit plane `Complex.slitPlane` described in Section 5 at `L718-719`), alongside the purely real $(0,\infty)$ version `diffOp2_real_bessel_eigen_of_neg` for $p < 0$.
- **Standing domain in Theorem 15**: In Theorem 15 (`L834-839`), being an eigenfunction of $S_{n,j}$ requires $h$ to lie in the operator's domain $E$ from Definition 1 (which is also needed to apply the Voronovskaja relation); this is recorded via `hhE : h ∈ expGrowthUnionSubmodule`.
- **Minor source typography**: The Section 2 displayed two-step bound (`L177-186`) is logged with counterexample and repairs below (`comp_bound_counterexample`, `abs_szaszMirakjanDurrmeyer_comp_le`, `abs_szaszMirakjanDurrmeyer_comp_le_iterated`). At `L888`, the proof of Theorem 16 writes `(\mathcal{D}_j)^k` for `(\mathcal{D}_j^2)^k` (`iterate_diffOp2_eigen`).

The notes below document three mathematical discrepancies identified between compiled statements in `main.tex` (`arXiv:2407.21722v1`) and their verified Lean 4 counterparts in `Papers.arxiv_2407_21722`. In all three cases, the discrepancy is local and repaired in the formalization, with concrete counterexamples to the unadjusted source statements proved under standard Lean axioms.

### 1. Missing $p^{-j}$ Prefactor in the Modified Bessel Representation (`L700-706`)

- **Source location**: `main.tex:700-706` (Remark 12, Eq. (11), `arXiv:2407.21722v1`).
- **Source statement**: For $p \ne 0$, Remark 12 states
  $$g_{j,p}(x) = (px)^{j/2} I_j(2\sqrt{px}).$$
- **Discrepancy**: Comparing the defining series from Theorem 11 (`L621`),
  $$g_{j,p}(x) = \sum_{m=\max\{0,-j\}}^{\infty} \frac{p^m x^{m+j}}{m!(m+j)!},$$
  with the series $I_j(2\sqrt{px}) = (px)^{j/2} \sum_{k=0}^\infty \frac{(px)^k}{k!(k+j)!}$ (for $j \ge 0$, and symmetrically for $j < 0$) shows that $(px)^{j/2} I_j(2\sqrt{px}) = p^j g_{j,p}(x)$, differing from $g_{j,p}(x)$ by a factor of $p^j$ whenever $j \ne 0$ and $p \ne 1$.
- **Machine-verified counterexample**: `Papers.arxiv_2407_21722.remark_besselI_counterexample` (in [EigenSzasz.lean](Papers/arxiv_2407_21722/EigenSzasz.lean)) proves under standard Lean axioms that at $j = 1$, $p = 2$, and $x = 1$,
  $$(2 \cdot 1)^{1/2} I_1(2\sqrt{2 \cdot 1}) \ne g_{1,2}(1).$$
- **Repaired Lean statements**:
  - `Papers.arxiv_2407_21722.eigenSzasz_eq_besselI_pos`: for all $j \in \mathbb{Z}$, $p > 0$, and $x > 0$,
    $$g_{j,p}(x) = \left(\frac{x}{p}\right)^{j/2} I_j(2\sqrt{px}).$$
  - `Papers.arxiv_2407_21722.eigenSzasz_eq_complex_besselI`: for all $j \in \mathbb{Z}$, $p \ne 0$, $x \in \mathbb{R}$ with $j \ge 0$ or $x \ne 0$, and $z \in \mathbb{C}$ with $z^2 = px$,
    $$g_{j,p}(x) = p^{-j} z^j I_j(2z).$$

### 2. Kernel of $\mathcal{D}_j^2$ in the Case $j = 0$ (`L735-738`)

- **Source location**: `main.tex:735-738` (Section 5 prose, `arXiv:2407.21722v1`).
- **Source statement**: The text states that since $\mathcal{D}_j^2 y = 0$ has the two solutions $e_0, e_j$, the kernel of $\mathcal{D}_j^2$ is $\mathrm{span}\{e_0, e_j\}$.
- **Discrepancy**: For $j \ne 0$, the functions $e_0(x) = 1$ and $e_j(x) = x^j$ are indeed linearly independent and span $\ker(\mathcal{D}_j^2)$ on $(0, \infty)$. However, when $j = 0$, $e_0 = e_j = 1$, so $\mathrm{span}\{e_0, e_0\}$ is one-dimensional and misses the linearly independent solution $\ln x$ of $\mathcal{D}_0^2 y = y' + x y'' = (x y')' = 0$ on $(0, \infty)$.
- **Machine-verified counterexample**: `Papers.arxiv_2407_21722.log_not_in_span_e0_disproof` (in [EigenDiffBessel.lean](Papers/arxiv_2407_21722/EigenDiffBessel.lean)) proves under standard Lean axioms that $\mathcal{D}_0^2(\ln)(x) = 0$ for all $x > 0$, while there do not exist $c_1, c_2 \in \mathbb{R}$ such that $\ln x = c_1 \cdot 1 + c_2 x^0$ for all $x > 0$.
- **Repaired Lean statements**:
  - `Papers.arxiv_2407_21722.mem_ker_diffOp2_iff_of_ne_zero`: for $j \ne 0$ and $h \in C^2(0, \infty)$, $\mathcal{D}_j^2 h = 0$ on $(0, \infty)$ iff $h(x) = c_1 + c_2 x^j$ on $(0, \infty)$ for some $c_1, c_2 \in \mathbb{R}$.
  - `Papers.arxiv_2407_21722.mem_ker_diffOp2_zero_iff`: for $h \in C^2(0, \infty)$, $\mathcal{D}_0^2 h = 0$ on $(0, \infty)$ iff $h(x) = c_1 + c_2 \ln x$ on $(0, \infty)$ for some $c_1, c_2 \in \mathbb{R}$.

### 3. Omitted Growth Constant and Exponent Rate in the Two-Step Bound (`L177-186`)

- **Source location**: `main.tex:177-186` (Section 2, `arXiv:2407.21722v1`).
- **Source statement**: For $f \in E_A$, $j \in \mathbb{Z}$, $n > A$, and $m > \frac{An}{n-A}$, the text cites `[Snj2, Remark 3]` to assert
  $$\left|S_{m,j}(S_{n,j} f)(x)\right| \le 1 + \left(\frac{n-A}{n}\right)^{j-1}\left(\frac{m-\frac{An}{n-A}}{m}\right)^{j-1} \exp\left(\frac{Am}{m-\frac{An}{n-A}} x\right).$$
- **Discrepancy**: Two defects appear in the displayed inequality:
  1. It omits the growth constant $K > 0$ from $|f(t)| \le K e^{At}$ (`L92`), failing even for constant functions (e.g. $f(t) = 100 \in E_0$ at $x = 0$, where $100 > 2$).
  2. Even with unit constant $K = 1$, the exponent writes $A$ in place of $B := \frac{An}{n-A}$ (the growth parameter of $S_{n,j} f \in E_B$ from `[Snj2, Lemma 2]`). Setting $M := \frac{mn}{m+n}$, one has $\frac{M-A}{M} = \frac{n-A}{n} \cdot \frac{m-B}{m}$, whereas $\frac{AM}{M-A} = \frac{Bm}{m-B}$ rather than $\frac{Am}{m-B}$.
- **Machine-verified counterexample**: `Papers.arxiv_2407_21722.comp_bound_counterexample` (in [Commutativity.lean](Papers/arxiv_2407_21722/Commutativity.lean)) proves under standard Lean axioms that at $A = 1$, $n = 2$, $m = 3$, $j = 0$, $f = \exp \in E_1$ (satisfying $|f(t)| \le 1 \cdot e^t$), and $x = 1 \ge 0$,
  $$1 + \left(\frac{2-1}{2}\right)^{-1}\left(\frac{3 - \frac{1 \cdot 2}{2 - 1}}{3}\right)^{-1}\exp\left(\frac{1 \cdot 3}{3 - \frac{1 \cdot 2}{2 - 1}} \cdot 1\right) = 1 + 6 e^3 < 6 e^6 = \left|(S_{3,0}(S_{2,0} \exp))(1)\right|.$$
- **Repaired Lean statements**:
  - `Papers.arxiv_2407_21722.abs_szaszMirakjanDurrmeyer_comp_le_iterated` (direct two-step bound proved from `abs_szaszMirakjanDurrmeyer_le` and `szaszMirakjanDurrmeyer_mem_expGrowthSubmodule` without invoking Theorem 2): for $0 \le A < n$, $B := \frac{An}{n-A} < m$, $f \in E_A$ with $|f(t)| \le K e^{At}$ ($K > 0$), and $x \ge 0$,
    $$\left|(S_{m,j}(S_{n,j} f))(x)\right| \le K \left(1 + \left(\frac{n-A}{n}\right)^{j-1}\right)\left(1 + \left(\frac{m-B}{m}\right)^{j-1} \exp\left(\frac{Bm}{m-B} x\right)\right).$$
  - `Papers.arxiv_2407_21722.abs_szaszMirakjanDurrmeyer_comp_le` (sharp repaired bound): under the same hypotheses,
    $$\left|(S_{m,j}(S_{n,j} f))(x)\right| \le K \left(1 + \left(\frac{n-A}{n}\right)^{j-1}\left(\frac{m-B}{m}\right)^{j-1} \exp\left(\frac{Bm}{m-B} x\right)\right).$$

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2407_21722
lake exe axioms --module Papers.arxiv_2407_21722
```
