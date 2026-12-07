# Discrete delayed perturbation of Mittag-Leffler function and its application to linear fractional delayed difference system (`arXiv:2401.03299v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to Aydin and Mahmudov's preprint *Discrete delayed perturbation of Mittag-Leffler function and its application to linear fractional delayed difference system* (`arXiv:2401.03299v1`, dated `2024-01-06`, source `F_D_Difference_System.tex`). Each substantive statement discrepancy below is accompanied by a compiling Lean counterexample inside `Papers.arxiv_2401_03299` satisfying the paper's standing assumptions, together with the proved amended result.

### 1. Section 2: Nabla Riemann–Liouville Power Rule and Integrality Hypothesis

- **Source location**: Section 2, Lemma 7 (`F_D_Difference_System.tex`, lines 280–289).
- **Note**:
  1. The second formula is printed as $\nabla_a^\alpha H_{\beta-1}(k, a) = H_{\alpha-\beta-1}(k, a)$, reversing the order of $\alpha$ and $\beta$. The actual difference order is $\beta - \alpha - 1$ when $\beta - \alpha \notin \mathbb{Z}_{\le 0}$ (proved in `nablaRLDiffVec_taylorMonomial`). Moreover, when $\beta = \alpha$, the naive Taylor monomial $H_{\beta-\alpha-1}(k, a) = H_{-1}(k, a)$ lies at the nonpositive integer index $-1 \in \mathbb{N}^{-1}$ (vanishing at $k = a + 1$ under $\Gamma(0)^{-1} = 0$), whereas the true fractional difference is the Kronecker delta `if k = a + 1 then 1 else 0` given by `DiscreteFractional.cesaroKernel (β - α) (k - a - 1).toNat` (`nablaRLDiffVec_taylorMonomial_eq_cesaroKernel` and `nablaRLDiffVec_taylorMonomial_self`).
  2. The statement also requires both $\beta - 1$ and $\alpha + \beta - 1$ to be nonnegative integers, which cannot hold simultaneously when $0 < \alpha < 1$ (and excludes the paper's own application at $\beta = (i + 1)\alpha$ in Section 3); the sharp condition is $\beta > 0$.
- **Lean counterexamples**:
  - `Papers.arxiv_2401_03299.nablaRLDiffVec_taylorMonomial_erratum_witness` (`Preliminaries.lean`): at $\alpha = 1/2$, $\beta = 2$, $a = 0$, $k = 2$, $\nabla_0^{1/2} H_1(2, 0) = 3/2 \ne -3/2 = H_{-5/2}(2, 0)$.
  - `Papers.arxiv_2401_03299.nablaRLDiffVec_taylorMonomial_self_erratum_witness` (`Preliminaries.lean`): at $\alpha = \beta = 1/2$, $a = 0$, $k = 1$, $\nabla_0^{1/2} H_{-1/2}(1, 0) = 1 \ne 0 = H_{-1}(1, 0)$.

### 2. Section 3: Perturbational Matrix Indexing, Explicit Table, and Series Convergence

- **Source location**: Section 3, Definition 9 (lines 344–377), Remark 10 (lines 378–396), the Taylor-monomial form of the DPML definition (lines 399–417), Lemma 11 (lines 421–426), Remark 12 (lines 448–459), and Remark 13 / Figure 1 (lines 462–469).
- **Note**:
  1. In Definition 9, the base conditions set $Q(0, j) = Q(i, -1) = \Theta$ and $Q(1, 0) = I$, so the recurrence $Q(i + 1, j) = M Q(i, j) + N Q(i, j - 1)$ operates on $i \ge 1$ (at $i = j = 0$ it would produce $\Theta \ne I$). Both the table in Remark 10 and Lemma 11's commutative formula $Q(i, j) = \binom{i}{j} M^{i-j} N^j$ are shifted by one in the first index: they correspond to $Q(i + 1, j)$ (`perturbMatrix M N (i + 1) j`, proved in `perturbMatrix_comm`).
  2. In the final row of Remark 10's table (labeled $Q(p, j)$), the middle columns $j = 1, 2, 3$ are printed as $\Theta$, whereas for $p \ge 2$ those entries are generally nonzero.
  3. The rising-factorial form of Definition 9 prints $A^i$ instead of $M^i$ on $k \in \mathbb{N}_{1-r}^0$ (corrected in the Taylor-monomial restatement), and items 1, 2, and 5 of Remark 12 write $h$ instead of $r$ in the subscript of $\mathbb{D}_{\alpha,\beta,r}^{M,N}(k)$. Moreover, item 5 of Remark 12 states $\mathbb{D}_{1,1,r}^{M,N}(k) = e^{Mk} e_h^{N_1(k - h)}$ with $N_1 = e^{-Mh}N$ for $\alpha = \beta = 1$, $r = h + 1$, and $MN = NM$, whereas for $N = 0$, $\rho(M) < 1$, and $k \ge 1 - r$ the true discrete kernel is $(I - M)^{-(k + r)} = (I - M)^{-(k + h + 1)}$ (and in the general commuting case the delay factor is $(I - M)^h N$ inside the binomial series `discreteDPML_one_one_comm` and `discreteDelayedSystem_one_one_comm`).
  4. Definition 9 omits a spectral/norm convergence condition on $M$ (such as $\rho(M) < 1$, i.e., `gelfandRadius M < 1`, proved sufficient in `summable_discreteDPML_summand`), and Figure 1 (Remark 13) uses $M = 5$, for which the defining series diverges.
- **Lean counterexamples**:
  - `Papers.arxiv_2401_03299.perturbMatrix_comm_erratum_witness` (`DiscreteDPML.lean`): $Q(0, 0) = 0 \ne I$ and, for $M = 2I$, $Q(1, 0) = I \ne 2I$.
  - `Papers.arxiv_2401_03299.perturbMatrix_table_erratum_witness` (`DiscreteDPML.lean`): for $M = N = I$, $Q(3, 1) = 2I \ne 0$.
  - `Papers.arxiv_2401_03299.remark12_item5_erratum_witness` (`DiscreteDPML.lean`): for $M = \frac{1}{2}I$, $N = 0$, $\alpha = \beta = 1$, $r = 2$ ($h = 1$), $k = 0$, we have `Commute M N` and `gelfandRadius M < 1`, yet $\mathbb{D}_{1,1,2}^{M,0}(0) = 4I \ne I = e^{M \cdot 0} e_1^0$.
  - `Papers.arxiv_2401_03299.not_summable_nablaMatrixML_five` (`DiscreteDPML.lean`): at $\alpha = 0.9$, $\beta = 0.6$, $M = 5$, $r = 2$, $k = 1 - r = -1$, the summand equals $5^i$ and is not summable.

### 3. Section 4: Missing Convergence Hypothesis, Missing $(I - M)$ Factor, and Un-Truncated Kernel at $-r$

- **Source location**: Section 4, Theorem 14 (lines 496–542), Theorem 15 (lines 560–597), Lemma 17 (item 1, lines 621–637), Theorem 18 (lines 639–709), and Theorem 20 (lines 729–753).
- **Note**:
  1. Theorems 14, 15, 18, and 20 omit a convergence hypothesis on $M$ (such as `gelfandRadius M < 1`); Theorem 14's proof also prints $\mathbb{E}_{A,\alpha,\alpha-1}$ for $\mathbb{E}_{M,\alpha,\alpha-1}$ and applies Lemma 7 at the non-integer order $\beta = (i + 1)\alpha$.
  2. Theorems 15 and 20 omit the factor $(I - M)$ multiplying $\phi(1 - r)$ in the leading term $\mathbb{D}_{\alpha,\alpha,r}^{M,N}(k)\phi(1 - r)$: because $\mathbb{D}_{\alpha,\alpha,r}^{M,N}(1 - r) = (I - M)^{-1}$ when $\rho(M) < 1$ (`one_sub_mul_discreteDPML_succ_neg_r`), omitting $(I - M)$ violates the initial condition at $k = 1 - r$ whenever $M \ne 0$. Additionally, the proof of Theorem 15 prints $H_{i\alpha+\alpha-1}(k, -r)$ instead of $H_{\alpha-1}(k, -r)$ when applying Lemma 8 inside $\nabla_{1-r}^{-i\alpha}$ and overlooks the basepoint shift between $\nabla_{-r}^\alpha$ and $\nabla_{1-r}^{-(i\alpha+\alpha)}$.
  3. Lemma 17 (item 1) and Theorems 15, 18, and 20 evaluate the un-truncated kernel $\mathbb{D}_{\alpha,\alpha,r}^{M,N}$ inside discrete nabla integrals on $1 - r \le k \le -1$ (nonempty for $r \ge 2$), hitting $\mathbb{D}_{\alpha,\alpha,r}^{M,N}(-r) = I \ne \Theta$ at $s = k + 1$ (or $t = s + 1$). Lemma 17 (item 1) also shadows $r$ as the inner integration variable and asserts $0 \le \rho(r) \le s$ when $-r \le s < 0$. Truncating the kernel at $-r$ (`discreteDPMLTrunc`, proved in `lemmanonhomogeneous_item1_trunc`, `homogeneousSolution`, `nonhomogeneousSolution`, and `generalSolution`) and including $(I - M)\phi(1 - r)$ yields the exact unique solution (`generalSolution_iff_isSolution`).
- **Lean counterexamples**:
  - `Papers.arxiv_2401_03299.lemmanonhomogeneous_item1_erratum_witness` (`DelayedSystem.lean`): for $M = N = 0$, $\alpha = 1/2$, $r = 2$, $k = 1$, $f \equiv 1$, the un-truncated double sum equals $-(3/8) \cdot 1 \ne 0$.
  - `Papers.arxiv_2401_03299.maintheoremhomogeneous2_erratum_witness` (`DelayedSystem.lean`): for $M = \frac{1}{2}I$, $N = 0$, $\alpha = 1/2$, $r = 2$, $\phi \equiv 1$, the printed formula disagrees with $\phi(-1) = 1$.
  - `Papers.arxiv_2401_03299.maintheoremnonhomogeneous_erratum_witness` (`DelayedSystem.lean`): for $M = N = 0$, $\alpha = 1/2$, $r = 2$, $f \equiv 1$, the un-truncated integral evaluates to $-1 \ne 0$ at $k = -1$.
  - `Papers.arxiv_2401_03299.mainlasttheorem_erratum_witness` (`DelayedSystem.lean`): for $M = \frac{1}{2}I$, $N = 0$, $\alpha = 1/2$, $r = 2$, $\phi \equiv 1$, $f \equiv 2$, the printed formula disagrees with $\phi(-1) = 1$.

### 4. Section 5: Commutative Explicit Series, Delta Analogue, and Integer-Order Reduction

- **Source location**: Section 5, Proposition 23 (lines 768–782), Proposition 26 (lines 792–799), and Remark 27 (items 2–3, lines 800–807).
- **Note**:
  1. Proposition 23 omits the $(1 - M)$ factor on $\phi(1 - r)$, propagates the Lemma 11 index shift into $\binom{i+1}{j} M^{i+1-j} N^j$ (and $M^{i+2-j}$ in the $-M\phi$ term) inside $H_{(i+1)\alpha-1}$, uses a single summation bound $p = \mathrm{blockIndex}\,r\,k$ inside shifted kernels across both $1 - r < s \le 0$ and $1 \le s \le k$ (requiring a uniform bound $P = p$ for $j$), evaluates un-truncated kernels at $-r$, and writes nonlinear forcing $\daleth(s, z(s))$ in a linear problem. The repaired commutative series is proved in `generalSolution_comm_series`.
  2. Proposition 26 omits $(1 - M)$ and the fractional initial term $\nabla_{-r}^\alpha \phi$, evaluates $\phi$ at $s = -r$ outside $[1 - r, 0]$, shifts to $\Delta s$ without aligning $\nabla z(k) = \Delta z(k - 1)$, and evaluates un-truncated $\mathbb{D}_{\alpha,\alpha,r}^{M,N}(-r) = I$ inside $\int_1^k$. The repaired delta-integral reformulation and delta-difference verification are proved in `generalSolution_delta_eq` and `deltaRLDiff_generalSolution`.
  3. Remark 27 (items 2–3) compares the $\alpha = \beta = 1$, $r = h + 1$ reduction directly with the forward-difference systems $x(k + 1) = M x(k) + N x(k - m) + f(k)$ of Mahmudov (2020) and Diblík–Khusainov (2006). Because $\alpha = 1$ lies on the boundary of $0 < \alpha < 1$, the Riemann–Liouville operator collapses to the backward difference $\nabla z(k) = z(k) - z(k - 1)$ on $k \ge 2 - r$ (`nablaRLDiff_one_eq_backwardDiff`), and discrete summation by parts (`discreteDelayedSystem_one_one_formula`) reduces Theorem 20 to the implicit backward-difference system $\nabla z(k) = z(k) - z(k - 1) = M z(k) + N z(k - r) + f(k)$ (`discreteDelayedSystemSolutionOneOne`, `discreteDelayedSystem_one_one_eq`, `discreteDelayedSystem_one_one_comm`).
- **Lean counterexamples**:
  - `Papers.arxiv_2401_03299.proposition1_erratum_witness` (`SpecialCases.lean`): for $M = \frac{1}{3}I$, $N = \frac{1}{2}I$, $\alpha = 1/2$, $r = 2$, $\phi = 0$, $f(s) = \mathbf{1}_{s=1}$, at $k = 1$ the printed formula evaluates to $\frac{1}{2} \ne \frac{3}{2} = \mathrm{generalSolution}(1)$.
  - `Papers.arxiv_2401_03299.proposition2_erratum_witness` (`SpecialCases.lean`): for $M = N = 0$, $\alpha = 1/2$, $r = 2$, $\phi = 0$, $f \equiv 1$, the printed formula evaluates to $0 \ne 1 = \mathrm{generalSolution}(1)$ at $k = 1$ and $-1 \ne 0 = \phi(0)$ at $k = 0$.

## Source & Attribution

- **Title**: *Discrete delayed perturbation of Mittag-Leffler function and its application to linear fractional delayed difference system*
- **Author(s)**: Mustafa Aydin, Nazim I. Mahmudov
- **Copyright**: Copyright © 2024 Mustafa Aydin, Nazim I. Mahmudov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.03299v1 (`arXiv:2401.03299v1`); arXiv math.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This Lean 4 formalization covers Mustafa Aydin and Nazim I. Mahmudov's preprint *Discrete delayed perturbation of Mittag-Leffler function and its application to linear fractional delayed difference system* (`arXiv:2401.03299v1`, dated `2024-01-06`, source `F_D_Difference_System.tex`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using canonical Mathlib, `TauCeti`, and `PaperLib` carriers.

All formalizable definitions, lemmas, propositions, theorems, and structural remarks in Sections 2–5 are formalized under `namespace Papers.arxiv_2401_03299`. Where printed statements in `arXiv:2401.03299v1` require spectral convergence hypotheses (`gelfandRadius M < 1`), boundary factors `(I - M)`, index shifts, or kernel truncation at `k ≤ -r`, the formalization proves the exact amended theorems and includes compiling Lean counterexamples refuting the un-amended formulations (documented in `## Formalization Notes`).

## Section-to-Module Mapping

| Preprint Section | Key Source Items | Lean Module |
|:--- |:--- |:--- |
| Section 2 (Preliminaries) | Definitions 1, 2, 4, and 5; Theorem 3 (discrete nabla Leibniz formula); Theorem 6 (sum composition); Lemma 7 (power rules, repaired); Lemma 8 (sum–difference composition); matrix nabla Mittag-Leffler convergence & difference equation | [`Papers.arxiv_2401_03299.Preliminaries`](Papers/arxiv_2401_03299/Preliminaries.lean) |
| Section 3 (Discrete DPML function) | Definition 9 (perturbational matrix recurrence and discrete DPML function); Remark 10; Lemma 11 (commutative binomial formula, repaired); Remark 12 (items 1–5); Remark 13 & Figure 1 divergence witness | [`Papers.arxiv_2401_03299.DiscreteDPML`](Papers/arxiv_2401_03299/DiscreteDPML.lean) |
| Section 4 (Part 1: Nabla integral & fundamental equation) | Discrete Bohner–Peterson nabla integral; truncated DPML kernel `discreteDPMLTrunc`; Theorem 14 (fundamental matrix equation, repaired); Lemma 17 (item 1 repaired, item 2) | [`Papers.arxiv_2401_03299.DelayedKernel`](Papers/arxiv_2401_03299/DelayedKernel.lean) |
| Section 4 (Part 2: Explicit solutions & uniqueness) | Theorem 15 (homogeneous solution, repaired); Remark 16; Theorem 18 (zero-initial nonhomogeneous solution, repaired); Remark 19; Theorem 20 (general solution, repaired); Remark 21; uniqueness & characterization; $M = 0$ reduction; $2 \times 2$ noncommutative witness; formalization note witnesses | [`Papers.arxiv_2401_03299.DelayedSystem`](Papers/arxiv_2401_03299/DelayedSystem.lean) |
| Section 5 (Special Cases) | Commutative case (Example 22); explicit commutative series (Proposition 23, repaired); Remark 24; discrete delta integral & delta–nabla shift bridge; delta analogue (Example 25); explicit delta solution (Proposition 26, repaired); Remark 27 (items 1–3, $\alpha = \beta = 1$, $r = h + 1$ implicit backward-difference reduction $\nabla z(k) = M z(k) + N z(k - r) + f(k)$); formalization note witnesses | [`Papers.arxiv_2401_03299.SpecialCases`](Papers/arxiv_2401_03299/SpecialCases.lean) |
| Umbrella export | Public re-export of all five sections | [`Papers.arxiv_2401_03299`](Papers/arxiv_2401_03299/) |

## Verification

All modules build cleanly with zero `sorry`s, pass `runLinter`, pass `module-system` checks, and use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via `lake exe axioms --module 'Papers.arxiv_2401_03299'`.
