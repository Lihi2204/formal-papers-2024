# Formalization of arXiv:2406.04126 — *A characterization of $(\mu, \nu)$-dichotomies via admissibility*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Lucas Backes and Davor Dragičević, *A characterization of $(\mu, \nu)$-dichotomies via admissibility* ([arXiv:2406.04126](https://arxiv.org/abs/2406.04126))
- **Source**: `mainFinal.tex`
- **Root umbrella**: `Papers/arxiv-2406.04126.lean` (`Papers.arxiv_2406_04126`)
- **`PaperLib` prerequisites authored**:
  - `PaperLib.Analysis.SequenceSpace.WeightedLp` (`PaperLib/Analysis/SequenceSpace`)
  - `PaperLib.Analysis.Fredholm.SchafferPreimage` (`PaperLib/Analysis/Fredholm`)
- **Verification**: `0` errors, `0` warnings, `0` `sorry`s.

## Formalization Notes

All differences from the source statements found in `mainFinal.tex`
(*A characterization of $(\mu, \nu)$-dichotomies via admissibility*, Lucas Backes and Davor
Dragičević) are documented below: (1) exact source location,
(2) mathematical explanation of the counterexample, (3) compiling Lean 4 counterexample satisfying
all remaining original hypotheses, and (4) sharp amended theorem(s).

---

### 1. Spurious supremum in the one-sided projection bound (Section 3.1, Lemma 3.6, Eq. (13), line 532)

1. **Source location**: `mainFinal.tex`, Section 3.1, Lemma 3.6, Eq. (13) (lines 529–534).
2. **Counterexample explanation**: Eq. (13) states
   $$\sup_{n \in \mathbb{N}} \|P_n\| \le D \nu_n, \quad n \in \mathbb{N},$$
   which places an extraneous $\sup_{n \in \mathbb{N}}$ on the left-hand side while keeping the free index $n$ on the right-hand side (in contrast to the two-sided analogue Eq. (28) at line 1099, which writes $\|P_n\| \le D \nu_n$). Evaluated at $n = 0$, the literal statement claims $\sup_{m \in \mathbb{N}} \|P_m\| \le D \nu_0$, i.e., that $\|P_m\|$ is uniformly bounded in $m \in \mathbb{N}$. However, its own proof (lines 542–547) only establishes the pointwise bound $\|P_n\| \le D \nu_n$ for each $n \in \mathbb{N}$.

   Explicitly, take $X = \mathbb{R} \times \mathbb{R}$ (with the $\max$-norm), $\mu_n = \nu_n = 2^n$, $Z = \{0\} \times \mathbb{R}$, $\beta = \frac{1}{2}$, and the sheared diagonal system $A_n = Q_{n+1} \operatorname{diag}(\frac{1}{8}, 8) Q_n^{-1}$ where $Q_n = \begin{pmatrix} 1 & 0 \\ 2^n & 1 \end{pmatrix}$. Then $(A_n)$ admits a $(\mu, \nu)$-dichotomy with projections $P_n = Q_n \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix} Q_n^{-1} = \begin{pmatrix} 1 & 0 \\ 2^n & 0 \end{pmatrix}$, constants $D = 2$, $\lambda = 2$, and growth exponent $\varepsilon = 1 < \lambda$ ($\sup_n \mu_n^{-1} \nu_n = 1$). By the forward theorem (Theorem 3.1), all hypotheses of Theorem 3.2 hold for $Z = \ker P_0 = \{0\} \times \mathbb{R}$ and $\beta = \frac{1}{2}$. Yet the admissibility projections coincide with $P_m$ and satisfy $\|P_m\| \ge \|P_m(1, 0)\| = \max(1, 2^m) = 2^m \to +\infty$, giving a counterexample to $\exists D > 0,\, \forall m, n \in \mathbb{N},\, \|P_m\| \le D \nu_n$.
3. **Compiling Lean counterexample** (`Papers/arxiv-2406.04126/OneSidedAdmissibility.lean`):
   - `Papers.arxiv_2406_04126.not_sup_norm_admProj_le_nu_counterexample`
4. **Sharp amended theorem** (`Papers/arxiv-2406.04126/OneSidedAdmissibility.lean`):
   - `Papers.arxiv_2406_04126.oneSided_norm_admProj_le` (proves $\exists D > 0,\, \forall n \in \mathbb{N},\, \|P_n\| \le D \nu_n$, which suffices for Lemma 3.9 and Theorem 3.2).

---

### 2. Missing hypothesis $S_{-\beta}(0) = S_0(0)$ in the compact-operator admissibility theorem (Section 3.2, Theorem 3.10, lines 701–709 and 760)

1. **Source location**: `mainFinal.tex`, Section 3.2, Theorem 3.10 (lines 701–709) and its proof (line 760).
2. **Counterexample explanation**: Theorem 3.10 assumes that some $A_n$ is compact and that there exists $\beta > 0$ such that:
   1. $S_0(0) = S_\beta(0)$,
   2. $(\ell^1_{\beta, 0}, \ell^\infty_\beta)$ is admissible (existence only), and
   3. $(\ell^1_{-\beta, 0}, \ell^\infty_{-\beta})$ is admissible (existence only),

   and claims that $(A_n)_{n \in \mathbb{N}}$ admits a $(\mu, \nu)$-dichotomy. At line 760, after decomposing $X = S(0) \oplus Z$, the proof obtains uniqueness in $\ell^\infty_{\beta, Z}$ from $S_\beta(0) = S_0(0)$ (giving $Z \cap S_\beta(0) = \{0\}$), and then claims *"Similarly, one can establish the second assumption in Theorem 3.2 (for this it is sufficient to observe that for $v \in S(0)$, $n \mapsto \mathcal{A}(n, 0) v \in \ell^\infty_{-\beta}$)."* While $S_0(0) \subseteq S_{-\beta}(0)$ indeed yields *existence* of a solution in $\ell^\infty_{-\beta, Z}$, *uniqueness* in $\ell^\infty_{-\beta, Z}$ requires $Z \cap S_{-\beta}(0) = \{0\}$, which holds if and only if $S_{-\beta}(0) = S_0(0)$ (since $S_0(0) \subseteq S_{-\beta}(0)$ and $X = S_0(0) \oplus Z$).

   Explicitly, take $X = \mathbb{R}$, $\mu_n = 2^n$, $\nu_n = 1$, $\beta = 1$, and $A_n = \frac{n + 2}{n + 1} \operatorname{Id}_{\mathbb{R}}$. Then:
   - $A_0$ is a continuous linear operator on the finite-dimensional space $\mathbb{R}$, hence compact;
   - $\mathcal{A}(n, 0) v = (n + 1) v$, so $S_0(0) = S_1(0) = \{0\}$;
   - for every $\mathbf{y} \in \ell^1_{1, 0}$, $x_n = -(n + 1) \sum_{j=0}^\infty \frac{y_{n + 1 + j}}{n + j + 2}$ belongs to $\ell^\infty_1$ with $x_{n+1} - A_n x_n = y_{n+1}$;
   - for every $\mathbf{y} \in \ell^1_{-1, 0}$, $x_n = (n + 1) \sum_{j=0}^{n-1} \frac{y_{j+1}}{j + 2}$ belongs to $\ell^\infty_{-1}$ with $x_{n+1} - A_n x_n = y_{n+1}$.

   Thus every original hypothesis of Theorem 3.10 is satisfied, yet $S_{-1}(0) = \mathbb{R} \neq \{0\} = S_0(0)$ and $(A_n)$ admits no $(2^n, 1)$-dichotomy: on $\mathbb{R}$ the only idempotent projections are $P_0 = 0$ (contradicting $\|\mathcal{A}(0, m)\| = (m + 1)^{-1} \le D \cdot 2^{-\lambda m}$ as $m \to \infty$) and $P_0 = \operatorname{Id}$ (contradicting $\|\mathcal{A}(m, 0)\| = m + 1 \le D \cdot 2^{-\lambda m}$ as $m \to \infty$).

   Adjoining the sharp condition $S_{-\beta}(0) = S_0(0)$ repairs Theorem 3.10 completely; moreover, under a $(\mu, \nu)$-dichotomy with $\sup_n \mu_n^{-\varepsilon} \nu_n < \infty$ ($\varepsilon < \lambda$), both $S_0(0) = S_\beta(0)$ and $S_{-\beta}(0) = S_0(0)$ automatically hold for every $0 \le \beta < \lambda - \varepsilon$ (`Papers.arxiv_2406_04126.oneSidedWeightedStableZero_eq_of_dichotomy`).
3. **Compiling Lean counterexample** (`Papers/arxiv-2406.04126/OneSidedCompact.lean`):
   - `Papers.arxiv_2406_04126.not_oneSided_compact_posOnly_counterexample`
4. **Sharp amended theorem** (`Papers/arxiv-2406.04126/OneSidedCompact.lean`):
   - `Papers.arxiv_2406_04126.oneSided_compact_admissibility_to_dichotomy`
   - Forward consistency remark: `Papers.arxiv_2406_04126.oneSidedWeightedStableZero_eq_of_dichotomy`

---

### Minor Harmless LaTeX Typos (No Mathematical Repair Needed)

For completeness, the following purely typographical slips in `mainFinal.tex` were handled according to their unambiguous mathematical intent:
- Line 355 (Remark 2.2): $\mu_n = \log(2 + n)$ has $\mu_0 = \log 2 < 1$ (so $\mu_n \ge 1$ holds for $n \ge 1$, while $\nu_n = \mu_n^\varepsilon \ge 1$ requires $\mu_n \ge 1$); our `IsOneSidedGrowthRate` matches lines 323–326 verbatim without imposing $\mu_0 \ge 1$.
- Line 536 & 608: $\ell^1_{\beta, Z_0}$ / $\ell^1_{-\beta, Z_0}$ for $\ell^1_{\beta, 0}$ / $\ell^1_{-\beta, 0}$.
- Line 569: $\mathbf{x} = (x_m)_{m \in \mathbb{Z}}$ for $m \in \mathbb{N}$.
- Line 756: $\mathbf{y} = (y_n)_{n \in \mathbb{Z}} \in \ell^\infty_{\beta, 0}$ for $(y_n)_{n \in \mathbb{N}} \in \ell^1_{\beta, 0}$.
- Line 838: $\mathbf{B}_j : \ell^\infty_{j, Z} \to \ell^\infty_{j, 0}$ for codomain $\ell^1_{j, 0}$.
- Lines 924, 928, 1125: index $n \in \mathbb{N}$ / $m \in \mathbb{N}$ for $\mathbb{Z}$ in the two-sided section.

## Source & Attribution

- **Title**: *A characterization of $(μ,ν)$-dichotomies via admissibility*
- **Author(s)**: Lucas Backes, Davor Dragicevic
- **Copyright**: Copyright © 2025 Lucas Backes, Davor Dragicevic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.04126 (`arXiv:2406.04126v2`); DOI: https://doi.org/10.1002/mana.70005
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

1. **Preliminaries (`Prelims.lean`)**:
   - Defines discrete forward evolution operators $\mathcal{A}(m, n)$ and kernel-restriction backward inverses $\mathcal{A}(m, n)|_{\ker P_n} : \ker P_n \to \ker P_m$ over both $I = \mathbb{N}$ and $I = \mathbb{Z}$, over an arbitrary nontrivially normed field $\mathbb{K}$ and normed space $X$.
   - Defines one-sided and two-sided growth rates (`IsOneSidedGrowthRate`, `IsTwoSidedGrowthRate`), the threshold crossing index $n_0 = \inf\{n \in \mathbb{Z} : \mu_n \ge 1\}$ (`twoSidedThreshold`), explicit-parameter and existential $(\mu, \nu)$-dichotomies, and the benchmark growth rates $e^n$, $1 + n$, and $\log(2 + n)$.
   - Constructs the weighted Banach spaces $\ell^\infty_\beta$, $\ell^1_\beta$, $\ell^\infty_{\beta, Z}$, $\ell^1_{\beta, 0}$, $\ell^\infty_{\beta, |\cdot|}$, and $\ell^1_{\beta, |\cdot|}$ as instances of Layer 3 `SequenceSpace.WeightedLp`, proving completeness, exact norm identities, and continuous inclusion operators.
2. **One-Sided Characterization (`OneSidedSplitting.lean`, `OneSidedAdmissibility.lean`)**:
   - Proves Theorem 3.1 (`oneSided_from_dichotomy_to_admissibility`): a one-sided $(\mu, \nu)$-dichotomy with $\sup_n \mu_n^{-\varepsilon} \nu_n < \infty$ implies proper $(\ell^1_{\beta, 0}, \ell^\infty_{\beta, \ker P_0})$-admissibility for every $\beta \in (-(\lambda - \varepsilon), \lambda)$.
   - Proves the converse Theorem 3.2 (`oneSided_admissibility_to_dichotomy`) via all seven auxiliary lemmas (Lemma 3.3, Lemma 3.4, Lemma 3.5, repaired Lemma 3.6, Lemma 3.7, Lemma 3.8, and Lemma 3.9), using the closed graph theorem for $T_{\pm \beta}$ and the Green operator to sharpen the $\nu_n^2$ bound to $\nu_n$.
   - Provides a counterexample to the literal printed supremum bound Eq. (13) on $\mathbb{R} \times \mathbb{R}$ (`not_sup_norm_admProj_le_nu_counterexample`, Note 1).
3. **Compact-Operator Characterization (`OneSidedCompact.lean`)**:
   - Proves the preimage and range-sum relations $A_n^{-1}(S(n+1)) = S(n)$ and $X = \mathcal{A}(m, n) X + S(m)$, and applies Layer 3 Schäffer's compact-preimage theorem (`ContinuousLinearMap.exists_isCompl_isClosed_comap_of_sup_isCompactOperator`) to obtain a closed complement $Z$ of $S(0)$ whenever some $A_n$ is compact.
   - Provides a counterexample to the literal Theorem 3.10 on $\mathbb{R}$ with $A_n = \frac{n+2}{n+1} \mathrm{Id}$ (`not_oneSided_compact_posOnly_counterexample`, Note 2), proves the amended theorem adjoining $S_{-\beta}(0) = S_0(0)$ (`oneSided_compact_admissibility_to_dichotomy`), and verifies that both $S_0(0) = S_\beta(0)$ and $S_{-\beta}(0) = S_0(0)$ hold automatically under a dichotomy (`oneSidedWeightedStableZero_eq_of_dichotomy`).
4. **One-Sided Persistence & Super-Exponential Counterexample (`OneSidedPersistence.lean`)**:
   - Constructs the closed graph domain $\mathcal{D}(\mathbf{A}_\gamma) \subseteq \ell^\infty_{\gamma, Z} \times \ell^1_{\gamma, 0}$ with its $\ell^1$ graph norm and operator $\mathbf{A}_\gamma$, proving the invertibility reformulation Theorem 3.14.
   - Proves persistence Theorem 3.12 (`oneSided_persistence_unif_bound`) via openness of invertible bounded linear operators, together with the non-superexponential reduction and $\lambda$-vs-$\beta$ comparison in Remark 3.13 (`oneSided_persistence_of_le_mul`, `oneSided_robalt_le_unif_bound`, `not_unif_bound_le_mul_robalt_of_tendsto_ratio`).
   - Formalizes the super-exponential counterexample $\mu_n = e^{e^n}$ (`silvaExample_superExp`), proving it admits a $(\mu, 1)$-dichotomy while failing bounded $\phi^\mu$-admissibility.
5. **Two-Sided Characterization & Persistence (`TwoSidedSplitting.lean`, `TwoSidedAdmissibility.lean`, `TwoSidedPersistence.lean`)**:
   - Proves the forward characterization Theorem 4.1 (`twoSided_from_dichotomy_to_admissibility`) for both $(\ell^1_\beta, \ell^\infty_\beta)$ and $(\ell^1_{\beta, |\cdot|}, \ell^\infty_{\beta, |\cdot|})$.
   - Proves the converse characterization Theorem 4.2 (`twoSided_admissibility_to_dichotomy`) via all eight auxiliary lemmas (Lemma 4.3, Lemma 4.4, Lemma 4.5, Lemma 4.6, Lemma 4.7, Lemma 4.8, Lemma 4.9, and Lemma 4.10).
   - Proves two-sided persistence Theorem 4.11 (`twoSided_persistence_unif_bound`) via simultaneous invertibility stability of the three graph operators $\mathbf{A}_\beta$, $\mathbf{A}_{-\beta}$, and $\mathbf{A}_{\beta, |\cdot|}$, together with the two-sided Remark 4.12 comparisons (`twoSided_persistence_of_le_mul`, `twoSided_robalt_le_unif_bound`).

## Source-to-Lean Correspondence

| Paper Item (`mainFinal.tex`) | Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2, Def. 2.1 of $\mathcal{A}(m, n)$, growth rates, $(\mu, \nu)$-dichotomy, Rem. 2.2, weighted spaces (lines 307–387) | `Prelims.lean` | `oneSidedEvol`, `twoSidedEvol`, `IsOneSidedGrowthRate`, `IsTwoSidedGrowthRate`, `HasOneSidedMuNuDichotomyWith`, `AdmitsOneSidedMuNuDichotomy`, `HasTwoSidedMuNuDichotomyWith`, `AdmitsTwoSidedMuNuDichotomy`, `OneSidedLInfty`, `OneSidedLOne`, `TwoSidedAbsLInfty`, `TwoSidedAbsLOne` |
| Sec. 3.1, Thm. 3.1, Lemmas 3.3, 3.4, 3.5 (lines 400–527) | `OneSidedSplitting.lean` | `oneSided_from_dichotomy_to_admissibility`, `oneSided_adm_unique_overlap`, `oneSided_isCompl_stable_unstable`, `oneSided_unstable_bijective`, `oneSidedAdmProj` |
| Sec. 3.1, Thm. 3.2, Lemmas 3.6, 3.7, 3.8, 3.9 (lines 455–462, 529–686) | `OneSidedAdmissibility.lean` | `oneSided_norm_admProj_le`, `oneSided_norm_evol_stable_le`, `oneSided_norm_evolBack_unstable_le`, `oneSided_norm_green_le`, `oneSided_admissibility_to_dichotomy`, `not_sup_norm_admProj_le_nu_counterexample` |
| Sec. 3.2, Thm. 3.10 & Rem. 3.11 (lines 695–767) | `OneSidedCompact.lean` | `oneSidedWeightedStableZero`, `oneSided_exists_isCompl_isClosed_stable_zero`, `oneSided_compact_admissibility_to_dichotomy`, `oneSidedWeightedStableZero_eq_of_dichotomy`, `not_oneSided_compact_posOnly_counterexample` |
| Sec. 3.3, Thms. 3.12, 3.14, Rem. 3.13, Ex. 3.15 (lines 773–901) | `OneSidedPersistence.lean` | `oneSidedAdmOp`, `oneSided_dichotomy_to_exists_isInvertible_admOp`, `oneSided_isInvertible_admOp_to_dichotomy`, `oneSided_persistence_unif_bound`, `oneSided_persistence_of_le_mul`, `oneSided_robalt_le_unif_bound`, `not_unif_bound_le_mul_robalt_of_tendsto_ratio`, `silvaExample_superExp` |
| Sec. 4.1, Thm. 4.1, Lemmas 4.3, 4.4, 4.5, 4.6 (lines 917–1091) | `TwoSidedSplitting.lean` | `twoSided_from_dichotomy_to_admissibility`, `twoSided_adm_unique_overlap`, `twoSidedAdmSolOp`, `twoSided_isCompl_stable_unstable`, `twoSided_bijective_restrict_unstable`, `twoSidedAdmProj` |
| Sec. 4.1, Thm. 4.2, Lemmas 4.7, 4.8, 4.9, 4.10 (lines 998–1006, 1096–1229) | `TwoSidedAdmissibility.lean` | `twoSided_norm_admProj_le`, `twoSided_norm_evol_stable_le`, `twoSided_norm_evolBack_unstable_le`, `twoSided_norm_green_le`, `twoSided_admissibility_to_dichotomy` |
| Sec. 4.2, Thm. 4.11 & Rem. 4.12 (lines 1232–1255) | `TwoSidedPersistence.lean` | `twoSidedAdmOp`, `twoSidedAbsAdmOp`, `twoSided_dichotomy_to_isInvertible_admOp`, `twoSided_isInvertible_admOp_to_dichotomy`, `twoSided_persistence_unif_bound`, `twoSided_persistence_of_le_mul`, `twoSided_robalt_le_unif_bound` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `PaperLib/Analysis/Fredholm/SchafferPreimage.lean` | 604 |
| `PaperLib/Analysis/SequenceSpace/WeightedLp.lean` | 996 |
| `Papers/arxiv-2406.04126/Prelims.lean` | 1,178 |
| `Papers/arxiv-2406.04126/OneSidedSplitting.lean` | 913 |
| `Papers/arxiv-2406.04126/OneSidedAdmissibility.lean` | 775 |
| `Papers/arxiv-2406.04126/OneSidedCompact.lean` | 967 |
| `Papers/arxiv-2406.04126/OneSidedPersistence.lean` | 899 |
| `Papers/arxiv-2406.04126/TwoSidedSplitting.lean` | 977 |
| `Papers/arxiv-2406.04126/TwoSidedAdmissibility.lean` | 526 |
| `Papers/arxiv-2406.04126/TwoSidedPersistence.lean` | 772 |
| `Papers/arxiv-2406.04126.lean` | 135 |
| **Total (`Papers/arxiv-2406.04126*`)** | **7,142** |
| **Total including new Layer 3 `PaperLib` modules** | **8,742** |
