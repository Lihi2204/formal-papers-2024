# Quasi-Stationary Distributions of Non-Absorbing Markov Chains

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Roberto Fernandez, Francesco Manzo, Matteo Quattropani, and Elisabetta
Scoppola, *Quasi-stationary distributions of non-absorbing Markov chains* (`arXiv:2409.19246v1`).

## Formalization Notes

Notes on statement discrepancies identified during formalization of Roberto Fernandez, Francesco
Manzo, Matteo Quattropani, and Elisabetta Scoppola, *Quasi-stationary distributions of
non-absorbing Markov chains* (`arXiv:2409.19246v1`,
`yaglom_arXiv_sep2024.tex`).

### 1. Corollary 2.4 (simple dominant eigenvalue, `yaglom_arXiv_sep2024.tex` lines 428–437)

#### Note

In Corollary 2.4 (`yaglom_arXiv_sep2024.tex` lines 428–437), the preprint assumes that all
eigenvalues of $P$ are distinct, denotes by $\langle v^\alpha \rvert$ the left eigenvector
associated with the largest eigenvalue $\lambda^\alpha$ satisfying
$\langle v^\alpha \mid \alpha \rangle \ne 0$, and states
\[
  \langle \varphi_\star^\alpha \rvert = \langle \pi \rvert +
  \left(\frac{1}{\max_{y \in \mathcal{X}_-^\alpha} \lvert v^\alpha(y)\pi(y)^{-1}\rvert}\right)
  \langle v^\alpha \rvert, \qquad
  \mathcal{X}_-^\alpha \coloneqq \{y \in \mathcal{X} \mid v^\alpha(y) < 0\}.
\]
Two details require refinement for the formula to hold for an arbitrary nonzero left eigenvector
$v^\alpha$:

1. **Right-eigenvector pairing vs. Euclidean pairing with $v^\alpha$**: In the biorthogonal
   spectral decomposition $\langle \alpha \rvert = \langle \pi \rvert + \sum_{i=2}^n a_i \langle
   v_i \rvert$ (Section 3), the $i$-th coordinate is
   $a_i = \langle \alpha, f_i \rangle = \sum_{y \in \mathcal{X}} \alpha(y) v_i(y) / \pi(y)$,
   pairing $\alpha$ against the *right* eigenvector $f_i(y) = v_i(y) / \pi(y)$ rather than taking
   the Euclidean inner product $\langle v_i, \alpha \rangle = \sum_{y \in \mathcal{X}} v_i(y)
   \alpha(y)$. When $\pi$ is non-uniform, $\langle v^\alpha, \alpha \rangle$ and
   $\langle \alpha, f^\alpha \rangle$ have distinct zero sets.
2. **Sign orientation of the left eigenvector $v^\alpha$**: Because a left eigenvector $v^\alpha$
   is defined only up to nonzero scalar multiples, replacing $v^\alpha$ by $-v^\alpha$ negates
   $a^\alpha = \langle \alpha, f^\alpha \rangle$. When $a^\alpha > 0$, the denominator in the
   general spectral formula of Section 3 is $\ell^\alpha = a^\alpha \max_{y \in \mathcal{X}_-^\alpha}
   \lvert v^\alpha(y)\pi(y)^{-1}\rvert$, yielding the simplified formula of Corollary 2.4. When
   $a^\alpha < 0$, one has $\ell^\alpha = \lvert a^\alpha \rvert \max_{y \in \mathcal{X}_+^\alpha}
   \lvert v^\alpha(y)\pi(y)^{-1}\rvert$ where $\mathcal{X}_+^\alpha \coloneqq \{y \in \mathcal{X}
   \mid v^\alpha(y) > 0\}$, and the sign in front of $v^\alpha$ flips to minus.

#### Counterexample on a Genuine Chain

Consider the irreducible, reversible, positive-spectrum three-state birth–death matrix
`fwSymWalkMatrix (1/4) (1/8) (1/2)` on `Fin 3` (`yaglom_arXiv_sep2024.tex`, Section 4.3), which
has distinct eigenvalues $1 > 3/4 > 1/8 > 0$, stationary distribution $\pi = (1/7, 2/7, 4/7)$, and
left eigenvector $\nu_2 = (1, 0, -1)$ for $\lambda_2 = 3/4$:

- Taking $\alpha = (1/2, 0, 1/2)$ gives $\langle \nu_2, \alpha \rangle = 1/2 - 1/2 = 0$, whereas
  $\langle \alpha, f_2 \rangle = \frac{1/2}{1/7} - \frac{1/2}{4/7} = 21/8 \ne 0$, so $\lambda^\alpha
  = 3/4$.
- Taking $\alpha = (0, 0, 1)$ gives $\langle \alpha, f_2 \rangle = -7/4 < 0$ (and normalized
  coordinate $a_2 = -1/5$); for $v = \nu_2 = (1, 0, -1)$, the unoriented formula of Corollary 2.4
  evaluates to $\pi + \frac{4}{7}(1, 0, -1) = (5/7, 2/7, 0)$, whereas the true Yaglom limit is
  $\varphi_\star^\alpha = \pi - \frac{1}{7}(1, 0, -1) = (0, 2/7, 5/7)$.

```lean
-- Verified in Papers/arxiv_2409_19246/FreidlinWentzellWalk.lean
-- (`coro_simplified_oriented_counterexample`):
-- For P = fwSymWalkMatrix (1/4) (1/8) (1/2) and α = ![0, 0, 1],
-- fwCoeff2 (1/4) (1/8) (1/2) α = -1/5 < 0,
-- yaglomLimitVec hP hrev hπ α = ![0, 2/7, 5/7], and
-- yaglomLimitVec hP hrev hπ α ≠ fwSymPi (1/4) (1/8) (1/2) + (4/7 : ℝ) • fwNu2.
```

#### Amended Statements

In [`Papers/arxiv_2409_19246/YaglomLimit.lean`](Papers/arxiv_2409_19246/YaglomLimit.lean):
- `yaglomLimitVec_eq_of_unique_dominant_of_pos` and `yaglomLimitVec_eq_of_distinct_eigenvalues`
  prove the simplified formula of Corollary 2.4 under the pairing and orientation condition
  $0 < \sum_{y \in S} \alpha(y)\,(v(y)/\pi(y))$.
- `yaglomLimitVec_eq_of_unique_dominant` proves the complete sign-aware dichotomy covering both
  $\sum_y \alpha(y)\,(v(y)/\pi(y)) > 0$ and $\sum_y \alpha(y)\,(v(y)/\pi(y)) < 0$.

---

### 2. Section 4.3 (low-temperature 1-$d$ random walk, `yaglom_arXiv_sep2024.tex` lines 819–838)

#### Note

In the four-case classification for the symmetric-barrier three-state walk (`a = d`,
$\pi = \frac{1}{Z}(b/c, a/c, 1)$, $Z = (a + b + c)/c$):

1. **Item (2) ($a_2 < 0$, line 820)**: The preprint prints
   $\ell^\alpha = \max_y -a_2 \frac{\nu_2(y)}{\pi(y)} = -a_2 \frac{Z}{bc}$. Since $\nu_2(1) = 1$
   and $\pi(1) = \frac{b}{cZ}$, the ratio $-\nu_2(1)/\pi(1)$ is $-\frac{cZ}{b}$, so the exact
   value is $\ell^\alpha = -a_2 \frac{cZ}{b}$ (with $c$ in the numerator rather than the
   denominator). The resulting Case 2 Yaglom limit vector,
   $\varphi_\star^\alpha = \bigl(0, \frac{a}{a+b+c}, \frac{b+c}{a+b+c}\bigr)$, is unaffected.
2. **Item (3) ($a_2 = 0$ and $a_3 > 0$, line 827)**: The preprint prints
   $\ell^\alpha = \max_y -a_3 \frac{\nu_3(y)}{\pi(y)} = \bigl(1 - \frac{a}{cZ}\bigr)\frac{cZ}{b+c}$,
   substituting $\alpha(2) = 1$ into $a_3 = \alpha(2) - \frac{a}{cZ}$. For a general initial
   distribution $\alpha$ with $a_2 = 0$ and $a_3 > 0$, the exact value is
   $\ell^\alpha = a_3 \frac{cZ}{b+c} = \bigl(\alpha(2) - \frac{a}{cZ}\bigr)\frac{cZ}{b+c}$. The
   resulting Case 3 Yaglom limit vector, $\varphi_\star^\alpha = (0, 1, 0)$, is unaffected.
3. **Item (4) ($a_2 = 0$ and $a_3 < 0$, line 833)**: The preprint prints
   $\ell^\alpha = \max_y -a_3 \frac{\nu_3(y)}{\pi(y)} = -a_3 \frac{Z}{ac}$. Since $\nu_3(2) = 1$
   and $\pi(2) = \frac{a}{cZ}$, the ratio $-\nu_3(2)/\pi(2)$ is $-\frac{cZ}{a}$, so the exact
   value is $\ell^\alpha = -a_3 \frac{cZ}{a}$ (with $c$ in the numerator rather than the
   denominator). The resulting Case 4 Yaglom limit vector,
   $\varphi_\star^\alpha = \bigl(\frac{b}{b+c}, 0, \frac{c}{b+c}\bigr)$, is unaffected.

#### Counterexample on a Genuine Chain

For $(a, b, c) = (1/4, 1/8, 1/2)$, we have $Z = 7/4$:

- With $\alpha = (0, 0, 1)$, $a_2 = -1/5 < 0$. The printed expression $-a_2 \frac{Z}{bc}$ gives
  $\frac{1}{5} \cdot \frac{7/4}{1/16} = 28/5$, whereas $\ell^\alpha = -a_2 \frac{cZ}{b} =
  \frac{1}{5} \cdot \frac{7/8}{1/8} = 7/5$.
- With $\alpha = (1/10, 1/2, 2/5)$, $a_2 = 0$ and $a_3 = 3/14 > 0$. The printed expression
  $(1 - \frac{a}{cZ})\frac{cZ}{b+c}$ gives $\frac{5}{7} \cdot \frac{7/8}{5/8} = 1$, whereas
  $\ell^\alpha = a_3 \frac{cZ}{b+c} = \frac{3}{14} \cdot \frac{7}{5} = 3/10$.
- With $\alpha = (1/5, 0, 4/5)$, $a_2 = 0$ and $a_3 = -2/7 < 0$. The printed expression
  $-a_3 \frac{Z}{ac}$ gives $\frac{2}{7} \cdot \frac{7/4}{1/8} = 4$, whereas
  $\ell^\alpha = -a_3 \frac{cZ}{a} = \frac{2}{7} \cdot \frac{7/8}{1/4} = 1$.

```lean
-- Verified in Papers/arxiv_2409_19246/FreidlinWentzellWalk.lean
-- (`fw_case2_case3_ellAlpha_counterexample`):
-- * Case 2: ellAlpha hP hrev hπ α₂ = 7 / 5 ≠ -fwCoeff2 a b c α₂ * (fwSymZ a b c / (b * c)).
-- * Case 3: ellAlpha hP hrev hπ α₃ = 3 / 10 ≠ (1 - a / (c * fwSymZ a b c)) * (c * fwSymZ a b c / (b + c)).
-- * Case 4: ellAlpha hP hrev hπ α₄ = 1 ≠ -fwCoeff3 a b c α₄ * (fwSymZ a b c / (a * c)).
```

#### Amended Statements

In [`Papers/arxiv_2409_19246/FreidlinWentzellWalk.lean`](Papers/arxiv_2409_19246/FreidlinWentzellWalk.lean),
`fw_yaglom_case2`, `fw_yaglom_case3`, and `fw_yaglom_case4` establish the exact formulas for both
`ellAlpha` and `yaglomLimitVec`.

## Source & Attribution

- **Title**: *Quasi-stationary distributions of non-absorbing Markov chains*
- **Author(s)**: Roberto Fernandez, Francesco Manzo, Matteo Quattropani, Elisabetta Scoppola
- **Copyright**: Copyright © 2024 Roberto Fernandez, Francesco Manzo, Matteo Quattropani, Elisabetta Scoppola (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.19246 (`arXiv:2409.19246v1`); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

This development formalizes the complete mathematical content of `arXiv:2409.19246v1`
(`yaglom_arXiv_sep2024.tex`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Conditional survival evolution & greedy simplex geometry (Section 2, Section 2.1, Section 3)**:
  Time-$t$ distributions $\mu_t^\alpha = \alpha P^t$, discrete separation distance
  $s_t^\alpha = \max_{y \in S}(1 - \mu_t^\alpha(y)/\pi(y))$, conditional survival laws
  $\varphi_t^\alpha(y) = \mathbb{P}_\alpha(X_t = y \mid \tau_\pi^\alpha > t)$ for any inclusive
  sharp strong stationary time $\tau_\pi^\alpha$, forward and one-step affine recurrences
  (Lemma 2.1), maximal separation $s(\varphi_t^\alpha, \pi) = 1$ and existence of halting-state
  zeros (Corollary 2.2), and characterization of $\varphi_t^\alpha$ as the greedy boundary
  projection on the probability simplex (Section 2.1).
- **Diaconis–Fill pure-birth killed dual chain (Section 2)**:
  Construction of the pure-birth killed transition kernel $\widehat{P}_\alpha$ on
  $\mathbb{N} \cup \{\dagger\}$, link matrix $\Lambda_\alpha$, intertwining identity
  $\widehat{P}_\alpha \Lambda_\alpha = \Lambda_\alpha P$, exact hitting-time law matching
  $\mathbb{P}_\alpha(\tau_\pi^\alpha = t) = \widehat{\mathbb{P}}_{\hat{\alpha}}(\tau_\dagger = t)$,
  and explicit realization of an inclusive sharp strong stationary time via the Diaconis–Fill
  bivariate Markov chain.
- **Existence and spectral characterization of the Yaglom limit (Section 2, Section 3)**:
  Convergence of rescaled separation distance $s_t^\alpha / (\lambda^\alpha)^t \to \ell^\alpha$
  and convergence $\lim_{t \to \infty} \varphi_t^\alpha = \varphi_\star^\alpha$ for every
  irreducible, reversible, positive-spectrum Markov chain and every $\alpha \ne \pi$ (Theorem 2.3),
  sign-aware simple-eigenvalue specialization (Corollary 2.4), and eigenpair/exponential-decay
  characterization (Corollary 2.5).
- **Explicit mean-field and Freidlin–Wentzell models (Section 4, Section 6)**:
  Exact spectral decomposition and Yaglom limit on the $3$-state homogeneous triangle
  (Section 4.1), the three-regime trichotomy on the $2n$-state inhomogeneous two-block mean-field
  chain (Section 4.2, Proposition 4.1), the four basins of attraction, $2 \times 2$ absorbing QSD
  comparison, and $\beta \to \infty$ multiplicative asymptotics for the low-temperature $1$-d
  random walk (Section 4.3), and the projected comparison trajectory $\mu_t^{\bar{\alpha}}$
  (Section 6).
- **Non-reversible counterexamples (Section 5)**:
  Exact periodic orbits of period $4$ and period $3$ for the $3$-state circulant chain
  (Section 5.1) and $4$-state metastable cycle with reset (Section 5.2), proving non-existence of
  the Yaglom limit without reversibility.

## Module Structure

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Root export | [`Papers/arxiv-2409.19246.lean`](Papers/arxiv_2409_19246/) | Re-exports all modules below |
| Section 2, Section 2.1 | [`Papers/arxiv-2409.19246/Defs.lean`](Papers/arxiv_2409_19246/Defs.lean) | `muTime`, `sepDistAt`, `condPhi`, `phiAffine`, `IsConvexRep`, `greedyPhi`, `dualMarkovPMF`, `dualInit`, `intertwiningKernel`, `dualPathMeasure` |
| Section 2, Section 3 | [`Papers/arxiv-2409.19246/SpectralSetup.lean`](Papers/arxiv_2409_19246/SpectralSetup.lean) | `activeIndices`, `dominantLambda`, `dominantIndices`, `dominantVector`, `ellAlpha`, `yaglomLimitVec` |
| Section 2, Section 3 | [`Papers/arxiv-2409.19246/YaglomLimit.lean`](Papers/arxiv_2409_19246/YaglomLimit.lean) | `condPhi_sub_pi_eq`, `condPhi_succ_eq`, `discreteSepDist_condPhi_eq_one`, `intertwiningKernel_mul_eq`, `prob_tau_eq_dual_hitting_time`, `exists_optimal_sst`, `tendsto_condPhi_yaglomLimitVec`, `yaglomLimitVec_eq_of_unique_dominant`, `yaglom_eigenpair_consequences` |
| Section 4.1, Section 4.2 | [`Papers/arxiv-2409.19246/MeanFieldExamples.lean`](Papers/arxiv_2409_19246/MeanFieldExamples.lean) | `triangleMatrix`, `triangle_alpha_decomp`, `triangle_yaglomLimitVec_eq`, `meanFieldP`, `meanField_yaglom_trichotomy` |
| Section 4.3, Section 6 | [`Papers/arxiv-2409.19246/FreidlinWentzellWalk.lean`](Papers/arxiv_2409_19246/FreidlinWentzellWalk.lean) | `fwSymWalkMatrix`, `fw_alpha_decomp`, `fw_yaglom_case1`–`fw_yaglom_case4`, `fwAbsorbingQSD`, `tendsto_fw_absorbing_vs_nonabsorbing`, `projectedInit`, `muTime_projectedInit_eq` |
| Section 5.1, Section 5.2 | [`Papers/arxiv-2409.19246/NonReversibleCounterexamples.lean`](Papers/arxiv_2409_19246/NonReversibleCounterexamples.lean) | `cex1Matrix`, `cex1_sepDistAt_mod_four`, `cex1_condPhi_mod_four`, `cex1_not_tendsto_condPhi`, `cex2Matrix`, `cex2_sepDistAt_eq`, `cex2_condPhi_mod_three`, `cex2_not_tendsto_condPhi` |
| Formalization notes | `## Formalization Notes` | Statement discrepancies and formalization notes |
