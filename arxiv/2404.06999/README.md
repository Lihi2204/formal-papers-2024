# Formalization of *On quantum Floquet theorem* (`arXiv:2404.06999v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dmitry Treschev's paper *On quantum Floquet theorem*
(`arXiv:2404.06999v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) inside `namespace Papers.arxiv_2404_06999`.

## Formalization Notes

The notes below record three statement discrepancies in `arXiv:2404.06999v1` alongside their formal
counterexamples and amended theorems in `namespace Papers.arxiv_2404_06999`.

### 1. Index Range in Lemma 4.2 (Section 4.1)

* **Source location**: `main.tex`, Section 4.1, Lemma 4.2, lines 773–800.
* **Statement in preprint**: Given linearly independent vectors $a_1, \ldots, a_s, a_{s+1}$,
  Eq. (4.5) assumes
  $$\langle a_j, a_k \rangle = \delta_{jk} + \mathcal{E}_{jk}, \qquad |\mathcal{E}_{jk}| \le \sigma_{jk}, \qquad \sum_{l=1}^s \sigma_{jl}\sigma_{lk} \le \frac{1}{2}\sigma_{jk} \qquad \text{for any } j, k \in \{1, \ldots, s\},$$
  and concludes that there exists $b = (1 + \sigma')^{-1}\bigl(a_{s+1} - \sum_{j=1}^s \lambda_j a_j\bigr)$
  with $|b| = 1$, $\langle a_j, b\rangle = 0$ ($1 \le j \le s$), and (Eq. (4.6))
  $$|\lambda_j| \le 2\sigma_{j, s+1}, \qquad |\sigma'| \le \sigma_{s+1, s+1} + \sum_{j=1}^s 2\sigma_{j, s+1}(1 + \sigma_{jj}).$$
* **Note**: Because Eq. (4.5) is stated only for $j, k \in \{1, \ldots, s\}$, the
  parameters $\sigma_{j, s+1}$ ($1 \le j \le s$) and $\sigma_{s+1, s+1}$ are unconstrained:
  1. Eq. (4.7) (line 800) uses $|\langle a_j, a_j\rangle - 1| \le \sigma_{jj}$ for
     $j = 1, \ldots, s+1$, including $j = s+1$.
  2. Bounding $\mu_k = \langle a_k, a_{s+1}\rangle$ in $(I + \mathcal{E})\lambda = \mu$ requires
     $|\langle a_k, a_{s+1}\rangle| \le \sigma_{k, s+1}$ for $1 \le k \le s$.
  3. The convolution estimate $\sum_{l=1}^s \sigma_{jl}\sigma_{l, s+1} \le \frac{1}{2}\sigma_{j, s+1}$
     is needed to bound $((I + \mathcal{E})^{-1}\mu)_j$ by $2\sigma_{j, s+1}$.
* **Formal counterexample**: `Papers.arxiv_2404_06999.not_lemma_gs_restricted_index`
  (`Papers/arxiv_2404_06999/Orthogonalization.lean`) constructs an explicit linearly independent
  triple in `EuclideanSpace ℂ (Fin 3)` ($s = 2$) satisfying all hypotheses of Lemma 4.2 on
  $\{1, 2\}$ for which no `(b, σ', λ)` satisfies Eq. (4.6).
* **Formalized resolution**: Extending Eq. (4.5) to $j, k \in \{1, \ldots, s+1\}$ makes the
  lemma and proof hold without altering Proposition 4.1, where $\sigma_{jk}$ is
  already defined and controlled on the full box $\{-N, \ldots, N\}^2$. Proved in
  `Papers.arxiv_2404_06999.exists_orthogonal_unit_step`
  (`Papers/arxiv_2404_06999/Orthogonalization.lean`).

### 2. Outer Exponential Decay Exponent in Theorem 2 (Eq. (1.12)) and Section 4.2

* **Source location**: `main.tex`, Section 1, Theorem 2, Eq. (1.12) (lines 312–325), and
  Section 4.2, Cases (a)–(c) (lines 906–928).
* **Statement in preprint**: Eq. (1.12) of Theorem 2 states that the conjugated remainder
  $\tilde{\mathcal{M}}^{(c)} = \hat{\mathcal{U}}^* \mathcal{N} \hat{\mathcal{U}} -
  \tilde{\mathcal{M}}^{(0)} - \tilde{\mathcal{M}}^{(d)}$ satisfies
  $$|\tilde{\mathcal{M}}^{(c)}_{jk}| \le \frac{\tilde{c}\, e^{-2\beta|j-k|}}{\langle j\rangle\langle k\rangle\langle j-k\rangle^{\alpha-1}} \quad (|j|, |k| > N), \qquad |\tilde{\mathcal{M}}^{(c)}_{jk}| \le \frac{\tilde{c}\, e^{-2\beta(|j|-N)}}{\langle j\rangle^2} \quad (|k| \le N < |j|),$$
  and symmetrically $e^{-2\beta(|k|-N)}/\langle k\rangle^2$ for $|j| \le N < |k|$.
* **Note**: For analyticity strip width $\beta > 0$, the outer exponential decay rate is
  $\beta$ rather than $2\beta$:
  1. In Section 4.2 Case (a) ($|j| > N$ and $|k| > N$, lines 906–911), $\hat{\mathcal{U}}$ acts as
     the identity outside $[-N, N]$, so $\tilde{\mathcal{M}}^{(c)}_{jk} = \mathcal{M}^{(c)}_{jk}$,
     which obeys Eq. (1.9) with exponent $\beta$, i.e. $e^{-\beta|j-k|}$ rather than
     $e^{-2\beta|j-k|}$.
  2. In Section 4.2 Case (b) ($|k| \le N < |j|$, lines 912–925), Cauchy–Schwarz yields
     $|\tilde{\mathcal{N}}_{jk}|^2 \le c^2 c_2 e^{-2\beta(|j|-N)} \langle j\rangle^{-4}$; taking
     the square root divides the exponent $2\beta$ by $2$, giving $e^{-\beta(|j|-N)}/\langle j\rangle^2$
     (and symmetrically $e^{-\beta(|k|-N)}/\langle k\rangle^2$ in Case (c)).
* **Formal counterexamples**: `Papers.arxiv_2404_06999.exists_counterexample_boxEmbed_two_beta`
  and `Papers.arxiv_2404_06999.not_boxEmbed_approx_diag_decomp_two_beta`
  (`Papers/arxiv_2404_06999/ApproxDiagonalizationStep2.lean`) construct a non-zero smooth
  zero-mean potential $V(x, t) = \cos x \in C^{3, 1, 2}$ ($\beta = 1 > 0$) and an explicit rank-$2$
  unitary perturbation $\mathcal{N}$ of the identity on $\ell^2(\mathbb{Z}, \mathbb{C})$ obeying
  Eq. (1.9) at $h = 1$ for which, for every cutoff $N \in \mathbb{N}$, every finite-block
  unitary $\hat{U} \in U(2N + 1)$, every unimodular sequence $d$, and every $\tilde{c} \in \mathbb{R}$,
  all three outer regimes of Eq. (1.12) violate the $2\beta$ bound.
* **Formalized resolution**: Replacing $2\beta$ by $\beta$ in the three outer regimes of
  Eq. (1.12) matches the Section 4.2 proof and preserves all downstream compactness and
  $O((N + 1)^{-1/2})$ operator-norm bounds (`CompactNormBounds.lean`, which uses only $\beta \ge 0$).
  Proved in `Papers.arxiv_2404_06999.exists_unitary_approx_diag_decomp`
  (`Papers/arxiv_2404_06999/ApproxDiagonalizationStep2.lean`),
  `Papers.arxiv_2404_06999.monodromySeq_approx_diagonalization`, and
  `Papers.arxiv_2404_06999.monodromySeq_general_approx_diagonalization`
  (`Papers/arxiv_2404_06999/MainTheorems.lean`).

### 3. Summary Formula in the Abstract vs. Modified Diagonal Operator in Theorem 2 (Eq. (1.10)) and Remark 3

* **Source location**: `main.tex`, Abstract (lines 153–155),
  compared with Section 1, Remark 3 (lines 254–267), Theorem 2, Eq. (1.10) (lines 302–306),
  and lines 329–330.
* **Statement in preprint**: The Abstract summarizes the main theorem by writing that the monodromy
  operator is unitarily conjugated to $\exp\bigl(-\frac{T}{ih}\partial_x^2\bigr) + \mathcal{C}$,
  where $\mathcal{C}$ is compact and $\|\mathcal{C}\| < \varepsilon$ for arbitrary $\varepsilon > 0$.
  In the body of Section 1 (Theorem 2, Eq. (1.10), lines 302–306, and lines 329–330), Theorem 2
  instead conjugates $\mathcal{M}$ (under zero spatial mean) to $\tilde{\mathcal{M}}^{(0)}(d) + C$,
  where $\tilde{\mathcal{M}}^{(0)}(d)$ is a unimodular diagonal operator whose low-frequency
  eigenvalues $|k| \le N$ are modified from $e^{\frac{2\pi}{ih} k^2}$, and Remark 3 notes that a
  non-zero space-time mean $v_{00}$ multiplies the monodromy operator by the global scalar phase
  $e^{\frac{2\pi v_{00}}{ih}}$.
* **Note**: Taken literally with the unmodified free propagator
  $\exp\bigl(-\frac{2\pi}{ih}\partial_x^2\bigr)$ on $L^2(\mathbb{R}/2\pi\mathbb{Z})$, the Abstract
  formula fails in two ways:
  1. For smooth potentials with non-zero space-time mean, at $V(x, t) \equiv 1/2$ and $h = 1$ one
     has $\mathcal{M}_{\mathbb{T}} = -I$ while
     $\exp\bigl(-\frac{2\pi}{i \cdot 1}\partial_x^2\bigr) = I$ (`freePropagatorTorus_one_two_pi`),
     so for every unitary $U$ the difference $U^* \mathcal{M}_{\mathbb{T}} U - I = -2I$ is
     non-compact and has operator norm $2$.
  2. Even for smooth potentials with zero spatial mean ($v_0(t) \equiv 0$), at $h = 1$ the free
     propagator $\exp\bigl(-\frac{2\pi}{i \cdot 1}\partial_x^2\bigr) = I$ is central, so
     $\|U^* \mathcal{M}_{\mathbb{T}} U - I\| = \|\mathcal{M}_{\mathbb{T}} - I\|$ is independent of
     the unitary $U$ and strictly positive for resonant cosine potentials $V(x, t) =
     (2m + 1)^{-3} \cos(2mx)$ with large $m$, preventing $\|C\| < \varepsilon$ for small
     $\varepsilon > 0$.
* **Formal counterexamples**: `Papers.arxiv_2404_06999.not_abstract_literal_conj_freePropagatorTorus_general`
  and `Papers.arxiv_2404_06999.not_abstract_literal_conj_freePropagatorTorus_zeroMean`
  (`Papers/arxiv_2404_06999/MainTheorems.lean`).
* **Formalized resolution**: Retaining the modified unimodular diagonal operator
  $\tilde{\mathcal{M}}^{(0)}(d)$ from Theorem 2 (Eq. (1.10)) — and, for general potentials
  without `HasZeroSpatialMean`, absorbing the unimodular Remark 3 scalar phase
  $e^{\frac{2\pi v_{00}}{ih}}$ so that $d_k = e^{\frac{2\pi(k^2 + v_{00})}{ih}}$ for $|k| > N$ —
  yields unitary conjugation to a unimodular diagonal operator plus a compact operator of norm
  $< \varepsilon$ for all smooth potentials. Proved in
  `Papers.arxiv_2404_06999.monodromySeq_unitary_conj_diag_add_compact_small`,
  `Papers.arxiv_2404_06999.monodromyTorus_unitary_conj_diag_add_compact_small`,
  `Papers.arxiv_2404_06999.monodromySeq_general_unitary_conj_diag_add_compact_small`, and
  `Papers.arxiv_2404_06999.monodromyTorus_general_unitary_conj_diag_add_compact_small`
  (`Papers/arxiv_2404_06999/MainTheorems.lean`).

## Source & Attribution

* **Title**: *On quantum Floquet theorem*
* **Author**: Dmitry Treschev
* **Source**: `arXiv:2404.06999v1` (<https://arxiv.org/abs/2404.06999>), `math.DS` (submitted 2024-04-10)
* **Copyright**: Copyright © 2024 Dmitry Treschev
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical URL <https://creativecommons.org/licenses/by/4.0/>, legal code <https://creativecommons.org/licenses/by/4.0/legalcode>
* **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see `CC BY 4.0` Section 5, <https://creativecommons.org/licenses/by/4.0/legalcode>).
* **Modifications / Adaptation Notice**: These Lean 4 modules, and `README.md` are an AI-generated formalization adapted from the original preprint, translating its definitions, lemmas, theorems, and proofs into Lean 4 (with statement discrepancies and formal counterexamples documented in `## Formalization Notes`). No endorsement by or affiliation with Dmitry Treschev is implied.

## Overview

For the $2\pi$-time-periodic one-dimensional quantum Schrödinger equation
$$i h \partial_t \psi = -\partial_x^2 \psi + V(x, t)\psi, \qquad x \in \mathbb{T} = \mathbb{R}/2\pi\mathbb{Z}, \quad h > 0,$$
with potential $V \in C^{\alpha, \beta, \gamma}$ ($\alpha > 2$, $\gamma \ge 2$, $\beta \ge 0$),
the paper establishes two main structure theorems for the time-$2\pi$ monodromy operator
$\mathcal{M} = W(2\pi)$ on $L^2(\mathbb{T}, \mathbb{C})$ (equivalently on $\ell^2(\mathbb{Z}, \mathbb{C})$
via Fourier series):

1. **Theorem 1**: Under zero spatial mean $v_0(t) \equiv 0$, there is a
   unitary operator $S = e^{-G}$ conjugating $\mathcal{M}$ to
   $$\mathcal{M}^{(0)} + \mathcal{M}^{(d)} + \mathcal{M}^{(c)},$$
   where $\mathcal{M}^{(0)} = \exp\bigl(-\frac{2\pi}{ih}\partial_x^2\bigr)$ has diagonal entries
   $e^{\frac{2\pi}{ih} k^2}$ (Eq. (1.7)), $\mathcal{M}^{(d)}$ is anti-diagonal with entries
   $\delta_{-jk}\frac{e^{\frac{2\pi}{ih}k^2}}{ih}\int_0^{2\pi} v_{-2k}(\tau)\,d\tau$ (Eq. (1.8)),
   and $\mathcal{M}^{(c)}$ is a compact (Hilbert–Schmidt) operator obeying the
   exponential-polynomial decay bound Eq. (1.9). For general potentials without zero spatial mean,
   scalar-mean gauge reduction (Remark 3) multiplies this decomposition by the unimodular phase
   $e^{\frac{2\pi v_{00}}{ih}}$.
2. **Theorem 2**: For every sufficiently large $N \ge N_0(h, c_v, \alpha)$,
   conjugating further by a finite-block unitary operator $\hat{\mathcal{U}}$ yields
   $$(\mathcal{S}\hat{\mathcal{U}})^* \mathcal{M} (\mathcal{S}\hat{\mathcal{U}}) = \tilde{\mathcal{M}}^{(0)} + \tilde{\mathcal{M}}^{(d)} + \tilde{\mathcal{M}}^{(c)},$$
   where $\tilde{\mathcal{M}}^{(0)}$ is diagonal with unimodular eigenvalues agreeing with
   $e^{\frac{2\pi}{ih}k^2}$ for $|k| > N$ (Eq. (1.10); or $e^{\frac{2\pi(k^2 + v_{00})}{ih}}$ for
   arbitrary smooth potentials), $\tilde{\mathcal{M}}^{(c)}$ satisfies the sharp four-regime decay
   estimate Eq. (1.12) with outer exponent $\beta$, and
   $\tilde{\mathcal{M}}^{(d)} + \tilde{\mathcal{M}}^{(c)}$ is compact with operator norm
   $O((N + 1)^{-1/2})$. Taking $N$ large conjugates $\mathcal{M}$ to a unimodular diagonal operator
   plus a compact operator of norm $< \varepsilon$.

## Source Correspondence

| Paper Location | Paper Statement | Lean 4 Declaration | Carrier / Domain | Hypotheses & Notes | Proof Status | Deviations / Formalization notes |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Abstract & Section 1 (lines 153–155, 329–330) | Unitary conjugation of $\mathcal{M}$ to a unimodular diagonal operator plus a compact operator of norm $< \varepsilon$ | `monodromySeq_unitary_conj_diag_add_compact_small`, `monodromyTorus_unitary_conj_diag_add_compact_small`, `monodromySeq_general_unitary_conj_diag_add_compact_small`, `monodromyTorus_general_unitary_conj_diag_add_compact_small` (`MainTheorems.lean`) | `SeqL2 →L[ℂ] SeqL2`, `TorusL2 →L[ℂ] TorusL2` | Zero-mean and general smooth potentials ($\alpha > 2, \gamma \ge 2, h > 0, \varepsilon > 0$) | Proved (repaired) | Uses modified diagonal $\tilde{\mathcal{M}}^{(0)}(d)$ from Theorem 2 (Eq. (1.10)) and Remark 3 phase; literal unmodified free-propagator wording in Abstract refuted by `not_abstract_literal_conj_freePropagatorTorus_general` and `not_abstract_literal_conj_freePropagatorTorus_zeroMean` (`## Formalization Notes` §3) |
| Section 1, Definition 1.1 (Eq. (1.6)) | Smooth potential class $C^{\alpha,\beta,\gamma}$ and zero spatial mean $v_0(t) \equiv 0$ | `IsSmoothPotential`, `HasZeroSpatialMean` (`TechnicalEstimates.lean`) | `AddCircle (2 * Real.pi) → ℝ → ℝ` | Analyticity strip $\beta \ge 0$, Sobolev order $\alpha$, time regularity $\gamma$ | Proved | None |
| Section 1, Eqs. (1.1), (1.5), Remark 1 | Free propagator $W_0(t)$, Schrödinger propagator $W(t)$, monodromy $\mathcal{M} = W(2\pi)$ | `schrodingerPropagatorSeq`, `monodromySeq`, `schrodingerPropagatorTorus`, `monodromyTorus` (`SchrodingerPropagator.lean`) | `SeqL2 →L[ℂ] SeqL2`, `TorusL2 →L[ℂ] TorusL2` | Unitary strongly continuous propagator via Dyson/interaction series; Fourier equivalence `fourierConjEquiv` | Proved | None |
| Section 1, Remark 3 | Scalar-mean gauge reduction $v_0(t)$ and $v_{00}$ | `zeroMeanPotential`, `schrodingerPropagatorSeq_zeroMeanPotential`, `monodromySeq_zeroMeanPotential` (`GaugeReduction.lean`) | `SeqL2 →L[ℂ] SeqL2` | Exact unitary phase factor $e^{\frac{2\pi v_{00}}{ih}}$ | Proved | None |
| Section 1, Theorem 1 (Eqs. (1.7)–(1.9)) | Unitary conjugation of $\mathcal{M}$ to $\mathcal{M}^{(0)} + \mathcal{M}^{(d)} + \mathcal{M}^{(c)}$ with compact $\mathcal{M}^{(c)}$ | `monodromySeq_unitary_conj_decomp`, `monodromyTorus_unitary_conj_decomp`, `monodromySeq_general_unitary_conj`, `monodromyTorus_general_unitary_conj` (`MainTheorems.lean`) | `SeqL2 →L[ℂ] SeqL2`, `TorusL2 →L[ℂ] TorusL2` | $\alpha > 2$, $\gamma \ge 2$, $h > 0$; zero-mean and general-mean forms | Proved | None |
| Section 1, Theorem 2 (Eqs. (1.10)–(1.12)) | Approximate diagonalization $\tilde{\mathcal{M}}^{(0)} + \tilde{\mathcal{M}}^{(d)} + \tilde{\mathcal{M}}^{(c)}$ and $O((N + 1)^{-1/2})$ compact remainder | `monodromySeq_approx_diagonalization`, `monodromySeq_general_approx_diagonalization` (`MainTheorems.lean`) | `SeqL2 →L[ℂ] SeqL2` | $N \ge \mathrm{blockApproxThreshold}(c, \alpha)$; zero-mean and general-mean forms | Proved (repaired) | Outer decay exponent in Eq. (1.12) is $\beta$ rather than $2\beta$; $2\beta$ refuted by `not_boxEmbed_approx_diag_decomp_two_beta` (`## Formalization Notes` §2) |
| Section 2, Theorem 3 (Eq. (2.1)) | First-order monodromy expansion $\mathcal{M} = \mathcal{M}^{(0)} + \mathcal{M}^{(d)} + \mathcal{M}^{(1)} + \mathcal{M}^{(2)}$ | `monodromyM0`, `monodromyM1`, `norm_seqMatrixEntry_monodromyRem_le` (`MonodromyConjugation.lean`, `MonodromyRemainder.lean`) | `SeqL2 →L[ℂ] SeqL2` | $\alpha \ge 3$, $\gamma \ge 2$, $h > 0$, zero spatial mean | Proved | None |
| Section 2, Lemma 2.1 & Corollaries 2.1–2.2 (Eqs. (2.2)–(2.5)) | Skew-Hermitian homological generator $G$, bounds on $G^n$ and $\mathcal{M}^{(1)}$, and unitary conjugation $S^* \mathcal{M} S$ ($S = e^{-G}$) | `homologicalGen`, `norm_seqMatrixEntry_homologicalGen_le`, `norm_seqMatrixEntry_homologicalGen_pow_le`, `norm_seqMatrixEntry_monodromyM1_le`, `homologicalUnitary_mem_unitary`, `norm_seqMatrixEntry_conj_sub_le` (`MonodromyConjugation.lean`) | `SeqL2 →L[ℂ] SeqL2` | Eliminates non-anti-diagonal entries of $\mathcal{M}^{(1)}$ | Proved | None |
| Section 3, Proposition 3.1 (Eq. (3.4)) | First-order propagator column approximation $\psi_k(t) - \psi_k^{(1)}(t)$ | `firstApproxMode`, `firstApproxRem`, `norm_propagatorColumn_sub_firstApproxMode_le` (`FirstApproximation.lean`, `PropagatorApprox.lean`) | `ℤ → ℝ → ℤ → ℂ` | $\alpha \ge 3$, $\gamma \ge 2$, $h > 0$, $|t| \le t_0$ | Proved | None |
| Section 3, Lemma 3.1 (Eq. (3.5)) | Oscillatory forcing integral bound for $\Phi_k(t)$ | `phiForcing`, `norm_phiForcing_le` (`FirstApproximation.lean`, `ForcingResonant.lean`, `ForcingBounds.lean`) | `ℤ → ℤ → ℝ → ℂ` | $\alpha \ge 3$, $\gamma \ge 2$, $|t| \le t_0$ | Proved | None |
| Section 4.1, Eq. (4.2) & Lemma 4.1 | Gram-matrix deviation bound for truncated columns $w_{-N}, \ldots, w_N$ and discrete sub-convolution bound for $\varepsilon_{jk}$ | `truncMatrix`, `norm_truncMatrix_gram_sub_le`, `sum_blockGramBound_mul_le` (`ApproxDiagonalization.lean`) | `Matrix (SymmBox N) (SymmBox N) ℂ`, `ℤ → ℤ → ℝ` | Follows from unitarity of $\mathcal{N}$ and Eq. (1.9); $N \ge \mathrm{blockApproxThreshold}(c, \alpha)$ | Proved | None |
| Section 4.1, Lemma 4.2 (Eqs. (4.5)–(4.6)) | Single-step modified Gram–Schmidt orthogonalization | `exists_orthogonal_unit_step` (`Orthogonalization.lean`) | `EuclideanSpace ℂ (Fin n)` | Gram/convolution bounds extended to $j, k \in \{1, \ldots, s+1\}$ | Proved (repaired) | Restricted index range $\{1,\ldots,s\}$ refuted by `not_lemma_gs_restricted_index` (`## Formalization Notes` §1) |
| Section 4.1, Proposition 4.1 & Corollary 4.1 (Eqs. (4.3)–(4.4)) | Outside-in unitary matrix approximation $U \in U(2N+1)$ and uniform $O((N+1)^{-2})$ weighted error bound | `exists_unitary_block_outsideIn`, `exists_unitary_block_approx` (`ApproxDiagonalization.lean`) | `Matrix.unitaryGroup (SymmBox N) ℂ` | $N \ge \mathrm{blockApproxThreshold}(c, \alpha)$ | Proved | None |
| Section 4.2 | Block-unitary extension $\hat{\mathcal{U}}$ and four-regime decay of $\tilde{\mathcal{M}}^{(c)}$ | `boxEmbedCLM`, `tildeM0`, `tildeMd`, `exists_unitary_approx_diag_decomp` (`ApproxDiagonalizationStep2.lean`) | `SeqL2 →L[ℂ] SeqL2` | Diagonalizes $U$ on $\{-N,\ldots,N\}$ and extends by identity outside | Proved (repaired) | Sharp outer decay exponent $\beta$; $2\beta$ refuted by `exists_counterexample_boxEmbed_two_beta` and `not_boxEmbed_approx_diag_decomp_two_beta` (`## Formalization Notes` §2) |
| Section 5, Lemma 5.1 (Eqs. (5.1)–(5.2)) | Small-divisor bounds $\frac{1}{|k^2 - l^2|} \le \frac{3}{\langle k\rangle + \langle l\rangle}$ and $\frac{1}{|k_0^2 - j^2||k^2 - j^2|} \le \frac{12}{\langle k_0 \rangle^2}$ | `inv_abs_sq_sub_sq_le`, `inv_abs_sq_sub_sq_mul_le` (`TechnicalEstimates.lean`) | `ℤ` | $k \neq \pm l$; $j \neq \pm k_0$, $j \neq \pm k$ | Proved | None |
| Section 5, Lemma 5.2 (Eq. (5.3)) | Exponential-polynomial discrete convolution bound | `tsum_exp_japaneseBracket_rpow_le`, `tsum_exp_japaneseBracket_pow_le` (`TechnicalEstimates.lean`) | `ℤ` | $\nu > 1$, $\beta \ge 0$ | Proved | None |

## Module Structure

* `Papers/arxiv_2404_06999.lean` — Root umbrella importing all 14 modules below.
* `Papers/arxiv_2404_06999/TechnicalEstimates.lean` — Smooth potential class $C^{\alpha,\beta,\gamma}$ (Definition 1.1, Eq. (1.6)), spatial/sequence $L^2$ Fourier unitary equivalence, Hilbert–Schmidt compactness criterion, and Section 5 lemmas (Lemmas 5.1 and 5.2).
* `Papers/arxiv_2404_06999/Orthogonalization.lean` — Lemma 4.2 repaired single-step orthogonalization, counterexample `not_lemma_gs_restricted_index`, and symmetric box `SymmBox N`.
* `Papers/arxiv_2404_06999/FirstApproximation.lean` — Free phase, first-order approximation $\psi_k^{(1)}$, remainder $\psi_k^{(11)}$, and oscillatory forcing integral $\Phi_k(t)$.
* `Papers/arxiv_2404_06999/SchrodingerPropagator.lean` — Unitary Schrödinger propagator $W(t)$ on $\ell^2(\mathbb{Z})$ and $L^2(\mathbb{T})$, monodromy operator $\mathcal{M} = W(2\pi)$, and column ODEs.
* `Papers/arxiv_2404_06999/ForcingResonant.lean` — Resonant and diagonal series decomposition of $\Phi_k(t)$ and anti-diagonal bound for $k = -k_0$.
* `Papers/arxiv_2404_06999/ForcingBounds.lean` — Non-resonant integration-by-parts bounds and Lemma 3.1.
* `Papers/arxiv_2404_06999/GaugeReduction.lean` — Spatial-mean and space-time-mean gauge reduction (Remark 3) and conjugacy invariance (Remark 4).
* `Papers/arxiv_2404_06999/MonodromyConjugation.lean` — Operators $\mathcal{M}^{(0)}, \mathcal{M}^{(d)}, \mathcal{M}^{(1)}$, skew-Hermitian homological generator $G$, Lemma 2.1, Corollary 2.1, and unitary conjugation $S^* \mathcal{M} S$ (Corollary 2.2).
* `Papers/arxiv_2404_06999/ApproxDiagonalization.lean` — Spectral theorem for finite unitary matrices, Eq. (4.2) Gram-matrix deviation bound, Lemma 4.1, outside-in orthogonalization, Proposition 4.1, and Corollary 4.1.
* `Papers/arxiv_2404_06999/PropagatorApprox.lean` — Interaction-picture integral equation and Proposition 3.1.
* `Papers/arxiv_2404_06999/MonodromyRemainder.lean` — Evaluation at $t = \pm 2\pi$ and Theorem 3.
* `Papers/arxiv_2404_06999/ApproxDiagonalizationStep2.lean` — Unitary block embedding $\hat{\mathcal{U}}$, modified operators $\tilde{\mathcal{M}}^{(0)}, \tilde{\mathcal{M}}^{(d)}$, sharp four-regime remainder bounds (Eq. (1.12)) with exponent $\beta$, and formal counterexamples (`exists_counterexample_boxEmbed_two_beta`, `not_boxEmbed_approx_diag_decomp_two_beta`) to the $2\beta$ exponent.
* `Papers/arxiv_2404_06999/CompactNormBounds.lean` — Hilbert–Schmidt compactness of $\mathcal{M}^{(c)}$ and $O((N + 1)^{-1/2})$ norm decay of $\tilde{\mathcal{M}}^{(d)} + \tilde{\mathcal{M}}^{(c)}$.
* `Papers/arxiv_2404_06999/MainTheorems.lean` — Theorems 1 and 2, zero-mean and general-mean small-norm compact perturbation corollaries, formal counterexamples to the literal Abstract wording (`not_abstract_literal_conj_freePropagatorTorus_general`, `not_abstract_literal_conj_freePropagatorTorus_zeroMean`), and concrete instantiation on $V(x, t) = \cos x$.

## Verification

Build and verify the formalization with:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2404_06999
```
