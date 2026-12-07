# Space-Variant Total Variation Boosted by Learning Techniques in Few-View Tomographic Imaging (`arXiv:2404.16900v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, variational uniqueness theory, reconstructor
accuracy and stability analysis, elastic loss formulation, and Chambolle–Pock primal–dual solver
from `arXiv:2404.16900v1`.

## Formalization Notes

The notes below record statement and intermediate-derivation discrepancies encountered while formalizing
Elena Morotti, Davide Evangelista, Andrea Sebastiani, and Elena Loli Piccolomini,
*"Space-Variant Total Variation boosted by learning techniques in few-view tomographic imaging"*
(`arXiv:2404.16900v1`, https://arxiv.org/abs/2404.16900). Each item below refers to the compiled
LaTeX source under the source archive and is accompanied by a concrete, compiling
witness on finite-dimensional Euclidean spaces (`ImageVec 2`, `SinoVec 1`, `DualVec 1 2`) in
`Papers/arxiv_2404_16900/Counterexamples.lean` alongside the corresponding amended statement in
`Uniqueness.lean`, `Stability.lean`, or `ChambollePock.lean`.

---

### 1. Dual Multiplier Space in Theorem 6 (`2b_unicita.tex`)

- **Compiled location**: `2b_unicita.tex`, line 159, Theorem 6, assumption (i).
- **Source statement**: Assumption (i) is written as
  $\exists\, \mathbf{z} \in \mathbb{R}^n \text{ s.t. } \mathbf{D}^T \hat{\mathbf{D}}\mathbf{x}_1 = \mathbf{K}^T \mathbf{z}$.
- **Note**: Under the paper's standing acquisition model (`1_Introduction.tex`, line 8),
  $\mathbf{K} \in \mathbb{R}^{m \times n}$ maps $\mathbb{R}^n \to \mathbb{R}^m$ with $m \le n$
  (and $m < n$ in the under-determined few-view regime). Consequently $\mathbf{K}^T \in
  \mathbb{R}^{n \times m}$ takes vectors $\mathbf{z} \in \mathbb{R}^m$ rather than
  $\mathbb{R}^n$, matching the range remark $\mathbf{D}^T \hat{\mathbf{D}}\mathbf{x}_1 \in
  \mathrm{Rg}(\mathbf{K}^T)$ at `2b_unicita.tex`, line 208.
- **Lean witness & repair**: `Papers.arxiv_2404_16900.finrank_sinoVec_ne_imageVec`
  (`Counterexamples.lean`); repaired with `z : SinoVec m` in
  `Papers.arxiv_2404_16900.eq_of_mem_minSet_of_dual_cert` and
  `Papers.arxiv_2404_16900.minSet_eq_singleton_of_dual_cert` (`Uniqueness.lean`).

---

### 2. Quadratic Conjugate $F_1^*$ and Dual $\mathbf{p}$-Update Factor (`3_Algorithms.tex`, Algorithm 1)

- **Compiled location**: `3_Algorithms.tex`, lines 51–57, 74, and Algorithm 1 (line 92).
- **Source formulas**: For $F_1(\mathbf{p}) = \frac{1}{2}\|\mathbf{p} - \mathbf{y}^\delta\|_2^2$,
  the paper writes
  $F_1^*(\mathbf{p}) = \mathbf{p}^T \mathbf{y}^\delta + \frac{3}{2}\|\mathbf{p}\|_2^2$,
  $\mathrm{prox}_{\sigma F_1^*}(\mathbf{p}) = \frac{\mathbf{p} - \sigma \mathbf{y}^\delta}{1 + 3\sigma}$,
  and $\mathbf{p}^{(k+1)} = \frac{\mathbf{p}^{(k)} + \sigma(\mathbf{K}\bar{\mathbf{x}}^{(k)} - \mathbf{y}^\delta)}{1 + 3\sigma}$.
- **Note**: Maximizing $\langle \mathbf{p}, \mathbf{p}' \rangle - \frac{1}{2}\|\mathbf{p}' - \mathbf{y}^\delta\|_2^2$
  attains its supremum at $\mathbf{p}' = \mathbf{y}^\delta + \mathbf{p}$, giving
  $\langle \mathbf{p}, \mathbf{y}^\delta \rangle + \|\mathbf{p}\|_2^2 - \frac{1}{2}\|\mathbf{p}\|_2^2
  = \langle \mathbf{p}, \mathbf{y}^\delta \rangle + \frac{1}{2}\|\mathbf{p}\|_2^2$,
  so $\mathrm{prox}_{\sigma F_1^*}(\mathbf{p}) = \frac{\mathbf{p} - \sigma \mathbf{y}^\delta}{1 + \sigma}$.
  Using denominator $1 + 3\sigma$ shifts the stationary points of Algorithm 1 away from the
  minimizers of $\mathcal{J}$.
- **Lean witnesses & repairs**:
  `Papers.arxiv_2404_16900.fenchelConjugate_F₁_ne_three_halves`,
  `Papers.arxiv_2404_16900.proximalOp_F₁_conj_ne_one_add_three_sigma`, and
  `Papers.arxiv_2404_16900.fixed_point_three_sigma_not_isMinOn` (`Counterexamples.lean`);
  repaired in `Papers.arxiv_2404_16900.fenchelConjugate_F₁_fidelity`,
  `Papers.arxiv_2404_16900.proximalOp_fenchelConjugate_F₁_fidelity`, and
  `Papers.arxiv_2404_16900.cpAlgoStep` (`ChambollePock.lean`).

---

### 3. Group-$\ell_{2,1}$ Conjugate $F_2^*$, Proximal Map, and Signed Gradient Step (`3_Algorithms.tex`, Algorithm 1)

- **Compiled location**: `3_Algorithms.tex`, lines 60–68, 75, and Algorithm 1 (line 93).
- **Source formulas**: For $F_2(\mathbf{q}) = \lambda \|\mathbf{w}_\eta(\tilde{\mathbf{x}}) \odot |\mathbf{q}|\|_1$
  on $\mathbf{q} \in \mathbb{R}^{2n}$, the paper writes the elementwise condition
  $F_2^*(\mathbf{q}) = 0$ if $\mathbf{q} \le \lambda \mathbf{w}_\eta(\tilde{\mathbf{x}})$ (and
  $\infty$ otherwise), the elementwise proximal map
  $\mathrm{prox}_{\sigma F_2^*}(\mathbf{q}) = \frac{\lambda \mathbf{w}_\eta(\tilde{\mathbf{x}}) \odot \mathbf{q}}{\max(\lambda \mathbf{w}_\eta(\tilde{\mathbf{x}}), \mathbf{q})}$,
  and the dual update argument $\mathbf{q}^{(k)} + \sigma |\mathbf{D}\bar{\mathbf{x}}^{(k)}|$.
- **Note**:
  1. Since $F_2(\mathbf{q}) = \sum_{i=1}^n \lambda w_i \|\mathbf{q}_i\|_2$ on pixelwise gradient
     pairs $\mathbf{q}_i \in \mathbb{R}^2$, its Fenchel conjugate is the indicator of the product
     of Euclidean balls $\{ \mathbf{q} \mid \forall i,\, \|\mathbf{q}_i\|_2 \le \lambda w_i \}$;
     coordinatewise bounds $q_{i,c} \le \lambda w_i$ neither match dimensions ($\mathbb{R}^{2n}$
     vs. $\mathbb{R}^n$) nor imply $\|\mathbf{q}_i\|_2 \le \lambda w_i$ (nor bound negative
     entries).
  2. Consequently, $\mathrm{prox}_{\sigma F_2^*}(\mathbf{q})$ projects each pair $\mathbf{q}_i \in
     \mathbb{R}^2$ radially onto the Euclidean ball of radius $\lambda w_i$ via
     $\frac{\lambda w_i}{\max(\lambda w_i, \|\mathbf{q}_i\|_2)} \mathbf{q}_i$ rather than
     dividing coordinatewise by $\max(\lambda w_i, q_{i,c})$.
  3. Substituting $\mathbf{M} = [\mathbf{K}; \mathbf{D}]$ into the Chambolle–Pock iteration
     equations (`3_Algorithms.tex`, line 33) requires the signed discrete gradient
     $\mathbf{q}^{(k)} + \sigma \mathbf{D}\bar{\mathbf{x}}^{(k)}$ rather than the nonnegative
     magnitude vector $|\mathbf{D}\bar{\mathbf{x}}^{(k)}| \in \mathbb{R}^n$.
- **Lean witnesses & repairs**:
  `Papers.arxiv_2404_16900.fenchelConjugate_F₂_eq_top_of_coord_le`,
  `Papers.arxiv_2404_16900.proximalOp_F₂_conj_ne_coordwise`, and
  `Papers.arxiv_2404_16900.gradBlock_ne_gradMag_pair` (`Counterexamples.lean`);
  repaired in `Papers.arxiv_2404_16900.fenchelConjugate_F₂_weightedTV`,
  `Papers.arxiv_2404_16900.proximalOp_fenchelConjugate_F₂_weightedTV`, and
  `Papers.arxiv_2404_16900.cpAlgoStep` (`ChambollePock.lean`).

---

### 4. Adjoint Sign in the Primal–Dual Gap (`3_Algorithms.tex`)

- **Compiled location**: `3_Algorithms.tex`, lines 109–113 (primal–dual gap stopping criterion).
- **Source formula**: The primal–dual gap is written as
  $F(\mathbf{M}\mathbf{x}^{(k)}) + G(\mathbf{x}^{(k)}) + G^*(\mathbf{M}^T \mathbf{z}^{(k)}) + F^*(\mathbf{z}^{(k)})$.
- **Note**: For the saddle problem $\min_{\mathbf{x}} \max_{\mathbf{z}} \langle \mathbf{z}, \mathbf{M}\mathbf{x} \rangle + G(\mathbf{x}) - F^*(\mathbf{z})$,
  the Fenchel–Rockafellar dual objective is $-G^*(-\mathbf{M}^T \mathbf{z}) - F^*(\mathbf{z})$, so
  the primal–dual gap uses $G^*(-\mathbf{M}^T \mathbf{z})$. Because $G = \iota_{\mathcal{X}}$ on
  the nonnegative orthant $\mathcal{X} = \mathbb{R}^n_{\ge 0}$ has asymmetric conjugate
  $G^*(\mathbf{u}) = \iota_{\{\mathbf{u} \le \mathbf{0}\}}(\mathbf{u})$, omitting the minus sign
  can evaluate to $+\infty$ at an exact constrained saddle point and to strictly negative values at
  feasible primal–dual pairs.
- **Lean witnesses & repairs**:
  `Papers.arxiv_2404_16900.unnegated_primalDualGap_top_at_saddle` and
  `Papers.arxiv_2404_16900.unnegated_primalDualGap_neg` (`Counterexamples.lean`);
  repaired in `Papers.arxiv_2404_16900.primalDualGap`,
  `Papers.arxiv_2404_16900.primalDualGap_nonneg`, and
  `Papers.arxiv_2404_16900.primalDualGap_eq_zero_iff_mem_zeroSet` (`ChambollePock.lean`).

---

### 5. Compact Containment and Lower Semicontinuity in Proposition 11 (`6_Appendix.tex`)

- **Compiled location**: `6_Appendix.tex`, lines 9–43, Proposition 11.
- **Source statement**: If $f_k \to f^*$ uniformly on every compact subset of $\mathcal{X} =
  \mathbb{R}^n_{\ge 0}$, each $\min_{\mathbf{x} \in \mathcal{X}} f_k(\mathbf{x})$ has a unique
  minimizer $\mathbf{x}_k$, and $\min_{\mathbf{x} \in \mathcal{X}} f^*(\mathbf{x})$ has a unique
  minimizer $\mathbf{x}^*$, then $\lim_{k \to \infty} \|\mathbf{x}_k - \mathbf{x}^*\|_1 = 0$.
- **Note**: For general (non-convex) functions on the unbounded orthant $\mathcal{X}$,
  uniform convergence on compact sets allows a narrow negative dip to escape to infinity so that
  $\|\mathbf{x}_k\|_1 \to \infty$ (the proof at line 22 implicitly assumes a compact set
  $C \subseteq \mathcal{X}$ containing all $\mathbf{x}_k$). Moreover, even when $\mathbf{x}_k \in C$
  for a fixed compact $C \subseteq \mathcal{X}$, passing to the limit at line 32 requires lower
  semicontinuity of $f^*$ on $\mathcal{X}$. When each $f_k$ is convex on $\mathcal{X}$ and $f^*$ is
  continuous on $\mathcal{X}$ — as holds for every variational objective in the paper — uniqueness
  of $\mathbf{x}^*$ automatically confines $\mathbf{x}_k$ near $\mathbf{x}^*$ via a compact sphere
  barrier without requiring separate boundedness assumptions.
- **Lean witnesses & repairs**:
  `Papers.arxiv_2404_16900.counterexample_compact_unif_unbounded_minimizers` and
  `Papers.arxiv_2404_16900.counterexample_compact_unif_not_lsc` (`Counterexamples.lean`);
  repaired both for general functions in
  `Papers.arxiv_2404_16900.tendsto_l1_minimizers_of_tendstoUniformlyOn_compact` and
  without a priori boundedness for convex objectives in
  `Papers.arxiv_2404_16900.tendsto_l1_minimizers_of_convexOn_tendstoUniformlyOn_compact`
  (`Stability.lean`).

---

### 6. Unbounded-Orthant Supremum in Reconstructor Accuracy (`6_Appendix.tex`, Definitions 1–2 and Propositions 13–14)

- **Compiled location**: `6_Appendix.tex`, lines 51–63 (Definitions 1–2), lines 106–112
  (Proposition 13), and lines 183–188 (Proposition 14).
- **Source statement**: Definition 1 defines $\Psi : \mathbb{R}^m \to \mathbb{R}^n$ to be
  $\eta_p^{-1}$-accurate in $p$-norm if $\|\Psi(\mathbf{K}\mathbf{x}) - \mathbf{x}\|_p \le \eta_p
  < \infty$ for all $\mathbf{x} \in \mathcal{X} = \mathbb{R}^n_{\ge 0}$, and Propositions 13 and 14
  assume finite $1$-norm accuracy $\eta_1 < \infty$ over $\mathcal{X}$.
- **Note**: Under the standing under-determined acquisition model $m < n$
  (`1_Introduction.tex`, lines 8–9; `2b_unicita.tex`, lines 6, 73), rank–nullity yields
  $\ker(\mathbf{K}) \ne \{\mathbf{0}\}$. Decomposing any nonzero $\mathbf{v} \in \ker(\mathbf{K})$
  into nonnegative parts $\mathbf{v} = \mathbf{v}^+ - \mathbf{v}^-$ with $\mathbf{v}^+,
  \mathbf{v}^- \in \mathcal{X}$, every scale $t > 0$ satisfies $t\mathbf{v}^+, t\mathbf{v}^- \in
  \mathcal{X}$ and $\mathbf{K}(t\mathbf{v}^+) = \mathbf{K}(t\mathbf{v}^-)$, whereas
  $\|t\mathbf{v}^+ - t\mathbf{v}^-\|_p = t\|\mathbf{v}\|_p \to \infty$ as $t \to \infty$. Thus
  $\sup_{\mathbf{x} \in \mathcal{X}} \|\Psi(\mathbf{K}\mathbf{x}) - \mathbf{x}\|_p = +\infty$ for
  every map $\Psi : \mathbb{R}^m \to \mathbb{R}^n$ and every $p > 0$. Evaluating reconstructor
  accuracy and stability over a plausible-image domain $S \subseteq \mathcal{X}$ (cf. $[0, 1]^n$ at
  `2d_psireconstructors.tex`, line 48) restores finite constants in the $m < n$ regime.
- **Lean witnesses & repairs**:
  `Papers.arxiv_2404_16900.accuracyErr_eq_top_of_ker_ne_bot`,
  `Papers.arxiv_2404_16900.not_isFinAccurate_of_ker_ne_bot`, and
  `Papers.arxiv_2404_16900.not_isFinAccurate_of_lt` (`Counterexamples.lean`);
  repaired over arbitrary subsets $S \subseteq \mathbb{R}^n$ in
  `Papers.arxiv_2404_16900.accuracyErrOn`,
  `Papers.arxiv_2404_16900.IsFinAccurateOn`,
  `Papers.arxiv_2404_16900.stabilityConstOn`,
  `Papers.arxiv_2404_16900.IsFinStableOn`,
  `Papers.arxiv_2404_16900.vecLpNorm_reconstructor_sub_le_on`,
  `Papers.arxiv_2404_16900.abs_weightedObjective_GT_sub_Psi_le_on`, and
  `Papers.arxiv_2404_16900.tendsto_minimizer_noiseless_of_accuracyOn_tendsto_zero`
  (`Stability.lean`, retaining `accuracyErr`, `IsFinAccurate`, `stabilityConst`, and `IsFinStable`
  as specializations to `nonnegOrthant n`).

---

### 7. Intermediate Fidelity and Weighted-TV Coercivity Steps in Propositions 14–16 (`6_Appendix.tex`)

- **Compiled location**: `6_Appendix.tex`, lines 209, 229–230, 250, and 265 (proofs of
  Propositions 14–16).
- **Source steps**:
  1. Lines 229–230 and 250 bound
     $\left|\frac{1}{2}\|\mathbf{K}\mathbf{x} - \mathbf{y}^{\delta_k}\|_2^2 -
     \frac{1}{2}\|\mathbf{K}\mathbf{x} - \mathbf{y}^0\|_2^2\right| \le
     \frac{1}{2}\|\mathbf{y}^{\delta_k} - \mathbf{y}^0\|_2^2$ globally for all $\mathbf{x} \in \mathcal{X}$.
  2. Lines 209 and 265 deduce boundedness of minimizer sequences from norm-coercivity of the
     weighted TV regularizer $\lambda \|\mathbf{w}_\eta(\cdot) \odot |\mathbf{D}\mathbf{x}|\|_1$
     alone on $\mathcal{X}$.
- **Note**:
  1. Expanding the difference of squared norms produces a cross term bounded on compact balls
     $\|\mathbf{x}\|_2 \le R$ by $\frac{1}{2}\|\mathbf{y}^{\delta_k} - \mathbf{y}^0\|_2
     (2\|\mathbf{K}\| R + \|\mathbf{y}^{\delta_k} - \mathbf{y}^0\|_2 + 2\|\mathbf{y}^0\|_2)$,
     which gives uniform convergence on every compact subset of $\mathcal{X}$ (sufficient for
     Proposition 11), whereas the global bound $\frac{1}{2}\|\mathbf{y}^{\delta_k} - \mathbf{y}^0\|_2^2$
     fails for large $\|\mathbf{K}\mathbf{x}\|_2$.
  2. Standard discrete difference operators vanish on constant nonnegative images
     $c\mathbf{1} \in \mathcal{X}$ ($c \ge 0$), so weighted TV alone is not coercive on
     $\mathcal{X}$; coercivity holds for the full objective $\mathcal{J}$ when
     $\ker(\mathbf{K}) \cap \ker(\mathbf{D}) = \{\mathbf{0}\}$, and Propositions 14–16 hold without
     extra coercivity assumptions via the convex sphere-barrier argument above.
- **Lean witnesses & repairs**:
  `Papers.arxiv_2404_16900.not_global_quadratic_fidelity_bound` and
  `Papers.arxiv_2404_16900.not_isNormCoerciveOn_weightedTV` (`Counterexamples.lean`);
  repaired in `Papers.arxiv_2404_16900.tendstoUniformlyOn_fidelity_of_tendsto`,
  `Papers.arxiv_2404_16900.tendsto_minimizer_noiseless_of_accuracyOn_tendsto_zero`,
  `Papers.arxiv_2404_16900.tendsto_minimizer_noiseless_of_accuracy_tendsto_zero`,
  `Papers.arxiv_2404_16900.tendsto_minimizerGT_of_noise_tendsto_zero`,
  `Papers.arxiv_2404_16900.tendsto_minimizerPsi_of_noise_tendsto_zero`, and
  `Papers.arxiv_2404_16900.isNormCoerciveOn_weightedObjective` (`Model.lean`, `Stability.lean`).

## Source & Attribution

- **Title**: *Space-Variant Total Variation boosted by learning techniques in few-view tomographic imaging*
- **Author(s)**: Elena Morotti, Davide Evangelista, Andrea Sebastiani, Elena Loli Piccolomini
- **Copyright**: Copyright © 2024 Elena Morotti, Davide Evangelista, Andrea Sebastiani, Elena Loli Piccolomini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.16900 (`arXiv:2404.16900v1`); arXiv eess.IV (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All Lean declarations reside in `namespace Papers.arxiv_2404_16900` and are verified under
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems
  or unproved conjecture hypotheses.
- Formalized scope covers Sections 1–3 and Appendix A (`1_Introduction.tex`, `2_ProblStatement.tex`,
  `2b_unicita.tex`, `2c_convergence.tex`, `2d_psireconstructors.tex`, `3_Algorithms.tex`, and
  `6_Appendix.tex`).
- Section 4 (`4_Results.tex`), which reports numerical few-view CT experiments, PSNR/SSIM/RE tables,
  and U-Net training runs on synthetic phantoms and the Mayo Clinic dataset, is empirical and
  outside formal mathematical scope.
- Several minor typographical and statement/derivation discrepancies in the compiled preprint (such
  as the dual dimension in Theorem 6, conjugate/proximal constants and primal–dual gap sign in
  Section 3, compact containment in Proposition 11, and subset-relative reconstructor accuracy on
  under-determined operators in Definitions 1–2 and Propositions 13–14) are documented with
  concrete counterexamples and adjusted formulations in `## Formalization Notes` and
  `Counterexamples.lean`.

## Module Overview

| Module | Source File(s) | Mathematical Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2404_16900.lean` | Umbrella | Public exports and source correspondence overview. |
| `Papers/arxiv_2404_16900/Model.lean` | `1_Introduction.tex`, `2_ProblStatement.tex`, `2b_unicita.tex`, `2c_convergence.tex`, `6_Appendix.tex` | Euclidean image/sinogram/gradient spaces, nonnegative orthant $\mathcal{X}$ and metric projection $\mathcal{P}_+$, discrete 2D gradient $\mathbf{D} = [\mathbf{D}_h; \mathbf{D}_v]$, isotropic TV, weighted TV, Total $p$-Variation, variational objective $\mathcal{J}$, dual witness $\hat{\mathbf{D}}$, coercivity and existence under $\ker(\mathbf{K}) \cap \ker(\mathbf{D}) = \{\mathbf{0}\}$, and scale/Lipschitz bounds for $\mathbf{w}_\eta(\tilde{\mathbf{x}})$ (Propositions 8 and 12). |
| `Papers/arxiv_2404_16900/Uniqueness.lean` | `2b_unicita.tex` | Midpoint strict-convexity inequality (Proposition 1), kernel membership of minimizer differences (Proposition 2), equal regularizer values (Proposition 3), dual inner-product identity (Proposition 4), flat-gradient subspace $S_1$ (Proposition 5), and uniqueness of the variational minimizer for isotropic TV (Theorem 6) and space-variant weighted TV (Corollary 7). |
| `Papers/arxiv_2404_16900/Stability.lean` | `2c_convergence.tex`, `6_Appendix.tex` | Minimizer convergence under uniform convergence on compact sets (Proposition 11, including a convex sphere-barrier theorem requiring no boundedness hypothesis), subset-relative and full-orthant $p$-norm reconstructor accuracy and $\epsilon$-stability constants (Definitions 1–2 and the stability inequality following Definition 2), objective perturbation bounds (Proposition 13), noiseless and zero-noise limits (Propositions 14–16), and gradient/image convergence theorems (Theorem 9 and Corollary 10). |
| `Papers/arxiv_2404_16900/ChambollePock.lean` | `2d_psireconstructors.tex`, `3_Algorithms.tex` | Two-stage reconstructor composition $\Psi_2 \circ \Psi_1$, elastic training loss, stacked operator $\mathbf{M} = [\mathbf{K}; \mathbf{D}]$, exact Fenchel conjugates and proximal maps for $G, F_1, F_2$, dual-first Chambolle–Pock iteration (Algorithm 1), primal–dual gap stopping criterion, Fenchel–Rockafellar saddle existence, and global convergence under $\tau \sigma \|\mathbf{M}\|^2 < 1$. |
| `Papers/arxiv_2404_16900/Counterexamples.lean` | `## Formalization Notes` | Concrete undersampled ($m = 1 < n = 2$) counterexamples for each item in `## Formalization Notes` and a joint non-vacuity theorem simultaneously inhabiting the uniqueness, subset-relative accuracy/stability, noisy convergence, and primal–dual convergence theorems. |
