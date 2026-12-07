# The Multilayer Garbage Disposal Game (`arXiv:2412.15942v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Hsin-Lun Li**, *"The multilayer garbage disposal game"*,
`arXiv:2412.15942v1` (2024).

## Source & Attribution

- **Title**: *The multilayer garbage disposal game*
- **Author**: Hsin-Lun Li (National Sun Yat-sen University, Kaohsiung 804, Taiwan)
- **Copyright**: Copyright © 2024 Hsin-Lun Li, retained under the Creative Commons Attribution 4.0
  International license (`CC BY 4.0`).
- **Source**: https://arxiv.org/abs/2412.15942 — formalized version: `arXiv:2412.15942v1`
  (2024-12-20).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The original preprint is licensed "as-is" and without warranties
  or conditions of any kind; see Section 5 (Disclaimer of Warranties and Limitation of Liability)
  of the CC BY 4.0 legal code (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv-2412.15942.lean` and
  `Papers/arxiv-2412.15942/*.lean`) and companion documentation (`README.md`) are an
  AI-generated formalization adapted from the source preprint, translating and mechanically
  verifying its mathematical definitions, lemmas, theorems, and proofs in Lean 4. No endorsement by
  or affiliation with the original author is implied.

## Scope

Every compiled mathematical definition, auxiliary spectral lemma, main convergence theorem, and
asymptotic corollary in `arXiv:2412.15942v1` is formalized and proved unconditionally in **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero
custom or external axioms.

## Mathematical Summary

In the multilayer garbage disposal game, $n$ individuals interact across $m$ social relationship
layers modeled by undirected simple graphs $G_k = ([n], E_k)$ ($k \in [m]$). Writing $x_{j,i}(t)$
for the garbage held by agent $i$ on layer $j$ at discrete time $t \in \mathbb{N}$ and
$$\bar{x}_i(t) = \frac{1}{m} \sum_{k \in [m]} x_{k,i}(t)$$
for agent $i$'s cross-layer average, each agent updates their layer-$j$ garbage via
$$x_{j,i}(t+1) = \bar{x}_i(t)\left(1 - \frac{|N_{j,i}|}{|E_j|}\right)
  + \frac{1}{|E_j|} \sum_{\ell \in N_{j,i}} \bar{x}_\ell(t).$$

In matrix form, with $B_j = I - \frac{1}{|E_j|} \mathscr{L}_j$ denoting the transition matrix of
layer $j$ and $C = \frac{1}{m} \sum_{r=1}^m B_r = I - \frac{1}{m} \sum_{r=1}^m
\frac{1}{|E_r|}\mathscr{L}_r$ denoting the layer-averaged symmetric operator:

1. When every social graph $G_k$ is connected and $n \ge 3$, the positively weighted sum of
   combinatorial Laplacians is a generalized Laplacian on the connected union graph
   $\bigsqcup_{k \in [m]} G_k$, forcing $\lambda_n(C) = 1$ to be algebraically simple while Das's
   neighborhood-union bound and Weyl's ascending eigenvalue inequalities yield
   $$-1 < -\frac{1}{n - 1} \le \lambda_1(C) \le \lambda_k(C) < 1 \qquad (1 \le k \le n - 1).$$
2. Consequently $C^t \to \frac{1}{n}\mathbf{1}\mathbf{1}^T$ and
   $\frac{1}{m^t} B^t \to \frac{1}{mn}\mathbf{1}\mathbf{1}^T$ as $t \to \infty$, so every
   trajectory converges in every layer and agent to the global initial average:
   $$\lim_{t \to \infty} x_{j,i}(t) = \frac{1}{mn} \sum_{k \in [m]} \sum_{\ell \in [n]} x_{k,\ell}(0).$$
3. Summing across layers shows that agent $i$'s total garbage converges to the population average
   initial total garbage $\frac{1}{n}\sum_{\ell \in [n]} \sum_{k \in [m]} x_{k,\ell}(0)$,
   characterizing **winners** (agents who eventually strictly reduce their total garbage by a
   positive margin) as precisely those whose initial total garbage exceeds the population average.

## Module Structure & Source Mapping

| Source section (`arXiv:2412.15942v1`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv-2412.15942.lean` | Re-exports `Defs`, `SpectralLemmas`, and `MainTheorem` |
| Section 1 (single-layer & multilayer update Equation (1)), Section 2 ($m = 1$ reduction), Section 3 ($B_j$, block matrix $B$, averaged matrix $C$) | `Papers/arxiv-2412.15942/Defs.lean` | `IsColumnStochastic`, `singleLayerOrbit`, `layerAverage`, `multilayerStep`, `multilayerOrbit`, `IsMultilayerTrajectory`, `multilayerStep_fin_one`, `multilayerOrbit_fin_one_eq_singleLayerOrbit`, `layerTransitionMatrix`, `multilayerBlockMatrix`, `multilayerBlockMatrix_pow_succ`, `averagedLayerMatrix`, `multilayerOrbit_succ_eq_layerTransitionMatrix_mul_averagedLayerMatrix_pow` |
| Section 1 (generalized Laplacians & ascending eigenvalues $\lambda_k$) & Section 3 (Lemma 2, Lemma 3, Lemma 4, Lemma 5, spectral power limit) | `Papers/arxiv-2412.15942/SpectralLemmas.lean` | `symmEigenvalue`, `tendsto_pow_const_of_symmEigenvalue_one`, `lapMatrix_eq_sub_and_isGeneralizedLaplacian`, `symmEigenvalue_smul_one_sub_of_nonneg`, `symmEigenvalue_smul_one_sub_of_neg`, `maxLapEigenvalue_le_sup_card_neighborUnion`, `perronFrobenius_generalizedLaplacian`, `perronFrobenius_generalizedLaplacian_fin`, `symmEigenvalue_add_le`, `symmEigenvalue_add_ge`, `symmEigenvalue_last_sum_le` |
| Section 2 (Theorem 1, single-layer convergence, winner/loser characterizations) & Section 3 (spectral gap of $C$, proof of Theorem 1, non-vacuity & sharpness witnesses) | `Papers/arxiv-2412.15942/MainTheorem.lean` | `sumNormLapMatrix`, `isGeneralizedLaplacian_sum_prod_div_lapMatrix`, `abs_symmEigenvalue_averagedLayerMatrix_lt_one`, `tendsto_averagedLayerMatrix_pow`, `tendsto_smul_multilayerBlockMatrix_pow`, `tendsto_multilayerOrbit`, `IsMultilayerTrajectory.tendsto`, `tendsto_sum_layers_multilayerOrbit`, `exists_pos_eventually_sum_layers_le_sub_iff`, `exists_pos_eventually_add_le_sum_layers_iff`, `tendsto_singleLayerOrbit_layerTransitionMatrix`, `nonvacuity_twoLayerThreeAgent`, `not_tendsto_multilayerOrbit_fin_two_top`, `not_tendsto_multilayerOrbit_fin_three_disconnected` |

Reusable general spectral infrastructure supporting this formalization lives in
`PaperLib/Analysis/Matrix/AscendingWeyl.lean` (affine shifts of ascending Hermitian eigenvalues,
ascending Weyl additive inequalities, and rank-one spectral power convergence) and
`PaperLib/Combinatorics/SpectralGraph/GeneralizedLaplacian.lean` (generalized Laplacians,
ground-state Perron–Frobenius theory for connected graphs, and Das's neighborhood-union bound).

## Verification

Build and lint from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2412_15942'
```
